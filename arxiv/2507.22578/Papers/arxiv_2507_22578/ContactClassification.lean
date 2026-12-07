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

public import Papers.arxiv_2507_22578.ContactSymmetries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classification of Infinitesimal Contact Symmetries of the Rotated 2D Euler Equation

This module completes Proposition 3 of Oleg I. Morozov, *Nonlocal conservation laws for the
two-dimensional Euler equation in vorticity form* (`arXiv:2507.22578v1`, lines 288–314),
  establishing:

* The counterexample `printedSymPhi4_not_contactSymmetry` showing that the verbatim printed fourth
  generator `\varphi_4^{\mathrm{printed}} = -t x u_x + t y u + x y` fails to annihilate the
  universal linearization operator on the global smooth solution `u(t, x, y) = x y`.
* Linear independence and uniqueness `symPhi_decomposition_unique` for decompositions into the
  eight contact symmetry generators `symPhi1`..`symPhi8`, together with sufficiency
  `isContactSymmetry_of_eq_generators`.
* Full constructive completeness is established in
  `Papers.arxiv_2507_22578.ContactCompleteness`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.printedSymPhi4_not_contactSymmetry`
* `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_of_eq_generators`
* `Papers.arxiv_2507_22578.EulerVorticity.symPhi_decomposition_unique`

## Source correspondence

* Proposition 3 (`\varphi_1, \dots, \varphi_8`) completeness and uniqueness in
  `Morozov_ncls_for_Euler_eq.tex` (lines 288–314).

## Formalization Notes

* Line 300 of `Morozov_ncls_for_Euler_eq.tex` (`arXiv:2507.22578v1`) prints
  `\varphi_4 = -t x u_x + t y u + x y` (`printedSymPhi4`), which evaluates on `u(t, x, y) = x y`
  to `\ell_F(\varphi_4^{\mathrm{printed}}[u])(0, 1, 1) = 1 \neq 0`
  (`printedSymPhi4_not_contactSymmetry`). Replacing `t y u` by `t y u_y` yields `symPhi4`, which is
  included in the complete classification in `ContactCompleteness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set
open scoped ContDiff Topology

/-! ### Internal Calculus, Linearization, and Integration Helpers -/

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl
private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl
private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

private lemma contDiff_coord {n : ℕ∞ω} (i : Fin 3) : ContDiff ℝ n (fun w : Spacetime ↦ w i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma contDiffAt_coord {n : ℕ∞ω} (i : Fin 3) (z : Spacetime) :
    ContDiffAt ℝ n (fun w : Spacetime ↦ w i) z :=
  (contDiff_coord i).contDiffAt

private lemma diffAt_coord (i : Fin 3) (z : Spacetime) :
    DifferentiableAt ℝ (fun w : Spacetime ↦ w i) z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).differentiableAt

private lemma contDiffAt_jcoord {n : ℕ∞ω} (k : Fin 7) (ξ : Jet1) :
    ContDiffAt ℝ n (fun η : Jet1 ↦ η k) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff.contDiffAt

private lemma contDiff_jcoord {n : ℕ∞ω} (k : Fin 7) : ContDiff ℝ n (fun η : Jet1 ↦ η k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff

private lemma contDiffAt_jet1Lift' {n : ℕ∞ω} {u : Spacetime → ℝ} {z : Spacetime}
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

private lemma contDiff_jet1Lift' {n : ℕ∞ω} {u : Spacetime → ℝ} (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (jet1Lift u) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_jet1Lift' hu.contDiffAt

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
  rw [dxy_def, dxy_def]
  exact pderiv_congr_of_eventuallyEq hy

private lemma dxy_zero_fn (z : Spacetime) : dxy (0 : Spacetime → ℝ) z = 0 := by
  have hy0 : dy (0 : Spacetime → ℝ) = 0 := by ext w; exact pderiv_zero
  simp [dxy_def, hy0]

private lemma dxy_fun_zero (z : Spacetime) : dxy (fun _ : Spacetime ↦ (0 : ℝ)) z = 0 :=
  dxy_zero_fn z

private lemma pderiv_const_fn (c : ℝ) (i : Fin 3) : pderiv i (fun _ : Spacetime ↦ c) = 0 := by
  ext w; exact pderiv_const c

private lemma pderiv_affine3 (c₀ c₁ c₂ c₃ : ℝ) (i : Fin 3) (z : Spacetime) :
    pderiv i (fun w : Spacetime ↦ c₀ + c₁ * w 0 + c₂ * w 1 + c₃ * w 2) z =
      (if (0 : Fin 3) = i then c₁ else 0) + (if (1 : Fin 3) = i then c₂ else 0) +
        (if (2 : Fin 3) = i then c₃ else 0) := by
  have d0 := differentiableAt_const (𝕜 := ℝ) (x := z) c₀
  have d1 := (differentiableAt_const (𝕜 := ℝ) (x := z) c₁).fun_mul (diffAt_coord 0 z)
  have d2 := (differentiableAt_const (𝕜 := ℝ) (x := z) c₂).fun_mul (diffAt_coord 1 z)
  have d3 := (differentiableAt_const (𝕜 := ℝ) (x := z) c₃).fun_mul (diffAt_coord 2 z)
  rw [pderiv_add ((d0.fun_add d1).fun_add d2) d3, pderiv_add (d0.fun_add d1) d2,
    pderiv_add d0 d1, pderiv_const c₀, pderiv_const_mul _ (diffAt_coord 0 z),
    pderiv_const_mul _ (diffAt_coord 1 z), pderiv_const_mul _ (diffAt_coord 2 z),
    pderiv_coord, pderiv_coord, pderiv_coord]
  simp

private lemma linMainOp_const_mul {c : ℝ} {u q : Spacetime → ℝ} {z : Spacetime}
    (hq : ContDiffAt ℝ 3 q z) :
    linMainOp u (fun w ↦ c * q w) z = c * linMainOp u q z := by
  have hdt_ev : dt (fun w ↦ c * q w) =ᶠ[𝓝 z] fun w ↦ c * dt q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact pderiv_const_mul c (hw.differentiableAt (by norm_num))
  have hdxy_ev : dxy (fun w ↦ c * q w) =ᶠ[𝓝 z] fun w ↦ c * dxy q w := by
    filter_upwards [hq.eventually (by simp)] with w hw
    exact dxy_const_mul c (hw.of_le (by norm_num))
  have hdxy_dt : dxy (dt (fun w ↦ c * q w)) z = c * dxy (dt q) z := by
    rw [dxy_congr_of_eventuallyEq hdt_ev, dxy_const_mul c (contDiffAt_pderiv hq (by norm_num))]
  have hq0 := hq.differentiableAt (by norm_num)
  have hqd := diffAt_dxy hq le_rfl
  rw [linMainOp_def, hdxy_dt, jacobi_const_mul_left c q (dxy u) hq0,
    show jacobi u (dxy (fun w ↦ c * q w)) z = jacobi u (fun w ↦ c * dxy q w) z by
      simp only [jacobi_def, dx_eq_pderiv, dy_eq_pderiv, pderiv_congr_of_eventuallyEq hdxy_ev],
    jacobi_const_mul_right c u (dxy q) hqd, linMainOp_def]
  ring

private lemma linMainOp_sub {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (hq₁ : ContDiffAt ℝ 3 q₁ z) (hq₂ : ContDiffAt ℝ 3 q₂ z) :
    linMainOp u (fun w ↦ q₁ w - q₂ w) z = linMainOp u q₁ z - linMainOp u q₂ z := by
  have heq : (fun w ↦ q₁ w - q₂ w) = fun w ↦ q₁ w + (-1 : ℝ) * q₂ w := by ext w; ring
  rw [heq, linMainOp_add hq₁ (contDiffAt_const.mul hq₂), linMainOp_const_mul hq₂]
  ring

private lemma linMainOp_congr_of_eventuallyEq {u q₁ q₂ : Spacetime → ℝ} {z : Spacetime}
    (h : q₁ =ᶠ[𝓝 z] q₂) : linMainOp u q₁ z = linMainOp u q₂ z := by
  have hdt : dt q₁ =ᶠ[𝓝 z] dt q₂ := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using pderiv_congr_of_eventuallyEq hw
  have hdxy : dxy q₁ =ᶠ[𝓝 z] dxy q₂ := by
    filter_upwards [h.eventuallyEq_nhds] with w hw using dxy_congr_of_eventuallyEq hw
  have hx : dx q₁ z = dx q₂ z := pderiv_congr_of_eventuallyEq h
  have hy : dy q₁ z = dy q₂ z := pderiv_congr_of_eventuallyEq h
  have hxd : dx (dxy q₁) z = dx (dxy q₂) z := pderiv_congr_of_eventuallyEq hdxy
  have hyd : dy (dxy q₁) z = dy (dxy q₂) z := pderiv_congr_of_eventuallyEq hdxy
  rw [linMainOp_def, linMainOp_def, dxy_congr_of_eventuallyEq hdt, jacobi_def, jacobi_def,
    jacobi_def, jacobi_def, hx, hy, hxd, hyd]

private lemma eq_add_smul_update_zero {F : Jet1 → ℝ} (hF : Differentiable ℝ F) (k : Fin 7)
    (hzero : ∀ η, jpderiv k F η = 0) (ξ : Jet1) :
    F ξ = F (Function.update ξ k 0) := by
  let ξ₀ : Jet1 := Function.update ξ k 0
  let φ : ℝ → ℝ := fun r ↦ F (ξ₀ + r • jet1Basis k)
  have hder : ∀ r : ℝ, HasDerivAt φ (jpderiv k F (ξ₀ + r • jet1Basis k)) r := fun r ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ ξ₀ + t • jet1Basis k) (jet1Basis k) r := by
      simpa using ((hasDerivAt_id r).smul_const (jet1Basis k)).const_add ξ₀
    exact (hF (ξ₀ + r • jet1Basis k)).hasFDerivAt.comp_hasDerivAt r hline
  have hconst : φ (ξ k) = φ 0 := by
    have hd0 : ∀ r : ℝ, deriv φ r = 0 := fun r ↦ by rw [(hder r).deriv, hzero]
    exact is_const_of_deriv_eq_zero (fun r ↦ (hder r).differentiableAt) hd0 (ξ k) 0
  have hξ : ξ₀ + (ξ k) • jet1Basis k = ξ := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [ξ₀]
    · simp [ξ₀, hj]
  simpa [φ, hξ] using hconst

private lemma jet1_eq_of_jpderiv_eq_zero {F : Jet1 → ℝ} (hF : Differentiable ℝ F)
    {k : Fin 7} (hk : ∀ η, jpderiv k F η = 0) {ξ₁ ξ₂ : Jet1}
    (hdiff : ∀ j, j ≠ k → ξ₁ j = ξ₂ j) : F ξ₁ = F ξ₂ := by
  rw [eq_add_smul_update_zero hF k hk ξ₁, eq_add_smul_update_zero hF k hk ξ₂]
  congr 1
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj, hdiff j hj]

private lemma jet1_affine_along_coord {G : Jet1 → ℝ} (hG : Differentiable ℝ G) (k : Fin 7)
    (C : Jet1 → ℝ) (hder : ∀ η, jpderiv k G η = C η)
    (hCindep : ∀ η (r : ℝ), C (Function.update η k 0 + r • jet1Basis k) = C (Function.update η k 0))
    (ξ : Jet1) :
    G ξ = G (Function.update ξ k 0) + ξ k * C (Function.update ξ k 0) := by
  let ξ₀ : Jet1 := Function.update ξ k 0
  let φ : ℝ → ℝ := (fun t : ℝ ↦ G (ξ₀ + t • jet1Basis k)) - fun t : ℝ ↦ t * C ξ₀
  have hφ : ∀ r : ℝ, HasDerivAt φ 0 r := fun r ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ ξ₀ + t • jet1Basis k) (jet1Basis k) r := by
      simpa using ((hasDerivAt_id r).smul_const (jet1Basis k)).const_add ξ₀
    have hGline : HasDerivAt (fun t : ℝ ↦ G (ξ₀ + t • jet1Basis k))
        (jpderiv k G (ξ₀ + r • jet1Basis k)) r :=
      (hG (ξ₀ + r • jet1Basis k)).hasFDerivAt.comp_hasDerivAt r hline
    have hC : HasDerivAt (fun t : ℝ ↦ t * C ξ₀) (C ξ₀) r := by
      simpa using (hasDerivAt_id r).mul_const (C ξ₀)
    have hsub := hGline.sub hC
    have hval : jpderiv k G (ξ₀ + r • jet1Basis k) - C ξ₀ = 0 := by
      rw [hder, hCindep ξ r, sub_self]
    rw [hval] at hsub
    exact hsub
  have hconst : φ (ξ k) = φ 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hφ r).differentiableAt)
      (fun r ↦ (hφ r).deriv) (ξ k) 0
  have hξ : ξ₀ + (ξ k) • jet1Basis k = ξ := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [ξ₀]
    · simp [ξ₀, hj]
  have hconst' : G ξ - ξ k * C ξ₀ = G ξ₀ := by
    change G (ξ₀ + (ξ k) • jet1Basis k) - ξ k * C ξ₀ = G (ξ₀ + (0 : ℝ) • jet1Basis k) - 0 * C ξ₀
      at hconst
    simpa [hξ] using hconst
  linarith

private lemma eq_zero_of_ne_zero_dense {F : Jet1 → ℝ} (hF : Continuous F) (k : Fin 7)
    (hk : ∀ ξ : Jet1, ξ k ≠ 0 → F ξ = 0) (ξ : Jet1) : F ξ = 0 := by
  by_cases hx : ξ k = 0
  · let seq : ℕ → Jet1 := fun n ↦ Function.update ξ k (1 / (n + 1 : ℝ))
    have htend : Tendsto seq atTop (𝓝 ξ) := by
      rw [tendsto_pi_nhds]
      intro j
      by_cases hj : j = k
      · subst hj
        simpa [seq, hx] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 0))
      · simp [seq, hj]
    have hF_seq : Tendsto (fun n : ℕ ↦ F (seq n)) atTop (𝓝 0) := by
      have h0 : ∀ n : ℕ, F (seq n) = 0 := fun n ↦ by
        refine hk (seq n) ?_
        simp only [seq, Function.update_self, one_div, ne_eq, inv_eq_zero]
        positivity
      simp only [h0, tendsto_const_nhds_iff]
    exact tendsto_nhds_unique (hF.continuousAt.tendsto.comp htend) hF_seq
  · exact hk ξ hx

private lemma real_eq_zero_of_ne_zero_dense {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x ≠ 0, f x = 0) (x : ℝ) : f x = 0 := by
  by_cases hx : x = 0
  · subst hx
    have h0 : Tendsto (fun n : ℕ ↦ f (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      have hseq : ∀ n : ℕ, f (1 / (n + 1 : ℝ)) = 0 := fun n ↦ h _ (by positivity)
      simp only [one_div] at hseq ⊢
      simp only [hseq, tendsto_const_nhds_iff]
    exact tendsto_nhds_unique
      (hf.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat) h0
  · exact h x hx

private lemma real_eq_affine_of_deriv_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (hc : ∀ x, deriv f x = c) (x : ℝ) : f x = f 0 + c * x := by
  let g : ℝ → ℝ := fun t ↦ f t - c * t
  have hg : Differentiable ℝ g := hf.sub ((differentiable_const c).mul differentiable_id)
  have hgd : ∀ t, deriv g t = 0 := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt g (deriv f t - c) t := (hf t).hasDerivAt.sub h1
    rw [h2.deriv, hc t, sub_self]
  have hconst := is_const_of_deriv_eq_zero hg hgd x 0
  simp only [g, mul_zero, sub_zero] at hconst
  linarith

private lemma pderiv_comp_jet1 {G : Jet1 → ℝ} {γ : Spacetime → Jet1} {w : Spacetime}
    (hG : DifferentiableAt ℝ G (γ w)) (hγ : DifferentiableAt ℝ γ w) (i : Fin 3) :
    pderiv i (G ∘ γ) w =
      ∑ k : Fin 7, pderiv i (fun v ↦ γ v k) w * jpderiv k G (γ w) := by
  have hcomp : pderiv i (G ∘ γ) w = fderiv ℝ G (γ w) (fderiv ℝ γ w (basisVec i)) := by
    change fderiv ℝ (G ∘ γ) w (basisVec i) = _
    rw [fderiv_comp w hG hγ]; rfl
  have hcoord : ∀ k : Fin 7, fderiv ℝ γ w (basisVec i) k = pderiv i (fun v ↦ γ v k) w := by
    intro k
    have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).hasFDerivAt.comp
      w hγ.hasFDerivAt).fderiv
    change fderiv ℝ γ w (basisVec i) k =
      fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k) ∘ γ)
        w (basisVec i)
    rw [hc]; simp
  rw [hcomp]
  conv_lhs => rw [jet1_eq_sum_basis (fderiv ℝ γ w (basisVec i))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, hcoord k, jpderiv_def]

private lemma pderiv_comp_jet1_sub {G : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1} {z : Spacetime}
    {i : Fin 3} (hG : DifferentiableAt ℝ G (γ₀ z)) (hγ₁ : DifferentiableAt ℝ γ₁ z)
    (hγ₀ : DifferentiableAt ℝ γ₀ z) (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ k : Fin 7, pderiv i (fun w ↦ γ₁ w k) z = pderiv i (fun w ↦ γ₀ w k) z) :
    pderiv i (G ∘ γ₁) z = pderiv i (G ∘ γ₀) z := by
  have hG1 : DifferentiableAt ℝ G (γ₁ z) := h0 ▸ hG
  rw [pderiv_comp_jet1 hG1 hγ₁ i, pderiv_comp_jet1 hG hγ₀ i, h0]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [h1 k]

private lemma pderiv_pderiv_comp_jet1 {G : Jet1 → ℝ} {γ : Spacetime → Jet1} {z : Spacetime}
    (hG : ContDiffAt ℝ 2 G (γ z)) (hγ : ContDiffAt ℝ 2 γ z) (a b : Fin 3) :
    pderiv a (pderiv b (G ∘ γ)) z =
      ∑ k : Fin 7, (pderiv a (pderiv b (fun w ↦ γ w k)) z * jpderiv k G (γ z) +
        pderiv b (fun w ↦ γ w k) z *
          ∑ l : Fin 7, pderiv a (fun w ↦ γ w l) z * jpderiv l (jpderiv k G) (γ z)) := by
  have hγ_ev := hγ.eventually (by simp)
  have hG_ev := hγ.continuousAt.eventually (hG.eventually (by simp))
  have hev : pderiv b (G ∘ γ) =ᶠ[𝓝 z]
      fun w ↦ ∑ k : Fin 7, pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w) := by
    filter_upwards [hγ_ev, hG_ev] with w hwγ hwG
    exact pderiv_comp_jet1 (hwG.differentiableAt (by norm_num))
      (hwγ.differentiableAt (by norm_num)) b
  have hγk_cd : ∀ k : Fin 7, ContDiffAt ℝ 2 (fun w ↦ γ w k) z := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff.contDiffAt.comp z hγ
  have hd_b : ∀ k : Fin 7, DifferentiableAt ℝ (pderiv b (fun w ↦ γ w k)) z := fun k ↦
    diffAt_pderiv b (hγk_cd k) le_rfl
  have hGk_diff : ∀ k : Fin 7, DifferentiableAt ℝ (jpderiv k G) (γ z) := fun k ↦
    (contDiffAt_jpderiv hG (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_Gk : ∀ k : Fin 7, DifferentiableAt ℝ (fun w ↦ jpderiv k G (γ w)) z := fun k ↦
    (hGk_diff k).comp z (hγ.differentiableAt (by norm_num))
  have hsum_deriv : ∀ s : Finset (Fin 7),
      DifferentiableAt ℝ (fun w ↦ ∑ k ∈ s, pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w)) z ∧
      pderiv a (fun w ↦ ∑ k ∈ s, pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w)) z =
        ∑ k ∈ s, pderiv a (fun w ↦ pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w)) z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨differentiableAt_const 0, pderiv_const 0⟩
    | @insert k s hks ih =>
      have hk_d : DifferentiableAt ℝ (fun w ↦ pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w)) z :=
        (hd_b k).fun_mul (hd_Gk k)
      have heq_ins : (fun w ↦ ∑ m ∈ insert k s, pderiv b (fun v ↦ γ v m) w * jpderiv m G (γ w)) =
          fun w ↦ (pderiv b (fun v ↦ γ v k) w * jpderiv k G (γ w)) +
            ∑ m ∈ s, pderiv b (fun v ↦ γ v m) w * jpderiv m G (γ w) := by
        ext w; rw [Finset.sum_insert hks]
      refine ⟨?_, ?_⟩
      · rw [heq_ins]; exact hk_d.fun_add ih.1
      · rw [heq_ins, pderiv_add hk_d ih.1, ih.2, Finset.sum_insert hks]
  rw [pderiv_congr_of_eventuallyEq hev, (hsum_deriv Finset.univ).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pderiv_mul (hd_b k) (hd_Gk k),
    show (fun w ↦ jpderiv k G (γ w)) = jpderiv k G ∘ γ from rfl,
    pderiv_comp_jet1 (hGk_diff k) (hγ.differentiableAt (by norm_num)) a]

private lemma pderiv_pderiv_comp_jet1_sub {G : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1} {z : Spacetime}
    (hG : ContDiffAt ℝ 2 G (γ₀ z)) (hγ₁ : ContDiffAt ℝ 2 γ₁ z) (hγ₀ : ContDiffAt ℝ 2 γ₀ z)
    (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ i : Fin 3, ∀ k : Fin 7, pderiv i (fun w ↦ γ₁ w k) z = pderiv i (fun w ↦ γ₀ w k) z)
    (a b : Fin 3) :
    pderiv a (pderiv b (G ∘ γ₁)) z - pderiv a (pderiv b (G ∘ γ₀)) z =
      ∑ k : Fin 7,
        (pderiv a (pderiv b (fun w ↦ γ₁ w k)) z -
          pderiv a (pderiv b (fun w ↦ γ₀ w k)) z) * jpderiv k G (γ₀ z) := by
  have hG1 : ContDiffAt ℝ 2 G (γ₁ z) := h0 ▸ hG
  rw [pderiv_pderiv_comp_jet1 hG1 hγ₁ a b, pderiv_pderiv_comp_jet1 hG hγ₀ a b, h0,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h1 b k]
  simp only [h1 a _]
  ring

private lemma pderiv_diff_comp_jet1_mul_zero {H : Jet1 → ℝ} {g : Spacetime → ℝ}
    {γ₁ γ₀ : Spacetime → Jet1} {z : Spacetime} {i : Fin 3}
    (hH : ContDiffAt ℝ 1 H (γ₀ z)) (hγ₁ : ContDiffAt ℝ 1 γ₁ z) (hγ₀ : ContDiffAt ℝ 1 γ₀ z)
    (hg : DifferentiableAt ℝ g z) (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ k : Fin 7, pderiv i (fun w ↦ γ₁ w k) z = pderiv i (fun w ↦ γ₀ w k) z) :
    pderiv i (fun w ↦ g w * (H (γ₁ w) - H (γ₀ w))) z = 0 := by
  have hH1 : DifferentiableAt ℝ H (γ₁ z) := h0 ▸ hH.differentiableAt (by norm_num)
  have hH0 : DifferentiableAt ℝ H (γ₀ z) := hH.differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (fun w ↦ H (γ₁ w)) z :=
    hH1.comp z (hγ₁.differentiableAt (by norm_num))
  have hd0 : DifferentiableAt ℝ (fun w ↦ H (γ₀ w)) z :=
    hH0.comp z (hγ₀.differentiableAt (by norm_num))
  have hp : pderiv i (H ∘ γ₁) z = pderiv i (H ∘ γ₀) z :=
    pderiv_comp_jet1_sub hH0 (hγ₁.differentiableAt (by norm_num))
      (hγ₀.differentiableAt (by norm_num)) h0 h1
  rw [pderiv_mul hg (hd1.fun_sub hd0), pderiv_sub hd1 hd0, h0, sub_self, mul_zero, zero_add]
  change g z * (pderiv i (H ∘ γ₁) z - pderiv i (H ∘ γ₀) z) = 0
  rw [hp, sub_self, mul_zero]

private lemma pderiv_sum_univ {F : Fin 7 → Spacetime → ℝ} {z : Spacetime} {i : Fin 3}
    (hF : ∀ k, DifferentiableAt ℝ (F k) z) :
    pderiv i (fun w ↦ ∑ k : Fin 7, F k w) z = ∑ k : Fin 7, pderiv i (F k) z := by
  have haux : ∀ s : Finset (Fin 7),
      DifferentiableAt ℝ (fun w ↦ ∑ k ∈ s, F k w) z ∧
      pderiv i (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, pderiv i (F k) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [pderiv_const]
    | @insert k s hks ih =>
      have heq : (fun w ↦ ∑ m ∈ insert k s, F m w) = fun w ↦ F k w + ∑ m ∈ s, F m w := by
        ext w; rw [Finset.sum_insert hks]
      refine ⟨heq ▸ (hF k).fun_add ih.1, ?_⟩
      rw [heq, pderiv_add (hF k) ih.1, ih.2, Finset.sum_insert hks]
  exact (haux Finset.univ).2

private lemma dxy_sum_univ {F : Fin 7 → Spacetime → ℝ} {z : Spacetime}
    (hF : ∀ k, ContDiffAt ℝ 2 (F k) z) :
    dxy (fun w ↦ ∑ k : Fin 7, F k w) z = ∑ k : Fin 7, dxy (F k) z := by
  have haux : ∀ s : Finset (Fin 7),
      ContDiffAt ℝ 2 (fun w ↦ ∑ k ∈ s, F k w) z ∧
      dxy (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, dxy (F k) z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨contDiffAt_const, dxy_fun_zero z⟩
    | @insert k s hks ih =>
      have heq : (fun w ↦ ∑ m ∈ insert k s, F m w) = fun w ↦ F k w + ∑ m ∈ s, F m w := by
        ext w; rw [Finset.sum_insert hks]
      refine ⟨heq ▸ (hF k).add ih.1, ?_⟩
      rw [heq, dxy_add (hF k) ih.1, ih.2, Finset.sum_insert hks]
  exact (haux Finset.univ).2

private lemma dxy_comp_jet1_diff_zero {H : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1} {z : Spacetime}
    (hH : ContDiffAt ℝ 2 H (γ₀ z)) (hγ₁ : ContDiffAt ℝ 2 γ₁ z) (hγ₀ : ContDiffAt ℝ 2 γ₀ z)
    (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ i : Fin 3, ∀ k : Fin 7, pderiv i (fun w ↦ γ₁ w k) z = pderiv i (fun w ↦ γ₀ w k) z)
    (hdxy : ∀ k : Fin 7, dxy (fun w ↦ γ₁ w k) z = dxy (fun w ↦ γ₀ w k) z) :
    dxy (fun w ↦ H (γ₁ w) - H (γ₀ w)) z = 0 := by
  have hH1 : ContDiffAt ℝ 2 H (γ₁ z) := h0 ▸ hH
  change dxy (fun w ↦ (H ∘ γ₁) w - (H ∘ γ₀) w) z = 0
  rw [dxy_sub (hH1.comp z hγ₁) (hH.comp z hγ₀), dxy_def, dxy_def, dx_eq_pderiv, dy_eq_pderiv]
  have hsub := pderiv_pderiv_comp_jet1_sub hH hγ₁ hγ₀ h0 h1 1 2
  have hsum0 : (∑ m : Fin 7, (pderiv 1 (pderiv 2 (fun w ↦ γ₁ w m)) z -
      pderiv 1 (pderiv 2 (fun w ↦ γ₀ w m)) z) * jpderiv m H (γ₀ z)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      have hm : pderiv 1 (pderiv 2 (fun w ↦ γ₁ w m)) z =
          pderiv 1 (pderiv 2 (fun w ↦ γ₀ w m)) z := hdxy m
      rw [hm, sub_self, zero_mul]
  rw [hsum0] at hsub
  exact hsub

private lemma pderiv_pderiv_pderiv_comp_jet1_sub {Φ : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1}
    {z : Spacetime} (hΦ : ContDiffAt ℝ 4 Φ (γ₀ z))
    (hγ₁ : ContDiff ℝ 3 γ₁) (hγ₀ : ContDiff ℝ 3 γ₀)
    (h0 : γ₁ z = γ₀ z)
    (h1 : ∀ j k, pderiv j (fun w ↦ γ₁ w k) z = pderiv j (fun w ↦ γ₀ w k) z)
    {a b i : Fin 3}
    (h_b : ∀ k w, pderiv b (fun v ↦ γ₁ v k) w = pderiv b (fun v ↦ γ₀ v k) w)
    (h_ab : ∀ k w, pderiv a (pderiv b (fun v ↦ γ₁ v k)) w =
      pderiv a (pderiv b (fun v ↦ γ₀ v k)) w) :
    pderiv i (pderiv a (pderiv b (Φ ∘ γ₁))) z - pderiv i (pderiv a (pderiv b (Φ ∘ γ₀))) z =
      ∑ k : Fin 7, ∑ l : Fin 7,
        (pderiv i (pderiv a (fun w ↦ γ₁ w l)) z - pderiv i (pderiv a (fun w ↦ γ₀ w l)) z) *
          pderiv b (fun w ↦ γ₀ w k) z * jpderiv l (jpderiv k Φ) (γ₀ z) := by
  have hΦ1 : ContDiffAt ℝ 4 Φ (γ₁ z) := h0 ▸ hΦ
  have hγk0 : ∀ k : Fin 7, ContDiff ℝ 3 (fun w ↦ γ₀ w k) := fun k ↦ (contDiff_jcoord k).comp hγ₀
  have hγk1 : ∀ k : Fin 7, ContDiff ℝ 3 (fun w ↦ γ₁ w k) := fun k ↦ (contDiff_jcoord k).comp hγ₁
  let A₀ (k : Fin 7) (w : Spacetime) := pderiv a (pderiv b (fun v ↦ γ₀ v k)) w
  let B₀ (k : Fin 7) (w : Spacetime) := pderiv b (fun v ↦ γ₀ v k) w
  let Q (γ : Spacetime → Jet1) (w : Spacetime) := ∑ k : Fin 7,
    (A₀ k w * jpderiv k Φ (γ w) +
      ∑ l : Fin 7, (B₀ k w * pderiv a (fun v ↦ γ v l) w) * jpderiv l (jpderiv k Φ) (γ w))
  have expand_ev : ∀ (γ : Spacetime → Jet1), ContDiff ℝ 3 γ → ContDiffAt ℝ 4 Φ (γ z) →
      pderiv a (pderiv b (Φ ∘ γ)) =ᶠ[𝓝 z] fun w ↦ ∑ k : Fin 7,
        (pderiv a (pderiv b (fun v ↦ γ v k)) w * jpderiv k Φ (γ w) +
          ∑ l : Fin 7, (pderiv b (fun v ↦ γ v k) w * pderiv a (fun v ↦ γ v l) w) *
            jpderiv l (jpderiv k Φ) (γ w)) := by
    intro γ hγ' hΦ'
    filter_upwards [hγ'.contDiffAt.continuousAt.eventually (hΦ'.eventually (by simp))] with w hwΦ
    rw [pderiv_pderiv_comp_jet1 (hwΦ.of_le (by norm_num)) (hγ'.contDiffAt.of_le (by norm_num)) a b]
    simp only [Finset.mul_sum, mul_assoc]
  have hd_ab : ∀ k, DifferentiableAt ℝ (A₀ k) z := fun k ↦
    (contDiffAt_pderiv (contDiffAt_pderiv (hγk0 k).contDiffAt (m := 2) (by norm_num)) (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd_b0 : ∀ k, DifferentiableAt ℝ (B₀ k) z := fun k ↦
    (contDiffAt_pderiv (hγk0 k).contDiffAt (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd_a0 : ∀ l, DifferentiableAt ℝ (pderiv a (fun v ↦ γ₀ v l)) z := fun l ↦
    (contDiffAt_pderiv (hγk0 l).contDiffAt (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd_a1 : ∀ l, DifferentiableAt ℝ (pderiv a (fun v ↦ γ₁ v l)) z := fun l ↦
    (contDiffAt_pderiv (hγk1 l).contDiffAt (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hd_k1 : ∀ k, DifferentiableAt ℝ (fun w ↦ jpderiv k Φ (γ₁ w)) z := fun k ↦
    ((contDiffAt_jpderiv hΦ1 (m := 3) (by norm_num)).differentiableAt (by norm_num)).comp z
      (hγ₁.contDiffAt.differentiableAt (by norm_num))
  have hd_k0 : ∀ k, DifferentiableAt ℝ (fun w ↦ jpderiv k Φ (γ₀ w)) z := fun k ↦
    ((contDiffAt_jpderiv hΦ (m := 3) (by norm_num)).differentiableAt (by norm_num)).comp z
      (hγ₀.contDiffAt.differentiableAt (by norm_num))
  have hd_kl1 : ∀ k l, DifferentiableAt ℝ (fun w ↦ jpderiv l (jpderiv k Φ) (γ₁ w)) z := fun k l ↦
    ((contDiffAt_jpderiv (contDiffAt_jpderiv hΦ1 (m := 3) (by norm_num)) (m := 2)
      (by norm_num)).differentiableAt
      (by norm_num)).comp z (hγ₁.contDiffAt.differentiableAt (by norm_num))
  have hd_kl0 : ∀ k l, DifferentiableAt ℝ (fun w ↦ jpderiv l (jpderiv k Φ) (γ₀ w)) z := fun k l ↦
    ((contDiffAt_jpderiv (contDiffAt_jpderiv hΦ (m := 3) (by norm_num)) (m := 2)
      (by norm_num)).differentiableAt
      (by norm_num)).comp z (hγ₀.contDiffAt.differentiableAt (by norm_num))
  have hdiff1 : DifferentiableAt ℝ (Q γ₁) z := DifferentiableAt.fun_sum fun k _ ↦
    ((hd_ab k).fun_mul (hd_k1 k)).fun_add
      (DifferentiableAt.fun_sum fun l _ ↦ ((hd_b0 k).fun_mul (hd_a1 l)).fun_mul (hd_kl1 k l))
  have hdiff0 : DifferentiableAt ℝ (Q γ₀) z := DifferentiableAt.fun_sum fun k _ ↦
    ((hd_ab k).fun_mul (hd_k0 k)).fun_add
      (DifferentiableAt.fun_sum fun l _ ↦ ((hd_b0 k).fun_mul (hd_a0 l)).fun_mul (hd_kl0 k l))
  have hev1 : pderiv a (pderiv b (Φ ∘ γ₁)) =ᶠ[𝓝 z] Q γ₁ := by
    filter_upwards [expand_ev γ₁ hγ₁ hΦ1] with w hw
    simpa only [Q, A₀, B₀, h_ab, h_b] using hw
  have hev0 : pderiv a (pderiv b (Φ ∘ γ₀)) =ᶠ[𝓝 z] Q γ₀ := expand_ev γ₀ hγ₀ hΦ
  let R (k : Fin 7) (w : Spacetime) : ℝ :=
    A₀ k w * (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w)) +
      ∑ l : Fin 7,
        ((B₀ k w * pderiv a (fun v ↦ γ₀ v l) w) *
            (jpderiv l (jpderiv k Φ) (γ₁ w) - jpderiv l (jpderiv k Φ) (γ₀ w)) +
          (pderiv a (fun v ↦ γ₁ v l) w - pderiv a (fun v ↦ γ₀ v l) w) *
            (B₀ k w * jpderiv l (jpderiv k Φ) (γ₁ w)))
  have hsub_eq : (fun w ↦ Q γ₁ w - Q γ₀ w) = fun w ↦ ∑ k : Fin 7, R k w := by
    ext w
    simp only [Q, R, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l _ ↦ by ring)
  have hterm2_l : ∀ k l : Fin 7, DifferentiableAt ℝ (fun w ↦
      (B₀ k w * pderiv a (fun v ↦ γ₀ v l) w) *
          (jpderiv l (jpderiv k Φ) (γ₁ w) - jpderiv l (jpderiv k Φ) (γ₀ w)) +
        (pderiv a (fun v ↦ γ₁ v l) w - pderiv a (fun v ↦ γ₀ v l) w) *
          (B₀ k w * jpderiv l (jpderiv k Φ) (γ₁ w))) z := fun k l ↦
    (((hd_b0 k).fun_mul (hd_a0 l)).fun_mul ((hd_kl1 k l).fun_sub (hd_kl0 k l))).fun_add
      (((hd_a1 l).fun_sub (hd_a0 l)).fun_mul ((hd_b0 k).fun_mul (hd_kl1 k l)))
  have hterm_k : ∀ k : Fin 7, DifferentiableAt ℝ (R k) z := fun k ↦
    ((hd_ab k).fun_mul ((hd_k1 k).fun_sub (hd_k0 k))).fun_add
      (DifferentiableAt.fun_sum fun l _ ↦ hterm2_l k l)
  rw [pderiv_congr_of_eventuallyEq hev1, pderiv_congr_of_eventuallyEq hev0,
    ← pderiv_sub hdiff1 hdiff0, hsub_eq, pderiv_sum_univ hterm_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show R k = _ from rfl,
    pderiv_add ((hd_ab k).fun_mul ((hd_k1 k).fun_sub (hd_k0 k)))
      (DifferentiableAt.fun_sum fun l _ ↦ hterm2_l k l),
    pderiv_diff_comp_jet1_mul_zero ((contDiffAt_jpderiv hΦ (m := 3) (by norm_num)).of_le
      (by norm_num))
      (hγ₁.contDiffAt.of_le (by norm_num)) (hγ₀.contDiffAt.of_le (by norm_num)) (hd_ab k) h0
      (h1 i),
    zero_add, pderiv_sum_univ (hterm2_l k)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pderiv_add (((hd_b0 k).fun_mul (hd_a0 l)).fun_mul ((hd_kl1 k l).fun_sub (hd_kl0 k l)))
      (((hd_a1 l).fun_sub (hd_a0 l)).fun_mul ((hd_b0 k).fun_mul (hd_kl1 k l))),
    pderiv_diff_comp_jet1_mul_zero
      ((contDiffAt_jpderiv (contDiffAt_jpderiv hΦ (m := 3) (by norm_num)) (m := 2)
        (by norm_num)).of_le (by norm_num))
      (hγ₁.contDiffAt.of_le (by norm_num)) (hγ₀.contDiffAt.of_le (by norm_num))
      ((hd_b0 k).fun_mul (hd_a0 l)) h0 (h1 i),
    zero_add, pderiv_mul ((hd_a1 l).fun_sub (hd_a0 l)) ((hd_b0 k).fun_mul (hd_kl1 k l)),
    pderiv_sub (hd_a1 l) (hd_a0 l), h1 a l, sub_self, zero_mul, add_zero, h0]
  change (pderiv i (pderiv a (fun v ↦ γ₁ v l)) z - pderiv i (pderiv a (fun v ↦ γ₀ v l)) z) *
    (B₀ k z * jpderiv l (jpderiv k Φ) (γ₀ z)) = _
  dsimp only [B₀]; ring

/-! ### 1. Erratum Counterexample for the Printed Fourth Generator -/

/-- Counterexample showing that the verbatim printed fourth generator
`\varphi_4^{\mathrm{printed}} = -t x u_x + t y u + x y` (`Morozov_ncls_for_Euler_eq.tex`,
line 300) is not an infinitesimal contact symmetry of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)`:
on the global smooth solution `u(t, x, y) = x y`, its universal linearization evaluates to
`1 \neq 0` at `![0, 1, 1]`. -/
theorem printedSymPhi4_not_contactSymmetry :
    ∃ u : Spacetime → ℝ,
      IsMainEqSolutionOn Set.univ u ∧
      ContDiff ℝ ∞ u ∧
      linMainOp u (evalJet1 printedSymPhi4 u) ![0, 1, 1] = 1 ∧
      ¬ IsContactSymmetry printedSymPhi4 := by
  let u : Spacetime → ℝ := fun w ↦ w 1 * w 2
  have hu_inf : ContDiff ℝ ∞ u := (contDiff_coord 1).mul (contDiff_coord 2)
  have hdt_u : dt u = fun _ ↦ 0 := funext fun w ↦ by
    rw [dt_eq_pderiv, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord]
    norm_num
  have hdx_u : dx u = fun w ↦ w 2 := funext fun w ↦ by
    rw [dx_eq_pderiv, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord]
    norm_num
  have hdy_u : dy u = fun w ↦ w 1 := funext fun w ↦ by
    rw [dy_eq_pderiv, pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord]
    norm_num
  have hdxy_u : dxy u = fun _ ↦ 1 := funext fun w ↦ by
    rw [dxy_def, hdy_u, dx_eq_pderiv, pderiv_coord]; simp
  have hu_sol : IsMainEqSolutionOn Set.univ u := by
    refine isMainEqSolutionOn_iff.mpr
      ⟨isOpen_univ, (hu_inf.of_le (by simp)).contDiffOn, fun w _ ↦ ?_⟩
    rw [mainEqOp_def, hdt_u, dxy_def, jacobi_def, hdxy_u]
    simp [pderiv_const_fn]
  let q : Spacetime → ℝ := evalJet1 printedSymPhi4 u
  have hq_eq : q = fun w : Spacetime ↦
      -w 0 * w 1 * w 2 + w 0 * w 2 * (w 1 * w 2) + w 1 * w 2 := by
    ext w; dsimp only [q]
    rw [evalJet1_def, printedSymPhi4_def, jet1Lift_def, hdt_u, hdx_u, hdy_u]
    dsimp [u]
  have hdt_q : dt q = fun w ↦ -w 1 * w 2 + w 2 * (w 1 * w 2) := funext fun w ↦ by
    have hd01 := (diffAt_coord 0 w).fun_neg.fun_mul (diffAt_coord 1 w)
    have hd02 := (diffAt_coord 0 w).fun_mul (diffAt_coord 2 w)
    have hd12 := (diffAt_coord 1 w).fun_mul (diffAt_coord 2 w)
    rw [hq_eq, dt_eq_pderiv, pderiv_add ((hd01.fun_mul (diffAt_coord 2 w)).fun_add
        (hd02.fun_mul hd12)) hd12,
      pderiv_add (hd01.fun_mul (diffAt_coord 2 w)) (hd02.fun_mul hd12),
      pderiv_mul hd01 (diffAt_coord 2 w), pderiv_mul (diffAt_coord 0 w).fun_neg (diffAt_coord 1 w),
      pderiv_neg, pderiv_mul hd02 hd12, pderiv_mul (diffAt_coord 0 w) (diffAt_coord 2 w),
      pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
  have hdxy_dtq : dxy (dt q) ![0, 1, 1] = 1 := by
    have hdy_dtq : dy (dt q) = fun w ↦ -w 1 + 2 * w 1 * w 2 := funext fun w ↦ by
      have hd1 := (diffAt_coord 1 w).fun_neg.fun_mul (diffAt_coord 2 w)
      have hd2 := (diffAt_coord 2 w).fun_mul ((diffAt_coord 1 w).fun_mul (diffAt_coord 2 w))
      rw [hdt_q, dy_eq_pderiv, pderiv_add hd1 hd2,
        pderiv_mul (diffAt_coord 1 w).fun_neg (diffAt_coord 2 w), pderiv_neg,
        pderiv_mul (diffAt_coord 2 w) ((diffAt_coord 1 w).fun_mul (diffAt_coord 2 w)),
        pderiv_mul (diffAt_coord 1 w) (diffAt_coord 2 w), pderiv_coord, pderiv_coord]
      norm_num; ring
    rw [dxy_def, hdy_dtq, dx_eq_pderiv,
      pderiv_add (diffAt_coord 1 _).fun_neg
        (((differentiableAt_const (x := ![0, 1, 1]) (2 : ℝ)).fun_mul (diffAt_coord 1 _)).fun_mul
          (diffAt_coord 2 _)),
      pderiv_neg,
      pderiv_mul ((differentiableAt_const (x := ![0, 1, 1]) (2 : ℝ)).fun_mul (diffAt_coord 1 _))
        (diffAt_coord 2 _),
      pderiv_const_mul 2 (diffAt_coord 1 _), pderiv_coord, pderiv_coord]
    norm_num
  have hdxy_q : dxy q = fun w ↦ -w 0 + 2 * w 0 * w 2 + 1 := by
    have hdy_q : dy q = fun v ↦ -v 0 * v 1 + 2 * v 0 * v 1 * v 2 + v 1 := funext fun v ↦ by
      have hd01 := (diffAt_coord 0 v).fun_neg.fun_mul (diffAt_coord 1 v)
      have hd02 := (diffAt_coord 0 v).fun_mul (diffAt_coord 2 v)
      have hd12 := (diffAt_coord 1 v).fun_mul (diffAt_coord 2 v)
      rw [hq_eq, dy_eq_pderiv,
        pderiv_add ((hd01.fun_mul (diffAt_coord 2 v)).fun_add (hd02.fun_mul hd12)) hd12,
        pderiv_add (hd01.fun_mul (diffAt_coord 2 v)) (hd02.fun_mul hd12),
        pderiv_mul hd01 (diffAt_coord 2 v), pderiv_mul (diffAt_coord 0 v).fun_neg (diffAt_coord 1
        v),
        pderiv_neg, pderiv_mul hd02 hd12, pderiv_mul (diffAt_coord 0 v) (diffAt_coord 2 v),
        pderiv_mul (diffAt_coord 1 v) (diffAt_coord 2 v), pderiv_coord, pderiv_coord, pderiv_coord]
      norm_num; ring
    ext w
    have hd1 := (diffAt_coord 0 w).fun_neg.fun_mul (diffAt_coord 1 w)
    have hd2 := (((differentiableAt_const (x := w) (2 : ℝ)).fun_mul
      (diffAt_coord 0 w)).fun_mul (diffAt_coord 1 w)).fun_mul (diffAt_coord 2 w)
    rw [dxy_def, hdy_q, dx_eq_pderiv, pderiv_add (hd1.fun_add hd2) (diffAt_coord 1 w),
      pderiv_add hd1 hd2, pderiv_mul (diffAt_coord 0 w).fun_neg (diffAt_coord 1 w), pderiv_neg,
      pderiv_mul (((differentiableAt_const (x := w) (2 : ℝ)).fun_mul
        (diffAt_coord 0 w)).fun_mul (diffAt_coord 1 w)) (diffAt_coord 2 w),
      pderiv_mul ((differentiableAt_const (x := w) (2 : ℝ)).fun_mul (diffAt_coord 0 w))
        (diffAt_coord 1 w),
      pderiv_const_mul 2 (diffAt_coord 0 w), pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
  have hdx_dxy_q : dx (dxy q) ![0, 1, 1] = 0 := by
    have heq : (fun w : Spacetime ↦ -w 0 + 2 * w 0 * w 2 + 1) =
        fun w ↦ 1 + (-1 : ℝ) * w 0 + 0 * w 1 + (2 * w 0) * w 2 := by ext w; ring
    have hd_a := ((differentiableAt_const (x := ![0, 1, 1]) (1 : ℝ)).fun_add
      ((differentiableAt_const (x := ![0, 1, 1]) (-1 : ℝ)).fun_mul (diffAt_coord 0 _))).fun_add
      ((differentiableAt_const (x := ![0, 1, 1]) (0 : ℝ)).fun_mul (diffAt_coord 1 _))
    have hd_b := ((differentiableAt_const (x := ![0, 1, 1]) (2 : ℝ)).fun_mul
      (diffAt_coord 0 _)).fun_mul (diffAt_coord 2 _)
    rw [hdxy_q, heq, dx_eq_pderiv, pderiv_add hd_a hd_b,
      pderiv_add ((differentiableAt_const 1).fun_add ((differentiableAt_const (-1 : ℝ)).fun_mul
        (diffAt_coord 0 _))) ((differentiableAt_const (0 : ℝ)).fun_mul (diffAt_coord 1 _)),
      pderiv_add (differentiableAt_const 1) ((differentiableAt_const (-1 : ℝ)).fun_mul
        (diffAt_coord 0 _)),
      pderiv_const (1 : ℝ), pderiv_const_mul (-1 : ℝ) (diffAt_coord 0 _),
      pderiv_const_mul (0 : ℝ) (diffAt_coord 1 _),
      pderiv_mul ((differentiableAt_const (2 : ℝ)).fun_mul (diffAt_coord 0 _)) (diffAt_coord 2 _),
      pderiv_const_mul 2 (diffAt_coord 0 _), pderiv_coord, pderiv_coord, pderiv_coord]
    norm_num
  have hdy_dxy_q : dy (dxy q) ![0, 1, 1] = 0 := by
    have hd_a := (diffAt_coord 0 ![0, 1, 1]).fun_neg.fun_add
      (((differentiableAt_const (x := ![0, 1, 1]) (2 : ℝ)).fun_mul (diffAt_coord 0 _)).fun_mul
        (diffAt_coord 2 _))
    rw [hdxy_q, dy_eq_pderiv, pderiv_add hd_a (differentiableAt_const 1),
      pderiv_add (diffAt_coord 0 _).fun_neg
        (((differentiableAt_const (2 : ℝ)).fun_mul (diffAt_coord 0 _)).fun_mul
          (diffAt_coord 2 _)),
      pderiv_neg,
      pderiv_mul ((differentiableAt_const (2 : ℝ)).fun_mul (diffAt_coord 0 _)) (diffAt_coord 2 _),
      pderiv_const_mul 2 (diffAt_coord 0 _), pderiv_coord, pderiv_coord, pderiv_const (1 : ℝ)]
    norm_num
  have hlin1 : linMainOp u q ![0, 1, 1] = 1 := by
    rw [linMainOp_def, hdxy_dtq, jacobi_def, jacobi_def, hdxy_u, hdx_dxy_q, hdy_dxy_q]
    simp [pderiv_const_fn]
  refine ⟨u, hu_sol, hu_inf, hlin1, fun hSym ↦ ?_⟩
  have h0 := (isContactSymmetry_iff printedSymPhi4).mp hSym Set.univ u hu_sol ![0, 1, 1] (mem_univ
  _)
  rw [hlin1] at h0
  exact one_ne_zero h0

/-! ### 2. Sufficiency and Uniqueness of Generator Decompositions -/

/-- Any linear combination of `symPhi1`..`symPhi5` together with `symPhi6 A₁`, `symPhi7 A₂`, and
`symPhi8 A₃` for `C^4` parameter functions `A₁, A₂, A₃` defines an infinitesimal contact symmetry
of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)`. -/
theorem isContactSymmetry_of_eq_generators {Φ : Jet1 → ℝ}
    {c₁ c₂ c₃ c₄ c₅ : ℝ} {A₁ A₂ A₃ : ℝ → ℝ}
    (hA₁ : ContDiff ℝ 4 A₁) (hA₂ : ContDiff ℝ 4 A₂) (hA₃ : ContDiff ℝ 4 A₃)
    (hEq : ∀ ξ : Jet1, Φ ξ =
      c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
        symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ) :
    IsContactSymmetry Φ := by
  rw [isContactSymmetry_iff]
  intro U u hu z hz
  rcases isMainEqSolutionOn_iff.mp hu with ⟨hU, hu4, -⟩
  have hu4z : ContDiffAt ℝ 4 u z := hu4.contDiffAt (hU.mem_nhds hz)
  have hj1_cd : ContDiffAt ℝ 3 (jet1Lift u) z := contDiffAt_jet1Lift' hu4z
  have h1 : ContDiffAt ℝ 3 (evalJet1 symPhi1 u) z :=
    (((contDiffAt_jcoord 0 _).neg.mul (contDiffAt_jcoord 4 _)).sub
      (contDiffAt_jcoord 3 _)).comp z hj1_cd
  have h2 : ContDiffAt ℝ 3 (evalJet1 symPhi2 u) z :=
    ((contDiffAt_jcoord 4 _).neg).comp z hj1_cd
  have h3 : ContDiffAt ℝ 3 (evalJet1 symPhi3 u) z :=
    (((contDiffAt_jcoord 1 _).neg.mul (contDiffAt_jcoord 5 _)).add
      ((contDiffAt_jcoord 2 _).mul (contDiffAt_jcoord 6 _))).comp z hj1_cd
  have h4 : ContDiffAt ℝ 3 (evalJet1 symPhi4 u) z :=
    ((((((contDiffAt_jcoord 0 _).neg.mul (contDiffAt_jcoord 1 _)).mul
      (contDiffAt_jcoord 5 _)).add
      (((contDiffAt_jcoord 0 _).mul (contDiffAt_jcoord 2 _)).mul
        (contDiffAt_jcoord 6 _))).add
      ((contDiffAt_jcoord 1 _).mul (contDiffAt_jcoord 2 _)))).comp z hj1_cd
  have h5 : ContDiffAt ℝ 3 (evalJet1 symPhi5 u) z :=
    ((((contDiffAt_jcoord 1 _).neg.mul (contDiffAt_jcoord 5 _)).sub
      ((contDiffAt_jcoord 2 _).mul (contDiffAt_jcoord 6 _))).add
      (contDiffAt_const.mul (contDiffAt_jcoord 3 _))).comp z hj1_cd
  have h6 : ContDiffAt ℝ 3 (evalJet1 (symPhi6 A₁) u) z := by
    have heq6 : evalJet1 (symPhi6 A₁) u = fun w ↦ -A₁ (w 0) * dx u w + deriv A₁ (w 0) * w 2 := by
      ext w; rw [evalJet1_def, symPhi6_def, jet1Lift_def]; dsimp
    rw [heq6]
    have hA1_3 : ContDiffAt ℝ 3 (fun t ↦ -A₁ t) (z 0) :=
      ((hA₁.contDiffAt : ContDiffAt ℝ 4 A₁ (z 0)).of_le (by norm_num)).neg
    have hA1p_3 : ContDiffAt ℝ 3 (deriv A₁) (z 0) :=
      ((hA₁.contDiffAt : ContDiffAt ℝ 4 A₁ (z 0)).fderiv_right (m := 3)
        (by norm_num)).clm_apply contDiffAt_const
    exact ((hA1_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hu4z (by norm_num))).add
      ((hA1p_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 2 z))
  have h7 : ContDiffAt ℝ 3 (evalJet1 (symPhi7 A₂) u) z := by
    have heq7 : evalJet1 (symPhi7 A₂) u = fun w ↦ -A₂ (w 0) * dy u w - deriv A₂ (w 0) * w 1 := by
      ext w; rw [evalJet1_def, symPhi7_def, jet1Lift_def]; dsimp
    rw [heq7]
    have hA2_3 : ContDiffAt ℝ 3 (fun t ↦ -A₂ t) (z 0) :=
      ((hA₂.contDiffAt : ContDiffAt ℝ 4 A₂ (z 0)).of_le (by norm_num)).neg
    have hA2p_3 : ContDiffAt ℝ 3 (deriv A₂) (z 0) :=
      ((hA₂.contDiffAt : ContDiffAt ℝ 4 A₂ (z 0)).fderiv_right (m := 3)
        (by norm_num)).clm_apply contDiffAt_const
    exact ((hA2_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_pderiv hu4z (by norm_num))).sub
      ((hA2p_3.comp z (contDiffAt_coord 0 z)).mul (contDiffAt_coord 1 z))
  have h8 : ContDiffAt ℝ 3 (evalJet1 (symPhi8 A₃) u) z := by
    have heq8 : evalJet1 (symPhi8 A₃) u = fun w ↦ A₃ (w 0) := by
      ext w; rw [evalJet1_def, symPhi8_def, jet1Lift_def]; dsimp
    rw [heq8]
    exact ((hA₃.contDiffAt : ContDiffAt ℝ 4 A₃ (z 0)).of_le (by norm_num)).comp z
      (contDiffAt_coord 0 z)
  have hev : evalJet1 Φ u =ᶠ[𝓝 z] fun w ↦
      c₁ * evalJet1 symPhi1 u w + c₂ * evalJet1 symPhi2 u w + c₃ * evalJet1 symPhi3 u w +
        c₄ * evalJet1 symPhi4 u w + c₅ * evalJet1 symPhi5 u w +
        evalJet1 (symPhi6 A₁) u w + evalJet1 (symPhi7 A₂) u w +
        evalJet1 (symPhi8 A₃) u w := by
    filter_upwards with w
    simp only [evalJet1_def, hEq]
  have hs1 := (isContactSymmetry_iff _).mp isContactSymmetry_symPhi1 U u hu z hz
  have hs2 := (isContactSymmetry_iff _).mp isContactSymmetry_symPhi2 U u hu z hz
  have hs3 := (isContactSymmetry_iff _).mp isContactSymmetry_symPhi3 U u hu z hz
  have hs4 := (isContactSymmetry_iff _).mp isContactSymmetry_symPhi4 U u hu z hz
  have hs5 := (isContactSymmetry_iff _).mp isContactSymmetry_symPhi5 U u hu z hz
  have hs6 := (isContactSymmetry_iff _).mp (isContactSymmetry_symPhi6 hA₁) U u hu z hz
  have hs7 := (isContactSymmetry_iff _).mp (isContactSymmetry_symPhi7 hA₂) U u hu z hz
  have hs8 := (isContactSymmetry_iff _).mp (isContactSymmetry_symPhi8 A₃) U u hu z hz
  have hc1 := contDiffAt_const (c := c₁) |>.mul h1
  have hc2 := contDiffAt_const (c := c₂) |>.mul h2
  have hc3 := contDiffAt_const (c := c₃) |>.mul h3
  have hc4 := contDiffAt_const (c := c₄) |>.mul h4
  have hc5 := contDiffAt_const (c := c₅) |>.mul h5
  rw [linMainOp_congr_of_eventuallyEq hev,
    linMainOp_add ((((((hc1.add hc2).add hc3).add hc4).add hc5).add h6).add h7) h8,
    linMainOp_add (((((hc1.add hc2).add hc3).add hc4).add hc5).add h6) h7,
    linMainOp_add ((((hc1.add hc2).add hc3).add hc4).add hc5) h6,
    linMainOp_add (((hc1.add hc2).add hc3).add hc4) hc5,
    linMainOp_add ((hc1.add hc2).add hc3) hc4,
    linMainOp_add (hc1.add hc2) hc3,
    linMainOp_add hc1 hc2,
    linMainOp_const_mul h1, linMainOp_const_mul h2, linMainOp_const_mul h3,
    linMainOp_const_mul h4, linMainOp_const_mul h5,
    hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  ring

/-- Uniqueness (linear independence) of any decomposition of a function `\Phi : Jet1 → ℝ` into
`symPhi1`..`symPhi8`: all scalars `c₁..c₅` and coefficient functions `A₁, A₂, A₃` are uniquely
determined without any differentiability assumption. -/
theorem symPhi_decomposition_unique
    {c₁ c₂ c₃ c₄ c₅ c₁' c₂' c₃' c₄' c₅' : ℝ}
    {A₁ A₂ A₃ A₁' A₂' A₃' : ℝ → ℝ}
    (hEq : ∀ ξ : Jet1,
      c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
        symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ =
      c₁' * symPhi1 ξ + c₂' * symPhi2 ξ + c₃' * symPhi3 ξ + c₄' * symPhi4 ξ + c₅' * symPhi5 ξ +
        symPhi6 A₁' ξ + symPhi7 A₂' ξ + symPhi8 A₃' ξ) :
    c₁ = c₁' ∧ c₂ = c₂' ∧ c₃ = c₃' ∧ c₄ = c₄' ∧ c₅ = c₅' ∧
      A₁ = A₁' ∧ A₂ = A₂' ∧ A₃ = A₃' := by
  have hA3 : A₃ = A₃' := funext fun t ↦ by
    have h0 := hEq ![t, 0, 0, 0, 0, 0, 0]
    simpa [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def] using h0
  have hc2 : c₂ = c₂' := by
    have h0 := hEq ![0, 0, 0, 0, 1, 0, 0]
    have hA0 := congrFun hA3 0
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA0] at h0
    linarith
  have hc1 : c₁ = c₁' := by
    have h1 := hEq ![1, 0, 0, 0, 1, 0, 0]
    have hA1 := congrFun hA3 1
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA1, hc2] at h1
    linarith
  have hc5 : c₅ = c₅' := by
    have h0 := hEq ![0, 0, 0, 1, 0, 0, 0]
    have hA0 := congrFun hA3 0
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA0, hc1] at h0
    linarith
  have hA1 : A₁ = A₁' := funext fun t ↦ by
    have ht := hEq ![t, 0, 0, 0, 0, 1, 0]
    have hAt := congrFun hA3 t
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hAt] at ht
    linarith
  have hA2 : A₂ = A₂' := funext fun t ↦ by
    have ht := hEq ![t, 0, 0, 0, 0, 0, 1]
    have hAt := congrFun hA3 t
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hAt] at ht
    linarith
  have hc4 : c₄ = c₄' := by
    have h0 := hEq ![0, 1, 1, 0, 0, 0, 0]
    have hA0 := congrFun hA3 0
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA0, hA1, hA2] at h0
    linarith
  have hc3 : c₃ = c₃' := by
    have h0 := hEq ![0, 1, 0, 0, 0, 1, 0]
    have hA0 := congrFun hA3 0
    simp only [symPhi1_def, symPhi2_def, symPhi3_def, symPhi4_def, symPhi5_def, symPhi6_def,
      symPhi7_def, symPhi8_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hA0, hA1, hA2, hc5] at h0
    linarith
  exact ⟨hc1, hc2, hc3, hc4, hc5, hA1, hA2, hA3⟩


end EulerVorticity

end Papers.arxiv_2507_22578

end
