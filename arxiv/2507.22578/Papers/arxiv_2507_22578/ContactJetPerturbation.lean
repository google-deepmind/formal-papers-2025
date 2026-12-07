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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jet-Space Perturbation Calculus for Infinitesimal Contact Symmetries

This module develops the quadratic-base polynomial family `polyBase` and the master third-order
jet perturbation identity `linMainOp_polyBase_perturb_formula` used to classify infinitesimal
contact symmetries of `\mathcal{D}(u_t) = J(u, \mathcal{D}u)` (`arXiv:2507.22578v1`, lines
288–314).

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.polyBase`
* `Papers.arxiv_2507_22578.EulerVorticity.jet1Lift_polyBase_at`
* `Papers.arxiv_2507_22578.EulerVorticity.polyBase_pderiv_gamma0`
* `Papers.arxiv_2507_22578.EulerVorticity.linMainOp_polyBase_perturb_formula`

## Source correspondence

* Proposition 3 (`\varphi_1, \dots, \varphi_8` completeness) in `Morozov_ncls_for_Euler_eq.tex`
  (lines 288–314).

## Formalization Notes

* Line 300 of `Morozov_ncls_for_Euler_eq.tex` (`arXiv:2507.22578v1`) prints
  `\varphi_4 = -t x u_x + t y u + x y` (`printedSymPhi4`); the repaired generator
  `symPhi4` (`-t x u_x + t y u_y + x y`) is used in the complete classification below.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_22578

namespace EulerVorticity

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Local Jet Helpers and Polynomial Perturbation Calculus -/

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

theorem jet1_eq_of_jpderiv_eq_zero {F : Jet1 → ℝ} (hF : Differentiable ℝ F)
    {k : Fin 7} (hk : ∀ η, jpderiv k F η = 0) {ξ₁ ξ₂ : Jet1}
    (hdiff : ∀ j, j ≠ k → ξ₁ j = ξ₂ j) : F ξ₁ = F ξ₂ := by
  rw [eq_add_smul_update_zero hF k hk ξ₁, eq_add_smul_update_zero hF k hk ξ₂]
  congr 1
  ext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj, hdiff j hj]

theorem jet1_affine_along_coord {G : Jet1 → ℝ} (hG : Differentiable ℝ G) (k : Fin 7)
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

theorem real_eq_zero_of_ne_zero_dense {f : ℝ → ℝ} (hf : Continuous f)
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

theorem real_eq_affine_of_deriv_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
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

theorem pderiv_comp_jet1 {G : Jet1 → ℝ} {γ : Spacetime → Jet1} {w : Spacetime}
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

theorem pderiv_pderiv_comp_jet1 {G : Jet1 → ℝ} {γ : Spacetime → Jet1} {z : Spacetime}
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

theorem pderiv_pderiv_pderiv_comp_jet1_sub {Φ : Jet1 → ℝ} {γ₁ γ₀ : Spacetime → Jet1}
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
      (by norm_num)).differentiableAt (by norm_num)).comp z
      (hγ₁.contDiffAt.differentiableAt (by norm_num))
  have hd_kl0 : ∀ k l, DifferentiableAt ℝ (fun w ↦ jpderiv l (jpderiv k Φ) (γ₀ w)) z := fun k l ↦
    ((contDiffAt_jpderiv (contDiffAt_jpderiv hΦ (m := 3) (by norm_num)) (m := 2)
      (by norm_num)).differentiableAt (by norm_num)).comp z
      (hγ₀.contDiffAt.differentiableAt (by norm_num))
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
      (by norm_num)) (hγ₁.contDiffAt.of_le (by norm_num)) (hγ₀.contDiffAt.of_le (by norm_num))
      (hd_ab k) h0 (h1 i),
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

/-! ### 3. Polynomial & Exponential Solution Families for Completeness -/

section ClassificationProof

/-- Quadratic polynomial solution family `u(w)` of `\mathcal{D}(u) = c` prescribed with 1-jet
`ξ` at `(ξ 0, ξ 1, ξ 2)` and second-order coefficients `(c, a_yy, a_ty)`. -/
def polyBase (ξ : Jet1) (c a_yy a_ty : ℝ) (w : Spacetime) : ℝ :=
  ξ 3 + ξ 4 * (w 0 - ξ 0) + ξ 5 * (w 1 - ξ 1) + ξ 6 * (w 2 - ξ 2) +
    c * (w 1 - ξ 1) * (w 2 - ξ 2) + (a_yy / 2) * (w 2 - ξ 2) ^ 2 +
    a_ty * (w 0 - ξ 0) * (w 2 - ξ 2)

theorem polyBase_def (ξ : Jet1) (c a_yy a_ty : ℝ) (w : Spacetime) :
    polyBase ξ c a_yy a_ty w =
      ξ 3 + ξ 4 * (w 0 - ξ 0) + ξ 5 * (w 1 - ξ 1) + ξ 6 * (w 2 - ξ 2) +
        c * (w 1 - ξ 1) * (w 2 - ξ 2) + (a_yy / 2) * (w 2 - ξ 2) ^ 2 +
        a_ty * (w 0 - ξ 0) * (w 2 - ξ 2) := rfl

private lemma contDiff_polyBase (ξ : Jet1) (c a_yy a_ty : ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (polyBase ξ c a_yy a_ty) := by
  unfold polyBase; fun_prop

theorem pderiv_polyBase (ξ : Jet1) (c a_yy a_ty : ℝ) :
    dt (polyBase ξ c a_yy a_ty) = (fun w ↦ ξ 4 + a_ty * (w 2 - ξ 2)) ∧
      dx (polyBase ξ c a_yy a_ty) = (fun w ↦ ξ 5 + c * (w 2 - ξ 2)) ∧
      dy (polyBase ξ c a_yy a_ty) =
        (fun w ↦ ξ 6 + c * (w 1 - ξ 1) + a_ty * (w 0 - ξ 0) + a_yy * (w 2 - ξ 2)) := by
  have hp_all : ∀ (w : Spacetime) (i : Fin 3),
      pderiv i (polyBase ξ c a_yy a_ty) w =
        ξ 4 * (if (0 : Fin 3) = i then 1 else 0) +
        ξ 5 * (if (1 : Fin 3) = i then 1 else 0) +
        ξ 6 * (if (2 : Fin 3) = i then 1 else 0) +
        c * ((if (1 : Fin 3) = i then 1 else 0) * (w 2 - ξ 2) +
          (w 1 - ξ 1) * (if (2 : Fin 3) = i then 1 else 0)) +
        a_yy * ((w 2 - ξ 2) * (if (2 : Fin 3) = i then 1 else 0)) +
        a_ty * ((if (0 : Fin 3) = i then 1 else 0) * (w 2 - ξ 2) +
          (w 0 - ξ 0) * (if (2 : Fin 3) = i then 1 else 0)) := fun w i ↦ by
    have hd0 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 0 - ξ 0) w :=
      (diffAt_coord 0 w).fun_sub (differentiableAt_const (x := w) _)
    have hd1 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 1 - ξ 1) w :=
      (diffAt_coord 1 w).fun_sub (differentiableAt_const (x := w) _)
    have hd2 : DifferentiableAt ℝ (fun v : Spacetime ↦ v 2 - ξ 2) w :=
      (diffAt_coord 2 w).fun_sub (differentiableAt_const (x := w) _)
    have hp_sub : ∀ (r : ℝ) (k : Fin 3), pderiv i (fun v : Spacetime ↦ v k - r) w =
        if k = i then 1 else 0 := fun r k ↦ by
      rw [pderiv_sub (diffAt_coord k w) (differentiableAt_const _), pderiv_coord, pderiv_const,
        sub_zero]
    let f0 : Spacetime → ℝ := fun v ↦ ξ 3 + ξ 4 * (v 0 - ξ 0) + ξ 5 * (v 1 - ξ 1) + ξ 6 * (v 2 - ξ
    2)
    let f1 : Spacetime → ℝ := fun v ↦ c * (v 1 - ξ 1) * (v 2 - ξ 2)
    let f2 : Spacetime → ℝ := fun v ↦ (a_yy / 2) * ((v 2 - ξ 2) * (v 2 - ξ 2))
    let f3 : Spacetime → ℝ := fun v ↦ a_ty * (v 0 - ξ 0) * (v 2 - ξ 2)
    have ht0 : DifferentiableAt ℝ (fun v ↦ ξ 4 * (v 0 - ξ 0)) w :=
      (differentiableAt_const (x := w) (ξ 4)).fun_mul hd0
    have ht1 : DifferentiableAt ℝ (fun v ↦ ξ 5 * (v 1 - ξ 1)) w :=
      (differentiableAt_const (x := w) (ξ 5)).fun_mul hd1
    have ht2 : DifferentiableAt ℝ (fun v ↦ ξ 6 * (v 2 - ξ 2)) w :=
      (differentiableAt_const (x := w) (ξ 6)).fun_mul hd2
    have hda := (differentiableAt_const (x := w) (ξ 3)).fun_add ht0
    have hdb := hda.fun_add ht1
    have hdf0 : DifferentiableAt ℝ f0 w := hdb.fun_add ht2
    have hdf1 : DifferentiableAt ℝ f1 w :=
      ((differentiableAt_const (x := w) c).fun_mul hd1).fun_mul hd2
    have hdf2 : DifferentiableAt ℝ f2 w :=
      (differentiableAt_const (x := w) (a_yy / 2)).fun_mul (hd2.fun_mul hd2)
    have hdf3 : DifferentiableAt ℝ f3 w :=
      ((differentiableAt_const (x := w) a_ty).fun_mul hd0).fun_mul hd2
    have hf0_p : pderiv i f0 w =
        ξ 4 * (if (0 : Fin 3) = i then 1 else 0) +
        ξ 5 * (if (1 : Fin 3) = i then 1 else 0) +
        ξ 6 * (if (2 : Fin 3) = i then 1 else 0) := by
      rw [show f0 = fun v ↦ ((ξ 3 + ξ 4 * (v 0 - ξ 0)) + ξ 5 * (v 1 - ξ 1)) +
          ξ 6 * (v 2 - ξ 2) from rfl,
        pderiv_add hdb ht2, pderiv_add hda ht1, pderiv_add (differentiableAt_const (ξ 3)) ht0,
        pderiv_const, pderiv_const_mul (ξ 4) hd0, pderiv_const_mul (ξ 5) hd1,
        pderiv_const_mul (ξ 6) hd2, hp_sub (ξ 0) 0, hp_sub (ξ 1) 1, hp_sub (ξ 2) 2]
      simp only [eq_comm, zero_add]
    have hf1_p : pderiv i f1 w = c * ((if (1 : Fin 3) = i then 1 else 0) * (w 2 - ξ 2) +
        (w 1 - ξ 1) * (if (2 : Fin 3) = i then 1 else 0)) := by
      rw [show f1 = fun v ↦ (c * (v 1 - ξ 1)) * (v 2 - ξ 2) from rfl,
        pderiv_mul ((differentiableAt_const c).fun_mul hd1) hd2, pderiv_const_mul c hd1,
        hp_sub (ξ 1) 1, hp_sub (ξ 2) 2]
      simp only [eq_comm]; ring
    have hf2_p : pderiv i f2 w = a_yy * ((w 2 - ξ 2) * (if (2 : Fin 3) = i then 1 else 0)) := by
      rw [show f2 = fun v ↦ (a_yy / 2) * ((v 2 - ξ 2) * (v 2 - ξ 2)) from rfl,
        pderiv_const_mul (a_yy / 2) (hd2.fun_mul hd2), pderiv_mul hd2 hd2, hp_sub (ξ 2) 2]
      simp only [eq_comm]; ring
    have hf3_p : pderiv i f3 w = a_ty * ((if (0 : Fin 3) = i then 1 else 0) * (w 2 - ξ 2) +
        (w 0 - ξ 0) * (if (2 : Fin 3) = i then 1 else 0)) := by
      rw [show f3 = fun v ↦ (a_ty * (v 0 - ξ 0)) * (v 2 - ξ 2) from rfl,
        pderiv_mul ((differentiableAt_const a_ty).fun_mul hd0) hd2, pderiv_const_mul a_ty hd0,
        hp_sub (ξ 0) 0, hp_sub (ξ 2) 2]
      simp only [eq_comm]; ring
    have heq_pb : polyBase ξ c a_yy a_ty = fun v ↦ ((f0 v + f1 v) + f2 v) + f3 v := by
      ext v; simp only [polyBase, f0, f1, f2, f3]; ring
    rw [heq_pb, pderiv_add ((hdf0.fun_add hdf1).fun_add hdf2) hdf3,
      pderiv_add (hdf0.fun_add hdf1) hdf2, pderiv_add hdf0 hdf1,
      hf0_p, hf1_p, hf2_p, hf3_p]
  refine ⟨?_, ?_, ?_⟩
  · ext w; rw [dt_eq_pderiv, hp_all]; norm_num
  · ext w; rw [dx_eq_pderiv, hp_all]; norm_num
  · ext w; rw [dy_eq_pderiv, hp_all]; norm_num; ring

theorem dxy_polyBase (ξ : Jet1) (c a_yy a_ty : ℝ) (w : Spacetime) :
    dxy (polyBase ξ c a_yy a_ty) w = c := by
  have heq : dy (polyBase ξ c a_yy a_ty) = fun v : Spacetime ↦
      (ξ 6 - c * ξ 1 - a_ty * ξ 0 - a_yy * ξ 2) + a_ty * v 0 + c * v 1 + a_yy * v 2 := by
    ext v; rw [(pderiv_polyBase ξ c a_yy a_ty).2.2]; ring
  rw [dxy_def, heq, dx_eq_pderiv, pderiv_affine3]; norm_num

private lemma isMainEqSolutionOn_of_dxy_const {u : Spacetime → ℝ} (c : ℝ)
    (hu : ContDiff ℝ 4 u) (hdxy : ∀ w, dxy u w = c) :
    IsMainEqSolutionOn Set.univ u := by
  refine isMainEqSolutionOn_iff.mpr ⟨isOpen_univ, hu.contDiffOn, fun w _ ↦ ?_⟩
  have hdt_dxy : dxy (dt u) w = 0 := by
    rw [← dt_dxy_eq_dxy_dt (hu.contDiffAt.of_le (by norm_num)),
      show dxy u = fun _ ↦ c from funext hdxy, dt_eq_pderiv, pderiv_const c]
  rw [mainEqOp_def, hdt_dxy, jacobi_def, show dxy u = fun _ ↦ c from funext hdxy]
  simp [pderiv_const_fn]

theorem jet1Lift_polyBase_at (ξ : Jet1) (c a_yy a_ty : ℝ) :
    jet1Lift (polyBase ξ c a_yy a_ty) ![ξ 0, ξ 1, ξ 2] = ξ := by
  rcases pderiv_polyBase ξ c a_yy a_ty with ⟨hdt, hdx, hdy⟩
  ext k
  fin_cases k <;> simp [polyBase, hdt, hdx, hdy]

private lemma dxy_zero_of_mul_vanish_ord1 {f g : Spacetime → ℝ} {z : Spacetime}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hf0 : f z = 0) (hg0 : g z = 0) (hgx : dx g z = 0) (hgy : dy g z = 0) :
    dxy (fun w ↦ f w * g w) z = 0 := by
  rw [dxy_mul hf hg, hf0, hg0, hgx, hgy]; ring

theorem polyBase_pderiv_gamma0 (ξ : Jet1) (c a_yy a_ty : ℝ) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let γ₀ : Spacetime → Jet1 := jet1Lift (polyBase ξ c a_yy a_ty)
    (∀ k : Fin 7, pderiv 1 (fun w ↦ γ₀ w k) z₀ = ![0, 1, 0, ξ 5, 0, 0, c] k) ∧
    (∀ k : Fin 7, pderiv 2 (fun w ↦ γ₀ w k) z₀ = ![0, 0, 1, ξ 6, a_ty, c, a_yy] k) := by
  intro z₀ γ₀
  rcases pderiv_polyBase ξ c a_yy a_ty with ⟨hdt, hdx, hdy⟩
  have hdt_aff : dt (polyBase ξ c a_yy a_ty) = fun w ↦ (ξ 4 - a_ty * ξ 2) + 0 * w 0 +
      0 * w 1 + a_ty * w 2 := by ext w; rw [hdt]; ring
  have hdx_aff : dx (polyBase ξ c a_yy a_ty) = fun w ↦ (ξ 5 - c * ξ 2) + 0 * w 0 +
      0 * w 1 + c * w 2 := by ext w; rw [hdx]; ring
  have hdy_aff : dy (polyBase ξ c a_yy a_ty) = fun w ↦
      (ξ 6 - c * ξ 1 - a_ty * ξ 0 - a_yy * ξ 2) + a_ty * w 0 + c * w 1 + a_yy * w 2 := by
    ext w; rw [hdy]; ring
  have h12 : ∀ j ∈ ({1, 2} : Finset (Fin 3)), ∀ k : Fin 7, pderiv j (fun w ↦ γ₀ w k) z₀ =
      if j = 1 then ![0, 1, 0, ξ 5, 0, 0, c] k else ![0, 0, 1, ξ 6, a_ty, c, a_yy] k := by
    intro j hj k
    fin_cases hj <;> fin_cases k <;> simp only [Fin.reduceEq, ↓reduceIte]
    · change pderiv 1 (fun w : Spacetime ↦ w 0) z₀ = 0; simp [pderiv_coord]
    · change pderiv 1 (fun w : Spacetime ↦ w 1) z₀ = 1; simp [pderiv_coord]
    · change pderiv 1 (fun w : Spacetime ↦ w 2) z₀ = 0; simp [pderiv_coord]
    · change dx (polyBase ξ c a_yy a_ty) z₀ = ξ 5; simp [hdx, z₀]
    · change pderiv 1 (dt (polyBase ξ c a_yy a_ty)) z₀ = 0; rw [hdt_aff, pderiv_affine3]; norm_num
    · change pderiv 1 (dx (polyBase ξ c a_yy a_ty)) z₀ = 0; rw [hdx_aff, pderiv_affine3]; norm_num
    · change pderiv 1 (dy (polyBase ξ c a_yy a_ty)) z₀ = c; rw [hdy_aff, pderiv_affine3]; norm_num
    · change pderiv 2 (fun w : Spacetime ↦ w 0) z₀ = 0; simp [pderiv_coord]
    · change pderiv 2 (fun w : Spacetime ↦ w 1) z₀ = 0; simp [pderiv_coord]
    · change pderiv 2 (fun w : Spacetime ↦ w 2) z₀ = 1; simp [pderiv_coord]
    · change dy (polyBase ξ c a_yy a_ty) z₀ = ξ 6; simp [hdy, z₀]
    · change pderiv 2 (dt (polyBase ξ c a_yy a_ty)) z₀ = a_ty
      rw [hdt_aff, pderiv_affine3]; norm_num
    · change pderiv 2 (dx (polyBase ξ c a_yy a_ty)) z₀ = c; rw [hdx_aff, pderiv_affine3]; norm_num
    · change pderiv 2 (dy (polyBase ξ c a_yy a_ty)) z₀ = a_yy
      rw [hdy_aff, pderiv_affine3]; norm_num
  exact ⟨fun k ↦ by simpa using h12 1 (by simp) k, fun k ↦ by simpa using h12 2 (by simp) k⟩

private lemma polyBase_dt_gamma0 (ξ : Jet1) (c a_yy a_ty : ℝ) (k : Fin 7) :
    dt (fun v ↦ jet1Lift (polyBase ξ c a_yy a_ty) v k) =
      ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun v ↦ ξ 4 + a_ty * (v 2 - ξ 2),
        fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ a_ty] k := by
  rcases pderiv_polyBase ξ c a_yy a_ty with ⟨hdt0, hdx0, hdy0⟩
  ext w; fin_cases k
  · change pderiv 0 (fun v : Spacetime ↦ v 0) w = 1; simp [pderiv_coord]
  · change pderiv 0 (fun v : Spacetime ↦ v 1) w = 0; simp [pderiv_coord]
  · change pderiv 0 (fun v : Spacetime ↦ v 2) w = 0; simp [pderiv_coord]
  · change dt (polyBase ξ c a_yy a_ty) w = ξ 4 + a_ty * (w 2 - ξ 2); rw [hdt0]
  · change pderiv 0 (dt (polyBase ξ c a_yy a_ty)) w = 0
    rw [hdt0, show (fun v : Spacetime ↦ ξ 4 + a_ty * (v 2 - ξ 2)) = fun v ↦
      (ξ 4 - a_ty * ξ 2) + 0 * v 0 + 0 * v 1 + a_ty * v 2 by ext v; ring, pderiv_affine3]
    norm_num
  · change pderiv 0 (dx (polyBase ξ c a_yy a_ty)) w = 0
    rw [hdx0, show (fun v : Spacetime ↦ ξ 5 + c * (v 2 - ξ 2)) = fun v ↦
      (ξ 5 - c * ξ 2) + 0 * v 0 + 0 * v 1 + c * v 2 by ext v; ring, pderiv_affine3]
    norm_num
  · change pderiv 0 (dy (polyBase ξ c a_yy a_ty)) w = a_ty
    rw [hdy0, show (fun v : Spacetime ↦ ξ 6 + c * (v 1 - ξ 1) + a_ty * (v 0 - ξ 0) +
        a_yy * (v 2 - ξ 2)) = fun v ↦ (ξ 6 - c * ξ 1 - a_ty * ξ 0 - a_yy * ξ 2) +
        a_ty * v 0 + c * v 1 + a_yy * v 2 by ext v; ring, pderiv_affine3]
    norm_num

private lemma dxy_dt_polyBase_sum_zero {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (ξ : Jet1) (c a_yy a_ty : ℝ) {u1 : Spacetime → ℝ} (hu1 : ContDiff ℝ 5 u1)
    (h0_γ : jet1Lift u1 ![ξ 0, ξ 1, ξ 2] = jet1Lift (polyBase ξ c a_yy a_ty) ![ξ 0, ξ 1, ξ 2])
    (h_p1_sub : ∀ j k, pderiv j (fun w ↦ jet1Lift u1 w k) ![ξ 0, ξ 1, ξ 2] =
      pderiv j (fun w ↦ jet1Lift (polyBase ξ c a_yy a_ty) w k) ![ξ 0, ξ 1, ξ 2])
    (h_dxy_sub : ∀ k, dxy (fun w ↦ jet1Lift u1 w k) ![ξ 0, ξ 1, ξ 2] =
      dxy (fun w ↦ jet1Lift (polyBase ξ c a_yy a_ty) w k) ![ξ 0, ξ 1, ξ 2]) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let γ₀ := jet1Lift (polyBase ξ c a_yy a_ty)
    let γ₁ := jet1Lift u1
    dxy (fun w ↦ ∑ k : Fin 7, dt (fun v ↦ γ₀ v k) w *
      (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) z₀ = 0 := by
  intro z₀ γ₀ γ₁
  have hγ₀_cd : ContDiff ℝ 4 γ₀ :=
    contDiff_jet1Lift' (contDiff_polyBase ξ c a_yy a_ty (n := 5))
  have hγ₁_cd : ContDiff ℝ 4 γ₁ := contDiff_jet1Lift' hu1
  have hd_diff : ∀ k : Fin 7, ContDiffAt ℝ 2
      (fun w ↦ jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w)) z₀ := fun k ↦
    (((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt.comp z₀
      (hγ₁_cd.contDiffAt.of_le (by norm_num))).sub
    (((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt.comp z₀
      (hγ₀_cd.contDiffAt.of_le (by norm_num)))
  have hterm_cd : ∀ k : Fin 7, ContDiffAt ℝ 2
      (fun w ↦ dt (fun v ↦ γ₀ v k) w * (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) z₀ := fun k ↦
    ((contDiffAt_pderiv ((contDiff_jcoord k).comp hγ₀_cd).contDiffAt (m := 3) (by norm_num)).of_le
      (by norm_num)).mul (hd_diff k)
  have hdxy_diff : ∀ k : Fin 7, dxy (fun w ↦ jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w)) z₀ = 0 :=
    fun k ↦ dxy_comp_jet1_diff_zero
      (((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt)
      (hγ₁_cd.contDiffAt.of_le (by norm_num)) (hγ₀_cd.contDiffAt.of_le (by norm_num))
      h0_γ h_p1_sub h_dxy_sub
  have hterm_zero : ∀ k : Fin 7, dxy (fun w ↦ dt (fun v ↦ γ₀ v k) w *
      (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) z₀ = 0 := by
    intro k
    have h_eq : (fun w ↦ dt (fun v ↦ γ₀ v k) w * (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) =
        fun w ↦ ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun v ↦ ξ 4 + a_ty * (v 2 - ξ 2),
          fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ a_ty] k w *
          (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w)) := by
      ext w; rw [polyBase_dt_gamma0 ξ c a_yy a_ty k]
    rw [h_eq]
    fin_cases k <;> dsimp
    · simpa only [one_mul] using hdxy_diff 0
    · simp only [zero_mul]; exact dxy_fun_zero z₀
    · simp only [zero_mul]; exact dxy_fun_zero z₀
    · have hsplit : (fun w ↦ (ξ 4 + a_ty * (w 2 - ξ 2)) *
          (jpderiv 3 Φ (γ₁ w) - jpderiv 3 Φ (γ₀ w))) = fun w ↦
          ξ 4 * (jpderiv 3 Φ (γ₁ w) - jpderiv 3 Φ (γ₀ w)) +
          (a_ty * (w 2 - ξ 2)) * (jpderiv 3 Φ (γ₁ w) - jpderiv 3 Φ (γ₀ w)) := by
        ext w; ring
      rw [hsplit, dxy_add (contDiffAt_const.mul (hd_diff 3))
        ((contDiffAt_const.mul ((contDiffAt_coord 2 z₀).sub contDiffAt_const)).mul (hd_diff 3)),
        dxy_const_mul (ξ 4) (hd_diff 3), hdxy_diff 3, mul_zero, zero_add]
      refine dxy_zero_of_mul_vanish_ord1
        (contDiffAt_const.mul ((contDiffAt_coord 2 z₀).sub contDiffAt_const))
        (hd_diff 3) (by simp [z₀])
        (by dsimp only [γ₁, γ₀, z₀]; rw [h0_γ, sub_self]) ?_ ?_
      · change pderiv 1 (fun w ↦ ((jpderiv 3 Φ) ∘ γ₁) w - ((jpderiv 3 Φ) ∘ γ₀) w) z₀ = 0
        rw [pderiv_sub
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt
            (by norm_num) |>.comp z₀
            (hγ₁_cd.contDiffAt.differentiableAt (by norm_num)))
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt
            (by norm_num) |>.comp z₀
            (hγ₀_cd.contDiffAt.differentiableAt (by norm_num)))]
        have hp := pderiv_comp_jet1_sub (G := jpderiv 3 Φ)
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt (by norm_num))
          (hγ₁_cd.contDiffAt.differentiableAt (by norm_num))
          (hγ₀_cd.contDiffAt.differentiableAt (by norm_num)) h0_γ (h_p1_sub 1)
        rw [hp, sub_self]
      · change pderiv 2 (fun w ↦ ((jpderiv 3 Φ) ∘ γ₁) w - ((jpderiv 3 Φ) ∘ γ₀) w) z₀ = 0
        rw [pderiv_sub
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt
            (by norm_num) |>.comp z₀
            (hγ₁_cd.contDiffAt.differentiableAt (by norm_num)))
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt
            (by norm_num) |>.comp z₀
            (hγ₀_cd.contDiffAt.differentiableAt (by norm_num)))]
        have hp := pderiv_comp_jet1_sub (G := jpderiv 3 Φ)
          ((contDiffAt_jpderiv hΦ.contDiffAt (m := 3) (by norm_num)).differentiableAt (by norm_num))
          (hγ₁_cd.contDiffAt.differentiableAt (by norm_num))
          (hγ₀_cd.contDiffAt.differentiableAt (by norm_num)) h0_γ (h_p1_sub 2)
        rw [hp, sub_self]
    · simp only [zero_mul]; exact dxy_fun_zero z₀
    · simp only [zero_mul]; exact dxy_fun_zero z₀
    · rw [dxy_const_mul a_ty (hd_diff 6), hdxy_diff 6, mul_zero]
  rw [dxy_sum_univ hterm_cd]
  exact Finset.sum_eq_zero fun k _ ↦ hterm_zero k

private lemma contDiffAt_sum_univ {F : Fin 7 → Spacetime → ℝ} {z : Spacetime} {n : ℕ∞ω}
    (hF : ∀ k, ContDiffAt ℝ n (F k) z) :
    ContDiffAt ℝ n (fun w ↦ ∑ k : Fin 7, F k w) z := by
  have haux : ∀ s : Finset (Fin 7), ContDiffAt ℝ n (fun w ↦ ∑ k ∈ s, F k w) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contDiffAt_const
    | @insert k s hks ih =>
      have heq : (fun w ↦ ∑ m ∈ insert k s, F m w) = fun w ↦ F k w + ∑ m ∈ s, F m w := by
        ext w; rw [Finset.sum_insert hks]
      exact heq ▸ (hF k).add ih
  exact haux Finset.univ

private lemma jet1_perturb_jet_contact {u0 h : Spacetime → ℝ} (hu0 : ContDiff ℝ 5 u0)
    (hh : ContDiff ℝ 5 h) (z₀ : Spacetime)
    (hdxy_h : ∀ w, dxy h w = 0)
    (hh0 : h z₀ = 0)
    (hh1 : ∀ i : Fin 3, pderiv i h z₀ = 0)
    (hh2 : ∀ a b : Fin 3, pderiv a (pderiv b h) z₀ = 0) :
    let u1 : Spacetime → ℝ := fun w ↦ u0 w + h w
    let γ₀ := jet1Lift u0
    let γ₁ := jet1Lift u1
    γ₁ z₀ = γ₀ z₀ ∧
    (∀ j k, pderiv j (fun w ↦ γ₁ w k) z₀ = pderiv j (fun w ↦ γ₀ w k) z₀) ∧
    (∀ k, dxy (fun w ↦ γ₁ w k) z₀ = dxy (fun w ↦ γ₀ w k) z₀) ∧
    (∀ w k, dt (fun v ↦ γ₁ v k) w =
      dt (fun v ↦ γ₀ v k) w + ![0, 0, 0, dt h w, dt (dt h) w, dt (dx h) w, dt (dy h) w] k) := by
  intro u1 γ₀ γ₁
  have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift' hu0
  have h0_γ : γ₁ z₀ = γ₀ z₀ := by
    have hu0d : DifferentiableAt ℝ u0 z₀ := hu0.contDiffAt.differentiableAt (by norm_num)
    have hhd : DifferentiableAt ℝ h z₀ := hh.contDiffAt.differentiableAt (by norm_num)
    ext k; fin_cases k
    · rfl
    · rfl
    · rfl
    · change u0 z₀ + h z₀ = u0 z₀; rw [hh0, add_zero]
    · change pderiv 0 (fun w ↦ u0 w + h w) z₀ = pderiv 0 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 0, add_zero]
    · change pderiv 1 (fun w ↦ u0 w + h w) z₀ = pderiv 1 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 1, add_zero]
    · change pderiv 2 (fun w ↦ u0 w + h w) z₀ = pderiv 2 u0 z₀
      rw [pderiv_add hu0d hhd, hh1 2, add_zero]
  have hγ_add_eq : ∀ k : Fin 7,
      (fun w ↦ γ₁ w k) = fun w ↦ γ₀ w k + ![0, 0, 0, h w, dt h w, dx h w, dy h w] k := by
    intro k; ext w
    have hu0d : DifferentiableAt ℝ u0 w := hu0.contDiffAt.differentiableAt (by norm_num)
    have hhd : DifferentiableAt ℝ h w := hh.contDiffAt.differentiableAt (by norm_num)
    fin_cases k
    · change w 0 = w 0 + 0; ring
    · change w 1 = w 1 + 0; ring
    · change w 2 = w 2 + 0; ring
    · rfl
    · change pderiv 0 (fun v ↦ u0 v + h v) w = pderiv 0 u0 w + dt h w
      rw [pderiv_add hu0d hhd]
    · change pderiv 1 (fun v ↦ u0 v + h v) w = pderiv 1 u0 w + dx h w
      rw [pderiv_add hu0d hhd]
    · change pderiv 2 (fun v ↦ u0 v + h v) w = pderiv 2 u0 w + dy h w
      rw [pderiv_add hu0d hhd]
  have hdk_diff : ∀ (k : Fin 7) (w : Spacetime),
      DifferentiableAt ℝ (fun v ↦ ![0, 0, 0, h v, dt h v, dx h v, dy h v] k) w := fun k w ↦ by
    fin_cases k
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact hh.contDiffAt.differentiableAt (by norm_num)
    · exact diffAt_pderiv 0 hh.contDiffAt (by norm_num)
    · exact diffAt_pderiv 1 hh.contDiffAt (by norm_num)
    · exact diffAt_pderiv 2 hh.contDiffAt (by norm_num)
  have h_p1_sub : ∀ j k, pderiv j (fun w ↦ γ₁ w k) z₀ = pderiv j (fun w ↦ γ₀ w k) z₀ := by
    intro j k
    have hk0 : DifferentiableAt ℝ (fun w ↦ γ₀ w k) z₀ :=
      ((contDiff_jcoord k).comp hγ₀_cd).contDiffAt.differentiableAt (by norm_num)
    have hpk0 : pderiv j (fun w ↦ ![0, 0, 0, h w, dt h w, dx h w, dy h w] k) z₀ = 0 := by
      fin_cases k
      · exact pderiv_const 0
      · exact pderiv_const 0
      · exact pderiv_const 0
      · exact hh1 j
      · exact hh2 j 0
      · exact hh2 j 1
      · exact hh2 j 2
    rw [hγ_add_eq k, pderiv_add hk0 (hdk_diff k z₀), hpk0, add_zero]
  have h_dxy_sub : ∀ k, dxy (fun w ↦ γ₁ w k) z₀ = dxy (fun w ↦ γ₀ w k) z₀ := by
    intro k
    have hk0 : ContDiffAt ℝ 2 (fun w ↦ γ₀ w k) z₀ :=
      (((contDiff_jcoord k).comp hγ₀_cd).contDiffAt).of_le (by norm_num)
    have hdk : ContDiffAt ℝ 2 (fun w ↦ ![0, 0, 0, h w, dt h w, dx h w, dy h w] k) z₀ := by
      fin_cases k
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact hh.contDiffAt.of_le (by norm_num)
      · exact contDiffAt_pderiv hh.contDiffAt (by norm_num)
      · exact contDiffAt_pderiv hh.contDiffAt (by norm_num)
      · exact contDiffAt_pderiv hh.contDiffAt (by norm_num)
    have hdxypk0 : dxy (fun w ↦ ![0, 0, 0, h w, dt h w, dx h w, dy h w] k) z₀ = 0 := by
      fin_cases k <;> dsimp
      · exact dxy_zero_fn z₀
      · exact dxy_zero_fn z₀
      · exact dxy_zero_fn z₀
      · exact hdxy_h z₀
      · rw [← dt_dxy_eq_dxy_dt (hh.contDiffAt.of_le (by norm_num)),
          show dxy h = fun _ ↦ 0 from funext hdxy_h, dt_eq_pderiv, pderiv_const (0 : ℝ)]
      · rw [← dx_dxy_eq_dxy_dx (hh.contDiffAt.of_le (by norm_num)),
          show dxy h = fun _ ↦ 0 from funext hdxy_h, dx_eq_pderiv, pderiv_const (0 : ℝ)]
      · rw [← dy_dxy_eq_dxy_dy (hh.contDiffAt.of_le (by norm_num)),
          show dxy h = fun _ ↦ 0 from funext hdxy_h, dy_eq_pderiv, pderiv_const (0 : ℝ)]
    rw [hγ_add_eq k, dxy_add hk0 hdk, hdxypk0, add_zero]
  have hk_dt : ∀ w (k : Fin 7), dt (fun v ↦ γ₁ v k) w =
      dt (fun v ↦ γ₀ v k) w + ![0, 0, 0, dt h w, dt (dt h) w, dt (dx h) w, dt (dy h) w] k := by
    intro w k
    have hk0 : DifferentiableAt ℝ (fun v ↦ γ₀ v k) w :=
      ((contDiff_jcoord k).comp hγ₀_cd).contDiffAt.differentiableAt (by norm_num)
    rw [dt_eq_pderiv, hγ_add_eq k, pderiv_add hk0 (hdk_diff k w)]
    fin_cases k <;> dsimp <;> simp only [pderiv_const (0 : ℝ), add_zero]
  exact ⟨h0_γ, h_p1_sub, h_dxy_sub, hk_dt⟩

private lemma dxy_dt_polyBase_perturb_diff {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (ξ : Jet1) (c a_yy a_ty : ℝ) {h : Spacetime → ℝ} (hh : ContDiff ℝ 5 h)
    (h0_γ : jet1Lift (fun w ↦ polyBase ξ c a_yy a_ty w + h w) ![ξ 0, ξ 1, ξ 2] =
      jet1Lift (polyBase ξ c a_yy a_ty) ![ξ 0, ξ 1, ξ 2])
    (h_p1_sub : ∀ j k,
      pderiv j (fun w ↦ jet1Lift (fun v ↦ polyBase ξ c a_yy a_ty v + h v) w k) ![ξ 0, ξ 1, ξ 2] =
      pderiv j (fun w ↦ jet1Lift (polyBase ξ c a_yy a_ty) w k) ![ξ 0, ξ 1, ξ 2])
    (h_dxy_sub : ∀ k,
      dxy (fun w ↦ jet1Lift (fun v ↦ polyBase ξ c a_yy a_ty v + h v) w k) ![ξ 0, ξ 1, ξ 2] =
      dxy (fun w ↦ jet1Lift (polyBase ξ c a_yy a_ty) w k) ![ξ 0, ξ 1, ξ 2])
    (hk_dt : ∀ w (k : Fin 7),
      dt (fun v ↦ jet1Lift (fun s ↦ polyBase ξ c a_yy a_ty s + h s) v k) w =
      dt (fun v ↦ jet1Lift (polyBase ξ c a_yy a_ty) v k) w +
        ![0, 0, 0, dt h w, dt (dt h) w, dt (dx h) w, dt (dy h) w] k) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let u0 : Spacetime → ℝ := polyBase ξ c a_yy a_ty
    let u1 : Spacetime → ℝ := fun w ↦ u0 w + h w
    let γ₀ := jet1Lift u0
    let γ₁ := jet1Lift u1
    dxy (dt (Φ ∘ γ₁)) z₀ - dxy (dt (Φ ∘ γ₀)) z₀ =
      dxy (fun w ↦ dt h w * jpderiv 3 Φ (γ₁ w) + dt (dt h) w * jpderiv 4 Φ (γ₁ w) +
        dt (dx h) w * jpderiv 5 Φ (γ₁ w) + dt (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ := by
  intro z₀ u0 u1 γ₀ γ₁
  have hu0_cd : ContDiff ℝ 5 u0 := contDiff_polyBase ξ c a_yy a_ty
  have hu1_cd : ContDiff ℝ 5 u1 := hu0_cd.add hh
  have hγ₀_cd : ContDiff ℝ 4 γ₀ := contDiff_jet1Lift' hu0_cd
  have hγ₁_cd : ContDiff ℝ 4 γ₁ := contDiff_jet1Lift' hu1_cd
  have hdt_sub_eq : dt (Φ ∘ γ₁) - dt (Φ ∘ γ₀) = fun w ↦
      (∑ k : Fin 7, dt (fun v ↦ γ₀ v k) w * (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) +
        (dt h w * jpderiv 3 Φ (γ₁ w) + dt (dt h) w * jpderiv 4 Φ (γ₁ w) +
          dt (dx h) w * jpderiv 5 Φ (γ₁ w) + dt (dy h) w * jpderiv 6 Φ (γ₁ w)) := by
    ext w
    rw [Pi.sub_apply, dt_eq_pderiv, dt_eq_pderiv,
      pderiv_comp_jet1 (hΦ.contDiffAt.differentiableAt (by norm_num))
        (hγ₁_cd.contDiffAt.differentiableAt (by norm_num)) 0,
      pderiv_comp_jet1 (hΦ.contDiffAt.differentiableAt (by norm_num))
        (hγ₀_cd.contDiffAt.differentiableAt (by norm_num)) 0]
    simp only [Fin.sum_univ_seven, ← dt_eq_pderiv]
    dsimp only [γ₁, γ₀, u1, u0]
    simp only [hk_dt w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hjp1_cd : ∀ k : Fin 7, ContDiffAt ℝ 2 (fun w ↦ jpderiv k Φ (γ₁ w)) z₀ := fun k ↦
    ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt.comp z₀
      (hγ₁_cd.contDiffAt.of_le (by norm_num))
  have hjp0_cd : ∀ k : Fin 7, ContDiffAt ℝ 2 (fun w ↦ jpderiv k Φ (γ₀ w)) z₀ := fun k ↦
    ((contDiff_jpderiv hΦ (m := 3) (by norm_num)).of_le (by norm_num)).contDiffAt.comp z₀
      (hγ₀_cd.contDiffAt.of_le (by norm_num))
  have hterm_cd : ∀ k : Fin 7, ContDiffAt ℝ 2
      (fun w ↦ dt (fun v ↦ γ₀ v k) w * (jpderiv k Φ (γ₁ w) - jpderiv k Φ (γ₀ w))) z₀ := fun k ↦
    ((contDiffAt_pderiv ((contDiff_jcoord k).comp hγ₀_cd).contDiffAt (m := 3) (by norm_num)).of_le
      (by norm_num)).mul ((hjp1_cd k).sub (hjp0_cd k))
  have hh_rem_cd : ContDiffAt ℝ 2 (fun w ↦
      dt h w * jpderiv 3 Φ (γ₁ w) + dt (dt h) w * jpderiv 4 Φ (γ₁ w) +
        dt (dx h) w * jpderiv 5 Φ (γ₁ w) + dt (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ :=
    ((((contDiffAt_pderiv hh.contDiffAt (m := 2) (by norm_num)).mul (hjp1_cd 3)).add
      (((contDiffAt_pderiv (contDiffAt_pderiv hh.contDiffAt (m := 3) (by norm_num)) (m := 2)
        (by norm_num))).mul
        (hjp1_cd 4))).add
      (((contDiffAt_pderiv (contDiffAt_pderiv hh.contDiffAt (m := 3) (by norm_num)) (m := 2)
        (by norm_num))).mul
        (hjp1_cd 5))).add
      (((contDiffAt_pderiv (contDiffAt_pderiv hh.contDiffAt (m := 3) (by norm_num)) (m := 2)
        (by norm_num))).mul
        (hjp1_cd 6))
  have hΦγ₀ : ContDiffAt ℝ 3 (Φ ∘ γ₀) z₀ :=
    (hΦ.contDiffAt.comp z₀ (hγ₀_cd.contDiffAt)).of_le (by norm_num)
  have hΦγ₁ : ContDiffAt ℝ 3 (Φ ∘ γ₁) z₀ :=
    (hΦ.contDiffAt.comp z₀ (hγ₁_cd.contDiffAt)).of_le (by norm_num)
  have hdt_split : dt (Φ ∘ γ₁) = fun w ↦ dt (Φ ∘ γ₀) w + (dt (Φ ∘ γ₁) - dt (Φ ∘ γ₀)) w := by
    ext w; simp
  have hsub_cd : ContDiffAt ℝ 2 (dt (Φ ∘ γ₁) - dt (Φ ∘ γ₀)) z₀ :=
    (contDiffAt_pderiv hΦγ₁ (by norm_num)).sub (contDiffAt_pderiv hΦγ₀ (by norm_num))
  have hdxy_sum_zero := dxy_dt_polyBase_sum_zero hΦ ξ c a_yy a_ty hu1_cd h0_γ h_p1_sub h_dxy_sub
  rw [hdt_split, dxy_add (contDiffAt_pderiv hΦγ₀ (by norm_num)) hsub_cd, add_sub_cancel_left,
    hdt_sub_eq, dxy_add (contDiffAt_sum_univ hterm_cd) hh_rem_cd, hdxy_sum_zero, zero_add]

/-- Master perturbation formula on `polyBase ξ c a_yy a_ty + h`: for any `C^5` perturbation `h`
with `dxy h = 0` globally that vanishes through second order at `z₀ = ![ξ 0, ξ 1, ξ 2]`,
`linMainOp (u₀ + h) (Φ[u₀ + h]) z₀ - linMainOp u₀ (Φ[u₀]) z₀` reduces to the `dxy` derivative
of the `dt h`-terms plus the difference of third derivatives of `dxy (Φ ∘ j^1 u)`. -/
theorem linMainOp_polyBase_perturb_formula {Φ : Jet1 → ℝ} (hΦ : ContDiff ℝ 4 Φ)
    (hSym : IsContactSymmetry Φ) (ξ : Jet1) (c a_yy a_ty : ℝ)
    {h : Spacetime → ℝ} (hh : ContDiff ℝ 5 h)
    (hdxy_h : ∀ w, dxy h w = 0)
    (hh0 : h ![ξ 0, ξ 1, ξ 2] = 0)
    (hh1 : ∀ i : Fin 3, pderiv i h ![ξ 0, ξ 1, ξ 2] = 0)
    (hh2 : ∀ a b : Fin 3, pderiv a (pderiv b h) ![ξ 0, ξ 1, ξ 2] = 0) :
    let z₀ : Spacetime := ![ξ 0, ξ 1, ξ 2]
    let u0 : Spacetime → ℝ := polyBase ξ c a_yy a_ty
    let u1 : Spacetime → ℝ := fun w ↦ u0 w + h w
    let γ₀ := jet1Lift u0
    let γ₁ := jet1Lift u1
    dxy (fun w ↦ dt h w * jpderiv 3 Φ (γ₁ w) + dt (dt h) w * jpderiv 4 Φ (γ₁ w) +
        dt (dx h) w * jpderiv 5 Φ (γ₁ w) + dt (dy h) w * jpderiv 6 Φ (γ₁ w)) z₀ -
      (ξ 5 * (dy (dxy (Φ ∘ γ₁)) z₀ - dy (dxy (Φ ∘ γ₀)) z₀) -
        ξ 6 * (dx (dxy (Φ ∘ γ₁)) z₀ - dx (dxy (Φ ∘ γ₀)) z₀)) = 0 := by
  intro z₀ u0 u1 γ₀ γ₁
  have hu0_cd : ContDiff ℝ 4 u0 := contDiff_polyBase ξ c a_yy a_ty
  have hu1_cd : ContDiff ℝ 4 u1 := hu0_cd.add (hh.of_le (by norm_num))
  have hdxy0 : ∀ w, dxy u0 w = c := dxy_polyBase ξ c a_yy a_ty
  have hdxy1 : ∀ w, dxy u1 w = c := fun w ↦ by
    rw [show u1 = fun v ↦ u0 v + h v from rfl, dxy_add (hu0_cd.of_le (by norm_num)).contDiffAt
      ((hh.contDiffAt).of_le (by norm_num)), hdxy0 w, hdxy_h w, add_zero]
  have hlin0 : linMainOp u0 (evalJet1 Φ u0) z₀ = 0 :=
    (isContactSymmetry_iff _).mp hSym Set.univ u0
      (isMainEqSolutionOn_of_dxy_const c hu0_cd hdxy0) z₀ (mem_univ _)
  have hlin1 : linMainOp u1 (evalJet1 Φ u1) z₀ = 0 :=
    (isContactSymmetry_iff _).mp hSym Set.univ u1
      (isMainEqSolutionOn_of_dxy_const c hu1_cd hdxy1) z₀ (mem_univ _)
  obtain ⟨h0_γ, h_p1_sub, h_dxy_sub, hk_dt⟩ :=
    jet1_perturb_jet_contact (contDiff_polyBase ξ c a_yy a_ty) hh z₀ hdxy_h hh0 hh1 hh2
  have hdxy_dt_diff := dxy_dt_polyBase_perturb_diff hΦ ξ c a_yy a_ty hh
    h0_γ h_p1_sub h_dxy_sub hk_dt
  have hlin_sub : linMainOp u1 (evalJet1 Φ u1) z₀ - linMainOp u0 (evalJet1 Φ u0) z₀ = 0 := by
    rw [hlin1, hlin0, sub_zero]
  have hu01_dx : dx u1 z₀ = ξ 5 := by
    change (γ₁ z₀) 5 = ξ 5
    dsimp only [γ₁, γ₀, z₀, u1, u0]
    rw [h0_γ, jet1Lift_polyBase_at]
  have hu01_dy : dy u1 z₀ = ξ 6 := by
    change (γ₁ z₀) 6 = ξ 6
    dsimp only [γ₁, γ₀, z₀, u1, u0]
    rw [h0_γ, jet1Lift_polyBase_at]
  have hu0_dx : dx u0 z₀ = ξ 5 := by
    change (γ₀ z₀) 5 = ξ 5; dsimp only [γ₀, z₀, u0]; rw [jet1Lift_polyBase_at]
  have hu0_dy : dy u0 z₀ = ξ 6 := by
    change (γ₀ z₀) 6 = ξ 6; dsimp only [γ₀, z₀, u0]; rw [jet1Lift_polyBase_at]
  have hjac_du0 : jacobi (evalJet1 Φ u0) (dxy u0) z₀ = 0 := by
    rw [jacobi_def, show dxy u0 = fun _ ↦ c from funext hdxy0]
    simp [pderiv_const_fn]
  have hjac_du1 : jacobi (evalJet1 Φ u1) (dxy u1) z₀ = 0 := by
    rw [jacobi_def, show dxy u1 = fun _ ↦ c from funext hdxy1]
    simp [pderiv_const_fn]
  rw [linMainOp_def, linMainOp_def, hjac_du1, hjac_du0, sub_zero, sub_zero,
    jacobi_def, jacobi_def, hu01_dx, hu01_dy, hu0_dx, hu0_dy] at hlin_sub
  change dxy (dt (Φ ∘ γ₁)) z₀ - (ξ 5 * dy (dxy (Φ ∘ γ₁)) z₀ - ξ 6 * dx (dxy (Φ ∘ γ₁)) z₀) -
    (dxy (dt (Φ ∘ γ₀)) z₀ - (ξ 5 * dy (dxy (Φ ∘ γ₀)) z₀ - ξ 6 * dx (dxy (Φ ∘ γ₀)) z₀)) = 0
    at hlin_sub
  rw [← hdxy_dt_diff]
  linarith

end ClassificationProof

end EulerVorticity

end Papers.arxiv_2507_22578

end
