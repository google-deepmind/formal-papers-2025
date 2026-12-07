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
public import Papers.arxiv_2507_22578.ContactCompleteness
public import Papers.arxiv_2507_22578.NonlocalReduction

/-!
# Contact Symmetry Lie Algebra, Generator Bridges, and Non-Degenerate Witness

This module establishes the Lie-algebraic closure of infinitesimal contact symmetries of the
complex-rotated two-dimensional Euler vorticity equation `\mathcal{D}(u_t) = J(u, \mathcal{D}u)`,
together with the generator-indexing bridges between Proposition 3 and Examples 1–2 in Oleg I.
Morozov, *Nonlocal conservation laws for the two-dimensional Euler equation in vorticity form*
(`arXiv:2507.22578v1`, lines 288–563):

* **Lie algebra structure of `evoBracket`**: skew-symmetry (`evoBracket_self`), bilinearity
  (`evoBracket_add_left`, `evoBracket_add_right`, `evoBracket_smul_left`,
  `evoBracket_smul_right`), the Jacobi identity (`evoBracket_jacobi`) on `C^2` jet functions, and
  closure of smooth infinitesimal contact symmetries under `evoBracket`
  (`isContactSymmetry_evoBracket`).
* **Generator-indexing bridges and distinctness**: `ex1Generator_eq_half_symPhi3_add_symPhi5`
  expressing `q = u - x u_x` as `\frac{1}{2}(\varphi_3 + \varphi_5)` and
  `printedEx1Label_ne_symPhi2` distinguishing it from `\varphi_2 = -u_t`;
  `ex2Generator_eq_symPhi8` identifying `q = A(t)` with `\varphi_8(A)`,
  `printedEx2Label_ne_symPhi6` distinguishing it from `\varphi_6(A)`, and
  `ex2NCL_eq_omegaNCL_eight` identifying `ex2NCL` with `omegaNCL 7`.
* **Unconditional non-degenerate witness**: `contactSymmetry_nondegenerate_witness` exhibiting a
  smooth solution `u` and smooth contact symmetry `\Phi` with `u z ≠ 0` and `evalJet1 Φ u z ≠ 0`.

## Main declarations

* `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_self`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_add_left`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_add_right`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_smul_left`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_smul_right`,
  `Papers.arxiv_2507_22578.EulerVorticity.evoBracket_jacobi`,
  `Papers.arxiv_2507_22578.EulerVorticity.isContactSymmetry_evoBracket`
* `Papers.arxiv_2507_22578.EulerVorticity.ex1Generator_eq_half_symPhi3_add_symPhi5`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedEx1Label_ne_symPhi2`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2Generator_eq_symPhi8`,
  `Papers.arxiv_2507_22578.EulerVorticity.printedEx2Label_ne_symPhi6`,
  `Papers.arxiv_2507_22578.EulerVorticity.ex2NCL_eq_omegaNCL_eight`
* `Papers.arxiv_2507_22578.EulerVorticity.contactSymmetry_nondegenerate_witness`

## Source correspondence

* Proposition 3 (`\varphi_1, \dots, \varphi_8`, lines 288–314), Example 1 (`q = u - x u_x`, line
  331), and Example 2 (`q = A(t)`, line 481) in `Morozov_ncls_for_Euler_eq.tex`
  (`arXiv:2507.22578v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_22578.EulerVorticity

open Filter Set
open scoped ContDiff Topology

private lemma dt_eq_pderiv (f : Spacetime → ℝ) : dt f = pderiv 0 f := rfl

private lemma dx_eq_pderiv (f : Spacetime → ℝ) : dx f = pderiv 1 f := rfl

private lemma dy_eq_pderiv (f : Spacetime → ℝ) : dy f = pderiv 2 f := rfl

/-! ### 1. Lie Algebra Structure of `evoBracket` -/

/-- Self-annihilation of the contact evolutionary bracket: `\{\Phi, \Phi\} = 0`. -/
theorem evoBracket_self (Φ : Jet1 → ℝ) (ξ : Jet1) : evoBracket Φ Φ ξ = 0 := by
  rw [evoBracket_def]
  ring

/-- Left additivity of the contact evolutionary bracket for differentiable jet functions. -/
theorem evoBracket_add_left {Φ₁ Φ₂ Ψ : Jet1 → ℝ} {ξ : Jet1}
    (hΦ₁ : DifferentiableAt ℝ Φ₁ ξ) (hΦ₂ : DifferentiableAt ℝ Φ₂ ξ) :
    evoBracket (fun η ↦ Φ₁ η + Φ₂ η) Ψ ξ = evoBracket Φ₁ Ψ ξ + evoBracket Φ₂ Ψ ξ := by
  simp only [evoBracket_def, jpderiv_add hΦ₁ hΦ₂]
  ring

/-- Right additivity of the contact evolutionary bracket for differentiable jet functions. -/
theorem evoBracket_add_right {Φ Ψ₁ Ψ₂ : Jet1 → ℝ} {ξ : Jet1}
    (hΨ₁ : DifferentiableAt ℝ Ψ₁ ξ) (hΨ₂ : DifferentiableAt ℝ Ψ₂ ξ) :
    evoBracket Φ (fun η ↦ Ψ₁ η + Ψ₂ η) ξ = evoBracket Φ Ψ₁ ξ + evoBracket Φ Ψ₂ ξ := by
  simp only [evoBracket_def, jpderiv_add hΨ₁ hΨ₂]
  ring

/-- Left scalar linearity of the contact evolutionary bracket. -/
theorem evoBracket_smul_left (c : ℝ) {Φ Ψ : Jet1 → ℝ} {ξ : Jet1}
    (hΦ : DifferentiableAt ℝ Φ ξ) :
    evoBracket (fun η ↦ c * Φ η) Ψ ξ = c * evoBracket Φ Ψ ξ := by
  simp only [evoBracket_def, jpderiv_const_mul c hΦ]
  ring

/-- Right scalar linearity of the contact evolutionary bracket. -/
theorem evoBracket_smul_right (c : ℝ) {Φ Ψ : Jet1 → ℝ} {ξ : Jet1}
    (hΨ : DifferentiableAt ℝ Ψ ξ) :
    evoBracket Φ (fun η ↦ c * Ψ η) ξ = c * evoBracket Φ Ψ ξ := by
  simp only [evoBracket_def, jpderiv_const_mul c hΨ]
  ring

private lemma jpderiv_evoBracket_block {Φ Ψ : Jet1 → ℝ} {ξ : Jet1}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ ξ) (i j k : Fin 7) :
    jpderiv k (fun η ↦ (jpderiv i Φ η + η j * jpderiv 3 Φ η) * jpderiv j Ψ η) ξ =
      (jpderiv k (jpderiv i Φ) ξ + (if j = k then 1 else 0) * jpderiv 3 Φ ξ +
        ξ j * jpderiv k (jpderiv 3 Φ) ξ) * jpderiv j Ψ ξ +
      (jpderiv i Φ ξ + ξ j * jpderiv 3 Φ ξ) * jpderiv k (jpderiv j Ψ) ξ := by
  have hdΦ : ∀ m : Fin 7, DifferentiableAt ℝ (jpderiv m Φ) ξ := fun m ↦
    (contDiffAt_jpderiv hΦ (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdΨ : ∀ m : Fin 7, DifferentiableAt ℝ (jpderiv m Ψ) ξ := fun m ↦
    (contDiffAt_jpderiv hΨ (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hj : DifferentiableAt ℝ (fun η : Jet1 ↦ η j) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) j).differentiableAt
  rw [jpderiv_mul ((hdΦ i).fun_add (hj.fun_mul (hdΦ 3))) (hdΨ j),
    jpderiv_add (hdΦ i) (hj.fun_mul (hdΦ 3)),
    jpderiv_mul hj (hdΦ 3), jpderiv_coord]; ring

private lemma jpderiv_evoBracket {Φ Ψ : Jet1 → ℝ} {ξ : Jet1}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ ξ) (k : Fin 7) :
    jpderiv k (evoBracket Φ Ψ) ξ =
      ((jpderiv k Φ ξ * jpderiv 3 Ψ ξ + Φ ξ * jpderiv k (jpderiv 3 Ψ) ξ) -
        (jpderiv k Ψ ξ * jpderiv 3 Φ ξ + Ψ ξ * jpderiv k (jpderiv 3 Φ) ξ)) +
      (jpderiv k (fun η ↦ (jpderiv 0 Φ η + η 4 * jpderiv 3 Φ η) * jpderiv 4 Ψ η) ξ -
        jpderiv k (fun η ↦ (jpderiv 0 Ψ η + η 4 * jpderiv 3 Ψ η) * jpderiv 4 Φ η) ξ) +
      (jpderiv k (fun η ↦ (jpderiv 1 Φ η + η 5 * jpderiv 3 Φ η) * jpderiv 5 Ψ η) ξ -
        jpderiv k (fun η ↦ (jpderiv 1 Ψ η + η 5 * jpderiv 3 Ψ η) * jpderiv 5 Φ η) ξ) +
      (jpderiv k (fun η ↦ (jpderiv 2 Φ η + η 6 * jpderiv 3 Φ η) * jpderiv 6 Ψ η) ξ -
        jpderiv k (fun η ↦ (jpderiv 2 Ψ η + η 6 * jpderiv 3 Ψ η) * jpderiv 6 Φ η) ξ) := by
  have hΦ0 : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΨ0 : DifferentiableAt ℝ Ψ ξ := hΨ.differentiableAt (by norm_num)
  have hdΦ : ∀ m : Fin 7, DifferentiableAt ℝ (jpderiv m Φ) ξ := fun m ↦
    (contDiffAt_jpderiv hΦ (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdΨ : ∀ m : Fin 7, DifferentiableAt ℝ (jpderiv m Ψ) ξ := fun m ↦
    (contDiffAt_jpderiv hΨ (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hj : ∀ m : Fin 7, DifferentiableAt ℝ (fun η : Jet1 ↦ η m) ξ := fun m ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) m).differentiableAt
  have hb (F G : Jet1 → ℝ) (hF : DifferentiableAt ℝ F ξ) (hG : DifferentiableAt ℝ G ξ)
      (hdF : ∀ m, DifferentiableAt ℝ (jpderiv m F) ξ)
      (hdG : ∀ m, DifferentiableAt ℝ (jpderiv m G) ξ) (i j : Fin 7) :
      DifferentiableAt ℝ (fun η ↦ (jpderiv i F η + η j * jpderiv 3 F η) * jpderiv j G η) ξ :=
    ((hdF i).fun_add ((hj j).fun_mul (hdF 3))).fun_mul (hdG j)
  have ht0 := (hΦ0.fun_mul (hdΨ 3)).fun_sub (hΨ0.fun_mul (hdΦ 3))
  have ht1 := (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 0 4).fun_sub (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 0 4)
  have ht2 := (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 1 5).fun_sub (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 1 5)
  have ht3 := (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 2 6).fun_sub (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 2 6)
  rw [show evoBracket Φ Ψ = _ from funext (evoBracket_def Φ Ψ),
    jpderiv_add ((ht0.fun_add ht1).fun_add ht2) ht3,
    jpderiv_add (ht0.fun_add ht1) ht2, jpderiv_add ht0 ht1,
    jpderiv_sub (hΦ0.fun_mul (hdΨ 3)) (hΨ0.fun_mul (hdΦ 3)),
    jpderiv_mul hΦ0 (hdΨ 3), jpderiv_mul hΨ0 (hdΦ 3),
    jpderiv_sub (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 0 4) (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 0 4),
    jpderiv_sub (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 1 5) (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 1 5),
    jpderiv_sub (hb Φ Ψ hΦ0 hΨ0 hdΦ hdΨ 2 6) (hb Ψ Φ hΨ0 hΦ0 hdΨ hdΦ 2 6)]

/-- **Jacobi identity** for the contact evolutionary bracket on `C^2` jet functions:
`\{\{\Phi, \Psi\}, \mathrm{X}\} + \{\{\Psi, \mathrm{X}\}, \Phi\} + \{\{\mathrm{X}, \Phi\}, \Psi\} =
  0`. -/
theorem evoBracket_jacobi {Φ Ψ Χ : Jet1 → ℝ} {ξ : Jet1}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ ξ) (hΧ : ContDiffAt ℝ 2 Χ ξ) :
    evoBracket (evoBracket Φ Ψ) Χ ξ + evoBracket (evoBracket Ψ Χ) Φ ξ +
      evoBracket (evoBracket Χ Φ) Ψ ξ = 0 := by
  rw [evoBracket_def (evoBracket Φ Ψ) Χ ξ,
    evoBracket_def (evoBracket Ψ Χ) Φ ξ,
    evoBracket_def (evoBracket Χ Φ) Ψ ξ,
    evoBracket_def Φ Ψ ξ, evoBracket_def Ψ Χ ξ, evoBracket_def Χ Φ ξ]
  simp only [jpderiv_evoBracket hΦ hΨ, jpderiv_evoBracket hΨ hΧ, jpderiv_evoBracket hΧ hΦ,
    jpderiv_evoBracket_block hΦ hΨ, jpderiv_evoBracket_block hΨ hΦ,
    jpderiv_evoBracket_block hΨ hΧ, jpderiv_evoBracket_block hΧ hΨ,
    jpderiv_evoBracket_block hΧ hΦ, jpderiv_evoBracket_block hΦ hΧ]
  norm_num
  have hnorm (F : Jet1 → ℝ) (hF : ContDiffAt ℝ 2 F ξ) :
      jpderiv 1 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 1 F) ξ ∧
      jpderiv 2 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 2 F) ξ ∧
      jpderiv 2 (jpderiv 1 F) ξ = jpderiv 1 (jpderiv 2 F) ξ ∧
      jpderiv 3 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 3 F) ξ ∧
      jpderiv 3 (jpderiv 1 F) ξ = jpderiv 1 (jpderiv 3 F) ξ ∧
      jpderiv 3 (jpderiv 2 F) ξ = jpderiv 2 (jpderiv 3 F) ξ ∧
      jpderiv 4 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 4 F) ξ ∧
      jpderiv 4 (jpderiv 1 F) ξ = jpderiv 1 (jpderiv 4 F) ξ ∧
      jpderiv 4 (jpderiv 2 F) ξ = jpderiv 2 (jpderiv 4 F) ξ ∧
      jpderiv 4 (jpderiv 3 F) ξ = jpderiv 3 (jpderiv 4 F) ξ ∧
      jpderiv 5 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 5 F) ξ ∧
      jpderiv 5 (jpderiv 1 F) ξ = jpderiv 1 (jpderiv 5 F) ξ ∧
      jpderiv 5 (jpderiv 2 F) ξ = jpderiv 2 (jpderiv 5 F) ξ ∧
      jpderiv 5 (jpderiv 3 F) ξ = jpderiv 3 (jpderiv 5 F) ξ ∧
      jpderiv 5 (jpderiv 4 F) ξ = jpderiv 4 (jpderiv 5 F) ξ ∧
      jpderiv 6 (jpderiv 0 F) ξ = jpderiv 0 (jpderiv 6 F) ξ ∧
      jpderiv 6 (jpderiv 1 F) ξ = jpderiv 1 (jpderiv 6 F) ξ ∧
      jpderiv 6 (jpderiv 2 F) ξ = jpderiv 2 (jpderiv 6 F) ξ ∧
      jpderiv 6 (jpderiv 3 F) ξ = jpderiv 3 (jpderiv 6 F) ξ ∧
      jpderiv 6 (jpderiv 4 F) ξ = jpderiv 4 (jpderiv 6 F) ξ ∧
      jpderiv 6 (jpderiv 5 F) ξ = jpderiv 5 (jpderiv 6 F) ξ :=
    ⟨jpderiv_comm hF 1 0, jpderiv_comm hF 2 0, jpderiv_comm hF 2 1,
     jpderiv_comm hF 3 0, jpderiv_comm hF 3 1, jpderiv_comm hF 3 2,
     jpderiv_comm hF 4 0, jpderiv_comm hF 4 1, jpderiv_comm hF 4 2, jpderiv_comm hF 4 3,
     jpderiv_comm hF 5 0, jpderiv_comm hF 5 1, jpderiv_comm hF 5 2, jpderiv_comm hF 5 3,
     jpderiv_comm hF 5 4, jpderiv_comm hF 6 0, jpderiv_comm hF 6 1, jpderiv_comm hF 6 2,
     jpderiv_comm hF 6 3, jpderiv_comm hF 6 4, jpderiv_comm hF 6 5⟩
  rcases hnorm Φ hΦ with
    ⟨hΦ10, hΦ20, hΦ21, hΦ30, hΦ31, hΦ32, hΦ40, hΦ41, hΦ42, hΦ43,
     hΦ50, hΦ51, hΦ52, hΦ53, hΦ54, hΦ60, hΦ61, hΦ62, hΦ63, hΦ64, hΦ65⟩
  rcases hnorm Ψ hΨ with
    ⟨hΨ10, hΨ20, hΨ21, hΨ30, hΨ31, hΨ32, hΨ40, hΨ41, hΨ42, hΨ43,
     hΨ50, hΨ51, hΨ52, hΨ53, hΨ54, hΨ60, hΨ61, hΨ62, hΨ63, hΨ64, hΨ65⟩
  rcases hnorm Χ hΧ with
    ⟨hΧ10, hΧ20, hΧ21, hΧ30, hΧ31, hΧ32, hΧ40, hΧ41, hΧ42, hΧ43,
     hΧ50, hΧ51, hΧ52, hΧ53, hΧ54, hΧ60, hΧ61, hΧ62, hΧ63, hΧ64, hΧ65⟩
  rw [hΦ10, hΦ20, hΦ21, hΦ30, hΦ31, hΦ32, hΦ40, hΦ41, hΦ42, hΦ43,
      hΦ50, hΦ51, hΦ52, hΦ53, hΦ54, hΦ60, hΦ61, hΦ62, hΦ63, hΦ64, hΦ65,
      hΨ10, hΨ20, hΨ21, hΨ30, hΨ31, hΨ32, hΨ40, hΨ41, hΨ42, hΨ43,
      hΨ50, hΨ51, hΨ52, hΨ53, hΨ54, hΨ60, hΨ61, hΨ62, hΨ63, hΨ64, hΨ65,
      hΧ10, hΧ20, hΧ21, hΧ30, hΧ31, hΧ32, hΧ40, hΧ41, hΧ42, hΧ43,
      hΧ50, hΧ51, hΧ52, hΧ53, hΧ54, hΧ60, hΧ61, hΧ62, hΧ63, hΧ64, hΧ65]
  ring

/-! ### 2. Lie Algebra Closure of Smooth Contact Symmetries -/

private def genComb (c₁ c₂ c₃ c₄ c₅ : ℝ) (A₁ A₂ A₃ : ℝ → ℝ) (ξ : Jet1) : ℝ :=
  c₁ * symPhi1 ξ + c₂ * symPhi2 ξ + c₃ * symPhi3 ξ + c₄ * symPhi4 ξ + c₅ * symPhi5 ξ +
    symPhi6 A₁ ξ + symPhi7 A₂ ξ + symPhi8 A₃ ξ

private lemma contDiff_deriv_inf {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (deriv A) :=
  (hA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_jcoord_inf (k : Fin 7) : ContDiff ℝ ∞ (fun η : Jet1 ↦ η k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) k).contDiff

private lemma diff_symPhi1 : Differentiable ℝ symPhi1 := by
  rw [show symPhi1 = fun η : Jet1 ↦ -η 0 * η 4 - η 3 from funext symPhi1_def]
  exact (((contDiff_jcoord_inf 0).neg.mul (contDiff_jcoord_inf 4)).sub
    (contDiff_jcoord_inf 3)).differentiable (by simp)

private lemma diff_symPhi2 : Differentiable ℝ symPhi2 := by
  rw [show symPhi2 = fun η : Jet1 ↦ -η 4 from funext symPhi2_def]
  exact (contDiff_jcoord_inf 4).neg.differentiable (by simp)

private lemma diff_symPhi3 : Differentiable ℝ symPhi3 := by
  rw [show symPhi3 = fun η : Jet1 ↦ -η 1 * η 5 + η 2 * η 6 from funext symPhi3_def]
  exact (((contDiff_jcoord_inf 1).neg.mul (contDiff_jcoord_inf 5)).add
    ((contDiff_jcoord_inf 2).mul (contDiff_jcoord_inf 6))).differentiable (by simp)

private lemma diff_symPhi4 : Differentiable ℝ symPhi4 := by
  rw [show symPhi4 = fun η : Jet1 ↦ -η 0 * η 1 * η 5 + η 0 * η 2 * η 6 + η 1 * η 2 from
    funext symPhi4_def]
  exact (((((contDiff_jcoord_inf 0).neg.mul (contDiff_jcoord_inf 1)).mul
    (contDiff_jcoord_inf 5)).add
    (((contDiff_jcoord_inf 0).mul (contDiff_jcoord_inf 2)).mul (contDiff_jcoord_inf 6))).add
    ((contDiff_jcoord_inf 1).mul (contDiff_jcoord_inf 2))).differentiable (by simp)

private lemma diff_symPhi5 : Differentiable ℝ symPhi5 := by
  rw [show symPhi5 = fun η : Jet1 ↦ -η 1 * η 5 - η 2 * η 6 + 2 * η 3 from funext symPhi5_def]
  exact ((((contDiff_jcoord_inf 1).neg.mul (contDiff_jcoord_inf 5)).sub
    ((contDiff_jcoord_inf 2).mul (contDiff_jcoord_inf 6))).add
    (contDiff_const.mul (contDiff_jcoord_inf 3))).differentiable (by simp)

private lemma diff_symPhi6 {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) : Differentiable ℝ (symPhi6 A) := by
  rw [show symPhi6 A = fun η : Jet1 ↦ -A (η 0) * η 5 + deriv A (η 0) * η 2 from
    funext (symPhi6_def A)]
  exact (((hA.comp (contDiff_jcoord_inf 0)).neg.mul (contDiff_jcoord_inf 5)).add
    (((contDiff_deriv_inf hA).comp (contDiff_jcoord_inf 0)).mul
      (contDiff_jcoord_inf 2))).differentiable (by simp)

private lemma diff_symPhi7 {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) : Differentiable ℝ (symPhi7 A) := by
  rw [show symPhi7 A = fun η : Jet1 ↦ -A (η 0) * η 6 - deriv A (η 0) * η 1 from
    funext (symPhi7_def A)]
  exact (((hA.comp (contDiff_jcoord_inf 0)).neg.mul (contDiff_jcoord_inf 6)).sub
    (((contDiff_deriv_inf hA).comp (contDiff_jcoord_inf 0)).mul
      (contDiff_jcoord_inf 1))).differentiable (by simp)

private lemma diff_symPhi8 {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) : Differentiable ℝ (symPhi8 A) := by
  rw [show symPhi8 A = fun η : Jet1 ↦ A (η 0) from funext (symPhi8_def A)]
  exact (hA.comp (contDiff_jcoord_inf 0)).differentiable (by simp)

private lemma symPhi6_zero_apply (ξ : Jet1) : symPhi6 (fun _ ↦ 0) ξ = 0 := by
  rw [symPhi6_def, deriv_const]; norm_num

private lemma symPhi7_zero_apply (ξ : Jet1) : symPhi7 (fun _ ↦ 0) ξ = 0 := by
  rw [symPhi7_def, deriv_const]; norm_num

private lemma symPhi8_zero_apply (ξ : Jet1) : symPhi8 (fun _ ↦ 0) ξ = 0 := by
  rw [symPhi8_def]

private lemma symPhi6_neg_apply {A : ℝ → ℝ} (ξ : Jet1) :
    symPhi6 (fun t ↦ -A t) ξ = -symPhi6 A ξ := by
  rw [symPhi6_def, symPhi6_def, show (fun t ↦ -A t) = -A from rfl, deriv.neg]; ring

private lemma symPhi7_neg_apply {A : ℝ → ℝ} (ξ : Jet1) :
    symPhi7 (fun t ↦ -A t) ξ = -symPhi7 A ξ := by
  rw [symPhi7_def, symPhi7_def, show (fun t ↦ -A t) = -A from rfl, deriv.neg]; ring

private lemma genComb_add {c₁ c₂ c₃ c₄ c₅ d₁ d₂ d₃ d₄ d₅ : ℝ}
    {A₁ A₂ A₃ B₁ B₂ B₃ : ℝ → ℝ}
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (ξ : Jet1) :
    genComb c₁ c₂ c₃ c₄ c₅ A₁ A₂ A₃ ξ + genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃ ξ =
      genComb (c₁ + d₁) (c₂ + d₂) (c₃ + d₃) (c₄ + d₄) (c₅ + d₅)
        (fun t ↦ A₁ t + B₁ t) (fun t ↦ A₂ t + B₂ t) (fun t ↦ A₃ t + B₃ t) ξ := by
  have hA1d := hA₁.differentiable (by simp) (ξ 0)
  have hB1d := hB₁.differentiable (by simp) (ξ 0)
  have hA2d := hA₂.differentiable (by simp) (ξ 0)
  have hB2d := hB₂.differentiable (by simp) (ξ 0)
  simp only [genComb, symPhi6_def, symPhi7_def, symPhi8_def,
    deriv_fun_add hA1d hB1d, deriv_fun_add hA2d hB2d]
  ring

private lemma genComb_smul (r : ℝ) {c₁ c₂ c₃ c₄ c₅ : ℝ} {A₁ A₂ A₃ : ℝ → ℝ}
    (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂) (ξ : Jet1) :
    r * genComb c₁ c₂ c₃ c₄ c₅ A₁ A₂ A₃ ξ =
      genComb (r * c₁) (r * c₂) (r * c₃) (r * c₄) (r * c₅)
        (fun t ↦ r * A₁ t) (fun t ↦ r * A₂ t) (fun t ↦ r * A₃ t) ξ := by
  have hA1d := hA₁.differentiable (by simp) (ξ 0)
  have hA2d := hA₂.differentiable (by simp) (ξ 0)
  simp only [genComb, symPhi6_def, symPhi7_def, symPhi8_def,
    deriv_const_mul r hA1d, deriv_const_mul r hA2d]
  ring

private lemma evoBracket_basis_genComb (Φ : Jet1 → ℝ)
    (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) (ξ : Jet1) :
    evoBracket Φ (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
      d₁ * evoBracket Φ symPhi1 ξ + d₂ * evoBracket Φ symPhi2 ξ +
        d₃ * evoBracket Φ symPhi3 ξ + d₄ * evoBracket Φ symPhi4 ξ +
        d₅ * evoBracket Φ symPhi5 ξ + evoBracket Φ (symPhi6 B₁) ξ +
        evoBracket Φ (symPhi7 B₂) ξ + evoBracket Φ (symPhi8 B₃) ξ := by
  have hd1 := diff_symPhi1.const_mul d₁
  have hd2 := diff_symPhi2.const_mul d₂
  have hd3 := diff_symPhi3.const_mul d₃
  have hd4 := diff_symPhi4.const_mul d₄
  have hd5 := diff_symPhi5.const_mul d₅
  have hd6 := diff_symPhi6 hB₁
  have hd7 := diff_symPhi7 hB₂
  have hd8 := diff_symPhi8 hB₃
  rw [show genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃ =
      fun η ↦ d₁ * symPhi1 η + d₂ * symPhi2 η + d₃ * symPhi3 η + d₄ * symPhi4 η +
        d₅ * symPhi5 η + symPhi6 B₁ η + symPhi7 B₂ η + symPhi8 B₃ η from rfl,
    evoBracket_add_right ((((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ)).fun_add (hd5 ξ)).fun_add (hd6 ξ) |>.fun_add (hd7 ξ)) (hd8 ξ),
    evoBracket_add_right (((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ)).fun_add (hd5 ξ) |>.fun_add (hd6 ξ)) (hd7 ξ),
    evoBracket_add_right ((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ) |>.fun_add (hd5 ξ)) (hd6 ξ),
    evoBracket_add_right (((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ) |>.fun_add (hd4 ξ)) (hd5 ξ),
    evoBracket_add_right ((hd1 ξ).fun_add (hd2 ξ) |>.fun_add (hd3 ξ)) (hd4 ξ),
    evoBracket_add_right ((hd1 ξ).fun_add (hd2 ξ)) (hd3 ξ),
    evoBracket_add_right (hd1 ξ) (hd2 ξ),
    evoBracket_smul_right d₁ (diff_symPhi1 ξ),
    evoBracket_smul_right d₂ (diff_symPhi2 ξ),
    evoBracket_smul_right d₃ (diff_symPhi3 ξ),
    evoBracket_smul_right d₄ (diff_symPhi4 ξ),
    evoBracket_smul_right d₅ (diff_symPhi5 ξ)]

private lemma evoBracket_symPhi1_genComb (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket symPhi1 (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, -d₂, 0, d₄, 0,
    fun t ↦ t * deriv B₁ t, fun t ↦ t * deriv B₂ t, fun t ↦ t * deriv B₃ t + B₃ t,
    contDiff_id.mul (contDiff_deriv_inf hB₁), contDiff_id.mul (contDiff_deriv_inf hB₂),
    (contDiff_id.mul (contDiff_deriv_inf hB₃)).add hB₃, fun ξ ↦ ?_⟩
  rw [evoBracket_basis_genComb symPhi1 d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_self, symPhi_evoBracket_1_2, symPhi_evoBracket_1_3, symPhi_evoBracket_1_4,
    symPhi_evoBracket_1_5,
    symPhi_evoBracket_1_6 ((hB₁.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_1_7 ((hB₂.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_1_8 (hB₃.differentiable (by simp) (ξ 0)), genComb]
  ring

private lemma evoBracket_symPhi2_genComb (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket symPhi2 (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, d₁, d₄, 0, 0, deriv B₁, deriv B₂, deriv B₃,
    contDiff_deriv_inf hB₁, contDiff_deriv_inf hB₂, contDiff_deriv_inf hB₃, fun ξ ↦ ?_⟩
  rw [evoBracket_basis_genComb symPhi2 d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm symPhi2 symPhi1, symPhi_evoBracket_1_2,
    evoBracket_self, symPhi_evoBracket_2_3, symPhi_evoBracket_2_4, symPhi_evoBracket_2_5,
    symPhi_evoBracket_2_6 ((hB₁.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_2_7 ((hB₂.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_2_8 (hB₃.differentiable (by simp) (ξ 0)), genComb]
  ring

private lemma evoBracket_symPhi3_genComb (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket symPhi3 (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, 0, 0, 0, 0, fun t ↦ -B₁ t, B₂, fun _ ↦ 0,
    hB₁.neg, hB₂, contDiff_const, fun ξ ↦ ?_⟩
  rw [evoBracket_basis_genComb symPhi3 d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm symPhi3 symPhi1, symPhi_evoBracket_1_3,
    evoBracket_antisymm symPhi3 symPhi2, symPhi_evoBracket_2_3,
    evoBracket_self, symPhi_evoBracket_3_4, symPhi_evoBracket_3_5,
    symPhi_evoBracket_3_6 ((hB₁.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_3_7 ((hB₂.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_3_8 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_neg_apply, symPhi8_zero_apply]
  ring

private lemma evoBracket_symPhi4_genComb (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket symPhi4 (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, 0, -d₂, -d₁, 0,
    fun t ↦ -(t * B₁ t), fun t ↦ t * B₂ t, fun _ ↦ 0,
    (contDiff_id.mul hB₁).neg, contDiff_id.mul hB₂, contDiff_const, fun ξ ↦ ?_⟩
  rw [evoBracket_basis_genComb symPhi4 d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm symPhi4 symPhi1, symPhi_evoBracket_1_4,
    evoBracket_antisymm symPhi4 symPhi2, symPhi_evoBracket_2_4,
    evoBracket_antisymm symPhi4 symPhi3, symPhi_evoBracket_3_4,
    evoBracket_self, symPhi_evoBracket_4_5,
    symPhi_evoBracket_4_6 ((hB₁.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_4_7 ((hB₂.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_4_8 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_neg_apply, symPhi8_zero_apply]
  ring

private lemma evoBracket_symPhi5_genComb (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket symPhi5 (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, 0, 0, 0, 0, fun t ↦ -B₁ t, fun t ↦ -B₂ t, fun t ↦ -2 * B₃ t,
    hB₁.neg, hB₂.neg, contDiff_const.mul hB₃, fun ξ ↦ ?_⟩
  rw [evoBracket_basis_genComb symPhi5 d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm symPhi5 symPhi1, symPhi_evoBracket_1_5,
    evoBracket_antisymm symPhi5 symPhi2, symPhi_evoBracket_2_5,
    evoBracket_antisymm symPhi5 symPhi3, symPhi_evoBracket_3_5,
    evoBracket_antisymm symPhi5 symPhi4, symPhi_evoBracket_4_5,
    evoBracket_self,
    symPhi_evoBracket_5_6 ((hB₁.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_5_7 ((hB₂.of_le (by simp)).contDiffAt),
    symPhi_evoBracket_5_8 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_neg_apply, symPhi7_neg_apply]
  ring

private lemma evoBracket_symPhi6_genComb {A₁ : ℝ → ℝ} (hA₁ : ContDiff ℝ ∞ A₁)
    (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket (symPhi6 A₁) (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  let E₁ : ℝ → ℝ := fun t ↦
    -(d₁ * (t * deriv A₁ t) + d₂ * deriv A₁ t) + (d₃ * A₁ t + d₄ * (t * A₁ t) + d₅ * A₁ t)
  let E₃ : ℝ → ℝ := fun t ↦ -deriv (fun s ↦ A₁ s * B₂ s) t
  have htA1' : ContDiff ℝ ∞ (fun t ↦ t * deriv A₁ t) := contDiff_id.mul (contDiff_deriv_inf hA₁)
  have hA1' : ContDiff ℝ ∞ (deriv A₁) := contDiff_deriv_inf hA₁
  have htA1 : ContDiff ℝ ∞ (fun t ↦ t * A₁ t) := contDiff_id.mul hA₁
  have hE₁ : ContDiff ℝ ∞ E₁ :=
    (((contDiff_const.mul htA1').add (contDiff_const.mul hA1')).neg).add
      (((contDiff_const.mul hA₁).add (contDiff_const.mul htA1)).add (contDiff_const.mul hA₁))
  have hE₃ : ContDiff ℝ ∞ E₃ := (contDiff_deriv_inf (hA₁.mul hB₂)).neg
  refine ⟨0, 0, 0, 0, 0, E₁, fun _ ↦ 0, E₃, hE₁, contDiff_const, hE₃, fun ξ ↦ ?_⟩
  have hA1_2 : ContDiffAt ℝ 2 A₁ (ξ 0) := (hA₁.of_le (by simp)).contDiffAt
  have hB1_2 : ContDiffAt ℝ 2 B₁ (ξ 0) := (hB₁.of_le (by simp)).contDiffAt
  have hB2_2 : ContDiffAt ℝ 2 B₂ (ξ 0) := (hB₂.of_le (by simp)).contDiffAt
  have hA1_d : DifferentiableAt ℝ A₁ (ξ 0) := hA₁.differentiable (by simp) (ξ 0)
  have hA1'_d : DifferentiableAt ℝ (deriv A₁) (ξ 0) := hA1'.differentiable (by simp) (ξ 0)
  have hd_tA1' : deriv (fun t ↦ t * deriv A₁ t) (ξ 0) =
      deriv A₁ (ξ 0) + ξ 0 * deriv (deriv A₁) (ξ 0) := by
    simpa [Pi.mul_def] using ((hasDerivAt_id (ξ 0)).mul hA1'_d.hasDerivAt).deriv
  have hd_tA1 : deriv (fun t ↦ t * A₁ t) (ξ 0) = A₁ (ξ 0) + ξ 0 * deriv A₁ (ξ 0) := by
    simpa [Pi.mul_def] using ((hasDerivAt_id (ξ 0)).mul hA1_d.hasDerivAt).deriv
  have hd_E1 : deriv E₁ (ξ 0) =
      -(d₁ * (deriv A₁ (ξ 0) + ξ 0 * deriv (deriv A₁) (ξ 0)) + d₂ * deriv (deriv A₁) (ξ 0)) +
        (d₃ * deriv A₁ (ξ 0) + d₄ * (A₁ (ξ 0) + ξ 0 * deriv A₁ (ξ 0)) + d₅ * deriv A₁ (ξ 0)) := by
    have ha1 := ((hasDerivAt_id (ξ 0)).mul hA1'_d.hasDerivAt).const_mul d₁
    have ha2 := hA1'_d.hasDerivAt.const_mul d₂
    have hb1 := hA1_d.hasDerivAt.const_mul d₃
    have hb2 := ((hasDerivAt_id (ξ 0)).mul hA1_d.hasDerivAt).const_mul d₄
    have hb3 := hA1_d.hasDerivAt.const_mul d₅
    simpa [E₁, Pi.add_def, Pi.neg_def, Pi.mul_def] using
      ((ha1.add ha2).neg.add ((hb1.add hb2).add hb3)).deriv
  rw [evoBracket_basis_genComb (symPhi6 A₁) d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm (symPhi6 A₁) symPhi1, symPhi_evoBracket_1_6 hA1_2,
    evoBracket_antisymm (symPhi6 A₁) symPhi2, symPhi_evoBracket_2_6 hA1_2,
    evoBracket_antisymm (symPhi6 A₁) symPhi3, symPhi_evoBracket_3_6 hA1_2,
    evoBracket_antisymm (symPhi6 A₁) symPhi4, symPhi_evoBracket_4_6 hA1_2,
    evoBracket_antisymm (symPhi6 A₁) symPhi5, symPhi_evoBracket_5_6 hA1_2,
    symPhi_evoBracket_6_6 hA1_2 hB1_2,
    symPhi_evoBracket_6_7 hA1_2 hB2_2,
    symPhi_evoBracket_6_8 hA1_2 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_def, symPhi6_def, symPhi6_def, symPhi6_def, symPhi6_def,
    symPhi7_zero_apply, symPhi8_def, symPhi8_def,
    hd_tA1', hd_tA1, hd_E1]
  dsimp [E₁, E₃]
  ring

private lemma evoBracket_symPhi7_genComb {A₂ : ℝ → ℝ} (hA₂ : ContDiff ℝ ∞ A₂)
    (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket (symPhi7 A₂) (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  let E₂ : ℝ → ℝ := fun t ↦
    -(d₁ * (t * deriv A₂ t) + d₂ * deriv A₂ t + d₃ * A₂ t + d₄ * (t * A₂ t)) + d₅ * A₂ t
  let E₃ : ℝ → ℝ := fun t ↦ deriv (fun s ↦ B₁ s * A₂ s) t
  have htA2' : ContDiff ℝ ∞ (fun t ↦ t * deriv A₂ t) := contDiff_id.mul (contDiff_deriv_inf hA₂)
  have hA2' : ContDiff ℝ ∞ (deriv A₂) := contDiff_deriv_inf hA₂
  have htA2 : ContDiff ℝ ∞ (fun t ↦ t * A₂ t) := contDiff_id.mul hA₂
  have hE₂ : ContDiff ℝ ∞ E₂ :=
    ((((contDiff_const.mul htA2').add (contDiff_const.mul hA2')).add
      (contDiff_const.mul hA₂)).add (contDiff_const.mul htA2)).neg.add (contDiff_const.mul hA₂)
  have hE₃ : ContDiff ℝ ∞ E₃ := contDiff_deriv_inf (hB₁.mul hA₂)
  refine ⟨0, 0, 0, 0, 0, fun _ ↦ 0, E₂, E₃, contDiff_const, hE₂, hE₃, fun ξ ↦ ?_⟩
  have hA2_2 : ContDiffAt ℝ 2 A₂ (ξ 0) := (hA₂.of_le (by simp)).contDiffAt
  have hB1_2 : ContDiffAt ℝ 2 B₁ (ξ 0) := (hB₁.of_le (by simp)).contDiffAt
  have hB2_2 : ContDiffAt ℝ 2 B₂ (ξ 0) := (hB₂.of_le (by simp)).contDiffAt
  have hA2_d : DifferentiableAt ℝ A₂ (ξ 0) := hA₂.differentiable (by simp) (ξ 0)
  have hA2'_d : DifferentiableAt ℝ (deriv A₂) (ξ 0) := hA2'.differentiable (by simp) (ξ 0)
  have hd_tA2' : deriv (fun t ↦ t * deriv A₂ t) (ξ 0) =
      deriv A₂ (ξ 0) + ξ 0 * deriv (deriv A₂) (ξ 0) := by
    simpa [Pi.mul_def] using ((hasDerivAt_id (ξ 0)).mul hA2'_d.hasDerivAt).deriv
  have hd_tA2 : deriv (fun t ↦ t * A₂ t) (ξ 0) = A₂ (ξ 0) + ξ 0 * deriv A₂ (ξ 0) := by
    simpa [Pi.mul_def] using ((hasDerivAt_id (ξ 0)).mul hA2_d.hasDerivAt).deriv
  have hd_E2 : deriv E₂ (ξ 0) =
      -(d₁ * (deriv A₂ (ξ 0) + ξ 0 * deriv (deriv A₂) (ξ 0)) + d₂ * deriv (deriv A₂) (ξ 0) +
        d₃ * deriv A₂ (ξ 0) + d₄ * (A₂ (ξ 0) + ξ 0 * deriv A₂ (ξ 0))) + d₅ * deriv A₂ (ξ 0) := by
    have ha1 := ((hasDerivAt_id (ξ 0)).mul hA2'_d.hasDerivAt).const_mul d₁
    have ha2 := hA2'_d.hasDerivAt.const_mul d₂
    have ha3 := hA2_d.hasDerivAt.const_mul d₃
    have ha4 := ((hasDerivAt_id (ξ 0)).mul hA2_d.hasDerivAt).const_mul d₄
    have hb := hA2_d.hasDerivAt.const_mul d₅
    simpa [E₂, Pi.add_def, Pi.neg_def, Pi.mul_def] using
      ((((ha1.add ha2).add ha3).add ha4).neg.add hb).deriv
  rw [evoBracket_basis_genComb (symPhi7 A₂) d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm (symPhi7 A₂) symPhi1, symPhi_evoBracket_1_7 hA2_2,
    evoBracket_antisymm (symPhi7 A₂) symPhi2, symPhi_evoBracket_2_7 hA2_2,
    evoBracket_antisymm (symPhi7 A₂) symPhi3, symPhi_evoBracket_3_7 hA2_2,
    evoBracket_antisymm (symPhi7 A₂) symPhi4, symPhi_evoBracket_4_7 hA2_2,
    evoBracket_antisymm (symPhi7 A₂) symPhi5, symPhi_evoBracket_5_7 hA2_2,
    evoBracket_antisymm (symPhi7 A₂) (symPhi6 B₁), symPhi_evoBracket_6_7 hB1_2 hA2_2,
    symPhi_evoBracket_7_7 hA2_2 hB2_2,
    symPhi_evoBracket_7_8 hA2_2 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_zero_apply, symPhi7_def, symPhi7_def, symPhi7_def, symPhi7_def, symPhi7_def,
    symPhi8_def, hd_tA2', hd_tA2, hd_E2]
  dsimp [E₂, E₃]
  ring

private lemma evoBracket_symPhi8_genComb {A₃ : ℝ → ℝ} (hA₃ : ContDiff ℝ ∞ A₃)
    (d₁ d₂ d₃ d₄ d₅ : ℝ) {B₁ B₂ B₃ : ℝ → ℝ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hB₂ : ContDiff ℝ ∞ B₂) (hB₃ : ContDiff ℝ ∞ B₃) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : ℝ) (E₁ E₂ E₃ : ℝ → ℝ),
      ContDiff ℝ ∞ E₁ ∧ ContDiff ℝ ∞ E₂ ∧ ContDiff ℝ ∞ E₃ ∧
      ∀ ξ, evoBracket (symPhi8 A₃) (genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃) ξ =
        genComb e₁ e₂ e₃ e₄ e₅ E₁ E₂ E₃ ξ := by
  refine ⟨0, 0, 0, 0, 0, fun _ ↦ 0, fun _ ↦ 0,
    fun t ↦ -(d₁ * (t * deriv A₃ t + A₃ t) + d₂ * deriv A₃ t + d₅ * (-2 * A₃ t)),
    contDiff_const, contDiff_const,
    (((contDiff_const.mul ((contDiff_id.mul (contDiff_deriv_inf hA₃)).add hA₃)).add
      (contDiff_const.mul (contDiff_deriv_inf hA₃))).add
      (contDiff_const.mul (contDiff_const.mul hA₃))).neg, fun ξ ↦ ?_⟩
  have hA3_1 : DifferentiableAt ℝ A₃ (ξ 0) := hA₃.differentiable (by simp) (ξ 0)
  have hB1_2 : ContDiffAt ℝ 2 B₁ (ξ 0) := (hB₁.of_le (by simp)).contDiffAt
  have hB2_2 : ContDiffAt ℝ 2 B₂ (ξ 0) := (hB₂.of_le (by simp)).contDiffAt
  rw [evoBracket_basis_genComb (symPhi8 A₃) d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ ξ,
    evoBracket_antisymm (symPhi8 A₃) symPhi1, symPhi_evoBracket_1_8 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) symPhi2, symPhi_evoBracket_2_8 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) symPhi3, symPhi_evoBracket_3_8 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) symPhi4, symPhi_evoBracket_4_8 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) symPhi5, symPhi_evoBracket_5_8 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) (symPhi6 B₁), symPhi_evoBracket_6_8 hB1_2 hA3_1,
    evoBracket_antisymm (symPhi8 A₃) (symPhi7 B₂), symPhi_evoBracket_7_8 hB2_2 hA3_1,
    symPhi_evoBracket_8_8 hA3_1 (hB₃.differentiable (by simp) (ξ 0)),
    genComb, symPhi6_zero_apply, symPhi7_zero_apply, symPhi8_def, symPhi8_def,
    symPhi8_def, symPhi8_def]
  ring

/-- **Lie algebra closure**: the contact evolutionary bracket `evoBracket Φ Ψ` of any two smooth
(`C^∞`) infinitesimal contact symmetries `Φ, Ψ : Jet1 → ℝ` of
`\mathcal{D}(u_t) = J(u, \mathcal{D}u)` is again an infinitesimal contact symmetry. -/
theorem isContactSymmetry_evoBracket {Φ Ψ : Jet1 → ℝ}
    (hΦs : ContDiff ℝ ∞ Φ) (hΨs : ContDiff ℝ ∞ Ψ)
    (hΦ : IsContactSymmetry Φ) (hΨ : IsContactSymmetry Ψ) :
    IsContactSymmetry (evoBracket Φ Ψ) := by
  rcases (isContactSymmetry_iff_generators hΦs).1 hΦ with
    ⟨c₁, c₂, c₃, c₄, c₅, A₁, A₂, A₃, hA₁, hA₂, hA₃, hΦ_eq⟩
  rcases (isContactSymmetry_iff_generators hΨs).1 hΨ with
    ⟨d₁, d₂, d₃, d₄, d₅, B₁, B₂, B₃, hB₁, hB₂, hB₃, hΨ_eq⟩
  have hΦ_fun : Φ = genComb c₁ c₂ c₃ c₄ c₅ A₁ A₂ A₃ := funext hΦ_eq
  have hΨ_fun : Ψ = genComb d₁ d₂ d₃ d₄ d₅ B₁ B₂ B₃ := funext hΨ_eq
  rcases evoBracket_symPhi1_genComb d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨a₁, a₂, a₃, a₄, a₅, F₁, F₂, F₃, hF₁, hF₂, hF₃, hbr1⟩
  rcases evoBracket_symPhi2_genComb d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨b₁, b₂, b₃, b₄, b₅, G₁, G₂, G₃, hG₁, hG₂, hG₃, hbr2⟩
  rcases evoBracket_symPhi3_genComb d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨g₁, g₂, g₃, g₄, g₅, H₁, H₂, H₃, hH₁, hH₂, hH₃, hbr3⟩
  rcases evoBracket_symPhi4_genComb d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨k₁, k₂, k₃, k₄, k₅, K₁, K₂, K₃, hK₁, hK₂, hK₃, hbr4⟩
  rcases evoBracket_symPhi5_genComb d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨m₁, m₂, m₃, m₄, m₅, M₁, M₂, M₃, hM₁, hM₂, hM₃, hbr5⟩
  rcases evoBracket_symPhi6_genComb hA₁ d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨n₁, n₂, n₃, n₄, n₅, N₁, N₂, N₃, hN₁, hN₂, hN₃, hbr6⟩
  rcases evoBracket_symPhi7_genComb hA₂ d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨p₁, p₂, p₃, p₄, p₅, P₁, P₂, P₃, hP₁, hP₂, hP₃, hbr7⟩
  rcases evoBracket_symPhi8_genComb hA₃ d₁ d₂ d₃ d₄ d₅ hB₁ hB₂ hB₃ with
    ⟨q₁, q₂, q₃, q₄, q₅, Q₁, Q₂, Q₃, hQ₁, hQ₂, hQ₃, hbr8⟩
  let E₁ : ℝ → ℝ := fun t ↦
    c₁ * F₁ t + c₂ * G₁ t + c₃ * H₁ t + c₄ * K₁ t + c₅ * M₁ t + N₁ t + P₁ t + Q₁ t
  let E₂ : ℝ → ℝ := fun t ↦
    c₁ * F₂ t + c₂ * G₂ t + c₃ * H₂ t + c₄ * K₂ t + c₅ * M₂ t + N₂ t + P₂ t + Q₂ t
  let E₃ : ℝ → ℝ := fun t ↦
    c₁ * F₃ t + c₂ * G₃ t + c₃ * H₃ t + c₄ * K₃ t + c₅ * M₃ t + N₃ t + P₃ t + Q₃ t
  have hE₁ : ContDiff ℝ ∞ E₁ :=
    (((((((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁)).add (contDiff_const.mul hK₁)).add
      (contDiff_const.mul hM₁)).add hN₁).add hP₁).add hQ₁
  have hE₂ : ContDiff ℝ ∞ E₂ :=
    (((((((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add
      (contDiff_const.mul hH₂)).add (contDiff_const.mul hK₂)).add
      (contDiff_const.mul hM₂)).add hN₂).add hP₂).add hQ₂
  have hE₃ : ContDiff ℝ ∞ E₃ :=
    (((((((contDiff_const.mul hF₃).add (contDiff_const.mul hG₃)).add
      (contDiff_const.mul hH₃)).add (contDiff_const.mul hK₃)).add
      (contDiff_const.mul hM₃)).add hN₃).add hP₃).add hQ₃
  refine isContactSymmetry_of_eq_generators
    (c₁ := c₁ * a₁ + c₂ * b₁ + c₃ * g₁ + c₄ * k₁ + c₅ * m₁ + n₁ + p₁ + q₁)
    (c₂ := c₁ * a₂ + c₂ * b₂ + c₃ * g₂ + c₄ * k₂ + c₅ * m₂ + n₂ + p₂ + q₂)
    (c₃ := c₁ * a₃ + c₂ * b₃ + c₃ * g₃ + c₄ * k₃ + c₅ * m₃ + n₃ + p₃ + q₃)
    (c₄ := c₁ * a₄ + c₂ * b₄ + c₃ * g₄ + c₄ * k₄ + c₅ * m₄ + n₄ + p₄ + q₄)
    (c₅ := c₁ * a₅ + c₂ * b₅ + c₃ * g₅ + c₄ * k₅ + c₅ * m₅ + n₅ + p₅ + q₅)
    (hE₁.of_le (by simp)) (hE₂.of_le (by simp)) (hE₃.of_le (by simp)) fun ξ ↦ ?_
  have hd1 := diff_symPhi1.const_mul c₁
  have hd2 := diff_symPhi2.const_mul c₂
  have hd3 := diff_symPhi3.const_mul c₃
  have hd4 := diff_symPhi4.const_mul c₄
  have hd5 := diff_symPhi5.const_mul c₅
  have hd6 := diff_symPhi6 hA₁
  have hd7 := diff_symPhi7 hA₂
  have hd8 := diff_symPhi8 hA₃
  rw [hΦ_fun, hΨ_fun,
    show genComb c₁ c₂ c₃ c₄ c₅ A₁ A₂ A₃ =
      fun η ↦ c₁ * symPhi1 η + c₂ * symPhi2 η + c₃ * symPhi3 η + c₄ * symPhi4 η +
        c₅ * symPhi5 η + symPhi6 A₁ η + symPhi7 A₂ η + symPhi8 A₃ η from rfl,
    evoBracket_add_left ((((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ)).fun_add (hd5 ξ)).fun_add (hd6 ξ) |>.fun_add (hd7 ξ)) (hd8 ξ),
    evoBracket_add_left (((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ)).fun_add (hd5 ξ) |>.fun_add (hd6 ξ)) (hd7 ξ),
    evoBracket_add_left ((((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ)).fun_add
      (hd4 ξ) |>.fun_add (hd5 ξ)) (hd6 ξ),
    evoBracket_add_left (((hd1 ξ).fun_add (hd2 ξ)).fun_add (hd3 ξ) |>.fun_add (hd4 ξ)) (hd5 ξ),
    evoBracket_add_left ((hd1 ξ).fun_add (hd2 ξ) |>.fun_add (hd3 ξ)) (hd4 ξ),
    evoBracket_add_left ((hd1 ξ).fun_add (hd2 ξ)) (hd3 ξ),
    evoBracket_add_left (hd1 ξ) (hd2 ξ),
    evoBracket_smul_left c₁ (diff_symPhi1 ξ),
    evoBracket_smul_left c₂ (diff_symPhi2 ξ),
    evoBracket_smul_left c₃ (diff_symPhi3 ξ),
    evoBracket_smul_left c₄ (diff_symPhi4 ξ),
    evoBracket_smul_left c₅ (diff_symPhi5 ξ),
    hbr1, hbr2, hbr3, hbr4, hbr5, hbr6, hbr7, hbr8,
    genComb_smul c₁ hF₁ hF₂, genComb_smul c₂ hG₁ hG₂, genComb_smul c₃ hH₁ hH₂,
    genComb_smul c₄ hK₁ hK₂, genComb_smul c₅ hM₁ hM₂,
    genComb_add (contDiff_const.mul hF₁) (contDiff_const.mul hF₂)
      (contDiff_const.mul hG₁) (contDiff_const.mul hG₂),
    genComb_add ((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁))
      ((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂))
      (contDiff_const.mul hH₁) (contDiff_const.mul hH₂),
    genComb_add (((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁))
      (((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add (contDiff_const.mul hH₂))
      (contDiff_const.mul hK₁) (contDiff_const.mul hK₂),
    genComb_add ((((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁)).add (contDiff_const.mul hK₁))
      ((((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add
        (contDiff_const.mul hH₂)).add (contDiff_const.mul hK₂))
      (contDiff_const.mul hM₁) (contDiff_const.mul hM₂),
    genComb_add (((((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁)).add (contDiff_const.mul hK₁)).add (contDiff_const.mul hM₁))
      (((((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add
        (contDiff_const.mul hH₂)).add (contDiff_const.mul hK₂)).add (contDiff_const.mul hM₂))
      hN₁ hN₂,
    genComb_add ((((((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁)).add (contDiff_const.mul hK₁)).add
      (contDiff_const.mul hM₁)).add hN₁)
      ((((((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add
        (contDiff_const.mul hH₂)).add (contDiff_const.mul hK₂)).add
        (contDiff_const.mul hM₂)).add hN₂)
      hP₁ hP₂,
    genComb_add (((((((contDiff_const.mul hF₁).add (contDiff_const.mul hG₁)).add
      (contDiff_const.mul hH₁)).add (contDiff_const.mul hK₁)).add
      (contDiff_const.mul hM₁)).add hN₁).add hP₁)
      (((((((contDiff_const.mul hF₂).add (contDiff_const.mul hG₂)).add
        (contDiff_const.mul hH₂)).add (contDiff_const.mul hK₂)).add
        (contDiff_const.mul hM₂)).add hN₂).add hP₂)
      hQ₁ hQ₂]
  simp only [genComb, E₁, E₂, E₃]

/-! ### 3. Generator-Indexing Bridges Between Proposition 3 and Examples 1–2 -/

/-- Exact decomposition of the Example 1 generator `q = u - x u_x` (`Morozov_ncls_for_Euler_eq.tex`,
line 331) in terms of the Proposition 3 generators `\varphi_3 = -x u_x + y u_y` and
`\varphi_5 = -x u_x - y u_y + 2 u`: `q = \frac{1}{2}(\varphi_3 + \varphi_5)`. -/
theorem ex1Generator_eq_half_symPhi3_add_symPhi5 (u : Spacetime → ℝ) (z : Spacetime) :
    ex1Generator u z = (1 / 2 : ℝ) * (evalJet1 symPhi3 u z + evalJet1 symPhi5 u z) := by
  rw [ex1Generator_def, evalJet1_def, evalJet1_def, symPhi3_def, symPhi5_def, jet1Lift_def]
  dsimp
  ring

/-- Inequality distinguishing the Example 1 generator `q = u - x u_x` (labeled `\varphi_2` on
line 331 of `Morozov_ncls_for_Euler_eq.tex`) from Proposition 3's generator `\varphi_2 = -u_t`. -/
theorem printedEx1Label_ne_symPhi2 :
    ∃ (u : Spacetime → ℝ) (z : Spacetime), evalJet1 symPhi2 u z ≠ ex1Generator u z := by
  refine ⟨fun _ ↦ 1, 0, ?_⟩
  rw [evalJet1_def, symPhi2_def, ex1Generator_def, jet1Lift_def, dt_eq_pderiv, pderiv_const]
  norm_num

/-- Exact identification of the Example 2 generator `q = A(t)` (`Morozov_ncls_for_Euler_eq.tex`,
line 481) with Proposition 3's gauge symmetry generator `\varphi_8(A) = A(t)`. -/
theorem ex2Generator_eq_symPhi8 (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime) :
    ex2Generator A z = evalJet1 (symPhi8 A) u z := by
  rw [ex2Generator_def, evalJet1_def, symPhi8_def, jet1Lift_def]
  rfl

/-- Inequality distinguishing the Example 2 generator `q = A(t)` (labeled `\varphi_6` on line 481
of `Morozov_ncls_for_Euler_eq.tex`) from Proposition 3's generator `\varphi_6(A) = -A(t) u_x +
A'(t) y`. -/
theorem printedEx2Label_ne_symPhi6 :
    ∃ (A : ℝ → ℝ) (u : Spacetime → ℝ) (z : Spacetime),
      evalJet1 (symPhi6 A) u z ≠ ex2Generator A z := by
  refine ⟨fun _ ↦ 1, fun w ↦ w 1, 0, ?_⟩
  have hdx : dx (fun w : Spacetime ↦ w 1) 0 = 1 := by
    rw [dx_eq_pderiv, pderiv_coord]; norm_num
  rw [evalJet1_def, symPhi6_def, ex2Generator_def, jet1Lift_def]
  dsimp
  rw [hdx]
  norm_num

/-- Exact identification of Example 2's reduced nonlocal conservation 2-form `ex2NCL` with the
eighth member `omegaNCL 7` (corresponding to `\varphi_8(A) = A(t)`) of the Proposition 3 family
`omegaNCL`. -/
theorem ex2NCL_eq_omegaNCL_eight {lam mu eps : ℝ} {A : ℝ → ℝ} {u s : Spacetime → ℝ} {z : Spacetime}
    (hu : ContDiffAt ℝ 4 u z) (hs : ContDiffAt ℝ 3 s z) (hA : ContDiffAt ℝ 2 A (z 0))
    (hdux : dx (dxy u) z ≠ 0) :
    ex2NCL lam mu eps A u s z = omegaNCL 7 A lam mu eps u s z := by
  have hq : ex2Generator A = evalJet1 (symPhiFamily A 7) u := by
    ext w
    rw [ex2Generator_eq_symPhi8 A u w, symPhiFamily_def]
    rfl
  rw [ex2NCL_eq_reducedCL hu hs hA hdux, omegaNCL_def, hq]

/-! ### 4. Unconditional Non-Degenerate Contact Symmetry Witness -/

/-- Unconditional non-degenerate witness showing that `IsMainEqSolutionOn` and
`IsContactSymmetry` are jointly satisfied on `Set.univ` by the non-constant smooth exponential
solution `expWitnessU` and the smooth symmetry `symPhi1` with `u z ≠ 0` and
`evalJet1 Φ u z ≠ 0`. -/
theorem contactSymmetry_nondegenerate_witness :
    ∃ (U : Set Spacetime) (u : Spacetime → ℝ) (Φ : Jet1 → ℝ) (z : Spacetime),
      IsMainEqSolutionOn U u ∧ IsContactSymmetry Φ ∧ ContDiff ℝ ∞ Φ ∧ z ∈ U ∧
        evalJet1 Φ u z ≠ 0 ∧ u z ≠ 0 := by
  have hmain : IsMainEqSolutionOn Set.univ expWitnessU :=
    (isCoveringSolutionOn_iff.mp omegaNCL_coefficients_witness.1).1
  have hΦ : ContDiff ℝ ∞ symPhi1 := by
    rw [show symPhi1 = fun η : Jet1 ↦ -η 0 * η 4 - η 3 from funext symPhi1_def]
    exact ((contDiff_jcoord_inf 0).neg.mul (contDiff_jcoord_inf 4)).sub
      (contDiff_jcoord_inf 3)
  refine ⟨Set.univ, expWitnessU, symPhi1, 0, hmain, isContactSymmetry_symPhi1, hΦ, mem_univ 0,
    ?_, ?_⟩
  · rw [evalJet1_def, symPhi1_def, jet1Lift_def]
    simp [expWitnessU_def]
  · simp [expWitnessU_def]

end Papers.arxiv_2507_22578.EulerVorticity

end
