module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.CWENOWellBalancedBase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Single-Cell Third-Order CWENO Well-Balanced Accuracy Theorem

This module proves the uniform single-cell accuracy estimate `cwenoAwb3_cell_approx` for
`cwenoAwb3WbRec` across cells `d` in the 5-cell neighborhood of `meshCoupledCell`, bounding the
water depth away from zero, momenta by $O(|\epsilon|)$, pointwise state / modified pressure /
Step-1 `phσ` errors by $O(|\epsilon|^3)$, and gradient errors by $O(|\epsilon|^2)$.

## Main declarations

- `cwenoAwb3_cell_approx`: uniform $O(|\epsilon|^3)$ value and $O(|\epsilon|^2)$ gradient accuracy
  for `cwenoAwb3WbRec` on `[d.θc ± 2 d.dθ] × [d.φc ± 2 d.dφ]`.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1 and 4.2.3.

## Formalization Notes

None (all results here are proved under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2510_16002

open NumericalAnalysis.FiniteVolume
open scoped Matrix

private lemma shiftQuadCoeffs2D_smul (δθ δφ ε : ℝ) (w : Fin 6 → ℝ) (j : Fin 6) :
    shiftQuadCoeffs2D δθ δφ (ε • w) j = ε * shiftQuadCoeffs2D δθ δφ w j := by
  rw [shiftQuadCoeffs2D_def, shiftQuadCoeffs2D_def]
  fin_cases j <;> simp <;> ring

private lemma awb3_pt_box (P : SphericalParams)
    (θi φi cθ cφ hi : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (_hhi : 0 < hi) (_hσi : 0 < sigmaCoord φi)
    (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v)
    (ε r : ℝ) (hr_eq : r = |ε|) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcmθHi : (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ ≤ max cθ cφ * r)
    (hcmφHi : (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ ≤ max cθ cφ * r)
    (hrσ : 3 * max cθ cφ * r ≤ sigmaCoord φi / 2)
    (hrη : (P.R * (2 * |P.Ω|) / P.g) * ((∑ j : Fin 6, (|u j| + |v j|)) *
        (1 + 6 * max cθ cφ + 27 * (max cθ cφ) ^ 2)) * (6 * max cθ cφ) * r ≤ hi / 2)
    (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 3 * (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hy2 : |y.2 - φi| ≤ 3 * (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ) :
    let C0 := max cθ cφ
    let σMin := sigmaCoord φi / 2
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Mdv := Mu * (2 + 18 * C0)
    let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
    let hStar := awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ y.1 y.2
    let uε := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2
    let vε := awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ y.1 y.2
    σMin ≤ sigmaCoord y.2 ∧ sigmaCoord y.2 ≤ 1 ∧
    |hStar - hi| ≤ Mη * r ^ 2 ∧ hi / 2 ≤ hStar ∧ hStar ≤ (3 / 2) * hi ∧
    |uε| ≤ Mv * r ∧ |vε| ≤ Mv * r ∧
    |uε - awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ θi φi| ≤
      Mdv * (6 * C0) * r ^ 2 ∧
    |vε - awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ θi φi| ≤
      Mdv * (6 * C0) * r ^ 2 := by
  intro C0 σMin Mu Mv Mdv Mη cm hStar uε vε
  have hC0 : 0 ≤ C0 := (hcθ.trans_le (le_max_left _ _)).le
  have hvb := localVel3_box_bounds u v hdiv C0 hC0
  have hηb := localEta3_zero_box_bound P u v hdiv C0 hC0
  have hMη : 0 ≤ Mη := hηb.1
  have hbox_uv := hvb.2.2.2 cm r hr hr1 hcmθHi hcmφHi
  have hbox_η := hηb.2 cm r hr hr1 hcmθHi hcmφHi
  have hyφ : |y.2 - φi| ≤ 3 * C0 * r := by
    calc |y.2 - φi| ≤ 3 * cm.dφ := hy2
      _ ≤ 3 * (C0 * r) := mul_le_mul_of_nonneg_left hcmφHi (by norm_num)
      _ = 3 * C0 * r := by ring
  have hσ_lo : σMin ≤ sigmaCoord y.2 := by
    have hc := (Real.abs_cos_sub_cos_le y.2 φi).trans (hyφ.trans hrσ)
    rw [← sigmaCoord_def, ← sigmaCoord_def] at hc
    have h1 : -(sigmaCoord φi / 2) ≤ sigmaCoord y.2 - sigmaCoord φi := (abs_le.mp hc).1
    dsimp only [σMin]; linarith only [h1]
  have hσ_hi : sigmaCoord y.2 ≤ 1 := by rw [sigmaCoord_def]; exact Real.cos_le_one _
  have hη_b : |localEta3 P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ y.1 y.2| ≤ Mη * r :=
    hbox_η y hy1 hy2
  have hh_sub : |hStar - hi| ≤ Mη * r ^ 2 := by
    dsimp only [hStar]; rw [awbHeight3_eq_add_mul, add_sub_cancel_left, abs_mul, ← hr_eq]
    calc r * |localEta3 P 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _|
        ≤ r * (Mη * r) := mul_le_mul_of_nonneg_left hη_b hr.le
      _ = Mη * r ^ 2 := by ring
  have hr2_le : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1 hr.le
      _ = r := one_mul r
  have hh_sub' : |hStar - hi| ≤ hi / 2 :=
    hh_sub.trans ((mul_le_mul_of_nonneg_left hr2_le hMη).trans hrη)
  have hh_lo : hi / 2 ≤ hStar := by linarith only [(abs_le.mp hh_sub').1]
  have hh_hi : hStar ≤ (3 / 2) * hi := by linarith only [(abs_le.mp hh_sub').2]
  have huv := hbox_uv.2 y hy1 hy2
  have hu_b : |uε| ≤ Mv * r := by
    dsimp only [uε]; rw [awbVelTheta3_def, abs_mul, ← hr_eq]
    exact (mul_le_mul_of_nonneg_left huv.1 hr.le).trans_eq (mul_comm _ _)
  have hv_b : |vε| ≤ Mv * r := by
    dsimp only [vε]; rw [awbSigmaVelPhi3_def, abs_mul, ← hr_eq]
    exact (mul_le_mul_of_nonneg_left huv.2.1 hr.le).trans_eq (mul_comm _ _)
  have hsum_d : |y.1 - θi| + |y.2 - φi| ≤ 6 * C0 * r := by
    have hyθ : |y.1 - θi| ≤ 3 * C0 * r :=
      hy1.trans ((mul_le_mul_of_nonneg_left hcmθHi (by norm_num)).trans_eq (by ring))
    linarith only [hyθ, hyφ]
  have hu_osc : |uε - awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      θi φi cm.dθ cm.dφ θi φi| ≤ Mdv * (6 * C0) * r ^ 2 := by
    dsimp only [uε]; rw [awbVelTheta3_def, awbVelTheta3_def, ← mul_sub, abs_mul, ← hr_eq]
    calc r * |_| ≤ r * (Mdv * (|y.1 - θi| + |y.2 - φi|)) :=
          mul_le_mul_of_nonneg_left huv.2.2.1 hr.le
      _ ≤ r * (Mdv * (6 * C0 * r)) := by gcongr
      _ = Mdv * (6 * C0) * r ^ 2 := by ring
  have hv_osc : |vε - awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
      θi φi cm.dθ cm.dφ θi φi| ≤ Mdv * (6 * C0) * r ^ 2 := by
    dsimp only [vε]; rw [awbSigmaVelPhi3_def, awbSigmaVelPhi3_def, ← mul_sub, abs_mul, ← hr_eq]
    calc r * |_| ≤ r * (Mdv * (|y.1 - θi| + |y.2 - φi|)) :=
          mul_le_mul_of_nonneg_left huv.2.2.2 hr.le
      _ ≤ r * (Mdv * (6 * C0 * r)) := by gcongr
      _ = Mdv * (6 * C0) * r ^ 2 := by ring
  exact ⟨hσ_lo, hσ_hi, hh_sub, hh_lo, hh_hi, hu_b, hv_b, hu_osc, hv_osc⟩

private lemma vel_avg_cov_id (d : CartesianCell2D) (k : Fin 9) (hi φi u0c : ℝ)
    (w0f : ℝ × ℝ → Fin 3 → ℝ) (uf : ℝ × ℝ → ℝ)
    (h1 : gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 1) =
      gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0 * uf y))
    (hpos : gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) ≠ 0) :
    gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 1) /
        gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) -
      gauss2x2CellRule.applyOn (stencil9 d k) uf =
      (gauss2x2CellRule.applyOn (stencil9 d k)
          (fun y ↦ (w0f y 0 - hi * sigmaCoord φi) * (uf y - u0c)) -
        gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0 - hi * sigmaCoord φi) *
          gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ uf y - u0c)) /
        gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) := by
  have hf1 : (fun y ↦ (w0f y 0 - hi * sigmaCoord φi) * (uf y - u0c)) =
      fun y ↦ (w0f y 0 * uf y - u0c * w0f y 0) -
        (hi * sigmaCoord φi * uf y - hi * sigmaCoord φi * u0c) := by ext y; ring
  have hf2 : (fun y ↦ w0f y 0 - hi * sigmaCoord φi) =
      fun y ↦ w0f y 0 - hi * sigmaCoord φi := rfl
  have hnum : gauss2x2CellRule.applyOn (stencil9 d k)
        (fun y ↦ (w0f y 0 - hi * sigmaCoord φi) * (uf y - u0c)) =
      (gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 1) -
        u0c * gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0)) -
      (hi * sigmaCoord φi * gauss2x2CellRule.applyOn (stencil9 d k) uf -
        hi * sigmaCoord φi * u0c) := by
    rw [hf1, gauss2x2_applyOn_sub, gauss2x2_applyOn_sub, gauss2x2_applyOn_sub,
      ← h1, gauss2x2_applyOn_const_mul, gauss2x2_applyOn_const_mul, gauss2x2_applyOn_const]
  rw [hnum, hf2, gauss2x2_applyOn_sub, gauss2x2_applyOn_const, gauss2x2_applyOn_sub,
    gauss2x2_applyOn_const]
  field_simp [hpos]; ring

private lemma sigma_vel_avg_cov_id (d : CartesianCell2D) (k : Fin 9) (hi : ℝ)
    (w0f : ℝ × ℝ → Fin 3 → ℝ) (hf vf : ℝ × ℝ → ℝ)
    (h1 : gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 2) =
      gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ hf y * vf y))
    (h2 : gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) =
      gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ hf y * sigmaCoord y.2))
    (hpos : gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) ≠ 0) :
    gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ sigmaCoord y.2) *
        (gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 2) /
          gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0)) -
      gauss2x2CellRule.applyOn (stencil9 d k) vf =
      (gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ sigmaCoord y.2) *
          gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ (hf y - hi) * vf y) -
        gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ (hf y - hi) * sigmaCoord y.2) *
          gauss2x2CellRule.applyOn (stencil9 d k) vf) /
        gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0f y 0) := by
  have hf1 : (fun y ↦ (hf y - hi) * vf y) = fun y ↦ hf y * vf y - hi * vf y := by ext y; ring
  have hf2 : (fun y ↦ (hf y - hi) * sigmaCoord y.2) =
      fun y ↦ hf y * sigmaCoord y.2 - hi * sigmaCoord y.2 := by ext y; ring
  rw [hf1, hf2, gauss2x2_applyOn_sub, gauss2x2_applyOn_sub, gauss2x2_applyOn_const_mul,
    gauss2x2_applyOn_const_mul, ← h1, ← h2]
  field_simp [hpos]; ring

private lemma cwenoAwb3_vel_step
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hdiv_proj : ∀ a b : Fin 6 → ℝ, IsDivFreeCoeffs3 (proj a b).1 (proj a b).2)
    (Lproj : ℝ) (hLproj0 : 0 ≤ Lproj)
    (hLproj : ∀ (u' v' u0 v0 : Fin 6 → ℝ), IsDivFreeCoeffs3 u0 v0 →
      ∀ e0 e1 e2 : ℝ,
        |u' 0 - u0 0| ≤ e0 → |v' 0 - v0 0| ≤ e0 →
        |u' 1 - u0 1| ≤ e1 → |u' 2 - u0 2| ≤ e1 →
        |v' 1 - v0 1| ≤ e1 → |v' 2 - v0 2| ≤ e1 →
        |u' 3 - u0 3| ≤ e2 → |u' 4 - u0 4| ≤ e2 → |u' 5 - u0 5| ≤ e2 →
        |v' 3 - v0 3| ≤ e2 → |v' 4 - v0 4| ≤ e2 → |v' 5 - v0 5| ≤ e2 →
        let uR := (proj u' v').1
        let vR := (proj u' v').2
        (|uR 0 - u0 0| ≤ e0 ∧ |vR 0 - v0 0| ≤ e0) ∧
        (|uR 1 - u0 1| ≤ Lproj * e1 ∧ |uR 2 - u0 2| ≤ Lproj * e1 ∧
         |vR 1 - v0 1| ≤ Lproj * e1 ∧ |vR 2 - v0 2| ≤ Lproj * e1) ∧
        (|uR 3 - u0 3| ≤ Lproj * e2 ∧ |uR 4 - u0 4| ≤ Lproj * e2 ∧ |uR 5 - u0 5| ≤ Lproj * e2 ∧
         |vR 3 - v0 3| ≤ Lproj * e2 ∧ |vR 4 - v0 4| ≤ Lproj * e2 ∧ |vR 5 - v0 5| ≤ Lproj * e2))
    (P : SphericalParams)
    (εWeno θi φi cθ cφ hi : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (_hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v)
    (ε r : ℝ) (hr_eq : r = |ε|) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrc : max cθ cφ * r ≤ 1)
    (hrσ : 3 * max cθ cφ * r ≤ sigmaCoord φi / 2)
    (hrη : (P.R * (2 * |P.Ω|) / P.g) * ((∑ j : Fin 6, (|u j| + |v j|)) *
        (1 + 6 * max cθ cφ + 27 * (max cθ cφ) ^ 2)) * (6 * max cθ cφ) * r ≤ hi / 2)
    (d : CartesianCell2D)
    (hdθ_eq : d.dθ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hdφ_eq : d.dφ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (hθd : |d.θc - θi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hφd : |d.φc - φi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ) :
    let cLo := min cθ cφ
    let C0 := max cθ cφ
    let σMin := sigmaCoord φi / 2
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Mdv := Mu * (2 + 18 * C0)
    let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
    let hσLo := (hi / 2) * σMin
    let Bvel := (2 * (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) + 2 * Mη * Mv) / hσLo
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
    let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      θi φi cm.dθ cm.dφ
    let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
    let hσBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ w0 y 0)
    let σBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ sigmaCoord y.2)
    let uθBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ w0 y 1) / hσBar k
    let σuφBar : Fin 9 → ℝ := fun k ↦ σBar k * (avg9 k (fun y ↦ w0 y 2) / hσBar k)
    let τu := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ uθBar)
    let τv := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ σuφBar)
    let u' := cwenoCoeffs2D εWeno τu d.θc d.φc d.dθ d.dφ uθBar
    let v' := cwenoCoeffs2D εWeno τv d.θc d.φc d.dθ d.dφ σuφBar
    let uR := (proj u' v').1
    let vR := (proj u' v').2
    (∀ k : Fin 9, hσLo ≤ hσBar k) ∧
    (∀ K0v K1v K2v Kvv Kdv : ℝ,
      0 ≤ K0v → 0 ≤ K1v → 0 ≤ K2v → 0 ≤ Kvv → 0 ≤ Kdv →
      (∀ (d' : CartesianCell2D) (r' : ℝ) (c0 : Fin 6 → ℝ) (err : Fin 9 → ℝ),
        0 < r' → r' ≤ 1 → d'.dθ ≤ 1 → d'.dφ ≤ 1 →
        cLo * r' ≤ d'.dθ → d'.dθ ≤ C0 * r' → cLo * r' ≤ d'.dφ → d'.dφ ≤ C0 * r' →
        (∀ j : Fin 6, |c0 j| ≤ Mv) → (∀ k : Fin 9, |err k| ≤ Bvel * r' ^ 3) →
        let ud : Fin 9 → ℝ := fun k ↦
          gauss2x2CellRule.applyOn (stencil9 d' k) (evalQuadBasis2D d'.θc d'.φc d'.dθ d'.dφ c0) +
            err k
        let τd := wenoZTau (cwenoSmoothness2D d'.θc d'.φc d'.dθ d'.dφ ud)
        let cHat := cwenoCoeffs2D εWeno τd d'.θc d'.φc d'.dθ d'.dφ ud
        (|(cHat - c0) 0| ≤ K0v * r' ^ 3 ∧
         |(cHat - c0) 1| ≤ K1v * r' ^ 2 ∧ |(cHat - c0) 2| ≤ K1v * r' ^ 2 ∧
         |(cHat - c0) 3| ≤ K2v * r' ∧ |(cHat - c0) 4| ≤ K2v * r' ∧
         |(cHat - c0) 5| ≤ K2v * r') ∧
        ∀ x : ℝ × ℝ, |x.1 - d'.θc| ≤ 2 * d'.dθ → |x.2 - d'.φc| ≤ 2 * d'.dφ →
          |cwenoRecon2D εWeno τd d'.θc d'.φc d'.dθ d'.dφ x ud -
              evalQuadBasis2D d'.θc d'.φc d'.dθ d'.dφ c0 x| ≤ Kvv * r' ^ 3 ∧
          |deriv (fun θ' ↦ cwenoRecon2D εWeno τd d'.θc d'.φc d'.dθ d'.dφ (θ', x.2) ud) x.1 -
              deriv (fun θ' ↦ evalQuadBasis2D d'.θc d'.φc d'.dθ d'.dφ c0 (θ', x.2)) x.1| ≤
            Kdv * r' ^ 2 ∧
          |deriv (fun φ' ↦ cwenoRecon2D εWeno τd d'.θc d'.φc d'.dθ d'.dφ (x.1, φ') ud) x.2 -
              deriv (fun φ' ↦ evalQuadBasis2D d'.θc d'.φc d'.dθ d'.dφ c0 (x.1, φ')) x.2| ≤
            Kdv * r' ^ 2) →
      ∀ y : ℝ × ℝ, |y.1 - d.θc| ≤ 2 * d.dθ → |y.2 - d.φc| ≤ 2 * d.dφ →
        |localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ y.1 y.2 -
            awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2| ≤
          (K0v + 4 * C0 * (Lproj * K1v) + 12 * C0 ^ 2 * (Lproj * K2v)) * r ^ 3 ∧
        |localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
            d.θc d.φc d.dθ d.dφ y.1 y.2 -
            awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ y.1 y.2| ≤
          (K0v + 4 * C0 * (Lproj * K1v) + 12 * C0 ^ 2 * (Lproj * K2v)) * r ^ 3) := by
  intro cLo C0 σMin Mu Mv Mdv Mη hσLo Bvel cm w0 avg9 hσBar σBar uθBar σuφBar
    τu τv u' v' uR vR
  have hε0 : ε ≠ 0 := by intro h0; subst h0; simp at hr_eq; linarith
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hσMin : 0 < σMin := by dsimp only [σMin]; positivity
  have hhσLo : 0 < hσLo := mul_pos (by positivity) hσMin
  have hvb := localVel3_box_bounds u v hdiv C0 hC0.le
  have hMv : 0 ≤ Mv := hvb.2.1; have hMdv : 0 ≤ Mdv := hvb.2.2.1
  have hηb := localEta3_zero_box_bound P u v hdiv C0 hC0.le
  have hMη : 0 ≤ Mη := hηb.1
  have hdθ_cm : cm.dθ = cθ * r := by
    dsimp only [cm]; rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0, hr_eq]
  have hdφ_cm : cm.dφ = cφ * r := by
    dsimp only [cm]; rw [meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0, hr_eq]
  have hθLo : cLo * r ≤ d.dθ := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hθHi : d.dθ ≤ C0 * r := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hφLo : cLo * r ≤ d.dφ := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
  have hφHi : d.dφ ≤ C0 * r := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  have hdθ1 : d.dθ ≤ 1 := hθHi.trans hrc
  have hdφ1 : d.dφ ≤ 1 := hφHi.trans hrc
  have hcmθHi : cm.dθ ≤ C0 * r := hdθ_eq ▸ hθHi
  have hcmφHi : cm.dφ ≤ C0 * r := hdφ_eq ▸ hφHi
  have hbox_uv := hvb.2.2.2 cm r hr hr1 hcmθHi hcmφHi
  have hpt_box (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 3 * cm.dθ) (hy2 : |y.2 - φi| ≤ 3 * cm.dφ) :=
    awb3_pt_box P θi φi cθ cφ hi hcθ hcφ hhi hσi u v hdiv ε r hr_eq hr hr1
      hcmθHi hcmφHi hrσ hrη y hy1 hy2
  have hhσBar_ge (k : Fin 9) : hσLo ≤ hσBar k := by
    dsimp only [hσBar, avg9]; rw [CellQuadRule.applyOn_def]
    calc hσLo = ∑ _l : Fin 4, (1 / 4 : ℝ) * hσLo := by simp
      _ ≤ ∑ l : Fin 4, gauss2x2CellRule.weights l •
            w0 (cellQuadPoint (stencil9 d k) gauss2x2CellRule l) 0 :=
          Finset.sum_le_sum fun l _ ↦ by
            rw [gauss2x2CellRule_weights, smul_eq_mul]
            have hpt := gauss2x2_stencil9_point_dist cm d hdθ_eq hdφ_eq hθd hφd k l
            have hb := hpt_box _ hpt.2.2.1 hpt.2.2.2
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            dsimp only [w0, hσLo]; rw [awbState3_zero]
            exact mul_le_mul hb.2.2.2.1 hb.1 hσMin.le (by linarith only [hhi, hb.2.2.2.1])
  refine ⟨hhσBar_ge, fun K0v K1v K2v Kvv Kdv hK0v hK1v hK2v hKvv hKdv hcw_vel ↦ ?_⟩
  let c0u : Fin 6 → ℝ := shiftQuadCoeffs2D (d.θc - θi) (d.φc - φi) (ε • u)
  let c0v : Fin 6 → ℝ := shiftQuadCoeffs2D (d.θc - θi) (d.φc - φi) (ε • v)
  have hdiv_sh : IsDivFreeCoeffs3 c0u c0v :=
    isDivFreeCoeffs3_shiftQuadCoeffs2D (awb3_divFreeCoeffs_and_eval hdiv ε θi φi
      cm.dθ cm.dφ θi φi).1 (d.θc - θi) (d.φc - φi)
  have hc0u_eval (y : ℝ × ℝ) : evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0u y =
      awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2 := by
    have h1 : θi + (d.θc - θi) = d.θc := by ring
    have h2 : φi + (d.φc - φi) = d.φc := by ring
    have he := evalQuadBasis2D_shiftQuadCoeffs2D θi φi cm.dθ cm.dφ (d.θc - θi) (d.φc - φi)
      (ε • u) y
    rw [h1, h2] at he; dsimp only [c0u]; rw [hdθ_eq, hdφ_eq, he]
    exact (awb3_divFreeCoeffs_and_eval hdiv ε θi φi cm.dθ cm.dφ y.1 y.2).2.2.1
  have hc0v_eval (y : ℝ × ℝ) : evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0v y =
      awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ y.1 y.2 := by
    have h1 : θi + (d.θc - θi) = d.θc := by ring
    have h2 : φi + (d.φc - φi) = d.φc := by ring
    have he := evalQuadBasis2D_shiftQuadCoeffs2D θi φi cm.dθ cm.dφ (d.θc - θi) (d.φc - φi)
      (ε • v) y
    rw [h1, h2] at he; dsimp only [c0v]; rw [hdθ_eq, hdφ_eq, he]
    exact (awb3_divFreeCoeffs_and_eval hdiv ε θi φi cm.dθ cm.dφ y.1 y.2).2.2.2
  have hc0_bnd : (∀ j : Fin 6, |c0u j| ≤ Mv) ∧ (∀ j : Fin 6, |c0v j| ≤ Mv) := by
    have hb := hbox_uv.1 d hθd hφd
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [c0u]; rw [shiftQuadCoeffs2D_smul, abs_mul, ← hr_eq]
      exact (mul_le_mul hr1 (hb j).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · dsimp only [c0v]; rw [shiftQuadCoeffs2D_smul, abs_mul, ← hr_eq]
      exact (mul_le_mul hr1 (hb j).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have herr_vel (k : Fin 9) :
      |uθBar k - avg9 k (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0u)| ≤ Bvel * r ^ 3 ∧
      |σuφBar k - avg9 k (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0v)| ≤ Bvel * r ^ 3 := by
    have hhσ_pos : 0 < hσBar k := lt_of_lt_of_le hhσLo (hhσBar_ge k)
    let u_f : ℝ × ℝ → ℝ := evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0u
    let v_f : ℝ × ℝ → ℝ := evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0v
    let h_f : ℝ × ℝ → ℝ := fun y ↦
      awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ y.1 y.2
    have hσ_pt (l : Fin 4) := gauss2x2_stencil9_point_dist cm d hdθ_eq hdφ_eq hθd hφd k l
    have hpt (l : Fin 4) := hpt_box _ (hσ_pt l).2.2.1 (hσ_pt l).2.2.2
    have hr2_le : r ^ 2 ≤ r := by
      calc r ^ 2 = r * r := sq r
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1 hr.le
        _ = r := one_mul r
    have h_hσ_osc (l : Fin 4) :
        let y := cellQuadPoint (stencil9 d k) gauss2x2CellRule l
        |w0 y 0 - hi * sigmaCoord φi| ≤ (Mη + 3 * hi * C0) * r := by
      intro y
      have hb := hpt l
      have hcos : |sigmaCoord y.2 - sigmaCoord φi| ≤ 3 * C0 * r := by
        rw [sigmaCoord_def, sigmaCoord_def]
        exact (Real.abs_cos_sub_cos_le y.2 φi).trans
          ((hσ_pt l).2.2.2.trans ((mul_le_mul_of_nonneg_left hcmφHi (by norm_num)).trans_eq
            (by ring)))
      have hsub : w0 y 0 - hi * sigmaCoord φi =
          (h_f y - hi) * sigmaCoord y.2 + hi * (sigmaCoord y.2 - sigmaCoord φi) := by
        dsimp only [w0, h_f]; rw [awbState3_zero]; ring
      rw [hsub]
      have t1 : |(h_f y - hi) * sigmaCoord y.2| ≤ Mη * r := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hb.1)]
        calc |h_f y - hi| * sigmaCoord y.2 ≤ (Mη * r ^ 2) * 1 :=
              mul_le_mul hb.2.2.1 hb.2.1 (lt_of_lt_of_le hσMin hb.1).le
                (mul_nonneg hMη (sq_nonneg r))
          _ = Mη * r ^ 2 := mul_one _
          _ ≤ Mη * r := mul_le_mul_of_nonneg_left hr2_le hMη
      have t2 : |hi * (sigmaCoord y.2 - sigmaCoord φi)| ≤ 3 * hi * C0 * r := by
        rw [abs_mul, abs_of_pos hhi]
        exact (mul_le_mul_of_nonneg_left hcos hhi.le).trans_eq (by ring)
      exact (abs_add_le _ _).trans (by linarith only [t1, t2])
    constructor
    · let u0c := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        θi φi cm.dθ cm.dφ θi φi
      have h1 : avg9 k (fun y ↦ w0 y 1) = avg9 k (fun y ↦ w0 y 0 * u_f y) := by
        dsimp only [avg9]; congr 1; ext y; dsimp only [w0]
        rw [awbState3_zero, awbState3_one]; dsimp only [u_f]; rw [hc0u_eval y]
      have hnum : uθBar k - avg9 k u_f =
          (avg9 k (fun y ↦ (w0 y 0 - hi * sigmaCoord φi) * (u_f y - u0c)) -
            avg9 k (fun y ↦ w0 y 0 - hi * sigmaCoord φi) * avg9 k (fun y ↦ u_f y - u0c)) /
            hσBar k :=
        vel_avg_cov_id d k hi φi u0c w0 u_f h1 hhσ_pos.ne'
      rw [hnum, abs_div, abs_of_pos hhσ_pos]
      have b1 : |avg9 k (fun y ↦ (w0 y 0 - hi * sigmaCoord φi) * (u_f y - u0c))| ≤
          (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3 := by
        exact abs_gauss2x2_applyOn_le _ _ fun l ↦ by
          rw [abs_mul]
          calc |w0 _ 0 - hi * sigmaCoord φi| * |u_f _ - u0c|
              ≤ ((Mη + 3 * hi * C0) * r) * (Mdv * (6 * C0) * r ^ 2) :=
                mul_le_mul (h_hσ_osc l) (by
                  dsimp only [u_f]; rw [hc0u_eval]; exact (hpt l).2.2.2.2.2.2.2.1)
                  (abs_nonneg _) (by positivity)
            _ = (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3 := by ring
      have b2 : |avg9 k (fun y ↦ w0 y 0 - hi * sigmaCoord φi)| ≤ (Mη + 3 * hi * C0) * r :=
        abs_gauss2x2_applyOn_le _ _ h_hσ_osc
      have b3 : |avg9 k (fun y ↦ u_f y - u0c)| ≤ Mdv * (6 * C0) * r ^ 2 :=
        abs_gauss2x2_applyOn_le _ _ fun l ↦ by
          dsimp only [u_f]; rw [hc0u_eval]; exact (hpt l).2.2.2.2.2.2.2.1
      have hnum_b : |avg9 k (fun y ↦ (w0 y 0 - hi * sigmaCoord φi) * (u_f y - u0c)) -
          avg9 k (fun y ↦ w0 y 0 - hi * sigmaCoord φi) * avg9 k (fun y ↦ u_f y - u0c)| ≤
          2 * (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3 := by
        have hpr : |avg9 k (fun y ↦ w0 y 0 - hi * sigmaCoord φi) *
            avg9 k (fun y ↦ u_f y - u0c)| ≤ (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3 := by
          rw [abs_mul]
          exact (mul_le_mul b2 b3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
        exact (abs_sub _ _).trans (by linarith only [b1, hpr])
      have hB_nn : 0 ≤ 2 * Mη * Mv * r ^ 3 := by positivity
      calc _ ≤ (2 * (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3) / hσLo :=
            div_le_div₀ (by positivity) hnum_b hhσLo (hhσBar_ge k)
        _ ≤ Bvel * r ^ 3 := by
            dsimp only [Bvel]; rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith only [hB_nn]) hhσLo.le
    · have h1 : avg9 k (fun y ↦ w0 y 2) = avg9 k (fun y ↦ h_f y * v_f y) := by
        dsimp only [avg9]; congr 1; ext y; dsimp only [w0, h_f]
        rw [awbState3_two]; dsimp only [v_f]; rw [hc0v_eval y]
      have h2 : avg9 k (fun y ↦ w0 y 0) = avg9 k (fun y ↦ h_f y * sigmaCoord y.2) := by
        dsimp only [avg9]; congr 1
      have hnum : σuφBar k - avg9 k v_f =
          (avg9 k (fun y ↦ sigmaCoord y.2) * avg9 k (fun y ↦ (h_f y - hi) * v_f y) -
            avg9 k (fun y ↦ (h_f y - hi) * sigmaCoord y.2) * avg9 k v_f) / hσBar k :=
        sigma_vel_avg_cov_id d k hi w0 h_f v_f h1 h2 hhσ_pos.ne'
      rw [hnum, abs_div, abs_of_pos hhσ_pos]
      have bσ : |avg9 k (fun y ↦ sigmaCoord y.2)| ≤ 1 :=
        abs_gauss2x2_applyOn_le _ _ fun l ↦ by rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
      have b1 : |avg9 k (fun y ↦ (h_f y - hi) * v_f y)| ≤ Mη * Mv * r ^ 3 := by
        exact abs_gauss2x2_applyOn_le _ _ fun l ↦ by
          rw [abs_mul]
          calc |h_f _ - hi| * |v_f _|
              ≤ (Mη * r ^ 2) * (Mv * r) :=
                mul_le_mul (hpt l).2.2.1
                  (by dsimp only [v_f]; rw [hc0v_eval]; exact (hpt l).2.2.2.2.2.2.1)
                  (abs_nonneg _) (mul_nonneg hMη (sq_nonneg r))
            _ = Mη * Mv * r ^ 3 := by ring
      have b2 : |avg9 k (fun y ↦ (h_f y - hi) * sigmaCoord y.2)| ≤ Mη * r ^ 2 := by
        exact abs_gauss2x2_applyOn_le _ _ fun l ↦ by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hσMin (hpt l).1)]
          exact (mul_le_mul (hpt l).2.2.1 (hpt l).2.1
            (lt_of_lt_of_le hσMin (hpt l).1).le (mul_nonneg hMη (sq_nonneg r))).trans_eq
            (mul_one _)
      have bv : |avg9 k v_f| ≤ Mv * r :=
        abs_gauss2x2_applyOn_le _ _ fun l ↦ by
          dsimp only [v_f]; rw [hc0v_eval]; exact (hpt l).2.2.2.2.2.2.1
      have hnum_b : |avg9 k (fun y ↦ sigmaCoord y.2) * avg9 k (fun y ↦ (h_f y - hi) * v_f y) -
          avg9 k (fun y ↦ (h_f y - hi) * sigmaCoord y.2) * avg9 k v_f| ≤
          2 * Mη * Mv * r ^ 3 := by
        have p1 : |avg9 k (fun y ↦ sigmaCoord y.2) * avg9 k (fun y ↦ (h_f y - hi) * v_f y)| ≤
            Mη * Mv * r ^ 3 := by
          rw [abs_mul]; exact (mul_le_mul bσ b1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have p2 : |avg9 k (fun y ↦ (h_f y - hi) * sigmaCoord y.2) * avg9 k v_f| ≤
            Mη * Mv * r ^ 3 := by
          rw [abs_mul]; exact (mul_le_mul b2 bv (abs_nonneg _) (by positivity)).trans_eq (by ring)
        exact (abs_sub _ _).trans (by linarith only [p1, p2])
      have hB_nn : 0 ≤ 2 * (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) * r ^ 3 := by positivity
      calc _ ≤ (2 * Mη * Mv * r ^ 3) / hσLo :=
            div_le_div₀ (by positivity) hnum_b hhσLo (hhσBar_ge k)
        _ ≤ Bvel * r ^ 3 := by
            dsimp only [Bvel]; rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (by linarith only [hB_nn]) hhσLo.le
  let err_u : Fin 9 → ℝ := fun k ↦ uθBar k - avg9 k (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0u)
  let err_v : Fin 9 → ℝ := fun k ↦ σuφBar k - avg9 k (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0v)
  have hu_split : uθBar = fun k ↦
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0u) +
        err_u k := funext fun k ↦ by dsimp only [err_u]; ring
  have hv_split : σuφBar = fun k ↦
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0v) +
        err_v k := funext fun k ↦ by dsimp only [err_v]; ring
  have hcw_u := hcw_vel d r c0u err_u hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi
    hc0_bnd.1 (fun k ↦ (herr_vel k).1)
  have hcw_v := hcw_vel d r c0v err_v hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi
    hc0_bnd.2 (fun k ↦ (herr_vel k).2)
  rw [← hu_split] at hcw_u; rw [← hv_split] at hcw_v
  have hproj := hLproj u' v' c0u c0v hdiv_sh (K0v * r ^ 3) (K1v * r ^ 2) (K2v * r)
    hcw_u.1.1 hcw_v.1.1 hcw_u.1.2.1 hcw_u.1.2.2.1 hcw_v.1.2.1 hcw_v.1.2.2.1
    hcw_u.1.2.2.2.1 hcw_u.1.2.2.2.2.1 hcw_u.1.2.2.2.2.2
    hcw_v.1.2.2.2.1 hcw_v.1.2.2.2.2.1 hcw_v.1.2.2.2.2.2
  have hdiv_R : IsDivFreeCoeffs3 uR vR := hdiv_proj u' v'
  have huvR_eval (y : ℝ × ℝ) :
      evalQuadBasis2D d.θc d.φc d.dθ d.dφ uR y =
        localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ y.1 y.2 ∧
      evalQuadBasis2D d.θc d.φc d.dθ d.dφ vR y =
        localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
          d.θc d.φc d.dθ d.dφ y.1 y.2 :=
    evalQuadBasis2D_eq_localGeostrophic3_of_isDivFree hdiv_R d.θc d.φc d.dθ d.dφ y.1 y.2
  intro y hy1 hy2
  rw [← (huvR_eval y).1, ← (huvR_eval y).2, ← hc0u_eval y, ← hc0v_eval y]
  exact ⟨localVel_sub_of_coeffs_le d c0u uR r C0 K0v (Lproj * K1v) (Lproj * K2v)
      hr hC0.le (mul_nonneg hLproj0 hK1v) (mul_nonneg hLproj0 hK2v) hθHi hφHi
      hproj.1.1 (hproj.2.1.1.trans_eq (by ring)) (hproj.2.1.2.1.trans_eq (by ring))
      (hproj.2.2.1.trans_eq (by ring)) (hproj.2.2.2.1.trans_eq (by ring))
      (hproj.2.2.2.2.1.trans_eq (by ring)) y hy1 hy2,
    localVel_sub_of_coeffs_le d c0v vR r C0 K0v (Lproj * K1v) (Lproj * K2v)
      hr hC0.le (mul_nonneg hLproj0 hK1v) (mul_nonneg hLproj0 hK2v) hθHi hφHi
      hproj.1.2 (hproj.2.1.2.2.1.trans_eq (by ring)) (hproj.2.1.2.2.2.trans_eq (by ring))
      (hproj.2.2.2.2.2.1.trans_eq (by ring)) (hproj.2.2.2.2.2.2.1.trans_eq (by ring))
      (hproj.2.2.2.2.2.2.2.trans_eq (by ring)) y hy1 hy2⟩

private lemma cwenoAwb3_delta_eta_step (P : SphericalParams)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hhi : 0 < hi)
    (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v)
    (ε r : ℝ) (hr_eq : r = |ε|) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcmθHi : (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ ≤ max cθ cφ * r)
    (hcmφHi : (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ ≤ max cθ cφ * r)
    (hrσ : 3 * max cθ cφ * r ≤ sigmaCoord φi / 2)
    (hrη : (P.R * (2 * |P.Ω|) / P.g) * ((∑ j : Fin 6, (|u j| + |v j|)) *
        (1 + 6 * max cθ cφ + 27 * (max cθ cφ) ^ 2)) * (6 * max cθ cφ) * r ≤ hi / 2)
    (d : CartesianCell2D)
    (hdθ_eq : d.dθ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hdφ_eq : d.dφ = (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (hθd : |d.θc - θi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hφd : |d.φc - φi| ≤ (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ)
    (uR vR : Fin 6 → ℝ) (Cvel : ℝ)
    (hvelR_err : ∀ y : ℝ × ℝ, |y.1 - d.θc| ≤ 2 * d.dθ → |y.2 - d.φc| ≤ 2 * d.dφ →
      |localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ y.1 y.2 -
          awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi
            (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ
            (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ y.1 y.2| ≤ Cvel * r ^ 3 ∧
      |localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ y.1 y.2 -
          awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi
            (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ
            (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ y.1 y.2| ≤ Cvel * r ^ 3) :
    let C0 := max cθ cφ
    let σMin := sigmaCoord φi / 2
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Cgη := (P.R / P.g) * ((2 * |P.Ω|) * Cvel + (2 * |P.Ω|) * C0 * Mv)
    let Cη := Cgη * (4 * C0) * (1 / σMin + 1)
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
    let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      θi φi cm.dθ cm.dφ
    let hStar : ℝ × ℝ → ℝ := fun y ↦
      awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ y.1 y.2
    let ησBar0 := gauss2x2CellRule.applyOn d (fun y ↦ w0 y 0) -
      gauss2x2CellRule.applyOn d (fun y ↦ H0 * sigmaCoord y.2)
    let σBar0 := gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2)
    let CStar := localC3 P ησBar0 σBar0 (uR 0) (uR 2) (uR 4) (vR 1) d.φc d.dθ d.dφ
    let ηRecStar : ℝ × ℝ → ℝ := fun y ↦
      localEta3 P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
        (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ y.1 y.2
    let Δη : ℝ × ℝ → ℝ := fun y ↦ ηRecStar y - (hStar y - H0)
    ∀ y : ℝ × ℝ, |y.1 - d.θc| ≤ 2 * d.dθ → |y.2 - d.φc| ≤ 2 * d.dφ →
      |deriv (fun θ' ↦ Δη (θ', y.2)) y.1| ≤ Cgη * r ^ 2 ∧
      |deriv (fun φ' ↦ Δη (y.1, φ')) y.2| ≤ Cgη * r ^ 2 ∧
      |Δη y| ≤ Cη * r ^ 3 := by
  intro C0 σMin Mu Mv Cgη Cη cm w0 hStar ησBar0 σBar0 CStar ηRecStar Δη
  have hR := P.hR; have hg := P.hg
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hσMin : 0 < σMin := by dsimp only [σMin]; positivity
  have hθHi : d.dθ ≤ C0 * r := hdθ_eq.symm ▸ hcmθHi
  have hφHi : d.dφ ≤ C0 * r := hdφ_eq.symm ▸ hcmφHi
  have hpt_box (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 3 * cm.dθ) (hy2 : |y.2 - φi| ≤ 3 * cm.dφ) :=
    awb3_pt_box P θi φi cθ cφ hi hcθ hcφ hhi hσi u v hdiv ε r hr_eq hr hr1
      hcmθHi hcmφHi hrσ hrη y hy1 hy2
  have hσ_cell_pos (l : Fin 4) :
      σMin ≤ sigmaCoord (cellQuadPoint d gauss2x2CellRule l).2 := by
    have hpt := gauss2x2_stencil9_point_dist cm d hdθ_eq hdφ_eq hθd hφd 0 l
    rw [stencil9_zero] at hpt
    exact (hpt_box _ hpt.2.2.1 hpt.2.2.2).1
  have havg_Δη0 : gauss2x2CellRule.applyOn d (fun y ↦ Δη y * sigmaCoord y.2) = 0 := by
    have hσbar_ge : σMin ≤ (Real.cos (d.φc + d.dφ / Real.sqrt 12) +
        Real.cos (d.φc - d.dφ / Real.sqrt 12)) / 2 := by
      rw [← gauss2x2_sigma_eq d, CellQuadRule.applyOn_def]
      calc σMin = ∑ _l : Fin 4, (1 / 4 : ℝ) * σMin := by simp
        _ ≤ _ := Finset.sum_le_sum fun l _ ↦ by
          rw [gauss2x2CellRule_weights, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hσ_cell_pos l) (by norm_num)
    have hσbar0 : (Real.cos (d.φc + d.dφ / Real.sqrt 12) +
        Real.cos (d.φc - d.dφ / Real.sqrt 12)) / 2 ≠ 0 :=
      (lt_of_lt_of_le hσMin hσbar_ge).ne'
    have hrec_avg := localEtaSigma3_gauss2x2_avg_eq P ησBar0 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4)
      (uR 5) (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ hσbar0
    have h1 : gauss2x2CellRule.applyOn d (fun y ↦ ηRecStar y * sigmaCoord y.2) = ησBar0 := by
      rw [CellQuadRule.applyOn_def, Fin.sum_univ_four]
      simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
        gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def, sigmaCoord_def,
        smul_eq_mul,
        show d.θc + -(1 / Real.sqrt 12) * d.dθ = d.θc - d.dθ / Real.sqrt 12 from by ring,
        show d.θc + 1 / Real.sqrt 12 * d.dθ = d.θc + d.dθ / Real.sqrt 12 from by ring,
        show d.φc + -(1 / Real.sqrt 12) * d.dφ = d.φc - d.dφ / Real.sqrt 12 from by ring,
        show d.φc + 1 / Real.sqrt 12 * d.dφ = d.φc + d.dφ / Real.sqrt 12 from by ring]
      dsimp only [ηRecStar, CStar, σBar0]
      rw [gauss2x2_sigma_eq d]
      linear_combination hrec_avg
    have h2 : gauss2x2CellRule.applyOn d (fun y ↦ (hStar y - H0) * sigmaCoord y.2) = ησBar0 := by
      have hf : (fun y ↦ (hStar y - H0) * sigmaCoord y.2) =
          fun y ↦ w0 y 0 - H0 * sigmaCoord y.2 := by
        ext y; dsimp only [w0, hStar]; rw [awbState3_zero]; ring
      dsimp only [ησBar0]; rw [hf, gauss2x2_applyOn_sub]
    have hfun : (fun y ↦ Δη y * sigmaCoord y.2) =
        fun y ↦ ηRecStar y * sigmaCoord y.2 - (hStar y - H0) * sigmaCoord y.2 := by
      ext y; dsimp only [Δη]; ring
    rw [hfun, gauss2x2_applyOn_sub, h1, h2, sub_self]
  have hΔη_diffθ (φ θ : ℝ) : HasDerivAt (fun θ' ↦ Δη (θ', φ))
      ((P.R / P.g) * (coriolisParam P.Ω d.φc *
          localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ θ φ -
        coriolisParam P.Ω φi * awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
          θi φi cm.dθ cm.dφ θ φ)) θ := by
    have hgrR := (localGeostrophic3_grad_eq P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
      (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ).1 θ φ
    have hgrS := (awb3_geostrophic_relations P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ).2.1 θ φ
    have hd1 : DifferentiableAt ℝ (fun θ' ↦ ηRecStar (θ', φ)) θ := by
      dsimp only [ηRecStar]; simp only [localEta3_def]; fun_prop
    have hd2 : DifferentiableAt ℝ (fun θ' ↦ hStar (θ', φ) - H0) θ := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have hsub := hd1.hasDerivAt.sub hd2.hasDerivAt
    have hdeq : deriv (fun θ' ↦ ηRecStar (θ', φ)) θ - deriv (fun θ' ↦ hStar (θ', φ) - H0) θ =
        (P.R / P.g) * (coriolisParam P.Ω d.φc *
            localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ θ φ -
          coriolisParam P.Ω φi * awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
            θi φi cm.dθ cm.dφ θ φ) := by
      have hd2_eq : deriv (fun θ' ↦ hStar (θ', φ) - H0) θ = deriv (fun θ' ↦ hStar (θ', φ)) θ :=
        deriv_sub_const H0
      rw [hd2_eq]
      have h1 : deriv (fun θ' ↦ ηRecStar (θ', φ)) θ =
          (P.R * coriolisParam P.Ω d.φc / P.g) *
            localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
              d.θc d.φc d.dθ d.dφ θ φ := by
        field_simp [P.g_ne_zero]; linarith only [hgrR]
      have h2 : deriv (fun θ' ↦ hStar (θ', φ)) θ =
          (P.R * coriolisParam P.Ω φi / P.g) *
            awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
              θi φi cm.dθ cm.dφ θ φ := by
        field_simp [P.g_ne_zero]; linarith only [hgrS]
      rw [h1, h2]; ring
    exact hsub.congr_deriv hdeq
  have hΔη_diffφ (θ φ : ℝ) : HasDerivAt (fun φ' ↦ Δη (θ, φ'))
      (-(P.R / P.g) * (coriolisParam P.Ω d.φc *
          localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ θ φ -
        coriolisParam P.Ω φi * awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          θi φi cm.dθ cm.dφ θ φ)) φ := by
    have hgrR := (localGeostrophic3_grad_eq P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
      (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ).2.1 θ φ
    have hgrS := (awb3_geostrophic_relations P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ).2.2.1 θ φ
    have hd1 : DifferentiableAt ℝ (fun φ' ↦ ηRecStar (θ, φ')) φ := by
      dsimp only [ηRecStar]; simp only [localEta3_def]; fun_prop
    have hd2 : DifferentiableAt ℝ (fun φ' ↦ hStar (θ, φ') - H0) φ := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have hsub := hd1.hasDerivAt.sub hd2.hasDerivAt
    have hdeq : deriv (fun φ' ↦ ηRecStar (θ, φ')) φ - deriv (fun φ' ↦ hStar (θ, φ') - H0) φ =
        -(P.R / P.g) * (coriolisParam P.Ω d.φc *
            localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ θ φ -
          coriolisParam P.Ω φi * awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
            θi φi cm.dθ cm.dφ θ φ) := by
      have hd2_eq : deriv (fun φ' ↦ hStar (θ, φ') - H0) φ = deriv (fun φ' ↦ hStar (θ, φ')) φ :=
        deriv_sub_const H0
      rw [hd2_eq]
      have h1 : deriv (fun φ' ↦ ηRecStar (θ, φ')) φ =
          -(P.R * coriolisParam P.Ω d.φc / P.g) *
            localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
              d.θc d.φc d.dθ d.dφ θ φ := by
        field_simp [P.g_ne_zero]; linarith only [hgrR]
      have h2 : deriv (fun φ' ↦ hStar (θ, φ')) φ =
          -(P.R * coriolisParam P.Ω φi / P.g) *
            awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
              θi φi cm.dθ cm.dφ θ φ := by
        field_simp [P.g_ne_zero]; linarith only [hgrS]
      rw [h1, h2]; ring
    exact hsub.congr_deriv hdeq
  have hf_diff : |coriolisParam P.Ω d.φc - coriolisParam P.Ω φi| ≤ 2 * |P.Ω| * C0 * r := by
    rw [coriolisParam_def, coriolisParam_def, ← mul_sub, abs_mul, abs_mul, Nat.abs_ofNat]
    have hs := (Real.abs_sin_sub_sin_le d.φc φi).trans (hφd.trans hcmφHi)
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hf_dc : |coriolisParam P.Ω d.φc| ≤ 2 * |P.Ω| := by
    rw [coriolisParam_def, abs_mul, abs_mul, Nat.abs_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one d.φc) (by positivity)).trans_eq
      (mul_one _)
  have hCvel_nn : 0 ≤ Cvel := by
    have h0 := hvelR_err (d.θc, d.φc)
      (by rw [sub_self, abs_zero]; exact (mul_pos zero_lt_two d.hdθ).le)
      (by rw [sub_self, abs_zero]; exact (mul_pos zero_lt_two d.hdφ).le)
    have h1 : 0 ≤ Cvel * r ^ 3 := (abs_nonneg _).trans h0.1
    exact nonneg_of_mul_nonneg_left h1 (pow_pos hr 3)
  have hr3_le2 : r ^ 3 ≤ r ^ 2 := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
      _ = r ^ 2 := mul_one _
  have hgrad_Δη (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ 2 * d.dθ) (hy2 : |y.2 - d.φc| ≤ 2 * d.dφ) :
      |deriv (fun θ' ↦ Δη (θ', y.2)) y.1| ≤ Cgη * r ^ 2 ∧
      |deriv (fun φ' ↦ Δη (y.1, φ')) y.2| ≤ Cgη * r ^ 2 := by
    have hy1_c : |y.1 - θi| ≤ 3 * cm.dθ := by
      have ht := abs_add_le (y.1 - d.θc) (d.θc - θi)
      rw [sub_add_sub_cancel] at ht; linarith only [ht, hy1, hθd, hdθ_eq]
    have hy2_c : |y.2 - φi| ≤ 3 * cm.dφ := by
      have ht := abs_add_le (y.2 - d.φc) (d.φc - φi)
      rw [sub_add_sub_cancel] at ht; linarith only [ht, hy2, hφd, hdφ_eq]
    have hb_y := hpt_box y hy1_c hy2_c
    have hv_y := hvelR_err y hy1 hy2
    constructor
    · rw [(hΔη_diffθ y.2 y.1).deriv]
      let vR_y := localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
        d.θc d.φc d.dθ d.dφ y.1 y.2
      let vS_y := awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
        θi φi cm.dθ cm.dφ y.1 y.2
      have hsp : coriolisParam P.Ω d.φc * vR_y - coriolisParam P.Ω φi * vS_y =
          coriolisParam P.Ω d.φc * (vR_y - vS_y) +
          (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * vS_y := by ring
      change |(P.R / P.g) * (coriolisParam P.Ω d.φc * vR_y - coriolisParam P.Ω φi * vS_y)| ≤
        Cgη * r ^ 2
      rw [abs_mul, hsp, abs_div, abs_of_pos hR, abs_of_pos hg]
      have t1 : |coriolisParam P.Ω d.φc * (vR_y - vS_y)| ≤ (2 * |P.Ω|) * Cvel * r ^ 2 := by
        rw [abs_mul]
        calc |coriolisParam P.Ω d.φc| * |vR_y - vS_y| ≤ (2 * |P.Ω|) * (Cvel * r ^ 3) :=
              mul_le_mul hf_dc hv_y.2 (abs_nonneg _) (by positivity)
          _ ≤ (2 * |P.Ω|) * (Cvel * r ^ 2) := by gcongr
          _ = (2 * |P.Ω|) * Cvel * r ^ 2 := by ring
      have t2 : |(coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * vS_y| ≤
          (2 * |P.Ω|) * C0 * Mv * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hf_diff hb_y.2.2.2.2.2.2.1 (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      calc (P.R / P.g) * |coriolisParam P.Ω d.φc * (vR_y - vS_y) +
              (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * vS_y|
          ≤ (P.R / P.g) * (|coriolisParam P.Ω d.φc * (vR_y - vS_y)| +
              |(coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * vS_y|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ ≤ (P.R / P.g) * ((2 * |P.Ω|) * Cvel * r ^ 2 + (2 * |P.Ω|) * C0 * Mv * r ^ 2) := by
            gcongr
        _ = Cgη * r ^ 2 := by dsimp only [Cgη]; ring
    · rw [(hΔη_diffφ y.1 y.2).deriv]
      let uR_y := localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
        d.θc d.φc d.dθ d.dφ y.1 y.2
      let uS_y := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        θi φi cm.dθ cm.dφ y.1 y.2
      have hsp : coriolisParam P.Ω d.φc * uR_y - coriolisParam P.Ω φi * uS_y =
          coriolisParam P.Ω d.φc * (uR_y - uS_y) +
          (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * uS_y := by ring
      change |-(P.R / P.g) * (coriolisParam P.Ω d.φc * uR_y - coriolisParam P.Ω φi * uS_y)| ≤
        Cgη * r ^ 2
      rw [abs_mul, abs_neg, hsp, abs_div, abs_of_pos hR, abs_of_pos hg]
      have t1 : |coriolisParam P.Ω d.φc * (uR_y - uS_y)| ≤ (2 * |P.Ω|) * Cvel * r ^ 2 := by
        rw [abs_mul]
        calc |coriolisParam P.Ω d.φc| * |uR_y - uS_y| ≤ (2 * |P.Ω|) * (Cvel * r ^ 3) :=
              mul_le_mul hf_dc hv_y.1 (abs_nonneg _) (by positivity)
          _ ≤ (2 * |P.Ω|) * (Cvel * r ^ 2) := by gcongr
          _ = (2 * |P.Ω|) * Cvel * r ^ 2 := by ring
      have t2 : |(coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * uS_y| ≤
          (2 * |P.Ω|) * C0 * Mv * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul hf_diff hb_y.2.2.2.2.2.1 (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      calc (P.R / P.g) * |coriolisParam P.Ω d.φc * (uR_y - uS_y) +
              (coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * uS_y|
          ≤ (P.R / P.g) * (|coriolisParam P.Ω d.φc * (uR_y - uS_y)| +
              |(coriolisParam P.Ω d.φc - coriolisParam P.Ω φi) * uS_y|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ ≤ (P.R / P.g) * ((2 * |P.Ω|) * Cvel * r ^ 2 + (2 * |P.Ω|) * C0 * Mv * r ^ 2) := by
            gcongr
        _ = Cgη * r ^ 2 := by dsimp only [Cgη]; ring
  have hΔη_osc (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ 2 * d.dθ) (hy2 : |y.2 - d.φc| ≤ 2 * d.dφ) :
      |Δη y - Δη (d.θc, d.φc)| ≤ Cgη * (4 * C0) * r ^ 3 := by
    have h1 : |Δη (y.1, y.2) - Δη (d.θc, y.2)| ≤ (Cgη * r ^ 2) * |y.1 - d.θc| :=
      abs_sub_of_hasDerivAt_bound (f := fun θ' ↦ Δη (θ', y.2)) (hΔη_diffθ y.2) fun t ht ↦ by
        rw [← (hΔη_diffθ y.2 t).deriv]
        have ht1 : |t - d.θc| ≤ 2 * d.dθ := by
          rcases abs_le.mp hy1 with ⟨hlo_y, hhi_y⟩
          have hd_nn : 0 ≤ 2 * d.dθ := mul_nonneg zero_le_two d.hdθ.le
          have hlo : d.θc - 2 * d.dθ ≤ min d.θc y.1 :=
            le_min (by linarith only [hd_nn]) (by linarith only [hlo_y])
          have hhi : max d.θc y.1 ≤ d.θc + 2 * d.dθ :=
            max_le (by linarith only [hd_nn]) (by linarith only [hhi_y])
          exact abs_le.mpr ⟨by linarith only [ht.1, hlo], by linarith only [ht.2, hhi]⟩
        exact (hgrad_Δη (t, y.2) ht1 hy2).1
    have h2 : |Δη (d.θc, y.2) - Δη (d.θc, d.φc)| ≤ (Cgη * r ^ 2) * |y.2 - d.φc| :=
      abs_sub_of_hasDerivAt_bound (f := fun φ' ↦ Δη (d.θc, φ')) (hΔη_diffφ d.θc) fun t ht ↦ by
        rw [← (hΔη_diffφ d.θc t).deriv]
        have ht2 : |t - d.φc| ≤ 2 * d.dφ := by
          rcases abs_le.mp hy2 with ⟨hlo_y, hhi_y⟩
          have hd_nn : 0 ≤ 2 * d.dφ := mul_nonneg zero_le_two d.hdφ.le
          have hlo : d.φc - 2 * d.dφ ≤ min d.φc y.2 :=
            le_min (by linarith only [hd_nn]) (by linarith only [hlo_y])
          have hhi : max d.φc y.2 ≤ d.φc + 2 * d.dφ :=
            max_le (by linarith only [hd_nn]) (by linarith only [hhi_y])
          exact abs_le.mpr ⟨by linarith only [ht.1, hlo], by linarith only [ht.2, hhi]⟩
        have h0 : |d.θc - d.θc| ≤ 2 * d.dθ := by
          rw [sub_self, abs_zero]; exact mul_nonneg zero_le_two d.hdθ.le
        exact (hgrad_Δη (d.θc, t) h0 ht2).2
    have htri := abs_add_le (Δη (y.1, y.2) - Δη (d.θc, y.2)) (Δη (d.θc, y.2) - Δη (d.θc, d.φc))
    rw [sub_add_sub_cancel] at htri
    have hdx : |y.1 - d.θc| ≤ 2 * C0 * r :=
      hy1.trans ((mul_le_mul_of_nonneg_left hθHi (by norm_num)).trans_eq (by ring))
    have hdy : |y.2 - d.φc| ≤ 2 * C0 * r :=
      hy2.trans ((mul_le_mul_of_nonneg_left hφHi (by norm_num)).trans_eq (by ring))
    calc |Δη y - Δη (d.θc, d.φc)|
        ≤ (Cgη * r ^ 2) * |y.1 - d.θc| + (Cgη * r ^ 2) * |y.2 - d.φc| :=
          htri.trans (add_le_add h1 h2)
      _ ≤ (Cgη * r ^ 2) * (2 * C0 * r) + (Cgη * r ^ 2) * (2 * C0 * r) := by gcongr
      _ = Cgη * (4 * C0) * r ^ 3 := by ring
  have hΔη_center : |Δη (d.θc, d.φc)| ≤ (Cgη * (4 * C0) * r ^ 3) / σMin := by
    refine gauss2x2_avg_zero_abs_le d Δη hσMin hσ_cell_pos havg_Δη0 fun l ↦ ?_
    obtain ⟨hl1, hl2⟩ := gauss2x2_cellQuadPoint_mem_Icc d l
    exact hΔη_osc _ (hl1.trans (by linarith only [d.hdθ])) (hl2.trans (by linarith only [d.hdφ]))
  have hΔη_bnd (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ 2 * d.dθ) (hy2 : |y.2 - d.φc| ≤ 2 * d.dφ) :
      |Δη y| ≤ Cη * r ^ 3 := by
    have htri := abs_add_le (Δη y - Δη (d.θc, d.φc)) (Δη (d.θc, d.φc))
    rw [sub_add_cancel] at htri
    calc |Δη y| ≤ Cgη * (4 * C0) * r ^ 3 + (Cgη * (4 * C0) * r ^ 3) / σMin :=
          htri.trans (add_le_add (hΔη_osc y hy1 hy2) hΔη_center)
      _ = Cη * r ^ 3 := by dsimp only [Cη]; ring
  intro y hy1 hy2
  exact ⟨(hgrad_Δη y hy1 hy2).1, (hgrad_Δη y hy1 hy2).2, hΔη_bnd y hy1 hy2⟩

/-- Uniform small-$|\epsilon|$ accuracy theorem for a single cell `d` near `meshCoupledCell`
parameterized by an arbitrary null-divergence projection `proj` satisfying `IsDivFreeProjection3`:
`cwenoAwb3WbRecWith proj` produces positive depth, `O(|\epsilon|)` momenta, `O(|\epsilon|^3)`
pointwise state/pressure/Step-1-`phσ` error, and `O(|\epsilon|^2)` gradient error on
`[d.θc ± 2 d.dθ] × [d.φc ± 2 d.dφ]`. -/
theorem cwenoAwb3_cell_approx_of_proj
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
    let w0 : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    let ησ0 : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbEtaSigma3 P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    let wbRec : ℝ → CartesianCell2D →
        (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
          (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun ε d ↦
      cwenoAwb3WbRecWith proj P εWeno θi φi (cm ε).dθ (cm ε).dφ hi H0 u v d ε
    ∃ δ Cval Cgrad Cmom : ℝ, 0 < δ ∧ 0 ≤ Cval ∧ 0 ≤ Cgrad ∧ 0 ≤ Cmom ∧
      ∀ (ε : ℝ), ε ≠ 0 → |ε| ≤ δ →
        ∀ (d : CartesianCell2D),
          d.dθ = (cm ε).dθ → d.dφ = (cm ε).dφ →
          |d.θc - θi| ≤ (cm ε).dθ → |d.φc - φi| ≤ (cm ε).dφ →
          ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
            let wR : Fin 3 → ℝ :=
              ![(wbRec ε d).2.1 x + H0 * sigmaCoord x.2,
                (wbRec ε d).2.2.1 x, (wbRec ε d).2.2.2.1 x]
            let pT : ℝ × ℝ → ℝ := (wbRec ε d).2.2.2.2.1
            sigmaCoord φi / 2 ≤ sigmaCoord x.2 ∧ sigmaCoord x.2 ≤ 1 ∧
            (hi / 2) * (sigmaCoord φi / 2) ≤ w0 ε x 0 ∧
            |w0 ε x 1| ≤ Cmom * |ε| ∧ |w0 ε x 2| ≤ Cmom * |ε| ∧
            ‖wR - w0 ε x‖ ≤ Cval * |ε| ^ 3 ∧
            |pT x - ησ0 ε x| ≤ Cval * |ε| ^ 3 ∧
            |(wbRec ε d).1 x - w0 ε x 0| ≤ Cval * |ε| ^ 3 ∧
            |deriv (fun θ' ↦ pT (θ', x.2)) x.1 -
              deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
            |deriv (fun φ' ↦ pT (x.1, φ')) x.2 -
              deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
  intro cm w0 ησ0 wbRec
  have hR := P.hR; have hg := P.hg
  let cLo : ℝ := min cθ cφ; let C0 : ℝ := max cθ cφ
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  let σMin : ℝ := sigmaCoord φi / 2
  have hσMin : 0 < σMin := by dsimp only [σMin]; positivity
  let Mu := ∑ j : Fin 6, (|u j| + |v j|)
  let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
  let Mdv := Mu * (2 + 18 * C0)
  let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
  have hvb := localVel3_box_bounds u v hdiv C0 hC0.le
  have hMv : 0 ≤ Mv := hvb.2.1; have hMdv : 0 ≤ Mdv := hvb.2.2.1
  have hηb := localEta3_zero_box_bound P u v hdiv C0 hC0.le
  have hMη : 0 ≤ Mη := hηb.1
  let hσLo : ℝ := (hi / 2) * σMin
  have hhσLo : 0 < hσLo := mul_pos (by positivity) hσMin
  let Bvel : ℝ := (2 * (Mη + 3 * hi * C0) * (Mdv * (6 * C0)) + 2 * Mη * Mv) / hσLo
  have hBvel : 0 ≤ Bvel := by positivity
  obtain ⟨K0v, K1v, K2v, Kvv, Kdv, hK0v, hK1v, hK2v, hKvv, hKdv, hcw_vel⟩ :=
    cwenoRecon2D_of_quad_plus_err εWeno cLo C0 Mv Bvel hεWeno hcLo hMv hBvel
  obtain ⟨Lproj, hLproj0, hLproj⟩ := hproj.2.2
  let Cvel : ℝ := K0v + 4 * C0 * (Lproj * K1v) + 12 * C0 ^ 2 * (Lproj * K2v)
  have hCvel : 0 ≤ Cvel := by positivity
  let Cgη : ℝ := (P.R / P.g) * ((2 * |P.Ω|) * Cvel + (2 * |P.Ω|) * C0 * Mv)
  have hCgη : 0 ≤ Cgη := by positivity
  let Cη : ℝ := Cgη * (4 * C0) * (1 / σMin + 1)
  have hCη : 0 ≤ Cη := by positivity
  let Cqfl : ℝ := (2 * hi) * Cvel + Cη * (Mv + Cvel)
  have hCqfl : 0 ≤ Cqfl := by positivity
  let Bfl : ℝ := max Cη Cqfl
  have hBfl : 0 ≤ Bfl := hCη.trans (le_max_left _ _)
  obtain ⟨_, _, _, Kvfl, Kdfl, _, _, _, hKvfl, hKdfl, hcw_fl⟩ :=
    cwenoRecon2D_of_quad_plus_err εWeno cLo C0 0 Bfl hεWeno hcLo le_rfl hBfl
  obtain ⟨Chσ, hChσ, hstep1_hσ⟩ :=
    cwenoAwb3_step1_phσ_bound P εWeno θi φi cθ cφ hi hcθ hcφ hεWeno hhi u v hdiv
  let Cval : ℝ := max (max (Cη + Kvfl) (Cqfl + Kvfl)) Chσ
  let Cgrad : ℝ := Cgη + Kdfl + Cη
  let Cmom : ℝ := (3 / 2) * hi * Mv
  let δ1 : ℝ := min 1 (min (1 / C0) (σMin / (3 * C0)))
  let δ : ℝ := min δ1 (hi / (2 * (Mη + 1)))
  have hδ1_pos : 0 < δ1 := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hδ_pos : 0 < δ := lt_min hδ1_pos (by positivity)
  refine ⟨δ, Cval, Cgrad, Cmom, hδ_pos, by positivity, by positivity, by positivity, ?_⟩
  intro ε hε0 hε_le d hdθ_eq hdφ_eq hθd hφd
  set r : ℝ := |ε|
  have hr : 0 < r := abs_pos.mpr hε0
  have hr1 : r ≤ 1 := (hε_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr2_le : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1 hr.le
      _ = r := one_mul r
  have hr3_le2 : r ^ 3 ≤ r ^ 2 := by
    calc r ^ 3 = r ^ 2 * r := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
      _ = r ^ 2 := mul_one _
  have hr3_le1 : r ^ 3 ≤ r := hr3_le2.trans hr2_le
  have hr4_le3 : r ^ 3 * r ≤ r ^ 3 :=
    (mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le 3)).trans_eq (mul_one _)
  have hrc : C0 * r ≤ 1 := by
    have h1 : r ≤ 1 / C0 :=
      ((hε_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    calc C0 * r ≤ C0 * (1 / C0) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = 1 := mul_one_div_cancel hC0.ne'
  have hrσ : 3 * C0 * r ≤ σMin := by
    have h1 : r ≤ σMin / (3 * C0) :=
      ((hε_le.trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    calc 3 * C0 * r ≤ 3 * C0 * (σMin / (3 * C0)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = σMin := mul_div_cancel₀ _ (by positivity)
  have hrη : Mη * r ≤ hi / 2 := by
    have h1 : r ≤ hi / (2 * (Mη + 1)) := hε_le.trans (min_le_right _ _)
    calc Mη * r ≤ (Mη + 1) * r := mul_le_mul_of_nonneg_right (by linarith only) hr.le
      _ ≤ (Mη + 1) * (hi / (2 * (Mη + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = hi / 2 := by field_simp [show Mη + 1 ≠ 0 by positivity]
  have hdθ_cm : (cm ε).dθ = cθ * r := meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hdφ_cm : (cm ε).dφ = cφ * r := meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hθLo : cLo * r ≤ d.dθ := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hθHi : d.dθ ≤ C0 * r := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hφLo : cLo * r ≤ d.dφ := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
  have hφHi : d.dφ ≤ C0 * r := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  have hdθ1 : d.dθ ≤ 1 := hθHi.trans hrc
  have hdφ1 : d.dφ ≤ 1 := hφHi.trans hrc
  have hcmθHi : (cm ε).dθ ≤ C0 * r := hdθ_eq ▸ hθHi
  have hcmφHi : (cm ε).dφ ≤ C0 * r := hdφ_eq ▸ hφHi
  have hpt_box (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 3 * (cm ε).dθ)
      (hy2 : |y.2 - φi| ≤ 3 * (cm ε).dφ) :=
    awb3_pt_box P θi φi cθ cφ hi hcθ hcφ hhi hσi u v hdiv ε r rfl hr hr1
      hcmθHi hcmφHi hrσ hrη y hy1 hy2
  let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
  let hσBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ w0 ε y 0)
  let σBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ sigmaCoord y.2)
  let ησBar : Fin 9 → ℝ := fun k ↦ hσBar k - avg9 k (fun y ↦ H0 * sigmaCoord y.2)
  let QθBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ w0 ε y 1)
  let QφBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun y ↦ w0 ε y 2)
  let uθBar : Fin 9 → ℝ := fun k ↦ QθBar k / hσBar k
  let σuφBar : Fin 9 → ℝ := fun k ↦ σBar k * (QφBar k / hσBar k)
  let τu := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ uθBar)
  let τv := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ σuφBar)
  let u' := cwenoCoeffs2D εWeno τu d.θc d.φc d.dθ d.dφ uθBar
  let v' := cwenoCoeffs2D εWeno τv d.θc d.φc d.dθ d.dφ σuφBar
  let uR := (proj u' v').1
  let vR := (proj u' v').2
  let CStar := localC3 P (ησBar 0) (σBar 0) (uR 0) (uR 2) (uR 4) (vR 1) d.φc d.dθ d.dφ
  let ηRecStar : ℝ × ℝ → ℝ := fun y ↦
    localEta3 P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
      (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ y.1 y.2
  let ησRecStar : ℝ × ℝ → ℝ := fun y ↦ ηRecStar y * sigmaCoord y.2
  let QθRecStar : ℝ × ℝ → ℝ := fun y ↦ ((ηRecStar y + H0) * sigmaCoord y.2) *
    localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ y.1 y.2
  let QφRecStar : ℝ × ℝ → ℝ := fun y ↦ (ηRecStar y + H0) *
    localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ y.1 y.2
  have hvel_step := cwenoAwb3_vel_step proj hproj.2.1 Lproj hLproj0 hLproj P εWeno
    θi φi cθ cφ hi hcθ hcφ hεWeno hhi hσi u v hdiv
    ε r rfl hr hr1 hrc hrσ hrη d hdθ_eq hdφ_eq hθd hφd
  have hvelR_err := hvel_step.2 K0v K1v K2v Kvv Kdv hK0v hK1v hK2v hKvv hKdv hcw_vel
  have hδη_step := cwenoAwb3_delta_eta_step P θi φi cθ cφ hi H0 hcθ hcφ hhi hσi u v hdiv
    ε r rfl hr hr1 hcmθHi hcmφHi hrσ hrη d hdθ_eq hdφ_eq hθd hφd uR vR Cvel hvelR_err
  let hStar : ℝ × ℝ → ℝ := fun y ↦
    awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ y.1 y.2
  let Δη : ℝ × ℝ → ℝ := fun y ↦ ηRecStar y - (hStar y - H0)
  let fl := wbFluctuations ησBar QθBar QφBar
    (fun k ↦ avg9 k ησRecStar) (fun k ↦ avg9 k QθRecStar) (fun k ↦ avg9 k QφRecStar)
  have hfl_bnd (k : Fin 9) : |fl.1 k| ≤ Bfl * r ^ 3 ∧ |fl.2.1 k| ≤ Bfl * r ^ 3 ∧
      |fl.2.2 k| ≤ Bfl * r ^ 3 := by
    have hfl1_eq : fl.1 k = avg9 k (fun y ↦ -Δη y * sigmaCoord y.2) := by
      have hf : (fun y ↦ -Δη y * sigmaCoord y.2) =
          fun y ↦ (w0 ε y 0 - H0 * sigmaCoord y.2) - ησRecStar y := by
        ext y; dsimp only [Δη, ησRecStar, w0, hStar]; rw [awbState3_zero]; ring
      dsimp only [fl]
      rw [wbFluctuations_def]
      dsimp only [ησBar, hσBar, avg9]
      rw [← gauss2x2_applyOn_sub, ← gauss2x2_applyOn_sub, ← hf]
    have hfl2_eq : fl.2.1 k = avg9 k (fun y ↦ w0 ε y 1 - QθRecStar y) := by
      dsimp only [fl]
      rw [wbFluctuations_def]
      dsimp only [QθBar, avg9]; rw [gauss2x2_applyOn_sub]
    have hfl3_eq : fl.2.2 k = avg9 k (fun y ↦ w0 ε y 2 - QφRecStar y) := by
      dsimp only [fl]
      rw [wbFluctuations_def]
      dsimp only [QφBar, avg9]; rw [gauss2x2_applyOn_sub]
    have hpt_dist (l : Fin 4) := gauss2x2_stencil9_point_dist (cm ε) d hdθ_eq hdφ_eq hθd hφd k l
    have b1 : |fl.1 k| ≤ Cη * r ^ 3 := by
      rw [hfl1_eq]
      refine abs_gauss2x2_applyOn_le _ _ fun l ↦ ?_
      have hd := hpt_dist l; have hb := hpt_box _ hd.2.2.1 hd.2.2.2
      rw [abs_mul, abs_neg, abs_of_pos (lt_of_lt_of_le hσMin hb.1)]
      exact (mul_le_mul (hδη_step _ hd.1 hd.2.1).2.2 hb.2.1
        (lt_of_lt_of_le hσMin hb.1).le (mul_nonneg hCη (pow_nonneg hr.le 3))).trans_eq (mul_one _)
    have b2 : |fl.2.1 k| ≤ Cqfl * r ^ 3 := by
      rw [hfl2_eq]
      refine abs_gauss2x2_applyOn_le _ _ fun l ↦ ?_
      have hd := hpt_dist l; have hb := hpt_box _ hd.2.2.1 hd.2.2.2
      have hvr := hvelR_err _ hd.1 hd.2.1
      have hδη := (hδη_step _ hd.1 hd.2.1).2.2
      let y := cellQuadPoint (stencil9 d k) gauss2x2CellRule l
      let uR_y := localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
        d.θc d.φc d.dθ d.dφ y.1 y.2
      let uS_y := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        θi φi (cm ε).dθ (cm ε).dφ y.1 y.2
      have huR_le : |uR_y| ≤ (Mv + Cvel) * r := by
        have ht := abs_add_le (uR_y - uS_y) uS_y; rw [sub_add_cancel] at ht
        calc |uR_y| ≤ Cvel * r ^ 3 + Mv * r := ht.trans (add_le_add hvr.1 hb.2.2.2.2.2.1)
          _ ≤ Cvel * r + Mv * r := by gcongr
          _ = (Mv + Cvel) * r := by ring
      have hsub : w0 ε y 1 - QθRecStar y =
          (hStar y * sigmaCoord y.2) * (uS_y - uR_y) - (Δη y * sigmaCoord y.2) * uR_y := by
        dsimp only [w0, QθRecStar, Δη, hStar, uS_y, uR_y]; rw [awbState3_one]; ring
      rw [hsub]
      have hhσ_y : |hStar y * sigmaCoord y.2| ≤ 2 * hi := by
        have hpos : 0 ≤ hStar y := by linarith only [hhi, hb.2.2.2.1]
        have hσp : 0 ≤ sigmaCoord y.2 := (lt_of_lt_of_le hσMin hb.1).le
        rw [abs_mul, abs_of_nonneg hpos, abs_of_nonneg hσp]
        have h1 : hStar y ≤ 2 * hi := by linarith only [hhi, hb.2.2.2.2.1]
        exact (mul_le_mul h1 hb.2.1 hσp (by linarith only [hhi])).trans_eq (mul_one _)
      have t1 : |(hStar y * sigmaCoord y.2) * (uS_y - uR_y)| ≤ (2 * hi) * Cvel * r ^ 3 := by
        rw [abs_mul, abs_sub_comm uS_y uR_y]
        exact (mul_le_mul hhσ_y hvr.1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : |(Δη y * sigmaCoord y.2) * uR_y| ≤ Cη * (Mv + Cvel) * r ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hb.1)]
        calc |Δη y| * sigmaCoord y.2 * |uR_y|
            ≤ (Cη * r ^ 3 * 1) * ((Mv + Cvel) * r) :=
              mul_le_mul (mul_le_mul hδη hb.2.1 (lt_of_lt_of_le hσMin hb.1).le
                (mul_nonneg hCη (pow_nonneg hr.le 3)))
                huR_le (abs_nonneg _) (mul_nonneg (mul_nonneg hCη (pow_nonneg hr.le 3)) zero_le_one)
          _ = Cη * (Mv + Cvel) * (r ^ 3 * r) := by ring
          _ ≤ Cη * (Mv + Cvel) * r ^ 3 :=
              mul_le_mul_of_nonneg_left hr4_le3 (mul_nonneg hCη (add_nonneg hMv hCvel))
      exact (abs_sub _ _).trans (by dsimp only [Cqfl]; linarith only [t1, t2])
    have b3 : |fl.2.2 k| ≤ Cqfl * r ^ 3 := by
      rw [hfl3_eq]
      refine abs_gauss2x2_applyOn_le _ _ fun l ↦ ?_
      have hd := hpt_dist l; have hb := hpt_box _ hd.2.2.1 hd.2.2.2
      have hvr := hvelR_err _ hd.1 hd.2.1
      have hδη := (hδη_step _ hd.1 hd.2.1).2.2
      let y := cellQuadPoint (stencil9 d k) gauss2x2CellRule l
      let vR_y := localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
        d.θc d.φc d.dθ d.dφ y.1 y.2
      let vS_y := awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
        θi φi (cm ε).dθ (cm ε).dφ y.1 y.2
      have hvR_le : |vR_y| ≤ (Mv + Cvel) * r := by
        have ht := abs_add_le (vR_y - vS_y) vS_y; rw [sub_add_cancel] at ht
        calc |vR_y| ≤ Cvel * r ^ 3 + Mv * r := ht.trans (add_le_add hvr.2 hb.2.2.2.2.2.2.1)
          _ ≤ Cvel * r + Mv * r := by gcongr
          _ = (Mv + Cvel) * r := by ring
      have hsub : w0 ε y 2 - QφRecStar y = hStar y * (vS_y - vR_y) - Δη y * vR_y := by
        dsimp only [w0, QφRecStar, Δη, hStar, vS_y, vR_y]; rw [awbState3_two]; ring
      rw [hsub]
      have hh_y : |hStar y| ≤ 2 * hi := by
        have hpos : 0 ≤ hStar y := by linarith only [hhi, hb.2.2.2.1]
        rw [abs_of_nonneg hpos]; linarith only [hhi, hb.2.2.2.2.1]
      have t1 : |hStar y * (vS_y - vR_y)| ≤ (2 * hi) * Cvel * r ^ 3 := by
        rw [abs_mul, abs_sub_comm vS_y vR_y]
        exact (mul_le_mul hh_y hvr.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have t2 : |Δη y * vR_y| ≤ Cη * (Mv + Cvel) * r ^ 3 := by
        rw [abs_mul]
        calc |Δη y| * |vR_y| ≤ (Cη * r ^ 3) * ((Mv + Cvel) * r) :=
              mul_le_mul hδη hvR_le (abs_nonneg _) (mul_nonneg hCη (pow_nonneg hr.le 3))
          _ = Cη * (Mv + Cvel) * (r ^ 3 * r) := by ring
          _ ≤ Cη * (Mv + Cvel) * r ^ 3 :=
              mul_le_mul_of_nonneg_left hr4_le3 (mul_nonneg hCη (add_nonneg hMv hCvel))
      exact (abs_sub _ _).trans (by dsimp only [Cqfl]; linarith only [t1, t2])
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le 3)),
      b2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le 3)),
      b3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le 3))⟩
  have hcw_f1 := hcw_fl d r 0 fl.1 hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi
    (fun _ ↦ by rw [Pi.zero_apply, abs_zero]) (fun k ↦ (hfl_bnd k).1)
  have hcw_f2 := hcw_fl d r 0 fl.2.1 hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi
    (fun _ ↦ by rw [Pi.zero_apply, abs_zero]) (fun k ↦ (hfl_bnd k).2.1)
  have hcw_f3 := hcw_fl d r 0 fl.2.2 hr hr1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi
    (fun _ ↦ by rw [Pi.zero_apply, abs_zero]) (fun k ↦ (hfl_bnd k).2.2)
  have hfl_zero_split (f : Fin 9 → ℝ) :
      (fun k ↦ gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0) +
        f k) = f := funext fun k ↦ by
    have hz : evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 = 0 := by ext y; simp [evalQuadBasis2D_def]
    rw [hz, CellQuadRule.applyOn_def]; simp
  rw [hfl_zero_split] at hcw_f1 hcw_f2 hcw_f3
  intro x hx1 hx2 wR pT
  have hx1_c : |x.1 - θi| ≤ 3 * (cm ε).dθ := by
    have ht := abs_add_le (x.1 - d.θc) (d.θc - θi); rw [sub_add_sub_cancel] at ht
    linarith only [ht, hx1, hθd, hdθ_eq]
  have hx2_c : |x.2 - φi| ≤ 3 * (cm ε).dφ := by
    have ht := abs_add_le (x.2 - d.φc) (d.φc - φi); rw [sub_add_sub_cancel] at ht
    linarith only [ht, hx2, hφd, hdφ_eq]
  have hbx := hpt_box x hx1_c hx2_c
  dsimp only at hbx
  have hhσ_lo : (hi / 2) * (sigmaCoord φi / 2) ≤ w0 ε x 0 := by
    dsimp only [w0]; rw [awbState3_zero]
    exact mul_le_mul hbx.2.2.2.1 hbx.1 hσMin.le (by linarith only [hhi, hbx.2.2.2.1])
  have hm1 : |w0 ε x 1| ≤ Cmom * r := by
    dsimp only [w0, Cmom]; rw [awbState3_one, abs_mul]
    have h1 : |hStar x * sigmaCoord x.2| ≤ (3 / 2) * hi := by
      have hhpos : 0 < hStar x := by dsimp only [hStar]; linarith only [hhi, hbx.2.2.2.1]
      rw [abs_mul, abs_of_pos hhpos, abs_of_pos (lt_of_lt_of_le hσMin hbx.1)]
      exact (mul_le_mul (by dsimp only [hStar]; exact hbx.2.2.2.2.1) hbx.2.1
        (lt_of_lt_of_le hσMin hbx.1).le (by positivity)).trans_eq (mul_one _)
    calc |hStar x * sigmaCoord x.2| * |awbVelTheta3 ε _ _ _ _ _ _ _ _ _ _ x.1 x.2|
        ≤ ((3 / 2) * hi) * (Mv * r) :=
          mul_le_mul h1 hbx.2.2.2.2.2.1 (abs_nonneg _) (by positivity)
      _ = (3 / 2) * hi * Mv * r := by ring
  have hm2 : |w0 ε x 2| ≤ Cmom * r := by
    dsimp only [w0, Cmom]; rw [awbState3_two, abs_mul]
    have h1 : |hStar x| ≤ (3 / 2) * hi := by
      have hhpos : 0 < hStar x := by dsimp only [hStar]; linarith only [hhi, hbx.2.2.2.1]
      rw [abs_of_pos hhpos]; exact hbx.2.2.2.2.1
    calc |hStar x| * |awbSigmaVelPhi3 ε _ _ _ _ _ _ _ _ _ _ x.1 x.2|
        ≤ ((3 / 2) * hi) * (Mv * r) :=
          mul_le_mul h1 hbx.2.2.2.2.2.2.1 (abs_nonneg _) (by positivity)
      _ = (3 / 2) * hi * Mv * r := by ring
  have hf1_x := (hcw_f1.2 x hx1 hx2).1
  have hf2_x := (hcw_f2.2 x hx1 hx2).1
  have hf3_x := (hcw_f3.2 x hx1 hx2).1
  have hq0_x : evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 x = 0 := by simp [evalQuadBasis2D_def]
  rw [hq0_x, sub_zero] at hf1_x hf2_x hf3_x
  have hpη_eq : (wbRec ε d).2.1 x =
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ x fl.1 + ησRecStar x := rfl
  have hpT_eq : pT x =
      (cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ x fl.1 + ησRecStar x) +
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ 0))
        d.θc d.φc d.dθ d.dφ x 0 := rfl
  have hwR0_err : |wR 0 - w0 ε x 0| ≤ (Cη + Kvfl) * r ^ 3 := by
    have hs : wR 0 - w0 ε x 0 =
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
          d.θc d.φc d.dθ d.dφ x fl.1 + Δη x * sigmaCoord x.2 := by
      dsimp only [wR, w0, Δη, ησRecStar, hStar]
      simp only [Matrix.cons_val_zero]; rw [awbState3_zero, hpη_eq]; ring
    rw [hs]
    have h2 : |Δη x * sigmaCoord x.2| ≤ Cη * r ^ 3 := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hbx.1)]
      exact (mul_le_mul (hδη_step x hx1 hx2).2.2 hbx.2.1 (lt_of_lt_of_le hσMin hbx.1).le
        (mul_nonneg hCη (pow_nonneg hr.le 3))).trans_eq (mul_one _)
    exact (abs_add_le _ _).trans (by linarith only [hf1_x, h2])
  have hwR1_err : |wR 1 - w0 ε x 1| ≤ (Cqfl + Kvfl) * r ^ 3 := by
    have hvr := hvelR_err x hx1 hx2
    have hδη := (hδη_step x hx1 hx2).2.2
    let uR_x := localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
      d.θc d.φc d.dθ d.dφ x.1 x.2
    let uS_x := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      θi φi (cm ε).dθ (cm ε).dφ x.1 x.2
    have huR_le : |uR_x| ≤ (Mv + Cvel) * r := by
      have ht := abs_add_le (uR_x - uS_x) uS_x; rw [sub_add_cancel] at ht
      calc |uR_x| ≤ Cvel * r ^ 3 + Mv * r := ht.trans (add_le_add hvr.1 hbx.2.2.2.2.2.1)
        _ ≤ Cvel * r + Mv * r := by gcongr
        _ = (Mv + Cvel) * r := by ring
    have hs : wR 1 - w0 ε x 1 =
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.1))
          d.θc d.φc d.dθ d.dφ x fl.2.1 +
        ((hStar x * sigmaCoord x.2) * (uR_x - uS_x) + (Δη x * sigmaCoord x.2) * uR_x) := by
      have hwb1 : (wbRec ε d).2.2.1 x =
          cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.1))
            d.θc d.φc d.dθ d.dφ x fl.2.1 + QθRecStar x := rfl
      dsimp only [wR, w0, QθRecStar, Δη, hStar, uR_x, uS_x]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hwb1, awbState3_one]; ring
    rw [hs]
    have hhσ_x : |hStar x * sigmaCoord x.2| ≤ 2 * hi := by
      have hpos : 0 ≤ hStar x := by linarith only [hhi, hbx.2.2.2.1]
      have hσp : 0 ≤ sigmaCoord x.2 := (lt_of_lt_of_le hσMin hbx.1).le
      rw [abs_mul, abs_of_nonneg hpos, abs_of_nonneg hσp]
      exact (mul_le_mul (by linarith only [hhi, hbx.2.2.2.2.1]) hbx.2.1 hσp
        (by linarith only [hhi])).trans_eq (mul_one _)
    have t1 : |(hStar x * sigmaCoord x.2) * (uR_x - uS_x)| ≤ (2 * hi) * Cvel * r ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hhσ_x hvr.1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : |(Δη x * sigmaCoord x.2) * uR_x| ≤ Cη * (Mv + Cvel) * r ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hbx.1)]
      calc |Δη x| * sigmaCoord x.2 * |uR_x|
          ≤ (Cη * r ^ 3 * 1) * ((Mv + Cvel) * r) :=
            mul_le_mul (mul_le_mul hδη hbx.2.1 (lt_of_lt_of_le hσMin hbx.1).le
              (mul_nonneg hCη (pow_nonneg hr.le 3)))
              huR_le (abs_nonneg _) (mul_nonneg (mul_nonneg hCη (pow_nonneg hr.le 3)) zero_le_one)
        _ = Cη * (Mv + Cvel) * (r ^ 3 * r) := by ring
        _ ≤ Cη * (Mv + Cvel) * r ^ 3 :=
            mul_le_mul_of_nonneg_left hr4_le3 (mul_nonneg hCη (add_nonneg hMv hCvel))
    have ha := abs_add_le
      (cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.1))
        d.θc d.φc d.dθ d.dφ x fl.2.1)
      ((hStar x * sigmaCoord x.2) * (uR_x - uS_x) + (Δη x * sigmaCoord x.2) * uR_x)
    have hb := abs_add_le ((hStar x * sigmaCoord x.2) * (uR_x - uS_x))
      ((Δη x * sigmaCoord x.2) * uR_x)
    dsimp only [Cqfl]; linarith only [ha, hb, hf2_x, t1, t2]
  have hwR2_err : |wR 2 - w0 ε x 2| ≤ (Cqfl + Kvfl) * r ^ 3 := by
    have hvr := hvelR_err x hx1 hx2
    have hδη := (hδη_step x hx1 hx2).2.2
    let vR_x := localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3)
      d.θc d.φc d.dθ d.dφ x.1 x.2
    let vS_x := awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
      θi φi (cm ε).dθ (cm ε).dφ x.1 x.2
    have hvR_le : |vR_x| ≤ (Mv + Cvel) * r := by
      have ht := abs_add_le (vR_x - vS_x) vS_x; rw [sub_add_cancel] at ht
      calc |vR_x| ≤ Cvel * r ^ 3 + Mv * r := ht.trans (add_le_add hvr.2 hbx.2.2.2.2.2.2.1)
        _ ≤ Cvel * r + Mv * r := by gcongr
        _ = (Mv + Cvel) * r := by ring
    have hs : wR 2 - w0 ε x 2 =
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.2))
          d.θc d.φc d.dθ d.dφ x fl.2.2 +
        (hStar x * (vR_x - vS_x) + Δη x * vR_x) := by
      have hwb2 : (wbRec ε d).2.2.2.1 x =
          cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.2))
            d.θc d.φc d.dθ d.dφ x fl.2.2 + QφRecStar x := rfl
      dsimp only [wR, w0, QφRecStar, Δη, hStar, vR_x, vS_x]
      simp only [Matrix.cons_val]; rw [hwb2, awbState3_two]; ring
    rw [hs]
    have hh_x : |hStar x| ≤ 2 * hi := by
      have hpos : 0 ≤ hStar x := by linarith only [hhi, hbx.2.2.2.1]
      rw [abs_of_nonneg hpos]; linarith only [hhi, hbx.2.2.2.2.1]
    have t1 : |hStar x * (vR_x - vS_x)| ≤ (2 * hi) * Cvel * r ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hh_x hvr.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t2 : |Δη x * vR_x| ≤ Cη * (Mv + Cvel) * r ^ 3 := by
      rw [abs_mul]
      calc |Δη x| * |vR_x| ≤ (Cη * r ^ 3) * ((Mv + Cvel) * r) :=
            mul_le_mul hδη hvR_le (abs_nonneg _) (mul_nonneg hCη (pow_nonneg hr.le 3))
        _ = Cη * (Mv + Cvel) * (r ^ 3 * r) := by ring
        _ ≤ Cη * (Mv + Cvel) * r ^ 3 :=
            mul_le_mul_of_nonneg_left hr4_le3 (mul_nonneg hCη (add_nonneg hMv hCvel))
    have ha := abs_add_le
      (cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.2.2))
        d.θc d.φc d.dθ d.dφ x fl.2.2)
      (hStar x * (vR_x - vS_x) + Δη x * vR_x)
    have hb := abs_add_le (hStar x * (vR_x - vS_x)) (Δη x * vR_x)
    dsimp only [Cqfl]; linarith only [ha, hb, hf3_x, t1, t2]
  have hwR_norm : ‖wR - w0 ε x‖ ≤ Cval * r ^ 3 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Pi.sub_apply, Real.norm_eq_abs]
    have hc1 : Cη + Kvfl ≤ Cval := (le_max_left _ _).trans (le_max_left _ _)
    have hc2 : Cqfl + Kvfl ≤ Cval := (le_max_right _ _).trans (le_max_left _ _)
    fin_cases i
    · exact hwR0_err.trans (mul_le_mul_of_nonneg_right hc1 (pow_nonneg hr.le 3))
    · exact hwR1_err.trans (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hr.le 3))
    · exact hwR2_err.trans (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hr.le 3))
  have hpT_err : |pT x - ησ0 ε x| ≤ Cval * r ^ 3 := by
    have hpT_eq' : pT x = (wbRec ε d).2.1 x := by
      rw [hpT_eq, hpη_eq, cwenoRecon2D_zero, add_zero]
    have hη_eq : ησ0 ε x = w0 ε x 0 - H0 * sigmaCoord x.2 := by
      dsimp only [ησ0, w0]; rw [awbEtaSigma3_def, awbState3_zero]; ring
    have hw0_eq : wR 0 - w0 ε x 0 = (wbRec ε d).2.1 x - ησ0 ε x := by
      rw [hη_eq]; dsimp only [wR]; simp only [Matrix.cons_val_zero]; ring
    rw [hpT_eq', ← hw0_eq]
    exact hwR0_err.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (pow_nonneg hr.le 3))
  have hphσ_err : |(wbRec ε d).1 x - w0 ε x 0| ≤ Cval * r ^ 3 := by
    have h1 := hstep1_hσ ε hε0 hr1 d hdθ_eq hdφ_eq hθd hφd hdθ1 hdφ1 x hx1 hx2
    have hwb1 : (wbRec ε d).1 x =
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ hσBar))
          d.θc d.φc d.dθ d.dφ x hσBar := rfl
    rw [hwb1]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.le 3))
  have hpT_split : pT = fun y ↦
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ y fl.1 + ησRecStar y := by
    ext y
    change (cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ y fl.1 + ησRecStar y) +
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ 0))
        d.θc d.φc d.dθ d.dφ y 0 = _
    rw [cwenoRecon2D_zero, add_zero]
  have hη0_split : ησ0 ε = fun y ↦ (hStar y - H0) * sigmaCoord y.2 := by
    ext y; dsimp only [ησ0, hStar]; rw [awbEtaSigma3_def]
  have hf1_diffθ : DifferentiableAt ℝ (fun θ' ↦
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ (θ', x.2) fl.1) x.1 := by
    have hs : (fun θ' ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
          d.θc d.φc d.dθ d.dφ (θ', x.2) fl.1) =
        fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ
          (cwenoCoeffs2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
            d.θc d.φc d.dθ d.dφ fl.1) (θ', x.2) :=
      funext fun θ' ↦ (evalQuadBasis2D_cwenoCoeffs2D _ _ _ _ _ _ _ _).symm
    rw [hs]; simp only [evalQuadBasis2D_def]; fun_prop
  have hf1_diffφ : DifferentiableAt ℝ (fun φ' ↦
      cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ (x.1, φ') fl.1) x.2 := by
    have hs : (fun φ' ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
          d.θc d.φc d.dθ d.dφ (x.1, φ') fl.1) =
        fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ
          (cwenoCoeffs2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
            d.θc d.φc d.dθ d.dφ fl.1) (x.1, φ') :=
      funext fun φ' ↦ (evalQuadBasis2D_cwenoCoeffs2D _ _ _ _ _ _ _ _).symm
    rw [hs]; simp only [evalQuadBasis2D_def]; fun_prop
  have hηRec_diffθ : DifferentiableAt ℝ (fun θ' ↦ ησRecStar (θ', x.2)) x.1 := by
    dsimp only [ησRecStar, ηRecStar]; simp only [localEta3_def, sigmaCoord_def]; fun_prop
  have hηRec_diffφ : DifferentiableAt ℝ (fun φ' ↦ ησRecStar (x.1, φ')) x.2 := by
    dsimp only [ησRecStar, ηRecStar]; simp only [localEta3_def, sigmaCoord_def]; fun_prop
  have hdθ_err : |deriv (fun θ' ↦ pT (θ', x.2)) x.1 - deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1| ≤
      Cgrad * r ^ 2 := by
    have hp1 : deriv (fun θ' ↦ pT (θ', x.2)) x.1 =
        deriv (fun θ' ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
          d.θc d.φc d.dθ d.dφ (θ', x.2) fl.1) x.1 +
        deriv (fun θ' ↦ ησRecStar (θ', x.2)) x.1 := by
      rw [hpT_split]; exact deriv_add hf1_diffθ hηRec_diffθ
    have hηR_d : DifferentiableAt ℝ (fun θ' ↦ ηRecStar (θ', x.2)) x.1 := by
      dsimp only [ηRecStar]; simp only [localEta3_def]; fun_prop
    have hh_d : DifferentiableAt ℝ (fun θ' ↦ hStar (θ', x.2) - H0) x.1 := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have hd2 : deriv (fun θ' ↦ ησRecStar (θ', x.2)) x.1 -
          deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1 =
        deriv (fun θ' ↦ Δη (θ', x.2)) x.1 * sigmaCoord x.2 := by
      rw [hη0_split]
      have h1 : deriv (fun θ' ↦ ησRecStar (θ', x.2)) x.1 =
          deriv (fun θ' ↦ ηRecStar (θ', x.2)) x.1 * sigmaCoord x.2 := by
        dsimp only [ησRecStar]; exact (hηR_d.hasDerivAt.mul_const (sigmaCoord x.2)).deriv
      have h2 : deriv (fun θ' ↦ (hStar (θ', x.2) - H0) * sigmaCoord x.2) x.1 =
          deriv (fun θ' ↦ hStar (θ', x.2) - H0) x.1 * sigmaCoord x.2 :=
        (hh_d.hasDerivAt.mul_const (sigmaCoord x.2)).deriv
      have h3 : deriv (fun θ' ↦ Δη (θ', x.2)) x.1 =
          deriv (fun θ' ↦ ηRecStar (θ', x.2)) x.1 - deriv (fun θ' ↦ hStar (θ', x.2) - H0) x.1 := by
        dsimp only [Δη]; exact deriv_sub hηR_d hh_d
      rw [h1, h2, h3]; ring
    rw [hp1, add_sub_assoc, hd2]
    have hf1_d := (hcw_f1.2 x hx1 hx2).2.1
    have h0_d : deriv (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 (θ', x.2)) x.1 = 0 := by
      have hs : (fun θ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 (θ', x.2)) = 0 := by
        ext θ'; simp [evalQuadBasis2D_def]
      rw [hs]; simp
    rw [h0_d, sub_zero] at hf1_d
    have hΔd : |deriv (fun θ' ↦ Δη (θ', x.2)) x.1 * sigmaCoord x.2| ≤ Cgη * r ^ 2 := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hbx.1)]
      exact (mul_le_mul (hδη_step x hx1 hx2).1 hbx.2.1 (lt_of_lt_of_le hσMin hbx.1).le
        (mul_nonneg hCgη (sq_nonneg r))).trans_eq (mul_one _)
    have hCη_nn : 0 ≤ Cη * r ^ 2 := by positivity
    exact (abs_add_le _ _).trans (by dsimp only [Cgrad]; linarith only [hf1_d, hΔd, hCη_nn])
  have hdφ_err : |deriv (fun φ' ↦ pT (x.1, φ')) x.2 - deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2| ≤
      Cgrad * r ^ 2 := by
    have hp1 : deriv (fun φ' ↦ pT (x.1, φ')) x.2 =
        deriv (fun φ' ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
          d.θc d.φc d.dθ d.dφ (x.1, φ') fl.1) x.2 +
        deriv (fun φ' ↦ ησRecStar (x.1, φ')) x.2 := by
      rw [hpT_split]; exact deriv_add hf1_diffφ hηRec_diffφ
    have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
    have hηR_d : DifferentiableAt ℝ (fun φ' ↦ ηRecStar (x.1, φ')) x.2 := by
      dsimp only [ηRecStar]; simp only [localEta3_def]; fun_prop
    have hh_d : DifferentiableAt ℝ (fun φ' ↦ hStar (x.1, φ') - H0) x.2 := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have hd2 : deriv (fun φ' ↦ ησRecStar (x.1, φ')) x.2 -
          deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2 =
        deriv (fun φ' ↦ Δη (x.1, φ')) x.2 * sigmaCoord x.2 + Δη x * (-Real.sin x.2) := by
      rw [hη0_split]
      have h1 : deriv (fun φ' ↦ ησRecStar (x.1, φ')) x.2 =
          deriv (fun φ' ↦ ηRecStar (x.1, φ')) x.2 * sigmaCoord x.2 +
            ηRecStar x * (-Real.sin x.2) := by
        dsimp only [ησRecStar]; exact (hηR_d.hasDerivAt.fun_mul hcos).deriv
      have h2 : deriv (fun φ' ↦ (hStar (x.1, φ') - H0) * sigmaCoord φ') x.2 =
          deriv (fun φ' ↦ hStar (x.1, φ') - H0) x.2 * sigmaCoord x.2 +
            (hStar x - H0) * (-Real.sin x.2) :=
        (hh_d.hasDerivAt.fun_mul hcos).deriv
      have h3 : deriv (fun φ' ↦ Δη (x.1, φ')) x.2 =
          deriv (fun φ' ↦ ηRecStar (x.1, φ')) x.2 - deriv (fun φ' ↦ hStar (x.1, φ') - H0) x.2 := by
        dsimp only [Δη]; exact deriv_sub hηR_d hh_d
      rw [h1, h2, h3]; dsimp only [Δη]; ring
    rw [hp1, add_sub_assoc, hd2]
    have hf1_d := (hcw_f1.2 x hx1 hx2).2.2
    have h0_d : deriv (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 (x.1, φ')) x.2 = 0 := by
      have hs : (fun φ' ↦ evalQuadBasis2D d.θc d.φc d.dθ d.dφ 0 (x.1, φ')) = 0 := by
        ext φ'; simp [evalQuadBasis2D_def]
      rw [hs]; simp
    rw [h0_d, sub_zero] at hf1_d
    have hΔd1 : |deriv (fun φ' ↦ Δη (x.1, φ')) x.2 * sigmaCoord x.2| ≤ Cgη * r ^ 2 := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hσMin hbx.1)]
      exact (mul_le_mul (hδη_step x hx1 hx2).2.1 hbx.2.1 (lt_of_lt_of_le hσMin hbx.1).le
        (mul_nonneg hCgη (sq_nonneg r))).trans_eq (mul_one _)
    have hΔd2 : |Δη x * (-Real.sin x.2)| ≤ Cη * r ^ 2 := by
      rw [abs_mul, abs_neg]
      calc |Δη x| * |Real.sin x.2| ≤ (Cη * r ^ 3) * 1 :=
            mul_le_mul (hδη_step x hx1 hx2).2.2 (Real.abs_sin_le_one _) (abs_nonneg _)
              (mul_nonneg hCη (pow_nonneg hr.le 3))
        _ = Cη * r ^ 3 := mul_one _
        _ ≤ Cη * r ^ 2 := mul_le_mul_of_nonneg_left hr3_le2 hCη
    have ha' := abs_add_le
      (deriv (fun φ' ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ fl.1))
        d.θc d.φc d.dθ d.dφ (x.1, φ') fl.1) x.2)
      (deriv (fun φ' ↦ Δη (x.1, φ')) x.2 * sigmaCoord x.2 + Δη x * (-Real.sin x.2))
    have hb := abs_add_le (deriv (fun φ' ↦ Δη (x.1, φ')) x.2 * sigmaCoord x.2)
      (Δη x * (-Real.sin x.2))
    dsimp only [Cgrad]; linarith only [ha', hb, hf1_d, hΔd1, hΔd2]
  exact ⟨hbx.1, hbx.2.1, hhσ_lo, hm1, hm2, hwR_norm, hpT_err, hphσ_err, hdθ_err, hdφ_err⟩

/-- Canonical orthogonal $\ell^2$-projection specialization (`cwenoDivFreeCoeffs3`) of
`cwenoAwb3_cell_approx_of_proj` for `cwenoAwb3WbRec`. -/
theorem cwenoAwb3_cell_approx (P : SphericalParams)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
    let w0 : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε ↦
      awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    let ησ0 : ℝ → ℝ × ℝ → ℝ := fun ε ↦
      awbEtaSigma3 P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    let wbRec : ℝ → CartesianCell2D →
        (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
          (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun ε d ↦
      cwenoAwb3WbRec P εWeno θi φi (cm ε).dθ (cm ε).dφ hi H0 u v d ε
    ∃ δ Cval Cgrad Cmom : ℝ, 0 < δ ∧ 0 ≤ Cval ∧ 0 ≤ Cgrad ∧ 0 ≤ Cmom ∧
      ∀ (ε : ℝ), ε ≠ 0 → |ε| ≤ δ →
        ∀ (d : CartesianCell2D),
          d.dθ = (cm ε).dθ → d.dφ = (cm ε).dφ →
          |d.θc - θi| ≤ (cm ε).dθ → |d.φc - φi| ≤ (cm ε).dφ →
          ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
            let wR : Fin 3 → ℝ :=
              ![(wbRec ε d).2.1 x + H0 * sigmaCoord x.2,
                (wbRec ε d).2.2.1 x, (wbRec ε d).2.2.2.1 x]
            let pT : ℝ × ℝ → ℝ := (wbRec ε d).2.2.2.2.1
            sigmaCoord φi / 2 ≤ sigmaCoord x.2 ∧ sigmaCoord x.2 ≤ 1 ∧
            (hi / 2) * (sigmaCoord φi / 2) ≤ w0 ε x 0 ∧
            |w0 ε x 1| ≤ Cmom * |ε| ∧ |w0 ε x 2| ≤ Cmom * |ε| ∧
            ‖wR - w0 ε x‖ ≤ Cval * |ε| ^ 3 ∧
            |pT x - ησ0 ε x| ≤ Cval * |ε| ^ 3 ∧
            |(wbRec ε d).1 x - w0 ε x 0| ≤ Cval * |ε| ^ 3 ∧
            |deriv (fun θ' ↦ pT (θ', x.2)) x.1 -
              deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
            |deriv (fun φ' ↦ pT (x.1, φ')) x.2 -
              deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 :=
  cwenoAwb3_cell_approx_of_proj cwenoDivFreeCoeffs3 cwenoDivFreeCoeffs3_isDivFreeProjection3
    P εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi hσi u v hdiv

end Papers.arxiv_2510_16002
