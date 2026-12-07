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

public import Papers.arxiv_2510_16002.CWENOApproximation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Cell-Level Third-Order CWENO Well-Balanced Reconstruction Bounds

This module defines the end-to-end third-order CWENO well-balanced reconstruction operator
`cwenoAwb3WbRec` from Sections 4.2.1 and 4.2.3 of `arXiv:2510.16002v1`, together with the
supporting box bounds, stencil-distance estimates, null-divergence projection stability lemma, and
Step-1 `phσ` quadratic approximation lemma used to establish the uniform cell accuracy theorem in
`CWENOWellBalancedCell`.

## Main declarations

- `cwenoAwb3WbRec`: full 9-cell $2 \times 2$ Gauss average, $Q / h_\sigma$ velocity recovery,
  nonlinear `cwenoCoeffs2D`, null-divergence projection `cwenoDivFreeCoeffs3`, `localC3`, local
  geostrophic substitute `(localEta3, localVelTheta3, localSigmaVelPhi3)`, and 5-step
  `wbReconstruct` with `cwenoRecon2D`.
- `gauss2x2_stencil9_point_dist`, `cwenoDivFreeCoeffs3_sub_le`, `localVel_sub_of_coeffs_le`,
  `localVel3_box_bounds`, `localEta3_zero_box_bound`: box and projection estimates.
- `cwenoAwb3_step1_phσ_bound`: Step-1 `phσ` $\mathcal{O}(|\epsilon|^3)$ error estimate for
  `hσBar` via `cwenoRecon2D_of_quad_plus_err`.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1 and 4.2.3.

## Formalization Notes

None (all results here are proved under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2510_16002

open NumericalAnalysis.FiniteVolume
open scoped Matrix

/-! ### 1. End-to-End 3rd-Order CWENO Well-Balanced Reconstruction Pipeline -/

/-- End-to-end third-order CWENO well-balanced reconstruction tuple on cell `d` parameterized by
an arbitrary null-divergence projection `proj` (`IsDivFreeProjection3`) starting from 9-cell
$2 \times 2$ Gauss stencil averages of `awbState3` for a divergence-free quadratic velocity field
`(u, v)` centered at `(θ0, φ0)` with cell widths `(dθ0, dφ0)`, under normalized constant
atmospheric pressure ($p^a \equiv 0$). -/
@[expose] noncomputable def cwenoAwb3WbRecWith
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (P : SphericalParams) (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ)
    (u v : Fin 6 → ℝ) (d : CartesianCell2D) (ε : ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
  let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3) θ0 φ0 dθ0 dφ0
  let hσBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 0)
  let σBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ sigmaCoord x.2)
  let ησBar : Fin 9 → ℝ := fun k ↦ hσBar k - avg9 k (fun x ↦ H0 * sigmaCoord x.2)
  let QθBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 1)
  let QφBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 2)
  let uθBar : Fin 9 → ℝ := fun k ↦ QθBar k / hσBar k
  let σuφBar : Fin 9 → ℝ := fun k ↦ σBar k * (QφBar k / hσBar k)
  let τu := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ uθBar)
  let τv := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ σuφBar)
  let u' := cwenoCoeffs2D εWeno τu d.θc d.φc d.dθ d.dφ uθBar
  let v' := cwenoCoeffs2D εWeno τv d.θc d.φc d.dθ d.dφ σuφBar
  let uv := proj u' v'
  let uR := uv.1
  let vR := uv.2
  let CStar := localC3 P (ησBar 0) (σBar 0) (uR 0) (uR 2) (uR 4) (vR 1) d.φc d.dθ d.dφ
  let ηRecStar : ℝ × ℝ → ℝ := fun x ↦
    localEta3 P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
      (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
  let ησRecStar : ℝ × ℝ → ℝ := fun x ↦ ηRecStar x * sigmaCoord x.2
  let QθRecStar : ℝ × ℝ → ℝ := fun x ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
    localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ x.1 x.2
  let QφRecStar : ℝ × ℝ → ℝ := fun x ↦ (ηRecStar x + H0) *
    localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
  let recon : (ℝ × ℝ) → (Fin 9 → ℝ) → ℝ := fun x data ↦
    cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ data))
      d.θc d.φc d.dθ d.dφ x data
  wbReconstruct recon ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
    (fun k ↦ avg9 k ησRecStar) (fun k ↦ avg9 k QθRecStar) (fun k ↦ avg9 k QφRecStar)

theorem cwenoAwb3WbRecWith_def
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (P : SphericalParams) (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ)
    (u v : Fin 6 → ℝ) (d : CartesianCell2D) (ε : ℝ) :
    cwenoAwb3WbRecWith proj P εWeno θ0 φ0 dθ0 dφ0 hi H0 u v d ε =
      let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
      let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θ0 φ0 dθ0 dφ0
      let hσBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 0)
      let σBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ sigmaCoord x.2)
      let ησBar : Fin 9 → ℝ := fun k ↦ hσBar k - avg9 k (fun x ↦ H0 * sigmaCoord x.2)
      let QθBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 1)
      let QφBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 2)
      let uθBar : Fin 9 → ℝ := fun k ↦ QθBar k / hσBar k
      let σuφBar : Fin 9 → ℝ := fun k ↦ σBar k * (QφBar k / hσBar k)
      let τu := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ uθBar)
      let τv := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ σuφBar)
      let u' := cwenoCoeffs2D εWeno τu d.θc d.φc d.dθ d.dφ uθBar
      let v' := cwenoCoeffs2D εWeno τv d.θc d.φc d.dθ d.dφ σuφBar
      let uv := proj u' v'
      let uR := uv.1
      let vR := uv.2
      let CStar := localC3 P (ησBar 0) (σBar 0) (uR 0) (uR 2) (uR 4) (vR 1) d.φc d.dθ d.dφ
      let ηRecStar : ℝ × ℝ → ℝ := fun x ↦
        localEta3 P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
          (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
      let ησRecStar : ℝ × ℝ → ℝ := fun x ↦ ηRecStar x * sigmaCoord x.2
      let QθRecStar : ℝ × ℝ → ℝ := fun x ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
        localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ x.1 x.2
      let QφRecStar : ℝ × ℝ → ℝ := fun x ↦ (ηRecStar x + H0) *
        localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
      let recon : (ℝ × ℝ) → (Fin 9 → ℝ) → ℝ := fun x data ↦
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ data))
          d.θc d.φc d.dθ d.dφ x data
      wbReconstruct recon ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
        (fun k ↦ avg9 k ησRecStar) (fun k ↦ avg9 k QθRecStar) (fun k ↦ avg9 k QφRecStar) := rfl

/-- End-to-end third-order CWENO well-balanced reconstruction tuple on cell `d` starting from
9-cell $2 \times 2$ Gauss stencil averages of `awbState3` for a divergence-free quadratic velocity
field `(u, v)` centered at `(θ0, φ0)` with cell widths `(dθ0, dφ0)`, under normalized constant
atmospheric pressure ($p^a \equiv 0$). -/
@[expose] noncomputable def cwenoAwb3WbRec (P : SphericalParams)
    (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ) (u v : Fin 6 → ℝ) (d : CartesianCell2D) (ε : ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  cwenoAwb3WbRecWith cwenoDivFreeCoeffs3 P εWeno θ0 φ0 dθ0 dφ0 hi H0 u v d ε

theorem cwenoAwb3WbRec_def (P : SphericalParams)
    (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ) (u v : Fin 6 → ℝ) (d : CartesianCell2D) (ε : ℝ) :
    cwenoAwb3WbRec P εWeno θ0 φ0 dθ0 dφ0 hi H0 u v d ε =
      let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
      let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θ0 φ0 dθ0 dφ0
      let hσBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 0)
      let σBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ sigmaCoord x.2)
      let ησBar : Fin 9 → ℝ := fun k ↦ hσBar k - avg9 k (fun x ↦ H0 * sigmaCoord x.2)
      let QθBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 1)
      let QφBar : Fin 9 → ℝ := fun k ↦ avg9 k (fun x ↦ w0 x 2)
      let uθBar : Fin 9 → ℝ := fun k ↦ QθBar k / hσBar k
      let σuφBar : Fin 9 → ℝ := fun k ↦ σBar k * (QφBar k / hσBar k)
      let τu := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ uθBar)
      let τv := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ σuφBar)
      let u' := cwenoCoeffs2D εWeno τu d.θc d.φc d.dθ d.dφ uθBar
      let v' := cwenoCoeffs2D εWeno τv d.θc d.φc d.dθ d.dφ σuφBar
      let uv := cwenoDivFreeCoeffs3 u' v'
      let uR := uv.1
      let vR := uv.2
      let CStar := localC3 P (ησBar 0) (σBar 0) (uR 0) (uR 2) (uR 4) (vR 1) d.φc d.dθ d.dφ
      let ηRecStar : ℝ × ℝ → ℝ := fun x ↦
        localEta3 P CStar (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5)
          (vR 0) (vR 1) (vR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
      let ησRecStar : ℝ × ℝ → ℝ := fun x ↦ ηRecStar x * sigmaCoord x.2
      let QθRecStar : ℝ × ℝ → ℝ := fun x ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
        localVelTheta3 (uR 0) (uR 1) (uR 2) (uR 3) (uR 4) (uR 5) d.θc d.φc d.dθ d.dφ x.1 x.2
      let QφRecStar : ℝ × ℝ → ℝ := fun x ↦ (ηRecStar x + H0) *
        localSigmaVelPhi3 (vR 0) (vR 1) (uR 1) (vR 3) (uR 5) (uR 3) d.θc d.φc d.dθ d.dφ x.1 x.2
      let recon : (ℝ × ℝ) → (Fin 9 → ℝ) → ℝ := fun x data ↦
        cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ data))
          d.θc d.φc d.dθ d.dφ x data
      wbReconstruct recon ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
        (fun k ↦ avg9 k ησRecStar) (fun k ↦ avg9 k QθRecStar) (fun k ↦ avg9 k QφRecStar) := rfl

/-! ### 2. Analytic Helper Lemmas for Stencil Bounds and MVT Estimates -/

theorem gauss2x2_sigma_eq (d : CartesianCell2D) :
    gauss2x2CellRule.applyOn d (fun x ↦ sigmaCoord x.2) =
      (Real.cos (d.φc + d.dφ / Real.sqrt 12) + Real.cos (d.φc - d.dφ / Real.sqrt 12)) / 2 := by
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_four]
  simp only [gauss2x2CellRule_weights, gauss2x2CellRule_nodes_zero, gauss2x2CellRule_nodes_one,
    gauss2x2CellRule_nodes_two, gauss2x2CellRule_nodes_three, cellQuadPoint_def, sigmaCoord_def,
    smul_eq_mul]
  have h1 : d.φc + -(1 / Real.sqrt 12) * d.dφ = d.φc - d.dφ / Real.sqrt 12 := by ring
  have h2 : d.φc + 1 / Real.sqrt 12 * d.dφ = d.φc + d.dφ / Real.sqrt 12 := by ring
  rw [h1, h2]; ring

theorem abs_sub_of_hasDerivAt_bound {f f' : ℝ → ℝ} {M a b : ℝ}
    (hd : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t ∈ Set.Icc (min a b) (max a b), |f' t| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc a b) :=
      fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont (fun t _ ↦ hd t)
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have heq : f b - f a = f' c * (b - a) := by rw [hslope, div_mul_cancel₀ _ hpos.ne']
    rw [heq, abs_mul, abs_of_pos hpos]
    refine mul_le_mul_of_nonneg_right (hb c ?_) hpos.le
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨hc.1.le, hc.2.le⟩
  · simp
  · have hcont : ContinuousOn f (Set.Icc b a) :=
      fun t _ ↦ (hd t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont (fun t _ ↦ hd t)
    have hpos : 0 < a - b := sub_pos.mpr hgt
    have heq : f a - f b = f' c * (a - b) := by rw [hslope, div_mul_cancel₀ _ hpos.ne']
    rw [abs_sub_comm, abs_sub_comm b a, heq, abs_mul, abs_of_pos hpos]
    refine mul_le_mul_of_nonneg_right (hb c ?_) hpos.le
    rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨hc.1.le, hc.2.le⟩

theorem gauss2x2_avg_zero_abs_le (d : CartesianCell2D) (g : ℝ × ℝ → ℝ) {σMin E : ℝ}
    (hσMin : 0 < σMin)
    (hσ_pos : ∀ l : Fin 4, σMin ≤ sigmaCoord (cellQuadPoint d gauss2x2CellRule l).2)
    (havg0 : gauss2x2CellRule.applyOn d (fun y ↦ g y * sigmaCoord y.2) = 0)
    (hosc : ∀ l : Fin 4, |g (cellQuadPoint d gauss2x2CellRule l) - g (d.θc, d.φc)| ≤ E) :
    |g (d.θc, d.φc)| ≤ E / σMin := by
  have hσ_le1 : ∀ l : Fin 4, |sigmaCoord (cellQuadPoint d gauss2x2CellRule l).2| ≤ 1 := fun l ↦ by
    rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
  have hσBar_ge : σMin ≤ gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2) := by
    rw [CellQuadRule.applyOn_def]
    calc σMin = ∑ _l : Fin 4, (1 / 4 : ℝ) * σMin := by simp
      _ ≤ ∑ l : Fin 4, gauss2x2CellRule.weights l •
            sigmaCoord (cellQuadPoint d gauss2x2CellRule l).2 := Finset.sum_le_sum fun l _ ↦ by
          rw [gauss2x2CellRule_weights, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hσ_pos l) (by norm_num)
  have hsplit : g (d.θc, d.φc) * gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2) =
      -gauss2x2CellRule.applyOn d (fun y ↦ (g y - g (d.θc, d.φc)) * sigmaCoord y.2) := by
    have hfun : (fun y ↦ (g y - g (d.θc, d.φc)) * sigmaCoord y.2) =
        fun y ↦ g y * sigmaCoord y.2 - g (d.θc, d.φc) * sigmaCoord y.2 := by
      ext y; ring
    rw [hfun, gauss2x2_applyOn_sub, gauss2x2_applyOn_const_mul, havg0]; ring
  have hosc_bnd : |gauss2x2CellRule.applyOn d (fun y ↦ (g y - g (d.θc, d.φc)) * sigmaCoord y.2)| ≤
      E := by
    refine abs_gauss2x2_applyOn_le d _ fun l ↦ ?_
    rw [abs_mul]
    calc |g (cellQuadPoint d gauss2x2CellRule l) - g (d.θc, d.φc)| *
            |sigmaCoord (cellQuadPoint d gauss2x2CellRule l).2|
        ≤ E * 1 := mul_le_mul (hosc l) (hσ_le1 l) (abs_nonneg _) ((abs_nonneg _).trans (hosc l))
      _ = E := mul_one _
  have hσBar_pos : 0 < gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2) :=
    lt_of_lt_of_le hσMin hσBar_ge
  have hprod : |g (d.θc, d.φc)| * σMin ≤ E := by
    calc |g (d.θc, d.φc)| * σMin
        ≤ |g (d.θc, d.φc)| * gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2) :=
          mul_le_mul_of_nonneg_left hσBar_ge (abs_nonneg _)
      _ = |g (d.θc, d.φc) * gauss2x2CellRule.applyOn d (fun y ↦ sigmaCoord y.2)| := by
          rw [abs_mul, abs_of_pos hσBar_pos]
      _ ≤ E := by rw [hsplit, abs_neg]; exact hosc_bnd
  exact (le_div_iff₀ hσMin).mpr hprod

private lemma stencil9_diff_bounds (d : CartesianCell2D) (k : Fin 9) :
    |(stencil9 d k).θc - d.θc| ≤ d.dθ ∧ |(stencil9 d k).φc - d.φc| ≤ d.dφ ∧
      (stencil9 d k).dθ = d.dθ ∧ (stencil9 d k).dφ = d.dφ := by
  have h1 : 0 < d.dθ := d.hdθ; have h2 : 0 < d.dφ := d.hdφ
  fin_cases k
  · refine ⟨by change |d.θc - d.θc| ≤ d.dθ; simp [h1.le],
      by change |d.φc - d.φc| ≤ d.dφ; simp [h2.le], rfl, rfl⟩
  · refine ⟨by
      change |(d.θc - d.dθ) - d.θc| ≤ d.dθ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1],
      by change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos h2], rfl, rfl⟩
  · refine ⟨by change |d.θc - d.θc| ≤ d.dθ; simp [h1.le],
      by change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos h2], rfl, rfl⟩
  · refine ⟨by change |(d.θc + d.dθ) - d.θc| ≤ d.dθ; rw [add_sub_cancel_left, abs_of_pos h1],
      by change |(d.φc + d.dφ) - d.φc| ≤ d.dφ; rw [add_sub_cancel_left, abs_of_pos h2], rfl, rfl⟩
  · refine ⟨by
      change |(d.θc - d.dθ) - d.θc| ≤ d.dθ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1],
      by change |d.φc - d.φc| ≤ d.dφ; simp [h2.le], rfl, rfl⟩
  · refine ⟨by change |(d.θc + d.dθ) - d.θc| ≤ d.dθ; rw [add_sub_cancel_left, abs_of_pos h1],
      by change |d.φc - d.φc| ≤ d.dφ; simp [h2.le], rfl, rfl⟩
  · refine ⟨by
      change |(d.θc - d.dθ) - d.θc| ≤ d.dθ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h1],
      by change |(d.φc - d.dφ) - d.φc| ≤ d.dφ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h2],
      rfl, rfl⟩
  · refine ⟨by change |d.θc - d.θc| ≤ d.dθ; simp [h1.le],
      by change |(d.φc - d.dφ) - d.φc| ≤ d.dφ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h2],
      rfl, rfl⟩
  · refine ⟨by change |(d.θc + d.dθ) - d.θc| ≤ d.dθ; rw [add_sub_cancel_left, abs_of_pos h1],
      by change |(d.φc - d.dφ) - d.φc| ≤ d.dφ; rw [sub_sub_cancel_left, abs_neg, abs_of_pos h2],
      rfl, rfl⟩

theorem gauss2x2_stencil9_point_dist (c d : CartesianCell2D)
    (hdθ : d.dθ = c.dθ) (hdφ : d.dφ = c.dφ)
    (hθd : |d.θc - c.θc| ≤ c.dθ) (hφd : |d.φc - c.φc| ≤ c.dφ) (k : Fin 9) (l : Fin 4) :
    let y := cellQuadPoint (stencil9 d k) gauss2x2CellRule l
    |y.1 - d.θc| ≤ 2 * d.dθ ∧ |y.2 - d.φc| ≤ 2 * d.dφ ∧
      |y.1 - c.θc| ≤ 3 * c.dθ ∧ |y.2 - c.φc| ≤ 3 * c.dφ := by
  intro y
  obtain ⟨hkθ, hkφ, hkdθ, hkdφ⟩ := stencil9_diff_bounds d k
  obtain ⟨hlθ, hlφ⟩ := gauss2x2_cellQuadPoint_mem_Icc (stencil9 d k) l
  rw [hkdθ] at hlθ; rw [hkdφ] at hlφ
  have h1 : |y.1 - d.θc| ≤ 2 * d.dθ := by
    have ht := abs_add_le (y.1 - (stencil9 d k).θc) ((stencil9 d k).θc - d.θc)
    rw [sub_add_sub_cancel] at ht; linarith [d.hdθ]
  have h2 : |y.2 - d.φc| ≤ 2 * d.dφ := by
    have ht := abs_add_le (y.2 - (stencil9 d k).φc) ((stencil9 d k).φc - d.φc)
    rw [sub_add_sub_cancel] at ht; linarith [d.hdφ]
  have h3 : |y.1 - c.θc| ≤ 3 * c.dθ := by
    have ht := abs_add_le (y.1 - d.θc) (d.θc - c.θc)
    rw [sub_add_sub_cancel] at ht; linarith [c.hdθ, hdθ]
  have h4 : |y.2 - c.φc| ≤ 3 * c.dφ := by
    have ht := abs_add_le (y.2 - d.φc) (d.φc - c.φc)
    rw [sub_add_sub_cancel] at ht; linarith [c.hdφ, hdφ]
  exact ⟨h1, h2, h3, h4⟩

theorem cwenoDivFreeCoeffs3_sub_le (u' v' u0 v0 : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u0 v0)
    (e0 e1 e2 : ℝ)
    (hu0 : |u' 0 - u0 0| ≤ e0) (hv0 : |v' 0 - v0 0| ≤ e0)
    (hu1 : |u' 1 - u0 1| ≤ e1) (hu2 : |u' 2 - u0 2| ≤ e1)
    (hv1 : |v' 1 - v0 1| ≤ e1) (hv2 : |v' 2 - v0 2| ≤ e1)
    (hu3 : |u' 3 - u0 3| ≤ e2) (hu4 : |u' 4 - u0 4| ≤ e2) (hu5 : |u' 5 - u0 5| ≤ e2)
    (hv3 : |v' 3 - v0 3| ≤ e2) (hv4 : |v' 4 - v0 4| ≤ e2) (hv5 : |v' 5 - v0 5| ≤ e2) :
    let uR := (cwenoDivFreeCoeffs3 u' v').1
    let vR := (cwenoDivFreeCoeffs3 u' v').2
    (|uR 0 - u0 0| ≤ e0 ∧ |vR 0 - v0 0| ≤ e0) ∧
    (|uR 1 - u0 1| ≤ e1 ∧ |uR 2 - u0 2| ≤ e1 ∧ |vR 1 - v0 1| ≤ e1 ∧ |vR 2 - v0 2| ≤ e1) ∧
    (|uR 3 - u0 3| ≤ e2 ∧ |uR 4 - u0 4| ≤ e2 ∧ |uR 5 - u0 5| ≤ 2 * e2 ∧
     |vR 3 - v0 3| ≤ e2 ∧ |vR 4 - v0 4| ≤ e2 ∧ |vR 5 - v0 5| ≤ 2 * e2) := by
  intro uR vR
  rw [isDivFreeCoeffs3_iff] at hdiv
  rcases hdiv with ⟨hd2, hd4, hd5⟩
  have hlin : ∀ i : Fin 6,
      uR i - u0 i = (cwenoDivFreeCoeffs3 (u' - u0) (v' - v0)).1 i ∧
      vR i - v0 i = (cwenoDivFreeCoeffs3 (u' - u0) (v' - v0)).2 i := by
    have hu : (fun i : Fin 6 ↦ uR i - u0 i) = (cwenoDivFreeCoeffs3 (u' - u0) (v' - v0)).1 := by
      ext i; dsimp only [uR]; rw [cwenoDivFreeCoeffs3_def, cwenoDivFreeCoeffs3_def]
      fin_cases i
      · simp [Pi.sub_apply]
      · dsimp; rw [hd2]; ring
      · simp [Pi.sub_apply]
      · dsimp; rw [hd5]; ring
      · simp [Pi.sub_apply]
      · dsimp; rw [hd4]; ring
    have hv : (fun i : Fin 6 ↦ vR i - v0 i) = (cwenoDivFreeCoeffs3 (u' - u0) (v' - v0)).2 := by
      ext i; dsimp only [vR]; rw [cwenoDivFreeCoeffs3_def, cwenoDivFreeCoeffs3_def]
      fin_cases i
      · simp [Pi.sub_apply]
      · simp [Pi.sub_apply]
      · dsimp; rw [hd2]; ring
      · simp [Pi.sub_apply]
      · dsimp; rw [hd4]; ring
      · dsimp; rw [hd5]; ring
    exact fun i ↦ ⟨congrFun hu i, congrFun hv i⟩
  have he2 : 0 ≤ e2 := (abs_nonneg _).trans hu3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [(hlin 0).1, cwenoDivFreeCoeffs3_def]; simpa using hu0
  · rw [(hlin 0).2, cwenoDivFreeCoeffs3_def]; simpa using hv0
  · rw [(hlin 1).1, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (u' 1 - u0 1) (v' 2 - v0 2)]
  · rw [(hlin 2).1, cwenoDivFreeCoeffs3_def]; simpa using hu2
  · rw [(hlin 1).2, cwenoDivFreeCoeffs3_def]; simpa using hv1
  · rw [(hlin 2).2, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val, Pi.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (v' 2 - v0 2) (u' 1 - u0 1)]
  · rw [(hlin 3).1, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val, Pi.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := abs_sub (u' 3 - u0 3) (2 * (v' 5 - v0 5))
    rw [abs_mul, Nat.abs_ofNat] at h1; linarith
  · rw [(hlin 4).1, cwenoDivFreeCoeffs3_def]; simpa using hu4
  · rw [(hlin 5).1, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val, Pi.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := abs_sub (4 * (u' 5 - u0 5)) (2 * (v' 4 - v0 4))
    rw [abs_mul, abs_mul, Nat.abs_ofNat, Nat.abs_ofNat] at h1; linarith
  · rw [(hlin 3).2, cwenoDivFreeCoeffs3_def]; simpa using hv3
  · rw [(hlin 4).2, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val, Pi.sub_apply]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := abs_sub (v' 4 - v0 4) (2 * (u' 5 - u0 5))
    rw [abs_mul, Nat.abs_ofNat] at h1; linarith
  · rw [(hlin 5).2, cwenoDivFreeCoeffs3_def]
    simp only [Matrix.cons_val, Pi.sub_apply]
    rw [abs_neg, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h1 := abs_sub (u' 3 - u0 3) (2 * (v' 5 - v0 5))
    rw [abs_mul, Nat.abs_ofNat] at h1; linarith

/-- The canonical $\ell^2$ null-divergence projection `cwenoDivFreeCoeffs3` satisfies
`IsDivFreeProjection3` (with stability constant `L = 2`). -/
theorem cwenoDivFreeCoeffs3_isDivFreeProjection3 :
    IsDivFreeProjection3 cwenoDivFreeCoeffs3 := by
  refine ⟨fun u' v' ↦ ?_, fun u' v' ↦ (cwenoDivFreeCoeffs3_minimizer u' v').1,
    2, by norm_num, fun u' v' u0 v0 hdiv e0 e1 e2 hu0 hv0 hu1 hu2 hv1 hv2
      hu3 hu4 hu5 hv3 hv4 hv5 ↦ ?_⟩
  · simp [cwenoDivFreeCoeffs3_def]
  · have hsub := cwenoDivFreeCoeffs3_sub_le u' v' u0 v0 hdiv e0 e1 e2
      hu0 hv0 hu1 hu2 hv1 hv2 hu3 hu4 hu5 hv3 hv4 hv5
    have he1 : 0 ≤ e1 := (abs_nonneg _).trans hu1
    have he2 : 0 ≤ e2 := (abs_nonneg _).trans hu3
    refine ⟨hsub.1,
      ⟨hsub.2.1.1.trans (by linarith), hsub.2.1.2.1.trans (by linarith),
       hsub.2.1.2.2.1.trans (by linarith), hsub.2.1.2.2.2.trans (by linarith)⟩,
      ⟨hsub.2.2.1.trans (by linarith), hsub.2.2.2.1.trans (by linarith),
       hsub.2.2.2.2.1, hsub.2.2.2.2.2.1.trans (by linarith),
       hsub.2.2.2.2.2.2.1.trans (by linarith), hsub.2.2.2.2.2.2.2⟩⟩

theorem localVel_sub_of_coeffs_le (d : CartesianCell2D) (c0 c1 : Fin 6 → ℝ)
    (r C0 K0 K1 K2 : ℝ) (hr : 0 < r) (hC0 : 0 ≤ C0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hdθ : d.dθ ≤ C0 * r) (hdφ : d.dφ ≤ C0 * r)
    (he0 : |c1 0 - c0 0| ≤ K0 * r ^ 3)
    (he1 : |c1 1 - c0 1| ≤ K1 * r ^ 2) (he2 : |c1 2 - c0 2| ≤ K1 * r ^ 2)
    (he3 : |c1 3 - c0 3| ≤ K2 * r) (he4 : |c1 4 - c0 4| ≤ K2 * r) (he5 : |c1 5 - c0 5| ≤ K2 * r)
    (x : ℝ × ℝ) (hx1 : |x.1 - d.θc| ≤ 2 * d.dθ) (hx2 : |x.2 - d.φc| ≤ 2 * d.dφ) :
    |evalQuadBasis2D d.θc d.φc d.dθ d.dφ c1 x - evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x| ≤
      (K0 + 4 * C0 * K1 + 12 * C0 ^ 2 * K2) * r ^ 3 := by
  have hdx : |x.1 - d.θc| ≤ 2 * C0 * r := hx1.trans (by linarith)
  have hdy : |x.2 - d.φc| ≤ 2 * C0 * r := hx2.trans (by linarith)
  have hdx_sq : |(x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12| ≤ 4 * C0 ^ 2 * r ^ 2 := by
    have h1 : (x.1 - d.θc) ^ 2 ≤ 4 * C0 ^ 2 * r ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdx 2).trans_eq (by ring)
    have h2 : d.dθ ^ 2 / 12 ≤ 4 * C0 ^ 2 * r ^ 2 := by
      have hd := pow_le_pow_left₀ d.hdθ.le hdθ 2; rw [mul_pow] at hd; linarith [sq_nonneg d.dθ]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (x.1 - d.θc)], by linarith [sq_nonneg d.dθ]⟩
  have hdy_sq : |(x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12| ≤ 4 * C0 ^ 2 * r ^ 2 := by
    have h1 : (x.2 - d.φc) ^ 2 ≤ 4 * C0 ^ 2 * r ^ 2 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdy 2).trans_eq (by ring)
    have h2 : d.dφ ^ 2 / 12 ≤ 4 * C0 ^ 2 * r ^ 2 := by
      have hd := pow_le_pow_left₀ d.hdφ.le hdφ 2; rw [mul_pow] at hd; linarith [sq_nonneg d.dφ]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (x.2 - d.φc)], by linarith [sq_nonneg d.dφ]⟩
  have hdxy : |(x.1 - d.θc) * (x.2 - d.φc)| ≤ 4 * C0 ^ 2 * r ^ 2 := by
    rw [abs_mul]
    calc |x.1 - d.θc| * |x.2 - d.φc|
        ≤ (2 * C0 * r) * (2 * C0 * r) := mul_le_mul hdx hdy (abs_nonneg _) (by positivity)
      _ = 4 * C0 ^ 2 * r ^ 2 := by ring
  have hsub : evalQuadBasis2D d.θc d.φc d.dθ d.dφ c1 x -
      evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0 x =
      (c1 0 - c0 0) + (c1 1 - c0 1) * (x.1 - d.θc) + (c1 2 - c0 2) * (x.2 - d.φc) +
        (c1 3 - c0 3) * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12) +
        (c1 4 - c0 4) * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12) +
        (c1 5 - c0 5) * ((x.1 - d.θc) * (x.2 - d.φc)) := by
    rw [evalQuadBasis2D_def, evalQuadBasis2D_def]; ring
  rw [hsub]
  have t1 : |(c1 1 - c0 1) * (x.1 - d.θc)| ≤ (K1 * r ^ 2) * (2 * C0 * r) := by
    rw [abs_mul]; exact mul_le_mul he1 hdx (abs_nonneg _) (by positivity)
  have t2 : |(c1 2 - c0 2) * (x.2 - d.φc)| ≤ (K1 * r ^ 2) * (2 * C0 * r) := by
    rw [abs_mul]; exact mul_le_mul he2 hdy (abs_nonneg _) (by positivity)
  have t3 : |(c1 3 - c0 3) * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12)| ≤
      (K2 * r) * (4 * C0 ^ 2 * r ^ 2) := by
    rw [abs_mul]; exact mul_le_mul he3 hdx_sq (abs_nonneg _) (by positivity)
  have t4 : |(c1 4 - c0 4) * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12)| ≤
      (K2 * r) * (4 * C0 ^ 2 * r ^ 2) := by
    rw [abs_mul]; exact mul_le_mul he4 hdy_sq (abs_nonneg _) (by positivity)
  have t5 : |(c1 5 - c0 5) * ((x.1 - d.θc) * (x.2 - d.φc))| ≤
      (K2 * r) * (4 * C0 ^ 2 * r ^ 2) := by
    rw [abs_mul]; exact mul_le_mul he5 hdxy (abs_nonneg _) (by positivity)
  have ha := abs_add_le ((c1 0 - c0 0) + (c1 1 - c0 1) * (x.1 - d.θc) +
    (c1 2 - c0 2) * (x.2 - d.φc) + (c1 3 - c0 3) * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12) +
    (c1 4 - c0 4) * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12))
    ((c1 5 - c0 5) * ((x.1 - d.θc) * (x.2 - d.φc)))
  have hb := abs_add_le ((c1 0 - c0 0) + (c1 1 - c0 1) * (x.1 - d.θc) +
    (c1 2 - c0 2) * (x.2 - d.φc) + (c1 3 - c0 3) * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12))
    ((c1 4 - c0 4) * ((x.2 - d.φc) ^ 2 - d.dφ ^ 2 / 12))
  have hc := abs_add_le ((c1 0 - c0 0) + (c1 1 - c0 1) * (x.1 - d.θc) +
    (c1 2 - c0 2) * (x.2 - d.φc)) ((c1 3 - c0 3) * ((x.1 - d.θc) ^ 2 - d.dθ ^ 2 / 12))
  have hd := abs_add_le ((c1 0 - c0 0) + (c1 1 - c0 1) * (x.1 - d.θc))
    ((c1 2 - c0 2) * (x.2 - d.φc))
  have he := abs_add_le (c1 0 - c0 0) ((c1 1 - c0 1) * (x.1 - d.θc))
  have _ := hr; linarith

/-! ### 3. Box Bounds for Third-Order Local Geostrophic States -/

theorem localVel3_box_bounds (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v)
    (C0 : ℝ) (hC0 : 0 ≤ C0) :
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Mdv := Mu * (2 + 18 * C0)
    0 ≤ Mu ∧ 0 ≤ Mv ∧ 0 ≤ Mdv ∧
    ∀ (c : CartesianCell2D) (r : ℝ), 0 < r → r ≤ 1 →
      c.dθ ≤ C0 * r → c.dφ ≤ C0 * r →
      (∀ (d : CartesianCell2D), |d.θc - c.θc| ≤ c.dθ → |d.φc - c.φc| ≤ c.dφ →
        ∀ j : Fin 6, |shiftQuadCoeffs2D (d.θc - c.θc) (d.φc - c.φc) u j| ≤ Mv ∧
          |shiftQuadCoeffs2D (d.θc - c.θc) (d.φc - c.φc) v j| ≤ Mv) ∧
      (∀ x : ℝ × ℝ, |x.1 - c.θc| ≤ 3 * c.dθ → |x.2 - c.φc| ≤ 3 * c.dφ →
        |localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) c.θc c.φc c.dθ c.dφ x.1 x.2| ≤ Mv ∧
        |localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) c.θc c.φc c.dθ c.dφ x.1 x.2| ≤ Mv ∧
        |localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) c.θc c.φc c.dθ c.dφ x.1 x.2 -
          localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) c.θc c.φc c.dθ c.dφ c.θc c.φc| ≤
          Mdv * (|x.1 - c.θc| + |x.2 - c.φc|) ∧
        |localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) c.θc c.φc c.dθ c.dφ x.1 x.2 -
          localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) c.θc c.φc c.dθ c.dφ c.θc c.φc| ≤
          Mdv * (|x.1 - c.θc| + |x.2 - c.φc|)) := by
  intro Mu Mv Mdv
  have hMu : 0 ≤ Mu := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hMv : 0 ≤ Mv := by positivity
  have hMdv : 0 ≤ Mdv := by positivity
  have hcoef_u (j : Fin 6) : |u j| ≤ Mu :=
    (le_add_of_nonneg_right (abs_nonneg (v j))).trans
      (Finset.single_le_sum (f := fun i : Fin 6 ↦ |u i| + |v i|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  have hcoef_v (j : Fin 6) : |v j| ≤ Mu :=
    (le_add_of_nonneg_left (abs_nonneg (u j))).trans
      (Finset.single_le_sum (f := fun i : Fin 6 ↦ |u i| + |v i|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  refine ⟨hMu, hMv, hMdv, fun c r hr hr1 hdθ hdφ ↦ ?_⟩
  have hshift_one (w : Fin 6 → ℝ) (hw : ∀ j, |w j| ≤ Mu) (δθ δφ : ℝ)
      (hδθ : |δθ| ≤ C0) (hδφ : |δφ| ≤ C0) (j : Fin 6) :
      |shiftQuadCoeffs2D δθ δφ w j| ≤ Mv := by
    rw [shiftQuadCoeffs2D_def]
    have hsq1 : |δθ ^ 2| ≤ C0 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hδθ 2
    have hsq2 : |δφ ^ 2| ≤ C0 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hδφ 2
    have hpr : |δθ * δφ| ≤ C0 ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hδθ hδφ (abs_nonneg _) hC0).trans_eq (sq C0).symm
    fin_cases j
    · change |w 0 + w 1 * δθ + w 2 * δφ + w 3 * δθ ^ 2 + w 4 * δφ ^ 2 + w 5 * δθ * δφ| ≤ Mv
      have t1 : |w 1 * δθ| ≤ Mu * C0 := by
        rw [abs_mul]; exact mul_le_mul (hw 1) hδθ (abs_nonneg _) hMu
      have t2 : |w 2 * δφ| ≤ Mu * C0 := by
        rw [abs_mul]; exact mul_le_mul (hw 2) hδφ (abs_nonneg _) hMu
      have t3 : |w 3 * δθ ^ 2| ≤ Mu * C0 ^ 2 := by
        rw [abs_mul]; exact mul_le_mul (hw 3) hsq1 (abs_nonneg _) hMu
      have t4 : |w 4 * δφ ^ 2| ≤ Mu * C0 ^ 2 := by
        rw [abs_mul]; exact mul_le_mul (hw 4) hsq2 (abs_nonneg _) hMu
      have t5 : |w 5 * δθ * δφ| ≤ Mu * C0 ^ 2 := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul (hw 5) hpr (abs_nonneg _) hMu
      have ha := abs_add_le (w 0 + w 1 * δθ + w 2 * δφ + w 3 * δθ ^ 2 + w 4 * δφ ^ 2)
        (w 5 * δθ * δφ)
      have hb := abs_add_le (w 0 + w 1 * δθ + w 2 * δφ + w 3 * δθ ^ 2) (w 4 * δφ ^ 2)
      have hc := abs_add_le (w 0 + w 1 * δθ + w 2 * δφ) (w 3 * δθ ^ 2)
      have hd := abs_add_le (w 0 + w 1 * δθ) (w 2 * δφ)
      have he := abs_add_le (w 0) (w 1 * δθ)
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 0; linarith
    · change |w 1 + 2 * w 3 * δθ + w 5 * δφ| ≤ Mv
      have t1 : |2 * w 3 * δθ| ≤ 2 * Mu * C0 := by
        rw [abs_mul, abs_mul, Nat.abs_ofNat, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hw 3) hδθ (abs_nonneg _) hMu)
          (by norm_num)).trans_eq (by ring)
      have t2 : |w 5 * δφ| ≤ Mu * C0 := by
        rw [abs_mul]; exact mul_le_mul (hw 5) hδφ (abs_nonneg _) hMu
      have ha := abs_add_le (w 1 + 2 * w 3 * δθ) (w 5 * δφ)
      have hb := abs_add_le (w 1) (2 * w 3 * δθ)
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 1; linarith
    · change |w 2 + 2 * w 4 * δφ + w 5 * δθ| ≤ Mv
      have t1 : |2 * w 4 * δφ| ≤ 2 * Mu * C0 := by
        rw [abs_mul, abs_mul, Nat.abs_ofNat, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hw 4) hδφ (abs_nonneg _) hMu)
          (by norm_num)).trans_eq (by ring)
      have t2 : |w 5 * δθ| ≤ Mu * C0 := by
        rw [abs_mul]; exact mul_le_mul (hw 5) hδθ (abs_nonneg _) hMu
      have ha := abs_add_le (w 2 + 2 * w 4 * δφ) (w 5 * δθ)
      have hb := abs_add_le (w 2) (2 * w 4 * δφ)
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 2; linarith
    · change |w 3| ≤ Mv
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 3; linarith
    · change |w 4| ≤ Mv
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 4; linarith
    · change |w 5| ≤ Mv
      have hnn1 : 0 ≤ Mu * C0 := mul_nonneg hMu hC0
      have hnn2 : 0 ≤ Mu * C0 ^ 2 := mul_nonneg hMu (sq_nonneg C0)
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 5; linarith
  have heval_one (w : Fin 6 → ℝ) (hw : ∀ j, |w j| ≤ Mu) (x : ℝ × ℝ)
      (hx1 : |x.1 - c.θc| ≤ 3 * c.dθ) (hx2 : |x.2 - c.φc| ≤ 3 * c.dφ) :
      |evalQuadBasis2D c.θc c.φc c.dθ c.dφ w x| ≤ Mv ∧
      |evalQuadBasis2D c.θc c.φc c.dθ c.dφ w x -
        evalQuadBasis2D c.θc c.φc c.dθ c.dφ w (c.θc, c.φc)| ≤
        Mdv * (|x.1 - c.θc| + |x.2 - c.φc|) := by
    have hdθ1 : c.dθ ≤ C0 := hdθ.trans ((mul_le_mul_of_nonneg_left hr1 hC0).trans_eq (mul_one _))
    have hdφ1 : c.dφ ≤ C0 := hdφ.trans ((mul_le_mul_of_nonneg_left hr1 hC0).trans_eq (mul_one _))
    have hdx : |x.1 - c.θc| ≤ 3 * C0 := hx1.trans (by linarith)
    have hdy : |x.2 - c.φc| ≤ 3 * C0 := hx2.trans (by linarith)
    have hdx_sq : |(x.1 - c.θc) ^ 2 - c.dθ ^ 2 / 12| ≤ 9 * C0 ^ 2 := by
      have h1 : (x.1 - c.θc) ^ 2 ≤ 9 * C0 ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdx 2).trans_eq (by ring)
      have h2 : c.dθ ^ 2 / 12 ≤ 9 * C0 ^ 2 := by
        have := pow_le_pow_left₀ c.hdθ.le hdθ1 2; linarith [sq_nonneg c.dθ]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (x.1 - c.θc)], by linarith [sq_nonneg c.dθ]⟩
    have hdy_sq : |(x.2 - c.φc) ^ 2 - c.dφ ^ 2 / 12| ≤ 9 * C0 ^ 2 := by
      have h1 : (x.2 - c.φc) ^ 2 ≤ 9 * C0 ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdy 2).trans_eq (by ring)
      have h2 : c.dφ ^ 2 / 12 ≤ 9 * C0 ^ 2 := by
        have := pow_le_pow_left₀ c.hdφ.le hdφ1 2; linarith [sq_nonneg c.dφ]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (x.2 - c.φc)], by linarith [sq_nonneg c.dφ]⟩
    have hdxy : |(x.1 - c.θc) * (x.2 - c.φc)| ≤ 9 * C0 ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hdx hdy (abs_nonneg _) (by positivity)).trans_eq (by ring)
    constructor
    · rw [evalQuadBasis2D_def]
      have t1 : |w 1 * (x.1 - c.θc)| ≤ Mu * (3 * C0) := by
        rw [abs_mul]; exact mul_le_mul (hw 1) hdx (abs_nonneg _) hMu
      have t2 : |w 2 * (x.2 - c.φc)| ≤ Mu * (3 * C0) := by
        rw [abs_mul]; exact mul_le_mul (hw 2) hdy (abs_nonneg _) hMu
      have t3 : |w 3 * ((x.1 - c.θc) ^ 2 - c.dθ ^ 2 / 12)| ≤ Mu * (9 * C0 ^ 2) := by
        rw [abs_mul]; exact mul_le_mul (hw 3) hdx_sq (abs_nonneg _) hMu
      have t4 : |w 4 * ((x.2 - c.φc) ^ 2 - c.dφ ^ 2 / 12)| ≤ Mu * (9 * C0 ^ 2) := by
        rw [abs_mul]; exact mul_le_mul (hw 4) hdy_sq (abs_nonneg _) hMu
      have t5 : |w 5 * (x.1 - c.θc) * (x.2 - c.φc)| ≤ Mu * (9 * C0 ^ 2) := by
        rw [mul_assoc, abs_mul]; exact mul_le_mul (hw 5) hdxy (abs_nonneg _) hMu
      have ha := abs_add_le (w 0 + w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc) +
        w 3 * ((x.1 - c.θc) ^ 2 - c.dθ ^ 2 / 12) + w 4 * ((x.2 - c.φc) ^ 2 - c.dφ ^ 2 / 12))
        (w 5 * (x.1 - c.θc) * (x.2 - c.φc))
      have hb := abs_add_le (w 0 + w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc) +
        w 3 * ((x.1 - c.θc) ^ 2 - c.dθ ^ 2 / 12)) (w 4 * ((x.2 - c.φc) ^ 2 - c.dφ ^ 2 / 12))
      have hc := abs_add_le (w 0 + w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc))
        (w 3 * ((x.1 - c.θc) ^ 2 - c.dθ ^ 2 / 12))
      have hd := abs_add_le (w 0 + w 1 * (x.1 - c.θc)) (w 2 * (x.2 - c.φc))
      have he := abs_add_le (w 0) (w 1 * (x.1 - c.θc))
      have hMv_eq : Mv = Mu + 6 * (Mu * C0) + 27 * (Mu * C0 ^ 2) := by dsimp only [Mv]; ring
      have := hw 0; linarith
    · have hsub : evalQuadBasis2D c.θc c.φc c.dθ c.dφ w x -
          evalQuadBasis2D c.θc c.φc c.dθ c.dφ w (c.θc, c.φc) =
          w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc) +
            w 3 * (x.1 - c.θc) ^ 2 + w 4 * (x.2 - c.φc) ^ 2 +
            w 5 * (x.1 - c.θc) * (x.2 - c.φc) := by
        rw [evalQuadBasis2D_def, evalQuadBasis2D_def]; ring
      rw [hsub]
      have t1 : |w 1 * (x.1 - c.θc)| ≤ Mu * |x.1 - c.θc| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw 1) (abs_nonneg _)
      have t2 : |w 2 * (x.2 - c.φc)| ≤ Mu * |x.2 - c.φc| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw 2) (abs_nonneg _)
      have t3 : |w 3 * (x.1 - c.θc) ^ 2| ≤ Mu * (3 * C0) * |x.1 - c.θc| := by
        rw [abs_mul, abs_pow, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hw 3) hdx (abs_nonneg _) hMu) (abs_nonneg _)
      have t4 : |w 4 * (x.2 - c.φc) ^ 2| ≤ Mu * (3 * C0) * |x.2 - c.φc| := by
        rw [abs_mul, abs_pow, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hw 4) hdy (abs_nonneg _) hMu) (abs_nonneg _)
      have t5 : |w 5 * (x.1 - c.θc) * (x.2 - c.φc)| ≤ Mu * (3 * C0) * |x.1 - c.θc| := by
        rw [abs_mul, abs_mul, mul_comm (|w 5| * |x.1 - c.θc|), ← mul_assoc]
        have h1 : |x.2 - c.φc| * |w 5| ≤ (3 * C0) * Mu :=
          mul_le_mul hdy (hw 5) (abs_nonneg _) (by positivity)
        exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by ring)
      have ha := abs_add_le (w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc) +
        w 3 * (x.1 - c.θc) ^ 2 + w 4 * (x.2 - c.φc) ^ 2) (w 5 * (x.1 - c.θc) * (x.2 - c.φc))
      have hb := abs_add_le (w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc) +
        w 3 * (x.1 - c.θc) ^ 2) (w 4 * (x.2 - c.φc) ^ 2)
      have hc := abs_add_le (w 1 * (x.1 - c.θc) + w 2 * (x.2 - c.φc)) (w 3 * (x.1 - c.θc) ^ 2)
      have hd := abs_add_le (w 1 * (x.1 - c.θc)) (w 2 * (x.2 - c.φc))
      have hMdv_eq : Mdv * (|x.1 - c.θc| + |x.2 - c.φc|) =
          2 * (Mu * |x.1 - c.θc|) + 2 * (Mu * |x.2 - c.φc|) +
          18 * (Mu * C0 * |x.1 - c.θc|) + 18 * (Mu * C0 * |x.2 - c.φc|) := by
        dsimp only [Mdv]; ring
      have hnn1 : 0 ≤ Mu * |x.1 - c.θc| := by positivity
      have hnn2 : 0 ≤ Mu * |x.2 - c.φc| := by positivity
      have hnn3 : 0 ≤ Mu * C0 * |x.1 - c.θc| := by positivity
      have hnn4 : 0 ≤ Mu * C0 * |x.2 - c.φc| := by positivity
      linarith
  refine ⟨fun d hθd hφd j ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hdθ1 : c.dθ ≤ C0 := hdθ.trans ((mul_le_mul_of_nonneg_left hr1 hC0).trans_eq (mul_one _))
    have hdφ1 : c.dφ ≤ C0 := hdφ.trans ((mul_le_mul_of_nonneg_left hr1 hC0).trans_eq (mul_one _))
    exact ⟨hshift_one u hcoef_u _ _ (hθd.trans hdθ1) (hφd.trans hdφ1) j,
      hshift_one v hcoef_v _ _ (hθd.trans hdθ1) (hφd.trans hdφ1) j⟩
  · have heu := heval_one u hcoef_u x hx1 hx2
    have hev := heval_one v hcoef_v x hx1 hx2
    have hE1 := evalQuadBasis2D_eq_localGeostrophic3_of_isDivFree hdiv c.θc c.φc c.dθ c.dφ x.1 x.2
    have hE2 := evalQuadBasis2D_eq_localGeostrophic3_of_isDivFree hdiv c.θc c.φc c.dθ c.dφ c.θc c.φc
    rw [hE1.1, hE2.1] at heu; rw [hE1.2, hE2.2] at hev
    exact ⟨heu.1, hev.1, heu.2, hev.2⟩

theorem localEta3_zero_box_bound (P : SphericalParams) (u v : Fin 6 → ℝ)
    (hdiv : IsDivFreeCoeffs3 u v) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
    0 ≤ Mη ∧ ∀ (c : CartesianCell2D) (r : ℝ), 0 < r → r ≤ 1 →
      c.dθ ≤ C0 * r → c.dφ ≤ C0 * r →
      ∀ x : ℝ × ℝ, |x.1 - c.θc| ≤ 3 * c.dθ → |x.2 - c.φc| ≤ 3 * c.dφ →
        |localEta3 P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) c.θc c.φc c.dθ c.dφ x.1 x.2| ≤ Mη * r := by
  intro Mu Mv Mη
  have hvb := localVel3_box_bounds u v hdiv C0 hC0
  have hMu : 0 ≤ Mu := hvb.1; have hMv : 0 ≤ Mv := hvb.2.1
  have hR := P.hR; have hg := P.hg
  refine ⟨by positivity, fun c r hr hr1 hdθ hdφ x hx1 hx2 ↦ ?_⟩
  have hbox := (hvb.2.2.2 c r hr hr1 hdθ hdφ).2
  set η1 : ℝ → ℝ → ℝ :=
    localEta3 P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3) c.θc c.φc c.dθ c.dφ
  have hη0 : η1 c.θc c.φc = 0 := by dsimp only [η1]; rw [localEta3_def]; ring
  have hgrad := localGeostrophic3_grad_eq P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (v 0) (v 1) (v 3) c.θc c.φc c.dθ c.dφ
  have hf_le : |coriolisParam P.Ω c.φc| ≤ 2 * |P.Ω| := by
    rw [coriolisParam_def, abs_mul, abs_mul, Nat.abs_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one c.φc) (by positivity)).trans_eq
      (mul_one _)
  have hdiffθ (φ : ℝ) (θ : ℝ) : HasDerivAt (fun θ' ↦ η1 θ' φ)
      ((P.R * coriolisParam P.Ω c.φc / P.g) *
        localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) c.θc c.φc c.dθ c.dφ θ φ) θ := by
    have hd : DifferentiableAt ℝ (fun θ' ↦ η1 θ' φ) θ := by
      dsimp only [η1]; simp only [localEta3_def]; fun_prop
    have hdeq : deriv (fun θ' ↦ η1 θ' φ) θ =
        (P.R * coriolisParam P.Ω c.φc / P.g) *
          localSigmaVelPhi3 (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) c.θc c.φc c.dθ c.dφ θ φ := by
      have h1 := hgrad.1 θ φ; field_simp [P.g_ne_zero]; linarith
    rw [← hdeq]; exact hd.hasDerivAt
  have hdiffφ (θ : ℝ) (φ : ℝ) : HasDerivAt (fun φ' ↦ η1 θ φ')
      (-(P.R * coriolisParam P.Ω c.φc / P.g) *
        localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) c.θc c.φc c.dθ c.dφ θ φ) φ := by
    have hd : DifferentiableAt ℝ (fun φ' ↦ η1 θ φ') φ := by
      dsimp only [η1]; simp only [localEta3_def]; fun_prop
    have hdeq : deriv (fun φ' ↦ η1 θ φ') φ =
        -(P.R * coriolisParam P.Ω c.φc / P.g) *
          localVelTheta3 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) c.θc c.φc c.dθ c.dφ θ φ := by
      have h1 := hgrad.2.1 θ φ; field_simp [P.g_ne_zero]; linarith
    rw [← hdeq]; exact hd.hasDerivAt
  have hstep1 : |η1 x.1 x.2 - η1 c.θc x.2| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * |x.1 - c.θc| := by
    refine abs_sub_of_hasDerivAt_bound (f := fun θ' ↦ η1 θ' x.2) (hdiffθ x.2) fun t ht ↦ ?_
    have ht_dist : |t - c.θc| ≤ 3 * c.dθ := by
      rcases abs_le.mp hx1 with ⟨h1, h2⟩
      have hlo : c.θc - 3 * c.dθ ≤ min c.θc x.1 := le_min (by linarith [c.hdθ]) (by linarith)
      have hhi : max c.θc x.1 ≤ c.θc + 3 * c.dθ := max_le (by linarith [c.hdθ]) (by linarith)
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le hR.le) hg.le)
      (hbox (t, x.2) ht_dist hx2).2.1 (abs_nonneg _) (by positivity)
  have hstep2 : |η1 c.θc x.2 - η1 c.θc c.φc| ≤
      (P.R * (2 * |P.Ω|) / P.g) * Mv * |x.2 - c.φc| := by
    refine abs_sub_of_hasDerivAt_bound (f := fun φ' ↦ η1 c.θc φ') (hdiffφ c.θc) fun t ht ↦ ?_
    have ht_dist : |t - c.φc| ≤ 3 * c.dφ := by
      rcases abs_le.mp hx2 with ⟨h1, h2⟩
      have hlo : c.φc - 3 * c.dφ ≤ min c.φc x.2 := le_min (by linarith [c.hdφ]) (by linarith)
      have hhi : max c.φc x.2 ≤ c.φc + 3 * c.dφ := max_le (by linarith [c.hdφ]) (by linarith)
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_le hR.le) hg.le)
      (hbox (c.θc, t) (by rw [sub_self, abs_zero]; linarith [c.hdθ]) ht_dist).1
      (abs_nonneg _) (by positivity)
  have htri : |η1 x.1 x.2| ≤ |η1 x.1 x.2 - η1 c.θc x.2| + |η1 c.θc x.2 - η1 c.θc c.φc| := by
    have h0eq : η1 x.1 x.2 = (η1 x.1 x.2 - η1 c.θc x.2) + (η1 c.θc x.2 - η1 c.θc c.φc) := by
      rw [hη0]; ring
    calc |η1 x.1 x.2|
        = |(η1 x.1 x.2 - η1 c.θc x.2) + (η1 c.θc x.2 - η1 c.θc c.φc)| := congrArg abs h0eq
      _ ≤ |η1 x.1 x.2 - η1 c.θc x.2| + |η1 c.θc x.2 - η1 c.θc c.φc| := abs_add_le _ _
  have hdx : |x.1 - c.θc| ≤ 3 * C0 * r := hx1.trans (by linarith)
  have hdy : |x.2 - c.φc| ≤ 3 * C0 * r := hx2.trans (by linarith)
  calc |η1 x.1 x.2|
      ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * |x.1 - c.θc| +
          (P.R * (2 * |P.Ω|) / P.g) * Mv * |x.2 - c.φc| := htri.trans (add_le_add hstep1 hstep2)
    _ ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * (3 * C0 * r) +
          (P.R * (2 * |P.Ω|) / P.g) * Mv * (3 * C0 * r) := by gcongr
    _ = Mη * r := by dsimp only [Mη]; ring

/-! ### 4. Step-1 $h_\sigma$ CWENO Approximation Bound -/

/-- Uniform $O(r^3)$ accuracy of Step-1 `cwenoRecon2D` on cell averages `hσBar` of `w0 ε _ 0`
across `[d.θc ± 2 d.dθ] × [d.φc ± 2 d.dφ]`. -/
theorem cwenoAwb3_step1_phσ_bound (P : SphericalParams)
    (εWeno θi φi cθ cφ hi : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
    ∃ Chσ : ℝ, 0 ≤ Chσ ∧
      ∀ (ε : ℝ), ε ≠ 0 → |ε| ≤ 1 →
        ∀ (d : CartesianCell2D),
          d.dθ = (cm ε).dθ → d.dφ = (cm ε).dφ →
          |d.θc - θi| ≤ (cm ε).dθ → |d.φc - φi| ≤ (cm ε).dφ →
          d.dθ ≤ 1 → d.dφ ≤ 1 →
          let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
            (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
          let hσBar : Fin 9 → ℝ := fun k ↦
            gauss2x2CellRule.applyOn (stencil9 d k) (fun y ↦ w0 y 0)
          let τhσ := wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ hσBar)
          ∀ x : ℝ × ℝ, |x.1 - d.θc| ≤ 2 * d.dθ → |x.2 - d.φc| ≤ 2 * d.dφ →
            |cwenoRecon2D εWeno τhσ d.θc d.φc d.dθ d.dφ x hσBar - w0 x 0| ≤ Chσ * |ε| ^ 3 := by
  intro cm
  let C0 := max cθ cφ
  let Mu := ∑ j : Fin 6, (|u j| + |v j|)
  let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
  let Mdv := Mu * (2 + 18 * C0)
  let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
  let cLo := min cθ cφ
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hR := P.hR; have hg := P.hg
  have hvb := localVel3_box_bounds u v hdiv C0 hC0.le
  have hMv : 0 ≤ Mv := hvb.2.1; have hMdv : 0 ≤ Mdv := hvb.2.2.1
  have hηb := localEta3_zero_box_bound P u v hdiv C0 hC0.le
  have hMη : 0 ≤ Mη := hηb.1
  let M0_hσ : ℝ := 2 * hi + Mη + (P.R * (2 * |P.Ω|) / P.g) * Mv
  have hM0_hσ : 0 ≤ M0_hσ := by positivity
  let B_hσ : ℝ := hi * (4 / 3) * C0 ^ 3 + Mη * (2 * C0) +
    (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (36 * C0 ^ 2))
  have hB_hσ : 0 ≤ B_hσ := by positivity
  obtain ⟨_, _, _, Kvhσ, _, _, _, _, hKvhσ, _, hcw_hσ⟩ :=
    cwenoRecon2D_of_quad_plus_err εWeno cLo C0 M0_hσ B_hσ hεWeno hcLo hM0_hσ hB_hσ
  refine ⟨Kvhσ + B_hσ, by positivity, ?_⟩
  intro ε hε0 hε1 d hdθ_eq hdφ_eq hθd hφd hdθ1 hdφ1 w0 hσBar τhσ x hx1 hx2
  set r : ℝ := |ε|
  have hr : 0 < r := abs_pos.mpr hε0
  have hdθ_cm : (cm ε).dθ = cθ * r := meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hdφ_cm : (cm ε).dφ = cφ * r := meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hcm_hdθ := (cm ε).hdθ; have hcm_hdφ := (cm ε).hdφ
  have hθLo : cLo * r ≤ d.dθ := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
  have hθHi : d.dθ ≤ C0 * r := by
    rw [hdθ_eq, hdθ_cm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hφLo : cLo * r ≤ d.dφ := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
  have hφHi : d.dφ ≤ C0 * r := by
    rw [hdφ_eq, hdφ_cm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  have hcmθHi : (cm ε).dθ ≤ C0 * r := hdθ_eq ▸ hθHi
  have hcmφHi : (cm ε).dφ ≤ C0 * r := hdφ_eq ▸ hφHi
  have hbox_uv := hvb.2.2.2 (cm ε) r hr hε1 hcmθHi hcmφHi
  have hbox_η := hηb.2 (cm ε) r hr hε1 hcmθHi hcmφHi
  set η1 : ℝ × ℝ → ℝ := fun y ↦
    localEta3 P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      θi φi (cm ε).dθ (cm ε).dφ y.1 y.2
  set u0c := awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    θi φi (cm ε).dθ (cm ε).dφ θi φi
  set v0c := awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
    θi φi (cm ε).dθ (cm ε).dφ θi φi
  set gθ := (P.R * coriolisParam P.Ω φi / P.g) * v0c
  set gφ := -(P.R * coriolisParam P.Ω φi / P.g) * u0c
  let c0_hσ : Fin 6 → ℝ :=
    ![hi * (Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)) +
        ε * η1 (d.θc, d.φc) * Real.cos d.φc,
      gθ * Real.cos d.φc,
      hi * (-Real.sin d.φc) + gφ * Real.cos d.φc,
      0, hi * (-(Real.cos d.φc / 2)), 0]
  have hc0_0 : c0_hσ 0 = hi * (Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)) +
      ε * η1 (d.θc, d.φc) * Real.cos d.φc := rfl
  have hc0_1 : c0_hσ 1 = gθ * Real.cos d.φc := rfl
  have hc0_2 : c0_hσ 2 = hi * (-Real.sin d.φc) + gφ * Real.cos d.φc := rfl
  have hc0_3 : c0_hσ 3 = 0 := rfl
  have hc0_4 : c0_hσ 4 = hi * (-(Real.cos d.φc / 2)) := rfl
  have hc0_5 : c0_hσ 5 = 0 := rfl
  have hf_i_bnd : |coriolisParam P.Ω φi| ≤ 2 * |P.Ω| := by
    rw [coriolisParam_def, abs_mul, abs_mul, Nat.abs_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φi) (by positivity)).trans_eq (mul_one _)
  have hbox_pt (y : ℝ × ℝ) (hy1 : |y.1 - θi| ≤ 3 * (cm ε).dθ)
      (hy2 : |y.2 - φi| ≤ 3 * (cm ε).dφ) := hbox_uv.2 y hy1 hy2
  have hu0c_bnd : |u0c| ≤ Mv * r := by
    have h0 := hbox_pt (θi, φi) (by rw [sub_self, abs_zero]; linarith)
      (by rw [sub_self, abs_zero]; linarith)
    dsimp only [u0c]; rw [awbVelTheta3_def, abs_mul]
    exact (mul_le_mul_of_nonneg_left h0.1 hr.le).trans_eq (mul_comm _ _)
  have hv0c_bnd : |v0c| ≤ Mv * r := by
    have h0 := hbox_pt (θi, φi) (by rw [sub_self, abs_zero]; linarith)
      (by rw [sub_self, abs_zero]; linarith)
    dsimp only [v0c]; rw [awbSigmaVelPhi3_def, abs_mul]
    exact (mul_le_mul_of_nonneg_left h0.2.1 hr.le).trans_eq (mul_comm _ _)
  have hgθ_bnd : |gθ| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * r := by
    dsimp only [gθ]; rw [abs_mul, abs_div, abs_mul, abs_of_pos P.hR, abs_of_pos P.hg]
    calc P.R * |coriolisParam P.Ω φi| / P.g * |v0c|
        ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mv * r) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_i_bnd P.hR.le)
            P.hg.le) hv0c_bnd (abs_nonneg _) (by positivity)
      _ = (P.R * (2 * |P.Ω|) / P.g) * Mv * r := by ring
  have hgφ_bnd : |gφ| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * r := by
    dsimp only [gφ]; rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos P.hR, abs_of_pos P.hg]
    calc P.R * |coriolisParam P.Ω φi| / P.g * |u0c|
        ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mv * r) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf_i_bnd P.hR.le)
            P.hg.le) hu0c_bnd (abs_nonneg _) (by positivity)
      _ = (P.R * (2 * |P.Ω|) / P.g) * Mv * r := by ring
  have hc0_bnd : ∀ j : Fin 6, |c0_hσ j| ≤ M0_hσ := fun j ↦ by
    have hcos := Real.abs_cos_le_one d.φc
    have hsin := Real.abs_sin_le_one d.φc
    have hd2 : d.dφ ^ 2 ≤ 1 := pow_le_one₀ d.hdφ.le hdφ1
    have hM_prod_nn : 0 ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv := by positivity
    have hηd : |ε * η1 (d.θc, d.φc)| ≤ Mη := by
      have h1 : |d.θc - θi| ≤ 3 * (cm ε).dθ := hθd.trans (by linarith [(cm ε).hdθ])
      have h2 : |d.φc - φi| ≤ 3 * (cm ε).dφ := hφd.trans (by linarith [(cm ε).hdφ])
      have hη_b := hbox_η (d.θc, d.φc) h1 h2
      have hη_1 : Mη * r ≤ Mη :=
        (mul_le_mul_of_nonneg_left hε1 hMη).trans_eq (mul_one _)
      rw [abs_mul]
      exact (mul_le_mul hε1 (hη_b.trans hη_1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    fin_cases j
    · change |c0_hσ 0| ≤ M0_hσ; rw [hc0_0]
      have b1 : |hi * (Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12))| ≤ 2 * hi := by
        rw [abs_mul, abs_of_pos hhi]
        have hb : |Real.cos d.φc - (Real.cos d.φc / 2) * (d.dφ ^ 2 / 12)| ≤ 2 := by
          calc _ ≤ |Real.cos d.φc| + |Real.cos d.φc / 2 * (d.dφ ^ 2 / 12)| := abs_sub _ _
            _ ≤ 1 + 1 / 2 * (1 / 12) := by
                rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_nonneg (sq_nonneg d.dφ)]
                gcongr
            _ ≤ 2 := by norm_num
        exact (mul_le_mul_of_nonneg_left hb hhi.le).trans_eq (mul_comm _ _)
      have b2 : |ε * η1 (d.θc, d.φc) * Real.cos d.φc| ≤ Mη := by
        rw [abs_mul]; exact (mul_le_mul hηd hcos (abs_nonneg _) hMη).trans_eq (mul_one _)
      have hM0_eq : M0_hσ = 2 * hi + Mη + (P.R * (2 * |P.Ω|) / P.g) * Mv := rfl
      exact (abs_add_le _ _).trans (by linarith)
    · change |c0_hσ 1| ≤ M0_hσ; rw [hc0_1, abs_mul]
      have b1 : |gθ| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv :=
        hgθ_bnd.trans ((mul_le_mul_of_nonneg_left hε1 hM_prod_nn).trans_eq (mul_one _))
      have b2 : |gθ| * |Real.cos d.φc| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * 1 :=
        mul_le_mul b1 hcos (abs_nonneg _) hM_prod_nn
      have hM0_eq : M0_hσ = 2 * hi + Mη + (P.R * (2 * |P.Ω|) / P.g) * Mv := rfl
      linarith
    · change |c0_hσ 2| ≤ M0_hσ; rw [hc0_2]
      have b1 : |hi * (-Real.sin d.φc)| ≤ 2 * hi := by
        rw [abs_mul, abs_neg, abs_of_pos hhi]
        calc hi * |Real.sin d.φc| ≤ hi * 1 := mul_le_mul_of_nonneg_left hsin hhi.le
          _ ≤ 2 * hi := by linarith
      have b2 : |gφ * Real.cos d.φc| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv := by
        rw [abs_mul]
        have h1 : |gφ| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv :=
          hgφ_bnd.trans ((mul_le_mul_of_nonneg_left hε1 hM_prod_nn).trans_eq (mul_one _))
        exact (mul_le_mul h1 hcos (abs_nonneg _) hM_prod_nn).trans_eq (mul_one _)
      have hM0_eq : M0_hσ = 2 * hi + Mη + (P.R * (2 * |P.Ω|) / P.g) * Mv := rfl
      exact (abs_add_le _ _).trans (by linarith)
    · change |c0_hσ 3| ≤ M0_hσ; rw [hc0_3, abs_zero]; exact hM0_hσ
    · change |c0_hσ 4| ≤ M0_hσ; rw [hc0_4, abs_mul, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hhi]
      have h1 : hi * (|Real.cos d.φc| / 2) ≤ hi * (1 / 2) := by gcongr
      have hM0_eq : M0_hσ = 2 * hi + Mη + (P.R * (2 * |P.Ω|) / P.g) * Mv := rfl
      linarith
    · change |c0_hσ 5| ≤ M0_hσ; rw [hc0_5, abs_zero]; exact hM0_hσ
  have hc0_eval (y : ℝ × ℝ) : evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ y =
      hi * (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
          (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2) +
        (ε * η1 (d.θc, d.φc) + gθ * (y.1 - d.θc) + gφ * (y.2 - d.φc)) * Real.cos d.φc := by
    rw [evalQuadBasis2D_def, hc0_0, hc0_1, hc0_2, hc0_3, hc0_4, hc0_5]; ring
  have hpt_err (y : ℝ × ℝ) (hy1 : |y.1 - d.θc| ≤ 2 * d.dθ) (hy2 : |y.2 - d.φc| ≤ 2 * d.dφ) :
      |w0 y 0 - evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ y| ≤ B_hσ * r ^ 3 := by
    have hy1_c : |y.1 - θi| ≤ 3 * (cm ε).dθ := by
      have ht := abs_add_le (y.1 - d.θc) (d.θc - θi)
      rw [sub_add_sub_cancel] at ht; linarith [hdθ_eq]
    have hy2_c : |y.2 - φi| ≤ 3 * (cm ε).dφ := by
      have ht := abs_add_le (y.2 - d.φc) (d.φc - φi)
      rw [sub_add_sub_cancel] at ht; linarith [hdφ_eq]
    have hdy_b : |y.2 - d.φc| ≤ 2 * C0 * r := hy2.trans (by linarith)
    set L_η : ℝ × ℝ → ℝ := fun z ↦
      ε * η1 (d.θc, d.φc) + gθ * (z.1 - d.θc) + gφ * (z.2 - d.φc)
    have hsplit : w0 y 0 - evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ y =
        hi * (Real.cos y.2 - (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
          (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2)) +
        ε * η1 y * (Real.cos y.2 - Real.cos d.φc) +
        (ε * η1 y - L_η y) * Real.cos d.φc := by
      have hw0_eq : w0 y 0 = (hi + ε * η1 y) * Real.cos y.2 := by
        dsimp only [w0, η1]; rw [awbState3_zero, awbHeight3_eq_add_mul, sigmaCoord_def]
      rw [hw0_eq, hc0_eval y]; dsimp only [L_η]; ring
    have t1 : |hi * (Real.cos y.2 - (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
          (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2))| ≤ hi * (4 / 3) * C0 ^ 3 * r ^ 3 := by
      rw [abs_mul, abs_of_pos hhi]
      calc hi * |_| ≤ hi * ((1 / 6) * |y.2 - d.φc| ^ 3) :=
            mul_le_mul_of_nonneg_left (abs_cos_sub_quad_le d.φc y.2) hhi.le
        _ ≤ hi * ((1 / 6) * (2 * C0 * r) ^ 3) := by gcongr
        _ = hi * (4 / 3) * C0 ^ 3 * r ^ 3 := by ring
    have t2 : |ε * η1 y * (Real.cos y.2 - Real.cos d.φc)| ≤ Mη * (2 * C0) * r ^ 3 := by
      have hεη : |ε * η1 y| ≤ Mη * r ^ 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbox_η y hy1_c hy2_c) hr.le).trans_eq (by ring)
      have hcos : |Real.cos y.2 - Real.cos d.φc| ≤ 2 * C0 * r :=
        (Real.abs_cos_sub_cos_le y.2 d.φc).trans hdy_b
      rw [abs_mul]
      calc |ε * η1 y| * |Real.cos y.2 - Real.cos d.φc|
          ≤ (Mη * r ^ 2) * (2 * C0 * r) := mul_le_mul hεη hcos (abs_nonneg _) (by positivity)
        _ = Mη * (2 * C0) * r ^ 3 := by ring
    have t3 : |(ε * η1 y - L_η y) * Real.cos d.φc| ≤
        (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (36 * C0 ^ 2)) * r ^ 3 := by
      set gη : ℝ × ℝ → ℝ := fun z ↦ ε * η1 z - L_η z
      have hgθ_diff (φ θ : ℝ) : HasDerivAt (fun θ' ↦ gη (θ', φ))
          ((P.R * coriolisParam P.Ω φi / P.g) * (awbSigmaVelPhi3 ε (v 0) (v 1) (u 1)
            (v 3) (u 5) (u 3) θi φi (cm ε).dθ (cm ε).dφ θ φ - v0c)) θ := by
        have hd1 : DifferentiableAt ℝ (fun θ' ↦ ε * η1 (θ', φ)) θ := by
          dsimp only [η1]; simp only [localEta3_def]; fun_prop
        have hd2 : HasDerivAt (fun θ' ↦ L_η (θ', φ)) gθ θ := by
          have hl : (fun θ' ↦ L_η (θ', φ)) =
              fun θ' ↦ (ε * η1 (d.θc, d.φc) + gφ * (φ - d.φc)) + gθ * (θ' - d.θc) := by
            ext θ'; dsimp only [L_η]; ring
          rw [hl]
          exact ((((hasDerivAt_id θ).sub_const d.θc).const_mul gθ).const_add _).congr_deriv
            (by ring)
        have h1 : deriv (fun θ' ↦ ε * η1 (θ', φ)) θ = (P.R * coriolisParam P.Ω φi / P.g) *
            awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
              θi φi (cm ε).dθ (cm ε).dφ θ φ := by
          have hs : (fun θ' ↦ ε * η1 (θ', φ)) =
              fun θ' ↦ awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
                (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ θ' φ - hi := by
            ext θ'; dsimp only [η1]; rw [awbHeight3_eq_add_mul]; ring
          rw [hs, deriv_sub_const]
          have h2 := (awb3_geostrophic_relations P hi 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
            (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ).2.1 θ φ
          field_simp [P.g_ne_zero]; linarith [h2]
        exact (hd1.hasDerivAt.sub hd2).congr_deriv (by rw [h1]; dsimp only [gθ]; ring)
      have hgφ_diff (θ φ : ℝ) : HasDerivAt (fun φ' ↦ gη (θ, φ'))
          (-(P.R * coriolisParam P.Ω φi / P.g) * (awbVelTheta3 ε (u 0) (u 1) (u 2)
            (u 3) (u 4) (u 5) θi φi (cm ε).dθ (cm ε).dφ θ φ - u0c)) φ := by
        have hd1 : DifferentiableAt ℝ (fun φ' ↦ ε * η1 (θ, φ')) φ := by
          dsimp only [η1]; simp only [localEta3_def]; fun_prop
        have hd2 : HasDerivAt (fun φ' ↦ L_η (θ, φ')) gφ φ := by
          have hl : (fun φ' ↦ L_η (θ, φ')) =
              fun φ' ↦ (ε * η1 (d.θc, d.φc) + gθ * (θ - d.θc)) + gφ * (φ' - d.φc) := rfl
          rw [hl]
          exact ((((hasDerivAt_id φ).sub_const d.φc).const_mul gφ).const_add _).congr_deriv
            (by ring)
        have h1 : deriv (fun φ' ↦ ε * η1 (θ, φ')) φ = -(P.R * coriolisParam P.Ω φi / P.g) *
            awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
              θi φi (cm ε).dθ (cm ε).dφ θ φ := by
          have hs : (fun φ' ↦ ε * η1 (θ, φ')) =
              fun φ' ↦ awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
                (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ θ φ' - hi := by
            ext φ'; dsimp only [η1]; rw [awbHeight3_eq_add_mul]; ring
          rw [hs, deriv_sub_const]
          have h2 := (awb3_geostrophic_relations P hi 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
            (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ).2.2.1 θ φ
          field_simp [P.g_ne_zero]; linarith [h2]
        exact (hd1.hasDerivAt.sub hd2).congr_deriv (by rw [h1]; dsimp only [gφ]; ring)
      have hg_grad (z : ℝ × ℝ) (hz1 : |z.1 - θi| ≤ 3 * (cm ε).dθ)
          (hz2 : |z.2 - φi| ≤ 3 * (cm ε).dφ) :
          |(P.R * coriolisParam P.Ω φi / P.g) * (awbSigmaVelPhi3 ε (v 0) (v 1) (u 1)
            (v 3) (u 5) (u 3) θi φi (cm ε).dθ (cm ε).dφ z.1 z.2 - v0c)| ≤
              (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) ∧
          |-(P.R * coriolisParam P.Ω φi / P.g) * (awbVelTheta3 ε (u 0) (u 1) (u 2)
            (u 3) (u 4) (u 5) θi φi (cm ε).dθ (cm ε).dφ z.1 z.2 - u0c)| ≤
              (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) := by
        have hbz := hbox_pt z hz1 hz2
        have hsd : |z.1 - θi| + |z.2 - φi| ≤ 6 * C0 * r := by linarith
        constructor
        · have hv_osc : |awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
              θi φi (cm ε).dθ (cm ε).dφ z.1 z.2 - v0c| ≤ Mdv * (6 * C0) * r ^ 2 := by
            dsimp only [v0c]; rw [awbSigmaVelPhi3_def, awbSigmaVelPhi3_def, ← mul_sub, abs_mul]
            calc r * |_| ≤ r * (Mdv * (|z.1 - θi| + |z.2 - φi|)) :=
                  mul_le_mul_of_nonneg_left hbz.2.2.2 hr.le
              _ ≤ r * (Mdv * (6 * C0 * r)) := by gcongr
              _ = Mdv * (6 * C0) * r ^ 2 := by ring
          rw [abs_mul, abs_div, abs_mul, abs_of_pos P.hR, abs_of_pos P.hg]
          exact mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf_i_bnd P.hR.le) P.hg.le) hv_osc (abs_nonneg _)
            (by positivity)
        · have hu_osc : |awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
              θi φi (cm ε).dθ (cm ε).dφ z.1 z.2 - u0c| ≤ Mdv * (6 * C0) * r ^ 2 := by
            dsimp only [u0c]; rw [awbVelTheta3_def, awbVelTheta3_def, ← mul_sub, abs_mul]
            calc r * |_| ≤ r * (Mdv * (|z.1 - θi| + |z.2 - φi|)) :=
                  mul_le_mul_of_nonneg_left hbz.2.2.1 hr.le
              _ ≤ r * (Mdv * (6 * C0 * r)) := by gcongr
              _ = Mdv * (6 * C0) * r ^ 2 := by ring
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos P.hR, abs_of_pos P.hg]
          exact mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hf_i_bnd P.hR.le) P.hg.le) hu_osc (abs_nonneg _)
            (by positivity)
      have s1 : |gη (y.1, y.2) - gη (d.θc, y.2)| ≤
          ((P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2)) * |y.1 - d.θc| :=
        abs_sub_of_hasDerivAt_bound (f := fun θ' ↦ gη (θ', y.2)) (hgθ_diff y.2) fun t ht ↦ by
          have ht1 : |t - θi| ≤ 3 * (cm ε).dθ := by
            have hy_d1 : |y.1 - d.θc| ≤ 2 * (cm ε).dθ := hdθ_eq ▸ hy1
            rcases abs_le.mp hy_d1 with ⟨h1, h2⟩
            have hlo : d.θc - 2 * (cm ε).dθ ≤ min d.θc y.1 := le_min (by linarith) (by linarith)
            have hhi : max d.θc y.1 ≤ d.θc + 2 * (cm ε).dθ := max_le (by linarith) (by linarith)
            have ht_d1 : |t - d.θc| ≤ 2 * (cm ε).dθ :=
              abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have htr := abs_add_le (t - d.θc) (d.θc - θi)
            rw [sub_add_sub_cancel] at htr; linarith
          exact (hg_grad (t, y.2) ht1 hy2_c).1
      have s2 : |gη (d.θc, y.2) - gη (d.θc, d.φc)| ≤
          ((P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2)) * |y.2 - d.φc| :=
        abs_sub_of_hasDerivAt_bound (f := fun φ' ↦ gη (d.θc, φ')) (hgφ_diff d.θc) fun t ht ↦ by
          have ht2 : |t - φi| ≤ 3 * (cm ε).dφ := by
            have hy_d2 : |y.2 - d.φc| ≤ 2 * (cm ε).dφ := hdφ_eq ▸ hy2
            rcases abs_le.mp hy_d2 with ⟨h1, h2⟩
            have hlo : d.φc - 2 * (cm ε).dφ ≤ min d.φc y.2 := le_min (by linarith) (by linarith)
            have hhi : max d.φc y.2 ≤ d.φc + 2 * (cm ε).dφ := max_le (by linarith) (by linarith)
            have ht_d2 : |t - d.φc| ≤ 2 * (cm ε).dφ :=
              abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have htr := abs_add_le (t - d.φc) (d.φc - φi)
            rw [sub_add_sub_cancel] at htr; linarith
          exact (hg_grad (d.θc, t) (hθd.trans (by linarith [(cm ε).hdθ])) ht2).2
      have hg0 : gη (d.θc, d.φc) = 0 := by dsimp only [gη, L_η]; ring
      have htri : |gη y| ≤
          |gη (y.1, y.2) - gη (d.θc, y.2)| + |gη (d.θc, y.2) - gη (d.θc, d.φc)| := by
        have h0eq : gη y =
            (gη (y.1, y.2) - gη (d.θc, y.2)) + (gη (d.θc, y.2) - gη (d.θc, d.φc)) := by
          rw [hg0]; ring
        calc |gη y|
            = |(gη (y.1, y.2) - gη (d.θc, y.2)) + (gη (d.θc, y.2) - gη (d.θc, d.φc))| :=
              congrArg abs h0eq
          _ ≤ |gη (y.1, y.2) - gη (d.θc, y.2)| + |gη (d.θc, y.2) - gη (d.θc, d.φc)| :=
              abs_add_le _ _
      have hdx_b : |y.1 - d.θc| ≤ 2 * C0 * r := hy1.trans (by linarith)
      have hgη_b : |gη y| ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (36 * C0 ^ 2)) * r ^ 3 := by
        calc |gη y| ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) * |y.1 - d.θc| +
              (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) * |y.2 - d.φc| :=
                htri.trans (add_le_add s1 s2)
          _ ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) * (2 * C0 * r) +
              (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (6 * C0) * r ^ 2) * (2 * C0 * r) := by gcongr
          _ = (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (24 * C0 ^ 2)) * r ^ 3 := by ring
          _ ≤ (P.R * (2 * |P.Ω|) / P.g) * (Mdv * (36 * C0 ^ 2)) * r ^ 3 := by
              have hnn : 0 ≤ (P.R * (2 * |P.Ω|) / P.g) * Mdv * C0 ^ 2 * r ^ 3 := by positivity
              linarith
      rw [abs_mul]
      exact (mul_le_mul hgη_b (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    rw [hsplit]
    have ha := abs_add_le (hi * (Real.cos y.2 - (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
        (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2)) + ε * η1 y * (Real.cos y.2 - Real.cos d.φc))
      ((ε * η1 y - L_η y) * Real.cos d.φc)
    have hb := abs_add_le (hi * (Real.cos y.2 - (Real.cos d.φc - Real.sin d.φc * (y.2 - d.φc) -
        (Real.cos d.φc / 2) * (y.2 - d.φc) ^ 2))) (ε * η1 y * (Real.cos y.2 - Real.cos d.φc))
    dsimp only [B_hσ]; linarith
  let err_hσ : Fin 9 → ℝ := fun k ↦
    hσBar k - gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ)
  have herr_bnd (k : Fin 9) : |err_hσ k| ≤ B_hσ * r ^ 3 := by
    dsimp only [err_hσ, hσBar]; rw [← gauss2x2_applyOn_sub]
    refine abs_gauss2x2_applyOn_le _ _ fun l ↦ ?_
    have hd := gauss2x2_stencil9_point_dist (cm ε) d hdθ_eq hdφ_eq hθd hφd k l
    exact hpt_err _ hd.1 hd.2.1
  have hsplit_u : hσBar = fun k ↦
      gauss2x2CellRule.applyOn (stencil9 d k) (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ) +
        err_hσ k := funext fun k ↦ by dsimp only [err_hσ]; ring
  have hcw := hcw_hσ d r c0_hσ err_hσ hr hε1 hdθ1 hdφ1 hθLo hθHi hφLo hφHi hc0_bnd herr_bnd
  rw [← hsplit_u] at hcw
  have h1 := (hcw.2 x hx1 hx2).1
  rw [show wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ hσBar) = τhσ from rfl] at h1
  have h2 := hpt_err x hx1 hx2
  rw [abs_sub_comm (w0 x 0)] at h2
  exact (abs_sub_le _ (evalQuadBasis2D d.θc d.φc d.dθ d.dφ c0_hσ x) _).trans
    ((add_le_add h1 h2).trans_eq (by ring))

end Papers.arxiv_2510_16002
