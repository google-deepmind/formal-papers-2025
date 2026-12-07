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

public import Papers.arxiv_2510_16002.AsymptoticWellBalanced

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# End-to-End Second-Order MUSCL Asymptotic Well-Balancing

This module wires the second-order 5-cell stencil midpoint averages, velocity recovery
$Q / h_\sigma$, least-squares geostrophic reconstruction (`localCoeffs2`, `localC2`, `localEta2`),
and `wbReconstruct` with `musclRecon2D` into `semidiscreteRHSOrder2` with genuine neighbor-cell
reconstructions on East/West edges (`neighborCell c .west/.east`) and literal Step 5 `.2.2.2.2.1`
under normalized constant atmospheric pressure ($p^a \equiv 0$). It also formalizes the
discrepancy counterexample showing why literal Step 1 (`musclRecon2D` on $h_\sigma$) jumps across
North edges and literal Step 5 with $p_0^a = 101325 \neq 0$ leaves a strictly nonzero residual at
$\epsilon = 0$.

## Main declarations

- `awbOrder2_endToEnd_muscl_isBigO`: End-to-end second-order MUSCL asymptotic well-balancing
  under normalized constant atmospheric pressure ($p^a \equiv 0$).
- `awbOrder2_earth_midlat_witness`: Joint intended-domain Earth mid-latitude witness.
- `awbOrder2_literal_step1_and_step5_p0a_discrepancy`: Counterexample showing literal Step 1
  inter-cell jump and literal Step 5 nonzero $\epsilon = 0$ residual for $p_0^a = 101325$.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1, 4.2.2, and 4.2.4.

## Source notes

See `Papers/arxiv_2510_16002/README.md` (`## Formalization Notes`) for the fixed-mesh
`p0a ≠ 0` and literal Step 1 remarks.
-/

public section

namespace Papers.arxiv_2510_16002

open NumericalAnalysis.FiniteVolume
open scoped Matrix

private lemma fin3_ext {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem cellSet_stencil5_eq (c : CartesianCell2D) (k : Fin 5) :
    cellSet (stencil5 c k) = stencil5Cell c.θc c.φc c.dθ c.dφ k := by
  fin_cases k
  · simp [cellSet_def, rectCellSet_def, θLeft_def, θRight_def, φBottom_def, φTop_def]
  · simp [cellSet_def, rectCellSet_def, θLeft_def, θRight_def, φBottom_def, φTop_def,
      add_sub_assoc]
  · simp [cellSet_def, rectCellSet_def, θLeft_def, θRight_def, φBottom_def, φTop_def,
      sub_add_eq_add_sub, sub_sub]
  · simp [cellSet_def, rectCellSet_def, θLeft_def, θRight_def, φBottom_def, φTop_def,
      add_sub_assoc]
  · simp [cellSet_def, rectCellSet_def, θLeft_def, θRight_def, φBottom_def, φTop_def,
      sub_add_eq_add_sub, sub_sub]

private theorem midpointCellRule_applyOn_eq (d : CartesianCell2D) (f : ℝ × ℝ → ℝ) :
    midpointCellRule.applyOn d f = f (d.θc, d.φc) := by
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_one, midpointCellRule_weights,
    cellQuadPoint_midpoint, one_smul]

private theorem awbOrder2_cell_shift_exact (P : SphericalParams) (c d : CartesianCell2D)
    (hφ : d.φc = c.φc) (hdφ : d.dφ = c.dφ)
    (hσStencil : ∀ φ ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ), sigmaCoord φ ≠ 0)
    (hi : ℝ) (hhi : 0 < hi) (H0 u0 u1 u2 v0 v1 : ℝ) :
    let avg5 : Fin 5 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ midpointCellRule.applyOn (stencil5 d k) f
    let w0 := fun ε ↦ awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
    let hσBar := fun ε k ↦ avg5 k (fun x ↦ w0 ε x 0)
    let ησBar := fun ε k ↦ hσBar ε k - avg5 k (fun x ↦ H0 * sigmaCoord x.2)
    let QθBar := fun ε k ↦ avg5 k (fun x ↦ w0 ε x 1)
    let QφBar := fun ε k ↦ avg5 k (fun x ↦ w0 ε x 2)
    let uθBar := fun ε k ↦ QθBar ε k / hσBar ε k
    let σuφBar := fun ε k ↦ avg5 k (fun x ↦ sigmaCoord x.2) * (QφBar ε k / hσBar ε k)
    let coeffs := fun ε ↦ localCoeffs2 d.dθ d.dφ (uθBar ε) (σuφBar ε)
    let CStar := fun ε ↦ localC2 (ησBar ε 0) d.φc
    let ηRecStar := fun ε (x : ℝ × ℝ) ↦
      localEta2 P (CStar ε) (coeffs ε).1 (coeffs ε).2.1 (coeffs ε).2.2.1
        (coeffs ε).2.2.2.1 (coeffs ε).2.2.2.2 d.θc d.φc x.1 x.2
    let ησRecStar := fun ε (x : ℝ × ℝ) ↦ ηRecStar ε x * sigmaCoord x.2
    let QθRecStar := fun ε (x : ℝ × ℝ) ↦ ((ηRecStar ε x + H0) * sigmaCoord x.2) *
      localVelTheta2 (coeffs ε).1 (coeffs ε).2.1 (coeffs ε).2.2.1 d.θc d.φc x.1 x.2
    let QφRecStar := fun ε (x : ℝ × ℝ) ↦ (ηRecStar ε x + H0) *
      localSigmaVelPhi2 (coeffs ε).2.2.2.1 (coeffs ε).2.2.2.2 (coeffs ε).2.1 d.θc d.φc x.1 x.2
    let ησStarBar := fun ε k ↦ avg5 k (ησRecStar ε)
    let QθStarBar := fun ε k ↦ avg5 k (QθRecStar ε)
    let QφStarBar := fun ε k ↦ avg5 k (QφRecStar ε)
    let wbRec := fun ε ↦ wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
      (ησRecStar ε) (QθRecStar ε) (QφRecStar ε) (hσBar ε) (ησBar ε) (QθBar ε) (QφBar ε) 0
      (ησStarBar ε) (QθStarBar ε) (QφStarBar ε)
    ∀ᶠ ε : ℝ in nhds 0,
      (∀ k : Fin 5,
        uθBar ε k = exactCellAvg (stencil5Cell d.θc d.φc d.dθ d.dφ) k
          (fun x ↦ awbVelTheta2 ε u0 u1 u2 c.θc c.φc x.1 x.2) ∧
        σuφBar ε k = exactCellAvg (stencil5Cell d.θc d.φc d.dθ d.dφ) k
          (fun x ↦ awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc x.1 x.2)) ∧
      coeffs ε = (ε * (u0 + u1 * (d.θc - c.θc)), ε * u1, ε * u2,
        ε * (v0 + v1 * (d.θc - c.θc)), ε * v1) ∧
      CStar ε = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc d.θc d.φc - H0 ∧
      (∀ x : ℝ × ℝ, ηRecStar ε x = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 - H0) ∧
      wbFluctuations (ησBar ε) (QθBar ε) (QφBar ε)
        (ησStarBar ε) (QθStarBar ε) (QφStarBar ε) = (0, 0, 0) ∧
      (∀ x : ℝ × ℝ,
        (wbRec ε).2.1 x = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 c.θc c.φc x ∧
        (wbRec ε).2.2.1 x = w0 ε x 1 ∧ (wbRec ε).2.2.2.1 x = w0 ε x 2 ∧
        (wbRec ε).2.2.2.2.1 x = awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 c.θc c.φc x) := by
  intro avg5 w0 hσBar ησBar QθBar QφBar uθBar σuφBar coeffs CStar ηRecStar ησRecStar
    QθRecStar QφRecStar ησStarBar QθStarBar QφStarBar wbRec
  have hσ5 : ∀ k : Fin 5, sigmaCoord (stencil5 d k).φc ≠ 0 := fun k ↦ by
    have hmem : (stencil5 d k).φc ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ) := by
      rcases k with ⟨_ | _ | _ | _ | _ | n, hk⟩
      · rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl, stencil5_zero, hφ, Set.mem_Icc]
        exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
      · rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl, stencil5_one, neighborCell_north]
        dsimp only; rw [hφ, hdφ, Set.mem_Icc]
        exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
      · rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl, stencil5_two, neighborCell_west]
        dsimp only; rw [hφ, Set.mem_Icc]
        exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
      · rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl, stencil5_three, neighborCell_east]
        dsimp only; rw [hφ, Set.mem_Icc]
        exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
      · rw [show (⟨4, hk⟩ : Fin 5) = 4 from rfl, stencil5_four, neighborCell_south]
        dsimp only; rw [hφ, hdφ, Set.mem_Icc]
        exact ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
      · omega
    exact hσStencil _ hmem
  have hev_h : ∀ k : Fin 5, ∀ᶠ ε : ℝ in nhds 0,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc ≠ 0 :=
    fun k ↦ by
      have heq : (fun ε : ℝ ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
          (stencil5 d k).θc (stencil5 d k).φc) = fun ε ↦ hi + ε * localEta2 P 0 u0 u1 u2 v0 v1
            c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc :=
        funext fun ε ↦ awbHeight2_eq_add_eps P hi ε u0 u1 u2 v0 v1 c.θc c.φc _ _
      have hcont : ContinuousAt (fun ε : ℝ ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
          (stencil5 d k).θc (stencil5 d k).φc) 0 := by rw [heq]; fun_prop
      exact hcont.eventually_ne (by rw [awbHeight2_eq_add_eps, zero_mul, add_zero]; exact hhi.ne')
  filter_upwards [hev_h 0, hev_h 1, hev_h 2, hev_h 3, hev_h 4] with ε h0 h1 h2 h3 h4
  have hε : ∀ k : Fin 5,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc ≠ 0 :=
    fun k ↦ by
      rcases k with ⟨_ | _ | _ | _ | _ | n, hk⟩
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · omega
  have hu_pt (k : Fin 5) :
      uθBar ε k = awbVelTheta2 ε u0 u1 u2 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc := by
    have hh := hε k; have hσ := hσ5 k; dsimp only [uθBar, QθBar, hσBar, avg5, w0]
    rw [midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, awbState2_one, awbState2_zero]
    field_simp
  have hv_pt (k : Fin 5) :
      σuφBar ε k = awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc := by
    have hh := hε k; have hσ := hσ5 k; dsimp only [σuφBar, QφBar, hσBar, avg5, w0]
    rw [midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq,
      awbState2_two, awbState2_zero]; field_simp
  set u0' := u0 + u1 * (d.θc - c.θc); set v0' := v0 + v1 * (d.θc - c.θc)
  have hu_sh : ∀ θ φ, awbVelTheta2 ε u0 u1 u2 c.θc c.φc θ φ =
      awbVelTheta2 ε u0' u1 u2 d.θc d.φc θ φ := fun θ φ ↦ by
    dsimp only [u0']
    rw [awbVelTheta2_def, awbVelTheta2_def, localVelTheta2_def, localVelTheta2_def, hφ]
    ring
  have hv_sh : ∀ θ φ, awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc θ φ =
      awbSigmaVelPhi2 ε v0' v1 u1 d.θc d.φc θ φ := fun θ φ ↦ by
    dsimp only [v0']
    rw [awbSigmaVelPhi2_def, awbSigmaVelPhi2_def, localSigmaVelPhi2_def, localSigmaVelPhi2_def, hφ]
    ring
  have havg_st := localGeostrophic2_cellAvg_stencil5 (ε * u0') (ε * u1) (ε * u2) (ε * v0')
    (ε * v1) d.θc d.φc d.dθ d.dφ d.hdθ d.hdφ
  simp_rw [← awbVelTheta2_eq_localVelTheta2, ← awbSigmaVelPhi2_eq_localSigmaVelPhi2] at havg_st
  have hvel_avg (k : Fin 5) :
      uθBar ε k = exactCellAvg (stencil5Cell d.θc d.φc d.dθ d.dφ) k
        (fun x ↦ awbVelTheta2 ε u0 u1 u2 c.θc c.φc x.1 x.2) ∧
      σuφBar ε k = exactCellAvg (stencil5Cell d.θc d.φc d.dθ d.dφ) k
        (fun x ↦ awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc x.1 x.2) := by
    have hEqU : (fun x : ℝ × ℝ ↦ awbVelTheta2 ε u0 u1 u2 c.θc c.φc x.1 x.2) =
        fun x ↦ awbVelTheta2 ε u0' u1 u2 d.θc d.φc x.1 x.2 := funext fun x ↦ hu_sh x.1 x.2
    have hEqV : (fun x : ℝ × ℝ ↦ awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc x.1 x.2) =
        fun x ↦ awbSigmaVelPhi2 ε v0' v1 u1 d.θc d.φc x.1 x.2 := funext fun x ↦ hv_sh x.1 x.2
    rw [hu_pt k, hv_pt k, hu_sh, hv_sh, hEqU, hEqV]
    rcases k with ⟨_ | _ | _ | _ | _ | n, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl]
      exact ⟨by rw [havg_st.1.1, stencil5_zero, awbVelTheta2_def, localVelTheta2_def]; ring,
        by rw [havg_st.2.1, stencil5_zero, awbSigmaVelPhi2_def, localSigmaVelPhi2_def]; ring⟩
    · rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl]
      exact ⟨by rw [havg_st.1.2.1, stencil5_one, neighborCell_north, awbVelTheta2_def,
          localVelTheta2_def]; ring,
        by rw [havg_st.2.2.1, stencil5_one, neighborCell_north, awbSigmaVelPhi2_def,
          localSigmaVelPhi2_def]; ring⟩
    · rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl]
      exact ⟨by rw [havg_st.1.2.2.1, stencil5_two, neighborCell_west, awbVelTheta2_def,
          localVelTheta2_def]; ring,
        by rw [havg_st.2.2.2.1, stencil5_two, neighborCell_west, awbSigmaVelPhi2_def,
          localSigmaVelPhi2_def]; ring⟩
    · rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl]
      exact ⟨by rw [havg_st.1.2.2.2.1, stencil5_three, neighborCell_east, awbVelTheta2_def,
          localVelTheta2_def]; ring,
        by rw [havg_st.2.2.2.2.1, stencil5_three, neighborCell_east, awbSigmaVelPhi2_def,
          localSigmaVelPhi2_def]; ring⟩
    · rw [show (⟨4, hk⟩ : Fin 5) = 4 from rfl]
      exact ⟨by rw [havg_st.1.2.2.2.2, stencil5_four, neighborCell_south, awbVelTheta2_def,
          localVelTheta2_def]; ring,
        by rw [havg_st.2.2.2.2.2, stencil5_four, neighborCell_south, awbSigmaVelPhi2_def,
          localSigmaVelPhi2_def]; ring⟩
    · omega
  have hcoeffs : coeffs ε = (ε * u0', ε * u1, ε * u2, ε * v0', ε * v1) := by
    have hdθ0 : d.dθ ≠ 0 := d.hdθ.ne'; have hdφ0 : d.dφ ≠ 0 := d.hdφ.ne'
    have hden : 2 * (d.dθ ^ 2 + d.dφ ^ 2) ≠ 0 := by positivity
    dsimp only [coeffs]
    rw [localCoeffs2_def, hu_pt 0, hu_pt 1, hu_pt 2, hu_pt 3, hu_pt 4,
      hv_pt 0, hv_pt 1, hv_pt 2, hv_pt 3, hv_pt 4]
    simp only [hu_sh, hv_sh, stencil5_zero, stencil5_one, stencil5_two, stencil5_three,
      stencil5_four, neighborCell_north, neighborCell_west, neighborCell_east, neighborCell_south,
      awbVelTheta2_def, localVelTheta2_def, awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
    refine Prod.ext (by ring) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by ring) ?_))) <;>
      (field_simp; ring)
  have hC : CStar ε = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc d.θc d.φc - H0 := by
    have hσ0 := hσ5 0; rw [stencil5_zero] at hσ0
    dsimp only [CStar, ησBar, hσBar, avg5, w0]
    rw [localC2_def, midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, stencil5_zero,
      awbState2_zero]; field_simp
  have hη : ∀ x : ℝ × ℝ,
      ηRecStar ε x = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 - H0 := fun x ↦ by
    dsimp only [ηRecStar]; rw [hC, hcoeffs]
    simp only [awbHeight2_def, localEta2_def, hφ]; dsimp only [u0', v0']; ring
  have hησ_eq : ησRecStar ε = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 c.θc c.φc := by
    ext x; dsimp only [ησRecStar]; rw [hη x, awbEtaSigma2_def]
  have hQθ_eq : QθRecStar ε = fun x ↦ w0 ε x 1 := by
    ext x; dsimp only [QθRecStar, w0]
    rw [hη x, hcoeffs, awbState2_one, hu_sh, awbVelTheta2_eq_localVelTheta2]; ring
  have hQφ_eq : QφRecStar ε = fun x ↦ w0 ε x 2 := by
    ext x; dsimp only [QφRecStar, w0]
    rw [hη x, hcoeffs, awbState2_two, hv_sh, awbSigmaVelPhi2_eq_localSigmaVelPhi2]; ring
  have hησBar_eq : ησBar ε = ησStarBar ε := by
    ext k; dsimp only [ησBar, hσBar, ησStarBar, avg5, w0]
    rw [hησ_eq, midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq,
      midpointCellRule_applyOn_eq, awbState2_zero, awbEtaSigma2_def]; ring
  have hQθBar_eq : QθBar ε = QθStarBar ε := by ext k; dsimp only [QθBar, QθStarBar]; rw [hQθ_eq]
  have hQφBar_eq : QφBar ε = QφStarBar ε := by ext k; dsimp only [QφBar, QφStarBar]; rw [hQφ_eq]
  have hfl : wbFluctuations (ησBar ε) (QθBar ε) (QφBar ε)
      (ησStarBar ε) (QθStarBar ε) (QφStarBar ε) = (0, 0, 0) := by
    rw [hησBar_eq, hQθBar_eq, hQφBar_eq, wbFluctuations_self]
  refine ⟨hvel_avg, hcoeffs, hC, hη, hfl, fun x ↦ ?_⟩
  dsimp only [wbRec]; rw [hησBar_eq, hQθBar_eq, hQφBar_eq]
  have hstar := wbReconstruct_eq_star_of_zero_fluct (musclRecon2D d.θc d.φc d.dθ d.dφ)
    (musclRecon2D_zero d.θc d.φc d.dθ d.dφ) (ησRecStar ε) (QθRecStar ε) (QφRecStar ε)
    (hσBar ε) 0 (ησStarBar ε) (QθStarBar ε) (QφStarBar ε) x
  have hp5 : (wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) (ησRecStar ε) (QθRecStar ε)
      (QφRecStar ε) (hσBar ε) (ησStarBar ε) (QθStarBar ε) (QφStarBar ε) 0
      (ησStarBar ε) (QθStarBar ε) (QφStarBar ε)).2.2.2.2.1 x =
      (wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) (ησRecStar ε) (QθRecStar ε)
      (QφRecStar ε) (hσBar ε) (ησStarBar ε) (QθStarBar ε) (QφStarBar ε) 0
      (ησStarBar ε) (QθStarBar ε) (QφStarBar ε)).2.1 x +
        musclRecon2D d.θc d.φc d.dθ d.dφ x 0 := rfl
  rw [hp5, musclRecon2D_zero, add_zero]
  have hη_match := (hstar.1).trans (congrFun hησ_eq x)
  refine ⟨hη_match, (hstar.2.1).trans (congrFun hQθ_eq x), (hstar.2.2).trans (congrFun hQφ_eq x),
    hη_match.trans ?_⟩
  rw [awbEtaSigma2_def, awbTildeEtaSigma2_def]; ring

/-- End-to-end second-order MUSCL asymptotic well-balancing under normalized constant atmospheric
pressure ($\nabla p^a = 0$, $p^a \equiv 0$, so `wbReconstruct` Step 5 `.2.2.2.2.1` equals
`p_{η_σ, i}` literally): starting from midpoint stencil averages, recovering $Q/h_\sigma$,
solving `localCoeffs2` and `localC2`, and applying `wbReconstruct` with `musclRecon2D` yields zero
fluctuations, genuine neighbor-cell agreement on East/West edges (`neighborCell c .west/.east`),
and `semidiscreteRHSOrder2 =O[nhds 0] (ε ^ 2)`. -/
theorem awbOrder2_endToEnd_muscl_isBigO (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D)
    (hσStencil : ∀ φ ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ), sigmaCoord φ ≠ 0)
    (hi : ℝ) (hhi : 0 < hi) (H0 u0 u1 u2 v0 v1 : ℝ) :
    let avg5 : CartesianCell2D → Fin 5 → (ℝ × ℝ → ℝ) → ℝ :=
      fun d k f ↦ midpointCellRule.applyOn (stencil5 d k) f
    let w0 := fun ε ↦ awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
    let hσBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 0)
    let ησBar := fun d ε k ↦ hσBar d ε k - avg5 d k (fun x ↦ H0 * sigmaCoord x.2)
    let QθBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 1)
    let QφBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 2)
    let uθBar := fun d ε k ↦ QθBar d ε k / hσBar d ε k
    let σuφBar := fun d ε k ↦ avg5 d k (fun x ↦ sigmaCoord x.2) * (QφBar d ε k / hσBar d ε k)
    let coeffs := fun d ε ↦ localCoeffs2 d.dθ d.dφ (uθBar d ε) (σuφBar d ε)
    let CStar := fun d ε ↦ localC2 (ησBar d ε 0) d.φc
    let ηRecStar := fun d ε (x : ℝ × ℝ) ↦
      localEta2 P (CStar d ε) (coeffs d ε).1 (coeffs d ε).2.1 (coeffs d ε).2.2.1
        (coeffs d ε).2.2.2.1 (coeffs d ε).2.2.2.2 d.θc d.φc x.1 x.2
    let ησRecStar := fun d ε (x : ℝ × ℝ) ↦ ηRecStar d ε x * sigmaCoord x.2
    let QθRecStar := fun d ε (x : ℝ × ℝ) ↦ ((ηRecStar d ε x + H0) * sigmaCoord x.2) *
      localVelTheta2 (coeffs d ε).1 (coeffs d ε).2.1 (coeffs d ε).2.2.1 d.θc d.φc x.1 x.2
    let QφRecStar := fun d ε (x : ℝ × ℝ) ↦ (ηRecStar d ε x + H0) *
      localSigmaVelPhi2 (coeffs d ε).2.2.2.1 (coeffs d ε).2.2.2.2 (coeffs d ε).2.1 d.θc d.φc
        x.1 x.2
    let ησStarBar := fun d ε k ↦ avg5 d k (ησRecStar d ε)
    let QθStarBar := fun d ε k ↦ avg5 d k (QθRecStar d ε)
    let QφStarBar := fun d ε k ↦ avg5 d k (QφRecStar d ε)
    let wbRec := fun d ε ↦ wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
      (ησRecStar d ε) (QθRecStar d ε) (QφRecStar d ε) (hσBar d ε) (ησBar d ε)
      (QθBar d ε) (QφBar d ε) 0 (ησStarBar d ε) (QθStarBar d ε) (QφStarBar d ε)
    let pCell : ℝ → ℝ × ℝ → Fin 3 → ℝ := fun ε x ↦
      ![(wbRec c ε).1 x, (wbRec c ε).2.2.1 x, (wbRec c ε).2.2.2.1 x]
    let wRec : CartesianCell2D → ℝ → ℝ × ℝ → Fin 3 → ℝ := fun d ε x ↦
      ![(wbRec d ε).2.1 x + H0 * sigmaCoord x.2, (wbRec d ε).2.2.1 x, (wbRec d ε).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ → ℝ × ℝ → ℝ := fun d ε ↦ (wbRec d ε).2.2.2.2.1
    let wPlus : ℝ → NeighborDir → ℝ × ℝ → Fin 3 → ℝ := fun ε dir ↦ match dir with
      | .west => wRec (neighborCell c .west) ε
      | .east => wRec (neighborCell c .east) ε
      | .north | .south => wRec c ε
    let ησPlus : ℝ → NeighborDir → ℝ × ℝ → ℝ := fun ε dir ↦ match dir with
      | .west => pTilde (neighborCell c .west) ε
      | .east => pTilde (neighborCell c .east) ε
      | .north | .south => pTilde c ε
    (∀ k : Fin 5, cellSet (stencil5 c k) = stencil5Cell c.θc c.φc c.dθ c.dφ k) ∧
    (∀ᶠ ε : ℝ in nhds 0,
      (∀ k : Fin 5,
        uθBar c ε k = exactCellAvg (stencil5Cell c.θc c.φc c.dθ c.dφ) k
          (fun x ↦ awbVelTheta2 ε u0 u1 u2 c.θc c.φc x.1 x.2) ∧
        σuφBar c ε k = exactCellAvg (stencil5Cell c.θc c.φc c.dθ c.dφ) k
          (fun x ↦ awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc x.1 x.2)) ∧
      coeffs c ε = (ε * u0, ε * u1, ε * u2, ε * v0, ε * v1) ∧ CStar c ε = hi - H0 ∧
      (∀ x : ℝ × ℝ, ηRecStar c ε x = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 - H0) ∧
      wbFluctuations (ησBar c ε) (QθBar c ε) (QφBar c ε)
        (ησStarBar c ε) (QθStarBar c ε) (QφStarBar c ε) = (0, 0, 0) ∧
      (∀ x : ℝ × ℝ,
        (wbRec c ε).2.1 x = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 c.θc c.φc x ∧
        (wbRec c ε).2.2.1 x = w0 ε x 1 ∧ (wbRec c ε).2.2.2.1 x = w0 ε x 2 ∧
        pTilde c ε x = awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 c.θc c.φc x) ∧
      (∀ dir : NeighborDir, ∀ x : ℝ × ℝ,
        wPlus ε dir x = w0 ε x ∧ ησPlus ε dir x = pTilde c ε x)) ∧
    ((fun ε : ℝ ↦
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec c ε) (wPlus ε) (fun _ ↦ pTilde c ε) (ησPlus ε)
        (pCell ε) (pTilde c ε) (fun x ↦ deriv (fun θ' ↦ pTilde c ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c ε (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro avg5 w0 hσBar ησBar QθBar QφBar uθBar σuφBar coeffs CStar ηRecStar ησRecStar
    QθRecStar QφRecStar ησStarBar QθStarBar QφStarBar wbRec pCell wRec pTilde wPlus ησPlus
  have hc := awbOrder2_cell_shift_exact P c c rfl rfl hσStencil hi hhi H0 u0 u1 u2 v0 v1
  have hw := awbOrder2_cell_shift_exact P c (neighborCell c .west) rfl rfl
    hσStencil hi hhi H0 u0 u1 u2 v0 v1
  have he := awbOrder2_cell_shift_exact P c (neighborCell c .east) rfl rfl
    hσStencil hi hhi H0 u0 u1 u2 v0 v1
  have hσc : sigmaCoord c.φc ≠ 0 := hσStencil c.φc ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
  have hσB : sigmaCoord (φBottom c) ≠ 0 := by
    rw [φBottom_def]; exact hσStencil _ ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
  have hσT : sigmaCoord (φTop c) ≠ 0 := by
    rw [φTop_def]; exact hσStencil _ ⟨by linarith [c.hdφ], by linarith [c.hdφ]⟩
  have hev_main : ∀ᶠ ε : ℝ in nhds 0,
      (∀ k : Fin 5,
        uθBar c ε k = exactCellAvg (stencil5Cell c.θc c.φc c.dθ c.dφ) k
          (fun x ↦ awbVelTheta2 ε u0 u1 u2 c.θc c.φc x.1 x.2) ∧
        σuφBar c ε k = exactCellAvg (stencil5Cell c.θc c.φc c.dθ c.dφ) k
          (fun x ↦ awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc x.1 x.2)) ∧
      coeffs c ε = (ε * u0, ε * u1, ε * u2, ε * v0, ε * v1) ∧ CStar c ε = hi - H0 ∧
      (∀ x : ℝ × ℝ, ηRecStar c ε x = awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 - H0) ∧
      wbFluctuations (ησBar c ε) (QθBar c ε) (QφBar c ε)
        (ησStarBar c ε) (QθStarBar c ε) (QφStarBar c ε) = (0, 0, 0) ∧
      (∀ x : ℝ × ℝ,
        (wbRec c ε).2.1 x = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 c.θc c.φc x ∧
        (wbRec c ε).2.2.1 x = w0 ε x 1 ∧ (wbRec c ε).2.2.2.1 x = w0 ε x 2 ∧
        pTilde c ε x = awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 c.θc c.φc x) ∧
      (∀ dir : NeighborDir, ∀ x : ℝ × ℝ,
        wPlus ε dir x = w0 ε x ∧ ησPlus ε dir x = pTilde c ε x) := by
    filter_upwards [hc, hw, he] with ε hcc hww hee
    obtain ⟨hc_avg, hc_cf, hc_C, hc_η, hc_fl, hc_rec⟩ := hcc
    have hw_eq (d : CartesianCell2D)
        (hd : ∀ x : ℝ × ℝ,
          (wbRec d ε).2.1 x = awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 c.θc c.φc x ∧
          (wbRec d ε).2.2.1 x = w0 ε x 1 ∧ (wbRec d ε).2.2.2.1 x = w0 ε x 2 ∧
          pTilde d ε x = awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 c.θc c.φc x) :
        wRec d ε = w0 ε ∧ pTilde d ε = pTilde c ε := by
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
      · dsimp only [wRec, w0]
        rw [(hd x).1, (hd x).2.1, (hd x).2.2.1, awbEtaSigma2_def]
        refine fin3_ext ?_ (awbState2_one P hi ε u0 u1 u2 v0 v1 c.θc c.φc x).symm
          (awbState2_two P hi ε u0 u1 u2 v0 v1 c.θc c.φc x).symm
        rw [awbState2_zero]; simp only [Matrix.cons_val_zero]; ring
      · dsimp only [pTilde]; exact (hd x).2.2.2.trans (hc_rec x).2.2.2.symm
    have hwc := hw_eq c hc_rec; have hww' := hw_eq (neighborCell c .west) hww.2.2.2.2.2
    have hee' := hw_eq (neighborCell c .east) hee.2.2.2.2.2
    refine ⟨hc_avg, ?_, ?_, hc_η, hc_fl, hc_rec, fun dir x ↦ ?_⟩
    · exact hc_cf.trans (by simp only [sub_self, mul_zero, add_zero])
    · exact hc_C.trans (by rw [awbHeight2_center])
    · cases dir
      · exact ⟨congrFun hwc.1 x, congrFun hwc.2 x⟩
      · exact ⟨congrFun hww'.1 x, congrFun hww'.2 x⟩
      · exact ⟨congrFun hee'.1 x, congrFun hee'.2 x⟩
      · exact ⟨congrFun hwc.1 x, congrFun hwc.2 x⟩
  refine ⟨cellSet_stencil5_eq c, hev_main, ?_⟩
  refine (awbOrder2_semidiscreteRHS_isBigO P Pvisc c hσc hσB hσT hi hhi
    H0 0 u0 u1 u2 v0 v1).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hev_main] with ε ⟨_, _, _, _, _, hrec, hnb⟩
  have hw0 : wRec c ε = w0 ε := funext fun x ↦ by
    dsimp only [wRec, w0]; rw [(hrec x).1, (hrec x).2.1, (hrec x).2.2.1, awbEtaSigma2_def]
    refine fin3_ext ?_ (awbState2_one P hi ε u0 u1 u2 v0 v1 c.θc c.φc x).symm
      (awbState2_two P hi ε u0 u1 u2 v0 v1 c.θc c.φc x).symm
    rw [awbState2_zero]; simp only [Matrix.cons_val_zero]; ring
  have hpc : pCell ε (c.θc, c.φc) = awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (c.θc, c.φc) := by
    have h1 : (wbRec c ε).1 (c.θc, c.φc) = w0 ε (c.θc, c.φc) 0 := by
      have hwb : (wbRec c ε).1 (c.θc, c.φc) =
          musclRecon2D c.θc c.φc c.dθ c.dφ (c.θc, c.φc) (hσBar c ε) := rfl
      rw [hwb, musclRecon2D_def]
      simp only [sub_self, mul_zero, add_zero, hσBar, avg5, stencil5_zero,
        midpointCellRule_applyOn_eq]
    dsimp only [pCell]
    rw [h1, (hrec (c.θc, c.φc)).2.1, (hrec (c.θc, c.φc)).2.2.1]
    exact fin3_ext rfl rfl rfl
  have hp0 : pTilde c ε = awbTildeEtaSigma2 P hi H0 0 ε u0 u1 u2 v0 v1 c.θc c.φc :=
    funext fun x ↦ (hrec x).2.2.2
  have hwp : wPlus ε = fun _ ↦ w0 ε := funext fun dir ↦ funext fun x ↦ (hnb dir x).1
  have hηp : ησPlus ε = fun _ ↦ pTilde c ε := funext fun dir ↦ funext fun x ↦ (hnb dir x).2
  dsimp only
  rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def, semidiscreteRHSOrder2_def,
    semidiscreteRHS_def, hwp, hηp, hw0, hp0]
  dsimp only [w0]
  simp only [CellQuadRule.applyOn_def, Fin.sum_univ_one, midpointCellRule_weights,
    cellQuadPoint_midpoint, one_smul, semidiscreteVolumeIntegrand_def, hpc]

/-- End-to-end 2nd-order MUSCL well-balanced reconstruction tuple on cell `d` starting from
midpoint 5-cell stencil averages of `awbState2 P hi ε u0 u1 u2 v0 v1 θ0 φ0`. -/
@[expose] noncomputable def musclAwb2WbRec (P : SphericalParams) (θ0 φ0 hi H0 u0 u1 u2 v0 v1 : ℝ)
    (d : CartesianCell2D) (ε : ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  let avg5 : Fin 5 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ midpointCellRule.applyOn (stencil5 d k) f
  let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θ0 φ0
  let hσBar := fun k ↦ avg5 k (fun x ↦ w0 x 0)
  let ησBar := fun k ↦ hσBar k - avg5 k (fun x ↦ H0 * sigmaCoord x.2)
  let QθBar := fun k ↦ avg5 k (fun x ↦ w0 x 1)
  let QφBar := fun k ↦ avg5 k (fun x ↦ w0 x 2)
  let uθBar := fun k ↦ QθBar k / hσBar k
  let σuφBar := fun k ↦ avg5 k (fun x ↦ sigmaCoord x.2) * (QφBar k / hσBar k)
  let coeffs := localCoeffs2 d.dθ d.dφ uθBar σuφBar
  let CStar := localC2 (ησBar 0) d.φc
  let ηRecStar := fun (x : ℝ × ℝ) ↦
    localEta2 P CStar coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2.1 coeffs.2.2.2.2
      d.θc d.φc x.1 x.2
  let ησRecStar := fun (x : ℝ × ℝ) ↦ ηRecStar x * sigmaCoord x.2
  let QθRecStar := fun (x : ℝ × ℝ) ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
    localVelTheta2 coeffs.1 coeffs.2.1 coeffs.2.2.1 d.θc d.φc x.1 x.2
  let QφRecStar := fun (x : ℝ × ℝ) ↦ (ηRecStar x + H0) *
    localSigmaVelPhi2 coeffs.2.2.2.1 coeffs.2.2.2.2 coeffs.2.1 d.θc d.φc x.1 x.2
  wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) ησRecStar QθRecStar QφRecStar hσBar ησBar
    QθBar QφBar 0 (fun k ↦ avg5 k ησRecStar) (fun k ↦ avg5 k QθRecStar) (fun k ↦ avg5 k QφRecStar)

/-- Defining equation for `musclAwb2WbRec`. -/
theorem musclAwb2WbRec_def (P : SphericalParams) (θ0 φ0 hi H0 u0 u1 u2 v0 v1 : ℝ)
    (d : CartesianCell2D) (ε : ℝ) :
    musclAwb2WbRec P θ0 φ0 hi H0 u0 u1 u2 v0 v1 d ε =
      let avg5 : Fin 5 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ midpointCellRule.applyOn (stencil5 d k) f
      let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 θ0 φ0
      let hσBar := fun k ↦ avg5 k (fun x ↦ w0 x 0)
      let ησBar := fun k ↦ hσBar k - avg5 k (fun x ↦ H0 * sigmaCoord x.2)
      let QθBar := fun k ↦ avg5 k (fun x ↦ w0 x 1)
      let QφBar := fun k ↦ avg5 k (fun x ↦ w0 x 2)
      let uθBar := fun k ↦ QθBar k / hσBar k
      let σuφBar := fun k ↦ avg5 k (fun x ↦ sigmaCoord x.2) * (QφBar k / hσBar k)
      let coeffs := localCoeffs2 d.dθ d.dφ uθBar σuφBar
      let CStar := localC2 (ησBar 0) d.φc
      let ηRecStar := fun (x : ℝ × ℝ) ↦
        localEta2 P CStar coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2.1 coeffs.2.2.2.2
          d.θc d.φc x.1 x.2
      let ησRecStar := fun (x : ℝ × ℝ) ↦ ηRecStar x * sigmaCoord x.2
      let QθRecStar := fun (x : ℝ × ℝ) ↦ ((ηRecStar x + H0) * sigmaCoord x.2) *
        localVelTheta2 coeffs.1 coeffs.2.1 coeffs.2.2.1 d.θc d.φc x.1 x.2
      let QφRecStar := fun (x : ℝ × ℝ) ↦ (ηRecStar x + H0) *
        localSigmaVelPhi2 coeffs.2.2.2.1 coeffs.2.2.2.2 coeffs.2.1 d.θc d.φc x.1 x.2
      wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) ησRecStar QθRecStar QφRecStar hσBar ησBar
        QθBar QφBar 0 (fun k ↦ avg5 k ησRecStar) (fun k ↦ avg5 k QθRecStar)
        (fun k ↦ avg5 k QφRecStar) := rfl

/-- Joint intended-domain Earth mid-latitude non-vacuity witness for
`awbOrder2_endToEnd_muscl_isBigO` on `earthParams` and `sampleMidlatCell`
($\theta_c = 0$, $\varphi_c = \pi / 4$, $\Delta\theta = \Delta\varphi = \pi / 180$), with positive
ocean depth $h_i = 4000$, flat bathymetry $H_0 = 200$, vanishing atmospheric pressure gradient
($p^a \equiv 0$, literal Step 5 `(wbRec c ε).2.2.2.2.1`), literal Step 1 `(wbRec c ε).1` in
cell interior `Pcell`, non-zero Coriolis parameter $f_i \neq 0$, and non-zero velocity gradient
$\partial_\theta u_\theta = 1 / 2 \neq 0$. -/
theorem awbOrder2_earth_midlat_witness (Pvisc : Polynomial ℝ) :
    let P := earthParams; let c := sampleMidlatCell
    let hi : ℝ := 4000; let H0 : ℝ := 200
    let wbRec := musclAwb2WbRec P c.θc c.φc hi H0 1 (1 / 2) (-1 / 3) 2 (1 / 4)
    let wRec : CartesianCell2D → ℝ → ℝ × ℝ → Fin 3 → ℝ := fun d ε x ↦
      ![(wbRec d ε).2.1 x + H0 * sigmaCoord x.2, (wbRec d ε).2.2.1 x, (wbRec d ε).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ → ℝ × ℝ → ℝ := fun d ε ↦ (wbRec d ε).2.2.2.2.1
    let wPlus : ℝ → NeighborDir → ℝ × ℝ → Fin 3 → ℝ := fun ε dir ↦ match dir with
      | .west => wRec (neighborCell c .west) ε
      | .east => wRec (neighborCell c .east) ε
      | .north | .south => wRec c ε
    let ησPlus : ℝ → NeighborDir → ℝ × ℝ → ℝ := fun ε dir ↦ match dir with
      | .west => pTilde (neighborCell c .west) ε
      | .east => pTilde (neighborCell c .east) ε
      | .north | .south => pTilde c ε
    (∀ φ ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ), sigmaCoord φ ≠ 0) ∧
    0 < hi ∧ coriolisParam P.Ω c.φc ≠ 0 ∧
    deriv (fun θ ↦ localVelTheta2 1 (1 / 2) (-1 / 3) c.θc c.φc θ c.φc) c.θc = 1 / 2 ∧
    ((fun ε : ℝ ↦
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec c ε) (wPlus ε) (fun _ ↦ pTilde c ε) (ησPlus ε)
        (fun x ↦ ![(wbRec c ε).1 x, (wbRec c ε).2.2.1 x, (wbRec c ε).2.2.2.1 x]) (pTilde c ε)
        (fun x ↦ deriv (fun θ' ↦ pTilde c ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c ε (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c hi H0 wbRec wRec pTilde wPlus ησPlus
  have hpi : 0 < Real.pi := Real.pi_pos
  have hσStencil : ∀ φ ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ), sigmaCoord φ ≠ 0 := fun φ hφ ↦ by
    simp only [c, sampleMidlatCell_φc, sampleMidlatCell_dφ, Set.mem_Icc] at hφ
    exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hhi : 0 < hi := by norm_num [hi]
  have hf_ne : coriolisParam P.Ω c.φc ≠ 0 := by
    rw [coriolisParam_def]; simp only [P, c, earthParams_Ω, sampleMidlatCell_φc]
    have hsin : 0 < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    positivity
  have hgrad : deriv (fun θ ↦ localVelTheta2 1 (1 / 2) (-1 / 3) c.θc c.φc θ c.φc) c.θc =
      1 / 2 :=
    (((((hasDerivAt_id' c.θc).sub_const c.θc).const_mul (1 / 2 : ℝ)).const_add 1 |>.add_const
      ((-1 / 3 : ℝ) * (c.φc - c.φc))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [localVelTheta2_def])
      |>.congr_deriv (by ring)).deriv
  exact ⟨hσStencil, hhi, hf_ne, hgrad,
    (awbOrder2_endToEnd_muscl_isBigO P Pvisc c hσStencil hi hhi
      H0 1 (1 / 2) (-1 / 3) 2 (1 / 4)).2.2⟩

/-- Counterexample showing why Section 4.2.1 Step 1 (`musclRecon2D` on `hσ`) and literal Step 5
with non-zero constant atmospheric pressure (`p0a = 101325`) cannot be passed raw at fixed mesh:
on `earthParams` and `sampleMidlatCell` at $\epsilon = 0$ ($h_i = 4000$, $H_0 = 200$),
(1) literal Step 1 `phσ` strictly jumps across the North edge midpoint, and
(2) literal Step 5 with $p_0^a = 101325$ leaves a strictly nonzero meridional momentum residual at
$\epsilon = 0$ (hence not $\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$). -/
theorem awbOrder2_literal_step1_and_step5_p0a_discrepancy (Pvisc : Polynomial ℝ) :
    let P := earthParams; let c := sampleMidlatCell
    let hi : ℝ := 4000; let H0 : ℝ := 200; let p0a : ℝ := 101325
    let avg5 : CartesianCell2D → Fin 5 → (ℝ × ℝ → ℝ) → ℝ :=
      fun d k f ↦ midpointCellRule.applyOn (stencil5 d k) f
    let phσ : CartesianCell2D → ℝ × ℝ → ℝ := fun d x ↦
      musclRecon2D d.θc d.φc d.dθ d.dφ x (fun k ↦ avg5 d k (fun y ↦ hi * sigmaCoord y.2))
    let ησ0 : ℝ × ℝ → ℝ := fun x ↦ (hi - H0) * sigmaCoord x.2
    let pTilde0 : ℝ × ℝ → ℝ := fun x ↦ ησ0 x +
      musclRecon2D c.θc c.φc c.dθ c.dφ x
        (fun k ↦ avg5 c k (fun y ↦ (p0a / (P.ρ * P.g)) * sigmaCoord y.2))
    phσ c (edgeMidpoint c .north) ≠ phσ (neighborCell c .north) (edgeMidpoint c .north) ∧
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ x ↦ ![hi * sigmaCoord x.2, 0, 0]) (fun _ x ↦ ![hi * sigmaCoord x.2, 0, 0])
        (fun _ ↦ pTilde0) (fun _ ↦ pTilde0) (fun x ↦ ![phσ c x, 0, 0]) pTilde0
        (fun x ↦ deriv (fun θ' ↦ pTilde0 (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde0 (x.1, φ')) x.2) 2 ≠ 0 := by
  intro P c hi H0 p0a avg5 phσ ησ0 pTilde0
  have hpi : 0 < Real.pi := Real.pi_pos
  set φ0 : ℝ := Real.pi / 4; set dφ : ℝ := Real.pi / 180
  have hdφ : 0 < dφ := by dsimp [dφ]; positivity
  have hcos_φ0_pos : 0 < Real.cos φ0 :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [φ0]; linarith, by dsimp [φ0]; linarith⟩
  have hlt1 : Real.cos (φ0 + dφ) < Real.cos φ0 :=
    Real.strictAntiOn_cos ⟨by dsimp [φ0]; linarith, by dsimp [φ0]; linarith⟩
      ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩ (by linarith)
  have hlt2 : Real.cos φ0 < Real.cos (φ0 - dφ) :=
    Real.strictAntiOn_cos ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩
      ⟨by dsimp [φ0]; linarith, by dsimp [φ0]; linarith⟩ (by linarith)
  have hlt3 : Real.cos (φ0 + 2 * dφ) < Real.cos (φ0 + dφ) :=
    Real.strictAntiOn_cos ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩
      ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩ (by linarith)
  have hcos_dφ_lt1 : Real.cos dφ < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩
      ⟨hdφ.le, by dsimp [dφ]; linarith⟩ hdφ
  have hc_conc : Real.cos (φ0 + dφ) - Real.cos φ0 < Real.cos φ0 - Real.cos (φ0 - dφ) := by
    have hdiff : (Real.cos φ0 - Real.cos (φ0 - dφ)) - (Real.cos (φ0 + dφ) - Real.cos φ0) =
        2 * Real.cos φ0 * (1 - Real.cos dφ) := by
      rw [Real.cos_add, Real.cos_sub]; ring
    linarith [mul_pos (mul_pos two_pos hcos_φ0_pos) (sub_pos.mpr hcos_dφ_lt1)]
  have hn_conc : Real.cos (φ0 + 2 * dφ) - Real.cos (φ0 + dφ) <
      Real.cos (φ0 + dφ) - Real.cos φ0 := by
    have hdiff : (Real.cos (φ0 + dφ) - Real.cos φ0) -
        (Real.cos (φ0 + 2 * dφ) - Real.cos (φ0 + dφ)) =
        2 * Real.cos (φ0 + dφ) * (1 - Real.cos dφ) := by
      have ha := Real.cos_add (φ0 + dφ) dφ
      have hs := Real.cos_sub (φ0 + dφ) dφ
      rw [show (φ0 + dφ) + dφ = φ0 + 2 * dφ by ring] at ha
      rw [show (φ0 + dφ) - dφ = φ0 by ring] at hs
      linarith
    have hcos1_pos : 0 < Real.cos (φ0 + dφ) :=
      Real.cos_pos_of_mem_Ioo ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩
    linarith [mul_pos (mul_pos two_pos hcos1_pos) (sub_pos.mpr hcos_dφ_lt1)]
  have hminmod_c {K : ℝ} (hK : 0 < K) :
      minmodSlope dφ (K * Real.cos (φ0 - dφ)) (K * Real.cos φ0) (K * Real.cos (φ0 + dφ)) =
        K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) := by
    rw [minmodSlope_def,
      show (K * Real.cos φ0 - K * Real.cos (φ0 - dφ)) / dφ =
        K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) by ring,
      show (K * Real.cos (φ0 + dφ) - K * Real.cos φ0) / dφ =
        K * ((Real.cos (φ0 + dφ) - Real.cos φ0) / dφ) by ring,
      minmod_mul_of_nonneg hK.le, minmod_def]
    have ha : (Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ < 0 := div_neg_of_neg_of_pos (by linarith) hdφ
    have hb : (Real.cos (φ0 + dφ) - Real.cos φ0) / dφ < 0 := div_neg_of_neg_of_pos (by linarith) hdφ
    split_ifs with h1 h2
    · linarith [h1.1]
    · rw [max_eq_left (div_le_div_of_nonneg_right hc_conc.le hdφ.le)]
    · exfalso; exact h2 ⟨ha, hb⟩
  have hminmod_n {K : ℝ} (hK : 0 < K) :
      minmodSlope dφ (K * Real.cos φ0) (K * Real.cos (φ0 + dφ)) (K * Real.cos (φ0 + 2 * dφ)) =
        K * ((Real.cos (φ0 + dφ) - Real.cos φ0) / dφ) := by
    rw [minmodSlope_def,
      show (K * Real.cos (φ0 + dφ) - K * Real.cos φ0) / dφ =
        K * ((Real.cos (φ0 + dφ) - Real.cos φ0) / dφ) by ring,
      show (K * Real.cos (φ0 + 2 * dφ) - K * Real.cos (φ0 + dφ)) / dφ =
        K * ((Real.cos (φ0 + 2 * dφ) - Real.cos (φ0 + dφ)) / dφ) by ring,
      minmod_mul_of_nonneg hK.le, minmod_def]
    have ha : (Real.cos (φ0 + dφ) - Real.cos φ0) / dφ < 0 := div_neg_of_neg_of_pos (by linarith) hdφ
    have hb : (Real.cos (φ0 + 2 * dφ) - Real.cos (φ0 + dφ)) / dφ < 0 :=
      div_neg_of_neg_of_pos (by linarith) hdφ
    split_ifs with h1 h2
    · linarith [h1.1]
    · rw [max_eq_left (div_le_div_of_nonneg_right hn_conc.le hdφ.le)]
    · exfalso; exact h2 ⟨ha, hb⟩
  have hcφ : c.φc = φ0 := rfl
  have hdφ_eq : c.dφ = dφ := rfl
  constructor
  · have hstep : phσ c (edgeMidpoint c .north) -
        phσ (neighborCell c .north) (edgeMidpoint c .north) =
        -2000 * (Real.cos (φ0 + dφ) - 2 * Real.cos φ0 + Real.cos (φ0 - dφ)) := by
      dsimp only [phσ, avg5]; rw [musclRecon2D_def, musclRecon2D_def]
      simp only [edgeMidpoint_north, φTop_def, neighborCell_north, stencil5_zero, stencil5_one,
        stencil5_two, stencil5_three, stencil5_four, midpointCellRule_applyOn_eq,
        neighborCell_west, neighborCell_east, neighborCell_south, sigmaCoord_def, hcφ, hdφ_eq,
        sub_self, mul_zero, add_zero, minmodSlope_const]
      rw [show (φ0 + dφ - dφ : ℝ) = φ0 from by ring,
        show (φ0 + dφ + dφ : ℝ) = φ0 + 2 * dφ from by ring]
      rw [hminmod_c (by norm_num [hi] : (0 : ℝ) < hi),
        hminmod_n (by norm_num [hi] : (0 : ℝ) < hi)]
      dsimp only [hi]; field_simp [hdφ.ne']; ring
    intro heq
    have hdiff : Real.cos (φ0 + dφ) - 2 * Real.cos φ0 + Real.cos (φ0 - dφ) =
        -2 * Real.cos φ0 * (1 - Real.cos dφ) := by rw [Real.cos_add, Real.cos_sub]; ring
    have hpos : 0 < -2000 * (-2 * Real.cos φ0 * (1 - Real.cos dφ)) := by nlinarith
    rw [sub_eq_zero.mpr heq, hdiff] at hstep; linarith
  · set K := p0a / (P.ρ * P.g)
    have hK : 0 < K := by
      dsimp only [K, p0a, P]; rw [earthParams_ρ, earthParams_g]; positivity
    have hslope := hminmod_c hK
    have hp_val : pTilde0 (c.θc, c.φc) = (hi - H0 + K) * Real.cos φ0 := by
      dsimp only [pTilde0, ησ0, avg5]; rw [musclRecon2D_def]
      simp only [stencil5_zero, midpointCellRule_applyOn_eq, sigmaCoord_def, hcφ, sub_self,
        mul_zero, add_zero]
      change (hi - H0) * Real.cos φ0 + K * Real.cos φ0 = _; ring
    have hd_val : deriv (fun φ' ↦ pTilde0 (c.θc, φ')) c.φc =
        -(hi - H0) * Real.sin φ0 + K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) := by
      have heq_f : (fun φ' ↦ pTilde0 (c.θc, φ')) = fun φ' ↦
          (hi - H0) * Real.cos φ' + (K * Real.cos φ0 +
            K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) * (φ' - φ0)) := by
        ext φ'; dsimp only [pTilde0, ησ0, avg5]; rw [musclRecon2D_def]
        simp only [stencil5_zero, stencil5_one, stencil5_two, stencil5_three, stencil5_four,
          midpointCellRule_applyOn_eq, neighborCell_north, neighborCell_west, neighborCell_east,
          neighborCell_south, sigmaCoord_def, hcφ, hdφ_eq, sub_self, mul_zero, add_zero,
          minmodSlope_const]
        change (hi - H0) * Real.cos φ' + (K * Real.cos φ0 +
            minmodSlope dφ (K * Real.cos (φ0 - dφ)) (K * Real.cos φ0)
              (K * Real.cos (φ0 + dφ)) * (φ' - φ0)) = _
        rw [hslope]
      have hd : HasDerivAt (fun φ' ↦ (hi - H0) * Real.cos φ' + (K * Real.cos φ0 +
            K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) * (φ' - φ0)))
          ((hi - H0) * -Real.sin φ0 + K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ) * 1) φ0 :=
        ((Real.hasDerivAt_cos φ0).const_mul (hi - H0)).add
          ((((hasDerivAt_id φ0).sub_const φ0).const_mul
            (K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ))).const_add
            (K * Real.cos φ0))
      rw [heq_f, hcφ, hd.deriv]; ring
    have hs_sin : 0 < (Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ + Real.sin φ0 := by
      have hsub : Real.cos φ0 - Real.cos (φ0 - dφ) =
          -2 * Real.sin (φ0 - dφ / 2) * Real.sin (dφ / 2) := by
        have := Real.cos_sub_cos (φ0 - dφ) φ0
        rw [show (φ0 - dφ + φ0) / 2 = φ0 - dφ / 2 by ring,
          show (φ0 - dφ - φ0) / 2 = -(dφ / 2) by ring, Real.sin_neg] at this
        linarith
      have hsin_lt : Real.sin (dφ / 2) < dφ / 2 := Real.sin_lt (by positivity)
      have hsin_φ : Real.sin (φ0 - dφ / 2) < Real.sin φ0 :=
        Real.strictMonoOn_sin ⟨by dsimp [φ0, dφ]; linarith, by dsimp [φ0, dφ]; linarith⟩
          ⟨by dsimp [φ0]; linarith, by dsimp [φ0]; linarith⟩ (by linarith)
      have hsin_φ_pos : 0 < Real.sin (φ0 - dφ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ0, dφ]; linarith) (by dsimp [φ0, dφ]; linarith)
      have hsin_half_pos : 0 < Real.sin (dφ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp [dφ]; linarith)
      have hbound : 2 * Real.sin (φ0 - dφ / 2) * Real.sin (dφ / 2) < dφ * Real.sin φ0 := by
        calc 2 * Real.sin (φ0 - dφ / 2) * Real.sin (dφ / 2)
            < 2 * Real.sin (φ0 - dφ / 2) * (dφ / 2) :=
              mul_lt_mul_of_pos_left hsin_lt (by positivity)
          _ = dφ * Real.sin (φ0 - dφ / 2) := by ring
          _ < dφ * Real.sin φ0 := mul_lt_mul_of_pos_left hsin_φ hdφ
      rw [hsub, div_add' _ _ _ hdφ.ne']; exact div_pos (by linarith) hdφ
    have hph_mid : phσ c (c.θc, c.φc) = hi * Real.cos φ0 := by
      dsimp only [phσ, avg5]; rw [musclRecon2D_def]
      simp only [stencil5_zero, midpointCellRule_applyOn_eq, sigmaCoord_def, hcφ, sub_self,
        mul_zero, add_zero]
    rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def]
    simp only [unitRuleApplyOn_eq_sum, Fin.sum_univ_one, midpointRule1D_weights,
      edgeQuadPoint_midpoint, one_smul, semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent,
      CellQuadRule.applyOn_def, midpointCellRule_weights, cellQuadPoint_midpoint,
      normalFlux_two, augState4_one, augState4_two, augState4_three, Matrix.cons_val_one,
      Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, neg_zero, zero_div, add_zero, zero_add, sub_zero, Finset.sum_const_zero,
      semidiscreteVolumeIntegrand_def, dimPressureTheta_two, dimPressurePhi_two, sourcePhi1_two,
      dimSourcePhi2_two, augState4_zero, Matrix.cons_val_zero, smul_eq_mul, Pi.smul_apply,
      Pi.add_apply, Finset.sum_apply, Fin.isValue]
    rw [hph_mid, hp_val, hd_val, hcφ, sigmaCoord_def]
    have hR : P.R ≠ 0 := P.R_ne_zero; have hg : P.g ≠ 0 := P.g_ne_zero
    have hA : cellArea c ≠ 0 := (cellArea_pos c).ne'
    have hsimp : -(1 / (P.R * cellArea c)) * (cellArea c *
        ((-(hi - H0) * Real.sin φ0 + K * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ)) *
            (P.g * (hi * Real.cos φ0) / Real.cos φ0) +
          -Real.sin φ0 * (-(P.g * (hi * Real.cos φ0) * ((hi - H0 + K) * Real.cos φ0)) /
            Real.cos φ0 ^ 2))) =
        -(P.g * hi * K / P.R) * ((Real.cos φ0 - Real.cos (φ0 - dφ)) / dφ + Real.sin φ0) := by
      have hc0 : Real.cos φ0 ≠ 0 := hcos_φ0_pos.ne'
      field_simp; ring
    rw [hsimp]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by positivity) hR)) hs_sin.ne'

private lemma minmodSlope_ns_north {dφ A cM cP : ℝ} (hdφ : 0 < dφ) (hA : 0 < A)
    (hcP : 0 < cP) (hlt : cP < cM) :
    minmodSlope dφ (-A * dφ * cM) 0 (A * dφ * cP) = A * cP := by
  have h1 : (0 - -A * dφ * cM) / dφ = A * cM := by field_simp [hdφ.ne']; ring
  have h2 : (A * dφ * cP - 0) / dφ = A * cP := by field_simp [hdφ.ne']; ring
  rw [minmodSlope_def, h1, h2, minmod_def]
  have hcm0 : 0 < A * cM := mul_pos hA (hcP.trans hlt)
  have hcp0 : 0 < A * cP := mul_pos hA hcP
  rw [ite_eq_left ⟨hcm0, hcp0⟩, min_eq_right (mul_le_mul_of_nonneg_left hlt.le hA.le)]

private lemma minmodSlope_ns_south {dφ A cM cP : ℝ} (hdφ : 0 < dφ) (hA : A < 0)
    (hcP : 0 < cP) (hlt : cP < cM) :
    minmodSlope dφ (-A * dφ * cM) 0 (A * dφ * cP) = A * cP := by
  have h1 : (0 - -A * dφ * cM) / dφ = A * cM := by field_simp [hdφ.ne']; ring
  have h2 : (A * dφ * cP - 0) / dφ = A * cP := by field_simp [hdφ.ne']; ring
  rw [minmodSlope_def, h1, h2, minmod_def]
  have hcm0 : A * cM < 0 := mul_neg_of_neg_of_pos hA (hcP.trans hlt)
  have hcp0 : A * cP < 0 := mul_neg_of_neg_of_pos hA hcP
  have hnot : ¬ (0 < A * cM ∧ 0 < A * cP) := fun h ↦ absurd h.2 (not_lt.mpr hcp0.le)
  rw [ite_eq_right hnot, ite_eq_left ⟨hcm0, hcp0⟩,
    max_eq_right (mul_le_mul_of_nonpos_left hlt.le hA.le)]

/-- Counterexample showing that at fixed mesh (`c := sampleMidlatCell`) on `earthParams` with
$h_i = 4000$, $H_0 = 200$, $p^a \equiv 0$, $u_\theta^* = \epsilon$, $u_\varphi^* = 0$, and
$P_{\mathrm{visc}} = 1$, passing genuine North/South neighbor reconstructions
`wRec (neighborCell c dir) ε` and `pTilde (neighborCell c dir) ε` across all four cell edges
yields a strictly nonzero $\mathcal{O}(\epsilon)$ mass residual as $\epsilon \to 0^+$ (because
$f_{i \pm 1} \neq f_i$ produces an $\mathcal{O}(\epsilon \Delta\varphi)$ jump across horizontal
interfaces unless $\Delta\varphi = \mathcal{O}(\epsilon)$ or $f$ matches $f_i$). -/
theorem awbOrder2_ns_neighbor_fixedMesh_not_isBigO_sq :
    let P := earthParams; let Pvisc : Polynomial ℝ := Polynomial.C 1
    let c := sampleMidlatCell; let hi : ℝ := 4000; let H0 : ℝ := 200
    let wbRec := musclAwb2WbRec P c.θc c.φc hi H0 1 0 0 0 0
    let wRec : CartesianCell2D → ℝ → ℝ × ℝ → Fin 3 → ℝ := fun d ε x ↦
      ![(wbRec d ε).2.1 x + H0 * sigmaCoord x.2, (wbRec d ε).2.2.1 x, (wbRec d ε).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ → ℝ × ℝ → ℝ := fun d ε ↦ (wbRec d ε).2.2.2.2.1
    ¬ ((fun ε : ℝ ↦
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec c ε) (fun dir ↦ wRec (neighborCell c dir) ε)
        (fun _ ↦ pTilde c ε) (fun dir ↦ pTilde (neighborCell c dir) ε)
        (fun x ↦ ![(wbRec c ε).1 x, (wbRec c ε).2.2.1 x, (wbRec c ε).2.2.2.1 x]) (pTilde c ε)
        (fun x ↦ deriv (fun θ' ↦ pTilde c ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c ε (x.1, φ')) x.2) 0)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P Pvisc c hi H0 wbRec wRec pTilde hbigO
  let avg5 : CartesianCell2D → Fin 5 → (ℝ × ℝ → ℝ) → ℝ :=
    fun d k f ↦ midpointCellRule.applyOn (stencil5 d k) f
  let w0 := fun ε ↦ awbState2 P hi ε 1 0 0 0 0 c.θc c.φc
  let hσBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 0)
  let QθBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 1)
  let QφBar := fun d ε k ↦ avg5 d k (fun x ↦ w0 ε x 2)
  let ησBar := fun d ε k ↦ hσBar d ε k - avg5 d k (fun x ↦ H0 * sigmaCoord x.2)
  let uθBar := fun d ε k ↦ QθBar d ε k / hσBar d ε k
  let σuφBar := fun d ε k ↦ avg5 d k (fun x ↦ sigmaCoord x.2) * (QφBar d ε k / hσBar d ε k)
  let coeffs := fun d ε ↦ localCoeffs2 d.dθ d.dφ (uθBar d ε) (σuφBar d ε)
  let CStar := fun d ε ↦ localC2 (ησBar d ε 0) d.φc
  let ηRecStar := fun d ε (x : ℝ × ℝ) ↦
    localEta2 P (CStar d ε) (coeffs d ε).1 (coeffs d ε).2.1 (coeffs d ε).2.2.1
      (coeffs d ε).2.2.2.1 (coeffs d ε).2.2.2.2 d.θc d.φc x.1 x.2
  let ησRecStar := fun d ε (x : ℝ × ℝ) ↦ ηRecStar d ε x * sigmaCoord x.2
  let QθRecStar := fun d ε (x : ℝ × ℝ) ↦ ((ηRecStar d ε x + H0) * sigmaCoord x.2) *
    localVelTheta2 (coeffs d ε).1 (coeffs d ε).2.1 (coeffs d ε).2.2.1 d.θc d.φc x.1 x.2
  let QφRecStar := fun d ε (x : ℝ × ℝ) ↦ (ηRecStar d ε x + H0) *
    localSigmaVelPhi2 (coeffs d ε).2.2.2.1 (coeffs d ε).2.2.2.2 (coeffs d ε).2.1 d.θc d.φc
      x.1 x.2
  let ησStarBar := fun d ε k ↦ avg5 d k (ησRecStar d ε)
  let QθStarBar := fun d ε k ↦ avg5 d k (QθRecStar d ε)
  let QφStarBar := fun d ε k ↦ avg5 d k (QφRecStar d ε)
  have hwb_def (d : CartesianCell2D) (ε : ℝ) :
      wbRec d ε = wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
        (ησRecStar d ε) (QθRecStar d ε) (QφRecStar d ε) (hσBar d ε) (ησBar d ε)
        (QθBar d ε) (QφBar d ε) 0 (ησStarBar d ε) (QθStarBar d ε) (QφStarBar d ε) := rfl
  have hpi : 0 < Real.pi := Real.pi_pos
  set φ0 : ℝ := Real.pi / 4; set dφ : ℝ := Real.pi / 180
  have hcθ : c.θc = 0 := rfl; have hcφ : c.φc = φ0 := rfl; have hdφ_eq : c.dφ = dφ := rfl
  have hσStencil : ∀ φ ∈ Set.Icc (c.φc - c.dφ) (c.φc + c.dφ), sigmaCoord φ ≠ 0 := fun φ hφ ↦ by
    rw [Set.mem_Icc, hcφ, hdφ_eq] at hφ
    exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by dsimp only [φ0, dφ] at hφ ⊢; linarith,
      by dsimp only [φ0, dφ] at hφ ⊢; linarith⟩
  have hc := awbOrder2_cell_shift_exact P c c rfl rfl hσStencil hi (by norm_num [hi]) H0 1 0 0 0 0
  have hw := awbOrder2_cell_shift_exact P c (neighborCell c .west) rfl rfl
    hσStencil hi (by norm_num [hi]) H0 1 0 0 0 0
  have he := awbOrder2_cell_shift_exact P c (neighborCell c .east) rfl rfl
    hσStencil hi (by norm_num [hi]) H0 1 0 0 0 0
  have hσ_ns : ∀ φ ∈ Set.Icc (φ0 - 2 * dφ) (φ0 + 2 * dφ), 0 < sigmaCoord φ := fun φ hφ ↦
    sigmaCoord_pos_of_mem_Ioo ⟨by dsimp only [φ0, dφ] at hφ ⊢; linarith [hφ.1],
      by dsimp only [φ0, dφ] at hφ ⊢; linarith [hφ.2]⟩
  have hR_pos : 0 < P.R := P.hR; have hg_pos : 0 < P.g := P.hg
  have hΩ_pos : 0 < P.Ω := by dsimp only [P]; rw [earthParams_Ω]; norm_num
  have hdφ_pos : 0 < dφ := by dsimp only [dφ]; positivity
  set f0 := coriolisParam P.Ω φ0; set fN := coriolisParam P.Ω (φ0 + dφ)
  set fS := coriolisParam P.Ω (φ0 - dφ)
  have hfN_gt : f0 < fN := by
    dsimp only [f0, fN]; rw [coriolisParam_def, coriolisParam_def]
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by dsimp only [φ0]; linarith,
      by dsimp only [φ0]; linarith⟩ ⟨by dsimp only [φ0, dφ]; linarith,
      by dsimp only [φ0, dφ]; linarith⟩ (lt_add_of_pos_right _ hdφ_pos)) (by positivity)
  have hfS_lt : fS < f0 := by
    dsimp only [fS, f0]; rw [coriolisParam_def, coriolisParam_def]
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by dsimp only [φ0, dφ]; linarith,
      by dsimp only [φ0, dφ]; linarith⟩ ⟨by dsimp only [φ0]; linarith,
      by dsimp only [φ0]; linarith⟩ (sub_lt_self _ hdφ_pos)) (by positivity)
  have hcos_N_lt : Real.cos (φ0 + 2 * dφ) < Real.cos (φ0 + dφ / 2) :=
    Real.strictAntiOn_cos ⟨by dsimp only [φ0, dφ]; linarith, by dsimp only [φ0, dφ]; linarith⟩
      ⟨by dsimp only [φ0, dφ]; linarith, by dsimp only [φ0, dφ]; linarith⟩ (by linarith)
  have hcos_N_edge : Real.cos (φ0 + 2 * dφ) < Real.cos φ0 :=
    Real.strictAntiOn_cos ⟨by dsimp only [φ0]; linarith, by dsimp only [φ0]; linarith⟩
      ⟨by dsimp only [φ0, dφ]; linarith, by dsimp only [φ0, dφ]; linarith⟩ (by linarith)
  have hcos_S_lt : Real.cos φ0 < Real.cos (φ0 - dφ / 2) :=
    Real.strictAntiOn_cos ⟨by dsimp only [φ0, dφ]; linarith, by dsimp only [φ0, dφ]; linarith⟩
      ⟨by dsimp only [φ0]; linarith, by dsimp only [φ0]; linarith⟩ (by linarith)
  have hcos_S_2lt : Real.cos φ0 < Real.cos (φ0 - 2 * dφ) :=
    Real.strictAntiOn_cos ⟨by dsimp only [φ0, dφ]; linarith, by dsimp only [φ0, dφ]; linarith⟩
      ⟨by dsimp only [φ0]; linarith, by dsimp only [φ0]; linarith⟩ (by linarith)
  set C_pos : ℝ := (c.dθ / (P.R * cellArea c)) * ((P.R * dφ / (2 * P.g)) *
    ((fN - f0) * (Real.cos (φ0 + dφ / 2) - Real.cos (φ0 + 2 * dφ)) +
      (f0 - fS) * (Real.cos (φ0 - dφ / 2) - Real.cos φ0)))
  have hC_pos : 0 < C_pos := by
    have ha := cellArea_pos c; have hdθ := c.hdθ
    have ht1 : 0 < (fN - f0) * (Real.cos (φ0 + dφ / 2) - Real.cos (φ0 + 2 * dφ)) :=
      mul_pos (sub_pos.mpr hfN_gt) (sub_pos.mpr hcos_N_lt)
    have ht2 : 0 < (f0 - fS) * (Real.cos (φ0 - dφ / 2) - Real.cos φ0) :=
      mul_pos (sub_pos.mpr hfS_lt) (sub_pos.mpr hcos_S_lt)
    dsimp only [C_pos]; positivity
  have hns_jump (d : CartesianCell2D) (hd_dθ : d.dθ = c.dθ) (hd_dφ : d.dφ = dφ)
      (hd_φ : d.φc = φ0 + dφ ∨ d.φc = φ0 - dφ) :
      ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ x : ℝ × ℝ, wRec d ε x 2 = 0) ∧
        (∀ k : Fin 5, 0 < hσBar d ε k) ∧
        (∀ x : ℝ × ℝ, pTilde d ε x - awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc x =
          (let A := ε * (P.R / P.g) * (coriolisParam P.Ω d.φc - f0)
           A * (x.2 - d.φc) * (Real.cos (if d.φc = φ0 + dφ then φ0 + 2 * dφ else φ0) -
             sigmaCoord x.2))) := by
    have hev_h : ∀ k : Fin 5, ∀ᶠ ε : ℝ in nhds 0,
        0 < awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc :=
      fun k ↦ by
        have heq : (fun ε : ℝ ↦ awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc
            (stencil5 d k).θc (stencil5 d k).φc) = fun ε ↦ hi + ε * localEta2 P 0 1 0 0 0 0
              c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc :=
          funext fun ε ↦ awbHeight2_eq_add_eps P hi ε 1 0 0 0 0 c.θc c.φc _ _
        have hcont : ContinuousAt (fun ε : ℝ ↦ awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc
            (stencil5 d k).θc (stencil5 d k).φc) 0 := by rw [heq]; fun_prop
        exact hcont.preimage_mem_nhds (Ioi_mem_nhds (by
          rw [awbHeight2_eq_add_eps, zero_mul, add_zero]; norm_num [hi]))
    have hgt0 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε :=
      eventually_mem_nhdsWithin
    filter_upwards [hgt0, (hev_h 0).filter_mono nhdsWithin_le_nhds,
      (hev_h 1).filter_mono nhdsWithin_le_nhds, (hev_h 2).filter_mono nhdsWithin_le_nhds,
      (hev_h 3).filter_mono nhdsWithin_le_nhds,
      (hev_h 4).filter_mono nhdsWithin_le_nhds] with ε hε_pos h0 h1 h2 h3 h4
    have hht : ∀ k : Fin 5,
        0 < awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (stencil5 d k).θc (stencil5 d k).φc := fun k ↦ by
      fin_cases k <;> assumption
    have hσ_st : ∀ k : Fin 5, 0 < sigmaCoord (stencil5 d k).φc := fun k ↦ by
      have hm : (stencil5 d k).φc ∈ Set.Icc (φ0 - 2 * dφ) (φ0 + 2 * dφ) := by
        rcases k with ⟨_ | _ | _ | _ | _ | n, hk⟩
        · rw [show (⟨0, hk⟩ : Fin 5) = 0 from rfl, stencil5_zero]
          rcases hd_φ with h | h <;> rw [h, Set.mem_Icc] <;> exact ⟨by linarith, by linarith⟩
        · rw [show (⟨1, hk⟩ : Fin 5) = 1 from rfl, stencil5_one, neighborCell_north]; dsimp only
          rw [hd_dφ]; rcases hd_φ with h | h <;> rw [h, Set.mem_Icc] <;>
            exact ⟨by linarith, by linarith⟩
        · rw [show (⟨2, hk⟩ : Fin 5) = 2 from rfl, stencil5_two, neighborCell_west]; dsimp only
          rcases hd_φ with h | h <;> rw [h, Set.mem_Icc] <;> exact ⟨by linarith, by linarith⟩
        · rw [show (⟨3, hk⟩ : Fin 5) = 3 from rfl, stencil5_three, neighborCell_east]; dsimp only
          rcases hd_φ with h | h <;> rw [h, Set.mem_Icc] <;> exact ⟨by linarith, by linarith⟩
        · rw [show (⟨4, hk⟩ : Fin 5) = 4 from rfl, stencil5_four, neighborCell_south]; dsimp only
          rw [hd_dφ]; rcases hd_φ with h | h <;> rw [h, Set.mem_Icc] <;>
            exact ⟨by linarith, by linarith⟩
        · omega
      exact hσ_ns _ hm
    have hhσ_pos : ∀ k : Fin 5, 0 < hσBar d ε k := fun k ↦ by
      dsimp only [hσBar, avg5, w0]; rw [midpointCellRule_applyOn_eq, awbState2_zero]
      exact mul_pos (hht k) (hσ_st k)
    have hcoeffs : coeffs d ε = (ε, 0, 0, 0, 0) := by
      have hu : ∀ k : Fin 5, uθBar d ε k = ε := fun k ↦ by
        have hht0 := (hht k).ne'; have hσ0 := (hσ_st k).ne'
        dsimp only [uθBar, QθBar, hσBar, avg5, w0]
        rw [midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, awbState2_one, awbState2_zero,
          awbVelTheta2_def, localVelTheta2_def]
        field_simp; ring
      have hv : ∀ k : Fin 5, σuφBar d ε k = 0 := fun k ↦ by
        dsimp only [σuφBar, QφBar, avg5, w0]
        rw [midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, awbState2_two,
          awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
        ring
      have hdθ0 : d.dθ ≠ 0 := d.hdθ.ne'; have hdφ0 : d.dφ ≠ 0 := d.hdφ.ne'
      dsimp only [coeffs]; rw [localCoeffs2_def, hu 0, hu 1, hu 2, hu 3, hu 4,
        hv 0, hv 1, hv 2, hv 3, hv 4]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_)))
      · simp
      · field_simp; ring
      · simp
    have hw2 : ∀ x : ℝ × ℝ, wRec d ε x 2 = 0 := fun x ↦ by
      have hQ0 : QφRecStar d ε = 0 := by
        ext y; simp only [Pi.zero_apply]; dsimp only [QφRecStar]
        rw [hcoeffs, localSigmaVelPhi2_def]; ring
      have hQbar0 : QφBar d ε = 0 := by
        ext k; simp only [Pi.zero_apply]; dsimp only [QφBar, avg5, w0]
        rw [midpointCellRule_applyOn_eq, awbState2_two, awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
        ring
      have hQs0 : QφStarBar d ε = 0 := by
        ext k; simp only [Pi.zero_apply]; dsimp only [QφStarBar, avg5]
        rw [hQ0, midpointCellRule_applyOn_eq]; rfl
      have hzf : (fun j : Fin 5 ↦ (0 : ℝ) - 0) = 0 := by ext; simp
      change (wbRec d ε).2.2.2.1 x = 0
      rw [hwb_def, wbReconstruct_def, hQ0, hQbar0, hQs0]
      simp only [wbFluctuations_def, Pi.zero_apply, hzf, musclRecon2D_zero, add_zero]
    refine ⟨hw2, hhσ_pos, fun x ↦ ?_⟩
    have hη_exact : ∀ y : ℝ × ℝ, ηRecStar d ε y =
        (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc y.1 y.2 - H0) +
          ε * (P.R / P.g) * (f0 - coriolisParam P.Ω d.φc) * (y.2 - d.φc) := fun y ↦ by
      have hσ0 := (hσ_st 0).ne'; rw [stencil5_zero] at hσ0
      have hC : CStar d ε = awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc d.θc d.φc - H0 := by
        dsimp only [CStar, ησBar, hσBar, avg5, w0]
        rw [localC2_def, midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, stencil5_zero,
          awbState2_zero]; field_simp
      dsimp only [ηRecStar]; rw [hC, hcoeffs]
      simp only [awbHeight2_def, localEta2_def, hcφ]; dsimp only [f0]; ring
    set A := ε * (P.R / P.g) * (coriolisParam P.Ω d.φc - f0)
    have hfl_eq : ∀ y : ℝ × ℝ, ησRecStar d ε y =
        awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc y - A * (y.2 - d.φc) * sigmaCoord y.2 :=
      fun y ↦ by dsimp only [ησRecStar, A]; rw [hη_exact y, awbEtaSigma2_def]; ring
    have hpT : pTilde d ε x = ησRecStar d ε x +
        musclRecon2D d.θc d.φc d.dθ d.dφ x (fun k ↦ ησBar d ε k - ησStarBar d ε k) := by
      change (wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) (ησRecStar d ε) (QθRecStar d ε)
        (QφRecStar d ε) (hσBar d ε) (ησBar d ε) (QθBar d ε) (QφBar d ε) 0
        (ησStarBar d ε) (QθStarBar d ε) (QφStarBar d ε)).2.2.2.2.1 x = _
      rw [wbReconstruct_def, wbFluctuations_def]; dsimp only
      rw [musclRecon2D_zero, add_zero, add_comm]
    have hfl_val (k : Fin 5) : ησBar d ε k - ησStarBar d ε k =
        A * ((stencil5 d k).φc - d.φc) * sigmaCoord (stencil5 d k).φc := by
      dsimp only [ησBar, hσBar, ησStarBar, avg5, w0]
      rw [midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq, midpointCellRule_applyOn_eq,
        awbState2_zero, hfl_eq, awbEtaSigma2_def]
      ring
    have hfl0 : ησBar d ε 0 - ησStarBar d ε 0 = 0 := by rw [hfl_val 0, stencil5_zero]; ring
    have hfl2 : ησBar d ε 2 - ησStarBar d ε 2 = 0 := by
      rw [hfl_val 2, stencil5_two, neighborCell_west]; dsimp only; ring
    have hfl3 : ησBar d ε 3 - ησStarBar d ε 3 = 0 := by
      rw [hfl_val 3, stencil5_three, neighborCell_east]; dsimp only; ring
    have hfl1 : ησBar d ε 1 - ησStarBar d ε 1 =
        A * dφ * Real.cos (d.φc + dφ) := by
      rw [hfl_val 1, stencil5_one, neighborCell_north]; dsimp only; rw [hd_dφ, sigmaCoord_def]; ring
    have hfl4 : ησBar d ε 4 - ησStarBar d ε 4 =
        -A * dφ * Real.cos (d.φc - dφ) := by
      rw [hfl_val 4, stencil5_four, neighborCell_south]; dsimp only
      rw [hd_dφ, sigmaCoord_def]; ring
    have hsl : minmodSlope d.dφ (ησBar d ε 4 - ησStarBar d ε 4) (ησBar d ε 0 - ησStarBar d ε 0)
        (ησBar d ε 1 - ησStarBar d ε 1) =
        A * Real.cos (if d.φc = φ0 + dφ then φ0 + 2 * dφ else φ0) := by
      rw [hfl0, hfl1, hfl4, hd_dφ]
      rcases hd_φ with hdN | hdS
      · rw [ite_eq_left hdN, hdN, show φ0 + dφ + dφ = φ0 + 2 * dφ by ring,
          show φ0 + dφ - dφ = φ0 by ring]
        have hA_pos : 0 < A := by
          dsimp only [A]; rw [hdN]; exact mul_pos (by positivity) (sub_pos.mpr hfN_gt)
        exact minmodSlope_ns_north hdφ_pos hA_pos (by
          rw [← sigmaCoord_def]; exact hσ_ns _ ⟨by linarith, by linarith⟩) hcos_N_edge
      · have hne : ¬ (φ0 - dφ = φ0 + dφ) := by linarith
        rw [hdS, ite_eq_right hne, show φ0 - dφ + dφ = φ0 by ring,
          show φ0 - dφ - dφ = φ0 - 2 * dφ by ring]
        have hA_neg : A < 0 := by
          dsimp only [A]; rw [hdS]
          exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hfS_lt)
        exact minmodSlope_ns_south hdφ_pos hA_neg (by
          rw [← sigmaCoord_def]; exact hσ_ns _ ⟨by linarith, by linarith⟩) hcos_S_2lt
    rw [hpT, hfl_eq x, musclRecon2D_def, hsl, hfl0, hfl2, hfl3, minmodSlope_const]
    dsimp only [A]; ring
  have hc_ns := hns_jump (neighborCell c .north) rfl rfl (Or.inl rfl)
  have hs_ns := hns_jump (neighborCell c .south) rfl rfl (Or.inr rfl)
  have hgt0 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < ε := eventually_mem_nhdsWithin
  have hO_within : (fun ε : ℝ ↦
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec c ε) (fun dir ↦ wRec (neighborCell c dir) ε)
        (fun _ ↦ pTilde c ε) (fun dir ↦ pTilde (neighborCell c dir) ε)
        (fun x ↦ ![(wbRec c ε).1 x, (wbRec c ε).2.2.1 x, (wbRec c ε).2.2.2.1 x]) (pTilde c ε)
        (fun x ↦ deriv (fun θ' ↦ pTilde c ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c ε (x.1, φ')) x.2) 0)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun ε ↦ ε ^ 2) :=
    (hbigO.mono nhdsWithin_le_nhds)
  have hO_eq : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec c ε) (fun dir ↦ wRec (neighborCell c dir) ε)
        (fun _ ↦ pTilde c ε) (fun dir ↦ pTilde (neighborCell c dir) ε)
        (fun x ↦ ![(wbRec c ε).1 x, (wbRec c ε).2.2.1 x, (wbRec c ε).2.2.2.1 x]) (pTilde c ε)
        (fun x ↦ deriv (fun θ' ↦ pTilde c ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c ε (x.1, φ')) x.2) 0 = ε * C_pos := by
    filter_upwards [hgt0, hc.filter_mono nhdsWithin_le_nhds,
      hw.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds,
      hc_ns, hs_ns] with ε hε_pos hcc hww hee hnn hss
    have hp_eq_η (d : CartesianCell2D) (x : ℝ × ℝ) : (wbRec d ε).2.1 x = pTilde d ε x := by
      change (wbRec d ε).2.1 x = (wbRec d ε).2.1 x + musclRecon2D d.θc d.φc d.dθ d.dφ x 0
      rw [musclRecon2D_zero, add_zero]
    have hw_eq (d : CartesianCell2D)
        (hd : ∀ x : ℝ × ℝ, (wbRec d ε).2.1 x = awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc x ∧
          (wbRec d ε).2.2.1 x = w0 ε x 1 ∧ (wbRec d ε).2.2.2.1 x = w0 ε x 2 ∧
          pTilde d ε x = awbTildeEtaSigma2 P hi H0 0 ε 1 0 0 0 0 c.θc c.φc x) :
        wRec d ε = w0 ε ∧ pTilde d ε = pTilde c ε := by
      refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩
      · dsimp only [wRec, w0]; rw [(hd x).1, (hd x).2.1, (hd x).2.2.1, awbEtaSigma2_def]
        refine fin3_ext ?_ (awbState2_one P hi ε 1 0 0 0 0 c.θc c.φc x).symm
          (awbState2_two P hi ε 1 0 0 0 0 c.θc c.φc x).symm
        rw [awbState2_zero]; simp only [Matrix.cons_val_zero]; ring
      · dsimp only [pTilde]; exact (hd x).2.2.2.trans (hcc.2.2.2.2.2 x).2.2.2.symm
    have hwc := hw_eq c hcc.2.2.2.2.2
    have hww' := hw_eq (neighborCell c .west) hww.2.2.2.2.2
    have hee' := hw_eq (neighborCell c .east) hee.2.2.2.2.2
    have hη_c : pTilde c ε = awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc := by
      ext x
      exact (hcc.2.2.2.2.2 x).2.2.2.trans (by rw [awbTildeEtaSigma2_def, awbEtaSigma2_def]; ring)
    have hη_diff : ∀ d : CartesianCell2D, ∀ hd2 : ∀ x, wRec d ε x 2 = 0, ∀ x : ℝ × ℝ,
        wRec d ε x 0 - wRec c ε x 0 = pTilde d ε x - pTilde c ε x := by
      intro d _ x; dsimp only [wRec]; simp only [Matrix.cons_val_zero]
      rw [hp_eq_η d x, hp_eq_η c x]; ring
    have hev_edge (dir : NeighborDir) (hdir : dir = .north ∨ dir = .south) :
        let γ := edgeMidpoint c dir
        let dn := neighborCell c dir
        ∀ hσ_pos : 0 < sigmaCoord γ.2,
        ∀ hL0 : 0 < wRec c ε γ 0, ∀ hR0 : 0 < wRec dn ε γ 0,
        ∀ hne : wRec c ε γ 0 ≠ wRec dn ε γ 0,
        ∀ h2L : wRec c ε γ 2 = 0, ∀ h2R : wRec dn ε γ 2 = 0,
        semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) dir γ 0 =
          -(pTilde dn ε γ - pTilde c ε γ) := by
      intro γ dn hσ_pos hL0 hR0 hne h2L h2R
      rw [semidiscreteEdgeIntegrand_def, numericalFlux2D_def]
      have hnf0 : normalFlux (edgeNormal dir).1 (edgeNormal dir).2
          (augState4 (wRec c ε γ) (sigmaCoord γ.2)) 0 = 0 := by
        rcases hdir with rfl | rfl <;>
          simp [normalFlux_zero, edgeNormal_north, edgeNormal_south, hwc.1, w0, awbState2_two,
            awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
      have hnd1 : normalDelta (edgeNormal dir).1 (edgeNormal dir).2 (sigmaCoord γ.2) = 1 := by
        rcases hdir with rfl | rfl <;> simp [normalDelta_def]
      have hnu_rot0 : ∀ v : Fin 3 → ℝ,
          ((rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2
            (sigmaCoord γ.2)))⁻¹ *ᵥ v) 0 = v 0 := fun v ↦ by
        rcases hdir with rfl | rfl
        · have hv : unitNormalNu (edgeNormal .north).1 (edgeNormal .north).2
              (sigmaCoord γ.2) = ![0, 1] := by
            ext i; fin_cases i <;> simp [normalDelta_def]
          rw [hv, rotMatrix_inv_eq_transpose (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1)]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMatrix_def]
        · have hv : unitNormalNu (edgeNormal .south).1 (edgeNormal .south).2
              (sigmaCoord γ.2) = ![0, -1] := by
            ext i; fin_cases i <;> simp [normalDelta_def]
          rw [hv, rotMatrix_inv_eq_transpose (by norm_num : (0 : ℝ) ^ 2 + (-1) ^ 2 = 1)]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotMatrix_def]
      have hU1 : ∀ w : Fin 3 → ℝ, w 2 = 0 →
          (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2
            (sigmaCoord γ.2)) *ᵥ w) 1 = 0 := fun w hw2 ↦ by
        rw [rotMatrix_mulVec_one, hw2]; rcases hdir with rfl | rfl <;> simp
      have hU0 : ∀ w : Fin 3 → ℝ,
          (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2
            (sigmaCoord γ.2)) *ᵥ w) 0 = w 0 := fun w ↦ by
        rw [rotMatrix_mulVec_zero]
      rw [Pi.add_apply, hnf0, zero_add, Pi.smul_apply, smul_eq_mul, hnd1, one_mul,
        fluctuation2D_def, hnu_rot0, fluctuation1D_def]
      set UL := rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2
        (sigmaCoord γ.2)) *ᵥ wRec c ε γ
      set UR := rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2
        (sigmaCoord γ.2)) *ᵥ wRec dn ε γ
      have hUL1 : UL 1 = 0 := hU1 (wRec c ε γ) h2L
      have hUR1 : UR 1 = 0 := hU1 (wRec dn ε γ) h2R
      have hUL0 : UL 0 = wRec c ε γ 0 := hU0 _
      have hUR0 : UR 0 = wRec dn ε γ 0 := hU0 _
      have hru1 : roeU1 UL UR = 0 := by
        have hroe := congrArg (fun v : Fin 3 → ℝ ↦ v 1)
          (roeMatrix1D_mulVec_sub 1 1 UL UR one_ne_zero (hUL0 ▸ hL0) (hUR0 ▸ hR0))
        simp only [roeMatrix1D_mulVec_one, hUL1, hUR1, sub_self, mul_zero, add_zero,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, flux1D_one, pressure1D_one,
          zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add] at hroe
        have hsq : roeU1 UL UR ^ 2 * (UR 0 - UL 0) = 0 := by linarith
        rcases mul_eq_zero.mp hsq with h0 | h0
        · exact sq_eq_zero_iff.mp h0
        · exact absurd (sub_eq_zero.mp h0) (by rw [hUL0, hUR0]; exact hne.symm)
      have hhHalf_pos : 0 < P.g * (UL 0 + UR 0) / (2 * sigmaCoord γ.2) := by
        rw [hUL0, hUR0]; exact div_pos (mul_pos hg_pos (add_pos hL0 hR0)) (by linarith)
      have hQ1 : evalMatrixPoly Pvisc (roeMatrix1D P.g (sigmaCoord γ.2) UL UR) = 1 := by
        dsimp only [Pvisc]; rw [evalMatrixPoly_def, Polynomial.aeval_C]; simp
      rw [hQ1, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, flux1D_zero, hUL1, hUR1,
        sub_zero, pressure1D_zero, mul_zero, add_zero, zero_sub, roePressurePreimage_def,
        Matrix.cons_val_zero, hru1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hdiff_dn : wRec dn ε γ 0 - wRec c ε γ 0 = pTilde dn ε γ - pTilde c ε γ :=
        hη_diff dn (fun x ↦ by rcases hdir with rfl | rfl <;> [exact hnn.1 x; exact hss.1 x]) γ
      rw [mul_div_cancel_right₀ _ hhHalf_pos.ne', hUR0, hUL0, hdiff_dn]
      dsimp only [dn]; ring
    have hγN_σ : 0 < sigmaCoord (edgeMidpoint c .north).2 :=
      hσ_ns _ ⟨by rw [edgeMidpoint_north, φTop_def, hcφ, hdφ_eq]; dsimp only [φ0, dφ]; linarith,
        by rw [edgeMidpoint_north, φTop_def, hcφ, hdφ_eq]; dsimp only [φ0, dφ]; linarith⟩
    have hγS_σ : 0 < sigmaCoord (edgeMidpoint c .south).2 :=
      hσ_ns _ ⟨by rw [edgeMidpoint_south, φBottom_def, hcφ, hdφ_eq]; dsimp only [φ0, dφ]; linarith,
        by rw [edgeMidpoint_south, φBottom_def, hcφ, hdφ_eq]; dsimp only [φ0, dφ]; linarith⟩
    have h2_pos : 0 < awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 φ0 := by
      calc (0 : ℝ) < hi := by norm_num [hi]
        _ = awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc c.θc c.φc := (awbHeight2_center ..).symm
        _ = _ := congr (congrArg (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc) hcθ) hcφ
    have hL0_N : 0 < wRec c ε (edgeMidpoint c .north) 0 := by
      have h1_pos : 0 < awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 (φ0 + dφ) := by
        have hlt := hnn.2.1 0; dsimp only [hσBar, avg5, stencil5_zero, w0] at hlt
        rw [midpointCellRule_applyOn_eq, awbState2_zero, neighborCell_north] at hlt
        dsimp only at hlt; rw [hcθ, hcφ, hdφ_eq] at hlt
        exact (mul_pos_iff_of_pos_right (hσ_ns (φ0 + dφ) ⟨by linarith, by linarith⟩)).mp hlt
      have hmid_h : awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .north).1
          (edgeMidpoint c .north).2 =
          (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 (φ0 + dφ) +
            awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 φ0) / 2 := by
        rw [edgeMidpoint_north, φTop_def, hcθ, hcφ, hdφ_eq, awbHeight2_def, awbHeight2_def,
          awbHeight2_def, localEta2_def, localEta2_def, localEta2_def]; ring
      rw [hwc.1]; dsimp only [w0]; rw [awbState2_zero, hmid_h]
      exact mul_pos (by linarith) hγN_σ
    have hRN_pair : 0 < wRec (neighborCell c .north) ε (edgeMidpoint c .north) 0 ∧
        wRec c ε (edgeMidpoint c .north) 0 ≠
          wRec (neighborCell c .north) ε (edgeMidpoint c .north) 0 := by
      have heq := hnn.2.2 (edgeMidpoint c .north)
      dsimp only at heq
      have hdnφ : (neighborCell c .north).φc = φ0 + dφ := by
        rw [neighborCell_north]; dsimp only; rw [hcφ, hdφ_eq]
      have hpt : pTilde (neighborCell c .north) ε (edgeMidpoint c .north) =
          awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .north) +
            ε * (P.R / P.g) * (fN - f0) * (-dφ / 2) *
              (Real.cos (φ0 + 2 * dφ) - sigmaCoord (φ0 + dφ / 2)) := by
        rw [sub_eq_iff_eq_add.mp heq, hdnφ, ite_eq_left rfl]
        rw [show coriolisParam P.Ω (φ0 + dφ) = fN from rfl, edgeMidpoint_north, φTop_def, hcφ,
          hdφ_eq]; ring_nf
      dsimp only [wRec]
      rw [Matrix.cons_val_zero, hp_eq_η (neighborCell c .north) (edgeMidpoint c .north), hpt,
        awbEtaSigma2_def]
      have hd_eq : (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .north).1
          (edgeMidpoint c .north).2 - H0) * sigmaCoord (edgeMidpoint c .north).2 +
          ε * (P.R / P.g) * (fN - f0) * (-dφ / 2) *
            (Real.cos (φ0 + 2 * dφ) - sigmaCoord (φ0 + dφ / 2)) +
          H0 * sigmaCoord (edgeMidpoint c .north).2 =
          wRec c ε (edgeMidpoint c .north) 0 +
            ε * (P.R / P.g) * (fN - f0) * (dφ / 2) *
              (sigmaCoord (φ0 + dφ / 2) - Real.cos (φ0 + 2 * dφ)) := by
        rw [hwc.1]; dsimp only [w0]; rw [awbState2_zero]; ring
      rw [hd_eq]
      have htr : 0 < ε * (P.R / P.g) * (fN - f0) * (dφ / 2) *
          (sigmaCoord (φ0 + dφ / 2) - Real.cos (φ0 + 2 * dφ)) := by
        rw [sigmaCoord_def]
        exact mul_pos (mul_pos (mul_pos (mul_pos hε_pos (by positivity))
          (sub_pos.mpr hfN_gt)) (by positivity)) (sub_pos.mpr hcos_N_lt)
      exact ⟨by linarith, by linarith⟩
    have hL0_S : 0 < wRec c ε (edgeMidpoint c .south) 0 := by
      have hmid_h : awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .south).1
          (edgeMidpoint c .south).2 =
          (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 (φ0 - dφ) +
            awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 φ0) / 2 := by
        rw [edgeMidpoint_south, φBottom_def, hcθ, hcφ, hdφ_eq, awbHeight2_def, awbHeight2_def,
          awbHeight2_def, localEta2_def, localEta2_def, localEta2_def]; ring
      have h1_pos : 0 < awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc 0 (φ0 - dφ) := by
        have := hss.2.1 0; dsimp only [hσBar, avg5, stencil5_zero, w0] at this
        rw [midpointCellRule_applyOn_eq, awbState2_zero, neighborCell_south] at this
        dsimp only at this; rw [hcθ, hcφ, hdφ_eq] at this
        exact (mul_pos_iff_of_pos_right (hσ_ns (φ0 - dφ) ⟨by linarith, by linarith⟩)).mp this
      rw [hwc.1]; dsimp only [w0]; rw [awbState2_zero, hmid_h]
      exact mul_pos (by linarith) hγS_σ
    have hRS_pair : 0 < wRec (neighborCell c .south) ε (edgeMidpoint c .south) 0 ∧
        wRec c ε (edgeMidpoint c .south) 0 ≠
          wRec (neighborCell c .south) ε (edgeMidpoint c .south) 0 := by
      have heq := hss.2.2 (edgeMidpoint c .south)
      dsimp only at heq
      have hdnφ : (neighborCell c .south).φc = φ0 - dφ := by
        rw [neighborCell_south]; dsimp only; rw [hcφ, hdφ_eq]
      have hne : ¬ (φ0 - dφ = φ0 + dφ) := by linarith
      have hpt : pTilde (neighborCell c .south) ε (edgeMidpoint c .south) =
          awbEtaSigma2 P hi H0 ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .south) +
            ε * (P.R / P.g) * (fS - f0) * (dφ / 2) *
              (Real.cos φ0 - sigmaCoord (φ0 - dφ / 2)) := by
        rw [sub_eq_iff_eq_add.mp heq, hdnφ, ite_eq_right hne]
        rw [show coriolisParam P.Ω (φ0 - dφ) = fS from rfl, edgeMidpoint_south, φBottom_def, hcφ,
          hdφ_eq]; ring_nf
      dsimp only [wRec]
      rw [Matrix.cons_val_zero, hp_eq_η (neighborCell c .south) (edgeMidpoint c .south), hpt,
        awbEtaSigma2_def]
      have hd_eq : (awbHeight2 P hi ε 1 0 0 0 0 c.θc c.φc (edgeMidpoint c .south).1
          (edgeMidpoint c .south).2 - H0) * sigmaCoord (edgeMidpoint c .south).2 +
          ε * (P.R / P.g) * (fS - f0) * (dφ / 2) *
            (Real.cos φ0 - sigmaCoord (φ0 - dφ / 2)) +
          H0 * sigmaCoord (edgeMidpoint c .south).2 =
          wRec c ε (edgeMidpoint c .south) 0 +
            ε * (P.R / P.g) * (f0 - fS) * (dφ / 2) *
              (sigmaCoord (φ0 - dφ / 2) - Real.cos φ0) := by
        rw [hwc.1]; dsimp only [w0]; rw [awbState2_zero]; ring
      rw [hd_eq]
      have htr : 0 < ε * (P.R / P.g) * (f0 - fS) * (dφ / 2) *
          (sigmaCoord (φ0 - dφ / 2) - Real.cos φ0) := by
        rw [sigmaCoord_def]
        exact mul_pos (mul_pos (mul_pos (mul_pos hε_pos (by positivity))
          (sub_pos.mpr hfS_lt)) (by positivity)) (sub_pos.mpr hcos_S_lt)
      exact ⟨by linarith, by linarith⟩
    have h2c : ∀ x : ℝ × ℝ, wRec c ε x 2 = 0 := fun x ↦ by
      rw [hwc.1]; dsimp only [w0]; rw [awbState2_two, awbSigmaVelPhi2_def, localSigmaVelPhi2_def]
      ring
    have heN := hev_edge .north (Or.inl rfl) hγN_σ hL0_N hRN_pair.1 hRN_pair.2 (h2c _) (hnn.1 _)
    have heS := hev_edge .south (Or.inr rfl) hγS_σ hL0_S hRS_pair.1 hRS_pair.2 (h2c _) (hss.1 _)
    have heW : semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .west
          (edgeMidpoint c .west) 0 +
        semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .east
          (edgeMidpoint c .east) 0 = 0 := by
      rw [semidiscreteEdgeIntegrand_def, semidiscreteEdgeIntegrand_def, hwc.1, hww'.1, hee'.1,
        hww'.2, hee'.2, numericalFlux2D_consistent, numericalFlux2D_consistent]
      simp only [normalFlux_zero, edgeNormal_west, edgeNormal_east, augState4_one, augState4_three,
        edgeMidpoint_west, edgeMidpoint_east, w0, awbState2_one, awbHeight2_def,
        localEta2_def, awbVelTheta2_def, localVelTheta2_def]
      ring
    have hjumpN : pTilde (neighborCell c .north) ε (edgeMidpoint c .north) -
        pTilde c ε (edgeMidpoint c .north) =
        ε * (P.R * dφ / (2 * P.g)) * (fN - f0) *
          (Real.cos (φ0 + dφ / 2) - Real.cos (φ0 + 2 * dφ)) := by
      have heq := hnn.2.2 (edgeMidpoint c .north); dsimp only at heq
      have hdnφ : (neighborCell c .north).φc = φ0 + dφ := by
        rw [neighborCell_north]; dsimp only; rw [hcφ, hdφ_eq]
      rw [hη_c, heq, hdnφ, ite_eq_left rfl]
      rw [show coriolisParam P.Ω (φ0 + dφ) = fN from rfl, edgeMidpoint_north, φTop_def, hcφ,
        hdφ_eq, sigmaCoord_def]; ring
    have hjumpS : pTilde (neighborCell c .south) ε (edgeMidpoint c .south) -
        pTilde c ε (edgeMidpoint c .south) =
        ε * (P.R * dφ / (2 * P.g)) * (f0 - fS) *
          (Real.cos (φ0 - dφ / 2) - Real.cos φ0) := by
      have heq := hss.2.2 (edgeMidpoint c .south); dsimp only at heq
      have hdnφ : (neighborCell c .south).φc = φ0 - dφ := by
        rw [neighborCell_south]; dsimp only; rw [hcφ, hdφ_eq]
      have hne : ¬ (φ0 - dφ = φ0 + dφ) := by linarith
      rw [hη_c, heq, hdnφ, ite_eq_right hne]
      rw [show coriolisParam P.Ω (φ0 - dφ) = fS from rfl, edgeMidpoint_south, φBottom_def, hcφ,
        hdφ_eq, sigmaCoord_def]; ring
    rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def]
    simp only [Pi.smul_apply, Pi.add_apply, sum_neighborDir, unitRuleApplyOn_eq_sum,
      Fin.sum_univ_one, midpointRule1D_weights, edgeQuadPoint_midpoint, one_smul,
      CellQuadRule.applyOn_def, midpointCellRule_weights, cellQuadPoint_midpoint,
      semidiscreteVolumeIntegrand_def, dimPressureTheta_zero, dimPressurePhi_zero,
      sourcePhi1_zero, dimSourcePhi2_zero, smul_eq_mul, mul_zero, add_zero]
    rw [heN, heS, edgeLength_north, edgeLength_south, edgeLength_west, edgeLength_east]
    have hwe : c.dφ * semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .west
          (edgeMidpoint c .west) 0 +
        c.dφ * semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .east
          (edgeMidpoint c .east) 0 = 0 := by linear_combination c.dφ * heW
    have hsplit : c.dθ * -(pTilde (neighborCell c .north) ε (edgeMidpoint c .north) -
          pTilde c ε (edgeMidpoint c .north)) +
        c.dφ * semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .west
          (edgeMidpoint c .west) 0 +
        c.dφ * semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
          (fun _ ↦ wRec c ε) (fun dir' ↦ wRec (neighborCell c dir') ε)
          (fun _ ↦ pTilde c ε) (fun dir' ↦ pTilde (neighborCell c dir') ε) .east
          (edgeMidpoint c .east) 0 +
        c.dθ * -(pTilde (neighborCell c .south) ε (edgeMidpoint c .south) -
          pTilde c ε (edgeMidpoint c .south)) =
        -(c.dθ * ((pTilde (neighborCell c .north) ε (edgeMidpoint c .north) -
            pTilde c ε (edgeMidpoint c .north)) +
          (pTilde (neighborCell c .south) ε (edgeMidpoint c .south) -
            pTilde c ε (edgeMidpoint c .south)))) := by linear_combination hwe
    rw [hsplit, hjumpN, hjumpS]; dsimp only [C_pos]; ring
  have hlin : (fun ε : ℝ ↦ ε * C_pos) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun ε ↦ ε ^ 2) :=
    hO_within.congr' hO_eq Filter.EventuallyEq.rfl
  rw [Asymptotics.isBigO_iff] at hlin; obtain ⟨K, hK⟩ := hlin
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hK
  obtain ⟨δ₀, hδ₀, hbound⟩ := hK
  set ε₁ := min (δ₀ / 2) (C_pos / (2 * (|K| + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hb := hbound (by rw [Real.dist_0_eq_abs, abs_of_pos hε₁_pos]
                        exact (min_le_left _ _).trans_lt (by linarith)) hε₁_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hε₁_pos, abs_of_pos hC_pos,
    abs_sq] at hb
  have hK1 : 0 < |K| + 1 := by positivity
  have hdiv : C_pos ≤ (|K| + 1) * ε₁ := by nlinarith [hb, le_abs_self K, sq_nonneg ε₁, hε₁_pos]
  have hε₁_bound : (|K| + 1) * ε₁ ≤ C_pos / 2 := by
    calc (|K| + 1) * ε₁ ≤ (|K| + 1) * (C_pos / (2 * (|K| + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK1.le
      _ = C_pos / 2 := by field_simp [hK1.ne']
  linarith

end Papers.arxiv_2510_16002
