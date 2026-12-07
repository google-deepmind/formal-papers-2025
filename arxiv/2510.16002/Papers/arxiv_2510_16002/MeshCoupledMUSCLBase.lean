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

public import Papers.arxiv_2510_16002.EndToEndMUSCL
public import Papers.arxiv_2510_16002.ThirdOrderAWBRemark

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Four-Edge Mesh-Coupled Second-Order MUSCL Pipeline and Exact-State Bound

This module defines `musclAwb2MeshCoupledRHS` — wiring `musclAwb2WbRec` into
`semidiscreteRHSOrder2` with genuine neighbor-cell reconstructions on all four edges
`neighborCell (cm ε) dir` under mesh-Rossby coupling `meshCoupledCell` (`dθ = cθ * |ε|`,
`dφ = cφ * |ε|`), literal Step 1 `phσ` in `pCell`, and literal Step 5 `.2.2.2.2.1` under
normalized constant atmospheric pressure ($p^a \equiv 0$) — and proves the exact-state
$\mathcal{O}(\epsilon^2)$ bound `awbOrder2_meshCoupled_exact_isBigO`.

## Main declarations

- `musclAwb2MeshCoupledRHS`: End-to-end 4-edge genuine-neighbor mesh-coupled second-order MUSCL
  semidiscrete residual.
- `awbOrder2_meshCoupled_exact_isBigO`: Exact-state $\mathcal{O}(\epsilon^2)$ residual under
  mesh-Rossby coupling.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1, 4.2.2, and 4.2.4 (Theorem 1).
-/

public section

namespace Papers.arxiv_2510_16002

open NumericalAnalysis.FiniteVolume
open scoped Matrix

private lemma fin3_ext'' {u v : Fin 3 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma midpointCellRule_applyOn_eq'' (d : CartesianCell2D) (f : ℝ × ℝ → ℝ) :
    midpointCellRule.applyOn d f = f (d.θc, d.φc) := by
  rw [CellQuadRule.applyOn_def, Fin.sum_univ_one, midpointCellRule_weights,
    cellQuadPoint_midpoint, one_smul]

private lemma neighborCell_center_dist'' (c : CartesianCell2D) (dir : NeighborDir) :
    |(neighborCell c dir).θc - c.θc| ≤ c.dθ ∧ |(neighborCell c dir).φc - c.φc| ≤ c.dφ ∧
      (neighborCell c dir).dθ = c.dθ ∧ (neighborCell c dir).dφ = c.dφ := by
  cases dir <;> simp [c.hdθ.le, c.hdφ.le, abs_of_pos c.hdθ, abs_of_pos c.hdφ]

private lemma awbHeight2_diffAt_theta (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) θ := by
  have heq : (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) =
      fun θ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ - φi) + (ε * u2 / 2) * (φ - φi) ^ 2 - (ε * v0) * (θ' - θi) -
          (ε * v1 / 2) * (θ' - θi) ^ 2 + (ε * u1) * (θ' - θi) * (φ - φi)) := by
    ext θ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

private lemma awbHeight2_diffAt_phi (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ := by
  have heq : (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') =
      fun φ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ' - φi) + (ε * u2 / 2) * (φ' - φi) ^ 2 - (ε * v0) * (θ - θi) -
          (ε * v1 / 2) * (θ - θi) ^ 2 + (ε * u1) * (θ - θi) * (φ' - φi)) := by
    ext φ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

/-! ### 1. End-to-End 4-Edge Mesh-Coupled MUSCL Definition and Exact-State Bound -/

/-- End-to-end 4-edge genuine-neighbor second-order MUSCL semidiscrete residual under mesh-Rossby
coupling `meshCoupledCell` (`dθ = cθ * |ε|`, `dφ = cφ * |ε|`), normalized constant atmospheric
pressure ($p^a \equiv 0$, so literal Step 5 `.2.2.2.2.1` equals $p_{\eta_\sigma}$), literal Step 1
`phσ` in `pCell`, and genuine neighbor-cell MUSCL reconstructions on all four edges
`neighborCell (cm ε) dir`. -/
@[expose] noncomputable def musclAwb2MeshCoupledRHS (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u0 u1 u2 v0 v1 : ℝ) (ε : ℝ) : Fin 3 → ℝ :=
  let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
  let wb := musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
  let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
    ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
  let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
  let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
    ![(wb cm ε).1 x, (wb cm ε).2.2.1 x, (wb cm ε).2.2.2.1 x]
  semidiscreteRHSOrder2 P Pvisc cm (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
    (fun _ ↦ wRec cm) (fun dir ↦ wRec (neighborCell cm dir))
    (fun _ ↦ pTilde cm) (fun dir ↦ pTilde (neighborCell cm dir))
    pCell (pTilde cm) (fun x ↦ deriv (fun θ' ↦ pTilde cm (θ', x.2)) x.1)
    (fun x ↦ deriv (fun φ' ↦ pTilde cm (x.1, φ')) x.2)

theorem musclAwb2MeshCoupledRHS_def (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u0 u1 u2 v0 v1 : ℝ) (ε : ℝ) :
    musclAwb2MeshCoupledRHS P Pvisc θi φi cθ cφ hi H0 hcθ hcφ u0 u1 u2 v0 v1 ε =
      let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
      let wb := musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
      let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
        ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
      let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
      let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
        ![(wb cm ε).1 x, (wb cm ε).2.2.1 x, (wb cm ε).2.2.2.1 x]
      semidiscreteRHSOrder2 P Pvisc cm (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec cm) (fun dir ↦ wRec (neighborCell cm dir))
        (fun _ ↦ pTilde cm) (fun dir ↦ pTilde (neighborCell cm dir))
        pCell (pTilde cm) (fun x ↦ deriv (fun θ' ↦ pTilde cm (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde cm (x.1, φ')) x.2) := rfl

/-- Exact algebraic decomposition of `semidiscreteRHSOrder2` evaluated on the exact second-order
local geostrophic equilibrium `awbState2` and `awbTildeEtaSigma2`. -/
theorem semidiscreteRHSOrder2_awb2_exact_eq (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hσc : sigmaCoord c.φc ≠ 0)
    (hσB : sigmaCoord (φBottom c) ≠ 0) (hσT : sigmaCoord (φTop c) ≠ 0)
    (hi H0 p0a u0 u1 u2 v0 v1 ε : ℝ)
    (hh_dir : ∀ dir : NeighborDir,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        (edgeMidpoint c dir).1 (edgeMidpoint c dir).2 ≠ 0) :
    let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
    let tildeEta := awbTildeEtaSigma2 P hi H0 p0a ε u0 u1 u2 v0 v1 c.θc c.φc
    let h1 : ℝ × ℝ → ℝ := fun x ↦ localEta2 P 0 u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2
    let u1θ : ℝ × ℝ → ℝ := fun x ↦ localVelTheta2 u0 u1 u2 c.θc c.φc x.1 x.2
    let u1φ : ℝ × ℝ → ℝ := fun x ↦ localSigmaVelPhi2 v0 v1 u1 c.θc c.φc x.1 x.2
    let volVec : Fin 3 → ℝ :=
      ![0, -Real.sin c.φc * hi * u0 * v0 / sigmaCoord c.φc, Real.sin c.φc * hi * u0 ^ 2]
    let edgeVec : Fin 3 → ℝ :=
      ![(1 / P.R) * (c.dθ * (h1 (c.θc, φTop c) * u1φ (c.θc, φTop c) -
            h1 (c.θc, φBottom c) * u1φ (c.θc, φBottom c)) +
          c.dφ * (h1 (θRight c, c.φc) * u1θ (θRight c, c.φc) -
            h1 (θLeft c, c.φc) * u1θ (θLeft c, c.φc))),
        (1 / P.R) * (c.dθ * (hi * u1θ (c.θc, φTop c) * u1φ (c.θc, φTop c) -
            hi * u1θ (c.θc, φBottom c) * u1φ (c.θc, φBottom c)) +
          c.dφ * (hi * u1θ (θRight c, c.φc) ^ 2 - hi * u1θ (θLeft c, c.φc) ^ 2)) +
        ε * ((1 / P.R) * (c.dθ * (h1 (c.θc, φTop c) * u1θ (c.θc, φTop c) * u1φ (c.θc, φTop c) -
            h1 (c.θc, φBottom c) * u1θ (c.θc, φBottom c) * u1φ (c.θc, φBottom c)) +
          c.dφ * (h1 (θRight c, c.φc) * u1θ (θRight c, c.φc) ^ 2 -
            h1 (θLeft c, c.φc) * u1θ (θLeft c, c.φc) ^ 2))),
        (1 / P.R) * (c.dθ * (hi * u1φ (c.θc, φTop c) ^ 2 / sigmaCoord (φTop c) -
            hi * u1φ (c.θc, φBottom c) ^ 2 / sigmaCoord (φBottom c)) +
          c.dφ * (hi * u1θ (θRight c, c.φc) * u1φ (θRight c, c.φc) / sigmaCoord c.φc -
            hi * u1θ (θLeft c, c.φc) * u1φ (θLeft c, c.φc) / sigmaCoord c.φc)) +
        ε * ((1 / P.R) * (c.dθ * (h1 (c.θc, φTop c) * u1φ (c.θc, φTop c) ^ 2 /
              sigmaCoord (φTop c) -
            h1 (c.θc, φBottom c) * u1φ (c.θc, φBottom c) ^ 2 / sigmaCoord (φBottom c)) +
          c.dφ * (h1 (θRight c, c.φc) * u1θ (θRight c, c.φc) * u1φ (θRight c, c.φc) /
              sigmaCoord c.φc -
            h1 (θLeft c, c.φc) * u1θ (θLeft c, c.φc) * u1φ (θLeft c, c.φc) /
              sigmaCoord c.φc)))]
    semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ tildeEta) (fun _ ↦ tildeEta) w0 tildeEta
      (fun x ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2) =
      -(ε ^ 2 / cellArea c) • edgeVec - (ε ^ 2 / P.R) • volVec := by
  intro w0 tildeEta h1 u1θ u1φ volVec edgeVec
  have hR : P.R ≠ 0 := P.R_ne_zero
  have hg : P.g ≠ 0 := P.g_ne_zero
  have hA : cellArea c ≠ 0 := (cellArea_pos c).ne'
  have hσ_dir : ∀ dir : NeighborDir, sigmaCoord (edgeMidpoint c dir).2 ≠ 0 := fun dir ↦ by
    cases dir
    · exact hσT
    · exact hσc
    · exact hσc
    · exact hσB
  have hvol_eq : semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      w0 tildeEta (fun x ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2) (c.θc, c.φc) = ε ^ 2 • volVec := by
    set c0 := -H0 + p0a / (P.ρ * P.g)
    set hσ0 : ℝ × ℝ → ℝ := fun x ↦
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 * sigmaCoord x.2
    have ht : tildeEta = fun y ↦ hσ0 y + c0 * sigmaCoord y.2 := by
      ext y; dsimp only [tildeEta, hσ0, c0]; rw [awbTildeEtaSigma2_def]; ring
    have hdθ : (fun x : ℝ × ℝ ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1) =
        fun x ↦ deriv (fun θ' ↦ hσ0 (θ', x.2)) x.1 := by
      ext x
      have hf := ((awbHeight2_diffAt_theta P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2
        ).mul_const (sigmaCoord x.2)).hasDerivAt
      rw [ht]; exact (hf.add_const (c0 * sigmaCoord x.2)).deriv
    have hdφ : (fun x : ℝ × ℝ ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2) =
        fun x ↦ deriv (fun φ' ↦ hσ0 (x.1, φ')) x.2 + c0 * -Real.sin x.2 := by
      ext x
      have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
      have hf := ((awbHeight2_diffAt_phi P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2).mul
        hcos.differentiableAt).hasDerivAt
      rw [ht]; exact (hf.fun_add (hcos.const_mul c0)).deriv
    have hshift : semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        w0 (fun y ↦ hσ0 y + c0 * sigmaCoord y.2)
        (fun x ↦ deriv (fun θ' ↦ hσ0 (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ hσ0 (x.1, φ')) x.2 + c0 * -Real.sin x.2) (c.θc, c.φc) =
        semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2) w0 hσ0
          (fun x ↦ deriv (fun θ' ↦ hσ0 (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ hσ0 (x.1, φ')) x.2) (c.θc, c.φc) := by
      rw [semidiscreteVolumeIntegrand_def, semidiscreteVolumeIntegrand_def]
      refine fin3_ext'' (by simp [dimPressureTheta_zero, dimPressurePhi_zero,
        sourcePhi1_zero, dimSourcePhi2_zero]) ?_ ?_
      · simp [augState4_zero, augState4_three, dimPressureTheta_one, dimPressurePhi_one,
          sourcePhi1_one, dimSourcePhi2_one]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_two,
          dimPressurePhi_two, sourcePhi1_two, dimSourcePhi2_two, augState4_zero, augState4_three]
        field_simp; ring
    rw [hdθ, hdφ, ht, hshift]
    obtain ⟨hid1, hid2, _⟩ :=
      awb2_geostrophic_identities P hi ε u0 u1 u2 v0 v1 c.θc c.φc c.θc c.φc
    have hdθ_c : deriv (fun θ' ↦ hσ0 (θ', c.φc)) c.θc =
        (P.R * coriolisParam P.Ω c.φc / P.g) * (ε * v0) * sigmaCoord c.φc := by
      have hf := (awbHeight2_diffAt_theta P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        c.θc c.φc).hasDerivAt.mul_const (sigmaCoord c.φc)
      have hv : awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc c.θc c.φc = ε * v0 := by
        rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def]; ring
      rw [hv] at hid2
      have hd : deriv (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc θ' c.φc) c.θc =
          (P.R * coriolisParam P.Ω c.φc / P.g) * (ε * v0) := by field_simp; linarith
      dsimp only [hσ0]; rw [hf.deriv, hd]
    have hdφ_c : deriv (fun φ' ↦ hσ0 (c.θc, φ')) c.φc =
        -(P.R * coriolisParam P.Ω c.φc / P.g) * (ε * u0) * sigmaCoord c.φc -
          hi * Real.sin c.φc := by
      have hcos : HasDerivAt sigmaCoord (-Real.sin c.φc) c.φc := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos c.φc
      have hf : HasDerivAt (fun φ' ↦ hσ0 (c.θc, φ')) _ c.φc :=
        ((awbHeight2_diffAt_phi P hi ε u0 u1 u2 v0 v1 c.θc c.φc
          c.θc c.φc).hasDerivAt.mul hcos).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hu : awbVelTheta2 ε u0 u1 u2 c.θc c.φc c.θc c.φc = ε * u0 := by
        rw [awbVelTheta2_def, localVelTheta2_def]; ring
      rw [hu] at hid1
      have hd : deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc c.θc φ') c.φc =
          -(P.R * coriolisParam P.Ω c.φc / P.g) * (ε * u0) := by field_simp; linarith
      rw [hf.deriv, hd, awbHeight2_center]; ring
    rw [semidiscreteVolumeIntegrand_def]; dsimp only [w0, hσ0, volVec]
    rw [hdθ_c, hdφ_c, coriolisParam_def, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_zero,
      dimPressureTheta_one, dimPressureTheta_two, dimPressurePhi_zero, dimPressurePhi_one,
      dimPressurePhi_two, sourcePhi1_zero, sourcePhi1_one, sourcePhi1_two, dimSourcePhi2_zero,
      dimSourcePhi2_one, dimSourcePhi2_two, augState4_zero, augState4_one, augState4_two,
      augState4_three, awbState2_zero, awbState2_one, awbState2_two, awbHeight2_center,
      awbVelTheta2_def, awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by ring, ?_, ?_⟩ <;> (field_simp; ring)
  have hedge_eq : (1 / P.R) • (∑ dir : NeighborDir, edgeLength c dir •
      normalFlux (edgeNormal dir).1 (edgeNormal dir).2
        (augState4 (w0 (edgeMidpoint c dir)) (sigmaCoord (edgeMidpoint c dir).2))) =
      ε ^ 2 • edgeVec := by
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_neighborDir]
      simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
        edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
        edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east, edgeMidpoint_south,
        normalFlux_zero, augState4_one, augState4_two, augState4_three, w0, awbState2_one,
        awbState2_two, zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
      have hw : awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θLeft c) c.φc * sigmaCoord c.φc *
          awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θLeft c) c.φc / sigmaCoord c.φc =
          awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θLeft c) c.φc *
            awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θLeft c) c.φc := by field_simp
      have he : awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θRight c) c.φc * sigmaCoord c.φc *
          awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θRight c) c.φc / sigmaCoord c.φc =
          awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θRight c) c.φc *
            awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θRight c) c.φc := by field_simp
      rw [hw, he]
      dsimp only [edgeVec, h1, u1θ, u1φ]
      simp only [Matrix.cons_val_zero, awbHeight2_eq_add_eps, awbVelTheta2_def,
        awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def,
        φTop_def, φBottom_def, θRight_def, θLeft_def]
      ring
    · rw [sum_neighborDir]
      simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
        edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
        edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east, edgeMidpoint_south,
        normalFlux_one, augState4_zero, augState4_one, augState4_two, augState4_three, w0,
        awbState2_zero, awbState2_one, awbState2_two, zero_mul, one_mul, neg_one_mul, zero_add,
        add_zero]
      have hN := hh_dir .north; have hS := hh_dir .south
      have hW := hh_dir .west; have hE := hh_dir .east
      rw [edgeMidpoint_north] at hN; rw [edgeMidpoint_south] at hS
      rw [edgeMidpoint_west] at hW; rw [edgeMidpoint_east] at hE
      dsimp only [edgeVec, h1, u1θ, u1φ]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, awbHeight2_eq_add_eps,
        awbVelTheta2_def, awbSigmaVelPhi2_def]
      field_simp; ring
    · rw [sum_neighborDir]
      simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
        edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
        edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east, edgeMidpoint_south,
        normalFlux_two, augState4_zero, augState4_one, augState4_two, augState4_three, w0,
        awbState2_zero, awbState2_one, awbState2_two, zero_mul, one_mul, neg_one_mul, zero_add,
        add_zero]
      have hN := hh_dir .north; have hS := hh_dir .south
      have hW := hh_dir .west; have hE := hh_dir .east
      rw [edgeMidpoint_north] at hN; rw [edgeMidpoint_south] at hS
      rw [edgeMidpoint_west] at hW; rw [edgeMidpoint_east] at hE
      dsimp only [edgeVec, h1, u1θ, u1φ]
      simp only [Matrix.cons_val]
      simp_rw [awbHeight2_eq_add_eps, awbVelTheta2_def, awbSigmaVelPhi2_def]
      field_simp; ring
  rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def]
  simp only [unitRuleApplyOn_eq_sum, Fin.sum_univ_one, midpointRule1D_weights,
    edgeQuadPoint_midpoint, one_smul, semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent,
    CellQuadRule.applyOn_def, midpointCellRule_weights, cellQuadPoint_midpoint]
  rw [hvol_eq]
  rw [funext_iff] at hedge_eq ⊢
  intro k
  have hk := hedge_eq k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hk ⊢
  have hsum : (∑ dir : NeighborDir, edgeLength c dir * normalFlux (edgeNormal dir).1
      (edgeNormal dir).2 (augState4 (w0 (edgeMidpoint c dir))
        (sigmaCoord (edgeMidpoint c dir).2)) k) = P.R * (ε ^ 2 * edgeVec k) := by
    rw [← hk]; field_simp [hR]
  rw [hsum]; field_simp [hR, hA]; ring

/-- Mesh-Rossby coupled exact-state second-order asymptotic well-balancing: with
`meshCoupledCell θi φi cθ cφ` (`dθ = cθ * |ε|`, `dφ = cφ * |ε|`), evaluating
`semidiscreteRHSOrder2` on the exact local geostrophic state `w0` and `ησ0` gives
$\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem awbOrder2_meshCoupled_exact_isBigO (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (θi φi cθ cφ : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hσi : sigmaCoord φi ≠ 0)
    (hi H0 p0a u0 u1 u2 v0 v1 : ℝ) (hhi : 0 < hi) :
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
    let w0 := fun ε ↦ awbState2 P hi ε u0 u1 u2 v0 v1 θi φi
    let ησ0 := fun ε ↦ awbTildeEtaSigma2 P hi H0 p0a ε u0 u1 u2 v0 v1 θi φi
    (fun ε : ℝ ↦
      semidiscreteRHSOrder2 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ w0 ε) (fun _ ↦ w0 ε) (fun _ ↦ ησ0 ε) (fun _ ↦ ησ0 ε) (w0 ε) (ησ0 ε)
        (fun x ↦ deriv (fun θ' ↦ ησ0 ε (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ ησ0 ε (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  intro cm w0 ησ0
  have hR_pos : 0 < P.R := P.hR
  have hg_pos : 0 < P.g := P.hg
  have hσi_pos : 0 < |sigmaCoord φi| := abs_pos.mpr hσi
  set rφ := min cφ |sigmaCoord φi|
  have hrφ_pos : 0 < rφ := lt_min hcφ hσi_pos
  have hσ_box : ∀ φ ∈ Set.Icc (φi - rφ / 2) (φi + rφ / 2), sigmaCoord φ ≠ 0 := by
    intro φ ⟨h1, h2⟩
    have hd : |φ - φi| ≤ |sigmaCoord φi| / 2 := by
      have hle : rφ ≤ |sigmaCoord φi| := min_le_right _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hcos : |sigmaCoord φ - sigmaCoord φi| ≤ |sigmaCoord φi| / 2 := by
      rw [sigmaCoord_def, sigmaCoord_def]; exact (Real.abs_cos_sub_cos_le φ φi).trans hd
    intro h0; rw [h0, zero_sub, abs_neg] at hcos; linarith
  set h1 : ℝ × ℝ → ℝ := fun x ↦ localEta2 P 0 u0 u1 u2 v0 v1 θi φi x.1 x.2
  set u1θ : ℝ × ℝ → ℝ := fun x ↦ localVelTheta2 u0 u1 u2 θi φi x.1 x.2
  set u1φ : ℝ × ℝ → ℝ := fun x ↦ localSigmaVelPhi2 v0 v1 u1 θi φi x.1 x.2
  set Mη : ℝ := (P.R * |coriolisParam P.Ω φi| / P.g) *
    (|u0| * (rφ / 2) + (|u2| / 2) * (rφ / 2) ^ 2 + |v0| * (cθ / 2) + (|v1| / 2) * (cθ / 2) ^ 2 +
      |u1| * (cθ / 2) * (rφ / 2))
  have hη_bound : ∀ x : ℝ × ℝ, |x.1 - θi| ≤ cθ / 2 → |x.2 - φi| ≤ rφ / 2 → |h1 x| ≤ Mη := by
    intro x hx1 hx2
    dsimp only [h1]; rw [localEta2_def]
    rw [zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos hg_pos, abs_mul, abs_of_pos hR_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht1 := abs_add_le (u0 * (x.2 - φi) + u2 / 2 * (x.2 - φi) ^ 2 -
      v0 * (x.1 - θi) - v1 / 2 * (x.1 - θi) ^ 2) (u1 * (x.1 - θi) * (x.2 - φi))
    have ht2 := abs_sub (u0 * (x.2 - φi) + u2 / 2 * (x.2 - φi) ^ 2 -
      v0 * (x.1 - θi)) (v1 / 2 * (x.1 - θi) ^ 2)
    have ht3 := abs_sub (u0 * (x.2 - φi) + u2 / 2 * (x.2 - φi) ^ 2) (v0 * (x.1 - θi))
    have ht4 := abs_add_le (u0 * (x.2 - φi)) (u2 / 2 * (x.2 - φi) ^ 2)
    have ha1 : |u0 * (x.2 - φi)| ≤ |u0| * (rφ / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
    have ha2 : |u2 / 2 * (x.2 - φi) ^ 2| ≤ |u2| / 2 * (rφ / 2) ^ 2 := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx2 2) (by positivity)
    have ha3 : |v0 * (x.1 - θi)| ≤ |v0| * (cθ / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
    have ha4 : |v1 / 2 * (x.1 - θi) ^ 2| ≤ |v1| / 2 * (cθ / 2) ^ 2 := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx1 2) (by positivity)
    have ha5 : |u1 * (x.1 - θi) * (x.2 - φi)| ≤ |u1| * (cθ / 2) * (rφ / 2) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)) hx2 (abs_nonneg _)
        (by positivity)
    linarith
  have flip {f : ℝ → ℝ} {a b : ℝ} (hc : ContDiffOn ℝ 1 f (Set.Icc a b)) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y| := by
    by_cases hab : a ≤ b
    · obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
      exact ⟨K, NNReal.coe_nonneg K, fun x hx y hy ↦ by
        simpa [Real.dist_eq] using hK.dist_le_mul x hx y hy⟩
    · exact ⟨0, le_rfl, fun x hx ↦ absurd (hx.1.trans hx.2) hab⟩
  set Iφ := Set.Icc (φi - rφ / 2) (φi + rφ / 2)
  set Iθ := Set.Icc (θi - cθ / 2) (θi + cθ / 2)
  have hcd_h1φ : ContDiffOn ℝ 1 (fun φ ↦ h1 (θi, φ)) Iφ := by
    simp only [h1, localEta2_def]; exact ContDiff.contDiffOn (by fun_prop)
  have hcd_u1φ : ContDiffOn ℝ 1 (fun φ ↦ u1φ (θi, φ)) Iφ := by
    simp only [u1φ, localSigmaVelPhi2_def]; exact ContDiff.contDiffOn (by fun_prop)
  have hcd_u1θφ : ContDiffOn ℝ 1 (fun φ ↦ u1θ (θi, φ)) Iφ := by
    simp only [u1θ, localVelTheta2_def]; exact ContDiff.contDiffOn (by fun_prop)
  have hcd_σ : ContDiffOn ℝ 1 sigmaCoord Iφ := by
    rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
    exact ContDiff.contDiffOn (by fun_prop)
  have hcd_h1θ : ContDiffOn ℝ 1 (fun θ ↦ h1 (θ, φi)) Iθ := by
    simp only [h1, localEta2_def]; exact ContDiff.contDiffOn (by fun_prop)
  have hcd_u1θ : ContDiffOn ℝ 1 (fun θ ↦ u1θ (θ, φi)) Iθ := by
    simp only [u1θ, localVelTheta2_def]; exact ContDiff.contDiffOn (by fun_prop)
  have hcd_u1φθ : ContDiffOn ℝ 1 (fun θ ↦ u1φ (θ, φi)) Iθ := by
    simp only [u1φ, localSigmaVelPhi2_def]; exact ContDiff.contDiffOn (by fun_prop)
  obtain ⟨K0φ, hK0φ, hL0φ⟩ := flip (hcd_h1φ.mul hcd_u1φ)
  obtain ⟨K0θ, hK0θ, hL0θ⟩ := flip (hcd_h1θ.mul hcd_u1θ)
  obtain ⟨K1aφ, hK1aφ, hL1aφ⟩ :=
    flip (((contDiffOn_const (c := hi)).mul hcd_u1θφ).mul hcd_u1φ)
  obtain ⟨K1aθ, hK1aθ, hL1aθ⟩ := flip ((contDiffOn_const (c := hi)).mul (hcd_u1θ.pow 2))
  obtain ⟨K1bφ, hK1bφ, hL1bφ⟩ := flip ((hcd_h1φ.mul hcd_u1θφ).mul hcd_u1φ)
  obtain ⟨K1bθ, hK1bθ, hL1bθ⟩ := flip (hcd_h1θ.mul (hcd_u1θ.pow 2))
  obtain ⟨K2aφ, hK2aφ, hL2aφ⟩ :=
    flip (((contDiffOn_const (c := hi)).mul (hcd_u1φ.pow 2)).div hcd_σ hσ_box)
  obtain ⟨K2aθ, hK2aθ, hL2aθ⟩ :=
    flip ((((contDiffOn_const (c := hi)).mul hcd_u1θ).mul hcd_u1φθ).div
      (contDiffOn_const (c := sigmaCoord φi)) fun _ _ ↦ hσi)
  obtain ⟨K2bφ, hK2bφ, hL2bφ⟩ :=
    flip ((hcd_h1φ.mul (hcd_u1φ.pow 2)).div hcd_σ hσ_box)
  obtain ⟨K2bθ, hK2bθ, hL2bθ⟩ :=
    flip (((hcd_h1θ.mul hcd_u1θ).mul hcd_u1φθ).div
      (contDiffOn_const (c := sigmaCoord φi)) fun _ _ ↦ hσi)
  let volVec : Fin 3 → ℝ :=
    ![0, -Real.sin φi * hi * u0 * v0 / sigmaCoord φi, Real.sin φi * hi * u0 ^ 2]
  let Kedge : ℝ := (1 / P.R) *
    max (K0φ + K0θ) (max (K1aφ + K1aθ + (K1bφ + K1bθ)) (K2aφ + K2aθ + (K2bφ + K2bθ)))
  let Ktot : ℝ := Kedge + (1 / P.R) * ‖volVec‖
  have hKedge_nn : 0 ≤ Kedge := by positivity
  have hKtot_nn : 0 ≤ Ktot := by positivity
  have hMη_nn : 0 ≤ Mη := by positivity
  set δ := min 1 (min (rφ / cφ) (hi / (2 * (Mη + 1))))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨Ktot, Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun ε hε ↦ ?_⟩⟩
  by_cases hε0 : ε = 0
  · subst hε0
    have hcm0 : (cm 0).θc = θi ∧ (cm 0).φc = φi :=
      ⟨meshCoupledCell_θc .., meshCoupledCell_φc ..⟩
    have hw00 : w0 0 = fun x ↦ ![hi * sigmaCoord x.2, 0, 0] := by
      ext x i; fin_cases i <;>
        simp [w0, awbState2_zero, awbState2_one, awbState2_two, awbHeight2_eq_add_eps,
          awbVelTheta2_def, awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def]
    have hη00 : ησ0 0 = fun x ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2 := by
      ext x; dsimp only [ησ0]; rw [awbTildeEtaSigma2_def, awbHeight2_eq_add_eps]; simp
    have hhd : ∀ x : ℝ × ℝ,
        deriv (fun φ' ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord φ') x.2 =
          (hi - H0 + p0a / (P.ρ * P.g)) * (-Real.sin x.2) := fun x ↦ by
      have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
      exact (hcos.const_mul _).deriv
    have hzero : semidiscreteRHSOrder2 P Pvisc (cm 0) (fun x ↦ sigmaCoord x.2)
        (fun x ↦ -Real.sin x.2) (fun _ ↦ w0 0) (fun _ ↦ w0 0) (fun _ ↦ ησ0 0)
        (fun _ ↦ ησ0 0) (w0 0) (ησ0 0)
        (fun x ↦ deriv (fun θ' ↦ ησ0 0 (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ ησ0 0 (x.1, φ')) x.2) = 0 := by
      rw [hw00, hη00, semidiscreteRHSOrder2_def, semidiscreteRHS_def]
      simp only [unitRuleApplyOn_eq_sum, Fin.sum_univ_one, midpointRule1D_weights,
        edgeQuadPoint_midpoint, one_smul, semidiscreteEdgeIntegrand_def,
        numericalFlux2D_consistent, CellQuadRule.applyOn_def, midpointCellRule_weights,
        cellQuadPoint_midpoint]
      have hedge0 : (∑ dir : NeighborDir, edgeLength (cm 0) dir •
          normalFlux (edgeNormal dir).1 (edgeNormal dir).2
            (augState4 ![hi * sigmaCoord (edgeMidpoint (cm 0) dir).2, 0, 0]
              (sigmaCoord (edgeMidpoint (cm 0) dir).2))) = 0 := by
        refine fin3_ext'' ?_ ?_ ?_ <;>
          simp [Finset.sum_apply, normalFlux_zero, normalFlux_one, normalFlux_two,
            augState4_zero, augState4_one, augState4_two, augState4_three]
      have hvol0 : semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun x ↦ ![hi * sigmaCoord x.2, 0, 0])
          (fun x ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
          (fun x ↦ deriv (fun θ' ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2) x.1)
          (fun x ↦ deriv (fun φ' ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord φ') x.2)
          ((cm 0).θc, (cm 0).φc) = 0 := by
        have hd0 : deriv (fun _ : ℝ ↦ (hi - H0 + p0a / (P.ρ * P.g)) * sigmaCoord (cm 0).φc)
            (cm 0).θc = 0 := deriv_const _ _
        have hdp := hhd ((cm 0).θc, (cm 0).φc)
        rw [semidiscreteVolumeIntegrand_def]
        refine fin3_ext'' ?_ ?_ ?_
        · simp [dimPressurePhi_zero, sourcePhi1_zero, dimSourcePhi2_zero]
        · simp [dimPressurePhi_one, sourcePhi1_one, dimSourcePhi2_one, hd0]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_two,
            dimPressurePhi_two, sourcePhi1_two, dimSourcePhi2_two, augState4_zero, augState4_one,
            augState4_three, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
          dsimp only at hdp; rw [hdp]
          have hσ0 : sigmaCoord (cm 0).φc ≠ 0 := hcm0.2 ▸ hσi
          field_simp; ring
      rw [hedge0, hvol0, smul_zero, add_zero, smul_zero]
    rw [hzero, norm_zero, zero_pow two_ne_zero, norm_zero, mul_zero]
  rw [Real.dist_0_eq_abs] at hε
  have hε1 : |ε| ≤ 1 := hε.le.trans (min_le_left _ _)
  have hεrφ : |ε| ≤ rφ / cφ := (hε.le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεh : |ε| < hi / (2 * (Mη + 1)) := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hdφ_le : (cm ε).dφ ≤ rφ := by
    dsimp only [cm]; rw [meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0]
    calc cφ * |ε| ≤ cφ * (rφ / cφ) := mul_le_mul_of_nonneg_left hεrφ hcφ.le
      _ = rφ := mul_div_cancel₀ _ hcφ.ne'
  have hdθ_le : (cm ε).dθ ≤ cθ := by
    dsimp only [cm]; rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0]
    exact mul_le_of_le_one_right hcθ.le hε1
  have hcmθ : (cm ε).θc = θi := meshCoupledCell_θc _ _ _ _ hcθ hcφ ε
  have hcmφ : (cm ε).φc = φi := meshCoupledCell_φc _ _ _ _ hcθ hcφ ε
  have hφT_mem : φTop (cm ε) ∈ Iφ := by
    rw [φTop_def, hcmφ, Set.mem_Icc]
    exact ⟨by linarith [(cm ε).hdφ], by linarith [(cm ε).hdφ]⟩
  have hφB_mem : φBottom (cm ε) ∈ Iφ := by
    rw [φBottom_def, hcmφ, Set.mem_Icc]
    exact ⟨by linarith [(cm ε).hdφ], by linarith [(cm ε).hdφ]⟩
  have hθR_mem : θRight (cm ε) ∈ Iθ := by
    rw [θRight_def, hcmθ, Set.mem_Icc]
    exact ⟨by linarith [(cm ε).hdθ], by linarith [(cm ε).hdθ]⟩
  have hθL_mem : θLeft (cm ε) ∈ Iθ := by
    rw [θLeft_def, hcmθ, Set.mem_Icc]
    exact ⟨by linarith [(cm ε).hdθ], by linarith [(cm ε).hdθ]⟩
  have hh_dir : ∀ dir : NeighborDir,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi
        (edgeMidpoint (cm ε) dir).1 (edgeMidpoint (cm ε) dir).2 ≠ 0 := fun dir ↦ by
    have hx1 : |(edgeMidpoint (cm ε) dir).1 - θi| ≤ cθ / 2 := by
      cases dir
      · simp only [edgeMidpoint_north, hcmθ, sub_self, abs_zero]; positivity
      · simp only [edgeMidpoint_west, θLeft_def, hcmθ, sub_sub_cancel_left, abs_neg,
          abs_div, abs_two, abs_of_pos (cm ε).hdθ]; linarith
      · simp only [edgeMidpoint_east, θRight_def, hcmθ, add_sub_cancel_left,
          abs_div, abs_two, abs_of_pos (cm ε).hdθ]; linarith
      · simp only [edgeMidpoint_south, hcmθ, sub_self, abs_zero]; positivity
    have hx2 : |(edgeMidpoint (cm ε) dir).2 - φi| ≤ rφ / 2 := by
      cases dir
      · simp only [edgeMidpoint_north, φTop_def, hcmφ, add_sub_cancel_left,
          abs_div, abs_two, abs_of_pos (cm ε).hdφ]; linarith
      · simp only [edgeMidpoint_west, hcmφ, sub_self, abs_zero]; positivity
      · simp only [edgeMidpoint_east, hcmφ, sub_self, abs_zero]; positivity
      · simp only [edgeMidpoint_south, φBottom_def, hcmφ, sub_sub_cancel_left, abs_neg,
          abs_div, abs_two, abs_of_pos (cm ε).hdφ]; linarith
    have hb := hη_bound (edgeMidpoint (cm ε) dir) hx1 hx2
    have hεM : |ε| * |h1 (edgeMidpoint (cm ε) dir)| < hi / 2 := by
      calc |ε| * |h1 (edgeMidpoint (cm ε) dir)| ≤ |ε| * Mη :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ ≤ |ε| * (Mη + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (hi / (2 * (Mη + 1))) * (Mη + 1) := mul_lt_mul_of_pos_right hεh (by positivity)
        _ = hi / 2 := by field_simp
    rw [awbHeight2_eq_add_eps]; intro h0
    have hlow : hi ≤ |ε * h1 (edgeMidpoint (cm ε) dir)| := by
      calc hi = -(ε * h1 (edgeMidpoint (cm ε) dir)) := by linarith
        _ ≤ |-(ε * h1 (edgeMidpoint (cm ε) dir))| := le_abs_self _
        _ = |ε * h1 (edgeMidpoint (cm ε) dir)| := abs_neg _
    rw [abs_mul] at hlow; linarith
  have hσB : sigmaCoord (φBottom (cm ε)) ≠ 0 := hσ_box _ hφB_mem
  have hσT : sigmaCoord (φTop (cm ε)) ≠ 0 := hσ_box _ hφT_mem
  have hmain := semidiscreteRHSOrder2_awb2_exact_eq P Pvisc (cm ε)
    (hcmφ ▸ hσi) hσB hσT hi H0 p0a u0 u1 u2 v0 v1 ε (by simpa only [hcmθ, hcmφ] using hh_dir)
  rw [hcmθ, hcmφ] at hmain
  dsimp only [w0, ησ0] at hmain ⊢
  rw [hmain, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hdθ_pos : 0 < (cm ε).dθ := (cm ε).hdθ
  have hdφ_pos : 0 < (cm ε).dφ := (cm ε).hdφ
  have harea_pos : 0 < cellArea (cm ε) := cellArea_pos (cm ε)
  have hφ_dist : |φTop (cm ε) - φBottom (cm ε)| = (cm ε).dφ := by
    rw [φTop_sub_φBottom, abs_of_pos hdφ_pos]
  have hθ_dist : |θRight (cm ε) - θLeft (cm ε)| = (cm ε).dθ := by
    rw [θRight_sub_θLeft, abs_of_pos hdθ_pos]
  let edgeVec : Fin 3 → ℝ :=
    ![(1 / P.R) * ((cm ε).dθ * (h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
          h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
        (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) -
          h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi))),
      (1 / P.R) * ((cm ε).dθ * (hi * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
          hi * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
        (cm ε).dφ * (hi * u1θ (θRight (cm ε), φi) ^ 2 - hi * u1θ (θLeft (cm ε), φi) ^ 2)) +
      ε * ((1 / P.R) * ((cm ε).dθ *
          (h1 (θi, φTop (cm ε)) * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
          h1 (θi, φBottom (cm ε)) * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
        (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) ^ 2 -
          h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) ^ 2))),
      (1 / P.R) * ((cm ε).dθ * (hi * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
          hi * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))) +
        (cm ε).dφ * (hi * u1θ (θRight (cm ε), φi) * u1φ (θRight (cm ε), φi) / sigmaCoord φi -
          hi * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) / sigmaCoord φi)) +
      ε * ((1 / P.R) * ((cm ε).dθ *
          (h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
          h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))) +
        (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) * u1φ (θRight (cm ε), φi) /
            sigmaCoord φi -
          h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) /
            sigmaCoord φi)))]
  change ‖-(ε ^ 2 / cellArea (cm ε)) • edgeVec - (ε ^ 2 / P.R) • volVec‖ ≤ Ktot * ε ^ 2
  have hedge_le : ‖(1 / cellArea (cm ε)) • edgeVec‖ ≤ Kedge := by
    rw [pi_norm_le_iff_of_nonneg hKedge_nn]
    intro k
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr harea_pos)]
    fin_cases k
    · dsimp only [edgeVec]
      have b1 : |h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))| ≤ K0φ * (cm ε).dφ := by
        simpa [φTop_sub_φBottom, abs_of_pos hdφ_pos] using hL0φ _ hφT_mem _ hφB_mem
      have b2 : |h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi)| ≤ K0θ * (cm ε).dθ := by
        simpa [θRight_sub_θLeft, abs_of_pos hdθ_pos] using hL0θ _ hθR_mem _ hθL_mem
      have htri : |1 / P.R * ((cm ε).dθ * (h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
            (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi)))| ≤
          (1 / P.R) * ((K0φ + K0θ) * ((cm ε).dθ * (cm ε).dφ)) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |(cm ε).dθ * _ + (cm ε).dφ * _|
            ≤ (cm ε).dθ * |h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
                  h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))| +
                (cm ε).dφ * |h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) -
                  h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi)| := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos hdθ_pos, abs_of_pos hdφ_pos]
          _ ≤ (cm ε).dθ * (K0φ * (cm ε).dφ) + (cm ε).dφ * (K0θ * (cm ε).dθ) := by gcongr
          _ = (K0φ + K0θ) * ((cm ε).dθ * (cm ε).dφ) := by ring
      calc (1 / cellArea (cm ε)) * _
          ≤ (1 / cellArea (cm ε)) * ((1 / P.R) * ((K0φ + K0θ) * ((cm ε).dθ * (cm ε).dφ))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (1 / P.R) * (K0φ + K0θ) := by rw [cellArea_def]; field_simp
        _ ≤ Kedge := by
            dsimp only [Kedge]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · dsimp only [edgeVec]
      have ba1 : |hi * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            hi * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))| ≤ K1aφ * (cm ε).dφ := by
        simpa [φTop_sub_φBottom, abs_of_pos hdφ_pos] using hL1aφ _ hφT_mem _ hφB_mem
      have ba2 : |hi * u1θ (θRight (cm ε), φi) ^ 2 - hi * u1θ (θLeft (cm ε), φi) ^ 2| ≤
          K1aθ * (cm ε).dθ := by
        simpa [θRight_sub_θLeft, abs_of_pos hdθ_pos] using hL1aθ _ hθR_mem _ hθL_mem
      have bb1 : |h1 (θi, φTop (cm ε)) * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))| ≤
          K1bφ * (cm ε).dφ := by
        simpa [φTop_sub_φBottom, abs_of_pos hdφ_pos] using hL1bφ _ hφT_mem _ hφB_mem
      have bb2 : |h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) ^ 2 -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) ^ 2| ≤ K1bθ * (cm ε).dθ := by
        simpa [θRight_sub_θLeft, abs_of_pos hdθ_pos] using hL1bθ _ hθR_mem _ hθL_mem
      have ha : |1 / P.R * ((cm ε).dθ * (hi * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            hi * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
            (cm ε).dφ * (hi * u1θ (θRight (cm ε), φi) ^ 2 -
            hi * u1θ (θLeft (cm ε), φi) ^ 2))| ≤
          (1 / P.R) * ((K1aφ + K1aθ) * ((cm ε).dθ * (cm ε).dφ)) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |(cm ε).dθ * _ + (cm ε).dφ * _|
            ≤ (cm ε).dθ * _ + (cm ε).dφ * _ := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos hdθ_pos, abs_of_pos hdφ_pos]
          _ ≤ (cm ε).dθ * (K1aφ * (cm ε).dφ) + (cm ε).dφ * (K1aθ * (cm ε).dθ) := by gcongr
          _ = (K1aφ + K1aθ) * ((cm ε).dθ * (cm ε).dφ) := by ring
      have hb : |ε * (1 / P.R * ((cm ε).dθ *
            (h1 (θi, φTop (cm ε)) * u1θ (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1θ (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε))) +
            (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) ^ 2 -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) ^ 2)))| ≤
          (1 / P.R) * ((K1bφ + K1bθ) * ((cm ε).dθ * (cm ε).dφ)) := by
        rw [abs_mul]
        calc |ε| * _ ≤ 1 * ((1 / P.R) * ((K1bφ + K1bθ) * ((cm ε).dθ * (cm ε).dφ))) := by
              refine mul_le_mul hε1 ?_ (abs_nonneg _) zero_le_one
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc |(cm ε).dθ * _ + (cm ε).dφ * _|
                  ≤ (cm ε).dθ * _ + (cm ε).dφ * _ := by
                      refine (abs_add_le _ _).trans ?_
                      rw [abs_mul, abs_mul, abs_of_pos hdθ_pos, abs_of_pos hdφ_pos]
                _ ≤ (cm ε).dθ * (K1bφ * (cm ε).dφ) + (cm ε).dφ * (K1bθ * (cm ε).dθ) := by gcongr
                _ = (K1bφ + K1bθ) * ((cm ε).dθ * (cm ε).dφ) := by ring
          _ = _ := one_mul _
      calc (1 / cellArea (cm ε)) * _
          ≤ (1 / cellArea (cm ε)) * ((1 / P.R) * ((K1aφ + K1aθ) * ((cm ε).dθ * (cm ε).dφ)) +
              (1 / P.R) * ((K1bφ + K1bθ) * ((cm ε).dθ * (cm ε).dφ))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb)) (by positivity)
        _ = (1 / P.R) * (K1aφ + K1aθ + (K1bφ + K1bθ)) := by rw [cellArea_def]; field_simp
        _ ≤ Kedge := by
            dsimp only [Kedge]
            exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
              (by positivity)
    · dsimp only [edgeVec]
      have ba1 : |hi * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
            hi * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))| ≤
          K2aφ * (cm ε).dφ := by
        simpa [φTop_sub_φBottom, abs_of_pos hdφ_pos] using hL2aφ _ hφT_mem _ hφB_mem
      have ba2 : |hi * u1θ (θRight (cm ε), φi) * u1φ (θRight (cm ε), φi) / sigmaCoord φi -
            hi * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) / sigmaCoord φi| ≤
          K2aθ * (cm ε).dθ := by
        simpa [θRight_sub_θLeft, abs_of_pos hdθ_pos] using hL2aθ _ hθR_mem _ hθL_mem
      have bb1 : |h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))| ≤
          K2bφ * (cm ε).dφ := by
        simpa [φTop_sub_φBottom, abs_of_pos hdφ_pos] using hL2bφ _ hφT_mem _ hφB_mem
      have bb2 : |h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) * u1φ (θRight (cm ε), φi) /
              sigmaCoord φi -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) /
              sigmaCoord φi| ≤ K2bθ * (cm ε).dθ := by
        simpa [θRight_sub_θLeft, abs_of_pos hdθ_pos] using hL2bθ _ hθR_mem _ hθL_mem
      have ha : |1 / P.R * ((cm ε).dθ *
            (hi * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
            hi * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))) +
            (cm ε).dφ * (hi * u1θ (θRight (cm ε), φi) * u1φ (θRight (cm ε), φi) / sigmaCoord φi -
            hi * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) / sigmaCoord φi))| ≤
          (1 / P.R) * ((K2aφ + K2aθ) * ((cm ε).dθ * (cm ε).dφ)) := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |(cm ε).dθ * _ + (cm ε).dφ * _|
            ≤ (cm ε).dθ * _ + (cm ε).dφ * _ := by
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_pos hdθ_pos, abs_of_pos hdφ_pos]
          _ ≤ (cm ε).dθ * (K2aφ * (cm ε).dφ) + (cm ε).dφ * (K2aθ * (cm ε).dθ) := by gcongr
          _ = (K2aφ + K2aθ) * ((cm ε).dθ * (cm ε).dφ) := by ring
      have hb : |ε * (1 / P.R * ((cm ε).dθ *
            (h1 (θi, φTop (cm ε)) * u1φ (θi, φTop (cm ε)) ^ 2 / sigmaCoord (φTop (cm ε)) -
            h1 (θi, φBottom (cm ε)) * u1φ (θi, φBottom (cm ε)) ^ 2 / sigmaCoord (φBottom (cm ε))) +
            (cm ε).dφ * (h1 (θRight (cm ε), φi) * u1θ (θRight (cm ε), φi) *
                u1φ (θRight (cm ε), φi) / sigmaCoord φi -
            h1 (θLeft (cm ε), φi) * u1θ (θLeft (cm ε), φi) * u1φ (θLeft (cm ε), φi) /
              sigmaCoord φi)))| ≤
          (1 / P.R) * ((K2bφ + K2bθ) * ((cm ε).dθ * (cm ε).dφ)) := by
        rw [abs_mul]
        calc |ε| * _ ≤ 1 * ((1 / P.R) * ((K2bφ + K2bθ) * ((cm ε).dθ * (cm ε).dφ))) := by
              refine mul_le_mul hε1 ?_ (abs_nonneg _) zero_le_one
              rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc |(cm ε).dθ * _ + (cm ε).dφ * _|
                  ≤ (cm ε).dθ * _ + (cm ε).dφ * _ := by
                      refine (abs_add_le _ _).trans ?_
                      rw [abs_mul, abs_mul, abs_of_pos hdθ_pos, abs_of_pos hdφ_pos]
                _ ≤ (cm ε).dθ * (K2bφ * (cm ε).dφ) + (cm ε).dφ * (K2bθ * (cm ε).dθ) := by gcongr
                _ = (K2bφ + K2bθ) * ((cm ε).dθ * (cm ε).dφ) := by ring
          _ = _ := one_mul _
      calc (1 / cellArea (cm ε)) * _
          ≤ (1 / cellArea (cm ε)) * ((1 / P.R) * ((K2aφ + K2aθ) * ((cm ε).dθ * (cm ε).dφ)) +
              (1 / P.R) * ((K2bφ + K2bθ) * ((cm ε).dθ * (cm ε).dφ))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb)) (by positivity)
        _ = (1 / P.R) * (K2aφ + K2aθ + (K2bφ + K2bθ)) := by rw [cellArea_def]; field_simp
        _ ≤ Kedge := by
            dsimp only [Kedge]
            exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
              (by positivity)
  have hn1 : ‖-(ε ^ 2 / cellArea (cm ε)) • edgeVec‖ =
      ε ^ 2 * ‖(1 / cellArea (cm ε)) • edgeVec‖ := by
    rw [neg_smul, norm_neg, show ε ^ 2 / cellArea (cm ε) = ε ^ 2 * (1 / cellArea (cm ε)) by ring,
      ← smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
  have hn2 : ‖(ε ^ 2 / P.R) • volVec‖ = ε ^ 2 * ((1 / P.R) * ‖volVec‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_mul_one_div, mul_assoc]
  calc ‖-(ε ^ 2 / cellArea (cm ε)) • edgeVec - (ε ^ 2 / P.R) • volVec‖
      ≤ ‖-(ε ^ 2 / cellArea (cm ε)) • edgeVec‖ + ‖(ε ^ 2 / P.R) • volVec‖ := norm_sub_le _ _
    _ = ε ^ 2 * ‖(1 / cellArea (cm ε)) • edgeVec‖ + ε ^ 2 * ((1 / P.R) * ‖volVec‖) := by
          rw [hn1, hn2]
    _ ≤ ε ^ 2 * Kedge + ε ^ 2 * ((1 / P.R) * ‖volVec‖) := by gcongr
    _ = Ktot * ε ^ 2 := by dsimp only [Ktot]; ring

/-- Exact evaluation at `ε = 0` for the 4-edge genuine-neighbor MUSCL pipeline on any cell `c`
whose 4-neighbor 5-cell stencils stay away from the poles. -/
theorem awbOrder2_endToEnd_muscl_meshCoupled_zero_eps_eval (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hhi : 0 < hi) (u0 u1 u2 v0 v1 : ℝ)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - 2 * cφ) (φi + 2 * cφ), sigmaCoord φ ≠ 0) :
    musclAwb2MeshCoupledRHS P Pvisc θi φi cθ cφ hi H0 hcθ hcφ u0 u1 u2 v0 v1 0 = 0 := by
  rw [musclAwb2MeshCoupledRHS_def]
  let c0 : CartesianCell2D := {
    θc := θi, φc := φi, dθ := cθ, dφ := cφ, hdθ := hcθ, hdφ := hcφ }
  have hcm0 : meshCoupledCell θi φi cθ cφ hcθ hcφ 0 = c0 := by
    refine CartesianCell2D.ext (meshCoupledCell_θc _ _ _ _ _ _ 0)
      (meshCoupledCell_φc _ _ _ _ _ _ 0) (ite_eq_left rfl) (ite_eq_left rfl)
  rw [hcm0]
  have hσ_st : ∀ (d : CartesianCell2D),
      (d = c0 ∨ ∃ dir : NeighborDir, d = neighborCell c0 dir) →
      ∀ k : Fin 5, sigmaCoord (stencil5 d k).φc ≠ 0 := by
    intro d hd k
    have hφd : |(stencil5 d k).φc - φi| ≤ 2 * cφ := by
      have h1 : |d.φc - φi| ≤ cφ ∧ d.dφ = cφ := by
        rcases hd with rfl | ⟨dir, rfl⟩
        · exact ⟨by dsimp only [c0]; simp [hcφ.le], rfl⟩
        · have hn := neighborCell_center_dist'' c0 dir; exact ⟨hn.2.1, hn.2.2.2⟩
      have h2 : |(stencil5 d k).φc - d.φc| ≤ d.dφ := by
        fin_cases k <;> simp [abs_of_pos, d.hdφ, d.hdφ.le]
      calc |(stencil5 d k).φc - φi| = |((stencil5 d k).φc - d.φc) + (d.φc - φi)| := by ring_nf
        _ ≤ |(stencil5 d k).φc - d.φc| + |d.φc - φi| := abs_add_le _ _
        _ ≤ d.dφ + cφ := add_le_add h2 h1.1
        _ = 2 * cφ := by rw [h1.2]; ring
    exact hσ0 _ (Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hφd).1],
      by linarith [(abs_le.mp hφd).2]⟩)
  have hσc : sigmaCoord c0.φc ≠ 0 := by simpa using hσ_st c0 (Or.inl rfl) 0
  have hσB : sigmaCoord (φBottom c0) ≠ 0 :=
    hσ0 _ (Set.mem_Icc.mpr ⟨by rw [φBottom_def]; simp [c0]; linarith [hcφ],
      by rw [φBottom_def]; simp [c0]; linarith [hcφ]⟩)
  have hσT : sigmaCoord (φTop c0) ≠ 0 :=
    hσ0 _ (Set.mem_Icc.mpr ⟨by rw [φTop_def]; simp [c0]; linarith [hcφ],
      by rw [φTop_def]; simp [c0]; linarith [hcφ]⟩)
  have hrec0 (d : CartesianCell2D) (hd : d = c0 ∨ ∃ dir : NeighborDir, d = neighborCell c0 dir) :
      let wb := musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 d 0
      (∀ x : ℝ × ℝ,
        wb.2.1 x + H0 * sigmaCoord x.2 = hi * sigmaCoord x.2 ∧
        wb.2.2.1 x = 0 ∧ wb.2.2.2.1 x = 0 ∧
        wb.2.2.2.2.1 x = (hi - H0) * sigmaCoord x.2) ∧
      wb.1 (d.θc, d.φc) = hi * sigmaCoord d.φc := by
    let avg5 : Fin 5 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ midpointCellRule.applyOn (stencil5 d k) f
    let w0 := awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi
    let hσBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 x 0)
    let ησBar : Fin 5 → ℝ := fun k ↦ hσBar k - avg5 k (fun x ↦ H0 * sigmaCoord x.2)
    let QθBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 x 1)
    let QφBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ w0 x 2)
    let uθBar : Fin 5 → ℝ := fun k ↦ QθBar k / hσBar k
    let σuφBar : Fin 5 → ℝ := fun k ↦ avg5 k (fun x ↦ sigmaCoord x.2) * (QφBar k / hσBar k)
    have hw0_eq : ∀ y : ℝ × ℝ, w0 y 0 = hi * sigmaCoord y.2 ∧ w0 y 1 = 0 ∧ w0 y 2 = 0 := by
      intro y; dsimp only [w0]
      simp [awbState2_zero, awbState2_one, awbState2_two, awbHeight2_eq_add_eps, awbVelTheta2_def,
        awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def]
    have hu0 : ∀ k, uθBar k = 0 := fun k ↦ by
      simp only [uθBar, QθBar, avg5, midpointCellRule_applyOn_eq'']
      rw [(hw0_eq _).2.1, zero_div]
    have hv0 : ∀ k, σuφBar k = 0 := fun k ↦ by
      simp only [σuφBar, QφBar, avg5, midpointCellRule_applyOn_eq'']
      rw [(hw0_eq _).2.2, zero_div, mul_zero]
    have hcoeffs0 : localCoeffs2 d.dθ d.dφ uθBar σuφBar = (0, 0, 0, 0, 0) := by
      rw [localCoeffs2_def]; simp [hu0, hv0]
    have hC0 : localC2 (ησBar 0) d.φc = hi - H0 := by
      have hσ00 : sigmaCoord d.φc ≠ 0 := by simpa using hσ_st d hd 0
      dsimp only [ησBar, hσBar, avg5]
      rw [localC2_def, midpointCellRule_applyOn_eq'', midpointCellRule_applyOn_eq'', stencil5_zero,
        (hw0_eq _).1]
      field_simp
    have hη_eq : ∀ y : ℝ × ℝ,
        localEta2 P (localC2 (ησBar 0) d.φc) (localCoeffs2 d.dθ d.dφ uθBar σuφBar).1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.2 d.θc d.φc y.1 y.2 = hi - H0 := by
      intro y; rw [hC0, hcoeffs0, localEta2_def]; ring
    have hQθ_eq : (fun x : ℝ × ℝ ↦
        ((localEta2 P (localC2 (ησBar 0) d.φc) (localCoeffs2 d.dθ d.dφ uθBar σuφBar).1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.2 d.θc d.φc x.1 x.2 + H0) *
          sigmaCoord x.2) *
        localVelTheta2 (localCoeffs2 d.dθ d.dφ uθBar σuφBar).1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.1 d.θc d.φc x.1 x.2) = 0 := by
      ext y; simp [hcoeffs0, localVelTheta2_def]
    have hQφ_eq : (fun x : ℝ × ℝ ↦
        (localEta2 P (localC2 (ησBar 0) d.φc) (localCoeffs2 d.dθ d.dφ uθBar σuφBar).1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.2 d.θc d.φc x.1 x.2 + H0) *
        localSigmaVelPhi2 (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.2
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1 d.θc d.φc x.1 x.2) = 0 := by
      ext y; simp [hcoeffs0, localSigmaVelPhi2_def]
    have hησ_eq : (fun x : ℝ × ℝ ↦
        localEta2 P (localC2 (ησBar 0) d.φc) (localCoeffs2 d.dθ d.dφ uθBar σuφBar).1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.1
          (localCoeffs2 d.dθ d.dφ uθBar σuφBar).2.2.2.2 d.θc d.φc x.1 x.2 *
          sigmaCoord x.2) = fun x ↦ (hi - H0) * sigmaCoord x.2 := by
      ext y; rw [hη_eq y]
    have hησ_bar : ησBar = fun k ↦ avg5 k (fun x ↦ (hi - H0) * sigmaCoord x.2) := by
      ext k; dsimp only [ησBar, hσBar, avg5]
      rw [midpointCellRule_applyOn_eq'', midpointCellRule_applyOn_eq'',
        midpointCellRule_applyOn_eq'', (hw0_eq _).1]; ring
    have hQθ_bar : QθBar = 0 := by
      ext k; dsimp only [QθBar, avg5]; rw [midpointCellRule_applyOn_eq'', (hw0_eq _).2.1]; rfl
    have hQφ_bar : QφBar = 0 := by
      ext k; dsimp only [QφBar, avg5]; rw [midpointCellRule_applyOn_eq'', (hw0_eq _).2.2]; rfl
    have h0_avg : (fun k ↦ avg5 k (0 : ℝ × ℝ → ℝ)) = 0 := by
      ext k; dsimp only [avg5]; rw [midpointCellRule_applyOn_eq'']; rfl
    have hwb_eq : musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 d 0 =
        wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
          (fun x ↦ (hi - H0) * sigmaCoord x.2) 0 0 hσBar ησBar 0 0 0 ησBar 0 0 := by
      rw [musclAwb2WbRec_def]; dsimp only
      rw [hησ_eq, hQθ_eq, hQφ_eq, h0_avg, ← hησ_bar]
      have h1 : (fun k ↦ midpointCellRule.applyOn (stencil5 d k)
          (fun x ↦ awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi x 1)) = 0 := hQθ_bar
      have h2 : (fun k ↦ midpointCellRule.applyOn (stencil5 d k)
          (fun x ↦ awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi x 2)) = 0 := hQφ_bar
      have h3 : (fun k ↦ midpointCellRule.applyOn (stencil5 d k)
            (fun x ↦ awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi x 0) -
          midpointCellRule.applyOn (stencil5 d k) (fun x ↦ H0 * sigmaCoord x.2)) = ησBar := rfl
      rw [h1, h2, h3]
    have hst := wbReconstruct_eq_star_of_zero_fluct (musclRecon2D d.θc d.φc d.dθ d.dφ)
      (musclRecon2D_zero d.θc d.φc d.dθ d.dφ) (fun x ↦ (hi - H0) * sigmaCoord x.2) 0 0 hσBar 0
      ησBar 0 0
    refine ⟨fun x ↦ ?_, ?_⟩
    · simp only [hwb_eq]
      have h21 := (hst x).1
      have h221 := (hst x).2.1
      have h2221 := (hst x).2.2
      have h5 : (wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ)
          (fun x ↦ (hi - H0) * sigmaCoord x.2) 0 0 hσBar ησBar 0 0 0 ησBar 0 0).2.2.2.2.1 x =
          (hi - H0) * sigmaCoord x.2 := by
        simp [wbReconstruct_def, wbFluctuations_self]
      refine ⟨by rw [h21]; ring, h221, h2221, h5⟩
    · simp [hwb_eq, wbReconstruct_def, musclRecon2D_def, hσBar, avg5, stencil5_zero,
        CellQuadRule.applyOn_def, cellQuadPoint_def, (hw0_eq _).1]
  have hrc := hrec0 c0 (Or.inl rfl)
  have hr_dir : ∀ dir : NeighborDir,
      (∀ x : ℝ × ℝ, (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
          (neighborCell c0 dir) 0).2.1 x + H0 * sigmaCoord x.2 = hi * sigmaCoord x.2 ∧
        (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
          (neighborCell c0 dir) 0).2.2.1 x = 0 ∧
        (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
          (neighborCell c0 dir) 0).2.2.2.1 x = 0 ∧
        (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1
          (neighborCell c0 dir) 0).2.2.2.2.1 x = (hi - H0) * sigmaCoord x.2) :=
    fun dir ↦ (hrec0 (neighborCell c0 dir) (Or.inr ⟨dir, rfl⟩)).1
  have hmain := semidiscreteRHSOrder2_awb2_exact_eq P Pvisc c0 hσc hσB hσT
    hi H0 0 u0 u1 u2 v0 v1 0 (fun dir ↦ by
      rw [awbHeight2_eq_add_eps, zero_mul, add_zero]; exact hhi.ne')
  dsimp only at hmain
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, zero_smul,
    sub_zero] at hmain
  refine Eq.trans ?_ hmain
  have hw0_eq : awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi = fun x ↦ ![hi * sigmaCoord x.2, 0, 0] := by
    ext x i; fin_cases i <;>
      simp [awbState2_zero, awbState2_one, awbState2_two, awbHeight2_eq_add_eps, awbVelTheta2_def,
        awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def]
  have hη0_eq : awbTildeEtaSigma2 P hi H0 0 0 u0 u1 u2 v0 v1 θi φi =
      fun x ↦ (hi - H0) * sigmaCoord x.2 := by
    ext x; rw [awbTildeEtaSigma2_def, awbHeight2_eq_add_eps]; simp
  rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def, semidiscreteRHSOrder2_def,
    semidiscreteRHS_def]
  simp only [unitRuleApplyOn_eq_sum, Fin.sum_univ_one, midpointRule1D_weights,
    edgeQuadPoint_midpoint, one_smul, CellQuadRule.applyOn_def, midpointCellRule_weights,
    cellQuadPoint_midpoint, semidiscreteVolumeIntegrand_def, c0]
  have hw_c : (fun x ↦ ![(musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.1 x +
        H0 * sigmaCoord x.2,
      (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.2.1 x,
      (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.2.2.1 x]) =
      awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi := by
    rw [hw0_eq]; exact funext fun x ↦ fin3_ext'' (hrc.1 x).1 (hrc.1 x).2.1 (hrc.1 x).2.2.1
  have hw_n : (fun dir x ↦
      ![(musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 (neighborCell c0 dir) 0).2.1 x +
          H0 * sigmaCoord x.2,
        (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 (neighborCell c0 dir) 0).2.2.1 x,
        (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 (neighborCell c0 dir) 0).2.2.2.1 x]) =
      fun _ ↦ awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi := by
    rw [hw0_eq]; exact funext fun dir ↦ funext fun x ↦
      fin3_ext'' (hr_dir dir x).1 (hr_dir dir x).2.1 (hr_dir dir x).2.2.1
  have hp_c : (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.2.2.2.1 =
      awbTildeEtaSigma2 P hi H0 0 0 u0 u1 u2 v0 v1 θi φi := by
    rw [hη0_eq]; exact funext fun x ↦ (hrc.1 x).2.2.2
  have hp_n : (fun dir ↦
      (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 (neighborCell c0 dir) 0).2.2.2.2.1) =
      fun _ ↦ awbTildeEtaSigma2 P hi H0 0 0 u0 u1 u2 v0 v1 θi φi := by
    rw [hη0_eq]; exact funext fun dir ↦ funext fun x ↦ (hr_dir dir x).2.2.2
  have hpc_pt : ![(musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).1 (θi, φi),
      (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.2.1 (θi, φi),
      (musclAwb2WbRec P θi φi hi H0 u0 u1 u2 v0 v1 c0 0).2.2.2.1 (θi, φi)] =
      awbState2 P hi 0 u0 u1 u2 v0 v1 θi φi (θi, φi) := by
    rw [hw0_eq]
    exact fin3_ext'' hrc.2 (hrc.1 (θi, φi)).2.1 (hrc.1 (θi, φi)).2.2.1
  dsimp only [c0] at hw_c hw_n hp_c hp_n hpc_pt
  rw [hw_c, hw_n, hp_c, hp_n, hpc_pt]

end Papers.arxiv_2510_16002
