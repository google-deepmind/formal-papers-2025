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

public import Papers.arxiv_2510_16002.CWENOWellBalancedCell
public import Papers.arxiv_2510_16002.ThirdOrderPerturbation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# End-to-End Third-Order CWENO Asymptotic Well-Balancing

This module wires the full third-order CWENO reconstruction pipeline from Sections 4.2.1 and 4.2.3
of `arXiv:2510.16002v1` (`cwenoAwb3WbRec` from `CWENOWellBalancedBase`) into the unmodified
third-order finite-volume scheme `semidiscreteRHSOrder3` under mesh-Rossby coupling
(`meshCoupledCell`):

- `awbOrder3_endToEnd_cweno_zero_eps`: exact evaluation at $\epsilon = 0$, showing zero
  semidiscrete residual with literal Step 1 `phσ` and Step 5 `pTilde`.
- `awbOrder3_endToEnd_cweno_meshCoupled_isBigO_within`: end-to-end $\mathcal{O}(\epsilon^2)$
  asymptotic well-balancing on `nhdsWithin 0 {0}ᶜ` with genuine neighbor reconstructions on
  all four cell edges `neighborCell (cm ε) dir`, literal Step 1 `Pcell`, and literal Step 5
  `.2.2.2.2.1`.
- `awbOrder3_endToEnd_cweno_meshCoupled_isBigO`: full `nhds 0` end-to-end statement under
  `∀ φ ∈ Set.Icc (φi - 3 * cφ) (φi + 3 * cφ), sigmaCoord φ ≠ 0`.
- `awbOrder3_cweno_earth_midlat_witness`: joint intended-domain Earth mid-latitude witness.

## Source correspondence

- `review1_ex_article.tex`: Sections 4.2.1, 4.2.3, and 4.2.4 (Remark 2, lines 877--881).

## Source notes

See `Papers/arxiv_2510_16002/README.md` (`## Formalization Notes`) for the third-order constant
C, Remark 2 fixed-mesh Coriolis residual, and literal Step 1/5 notes.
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

private lemma neighborCell_center_dist (c : CartesianCell2D) (dir : NeighborDir) :
    |(neighborCell c dir).θc - c.θc| ≤ c.dθ ∧ |(neighborCell c dir).φc - c.φc| ≤ c.dφ ∧
      (neighborCell c dir).dθ = c.dθ ∧ (neighborCell c dir).dφ = c.dφ := by
  have hdθ : 0 < c.dθ := c.hdθ
  have hdφ : 0 < c.dφ := c.hdφ
  cases dir
  · exact ⟨by simp [hdθ.le], by simp [abs_of_pos hdφ], rfl, rfl⟩
  · exact ⟨by simp [abs_of_pos hdθ], by simp [hdφ.le], rfl, rfl⟩
  · exact ⟨by simp [abs_of_pos hdθ], by simp [hdφ.le], rfl, rfl⟩
  · exact ⟨by simp [hdθ.le], by simp [abs_of_pos hdφ], rfl, rfl⟩

private lemma gauss2_edgeQuadPoint_dist (c : CartesianCell2D) (dir : NeighborDir) (l : Fin 2) :
    let γ := edgeQuadPoint c dir gauss2Rule1D l
    |γ.1 - c.θc| ≤ 2 * c.dθ ∧ |γ.2 - c.φc| ≤ 2 * c.dφ ∧
      |γ.1 - (neighborCell c dir).θc| ≤ 2 * (neighborCell c dir).dθ ∧
      |γ.2 - (neighborCell c dir).φc| ≤ 2 * (neighborCell c dir).dφ := by
  intro γ
  have hdθ : 0 < c.dθ := c.hdθ
  have hdφ : 0 < c.dφ := c.hdφ
  have hs12 : (1 : ℝ) / Real.sqrt 12 ≤ 1 / 2 := by
    have hs : (2 : ℝ) ≤ Real.sqrt 12 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have hs_abs : |gauss2Rule1D.nodes l - 1 / 2| ≤ 1 / 2 := by
    fin_cases l
    · change |gauss2Rule1D.nodes 0 - 1 / 2| ≤ 1 / 2
      rw [gauss2Rule1D_nodes_zero_sub_half, abs_neg, abs_of_pos (by positivity)]
      exact hs12
    · change |gauss2Rule1D.nodes 1 - 1 / 2| ≤ 1 / 2
      rw [gauss2Rule1D_nodes_one_sub_half, abs_of_pos (by positivity)]
      exact hs12
  have hmem_c : γ ∈ cellSet c := by
    dsimp only [γ]; rw [edgeQuadPoint_def]
    rcases abs_le.mp hs_abs with ⟨h1, h2⟩
    exact edgePoint_mem_cellSet c dir (by linarith) (by linarith)
  have hmem_nb : γ ∈ cellSet (neighborCell c dir) := by
    dsimp only [γ]; rw [edgeQuadPoint_def, ← neighborCell_edgePoint c dir]
    rcases abs_le.mp hs_abs with ⟨h1, h2⟩
    exact edgePoint_mem_cellSet (neighborCell c dir) dir.opposite (by linarith) (by linarith)
  rw [mem_cellSet_iff, θLeft_def, θRight_def, φBottom_def, φTop_def] at hmem_c hmem_nb
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith [(neighborCell c dir).hdθ], by linarith [(neighborCell c dir).hdθ]⟩,
    abs_le.mpr ⟨by linarith [(neighborCell c dir).hdφ], by linarith [(neighborCell c dir).hdφ]⟩⟩

private lemma cwenoCoeffs2D_zero (εWeno τ θi φi dθ dφ : ℝ) :
    cwenoCoeffs2D εWeno τ θi φi dθ dφ 0 = 0 := by
  ext j
  rw [cwenoCoeffs2D_def, cwenoRecon_def, wenoZBlend_def]
  simp only [cwenoOptCoeffs2D_zero, cwenoDirCoeffs2D_zero]
  have hcent : cwenoCentral cwenoWeights2D 0 (0 : Fin 4 → Fin 6 → ℝ) = 0 :=
    cwenoCentral_const sum_cwenoWeights2D cwenoWeights2D_zero_ne 0
  have hst : cwenoStencils cwenoWeights2D 0 (0 : Fin 4 → Fin 6 → ℝ) = 0 := by
    ext k i
    refine Fin.cases ?_ (fun _ ↦ rfl) k
    simp [hcent]
  rw [hst]
  simp

private lemma sigmaCoord_pos_of_Icc {φi R : ℝ} (hσi : 0 < sigmaCoord φi)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - R) (φi + R), sigmaCoord φ ≠ 0)
    (hR : 0 ≤ R) :
    ∀ φ ∈ Set.Icc (φi - R) (φi + R), 0 < sigmaCoord φ := by
  intro φ hφ
  rcases lt_trichotomy 0 (sigmaCoord φ) with hpos | hzero | hneg
  · exact hpos
  · exact absurd hzero.symm (hσ0 φ hφ)
  · exfalso
    have hivt : (0 : ℝ) ∈ sigmaCoord '' Set.Icc (min φ φi) (max φ φi) := by
      rcases le_total φ φi with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        exact intermediate_value_Icc hle (by
          rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
          exact Real.continuous_cos.continuousOn) ⟨hneg.le, hσi.le⟩
      · rw [min_eq_right hle, max_eq_left hle]
        exact intermediate_value_Icc' hle (by
          rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
          exact Real.continuous_cos.continuousOn) ⟨hneg.le, hσi.le⟩
    obtain ⟨ψ, hψ_mem, hψ0⟩ := hivt
    have hψ_box : ψ ∈ Set.Icc (φi - R) (φi + R) := by
      rw [Set.mem_Icc] at hφ hψ_mem ⊢
      have hlo : φi - R ≤ min φ φi := le_min hφ.1 (by linarith)
      have hhi : max φ φi ≤ φi + R := max_le hφ.2 (by linarith)
      exact ⟨hlo.trans hψ_mem.1, hψ_mem.2.trans hhi⟩
    exact hσ0 ψ hψ_box hψ0

/-! ### 1. Exact Evaluation of End-to-End 3rd-Order CWENO Pipeline at `ε = 0` -/

/-- End-to-end third-order CWENO semidiscrete residual parameterized by an arbitrary
null-divergence projection `proj` (`IsDivFreeProjection3`) wired into `cwenoAwb3WbRecWith` and
`semidiscreteRHSOrder3` under mesh-Rossby coupling `meshCoupledCell` (`dθ = cθ * |ε|`,
`dφ = cφ * |ε|`), normalized constant atmospheric pressure ($p^a \equiv 0$), literal Step 1 `phσ`
in `pCell`, and genuine neighbor-cell CWENO reconstructions on all four edges
`neighborCell (cm ε) dir`. -/
@[expose] noncomputable def cwenoAwb3RHSWith
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u v : Fin 6 → ℝ) (ε : ℝ) : Fin 3 → ℝ :=
  let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
  let wb := cwenoAwb3WbRecWith proj P εWeno θi φi cm.dθ cm.dφ hi H0 u v
  let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
    ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
  let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
  let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
    ![(wb cm ε).1 x, (wb cm ε).2.2.1 x, (wb cm ε).2.2.2.1 x]
  semidiscreteRHSOrder3 P Pvisc cm (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
    (fun _ ↦ wRec cm) (fun dir ↦ wRec (neighborCell cm dir))
    (fun _ ↦ pTilde cm) (fun dir ↦ pTilde (neighborCell cm dir))
    pCell (pTilde cm) (fun x ↦ deriv (fun θ' ↦ pTilde cm (θ', x.2)) x.1)
    (fun x ↦ deriv (fun φ' ↦ pTilde cm (x.1, φ')) x.2)

theorem cwenoAwb3RHSWith_def
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u v : Fin 6 → ℝ) (ε : ℝ) :
    cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v ε =
      let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
      let wb := cwenoAwb3WbRecWith proj P εWeno θi φi cm.dθ cm.dφ hi H0 u v
      let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
        ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
      let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
      let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
        ![(wb cm ε).1 x, (wb cm ε).2.2.1 x, (wb cm ε).2.2.2.1 x]
      semidiscreteRHSOrder3 P Pvisc cm (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec cm) (fun dir ↦ wRec (neighborCell cm dir))
        (fun _ ↦ pTilde cm) (fun dir ↦ pTilde (neighborCell cm dir))
        pCell (pTilde cm) (fun x ↦ deriv (fun θ' ↦ pTilde cm (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde cm (x.1, φ')) x.2) := rfl

/-- End-to-end third-order CWENO semidiscrete residual obtained by wiring the full 9-cell CWENO
well-balanced reconstruction `cwenoAwb3WbRec` into `semidiscreteRHSOrder3` under mesh-Rossby
coupling `meshCoupledCell` (`dθ = cθ * |ε|`, `dφ = cφ * |ε|`), normalized constant atmospheric
pressure ($p^a \equiv 0$, so literal Step 5 `.2.2.2.2.1` equals $p_{\eta_\sigma}$), literal Step 1
`phσ` in `pCell`, and genuine neighbor-cell CWENO reconstructions on all four edges
`neighborCell (cm ε) dir`. -/
@[expose] noncomputable def cwenoAwb3RHS (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u v : Fin 6 → ℝ) (ε : ℝ) : Fin 3 → ℝ :=
  cwenoAwb3RHSWith cwenoDivFreeCoeffs3 P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v ε

theorem cwenoAwb3RHS_def (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (u v : Fin 6 → ℝ) (ε : ℝ) :
    cwenoAwb3RHS P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v ε =
      let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
      let wb := cwenoAwb3WbRec P εWeno θi φi cm.dθ cm.dφ hi H0 u v
      let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
        ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
      let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
      let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
        ![(wb cm ε).1 x, (wb cm ε).2.2.1 x, (wb cm ε).2.2.2.1 x]
      semidiscreteRHSOrder3 P Pvisc cm (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ wRec cm) (fun dir ↦ wRec (neighborCell cm dir))
        (fun _ ↦ pTilde cm) (fun dir ↦ pTilde (neighborCell cm dir))
        pCell (pTilde cm) (fun x ↦ deriv (fun θ' ↦ pTilde cm (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde cm (x.1, φ')) x.2) := rfl

/-- At $\epsilon = 0$, for any null-divergence projection `proj` satisfying `IsDivFreeProjection3`,
the full 9-cell third-order CWENO well-balanced pipeline (`cwenoAwb3WbRecWith proj`) recovers zero
velocities, zero fluctuations, $(p_{\eta_\sigma}, p_{Q_\theta}, p_{Q_\varphi},
p_{\widetilde{\eta_\sigma}}) = ((h_i - H_0)\sigma, 0, 0, (h_i - H_0)\sigma)$, and exact zero
semidiscrete residual `semidiscreteRHSOrder3 = 0` over any cell `c` whose center and four
neighbor stencils have positive $\sigma = \cos\varphi$ at all $2 \times 2$ Gauss nodes. -/
theorem awbOrder3_endToEnd_cweno_zero_eps_eval_of_proj
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ) (_hhi : 0 < hi) (u v : Fin 6 → ℝ)
    (c : CartesianCell2D)
    (hσ_pos : ∀ (d : CartesianCell2D),
      (d = c ∨ ∃ dir : NeighborDir, d = neighborCell c dir) →
      ∀ (k : Fin 9) (l : Fin 4),
        0 < sigmaCoord (cellQuadPoint (stencil9 d k) gauss2x2CellRule l).2) :
    let wbRec := cwenoAwb3WbRecWith proj P εWeno θ0 φ0 dθ0 dφ0 hi H0 u v
    let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(wbRec d 0).2.1 x + H0 * sigmaCoord x.2, (wbRec d 0).2.2.1 x, (wbRec d 0).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wbRec d 0).2.2.2.2.1
    let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(wbRec c 0).1 x, (wbRec c 0).2.2.1 x, (wbRec c 0).2.2.2.1 x]
    (∀ d, (d = c ∨ ∃ dir : NeighborDir, d = neighborCell c dir) → ∀ x : ℝ × ℝ,
      (wbRec d 0).2.1 x = (hi - H0) * sigmaCoord x.2 ∧
      (wbRec d 0).2.2.1 x = 0 ∧ (wbRec d 0).2.2.2.1 x = 0 ∧
      pTilde d x = (hi - H0) * sigmaCoord x.2 ∧
      wRec d x = ![hi * sigmaCoord x.2, 0, 0]) ∧
    semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec c) (fun dir ↦ wRec (neighborCell c dir))
      (fun _ ↦ pTilde c) (fun dir ↦ pTilde (neighborCell c dir))
      pCell (pTilde c) (fun x ↦ deriv (fun θ' ↦ pTilde c (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde c (x.1, φ')) x.2) = 0 := by
  intro wbRec wRec pTilde pCell
  have hcell_eval : ∀ (d : CartesianCell2D),
      (d = c ∨ ∃ dir : NeighborDir, d = neighborCell c dir) → ∀ x : ℝ × ℝ,
      (wbRec d 0).2.1 x = (hi - H0) * sigmaCoord x.2 ∧
      (wbRec d 0).2.2.1 x = 0 ∧ (wbRec d 0).2.2.2.1 x = 0 ∧
      pTilde d x = (hi - H0) * sigmaCoord x.2 ∧
      wRec d x = ![hi * sigmaCoord x.2, 0, 0] := by
    intro d hd
    let avg9 : Fin 9 → (ℝ × ℝ → ℝ) → ℝ := fun k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
    let w0 := awbState3 P hi 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3)
      θ0 φ0 dθ0 dφ0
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
    have hQθ0 : QθBar = 0 := funext fun k ↦ by
      dsimp only [QθBar, avg9, w0]
      simp only [awbState3_zero_eps, Matrix.cons_val_one, Matrix.cons_val_zero,
        CellQuadRule.applyOn_def, smul_zero, Finset.sum_const_zero]; rfl
    have hQφ0 : QφBar = 0 := funext fun k ↦ by
      dsimp only [QφBar, avg9, w0]
      simp only [awbState3_zero_eps, Matrix.cons_val, CellQuadRule.applyOn_def, smul_zero,
        Finset.sum_const_zero]; rfl
    have huθ0 : uθBar = 0 := funext fun k ↦ by dsimp only [uθBar]; rw [hQθ0]; simp
    have hσuφ0 : σuφBar = 0 := funext fun k ↦ by dsimp only [σuφBar]; rw [hQφ0]; simp
    have hu'0 : u' = 0 := by dsimp only [u']; rw [huθ0]; exact cwenoCoeffs2D_zero _ _ _ _ _ _
    have hv'0 : v' = 0 := by dsimp only [v']; rw [hσuφ0]; exact cwenoCoeffs2D_zero _ _ _ _ _ _
    have huv0 : proj 0 0 = (0, 0) := hproj.zero_eq
    have huR0 : uR = 0 := by dsimp only [uR, uv]; rw [hu'0, hv'0, huv0]
    have hvR0 : vR = 0 := by dsimp only [vR, uv]; rw [hu'0, hv'0, huv0]
    have hσ0_pos : 0 < σBar 0 := by
      dsimp only [σBar, avg9]; rw [CellQuadRule.applyOn_def]
      exact Finset.sum_pos (fun l _ ↦ by
        rw [gauss2x2CellRule_weights, smul_eq_mul]
        exact mul_pos (by norm_num) (hσ_pos d hd 0 l)) Finset.univ_nonempty
    have hσ0_ne : σBar 0 ≠ 0 := hσ0_pos.ne'
    have hησ_eq : ησBar = fun k ↦ (hi - H0) * σBar k := funext fun k ↦ by
      dsimp only [ησBar, hσBar, σBar, avg9, w0]
      have h1 : (fun x : ℝ × ℝ ↦ awbState3 P hi 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) θ0 φ0 dθ0 dφ0 x 0) = fun x ↦ hi * sigmaCoord x.2 := by
        ext x; rw [awbState3_zero_eps]; rfl
      rw [h1, gauss2x2_applyOn_const_mul, gauss2x2_applyOn_const_mul]; ring
    have hC_eq : CStar = hi - H0 := by
      dsimp only [CStar]; rw [hησ_eq, huR0, hvR0, localC3_def]
      simp [hσ0_ne]
    have hη_eq : ηRecStar = fun _ ↦ hi - H0 := funext fun x ↦ by
      dsimp only [ηRecStar]; rw [hC_eq, huR0, hvR0, localEta3_def]
      simp
    have hησR_eq : ησRecStar = fun x ↦ (hi - H0) * sigmaCoord x.2 := funext fun x ↦ by
      dsimp only [ησRecStar]; rw [hη_eq]
    have hQθR_eq : QθRecStar = 0 := funext fun x ↦ by
      dsimp only [QθRecStar]; rw [huR0, localVelTheta3_def]; simp
    have hQφR_eq : QφRecStar = 0 := funext fun x ↦ by
      dsimp only [QφRecStar]; rw [huR0, hvR0, localSigmaVelPhi3_def]; simp
    have hησS_eq : (fun k ↦ avg9 k ησRecStar) = ησBar := funext fun k ↦ by
      rw [hησ_eq, hησR_eq]; dsimp only [avg9, σBar]; rw [gauss2x2_applyOn_const_mul]
    have hQθS_eq : (fun k ↦ avg9 k QθRecStar) = QθBar := funext fun k ↦ by
      rw [hQθ0, hQθR_eq]; dsimp only [avg9]; simp [CellQuadRule.applyOn_def]
    have hQφS_eq : (fun k ↦ avg9 k QφRecStar) = QφBar := funext fun k ↦ by
      rw [hQφ0, hQφR_eq]; dsimp only [avg9]; simp [CellQuadRule.applyOn_def]
    have hwb_zero := wbReconstruct_eq_star_of_zero_fluct
      (fun x data ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ data))
        d.θc d.φc d.dθ d.dφ x data)
      (fun x ↦ cwenoRecon2D_zero _ _ _ _ _ _ x) ησRecStar QθRecStar QφRecStar hσBar 0 ησBar
      QθBar QφBar
    intro x
    have hw_match : wbRec d 0 = wbReconstruct
        (fun x data ↦ cwenoRecon2D εWeno (wenoZTau (cwenoSmoothness2D d.θc d.φc d.dθ d.dφ data))
          d.θc d.φc d.dθ d.dφ x data)
        ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
        ησBar QθBar QφBar := by
      dsimp only [wbRec]
      rw [cwenoAwb3WbRecWith_def]
      change wbReconstruct _ ησRecStar QθRecStar QφRecStar hσBar ησBar QθBar QφBar 0
          (fun k ↦ avg9 k ησRecStar) (fun k ↦ avg9 k QθRecStar) (fun k ↦ avg9 k QφRecStar) = _
      rw [hησS_eq, hQθS_eq, hQφS_eq]
    have hstar := hwb_zero x
    have h21 : (wbRec d 0).2.1 x = (hi - H0) * sigmaCoord x.2 := by
      rw [hw_match]; exact hstar.1.trans (congrFun hησR_eq x)
    have h221 : (wbRec d 0).2.2.1 x = 0 := by
      rw [hw_match]; exact hstar.2.1.trans (congrFun hQθR_eq x)
    have h2221 : (wbRec d 0).2.2.2.1 x = 0 := by
      rw [hw_match]; exact hstar.2.2.trans (congrFun hQφR_eq x)
    have hpT : pTilde d x = (hi - H0) * sigmaCoord x.2 := by
      dsimp only [pTilde]; rw [hw_match, wbReconstruct_def, wbFluctuations_self]
      dsimp only
      simp only [cwenoRecon2D_zero, zero_add, add_zero]
      exact congrFun hησR_eq x
    have hw_eq : wRec d x = ![hi * sigmaCoord x.2, 0, 0] := by
      dsimp only [wRec]; rw [h21, h221, h2221]; refine fin3_ext ?_ rfl rfl
      simp only [Matrix.cons_val_zero]; ring
    exact ⟨h21, h221, h2221, hpT, hw_eq⟩
  refine ⟨hcell_eval, ?_⟩
  have hpc : ∀ x, pTilde c x = (hi - H0) * sigmaCoord x.2 :=
    fun x ↦ (hcell_eval c (Or.inl rfl) x).2.2.2.1
  have hpn : ∀ dir x, pTilde (neighborCell c dir) x = (hi - H0) * sigmaCoord x.2 :=
    fun dir x ↦ (hcell_eval (neighborCell c dir) (Or.inr ⟨dir, rfl⟩) x).2.2.2.1
  have hwc : ∀ x, wRec c x = ![hi * sigmaCoord x.2, 0, 0] :=
    fun x ↦ (hcell_eval c (Or.inl rfl) x).2.2.2.2
  have hwn : ∀ dir x, wRec (neighborCell c dir) x = ![hi * sigmaCoord x.2, 0, 0] :=
    fun dir x ↦ (hcell_eval (neighborCell c dir) (Or.inr ⟨dir, rfl⟩) x).2.2.2.2
  have hpcell : ∀ x, pCell x = ![(wbRec c 0).1 x, 0, 0] := fun x ↦ by
    dsimp only [pCell]; rw [(hcell_eval c (Or.inl rfl) x).2.1, (hcell_eval c (Or.inl rfl) x).2.2.1]
  have hedge (dir : NeighborDir) (γ : ℝ × ℝ) :
      semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
        (fun _ ↦ wRec c) (fun dir' ↦ wRec (neighborCell c dir'))
        (fun _ ↦ pTilde c) (fun dir' ↦ pTilde (neighborCell c dir')) dir γ = 0 := by
    rw [semidiscreteEdgeIntegrand_def, hwc γ, hwn dir γ, hpc γ, hpn dir γ,
      numericalFlux2D_consistent]
    refine fin3_ext ?_ ?_ ?_ <;> simp [normalFlux_zero, normalFlux_one, normalFlux_two]
  have hdθ : ∀ x : ℝ × ℝ, deriv (fun θ' ↦ pTilde c (θ', x.2)) x.1 = 0 := fun x ↦ by
    rw [show (fun θ' ↦ pTilde c (θ', x.2)) = fun _ ↦ (hi - H0) * sigmaCoord x.2 from
      funext fun θ' ↦ hpc (θ', x.2), deriv_const]
  have hdφ : ∀ x : ℝ × ℝ, deriv (fun φ' ↦ pTilde c (x.1, φ')) x.2 =
      -(hi - H0) * Real.sin x.2 := fun x ↦ by
    rw [show (fun φ' ↦ pTilde c (x.1, φ')) = fun φ' ↦ (hi - H0) * sigmaCoord φ' from
      funext fun φ' ↦ hpc (x.1, φ')]
    have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
    rw [(hcos.const_mul (hi - H0)).deriv]; ring
  have hvol (l : Fin 4) :
      semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2) pCell
        (pTilde c) (fun x ↦ deriv (fun θ' ↦ pTilde c (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ pTilde c (x.1, φ')) x.2)
        (cellQuadPoint c gauss2x2CellRule l) = 0 := by
    set x := cellQuadPoint c gauss2x2CellRule l
    have hσ_ne : sigmaCoord x.2 ≠ 0 := by
      have hpos := hσ_pos c (Or.inl rfl) 0 l
      rw [stencil9_zero] at hpos
      exact hpos.ne'
    rw [semidiscreteVolumeIntegrand_def, hpcell, hdθ x, hdφ x, hpc x]
    refine fin3_ext ?_ ?_ ?_
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_zero,
        dimPressurePhi_zero, sourcePhi1_zero, dimSourcePhi2_zero, mul_zero, add_zero]; rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_one,
        dimPressurePhi_one, sourcePhi1_one, dimSourcePhi2_one, augState4_one, augState4_two,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, zero_div, add_zero]; rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_two,
        dimPressurePhi_two, sourcePhi1_two, dimSourcePhi2_two, augState4_zero, augState4_one,
        augState4_three, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, sub_zero,
        zero_add]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, neg_zero, zero_div, zero_add]
      change -(hi - H0) * Real.sin x.2 * (P.g * (wbRec c 0).1 x / sigmaCoord x.2) +
          -Real.sin x.2 * (-(P.g * (wbRec c 0).1 x * ((hi - H0) * sigmaCoord x.2)) /
            sigmaCoord x.2 ^ 2) = 0
      field_simp [hσ_ne]; ring
  rw [semidiscreteRHSOrder3_def, semidiscreteRHS_def]
  simp only [unitRuleApplyOn_eq_sum, CellQuadRule.applyOn_def, hedge, hvol, smul_zero,
    Finset.sum_const_zero, add_zero]

/-- Canonical orthogonal $\ell^2$-projection specialization (`cwenoDivFreeCoeffs3`) of
`awbOrder3_endToEnd_cweno_zero_eps_eval_of_proj`. -/
theorem awbOrder3_endToEnd_cweno_zero_eps_eval (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θ0 φ0 dθ0 dφ0 hi H0 : ℝ) (hhi : 0 < hi) (u v : Fin 6 → ℝ)
    (c : CartesianCell2D)
    (hσ_pos : ∀ (d : CartesianCell2D),
      (d = c ∨ ∃ dir : NeighborDir, d = neighborCell c dir) →
      ∀ (k : Fin 9) (l : Fin 4),
        0 < sigmaCoord (cellQuadPoint (stencil9 d k) gauss2x2CellRule l).2) :
    let wbRec := cwenoAwb3WbRec P εWeno θ0 φ0 dθ0 dφ0 hi H0 u v
    let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(wbRec d 0).2.1 x + H0 * sigmaCoord x.2, (wbRec d 0).2.2.1 x, (wbRec d 0).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wbRec d 0).2.2.2.2.1
    let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(wbRec c 0).1 x, (wbRec c 0).2.2.1 x, (wbRec c 0).2.2.2.1 x]
    (∀ d, (d = c ∨ ∃ dir : NeighborDir, d = neighborCell c dir) → ∀ x : ℝ × ℝ,
      (wbRec d 0).2.1 x = (hi - H0) * sigmaCoord x.2 ∧
      (wbRec d 0).2.2.1 x = 0 ∧ (wbRec d 0).2.2.2.1 x = 0 ∧
      pTilde d x = (hi - H0) * sigmaCoord x.2 ∧
      wRec d x = ![hi * sigmaCoord x.2, 0, 0]) ∧
    semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec c) (fun dir ↦ wRec (neighborCell c dir))
      (fun _ ↦ pTilde c) (fun dir ↦ pTilde (neighborCell c dir))
      pCell (pTilde c) (fun x ↦ deriv (fun θ' ↦ pTilde c (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde c (x.1, φ')) x.2) = 0 :=
  awbOrder3_endToEnd_cweno_zero_eps_eval_of_proj cwenoDivFreeCoeffs3
    cwenoDivFreeCoeffs3_isDivFreeProjection3 P Pvisc εWeno θ0 φ0 dθ0 dφ0 hi H0 hhi u v c hσ_pos

/-! ### 2. End-to-End 3rd-Order CWENO Mesh-Coupled Asymptotic Well-Balancing -/

private lemma awb3_etaSigma0_deriv_bounds (P : SphericalParams)
    (θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hhi : 0 < hi)
    (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) (ε : ℝ) (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1)
    (y : ℝ × ℝ)
    (hy1 : |y.1 - θi| ≤ 3 * (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dθ)
    (hy2 : |y.2 - φi| ≤ 3 * (meshCoupledCell θi φi cθ cφ hcθ hcφ ε).dφ) :
    let C0 := max cθ cφ
    let Mu := ∑ j : Fin 6, (|u j| + |v j|)
    let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
    let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
    let Mref := (P.R * (2 * |P.Ω|) / P.g) * Mv + (hi + Mη + |H0|)
    let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ ε
    let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ
    let ησ0 := awbEtaSigma3 P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ
    |w0 y 0| ≤ hi + Mη + |H0| ∧ |ησ0 y| ≤ hi + Mη + |H0| ∧
      |deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1| ≤ Mref ∧
      |deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2| ≤ Mref := by
  intro C0 Mu Mv Mη Mref cm w0 ησ0
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hR := P.hR; have hg := P.hg
  have hvb := localVel3_box_bounds u v hdiv C0 hC0.le
  have hMv : 0 ≤ Mv := hvb.2.1
  have hηb := localEta3_zero_box_bound P u v hdiv C0 hC0.le
  have hMη : 0 ≤ Mη := hηb.1
  set r : ℝ := |ε|
  have hr : 0 < r := abs_pos.mpr hε0
  have hdθ_cm : cm.dθ = cθ * r := meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hdφ_cm : cm.dφ = cφ * r := meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0
  have hcmθHi : cm.dθ ≤ C0 * r := by
    rw [hdθ_cm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hcmφHi : cm.dφ ≤ C0 * r := by
    rw [hdφ_cm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
  have hbox_uv := (hvb.2.2.2 cm r hr hε1 hcmθHi hcmφHi).2 y hy1 hy2
  have hbox_η := hηb.2 cm r hr hε1 hcmθHi hcmφHi y hy1 hy2
  set hStar : ℝ × ℝ → ℝ := fun z ↦
    awbHeight3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ z.1 z.2
  have hh_bnd : |hStar y| ≤ hi + Mη := by
    dsimp only [hStar]; rw [awbHeight3_eq_add_mul]
    have h1 : |ε * localEta3 P 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ y.1 y.2| ≤ Mη := by
      rw [abs_mul]
      calc r * |_| ≤ 1 * (Mη * 1) := mul_le_mul hε1
            (hbox_η.trans (mul_le_mul_of_nonneg_left hε1 hMη)) (abs_nonneg _) zero_le_one
        _ = Mη := by ring
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hhi]; linarith)
  have hσ1 : |sigmaCoord y.2| ≤ 1 := by rw [sigmaCoord_def]; exact Real.abs_cos_le_one _
  have hw0_bnd : |w0 y 0| ≤ hi + Mη + |H0| := by
    dsimp only [w0]; rw [awbState3_zero, abs_mul]
    calc |hStar y| * |sigmaCoord y.2| ≤ (hi + Mη) * 1 :=
          mul_le_mul hh_bnd hσ1 (abs_nonneg _) (by linarith [hhi, hMη])
      _ ≤ hi + Mη + |H0| := by linarith [abs_nonneg H0]
  have hησ_bnd : |ησ0 y| ≤ hi + Mη + |H0| := by
    dsimp only [ησ0]; rw [awbEtaSigma3_def, abs_mul]
    have hs1 : |hStar y - H0| ≤ hi + Mη + |H0| := (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul hs1 hσ1 (abs_nonneg _) (by linarith [hhi, hMη, abs_nonneg H0])).trans_eq
      (mul_one _)
  have hf_le : |coriolisParam P.Ω φi| ≤ 2 * |P.Ω| := by
    rw [coriolisParam_def, abs_mul, abs_mul, Nat.abs_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φi) (by positivity)).trans_eq
      (mul_one _)
  have hvel_u : |awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2| ≤
      Mv := by
    rw [awbVelTheta3_def, abs_mul]
    exact (mul_le_mul hε1 hbox_uv.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hvel_v : |awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3)
      θi φi cm.dθ cm.dφ y.1 y.2| ≤ Mv := by
    rw [awbSigmaVelPhi3_def, abs_mul]
    exact (mul_le_mul hε1 hbox_uv.2.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hgr := awb3_geostrophic_relations P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (v 0) (v 1) (v 3) θi φi cm.dθ cm.dφ
  have hdθ_bnd : |deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1| ≤ Mref := by
    have hh_diff : DifferentiableAt ℝ (fun θ' ↦ hStar (θ', y.2) - H0) y.1 := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have h1 : deriv (fun θ' ↦ ησ0 (θ', y.2)) y.1 =
        deriv (fun θ' ↦ hStar (θ', y.2) - H0) y.1 * sigmaCoord y.2 := by
      have hs : (fun θ' ↦ ησ0 (θ', y.2)) = fun θ' ↦ (hStar (θ', y.2) - H0) * sigmaCoord y.2 :=
        funext fun θ' ↦ awbEtaSigma3_def ..
      rw [hs]; exact (hh_diff.hasDerivAt.mul_const (sigmaCoord y.2)).deriv
    have h2 : deriv (fun θ' ↦ hStar (θ', y.2) - H0) y.1 =
        (P.R * coriolisParam P.Ω φi / P.g) *
          awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ y.1 y.2 := by
      rw [deriv_sub_const H0]
      have hg1 := hgr.2.1 y.1 y.2; field_simp [hg.ne']; linarith [hg1]
    rw [h1, h2, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
    have b1 : P.R * |coriolisParam P.Ω φi| / P.g *
        |awbSigmaVelPhi3 ε (v 0) (v 1) (u 1) (v 3) (u 5) (u 3) θi φi cm.dθ cm.dφ y.1 y.2| *
        |sigmaCoord y.2| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv := by
      calc _ ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * 1 := by gcongr
        _ = (P.R * (2 * |P.Ω|) / P.g) * Mv := mul_one _
    exact b1.trans (by dsimp only [Mref]; linarith [hhi, hMη, abs_nonneg H0])
  have hdφ_bnd : |deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2| ≤ Mref := by
    have hh_diff : DifferentiableAt ℝ (fun φ' ↦ hStar (y.1, φ') - H0) y.2 := by
      dsimp only [hStar]; simp only [awbHeight3_def, localEta3_def]; fun_prop
    have hcos : HasDerivAt sigmaCoord (-Real.sin y.2) y.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos y.2
    have h1 : deriv (fun φ' ↦ ησ0 (y.1, φ')) y.2 =
        deriv (fun φ' ↦ hStar (y.1, φ') - H0) y.2 * sigmaCoord y.2 +
          (hStar y - H0) * (-Real.sin y.2) := by
      have hs : (fun φ' ↦ ησ0 (y.1, φ')) = fun φ' ↦ (hStar (y.1, φ') - H0) * sigmaCoord φ' :=
        funext fun φ' ↦ awbEtaSigma3_def ..
      rw [hs]; exact (hh_diff.hasDerivAt.fun_mul hcos).deriv
    have h2 : deriv (fun φ' ↦ hStar (y.1, φ') - H0) y.2 =
        -(P.R * coriolisParam P.Ω φi / P.g) *
          awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2 := by
      rw [deriv_sub_const H0]
      have hg2 := hgr.2.2.1 y.1 y.2; field_simp [hg.ne']; linarith [hg2]
    rw [h1, h2]
    have t1 : |-(P.R * coriolisParam P.Ω φi / P.g) *
          awbVelTheta3 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) θi φi cm.dθ cm.dφ y.1 y.2 *
          sigmaCoord y.2| ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv := by
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos hR, abs_of_pos hg]
      calc _ ≤ (P.R * (2 * |P.Ω|) / P.g) * Mv * 1 := by gcongr
        _ = (P.R * (2 * |P.Ω|) / P.g) * Mv := mul_one _
    have t2 : |(hStar y - H0) * (-Real.sin y.2)| ≤ hi + Mη + |H0| := by
      rw [abs_mul, abs_neg]
      calc |hStar y - H0| * |Real.sin y.2| ≤ (hi + Mη + |H0|) * 1 :=
            mul_le_mul ((abs_sub _ _).trans (by linarith)) (Real.abs_sin_le_one _)
              (abs_nonneg _) (by linarith [hhi, hMη, abs_nonneg H0])
        _ = hi + Mη + |H0| := mul_one _
    exact (abs_add_le _ _).trans (by dsimp only [Mref]; linarith)
  exact ⟨hw0_bnd, hησ_bnd, hdθ_bnd, hdφ_bnd⟩

private lemma lower_depth_of_pert {a b c hMin Cval r3 : ℝ}
    (h1 : 2 * hMin ≤ a) (h2 : |b - a| ≤ Cval * r3) (h3 : Cval * r3 ≤ hMin)
    (hc : c = hMin) :
    c ≤ b := by
  have hb := (abs_le.mp h2).1
  linarith only [h1, hb, h3, hc]

private lemma cwenoAwb3RHS_within_isBigO
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hεWeno : 0 < εWeno) (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ)
    (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) := by
  let cm := meshCoupledCell θi φi cθ cφ hcθ hcφ
  obtain ⟨δ, Cval, Cgrad, Cmom, hδ, hCval, hCgrad, hCmom, hcell⟩ :=
    cwenoAwb3_cell_approx_of_proj proj hproj P εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi hσi u v
      hdiv
  let C0 := max cθ cφ
  let Mu := ∑ j : Fin 6, (|u j| + |v j|)
  let Mv := Mu * (1 + 6 * C0 + 27 * C0 ^ 2)
  let Mη := (P.R * (2 * |P.Ω|) / P.g) * Mv * (6 * C0)
  let Mref := (P.R * (2 * |P.Ω|) / P.g) * Mv + (hi + Mη + |H0|)
  have hC0 : 0 < C0 := hcθ.trans_le (le_max_left _ _)
  have hMv : 0 ≤ Mv := (localVel3_box_bounds u v hdiv C0 hC0.le).2.1
  have hMη : 0 ≤ Mη := (localEta3_zero_box_bound P u v hdiv C0 hC0.le).1
  have hMref : 0 ≤ Mref := by have := P.hR; have := P.hg; positivity
  let σMin : ℝ := sigmaCoord φi / 2
  let σMax : ℝ := 1
  have hσMin : 0 < σMin := by dsimp only [σMin]; positivity
  have hσMax : σMin ≤ σMax := by
    have hcos : sigmaCoord φi ≤ 1 := by rw [sigmaCoord_def]; exact Real.cos_le_one _
    dsimp only [σMin, σMax]; linarith
  let hMin : ℝ := (hi / 4) * σMin
  have hhMin : 0 < hMin := mul_pos (by positivity) hσMin
  let δ₀ : ℝ := P.g * hMin / 2
  have hδ₀ : 0 < δ₀ := by have := P.hg; positivity
  let M0 : ℝ := max (hi + Mη + |H0|) (max Cmom Mref)
  have hM0 : 0 ≤ M0 := (le_max_right _ _).trans' ((le_max_right _ _).trans' hMref)
  let M : ℝ := M0 + Cval + Cgrad
  have hM : 0 ≤ M := by positivity
  obtain ⟨Cedge, Cvol, hCedge, hCvol, hpert⟩ :=
    semidiscreteRHSOrder3_perturbation_bound P Pvisc σMin σMax hMin M δ₀ 1
      hσMin hσMax hhMin hδ₀ hM zero_le_one
  let cLo : ℝ := min cθ cφ
  have hcLo : 0 < cLo := lt_min hcθ hcφ
  let Kdiff : ℝ := Cedge * (Cval / cLo) + Cvol * (Cval + Cgrad)
  let δ1 : ℝ := min δ (min 1 (min (hMin / (Cval + 1))
    (hMin * min 1 (P.g * hMin / 2) / (2 * (Cmom + Cval) + 1))))
  have hδ1 : 0 < δ1 := by
    have := P.hg
    refine lt_min hδ (lt_min zero_lt_one (lt_min (by positivity) ?_))
    exact div_pos (mul_pos hhMin (lt_min zero_lt_one (by positivity))) (by positivity)
  have hdiff_O :
      (fun ε : ℝ ↦
        cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v ε -
        (let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
        let ησ0 := awbTildeEtaSigma3 P hi H0 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
        semidiscreteRHSOrder3 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ ησ0) (fun _ ↦ ησ0) w0 ησ0
          (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)))
        =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Kdiff, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ1, hδ1, fun ε hε_ball hε_ne ↦ ?_⟩
    have hε0 : ε ≠ 0 := hε_ne
    rw [Real.dist_0_eq_abs] at hε_ball
    have hε_le : |ε| ≤ δ1 := hε_ball.le
    have hεδ : |ε| ≤ δ := hε_le.trans (min_le_left _ _)
    have hε1 : |ε| ≤ 1 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε_h : |ε| ≤ hMin / (Cval + 1) :=
      ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε_gap : |ε| ≤ hMin * min 1 (P.g * hMin / 2) / (2 * (Cmom + Cval) + 1) :=
      ((hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hr_pos : 0 < |ε| := abs_pos.mpr hε0
    have hr3_le1 : |ε| ^ 3 ≤ |ε| := by
      calc |ε| ^ 3 = |ε| * |ε| ^ 2 := by ring
        _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) (abs_nonneg _)
        _ = |ε| := mul_one _
    have hr3_le2 : |ε| ^ 3 ≤ |ε| ^ 2 := by
      calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
        _ ≤ |ε| ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
        _ = |ε| ^ 2 := mul_one _
    have hCval_h : Cval * |ε| ^ 3 ≤ hMin := by
      have h1 : Cval * |ε| ^ 3 ≤ (Cval + 1) * |ε| :=
        mul_le_mul (by linarith only [hCval]) hr3_le1 (pow_nonneg (abs_nonneg _) 3) (by positivity)
      calc Cval * |ε| ^ 3 ≤ (Cval + 1) * |ε| := h1
        _ ≤ (Cval + 1) * (hMin / (Cval + 1)) := mul_le_mul_of_nonneg_left hε_h (by positivity)
        _ = hMin := mul_div_cancel₀ _ (by positivity)
    have hCval_1 : Cval * |ε| ^ 3 ≤ Cval :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) hCval).trans_eq (mul_one _)
    have hCgrad_1 : Cgrad * |ε| ^ 2 ≤ Cgrad :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hε1) hCgrad).trans_eq (mul_one _)
    let wb := cwenoAwb3WbRecWith proj P εWeno θi φi (cm ε).dθ (cm ε).dφ hi H0 u v
    let wRec : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(wb d ε).2.1 x + H0 * sigmaCoord x.2, (wb d ε).2.2.1 x, (wb d ε).2.2.2.1 x]
    let pTilde : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (wb d ε).2.2.2.2.1
    let pCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(wb (cm ε) ε).1 x, (wb (cm ε) ε).2.2.1 x, (wb (cm ε) ε).2.2.2.1 x]
    let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    let ησ0 := awbEtaSigma3 P hi H0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
    have hη_eq : awbTildeEtaSigma3 P hi H0 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ = ησ0 := by
      ext x
      dsimp only [ησ0]
      rw [awbTildeEtaSigma3_eq, awbEtaSigma3_def]
      simp only [zero_div, add_zero]
    dsimp only
    rw [cwenoAwb3RHSWith_def, hη_eq]
    have hcenter_θ : |(cm ε).θc - θi| ≤ (cm ε).dθ := by
      rw [meshCoupledCell_θc, sub_self, abs_zero]; exact (cm ε).hdθ.le
    have hcenter_φ : |(cm ε).φc - φi| ≤ (cm ε).dφ := by
      rw [meshCoupledCell_φc, sub_self, abs_zero]; exact (cm ε).hdφ.le
    have hgap : (2 * ((Cmom + Cval) * |ε|) / hMin) ^ 2 + δ₀ ≤ P.g * hMin / σMax := by
      have hm_le : 2 * ((Cmom + Cval) * |ε|) / hMin ≤ min 1 (P.g * hMin / 2) := by
        have hmul : (2 * (Cmom + Cval) + 1) * |ε| ≤ hMin * min 1 (P.g * hMin / 2) := by
          calc (2 * (Cmom + Cval) + 1) * |ε|
              ≤ (2 * (Cmom + Cval) + 1) * (hMin * min 1 (P.g * hMin / 2) /
                  (2 * (Cmom + Cval) + 1)) := mul_le_mul_of_nonneg_left hε_gap (by positivity)
            _ = hMin * min 1 (P.g * hMin / 2) := mul_div_cancel₀ _ (by positivity)
        have h1 : 2 * ((Cmom + Cval) * |ε|) ≤ (2 * (Cmom + Cval) + 1) * |ε| := by
          linarith only [abs_nonneg ε]
        exact (div_le_iff₀ hhMin).mpr ((h1.trans hmul).trans_eq (mul_comm _ _))
      have hsq : (2 * ((Cmom + Cval) * |ε|) / hMin) ^ 2 ≤
          2 * ((Cmom + Cval) * |ε|) / hMin := by
        calc _ = (2 * ((Cmom + Cval) * |ε|) / hMin) * (2 * ((Cmom + Cval) * |ε|) / hMin) := sq _
          _ ≤ 1 * (2 * ((Cmom + Cval) * |ε|) / hMin) :=
              mul_le_mul_of_nonneg_right (hm_le.trans (min_le_left _ _)) (by positivity)
          _ = 2 * ((Cmom + Cval) * |ε|) / hMin := one_mul _
      have hmin2 : 2 * ((Cmom + Cval) * |ε|) / hMin ≤ P.g * hMin / 2 :=
        hm_le.trans (min_le_right _ _)
      dsimp only [δ₀, σMax]; rw [div_one]; linarith only [hsq, hmin2]
    have hhi2_hMin : 2 * hMin = hi / 2 * (sigmaCoord φi / 2) := by
      dsimp only [hMin, σMin]; ring
    have hedge : ∀ (dir : NeighborDir) (l : Fin 2),
        let γ := edgeQuadPoint (cm ε) dir gauss2Rule1D l
        sigmaCoord γ.2 ∈ Set.Icc σMin σMax ∧
        hMin ≤ wRec (cm ε) γ 0 ∧ hMin ≤ wRec (neighborCell (cm ε) dir) γ 0 ∧ hMin ≤ w0 γ 0 ∧
        ‖wRec (cm ε) γ‖ ≤ M ∧ ‖wRec (neighborCell (cm ε) dir) γ‖ ≤ M ∧ ‖w0 γ‖ ≤ M ∧
        δ₀ ≤ |P.g * (wRec (cm ε) γ 0 + wRec (neighborCell (cm ε) dir) γ 0) /
            (2 * sigmaCoord γ.2) -
          roeU1 (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (sigmaCoord γ.2)) *ᵥ
              wRec (cm ε) γ)
            (rotMatrix (unitNormalNu (edgeNormal dir).1 (edgeNormal dir).2 (sigmaCoord γ.2)) *ᵥ
              wRec (neighborCell (cm ε) dir) γ) ^ 2| ∧
        ‖wRec (cm ε) γ - w0 γ‖ ≤ Cval * |ε| ^ 3 ∧
        ‖wRec (neighborCell (cm ε) dir) γ - w0 γ‖ ≤ Cval * |ε| ^ 3 ∧
        |pTilde (cm ε) γ - ησ0 γ| ≤ Cval * |ε| ^ 3 ∧
        |pTilde (neighborCell (cm ε) dir) γ - ησ0 γ| ≤ Cval * |ε| ^ 3 := by
      intro dir l γ
      have hgd := gauss2_edgeQuadPoint_dist (cm ε) dir l
      have hnb := neighborCell_center_dist (cm ε) dir
      have hnb_θ : |(neighborCell (cm ε) dir).θc - θi| ≤ (cm ε).dθ := by
        rw [← meshCoupledCell_θc θi φi cθ cφ hcθ hcφ ε]; exact hnb.1
      have hnb_φ : |(neighborCell (cm ε) dir).φc - φi| ≤ (cm ε).dφ := by
        rw [← meshCoupledCell_φc θi φi cθ cφ hcθ hcφ ε]; exact hnb.2.1
      have hcγ := hcell ε hε0 hεδ (cm ε) rfl rfl hcenter_θ hcenter_φ γ hgd.1 hgd.2.1
      have hnγ := hcell ε hε0 hεδ (neighborCell (cm ε) dir) hnb.2.2.1 hnb.2.2.2 hnb_θ hnb_φ γ
        hgd.2.2.1 hgd.2.2.2
      dsimp only at hcγ hnγ
      have hγ3_θ : |γ.1 - θi| ≤ 3 * (cm ε).dθ := by
        rw [← meshCoupledCell_θc θi φi cθ cφ hcθ hcφ ε]
        exact hgd.1.trans (by linarith only [(cm ε).hdθ])
      have hγ3_φ : |γ.2 - φi| ≤ 3 * (cm ε).dφ := by
        rw [← meshCoupledCell_φc θi φi cθ cφ hcθ hcφ ε]
        exact hgd.2.1.trans (by linarith only [(cm ε).hdφ])
      have hbox_γ := awb3_etaSigma0_deriv_bounds P θi φi cθ cφ hi H0 hcθ hcφ hhi u v hdiv
        ε hε0 hε1 γ hγ3_θ hγ3_φ
      have hw0_M0 : ‖w0 γ‖ ≤ M0 := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro j; rw [Real.norm_eq_abs]; fin_cases j
        · exact hbox_γ.1.trans (le_max_left _ _)
        · exact hcγ.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact hcγ.2.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      have hw0_M : ‖w0 γ‖ ≤ M := hw0_M0.trans (by dsimp only [M]; linarith only [hCval, hCgrad])
      have hw0_2h : 2 * hMin ≤ w0 γ 0 := hhi2_hMin.symm ▸ hcγ.2.2.1
      have hw0_lo : hMin ≤ w0 γ 0 := (by linarith only [hhMin] : hMin ≤ 2 * hMin).trans hw0_2h
      have hwC_lo : hMin ≤ wRec (cm ε) γ 0 :=
        lower_depth_of_pert hw0_2h
          ((norm_le_pi_norm (wRec (cm ε) γ - w0 γ) 0).trans hcγ.2.2.2.2.2.1) hCval_h rfl
      have hwN_lo : hMin ≤ wRec (neighborCell (cm ε) dir) γ 0 :=
        lower_depth_of_pert hw0_2h
          ((norm_le_pi_norm (wRec (neighborCell (cm ε) dir) γ - w0 γ) 0).trans hnγ.2.2.2.2.2.1)
          hCval_h rfl
      have hwC_M : ‖wRec (cm ε) γ‖ ≤ M := by
        have ht := norm_add_le (wRec (cm ε) γ - w0 γ) (w0 γ)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hcγ.2.2.2.2.2.1, hw0_M0, hCval_1, hCgrad])
      have hwN_M : ‖wRec (neighborCell (cm ε) dir) γ‖ ≤ M := by
        have ht := norm_add_le (wRec (neighborCell (cm ε) dir) γ - w0 γ) (w0 γ)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hnγ.2.2.2.2.2.1, hw0_M0, hCval_1, hCgrad])
      have hm_bnd (d : CartesianCell2D)
          (hnorm : ‖wRec d γ - w0 γ‖ ≤ Cval * |ε| ^ 3) :
          |wRec d γ 1| ≤ (Cmom + Cval) * |ε| ∧ |wRec d γ 2| ≤ (Cmom + Cval) * |ε| := by
        constructor
        · have hd1 : |wRec d γ 1 - w0 γ 1| ≤ Cval * |ε| ^ 3 :=
            (norm_le_pi_norm (wRec d γ - w0 γ) 1).trans hnorm
          have ht := abs_add_le (wRec d γ 1 - w0 γ 1) (w0 γ 1)
          rw [sub_add_cancel] at ht
          calc |wRec d γ 1| ≤ Cval * |ε| ^ 3 + Cmom * |ε| :=
                ht.trans (add_le_add hd1 hcγ.2.2.2.1)
            _ ≤ Cval * |ε| + Cmom * |ε| := by gcongr
            _ = (Cmom + Cval) * |ε| := by ring
        · have hd2 : |wRec d γ 2 - w0 γ 2| ≤ Cval * |ε| ^ 3 :=
            (norm_le_pi_norm (wRec d γ - w0 γ) 2).trans hnorm
          have ht := abs_add_le (wRec d γ 2 - w0 γ 2) (w0 γ 2)
          rw [sub_add_cancel] at ht
          calc |wRec d γ 2| ≤ Cval * |ε| ^ 3 + Cmom * |ε| :=
                ht.trans (add_le_add hd2 hcγ.2.2.2.2.1)
            _ ≤ Cval * |ε| + Cmom * |ε| := by gcongr
            _ = (Cmom + Cval) * |ε| := by ring
      have hmC := hm_bnd (cm ε) hcγ.2.2.2.2.2.1
      have hmN := hm_bnd (neighborCell (cm ε) dir) hnγ.2.2.2.2.2.1
      have hns := nonSonic_of_small_momentum P.g σMin σMax (sigmaCoord γ.2) hMin δ₀
        ((Cmom + Cval) * |ε|) (edgeNormal dir) (wRec (cm ε) γ)
        (wRec (neighborCell (cm ε) dir) γ) ⟨hcγ.1, hcγ.2.1⟩ hσMin P.hg hhMin hwC_lo hwN_lo
        hmC.1 hmC.2 hmN.1 hmN.2 (edgeNormal_ne_zero dir) hgap
      exact ⟨⟨hcγ.1, hcγ.2.1⟩, hwC_lo, hwN_lo, hw0_lo, hwC_M, hwN_M, hw0_M, hns,
        hcγ.2.2.2.2.2.1, hnγ.2.2.2.2.2.1, hcγ.2.2.2.2.2.2.1, hnγ.2.2.2.2.2.2.1⟩
    have hvol : ∀ q : Fin 4,
        let x := cellQuadPoint (cm ε) gauss2x2CellRule q
        sigmaCoord x.2 ∈ Set.Icc σMin σMax ∧ |-Real.sin x.2| ≤ 1 ∧
        hMin ≤ pCell x 0 ∧ hMin ≤ w0 x 0 ∧ ‖pCell x‖ ≤ M ∧ ‖w0 x‖ ≤ M ∧
        |pTilde (cm ε) x| ≤ M ∧ |ησ0 x| ≤ M ∧
        |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1| ≤ M ∧
        |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M ∧
        |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2| ≤ M ∧
        |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M ∧
        ‖pCell x - w0 x‖ ≤ Cval * |ε| ^ 3 ∧ |pTilde (cm ε) x - ησ0 x| ≤ Cval * |ε| ^ 3 ∧
        |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1 -
            deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ Cgrad * |ε| ^ 2 ∧
        |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2 -
            deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ Cgrad * |ε| ^ 2 := by
      intro q x
      have hst := gauss2x2_stencil9_point_dist (cm ε) (cm ε) rfl rfl hcenter_θ hcenter_φ 0 q
      rw [stencil9_zero] at hst
      have hcx := hcell ε hε0 hεδ (cm ε) rfl rfl hcenter_θ hcenter_φ x hst.1 hst.2.1
      dsimp only at hcx
      have hx3_θ : |x.1 - θi| ≤ 3 * (cm ε).dθ := by
        rw [← meshCoupledCell_θc θi φi cθ cφ hcθ hcφ ε]; exact hst.2.2.1
      have hx3_φ : |x.2 - φi| ≤ 3 * (cm ε).dφ := by
        rw [← meshCoupledCell_φc θi φi cθ cφ hcθ hcφ ε]; exact hst.2.2.2
      have hbox_x := awb3_etaSigma0_deriv_bounds P θi φi cθ cφ hi H0 hcθ hcφ hhi u v hdiv
        ε hε0 hε1 x hx3_θ hx3_φ
      have hw0_M0 : ‖w0 x‖ ≤ M0 := by
        rw [pi_norm_le_iff_of_nonneg hM0]
        intro j; rw [Real.norm_eq_abs]; fin_cases j
        · exact hbox_x.1.trans (le_max_left _ _)
        · exact hcx.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
        · exact hcx.2.2.2.2.1.trans
            ((mul_le_mul_of_nonneg_left hε1 hCmom).trans_eq (mul_one _) |>.trans
            ((le_max_left _ _).trans (le_max_right _ _)))
      have hw0_M : ‖w0 x‖ ≤ M := hw0_M0.trans (by dsimp only [M]; linarith only [hCval, hCgrad])
      have hpCell_err : ‖pCell x - w0 x‖ ≤ Cval * |ε| ^ 3 := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j; rw [Pi.sub_apply, Real.norm_eq_abs]; fin_cases j
        · exact hcx.2.2.2.2.2.2.2.1
        · exact (norm_le_pi_norm _ 1).trans hcx.2.2.2.2.2.1
        · exact (norm_le_pi_norm _ 2).trans hcx.2.2.2.2.2.1
      have hw0_2h : 2 * hMin ≤ w0 x 0 := hhi2_hMin.symm ▸ hcx.2.2.1
      have hw0_lo : hMin ≤ w0 x 0 := (by linarith only [hhMin] : hMin ≤ 2 * hMin).trans hw0_2h
      have hpCell_lo : hMin ≤ pCell x 0 :=
        lower_depth_of_pert hw0_2h hcx.2.2.2.2.2.2.2.1 hCval_h rfl
      have hpCell_M : ‖pCell x‖ ≤ M := by
        have ht := norm_add_le (pCell x - w0 x) (w0 x)
        rw [sub_add_cancel] at ht
        exact ht.trans (by dsimp only [M]; linarith only [hpCell_err, hw0_M0, hCval_1, hCgrad])
      have hη_M : |ησ0 x| ≤ M := by
        have h1 : |ησ0 x| ≤ M0 := hbox_x.2.1.trans (le_max_left _ _)
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hpT_M : |pTilde (cm ε) x| ≤ M := by
        have ht := abs_add_le (pTilde (cm ε) x - ησ0 x) (ησ0 x)
        rw [sub_add_cancel] at ht
        have h1 : |ησ0 x| ≤ M0 := hbox_x.2.1.trans (le_max_left _ _)
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.1, h1, hCval_1, hCgrad]
      have hdθB_M : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M := by
        have h1 : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M0 :=
          hbox_x.2.2.1.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hdφB_M : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M := by
        have h1 : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M0 :=
          hbox_x.2.2.2.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [h1, hCval, hCgrad]
      have hdθA_M : |deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1| ≤ M := by
        have ht := abs_add_le
          (deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1 - deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
          (deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
        rw [sub_add_cancel] at ht
        have h1 : |deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1| ≤ M0 :=
          hbox_x.2.2.1.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.2.2.1, h1, hCval, hCgrad_1]
      have hdφA_M : |deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2| ≤ M := by
        have ht := abs_add_le
          (deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2 - deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
          (deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
        rw [sub_add_cancel] at ht
        have h1 : |deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2| ≤ M0 :=
          hbox_x.2.2.2.trans ((le_max_right Cmom Mref).trans (le_max_right _ _))
        dsimp only [M]; linarith only [ht, hcx.2.2.2.2.2.2.2.2.2, h1, hCval, hCgrad_1]
      exact ⟨⟨hcx.1, hcx.2.1⟩, (abs_neg _).trans_le (Real.abs_sin_le_one _),
        hpCell_lo, hw0_lo, hpCell_M, hw0_M, hpT_M, hη_M, hdθA_M, hdθB_M, hdφA_M, hdφB_M,
        hpCell_err, hcx.2.2.2.2.2.2.1, hcx.2.2.2.2.2.2.2.2.1, hcx.2.2.2.2.2.2.2.2.2⟩
    have hpb := hpert (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec (cm ε)) (fun dir ↦ wRec (neighborCell (cm ε) dir))
      (fun _ ↦ pTilde (cm ε)) (fun dir ↦ pTilde (neighborCell (cm ε) dir))
      w0 ησ0 pCell (pTilde (cm ε))
      (fun x ↦ deriv (fun θ' ↦ pTilde (cm ε) (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde (cm ε) (x.1, φ')) x.2)
      w0 ησ0
      (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2)
      (Cval * |ε| ^ 3) (Cval * |ε| ^ 3) (Cgrad * |ε| ^ 2)
      (by positivity) (by positivity) (by positivity) hedge hvol
    have hmin_w : min (cm ε).dθ (cm ε).dφ = cLo * |ε| := by
      dsimp only [cm, cLo]
      rw [meshCoupledCell_dθ_of_ne_zero _ _ _ _ hcθ hcφ hε0,
        meshCoupledCell_dφ_of_ne_zero _ _ _ _ hcθ hcφ hε0,
        ← min_mul_of_nonneg _ _ (abs_nonneg ε)]
    have hdiv_w : Cval * |ε| ^ 3 / min (cm ε).dθ (cm ε).dφ = (Cval / cLo) * ε ^ 2 := by
      rw [hmin_w]
      have hesq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
      calc Cval * |ε| ^ 3 / (cLo * |ε|) = (Cval / cLo) * (|ε| ^ 2 * |ε| / |ε|) := by ring
        _ = (Cval / cLo) * |ε| ^ 2 := by rw [mul_div_cancel_right₀ _ hr_pos.ne']
        _ = (Cval / cLo) * ε ^ 2 := by rw [hesq]
    have hvol_w : Cval * |ε| ^ 3 + Cgrad * |ε| ^ 2 ≤ (Cval + Cgrad) * ε ^ 2 := by
      rw [← sq_abs ε]; linarith [mul_le_mul_of_nonneg_left hr3_le2 hCval]
    calc ‖_‖ ≤ Cedge * (Cval * |ε| ^ 3 / min (cm ε).dθ (cm ε).dφ) +
          Cvol * (Cval * |ε| ^ 3 + Cgrad * |ε| ^ 2) := hpb
      _ ≤ Cedge * ((Cval / cLo) * ε ^ 2) + Cvol * ((Cval + Cgrad) * ε ^ 2) := by
          rw [hdiv_w]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hvol_w hCvol)
      _ = Kdiff * ‖ε ^ 2‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]; dsimp only [Kdiff]; ring
  have hexact_O :
      (fun ε : ℝ ↦
        let w0 := awbState3 P hi ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
        let ησ0 := awbTildeEtaSigma3 P hi H0 0 ε (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
          (v 0) (v 1) (v 3) θi φi (cm ε).dθ (cm ε).dφ
        semidiscreteRHSOrder3 P Pvisc (cm ε) (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
          (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ ησ0) (fun _ ↦ ησ0) w0 ησ0
          (fun x ↦ deriv (fun θ' ↦ ησ0 (θ', x.2)) x.1)
          (fun x ↦ deriv (fun φ' ↦ ησ0 (x.1, φ')) x.2))
        =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) :=
    (awbOrder3_meshCoupled_isBigO P Pvisc θi φi cθ cφ hcθ hcφ hσi.ne'
      hi H0 0 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (v 0) (v 1) (v 3) hhi).mono
      nhdsWithin_le_nhds
  simpa only [sub_add_cancel] using hdiff_O.add hexact_O

private lemma cwenoAwb3RHS_isBigO
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - 3 * cφ) (φi + 3 * cφ), sigmaCoord φ ≠ 0)
    (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hwithin := cwenoAwb3RHS_within_isBigO proj hproj P Pvisc εWeno θi φi cθ cφ hi H0
    hcθ hcφ hεWeno hhi hσi u v hdiv
  have hσ_pos_icc := sigmaCoord_pos_of_Icc hσi hσ0 (by linarith)
  have hzero : cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v 0 = 0 := by
    rw [cwenoAwb3RHSWith_def]
    let c0 : CartesianCell2D := {
      θc := θi, φc := φi, dθ := cθ, dφ := cφ, hdθ := hcθ, hdφ := hcφ }
    have hcm0_eq : meshCoupledCell θi φi cθ cφ hcθ hcφ 0 = c0 := by
      refine CartesianCell2D.ext (meshCoupledCell_θc _ _ _ _ _ _ 0)
        (meshCoupledCell_φc _ _ _ _ _ _ 0) ?_ ?_
      · exact ite_eq_left rfl
      · exact ite_eq_left rfl
    rw [hcm0_eq]
    refine (awbOrder3_endToEnd_cweno_zero_eps_eval_of_proj proj hproj P Pvisc εWeno θi φi c0.dθ
      c0.dφ hi H0 hhi u v c0 fun d hd k l ↦ ?_).2
    have hcenter_θ : |c0.θc - c0.θc| ≤ c0.dθ := by simp [c0.hdθ.le]
    have hcenter_φ : |c0.φc - c0.φc| ≤ c0.dφ := by simp [c0.hdφ.le]
    have hd_dist : d.dθ = c0.dθ ∧ d.dφ = c0.dφ ∧
        |d.θc - c0.θc| ≤ c0.dθ ∧ |d.φc - c0.φc| ≤ c0.dφ := by
      rcases hd with rfl | ⟨dir, rfl⟩
      · exact ⟨rfl, rfl, hcenter_θ, hcenter_φ⟩
      · have hn := neighborCell_center_dist c0 dir
        exact ⟨hn.2.2.1, hn.2.2.2, hn.1, hn.2.1⟩
    have hpt := gauss2x2_stencil9_point_dist c0 d hd_dist.1 hd_dist.2.1
      hd_dist.2.2.1 hd_dist.2.2.2 k l
    have hyφ := hpt.2.2.2
    exact hσ_pos_icc _ (Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hyφ).1],
      by linarith [(abs_le.mp hyφ).2]⟩)
  rw [Asymptotics.isBigO_iff] at hwithin ⊢
  obtain ⟨C, hC⟩ := hwithin
  rw [eventually_nhdsWithin_iff] at hC
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ε hε
  by_cases hε0 : ε = 0
  · subst hε0; simp [hzero]
  · exact hε hε0

/-- End-to-end third-order CWENO asymptotic well-balancing on `nhdsWithin 0 {0}ᶜ` for an arbitrary
null-divergence projection `proj` satisfying `IsDivFreeProjection3`, under mesh-Rossby coupling
`meshCoupledCell` (`dθ = cθ * |ε|`, `dφ = cφ * |ε|`), normalized constant atmospheric pressure
($p^a \equiv 0$, so literal Step 5 `.2.2.2.2.1` equals $p_{\eta_\sigma}$), literal Step 1 `phσ` in
`pCell`, and genuine neighbor-cell CWENO reconstructions on all four edges
`neighborCell (cm ε) dir`. -/
theorem awbOrder3_endToEnd_cweno_meshCoupled_isBigO_within_of_proj
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hεWeno : 0 < εWeno) (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ)
    (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) :=
  cwenoAwb3RHS_within_isBigO proj hproj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi hσi
    u v hdiv

/-- Canonical orthogonal $\ell^2$-projection specialization (`cwenoDivFreeCoeffs3`) of
`awbOrder3_endToEnd_cweno_meshCoupled_isBigO_within_of_proj`. -/
theorem awbOrder3_endToEnd_cweno_meshCoupled_isBigO_within (P : SphericalParams)
    (Pvisc : Polynomial ℝ) (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ)
    (hεWeno : 0 < εWeno) (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi) (u v : Fin 6 → ℝ)
    (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHS P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)] (fun ε ↦ ε ^ 2) :=
  awbOrder3_endToEnd_cweno_meshCoupled_isBigO_within_of_proj cwenoDivFreeCoeffs3
    cwenoDivFreeCoeffs3_isDivFreeProjection3 P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi
    hσi u v hdiv

/-- Full `nhds 0` end-to-end third-order CWENO asymptotic well-balancing for an arbitrary
null-divergence projection `proj` satisfying `IsDivFreeProjection3` under mesh-Rossby coupling
`meshCoupledCell`, assuming $\sigma(\varphi) \neq 0$ across $[\varphi_i - 3 c_\varphi,\,
\varphi_i + 3 c_\varphi]$. -/
theorem awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj
    (proj : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) × (Fin 6 → ℝ))
    (hproj : IsDivFreeProjection3 proj)
    (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - 3 * cφ) (φi + 3 * cφ), sigmaCoord φ ≠ 0)
    (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHSWith proj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  cwenoAwb3RHS_isBigO proj hproj P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi hσi hσ0 u v
    hdiv

/-- Canonical orthogonal $\ell^2$-projection specialization (`cwenoDivFreeCoeffs3`) of
`awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj`. -/
theorem awbOrder3_endToEnd_cweno_meshCoupled_isBigO (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (εWeno θi φi cθ cφ hi H0 : ℝ) (hcθ : 0 < cθ) (hcφ : 0 < cφ) (hεWeno : 0 < εWeno)
    (hhi : 0 < hi) (hσi : 0 < sigmaCoord φi)
    (hσ0 : ∀ φ ∈ Set.Icc (φi - 3 * cφ) (φi + 3 * cφ), sigmaCoord φ ≠ 0)
    (u v : Fin 6 → ℝ) (hdiv : IsDivFreeCoeffs3 u v) :
    cwenoAwb3RHS P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ u v
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj cwenoDivFreeCoeffs3
    cwenoDivFreeCoeffs3_isDivFreeProjection3 P Pvisc εWeno θi φi cθ cφ hi H0 hcθ hcφ hεWeno hhi
    hσi hσ0 u v hdiv

/-- Alternative asymmetric null-divergence projection keeping all six `u'` coefficients and setting
`(v_2, v_4, v_5) = (-u'_1, -u'_5 / 2, -2 u'_3)`, demonstrating that `IsDivFreeProjection3` is
strictly more general than `cwenoDivFreeCoeffs3`. -/
@[expose] noncomputable def uKeepDivFreeProj3 (u' v' : Fin 6 → ℝ) : (Fin 6 → ℝ) × (Fin 6 → ℝ) :=
  (u', ![v' 0, v' 1, -u' 1, v' 3, -(u' 5 / 2), -2 * u' 3])

theorem uKeepDivFreeProj3_isDivFreeProjection3 : IsDivFreeProjection3 uKeepDivFreeProj3 := by
  refine ⟨fun u' v' ↦ by simp [uKeepDivFreeProj3], fun u' v' ↦ ?_, ⟨2, by norm_num, ?_⟩⟩
  · rw [isDivFreeCoeffs3_iff]; simp [uKeepDivFreeProj3]
  · intro u' v' u0 v0 hdiv e0 e1 e2 hu0 hv0 hu1 hu2 hv1 _ hu3 hu4 hu5 hv3 _ _
    rw [isDivFreeCoeffs3_iff] at hdiv
    have he1 : 0 ≤ e1 := (abs_nonneg _).trans hu1
    have he2 : 0 ≤ e2 := (abs_nonneg _).trans hu3
    simp only [uKeepDivFreeProj3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨hu0, hv0⟩, ⟨hu1.trans (by linarith), hu2.trans (by linarith),
        hv1.trans (by linarith), ?_⟩,
      ⟨hu3.trans (by linarith), hu4.trans (by linarith), hu5.trans (by linarith),
        hv3.trans (by linarith), ?_, ?_⟩⟩
    · rw [hdiv.1, show -u' 1 - -u0 1 = -(u' 1 - u0 1) by ring, abs_neg]; linarith
    · rw [hdiv.2.1, show -(u' 5 / 2) - -(u0 5 / 2) = -(u' 5 - u0 5) / 2 by ring, abs_div,
        abs_neg, abs_two]
      linarith
    · rw [hdiv.2.2, show -2 * u' 3 - -2 * u0 3 = -2 * (u' 3 - u0 3) by ring, abs_mul,
        abs_neg, abs_two]
      linarith

/-! ### 3. Joint Intended-Domain Earth Mid-Latitude Witness -/

/-- Joint intended-domain non-vacuity witness on `earthParams` and `sampleMidlatCell`
($\theta_c = 0$, $\varphi_c = \pi / 4$, $\Delta\theta = \Delta\varphi = \pi / 180$,
$h_i = 4000$, $H_0 = 500$, $\varepsilon_{\mathrm{WENO}} = 10^{-6}$, all-nonzero divergence-free
quadratic velocity coefficients) establishing every hypothesis and end-to-end conclusion of
`awbOrder3_endToEnd_cweno_meshCoupled_isBigO` simultaneously. -/
theorem awbOrder3_cweno_earth_midlat_witness (Pvisc : Polynomial ℝ) :
    let P := earthParams; let c := sampleMidlatCell
    let hi : ℝ := 4000; let H0 : ℝ := 500; let εWeno : ℝ := 1 / 10 ^ 6
    let u : Fin 6 → ℝ := ![1, 1 / 2, -1 / 3, 1 / 5, -1 / 6, 1 / 4]
    let v : Fin 6 → ℝ := ![2, 1 / 4, -1 / 2, -1 / 5, -1 / 8, -2 / 5]
    IsDivFreeCoeffs3 u v ∧ 0 < hi ∧ 0 < εWeno ∧ 0 < sigmaCoord c.φc ∧
      (∀ φ ∈ Set.Icc (c.φc - 3 * c.dφ) (c.φc + 3 * c.dφ), sigmaCoord φ ≠ 0) ∧
      coriolisParam P.Ω c.φc ≠ 0 ∧
      deriv (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        c.θc c.φc c.dθ c.dφ θ' c.φc) c.θc ≠ 0 ∧
      (cwenoAwb3RHS P Pvisc εWeno c.θc c.φc c.dθ c.dφ hi H0 c.hdθ c.hdφ u v
        =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c hi H0 εWeno u v
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : IsDivFreeCoeffs3 u v := by rw [isDivFreeCoeffs3_iff]; dsimp only [u, v]; norm_num
  have hhi : 0 < hi := by norm_num [hi]
  have hεW : 0 < εWeno := by norm_num [εWeno]
  have hσi : 0 < sigmaCoord c.φc :=
    sigmaCoord_pos_of_mem_Ioo ⟨by rw [sampleMidlatCell_φc]; linarith,
      by rw [sampleMidlatCell_φc]; linarith⟩
  have hσ0 : ∀ φ ∈ Set.Icc (c.φc - 3 * c.dφ) (c.φc + 3 * c.dφ), sigmaCoord φ ≠ 0 := by
    intro φ hφ
    rw [Set.mem_Icc, sampleMidlatCell_φc, sampleMidlatCell_dφ] at hφ
    exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcor : coriolisParam P.Ω c.φc ≠ 0 := by
    dsimp only [P, c]; rw [coriolisParam_def, earthParams_Ω, sampleMidlatCell_φc,
      Real.sin_pi_div_four]; positivity
  have hdu : deriv (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
      c.θc c.φc c.dθ c.dφ θ' c.φc) c.θc ≠ 0 := by
    set c0 : ℝ := u 0 - u 3 * (c.dθ ^ 2 / 12) - u 4 * (c.dφ ^ 2 / 12)
    have hfun : (fun θ' ↦ awbVelTheta3 1 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
        c.θc c.φc c.dθ c.dφ θ' c.φc) =
        fun θ' ↦ c0 + u 1 * (θ' - c.θc) + u 3 * (θ' - c.θc) ^ 2 := by
      ext θ'; dsimp only [c0]; rw [awbVelTheta3_def, localVelTheta3_def]; ring
    have hd1 : HasDerivAt (fun θ' ↦ θ' - c.θc) 1 c.θc := (hasDerivAt_id c.θc).sub_const c.θc
    have hd : HasDerivAt (fun θ' ↦ c0 + u 1 * (θ' - c.θc) + u 3 * (θ' - c.θc) ^ 2)
        (0 + u 1 * 1 + u 3 * (↑2 * (c.θc - c.θc) ^ (2 - 1) * 1)) c.θc :=
      ((hasDerivAt_const c.θc c0).add (hd1.const_mul (u 1))).add ((hd1.pow 2).const_mul (u 3))
    rw [hfun, hd.deriv]; dsimp only [u]; norm_num
  exact ⟨hdiv, hhi, hεW, hσi, hσ0, hcor, hdu,
    awbOrder3_endToEnd_cweno_meshCoupled_isBigO P Pvisc εWeno c.θc c.φc c.dθ c.dφ hi H0
      c.hdθ c.hdφ hεW hhi hσi hσ0 u v hdiv⟩

/-- Earth mid-latitude non-vacuity witness for `awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj`
using the alternative asymmetric null-divergence projection `uKeepDivFreeProj3`. -/
theorem awbOrder3_cweno_earth_midlat_altProj_witness (Pvisc : Polynomial ℝ) :
    let P := earthParams; let c := sampleMidlatCell
    let hi : ℝ := 4000; let H0 : ℝ := 500; let εWeno : ℝ := 1 / 10 ^ 6
    let u : Fin 6 → ℝ := ![1, 1 / 2, -1 / 3, 1 / 5, -1 / 6, 1 / 4]
    let v : Fin 6 → ℝ := ![2, 1 / 4, -1 / 2, -1 / 5, -1 / 8, -2 / 5]
    IsDivFreeProjection3 uKeepDivFreeProj3 ∧
      (cwenoAwb3RHSWith uKeepDivFreeProj3 P Pvisc εWeno c.θc c.φc c.dθ c.dφ hi H0
        c.hdθ c.hdφ u v =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro P c hi H0 εWeno u v
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : IsDivFreeCoeffs3 u v := by rw [isDivFreeCoeffs3_iff]; dsimp only [u, v]; norm_num
  have hhi : 0 < hi := by norm_num [hi]
  have hεW : 0 < εWeno := by norm_num [εWeno]
  have hσi : 0 < sigmaCoord c.φc :=
    sigmaCoord_pos_of_mem_Ioo ⟨by rw [sampleMidlatCell_φc]; linarith,
      by rw [sampleMidlatCell_φc]; linarith⟩
  have hσ0 : ∀ φ ∈ Set.Icc (c.φc - 3 * c.dφ) (c.φc + 3 * c.dφ), sigmaCoord φ ≠ 0 := by
    intro φ hφ
    rw [Set.mem_Icc, sampleMidlatCell_φc, sampleMidlatCell_dφ] at hφ
    exact sigmaCoord_ne_zero_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact ⟨uKeepDivFreeProj3_isDivFreeProjection3,
    awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj uKeepDivFreeProj3
      uKeepDivFreeProj3_isDivFreeProjection3 P Pvisc εWeno c.θc c.φc c.dθ c.dφ hi H0
      c.hdθ c.hdφ hεW hhi hσi hσ0 u v hdiv⟩

end Papers.arxiv_2510_16002
