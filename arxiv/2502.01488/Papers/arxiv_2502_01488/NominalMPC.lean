module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01488.SimplexTube

/-!
# Nominal DC-TMPC Formulation and Finite-Horizon Guarantees

Formalizes the nominal DC-TMPC optimization problem (`\label{opt:mpc}`(a)--(l)), terminal shutdown
constants, and finite-horizon robust tube/constraint/objective guarantees from Section 4 of
Niels Krausch, Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and
Mariano Nicolas Cruz Bournazou, *"Deep learning adaptive Model Predictive Control of Fed-Batch
Cultivations"* (`arXiv:2502.01488v2`, `batch_bioreactor_tmpc.tex:460-539, 566`). Trajectory update
rules (`\label{eq:iter_update}`--`\label{eq:fallback_update}`), convexity of the feasible set, and
infinite-horizon recursive feasibility are formalized in `NominalMPCRecursion.lean`.

## Main declarations

- `mpcObjective`, `mpcObjective_le_trajectory_bound`: finite-horizon objective
  `\sum_{k=0}^N (l_{x,k} - \gamma l_{u,k})` (`\label{opt:mpc}`(a),
  `batch_bioreactor_tmpc.tex:472-474`) and guaranteed lower-bound payoff inequality.
- `IsVertexStateInputFeasible`, `IsVertexTubeStepFeasible`, `IsVertexStageCostXFeasible`,
  `IsVertexStageCostUStepFeasible`, `IsAllPairsVertexStageCostUStepFeasible`,
  `IsVertexStageCostUInitFeasible`, `IsInitialTubeFeasible`, `IsTerminalWindowFeasible`,
  `IsNominalMPCFeasible`: complete constraint specification `\label{opt:mpc}`(b)--(l)
  (`batch_bioreactor_tmpc.tex:475-518`).
- `terminalStateBound`, `terminalHorizon`, `terminalRefControl`: concrete terminal window
  `x_{\mathrm{term}} = (3.7, 0.1, 3, 5)`, `N_{\mathrm{term}} = 5`, `u^r = 0.01`
  (`batch_bioreactor_tmpc.tex:536-539, 566`).
- `canonicalStageCostX`, `canonicalStageCostUInit`, `canonicalStageCostUStep`,
  `isNominalMPCFeasible_of_core`: explicit stage-cost epigraph/hypograph realizers extending any
  core `(c, \alpha, \beta)` feasible solution to full `IsNominalMPCFeasible`.
- `initial_perturbation_mem_simplexTube`, `state_control_mem_of_isVertexStateInputFeasible`,
  `stageCostX_le_state_coord_of_mem_simplexTube`,
  `controlIncrement_sq_le_stageCostU0_of_mem_simplexTube`,
  `controlIncrement_sq_le_stageCostU_step_matched`,
  `controlIncrement_sq_le_stageCostU_step_of_allPairs`,
  `terminal_state_le_of_mem_simplexTube`, `dcPerturbationRollout`, `nominal_mpc_tube_invariance`,
  `nominal_mpc_trajectory_state_control_constraints`, `nominal_mpc_closed_loop_step_constraints`:
  tube containment and robust state/input constraint satisfaction
  (`batch_bioreactor_tmpc.tex:520-532`).

## Source correspondence

- `\label{opt:mpc}`(a)--(l) (`batch_bioreactor_tmpc.tex:468-518`) -> `mpcObjective`,
  `IsVertexStateInputFeasible`, `IsVertexTubeStepFeasible`, `IsVertexStageCostXFeasible`,
  `IsVertexStageCostUStepFeasible`, `IsAllPairsVertexStageCostUStepFeasible`,
  `IsVertexStageCostUInitFeasible`, `IsInitialTubeFeasible`, `IsTerminalWindowFeasible`,
  `IsNominalMPCFeasible`
- Bullet claims on `\label{opt:mpc}` (`batch_bioreactor_tmpc.tex:520-539, 566`) ->
  `stageCostX_le_state_coord_of_mem_simplexTube`,
  `controlIncrement_sq_le_stageCostU0_of_mem_simplexTube`,
  `controlIncrement_sq_le_stageCostU_step_matched`,
  `controlIncrement_sq_le_stageCostU_step_of_allPairs`,
  `mpcObjective_le_trajectory_bound`, `state_control_mem_of_isVertexStateInputFeasible`,
  `nominal_mpc_tube_invariance`, `nominal_mpc_trajectory_state_control_constraints`,
  `nominal_mpc_closed_loop_step_constraints`, `initial_perturbation_mem_simplexTube`,
  `terminalStateBound_mem_stateConstraintSet`, `terminalRefControl_mem_controlConstraintSet`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Nominal DC-TMPC Optimization Problem (11a)--(11l) -/

/-- Objective function `\sum_{k=0}^N (l_{x,k} - \gamma l_{u,k})` maximized by the DC-TMPC
optimization problem (`\label{opt:mpc}`(a), `batch_bioreactor_tmpc.tex:472-474`). -/
def mpcObjective (N : ℕ) (γ : ℝ) (lx lu : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (lx k - γ * lu k)

theorem mpcObjective_def (N : ℕ) (γ : ℝ) (lx lu : ℕ → ℝ) :
    mpcObjective N γ lx lu = ∑ k ∈ Finset.range (N + 1), (lx k - γ * lu k) := by
  rfl

@[simp, grind =]
theorem mpcObjective_zero (γ : ℝ) (lx lu : ℕ → ℝ) :
    mpcObjective 0 γ lx lu = lx 0 - γ * lu 0 := by
  simp [mpcObjective]

/-- Vertex state and control constraints `x_k^\circ + s_k^j \in \mathbb{X}` and
`u_k^\circ + K_k s_k^j + c_k \in \mathbb{U}` for all `j \in \{0, \ldots, n_x\}`
(`\label{opt:mpc}`(b), `batch_bioreactor_tmpc.tex:478`). -/
def IsVertexStateInputFeasible {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ)
    (α : Fin nx → ℝ) (β : ℝ) : Prop :=
  ∀ j : Option (Fin nx),
    xNom + simplexVertex α β j ∈ X ∧
      uNom + twoDofControl K c (simplexVertex α β j) ∈ U

theorem isVertexStateInputFeasible_def {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ)
    (α : Fin nx → ℝ) (β : ℝ) :
    IsVertexStateInputFeasible X U xNom uNom K c α β =
      (∀ j : Option (Fin nx),
        xNom + simplexVertex α β j ∈ X ∧
          uNom + twoDofControl K c (simplexVertex α β j) ∈ U) := by
  rfl

@[simp, grind =]
theorem isVertexStateInputFeasible_iff {nx : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ)
    (α : Fin nx → ℝ) (β : ℝ) :
    IsVertexStateInputFeasible X U xNom uNom K c α β ↔
      ∀ j : Option (Fin nx),
        xNom + simplexVertex α β j ∈ X ∧
          uNom + twoDofControl K c (simplexVertex α β j) ∈ U := by
  rfl

/-- Vertex tube constraints `\label{opt:mpc}`(c)--(d) (`batch_bioreactor_tmpc.tex:486-491`)
bounding `\alpha_{k+1}` and `\beta_{k+1}` across all `n_x + 1` vertices `s_k^j` of
`\mathbb{S}_k`. -/
def IsVertexTubeStepFeasible {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) : Prop :=
  (∀ j : Option (Fin nx), ∀ i : Fin nx,
    tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i) ∧
  (∀ j : Option (Fin nx),
    tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext)

theorem isVertexTubeStepFeasible_def {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) :
    IsVertexTubeStepFeasible δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax c α β αNext βNext =
      ((∀ j : Option (Fin nx), ∀ i : Fin nx,
        tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i) ∧
      (∀ j : Option (Fin nx),
        tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext)) := by
  rfl

@[simp, grind =]
theorem isVertexTubeStepFeasible_iff {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) :
    IsVertexTubeStepFeasible δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax c α β αNext βNext ↔
      (∀ j : Option (Fin nx), ∀ i : Fin nx,
        tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c (simplexVertex α β j) i ≤ αNext i) ∧
      (∀ j : Option (Fin nx),
        tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c (simplexVertex α β j) ≤ βNext) := by
  rfl

/-- State stage cost vertex constraint
`l_{x,k} \le \underline{e}_{\mathrm{pIdx}}^\top (x_k^\circ + s_k^j)`
for all `j \in \{0, \ldots, n_x\}` (`\label{opt:mpc}`(e), `batch_bioreactor_tmpc.tex:493`; for the
bioreactor state `x = (X, S, P, V)`, product concentration `P` is coordinate `pIdx = 2`). -/
def IsVertexStageCostXFeasible {nx : ℕ} (pIdx : Fin nx)
    (xNom : Fin nx → ℝ) (α : Fin nx → ℝ) (β : ℝ) (lx : ℝ) : Prop :=
  ∀ j : Option (Fin nx), lx ≤ (xNom + simplexVertex α β j) pIdx

theorem isVertexStageCostXFeasible_def {nx : ℕ} (pIdx : Fin nx)
    (xNom : Fin nx → ℝ) (α : Fin nx → ℝ) (β : ℝ) (lx : ℝ) :
    IsVertexStageCostXFeasible pIdx xNom α β lx =
      (∀ j : Option (Fin nx), lx ≤ (xNom + simplexVertex α β j) pIdx) := by
  rfl

@[simp, grind =]
theorem isVertexStageCostXFeasible_iff {nx : ℕ} (pIdx : Fin nx)
    (xNom : Fin nx → ℝ) (α : Fin nx → ℝ) (β : ℝ) (lx : ℝ) :
    IsVertexStageCostXFeasible pIdx xNom α β lx ↔
      ∀ j : Option (Fin nx), lx ≤ (xNom + simplexVertex α β j) pIdx := by
  rfl

/-- Control increment stage cost vertex constraint
`l_{u,k+1} \ge (u_{k+1}^\circ + K_{k+1} s_{k+1}^j + c_{k+1} - u_k^\circ - K_k s_k^j - c_k)^2`
(`\label{opt:mpc}`(f), `batch_bioreactor_tmpc.tex:495`). -/
def IsVertexStageCostUStepFeasible {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) : Prop :=
  ∀ j : Option (Fin nx),
    (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j) -
      (uNom + twoDofControl K c (simplexVertex α β j))) ^ 2 ≤ luNext

theorem isVertexStageCostUStepFeasible_def {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) :
    IsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext =
      (∀ j : Option (Fin nx),
        (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j) -
          (uNom + twoDofControl K c (simplexVertex α β j))) ^ 2 ≤ luNext) := by
  rfl

@[simp, grind =]
theorem isVertexStageCostUStepFeasible_iff {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) :
    IsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext ↔
      ∀ j : Option (Fin nx),
        (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j) -
          (uNom + twoDofControl K c (simplexVertex α β j))) ^ 2 ≤ luNext := by
  rfl

/-- All-pairs strengthening of the control increment stage cost constraint `\label{opt:mpc}`(f):
`l_{u,k+1} \ge (u_{k+1}^\circ + K_{k+1} s_{k+1}^{j_2} + c_{k+1} -
  u_k^\circ - K_k s_k^{j_1} - c_k)^2`
across every pair `(j_1, j_2)` of vertices of `\mathbb{S}_k` and `\mathbb{S}_{k+1}`. -/
def IsAllPairsVertexStageCostUStepFeasible {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) : Prop :=
  ∀ j₁ j₂ : Option (Fin nx),
    (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j₂) -
      (uNom + twoDofControl K c (simplexVertex α β j₁))) ^ 2 ≤ luNext

theorem isAllPairsVertexStageCostUStepFeasible_def {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) :
    IsAllPairsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext =
      (∀ j₁ j₂ : Option (Fin nx),
        (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j₂) -
          (uNom + twoDofControl K c (simplexVertex α β j₁))) ^ 2 ≤ luNext) := by
  rfl

@[simp, grind =]
theorem isAllPairsVertexStageCostUStepFeasible_iff {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) (luNext : ℝ) :
    IsAllPairsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext ↔
      ∀ j₁ j₂ : Option (Fin nx),
        (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j₂) -
          (uNom + twoDofControl K c (simplexVertex α β j₁))) ^ 2 ≤ luNext := by
  rfl

/-- All-pairs vertex control-increment feasibility implies the diagonal condition
`IsVertexStageCostUStepFeasible` (`\label{opt:mpc}`(f)). -/
theorem IsAllPairsVertexStageCostUStepFeasible.to_diag {nx : ℕ}
    {uNom uNomNext : ℝ} {K KNext : Fin nx → ℝ} {c cNext : ℝ}
    {α αNext : Fin nx → ℝ} {β βNext luNext : ℝ}
    (h : IsAllPairsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext
      α αNext β βNext luNext) :
    IsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext :=
  fun j ↦ h j j

/-- Initial control increment stage cost vertex constraint
`l_{u,0} \ge (u_0^\circ + K_0 s_0^j + c_0 - u(t - \delta))^2`
(`\label{opt:mpc}`(g), `batch_bioreactor_tmpc.tex:501`). -/
def IsVertexStageCostUInitFeasible {nx : ℕ}
    (uNom0 uPrev : ℝ) (K0 : Fin nx → ℝ) (c0 : ℝ)
    (α0 : Fin nx → ℝ) (β0 : ℝ) (lu0 : ℝ) : Prop :=
  ∀ j : Option (Fin nx),
    (uNom0 + twoDofControl K0 c0 (simplexVertex α0 β0 j) - uPrev) ^ 2 ≤ lu0

theorem isVertexStageCostUInitFeasible_def {nx : ℕ}
    (uNom0 uPrev : ℝ) (K0 : Fin nx → ℝ) (c0 : ℝ)
    (α0 : Fin nx → ℝ) (β0 : ℝ) (lu0 : ℝ) :
    IsVertexStageCostUInitFeasible uNom0 uPrev K0 c0 α0 β0 lu0 =
      (∀ j : Option (Fin nx),
        (uNom0 + twoDofControl K0 c0 (simplexVertex α0 β0 j) - uPrev) ^ 2 ≤ lu0) := by
  rfl

@[simp, grind =]
theorem isVertexStageCostUInitFeasible_iff {nx : ℕ}
    (uNom0 uPrev : ℝ) (K0 : Fin nx → ℝ) (c0 : ℝ)
    (α0 : Fin nx → ℝ) (β0 : ℝ) (lu0 : ℝ) :
    IsVertexStageCostUInitFeasible uNom0 uPrev K0 c0 α0 β0 lu0 ↔
      ∀ j : Option (Fin nx),
        (uNom0 + twoDofControl K0 c0 (simplexVertex α0 β0 j) - uPrev) ^ 2 ≤ lu0 := by
  rfl

/-- Initial tube constraints `\alpha_0 \ge x_0^\circ - x(t)` and
`\beta_0 \ge \underline{1}^\top (x(t) - x_0^\circ)` (`\label{opt:mpc}`(i)--(j),
`batch_bioreactor_tmpc.tex:504-506`). -/
def IsInitialTubeFeasible {nx : ℕ}
    (xCur xNom0 α0 : Fin nx → ℝ) (β0 : ℝ) : Prop :=
  (∀ i : Fin nx, xNom0 i - xCur i ≤ α0 i) ∧
    ∑ i : Fin nx, (xCur i - xNom0 i) ≤ β0

theorem isInitialTubeFeasible_def {nx : ℕ}
    (xCur xNom0 α0 : Fin nx → ℝ) (β0 : ℝ) :
    IsInitialTubeFeasible xCur xNom0 α0 β0 =
      ((∀ i : Fin nx, xNom0 i - xCur i ≤ α0 i) ∧
        ∑ i : Fin nx, (xCur i - xNom0 i) ≤ β0) := by
  rfl

@[simp, grind =]
theorem isInitialTubeFeasible_iff {nx : ℕ}
    (xCur xNom0 α0 : Fin nx → ℝ) (β0 : ℝ) :
    IsInitialTubeFeasible xCur xNom0 α0 β0 ↔
      (∀ i : Fin nx, xNom0 i - xCur i ≤ α0 i) ∧
        ∑ i : Fin nx, (xCur i - xNom0 i) ≤ β0 := by
  rfl

/-- Terminal window constraints `c_{N-k} = 0` and `x_{N-k}^\circ + s_{N-k}^j \le x_{\mathrm{term}}`
for all `k \in \{0, \ldots, N_{\mathrm{term}}\}` and `j \in \{0, \ldots, n_x\}`
(`\label{opt:mpc}`(k)--(l), `batch_bioreactor_tmpc.tex:511-517`). -/
def IsTerminalWindowFeasible {nx : ℕ}
    (N Nterm : ℕ) (xTerm : Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ) : Prop :=
  ∀ k ≤ Nterm,
    c (N - k) = 0 ∧
      ∀ j : Option (Fin nx), ∀ i : Fin nx,
        (xNom (N - k) + simplexVertex (α (N - k)) (β (N - k)) j) i ≤ xTerm i

theorem isTerminalWindowFeasible_def {nx : ℕ}
    (N Nterm : ℕ) (xTerm : Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ) :
    IsTerminalWindowFeasible N Nterm xTerm xNom c α β =
      (∀ k ≤ Nterm,
        c (N - k) = 0 ∧
          ∀ j : Option (Fin nx), ∀ i : Fin nx,
            (xNom (N - k) + simplexVertex (α (N - k)) (β (N - k)) j) i ≤ xTerm i) := by
  rfl

@[simp, grind =]
theorem isTerminalWindowFeasible_iff {nx : ℕ}
    (N Nterm : ℕ) (xTerm : Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ) :
    IsTerminalWindowFeasible N Nterm xTerm xNom c α β ↔
      ∀ k ≤ Nterm,
        c (N - k) = 0 ∧
          ∀ j : Option (Fin nx), ∀ i : Fin nx,
            (xNom (N - k) + simplexVertex (α (N - k)) (β (N - k)) j) i ≤ xTerm i := by
  rfl

/-- Full feasibility specification for the nominal DC-TMPC convex program `\label{opt:mpc}`(b)--(l)
(`batch_bioreactor_tmpc.tex:475-518`) over horizon `N` and terminal window `N_{\mathrm{term}}`. -/
def IsNominalMPCFeasible {nx : ℕ} (N Nterm : ℕ) (pIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (δ : ℝ) (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (lx lu : ℕ → ℝ) : Prop :=
  (∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k)) ∧
    (∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
        wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) ∧
    (∀ k < N, IsVertexStageCostXFeasible pIdx (xNom k) (α k) (β k) (lx k)) ∧
    (∀ k < N,
      IsVertexStageCostUStepFeasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
        (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)) (lu (k + 1))) ∧
    IsVertexStageCostUInitFeasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0) (lu 0) ∧
    IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0) ∧
    IsTerminalWindowFeasible N Nterm xTerm xNom c α β

theorem isNominalMPCFeasible_def {nx : ℕ} (N Nterm : ℕ) (pIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (δ : ℝ) (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (lx lu : ℕ → ℝ) :
    IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
        xCur uPrev xTerm c α β lx lu =
      ((∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k)) ∧
        (∀ k < N,
          IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
            wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) ∧
        (∀ k < N, IsVertexStageCostXFeasible pIdx (xNom k) (α k) (β k) (lx k)) ∧
        (∀ k < N,
          IsVertexStageCostUStepFeasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
            (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)) (lu (k + 1))) ∧
        IsVertexStageCostUInitFeasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0) (lu 0) ∧
        IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0) ∧
        IsTerminalWindowFeasible N Nterm xTerm xNom c α β) := by
  rfl

/-- Canonical state stage-cost hypograph variable
`l_{x,k} = \min_j (x_k^\circ + s_k^j)_{\mathrm{pIdx}}` satisfying `\label{opt:mpc}`(e). -/
noncomputable def canonicalStageCostX {nx : ℕ} (pIdx : Fin nx)
    (xNom : Fin nx → ℝ) (α : Fin nx → ℝ) (β : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Option (Fin nx) ↦
    (xNom + simplexVertex α β j) pIdx

theorem canonicalStageCostX_feasible {nx : ℕ} (pIdx : Fin nx)
    (xNom : Fin nx → ℝ) (α : Fin nx → ℝ) (β : ℝ) :
    IsVertexStageCostXFeasible pIdx xNom α β (canonicalStageCostX pIdx xNom α β) :=
  fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)

/-- Canonical initial control-increment stage-cost epigraph variable `l_{u,0}` satisfying
`\label{opt:mpc}`(g). -/
noncomputable def canonicalStageCostUInit {nx : ℕ}
    (uNom0 uPrev : ℝ) (K0 : Fin nx → ℝ) (c0 : ℝ) (α0 : Fin nx → ℝ) (β0 : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
    (uNom0 + twoDofControl K0 c0 (simplexVertex α0 β0 j) - uPrev) ^ 2

theorem canonicalStageCostUInit_feasible {nx : ℕ}
    (uNom0 uPrev : ℝ) (K0 : Fin nx → ℝ) (c0 : ℝ) (α0 : Fin nx → ℝ) (β0 : ℝ) :
    IsVertexStageCostUInitFeasible uNom0 uPrev K0 c0 α0 β0
      (canonicalStageCostUInit uNom0 uPrev K0 c0 α0 β0) :=
  fun j ↦ Finset.le_sup' (f := fun r : Option (Fin nx) ↦
    (uNom0 + twoDofControl K0 c0 (simplexVertex α0 β0 r) - uPrev) ^ 2) (Finset.mem_univ j)

/-- Canonical step control-increment stage-cost epigraph variable `l_{u,k+1}` satisfying
`\label{opt:mpc}`(f). -/
noncomputable def canonicalStageCostUStep {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Option (Fin nx) ↦
    (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j) -
      (uNom + twoDofControl K c (simplexVertex α β j))) ^ 2

theorem canonicalStageCostUStep_feasible {nx : ℕ}
    (uNom uNomNext : ℝ) (K KNext : Fin nx → ℝ) (c cNext : ℝ)
    (α αNext : Fin nx → ℝ) (β βNext : ℝ) :
    IsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext
      (canonicalStageCostUStep uNom uNomNext K KNext c cNext α αNext β βNext) :=
  fun j ↦ Finset.le_sup' (f := fun r : Option (Fin nx) ↦
    (uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext r) -
      (uNom + twoDofControl K c (simplexVertex α β r))) ^ 2) (Finset.mem_univ j)

/-- Any core tube-feasible triple `(c, \alpha, \beta)` satisfying `(11b)--(11d), (11i)--(11l)`
extends canonically to a full `IsNominalMPCFeasible` tuple `(c, \alpha, \beta, l_x, l_u)`. -/
theorem isNominalMPCFeasible_of_core {nx : ℕ} (N Nterm : ℕ) (pIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ)
    (δ : ℝ) (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
        wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm xNom c α β) :
    ∃ lx lu : ℕ → ℝ,
      IsNominalMPCFeasible N Nterm pIdx X U δ f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
        xCur uPrev xTerm c α β lx lu := by
  refine ⟨fun k ↦ canonicalStageCostX pIdx (xNom k) (α k) (β k),
    fun k ↦ match k with
      | 0 => canonicalStageCostUInit (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0)
      | m + 1 => canonicalStageCostUStep (uNom m) (uNom (m + 1)) (K m) (K (m + 1))
          (c m) (c (m + 1)) (α m) (α (m + 1)) (β m) (β (m + 1)),
    ⟨hxu, htube, fun k _ ↦ canonicalStageCostX_feasible pIdx (xNom k) (α k) (β k),
      fun k _ ↦ canonicalStageCostUStep_feasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
        (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)),
      canonicalStageCostUInit_feasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0),
      hinit, hterm⟩⟩

/-! ### 2. Terminal Shutdown Parameters -/

/-- Concrete terminal state bound `x_{\mathrm{term}} = (3.7, 0.1, 3, 5)` identifying the
low-substrate bioreactor shutdown regime (`S \le 0.1` g/L, `batch_bioreactor_tmpc.tex:536-539`). -/
def terminalStateBound : Fin 4 → ℝ :=
  ![3.7, 0.1, 3, 5]

theorem terminalStateBound_def :
    terminalStateBound = ![3.7, 0.1, 3, 5] := by
  rfl

@[simp, grind =]
theorem terminalStateBound_zero : terminalStateBound 0 = 3.7 := by
  rfl

@[simp, grind =]
theorem terminalStateBound_one : terminalStateBound 1 = 0.1 := by
  rfl

@[simp, grind =]
theorem terminalStateBound_two : terminalStateBound 2 = 3 := by
  rfl

@[simp, grind =]
theorem terminalStateBound_three : terminalStateBound 3 = 5 := by
  rfl

/-- `terminalStateBound` belongs to the state constraint set `\mathbb{X}`
(`batch_bioreactor_tmpc.tex:531, 538`). -/
theorem terminalStateBound_mem_stateConstraintSet :
    terminalStateBound ∈ stateConstraintSet := by
  rw [mem_stateConstraintSet_iff]
  constructor
  · intro i; fin_cases i <;> norm_num [terminalStateBound]
  · intro i; fin_cases i <;> simp [terminalStateBound]; norm_num

/-- Concrete terminal horizon length `N_{\mathrm{term}} = 5` hours
(`batch_bioreactor_tmpc.tex:538`). -/
def terminalHorizon : ℕ :=
  5

theorem terminalHorizon_def : terminalHorizon = 5 := by
  rfl

/-- Concrete terminal reference feed rate `u^r = 0.01` L/h maintaining `x \le x_{\mathrm{term}}`
(`batch_bioreactor_tmpc.tex:566`). -/
def terminalRefControl : ℝ :=
  0.01

theorem terminalRefControl_def : terminalRefControl = 0.01 := by
  rfl

/-- The terminal reference control `u^r = 0.01` belongs to `\mathbb{U} = [0, 0.2]`. -/
theorem terminalRefControl_mem_controlConstraintSet :
    terminalRefControl ∈ controlConstraintSet := by
  rw [mem_controlConstraintSet_iff]
  norm_num [terminalRefControl]

/-! ### 3. Structural Properties and Finite-Horizon Tube Guarantees -/

/-- **Initial Tube Inclusion Theorem** (`batch_bioreactor_tmpc.tex:529`):
The initial constraints `\label{opt:mpc}`(i)--(j) hold if and only if the initial state perturbation
`s_0 = x(t) - x_0^\circ` belongs to the initial simplex `\mathbb{S}(\alpha_0, \beta_0)`. -/
theorem initial_perturbation_mem_simplexTube {nx : ℕ}
    (xCur xNom0 α0 : Fin nx → ℝ) (β0 : ℝ) :
    IsInitialTubeFeasible xCur xNom0 α0 β0 ↔ xCur - xNom0 ∈ simplexTube α0 β0 := by
  rw [isInitialTubeFeasible_iff, mem_simplexTube_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h i ↦ by simp only [Pi.sub_apply]; linarith [h i],
         fun h i ↦ by have hi := h i; simp only [Pi.sub_apply] at hi; linarith⟩

/-- **Robust State and Control Constraint Satisfaction Theorem** (`batch_bioreactor_tmpc.tex:524`):
When `\mathbb{X}` and `\mathbb{U}` are convex sets and the vertex constraints
`\label{opt:mpc}`(b) hold at the `n_x + 1` vertices `s_k^j` of `\mathbb{S}(\alpha_k, \beta_k)`,
every state perturbation `s \in \mathbb{S}(\alpha_k, \beta_k)` satisfies
`x_k^\circ + s \in \mathbb{X}` and `u_k^\circ + K_k s + c_k \in \mathbb{U}`. -/
theorem state_control_mem_of_isVertexStateInputFeasible {nx : ℕ}
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ} {c : ℝ}
    {α : Fin nx → ℝ} {β : ℝ}
    (hvert : IsVertexStateInputFeasible X U xNom uNom K c α β)
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β) :
    xNom + s ∈ X ∧ uNom + twoDofControl K c s ∈ U := by
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := eq_sum_simplexVertex_of_mem_simplexTube hs
  constructor
  · have hcomb :
        ∑ j : Option (Fin nx), w j • (xNom + simplexVertex α β j) ∈ X :=
      hX.sum_mem (fun j _ ↦ hw_nonneg j) hw_sum (fun j _ ↦ (hvert j).1)
    have hsum_eq :
        ∑ j : Option (Fin nx), w j • (xNom + simplexVertex α β j) = xNom + s := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_sum, one_smul, hw_eq]
    rwa [hsum_eq] at hcomb
  · have hcomb :
        ∑ j : Option (Fin nx),
          w j • (uNom + twoDofControl K c (simplexVertex α β j)) ∈ U :=
      hU.sum_mem (fun j _ ↦ hw_nonneg j) hw_sum (fun j _ ↦ (hvert j).2)
    have hsum_eq :
        ∑ j : Option (Fin nx),
          w j • (uNom + twoDofControl K c (simplexVertex α β j)) =
            uNom + twoDofControl K c s := by
      have hdot :
          ∑ j : Option (Fin nx), w j * (K ⬝ᵥ simplexVertex α β j) = K ⬝ᵥ s := by
        rw [← hw_eq]
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hlin :
          ∑ j : Option (Fin nx),
            w j * (uNom + (K ⬝ᵥ simplexVertex α β j + c)) =
              (∑ j : Option (Fin nx), w j) * (uNom + c) +
                ∑ j : Option (Fin nx), w j * (K ⬝ᵥ simplexVertex α β j) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp only [twoDofControl_apply, smul_eq_mul]
      rw [hlin, hw_sum, one_mul, hdot]
      ring
    rwa [hsum_eq] at hcomb

/-- **Stage Cost Lower Bound on Product Concentration** (`batch_bioreactor_tmpc.tex:522`):
When the vertex constraint `\label{opt:mpc}`(e) holds
(`l_{x,k} \le e_{\mathrm{pIdx}}^\top (x_k^\circ + s_k^j)` for all `j`), `l_{x,k}` is a guaranteed
lower bound on `(x_k^\circ + s)_{\mathrm{pIdx}}` for all `s \in \mathbb{S}(\alpha_k, \beta_k)`. -/
theorem stageCostX_le_state_coord_of_mem_simplexTube {nx : ℕ} (pIdx : Fin nx)
    {xNom : Fin nx → ℝ} {α : Fin nx → ℝ} {β : ℝ} {lx : ℝ}
    (hvert : IsVertexStageCostXFeasible pIdx xNom α β lx)
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β) :
    lx ≤ (xNom + s) pIdx := by
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := eq_sum_simplexVertex_of_mem_simplexTube hs
  have hsum :
      ∑ j : Option (Fin nx), w j * lx ≤
        ∑ j : Option (Fin nx), w j * (xNom + simplexVertex α β j) pIdx :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hw_nonneg j)
  rw [← Finset.sum_mul, hw_sum, one_mul] at hsum
  refine hsum.trans_eq ?_
  have hs_idx :
      (∑ j : Option (Fin nx), w j • simplexVertex α β j) pIdx = s pIdx := by
    rw [hw_eq]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs_idx ⊢
  have hsplit :
      ∑ j : Option (Fin nx), w j * (xNom pIdx + simplexVertex α β j pIdx) =
        (∑ j : Option (Fin nx), w j) * xNom pIdx +
          ∑ j : Option (Fin nx), w j * simplexVertex α β j pIdx := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hw_sum, one_mul, hs_idx]

/-- **Initial Control Increment Stage Cost Upper Bound** (`batch_bioreactor_tmpc.tex:501, 522`):
When `\label{opt:mpc}`(g) holds at all vertices `s_0^j` of `\mathbb{S}(\alpha_0, \beta_0)`,
`(u_0^\circ + K_0 s_0 + c_0 - u(t - \delta))^2 \le l_{u,0}` holds for every
`s_0 \in \mathbb{S}(\alpha_0, \beta_0)`. -/
theorem controlIncrement_sq_le_stageCostU0_of_mem_simplexTube {nx : ℕ}
    {uNom0 uPrev : ℝ} {K0 : Fin nx → ℝ} {c0 : ℝ}
    {α0 : Fin nx → ℝ} {β0 : ℝ} {lu0 : ℝ}
    (hvert : IsVertexStageCostUInitFeasible uNom0 uPrev K0 c0 α0 β0 lu0)
    {s0 : Fin nx → ℝ} (hs0 : s0 ∈ simplexTube α0 β0) :
    (uNom0 + twoDofControl K0 c0 s0 - uPrev) ^ 2 ≤ lu0 := by
  have hαβ : 0 ≤ β0 + ∑ i : Fin nx, α0 i := nonneg_beta_add_sum_alpha_of_mem_simplexTube hs0
  let Ψ : (Fin nx → ℝ) → ℝ := fun s ↦ (uNom0 + twoDofControl K0 c0 s - uPrev) ^ 2
  have hΨ : ConvexOn ℝ (simplexTube α0 β0) Ψ := by
    refine ⟨convex_simplexTube α0 β0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Ψ, twoDofControl_apply, smul_eq_mul]
    have hdot : K0 ⬝ᵥ (a • x + b • y) = a * (K0 ⬝ᵥ x) + b * (K0 ⬝ᵥ y) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hconst : uNom0 + c0 - uPrev = a * (uNom0 + c0 - uPrev) + b * (uNom0 + c0 - uPrev) := by
      rw [← add_mul, hab, one_mul]
    have hlin :
        uNom0 + (K0 ⬝ᵥ (a • x + b • y) + c0) - uPrev =
          a * (uNom0 + (K0 ⬝ᵥ x + c0) - uPrev) + b * (uNom0 + (K0 ⬝ᵥ y + c0) - uPrev) := by
      rw [hdot]; linarith
    rw [hlin]
    have hdiff :
        0 ≤ a * b *
          ((uNom0 + (K0 ⬝ᵥ x + c0) - uPrev) - (uNom0 + (K0 ⬝ᵥ y + c0) - uPrev)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have h1 : a = 1 - b := by linarith
    subst h1
    nlinarith
  exact (forall_mem_simplexTube_le_iff_vertices hαβ hΨ lu0).mpr hvert s0 hs0

/-- **Matched-Weight Control Increment Bound for `\label{opt:mpc}`(f)**
(`batch_bioreactor_tmpc.tex:495`):
When `s_k` and `s_{k+1}` share common barycentric vertex weights `w` on `\mathbb{S}_k` and
`\mathbb{S}_{k+1}`, the single-index vertex constraint `IsVertexStageCostUStepFeasible` implies
`(u_{k+1} - u_k)^2 \le l_{u,k+1}`. -/
theorem controlIncrement_sq_le_stageCostU_step_matched {nx : ℕ}
    {uNom uNomNext : ℝ} {K KNext : Fin nx → ℝ} {c cNext : ℝ}
    {α αNext : Fin nx → ℝ} {β βNext luNext : ℝ}
    (hvert : IsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext α αNext β βNext luNext)
    {w : Option (Fin nx) → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_sum : ∑ j : Option (Fin nx), w j = 1) :
    let s := ∑ j : Option (Fin nx), w j • simplexVertex α β j
    let sNext := ∑ j : Option (Fin nx), w j • simplexVertex αNext βNext j
    (uNomNext + twoDofControl KNext cNext sNext - (uNom + twoDofControl K c s)) ^ 2 ≤ luNext := by
  intro s sNext
  let d : Option (Fin nx) → ℝ := fun j ↦
    uNomNext + twoDofControl KNext cNext (simplexVertex αNext βNext j) -
      (uNom + twoDofControl K c (simplexVertex α β j))
  have hlin :
      uNomNext + twoDofControl KNext cNext sNext - (uNom + twoDofControl K c s) =
        ∑ j : Option (Fin nx), w j * d j := by
    have hdot₁ : K ⬝ᵥ s = ∑ j, w j * (K ⬝ᵥ simplexVertex α β j) := by
      simp only [s, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hdot₂ : KNext ⬝ᵥ sNext = ∑ j, w j * (KNext ⬝ᵥ simplexVertex αNext βNext j) := by
      simp only [sNext, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    simp only [d, twoDofControl_apply]
    rw [hdot₁, hdot₂]
    have hsplit :
        ∑ j : Option (Fin nx),
          w j * (uNomNext + (KNext ⬝ᵥ simplexVertex αNext βNext j + cNext) -
            (uNom + (K ⬝ᵥ simplexVertex α β j + c))) =
          (∑ j, w j) * (uNomNext + cNext - (uNom + c)) +
            ∑ j, w j * (KNext ⬝ᵥ simplexVertex αNext βNext j) -
            ∑ j, w j * (K ⬝ᵥ simplexVertex α β j) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsplit, hw_sum, one_mul]
    ring
  rw [hlin]
  have hsq : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hdiff : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have ha' : a = 1 - b := by linarith
    subst ha'
    simp only [smul_eq_mul]
    nlinarith
  have hjensen := hsq.map_sum_le (t := Finset.univ) (w := w) (p := d)
    (fun j _ ↦ hw_nonneg j) hw_sum (fun _ _ ↦ mem_univ _)
  refine hjensen.trans ?_
  calc ∑ j : Option (Fin nx), w j * (d j) ^ 2
      ≤ ∑ j : Option (Fin nx), w j * luNext :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hw_nonneg j)
    _ = (∑ j : Option (Fin nx), w j) * luNext := (Finset.sum_mul _ _ _).symm
    _ = luNext := by rw [hw_sum, one_mul]

/-- **All-Pairs Control Increment Stage Cost Bound** (`batch_bioreactor_tmpc.tex:495`):
When `IsAllPairsVertexStageCostUStepFeasible` holds, `(u_{k+1} - u_k)^2 \le l_{u,k+1}` holds for
**every** pair of independent perturbations `s_k \in \mathbb{S}(\alpha_k, \beta_k)` and
`s_{k+1} \in \mathbb{S}(\alpha_{k+1}, \beta_{k+1})`. -/
theorem controlIncrement_sq_le_stageCostU_step_of_allPairs {nx : ℕ}
    {uNom uNomNext : ℝ} {K KNext : Fin nx → ℝ} {c cNext : ℝ}
    {α αNext : Fin nx → ℝ} {β βNext luNext : ℝ}
    (hvert : IsAllPairsVertexStageCostUStepFeasible uNom uNomNext K KNext c cNext
      α αNext β βNext luNext)
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {sNext : Fin nx → ℝ} (hsNext : sNext ∈ simplexTube αNext βNext) :
    (uNomNext + twoDofControl KNext cNext sNext - (uNom + twoDofControl K c s)) ^ 2 ≤ luNext := by
  have hαβ : 0 ≤ β + ∑ i : Fin nx, α i := nonneg_beta_add_sum_alpha_of_mem_simplexTube hs
  have hαβNext : 0 ≤ βNext + ∑ i : Fin nx, αNext i :=
    nonneg_beta_add_sum_alpha_of_mem_simplexTube hsNext
  have hstep₁ : ∀ j₁ : Option (Fin nx),
      (uNomNext + twoDofControl KNext cNext sNext -
        (uNom + twoDofControl K c (simplexVertex α β j₁))) ^ 2 ≤ luNext := by
    intro j₁
    let u₁ := uNom + twoDofControl K c (simplexVertex α β j₁)
    let Φ : (Fin nx → ℝ) → ℝ := fun z ↦ (uNomNext + twoDofControl KNext cNext z - u₁) ^ 2
    have hΦ : ConvexOn ℝ (simplexTube αNext βNext) Φ := by
      refine ⟨convex_simplexTube αNext βNext, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hdot : KNext ⬝ᵥ (a • x + b • y) = a * (KNext ⬝ᵥ x) + b * (KNext ⬝ᵥ y) := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hconst :
          uNomNext + cNext - u₁ = a * (uNomNext + cNext - u₁) + b * (uNomNext + cNext - u₁) := by
        rw [← add_mul, hab, one_mul]
      have hlin : uNomNext + twoDofControl KNext cNext (a • x + b • y) - u₁ =
          a * (uNomNext + twoDofControl KNext cNext x - u₁) +
            b * (uNomNext + twoDofControl KNext cNext y - u₁) := by
        simp only [twoDofControl_apply]
        rw [hdot]
        linarith
      dsimp only [Φ]
      simp only [smul_eq_mul]
      rw [hlin]
      have hdiff : 0 ≤ a * b * ((uNomNext + twoDofControl KNext cNext x - u₁) -
          (uNomNext + twoDofControl KNext cNext y - u₁)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have ha' : a = 1 - b := by linarith
      subst ha'
      nlinarith
    exact (forall_mem_simplexTube_le_iff_vertices hαβNext hΦ luNext).mpr (fun j₂ ↦ hvert j₁ j₂)
      sNext hsNext
  let u₂ := uNomNext + twoDofControl KNext cNext sNext
  let Ψ : (Fin nx → ℝ) → ℝ := fun z ↦ (u₂ - (uNom + twoDofControl K c z)) ^ 2
  have hΨ : ConvexOn ℝ (simplexTube α β) Ψ := by
    refine ⟨convex_simplexTube α β, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hdot : K ⬝ᵥ (a • x + b • y) = a * (K ⬝ᵥ x) + b * (K ⬝ᵥ y) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hconst : u₂ - (uNom + c) = a * (u₂ - (uNom + c)) + b * (u₂ - (uNom + c)) := by
      rw [← add_mul, hab, one_mul]
    have hlin : u₂ - (uNom + twoDofControl K c (a • x + b • y)) =
        a * (u₂ - (uNom + twoDofControl K c x)) +
          b * (u₂ - (uNom + twoDofControl K c y)) := by
      simp only [twoDofControl_apply]
      rw [hdot]
      linarith
    dsimp only [Ψ]
    simp only [smul_eq_mul]
    rw [hlin]
    have hdiff : 0 ≤ a * b * ((u₂ - (uNom + twoDofControl K c x)) -
        (u₂ - (uNom + twoDofControl K c y))) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have ha' : a = 1 - b := by linarith
    subst ha'
    nlinarith
  exact (forall_mem_simplexTube_le_iff_vertices hαβ hΨ luNext).mpr hstep₁ s hs

/-- **MPC Objective Trajectory Lower-Bound Theorem** (`\label{opt:mpc}`(a),(e)--(g),
`batch_bioreactor_tmpc.tex:472-502, 522`):
When `\gamma \ge 0`, every feasible objective value `mpcObjective N \gamma l_x l_u` is a
guaranteed lower bound on the penalized product payoff
`\sum_{k=0}^N (x_k)_{\mathrm{pIdx}} - \gamma \sum_{k=0}^N (\Delta u_k)^2` across any
perturbation trajectory `\{s_k\}_{k=0:N}` inside `\{\mathbb{S}_k\}_{k=0:N}`. -/
theorem mpcObjective_le_trajectory_bound {nx : ℕ} (N : ℕ) (pIdx : Fin nx)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ)
    (α : ℕ → Fin nx → ℝ) (β lx lu : ℕ → ℝ) (uPrev : ℝ)
    (s : ℕ → Fin nx → ℝ)
    (hs : ∀ k ≤ N, s k ∈ simplexTube (α k) (β k))
    (hlx : ∀ k ≤ N, IsVertexStageCostXFeasible pIdx (xNom k) (α k) (β k) (lx k))
    (hlu0 : IsVertexStageCostUInitFeasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0) (lu 0))
    (hlustep : ∀ k < N,
      IsAllPairsVertexStageCostUStepFeasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
        (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)) (lu (k + 1))) :
    mpcObjective N γ lx lu ≤
      (∑ k ∈ Finset.range (N + 1), (xNom k + s k) pIdx) -
        γ * ((uNom 0 + twoDofControl (K 0) (c 0) (s 0) - uPrev) ^ 2 +
          ∑ k ∈ Finset.range N,
            (uNom (k + 1) + twoDofControl (K (k + 1)) (c (k + 1)) (s (k + 1)) -
              (uNom k + twoDofControl (K k) (c k) (s k))) ^ 2) := by
  have hx_sum :
      ∑ k ∈ Finset.range (N + 1), lx k ≤
        ∑ k ∈ Finset.range (N + 1), (xNom k + s k) pIdx := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact stageCostX_le_state_coord_of_mem_simplexTube pIdx (hlx k hkN) (hs k hkN)
  have hu_step_sum :
      ∑ k ∈ Finset.range N,
        (uNom (k + 1) + twoDofControl (K (k + 1)) (c (k + 1)) (s (k + 1)) -
          (uNom k + twoDofControl (K k) (c k) (s k))) ^ 2 ≤
        ∑ k ∈ Finset.range N, lu (k + 1) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    exact controlIncrement_sq_le_stageCostU_step_of_allPairs (hlustep k hkN)
      (hs k (Nat.le_of_lt hkN)) (hs (k + 1) (Nat.succ_le_of_lt hkN))
  have hu0_le := controlIncrement_sq_le_stageCostU0_of_mem_simplexTube hlu0 (hs 0 (Nat.zero_le N))
  have hlu_split :
      ∑ k ∈ Finset.range (N + 1), lu k = lu 0 + ∑ k ∈ Finset.range N, lu (k + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have hobj_split :
      mpcObjective N γ lx lu =
        (∑ k ∈ Finset.range (N + 1), lx k) - γ * ∑ k ∈ Finset.range (N + 1), lu k := by
    simp only [mpcObjective_def, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hobj_split, hlu_split]
  have hpen :
      γ * ((uNom 0 + twoDofControl (K 0) (c 0) (s 0) - uPrev) ^ 2 +
        ∑ k ∈ Finset.range N,
          (uNom (k + 1) + twoDofControl (K (k + 1)) (c (k + 1)) (s (k + 1)) -
            (uNom k + twoDofControl (K k) (c k) (s k))) ^ 2) ≤
      γ * (lu 0 + ∑ k ∈ Finset.range N, lu (k + 1)) :=
    mul_le_mul_of_nonneg_left (add_le_add hu0_le hu_step_sum) hγ
  linarith

/-- Terminal state bound satisfaction across the entire terminal simplex tube:
when `IsTerminalWindowFeasible` holds, every perturbation
`s \in \mathbb{S}(\alpha_{N-k}, \beta_{N-k})` for `k \le N_{\mathrm{term}}` satisfies
`x_{N-k}^\circ + s \le x_{\mathrm{term}}` (`batch_bioreactor_tmpc.tex:516, 531`). -/
theorem terminal_state_le_of_mem_simplexTube {nx : ℕ}
    {N Nterm : ℕ} {xTerm : Fin nx → ℝ}
    {xNom : ℕ → Fin nx → ℝ} {c : ℕ → ℝ} {α : ℕ → Fin nx → ℝ} {β : ℕ → ℝ}
    (hterm : IsTerminalWindowFeasible N Nterm xTerm xNom c α β)
    {k : ℕ} (hk : k ≤ Nterm) {s : Fin nx → ℝ} (hs : s ∈ simplexTube (α (N - k)) (β (N - k)))
    (i : Fin nx) :
    (xNom (N - k) + s) i ≤ xTerm i := by
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := eq_sum_simplexVertex_of_mem_simplexTube hs
  have hsum :
      ∑ j : Option (Fin nx),
        w j * (xNom (N - k) + simplexVertex (α (N - k)) (β (N - k)) j) i ≤
          ∑ j : Option (Fin nx), w j * xTerm i :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left ((hterm k hk).2 j i) (hw_nonneg j)
  rw [← Finset.sum_mul, hw_sum, one_mul] at hsum
  refine (le_of_eq ?_).trans hsum
  have hs_idx :
      (∑ j : Option (Fin nx), w j • simplexVertex (α (N - k)) (β (N - k)) j) i = s i := by
    rw [hw_eq]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs_idx ⊢
  have hsplit :
      ∑ j : Option (Fin nx),
        w j * (xNom (N - k) i + simplexVertex (α (N - k)) (β (N - k)) j i) =
          (∑ j : Option (Fin nx), w j) * xNom (N - k) i +
            ∑ j : Option (Fin nx), w j * simplexVertex (α (N - k)) (β (N - k)) j i := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hw_sum, one_mul, hs_idx]

/-- Multi-step state perturbation trajectory `\{s_k\}_{k \ge 0}` driven by disturbance sequence
`w : ℕ → Fin nx → ℝ` under 2-DOF control `v_k = K_k s_k + c_k` around nominal trajectory
`\{x_k^\circ, u_k^\circ\}` (`batch_bioreactor_tmpc.tex:367-370`). -/
def dcPerturbationRollout {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (w : ℕ → Fin nx → ℝ)
    (s0 : Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => s0
  | k + 1 =>
    let sk := dcPerturbationRollout δ f₁ f₂ xNom uNom K c w s0 k
    dcPerturbationStep δ f₁ f₂ (xNom k) (uNom k) sk (twoDofControl (K k) (c k) sk) (w k)

@[simp, grind =]
theorem dcPerturbationRollout_zero {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (w : ℕ → Fin nx → ℝ)
    (s0 : Fin nx → ℝ) :
    dcPerturbationRollout δ f₁ f₂ xNom uNom K c w s0 0 = s0 := by
  rfl

@[simp, grind =]
theorem dcPerturbationRollout_succ {nx : ℕ} (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ) (w : ℕ → Fin nx → ℝ)
    (s0 : Fin nx → ℝ) (k : ℕ) :
    dcPerturbationRollout δ f₁ f₂ xNom uNom K c w s0 (k + 1) =
      dcPerturbationStep δ f₁ f₂ (xNom k) (uNom k)
        (dcPerturbationRollout δ f₁ f₂ xNom uNom K c w s0 k)
        (twoDofControl (K k) (c k) (dcPerturbationRollout δ f₁ f₂ xNom uNom K c w s0 k))
        (w k) := by
  rfl

/-- **Inductive Horizon Simplex Tube Containment Theorem** (`batch_bioreactor_tmpc.tex:526, 529`):
If the initial constraints `\label{opt:mpc}`(i)--(j) hold at `k = 0` and the vertex tube
constraints `\label{opt:mpc}`(c)--(d) hold for all `0 \le k < N`, then for every disturbance
sequence `w` with `w_{\min} \le w_k` and `\underline{1}^\top w_k \le w_{\max}`, the state
perturbation `s_k` belongs to `\mathbb{S}(\alpha_k, \beta_k)` for all `0 \le k \le N`. -/
theorem nominal_mpc_tube_invariance {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ)
    (hf₁_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₂_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₁_lb : ∀ k < N, IsFirstOrderLowerBound δ f₁ (xNom k) (uNom k) (K k) (F₁ k) (B₁ k))
    (hf₂_lb : ∀ k < N, IsFirstOrderLowerBound δ f₂ (xNom k) (uNom k) (K k) (F₂ k) (B₂ k))
    (hw_min : ∀ k < N, ∀ i : Fin nx, wMinVec i ≤ w k i)
    (hw_max : ∀ k < N, ∑ i : Fin nx, w k i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (htube : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
        wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) :
    ∀ k ≤ N,
      dcPerturbationRollout δ f₁ f₂ xNom uNom K c w (xCur - xNom 0) k ∈
        simplexTube (α k) (β k) := by
  intro k hk
  induction k with
  | zero =>
    rw [dcPerturbationRollout_zero]
    exact (initial_perturbation_mem_simplexTube xCur (xNom 0) (α 0) (β 0)).mp hinit
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hsk := ih (Nat.le_of_lt hkN)
    rw [dcPerturbationRollout_succ]
    exact simplexTube_step_of_vertex_constraints hδ f₁ f₂ (xNom k) (uNom k) (K k)
      (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (c k)
      (hf₁_conv k hkN) (hf₂_conv k hkN) (hf₁_lb k hkN) (hf₂_lb k hkN)
      hsk (hw_min k hkN) (hw_max k hkN) (htube k hkN).1 (htube k hkN).2

/-- **Robust Horizon State and Control Constraint Satisfaction**
(`batch_bioreactor_tmpc.tex:524, 526, 589`):
Under the hypotheses of `nominal_mpc_tube_invariance` and the vertex state/input constraints
`\label{opt:mpc}`(b) on convex constraint sets `\mathbb{X}, \mathbb{U}`, every predicted state
`x_k = x_k^\circ + s_k` and control input `u_k = u_k^\circ + K_k s_k + c_k` along the horizon
`0 \le k < N` satisfies `(x_k, u_k) \in \mathbb{X} \times \mathbb{U}` for all disturbance
realizations. -/
theorem nominal_mpc_trajectory_state_control_constraints {nx : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ)
    (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) (w : ℕ → Fin nx → ℝ)
    (hf₁_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₂_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₁_lb : ∀ k < N, IsFirstOrderLowerBound δ f₁ (xNom k) (uNom k) (K k) (F₁ k) (B₁ k))
    (hf₂_lb : ∀ k < N, IsFirstOrderLowerBound δ f₂ (xNom k) (uNom k) (K k) (F₂ k) (B₂ k))
    (hw_min : ∀ k < N, ∀ i : Fin nx, wMinVec i ≤ w k i)
    (hw_max : ∀ k < N, ∑ i : Fin nx, w k i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N,
      IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsVertexTubeStepFeasible δ f₁ f₂ (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k)
        wMinVec wMax (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) :
    ∀ k < N,
      let sk := dcPerturbationRollout δ f₁ f₂ xNom uNom K c w (xCur - xNom 0) k
      xNom k + sk ∈ X ∧ uNom k + twoDofControl (K k) (c k) sk ∈ U := by
  intro k hk
  have hsk := nominal_mpc_tube_invariance hδ N f₁ f₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax c α β
    xCur w hf₁_conv hf₂_conv hf₁_lb hf₂_lb hw_min hw_max hinit htube k (Nat.le_of_lt hk)
  exact state_control_mem_of_isVertexStateInputFeasible hX hU (hxu k hk) hsk

/-- **Closed-Loop Sampling-Instant Constraint Satisfaction** (`batch_bioreactor_tmpc.tex:589-591`):
At any sampling instant `t = n \delta`, any feasible solution of `\label{opt:mpc}` (even after a
single iteration) satisfies `x(t) \in \mathbb{X}` and the applied control input
`u(t) = u_0^\circ + K_0 (x(t) - x_0^\circ) + c_0 \in \mathbb{U}`. -/
theorem nominal_mpc_closed_loop_step_constraints {nx : ℕ}
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {xCur xNom0 : Fin nx → ℝ} {uNom0 : ℝ} {K0 : Fin nx → ℝ} {c0 : ℝ}
    {α0 : Fin nx → ℝ} {β0 : ℝ}
    (hinit : IsInitialTubeFeasible xCur xNom0 α0 β0)
    (hxu0 : IsVertexStateInputFeasible X U xNom0 uNom0 K0 c0 α0 β0) :
    xCur ∈ X ∧ uNom0 + twoDofControl K0 c0 (xCur - xNom0) ∈ U := by
  have hs0 : xCur - xNom0 ∈ simplexTube α0 β0 :=
    (initial_perturbation_mem_simplexTube xCur xNom0 α0 β0).mp hinit
  have hpair := state_control_mem_of_isVertexStateInputFeasible hX hU hxu0 hs0
  have hx_eq : xNom0 + (xCur - xNom0) = xCur := add_sub_cancel xNom0 xCur
  rw [hx_eq] at hpair
  exact hpair

end Papers.arxiv_2502_01488
