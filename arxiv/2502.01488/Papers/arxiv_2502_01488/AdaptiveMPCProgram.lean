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

public import Papers.arxiv_2502_01488.AdaptiveMPC

/-!
# Adaptive DC-TMPC Program, Convexity, and Finite-Horizon Tube Invariance

Formalizes the adaptive DC-TMPC optimization program (`\label{opt:mpc}` with
`\label{eq:robust_tube_constraints}`(a)--(b)), kinetic parameter recovery for nominal rollout
updates, SOCP convexity of the feasible set in `(c, \alpha, \beta, l_x, l_u)`, and finite-horizon
adaptive tube invariance and robust constraint satisfaction from Section 5 of
Niels Krausch, Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and Mariano Nicolas Cruz Bournazou,
*"Deep learning adaptive Model Predictive Control of Fed-Batch Cultivations"* (`arXiv:2502.01488v2`,
`batch_bioreactor_tmpc.tex:677-712, 724`). Recursive feasibility under
`\Theta_{n+1} \subseteq \Theta_n` and the Section 6 simulation setup are formalized in
`AdaptiveMPCRecursion.lean`.

## Main declarations

- `estimatedKinetics`, `estimatedKinetics_thetaParam`, `estimatedKinetics_isPhysical`,
  `bioreactorDrift_estimatedKinetics`: recovery of updated kinetic constants `(Y_{X/S}, S_i)` from
  `\hat{\theta}_n` for nominal trajectory updates (`batch_bioreactor_tmpc.tex:677-684`).
- `IsAdaptiveVertexTubeStepFeasible`, `IsAdaptiveMPCFeasible`, `isAdaptiveMPCFeasible_of_core`,
  `convex_isAdaptiveMPCFeasible`, `convex_isAdaptiveMPCFeasible_icnn`: adaptive DC-TMPC convex
  program `\label{opt:mpc}` with `\label{eq:robust_tube_constraints}`(a)--(b) and convexity of
  its feasible set in `(c, \alpha, \beta, l_x, l_u)` (`batch_bioreactor_tmpc.tex:684-708, 724`).
- `adaptivePerturbationRollout`, `adaptive_mpc_tube_invariance`,
  `adaptive_mpc_trajectory_state_control_constraints`: multi-step adaptive tube invariance and
  robust state/control constraint satisfaction across all `\theta \in \mathrm{conv}(\Theta)` and
  `w_k \in \mathbb{W}` (`batch_bioreactor_tmpc.tex:684-712`).

## Source correspondence

- Nominal solver parameter recovery (`batch_bioreactor_tmpc.tex:677-684`) ->
  `estimatedKinetics`, `estimatedKinetics_thetaParam`, `bioreactorDrift_estimatedKinetics`
- Adaptive MPC optimization `\label{opt:mpc}`, `\label{eq:robust_tube_constraints}`(a)--(b),
  SOCP convexity (`batch_bioreactor_tmpc.tex:684-708, 724`) ->
  `IsAdaptiveVertexTubeStepFeasible`, `IsAdaptiveMPCFeasible`, `convex_isAdaptiveMPCFeasible`,
  `convex_isAdaptiveMPCFeasible_icnn`
- Finite-horizon adaptive tube containment (`batch_bioreactor_tmpc.tex:684-712`) ->
  `adaptivePerturbationRollout`, `adaptive_mpc_tube_invariance`,
  `adaptive_mpc_trajectory_state_control_constraints`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Kinetic Parameter Recovery for Adaptive Nominal Rollout -/

/-- Updated bioreactor kinetic constants obtained from a parameter estimate
`\hat{\theta}_n : Fin 2 → ℝ` by substituting
`Y_{X/S} = (\hat{\theta}_{n,1} + \bar{Y}_{X/S}^{-1})^{-1}` and
`S_i = 100 \hat{\theta}_{n,2} + \bar{S}_i` into the nominal parameters `pBar`
(`batch_bioreactor_tmpc.tex:677-684`). -/
noncomputable def estimatedKinetics (pBar : BioreactorKinetics) (θHat : Fin 2 → ℝ) :
    BioreactorKinetics where
  muMax := pBar.muMax
  kS := pBar.kS
  kI := pBar.kI
  vProd := pBar.vProd
  sIn := recoverSIn pBar.sIn θHat
  yXS := recoverYXS pBar.yXS θHat
  yPS := pBar.yPS
  v0 := pBar.v0

/-- Evaluating `estimatedKinetics pBar` at `thetaParam p pBar` recovers `p` exactly when `p` and
`pBar` share the known kinetic constants. -/
theorem estimatedKinetics_thetaParam {p pBar : BioreactorKinetics}
    (hmu : p.muMax = pBar.muMax) (hkS : p.kS = pBar.kS) (hkI : p.kI = pBar.kI)
    (hv : p.vProd = pBar.vProd) (hyPS : p.yPS = pBar.yPS) (hv0 : p.v0 = pBar.v0) :
    estimatedKinetics pBar (thetaParam p pBar) = p := by
  ext
  · exact hmu.symm
  · exact hkS.symm
  · exact hkI.symm
  · exact hv.symm
  · exact recoverSIn_thetaParam p pBar
  · exact recoverYXS_thetaParam p pBar
  · exact hyPS.symm
  · exact hv0.symm

/-- Whenever `pBar` is physical and the recovered `(Y_{X/S}, S_i)` stay positive/nonnegative,
`estimatedKinetics pBar θHat` preserves `BioreactorKinetics.IsPhysical`. -/
theorem estimatedKinetics_isPhysical {pBar : BioreactorKinetics} (hp : pBar.IsPhysical)
    {θHat : Fin 2 → ℝ} (hy : 0 < θHat 0 + pBar.yXS⁻¹) (hs : 0 ≤ 100 * θHat 1 + pBar.sIn) :
    (estimatedKinetics pBar θHat).IsPhysical := by
  rw [BioreactorKinetics.isPhysical_iff] at hp ⊢
  dsimp [estimatedKinetics]
  rw [recoverSIn_def, recoverYXS_def]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hs, inv_pos.mpr hy,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩

/-- Exact affine parameter dependence of the drift field evaluated at `estimatedKinetics pBar θ`:
`\phi_{\mathrm{est}(\theta)}(x, u) =
  \phi_{\mathrm{nom}}(x, u) + \underline{e}_2 \psi(x, u)^\top \theta`
(`batch_bioreactor_tmpc.tex:604-612, 677-684`). -/
theorem bioreactorDrift_estimatedKinetics (pBar : BioreactorKinetics) (θ : Fin 2 → ℝ)
    (x : Fin 4 → ℝ) (u : ℝ) :
    bioreactorDrift (estimatedKinetics pBar θ) x u =
      bioreactorDrift pBar x u +
        (psiRegressor pBar x u ⬝ᵥ θ) • (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) := by
  ext i
  fin_cases i
  · simp [bioreactorDrift_zero, estimatedKinetics, haldaneGrowthRate_def]
  · have hsingle : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 1 = 1 := rfl
    simp only [Fin.mk_one, bioreactorDrift_one, estimatedKinetics, haldaneGrowthRate_def,
      recoverSIn_def, recoverYXS_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, hsingle, mul_one, dotProduct, Fin.sum_univ_two, psiRegressor_zero,
      psiRegressor_one, div_inv_eq_mul]
    ring
  · simp [bioreactorDrift_two, estimatedKinetics]
  · simp [bioreactorDrift_three]

/-! ### 2. Adaptive DC-TMPC Program (11),(17a)--(17b) and Convexity -/

/-- Joint vertex feasibility predicate for the adaptive robust simplex tube constraints
`\label{eq:robust_tube_constraints}`(a)--(b) (`batch_bioreactor_tmpc.tex:686-708`) over all
`(θ^m, s_k^j) ∈ Θ_{\mathrm{vert}} × \{0, \ldots, n_x\}`. -/
def IsAdaptiveVertexTubeStepFeasible {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) : Prop :=
  (∀ θm ∈ Θvert, ∀ j : Option (Fin nx), ∀ i : Fin nx,
    adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
      G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) i ≤ αNext i) ∧
  (∀ θm ∈ Θvert, ∀ j : Option (Fin nx),
    adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
      G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) ≤ βNext)

theorem isAdaptiveVertexTubeStepFeasible_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) :
    IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
        G₁ G₂ Bg₁ Bg₂ Θvert c α β αNext βNext =
      ((∀ θm ∈ Θvert, ∀ j : Option (Fin nx), ∀ i : Fin nx,
        adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
          G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) i ≤ αNext i) ∧
      (∀ θm ∈ Θvert, ∀ j : Option (Fin nx),
        adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
          G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) ≤ βNext)) := by
  rfl

@[simp, grind =]
theorem isAdaptiveVertexTubeStepFeasible_iff {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (c : ℝ) (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) :
    IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax
        G₁ G₂ Bg₁ Bg₂ Θvert c α β αNext βNext ↔
      (∀ θm ∈ Θvert, ∀ j : Option (Fin nx), ∀ i : Fin nx,
        adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
          G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) i ≤ αNext i) ∧
      (∀ θm ∈ Θvert, ∀ j : Option (Fin nx),
        adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
          G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) ≤ βNext) := by
  rfl

/-- Complete feasibility specification for the adaptive DC-TMPC optimization problem
`\label{opt:mpc}`(b),(e)--(l) with adaptive robust tube constraints
`\label{eq:robust_tube_constraints}`(a)--(b) replacing `\label{opt:mpc}`(c)--(d)
(`batch_bioreactor_tmpc.tex:684-712, 724`). -/
def IsAdaptiveMPCFeasible {nx nθ : ℕ} (N Nterm : ℕ) (pIdx sIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β lx lu : ℕ → ℝ) : Prop :=
  (∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k)) ∧
    (∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
        (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k) Θvert
        (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) ∧
    (∀ k < N, IsVertexStageCostXFeasible pIdx (xNom k) (α k) (β k) (lx k)) ∧
    (∀ k < N,
      IsVertexStageCostUStepFeasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
        (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)) (lu (k + 1))) ∧
    IsVertexStageCostUInitFeasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0) (lu 0) ∧
    IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0) ∧
    IsTerminalWindowFeasible N Nterm xTerm xNom c α β

theorem isAdaptiveMPCFeasible_def {nx nθ : ℕ} (N Nterm : ℕ) (pIdx sIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β lx lu : ℕ → ℝ) :
    IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
        wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm c α β lx lu =
      ((∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k)) ∧
        (∀ k < N,
          IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
            (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k) Θvert
            (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) ∧
        (∀ k < N, IsVertexStageCostXFeasible pIdx (xNom k) (α k) (β k) (lx k)) ∧
        (∀ k < N,
          IsVertexStageCostUStepFeasible (uNom k) (uNom (k + 1)) (K k) (K (k + 1))
            (c k) (c (k + 1)) (α k) (α (k + 1)) (β k) (β (k + 1)) (lu (k + 1))) ∧
        IsVertexStageCostUInitFeasible (uNom 0) uPrev (K 0) (c 0) (α 0) (β 0) (lu 0) ∧
        IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0) ∧
        IsTerminalWindowFeasible N Nterm xTerm xNom c α β) := by
  rfl

/-- Any core adaptive tube-feasible triple `(c, \alpha, \beta)` extends canonically to a full
`IsAdaptiveMPCFeasible` tuple `(c, \alpha, \beta, l_x, l_u)`. -/
theorem isAdaptiveMPCFeasible_of_core {nx nθ : ℕ} (N Nterm : ℕ) (pIdx sIdx : Fin nx)
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ)
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
        (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k) Θvert
        (c k) (α k) (β k) (α (k + 1)) (β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm xNom c α β) :
    ∃ lx lu : ℕ → ℝ,
      IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
        wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm c α β lx lu := by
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

private lemma convex_map_vertex_le {nx nOut : ℕ}
    (c₁ c₂ : ℕ → ℝ) (α₁ α₂ : ℕ → Fin nx → ℝ) (β₁ β₂ : ℕ → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (h : (Fin nx → ℝ) → ℝ → Fin nOut → ℝ)
    (hh : ∀ m : Fin nOut,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ h (fun r ↦ y r.castSucc) (y (Fin.last nx)) m))
    (k : ℕ) (j : Option (Fin nx)) (m : Fin nOut) :
    h (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
        (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
          (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) m ≤
      a * h (xNom k + simplexVertex (α₁ k) (β₁ k) j)
            (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) m +
        b * h (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) m := by
  have hconst : ∀ q : ℝ, a * q + b * q = q := fun q ↦ by rw [← add_mul, hab, one_mul]
  have hvert := simplexVertex_affine a b (α₁ k) (α₂ k) (β₁ k) (β₂ k) j
  have hx_comb :
      xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j =
        a • (xNom k + simplexVertex (α₁ k) (β₁ k) j) +
          b • (xNom k + simplexVertex (α₂ k) (β₂ k) j) := by
    rw [show (a • α₁ + b • α₂) k = a • α₁ k + b • α₂ k from rfl,
      show (a • β₁ + b • β₂) k = a * β₁ k + b * β₂ k from rfl, hvert]
    ext r
    have hc := hconst (xNom k r)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hu_comb :
      uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
          (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) =
        a * (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
          b * (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
    rw [show (a • α₁ + b • α₂) k = a • α₁ k + b • α₂ k from rfl,
      show (a • β₁ + b • β₂) k = a * β₁ k + b * β₂ k from rfl, hvert,
      show (a • c₁ + b • c₂) k = a * c₁ k + b * c₂ k from rfl]
    simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hc := hconst (uNom k)
    linarith
  have hjoin :
      joinStateControl
          (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
          (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) =
        a • joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
          b • joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
    rw [hx_comb, hu_comb, joinStateControl_affine]
  have hineq := (hh m).2 (mem_univ _) (mem_univ _) ha hb hab (x :=
    joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
      (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) (y :=
    joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
      (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))
  rw [← hjoin] at hineq
  have hx_l :
      (fun r : Fin nx ↦ joinStateControl
        (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
        (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
          (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) r.castSucc) =
        xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j := by
    ext r; exact joinStateControl_castSucc _ _ r
  have hx₁ :
      (fun r : Fin nx ↦ joinStateControl (xNom k + simplexVertex (α₁ k) (β₁ k) j)
        (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) r.castSucc) =
        xNom k + simplexVertex (α₁ k) (β₁ k) j := by
    ext r; exact joinStateControl_castSucc _ _ r
  have hx₂ :
      (fun r : Fin nx ↦ joinStateControl (xNom k + simplexVertex (α₂ k) (β₂ k) j)
        (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) r.castSucc) =
        xNom k + simplexVertex (α₂ k) (β₂ k) j := by
    ext r; exact joinStateControl_castSucc _ _ r
  simpa only [hx_l, hx₁, hx₂, joinStateControl_last, smul_eq_mul] using hineq

/-- **Convexity of the Adaptive DC-TMPC Feasible Set** (`batch_bioreactor_tmpc.tex:684-708, 724`):
When `\mathbb{X}, \mathbb{U}` are convex, `\delta \ge 0`, and `f_1, f_2, g_1, g_2` are
componentwise convex in `(x, u)`, the feasible set of `\label{opt:mpc}` with
`\label{eq:robust_tube_constraints}`(a)--(b) is convex in the optimization decision variables
`(c, \alpha, \beta, l_x, l_u)`. -/
theorem convex_isAdaptiveMPCFeasible {nx nθ : ℕ} (N Nterm : ℕ) (pIdx sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    (hf₁ : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₁ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hf₂ : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ f₂ (fun r ↦ y r.castSucc) (y (Fin.last nx)) i))
    (hg₁ : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ g₁ (fun r ↦ y r.castSucc) (y (Fin.last nx)) m))
    (hg₂ : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ g₂ (fun r ↦ y r.castSucc) (y (Fin.last nx)) m))
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (xCur : Fin nx → ℝ) (uPrev : ℝ) (xTerm : Fin nx → ℝ) :
    Convex ℝ
      {z : (ℕ → ℝ) × (ℕ → Fin nx → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
        IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
          wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm
          z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} := by
  rintro ⟨c₁, α₁, β₁, lx₁, lu₁⟩ hz₁ ⟨c₂, α₂, β₂, lx₂, lu₂⟩ hz₂ a b ha hb hab
  change IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
    wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm c₁ α₁ β₁ lx₁ lu₁ at hz₁
  change IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
    wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm c₂ α₂ β₂ lx₂ lu₂ at hz₂
  change IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
    wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm
    (a • c₁ + b • c₂) (a • α₁ + b • α₂) (a • β₁ + b • β₂) (a • lx₁ + b • lx₂) (a • lu₁ + b • lu₂)
  simp only [isAdaptiveMPCFeasible_def, isVertexStateInputFeasible_iff,
    isAdaptiveVertexTubeStepFeasible_iff, isVertexStageCostXFeasible_iff,
    isVertexStageCostUStepFeasible_iff, isVertexStageCostUInitFeasible_iff,
    isInitialTubeFeasible_iff, isTerminalWindowFeasible_iff] at hz₁ hz₂ ⊢
  rcases hz₁ with ⟨hxu₁, htube₁, hlx₁, hluS₁, hlu0₁, hinit₁, hterm₁⟩
  rcases hz₂ with ⟨hxu₂, htube₂, hlx₂, hluS₂, hlu0₂, hinit₂, hterm₂⟩
  have hc_at : ∀ k : ℕ, (a • c₁ + b • c₂) k = a * c₁ k + b * c₂ k := fun _ ↦ rfl
  have hα_at : ∀ k : ℕ, (a • α₁ + b • α₂) k = a • α₁ k + b • α₂ k := fun _ ↦ rfl
  have hβ_at : ∀ k : ℕ, (a • β₁ + b • β₂) k = a * β₁ k + b * β₂ k := fun _ ↦ rfl
  have hlx_at : ∀ k : ℕ, (a • lx₁ + b • lx₂) k = a * lx₁ k + b * lx₂ k := fun _ ↦ rfl
  have hlu_at : ∀ k : ℕ, (a • lu₁ + b • lu₂) k = a * lu₁ k + b * lu₂ k := fun _ ↦ rfl
  have hconst : ∀ q : ℝ, a * q + b * q = q := fun q ↦ by rw [← add_mul, hab, one_mul]
  have hvert : ∀ (k : ℕ) (j : Option (Fin nx)),
      simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j =
        a • simplexVertex (α₁ k) (β₁ k) j + b • simplexVertex (α₂ k) (β₂ k) j :=
    fun k j ↦ simplexVertex_affine a b (α₁ k) (α₂ k) (β₁ k) (β₂ k) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk j
    have h₁ := hxu₁ k hk j
    have h₂ := hxu₂ k hk j
    constructor
    · have hx_eq :
          xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j =
            a • (xNom k + simplexVertex (α₁ k) (β₁ k) j) +
              b • (xNom k + simplexVertex (α₂ k) (β₂ k) j) := by
        rw [hvert k j]
        ext r
        have hc := hconst (xNom k r)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hx_eq]
      exact hX h₁.1 h₂.1 ha hb hab
    · have hu_eq :
          uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
              (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) =
            a * (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) +
              b * (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) := by
        rw [hvert k j, hc_at k]
        simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hc := hconst (uNom k)
        linarith
      change uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
          (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) ∈ U
      rw [hu_eq]
      exact hU h₁.2 h₂.2 ha hb hab
  · intro k hk
    have hG_lin : ∀ (G : Matrix (Fin nθ) (Fin nx) ℝ) (Bg wVec : Fin nθ → ℝ) (j : Option (Fin nx)),
        wVec ⬝ᵥ (G *ᵥ simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j +
            ((a • c₁ + b • c₂) k) • Bg) =
          a * (wVec ⬝ᵥ (G *ᵥ simplexVertex (α₁ k) (β₁ k) j + c₁ k • Bg)) +
            b * (wVec ⬝ᵥ (G *ᵥ simplexVertex (α₂ k) (β₂ k) j + c₂ k • Bg)) := by
      intro G Bg wVec j
      rw [hvert k j, mulVec_add, mulVec_smul, mulVec_smul, hc_at k]
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hg_pos_le : ∀ (g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ),
        (∀ m : Fin nθ, ConvexOn ℝ univ
          (fun y : Fin (nx + 1) → ℝ ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m)) →
        ∀ (θm : Fin nθ → ℝ) (j : Option (Fin nx)),
        thetaPos θm ⬝ᵥ (δ • (g (xNom k + simplexVertex ((a • α₁ + b • α₂) k)
            ((a • β₁ + b • β₂) k) j)
            (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
              (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) -
            g (xNom k) (uNom k))) ≤
          a * (thetaPos θm ⬝ᵥ (δ • (g (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) -
              g (xNom k) (uNom k)))) +
            b * (thetaPos θm ⬝ᵥ (δ • (g (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) -
              g (xNom k) (uNom k)))) := by
      intro g hg θm j
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hm := mul_le_mul_of_nonneg_left
        (convex_map_vertex_le c₁ c₂ α₁ α₂ β₁ β₂ ha hb hab xNom uNom K g hg k j m) hδ
      have hpt := mul_le_mul_of_nonneg_left hm (thetaPos_nonneg θm m)
      have hc := hconst (thetaPos θm m * (δ * g (xNom k) (uNom k) m))
      linarith
    have hg_neg_le : ∀ (g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ),
        (∀ m : Fin nθ, ConvexOn ℝ univ
          (fun y : Fin (nx + 1) → ℝ ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m)) →
        ∀ (θm : Fin nθ → ℝ) (j : Option (Fin nx)),
        -(thetaNeg θm ⬝ᵥ (δ • (g (xNom k + simplexVertex ((a • α₁ + b • α₂) k)
            ((a • β₁ + b • β₂) k) j)
            (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
              (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) -
            g (xNom k) (uNom k)))) ≤
          a * (-(thetaNeg θm ⬝ᵥ (δ • (g (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) -
              g (xNom k) (uNom k))))) +
            b * (-(thetaNeg θm ⬝ᵥ (δ • (g (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) -
              g (xNom k) (uNom k))))) := by
      intro g hg θm j
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hm := mul_le_mul_of_nonneg_left
        (convex_map_vertex_le c₁ c₂ α₁ α₂ β₁ β₂ ha hb hab xNom uNom K g hg k j m) hδ
      have hpt := mul_le_mul_of_nonneg_left hm (neg_thetaNeg_nonneg θm m)
      have hc := hconst (-thetaNeg θm m * (δ * g (xNom k) (uNom k) m))
      linarith
    refine ⟨fun θm hθm j i ↦ ?_, fun θm hθm j ↦ ?_⟩
    · have h1 := (htube₁ k hk).1 θm hθm j i
      have h2 := (htube₂ k hk).1 θm hθm j i
      have hf2 := mul_le_mul_of_nonneg_left
        (convex_map_vertex_le c₁ c₂ α₁ α₂ β₁ β₂ ha hb hab xNom uNom K f₂ hf₂ k j i) hδ
      have hF :
          (F₁ k *ᵥ (a • simplexVertex (α₁ k) (β₁ k) j +
              b • simplexVertex (α₂ k) (β₂ k) j)) i =
            a * (F₁ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
              b * (F₁ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
        rw [mulVec_add, mulVec_smul, mulVec_smul]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hvs :
          simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i =
            a * simplexVertex (α₁ k) (β₁ k) j i + b * simplexVertex (α₂ k) (β₂ k) j i := by
        rw [hvert k j]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hc1 := hconst (δ * f₂ (xNom k) (uNom k) i)
      have hc2 := hconst (δ * wMinVec i)
      have hsingle : 0 ≤ (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i := by
        by_cases h : i = sIdx <;> simp [h]
      have hg2 := hg_pos_le g₂ hg₂ θm j
      have hg1 := hg_neg_le g₁ hg₁ θm j
      have hG1 := hG_lin (G₁ k) (Bg₁ k) (thetaPos θm) j
      have hG2 := hG_lin (G₂ k) (Bg₂ k) (thetaNeg θm) j
      have hmid :
          (thetaPos θm ⬝ᵥ (δ • (g₂ (xNom k + simplexVertex ((a • α₁ + b • α₂) k)
              ((a • β₁ + b • β₂) k) j)
              (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
                (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) -
              g₂ (xNom k) (uNom k))) -
            thetaPos θm ⬝ᵥ (G₁ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k)
              ((a • β₁ + b • β₂) k) j + ((a • c₁ + b • c₂) k) • Bg₁ k) -
            thetaNeg θm ⬝ᵥ (δ • (g₁ (xNom k + simplexVertex ((a • α₁ + b • α₂) k)
              ((a • β₁ + b • β₂) k) j)
              (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
                (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) -
              g₁ (xNom k) (uNom k))) +
            thetaNeg θm ⬝ᵥ (G₂ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k)
              ((a • β₁ + b • β₂) k) j + ((a • c₁ + b • c₂) k) • Bg₂ k)) ≤
          a * (thetaPos θm ⬝ᵥ (δ • (g₂ (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) -
              g₂ (xNom k) (uNom k))) -
            thetaPos θm ⬝ᵥ (G₁ k *ᵥ simplexVertex (α₁ k) (β₁ k) j + c₁ k • Bg₁ k) -
            thetaNeg θm ⬝ᵥ (δ • (g₁ (xNom k + simplexVertex (α₁ k) (β₁ k) j)
              (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) -
              g₁ (xNom k) (uNom k))) +
            thetaNeg θm ⬝ᵥ (G₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j + c₁ k • Bg₂ k)) +
          b * (thetaPos θm ⬝ᵥ (δ • (g₂ (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) -
              g₂ (xNom k) (uNom k))) -
            thetaPos θm ⬝ᵥ (G₁ k *ᵥ simplexVertex (α₂ k) (β₂ k) j + c₂ k • Bg₁ k) -
            thetaNeg θm ⬝ᵥ (δ • (g₁ (xNom k + simplexVertex (α₂ k) (β₂ k) j)
              (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) -
              g₁ (xNom k) (uNom k))) +
            thetaNeg θm ⬝ᵥ (G₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j + c₂ k • Bg₂ k)) := by
        linarith
      have hmid_e := mul_le_mul_of_nonneg_right hmid hsingle
      rw [hα_at (k + 1)]
      have hα_rhs :
          (a • α₁ (k + 1) + b • α₂ (k + 1)) i = a * α₁ (k + 1) i + b * α₂ (k + 1) i := rfl
      rw [hα_rhs]
      simp only [adaptiveTubeAlphaRHS_apply, tubeAlphaRHS_apply] at h1 h2 ⊢
      rw [hc_at k] at hf2 hmid_e ⊢
      rw [hvs, hvert k j, hF, ← hvert k j]
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      linarith
    · have h1 := (htube₁ k hk).2 θm hθm j
      have h2 := (htube₂ k hk).2 θm hθm j
      have hsum_le :
          ∑ i : Fin nx,
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i +
              δ * (f₁ (xNom k + simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)
                (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
                  (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j)) i -
                f₁ (xNom k) (uNom k) i) -
              (F₂ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) i -
              B₂ k i * (a * c₁ k + b * c₂ k)) ≤
          ∑ i : Fin nx,
            (a * (simplexVertex (α₁ k) (β₁ k) j i +
                δ * (f₁ (xNom k + simplexVertex (α₁ k) (β₁ k) j)
                  (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j)) i -
                  f₁ (xNom k) (uNom k) i) -
                (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i - B₂ k i * c₁ k) +
              b * (simplexVertex (α₂ k) (β₂ k) j i +
                δ * (f₁ (xNom k + simplexVertex (α₂ k) (β₂ k) j)
                  (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)) i -
                  f₁ (xNom k) (uNom k) i) -
                (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i - B₂ k i * c₂ k)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hf1 := mul_le_mul_of_nonneg_left
          (convex_map_vertex_le c₁ c₂ α₁ α₂ β₁ β₂ ha hb hab xNom uNom K f₁ hf₁ k j i) hδ
        rw [hc_at k] at hf1
        have hF :
            (F₂ k *ᵥ (a • simplexVertex (α₁ k) (β₁ k) j +
                b • simplexVertex (α₂ k) (β₂ k) j)) i =
              a * (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
                b * (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
          rw [mulVec_add, mulVec_smul, mulVec_smul]
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hc1 := hconst (δ * f₁ (xNom k) (uNom k) i)
        have hvs :
            simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j i =
              a * simplexVertex (α₁ k) (β₁ k) j i + b * simplexVertex (α₂ k) (β₂ k) j i := by
          rw [hvert k j]
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hFs :
            (F₂ k *ᵥ simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j) i =
              a * (F₂ k *ᵥ simplexVertex (α₁ k) (β₁ k) j) i +
                b * (F₂ k *ᵥ simplexVertex (α₂ k) (β₂ k) j) i := by
          rw [hvert k j, hF]
        rw [hc_at k]
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      have hg1 := hg_pos_le g₁ hg₁ θm j
      have hg2 := hg_neg_le g₂ hg₂ θm j
      have hG2 := hG_lin (G₂ k) (Bg₂ k) (thetaPos θm) j
      have hG1 := hG_lin (G₁ k) (Bg₁ k) (thetaNeg θm) j
      rw [hβ_at (k + 1)]
      simp only [adaptiveTubeBetaRHS_def, tubeBetaRHS_def] at h1 h2 ⊢
      rw [hc_at k] at hsum_le hg1 hg2 hG2 hG1 ⊢
      have hc := hconst (δ * wMax)
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      linarith
  · intro k hk j
    have h1 := hlx₁ k hk j
    have h2 := hlx₂ k hk j
    have hvs :
        simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j pIdx =
          a * simplexVertex (α₁ k) (β₁ k) j pIdx + b * simplexVertex (α₂ k) (β₂ k) j pIdx := by
      rw [hvert k j]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := hconst (xNom k pIdx)
    rw [hlx_at k, Pi.add_apply, hvs]
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    simp only [Pi.add_apply] at hmul
    linarith
  · intro k hk j
    have h1 := hluS₁ k hk j
    have h2 := hluS₂ k hk j
    have hlin :
        (uNom (k + 1) + twoDofControl (K (k + 1)) ((a • c₁ + b • c₂) (k + 1))
            (simplexVertex ((a • α₁ + b • α₂) (k + 1)) ((a • β₁ + b • β₂) (k + 1)) j) -
          (uNom k + twoDofControl (K k) ((a • c₁ + b • c₂) k)
            (simplexVertex ((a • α₁ + b • α₂) k) ((a • β₁ + b • β₂) k) j))) =
        a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j))) := by
      rw [hvert k j, hvert (k + 1) j, hc_at k, hc_at (k + 1)]
      simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc₁ := hconst (uNom (k + 1))
      have hc₂ := hconst (uNom k)
      linarith
    rw [hlu_at (k + 1), hlin]
    have ha' : a = 1 - b := by linarith
    have hdiff : 0 ≤ a * b * ((uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
        (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
      (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) -
      (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
        (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
      (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hsq_le :
        (a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j)))) ^ 2 ≤
        a * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₁ (k + 1))
            (simplexVertex (α₁ (k + 1)) (β₁ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₁ k) (simplexVertex (α₁ k) (β₁ k) j))) ^ 2 +
        b * (uNom (k + 1) + twoDofControl (K (k + 1)) (c₂ (k + 1))
            (simplexVertex (α₂ (k + 1)) (β₂ (k + 1)) j) -
          (uNom k + twoDofControl (K k) (c₂ k) (simplexVertex (α₂ k) (β₂ k) j))) ^ 2 := by
      subst ha'
      nlinarith
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    linarith
  · intro j
    have h1 := hlu0₁ j
    have h2 := hlu0₂ j
    have hlin :
        uNom 0 + twoDofControl (K 0) ((a • c₁ + b • c₂) 0)
            (simplexVertex ((a • α₁ + b • α₂) 0) ((a • β₁ + b • β₂) 0) j) - uPrev =
          a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) +
            b * (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev) := by
      rw [hvert 0 j, hc_at 0]
      simp only [twoDofControl_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc₁ := hconst (uNom 0)
      have hc₂ := hconst uPrev
      linarith
    rw [hlu_at 0, hlin]
    have ha' : a = 1 - b := by linarith
    have hdiff :
        0 ≤ a * b *
          ((uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) -
           (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hsq_le :
        (a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) +
          b * (uNom 0 + twoDofControl (K 0) (c₂ 0) (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev)) ^ 2 ≤
        a * (uNom 0 + twoDofControl (K 0) (c₁ 0) (simplexVertex (α₁ 0) (β₁ 0) j) - uPrev) ^ 2 +
          b * (uNom 0 + twoDofControl (K 0) (c₂ 0)
            (simplexVertex (α₂ 0) (β₂ 0) j) - uPrev) ^ 2 := by
      subst ha'
      nlinarith
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    linarith
  · constructor
    · intro i
      have h1 := hinit₁.1 i
      have h2 := hinit₂.1 i
      have hc := hconst (xNom 0 i - xCur i)
      rw [hα_at 0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · have h1 := hinit₁.2
      have h2 := hinit₂.2
      have hc := hconst (∑ i : Fin nx, (xCur i - xNom 0 i))
      rw [hβ_at 0]
      linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro k hk
    rcases hterm₁ k hk with ⟨hc1, hx1⟩
    rcases hterm₂ k hk with ⟨hc2, hx2⟩
    constructor
    · rw [hc_at (N - k), hc1, hc2]
      ring
    · intro j i
      have h1 := hx1 j i
      have h2 := hx2 j i
      have hvs :
          simplexVertex ((a • α₁ + b • α₂) (N - k)) ((a • β₁ + b • β₂) (N - k)) j i =
            a * simplexVertex (α₁ (N - k)) (β₁ (N - k)) j i +
              b * simplexVertex (α₂ (N - k)) (β₂ (N - k)) j i := by
        rw [hvert (N - k) j]
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hcx := hconst (xNom (N - k) i)
      have hct := hconst (xTerm i)
      rw [Pi.add_apply, hvs]
      have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      simp only [Pi.add_apply] at hmul
      linarith

/-- **Convexity of Adaptive ReLU ICNN DC-TMPC Program** (`batch_bioreactor_tmpc.tex:724`):
specializes `convex_isAdaptiveMPCFeasible` to the bioreactor polytopic constraint sets
`stateConstraintSet`, `controlConstraintSet` and four nonnegative-weight ReLU ICNNs
`netf₁, netf₂, netg₁, netg₂`. -/
theorem convex_isAdaptiveMPCFeasible_icnn {kf₁ kf₂ kg₁ kg₂ nθ : ℕ}
    {wf₁ : Fin (kf₁ + 1) → ℕ} {wf₂ : Fin (kf₂ + 1) → ℕ}
    {wg₁ : Fin (kg₁ + 1) → ℕ} {wg₂ : Fin (kg₂ + 1) → ℕ}
    (N Nterm : ℕ) (pIdx sIdx : Fin 4) {δ : ℝ} (hδ : 0 ≤ δ)
    (netf₁ : Optimization.Ficnn 5 4 wf₁) (netf₂ : Optimization.Ficnn 5 4 wf₂)
    (netg₁ : Optimization.Ficnn 5 nθ wg₁) (netg₂ : Optimization.Ficnn 5 nθ wg₂)
    (hWf₁ : netf₁.IsNonnegWeights) (hWf₂ : netf₂.IsNonnegWeights)
    (hWg₁ : netg₁.IsNonnegWeights) (hWg₂ : netg₂.IsNonnegWeights)
    (xNom : ℕ → Fin 4 → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin 4 → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (B₁ B₂ : ℕ → Fin 4 → ℝ)
    (wMinVec : Fin 4 → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin 4) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (Θvert : Set (Fin nθ → ℝ))
    (xCur : Fin 4 → ℝ) (uPrev : ℝ) (xTerm : Fin 4 → ℝ) :
    Convex ℝ
      {z : (ℕ → ℝ) × (ℕ → Fin 4 → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) |
        IsAdaptiveMPCFeasible N Nterm pIdx sIdx stateConstraintSet controlConstraintSet δ
          (fun x u ↦ icnnOutputEval netf₁ Real.relu (joinStateControl x u))
          (fun x u ↦ icnnOutputEval netf₂ Real.relu (joinStateControl x u))
          (fun x u ↦ icnnOutputEval netg₁ Real.relu (joinStateControl x u))
          (fun x u ↦ icnnOutputEval netg₂ Real.relu (joinStateControl x u))
          xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert
          xCur uPrev xTerm z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2} := by
  have hcast : ∀ {nOut : ℕ} {k : ℕ} {w : Fin (k + 1) → ℕ}
      (net : Optimization.Ficnn 5 nOut w), net.IsNonnegWeights →
      ∀ m : Fin nOut, ConvexOn ℝ univ (fun y : Fin 5 → ℝ ↦
        icnnOutputEval net Real.relu
          (joinStateControl (fun r ↦ y r.castSucc) (y (Fin.last 4))) m) := by
    intro nOut k w net hW m
    have hfun :
        (fun y : Fin 5 → ℝ ↦
          icnnOutputEval net Real.relu
            (joinStateControl (fun r ↦ y r.castSucc) (y (Fin.last 4))) m) =
        (fun y : Fin 5 → ℝ ↦ icnnOutputEval net Real.relu y m) := by
      ext y; rw [joinStateControl_castSucc_last]
    rw [hfun]
    exact convexOn_icnnOutputEval_relu net hW m
  exact convex_isAdaptiveMPCFeasible N Nterm pIdx sIdx convex_stateConstraintSet
    convex_controlConstraintSet hδ (hcast netf₁ hWf₁) (hcast netf₂ hWf₂)
    (hcast netg₁ hWg₁) (hcast netg₂ hWg₂)
    xNom uNom K F₁ F₂ B₁ B₂ wMinVec wMax G₁ G₂ Bg₁ Bg₂ Θvert xCur uPrev xTerm

/-! ### 3. Finite-Horizon Adaptive Tube Invariance and Robust Constraints -/

/-- Multi-step adaptive state perturbation trajectory `\{s_k\}_{k \ge 0}` driven by parameter
`θ : Fin nθ → ℝ` and disturbance sequence `w : ℕ → Fin nx → ℝ` under `v_k = K_k s_k + c_k`. -/
def adaptivePerturbationRollout {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ)
    (θ : Fin nθ → ℝ) (w : ℕ → Fin nx → ℝ) (s0 : Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => s0
  | k + 1 =>
    let sk := adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w s0 k
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) θ sk
      (twoDofControl (K k) (c k) sk) (w k)

@[simp, grind =]
theorem adaptivePerturbationRollout_zero {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ)
    (θ : Fin nθ → ℝ) (w : ℕ → Fin nx → ℝ) (s0 : Fin nx → ℝ) :
    adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w s0 0 = s0 := by
  rfl

@[simp, grind =]
theorem adaptivePerturbationRollout_succ {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ) (c : ℕ → ℝ)
    (θ : Fin nθ → ℝ) (w : ℕ → Fin nx → ℝ) (s0 : Fin nx → ℝ) (k : ℕ) :
    adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w s0 (k + 1) =
      adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) θ
        (adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w s0 k)
        (twoDofControl (K k) (c k)
          (adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w s0 k))
        (w k) := by
  rfl

/-- **Finite-Horizon Adaptive Tube Invariance Theorem** (`batch_bioreactor_tmpc.tex:684-708`):
Under `\label{opt:mpc}`(i)--(j) and `\label{eq:robust_tube_constraints}`(a)--(b) across
`\Theta_{\mathrm{vert}}`, for **every** `\theta \in \mathrm{conv}(\Theta_{\mathrm{vert}})` and
every disturbance sequence `w` with `w_{\min} \le w_k` and `\underline{1}^\top w_k \le w_{\max}`,
the adaptive state perturbation `s_k` stays inside `\mathbb{S}(\alpha_k, \beta_k)` for all
`0 \le k \le N`. -/
theorem adaptive_mpc_tube_invariance {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    {Θvert : Set (Fin nθ → ℝ)}
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert)
    (w : ℕ → Fin nx → ℝ)
    (hf₁_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₂_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hg₁_conv : ∀ k < N, ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) m))
    (hg₂_conv : ∀ k < N, ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) m))
    (hf₁_lb : ∀ k < N, IsFirstOrderLowerBound δ f₁ (xNom k) (uNom k) (K k) (F₁ k) (B₁ k))
    (hf₂_lb : ∀ k < N, IsFirstOrderLowerBound δ f₂ (xNom k) (uNom k) (K k) (F₂ k) (B₂ k))
    (hg₁_lb : ∀ k < N,
      IsRegressorFirstOrderLowerBound δ g₁ (xNom k) (uNom k) (K k) (G₁ k) (Bg₁ k))
    (hg₂_lb : ∀ k < N,
      IsRegressorFirstOrderLowerBound δ g₂ (xNom k) (uNom k) (K k) (G₂ k) (Bg₂ k))
    (hw_min : ∀ k < N, ∀ i : Fin nx, wMinVec i ≤ w k i)
    (hw_max : ∀ k < N, ∑ i : Fin nx, w k i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (htube : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
        (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k) Θvert
        (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) :
    ∀ k ≤ N,
      adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w (xCur - xNom 0) k ∈
        simplexTube (α k) (β k) := by
  intro k hk
  induction k with
  | zero =>
    rw [adaptivePerturbationRollout_zero]
    exact (initial_perturbation_mem_simplexTube xCur (xNom 0) (α 0) (β 0)).mp hinit
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have hsk := ih (Nat.le_of_lt hkN)
    rw [adaptivePerturbationRollout_succ]
    exact adaptive_tube_step_mem_simplexTube_of_vertex_constraints hδ sIdx f₁ f₂ g₁ g₂
      (xNom k) (uNom k) (K k) (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k)
      (Bg₁ k) (Bg₂ k) (c k) (hf₁_conv k hkN) (hf₂_conv k hkN) (hg₁_conv k hkN) (hg₂_conv k hkN)
      (hf₁_lb k hkN) (hf₂_lb k hkN) (hg₁_lb k hkN) (hg₂_lb k hkN)
      hsk hθ (hw_min k hkN) (hw_max k hkN) (htube k hkN).1 (htube k hkN).2

/-- **Robust Adaptive Horizon State and Control Constraint Satisfaction**
(`batch_bioreactor_tmpc.tex:684-712`):
Along `0 \le k < N`, every predicted state `x_k^\circ + s_k` and input
`u_k^\circ + K_k s_k + c_k` satisfies `\mathbb{X} \times \mathbb{U}` simultaneously for all
`\theta \in \mathrm{conv}(\Theta_{\mathrm{vert}})` and all `w_k \in \mathbb{W}`. -/
theorem adaptive_mpc_trajectory_state_control_constraints {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (N : ℕ) (sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    {Θvert : Set (Fin nθ → ℝ)}
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert)
    (w : ℕ → Fin nx → ℝ)
    (hf₁_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hf₂_conv : ∀ k < N, ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) i))
    (hg₁_conv : ∀ k < N, ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) m))
    (hg₂_conv : ∀ k < N, ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom k + s) (uNom k + twoDofControl (K k) (c k) s) m))
    (hf₁_lb : ∀ k < N, IsFirstOrderLowerBound δ f₁ (xNom k) (uNom k) (K k) (F₁ k) (B₁ k))
    (hf₂_lb : ∀ k < N, IsFirstOrderLowerBound δ f₂ (xNom k) (uNom k) (K k) (F₂ k) (B₂ k))
    (hg₁_lb : ∀ k < N,
      IsRegressorFirstOrderLowerBound δ g₁ (xNom k) (uNom k) (K k) (G₁ k) (Bg₁ k))
    (hg₂_lb : ∀ k < N,
      IsRegressorFirstOrderLowerBound δ g₂ (xNom k) (uNom k) (K k) (G₂ k) (Bg₂ k))
    (hw_min : ∀ k < N, ∀ i : Fin nx, wMinVec i ≤ w k i)
    (hw_max : ∀ k < N, ∑ i : Fin nx, w k i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N, IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
        (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k) Θvert
        (c k) (α k) (β k) (α (k + 1)) (β (k + 1))) :
    ∀ k < N,
      let sk := adaptivePerturbationRollout δ sIdx f₁ f₂ g₁ g₂ xNom uNom K c θ w (xCur - xNom 0) k
      xNom k + sk ∈ X ∧ uNom k + twoDofControl (K k) (c k) sk ∈ U := by
  intro k hk
  have hsk := adaptive_mpc_tube_invariance hδ N sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
    wMinVec wMax G₁ G₂ Bg₁ Bg₂ c α β xCur hθ w hf₁_conv hf₂_conv hg₁_conv hg₂_conv
    hf₁_lb hf₂_lb hg₁_lb hg₂_lb hw_min hw_max hinit htube k (Nat.le_of_lt hk)
  exact state_control_mem_of_isVertexStateInputFeasible hX hU (hxu k hk) hsk

end Papers.arxiv_2502_01488
