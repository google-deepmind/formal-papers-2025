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

public import Papers.arxiv_2502_01488.NominalMPCRecursion
public import Papers.arxiv_2502_01488.ParameterEstimation

/-!
# Adaptive DC-TMPC Robust Tube Constraints (17a)--(17b) and Vertex Reduction

Formalizes the adaptive robust tube constraints (`\label{eq:robust_tube_constraints}`(a)--(b)) and
joint `(s_k^j, \theta^m)` vertex reductions from Section 5 of Niels Krausch,
Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and Mariano Nicolas Cruz Bournazou, *"Deep learning
adaptive Model Predictive Control of Fed-Batch Cultivations"* (`arXiv:2502.01488v2`,
`batch_bioreactor_tmpc.tex:684-712`). Online parameter estimation lives in
`ParameterEstimation.lean`, while the adaptive MPC program and convexity live in
`AdaptiveMPCProgram.lean`, and recursive feasibility under `\Theta_{n+1} \subseteq \Theta_n` and
the Section 6 setup live in `AdaptiveMPCRecursion.lean`.

## Main declarations

- `thetaPos`, `thetaNeg`, `thetaPos_add_thetaNeg`, `dcRegressor_dot_theta_eq_sub`: sign-split
  decomposition `\theta = \theta_+ + \theta_-` (`batch_bioreactor_tmpc.tex:706-708`).
- `IsRegressorFirstOrderLowerBound`, `regressorFeedbackJacobian`, `regressorJacobianRowCLM`,
  `isRegressorFirstOrderLowerBound_of_convexOn_hasFDerivAt`: first-order convexity lower bounds
  for `g_1, g_2` with `G_{i,k} = \delta (A_{i,k}^g + B_{i,k}^g K_k)`
  (`batch_bioreactor_tmpc.tex:704`).
- `adaptiveTubeAlphaRHS`, `adaptiveTubeBetaRHS`, `adaptivePerturbationStep`,
  `convexOn_adaptiveTubeAlphaRHS`, `convexOn_adaptiveTubeBetaRHS`,
  `convexOn_theta_adaptiveTubeAlphaRHS`, `convexOn_theta_adaptiveTubeBetaRHS`,
  `adaptiveTubeAlpha_forall_simplexTube_iff_vertices`,
  `adaptiveTubeBeta_forall_simplexTube_iff_vertices`,
  `adaptive_tube_step_mem_simplexTube_at_theta`,
  `adaptive_tube_step_mem_simplexTube_of_vertex_constraints`,
  `adaptive_tube_step_mem_simplexTube_icnn`, `adaptiveTubeAlpha_forall_convexHull_theta`,
  `adaptiveTubeBeta_forall_convexHull_theta`, `adaptive_tube_monotone_in_thetaSet`:
  adaptive robust tube constraints `\label{eq:robust_tube_constraints}`(a)--(b), convexity in both
  `s` and `\theta`, joint `(s_k^j, \theta^m)` vertex reduction for all
  `(s, \theta, w) \in \mathbb{S}_k \times \Theta_n \times \mathbb{W}`, ReLU ICNN instantiation,
  and nested-set monotonicity (`batch_bioreactor_tmpc.tex:684-712`).

## Source correspondence

- `\label{eq:robust_tube_constraints}`(a)--(b) (`batch_bioreactor_tmpc.tex:686-708`) ->
  `thetaPos`, `thetaNeg`, `regressorFeedbackJacobian`,
  `isRegressorFirstOrderLowerBound_of_convexOn_hasFDerivAt`, `adaptiveTubeAlphaRHS`,
  `adaptiveTubeBetaRHS`, `adaptivePerturbationStep`, `adaptive_tube_step_mem_simplexTube_at_theta`,
  `adaptivePerturbationStep_mem_simplexTube_of_convexHull`,
  `adaptive_tube_step_mem_simplexTube_of_vertex_constraints`,
  `adaptive_tube_step_mem_simplexTube_icnn`
- Nested parameter monotonicity (`batch_bioreactor_tmpc.tex:710-712`) ->
  `convexOn_theta_adaptiveTubeAlphaRHS`, `convexOn_theta_adaptiveTubeBetaRHS`,
  `adaptiveTubeAlpha_forall_convexHull_theta`, `adaptiveTubeBeta_forall_convexHull_theta`,
  `adaptive_tube_monotone_in_thetaSet`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Adaptive Robust Simplex Tube Constraints (17a)--(17b) -/

/-- Nonnegative component vector `\theta^m_+ = \max\{\theta^m, 0\}`
(`batch_bioreactor_tmpc.tex:706-708`). -/
def thetaPos {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) : ℝ :=
  max (θ m) 0

theorem thetaPos_def {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) :
    thetaPos θ m = max (θ m) 0 := by
  rfl

/-- Nonpositive component vector `\theta^m_- = \min\{\theta^m, 0\}`
(`batch_bioreactor_tmpc.tex:706-708`). -/
def thetaNeg {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) : ℝ :=
  min (θ m) 0

theorem thetaNeg_def {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) :
    thetaNeg θ m = min (θ m) 0 := by
  rfl

theorem thetaPos_nonneg {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) :
    0 ≤ thetaPos θ m :=
  le_max_right (θ m) 0

theorem thetaNeg_nonpos {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) :
    thetaNeg θ m ≤ 0 :=
  min_le_right (θ m) 0

theorem neg_thetaNeg_nonneg {nθ : ℕ} (θ : Fin nθ → ℝ) (m : Fin nθ) :
    0 ≤ -thetaNeg θ m := by
  linarith [thetaNeg_nonpos θ m]

/-- Exact componentwise sign decomposition `\theta^m_+ + \theta^m_- = \theta^m`
(`batch_bioreactor_tmpc.tex:706-708`). -/
@[simp, grind =]
theorem thetaPos_add_thetaNeg {nθ : ℕ} (θ : Fin nθ → ℝ) :
    thetaPos θ + thetaNeg θ = θ := by
  ext m
  simp only [Pi.add_apply, thetaPos_def, thetaNeg_def]
  have h := max_add_min (θ m) 0
  linarith

/-- Exact algebraic sign-split identity rewriting the bilinear product `(g_1 - g_2)^\top \theta^m`
as a difference of two nonnegative linear combinations of `g_1` and `g_2`:
`(g_1 - g_2)^\top \theta^m =
  ({\theta^m_+}^\top g_1 - {\theta^m_-}^\top g_2) - ({\theta^m_+}^\top g_2 - {\theta^m_-}^\top g_1)`
(`batch_bioreactor_tmpc.tex:689-702`). -/
theorem dcRegressor_dot_theta_eq_sub {nθ : ℕ} (g₁ g₂ θ : Fin nθ → ℝ) :
    (g₁ - g₂) ⬝ᵥ θ =
      (thetaPos θ ⬝ᵥ g₁ - thetaNeg θ ⬝ᵥ g₂) -
        (thetaPos θ ⬝ᵥ g₂ - thetaNeg θ ⬝ᵥ g₁) := by
  have hθ : θ = thetaPos θ + thetaNeg θ := (thetaPos_add_thetaNeg θ).symm
  conv_lhs => rw [hθ]
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Right-hand side of the adaptive robust `\alpha_{k+1}` tube constraint
`\label{eq:robust_tube_constraints}`(a) (`batch_bioreactor_tmpc.tex:688-694`):
`-s_k^j + \delta f_2(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k)
  - \delta f_2(x_k^\circ, u_k^\circ) - (F_{1,k} s_k^j + B_{1,k} c_k) - \delta w_{\min}
  + \underline{e}_2 {\theta^m_+}^\top
      (\delta g_2(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k) -
        \delta g_2(x_k^\circ, u_k^\circ))
  - \underline{e}_2 {\theta^m_+}^\top (G_{1,k} s_k^j + B^g_{1,k} c_k)
  - \underline{e}_2 {\theta^m_-}^\top
      (\delta g_1(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k) -
        \delta g_1(x_k^\circ, u_k^\circ))
  + \underline{e}_2 {\theta^m_-}^\top (G_{2,k} s_k^j + B^g_{2,k} c_k)`. -/
def adaptiveTubeAlphaRHS {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) (s : Fin nx → ℝ) : Fin nx → ℝ :=
  tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s +
    (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) -
      thetaPos θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁) -
      thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) +
      thetaNeg θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂)) • (Pi.single sIdx (1 : ℝ))

theorem adaptiveTubeAlphaRHS_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) (s : Fin nx → ℝ) :
    adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂ θ c s =
      tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s +
        (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) -
          thetaPos θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁) -
          thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) +
          thetaNeg θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂)) • (Pi.single sIdx (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem adaptiveTubeAlphaRHS_apply {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) (s : Fin nx → ℝ) (i : Fin nx) :
    adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂ θ c s i =
      tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i +
        (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) -
          thetaPos θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁) -
          thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) +
          thetaNeg θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂)) *
          (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i := by
  rfl

/-- Right-hand side of the adaptive robust `\beta_{k+1}` tube constraint
`\label{eq:robust_tube_constraints}`(b) (`batch_bioreactor_tmpc.tex:696-702`):
`\underline{1}^\top
    (s_k^j + \delta f_1(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k) -
      \delta f_1(x_k^\circ, u_k^\circ))
  - \underline{1}^\top (F_{2,k} s_k^j + B_{2,k} c_k) + \delta w_{\max}
  + {\theta^m_+}^\top
      (\delta g_1(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k) -
        \delta g_1(x_k^\circ, u_k^\circ))
  - {\theta^m_+}^\top (G_{2,k} s_k^j + B^g_{2,k} c_k)
  - {\theta^m_-}^\top
      (\delta g_2(x_k^\circ + s_k^j, u_k^\circ + K_k s_k^j + c_k) -
        \delta g_2(x_k^\circ, u_k^\circ))
  + {\theta^m_-}^\top (G_{1,k} s_k^j + B^g_{1,k} c_k)`. -/
def adaptiveTubeBetaRHS {nx nθ : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) (s : Fin nx → ℝ) : ℝ :=
  tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s +
    thetaPos θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) -
    thetaPos θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂) -
    thetaNeg θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) +
    thetaNeg θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁)

theorem adaptiveTubeBetaRHS_def {nx nθ : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) (s : Fin nx → ℝ) :
    adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θ c s =
      tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s +
        thetaPos θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) -
        thetaPos θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂) -
        thetaNeg θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) +
        thetaNeg θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁) := by
  rfl

/-- State perturbation evolution for the linearly parameterized DC system
(`\label{eq:linpar_dt_dc_model}` and `\label{eq:robust_tube_constraints}`,
`batch_bioreactor_tmpc.tex:622-625, 684-708`). -/
def adaptivePerturbationStep {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (θ : Fin nθ → ℝ)
    (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) : Fin nx → ℝ :=
  dcPerturbationStep δ f₁ f₂ xNom uNom s v w +
    (θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + v) - g₁ xNom uNom) -
      δ • (g₂ (xNom + s) (uNom + v) - g₂ xNom uNom))) • (Pi.single sIdx (1 : ℝ))

theorem adaptivePerturbationStep_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (θ : Fin nθ → ℝ)
    (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) :
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s v w =
      dcPerturbationStep δ f₁ f₂ xNom uNom s v w +
        (θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + v) - g₁ xNom uNom) -
          δ • (g₂ (xNom + s) (uNom + v) - g₂ xNom uNom))) • (Pi.single sIdx (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem adaptivePerturbationStep_apply {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (θ : Fin nθ → ℝ)
    (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ) (i : Fin nx) :
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s v w i =
      dcPerturbationStep δ f₁ f₂ xNom uNom s v w i +
        (θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + v) - g₁ xNom uNom) -
          δ • (g₂ (xNom + s) (uNom + v) - g₂ xNom uNom))) *
          (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i := by
  rfl

/-- Closed-loop linearized regressor Jacobian `G_{i,k} = \delta (A^g_{i,k} + B^g_{i,k} K_k)`
(`batch_bioreactor_tmpc.tex:704`). -/
def regressorFeedbackJacobian {nx nθ : ℕ} (δ : ℝ)
    (Ag : Matrix (Fin nθ) (Fin nx) ℝ) (Bug : Fin nθ → ℝ) (K : Fin nx → ℝ) :
    Matrix (Fin nθ) (Fin nx) ℝ :=
  Matrix.of fun m col ↦ δ * (Ag m col + Bug m * K col)

theorem regressorFeedbackJacobian_apply {nx nθ : ℕ} (δ : ℝ)
    (Ag : Matrix (Fin nθ) (Fin nx) ℝ) (Bug : Fin nθ → ℝ) (K : Fin nx → ℝ)
    (m : Fin nθ) (col : Fin nx) :
    regressorFeedbackJacobian δ Ag Bug K m col = δ * (Ag m col + Bug m * K col) := by
  rfl

/-- Matrix-vector product `(G_{i,k} s)_m = \delta ((A^g_{i,k} s)_m + B^g_{i,k,m} (K^\top s))`. -/
theorem regressorFeedbackJacobian_mulVec_apply {nx nθ : ℕ} (δ : ℝ)
    (Ag : Matrix (Fin nθ) (Fin nx) ℝ) (Bug : Fin nθ → ℝ) (K s : Fin nx → ℝ) (m : Fin nθ) :
    (regressorFeedbackJacobian δ Ag Bug K *ᵥ s) m =
      δ * ((Ag *ᵥ s) m + Bug m * (K ⬝ᵥ s)) := by
  simp only [mulVec, dotProduct, regressorFeedbackJacobian_apply]
  have hsum :
      ∑ col : Fin nx, δ * (Ag m col + Bug m * K col) * s col =
        ∑ col : Fin nx, (δ * (Ag m col * s col) + (δ * Bug m) * (K col * s col)) := by
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Continuous linear functional on `Fin (nx + 1) → ℝ` representing row `m` of the regressor
Jacobian `[A^g_{i,k} \;\; B^g_{i,k}]` (`batch_bioreactor_tmpc.tex:704`). -/
noncomputable def regressorJacobianRowCLM {nx nθ : ℕ}
    (Ag : Matrix (Fin nθ) (Fin nx) ℝ) (Bug : Fin nθ → ℝ) (m : Fin nθ) :
    (Fin (nx + 1) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ (∑ r : Fin nx, Ag m r * y r.castSucc) + Bug m * y (Fin.last nx)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ r : Fin nx, Ag m r * (c * y r.castSucc) =
            c * ∑ r : Fin nx, Ag m r * y r.castSucc := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [hsum]
        ring }

theorem regressorJacobianRowCLM_joinStateControl {nx nθ : ℕ}
    (Ag : Matrix (Fin nθ) (Fin nx) ℝ) (Bug : Fin nθ → ℝ) (s : Fin nx → ℝ) (v : ℝ) (m : Fin nθ) :
    regressorJacobianRowCLM Ag Bug m (joinStateControl s v) = (Ag *ᵥ s) m + Bug m * v := by
  change (∑ r : Fin nx, Ag m r * (joinStateControl s v) r.castSucc) +
      Bug m * (joinStateControl s v) (Fin.last nx) = (Ag *ᵥ s) m + Bug m * v
  simp only [joinStateControl_castSucc, joinStateControl_last, Matrix.mulVec, dotProduct]

/-- First-order convexity lower bound for a regressor map `g_i : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ`
(`batch_bioreactor_tmpc.tex:704`). -/
def IsRegressorFirstOrderLowerBound {nx nθ : ℕ} (δ : ℝ)
    (g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (G : Matrix (Fin nθ) (Fin nx) ℝ) (Bg : Fin nθ → ℝ) : Prop :=
  ∀ (s : Fin nx → ℝ) (c : ℝ) (m : Fin nθ),
    (G *ᵥ s) m + Bg m * c ≤
      δ * (g (xNom + s) (uNom + twoDofControl K c s) m - g xNom uNom m)

theorem isRegressorFirstOrderLowerBound_def {nx nθ : ℕ} (δ : ℝ)
    (g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (G : Matrix (Fin nθ) (Fin nx) ℝ) (Bg : Fin nθ → ℝ) :
    IsRegressorFirstOrderLowerBound δ g xNom uNom K G Bg =
      (∀ (s : Fin nx → ℝ) (c : ℝ) (m : Fin nθ),
        (G *ᵥ s) m + Bg m * c ≤
          δ * (g (xNom + s) (uNom + twoDofControl K c s) m - g xNom uNom m)) := by
  rfl

@[simp, grind =]
theorem isRegressorFirstOrderLowerBound_iff {nx nθ : ℕ} (δ : ℝ)
    (g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (G : Matrix (Fin nθ) (Fin nx) ℝ) (Bg : Fin nθ → ℝ) :
    IsRegressorFirstOrderLowerBound δ g xNom uNom K G Bg ↔
      ∀ (s : Fin nx → ℝ) (c : ℝ) (m : Fin nθ),
        (G *ᵥ s) m + Bg m * c ≤
          δ * (g (xNom + s) (uNom + twoDofControl K c s) m - g xNom uNom m) := by
  rfl

theorem isRegressorFirstOrderLowerBound_of_supporting_increment {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    {Ag : Matrix (Fin nθ) (Fin nx) ℝ} {Bug : Fin nθ → ℝ}
    (hsupp : ∀ (s : Fin nx → ℝ) (v : ℝ) (m : Fin nθ),
      (Ag *ᵥ s) m + Bug m * v ≤ g (xNom + s) (uNom + v) m - g xNom uNom m) :
    IsRegressorFirstOrderLowerBound δ g xNom uNom K
      (regressorFeedbackJacobian δ Ag Bug K) (δ • Bug) := by
  intro s c m
  have hstep := mul_le_mul_of_nonneg_left (hsupp s (twoDofControl K c s) m) hδ
  rw [twoDofControl_apply] at hstep
  rw [regressorFeedbackJacobian_mulVec_apply, Pi.smul_apply, smul_eq_mul, twoDofControl_apply]
  linarith

/-- **First-Order Convexity Supporting Bound for Regressors from `ConvexOn` and `HasFDerivAt`**
(`batch_bioreactor_tmpc.tex:704`): derives `IsRegressorFirstOrderLowerBound` directly from
`ConvexOn` and `HasFDerivAt` via `ConvexOn.le_slope_of_hasDerivAt`. -/
theorem isRegressorFirstOrderLowerBound_of_convexOn_hasFDerivAt {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    {Ag : Matrix (Fin nθ) (Fin nx) ℝ} {Bug : Fin nθ → ℝ}
    (hg_conv : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m))
    (hg_deriv : ∀ m : Fin nθ,
      HasFDerivAt (fun y : Fin (nx + 1) → ℝ ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m)
        (regressorJacobianRowCLM Ag Bug m) (joinStateControl xNom uNom)) :
    IsRegressorFirstOrderLowerBound δ g xNom uNom K
      (regressorFeedbackJacobian δ Ag Bug K) (δ • Bug) := by
  refine isRegressorFirstOrderLowerBound_of_supporting_increment hδ fun s v m ↦ ?_
  let y₀ := joinStateControl xNom uNom
  let dy := joinStateControl s v
  let gm : (Fin (nx + 1) → ℝ) → ℝ := fun y ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m
  let φ : ℝ → ℝ := fun t ↦ gm (y₀ + t • dy)
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hcomb : y₀ + (a * t₁ + b * t₂) • dy = a • (y₀ + t₁ • dy) + b • (y₀ + t₂ • dy) := by
      have hy₀ : y₀ = a • y₀ + b • y₀ := by rw [← add_smul, hab, one_smul]
      calc y₀ + (a * t₁ + b * t₂) • dy
          = (a • y₀ + b • y₀) + (a • (t₁ • dy) + b • (t₂ • dy)) := by
              rw [← hy₀, add_smul, mul_smul, mul_smul]
        _ = a • (y₀ + t₁ • dy) + b • (y₀ + t₂ • dy) := by rw [smul_add, smul_add]; abel
    dsimp only [φ]; simp only [smul_eq_mul]; rw [hcomb]
    exact (hg_conv m).2 (mem_univ _) (mem_univ _) ha hb hab
  have hγ : HasDerivAt (fun t : ℝ ↦ y₀ + t • dy) dy 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const dy).const_add y₀
    rwa [one_smul] at h1
  have hφ_deriv : HasDerivAt φ ((regressorJacobianRowCLM Ag Bug m) dy) 0 := by
    have hfy : (fun t : ℝ ↦ y₀ + t • dy) 0 = y₀ := by simp
    have hderiv0 :
        HasFDerivAt gm (regressorJacobianRowCLM Ag Bug m) ((fun t : ℝ ↦ y₀ + t • dy) 0) := by
      rw [hfy]
      exact hg_deriv m
    exact hderiv0.comp_hasDerivAt 0 hγ
  have hslope := hφ_conv.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one
    hφ_deriv
  have hslope_eq : slope φ 0 1 = φ 1 - φ 0 := by simp [slope_def_field]
  have hφ0 : φ 0 = g xNom uNom m := by
    have hx : (fun r : Fin nx ↦ y₀ r.castSucc) = xNom := by
      ext r; exact joinStateControl_castSucc xNom uNom r
    simp only [φ, gm, zero_smul, add_zero, y₀, joinStateControl_last]
    rw [hx]
  have hφ1 : φ 1 = g (xNom + s) (uNom + v) m := by
    have hsum : y₀ + (1 : ℝ) • dy = joinStateControl (xNom + s) (uNom + v) := by
      rw [one_smul]; ext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k <;> simp [y₀, dy]
    have hx : (fun r : Fin nx ↦ joinStateControl (xNom + s) (uNom + v) r.castSucc) = xNom + s := by
      ext r; exact joinStateControl_castSucc (xNom + s) (uNom + v) r
    dsimp only [φ, gm]; rw [hsum, joinStateControl_last, hx]
  have hj := regressorJacobianRowCLM_joinStateControl Ag Bug s v m
  dsimp only [dy] at hslope
  rw [hslope_eq, hφ1, hφ0, hj] at hslope
  exact hslope

/-- Lifting componentwise convexity of a regressor `g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ` along the
two-degree-of-freedom affine map `s ↦ (x^\circ + s, u^\circ + K \cdot s + c)`. -/
theorem convexOn_comp_twoDof_regressor {nx nθ : ℕ}
    {g : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    (hg : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun y : Fin (nx + 1) → ℝ ↦ g (fun r ↦ y r.castSucc) (y (Fin.last nx)) m))
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ) (c : ℝ) (m : Fin nθ) :
    ConvexOn ℝ univ (fun s : Fin nx → ℝ ↦ g (xNom + s) (uNom + twoDofControl K c s) m) := by
  have hconv := convexOn_comp_twoDof_affine (hg m) xNom uNom K c
  have heq :
      (fun s : Fin nx → ℝ ↦
        g (fun r ↦ joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) r.castSucc)
          (joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) (Fin.last nx)) m) =
      (fun s : Fin nx → ℝ ↦ g (xNom + s) (uNom + twoDofControl K c s) m) := by
    ext s
    have hx :
        (fun r : Fin nx ↦ joinStateControl (xNom + s) (uNom + (K ⬝ᵥ s + c)) r.castSucc) =
          xNom + s := by
      ext r; exact joinStateControl_castSucc _ _ r
    rw [hx, joinStateControl_last, twoDofControl_apply]
  rw [← heq]
  exact hconv

/-- **Convexity of Adaptive Constraint (17a) in Perturbation `s`**: when `f_2, g_1, g_2` are
componentwise convex along `s ↦ (x^\circ + s, u^\circ + K s + c)` and `\delta \ge 0`, every
coordinate of `adaptiveTubeAlphaRHS ... θ c s` is convex on any convex set `S`. -/
theorem convexOn_adaptiveTubeAlphaRHS {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (sIdx : Fin nx)
    {f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) {S : Set (Fin nx → ℝ)} (hS : Convex ℝ S)
    (hf₂ : ∀ i : Fin nx, ConvexOn ℝ S (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁ : ∀ m : Fin nθ, ConvexOn ℝ S (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂ : ∀ m : Fin nθ, ConvexOn ℝ S (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (i : Fin nx) :
    ConvexOn ℝ S
      (fun s ↦ adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
        G₁ G₂ Bg₁ Bg₂ θ c s i) := by
  have hbase := (convexOn_tubeAlphaRHS hδ F₁ B₁ wMinVec c hS hf₂ i).2
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb_base := hbase hx hy ha hb hab
  have hsingle : 0 ≤ (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i := by
    by_cases h : i = sIdx <;> simp [h]
  have hconst : ∀ q : ℝ, q = a * q + b * q := fun q ↦ by rw [← add_mul, hab, one_mul]
  have hpos_sum :
      thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₂ xNom uNom)) ≤
        a * (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + x) (uNom + twoDofControl K c x) - g₂ xNom uNom))) +
          b * (thetaPos θ ⬝ᵥ
            (δ • (g₂ (xNom + y) (uNom + twoDofControl K c y) - g₂ xNom uNom))) := by
    simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hgm := mul_le_mul_of_nonneg_left ((hg₂ m).2 hx hy ha hb hab) hδ
    have hpt := mul_le_mul_of_nonneg_left hgm (thetaPos_nonneg θ m)
    have hc := hconst (thetaPos θ m * (δ * g₂ xNom uNom m))
    simp only [smul_eq_mul] at hpt
    linarith
  have hneg_sum :
      -(thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₁ xNom uNom))) ≤
        a * (-(thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + x) (uNom + twoDofControl K c x) - g₁ xNom uNom)))) +
          b * (-(thetaNeg θ ⬝ᵥ
            (δ • (g₁ (xNom + y) (uNom + twoDofControl K c y) - g₁ xNom uNom)))) := by
    simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hgm := mul_le_mul_of_nonneg_left ((hg₁ m).2 hx hy ha hb hab) hδ
    have hpt := mul_le_mul_of_nonneg_left hgm (neg_thetaNeg_nonneg θ m)
    have hc := hconst (-thetaNeg θ m * (δ * g₁ xNom uNom m))
    simp only [smul_eq_mul] at hpt
    linarith
  have hG₁ :
      thetaPos θ ⬝ᵥ (G₁ *ᵥ (a • x + b • y) + c • Bg₁) =
        a * (thetaPos θ ⬝ᵥ (G₁ *ᵥ x + c • Bg₁)) + b * (thetaPos θ ⬝ᵥ (G₁ *ᵥ y + c • Bg₁)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc := hconst (thetaPos θ m * (c * Bg₁ m))
    linarith
  have hG₂ :
      thetaNeg θ ⬝ᵥ (G₂ *ᵥ (a • x + b • y) + c • Bg₂) =
        a * (thetaNeg θ ⬝ᵥ (G₂ *ᵥ x + c • Bg₂)) + b * (thetaNeg θ ⬝ᵥ (G₂ *ᵥ y + c • Bg₂)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc := hconst (thetaNeg θ m * (c * Bg₂ m))
    linarith
  have hcomb_mid :
      (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₂ xNom uNom)) -
        thetaPos θ ⬝ᵥ (G₁ *ᵥ (a • x + b • y) + c • Bg₁) -
        thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₁ xNom uNom)) +
        thetaNeg θ ⬝ᵥ (G₂ *ᵥ (a • x + b • y) + c • Bg₂)) ≤
      a * (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + x) (uNom + twoDofControl K c x) - g₂ xNom uNom)) -
        thetaPos θ ⬝ᵥ (G₁ *ᵥ x + c • Bg₁) -
        thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + x) (uNom + twoDofControl K c x) - g₁ xNom uNom)) +
        thetaNeg θ ⬝ᵥ (G₂ *ᵥ x + c • Bg₂)) +
      b * (thetaPos θ ⬝ᵥ (δ • (g₂ (xNom + y) (uNom + twoDofControl K c y) - g₂ xNom uNom)) -
        thetaPos θ ⬝ᵥ (G₁ *ᵥ y + c • Bg₁) -
        thetaNeg θ ⬝ᵥ (δ • (g₁ (xNom + y) (uNom + twoDofControl K c y) - g₁ xNom uNom)) +
        thetaNeg θ ⬝ᵥ (G₂ *ᵥ y + c • Bg₂)) := by
    linarith
  have hcomb_ext := mul_le_mul_of_nonneg_right hcomb_mid hsingle
  simp only [adaptiveTubeAlphaRHS_apply, smul_eq_mul] at hcomb_base ⊢
  linarith

/-- **Convexity of Adaptive Constraint (17b) in Perturbation `s`**: when `f_1, g_1, g_2` are
componentwise convex along `s ↦ (x^\circ + s, u^\circ + K s + c)` and `\delta \ge 0`,
`adaptiveTubeBetaRHS ... θ c s` is convex on any convex set `S`. -/
theorem convexOn_adaptiveTubeBetaRHS {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) {S : Set (Fin nx → ℝ)} (hS : Convex ℝ S)
    (hf₁ : ∀ i : Fin nx, ConvexOn ℝ S (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁ : ∀ m : Fin nθ, ConvexOn ℝ S (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂ : ∀ m : Fin nθ, ConvexOn ℝ S (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m)) :
    ConvexOn ℝ S
      (fun s ↦ adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θ c s) := by
  have hbase := (convexOn_tubeBetaRHS hδ F₂ B₂ wMax c hS hf₁).2
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb_base := hbase hx hy ha hb hab
  have hconst : ∀ q : ℝ, q = a * q + b * q := fun q ↦ by rw [← add_mul, hab, one_mul]
  have hpos_sum :
      thetaPos θ ⬝ᵥ (δ • (g₁ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₁ xNom uNom)) ≤
        a * (thetaPos θ ⬝ᵥ (δ • (g₁ (xNom + x) (uNom + twoDofControl K c x) - g₁ xNom uNom))) +
          b * (thetaPos θ ⬝ᵥ
            (δ • (g₁ (xNom + y) (uNom + twoDofControl K c y) - g₁ xNom uNom))) := by
    simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hgm := mul_le_mul_of_nonneg_left ((hg₁ m).2 hx hy ha hb hab) hδ
    have hpt := mul_le_mul_of_nonneg_left hgm (thetaPos_nonneg θ m)
    have hc := hconst (thetaPos θ m * (δ * g₁ xNom uNom m))
    simp only [smul_eq_mul] at hpt
    linarith
  have hneg_sum :
      -(thetaNeg θ ⬝ᵥ (δ • (g₂ (xNom + (a • x + b • y))
          (uNom + twoDofControl K c (a • x + b • y)) - g₂ xNom uNom))) ≤
        a * (-(thetaNeg θ ⬝ᵥ (δ • (g₂ (xNom + x) (uNom + twoDofControl K c x) - g₂ xNom uNom)))) +
          b * (-(thetaNeg θ ⬝ᵥ
            (δ • (g₂ (xNom + y) (uNom + twoDofControl K c y) - g₂ xNom uNom)))) := by
    simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.sum_neg_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hgm := mul_le_mul_of_nonneg_left ((hg₂ m).2 hx hy ha hb hab) hδ
    have hpt := mul_le_mul_of_nonneg_left hgm (neg_thetaNeg_nonneg θ m)
    have hc := hconst (-thetaNeg θ m * (δ * g₂ xNom uNom m))
    simp only [smul_eq_mul] at hpt
    linarith
  have hG₂ :
      thetaPos θ ⬝ᵥ (G₂ *ᵥ (a • x + b • y) + c • Bg₂) =
        a * (thetaPos θ ⬝ᵥ (G₂ *ᵥ x + c • Bg₂)) + b * (thetaPos θ ⬝ᵥ (G₂ *ᵥ y + c • Bg₂)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc := hconst (thetaPos θ m * (c * Bg₂ m))
    linarith
  have hG₁ :
      thetaNeg θ ⬝ᵥ (G₁ *ᵥ (a • x + b • y) + c • Bg₁) =
        a * (thetaNeg θ ⬝ᵥ (G₁ *ᵥ x + c • Bg₁)) + b * (thetaNeg θ ⬝ᵥ (G₁ *ᵥ y + c • Bg₁)) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc := hconst (thetaNeg θ m * (c * Bg₁ m))
    linarith
  simp only [adaptiveTubeBetaRHS_def, smul_eq_mul] at hcomb_base ⊢
  linarith

/-- Equivalence of the adaptive `\alpha_{k+1}` tube condition
`\label{eq:robust_tube_constraints}`(a) over `s \in \mathbb{S}_k` with the `n_x + 1` simplex vertex
inequalities `s_k^j = \mathrm{simplexVertex}\;\alpha_k\;\beta_k\;j`. -/
theorem adaptiveTubeAlpha_forall_simplexTube_iff_vertices {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (sIdx : Fin nx) {f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) {α : Fin nx → ℝ} {β : ℝ} (hαβ : 0 ≤ β + ∑ i : Fin nx, α i)
    (hf₂ : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁ : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂ : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (αNext : Fin nx → ℝ) :
    (∀ s ∈ simplexTube α β, ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
        G₁ G₂ Bg₁ Bg₂ θ c s i ≤ αNext i) ↔
    (∀ j : Option (Fin nx), ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
        G₁ G₂ Bg₁ Bg₂ θ c (simplexVertex α β j) i ≤ αNext i) := by
  constructor
  · intro h j i
    exact h (simplexVertex α β j) (simplexVertex_mem_simplexTube hαβ j) i
  · intro hvert s hs i
    have hconv := convexOn_adaptiveTubeAlphaRHS hδ sIdx F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂ θ c
      (convex_simplexTube α β) hf₂ hg₁ hg₂ i
    exact (forall_mem_simplexTube_le_iff_vertices hαβ hconv (αNext i)).mpr
      (fun j ↦ hvert j i) s hs

/-- Equivalence of the adaptive `\beta_{k+1}` tube condition `\label{eq:robust_tube_constraints}`(b)
over `s \in \mathbb{S}_k` with the `n_x + 1` simplex vertex inequalities
`s_k^j = \mathrm{simplexVertex}\;\alpha_k\;\beta_k\;j`. -/
theorem adaptiveTubeBeta_forall_simplexTube_iff_vertices {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (θ : Fin nθ → ℝ) (c : ℝ) {α : Fin nx → ℝ} {β : ℝ} (hαβ : 0 ≤ β + ∑ i : Fin nx, α i)
    (hf₁ : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁ : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂ : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (βNext : ℝ) :
    (∀ s ∈ simplexTube α β,
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
        G₁ G₂ Bg₁ Bg₂ θ c s ≤ βNext) ↔
    (∀ j : Option (Fin nx),
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
        G₁ G₂ Bg₁ Bg₂ θ c (simplexVertex α β j) ≤ βNext) :=
  forall_mem_simplexTube_le_iff_vertices hαβ
    (convexOn_adaptiveTubeBetaRHS hδ F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θ c
      (convex_simplexTube α β) hf₁ hg₁ hg₂) βNext

private lemma max_pos_min_neg_split (x a b : ℝ) :
    max x 0 * a - min x 0 * b = (a + b) * max x 0 - b * x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, min_eq_right hx]; ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', min_eq_left hx']; ring

private lemma convexOn_max_zero_coord {nθ : ℕ} (m : Fin nθ) :
    ConvexOn ℝ univ (fun θ : Fin nθ → ℝ ↦ max (θ m) 0) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [max_le_iff]
  refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

/-- **Convexity of Adaptive Constraint (17a) in Parameter `\theta`**: under the regressor
first-order lower bounds on `g_1, g_2`, `\theta \mapsto \mathrm{adaptiveTubeAlphaRHS}\;\theta\;s\;i`
is convex on all of `\mathbb{R}^{n_\theta}`, because
`\theta_+^\top a - \theta_-^\top b = \sum_m ((a_m + b_m) \max(\theta_m, 0) - b_m \theta_m)`
with `a_m + b_m = (\delta \Delta g_{1,m} - L_{1,m}) + (\delta \Delta g_{2,m} - L_{2,m}) \ge 0`. -/
theorem convexOn_theta_adaptiveTubeAlphaRHS {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    {G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ} {Bg₁ Bg₂ : Fin nθ → ℝ}
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    (c : ℝ) (s : Fin nx → ℝ) (i : Fin nx) :
    ConvexOn ℝ univ
      (fun θ ↦ adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
        G₁ G₂ Bg₁ Bg₂ θ c s i) := by
  let a : Fin nθ → ℝ := fun m ↦
    δ * (g₂ (xNom + s) (uNom + twoDofControl K c s) m - g₂ xNom uNom m) -
      ((G₁ *ᵥ s) m + c * Bg₁ m)
  let b : Fin nθ → ℝ := fun m ↦
    δ * (g₁ (xNom + s) (uNom + twoDofControl K c s) m - g₁ xNom uNom m) -
      ((G₂ *ᵥ s) m + c * Bg₂ m)
  have hab_nonneg : ∀ m : Fin nθ, 0 ≤ a m + b m := by
    intro m
    have h1 := hg₁ s c m
    have h2 := hg₂ s c m
    dsimp [a, b]
    linarith
  let e : ℝ := (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i
  have he_nonneg : 0 ≤ e := by by_cases h : i = sIdx <;> simp [e, h]
  have hrewrite : ∀ θ : Fin nθ → ℝ,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
          G₁ G₂ Bg₁ Bg₂ θ c s i =
        tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i +
          e * ∑ m : Fin nθ, ((a m + b m) * max (θ m) 0 - b m * θ m) := by
    intro θ
    rw [adaptiveTubeAlphaRHS_apply]
    congr 1
    rw [mul_comm _ e]
    congr 1
    simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, thetaPos_def,
      thetaNeg_def]
    calc (∑ m, max (θ m) 0 *
            (δ * (g₂ (xNom + s) (uNom + twoDofControl K c s) m - g₂ xNom uNom m))) -
          (∑ m, max (θ m) 0 * ((G₁ *ᵥ s) m + c * Bg₁ m)) -
          (∑ m, min (θ m) 0 *
            (δ * (g₁ (xNom + s) (uNom + twoDofControl K c s) m - g₁ xNom uNom m))) +
          (∑ m, min (θ m) 0 * ((G₂ *ᵥ s) m + c * Bg₂ m))
        = ∑ m : Fin nθ, (max (θ m) 0 * a m - min (θ m) 0 * b m) := by
            simp only [a, b, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin nθ, ((a m + b m) * max (θ m) 0 - b m * θ m) := by
            refine Finset.sum_congr rfl fun m _ ↦ max_pos_min_neg_split (θ m) (a m) (b m)
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ u v hu hv huv ↦ ?_⟩
  dsimp only
  rw [hrewrite, hrewrite θ₁, hrewrite θ₂]
  have hconst : ∀ q : ℝ, q = u * q + v * q := fun q ↦ by rw [← add_mul, huv, one_mul]
  have hsum_le :
      ∑ m : Fin nθ, ((a m + b m) * max ((u • θ₁ + v • θ₂) m) 0 - b m * (u • θ₁ + v • θ₂) m) ≤
        u * ∑ m : Fin nθ, ((a m + b m) * max (θ₁ m) 0 - b m * θ₁ m) +
          v * ∑ m : Fin nθ, ((a m + b m) * max (θ₂ m) 0 - b m * θ₂ m) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm := (convexOn_max_zero_coord m).2 (mem_univ θ₁) (mem_univ θ₂) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left hm (hab_nonneg m)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
    linarith
  have he_le := mul_le_mul_of_nonneg_left hsum_le he_nonneg
  have hc := hconst (tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i)
  simp only [smul_eq_mul]
  linarith

/-- **Convexity of Adaptive Constraint (17b) in Parameter `\theta`**: under the regressor
first-order lower bounds on `g_1, g_2`, `\theta \mapsto \mathrm{adaptiveTubeBetaRHS}\;\theta\;s`
is convex on all of `\mathbb{R}^{n_\theta}`. -/
theorem convexOn_theta_adaptiveTubeBetaRHS {nx nθ : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    {G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ} {Bg₁ Bg₂ : Fin nθ → ℝ}
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    (c : ℝ) (s : Fin nx → ℝ) :
    ConvexOn ℝ univ
      (fun θ ↦ adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
        G₁ G₂ Bg₁ Bg₂ θ c s) := by
  let a : Fin nθ → ℝ := fun m ↦
    δ * (g₁ (xNom + s) (uNom + twoDofControl K c s) m - g₁ xNom uNom m) -
      ((G₂ *ᵥ s) m + c * Bg₂ m)
  let b : Fin nθ → ℝ := fun m ↦
    δ * (g₂ (xNom + s) (uNom + twoDofControl K c s) m - g₂ xNom uNom m) -
      ((G₁ *ᵥ s) m + c * Bg₁ m)
  have hab_nonneg : ∀ m : Fin nθ, 0 ≤ a m + b m := by
    intro m
    have h1 := hg₁ s c m
    have h2 := hg₂ s c m
    dsimp [a, b]
    linarith
  have hrewrite : ∀ θ : Fin nθ → ℝ,
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θ c s =
        tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s +
          ∑ m : Fin nθ, ((a m + b m) * max (θ m) 0 - b m * θ m) := by
    intro θ
    rw [adaptiveTubeBetaRHS_def]
    have hsum :
        thetaPos θ ⬝ᵥ (δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)) -
          thetaPos θ ⬝ᵥ (G₂ *ᵥ s + c • Bg₂) -
          thetaNeg θ ⬝ᵥ (δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)) +
          thetaNeg θ ⬝ᵥ (G₁ *ᵥ s + c • Bg₁) =
            ∑ m : Fin nθ, ((a m + b m) * max (θ m) 0 - b m * θ m) := by
      simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, thetaPos_def,
        thetaNeg_def]
      calc (∑ m, max (θ m) 0 *
              (δ * (g₁ (xNom + s) (uNom + twoDofControl K c s) m - g₁ xNom uNom m))) -
            (∑ m, max (θ m) 0 * ((G₂ *ᵥ s) m + c * Bg₂ m)) -
            (∑ m, min (θ m) 0 *
              (δ * (g₂ (xNom + s) (uNom + twoDofControl K c s) m - g₂ xNom uNom m))) +
            (∑ m, min (θ m) 0 * ((G₁ *ᵥ s) m + c * Bg₁ m))
          = ∑ m : Fin nθ, (max (θ m) 0 * a m - min (θ m) 0 * b m) := by
              simp only [a, b, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ m : Fin nθ, ((a m + b m) * max (θ m) 0 - b m * θ m) := by
              refine Finset.sum_congr rfl fun m _ ↦ max_pos_min_neg_split (θ m) (a m) (b m)
    linarith
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ u v hu hv huv ↦ ?_⟩
  dsimp only
  rw [hrewrite, hrewrite θ₁, hrewrite θ₂]
  have hconst : ∀ q : ℝ, q = u * q + v * q := fun q ↦ by rw [← add_mul, huv, one_mul]
  have hsum_le :
      ∑ m : Fin nθ, ((a m + b m) * max ((u • θ₁ + v • θ₂) m) 0 - b m * (u • θ₁ + v • θ₂) m) ≤
        u * ∑ m : Fin nθ, ((a m + b m) * max (θ₁ m) 0 - b m * θ₁ m) +
          v * ∑ m : Fin nθ, ((a m + b m) * max (θ₂ m) 0 - b m * θ₂ m) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm := (convexOn_max_zero_coord m).2 (mem_univ θ₁) (mem_univ θ₂) hu hv huv
    have hmul := mul_le_mul_of_nonneg_left hm (hab_nonneg m)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
    linarith
  have hc := hconst (tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s)
  simp only [smul_eq_mul]
  linarith

/-- **One-Step Adaptive Tube Containment from `\label{eq:robust_tube_constraints}`(a)--(b)**
(`batch_bioreactor_tmpc.tex:684-708`):
For any parameter vertex `\theta^m`, if `f_1, f_2, g_1, g_2` satisfy their first-order convexity
lower bounds and `\alpha_{k+1}, \beta_{k+1}` satisfy
`\label{eq:robust_tube_constraints}`(a)--(b) at `(s_k, \theta^m)`, then
`adaptivePerturbationStep ... \theta^m s_k v_k w_k \in \mathbb{S}(\alpha_{k+1}, \beta_{k+1})`
for all `w_k` with `w_{\min} \le w_k` and `\underline{1}^\top w_k \le w_{\max}`. -/
theorem adaptive_tube_step_mem_simplexTube_at_theta {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ)
    (hf₁ : IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁)
    (hf₂ : IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂)
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    (θ : Fin nθ → ℝ) (s : Fin nx → ℝ) (c : ℝ) {w : Fin nx → ℝ}
    (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα : ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂ θ c s i ≤
        αNext i)
    (hβ :
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θ c s ≤ βNext) :
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s (twoDofControl K c s) w ∈
      simplexTube αNext βNext := by
  let Δg₁ : Fin nθ → ℝ := δ • (g₁ (xNom + s) (uNom + twoDofControl K c s) - g₁ xNom uNom)
  let Δg₂ : Fin nθ → ℝ := δ • (g₂ (xNom + s) (uNom + twoDofControl K c s) - g₂ xNom uNom)
  let L₁ : Fin nθ → ℝ := G₁ *ᵥ s + c • Bg₁
  let L₂ : Fin nθ → ℝ := G₂ *ᵥ s + c • Bg₂
  have hL₁_le : ∀ m : Fin nθ, L₁ m ≤ Δg₁ m := by
    intro m; have hm := hg₁ s c m; dsimp [L₁, Δg₁]; linarith
  have hL₂_le : ∀ m : Fin nθ, L₂ m ≤ Δg₂ m := by
    intro m; have hm := hg₂ s c m; dsimp [L₂, Δg₂]; linarith
  have hpos_L₁ : thetaPos θ ⬝ᵥ L₁ ≤ thetaPos θ ⬝ᵥ Δg₁ :=
    Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hL₁_le m) (thetaPos_nonneg θ m)
  have hpos_L₂ : thetaPos θ ⬝ᵥ L₂ ≤ thetaPos θ ⬝ᵥ Δg₂ :=
    Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hL₂_le m) (thetaPos_nonneg θ m)
  have hneg_L₁ : thetaNeg θ ⬝ᵥ Δg₁ ≤ thetaNeg θ ⬝ᵥ L₁ := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonpos_left (hL₁_le m) (thetaNeg_nonpos θ m)
  have hneg_L₂ : thetaNeg θ ⬝ᵥ Δg₂ ≤ thetaNeg θ ⬝ᵥ L₂ := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonpos_left (hL₂_le m) (thetaNeg_nonpos θ m)
  have hθ_decomp :
      θ ⬝ᵥ (Δg₁ - Δg₂) =
        (thetaPos θ ⬝ᵥ Δg₁ - thetaNeg θ ⬝ᵥ Δg₂) -
          (thetaPos θ ⬝ᵥ Δg₂ - thetaNeg θ ⬝ᵥ Δg₁) := by
    rw [dotProduct_comm, dcRegressor_dot_theta_eq_sub]
  rw [mem_simplexTube_iff]
  constructor
  · intro i
    have hlow := s_dynamics_repaired_lower_bound hδ f₁ f₂ xNom uNom K F₁ B₁ wMinVec hf₁ s c hw_min i
    have hrel := tubeAlphaRHS_eq_neg_sDynamicsLowerRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i
    have hsingle : 0 ≤ (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i := by
      by_cases h : i = sIdx <;> simp [h]
    have hθ_low :
        -(θ ⬝ᵥ (Δg₁ - Δg₂)) ≤
          thetaPos θ ⬝ᵥ Δg₂ - thetaPos θ ⬝ᵥ L₁ -
            thetaNeg θ ⬝ᵥ Δg₁ + thetaNeg θ ⬝ᵥ L₂ := by linarith
    have hθ_low_i := mul_le_mul_of_nonneg_right hθ_low hsingle
    have hαi := hα i
    simp only [adaptiveTubeAlphaRHS_def, adaptivePerturbationStep_def,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hαi ⊢
    change -(dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i +
      (θ ⬝ᵥ (Δg₁ - Δg₂)) * (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i) ≤ αNext i
    change tubeAlphaRHS δ f₂ xNom uNom K F₁ B₁ wMinVec c s i +
      (thetaPos θ ⬝ᵥ Δg₂ - thetaPos θ ⬝ᵥ L₁ -
        thetaNeg θ ⬝ᵥ Δg₁ + thetaNeg θ ⬝ᵥ L₂) *
        (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i ≤ αNext i at hαi
    linarith
  · have hsum_single : ∑ i : Fin nx, (Pi.single sIdx (1 : ℝ) : Fin nx → ℝ) i = 1 := by
      rw [Finset.sum_eq_single sIdx]
      · simp
      · intro i _ his; simp [Pi.single_eq_of_ne his]
      · intro hs; exact (hs (Finset.mem_univ sIdx)).elim
    have hsum_dc :
        ∑ i : Fin nx, dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i ≤
          tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s := by
      rw [tubeBetaRHS_def]
      have hterm :
          ∑ i : Fin nx, dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w i ≤
            ∑ i : Fin nx,
              ((s i + δ * (f₁ (xNom + s) (uNom + twoDofControl K c s) i - f₁ xNom uNom i) -
                (F₂ *ᵥ s) i - B₂ i * c) + δ * w i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h2 := (isFirstOrderLowerBound_iff δ f₂ xNom uNom K F₂ B₂).mp hf₂ s c i
        simp only [dcPerturbationStep_apply]
        linarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
      have hw_step := mul_le_mul_of_nonneg_left hw_max hδ
      linarith
    have hθ_up :
        θ ⬝ᵥ (Δg₁ - Δg₂) ≤
          thetaPos θ ⬝ᵥ Δg₁ - thetaPos θ ⬝ᵥ L₂ -
            thetaNeg θ ⬝ᵥ Δg₂ + thetaNeg θ ⬝ᵥ L₁ := by linarith
    simp only [adaptivePerturbationStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum_single, mul_one]
    change (∑ x : Fin nx, dcPerturbationStep δ f₁ f₂ xNom uNom s (twoDofControl K c s) w x) +
      θ ⬝ᵥ (Δg₁ - Δg₂) ≤ βNext
    change tubeBetaRHS δ f₁ xNom uNom K F₂ B₂ wMax c s +
      thetaPos θ ⬝ᵥ Δg₁ - thetaPos θ ⬝ᵥ L₂ -
      thetaNeg θ ⬝ᵥ Δg₂ + thetaNeg θ ⬝ᵥ L₁ ≤ βNext at hβ
    linarith

/-- **Convex Hull Parameter Set Extension for Adaptive Simplex Tube Containment**
(`batch_bioreactor_tmpc.tex:684-708`):
Because `θ ↦ adaptivePerturbationStep ... θ s v w` is affine in `θ` and
`\mathbb{S}(\alpha_{k+1}, \beta_{k+1})` is convex, if `adaptivePerturbationStep ... θ^m s v w`
lies in `\mathbb{S}(\alpha_{k+1}, \beta_{k+1})` at every vertex `θ^m` of `\Theta_n`, then
`adaptivePerturbationStep ... θ s v w \in \mathbb{S}(\alpha_{k+1}, \beta_{k+1})` for **every**
`\theta \in \mathrm{convexHull}\;\mathbb{R}\;\Theta_{\mathrm{vert}}`. -/
theorem adaptivePerturbationStep_mem_simplexTube_of_convexHull {nx nθ : ℕ}
    (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ)
    (s : Fin nx → ℝ) (v : ℝ) (w : Fin nx → ℝ)
    (αNext : Fin nx → ℝ) (βNext : ℝ)
    {Θvert : Set (Fin nθ → ℝ)}
    (hvert : ∀ θm ∈ Θvert,
      adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θm s v w ∈
        simplexTube αNext βNext)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert) :
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s v w ∈
      simplexTube αNext βNext := by
  let S : Set (Fin nθ → ℝ) :=
    {θ' | adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ' s v w ∈
      simplexTube αNext βNext}
  have hS_conv : Convex ℝ S := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
    have haff :
        adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom (a • θ₁ + b • θ₂) s v w =
          a • adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ₁ s v w +
            b • adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ₂ s v w := by
      ext i
      have hab_one :
          dcPerturbationStep δ f₁ f₂ xNom uNom s v w i =
            (a + b) * dcPerturbationStep δ f₁ f₂ xNom uNom s v w i := by rw [hab, one_mul]
      simp only [adaptivePerturbationStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_dotProduct, smul_dotProduct]
      linarith
    change adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom (a • θ₁ + b • θ₂) s v w ∈
      simplexTube αNext βNext
    rw [haff]
    exact (convex_simplexTube αNext βNext) hθ₁ hθ₂ ha hb hab
  exact convexHull_min (fun θm hθm ↦ hvert θm hθm) hS_conv hθ

/-- **Joint `(s_k^j, \theta^m)` Vertex Reduction for Robust Adaptive Tube Containment**
(`batch_bioreactor_tmpc.tex:684-708`):
When `f_1, f_2, g_1, g_2` are componentwise convex and satisfy their first-order lower bounds,
checking `\label{eq:robust_tube_constraints}`(a)--(b) solely at the finitely many vertices
`(s_k^j, \theta^m) \in \{\mathrm{simplexVertex}\;\alpha\;\beta\;j\} \times \Theta_{\mathrm{vert}}`
guarantees `adaptivePerturbationStep ... \theta s (K s + c) w` lies in `\mathbb{S}_{k+1}` for
**all** `(s, \theta, w)` in `\mathbb{S}(\alpha, \beta) \times \mathrm{conv}(\Theta_{\mathrm{vert}})
  \times \mathbb{W}`. -/
theorem adaptive_tube_step_mem_simplexTube_of_vertex_constraints {nx nθ : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ) (c : ℝ)
    (hf₁_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁_conv : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂_conv : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (hf₁_lb : IsFirstOrderLowerBound δ f₁ xNom uNom K F₁ B₁)
    (hf₂_lb : IsFirstOrderLowerBound δ f₂ xNom uNom K F₂ B₂)
    (hg₁_lb : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂_lb : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    {Θvert : Set (Fin nθ → ℝ)} {α : Fin nx → ℝ} {β : ℝ}
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert)
    {w : Fin nx → ℝ} (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα_vert : ∀ θm ∈ Θvert, ∀ j : Option (Fin nx), ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂
        θm c (simplexVertex α β j) i ≤ αNext i)
    (hβ_vert : ∀ θm ∈ Θvert, ∀ j : Option (Fin nx),
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂
        θm c (simplexVertex α β j) ≤ βNext) :
    adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s (twoDofControl K c s) w ∈
      simplexTube αNext βNext := by
  have hαβ : 0 ≤ β + ∑ i : Fin nx, α i := nonneg_beta_add_sum_alpha_of_mem_simplexTube hs
  have hf₁_sub : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun z ↦ f₁ (xNom + z) (uNom + twoDofControl K c z) i) :=
    fun i ↦ (hf₁_conv i).subset (subset_univ _) (convex_simplexTube α β)
  have hf₂_sub : ∀ i : Fin nx,
      ConvexOn ℝ (simplexTube α β) (fun z ↦ f₂ (xNom + z) (uNom + twoDofControl K c z) i) :=
    fun i ↦ (hf₂_conv i).subset (subset_univ _) (convex_simplexTube α β)
  have hg₁_sub : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun z ↦ g₁ (xNom + z) (uNom + twoDofControl K c z) m) :=
    fun m ↦ (hg₁_conv m).subset (subset_univ _) (convex_simplexTube α β)
  have hg₂_sub : ∀ m : Fin nθ,
      ConvexOn ℝ (simplexTube α β) (fun z ↦ g₂ (xNom + z) (uNom + twoDofControl K c z) m) :=
    fun m ↦ (hg₂_conv m).subset (subset_univ _) (convex_simplexTube α β)
  refine adaptivePerturbationStep_mem_simplexTube_of_convexHull δ sIdx f₁ f₂ g₁ g₂ xNom uNom
    s (twoDofControl K c s) w αNext βNext (fun θm hθm ↦ ?_) hθ
  have hα_s := (adaptiveTubeAlpha_forall_simplexTube_iff_vertices hδ sIdx F₁ B₁ wMinVec
    G₁ G₂ Bg₁ Bg₂ θm c hαβ hf₂_sub hg₁_sub hg₂_sub αNext).mpr (hα_vert θm hθm) s hs
  have hβ_s := (adaptiveTubeBeta_forall_simplexTube_iff_vertices hδ F₂ B₂ wMax
    G₁ G₂ Bg₁ Bg₂ θm c hαβ hf₁_sub hg₁_sub hg₂_sub βNext).mpr (hβ_vert θm hθm) s hs
  exact adaptive_tube_step_mem_simplexTube_at_theta hδ sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂
    B₁ B₂ wMinVec wMax G₁ G₂ Bg₁ Bg₂ hf₁_lb hf₂_lb hg₁_lb hg₂_lb θm s c hw_min hw_max hα_s hβ_s

/-- **One-Step Adaptive Tube Containment for ReLU ICNN DC Models**:
instantiates `adaptive_tube_step_mem_simplexTube_of_vertex_constraints` directly on four
nonnegative-weight ReLU ICNNs `netf₁, netf₂, netg₁, netg₂`. -/
theorem adaptive_tube_step_mem_simplexTube_icnn {kf₁ kf₂ kg₁ kg₂ nx nθ : ℕ}
    {wf₁ : Fin (kf₁ + 1) → ℕ} {wf₂ : Fin (kf₂ + 1) → ℕ}
    {wg₁ : Fin (kg₁ + 1) → ℕ} {wg₂ : Fin (kg₂ + 1) → ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (sIdx : Fin nx)
    (netf₁ : Optimization.Ficnn (nx + 1) nx wf₁) (netf₂ : Optimization.Ficnn (nx + 1) nx wf₂)
    (netg₁ : Optimization.Ficnn (nx + 1) nθ wg₁) (netg₂ : Optimization.Ficnn (nx + 1) nθ wg₂)
    (hWf₁ : netf₁.IsNonnegWeights) (hWf₂ : netf₂.IsNonnegWeights)
    (hWg₁ : netg₁.IsNonnegWeights) (hWg₂ : netg₂.IsNonnegWeights)
    (xNom : Fin nx → ℝ) (uNom : ℝ) (K : Fin nx → ℝ)
    (F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : Fin nθ → ℝ) (c : ℝ)
    (hf₁_lb : IsFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval netf₁ Real.relu (joinStateControl x u)) xNom uNom K F₁ B₁)
    (hf₂_lb : IsFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval netf₂ Real.relu (joinStateControl x u)) xNom uNom K F₂ B₂)
    (hg₁_lb : IsRegressorFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval netg₁ Real.relu (joinStateControl x u)) xNom uNom K G₁ Bg₁)
    (hg₂_lb : IsRegressorFirstOrderLowerBound δ
      (fun x u ↦ icnnOutputEval netg₂ Real.relu (joinStateControl x u)) xNom uNom K G₂ Bg₂)
    {Θvert : Set (Fin nθ → ℝ)} {α : Fin nx → ℝ} {β : ℝ}
    {s : Fin nx → ℝ} (hs : s ∈ simplexTube α β)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert)
    {w : Fin nx → ℝ} (hw_min : ∀ i : Fin nx, wMinVec i ≤ w i) (hw_max : ∑ i : Fin nx, w i ≤ wMax)
    {αNext : Fin nx → ℝ} {βNext : ℝ}
    (hα_vert : ∀ θm ∈ Θvert, ∀ j : Option (Fin nx), ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx
        (fun x u ↦ icnnOutputEval netf₂ Real.relu (joinStateControl x u))
        (fun x u ↦ icnnOutputEval netg₁ Real.relu (joinStateControl x u))
        (fun x u ↦ icnnOutputEval netg₂ Real.relu (joinStateControl x u))
        xNom uNom K F₁ B₁ wMinVec G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) i ≤ αNext i)
    (hβ_vert : ∀ θm ∈ Θvert, ∀ j : Option (Fin nx),
      adaptiveTubeBetaRHS δ
        (fun x u ↦ icnnOutputEval netf₁ Real.relu (joinStateControl x u))
        (fun x u ↦ icnnOutputEval netg₁ Real.relu (joinStateControl x u))
        (fun x u ↦ icnnOutputEval netg₂ Real.relu (joinStateControl x u))
        xNom uNom K F₂ B₂ wMax G₁ G₂ Bg₁ Bg₂ θm c (simplexVertex α β j) ≤ βNext) :
    adaptivePerturbationStep δ sIdx
      (fun x u ↦ icnnOutputEval netf₁ Real.relu (joinStateControl x u))
      (fun x u ↦ icnnOutputEval netf₂ Real.relu (joinStateControl x u))
      (fun x u ↦ icnnOutputEval netg₁ Real.relu (joinStateControl x u))
      (fun x u ↦ icnnOutputEval netg₂ Real.relu (joinStateControl x u))
      xNom uNom θ s (twoDofControl K c s) w ∈ simplexTube αNext βNext :=
  adaptive_tube_step_mem_simplexTube_of_vertex_constraints hδ sIdx _ _ _ _ xNom uNom K
    F₁ F₂ B₁ B₂ wMinVec wMax G₁ G₂ Bg₁ Bg₂ c
    (fun i ↦ by simpa only [twoDofControl_apply] using
      convexOn_icnnOutputEval_relu_twoDof netf₁ hWf₁ xNom uNom K c i)
    (fun i ↦ by simpa only [twoDofControl_apply] using
      convexOn_icnnOutputEval_relu_twoDof netf₂ hWf₂ xNom uNom K c i)
    (fun m ↦ by simpa only [twoDofControl_apply] using
      convexOn_icnnOutputEval_relu_twoDof netg₁ hWg₁ xNom uNom K c m)
    (fun m ↦ by simpa only [twoDofControl_apply] using
      convexOn_icnnOutputEval_relu_twoDof netg₂ hWg₂ xNom uNom K c m)
    hf₁_lb hf₂_lb hg₁_lb hg₂_lb hs hθ hw_min hw_max hα_vert hβ_vert

/-- **Parameter-Convexity Extension of Adaptive Constraint (17a)**:
if `(17a)` holds at `(θ^m, s)` for all `θ^m ∈ Θvert` under `hg₁, hg₂`, then it holds for every
`\theta \in \mathrm{conv}(\Theta_{\mathrm{vert}})`. -/
theorem adaptiveTubeAlpha_forall_convexHull_theta {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    {f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₁ : Matrix (Fin nx) (Fin nx) ℝ) (B₁ wMinVec : Fin nx → ℝ)
    {G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ} {Bg₁ Bg₂ : Fin nθ → ℝ}
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    (c : ℝ) (s : Fin nx → ℝ) {αNext : Fin nx → ℝ} {Θvert : Set (Fin nθ → ℝ)}
    (hvert : ∀ θm ∈ Θvert, ∀ i : Fin nx,
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
        G₁ G₂ Bg₁ Bg₂ θm c s i ≤ αNext i)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert) (i : Fin nx) :
    adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
      G₁ G₂ Bg₁ Bg₂ θ c s i ≤ αNext i := by
  let S : Set (Fin nθ → ℝ) :=
    {θ' | adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
      G₁ G₂ Bg₁ Bg₂ θ' c s i ≤ αNext i}
  have hconv := convexOn_theta_adaptiveTubeAlphaRHS δ sIdx f₂ F₁ B₁ wMinVec hg₁ hg₂ c s i
  have hS : Convex ℝ S := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
    have hm := hconv.2 (mem_univ θ₁) (mem_univ θ₂) ha hb hab
    have hconst : αNext i = a * αNext i + b * αNext i := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at hm
    change adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNom uNom K F₁ B₁ wMinVec
      G₁ G₂ Bg₁ Bg₂ (a • θ₁ + b • θ₂) c s i ≤ αNext i
    linarith [mul_le_mul_of_nonneg_left hθ₁ ha, mul_le_mul_of_nonneg_left hθ₂ hb]
  exact convexHull_min (fun θm hθm ↦ hvert θm hθm i) hS hθ

/-- **Parameter-Convexity Extension of Adaptive Constraint (17b)**:
if `(17b)` holds at `(θ^m, s)` for all `θ^m ∈ Θvert` under `hg₁, hg₂`, then it holds for every
`\theta \in \mathrm{conv}(\Theta_{\mathrm{vert}})`. -/
theorem adaptiveTubeBeta_forall_convexHull_theta {nx nθ : ℕ} (δ : ℝ)
    {f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ} {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    (F₂ : Matrix (Fin nx) (Fin nx) ℝ) (B₂ : Fin nx → ℝ) (wMax : ℝ)
    {G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ} {Bg₁ Bg₂ : Fin nθ → ℝ}
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    (c : ℝ) (s : Fin nx → ℝ) {βNext : ℝ} {Θvert : Set (Fin nθ → ℝ)}
    (hvert : ∀ θm ∈ Θvert,
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
        G₁ G₂ Bg₁ Bg₂ θm c s ≤ βNext)
    {θ : Fin nθ → ℝ} (hθ : θ ∈ convexHull ℝ Θvert) :
    adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
      G₁ G₂ Bg₁ Bg₂ θ c s ≤ βNext := by
  let S : Set (Fin nθ → ℝ) :=
    {θ' | adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
      G₁ G₂ Bg₁ Bg₂ θ' c s ≤ βNext}
  have hconv := convexOn_theta_adaptiveTubeBetaRHS δ f₁ F₂ B₂ wMax hg₁ hg₂ c s
  have hS : Convex ℝ S := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
    have hm := hconv.2 (mem_univ θ₁) (mem_univ θ₂) ha hb hab
    have hconst : βNext = a * βNext + b * βNext := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul] at hm
    change adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNom uNom K F₂ B₂ wMax
      G₁ G₂ Bg₁ Bg₂ (a • θ₁ + b • θ₂) c s ≤ βNext
    linarith [mul_le_mul_of_nonneg_left hθ₁ ha, mul_le_mul_of_nonneg_left hθ₂ hb]
  exact convexHull_min (fun θm hθm ↦ hvert θm hθm) hS hθ

/-- **Monotonicity of Adaptive Tube Feasibility under `\Theta_{n+1} \subseteq \Theta_n`**
(`batch_bioreactor_tmpc.tex:710-712`):
Because the set-membership update satisfies `\Theta_{n+1} \subseteq \Theta_n`, any tube sequence
`(\alpha_k, \beta_k)` satisfying the adaptive robust tube containment over all
`\theta \in \Theta_n` automatically satisfies it over all `\theta \in \Theta_{n+1}`, guaranteeing
recursive feasibility of the adaptive DC-TMPC optimization problem. -/
theorem adaptive_tube_monotone_in_thetaSet {nx nθ : ℕ}
    {ΘNext ΘCurr : Set (Fin nθ → ℝ)} (hsub : ΘNext ⊆ ΘCurr)
    (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNom : Fin nx → ℝ) (uNom : ℝ)
    (α : Fin nx → ℝ) (β : ℝ) (αNext : Fin nx → ℝ) (βNext : ℝ) (v : (Fin nx → ℝ) → ℝ)
    (W : Set (Fin nx → ℝ))
    (hCurr : ∀ θ ∈ ΘCurr, ∀ s ∈ simplexTube α β, ∀ w ∈ W,
      adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s (v s) w ∈
        simplexTube αNext βNext) :
    ∀ θ ∈ ΘNext, ∀ s ∈ simplexTube α β, ∀ w ∈ W,
      adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ xNom uNom θ s (v s) w ∈
        simplexTube αNext βNext :=
  fun θ hθ ↦ hCurr θ (hsub hθ)

end Papers.arxiv_2502_01488
