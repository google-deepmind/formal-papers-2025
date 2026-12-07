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

public import Papers.arxiv_2502_01488.AdaptiveMPCProgram

/-!
# Adaptive DC-TMPC Recursive Feasibility, Box LP Bridge, and Section 6 Setup

Formalizes infinite-horizon adaptive recursive feasibility under `\Theta_{n+1} \subseteq \Theta_n`,
the end-to-end bridge from the `H = [I \;\; -I]^\top` set-membership LP box update to the adaptive
MPC chain, and the Section 6 bioreactor simulation parameters and disturbance box `\mathbb{W}` from
Sections 5 and 6 of Niels Krausch, Martin Doff-Sotta, Mark Cannon, Peter Neubauer, and Mariano
Nicolas Cruz Bournazou, *"Deep learning adaptive Model Predictive Control of Fed-Batch
Cultivations"* (`arXiv:2502.01488v2`, `batch_bioreactor_tmpc.tex:643-660, 704-748`).

## Main declarations

- `adaptiveTerminalShiftAlpha`, `adaptiveTerminalShiftBeta`,
  `adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible`,
  `adaptiveTerminalShift_subset_of_convexHull`, `IsAdaptiveTerminalInvariantRegime`,
  `adaptive_fallbackShift_recursive_feasibility`,
  `adaptive_mpc_feasible_all_steps_of_feasible_init`,
  `adaptive_mpc_closed_loop_forever`: recursive feasibility under `\Theta_{n+1} \subseteq \Theta_n`
  and closed-loop constraint satisfaction forever (`batch_bioreactor_tmpc.tex:710-712`).
- `boxLowerBound`, `boxUpperBound`, `thetaBoxVerticesFinset`,
  `thetaBoxVerticesFinset_subset_convexHull_of_isSetMembershipLPUpdate`,
  `adaptive_mpc_feasible_of_setMembershipLP`: end-to-end connection from the `H = [I \;\; -I]^\top`
  set-membership LP update to infinite-horizon adaptive recursive feasibility
  (`batch_bioreactor_tmpc.tex:643-660, 704-712`).
- `simHorizon`, `simGamma`, `simDisturbanceBound`, `simDisturbanceSet`, `simWMinVec`, `simWMax`,
  `simWMinVec_isLeast`, `simWMax_isGreatest`, `simLqrStateWeight`, `simLqrInputWeight`:
  Section 6 horizon `N = 25`, cost weight `\gamma = 0.1`, disturbance box
  `\mathbb{W} = \{ w : |w| \le (10^{-2}, 10^{-3}, 10^{-3}, 10^{-2}) \}`, and LQR weights
  (`batch_bioreactor_tmpc.tex:726-731`).

## Source correspondence

- Adaptive recursive feasibility & closed-loop forever (`batch_bioreactor_tmpc.tex:710-712`) ->
  `adaptiveTerminalShiftAlpha`, `adaptiveTerminalShiftBeta`, `IsAdaptiveTerminalInvariantRegime`,
  `adaptive_fallbackShift_recursive_feasibility`,
  `adaptive_mpc_feasible_all_steps_of_feasible_init`,
  `adaptive_mpc_closed_loop_forever`, `adaptive_mpc_feasible_of_setMembershipLP`
- Section 6 case-study parameters (`batch_bioreactor_tmpc.tex:726-731`) ->
  `simHorizon`, `simGamma`, `simDisturbanceBound`, `simDisturbanceSet`, `simWMinVec`, `simWMax`,
  `simWMinVec_isLeast`, `simWMax_isGreatest`, `simLqrStateWeight`, `simLqrInputWeight`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Adaptive Recursive Feasibility Under `\Theta_{n+1} \subseteq \Theta_n` -/

/-- Canonical adaptive terminal cross-section bound `\alpha_{\mathrm{tail}}` computed as the
finite supremum of `adaptiveTubeAlphaRHS` over all pairs
`(\theta^m, j) \in \Theta_{\mathrm{vert}} \times \mathrm{Option}\;(\mathrm{Fin}\;n_x)` with
`c_N = 0`. -/
noncomputable def adaptiveTerminalShiftAlpha {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N wMinVec : Fin nx → ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) (i : Fin nx) : ℝ :=
  (Θvert ×ˢ (Finset.univ : Finset (Option (Fin nx)))).sup'
    (hΘ.product Finset.univ_nonempty)
    fun p ↦ adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
      G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2) i

theorem adaptiveTerminalShiftAlpha_def {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N wMinVec : Fin nx → ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) (i : Fin nx) :
    adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
        G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN i =
      (Θvert ×ˢ (Finset.univ : Finset (Option (Fin nx)))).sup'
        (hΘ.product Finset.univ_nonempty)
        fun p ↦ adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
          G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2) i := by
  rfl

/-- Canonical adaptive terminal simplex parameter `\beta_{\mathrm{tail}}` computed as the finite
supremum of `adaptiveTubeBetaRHS` over all pairs
`(\theta^m, j) \in \Theta_{\mathrm{vert}} \times \mathrm{Option}\;(\mathrm{Fin}\;n_x)` with
`c_N = 0`. -/
noncomputable def adaptiveTerminalShiftBeta {nx nθ : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₂N : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) : ℝ :=
  (Θvert ×ˢ (Finset.univ : Finset (Option (Fin nx)))).sup'
    (hΘ.product Finset.univ_nonempty)
    fun p ↦ adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
      G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2)

theorem adaptiveTerminalShiftBeta_def {nx nθ : ℕ} (δ : ℝ)
    (f₁ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₂N : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
        G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN =
      (Θvert ×ˢ (Finset.univ : Finset (Option (Fin nx)))).sup'
        (hΘ.product Finset.univ_nonempty)
        fun p ↦ adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
          G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2) := by
  rfl

/-- The canonical adaptive terminal shift satisfies `IsAdaptiveVertexTubeStepFeasible` from step
`N` over `Θvert` whenever `c_N = 0`. -/
theorem adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ xNomN uNomN KN F₁N F₂N B₁N B₂N
      wMinVec wMax G₁N G₂N Bg₁N Bg₂N (Θvert : Set (Fin nθ → ℝ)) 0 αN βN
      (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
        G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
      (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
        G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) := by
  rw [isAdaptiveVertexTubeStepFeasible_iff]
  constructor
  · intro θm hθm j i
    exact Finset.le_sup' (f := fun p : (Fin nθ → ℝ) × Option (Fin nx) ↦
      adaptiveTubeAlphaRHS δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
        G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2) i)
      ((@Finset.mem_product _ _ Θvert Finset.univ (θm, j)).mpr ⟨hθm, Finset.mem_univ j⟩)
  · intro θm hθm j
    exact Finset.le_sup' (f := fun p : (Fin nθ → ℝ) × Option (Fin nx) ↦
      adaptiveTubeBetaRHS δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
        G₁N G₂N Bg₁N Bg₂N p.1 0 (simplexVertex αN βN p.2))
      ((@Finset.mem_product _ _ Θvert Finset.univ (θm, j)).mpr ⟨hθm, Finset.mem_univ j⟩)

/-- Monotonicity of `simplexTube` in the tube bounds `(\alpha, \beta)`. -/
theorem simplexTube_subset_of_le {nx : ℕ} {α₁ α₂ : Fin nx → ℝ} {β₁ β₂ : ℝ}
    (hα : ∀ i : Fin nx, α₁ i ≤ α₂ i) (hβ : β₁ ≤ β₂) :
    simplexTube α₁ β₁ ⊆ simplexTube α₂ β₂ := by
  intro s hs
  rw [mem_simplexTube_iff] at hs ⊢
  exact ⟨fun i ↦ (hs.1 i).trans (hα i), hs.2.trans hβ⟩

/-- Under `\Theta_{\mathrm{next}} \subseteq \mathrm{conv}(\Theta_{\mathrm{curr}})`, the
adaptive terminal shift tube computed over `\Theta_{\mathrm{next}}` is contained in that computed
over `\Theta_{\mathrm{curr}}` (`batch_bioreactor_tmpc.tex:710-712`). -/
theorem adaptiveTerminalShift_subset_of_convexHull {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNomN uNomN KN G₁N Bg₁N)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNomN uNomN KN G₂N Bg₂N)
    {ΘvertCurr ΘvertNext : Finset (Fin nθ → ℝ)}
    (hCurr : ΘvertCurr.Nonempty) (hNext : ΘvertNext.Nonempty)
    (hsub : (ΘvertNext : Set (Fin nθ → ℝ)) ⊆ convexHull ℝ (ΘvertCurr : Set (Fin nθ → ℝ)))
    (αN : Fin nx → ℝ) (βN : ℝ) :
    simplexTube
      (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
        G₁N G₂N Bg₁N Bg₂N ΘvertNext hNext αN βN)
      (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
        G₁N G₂N Bg₁N Bg₂N ΘvertNext hNext αN βN) ⊆
    simplexTube
      (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
        G₁N G₂N Bg₁N Bg₂N ΘvertCurr hCurr αN βN)
      (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
        G₁N G₂N Bg₁N Bg₂N ΘvertCurr hCurr αN βN) := by
  have hfeasCurr := adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂
    xNomN uNomN KN F₁N F₂N B₁N B₂N wMinVec wMax G₁N G₂N Bg₁N Bg₂N ΘvertCurr hCurr αN βN
  rw [isAdaptiveVertexTubeStepFeasible_iff] at hfeasCurr
  refine simplexTube_subset_of_le (fun i ↦ Finset.sup'_le _ _ fun p hp ↦ ?_)
    (Finset.sup'_le _ _ fun p hp ↦ ?_)
  · rcases Finset.mem_product.mp hp with ⟨hpθ, _⟩
    exact adaptiveTubeAlpha_forall_convexHull_theta δ sIdx F₁N B₁N wMinVec hg₁ hg₂ 0
      (simplexVertex αN βN p.2) (fun θm hθm i' ↦ hfeasCurr.1 θm hθm p.2 i') (hsub hpθ) i
  · rcases Finset.mem_product.mp hp with ⟨hpθ, _⟩
    exact adaptiveTubeBeta_forall_convexHull_theta δ F₂N B₂N wMax hg₁ hg₂ 0
      (simplexVertex αN βN p.2) (fun θm hθm ↦ hfeasCurr.2 θm hθm p.2) (hsub hpθ)

/-- Transfer of `IsAdaptiveVertexTubeStepFeasible` from `\Theta_{\mathrm{curr}}` to any tighter
parameter vertex set `\Theta_{\mathrm{next}} \subseteq \mathrm{conv}(\Theta_{\mathrm{curr}})`
(`batch_bioreactor_tmpc.tex:710-712`). -/
theorem adaptive_vertex_tube_step_of_convexHull {nx nθ : ℕ} (δ : ℝ) (sIdx : Fin nx)
    {f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ}
    {g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ}
    {xNom : Fin nx → ℝ} {uNom : ℝ} {K : Fin nx → ℝ}
    {F₁ F₂ : Matrix (Fin nx) (Fin nx) ℝ} {B₁ B₂ wMinVec : Fin nx → ℝ} {wMax : ℝ}
    {G₁ G₂ : Matrix (Fin nθ) (Fin nx) ℝ} {Bg₁ Bg₂ : Fin nθ → ℝ}
    (hg₁ : IsRegressorFirstOrderLowerBound δ g₁ xNom uNom K G₁ Bg₁)
    (hg₂ : IsRegressorFirstOrderLowerBound δ g₂ xNom uNom K G₂ Bg₂)
    {ΘvertCurr ΘvertNext : Set (Fin nθ → ℝ)} (hsub : ΘvertNext ⊆ convexHull ℝ ΘvertCurr)
    {c : ℝ} {α : Fin nx → ℝ} {β : ℝ} {αNext : Fin nx → ℝ} {βNext : ℝ}
    (htube : IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
      wMinVec wMax G₁ G₂ Bg₁ Bg₂ ΘvertCurr c α β αNext βNext) :
    IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ xNom uNom K F₁ F₂ B₁ B₂
      wMinVec wMax G₁ G₂ Bg₁ Bg₂ ΘvertNext c α β αNext βNext := by
  rw [isAdaptiveVertexTubeStepFeasible_iff] at htube ⊢
  refine ⟨fun θ' hθ' j i ↦ ?_, fun θ' hθ' j ↦ ?_⟩
  · exact adaptiveTubeAlpha_forall_convexHull_theta δ sIdx F₁ B₁ wMinVec hg₁ hg₂ c
      (simplexVertex α β j) (fun θm hθm i' ↦ htube.1 θm hθm j i') (hsub hθ') i
  · exact adaptiveTubeBeta_forall_convexHull_theta δ F₂ B₂ wMax hg₁ hg₂ c
      (simplexVertex α β j) (fun θm hθm ↦ htube.2 θm hθm j) (hsub hθ')

/-- Adaptive positive invariance of the terminal set `\{ x : x \le x_{\mathrm{term}} \}` under
reference control `u^r` and parameter vertex set `\Theta_{\mathrm{vert}}`
(`batch_bioreactor_tmpc.tex:531, 566, 710-712`). -/
def IsAdaptiveTerminalInvariantRegime {nx nθ : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) : Prop :=
  xNomN ∈ X →
    uNomN ∈ U →
    (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
    (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
      IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
        Φ xNomN uRef ∈ X ∧
        (∀ j : Option (Fin nx),
          Φ xNomN uRef + simplexVertex
            (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
              G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
            (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
              G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j ∈ X) ∧
        ∀ j : Option (Fin nx), ∀ i : Fin nx,
          (Φ xNomN uRef + simplexVertex
            (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
              G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
            (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
              G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j) i ≤ xTerm i

theorem isAdaptiveTerminalInvariantRegime_def {nx nθ : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm xNomN uNomN KN
        F₁N F₂N B₁N B₂N wMinVec wMax G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN =
      (xNomN ∈ X →
        uNomN ∈ U →
        (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
        (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
          IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
            Φ xNomN uRef ∈ X ∧
            (∀ j : Option (Fin nx),
              Φ xNomN uRef + simplexVertex
                (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
                (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j ∈ X) ∧
            ∀ j : Option (Fin nx), ∀ i : Fin nx,
              (Φ xNomN uRef + simplexVertex
                (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
                (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j) i ≤ xTerm i) := by
  rfl

@[simp, grind =]
theorem isAdaptiveTerminalInvariantRegime_iff {nx nθ : ℕ}
    (X : Set (Fin nx → ℝ)) (U : Set ℝ) (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNomN : Fin nx → ℝ) (uNomN : ℝ) (KN : Fin nx → ℝ)
    (F₁N F₂N : Matrix (Fin nx) (Fin nx) ℝ) (B₁N B₂N wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁N G₂N : Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁N Bg₂N : Fin nθ → ℝ)
    (Θvert : Finset (Fin nθ → ℝ)) (hΘ : Θvert.Nonempty)
    (αN : Fin nx → ℝ) (βN : ℝ) :
    IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm xNomN uNomN KN
        F₁N F₂N B₁N B₂N wMinVec wMax G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN ↔
      (xNomN ∈ X →
        uNomN ∈ U →
        (∀ j : Option (Fin nx), xNomN + simplexVertex αN βN j ∈ X) →
        (∀ j : Option (Fin nx), ∀ i : Fin nx, (xNomN + simplexVertex αN βN j) i ≤ xTerm i) →
          IsVertexStateInputFeasible X U xNomN uNomN KN 0 αN βN ∧
            Φ xNomN uRef ∈ X ∧
            (∀ j : Option (Fin nx),
              Φ xNomN uRef + simplexVertex
                (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
                (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j ∈ X) ∧
            ∀ j : Option (Fin nx), ∀ i : Fin nx,
              (Φ xNomN uRef + simplexVertex
                (adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ xNomN uNomN KN F₁N B₁N wMinVec
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN)
                (adaptiveTerminalShiftBeta δ f₁ g₁ g₂ xNomN uNomN KN F₂N B₂N wMax
                  G₁N G₂N Bg₁N Bg₂N Θvert hΘ αN βN) j) i ≤ xTerm i) := by
  rfl

/-- **Adaptive Fallback Shift Recursive Feasibility Theorem** (`batch_bioreactor_tmpc.tex:710-712`):
Given a feasible adaptive DC-TMPC core solution `(c, \alpha, \beta)` at time `n` over
`\Theta_{\mathrm{vert, curr}}` with `x_N^\circ \in \mathbb{X}`, `u_N^\circ \in \mathbb{U}`,
`x_N^\circ + s_N^j \in \mathbb{X}`, and adaptive terminal positive invariance, for **any** true
parameter `\theta \in \mathrm{conv}(\Theta_{\mathrm{vert, curr}})`, **any** disturbance
`w_0 \in \mathbb{W}`, and **any** updated parameter set satisfying
`\Theta_{\mathrm{vert, next}} \subseteq \mathrm{conv}(\Theta_{\mathrm{vert, curr}})`, the
next state satisfies `x(t + \delta) - x_1^\circ \in \mathbb{S}_1`, and the fallback shift
`\label{eq:fallback_update}`(a)--(d) yields a complete `IsAdaptiveMPCFeasible` solution at
`\Theta_{\mathrm{vert, next}}`. -/
theorem adaptive_fallbackShift_recursive_feasibility {nx nθ : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (pIdx sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ) (xTerm : Fin nx → ℝ)
    (xNom : ℕ → Fin nx → ℝ) (uNom : ℕ → ℝ) (K : ℕ → Fin nx → ℝ)
    (F₁ F₂ : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B₁ B₂ : ℕ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁ G₂ : ℕ → Matrix (Fin nθ) (Fin nx) ℝ) (Bg₁ Bg₂ : ℕ → Fin nθ → ℝ)
    (ΘvertCurr ΘvertNext : Finset (Fin nθ → ℝ))
    (hCurr : ΘvertCurr.Nonempty)
    (hsub : (ΘvertNext : Set (Fin nθ → ℝ)) ⊆ convexHull ℝ (ΘvertCurr : Set (Fin nθ → ℝ)))
    (c : ℕ → ℝ) (α : ℕ → Fin nx → ℝ) (β : ℕ → ℝ)
    (xCur : Fin nx → ℝ) (uNextPrev : ℝ) {θ : Fin nθ → ℝ}
    (hθ : θ ∈ convexHull ℝ (ΘvertCurr : Set (Fin nθ → ℝ))) (w0 : Fin nx → ℝ)
    (hf₁_conv0 : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) i))
    (hf₂_conv0 : ∀ i : Fin nx,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) i))
    (hg₁_conv0 : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) m))
    (hg₂_conv0 : ∀ m : Fin nθ,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom 0 + s) (uNom 0 + twoDofControl (K 0) (c 0) s) m))
    (hf₁_lb0 : IsFirstOrderLowerBound δ f₁ (xNom 0) (uNom 0) (K 0) (F₁ 0) (B₁ 0))
    (hf₂_lb0 : IsFirstOrderLowerBound δ f₂ (xNom 0) (uNom 0) (K 0) (F₂ 0) (B₂ 0))
    (hg₁_lb : ∀ k ≤ N,
      IsRegressorFirstOrderLowerBound δ g₁ (xNom k) (uNom k) (K k) (G₁ k) (Bg₁ k))
    (hg₂_lb : ∀ k ≤ N,
      IsRegressorFirstOrderLowerBound δ g₂ (xNom k) (uNom k) (K k) (G₂ k) (Bg₂ k))
    (hw0_min : ∀ i : Fin nx, wMinVec i ≤ w0 i) (hw0_max : ∑ i : Fin nx, w0 i ≤ wMax)
    (hinit : IsInitialTubeFeasible xCur (xNom 0) (α 0) (β 0))
    (hxu : ∀ k < N,
      IsVertexStateInputFeasible X U (xNom k) (uNom k) (K k) (c k) (α k) (β k))
    (htube : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom k) (uNom k) (K k)
        (F₁ k) (F₂ k) (B₁ k) (B₂ k) wMinVec wMax (G₁ k) (G₂ k) (Bg₁ k) (Bg₂ k)
        (ΘvertCurr : Set (Fin nθ → ℝ)) (c k) (α k) (β k) (α (k + 1)) (β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm xNom c α β)
    (hxNomN : xNom N ∈ X) (huNomN : uNom N ∈ U)
    (hXTerm : ∀ j : Option (Fin nx), xNom N + simplexVertex (α N) (β N) j ∈ X)
    (hinv : IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm
      (xNom N) (uNom N) (K N) (F₁ N) (F₂ N) (B₁ N) (B₂ N) wMinVec wMax
      (G₁ N) (G₂ N) (Bg₁ N) (Bg₂ N) ΘvertCurr hCurr (α N) (β N)) :
    let xNext := xNom 1 + adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (xNom 0) (uNom 0) θ
      (xCur - xNom 0) (twoDofControl (K 0) (c 0) (xCur - xNom 0)) w0
    let αTail := adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ (xNom N) (uNom N) (K N)
      (F₁ N) (B₁ N) wMinVec (G₁ N) (G₂ N) (Bg₁ N) (Bg₂ N) ΘvertCurr hCurr (α N) (β N)
    let βTail := adaptiveTerminalShiftBeta δ f₁ g₁ g₂ (xNom N) (uNom N) (K N)
      (F₂ N) (B₂ N) wMax (G₁ N) (G₂ N) (Bg₁ N) (Bg₂ N) ΘvertCurr hCurr (α N) (β N)
    let xNom' := fallbackShiftState N Φ uRef xNom
    let uNom' := fallbackShiftControl N uRef uNom
    let K' := fun k ↦ K (k + 1)
    let F₁' := fun k ↦ F₁ (k + 1)
    let F₂' := fun k ↦ F₂ (k + 1)
    let B₁' := fun k ↦ B₁ (k + 1)
    let B₂' := fun k ↦ B₂ (k + 1)
    let G₁' := fun k ↦ G₁ (k + 1)
    let G₂' := fun k ↦ G₂ (k + 1)
    let Bg₁' := fun k ↦ Bg₁ (k + 1)
    let Bg₂' := fun k ↦ Bg₂ (k + 1)
    let c' := fallbackShiftSeq N 0 c
    let α' := fallbackShiftSeq N αTail α
    let β' := fallbackShiftSeq N βTail β
    ∃ lx' lu' : ℕ → ℝ,
      IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom' uNom' K' F₁' F₂' B₁' B₂'
        wMinVec wMax G₁' G₂' Bg₁' Bg₂' (ΘvertNext : Set (Fin nθ → ℝ))
        xNext uNextPrev xTerm c' α' β' lx' lu' := by
  intro xNext αTail βTail xNom' uNom' K' F₁' F₂' B₁' B₂' G₁' G₂' Bg₁' Bg₂' c' α' β'
  have hs0 : xCur - xNom 0 ∈ simplexTube (α 0) (β 0) :=
    (initial_perturbation_mem_simplexTube xCur (xNom 0) (α 0) (β 0)).mp hinit
  have h0lt : 0 < N := hN
  have htube0 := (isAdaptiveVertexTubeStepFeasible_iff δ sIdx f₁ f₂ g₁ g₂ (xNom 0) (uNom 0) (K 0)
    (F₁ 0) (F₂ 0) (B₁ 0) (B₂ 0) wMinVec wMax (G₁ 0) (G₂ 0) (Bg₁ 0) (Bg₂ 0)
    (ΘvertCurr : Set (Fin nθ → ℝ)) (c 0) (α 0) (β 0) (α 1) (β 1)).mp (htube 0 h0lt)
  have hxNext : xNext - xNom 1 ∈ simplexTube (α 1) (β 1) := by
    have hstep := adaptive_tube_step_mem_simplexTube_of_vertex_constraints hδ sIdx f₁ f₂ g₁ g₂
      (xNom 0) (uNom 0) (K 0) (F₁ 0) (F₂ 0) (B₁ 0) (B₂ 0) wMinVec wMax (G₁ 0) (G₂ 0)
      (Bg₁ 0) (Bg₂ 0) (c 0) hf₁_conv0 hf₂_conv0 hg₁_conv0 hg₂_conv0 hf₁_lb0 hf₂_lb0
      (hg₁_lb 0 (Nat.zero_le N)) (hg₂_lb 0 (Nat.zero_le N)) hs0 hθ hw0_min hw0_max
      htube0.1 htube0.2
    have heq : xNext - xNom 1 =
        adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (xNom 0) (uNom 0) θ (xCur - xNom 0)
          (twoDofControl (K 0) (c 0) (xCur - xNom 0)) w0 := by
      simp only [xNext]
      exact add_sub_cancel_left _ _
    rwa [heq]
  rw [isTerminalWindowFeasible_iff] at hterm
  have hcN : c N = 0 := by simpa using (hterm 0 (Nat.zero_le Nterm)).1
  have hterm0 : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      (xNom N + simplexVertex (α N) (β N) j) i ≤ xTerm i := by
    simpa using (hterm 0 (Nat.zero_le Nterm)).2
  obtain ⟨hxuN, _, _, htermTail⟩ := hinv hxNomN huNomN hXTerm hterm0
  have hinit' : IsInitialTubeFeasible xNext (xNom' 0) (α' 0) (β' 0) := by
    simp only [xNom', α', β']
    rw [fallbackShiftState_of_lt _ _ _ h0lt, fallbackShiftSeq_of_lt _ _ h0lt,
      fallbackShiftSeq_of_lt _ _ h0lt]
    exact (initial_perturbation_mem_simplexTube xNext (xNom 1) (α 1) (β 1)).mpr hxNext
  have hxu' : ∀ k < N,
      IsVertexStateInputFeasible X U (xNom' k) (uNom' k) (K' k) (c' k) (α' k) (β' k) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk]
      exact hxu (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk]
      simp only [K', hk_eq, hcN]
      exact hxuN
  have htube' : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom' k) (uNom' k) (K' k)
        (F₁' k) (F₂' k) (B₁' k) (B₂' k) wMinVec wMax (G₁' k) (G₂' k) (Bg₁' k) (Bg₂' k)
        (ΘvertNext : Set (Fin nθ → ℝ)) (c' k) (α' k) (β' k) (α' (k + 1)) (β' (k + 1)) := by
    intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk1,
        fallbackShiftSeq_of_lt _ _ hk1]
      exact adaptive_vertex_tube_step_of_convexHull δ sIdx
        (hg₁_lb (k + 1) (Nat.le_of_lt hk1)) (hg₂_lb (k + 1) (Nat.le_of_lt hk1))
        hsub (htube (k + 1) hk1)
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, hk_eq, fallbackShiftSeq_horizon,
        fallbackShiftSeq_horizon]
      simp only [K', F₁', F₂', B₁', B₂', G₁', G₂', Bg₁', Bg₂', hk_eq, hcN]
      exact adaptive_vertex_tube_step_of_convexHull δ sIdx
        (hg₁_lb N le_rfl) (hg₂_lb N le_rfl) hsub
        (adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂
          (xNom N) (uNom N) (K N) (F₁ N) (F₂ N) (B₁ N) (B₂ N) wMinVec wMax
          (G₁ N) (G₂ N) (Bg₁ N) (Bg₂ N) ΘvertCurr hCurr (α N) (β N))
  have hterm' : IsTerminalWindowFeasible N Nterm xTerm xNom' c' α' β' := by
    rw [isTerminalWindowFeasible_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, xNom', c', α', β']
      rw [fallbackShiftState_horizon, fallbackShiftSeq_horizon,
        fallbackShiftSeq_horizon, fallbackShiftSeq_horizon]
      exact ⟨rfl, htermTail⟩
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsub_lt : N - k < N := Nat.sub_lt h0lt hk_pos
      have hidx : N - k + 1 = N - (k - 1) := by omega
      have hkm1 : k - 1 ≤ Nterm := Nat.le_trans (Nat.sub_le k 1) hk
      simp only [xNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hsub_lt, fallbackShiftSeq_of_lt _ _ hsub_lt,
        fallbackShiftSeq_of_lt _ _ hsub_lt, fallbackShiftSeq_of_lt _ _ hsub_lt, hidx]
      exact hterm (k - 1) hkm1
  exact isAdaptiveMPCFeasible_of_core N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom' uNom' K'
    F₁' F₂' B₁' B₂' wMinVec wMax G₁' G₂' Bg₁' Bg₂' (ΘvertNext : Set (Fin nθ → ℝ))
    xNext uNextPrev xTerm c' α' β' hinit' hxu' htube' hterm'

private structure AdaptiveClosedLoopState (nx : ℕ) where
  xCur : Fin nx → ℝ
  xNom : ℕ → Fin nx → ℝ
  uNom : ℕ → ℝ
  c : ℕ → ℝ
  α : ℕ → Fin nx → ℝ
  β : ℕ → ℝ

private noncomputable def adaptiveClosedLoopStep {nx nθ : ℕ} (N : ℕ) (δ : ℝ) (sIdx : Fin nx)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) (uRef : ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁fn G₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nθ) (Fin nx) ℝ)
    (Bg₁fn Bg₂fn : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Θvert : ℕ → Finset (Fin nθ → ℝ)) (hΘ : ∀ n, (Θvert n).Nonempty)
    (θTrue : Fin nθ → ℝ) (w : ℕ → Fin nx → ℝ)
    (n : ℕ) (st : AdaptiveClosedLoopState nx) : AdaptiveClosedLoopState nx :=
  let KN := Kfn (st.xNom N) (st.uNom N)
  let F₁N := F₁fn (st.xNom N) (st.uNom N)
  let F₂N := F₂fn (st.xNom N) (st.uNom N)
  let B₁N := B₁fn (st.xNom N) (st.uNom N)
  let B₂N := B₂fn (st.xNom N) (st.uNom N)
  let G₁N := G₁fn (st.xNom N) (st.uNom N)
  let G₂N := G₂fn (st.xNom N) (st.uNom N)
  let Bg₁N := Bg₁fn (st.xNom N) (st.uNom N)
  let Bg₂N := Bg₂fn (st.xNom N) (st.uNom N)
  let αTail := adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ (st.xNom N) (st.uNom N) KN
    F₁N B₁N wMinVec G₁N G₂N Bg₁N Bg₂N (Θvert n) (hΘ n) (st.α N) (st.β N)
  let βTail := adaptiveTerminalShiftBeta δ f₁ g₁ g₂ (st.xNom N) (st.uNom N) KN
    F₂N B₂N wMax G₁N G₂N Bg₁N Bg₂N (Θvert n) (hΘ n) (st.α N) (st.β N)
  { xCur := st.xNom 1 + adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (st.xNom 0) (st.uNom 0)
      θTrue (st.xCur - st.xNom 0)
      (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) (w n)
    xNom := fallbackShiftState N Φ uRef st.xNom
    uNom := fallbackShiftControl N uRef st.uNom
    c := fallbackShiftSeq N 0 st.c
    α := fallbackShiftSeq N αTail st.α
    β := fallbackShiftSeq N βTail st.β }

private lemma adaptive_closedLoop_step_feasible {nx nθ : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) {uRef : ℝ} (huRef : uRef ∈ U) (xTerm : Fin nx → ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁fn G₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nθ) (Fin nx) ℝ)
    (Bg₁fn Bg₂fn : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (hf₁_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (hf₁_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₁ xNom uNom (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom))
    (hf₂_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₂ xNom uNom (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom))
    (hg₁_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₁ xNom uNom (Kfn xNom uNom)
        (G₁fn xNom uNom) (Bg₁fn xNom uNom))
    (hg₂_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₂ xNom uNom (Kfn xNom uNom)
        (G₂fn xNom uNom) (Bg₂fn xNom uNom))
    (ΘvertCurr ΘvertNext : Finset (Fin nθ → ℝ))
    (hCurr : ΘvertCurr.Nonempty)
    (hsub : (ΘvertNext : Set (Fin nθ → ℝ)) ⊆ convexHull ℝ (ΘvertCurr : Set (Fin nθ → ℝ)))
    (hinv : ∀ xNomN αN βN,
      IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm xNomN uRef
        (Kfn xNomN uRef) (F₁fn xNomN uRef) (F₂fn xNomN uRef)
        (B₁fn xNomN uRef) (B₂fn xNomN uRef) wMinVec wMax
        (G₁fn xNomN uRef) (G₂fn xNomN uRef) (Bg₁fn xNomN uRef) (Bg₂fn xNomN uRef)
        ΘvertCurr hCurr αN βN)
    {θTrue : Fin nθ → ℝ} (hθ : θTrue ∈ convexHull ℝ (ΘvertCurr : Set (Fin nθ → ℝ)))
    {w : Fin nx → ℝ} (hw_min : ∀ i, wMinVec i ≤ w i) (hw_max : ∑ i, w i ≤ wMax)
    (st : AdaptiveClosedLoopState nx)
    (hinit : IsInitialTubeFeasible st.xCur (st.xNom 0) (st.α 0) (st.β 0))
    (hxu : ∀ k < N,
      IsVertexStateInputFeasible X U (st.xNom k) (st.uNom k)
        (Kfn (st.xNom k) (st.uNom k)) (st.c k) (st.α k) (st.β k))
    (htube : ∀ k < N,
      IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (st.xNom k) (st.uNom k)
        (Kfn (st.xNom k) (st.uNom k)) (F₁fn (st.xNom k) (st.uNom k))
        (F₂fn (st.xNom k) (st.uNom k)) (B₁fn (st.xNom k) (st.uNom k))
        (B₂fn (st.xNom k) (st.uNom k)) wMinVec wMax
        (G₁fn (st.xNom k) (st.uNom k)) (G₂fn (st.xNom k) (st.uNom k))
        (Bg₁fn (st.xNom k) (st.uNom k)) (Bg₂fn (st.xNom k) (st.uNom k))
        (ΘvertCurr : Set (Fin nθ → ℝ)) (st.c k) (st.α k) (st.β k) (st.α (k + 1)) (st.β (k + 1)))
    (hterm : IsTerminalWindowFeasible N Nterm xTerm st.xNom st.c st.α st.β)
    (hxNomN : st.xNom N ∈ X) (huNomN : st.uNom N = uRef)
    (hXTerm : ∀ j : Option (Fin nx), st.xNom N + simplexVertex (st.α N) (st.β N) j ∈ X) :
    let αTail := adaptiveTerminalShiftAlpha δ sIdx f₂ g₁ g₂ (st.xNom N) (st.uNom N)
      (Kfn (st.xNom N) (st.uNom N)) (F₁fn (st.xNom N) (st.uNom N))
      (B₁fn (st.xNom N) (st.uNom N)) wMinVec (G₁fn (st.xNom N) (st.uNom N))
      (G₂fn (st.xNom N) (st.uNom N)) (Bg₁fn (st.xNom N) (st.uNom N))
      (Bg₂fn (st.xNom N) (st.uNom N)) ΘvertCurr hCurr (st.α N) (st.β N)
    let βTail := adaptiveTerminalShiftBeta δ f₁ g₁ g₂ (st.xNom N) (st.uNom N)
      (Kfn (st.xNom N) (st.uNom N)) (F₂fn (st.xNom N) (st.uNom N))
      (B₂fn (st.xNom N) (st.uNom N)) wMax (G₁fn (st.xNom N) (st.uNom N))
      (G₂fn (st.xNom N) (st.uNom N)) (Bg₁fn (st.xNom N) (st.uNom N))
      (Bg₂fn (st.xNom N) (st.uNom N)) ΘvertCurr hCurr (st.α N) (st.β N)
    let xNext := st.xNom 1 + adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂ (st.xNom 0) (st.uNom 0)
      θTrue (st.xCur - st.xNom 0)
      (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) w
    let xNom' := fallbackShiftState N Φ uRef st.xNom
    let uNom' := fallbackShiftControl N uRef st.uNom
    let c' := fallbackShiftSeq N 0 st.c
    let α' := fallbackShiftSeq N αTail st.α
    let β' := fallbackShiftSeq N βTail st.β
    IsInitialTubeFeasible xNext (xNom' 0) (α' 0) (β' 0) ∧
      (∀ k < N,
        IsVertexStateInputFeasible X U (xNom' k) (uNom' k)
          (Kfn (xNom' k) (uNom' k)) (c' k) (α' k) (β' k)) ∧
      (∀ k < N,
        IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂ (xNom' k) (uNom' k)
          (Kfn (xNom' k) (uNom' k)) (F₁fn (xNom' k) (uNom' k))
          (F₂fn (xNom' k) (uNom' k)) (B₁fn (xNom' k) (uNom' k))
          (B₂fn (xNom' k) (uNom' k)) wMinVec wMax
          (G₁fn (xNom' k) (uNom' k)) (G₂fn (xNom' k) (uNom' k))
          (Bg₁fn (xNom' k) (uNom' k)) (Bg₂fn (xNom' k) (uNom' k))
          (ΘvertNext : Set (Fin nθ → ℝ)) (c' k) (α' k) (β' k) (α' (k + 1)) (β' (k + 1))) ∧
      IsTerminalWindowFeasible N Nterm xTerm xNom' c' α' β' ∧
      xNom' N ∈ X ∧
      uNom' N = uRef ∧
      ∀ j : Option (Fin nx), xNom' N + simplexVertex (α' N) (β' N) j ∈ X := by
  intro αTail βTail xNext xNom' uNom' c' α' β'
  have hs0 := (initial_perturbation_mem_simplexTube st.xCur (st.xNom 0) (st.α 0) (st.β 0)).mp hinit
  have htube0 := (isAdaptiveVertexTubeStepFeasible_iff δ sIdx f₁ f₂ g₁ g₂
    (st.xNom 0) (st.uNom 0) (Kfn (st.xNom 0) (st.uNom 0))
    (F₁fn (st.xNom 0) (st.uNom 0)) (F₂fn (st.xNom 0) (st.uNom 0))
    (B₁fn (st.xNom 0) (st.uNom 0)) (B₂fn (st.xNom 0) (st.uNom 0)) wMinVec wMax
    (G₁fn (st.xNom 0) (st.uNom 0)) (G₂fn (st.xNom 0) (st.uNom 0))
    (Bg₁fn (st.xNom 0) (st.uNom 0)) (Bg₂fn (st.xNom 0) (st.uNom 0))
    (ΘvertCurr : Set (Fin nθ → ℝ)) (st.c 0) (st.α 0) (st.β 0) (st.α 1) (st.β 1)).mp (htube 0 hN)
  have hstep := adaptive_tube_step_mem_simplexTube_of_vertex_constraints hδ sIdx f₁ f₂ g₁ g₂
    (st.xNom 0) (st.uNom 0) (Kfn (st.xNom 0) (st.uNom 0))
    (F₁fn (st.xNom 0) (st.uNom 0)) (F₂fn (st.xNom 0) (st.uNom 0))
    (B₁fn (st.xNom 0) (st.uNom 0)) (B₂fn (st.xNom 0) (st.uNom 0)) wMinVec wMax
    (G₁fn (st.xNom 0) (st.uNom 0)) (G₂fn (st.xNom 0) (st.uNom 0))
    (Bg₁fn (st.xNom 0) (st.uNom 0)) (Bg₂fn (st.xNom 0) (st.uNom 0)) (st.c 0)
    (hf₁_conv _ _ _ _) (hf₂_conv _ _ _ _) (hg₁_conv _ _ _ _) (hg₂_conv _ _ _ _)
    (hf₁_lb _ _) (hf₂_lb _ _) (hg₁_lb _ _) (hg₂_lb _ _) hs0 hθ hw_min hw_max htube0.1 htube0.2
  have hxNext : xNext - st.xNom 1 ∈ simplexTube (st.α 1) (st.β 1) := by
    have heq : xNext - st.xNom 1 = adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂
        (st.xNom 0) (st.uNom 0) θTrue (st.xCur - st.xNom 0)
        (twoDofControl (Kfn (st.xNom 0) (st.uNom 0)) (st.c 0) (st.xCur - st.xNom 0)) w := by
      simp only [xNext]; exact add_sub_cancel_left _ _
    rwa [heq]
  rw [isTerminalWindowFeasible_iff] at hterm
  have hcN : st.c N = 0 := by simpa using (hterm 0 (Nat.zero_le Nterm)).1
  have hterm0 : ∀ j : Option (Fin nx), ∀ i : Fin nx,
      (st.xNom N + simplexVertex (st.α N) (st.β N) j) i ≤ xTerm i := by
    simpa using (hterm 0 (Nat.zero_le Nterm)).2
  have hinvN : IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm
      (st.xNom N) (st.uNom N) (Kfn (st.xNom N) (st.uNom N))
      (F₁fn (st.xNom N) (st.uNom N)) (F₂fn (st.xNom N) (st.uNom N))
      (B₁fn (st.xNom N) (st.uNom N)) (B₂fn (st.xNom N) (st.uNom N)) wMinVec wMax
      (G₁fn (st.xNom N) (st.uNom N)) (G₂fn (st.xNom N) (st.uNom N))
      (Bg₁fn (st.xNom N) (st.uNom N)) (Bg₂fn (st.xNom N) (st.uNom N))
      ΘvertCurr hCurr (st.α N) (st.β N) := by
    rw [huNomN]
    exact hinv (st.xNom N) (st.α N) (st.β N)
  obtain ⟨hxuN, hxNomNext, hXTermNext, htermTail⟩ :=
    hinvN hxNomN (huNomN ▸ huRef) hXTerm hterm0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0lt : 0 < N := hN
    simp only [xNom', α', β']
    rw [fallbackShiftState_of_lt _ _ _ h0lt, fallbackShiftSeq_of_lt _ _ h0lt,
      fallbackShiftSeq_of_lt _ _ h0lt]
    exact (initial_perturbation_mem_simplexTube xNext (st.xNom 1) (st.α 1) (st.β 1)).mpr hxNext
  · intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk]
      exact hxu (k + 1) hk1
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk]
      simp only [hk_eq, hcN]
      exact hxuN
  · intro k hk
    by_cases hk1 : k + 1 < N
    · simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk1,
        fallbackShiftSeq_of_lt _ _ hk1]
      exact adaptive_vertex_tube_step_of_convexHull δ sIdx
        (hg₁_lb (st.xNom (k + 1)) (st.uNom (k + 1)))
        (hg₂_lb (st.xNom (k + 1)) (st.uNom (k + 1)))
        hsub (htube (k + 1) hk1)
    · have hk_eq : k + 1 = N := by omega
      simp only [xNom', uNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hk, fallbackShiftControl_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, fallbackShiftSeq_of_lt _ _ hk,
        fallbackShiftSeq_of_lt _ _ hk, hk_eq, fallbackShiftSeq_horizon,
        fallbackShiftSeq_horizon]
      simp only [hcN]
      exact adaptive_vertex_tube_step_of_convexHull δ sIdx
        (hg₁_lb (st.xNom N) (st.uNom N)) (hg₂_lb (st.xNom N) (st.uNom N)) hsub
        (adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂
          (st.xNom N) (st.uNom N) (Kfn (st.xNom N) (st.uNom N))
          (F₁fn (st.xNom N) (st.uNom N)) (F₂fn (st.xNom N) (st.uNom N))
          (B₁fn (st.xNom N) (st.uNom N)) (B₂fn (st.xNom N) (st.uNom N)) wMinVec wMax
          (G₁fn (st.xNom N) (st.uNom N)) (G₂fn (st.xNom N) (st.uNom N))
          (Bg₁fn (st.xNom N) (st.uNom N)) (Bg₂fn (st.xNom N) (st.uNom N))
          ΘvertCurr hCurr (st.α N) (st.β N))
  · rw [isTerminalWindowFeasible_iff]
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.sub_zero, xNom', c', α', β']
      rw [fallbackShiftState_horizon, fallbackShiftSeq_horizon,
        fallbackShiftSeq_horizon, fallbackShiftSeq_horizon]
      exact ⟨rfl, htermTail⟩
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsub_lt : N - k < N := Nat.sub_lt hN hk_pos
      have hidx : N - k + 1 = N - (k - 1) := by omega
      have hkm1 : k - 1 ≤ Nterm := Nat.le_trans (Nat.sub_le k 1) hk
      simp only [xNom', c', α', β']
      rw [fallbackShiftState_of_lt _ _ _ hsub_lt, fallbackShiftSeq_of_lt _ _ hsub_lt,
        fallbackShiftSeq_of_lt _ _ hsub_lt, fallbackShiftSeq_of_lt _ _ hsub_lt, hidx]
      exact hterm (k - 1) hkm1
  · simp only [xNom', fallbackShiftState_horizon]
    exact hxNomNext
  · simp only [uNom', fallbackShiftControl_horizon]
  · simp only [xNom', α', β', fallbackShiftState_horizon, fallbackShiftSeq_horizon]
    exact hXTermNext

/-- **Infinite-Horizon Adaptive Recursive Feasibility from `t = 0` Feasibility**
(`batch_bioreactor_tmpc.tex:710-712`):
If the adaptive DC-TMPC problem `\label{opt:mpc}` with `\label{eq:robust_tube_constraints}`(a)--(b)
is feasible at `t = 0` over `\Theta_{\mathrm{vert}, 0}` with `x_N^\circ \in \mathbb{X}`,
`u_N^\circ = u^r`, `x_N^\circ + s_N^j \in \mathbb{X}`, terminal positive invariance on
`{x \in \mathbb{X} : x \le x_{\mathrm{term}}}`, and the online parameter sets satisfy nestedness
`\Theta_{\mathrm{vert}, n+1} \subseteq \mathrm{conv}(\Theta_{\mathrm{vert}, n})` while containing
the true parameter `\theta^\ast \in \mathrm{conv}(\Theta_{\mathrm{vert}, n})`, then under bounded
disturbances `w_n \in \mathbb{W}` the adaptive DC-TMPC problem remains recursively feasible at
every time step `n \ge 0` and `(x_n, u_n) \in \mathbb{X} \times \mathbb{U}` forever. -/
theorem adaptive_mpc_feasible_all_steps_of_feasible_init {nx nθ : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (pIdx sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) {uRef : ℝ} (huRef : uRef ∈ U) (xTerm : Fin nx → ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁fn G₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nθ) (Fin nx) ℝ)
    (Bg₁fn Bg₂fn : (Fin nx → ℝ) → ℝ → Fin nθ → ℝ)
    (hf₁_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (hf₁_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₁ xNom uNom (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom))
    (hf₂_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₂ xNom uNom (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom))
    (hg₁_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₁ xNom uNom (Kfn xNom uNom)
        (G₁fn xNom uNom) (Bg₁fn xNom uNom))
    (hg₂_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₂ xNom uNom (Kfn xNom uNom)
        (G₂fn xNom uNom) (Bg₂fn xNom uNom))
    (Θvert : ℕ → Finset (Fin nθ → ℝ)) (hΘ : ∀ n, (Θvert n).Nonempty)
    (hsub : ∀ n, (Θvert (n + 1) : Set (Fin nθ → ℝ)) ⊆ convexHull ℝ (Θvert n : Set (Fin nθ → ℝ)))
    (hinv : ∀ n xNomN αN βN,
      IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm xNomN uRef
        (Kfn xNomN uRef) (F₁fn xNomN uRef) (F₂fn xNomN uRef)
        (B₁fn xNomN uRef) (B₂fn xNomN uRef) wMinVec wMax
        (G₁fn xNomN uRef) (G₂fn xNomN uRef) (Bg₁fn xNomN uRef) (Bg₂fn xNomN uRef)
        (Θvert n) (hΘ n) αN βN)
    (x0 : Fin nx → ℝ) (xNom0 : ℕ → Fin nx → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
    (c0 : ℕ → ℝ) (α0 : ℕ → Fin nx → ℝ) (β0 lx0 lu0 : ℕ → ℝ)
    (hfeas0 : IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom0 uNom0
      (fun k ↦ Kfn (xNom0 k) (uNom0 k))
      (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
      (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
      wMinVec wMax
      (fun k ↦ G₁fn (xNom0 k) (uNom0 k)) (fun k ↦ G₂fn (xNom0 k) (uNom0 k))
      (fun k ↦ Bg₁fn (xNom0 k) (uNom0 k)) (fun k ↦ Bg₂fn (xNom0 k) (uNom0 k))
      (Θvert 0 : Set (Fin nθ → ℝ)) x0 uInitPrev xTerm c0 α0 β0 lx0 lu0)
    (hxNom0N : xNom0 N ∈ X) (huNom0N : uNom0 N = uRef)
    (hX0N : ∀ j : Option (Fin nx), xNom0 N + simplexVertex (α0 N) (β0 N) j ∈ X)
    (θTrue : Fin nθ → ℝ) (hθ : ∀ n, θTrue ∈ convexHull ℝ (Θvert n : Set (Fin nθ → ℝ)))
    (w : ℕ → Fin nx → ℝ)
    (hw_min : ∀ n i, wMinVec i ≤ w n i) (hw_max : ∀ n, ∑ i, w n i ≤ wMax) :
    ∃ (xState : ℕ → Fin nx → ℝ) (xNom : ℕ → ℕ → Fin nx → ℝ)
      (uNom : ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℝ) (α : ℕ → ℕ → Fin nx → ℝ)
      (β lx lu : ℕ → ℕ → ℝ),
      xState 0 = x0 ∧
      (∀ n, xState (n + 1) = xNom n 1 + adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂
        (xNom n 0) (uNom n 0) θTrue (xState n - xNom n 0)
        (twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0) (xState n - xNom n 0)) (w n)) ∧
      (∀ n,
        let uPrev := if n = 0 then uInitPrev
          else uNom (n - 1) 0 + twoDofControl (Kfn (xNom (n - 1) 0) (uNom (n - 1) 0))
            (c (n - 1) 0) (xState (n - 1) - xNom (n - 1) 0)
        IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ (xNom n) (uNom n)
          (fun k ↦ Kfn (xNom n k) (uNom n k))
          (fun k ↦ F₁fn (xNom n k) (uNom n k)) (fun k ↦ F₂fn (xNom n k) (uNom n k))
          (fun k ↦ B₁fn (xNom n k) (uNom n k)) (fun k ↦ B₂fn (xNom n k) (uNom n k))
          wMinVec wMax
          (fun k ↦ G₁fn (xNom n k) (uNom n k)) (fun k ↦ G₂fn (xNom n k) (uNom n k))
          (fun k ↦ Bg₁fn (xNom n k) (uNom n k)) (fun k ↦ Bg₂fn (xNom n k) (uNom n k))
          (Θvert n : Set (Fin nθ → ℝ)) (xState n) uPrev xTerm (c n) (α n) (β n) (lx n) (lu n) ∧
        xState n ∈ X ∧
        uNom n 0 + twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0)
          (xState n - xNom n 0) ∈ U) := by
  let seq : ℕ → AdaptiveClosedLoopState nx :=
    Nat.rec { xCur := x0, xNom := xNom0, uNom := uNom0, c := c0, α := α0, β := β0 }
      (adaptiveClosedLoopStep N δ sIdx f₁ f₂ g₁ g₂ Φ uRef Kfn F₁fn F₂fn B₁fn B₂fn wMinVec wMax
        G₁fn G₂fn Bg₁fn Bg₂fn Θvert hΘ θTrue w)
  have hcore : ∀ n : ℕ,
      IsInitialTubeFeasible (seq n).xCur ((seq n).xNom 0) ((seq n).α 0) ((seq n).β 0) ∧
      (∀ k < N, IsVertexStateInputFeasible X U ((seq n).xNom k) ((seq n).uNom k)
        (Kfn ((seq n).xNom k) ((seq n).uNom k)) ((seq n).c k) ((seq n).α k) ((seq n).β k)) ∧
      (∀ k < N, IsAdaptiveVertexTubeStepFeasible δ sIdx f₁ f₂ g₁ g₂
        ((seq n).xNom k) ((seq n).uNom k) (Kfn ((seq n).xNom k) ((seq n).uNom k))
        (F₁fn ((seq n).xNom k) ((seq n).uNom k)) (F₂fn ((seq n).xNom k) ((seq n).uNom k))
        (B₁fn ((seq n).xNom k) ((seq n).uNom k)) (B₂fn ((seq n).xNom k) ((seq n).uNom k))
        wMinVec wMax
        (G₁fn ((seq n).xNom k) ((seq n).uNom k)) (G₂fn ((seq n).xNom k) ((seq n).uNom k))
        (Bg₁fn ((seq n).xNom k) ((seq n).uNom k)) (Bg₂fn ((seq n).xNom k) ((seq n).uNom k))
        (Θvert n : Set (Fin nθ → ℝ))
        ((seq n).c k) ((seq n).α k) ((seq n).β k) ((seq n).α (k + 1)) ((seq n).β (k + 1))) ∧
      IsTerminalWindowFeasible N Nterm xTerm (seq n).xNom (seq n).c (seq n).α (seq n).β ∧
      (seq n).xNom N ∈ X ∧
      (seq n).uNom N = uRef ∧
      ∀ j : Option (Fin nx), (seq n).xNom N + simplexVertex ((seq n).α N) ((seq n).β N) j ∈ X := by
    intro n
    induction n with
    | zero =>
      rw [isAdaptiveMPCFeasible_def] at hfeas0
      rcases hfeas0 with ⟨hxu0, htube0, _, _, _, hinit0, hterm0⟩
      exact ⟨hinit0, hxu0, htube0, hterm0, hxNom0N, huNom0N, hX0N⟩
    | succ n ih =>
      exact adaptive_closedLoop_step_feasible hN hNterm sIdx hδ f₁ f₂ g₁ g₂ Φ huRef xTerm
        Kfn F₁fn F₂fn B₁fn B₂fn wMinVec wMax G₁fn G₂fn Bg₁fn Bg₂fn
        hf₁_conv hf₂_conv hg₁_conv hg₂_conv hf₁_lb hf₂_lb hg₁_lb hg₂_lb
        (Θvert n) (Θvert (n + 1)) (hΘ n) (hsub n) (hinv n) (hθ n) (hw_min n) (hw_max n)
        (seq n) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
        ih.2.2.2.2.1 ih.2.2.2.2.2.1 ih.2.2.2.2.2.2
  have hfull : ∀ n : ℕ, ∃ lx lu : ℕ → ℝ,
      let uPrev := if n = 0 then uInitPrev
        else (seq (n - 1)).uNom 0 +
          twoDofControl (Kfn ((seq (n - 1)).xNom 0) ((seq (n - 1)).uNom 0))
            ((seq (n - 1)).c 0) ((seq (n - 1)).xCur - (seq (n - 1)).xNom 0)
      IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ (seq n).xNom (seq n).uNom
        (fun k ↦ Kfn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ F₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ F₂fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ B₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ B₂fn ((seq n).xNom k) ((seq n).uNom k))
        wMinVec wMax
        (fun k ↦ G₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ G₂fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ Bg₁fn ((seq n).xNom k) ((seq n).uNom k))
        (fun k ↦ Bg₂fn ((seq n).xNom k) ((seq n).uNom k))
        (Θvert n : Set (Fin nθ → ℝ)) (seq n).xCur uPrev xTerm (seq n).c (seq n).α (seq n).β
        lx lu := by
    intro n
    exact isAdaptiveMPCFeasible_of_core N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂
      (seq n).xNom (seq n).uNom
      (fun k ↦ Kfn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ F₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ F₂fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ B₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ B₂fn ((seq n).xNom k) ((seq n).uNom k))
      wMinVec wMax
      (fun k ↦ G₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ G₂fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ Bg₁fn ((seq n).xNom k) ((seq n).uNom k))
      (fun k ↦ Bg₂fn ((seq n).xNom k) ((seq n).uNom k))
      (Θvert n : Set (Fin nθ → ℝ)) (seq n).xCur _ xTerm (seq n).c (seq n).α (seq n).β
      (hcore n).1 (hcore n).2.1 (hcore n).2.2.1 (hcore n).2.2.2.1
  refine ⟨fun n ↦ (seq n).xCur, fun n ↦ (seq n).xNom, fun n ↦ (seq n).uNom,
    fun n ↦ (seq n).c, fun n ↦ (seq n).α, fun n ↦ (seq n).β,
    fun n ↦ (hfull n).choose, fun n ↦ (hfull n).choose_spec.choose,
    rfl, fun _ ↦ rfl, fun n ↦ ⟨(hfull n).choose_spec.choose_spec, ?_⟩⟩
  exact nominal_mpc_closed_loop_step_constraints hX hU (hcore n).1 ((hcore n).2.1 0 hN)

/-- **Closed-Loop Adaptive Constraint Satisfaction Forever** (`batch_bioreactor_tmpc.tex:710-712`):
Regardless of the number of iterations performed per sampling instant, any adaptive DC-TMPC
execution yielding `(11b)`, `(11i)--(11j)` at each step satisfies
`(x(n\delta), u(n\delta)) \in \mathbb{X} \times \mathbb{U}` for every `n \in \mathbb{N}`. -/
theorem adaptive_mpc_closed_loop_forever {nx : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    (xState : ℕ → Fin nx → ℝ)
    (xNom : ℕ → ℕ → Fin nx → ℝ) (uNom : ℕ → ℕ → ℝ) (K : ℕ → ℕ → Fin nx → ℝ)
    (c : ℕ → ℕ → ℝ) (α : ℕ → ℕ → Fin nx → ℝ) (β : ℕ → ℕ → ℝ)
    (hinit : ∀ n : ℕ, IsInitialTubeFeasible (xState n) (xNom n 0) (α n 0) (β n 0))
    (hxu : ∀ n : ℕ, ∀ k < N,
      IsVertexStateInputFeasible X U (xNom n k) (uNom n k) (K n k) (c n k) (α n k) (β n k)) :
    ∀ n : ℕ,
      xState n ∈ X ∧
        uNom n 0 + twoDofControl (K n 0) (c n 0) (xState n - xNom n 0) ∈ U :=
  nominal_mpc_closed_loop_forever hN hX hU xState xNom uNom K c α β hinit hxu

/-! ### 2. End-to-End Bridge from Box Set-Membership LP Update to Adaptive Recursion -/

/-- Lower-bound vector `lo_i = -h_{2+i}` extracted from a box half-space RHS `h : Fin (2 + 2) → ℝ`
for `H = [I \;\; -I]^\top` (`batch_bioreactor_tmpc.tex:646`). -/
def boxLowerBound (h : Fin (2 + 2) → ℝ) : Fin 2 → ℝ :=
  fun i ↦ -h (Fin.natAdd 2 i)

theorem boxLowerBound_def (h : Fin (2 + 2) → ℝ) :
    boxLowerBound h = fun i ↦ -h (Fin.natAdd 2 i) := by
  rfl

/-- Upper-bound vector `hi_i = h_i` extracted from a box half-space RHS `h : Fin (2 + 2) → ℝ` for
`H = [I \;\; -I]^\top` (`batch_bioreactor_tmpc.tex:646`). -/
def boxUpperBound (h : Fin (2 + 2) → ℝ) : Fin 2 → ℝ :=
  fun i ↦ h (Fin.castAdd 2 i)

theorem boxUpperBound_def (h : Fin (2 + 2) → ℝ) :
    boxUpperBound h = fun i ↦ h (Fin.castAdd 2 i) := by
  rfl

/-- Every 4-vector `h : Fin (2 + 2) → ℝ` equals
`boxHalfspaceRHS (boxLowerBound h) (boxUpperBound h)`. -/
theorem boxHalfspaceRHS_boxLowerBound_boxUpperBound (h : Fin (2 + 2) → ℝ) :
    boxHalfspaceRHS (boxLowerBound h) (boxUpperBound h) = h := by
  ext r
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) r
  · rw [boxHalfspaceRHS_castAdd]; rfl
  · rw [boxHalfspaceRHS_natAdd]; simp [boxLowerBound]

@[simp, grind =]
theorem boxLowerBound_boxHalfspaceRHS (lo hi : Fin 2 → ℝ) :
    boxLowerBound (boxHalfspaceRHS lo hi) = lo := by
  ext i
  rw [boxLowerBound_def]
  dsimp only
  rw [boxHalfspaceRHS_natAdd, neg_neg]

@[simp, grind =]
theorem boxUpperBound_boxHalfspaceRHS (lo hi : Fin 2 → ℝ) :
    boxUpperBound (boxHalfspaceRHS lo hi) = hi := by
  ext i
  rw [boxUpperBound_def]
  dsimp only
  rw [boxHalfspaceRHS_castAdd]

/-- Finite 4-element vertex set `\{\theta^m\}_{m=1:4}` of a 2D parameter box `Icc lo hi`
(`batch_bioreactor_tmpc.tex:646, 704`). -/
noncomputable def thetaBoxVerticesFinset (lo hi : Fin 2 → ℝ) : Finset (Fin 2 → ℝ) :=
  Finset.univ.image (thetaBoxVertex lo hi)

theorem thetaBoxVerticesFinset_nonempty (lo hi : Fin 2 → ℝ) :
    (thetaBoxVerticesFinset lo hi).Nonempty :=
  Finset.univ_nonempty.image (thetaBoxVertex lo hi)

theorem mem_Icc_of_mem_thetaBoxVerticesFinset {lo hi : Fin 2 → ℝ} (hle : ∀ i : Fin 2, lo i ≤ hi i)
    {θ : Fin 2 → ℝ} (hθ : θ ∈ thetaBoxVerticesFinset lo hi) :
    θ ∈ Icc lo hi := by
  rcases Finset.mem_image.mp hθ with ⟨m, _, rfl⟩
  rw [Icc_fin2_eq_convexHull_vertices hle]
  exact subset_convexHull ℝ _ ⟨m, rfl⟩

/-- Whenever `polytopicThetaSet (boxHalfspaceMatrix 2) h` is nonempty, it equals the convex hull of
the 4 vertices `thetaBoxVerticesFinset (boxLowerBound h) (boxUpperBound h)`. -/
theorem polytopicThetaSet_eq_convexHull_thetaBoxVerticesFinset {h : Fin (2 + 2) → ℝ}
    (hne : (polytopicThetaSet (boxHalfspaceMatrix 2) h).Nonempty) :
    polytopicThetaSet (boxHalfspaceMatrix 2) h = convexHull ℝ
      (thetaBoxVerticesFinset (boxLowerBound h) (boxUpperBound h) : Set (Fin 2 → ℝ)) := by
  have heq :
      polytopicThetaSet (boxHalfspaceMatrix 2) h = Icc (boxLowerBound h) (boxUpperBound h) := by
    simpa only [boxHalfspaceRHS_boxLowerBound_boxUpperBound] using
      polytopicThetaSet_boxHalfspaceMatrix_eq_Icc (boxLowerBound h) (boxUpperBound h)
  rw [heq] at hne ⊢
  obtain ⟨θ, hθ⟩ := hne
  have hle : ∀ i : Fin 2, boxLowerBound h i ≤ boxUpperBound h i :=
    fun i ↦ (hθ.1 i).trans (hθ.2 i)
  rw [Icc_fin2_eq_convexHull_vertices hle, thetaBoxVerticesFinset, Finset.coe_image,
    Finset.coe_univ, Set.image_univ]

/-- Any feasible step of the online set-membership LP update `IsSetMembershipLPUpdate` on the
4-vertex box `H = [I \;\; -I]^\top` guarantees vertex inclusion
`\Theta_{\mathrm{vert}, n+1} \subseteq \mathrm{conv}(\Theta_{\mathrm{vert}, n})`. -/
theorem thetaBoxVerticesFinset_subset_convexHull_of_isSetMembershipLPUpdate
    {hPrev : Fin (2 + 2) → ℝ} {Uwindow : Set (Fin 2 → ℝ)} {hNext : Fin (2 + 2) → ℝ}
    (hup : IsSetMembershipLPUpdate (boxHalfspaceMatrix 2) hPrev Uwindow hNext)
    (hneNext : (polytopicThetaSet (boxHalfspaceMatrix 2) hNext).Nonempty) :
    (thetaBoxVerticesFinset (boxLowerBound hNext) (boxUpperBound hNext) : Set (Fin 2 → ℝ)) ⊆
      convexHull ℝ
        (thetaBoxVerticesFinset (boxLowerBound hPrev) (boxUpperBound hPrev) : Set (Fin 2 → ℝ)) := by
  have hsub := polytopicThetaSet_subset_of_isSetMembershipLPUpdate hup
  have hnePrev : (polytopicThetaSet (boxHalfspaceMatrix 2) hPrev).Nonempty := hneNext.mono hsub
  rw [← polytopicThetaSet_eq_convexHull_thetaBoxVerticesFinset hnePrev]
  intro v hv
  exact hsub (by
    rw [polytopicThetaSet_eq_convexHull_thetaBoxVerticesFinset hneNext]
    exact subset_convexHull ℝ _ hv)

/-- **End-to-End Adaptive DC-TMPC with Online Set-Membership LP Estimation**
(`batch_bioreactor_tmpc.tex:641-660, 684-712`):
Combining a sequence of `H = [I \;\; -I]^\top` set-membership LP updates `hSeq` (starting from
`hSeq 0` containing `\theta^\ast` with `\theta^\ast \in \mathcal{U}_n` for all `n`) with
initial adaptive DC-TMPC feasibility produces an infinite sequence of adaptive MPC solutions over
the shrinking 4-vertex boxes `thetaBoxVerticesFinset` and guarantees
`(x(n\delta), u(n\delta)) \in \mathbb{X} \times \mathbb{U}` for every `n \in \mathbb{N}`. -/
theorem adaptive_mpc_feasible_of_setMembershipLP {nx : ℕ} {N Nterm : ℕ}
    (hN : 1 ≤ N) (hNterm : Nterm ≤ N) (pIdx sIdx : Fin nx)
    {X : Set (Fin nx → ℝ)} {U : Set ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (f₁ f₂ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (g₁ g₂ : (Fin nx → ℝ) → ℝ → Fin 2 → ℝ)
    (Φ : (Fin nx → ℝ) → ℝ → Fin nx → ℝ) {uRef : ℝ} (huRef : uRef ∈ U) (xTerm : Fin nx → ℝ)
    (Kfn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (F₁fn F₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B₁fn B₂fn : (Fin nx → ℝ) → ℝ → Fin nx → ℝ)
    (wMinVec : Fin nx → ℝ) (wMax : ℝ)
    (G₁fn G₂fn : (Fin nx → ℝ) → ℝ → Matrix (Fin 2) (Fin nx) ℝ)
    (Bg₁fn Bg₂fn : (Fin nx → ℝ) → ℝ → Fin 2 → ℝ)
    (hf₁_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i))
    (hf₂_conv : ∀ xNom uNom K c i,
      ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i))
    (hg₁_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m))
    (hg₂_conv : ∀ xNom uNom K c m,
      ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m))
    (hf₁_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₁ xNom uNom (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom))
    (hf₂_lb : ∀ xNom uNom,
      IsFirstOrderLowerBound δ f₂ xNom uNom (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom))
    (hg₁_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₁ xNom uNom (Kfn xNom uNom)
        (G₁fn xNom uNom) (Bg₁fn xNom uNom))
    (hg₂_lb : ∀ xNom uNom,
      IsRegressorFirstOrderLowerBound δ g₂ xNom uNom (Kfn xNom uNom)
        (G₂fn xNom uNom) (Bg₂fn xNom uNom))
    (hSeq : ℕ → Fin (2 + 2) → ℝ) (USeq : ℕ → Set (Fin 2 → ℝ))
    (hup : ∀ n : ℕ, IsSetMembershipLPUpdate (boxHalfspaceMatrix 2) (hSeq n) (USeq n) (hSeq (n + 1)))
    {θTrue : Fin 2 → ℝ}
    (hθ0 : θTrue ∈ polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq 0))
    (hunf : ∀ n : ℕ, θTrue ∈ USeq n)
    (hinv : ∀ n xNomN αN βN,
      IsAdaptiveTerminalInvariantRegime X U δ sIdx f₁ f₂ g₁ g₂ Φ uRef xTerm xNomN uRef
        (Kfn xNomN uRef) (F₁fn xNomN uRef) (F₂fn xNomN uRef)
        (B₁fn xNomN uRef) (B₂fn xNomN uRef) wMinVec wMax
        (G₁fn xNomN uRef) (G₂fn xNomN uRef) (Bg₁fn xNomN uRef) (Bg₂fn xNomN uRef)
        (thetaBoxVerticesFinset (boxLowerBound (hSeq n)) (boxUpperBound (hSeq n)))
        (thetaBoxVerticesFinset_nonempty _ _) αN βN)
    (x0 : Fin nx → ℝ) (xNom0 : ℕ → Fin nx → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
    (c0 : ℕ → ℝ) (α0 : ℕ → Fin nx → ℝ) (β0 lx0 lu0 : ℕ → ℝ)
    (hfeas0 : IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ xNom0 uNom0
      (fun k ↦ Kfn (xNom0 k) (uNom0 k))
      (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
      (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
      wMinVec wMax
      (fun k ↦ G₁fn (xNom0 k) (uNom0 k)) (fun k ↦ G₂fn (xNom0 k) (uNom0 k))
      (fun k ↦ Bg₁fn (xNom0 k) (uNom0 k)) (fun k ↦ Bg₂fn (xNom0 k) (uNom0 k))
      (thetaBoxVerticesFinset (boxLowerBound (hSeq 0)) (boxUpperBound (hSeq 0)) : Set (Fin 2 → ℝ))
      x0 uInitPrev xTerm c0 α0 β0 lx0 lu0)
    (hxNom0N : xNom0 N ∈ X) (huNom0N : uNom0 N = uRef)
    (hX0N : ∀ j : Option (Fin nx), xNom0 N + simplexVertex (α0 N) (β0 N) j ∈ X)
    (w : ℕ → Fin nx → ℝ)
    (hw_min : ∀ n i, wMinVec i ≤ w n i) (hw_max : ∀ n, ∑ i, w n i ≤ wMax) :
    let Θvert : ℕ → Finset (Fin 2 → ℝ) :=
      fun n ↦ thetaBoxVerticesFinset (boxLowerBound (hSeq n)) (boxUpperBound (hSeq n))
    ∃ (xState : ℕ → Fin nx → ℝ) (xNom : ℕ → ℕ → Fin nx → ℝ)
      (uNom : ℕ → ℕ → ℝ) (c : ℕ → ℕ → ℝ) (α : ℕ → ℕ → Fin nx → ℝ)
      (β lx lu : ℕ → ℕ → ℝ),
      xState 0 = x0 ∧
      (∀ n, xState (n + 1) = xNom n 1 + adaptivePerturbationStep δ sIdx f₁ f₂ g₁ g₂
        (xNom n 0) (uNom n 0) θTrue (xState n - xNom n 0)
        (twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0) (xState n - xNom n 0)) (w n)) ∧
      (∀ n,
        let uPrev := if n = 0 then uInitPrev
          else uNom (n - 1) 0 + twoDofControl (Kfn (xNom (n - 1) 0) (uNom (n - 1) 0))
            (c (n - 1) 0) (xState (n - 1) - xNom (n - 1) 0)
        IsAdaptiveMPCFeasible N Nterm pIdx sIdx X U δ f₁ f₂ g₁ g₂ (xNom n) (uNom n)
          (fun k ↦ Kfn (xNom n k) (uNom n k))
          (fun k ↦ F₁fn (xNom n k) (uNom n k)) (fun k ↦ F₂fn (xNom n k) (uNom n k))
          (fun k ↦ B₁fn (xNom n k) (uNom n k)) (fun k ↦ B₂fn (xNom n k) (uNom n k))
          wMinVec wMax
          (fun k ↦ G₁fn (xNom n k) (uNom n k)) (fun k ↦ G₂fn (xNom n k) (uNom n k))
          (fun k ↦ Bg₁fn (xNom n k) (uNom n k)) (fun k ↦ Bg₂fn (xNom n k) (uNom n k))
          (Θvert n : Set (Fin 2 → ℝ)) (xState n) uPrev xTerm (c n) (α n) (β n) (lx n) (lu n) ∧
        xState n ∈ X ∧
        uNom n 0 + twoDofControl (Kfn (xNom n 0) (uNom n 0)) (c n 0)
          (xState n - xNom n 0) ∈ U) := by
  intro Θvert
  have hθSeq : ∀ n : ℕ, θTrue ∈ polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq n) :=
    trueTheta_mem_setMembership_seq (boxHalfspaceMatrix 2) hSeq USeq hup hθ0 hunf
  have hθ_conv : ∀ n : ℕ, θTrue ∈ convexHull ℝ (Θvert n : Set (Fin 2 → ℝ)) := by
    intro n
    rw [← polytopicThetaSet_eq_convexHull_thetaBoxVerticesFinset ⟨θTrue, hθSeq n⟩]
    exact hθSeq n
  have hsub : ∀ n : ℕ,
      (Θvert (n + 1) : Set (Fin 2 → ℝ)) ⊆ convexHull ℝ (Θvert n : Set (Fin 2 → ℝ)) :=
    fun n ↦ thetaBoxVerticesFinset_subset_convexHull_of_isSetMembershipLPUpdate (hup n)
      ⟨θTrue, hθSeq (n + 1)⟩
  exact adaptive_mpc_feasible_all_steps_of_feasible_init hN hNterm pIdx sIdx hX hU hδ f₁ f₂ g₁ g₂
    Φ huRef xTerm Kfn F₁fn F₂fn B₁fn B₂fn wMinVec wMax G₁fn G₂fn Bg₁fn Bg₂fn
    hf₁_conv hf₂_conv hg₁_conv hg₂_conv hf₁_lb hf₂_lb hg₁_lb hg₂_lb
    Θvert (fun n ↦ thetaBoxVerticesFinset_nonempty _ _) hsub hinv
    x0 xNom0 uNom0 uInitPrev c0 α0 β0 lx0 lu0 hfeas0 hxNom0N huNom0N hX0N θTrue hθ_conv
    w hw_min hw_max

/-! ### 3. Section 6 Simulation Parameters and Disturbance Box -/

/-- Prediction horizon `N = 25` hours used in Section 6 (`batch_bioreactor_tmpc.tex:726`). -/
def simHorizon : ℕ :=
  25

theorem simHorizon_def : simHorizon = 25 := by
  rfl

theorem simHorizon_pos : 1 ≤ simHorizon := by
  decide

/-- Control increment regularization weight `\gamma = 0.1` in `mpcObjective`
(`batch_bioreactor_tmpc.tex:726`). -/
def simGamma : ℝ :=
  0.1

theorem simGamma_nonneg : 0 ≤ simGamma := by
  norm_num [simGamma]

/-- Coordinatewise absolute disturbance bound vector `(10^{-2}, 10^{-3}, 10^{-3}, 10^{-2})`
from Section 6 (`batch_bioreactor_tmpc.tex:728`). -/
def simDisturbanceBound : Fin 4 → ℝ :=
  ![1e-2, 1e-3, 1e-3, 1e-2]

theorem simDisturbanceBound_def :
    simDisturbanceBound = ![1e-2, 1e-3, 1e-3, 1e-2] := by
  rfl

theorem simDisturbanceBound_nonneg (i : Fin 4) : 0 ≤ simDisturbanceBound i := by
  fin_cases i <;> norm_num [simDisturbanceBound]

/-- Disturbance bounding box `\mathbb{W} = \{ w \in \mathbb{R}^4 : |w| \le (10^{-2}, 10^{-3},
10^{-3}, 10^{-2}) \}` from Section 6 (`batch_bioreactor_tmpc.tex:728`). -/
def simDisturbanceSet : Set (Fin 4 → ℝ) :=
  {w | ∀ i : Fin 4, |w i| ≤ simDisturbanceBound i}

theorem mem_simDisturbanceSet_iff (w : Fin 4 → ℝ) :
    w ∈ simDisturbanceSet ↔ ∀ i : Fin 4, |w i| ≤ simDisturbanceBound i := by
  rfl

theorem simDisturbanceSet_eq_Icc :
    simDisturbanceSet = Icc (-simDisturbanceBound) simDisturbanceBound := by
  ext w
  simp only [mem_simDisturbanceSet_iff, mem_Icc]
  exact ⟨fun h ↦ ⟨fun i ↦ (abs_le.mp (h i)).1, fun i ↦ (abs_le.mp (h i)).2⟩,
    fun h i ↦ abs_le.mpr ⟨h.1 i, h.2 i⟩⟩

/-- The Section 6 disturbance box `\mathbb{W}` is compact (`batch_bioreactor_tmpc.tex:355, 728`). -/
theorem isCompact_simDisturbanceSet : IsCompact simDisturbanceSet := by
  rw [simDisturbanceSet_eq_Icc]
  exact isCompact_Icc

/-- The Section 6 disturbance box `\mathbb{W}` is convex (`batch_bioreactor_tmpc.tex:728`). -/
theorem convex_simDisturbanceSet : Convex ℝ simDisturbanceSet := by
  rw [simDisturbanceSet_eq_Icc]
  exact convex_Icc _ _

/-- Zero disturbance belongs to `\mathbb{W}`. -/
theorem zero_mem_simDisturbanceSet : (0 : Fin 4 → ℝ) ∈ simDisturbanceSet := by
  intro i
  simp [simDisturbanceBound_nonneg i]

/-- Exact componentwise minimum disturbance vector `w_{\min} = -simDisturbanceBound` for
`\mathbb{W}` (`batch_bioreactor_tmpc.tex:456-457, 728`). -/
def simWMinVec : Fin 4 → ℝ :=
  -simDisturbanceBound

theorem simWMinVec_def : simWMinVec = -simDisturbanceBound := by
  rfl

/-- Exact simplex sum maximum `w_{\max} = \sum_i |w|_i^{\max} = 0.022` for `\mathbb{W}`
(`batch_bioreactor_tmpc.tex:457, 728`). -/
def simWMax : ℝ :=
  ∑ i : Fin 4, simDisturbanceBound i

theorem simWMax_eq : simWMax = 0.022 := by
  simp only [simWMax, Fin.sum_univ_four, simDisturbanceBound, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

theorem simWMinVec_mem_simDisturbanceSet : simWMinVec ∈ simDisturbanceSet := by
  intro i
  simp [simWMinVec, abs_neg, abs_of_nonneg (simDisturbanceBound_nonneg i)]

theorem simDisturbanceBound_mem_simDisturbanceSet : simDisturbanceBound ∈ simDisturbanceSet := by
  intro i
  simp [abs_of_nonneg (simDisturbanceBound_nonneg i)]

/-- Every `w \in \mathbb{W}` satisfies `w_{\min} \le w` and `\underline{1}^\top w \le w_{\max}`. -/
theorem mem_simDisturbanceSet_bounds {w : Fin 4 → ℝ} (hw : w ∈ simDisturbanceSet) :
    (∀ i : Fin 4, simWMinVec i ≤ w i) ∧ ∑ i : Fin 4, w i ≤ simWMax := by
  constructor
  · intro i
    exact (abs_le.mp (hw i)).1
  · exact Finset.sum_le_sum fun i _ ↦ (abs_le.mp (hw i)).2

/-- `simWMinVec i` is the exact minimum (`IsLeast`) of `w ↦ w i` over `\mathbb{W}`
(`batch_bioreactor_tmpc.tex:457`). -/
theorem simWMinVec_isLeast (i : Fin 4) :
    IsLeast ((fun w : Fin 4 → ℝ ↦ w i) '' simDisturbanceSet) (simWMinVec i) := by
  refine ⟨⟨simWMinVec, simWMinVec_mem_simDisturbanceSet, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_simDisturbanceSet_bounds hw).1 i

/-- `simWMax` is the exact maximum (`IsGreatest`) of `w ↦ \underline{1}^\top w` over `\mathbb{W}`
(`batch_bioreactor_tmpc.tex:457`). -/
theorem simWMax_isGreatest :
    IsGreatest ((fun w : Fin 4 → ℝ ↦ ∑ i : Fin 4, w i) '' simDisturbanceSet) simWMax := by
  refine ⟨⟨simDisturbanceBound, simDisturbanceBound_mem_simDisturbanceSet, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_simDisturbanceSet_bounds hw).2

/-- LQR state weight matrix `Q = 10^{-5} I` used to compute the feedback gains `\{K_k\}_{k=0:N}`
in Section 6 (`batch_bioreactor_tmpc.tex:730`). -/
def simLqrStateWeight : Matrix (Fin 4) (Fin 4) ℝ :=
  (1e-5 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- LQR input weight `R = 1` used in Section 6 (`batch_bioreactor_tmpc.tex:730`). -/
def simLqrInputWeight : ℝ :=
  1

end Papers.arxiv_2502_01488
