module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Eduardo Villanueva, Juraj Oravec,
   Radoslav Paulen, Boris Houska, "Feedback Synthesis for Nonlinear Systems Via Convex Control
   Lyapunov Functions", arXiv:2512.11256 (v2), https://arxiv.org/abs/2512.11256v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11256.DesignProblem
public import Papers.arxiv_2512_11256.PolyhedralCLFStarRadius
import Mathlib.Analysis.Convex.Combination

/-!
# Corollary 1: Closed-Loop Guarantees and Active-Facet Feedback Synthesis

Formalization of Section 3.3 Corollary 1 and piecewise affine
feedback synthesis from Villanueva, Oravec, Paulen, and Houska, *Feedback
Synthesis for Nonlinear Systems Via Convex Control Lyapunov Functions* (`arXiv:2512.11256v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.pwaFeedback`,
  `Papers.arxiv_2512_11256.pwaFeedback_mem_input`,
  `Papers.arxiv_2512_11256.simplicialActiveFacetFeedback`,
  `Papers.arxiv_2512_11256.IsSimplicialActiveFacetFeedback`,
  `simplicialActiveFacetFeedback_spec`: piecewise affine feedback and canonical simplicial
  active-facet selection.
- `Papers.arxiv_2512_11256.design_problem_satisfies_clf`,
  `Papers.arxiv_2512_11256.design_problem_satisfies_clf_1d`,
  `Papers.arxiv_2512_11256.design_problem_isGeneralizedCLF_shifted`,
  `Papers.arxiv_2512_11256.design_problem_isGeneralizedCLF`: Corollary 1, item 1 (CLF
  dissipation and shifted generalized CLF from NLP feasibility).
- `Papers.arxiv_2512_11256.design_problem_domain_robustControlInvariant`,
  `Papers.arxiv_2512_11256.design_problem_domain_robustControlInvariant_of_feasible`:
  Corollary 1, item 2 (robust control invariance of $\mathrm{dom}(M_{z^\star})$).
- `Papers.arxiv_2512_11256.activeFacet_feedback_step_dissipation`,
  `Papers.arxiv_2512_11256.IsActiveFacetFeedbackInvariant`,
  `Papers.arxiv_2512_11256.activeFacet_invariance_of_step`,
  `Papers.arxiv_2512_11256.IsActiveFacetFeedbackInvariant.ergodic_limsup_le`,
  `Papers.arxiv_2512_11256.IsActiveFacetFeedbackInvariant.ergodic_succ_limsup_le`,
  `Papers.arxiv_2512_11256.design_problem_activeFacet_feedback_invariant`,
  `Papers.arxiv_2512_11256.design_problem_activeFacet_feedback_invariant_of_feasible`,
  `Papers.arxiv_2512_11256.design_problem_simplicialFeedback_invariant`: Corollary 1, items 3
  and 4 (closed-loop robust positive invariance, pathwise cumulative stage-cost bounds, and
  closed-loop $k$- and $(k+1)$-normalized ergodic bounds).
- `Papers.arxiv_2512_11256.design_problem_ergodic_bound`,
  `Papers.arxiv_2512_11256.design_problem_ergodic_bound_of_feasible`,
  `Papers.arxiv_2512_11256.design_problem_ergodic_succ_bound`,
  `Papers.arxiv_2512_11256.design_problem_ergodic_succ_bound_of_feasible`,
  `Papers.arxiv_2512_11256.design_problem_classical_clf_of_nonpos`,
  `Papers.arxiv_2512_11256.design_problem_classical_clf_of_feasible`: Corollary 1, items 4 and 5
  (ergodic $k$- and $(k+1)$-normalized performance bounds and classical robust CLF reduction for
  $d^\star \le 0$).
- `Papers.arxiv_2512_11256.SatisfiesDesignCorollary1`,
  `Papers.arxiv_2512_11256.SatisfiesDesignCorollary1.ergodic_succ_bound`,
  `Papers.arxiv_2512_11256.SatisfiesDesignCorollary1.closedLoop_ergodic_succ_bound`,
  `Papers.arxiv_2512_11256.corollary1_of_clf_and_step`,
  `Papers.arxiv_2512_11256.design_problem_corollary1`,
  `Papers.arxiv_2512_11256.design_problem_corollary1_1d`,
  `Papers.arxiv_2512_11256.design_problem_corollary1_affine_convex`: complete bundled Corollary 1
  in general dimension (rescaled), 1D (unscaled), and affine-dynamics/convex-cost (unscaled), plus
  $(k+1)$-normalized ergodic corollaries.
- `Papers.arxiv_2512_11256.activeFacet_feedback_step_dissipation_lipschitz`,
  `Papers.arxiv_2512_11256.activeFacet_feedback_step_dissipation_c2`,
  `Papers.arxiv_2512_11256.activeFacet_feedback_step_dissipation_c2_convex`,
  `Papers.arxiv_2512_11256.design_problem_l2_satisfies_clf_lipschitz`,
  `Papers.arxiv_2512_11256.design_problem_l2_satisfies_clf_c2`,
  `Papers.arxiv_2512_11256.design_problem_l2_satisfies_clf_c2_convex`,
  `Papers.arxiv_2512_11256.design_problem_l2_corollary1_lipschitz`,
  `Papers.arxiv_2512_11256.design_problem_l2_corollary1_c2`,
  `Papers.arxiv_2512_11256.design_problem_l2_corollary1_c2_convex`: unscaled Euclidean
  star-radius Corollary 1 for Lipschitz ($\alpha = \beta = 1$), $C^2$ ($\alpha = \beta = 2$), and
  $C^2$ with jointly convex stage cost ($\alpha = \beta = 2, \sigma = 0$).
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### Piecewise Affine and Simplicial Active-Facet Feedback -/

/-- Piecewise affine feedback law $\mu(x) = \sum_{i=1}^{\nv} \theta_i(x) u_i^\star$. -/
def pwaFeedback {n_x n_u v : ℕ}
    (u : Fin v → (Fin n_u → ℝ)) (θ : (Fin n_x → ℝ) → (Fin v → ℝ)) (x : Fin n_x → ℝ) :
    Fin n_u → ℝ := ∑ i : Fin v, θ x i • u i

theorem pwaFeedback_def {n_x n_u v : ℕ}
    (u : Fin v → (Fin n_u → ℝ)) (θ : (Fin n_x → ℝ) → (Fin v → ℝ)) (x : Fin n_x → ℝ) :
    pwaFeedback u θ x = ∑ i : Fin v, θ x i • u i := by rfl

/-- For any simplex interpolation weights $\theta(x) \in \Delta_{\nv}$, $\mu(x) \in \mathbb{U}$
by convexity of $\mathbb{U}$ (Corollary 1 item 3). -/
theorem pwaFeedback_mem_input {n_x n_u v : ℕ}
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i, u i ∈ 𝕌)
    {θ : (Fin n_x → ℝ) → (Fin v → ℝ)} (x : Fin n_x → ℝ) (hθ : θ x ∈ UnitSimplex v) :
    pwaFeedback u θ x ∈ 𝕌 := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  exact h𝕌.sum_mem (fun i _ ↦ hθ_nn i) hθ_sum (fun i _ ↦ hu i)

/-- Canonical simplicial active-facet feedback law $\mu(x) = \sum_{a=1}^{n_{\mathrm{x}}+1}
\theta_a(x) u_{\mathrm{idx}_a(x)}^\star$ on $\mathrm{dom}(M_z)$ (and `0` outside), selected via
`PolyhedralEpigraphTemplate.facet_caratheodory`. -/
noncomputable def simplicialActiveFacetFeedback {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (u : Fin v → (Fin n_u → ℝ)) :
    (Fin n_x → ℝ) → (Fin n_u → ℝ) := by
  classical
  exact fun x ↦ if hx : x ∈ pwaDomain T.G₁ z then
    ∑ a : Fin (n_x + 1), Classical.choose (Classical.choose_spec (T.facet_caratheodory hz hx)) a •
      u (Classical.choose (T.facet_caratheodory hz hx) a)
  else 0

/-- Simplicial active-facet interpolation property for a feedback law $\mu$ on
$\mathrm{dom}(M_z)$. -/
@[expose] def IsSimplicialActiveFacetFeedback {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) : Prop :=
  ∀ x ∈ pwaDomain T.G₁ z, ∃ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
    θ ∈ UnitSimplex (n_x + 1) ∧ (∑ a, θ a • T.vertex z (idx a)) = x ∧
    μ x = ∑ a, θ a • u (idx a) ∧
    pwaCLF T.G₁ T.G₂ T.h₂ z x =
      ∑ a, (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) ∧
    ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)

theorem isSimplicialActiveFacetFeedback_iff {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) :
    IsSimplicialActiveFacetFeedback T z u μ ↔
      ∀ x ∈ pwaDomain T.G₁ z, ∃ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
        θ ∈ UnitSimplex (n_x + 1) ∧ (∑ a, θ a • T.vertex z (idx a)) = x ∧
        μ x = ∑ a, θ a • u (idx a) ∧
        pwaCLF T.G₁ T.G₂ T.h₂ z x =
          ∑ a, (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) ∧
        ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a) := by rfl

/-- Specification of `simplicialActiveFacetFeedback`: on `pwaDomain T.G₁ z`, it satisfies the
simplicial active-facet interpolation property on a common lower facet of $M_z$. -/
theorem simplicialActiveFacetFeedback_spec {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (u : Fin v → (Fin n_u → ℝ)) :
    IsSimplicialActiveFacetFeedback T z u (simplicialActiveFacetFeedback T hz u) := by
  intro x hx; classical
  have hspec := Classical.choose_spec (Classical.choose_spec (T.facet_caratheodory hz hx))
  refine ⟨Classical.choose (T.facet_caratheodory hz hx),
    Classical.choose (Classical.choose_spec (T.facet_caratheodory hz hx)),
    hspec.1, hspec.2.1, ?_, hspec.2.2.1, hspec.2.2.2⟩
  unfold simplicialActiveFacetFeedback; split_ifs; rfl

/-! ### Corollary 1, Item 1: Generalized CLF Dissipation -/

private theorem stageCost_le_of_simplex_defect {ι : Type*} [Fintype ι]
    {L_x : ℝ} {L_v κ : ι → ℝ} {θ : ι → ℝ} (hθ_nn : ∀ a, 0 ≤ θ a) (hθ_sum : ∑ a, θ a = 1)
    {c : ℝ} (hc : ∀ a, c ≤ κ a) (hdef : L_x ≤ (∑ a, θ a * L_v a) + c) :
    L_x ≤ ∑ a, θ a * (L_v a + κ a) := by
  have h1 : (∑ a, θ a * L_v a) + c = ∑ a, θ a * (L_v a + c) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul]
  exact hdef.trans (h1 ▸ Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (hc a)) (hθ_nn a))

private theorem simplexPairDiameter_le_facetDiameter {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (idx : Fin (n_x + 1) → Fin v)
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) (a : Fin (n_x + 1)) :
    simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b)) ≤
      facetDiameter T z u (idx a) := by
  rw [simplexPairDiameter_def, facetDiameter_def, Finset.sup'_le_iff]
  rintro ⟨p, q⟩ _
  have hmem : ∀ c, idx c ∈ insert (idx a) (T.facetNbr (idx a)) := fun c ↦ by
    by_cases hca : idx c = idx a
    · rw [hca]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hnbr a c (Ne.symm hca))
  exact (Finset.le_sup' (fun b ↦ ‖(T.vertex z (idx p) - T.vertex z b, u (idx p) - u b)‖)
    (hmem q)).trans (Finset.le_sup' (fun c ↦ Finset.sup' (insert (idx a) (T.facetNbr (idx a)))
      (Finset.insert_nonempty _ _)
      fun b ↦ ‖(T.vertex z c - T.vertex z b, u c - u b)‖) (hmem p))

private theorem active_simplex_jensen_and_defect_bound {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i : Fin v, u i ∈ 𝕌)
    (rad : Fin v → ℝ) (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ)
    (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a))
    (hv_X : ∀ a, T.vertex z (idx a) ∈ 𝕏)
    (hrad_le : ∀ a : Fin (n_x + 1),
      simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b)) ≤ rad (idx a)) :
    let x := ∑ a, θ a • T.vertex z (idx a)
    let u_bar := ∑ a, θ a • u (idx a)
    (∀ a, ‖(∑ b, θ b • f (T.vertex z (idx b)) (u (idx b))) - f x u_bar‖ ≤
      if (T.facetNbr (idx a)).Nonempty then γ * (rad (idx a)) ^ α else 0) ∧
    L x u_bar ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + σ * (rad (idx a)) ^ β) := by
  rw [hasSimplexJensenErrorBound_def] at hf
  rw [hasStageCostConcavityDefectBound_def] at hL
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let diam_N : ℝ := simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b))
  have hdiam_nn : 0 ≤ diam_N :=
    simplexPairDiameter_nonneg (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b))
  refine ⟨fun a ↦ ?_, ?_⟩
  · split_ifs with hne
    · have hε := hf.2.2 (fun b ↦ T.vertex z (idx b)) hv_X (fun b ↦ u (idx b))
        (fun b ↦ hu (idx b)) θ hθ
      exact hε.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hdiam_nn (hrad_le a) hf.2.1) hf.1)
    · have hidx : ∀ b, idx b = idx a := fun b ↦ by
        by_contra hne_idx
        exact hne ⟨idx b, hnbr a b (Ne.symm hne_idx)⟩
      have hx_eq : ∑ b, θ b • T.vertex z (idx b) = T.vertex z (idx a) := by
        simp_rw [hidx]; rw [← Finset.sum_smul, hθ_sum, one_smul]
      have hu_eq : ∑ b, θ b • u (idx b) = u (idx a) := by
        simp_rw [hidx]; rw [← Finset.sum_smul, hθ_sum, one_smul]
      have hf_eq : ∑ b, θ b • f (T.vertex z (idx b)) (u (idx b)) =
          f (T.vertex z (idx a)) (u (idx a)) := by
        simp_rw [hidx]; rw [← Finset.sum_smul, hθ_sum, one_smul]
      rw [hx_eq, hu_eq, hf_eq, sub_self, norm_zero]
  · have hL_def := hL.2.2 (fun b ↦ T.vertex z (idx b)) hv_X (fun b ↦ u (idx b))
      (fun b ↦ hu (idx b)) θ hθ
    exact stageCost_le_of_simplex_defect hθ_nn hθ_sum (fun a ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdiam_nn (hrad_le a) (le_trans zero_le_one hL.2.1)) hL.1) (by linarith)

private theorem satisfies_clf_of_active_rad {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (rad : Fin v → ℝ)
    (hrad_le : ∀ (idx : Fin (n_x + 1) → Fin v),
      (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      ∀ a : Fin (n_x + 1),
        simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b)) ≤ rad (idx a))
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation
        (if (T.facetNbr i).Nonempty then γ * (rad i) ^ α else 0) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (rad i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  have hf' := hf; rw [hasSimplexJensenErrorBound_def] at hf'
  have hrad_nn : ∀ i, 0 ≤ rad i := fun i ↦
    (simplexPairDiameter_nonneg (fun _ : Fin (n_x + 1) ↦ T.vertex z i)
      (fun _ : Fin (n_x + 1) ↦ u i)).trans
      (hrad_le (fun _ ↦ i) (fun _ _ h ↦ (h rfl).elim) 0)
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ if (T.facetNbr i).Nonempty then γ * (rad i) ^ α else 0)
    (fun i ↦ by
      split_ifs
      · exact mul_nonneg hf'.1 (Real.rpow_nonneg (hrad_nn i) _)
      · exact le_rfl)
    (fun i ↦ σ * (rad i) ^ β) hvert fun idx θ hθ hnbr hv_in_X ↦ ?_
  exact active_simplex_jensen_and_defect_bound hf hL T z u hu rad idx θ hθ hnbr hv_in_X
    (hrad_le idx hnbr)

/-- **Corollary 1, Item 1 (1D)**: in 1D, any feasible tuple of
Eq. (18) yields $(M_{z^\star}, d^\star)$ satisfying Eq. (4). -/
theorem design_problem_satisfies_clf_1d {n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin 1 → ℝ) → (Fin n_u → ℝ) → (Fin 1 → ℝ)} {L : (Fin 1 → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin 1 → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin 1 → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate 1 f_1 f_2 v e) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ α σ β T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  have hf' := hf; rw [hasSimplexJensenErrorBound_def] at hf'
  have hL' := hL; rw [hasStageCostConcavityDefectBound_def] at hL'
  exact satisfies_clf_of_active_rad h𝕏 h𝕌 h𝕎_ne hf hL T hfeas.config_cone d u
    hfeas.input_in_inputSet (starRadius T z u)
    (simplexPairDiameter_le_starRadius_1d T z u)
    (design_problem_implies_active_vertex_dissipation h𝕎_comp hf'.2.1 hL'.2.1 T hfeas)

/-- **Corollary 1, Item 1 (general dimension)**: any feasible
tuple of Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$
yields $(M_{z^\star}, d^\star)$ satisfying Eq. (4). -/
theorem design_problem_satisfies_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  have hf' := hf; rw [hasSimplexJensenErrorBound_def] at hf'
  have hL' := hL; rw [hasStageCostConcavityDefectBound_def] at hL'
  exact satisfies_clf_of_active_rad h𝕏 h𝕌 h𝕎_ne hf hL T hfeas.config_cone d u
    hfeas.input_in_inputSet (facetDiameter T z u)
    (simplexPairDiameter_le_facetDiameter T z u)
    (design_problem_implies_active_facet_vertex_dissipation h𝕎_comp hf'.1 hf'.2.1 hL'.1 hL'.2.1
      T hfeas)

/-- **Corollary 1, Item 1 (shifted generalized CLF)**: if
$(M_{z^\star}, d^\star)$ satisfies the generalized CLF dissipation inequality
and $M_{z^\star}$ is bounded below by $c_0$ on its domain, then $M_{z^\star} - c_0$ is a
non-negative, convex, radially unbounded generalized CLF. -/
theorem design_problem_isGeneralizedCLF_shifted {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d c₀ : ℝ}
    (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    (hmin : ∀ x ∈ pwaDomain T.G₁ z, c₀ ≤ pwaVal T.G₂ T.h₂ z x) :
    IsGeneralizedCLF f L 𝕏 𝕌 𝕎
      (fun x ↦ pwaCLF T.G₁ T.G₂ T.h₂ z x + ((-c₀ : ℝ) : EReal)) d := by
  refine ⟨fun x ↦ ?_, ?_, ?_, hdiss.add_const (-c₀)⟩
  · by_cases hx : x ∈ pwaDomain T.G₁ z
    · rw [pwaCLF_of_mem hx, ← EReal.coe_add, EReal.coe_nonneg]; linarith [hmin x hx]
    · rw [pwaCLF_of_notMem hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-c₀))]; exact le_top
  · rw [isConvexEReal_def]; intro x y a b ha hb hab
    have hconv := pwaCLF_convex (G₁ := T.G₁) (G₂ := T.G₂) T.h₂_neg z
    rw [isConvexEReal_def] at hconv
    rw [ereal_coe_mul_add_coe ha _ (pwaCLF_ne_bot T.G₁ T.G₂ T.h₂ z x),
      ereal_coe_mul_add_coe hb _ (pwaCLF_ne_bot T.G₁ T.G₂ T.h₂ z y),
      ereal_add_coe_add_add_coe (ereal_coe_mul_ne_bot ha (pwaCLF_ne_bot T.G₁ T.G₂ T.h₂ z x))
        (ereal_coe_mul_ne_bot hb (pwaCLF_ne_bot T.G₁ T.G₂ T.h₂ z y)), ← add_mul, hab, one_mul]
    exact add_le_add_left (hconv x y a b ha hb hab) _
  · obtain ⟨B, hB⟩ := (T.isCompact_domain hz).isBounded.subset_closedBall 0
    rw [isRadiallyUnboundedEReal_def]; refine fun R ↦ ⟨max B 1, by positivity, fun x hx ↦ ?_⟩
    have hnot : x ∉ pwaDomain T.G₁ z := fun hmem ↦ by
      have hxB := Metric.mem_closedBall.mp (hB hmem); rw [dist_zero_right] at hxB
      linarith [le_max_left B 1]
    rw [pwaCLF_of_notMem hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-c₀))]
    exact EReal.coe_lt_top R

/-- **Corollary 1, Item 1 (generalized CLF from NLP feasibility)**:
any feasible tuple of Eq. (18) yields a shift $c_0 \in \mathbb{R}$ (the
global minimum of $M_{z^\star}$ on $\mathrm{dom}(M_{z^\star})$) such that
$M_{z^\star} - c_0$ is a generalized CLF. -/
theorem design_problem_isGeneralizedCLF {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap) :
    ∃ c₀ : ℝ, IsGeneralizedCLF f L 𝕏 𝕌 𝕎
      (fun x ↦ pwaCLF T.G₁ T.G₂ T.h₂ z x + ((-c₀ : ℝ) : EReal)) d := by
  obtain ⟨x_min, hx_min_dom, hx_min⟩ := T.pwaCLF_exists_min hfeas.config_cone
  refine ⟨pwaVal T.G₂ T.h₂ z x_min, design_problem_isGeneralizedCLF_shifted T hfeas.config_cone
    (design_problem_satisfies_clf h𝕏 h𝕌 h𝕎_comp h𝕎_ne hf hL T hfeas) fun x hx ↦ ?_⟩
  have hle := hx_min x; rwa [pwaCLF_of_mem hx_min_dom, pwaCLF_of_mem hx,
    EReal.coe_le_coe_iff] at hle

/-! ### Corollary 1, Item 2: Robust Control Invariance of `dom(M_z)` -/

/-- **Corollary 1, Item 2**: if $(M_{z^\star}, d^\star)$ satisfies
the CLF dissipation inequality and all vertices $V_i z^\star \in \mathbb{X}$,
then $\mathrm{dom}(M_{z^\star}) = \mathrm{cvx}(V_1 z^\star, \ldots, V_{\nv} z^\star)$ is a
robust control invariant set (`Dynamics.IsRobustControlInvariantSet`). -/
theorem design_problem_domain_robustControlInvariant {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d) :
    Dynamics.IsRobustControlInvariantSet
      (fun x u' w ↦ f x u' + w) 𝕏 𝕌 𝕎 (pwaDomain T.G₁ z) := by
  have hsub_X : pwaDomain T.G₁ z ⊆ 𝕏 :=
    T.domain_eq_convexHull hz ▸ convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv_X i) h𝕏
  refine ⟨hsub_X, fun x hx ↦ ?_⟩
  rw [satisfiesCLFDissipation_def] at hdiss
  have hstep := hdiss x; rw [bellmanStep_def, pwaCLF_of_mem hx, ← EReal.coe_add] at hstep
  obtain ⟨u', hu', hlt_w⟩ := by
    simpa only [iInf_lt_iff] using lt_of_le_of_lt hstep (EReal.coe_lt_top _)
  refine ⟨u', hu', fun w hw ↦ (pwaCLF_ne_top_iff T.G₁ T.G₂ T.h₂ z _).mp fun htop ↦ ?_⟩
  exact not_lt_of_ge (le_iSup₂_of_le w hw (by
    rw [indicatorEReal_of_mem (hsub_X hx), add_zero, htop, EReal.coe_add_top])) hlt_w

/-- **Corollary 1, Item 2 (from NLP feasibility)**: any feasible
tuple of Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$
renders $\mathrm{dom}(M_{z^\star})$ robust control invariant. -/
theorem design_problem_domain_robustControlInvariant_of_feasible {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2] {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap) :
    Dynamics.IsRobustControlInvariantSet
      (fun x u' w ↦ f x u' + w) 𝕏 𝕌 𝕎 (pwaDomain T.G₁ z) :=
  design_problem_domain_robustControlInvariant h𝕏 T hfeas.config_cone hfeas.vertex_in_stateSet
    (design_problem_satisfies_clf h𝕏 h𝕌 h𝕎_comp h𝕎_ne hf hL T hfeas)

/-! ### Corollary 1, Items 3 & 4: Closed-Loop Invariance and Pathwise Ergodic Bounds -/

private theorem activeFacet_feedback_step_dissipation_core {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌) (r_bound κ_bound : Fin v → ℝ)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (r_bound i) 𝕎,
      ((L (T.vertex z i) (u i) + κ_bound i : ℝ) : EReal) + indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z)
    (h_simplex : ∀ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) → (∑ a, θ a • T.vertex z (idx a)) = x →
      μ x = ∑ a, θ a • u (idx a) → (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      (∀ a, ‖(∑ b, θ b • f (T.vertex z (idx b)) (u (idx b))) - f x (μ x)‖ ≤ r_bound (idx a)) ∧
        L x (μ x) ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a)))
    {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  obtain ⟨idx, θ, hθ, hsum_x, hμ_eq, haff_M, hnbr⟩ := hμ_facet x hx
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  refine ⟨hμ_eq ▸ h𝕌.sum_mem (fun a _ ↦ hθ_nn a) hθ_sum (fun a _ ↦ hu (idx a)), ?_⟩
  obtain ⟨hε_bound, hL_bound⟩ := h_simplex idx θ hθ hsum_x hμ_eq hnbr
  let ε_j : Fin n_x → ℝ := (∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) - f x (μ x)
  have h_inner_le : ∀ a : Fin (n_x + 1),
      ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_j + w)) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal) := fun a ↦ by
    have hle := (le_iSup₂_of_le (-ε_j + w) (mem_disturbanceInflation_iff.mpr
      ⟨-ε_j, by rw [norm_neg]; exact hε_bound a, w, hw, rfl⟩) le_rfl).trans (hvert (idx a))
    rwa [indicatorEReal_of_mem (hv_X (idx a)), add_zero] at hle
  have h_comb_f : ∑ a : Fin (n_x + 1),
      θ a • (f (T.vertex z (idx a)) (u (idx a)) + (-ε_j + w)) = f x (μ x) + w := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
    dsimp [ε_j]; abel
  have h_jensen_M : pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤ ∑ a : Fin (n_x + 1), (θ a : EReal) *
      pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_j + w)) :=
    h_comb_f ▸ (pwaCLF_convex T.h₂_neg z).map_sum_le Finset.univ θ _ (fun a _ ↦ hθ_nn a) hθ_sum
  have hL_er : ((L x (μ x) : ℝ) : EReal) ≤ ∑ a : Fin (n_x + 1), (θ a : EReal) *
      ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) := by
    simp_rw [← EReal.coe_mul, ereal_sum_coe, EReal.coe_le_coe_iff]; exact hL_bound
  have h_rhs_eq : ∑ a : Fin (n_x + 1), (θ a : EReal) *
      (pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal)) =
      pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
    simp_rw [show ∀ a : Fin (n_x + 1), (θ a : EReal) *
      (pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal)) =
        (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + ((θ a * d : ℝ) : EReal)
      from fun a ↦ by
        rw [pwaCLF_of_mem (T.vertex_mem_domain hz (idx a)).1, ← EReal.coe_add, ← EReal.coe_mul,
          ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring,
      Finset.sum_add_distrib, ereal_sum_coe, ← Finset.sum_mul, hθ_sum, one_mul, haff_M]
  refine (add_le_add hL_er h_jensen_M).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦
    (EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (hθ_nn a)) (EReal.coe_ne_top _) _ _).symm]
  exact (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (h_inner_le a) (EReal.coe_nonneg.mpr (hθ_nn a))).trans_eq h_rhs_eq

/-- Single-step Lyapunov dissipation along a simplicial active-facet feedback law
$\mu(x) = \sum_{a=1}^{n_{\mathrm{x}}+1} \theta_a(x) u_{\mathrm{idx}_a(x)}^\star$. -/
theorem activeFacet_feedback_step_dissipation {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {𝕎 : Set (Fin n_x → ℝ)}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * (facetDiameter T z u i) ^ α) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (facetDiameter T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  rw [hasSimplexJensenErrorBound_def] at hf; rw [hasStageCostConcavityDefectBound_def] at hL
  refine activeFacet_feedback_step_dissipation_core h𝕌 T hz hv_X hu
    (fun i ↦ γ * (facetDiameter T z u i) ^ α) (fun i ↦ σ * (facetDiameter T z u i) ^ β)
    hvert hμ_facet hx (fun idx θ hθ hsum_x hμ_eq hnbr ↦ ?_) hw
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let diam_N : ℝ := simplexPairDiameter (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hdiam_le : ∀ a : Fin (n_x + 1), diam_N ≤ facetDiameter T z u (idx a) :=
    simplexPairDiameter_le_facetDiameter T z u idx hnbr
  have hdiam_nn := simplexPairDiameter_nonneg (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hε := hf.2.2 (fun a ↦ T.vertex z (idx a)) (fun a ↦ hv_X (idx a))
    (fun a ↦ u (idx a)) (fun a ↦ hu (idx a)) θ hθ
  have hL_def := hL.2.2 (fun a ↦ T.vertex z (idx a)) (fun a ↦ hv_X (idx a))
    (fun a ↦ u (idx a)) (fun a ↦ hu (idx a)) θ hθ
  rw [hsum_x, ← hμ_eq] at hε hL_def
  exact ⟨fun a ↦ hε.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdiam_nn (hdiam_le a) hf.2.1) hf.1),
    stageCost_le_of_simplex_defect hθ_nn hθ_sum (fun a ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hdiam_nn (hdiam_le a) (le_trans zero_le_one hL.2.1)) hL.1) (by linarith)⟩

/-- Closed-loop positive invariance, state/input feasibility, and finite-horizon cumulative stage
cost bound along a feedback law $\mu$ on $\mathrm{dom}(M_z)$ (Corollary 1 items
3–4). -/
@[expose] def IsActiveFacetFeedbackInvariant {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ) (d : ℝ)
    (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) : Prop :=
  Dynamics.IsRobustPositiveInvariantSet (sys.closedLoopStep μ) sys.𝕏 sys.𝕎 (pwaDomain T.G₁ z) ∧
  ∀ {x₀ : Fin n_x → ℝ}, x₀ ∈ pwaDomain T.G₁ z → ∀ {w : ℕ → Fin n_x → ℝ}, (∀ k, w k ∈ sys.𝕎) →
    (∀ k : ℕ, sys.closedLoopTraj μ x₀ w k ∈ pwaDomain T.G₁ z ∧
      sys.closedLoopTraj μ x₀ w k ∈ sys.𝕏 ∧ μ (sys.closedLoopTraj μ x₀ w k) ∈ sys.𝕌) ∧
    (∀ k : ℕ, ∑ t ∈ Finset.range k,
      L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t)) ≤
        (pwaCLF T.G₁ T.G₂ T.h₂ z x₀).toReal -
          (pwaCLF T.G₁ T.G₂ T.h₂ z (sys.closedLoopTraj μ x₀ w k)).toReal + (k : ℝ) * d)

theorem isActiveFacetFeedbackInvariant_iff {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ) (d : ℝ)
    (μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)) :
    IsActiveFacetFeedbackInvariant sys L T z d μ ↔
      Dynamics.IsRobustPositiveInvariantSet (sys.closedLoopStep μ) sys.𝕏 sys.𝕎 (pwaDomain T.G₁ z) ∧
      ∀ {x₀ : Fin n_x → ℝ}, x₀ ∈ pwaDomain T.G₁ z → ∀ {w : ℕ → Fin n_x → ℝ}, (∀ k, w k ∈ sys.𝕎) →
        (∀ k : ℕ, sys.closedLoopTraj μ x₀ w k ∈ pwaDomain T.G₁ z ∧
          sys.closedLoopTraj μ x₀ w k ∈ sys.𝕏 ∧ μ (sys.closedLoopTraj μ x₀ w k) ∈ sys.𝕌) ∧
        (∀ k : ℕ, ∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t)) ≤
            (pwaCLF T.G₁ T.G₂ T.h₂ z x₀).toReal -
              (pwaCLF T.G₁ T.G₂ T.h₂ z (sys.closedLoopTraj μ x₀ w k)).toReal + (k : ℝ) * d) :=
  by rfl

/-- Closed-loop robust positive invariance and pathwise cumulative stage-cost bound on
`pwaDomain T.G₁ z` from single-step feasibility and CLF dissipation. -/
theorem activeFacet_invariance_of_step {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ sys.𝕏) {d : ℝ}
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hstep : ∀ ⦃x : Fin n_x → ℝ⦄, x ∈ pwaDomain T.G₁ z → ∀ ⦃w : Fin n_x → ℝ⦄, w ∈ sys.𝕎 →
      μ x ∈ sys.𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (sys.f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal)) :
    IsActiveFacetFeedbackInvariant sys L T z d μ := by
  have hsub_X : pwaDomain T.G₁ z ⊆ sys.𝕏 :=
    T.domain_eq_convexHull hz ▸ convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv_X i) sys.convex_𝕏
  have hstep_all : ∀ x ∈ pwaDomain T.G₁ z, ∀ w ∈ sys.𝕎,
      sys.closedLoopStep μ x w ∈ pwaDomain T.G₁ z ∧
      L x (μ x) + (pwaCLF T.G₁ T.G₂ T.h₂ z (sys.closedLoopStep μ x w)).toReal ≤
        (pwaCLF T.G₁ T.G₂ T.h₂ z x).toReal + d := fun x hx w hw ↦ by
    obtain ⟨_, hdiss_step⟩ := hstep hx hw
    have hnext_mem : sys.closedLoopStep μ x w ∈ pwaDomain T.G₁ z :=
      (pwaCLF_ne_top_iff T.G₁ T.G₂ T.h₂ z _).mp fun htop ↦ by
        rw [DisturbedControlSystem.closedLoopStep_def] at htop
        rw [htop, EReal.coe_add_top, pwaCLF_of_mem hx, ← EReal.coe_add] at hdiss_step
        exact not_lt_of_ge hdiss_step (EReal.coe_lt_top _)
    refine ⟨hnext_mem, ?_⟩; rw [DisturbedControlSystem.closedLoopStep_def] at hnext_mem ⊢
    rw [pwaCLF_of_mem hx, pwaCLF_of_mem hnext_mem, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hdiss_step
    simpa [pwaCLF_of_mem hx, pwaCLF_of_mem hnext_mem] using hdiss_step
  have hinv : Dynamics.IsRobustPositiveInvariantSet
      (sys.closedLoopStep μ) sys.𝕏 sys.𝕎 (pwaDomain T.G₁ z) :=
    ⟨hsub_X, fun x hx w hw ↦ (hstep_all x hx w hw).1⟩
  refine ⟨hinv, fun {x₀} hx₀ {w} hw ↦ ⟨sys.closedLoopTraj_feasible hinv
    (fun x hx ↦ (hstep hx sys.nonempty_𝕎.some_mem).1) hx₀ hw, fun k ↦ ?_⟩⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, sys.closedLoopTraj_succ]
    have hstep_k := (hstep_all _ (sys.closedLoopTraj_feasible hinv
      (fun x hx ↦ (hstep hx sys.nonempty_𝕎.some_mem).1) hx₀ hw k).1 (w k) (hw k)).2
    rw [DisturbedControlSystem.closedLoopStep_def] at hstep_k
    have hcast : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by push_cast; ring
    linarith

private theorem IsActiveFacetFeedbackInvariant.ergodic_div_limsup_le
    {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {sys : DisturbedControlSystem n_x n_u} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d : ℝ} {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hinv : IsActiveFacetFeedbackInvariant sys L T z d μ)
    {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ pwaDomain T.G₁ z)
    {w : ℕ → Fin n_x → ℝ} (hw : ∀ k, w k ∈ sys.𝕎)
    {den : ℕ → ℝ} (hden : ∀ k : ℕ, (k : ℝ) ≤ den k) (hden_nn : ∀ k : ℕ, 0 ≤ den k) :
    Filter.limsup (fun k : ℕ ↦
      (∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / den k)
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / den k)
        atTop (nhds 0)) := by
  cases v with
  | zero =>
    rw [T.domain_eq_convexHull hz, Set.range_eq_empty, convexHull_empty] at hx₀
    exact hx₀.elim
  | succ v' =>
    have hne : NeZero (v' + 1) := ⟨Nat.succ_ne_zero v'⟩
    obtain ⟨x_min, hx_min_dom, hx_min⟩ := T.pwaCLF_exists_min hz
    obtain ⟨htraj_feas, htraj_sum⟩ := hinv.2 hx₀ hw
    let S : ℕ → ℝ := fun k ↦
      ∑ t ∈ Finset.range k, L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))
    let C : ℝ :=
      (pwaCLF T.G₁ T.G₂ T.h₂ z x₀).toReal - (pwaCLF T.G₁ T.G₂ T.h₂ z x_min).toReal
    have hS_nn : ∀ k : ℕ, 0 ≤ S k := fun k ↦
      Finset.sum_nonneg fun t _ ↦ hL_nonneg _ (htraj_feas t).2.1 _ (htraj_feas t).2.2
    have hnonneg : ∀ k : ℕ, 0 ≤ S k / den k := fun k ↦ div_nonneg (hS_nn k) (hden_nn k)
    have hev_le : ∀ᶠ k : ℕ in atTop, S k / den k ≤ d + C / (k : ℝ) := by
      refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_
      have hmin_le : (pwaCLF T.G₁ T.G₂ T.h₂ z x_min).toReal ≤
          (pwaCLF T.G₁ T.G₂ T.h₂ z (sys.closedLoopTraj μ x₀ w k)).toReal := by
        have h1 := hx_min (sys.closedLoopTraj μ x₀ w k)
        rw [pwaCLF_of_mem hx_min_dom, pwaCLF_of_mem (htraj_feas k).1,
          EReal.coe_le_coe_iff] at h1
        rw [pwaCLF_of_mem hx_min_dom, pwaCLF_of_mem (htraj_feas k).1]
        exact h1
      have hsum_le : S k ≤ C + (k : ℝ) * d := by linarith [htraj_sum k]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
      refine (div_le_div_of_nonneg_left (hS_nn k) hk_pos (hden k)).trans ?_
      rw [div_le_iff₀ hk_pos]
      exact hsum_le.trans_eq (by field_simp [ne_of_gt hk_pos]; ring)
    have hub_tendsto : Tendsto (fun k : ℕ ↦ d + C / (k : ℝ)) atTop (nhds d) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun k : ℕ ↦ C / (k : ℝ)) atTop (nhds 0))
    have h_bdd_below : IsCoboundedUnder (· ≤ ·) atTop (fun k : ℕ ↦ S k / den k) :=
      ⟨0, fun b (hb : ∀ᶠ k : ℕ in atTop, _) ↦ by
        obtain ⟨k, hkb⟩ := hb.exists; exact (hnonneg k).trans hkb⟩
    refine ⟨(limsup_le_limsup hev_le h_bdd_below hub_tendsto.isBoundedUnder_le).trans_eq
      hub_tendsto.limsup_eq, fun hd ↦ ?_⟩
    have h0_le_d : 0 ≤ d := le_of_tendsto_of_tendsto tendsto_const_nhds hub_tendsto
      ((Eventually.of_forall hnonneg).mp (hev_le.mono fun k h1 h2 ↦ h2.trans h1))
    have hd_eq : d = 0 := le_antisymm hd h0_le_d
    rw [hd_eq] at hub_tendsto hev_le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto
      (Eventually.of_forall hnonneg) hev_le

/-- Closed-loop trajectory ergodic performance upper bound (Corollary 1 item 4):
for any active-facet feedback law $\mu$, initial state $x_0 \in \mathrm{dom}(M_{z^\star})$, and
disturbance sequence $w \in \mathbb{W}^{\mathbb{N}}$, the closed-loop average stage cost satisfies
$\limsup_{k \to \infty} \frac{1}{k} \sum_{t=0}^{k-1} L(x_t, \mu(x_t)) \le d^\star$ (and
converges to `0` when $d^\star \le 0$). -/
theorem IsActiveFacetFeedbackInvariant.ergodic_limsup_le {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {sys : DisturbedControlSystem n_x n_u} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d : ℝ} {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hinv : IsActiveFacetFeedbackInvariant sys L T z d μ)
    {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ pwaDomain T.G₁ z)
    {w : ℕ → Fin n_x → ℝ} (hw : ∀ k, w k ∈ sys.𝕎) :
    Filter.limsup (fun k : ℕ ↦
      (∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
        atTop (nhds 0)) :=
  hinv.ergodic_div_limsup_le hL_nonneg T hz hx₀ hw (fun _ ↦ le_rfl) Nat.cast_nonneg

/-- Closed-loop $(k+1)$-normalized ergodic performance upper bound (`v2`
Corollary 1 item 4):
$\limsup_{k \to \infty} \frac{1}{k+1} \sum_{t=0}^{k-1} L(x_t, \mu(x_t)) \le d^\star$ (and
converges to `0` when $d^\star \le 0$). -/
theorem IsActiveFacetFeedbackInvariant.ergodic_succ_limsup_le
    {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {sys : DisturbedControlSystem n_x n_u} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d : ℝ} {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hinv : IsActiveFacetFeedbackInvariant sys L T z d μ)
    {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ pwaDomain T.G₁ z)
    {w : ℕ → Fin n_x → ℝ} (hw : ∀ k, w k ∈ sys.𝕎) :
    Filter.limsup (fun k : ℕ ↦
      (∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / ((k : ℝ) + 1))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / ((k : ℝ) + 1))
        atTop (nhds 0)) :=
  hinv.ergodic_div_limsup_le hL_nonneg T hz hx₀ hw
    (fun _ ↦ le_add_of_nonneg_right zero_le_one) (fun _ ↦ by positivity)

private theorem activeFacet_step_of_active_rad {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {𝕎 : Set (Fin n_x → ℝ)}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌) (rad : Fin v → ℝ)
    (hrad_le : ∀ (idx : Fin (n_x + 1) → Fin v),
      (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      ∀ a : Fin (n_x + 1),
        simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b)) ≤ rad (idx a))
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation
        (if (T.facetNbr i).Nonempty then γ * (rad i) ^ α else 0) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (rad i) ^ β : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  refine activeFacet_feedback_step_dissipation_core h𝕌 T hz hv_X hu
    (fun i ↦ if (T.facetNbr i).Nonempty then γ * (rad i) ^ α else 0)
    (fun i ↦ σ * (rad i) ^ β)
    hvert hμ_facet hx (fun idx θ hθ hsum_x hμ_eq hnbr ↦ ?_) hw
  rw [hμ_eq, ← hsum_x]
  exact active_simplex_jensen_and_defect_bound hf hL T z u hu rad idx θ hθ hnbr
    (fun a ↦ hv_X (idx a)) (hrad_le idx hnbr)

private theorem activeFacet_step_of_feasible {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
      (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ sys.𝕎) :
    μ x ∈ sys.𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (sys.f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  have hf' := hf; rw [hasSimplexJensenErrorBound_def] at hf'
  have hL' := hL; rw [hasStageCostConcavityDefectBound_def] at hL'
  exact activeFacet_step_of_active_rad sys.convex_𝕌 hf hL T hfeas.config_cone
    hfeas.vertex_in_stateSet hfeas.input_in_inputSet (facetDiameter T z u)
    (simplexPairDiameter_le_facetDiameter T z u)
    (design_problem_implies_active_facet_vertex_dissipation sys.isCompact_𝕎 hf'.1 hf'.2.1
      hL'.1 hL'.2.1 T hfeas)
    hμ_facet hx hw

/-- **Corollary 1, Items 3 & 4 (closed-loop invariance and pathwise ergodic bound)**: for any
simplicial active-facet feedback law
$\mu$, $\mathrm{dom}(M_{z^\star})$ is robust positive invariant, every closed-loop trajectory
starting in $\mathrm{dom}(M_{z^\star})$ satisfies $x_k \in \mathrm{dom}(M_{z^\star}) \subseteq
\mathbb{X}$ and $\mu(x_k) \in \mathbb{U}$, and its cumulative stage cost obeys
$\sum_{t=0}^{k-1} L(x_t, \mu(x_t)) \le M_{z^\star}(x_0) - M_{z^\star}(x_k) + k d^\star$. -/
theorem design_problem_activeFacet_feedback_invariant {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ sys.𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ sys.𝕌)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * (facetDiameter T z u i) ^ α) sys.𝕎,
      ((L (T.vertex z i) (u i) + σ * (facetDiameter T z u i) ^ β : ℝ) : EReal) +
        indicatorEReal sys.𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (sys.f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)}
    (hμ_facet : ∀ x ∈ pwaDomain T.G₁ z,
      ∃ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
        θ ∈ UnitSimplex (n_x + 1) ∧ (∑ a, θ a • T.vertex z (idx a)) = x ∧
        μ x = ∑ a, θ a • u (idx a) ∧
        pwaCLF T.G₁ T.G₂ T.h₂ z x =
          ∑ a, (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) ∧
        ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    Dynamics.IsRobustPositiveInvariantSet
      (sys.closedLoopStep μ) sys.𝕏 sys.𝕎 (pwaDomain T.G₁ z) ∧
    ∀ {x₀ : Fin n_x → ℝ}, x₀ ∈ pwaDomain T.G₁ z → ∀ {w : ℕ → Fin n_x → ℝ}, (∀ k, w k ∈ sys.𝕎) →
      (∀ k : ℕ, sys.closedLoopTraj μ x₀ w k ∈ pwaDomain T.G₁ z ∧
        sys.closedLoopTraj μ x₀ w k ∈ sys.𝕏 ∧ μ (sys.closedLoopTraj μ x₀ w k) ∈ sys.𝕌) ∧
      (∀ k : ℕ, ∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t)) ≤
          (pwaCLF T.G₁ T.G₂ T.h₂ z x₀).toReal -
            (pwaCLF T.G₁ T.G₂ T.h₂ z (sys.closedLoopTraj μ x₀ w k)).toReal + (k : ℝ) * d) :=
  activeFacet_invariance_of_step sys T hz hv_X fun _ hx _ hw ↦
    activeFacet_feedback_step_dissipation sys.convex_𝕌 hf hL T hz hv_X hu hvert hμ_facet hx hw

/-- **Corollary 1, Items 3 & 4 (from NLP feasibility, arbitrary active-facet feedback)**: for
any feasible tuple of
Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$ and any
simplicial active-facet feedback $\mu$, $\mathrm{dom}(M_{z^\star})$ is robust positive invariant
and satisfies the closed-loop trajectory and cumulative stage-cost bounds. -/
theorem design_problem_activeFacet_feedback_invariant_of_feasible
    {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
      (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ) :
    IsActiveFacetFeedbackInvariant sys L T z d μ :=
  activeFacet_invariance_of_step sys T hfeas.config_cone hfeas.vertex_in_stateSet
    fun _ hx _ hw ↦ activeFacet_step_of_feasible sys hf hL T hfeas hμ_facet hx hw

/-- **Corollary 1, Items 3 & 4 (canonical simplicial active-facet feedback)**: for any feasible
tuple of
Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$, the
canonical feedback `simplicialActiveFacetFeedback T hfeas.config_cone u` renders
$\mathrm{dom}(M_{z^\star})$ robust positive invariant and satisfies all state, input, and
pathwise stage-cost bounds. -/
theorem design_problem_simplicialFeedback_invariant {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
      (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap) :
    IsActiveFacetFeedbackInvariant sys L T z d
      (simplicialActiveFacetFeedback T hfeas.config_cone u) :=
  design_problem_activeFacet_feedback_invariant_of_feasible sys hf hL T hfeas
    (simplicialActiveFacetFeedback_spec T hfeas.config_cone u)

/-! ### Corollary 1, Items 4 & 5: Ergodic Performance, Classical CLF, and Bundled Corollary 1 -/

private theorem exists_nonneg_shifted_pwaCLF {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d : ℝ}
    (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    ∃ M' : (Fin n_x → ℝ) → EReal,
      (∀ y, 0 ≤ M' y) ∧ SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 M' d ∧ M' x ≠ ⊤ := by
  cases v with
  | zero =>
    rw [T.domain_eq_convexHull hz, Set.range_eq_empty, convexHull_empty] at hx; exact hx.elim
  | succ v' =>
    have hne : NeZero (v' + 1) := ⟨Nat.succ_ne_zero v'⟩
    obtain ⟨x_min, hx_min_dom, hx_min⟩ := T.pwaCLF_exists_min hz
    let c₀ : ℝ := pwaVal T.G₂ T.h₂ z x_min
    refine ⟨fun y ↦ pwaCLF T.G₁ T.G₂ T.h₂ z y + ((-c₀ : ℝ) : EReal), fun y ↦ ?_,
      hdiss.add_const (-c₀), by simp [pwaCLF_of_mem hx]⟩
    by_cases hy : y ∈ pwaDomain T.G₁ z
    · have hle := hx_min y
      rw [pwaCLF_of_mem hx_min_dom, pwaCLF_of_mem hy, EReal.coe_le_coe_iff] at hle
      simp only [pwaCLF_of_mem hy, ← EReal.coe_add, EReal.coe_nonneg]; linarith
    · simp only [pwaCLF_of_notMem hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot (-c₀))]
      exact le_top

private theorem ergodic_bound_of_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL_nonneg : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎_ne : 𝕎.Nonempty)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) {d : ℝ}
    (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop ≤ d ∧
      (d ≤ 0 →
        Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop (nhds 0)) := by
  obtain ⟨M', hM'_nn, hM'_diss, hM'x⟩ := exists_nonneg_shifted_pwaCLF T hz hdiss hx
  exact ⟨limsup_ergodic_le hL_nonneg h𝕎_ne hM'_nn hM'_diss hM'x,
    fun hd ↦ (tendsto_ergodic_zero_of_le_zero hL_nonneg h𝕎_ne hM'_nn hd hM'_diss hM'x).1⟩

/-- **Corollary 1, Item 4**: if $(M_{z^\star}, d^\star)$ satisfies
Eq. (4) with $M_{z^\star} \ge 0$, then $d^\star$ upper-bounds the ergodic performance
$\limsup_{k \to \infty} J_k(x)/k \le d^\star$ for every $x \in \mathrm{dom}(M_{z^\star})$
(and $\lim_{k \to \infty} J_k(x)/k = 0 \le d^\star$ when $d^\star \le 0$). -/
theorem design_problem_ergodic_bound {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hM_nonneg : ∀ x, 0 ≤ pwaCLF T.G₁ T.G₂ T.h₂ z x)
    {d : ℝ} (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop ≤ d ∧
      (d ≤ 0 →
        Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop (nhds 0)) := by
  have hMx : pwaCLF T.G₁ T.G₂ T.h₂ z x ≠ ⊤ := (pwaCLF_ne_top_iff _ _ _ _ _).mpr hx
  exact ⟨limsup_ergodic_le hL h𝕎 hM_nonneg hdiss hMx,
    fun hd ↦ (tendsto_ergodic_zero_of_le_zero hL h𝕎 hM_nonneg hd hdiss hMx).1⟩

/-- **Corollary 1, Item 4 (from NLP feasibility)**: any feasible
tuple of Eq. (18) with rescaled constants $2^\alpha \gamma, 2^\beta \sigma$
and $L \ge 0$ guarantees $\limsup_{k \to \infty} J_k(x)/k \le d^\star$ for every
$x \in \mathrm{dom}(M_{z^\star})$ (and convergence to `0` when $d^\star \le 0$). -/
theorem design_problem_ergodic_bound_of_feasible {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty)
    (hL_nonneg : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop ≤ d ∧
      (d ≤ 0 →
        Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / (k : ℝ)) atTop (nhds 0)) :=
  ergodic_bound_of_clf hL_nonneg h𝕎_ne T hfeas.config_cone
    (design_problem_satisfies_clf h𝕏 h𝕌 h𝕎_comp h𝕎_ne hf hL T hfeas) hx

/-- **Corollary 1, Item 4 (`v2` `(k + 1)` normalization)**: if
$M_{z^\star} \ge 0$, then $\limsup_{k \to \infty} J_k(x)/(k+1) \le d^\star$ on
$\mathrm{dom}(M_{z^\star})$ (and converges to `0` when $d^\star \le 0$). -/
theorem design_problem_ergodic_succ_bound {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (hL : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) (h𝕎 : 𝕎.Nonempty)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hM_nonneg : ∀ x, 0 ≤ pwaCLF T.G₁ T.G₂ T.h₂ z x)
    {d : ℝ} (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1))
        atTop (nhds 0)) := by
  have hMx : pwaCLF T.G₁ T.G₂ T.h₂ z x ≠ ⊤ := (pwaCLF_ne_top_iff _ _ _ _ _).mpr hx
  exact ⟨limsup_ergodic_succ_le hL h𝕎 hM_nonneg hdiss hMx,
    fun hd ↦ (tendsto_ergodic_succ_zero_of_le_zero hL h𝕎 hM_nonneg hd hdiss hMx).1⟩

/-- **Corollary 1, Item 4 (`v2` `(k + 1)` normalization, from NLP feasibility)**: NLP
feasibility yields $\limsup_{k \to \infty} J_k(x)/(k+1) \le
d^\star$ on $\mathrm{dom}(M_{z^\star})$ (and convergence to `0` when $d^\star \le 0$). -/
theorem design_problem_ergodic_succ_bound_of_feasible {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty)
    (hL_nonneg : ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, 0 ≤ L x u) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦ (bellmanValue f L 𝕏 𝕌 𝕎 k x).toReal / ((k : ℝ) + 1))
        atTop (nhds 0)) := by
  obtain ⟨M', hM'_nn, hM'_diss, hM'x⟩ := exists_nonneg_shifted_pwaCLF T hfeas.config_cone
    (design_problem_satisfies_clf h𝕏 h𝕌 h𝕎_comp h𝕎_ne hf hL T hfeas) hx
  exact ⟨limsup_ergodic_succ_le hL_nonneg h𝕎_ne hM'_nn hM'_diss hM'x,
    fun hd ↦ (tendsto_ergodic_succ_zero_of_le_zero hL_nonneg h𝕎_ne hM'_nn hd hM'_diss hM'x).1⟩

/-- **Corollary 1, Item 5**: if $d^\star \le 0$, then $M_{z^\star}$
satisfies the classical robust CLF dissipation inequality (`d = 0`). -/
theorem design_problem_classical_clf_of_nonpos {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ} {d : ℝ}
    (hd : d ≤ 0) (hdiss : SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) 0 := by
  rw [satisfiesCLFDissipation_def] at hdiss ⊢
  exact fun x ↦ (hdiss x).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hd) _)

/-- **Corollary 1, Item 5 (from NLP feasibility)**: if
$d^\star \le 0$, then $M_{z^\star}$ satisfies the classical robust CLF dissipation inequality
(`d = 0`). -/
theorem design_problem_classical_clf_of_feasible {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty)
    {γ α σ β : ℝ} (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap)
    (hd : d ≤ 0) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) 0 :=
  design_problem_classical_clf_of_nonpos T hd
    (design_problem_satisfies_clf h𝕏 h𝕌 h𝕎_comp h𝕎_ne hf hL T hfeas)

/-- Bundled conclusion uniting Items 1–5 of Corollary 1 for a polyhedral template `T` and
decision data `(d, u, z)`. -/
@[expose] def SatisfiesDesignCorollary1 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) : Prop :=
  let μ := simplicialActiveFacetFeedback T hz u
  SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
  (∃ c₀ : ℝ, IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎
    (fun x ↦ pwaCLF T.G₁ T.G₂ T.h₂ z x + ((-c₀ : ℝ) : EReal)) d) ∧
  (pwaDomain T.G₁ z = convexHull ℝ (Set.range (T.vertex z)) ∧
    Dynamics.IsRobustControlInvariantSet
      (fun x u' w ↦ sys.f x u' + w) sys.𝕏 sys.𝕌 sys.𝕎 (pwaDomain T.G₁ z)) ∧
  IsActiveFacetFeedbackInvariant sys L T z d μ ∧
  (∀ x ∈ pwaDomain T.G₁ z,
    Filter.limsup (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / (k : ℝ))
      atTop ≤ d ∧ (d ≤ 0 → Tendsto
        (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / (k : ℝ))
        atTop (nhds 0))) ∧
  (d ≤ 0 → SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) 0) ∧
  (∀ {x₀ : Fin n_x → ℝ}, x₀ ∈ pwaDomain T.G₁ z → ∀ {w : ℕ → Fin n_x → ℝ}, (∀ k, w k ∈ sys.𝕎) →
    Filter.limsup (fun k : ℕ ↦
      (∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
        atTop (nhds 0)))

theorem satisfiesDesignCorollary1_iff {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (sys : DisturbedControlSystem n_x n_u) (L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) :
    SatisfiesDesignCorollary1 sys L T hz d u ↔
      let μ := simplicialActiveFacetFeedback T hz u
      SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
      (∃ c₀ : ℝ, IsGeneralizedCLF sys.f L sys.𝕏 sys.𝕌 sys.𝕎
        (fun x ↦ pwaCLF T.G₁ T.G₂ T.h₂ z x + ((-c₀ : ℝ) : EReal)) d) ∧
      (pwaDomain T.G₁ z = convexHull ℝ (Set.range (T.vertex z)) ∧
        Dynamics.IsRobustControlInvariantSet
          (fun x u' w ↦ sys.f x u' + w) sys.𝕏 sys.𝕌 sys.𝕎 (pwaDomain T.G₁ z)) ∧
      IsActiveFacetFeedbackInvariant sys L T z d μ ∧
      (∀ x ∈ pwaDomain T.G₁ z,
        Filter.limsup (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / (k : ℝ))
          atTop ≤ d ∧ (d ≤ 0 → Tendsto
            (fun k : ℕ ↦ (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / (k : ℝ))
            atTop (nhds 0))) ∧
      (d ≤ 0 → SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) 0) ∧
      (∀ {x₀ : Fin n_x → ℝ}, x₀ ∈ pwaDomain T.G₁ z →
        ∀ {w : ℕ → Fin n_x → ℝ}, (∀ k, w k ∈ sys.𝕎) →
        Filter.limsup (fun k : ℕ ↦
          (∑ t ∈ Finset.range k,
            L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
          atTop ≤ d ∧
          (d ≤ 0 → Tendsto (fun k : ℕ ↦
            (∑ t ∈ Finset.range k,
              L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / (k : ℝ))
            atTop (nhds 0))) :=
  Iff.rfl

/-- Optimal-value $(k+1)$-normalized ergodic performance bound (`v2` Corollary 1)
deduced from `SatisfiesDesignCorollary1`. -/
theorem SatisfiesDesignCorollary1.ergodic_succ_bound {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {sys : DisturbedControlSystem n_x n_u} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {z : Fin (f_1 + f_2) → ℝ}
    {hz : ∀ r, (T.E *ᵥ z) r ≤ 0} {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    (hcor : SatisfiesDesignCorollary1 sys L T hz d u)
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) :
    Filter.limsup (fun k : ℕ ↦
      (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / ((k : ℝ) + 1)) atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (bellmanValue sys.f L sys.𝕏 sys.𝕌 sys.𝕎 k x).toReal / ((k : ℝ) + 1))
        atTop (nhds 0)) := by
  obtain ⟨M', hM'_nn, hM'_diss, hM'x⟩ := exists_nonneg_shifted_pwaCLF T hz hcor.1 hx
  exact ⟨limsup_ergodic_succ_le hL_nonneg sys.nonempty_𝕎 hM'_nn hM'_diss hM'x,
    fun hd ↦ (tendsto_ergodic_succ_zero_of_le_zero hL_nonneg sys.nonempty_𝕎 hM'_nn hd
      hM'_diss hM'x).1⟩

/-- Closed-loop $(k+1)$-normalized ergodic performance bound (`v2` Corollary 1
item 4) deduced from `SatisfiesDesignCorollary1`. -/
theorem SatisfiesDesignCorollary1.closedLoop_ergodic_succ_bound
    {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {sys : DisturbedControlSystem n_x n_u} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e} {z : Fin (f_1 + f_2) → ℝ}
    {hz : ∀ r, (T.E *ᵥ z) r ≤ 0} {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    (hcor : SatisfiesDesignCorollary1 sys L T hz d u)
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ pwaDomain T.G₁ z)
    {w : ℕ → Fin n_x → ℝ} (hw : ∀ k, w k ∈ sys.𝕎) :
    let μ := simplicialActiveFacetFeedback T hz u
    Filter.limsup (fun k : ℕ ↦
      (∑ t ∈ Finset.range k,
        L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / ((k : ℝ) + 1))
      atTop ≤ d ∧
      (d ≤ 0 → Tendsto (fun k : ℕ ↦
        (∑ t ∈ Finset.range k,
          L (sys.closedLoopTraj μ x₀ w t) (μ (sys.closedLoopTraj μ x₀ w t))) / ((k : ℝ) + 1))
        atTop (nhds 0)) :=
  hcor.2.2.2.1.ergodic_succ_limsup_le hL_nonneg T hz hx₀ hw

/-- Bundled Corollary 1 (`SatisfiesDesignCorollary1`) from global CLF dissipation and single-step
dissipation along `simplicialActiveFacetFeedback`. -/
theorem corollary1_of_clf_and_step {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ sys.𝕏) {d : ℝ}
    (u : Fin v → (Fin n_u → ℝ))
    (hdiss : SatisfiesCLFDissipation sys.f L sys.𝕏 sys.𝕌 sys.𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d)
    (hstep : ∀ ⦃x : Fin n_x → ℝ⦄, x ∈ pwaDomain T.G₁ z → ∀ ⦃w : Fin n_x → ℝ⦄, w ∈ sys.𝕎 →
      let μ := simplicialActiveFacetFeedback T hz u
      μ x ∈ sys.𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (sys.f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal)) :
    SatisfiesDesignCorollary1 sys L T hz d u := by
  have hinv := activeFacet_invariance_of_step sys T hz hv_X hstep
  refine ⟨hdiss, ?_, ⟨T.domain_eq_convexHull hz,
      design_problem_domain_robustControlInvariant sys.convex_𝕏 T hz hv_X hdiss⟩,
    hinv,
    fun x hx ↦ ergodic_bound_of_clf hL_nonneg sys.nonempty_𝕎 T hz hdiss hx,
    fun hd ↦ design_problem_classical_clf_of_nonpos T hd hdiss,
    fun {_} hx₀ {_} hw ↦ hinv.ergodic_limsup_le hL_nonneg T hz hx₀ hw⟩
  obtain ⟨x_min, hx_min_dom, hx_min⟩ := T.pwaCLF_exists_min hz
  refine ⟨pwaVal T.G₂ T.h₂ z x_min,
    design_problem_isGeneralizedCLF_shifted T hz hdiss fun x hx ↦ ?_⟩
  have hle := hx_min x
  rwa [pwaCLF_of_mem hx_min_dom, pwaCLF_of_mem hx, EReal.coe_le_coe_iff] at hle

/-- **Corollary 1 (complete bundled form in general dimension)**: any feasible tuple of
Eq. (18) with rescaled constants
$2^\alpha \gamma, 2^\beta \sigma$ implies all five items of Corollary 1 in arbitrary state
dimension $n_{\mathrm{x}}$. -/
theorem design_problem_corollary1 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎
      (2 ^ α * γ) α (2 ^ β * σ) β T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_satisfies_clf sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎 sys.nonempty_𝕎
      hf hL T hfeas)
    fun _ hx _ hw ↦ activeFacet_step_of_feasible sys hf hL T hfeas
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

/-- **Corollary 1 (complete bundled form in 1D, unscaled)**: in $n_{\mathrm{x}} = 1$, any
feasible tuple of Eq. (18) with
literal unscaled constants $\gamma, \sigma$ implies all five items of Corollary 1. -/
theorem design_problem_corollary1_1d {n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem 1 n_u) {L : (Fin 1 → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 σ β)
    (T : PolyhedralEpigraphTemplate 1 f_1 f_2 v e)
    {d : ℝ} {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ}
    {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ α σ β T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u := by
  have hf' := hf; rw [hasSimplexJensenErrorBound_def] at hf'
  have hL' := hL; rw [hasStageCostConcavityDefectBound_def] at hL'
  exact corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_satisfies_clf_1d sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎 sys.nonempty_𝕎
      hf hL T hfeas)
    fun _ hx _ hw ↦ activeFacet_step_of_active_rad sys.convex_𝕌 hf hL T hfeas.config_cone
      hfeas.vertex_in_stateSet hfeas.input_in_inputSet (starRadius T z u)
      (simplexPairDiameter_le_starRadius_1d T z u)
      (design_problem_implies_active_vertex_dissipation sys.isCompact_𝕎 hf'.2.1 hL'.2.1 T hfeas)
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

/-- **Corollary 1 (unscaled form for affine dynamics and convex stage cost,
$\gamma = 0, \sigma = 0$)**: when $f$ is affine ($\gamma = 0$) and $L$ is convex ($\sigma = 0$),
literal unscaled `IsDesignProblemFeasible ... 0 α 0 β` implies `SatisfiesDesignCorollary1` in any
state dimension $n_{\mathrm{x}}$. -/
theorem design_problem_corollary1_affine_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {α β : ℝ}
    (hf : HasSimplexJensenErrorBound sys.f sys.𝕏 sys.𝕌 0 α)
    (hL : HasStageCostConcavityDefectBound L sys.𝕏 sys.𝕌 0 β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 0 α 0 β T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  design_problem_corollary1 sys hL_nonneg hf hL T
    (by simpa only [mul_zero] using hfeas)

/-! ### Unscaled Euclidean Star-Radius Corollary 1 (Lipschitz, $C^2$, and Convex Cost) -/

private theorem activeFacet_step_of_starRadiusL2_jensen {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌) {𝕎 : Set (Fin n_x → ℝ)}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌) {γ σ : ℝ} (hσ : 0 ≤ σ) (p : ℕ)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ p) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadiusL2 T z u i) ^ p : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    (hf_j : ∀ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) → (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      ∀ a, ‖(∑ b, θ b • f (T.vertex z (idx b)) (u (idx b))) -
        f (∑ b, θ b • T.vertex z (idx b)) (∑ b, θ b • u (idx b))‖ ≤
          γ * (starRadiusL2 T z u (idx a)) ^ p)
    (hL_j : ∀ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) → (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      ∀ a, ‖(∑ b, θ b • L (T.vertex z (idx b)) (u (idx b))) -
        L (∑ b, θ b • T.vertex z (idx b)) (∑ b, θ b • u (idx b))‖ ≤
          σ * (starRadiusL2 T z u (idx a)) ^ p)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  refine activeFacet_feedback_step_dissipation_core h𝕌 T hz hv_X hu
    (fun i ↦ γ * (starRadiusL2 T z u i) ^ p) (fun i ↦ σ * (starRadiusL2 T z u i) ^ p)
    hvert hμ_facet hx (fun idx θ hθ hsum_x hμ_eq hnbr ↦ ?_) hw
  have hf_b := hf_j idx θ hθ hnbr; rw [hsum_x, ← hμ_eq] at hf_b
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  obtain ⟨a₀, ha₀_min, _⟩ := starRadiusL2_simplex_min T z u idx hnbr
  have hL_b := hL_j idx θ hθ hnbr a₀
  rw [hsum_x, ← hμ_eq, Real.norm_eq_abs, abs_sub_comm, abs_le] at hL_b
  simp only [smul_eq_mul] at hL_b
  exact ⟨hf_b, stageCost_le_of_simplex_defect hθ_nn hθ_sum (fun b ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (starRadiusL2_nonneg T z u (idx a₀)) (ha₀_min b) p) hσ)
    (by linarith [hL_b.2])⟩

/-- Single-step Lyapunov dissipation along a simplicial active-facet feedback law for Lipschitz
dynamics and stage costs (`α = β = 1`) in the unscaled Euclidean pair norm `starRadiusL2`. -/
theorem activeFacet_feedback_step_dissipation_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ γ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * starRadiusL2 T z u i) 𝕎,
      ((L (T.vertex z i) (u i) + σ * starRadiusL2 T z u i : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  simpa using activeFacet_step_of_starRadiusL2_jensen h𝕌 T hz hv_X hu hσ 1 (by simpa using hvert)
    (fun idx θ hθ hnbr ↦ by
      simpa using starRadiusL2_lipschitz_jensen_norm h𝕏 h𝕌 hγ hf T z u hu
        idx θ hθ hnbr (fun a ↦ hv_X (idx a)))
    (fun idx θ hθ hnbr ↦ by
      simpa using starRadiusL2_lipschitz_jensen_norm (F := L) h𝕏 h𝕌 hσ
        (fun x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂ ↦ by
          simpa [Real.norm_eq_abs] using hL x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂)
        T z u hu idx θ hθ hnbr (fun a ↦ hv_X (idx a)))
    hμ_facet hx hw

/-- Single-step Lyapunov dissipation along a simplicial active-facet feedback law for $C^2$
dynamics and stage costs (`α = β = 2`, Lipschitz Fréchet derivatives) in the unscaled
Euclidean pair norm `starRadiusL2`. -/
theorem activeFacet_feedback_step_dissipation_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖) {σ : ℝ} (hσ : 0 ≤ σ)
    {DG : EuclideanSpace ℝ (Fin (n_x + n_u)) → EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry L ∘ euclidPairEquiv.symm) (DG p) p)
    (hDL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DG p - DG q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ 2) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadiusL2 T z u i) ^ 2 : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) :=
  activeFacet_step_of_starRadiusL2_jensen h𝕌 T hz hv_X hu hσ 2 hvert
    (fun idx θ hθ hnbr ↦ starRadiusL2_c2_jensen_norm h𝕏 h𝕌 hγ hf hDF T z u hu idx θ hθ hnbr
      (fun a ↦ hv_X (idx a)))
    (fun idx θ hθ hnbr ↦ starRadiusL2_c2_jensen_norm (F := L) h𝕏 h𝕌 hσ hL hDL T z u hu idx θ
      hθ hnbr (fun a ↦ hv_X (idx a))) hμ_facet hx hw

/-- Single-step Lyapunov dissipation along a simplicial active-facet feedback law for $C^2$
dynamics (`α = 2`) and jointly convex stage costs (`σ = 0`) in the unscaled Euclidean pair norm
`starRadiusL2`. -/
theorem activeFacet_feedback_step_dissipation_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {z : Fin (f_1 + f_2) → ℝ}
    (hz : ∀ r, (T.E *ᵥ z) r ≤ 0) (hv_X : ∀ i : Fin v, T.vertex z i ∈ 𝕏) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} (hu : ∀ i : Fin v, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v, ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ 2) 𝕎,
      ((L (T.vertex z i) (u i) : ℝ) : EReal) + indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  refine activeFacet_feedback_step_dissipation_core h𝕌 T hz hv_X hu
    (fun i ↦ γ * (starRadiusL2 T z u i) ^ 2) (fun _ ↦ 0) (by simpa using hvert)
    hμ_facet hx (fun idx θ hθ hsum_x hμ_eq hnbr ↦ ?_) hw
  have hf_b := starRadiusL2_c2_jensen_norm h𝕏 h𝕌 hγ hf hDF T z u hu idx θ hθ hnbr
    (fun a ↦ hv_X (idx a))
  rw [hsum_x, ← hμ_eq] at hf_b
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hle := hL_conv.map_sum_le (p := fun b ↦ (T.vertex z (idx b), u (idx b)))
    (fun b _ ↦ hθ_nn b) hθ_sum (fun b _ ↦ ⟨hv_X (idx b), hu (idx b)⟩)
  have hsum_pair : ∑ b, θ b • (T.vertex z (idx b), u (idx b)) = (x, μ x) := by
    rw [hμ_eq, ← hsum_x]; ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum_pair] at hle
  exact ⟨hf_b, by simpa [smul_eq_mul, add_zero] using hle⟩

private theorem l2_vertex_dissipation_pow {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} {𝕎 : Set (Fin n_x → ℝ)}
    (h𝕎_comp : IsCompact 𝕎) {γ σ : ℝ} (p : ℕ) (hp : 1 ≤ p)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ p σ p T d u y z lam kap) (i : Fin v) :
    ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ p) 𝕎,
      ((L (T.vertex z i) (u i) + σ * (starRadiusL2 T z u i) ^ p : ℝ) : EReal) +
        indicatorEReal 𝕏 (T.vertex z i) +
        pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  simpa using design_problem_l2_implies_vertex_dissipation (α := p) (β := p)
    h𝕎_comp hp1 T hfeas i (Or.inl (by linarith))

/-- **Corollary 1, Item 1 (Euclidean Lipschitz, unscaled)**:
any Euclidean-norm feasible tuple of Eq. (18) with $\alpha = \beta = 1$ and
literal unscaled Lipschitz constants $\gamma, \sigma$ yields $(M_{z^\star}, d^\star)$ satisfying
Eq. (4). -/
theorem design_problem_l2_satisfies_clf_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ σ : ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ γ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ 1 σ 1 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  vertex_dissipation_star_radius_lipschitz_implies_clf h𝕏 h𝕌 h𝕎_ne hγ hσ hf hL T
    hfeas.config_cone d u hfeas.input_in_inputSet fun i ↦ by
      simpa using l2_vertex_dissipation_pow h𝕎_comp 1 le_rfl T (by simpa using hfeas) i

/-- **Corollary 1, Item 1 (Euclidean $C^2$, unscaled)**:
any Euclidean-norm feasible tuple of Eq. (18) with $\alpha = \beta = 2$ and
literal unscaled Hessian/Lipschitz-derivative constants $\gamma, \sigma$ yields
$(M_{z^\star}, d^\star)$ satisfying Eq. (4). -/
theorem design_problem_l2_satisfies_clf_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖) {σ : ℝ} (hσ : 0 ≤ σ)
    {DG : EuclideanSpace ℝ (Fin (n_x + n_u)) → EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry L ∘ euclidPairEquiv.symm) (DG p) p)
    (hDL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DG p - DG q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ 2 σ 2 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  vertex_dissipation_star_radius_c2_implies_clf h𝕏 h𝕌 h𝕎_ne hγ hf hDF hσ hL hDL T
    hfeas.config_cone d u hfeas.input_in_inputSet fun i ↦ by
      simpa using l2_vertex_dissipation_pow h𝕎_comp 2 (by norm_num) T hfeas i

/-- **Corollary 1, Item 1 (Euclidean $C^2$ dynamics with convex stage cost, unscaled)**: any
Euclidean-norm feasible tuple of Eq. (18)
with $\alpha = \beta = 2$, $\sigma = 0$, and jointly convex stage cost $L$ yields
$(M_{z^\star}, d^\star)$ satisfying Eq. (4). -/
theorem design_problem_l2_satisfies_clf_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)} {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) (h𝕎_ne : 𝕎.Nonempty) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 f L 𝕏 𝕌 𝕎 γ 2 0 2 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  vertex_dissipation_star_radius_c2_convex_implies_clf h𝕏 h𝕌 h𝕎_ne hγ hf hDF hL_conv T
    hfeas.config_cone d u hfeas.input_in_inputSet fun i ↦ by
      simpa using l2_vertex_dissipation_pow h𝕎_comp 2 (by norm_num) T hfeas i

/-- **Corollary 1 (complete bundled form, Euclidean Lipschitz, unscaled)**: for Lipschitz
dynamics and stage cost
($\alpha = \beta = 1$) in the Euclidean pair norm, any feasible tuple of
Eq. (18) with literal unscaled constants $\gamma, \sigma$ implies all five
items of Corollary 1 in arbitrary state dimension $n_{\mathrm{x}}$. -/
theorem design_problem_l2_corollary1_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ sys.𝕏, ∀ u₁ ∈ sys.𝕌, ∀ x₂ ∈ sys.𝕏, ∀ u₂ ∈ sys.𝕌,
      ‖sys.f x₁ u₁ - sys.f x₂ u₂‖ ≤ γ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ sys.𝕏, ∀ u₁ ∈ sys.𝕌, ∀ x₂ ∈ sys.𝕏, ∀ u₂ ∈ sys.𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 1 σ 1 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_l2_satisfies_clf_lipschitz sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      sys.nonempty_𝕎 hγ hσ hf hL T hfeas)
    fun _ hx _ hw ↦ activeFacet_feedback_step_dissipation_lipschitz (𝕎 := sys.𝕎)
      sys.convex_𝕏 sys.convex_𝕌 hγ hσ hf hL T hfeas.config_cone hfeas.vertex_in_stateSet
      hfeas.input_in_inputSet (fun i ↦ by
        simpa using l2_vertex_dissipation_pow sys.isCompact_𝕎 1 le_rfl T (by simpa using hfeas) i)
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

/-- **Corollary 1 (complete bundled form, Euclidean $C^2$, unscaled)**: for $C^2$ dynamics and
stage cost
($\alpha = \beta = 2$) in the Euclidean pair norm, any feasible tuple of
Eq. (18) with literal unscaled constants $\gamma, \sigma$ implies all five
items of Corollary 1 in arbitrary state dimension $n_{\mathrm{x}}$. -/
theorem design_problem_l2_corollary1_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      HasFDerivAt (Function.uncurry sys.f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌), ∀ q ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖) {σ : ℝ} (hσ : 0 ≤ σ)
    {DG : EuclideanSpace ℝ (Fin (n_x + n_u)) → EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      HasFDerivAt (Function.uncurry L ∘ euclidPairEquiv.symm) (DG p) p)
    (hDL : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌), ∀ q ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      ‖DG p - DG q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 2 σ 2 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_l2_satisfies_clf_c2 sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      sys.nonempty_𝕎 hγ hf hDF hσ hL hDL T hfeas)
    fun _ hx _ hw ↦ activeFacet_feedback_step_dissipation_c2 (𝕎 := sys.𝕎)
      sys.convex_𝕏 sys.convex_𝕌 hγ hf hDF hσ hL hDL T hfeas.config_cone
      hfeas.vertex_in_stateSet hfeas.input_in_inputSet
      (l2_vertex_dissipation_pow sys.isCompact_𝕎 2 (by norm_num) T hfeas)
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

/-- **Corollary 1 (complete bundled form, Euclidean $C^2$ dynamics with convex stage cost,
unscaled)**: for $C^2$ dynamics ($\alpha = 2$)
and jointly convex stage cost ($\sigma = 0$) in the Euclidean pair norm, any feasible tuple of
Eq. (18) with literal unscaled constant $\gamma$ implies all five items of
Corollary 1 in arbitrary state dimension $n_{\mathrm{x}}$. -/
theorem design_problem_l2_corollary1_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      HasFDerivAt (Function.uncurry sys.f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌), ∀ q ∈ euclidPairEquiv '' (sys.𝕏 ×ˢ sys.𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (sys.𝕏 ×ˢ sys.𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasibleL2 sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 2 0 2 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_l2_satisfies_clf_c2_convex sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      sys.nonempty_𝕎 hγ hf hDF hL_conv T hfeas)
    fun _ hx _ hw ↦ activeFacet_feedback_step_dissipation_c2_convex (𝕎 := sys.𝕎)
      sys.convex_𝕏 sys.convex_𝕌 hγ hf hDF hL_conv T hfeas.config_cone
      hfeas.vertex_in_stateSet hfeas.input_in_inputSet (fun i ↦ by
        simpa using l2_vertex_dissipation_pow sys.isCompact_𝕎 2 (by norm_num) T hfeas i)
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

end Papers.arxiv_2512_11256
