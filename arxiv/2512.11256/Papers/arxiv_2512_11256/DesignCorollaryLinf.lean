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

public import Papers.arxiv_2512_11256.DesignCorollary
import Mathlib.Analysis.Convex.Combination

/-!
# Unscaled Product-$\ell_\infty$ Theorem 1 / Corollary 1 in Arbitrary Dimension

Formalization of the literal unscaled product-$\ell_\infty$ NLP design guarantees matching
Eq. (18) and Corollary 1 (`CLF.tex:470–540` in
`arXiv:2512.11256v2`) in arbitrary state dimension $n_{\mathrm{x}}$ without $2^\alpha, 2^\beta$
rescaling, for Lipschitz ($\alpha = \beta = 1$), $C^2$ ($\alpha = \beta = 2$), and $C^2$ with
jointly convex stage cost ($\alpha = \beta = 2, \sigma = 0$), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.design_problem_linf_step_core`: core single-step epigraph and CLF
  dissipation reduction from `IsDesignProblemFeasible` for arbitrary exponents $p > 0, q \ge 1$.
- `Papers.arxiv_2512_11256.design_problem_linf_activeFacet_step_lipschitz`,
  `Papers.arxiv_2512_11256.design_problem_linf_activeFacet_step_c2`,
  `Papers.arxiv_2512_11256.design_problem_linf_activeFacet_step_c2_convex`: unscaled
  single-step dissipation along any `IsSimplicialActiveFacetFeedback`.
- `Papers.arxiv_2512_11256.design_problem_linf_satisfies_clf_lipschitz`,
  `Papers.arxiv_2512_11256.design_problem_linf_satisfies_clf_c2`,
  `Papers.arxiv_2512_11256.design_problem_linf_satisfies_clf_c2_convex`: unscaled
  `SatisfiesCLFDissipation` in arbitrary dimension.
- `Papers.arxiv_2512_11256.design_problem_linf_corollary1_lipschitz`,
  `Papers.arxiv_2512_11256.design_problem_linf_corollary1_c2`,
  `Papers.arxiv_2512_11256.design_problem_linf_corollary1_c2_convex`: unscaled bundled
  Corollary 1 (`SatisfiesDesignCorollary1`) in arbitrary dimension.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix Filter Topology

/-! ### Simplex Star-Radius Deviation and Core Unscaled NLP Step -/

private theorem norm_vertex_sub_convexComb_le_starRadius {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (idx : Fin (n_x + 1) → Fin v)
    {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) (a : Fin (n_x + 1)) :
    ‖(T.vertex z (idx a) - ∑ b, θ b • T.vertex z (idx b),
      u (idx a) - ∑ b, θ b • u (idx b))‖ ≤ starRadius T z u (idx a) := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hx_sub : T.vertex z (idx a) - ∑ b, θ b • T.vertex z (idx b) =
      ∑ b, θ b • (T.vertex z (idx a) - T.vertex z (idx b)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
  have hu_sub : u (idx a) - ∑ b, θ b • u (idx b) = ∑ b, θ b • (u (idx a) - u (idx b)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
  have hpair : (T.vertex z (idx a) - ∑ b, θ b • T.vertex z (idx b),
      u (idx a) - ∑ b, θ b • u (idx b)) =
      ∑ b, θ b • (T.vertex z (idx a) - T.vertex z (idx b), u (idx a) - u (idx b)) := by
    rw [hx_sub, hu_sub]; ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hpair]
  calc
    ‖∑ b, θ b • (T.vertex z (idx a) - T.vertex z (idx b), u (idx a) - u (idx b))‖
      ≤ ∑ b, ‖θ b • (T.vertex z (idx a) - T.vertex z (idx b), u (idx a) - u (idx b))‖ :=
        norm_sum_le _ _
    _ = ∑ b, θ b * ‖(T.vertex z (idx a) - T.vertex z (idx b), u (idx a) - u (idx b))‖ :=
        Finset.sum_congr rfl fun b _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hθ_nn b)]
    _ ≤ ∑ b, θ b * starRadius T z u (idx a) := by
        refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_nn b)
        have hmem : idx b ∈ insert (idx a) (T.facetNbr (idx a)) := by
          by_cases hba : idx b = idx a
          · rw [hba]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hnbr a b (Ne.symm hba))
        rw [starRadius_def]
        exact Finset.le_sup' (fun j ↦ ‖(T.vertex z (idx a) - T.vertex z j, u (idx a) - u j)‖) hmem
    _ = starRadius T z u (idx a) := by rw [← Finset.sum_mul, hθ_sum, one_mul]

/-- Core single-step epigraph feasibility and CLF dissipation from an unscaled feasible tuple of
Eq. (18) at any active-facet convex combination satisfying the vertex-weighted
star-radius Jensen and stage-cost defect bounds. -/
theorem design_problem_linf_step_core {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎)
    {γ p σ q : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ}
    {u : Fin v → (Fin n_u → ℝ)} {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ}
    {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ p σ q T d u y z lam kap)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ}
    (hθ : θ ∈ UnitSimplex (n_x + 1))
    (haff_M : pwaCLF T.G₁ T.G₂ T.h₂ z (∑ a, θ a • T.vertex z (idx a)) =
      ∑ a, (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)))
    (hf_bound : ‖(∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) -
      f (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))‖ ≤
        ∑ a, θ a * (γ * (starRadius T z u (idx a)) ^ p))
    (hL_bound : L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
      ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + σ * (starRadius T z u (idx a)) ^ q)) :
    let x := ∑ a, θ a • T.vertex z (idx a)
    let u_bar := ∑ a, θ a • u (idx a)
    u_bar ∈ 𝕌 ∧ ∀ w ∈ 𝕎,
      ((L x u_bar : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x u_bar + w) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  intro x u_bar
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  refine ⟨h𝕌.sum_mem (fun a _ ↦ hθ_nn a) hθ_sum (fun a _ ↦ hfeas.input_in_inputSet (idx a)), ?_⟩
  intro w hw
  let G := augmentedNormalMatrix T.G₁ T.G₂
  let y_bar : ℝ := ∑ a, θ a * y (idx a)
  let ε : Fin n_x → ℝ := f x u_bar - ∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))
  have hε_le : ‖ε‖ ≤ ∑ a, θ a * lam (idx a) := by
    rw [show ‖ε‖ = ‖(∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) - f x u_bar‖ from
      norm_sub_rev _ _]
    exact hf_bound.trans (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (hfeas.gamma_starRadius_le_lam (idx a) (Or.inl hp)) (hθ_nn a))
  have h_epi : (f x u_bar + w, y_bar) ∈ polyhedralEpigraph T.G₁ T.G₂ T.h₂ z := by
    have h_step : ∀ r : Fin (f_1 + f_2),
        (G *ᵥ (f x u_bar + w)) r + augmentedHeightVec T.h₂ r * y_bar ≤ z r := by
      intro r
      have hf_eq : f x u_bar + w =
          (∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) + ε + w := by dsimp [ε]; abel
      have hmv_sum : (G *ᵥ ∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) r =
          ∑ a, θ a * (G *ᵥ f (T.vertex z (idx a)) (u (idx a))) r := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hlin : (G *ᵥ (f x u_bar + w)) r =
          (∑ a, θ a * (G *ᵥ f (T.vertex z (idx a)) (u (idx a))) r) +
            (G *ᵥ ε) r + (G *ᵥ w) r := by
        rw [hf_eq, mulVec_add, mulVec_add]; simp only [Pi.add_apply, hmv_sum]
      have h_eps_r : (G *ᵥ ε) r ≤ ∑ a, θ a * (lam (idx a) * linfRowNorm G r) :=
        (mulVec_le_mul_linfRowNorm G hε_le r).trans_eq (by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring)
      have h_hy : augmentedHeightVec T.h₂ r * y_bar =
          ∑ a, θ a * (augmentedHeightVec T.h₂ r * y (idx a)) := by
        simp only [y_bar, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      have h_wbar : disturbanceSupport G 𝕎 r = ∑ a, θ a * disturbanceSupport G 𝕎 r := by
        rw [← Finset.sum_mul, hθ_sum, one_mul]
      have h_zr : z r = ∑ a, θ a * z r := by rw [← Finset.sum_mul, hθ_sum, one_mul]
      have h_avg : ∑ a, θ a * ((G *ᵥ f (T.vertex z (idx a)) (u (idx a))) r +
          augmentedHeightVec T.h₂ r * y (idx a) + disturbanceSupport G 𝕎 r +
          lam (idx a) * linfRowNorm G r) ≤ ∑ a, θ a * z r :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hfeas.epigraph_step_ineq (idx a) r) (hθ_nn a)
      simp only [mul_add, Finset.sum_add_distrib] at h_avg
      linarith [mulVec_le_disturbanceSupport G h𝕎_comp hw r]
    rw [mem_polyhedralEpigraph_iff, mem_pwaDomain_iff]
    exact ⟨fun r₁ ↦ by simpa [G, mulVec, dotProduct] using h_step (Fin.castAdd f_2 r₁),
      fun r₂ ↦ by simpa [G, mulVec, dotProduct] using h_step (Fin.natAdd f_1 r₂)⟩
  have hM_next := (mem_polyhedralEpigraph_iff_pwaCLF_le T.h₂_neg z _).mp h_epi
  have hL_kap : L x u_bar ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + kap (idx a)) :=
    hL_bound.trans (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hfeas.sigma_starRadius_le_kap hq (idx a))) (hθ_nn a))
  have h_diss_avg : ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + kap (idx a) + y (idx a)) ≤
      ∑ a, θ a * (dotProduct (T.s (idx a)) z + d) :=
    Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (by linarith [hfeas.dissipation_ineq (idx a)]) (hθ_nn a)
  have h_sum_real : L x u_bar + y_bar ≤ (∑ a, θ a * dotProduct (T.s (idx a)) z) + d := by
    have hlhs : ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + kap (idx a) + y (idx a)) =
        (∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + kap (idx a))) + y_bar := by
      simp only [y_bar, mul_add, Finset.sum_add_distrib]
    have hrhs : ∑ a, θ a * (dotProduct (T.s (idx a)) z + d) =
        (∑ a, θ a * dotProduct (T.s (idx a)) z) + d := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul]
    linarith
  have hMx_eq : pwaCLF T.G₁ T.G₂ T.h₂ z x =
      ((∑ a, θ a * dotProduct (T.s (idx a)) z : ℝ) : EReal) :=
    haff_M.trans (by
      simp only [T.pwaCLF_vertex_eq hfeas.config_cone, ← EReal.coe_mul, ereal_sum_coe])
  calc
    ((L x u_bar : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x u_bar + w)
      ≤ ((L x u_bar : ℝ) : EReal) + (y_bar : EReal) := add_le_add_right hM_next _
    _ = ((L x u_bar + y_bar : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ ≤ ((∑ a, θ a * dotProduct (T.s (idx a)) z + d : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr h_sum_real
    _ = pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by rw [EReal.coe_add, hMx_eq]

/-! ### Private Simplex Jensen / Defect Bounds and Unified CLF-Step Bridge -/

private theorem linf_lipschitz_jensen_sum {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖F x₁ u₁ - F x₂ u₂‖ ≤ M * ‖(x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌) (hv_X : ∀ i, T.vertex z i ∈ 𝕏)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    ‖(∑ a, θ a • F (T.vertex z (idx a)) (u (idx a))) -
      F (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))‖ ≤
        ∑ a, θ a * (M * (starRadius T z u (idx a)) ^ (1 : ℝ)) := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let x := ∑ a, θ a • T.vertex z (idx a)
  let u_bar := ∑ a, θ a • u (idx a)
  have hx_X : x ∈ 𝕏 := h𝕏.sum_mem (fun a _ ↦ hθ_nn a) hθ_sum (fun a _ ↦ hv_X (idx a))
  have hu_U : u_bar ∈ 𝕌 := h𝕌.sum_mem (fun a _ ↦ hθ_nn a) hθ_sum (fun a _ ↦ hu (idx a))
  have hdiff : (∑ a, θ a • F (T.vertex z (idx a)) (u (idx a))) - F x u_bar =
      ∑ a, θ a • (F (T.vertex z (idx a)) (u (idx a)) - F x u_bar) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ a, ‖θ a • (F (T.vertex z (idx a)) (u (idx a)) - F x u_bar)‖
      = ∑ a, θ a * ‖F (T.vertex z (idx a)) (u (idx a)) - F x u_bar‖ :=
        Finset.sum_congr rfl fun a _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hθ_nn a)]
    _ ≤ ∑ a, θ a * (M * ‖(T.vertex z (idx a) - x, u (idx a) - u_bar)‖) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (hF _ (hv_X (idx a)) _ (hu (idx a)) _ hx_X _ hu_U) (hθ_nn a)
    _ ≤ ∑ a, θ a * (M * (starRadius T z u (idx a)) ^ (1 : ℝ)) := by
        refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ hM) (hθ_nn a)
        rw [Real.rpow_one]
        exact norm_vertex_sub_convexComb_le_starRadius T z u idx hθ hnbr a

private theorem linf_lipschitz_stageCost_defect {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌) (hv_X : ∀ i, T.vertex z i ∈ 𝕏)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
      ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) +
        σ * (starRadius T z u (idx a)) ^ (1 : ℝ)) := by
  have hL_b := linf_lipschitz_jensen_sum (F := L) h𝕏 h𝕌 hσ (fun x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂ ↦ by
    simpa [Real.norm_eq_abs] using hL x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂) T z u hu hv_X hθ hnbr
  rw [Real.norm_eq_abs, abs_sub_comm, abs_le] at hL_b
  simp only [smul_eq_mul] at hL_b
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [hL_b.2]

private theorem linf_c2_jensen_sum {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌) (hv_X : ∀ i, T.vertex z i ∈ 𝕏)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    ‖(∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) -
      f (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))‖ ≤
        ∑ a, θ a * (γ * (starRadius T z u (idx a)) ^ (2 : ℝ)) := by
  obtain ⟨hθ_nn, _⟩ := mem_unitSimplex_iff.mp hθ
  refine (norm_simplex_jensen_le_sum_sq_of_lipschitz_fderiv h𝕏 h𝕌 hf hDF
    (fun a ↦ T.vertex z (idx a)) (fun a ↦ hv_X (idx a))
    (fun a ↦ u (idx a)) (fun a ↦ hu (idx a)) hθ).trans
    (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_vertex_sub_convexComb_le_starRadius T z u idx hθ hnbr a) 2) hγ) (hθ_nn a))

private theorem linf_c2_stageCost_defect {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌) (hv_X : ∀ i, T.vertex z i ∈ 𝕏)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
      ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) +
        σ * (starRadius T z u (idx a)) ^ (2 : ℝ)) := by
  obtain ⟨hθ_nn, _⟩ := mem_unitSimplex_iff.mp hθ
  have hL_def_sq := stageCost_simplex_defect_le_sum_sq_of_lipschitz_fderiv h𝕏 h𝕌 hL hDL
    (fun a ↦ T.vertex z (idx a)) (fun a ↦ hv_X (idx a))
    (fun a ↦ u (idx a)) (fun a ↦ hu (idx a)) hθ
  have h_ub : ∑ a, θ a * (σ * ‖(T.vertex z (idx a) - ∑ b, θ b • T.vertex z (idx b),
      u (idx a) - ∑ b, θ b • u (idx b))‖ ^ 2) ≤
      ∑ a, θ a * (σ * (starRadius T z u (idx a)) ^ (2 : ℝ)) :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_vertex_sub_convexComb_le_starRadius T z u idx hθ hnbr a) 2) hσ) (hθ_nn a)
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [hL_def_sq, h_ub]

private theorem linf_convex_stageCost_defect {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ} {𝕏 : Set (Fin n_x → ℝ)} {𝕌 : Set (Fin n_u → ℝ)}
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌) (hv_X : ∀ i, T.vertex z i ∈ 𝕏)
    {idx : Fin (n_x + 1) → Fin v} {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1)) :
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
      ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) +
        0 * (starRadius T z u (idx a)) ^ (2 : ℝ)) := by
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hle := hL_conv.map_sum_le (p := fun b ↦ (T.vertex z (idx b), u (idx b)))
    (fun b _ ↦ hθ_nn b) hθ_sum (fun b _ ↦ ⟨hv_X (idx b), hu (idx b)⟩)
  have hsum_pair : ∑ b, θ b • (T.vertex z (idx b), u (idx b)) =
      (∑ a, θ a • T.vertex z (idx a), ∑ a, θ a • u (idx a)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum_pair] at hle
  simpa [smul_eq_mul, add_zero] using hle

private theorem linf_clf_and_activeFacet_of_bounds {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ p σ q : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ p σ q T d u y z lam kap)
    (h_bounds : ∀ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) → (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      ‖(∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) -
        f (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))‖ ≤
          ∑ a, θ a * (γ * (starRadius T z u (idx a)) ^ p) ∧
      L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
        ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + σ * (starRadius T z u (idx a)) ^ q)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d ∧
      ∀ ⦃μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)⦄, IsSimplicialActiveFacetFeedback T z u μ →
        ∀ ⦃x : Fin n_x → ℝ⦄, x ∈ pwaDomain T.G₁ z → ∀ ⦃w : Fin n_x → ℝ⦄, w ∈ 𝕎 →
          μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
            pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
  refine ⟨?_, fun μ hμ_facet x hx w hw ↦ ?_⟩
  · rw [satisfiesCLFDissipation_def]; intro x
    by_cases hx : x ∈ pwaDomain T.G₁ z
    · obtain ⟨idx, θ, hθ, hsum_x, haff_M, hnbr⟩ := T.facet_caratheodory hfeas.config_cone hx
      obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
      have hx_X : x ∈ 𝕏 := hsum_x ▸
        h𝕏.sum_mem (fun a _ ↦ hθ_nn a) hθ_sum (fun a _ ↦ hfeas.vertex_in_stateSet (idx a))
      obtain ⟨hf_b, hL_b⟩ := h_bounds idx θ hθ hnbr
      rw [← hsum_x] at haff_M
      obtain ⟨hu_bar, hw_step⟩ :=
        design_problem_linf_step_core h𝕌 h𝕎_comp hp hq T hfeas hθ haff_M hf_b hL_b
      rw [bellmanStep_def]
      refine iInf₂_le_of_le (∑ a, θ a • u (idx a)) hu_bar (iSup₂_le fun w hw ↦ ?_)
      rw [indicatorEReal_of_mem hx_X, add_zero, ← hsum_x]
      exact hw_step w hw
    · rw [pwaCLF_of_notMem hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot d)]; exact le_top
  · obtain ⟨idx, θ, hθ, hsum_x, hμ_eq, haff_M, hnbr⟩ := hμ_facet x hx
    obtain ⟨hf_b, hL_b⟩ := h_bounds idx θ hθ hnbr
    rw [← hsum_x] at haff_M
    obtain ⟨hu_bar, hw_step⟩ :=
      design_problem_linf_step_core h𝕌 h𝕎_comp hp hq T hfeas hθ haff_M hf_b hL_b
    exact ⟨hμ_eq ▸ hu_bar, hμ_eq ▸ hsum_x ▸ hw_step w hw⟩

/-! ### Unscaled Active-Facet Feedback Step Theorems -/

/-- Single-step dissipation along any `IsSimplicialActiveFacetFeedback` from an unscaled
product-$\ell_\infty$ feasible tuple of Eq. (18) for Lipschitz dynamics and
stage costs ($\alpha = \beta = 1$). -/
theorem design_problem_linf_activeFacet_step_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ γ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 1 σ 1 T d u y z lam kap)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp zero_lt_one le_rfl T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_lipschitz_jensen_sum h𝕏 h𝕌 hγ hf T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_lipschitz_stageCost_defect h𝕏 h𝕌 hσ hL T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr⟩).2 hμ_facet hx hw

/-- Single-step dissipation along any `IsSimplicialActiveFacetFeedback` from an unscaled
product-$\ell_\infty$ feasible tuple of Eq. (18) for $C^2$ dynamics and
stage costs ($\alpha = \beta = 2$, Lipschitz Fréchet derivatives). -/
theorem design_problem_linf_activeFacet_step_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 2 σ 2 T d u y z lam kap)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp (by norm_num) (by norm_num) T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_c2_jensen_sum h𝕏 h𝕌 hγ hf hDF T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_c2_stageCost_defect h𝕏 h𝕌 hσ hL hDL T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr⟩).2 hμ_facet hx hw

/-- Single-step dissipation along any `IsSimplicialActiveFacetFeedback` from an unscaled
product-$\ell_\infty$ feasible tuple of Eq. (18) for $C^2$ dynamics
($\alpha = 2$) and jointly convex stage cost ($\sigma = 0, \beta = 2$). -/
theorem design_problem_linf_activeFacet_step_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 2 0 2 T d u y z lam kap)
    {μ : (Fin n_x → ℝ) → (Fin n_u → ℝ)} (hμ_facet : IsSimplicialActiveFacetFeedback T z u μ)
    {x : Fin n_x → ℝ} (hx : x ∈ pwaDomain T.G₁ z) {w : Fin n_x → ℝ} (hw : w ∈ 𝕎) :
    μ x ∈ 𝕌 ∧ ((L x (μ x) : ℝ) : EReal) + pwaCLF T.G₁ T.G₂ T.h₂ z (f x (μ x) + w) ≤
      pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp (by norm_num) (by norm_num) T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_c2_jensen_sum h𝕏 h𝕌 hγ hf hDF T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_convex_stageCost_defect hL_conv T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ⟩).2 hμ_facet hx hw

/-! ### Unscaled Product-$\ell_\infty$ Theorem 1 / Corollary 1 Item 1 (`SatisfiesCLFDissipation`) -/

/-- **Corollary 1, Item 1 (product $\ell_\infty$ Lipschitz, unscaled)**: any
product-$\ell_\infty$ feasible
tuple with $\alpha = \beta = 1$ and literal unscaled Lipschitz constants $\gamma, \sigma$ yields
$(M_{z^\star}, d^\star)$ satisfying Eq. (4) in arbitrary dimension $n_{\mathrm{x}}$. -/
theorem design_problem_linf_satisfies_clf_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ γ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 1 σ 1 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp zero_lt_one le_rfl T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_lipschitz_jensen_sum h𝕏 h𝕌 hγ hf T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_lipschitz_stageCost_defect h𝕏 h𝕌 hσ hL T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr⟩).1

/-- **Corollary 1, Item 1 (product $\ell_\infty$ $C^2$, unscaled)**: any product-$\ell_\infty$
feasible
tuple with $\alpha = \beta = 2$ and literal unscaled Lipschitz-derivative constants $\gamma, \sigma$
yields $(M_{z^\star}, d^\star)$ satisfying Eq. (4) in arbitrary dimension
$n_{\mathrm{x}}$. -/
theorem design_problem_linf_satisfies_clf_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    (hDL : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DL p - DL q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 2 σ 2 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp (by norm_num) (by norm_num) T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_c2_jensen_sum h𝕏 h𝕌 hγ hf hDF T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_c2_stageCost_defect h𝕏 h𝕌 hσ hL hDL T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr⟩).1

/-- **Corollary 1, Item 1 (product $\ell_\infty$ $C^2$ dynamics with convex stage cost,
unscaled)**: any product-$\ell_\infty$ feasible
tuple with $\alpha = \beta = 2$, $\sigma = 0$, and jointly convex stage cost $L$ yields
$(M_{z^\star}, d^\star)$ satisfying Eq. (4) in arbitrary dimension $n_{\mathrm{x}}$. -/
theorem design_problem_linf_satisfies_clf_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏) {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎_comp : IsCompact 𝕎) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ 𝕏 ×ˢ 𝕌, HasFDerivAt (Function.uncurry f) (DF p) p)
    (hDF : ∀ p ∈ 𝕏 ×ˢ 𝕌, ∀ q ∈ 𝕏 ×ˢ 𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible f L 𝕏 𝕌 𝕎 γ 2 0 2 T d u y z lam kap) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d :=
  (linf_clf_and_activeFacet_of_bounds h𝕏 h𝕌 h𝕎_comp (by norm_num) (by norm_num) T hfeas
    fun _ _ hθ hnbr ↦
      ⟨linf_c2_jensen_sum h𝕏 h𝕌 hγ hf hDF T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ hnbr,
        linf_convex_stageCost_defect hL_conv T z u hfeas.input_in_inputSet
          hfeas.vertex_in_stateSet hθ⟩).1

/-! ### Complete Bundled Unscaled Product-$\ell_\infty$ Corollary 1 -/

/-- **Corollary 1 (complete bundled form, product $\ell_\infty$ Lipschitz, unscaled)**: for
Lipschitz
dynamics and stage cost ($\alpha = \beta = 1$) in the product $\ell_\infty$ norm, any feasible
tuple of Eq. (18) with literal unscaled constants $\gamma, \sigma$ implies all
five items of Corollary 1 in arbitrary state dimension $n_{\mathrm{x}}$. -/
theorem design_problem_linf_corollary1_lipschitz {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    [NeZero v] (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ sys.𝕏, ∀ u₁ ∈ sys.𝕌, ∀ x₂ ∈ sys.𝕏, ∀ u₂ ∈ sys.𝕌,
      ‖sys.f x₁ u₁ - sys.f x₂ u₂‖ ≤ γ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ sys.𝕏, ∀ u₁ ∈ sys.𝕌, ∀ x₂ ∈ sys.𝕏, ∀ u₂ ∈ sys.𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖(x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 1 σ 1 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_linf_satisfies_clf_lipschitz sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      hγ hσ hf hL T hfeas)
    fun _ hx _ hw ↦ design_problem_linf_activeFacet_step_lipschitz sys.convex_𝕏 sys.convex_𝕌
      sys.isCompact_𝕎 hγ hσ hf hL T hfeas (simplicialActiveFacetFeedback_spec T hfeas.config_cone u)
      hx hw

/-- **Corollary 1 (complete bundled form, product $\ell_\infty$ $C^2$, unscaled)**: for $C^2$
dynamics and stage cost ($\alpha = \beta = 2$) in the product $\ell_\infty$ norm, any feasible
tuple of Eq. (18) with literal unscaled Lipschitz-derivative constants
$\gamma, \sigma$ implies all five items of Corollary 1 in arbitrary state dimension
$n_{\mathrm{x}}$. -/
theorem design_problem_linf_corollary1_c2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] [NeZero v]
    (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, HasFDerivAt (Function.uncurry sys.f) (DF p) p)
    (hDF : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, ∀ q ∈ sys.𝕏 ×ˢ sys.𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {DL : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, HasFDerivAt (Function.uncurry L) (DL p) p)
    (hDL : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, ∀ q ∈ sys.𝕏 ×ˢ sys.𝕌, ‖DL p - DL q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 2 σ 2 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_linf_satisfies_clf_c2 sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      hγ hf hDF hσ hL hDL T hfeas)
    fun _ hx _ hw ↦ design_problem_linf_activeFacet_step_c2 sys.convex_𝕏 sys.convex_𝕌
      sys.isCompact_𝕎 hγ hf hDF hσ hL hDL T hfeas
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

/-- **Corollary 1 (complete bundled form, product $\ell_\infty$ $C^2$ dynamics with convex stage
cost, unscaled)**:
for $C^2$ dynamics ($\alpha = 2$) and jointly convex stage cost ($\sigma = 0, \beta = 2$) in the
product $\ell_\infty$ norm, any feasible tuple of Eq. (18) with literal
unscaled constant $\gamma$ implies all five items of Corollary 1 in arbitrary state dimension
$n_{\mathrm{x}}$. -/
theorem design_problem_linf_corollary1_c2_convex {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    [NeZero v] (sys : DisturbedControlSystem n_x n_u) {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (hL_nonneg : ∀ x ∈ sys.𝕏, ∀ u ∈ sys.𝕌, 0 ≤ L x u) {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →
      ((Fin n_x → ℝ) × (Fin n_u → ℝ)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, HasFDerivAt (Function.uncurry sys.f) (DF p) p)
    (hDF : ∀ p ∈ sys.𝕏 ×ˢ sys.𝕌, ∀ q ∈ sys.𝕏 ×ˢ sys.𝕌, ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (sys.𝕏 ×ˢ sys.𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e) {d : ℝ} {u : Fin v → (Fin n_u → ℝ)}
    {y : Fin v → ℝ} {z : Fin (f_1 + f_2) → ℝ} {lam kap : Fin v → ℝ}
    (hfeas : IsDesignProblemFeasible sys.f L sys.𝕏 sys.𝕌 sys.𝕎 γ 2 0 2 T d u y z lam kap) :
    SatisfiesDesignCorollary1 sys L T hfeas.config_cone d u :=
  corollary1_of_clf_and_step sys hL_nonneg T hfeas.config_cone hfeas.vertex_in_stateSet u
    (design_problem_linf_satisfies_clf_c2_convex sys.convex_𝕏 sys.convex_𝕌 sys.isCompact_𝕎
      hγ hf hDF hL_conv T hfeas)
    fun _ hx _ hw ↦ design_problem_linf_activeFacet_step_c2_convex sys.convex_𝕏 sys.convex_𝕌
      sys.isCompact_𝕎 hγ hf hDF hL_conv T hfeas
      (simplicialActiveFacetFeedback_spec T hfeas.config_cone u) hx hw

end Papers.arxiv_2512_11256
