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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_11256.OptimalControl
public import Papers.arxiv_2512_11256.PolyhedralCLF
import Mathlib.Analysis.Normed.MulAction

/-!
# Vertex-Dissipation Sufficiency Theorems for Polyhedral CLFs

Formalization of Section 3.2 Theorem 1 from Villanueva, Oravec, Paulen, and
Houska, *Feedback Synthesis for Nonlinear Systems Via Convex Control Lyapunov Functions*
(`arXiv:2512.11256v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2512_11256.vertex_dissipation_simplex_core`: core simplicial vertex-dissipation
  reduction over active-facet simplices.
- `Papers.arxiv_2512_11256.vertex_dissipation_implies_clf`: general product-norm vertex
  dissipation sufficiency using facet-diameter error bounds.
- `Papers.arxiv_2512_11256.simplexPairDiameter_le_starRadius_1d`,
  `Papers.arxiv_2512_11256.vertex_dissipation_star_radius_implies_clf`,
  `Papers.arxiv_2512_11256.vertex_dissipation_star_radius_1d_implies_clf`: scaled star-radius
  and unit-constant 1D vertex dissipation sufficiency criteria.
- `Papers.arxiv_2512_11256.starRadiusL2_simplex_min`,
  `Papers.arxiv_2512_11256.starRadiusL2_lipschitz_jensen_norm`,
  `Papers.arxiv_2512_11256.starRadiusL2_c2_jensen_norm`: Euclidean star-radius simplex
  variance and Jensen defect bounds.
- `Papers.arxiv_2512_11256.vertex_dissipation_star_radius_lipschitz_implies_clf`,
  `Papers.arxiv_2512_11256.vertex_dissipation_star_radius_c2_implies_clf`,
  `Papers.arxiv_2512_11256.vertex_dissipation_star_radius_c2_convex_implies_clf`: unscaled
  Euclidean ($\ell_2$) star-radius Theorem 1 for Lipschitz and $C^2$
  dynamics and stage costs.

## Source correspondence

In `CLF.tex` (`arXiv:2512.11256v2`, Section 3.2):
- Theorem 1 (product-norm facet-diameter and star-radius forms):
  `vertex_dissipation_implies_clf`, `vertex_dissipation_star_radius_implies_clf`,
  `vertex_dissipation_star_radius_1d_implies_clf`.
- Theorem 1 (unscaled Euclidean $\ell_2$ star-radius forms for Lipschitz and $C^2$ maps):
  `vertex_dissipation_star_radius_lipschitz_implies_clf`,
  `vertex_dissipation_star_radius_c2_implies_clf`,
  `vertex_dissipation_star_radius_c2_convex_implies_clf`.
-/

public section

namespace Papers.arxiv_2512_11256

open Matrix

/-! ### Core Simplex Vertex-Dissipation Reduction and Product-Norm Theorem 1 -/

private theorem facetDiameter_nonneg {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    0 ≤ facetDiameter T z u i := by
  rw [facetDiameter_def]
  exact (norm_nonneg _).trans
    (le_trans (Finset.le_sup' (fun b ↦ ‖(T.vertex z i - T.vertex z b, u i - u b)‖)
      (Finset.mem_insert_self i _)) (Finset.le_sup' (fun a ↦ Finset.sup'
        (insert i (T.facetNbr i)) (Finset.insert_nonempty i _)
        fun b ↦ ‖(T.vertex z a - T.vertex z b, u a - u b)‖) (Finset.mem_insert_self i _)))

private theorem starRadius_nonneg {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (i : Fin v) :
    0 ≤ starRadius T z u i := by
  rw [starRadius_def]
  exact (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖(T.vertex z i - T.vertex z j, u i - u j)‖)
      (Finset.mem_insert_self i _))

/-- Core active-facet simplex reduction for vertex-dissipation sufficiency: if every active-facet
simplex satisfies the vertex-indexed dynamics Jensen error and stage-cost defect bounds with
radii `r_bound` and margins `κ_bound`, then the vertex dissipation inequalities imply
`SatisfiesCLFDissipation` everywhere on $\mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem vertex_dissipation_simplex_core {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (r_bound : Fin v → ℝ) (hr_nn : ∀ i, 0 ≤ r_bound i)
    (κ_bound : Fin v → ℝ)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (r_bound i) 𝕎,
        ((L (T.vertex z i) (u i) + κ_bound i : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal))
    (h_simplex : ∀ (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ),
      θ ∈ UnitSimplex (n_x + 1) →
      (∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) →
      (∀ a, T.vertex z (idx a) ∈ 𝕏) →
      let x := ∑ a, θ a • T.vertex z (idx a)
      let u_bar := ∑ a, θ a • u (idx a)
      (∀ a, ‖(∑ b, θ b • f (T.vertex z (idx b)) (u (idx b))) - f x u_bar‖ ≤ r_bound (idx a)) ∧
        L x u_bar ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a))) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  rw [satisfiesCLFDissipation_def]
  intro x
  by_cases hx : x ∈ pwaDomain T.G₁ z
  · obtain ⟨idx, θ, hθ, hsum_x, haff_M, hnbr⟩ := T.facet_caratheodory hz hx
    obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
    let u_bar : Fin n_u → ℝ := ∑ a, θ a • u (idx a)
    have hu_bar : u_bar ∈ 𝕌 := h𝕌.sum_mem (fun a _ ↦ hθ_nonneg a) hθ_sum (fun a _ ↦ hu (idx a))
    by_cases hv_in_X : ∀ a : Fin (n_x + 1), T.vertex z (idx a) ∈ 𝕏
    · have hx_in_X : x ∈ 𝕏 :=
        hsum_x ▸ h𝕏.sum_mem (fun a _ ↦ hθ_nonneg a) hθ_sum (fun a _ ↦ hv_in_X a)
      obtain ⟨hε_bound, hL_bound⟩ := h_simplex idx θ hθ hnbr hv_in_X
      rw [hsum_x] at hε_bound hL_bound
      let ε_jensen : Fin n_x → ℝ :=
        (∑ a, θ a • f (T.vertex z (idx a)) (u (idx a))) - f x u_bar
      rw [bellmanStep_def]
      refine iInf₂_le_of_le u_bar hu_bar (iSup₂_le fun w hw ↦ ?_)
      have hδ_mem : ∀ a : Fin (n_x + 1),
          -ε_jensen + w ∈ disturbanceInflation (r_bound (idx a)) 𝕎 := fun a ↦
        mem_disturbanceInflation_iff.mpr
          ⟨-ε_jensen, by rw [norm_neg]; exact hε_bound a, w, hw, rfl⟩
      have h_inner_le : ∀ a : Fin (n_x + 1),
          ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
            pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w)) ≤
          pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal) := fun a ↦ by
        have heq_ind :
            ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
              pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w)) =
            ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
              indicatorEReal 𝕏 (T.vertex z (idx a)) +
              pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w)) := by
          rw [indicatorEReal_of_mem (hv_in_X a), add_zero]
        rw [heq_ind]
        exact (le_iSup₂_of_le (-ε_jensen + w) (hδ_mem a) le_rfl).trans (hvert (idx a))
      have h_weighted :
          ∑ a : Fin (n_x + 1), (θ a : EReal) *
            (((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
              pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w))) ≤
          ∑ a : Fin (n_x + 1), (θ a : EReal) *
            (pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal)) :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (h_inner_le a) (EReal.coe_nonneg.mpr (hθ_nonneg a))
      have h_rhs_eq :
          ∑ a : Fin (n_x + 1), (θ a : EReal) *
            (pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal)) =
          pwaCLF T.G₁ T.G₂ T.h₂ z x + (d : EReal) := by
        have hterm_r : ∀ a : Fin (n_x + 1),
            (θ a : EReal) * (pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) + (d : EReal)) =
              (θ a : EReal) * pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a)) +
                ((θ a * d : ℝ) : EReal) := fun a ↦ by
          rw [pwaCLF_of_mem (T.vertex_mem_domain hz (idx a)).1, ← EReal.coe_add, ← EReal.coe_mul,
            ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
          ring
        simp_rw [hterm_r, Finset.sum_add_distrib, ereal_sum_coe, ← Finset.sum_mul, hθ_sum, one_mul,
          haff_M]
      have h_comb_f :
          ∑ a : Fin (n_x + 1), θ a • (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w)) =
            f x u_bar + w := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
        dsimp [ε_jensen]; abel
      have h_jensen_M :
          pwaCLF T.G₁ T.G₂ T.h₂ z (f x u_bar + w) ≤
            ∑ a : Fin (n_x + 1), (θ a : EReal) *
              pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w)) := by
        rw [← h_comb_f]
        exact (pwaCLF_convex T.h₂_neg z).map_sum_le Finset.univ θ
          (fun a ↦ f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w))
          (fun a _ ↦ hθ_nonneg a) hθ_sum
      have hL_er : ((L x u_bar : ℝ) : EReal) ≤ ∑ a : Fin (n_x + 1), (θ a : EReal) *
          ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) := by
        simp_rw [← EReal.coe_mul, ereal_sum_coe, EReal.coe_le_coe_iff]; exact hL_bound
      have h_split_sum :
          (∑ a : Fin (n_x + 1), (θ a : EReal) *
            ((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal)) +
          (∑ a : Fin (n_x + 1), (θ a : EReal) *
            pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w))) =
          ∑ a : Fin (n_x + 1), (θ a : EReal) *
            (((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
              pwaCLF T.G₁ T.G₂ T.h₂ z
                (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ (EReal.left_distrib_of_nonneg_of_ne_top
          (EReal.coe_nonneg.mpr (hθ_nonneg a)) (EReal.coe_ne_top _) _ _).symm
      have h_lhs_le :
          ((L x u_bar : ℝ) : EReal) + indicatorEReal 𝕏 x +
              pwaCLF T.G₁ T.G₂ T.h₂ z (f x u_bar + w) ≤
            ∑ a : Fin (n_x + 1), (θ a : EReal) *
              (((L (T.vertex z (idx a)) (u (idx a)) + κ_bound (idx a) : ℝ) : EReal) +
                pwaCLF T.G₁ T.G₂ T.h₂ z
                  (f (T.vertex z (idx a)) (u (idx a)) + (-ε_jensen + w))) := by
        rw [indicatorEReal_of_mem hx_in_X, add_zero, ← h_split_sum]
        exact add_le_add hL_er h_jensen_M
      exact h_lhs_le.trans (h_weighted.trans (le_of_eq h_rhs_eq))
    · push Not at hv_in_X; obtain ⟨a₀, ha₀⟩ := hv_in_X; exfalso; obtain ⟨w₀, hw₀⟩ := h𝕎
      have h0_mem : (0 : Fin n_x → ℝ) + w₀ ∈ disturbanceInflation (r_bound (idx a₀)) 𝕎 :=
        mem_disturbanceInflation_iff.mpr
          ⟨0, by rw [norm_zero]; exact hr_nn (idx a₀), w₀, hw₀, rfl⟩
      have hle_w0 := le_trans (le_iSup₂_of_le (0 + w₀) h0_mem le_rfl)
        (hvert (idx a₀))
      have hnb := pwaCLF_ne_bot T.G₁ T.G₂ T.h₂ z (f (T.vertex z (idx a₀)) (u (idx a₀)) + (0 + w₀))
      rw [indicatorEReal_of_notMem ha₀, EReal.coe_add_top, EReal.top_add_of_ne_bot hnb] at hle_w0
      have hsum_nt : pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z (idx a₀)) + (d : EReal) ≠ ⊤ := by
        rw [ne_eq, EReal.add_eq_top_iff_eq_top_left (EReal.coe_ne_bot d) (EReal.coe_ne_top d)]
        exact (pwaCLF_ne_top_iff _ _ _ _ _).mpr (T.vertex_mem_domain hz (idx a₀)).1
      exact hsum_nt (eq_top_iff.mpr hle_w0)
  · rw [pwaCLF_of_notMem hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot d)]; exact le_top

/-- Theorem 1: if $(M_z, d)$ satisfies the vertex dissipation inequalities
over the facet neighborhoods $\mathcal{N}_i$ (with facet-diameter radii $r_i$ and nonconvexity
margins $\kappa_i$), then $(M_z, d)$ satisfies the generalized CLF dissipation inequality
everywhere on $\mathbb{R}^{n_{\mathrm{x}}}$. -/
theorem vertex_dissipation_implies_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (γ * (facetDiameter T z u i) ^ α) 𝕎,
        ((L (T.vertex z i) (u i) +
            σ * (facetDiameter T z u i) ^ β : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  rw [hasSimplexJensenErrorBound_def] at hf; rw [hasStageCostConcavityDefectBound_def] at hL
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ γ * (facetDiameter T z u i) ^ α)
    (fun i ↦ mul_nonneg hf.1 (Real.rpow_nonneg (facetDiameter_nonneg T z u i) _))
    (fun i ↦ σ * (facetDiameter T z u i) ^ β) hvert ?_
  intro idx θ hθ hnbr hv_in_X
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let diam_N : ℝ := simplexPairDiameter (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hdiam_le : ∀ a : Fin (n_x + 1), diam_N ≤ facetDiameter T z u (idx a) := fun a ↦ by
    dsimp only [diam_N]; rw [simplexPairDiameter_def, facetDiameter_def, Finset.sup'_le_iff]
    rintro ⟨p, q⟩ _
    have hp : idx p ∈ insert (idx a) (T.facetNbr (idx a)) := by
      by_cases hpa : idx p = idx a
      · rw [hpa]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hnbr a p (Ne.symm hpa))
    have hq : idx q ∈ insert (idx a) (T.facetNbr (idx a)) := by
      by_cases hqa : idx q = idx a
      · rw [hqa]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hnbr a q (Ne.symm hqa))
    exact le_trans
      (Finset.le_sup' (fun b ↦ ‖(T.vertex z (idx p) - T.vertex z b, u (idx p) - u b)‖) hq)
      (Finset.le_sup' (fun c ↦ Finset.sup' (insert (idx a) (T.facetNbr (idx a)))
        (Finset.insert_nonempty _ _)
        fun b ↦ ‖(T.vertex z c - T.vertex z b, u c - u b)‖) hp)
  have hdiam_nonneg : 0 ≤ diam_N :=
    simplexPairDiameter_nonneg (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hε := hf.2.2 (fun a ↦ T.vertex z (idx a)) hv_in_X (fun a ↦ u (idx a))
    (fun a ↦ hu (idx a)) θ hθ
  have hL_def := hL.2.2 (fun a ↦ T.vertex z (idx a)) hv_in_X (fun a ↦ u (idx a))
    (fun a ↦ hu (idx a)) θ hθ
  refine ⟨fun a ↦ hε.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hdiam_nonneg (hdiam_le a) hf.2.1) hf.1), ?_⟩
  have hβ_nonneg : 0 ≤ β := le_trans zero_le_one hL.2.1
  calc
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))
      ≤ (∑ a, θ a * L (T.vertex z (idx a)) (u (idx a))) + σ * diam_N ^ β := by linarith
    _ = ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + σ * diam_N ^ β) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul]
    _ ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) +
      σ * (facetDiameter T z u (idx a)) ^ β) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdiam_nonneg (hdiam_le a) hβ_nonneg) hL.1))
          (hθ_nonneg a)

/-- Star-radius specialization of Theorem 1 in general dimension
$n_{\mathrm{x}}$, incorporating the triangle-inequality factors $2^\alpha \gamma$ and
$2^\beta \sigma$. -/
theorem vertex_dissipation_star_radius_implies_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation ((2 ^ α * γ) * (starRadius T z u i) ^ α) 𝕎,
        ((L (T.vertex z i) (u i) +
            (2 ^ β * σ) * (starRadius T z u i) ^ β : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  refine vertex_dissipation_implies_clf h𝕏 h𝕌 h𝕎 hf hL T hz d u hu fun i ↦ ?_
  rw [hasSimplexJensenErrorBound_def] at hf; rw [hasStageCostConcavityDefectBound_def] at hL
  have hstar_nn := starRadius_nonneg T z u i
  have hfacet_nn := facetDiameter_nonneg T z u i
  have hdiam_le := facetDiameter_le_two_mul_starRadius T z u i
  have hr_le : γ * (facetDiameter T z u i) ^ α ≤ (2 ^ α * γ) * (starRadius T z u i) ^ α :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hfacet_nn hdiam_le hf.2.1) hf.1).trans_eq
      (by rw [Real.mul_rpow (by norm_num) hstar_nn]; ring)
  have hκ_le : σ * (facetDiameter T z u i) ^ β ≤ (2 ^ β * σ) * (starRadius T z u i) ^ β :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hfacet_nn hdiam_le (le_trans zero_le_one hL.2.1))
      hL.1).trans_eq (by rw [Real.mul_rpow (by norm_num) hstar_nn]; ring)
  refine le_trans (iSup₂_le fun δ hδ ↦ ?_) (hvert i)
  obtain ⟨ε, hε, w, hw, rfl⟩ := mem_disturbanceInflation_iff.mp hδ
  refine le_trans ?_
    (le_iSup₂_of_le (ε + w) (mem_disturbanceInflation_iff.mpr ⟨ε, le_trans hε hr_le, w, hw, rfl⟩)
      le_rfl)
  refine add_le_add_left (add_le_add_left ?_ _) _
  rw [EReal.coe_le_coe_iff]; linarith

/-- In dimension $n_{\mathrm{x}} = 1$, every `Fin 2` active-facet simplex has pairwise diameter
bounded above by the star-radius of each of its vertices. -/
theorem simplexPairDiameter_le_starRadius_1d {n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate 1 f_1 f_2 v e) (z : Fin (f_1 + f_2) → ℝ)
    (u : Fin v → (Fin n_u → ℝ)) (idx : Fin 2 → Fin v)
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) (a : Fin 2) :
    simplexPairDiameter (fun b ↦ T.vertex z (idx b)) (fun b ↦ u (idx b)) ≤
      starRadius T z u (idx a) := by
  have hmem : ∀ c b : Fin 2, idx b ∈ insert (idx c) (T.facetNbr (idx c)) := fun c b ↦ by
    by_cases hbc : idx b = idx c
    · rw [hbc]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hnbr c b (Ne.symm hbc))
  rw [simplexPairDiameter_def, starRadius_def, Finset.sup'_le_iff]
  rintro ⟨p, q⟩ _
  by_cases hpa : p = a
  · subst hpa
    exact Finset.le_sup' (fun j ↦ ‖(T.vertex z (idx p) - T.vertex z j, u (idx p) - u j)‖)
      (hmem p q)
  · by_cases hqa : q = a
    · subst hqa
      have hsymm : ‖(T.vertex z (idx p) - T.vertex z (idx q), u (idx p) - u (idx q))‖ =
          ‖(T.vertex z (idx q) - T.vertex z (idx p), u (idx q) - u (idx p))‖ := by
        rw [← neg_sub (T.vertex z (idx q)), ← neg_sub (u (idx q)), ← Prod.neg_mk, norm_neg]
      rw [hsymm]
      exact Finset.le_sup' (fun j ↦ ‖(T.vertex z (idx q) - T.vertex z j, u (idx q) - u j)‖)
        (hmem q p)
    · have hpq : p = q := by omega
      subst hpq
      have hzero : ‖(T.vertex z (idx p) - T.vertex z (idx p), u (idx p) - u (idx p))‖ = 0 := by
        simp
      rw [hzero, ← starRadius_def]
      exact starRadius_nonneg T z u (idx a)

/-- Unconditional one-dimensional specialization ($n_{\mathrm{x}} = 1$) of Theorem 1: every `Fin
2` active-facet simplex has pairwise diameter bounded above by
the star-radius of each of its vertices, so the literal star-radius formula holds with unit
constants. -/
theorem vertex_dissipation_star_radius_1d_implies_clf {n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin 1 → ℝ) → (Fin n_u → ℝ) → (Fin 1 → ℝ)}
    {L : (Fin 1 → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin 1 → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin 1 → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ α σ β : ℝ}
    (hf : HasSimplexJensenErrorBound f 𝕏 𝕌 γ α)
    (hL : HasStageCostConcavityDefectBound L 𝕏 𝕌 σ β)
    (T : PolyhedralEpigraphTemplate 1 f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (γ * (starRadius T z u i) ^ α) 𝕎,
        ((L (T.vertex z i) (u i) +
            σ * (starRadius T z u i) ^ β : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  rw [hasSimplexJensenErrorBound_def] at hf; rw [hasStageCostConcavityDefectBound_def] at hL
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ γ * (starRadius T z u i) ^ α)
    (fun i ↦ mul_nonneg hf.1 (Real.rpow_nonneg (starRadius_nonneg T z u i) _))
    (fun i ↦ σ * (starRadius T z u i) ^ β) hvert ?_
  intro idx θ hθ hnbr hv_in_X
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  let diam_N : ℝ := simplexPairDiameter (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hdiam_le : ∀ a : Fin 2, diam_N ≤ starRadius T z u (idx a) :=
    simplexPairDiameter_le_starRadius_1d T z u idx hnbr
  have hdiam_nonneg : 0 ≤ diam_N :=
    simplexPairDiameter_nonneg (fun a ↦ T.vertex z (idx a)) (fun a ↦ u (idx a))
  have hε := hf.2.2 (fun a ↦ T.vertex z (idx a)) hv_in_X (fun a ↦ u (idx a))
    (fun a ↦ hu (idx a)) θ hθ
  have hL_def := hL.2.2 (fun a ↦ T.vertex z (idx a)) hv_in_X (fun a ↦ u (idx a))
    (fun a ↦ hu (idx a)) θ hθ
  refine ⟨fun a ↦ hε.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hdiam_nonneg (hdiam_le a) hf.2.1) hf.1), ?_⟩
  have hβ_nonneg : 0 ≤ β := le_trans zero_le_one hL.2.1
  calc
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))
      ≤ (∑ a, θ a * L (T.vertex z (idx a)) (u (idx a))) + σ * diam_N ^ β := by linarith
    _ = ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) + σ * diam_N ^ β) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul]
    _ ≤ ∑ a, θ a * (L (T.vertex z (idx a)) (u (idx a)) +
      σ * (starRadius T z u (idx a)) ^ β) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hdiam_nonneg (hdiam_le a) hβ_nonneg) hL.1))
          (hθ_nonneg a)

/-! ### Unscaled Euclidean Star-Radius Theorem 1 (Lipschitz and $C^2$) -/

/-- Minimum Euclidean star-radius vertex index on an active facet simplex, bounding all pairwise
distances from `p a₀` to the remaining simplex vertices by `starRadiusL2 T z u (idx a₀)`. -/
theorem starRadiusL2_simplex_min {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ))
    (idx : Fin (n_x + 1) → Fin v)
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a)) :
    let p : Fin (n_x + 1) → EuclideanSpace ℝ (Fin (n_x + n_u)) :=
      fun a ↦ euclidPairEquiv (T.vertex z (idx a), u (idx a))
    ∃ a₀ : Fin (n_x + 1),
      (∀ b, starRadiusL2 T z u (idx a₀) ≤ starRadiusL2 T z u (idx b)) ∧
      (Finset.sup' Finset.univ Finset.univ_nonempty fun b ↦ ‖p a₀ - p b‖) ≤
        starRadiusL2 T z u (idx a₀) := by
  intro p
  obtain ⟨a₀, _, ha₀⟩ :=
    Finset.exists_min_image Finset.univ (fun a ↦ starRadiusL2 T z u (idx a)) Finset.univ_nonempty
  refine ⟨a₀, fun b ↦ ha₀ b (Finset.mem_univ b), Finset.sup'_le _ _ fun b _ ↦ ?_⟩
  have hmem : idx b ∈ insert (idx a₀) (T.facetNbr (idx a₀)) := by
    by_cases hba : idx b = idx a₀
    · rw [hba]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hnbr a₀ b (Ne.symm hba))
  have heq : p a₀ - p b = euclidPairEquiv (T.vertex z (idx a₀) - T.vertex z (idx b),
      u (idx a₀) - u (idx b)) := by rw [← map_sub]; rfl
  rw [heq, starRadiusL2_def]
  exact Finset.le_sup'
    (fun j ↦ ‖euclidPairEquiv (T.vertex z (idx a₀) - T.vertex z j, u (idx a₀) - u j)‖) hmem

/-- Unscaled Euclidean star-radius Jensen error bound for maps `F` that are `M`-Lipschitz in
the Euclidean pair norm on `𝕏 ×ˢ 𝕌`. -/
theorem starRadiusL2_lipschitz_jensen_norm {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖F x₁ u₁ - F x₂ u₂‖ ≤ M * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ) (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a))
    (hv_in_X : ∀ a, T.vertex z (idx a) ∈ 𝕏) :
    let x := ∑ a, θ a • T.vertex z (idx a)
    let u_bar := ∑ a, θ a • u (idx a)
    ∀ a, ‖(∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar‖ ≤
      M * starRadiusL2 T z u (idx a) := by
  intro x u_bar a
  obtain ⟨hθ_nn, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hx_X : x ∈ 𝕏 := h𝕏.sum_mem (fun b _ ↦ hθ_nn b) hθ_sum (fun b _ ↦ hv_in_X b)
  have hu_U : u_bar ∈ 𝕌 := h𝕌.sum_mem (fun b _ ↦ hθ_nn b) hθ_sum (fun b _ ↦ hu (idx b))
  let p : Fin (n_x + 1) → EuclideanSpace ℝ (Fin (n_x + n_u)) :=
    fun b ↦ euclidPairEquiv (T.vertex z (idx b), u (idx b))
  obtain ⟨a₀, ha₀_min, hR_le⟩ := starRadiusL2_simplex_min T z u idx hnbr
  have hp_diff : ∀ b, p b - ∑ c, θ c • p c =
      euclidPairEquiv (T.vertex z (idx b) - x, u (idx b) - u_bar) := fun b ↦ by
    rw [euclidPairEquiv_sum_simplex, ← map_sub]; rfl
  rw [show (∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar =
      ∑ b, θ b • (F (T.vertex z (idx b)) (u (idx b)) - F x u_bar) from by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ b, ‖θ b • (F (T.vertex z (idx b)) (u (idx b)) - F x u_bar)‖
      ≤ ∑ b, θ b * (M * ‖p b - ∑ c, θ c • p c‖) := Finset.sum_le_sum fun b _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hθ_nn b)]
        exact mul_le_mul_of_nonneg_left
          (hp_diff b ▸ hF _ (hv_in_X b) _ (hu (idx b)) _ hx_X _ hu_U) (hθ_nn b)
    _ = M * ∑ b, θ b * ‖p b - ∑ c, θ c • p c‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ M * starRadiusL2 T z u (idx a₀) :=
        mul_le_mul_of_nonneg_left ((sum_mul_norm_sub_le_max p hθ a₀).trans hR_le) hM
    _ ≤ M * starRadiusL2 T z u (idx a) := mul_le_mul_of_nonneg_left (ha₀_min a) hM

/-- Unscaled Euclidean star-radius quadratic Jensen error bound for maps `F` whose Fréchet
derivative in Euclidean pair coordinates is `M`-Lipschitz on `euclidPairEquiv '' (𝕏 ×ˢ 𝕌)`. -/
theorem starRadiusL2_c2_jensen_norm {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : (Fin n_x → ℝ) → (Fin n_u → ℝ) → G}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {M : ℝ} (hM : 0 ≤ M)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) → EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] G}
    (hF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry F ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ M * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (idx : Fin (n_x + 1) → Fin v) (θ : Fin (n_x + 1) → ℝ) (hθ : θ ∈ UnitSimplex (n_x + 1))
    (hnbr : ∀ a b, idx a ≠ idx b → idx b ∈ T.facetNbr (idx a))
    (hv_in_X : ∀ a, T.vertex z (idx a) ∈ 𝕏) :
    let x := ∑ a, θ a • T.vertex z (idx a)
    let u_bar := ∑ a, θ a • u (idx a)
    ∀ a, ‖(∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar‖ ≤
      M * (starRadiusL2 T z u (idx a)) ^ 2 := by
  intro x u_bar a
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hx_in_X : x ∈ 𝕏 := h𝕏.sum_mem (fun b _ ↦ hθ_nonneg b) hθ_sum (fun b _ ↦ hv_in_X b)
  have hu_bar : u_bar ∈ 𝕌 := h𝕌.sum_mem (fun b _ ↦ hθ_nonneg b) hθ_sum (fun b _ ↦ hu (idx b))
  let p : Fin (n_x + 1) → EuclideanSpace ℝ (Fin (n_x + n_u)) :=
    fun b ↦ euclidPairEquiv (T.vertex z (idx b), u (idx b))
  obtain ⟨a₀, ha₀_min, hR_le⟩ := starRadiusL2_simplex_min T z u idx hnbr
  have hp_bar_eq : ∑ b, θ b • p b = euclidPairEquiv (x, u_bar) :=
    euclidPairEquiv_sum_simplex _ _ θ
  set p_bar := ∑ b, θ b • p b
  let S : Set (EuclideanSpace ℝ (Fin (n_x + n_u))) := euclidPairEquiv '' (𝕏 ×ˢ 𝕌)
  have hS : Convex ℝ S := (h𝕏.prod h𝕌).linear_image euclidPairEquiv.toLinearMap
  have hp_mem : ∀ b, p b ∈ S :=
    fun b ↦ ⟨(T.vertex z (idx b), u (idx b)), ⟨hv_in_X b, hu (idx b)⟩, rfl⟩
  have hp_bar_mem : p_bar ∈ S := ⟨(x, u_bar), ⟨hx_in_X, hu_bar⟩, hp_bar_eq.symm⟩
  have h_sum_sq : ∑ b : Fin (n_x + 1), θ b * ‖p b - p_bar‖ ^ 2 ≤
      (starRadiusL2 T z u (idx a₀)) ^ 2 :=
    (sum_mul_norm_sq_sub_le_max p hθ a₀).trans (pow_le_pow_left₀ (norm_nonneg (p a₀ - p a₀) |>.trans
      (Finset.le_sup' (fun b ↦ ‖p a₀ - p b‖) (Finset.mem_univ a₀))) hR_le 2)
  let F' := Function.uncurry F ∘ euclidPairEquiv.symm
  have hF_lin : ∑ b : Fin (n_x + 1), θ b • DF p_bar (p b - p_bar) = 0 := by
    have hlin : ∑ b : Fin (n_x + 1), θ b • DF p_bar (p b - p_bar) =
        DF p_bar (∑ b : Fin (n_x + 1), θ b • (p b - p_bar)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun b _ ↦ (map_smul (DF p_bar) (θ b) _).symm
    rw [hlin, sum_smul_sub_eq_zero θ hθ_sum p, map_zero]
  have h_diff : (∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar =
      ∑ b, θ b • (F' (p b) - F' p_bar - DF p_bar (p b - p_bar)) := by
    have h1 : (∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar =
        ∑ b, θ b • (F' (p b) - F' p_bar) := by
      have hb : ∀ b, F' (p b) = F (T.vertex z (idx b)) (u (idx b)) := fun b ↦ by simp [F', p]
      have hbar : F' p_bar = F x u_bar := by simp [F', p_bar, hp_bar_eq]
      simp_rw [← hb, ← hbar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hθ_sum, one_smul]
    rw [h1, ← sub_zero (∑ b, θ b • (F' (p b) - F' p_bar)), ← hF_lin, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ (smul_sub (θ b) _ _).symm
  calc
    ‖(∑ b, θ b • F (T.vertex z (idx b)) (u (idx b))) - F x u_bar‖
      ≤ ∑ b, θ b * ‖F' (p b) - F' p_bar - DF p_bar (p b - p_bar)‖ := by
        rw [h_diff]
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hθ_nonneg b)]
    _ ≤ ∑ b, θ b * (M * ‖p b - p_bar‖ ^ 2) := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left
          (norm_sub_fderiv_le_of_lipschitz_fderiv hS hF hDF (hp_mem b) hp_bar_mem) (hθ_nonneg b)
    _ = M * ∑ b, θ b * ‖p b - p_bar‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ ≤ M * (starRadiusL2 T z u (idx a₀)) ^ 2 := mul_le_mul_of_nonneg_left h_sum_sq hM
    _ ≤ M * (starRadiusL2 T z u (idx a)) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (starRadiusL2_nonneg T z u (idx a₀)) (ha₀_min a) 2) hM

private theorem stageCost_defect_le_starRadiusL2 {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    (z : Fin (f_1 + f_2) → ℝ) (u : Fin v → (Fin n_u → ℝ))
    (idx : Fin (n_x + 1) → Fin v) {θ : Fin (n_x + 1) → ℝ} (hθ : θ ∈ UnitSimplex (n_x + 1))
    {σ : ℝ} (hσ : 0 ≤ σ) (p : ℕ)
    (a₀ : Fin (n_x + 1)) (ha₀_min : ∀ b, starRadiusL2 T z u (idx a₀) ≤ starRadiusL2 T z u (idx b))
    (hL_bound : ‖(∑ b, θ b • L (T.vertex z (idx b)) (u (idx b))) -
      L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))‖ ≤
        σ * (starRadiusL2 T z u (idx a₀)) ^ p) :
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) ≤
      ∑ b, θ b * (L (T.vertex z (idx b)) (u (idx b)) + σ * (starRadiusL2 T z u (idx b)) ^ p) := by
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have h_defect : L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)) -
      ∑ b, θ b * L (T.vertex z (idx b)) (u (idx b)) ≤ σ * (starRadiusL2 T z u (idx a₀)) ^ p := by
    refine le_trans ?_ hL_bound
    simpa only [smul_eq_mul, Real.norm_eq_abs, neg_sub] using
      neg_le_abs ((∑ b, θ b * L (T.vertex z (idx b)) (u (idx b))) -
        L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a)))
  calc
    L (∑ a, θ a • T.vertex z (idx a)) (∑ a, θ a • u (idx a))
      ≤ (∑ b, θ b * L (T.vertex z (idx b)) (u (idx b))) +
          σ * (starRadiusL2 T z u (idx a₀)) ^ p := by linarith
    _ = ∑ b, θ b * (L (T.vertex z (idx b)) (u (idx b)) +
          σ * (starRadiusL2 T z u (idx a₀)) ^ p) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hθ_sum, one_mul]
    _ ≤ ∑ b, θ b * (L (T.vertex z (idx b)) (u (idx b)) + σ * (starRadiusL2 T z u (idx b)) ^ p) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (starRadiusL2_nonneg T z u (idx a₀))
            (ha₀_min b) p) hσ)) (hθ_nonneg b)

/-- General-dimension unscaled star-radius Theorem 1 for Lipschitz dynamics
and stage cost (`α = β = 1`) in the Euclidean pair norm `starRadiusL2`. -/
theorem vertex_dissipation_star_radius_lipschitz_implies_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 ≤ σ)
    (hf : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      ‖f x₁ u₁ - f x₂ u₂‖ ≤ γ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (hL : ∀ x₁ ∈ 𝕏, ∀ u₁ ∈ 𝕌, ∀ x₂ ∈ 𝕏, ∀ u₂ ∈ 𝕌,
      |L x₁ u₁ - L x₂ u₂| ≤ σ * ‖euclidPairEquiv (x₁ - x₂, u₁ - u₂)‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (γ * starRadiusL2 T z u i) 𝕎,
        ((L (T.vertex z i) (u i) + σ * starRadiusL2 T z u i : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ γ * starRadiusL2 T z u i) (fun i ↦ mul_nonneg hγ (starRadiusL2_nonneg T z u i))
    (fun i ↦ σ * starRadiusL2 T z u i) hvert ?_
  intro idx θ hθ hnbr hv_in_X
  obtain ⟨a₀, ha₀_min, _⟩ := starRadiusL2_simplex_min T z u idx hnbr
  have hL_bound := starRadiusL2_lipschitz_jensen_norm (F := L) h𝕏 h𝕌 hσ
    (fun x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂ ↦ by
      simpa [Real.norm_eq_abs] using hL x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂)
    T z u hu idx θ hθ hnbr hv_in_X a₀
  refine ⟨starRadiusL2_lipschitz_jensen_norm h𝕏 h𝕌 hγ hf T z u hu idx θ hθ hnbr hv_in_X, ?_⟩
  simpa only [pow_one] using
    stageCost_defect_le_starRadiusL2 T z u idx hθ hσ 1 a₀ ha₀_min (by simpa using hL_bound)

/-- General-dimension unscaled star-radius Theorem 1 for $C^2$ dynamics
and stage cost (`α = β = 2`, Lipschitz Fréchet derivatives) in the Euclidean pair norm
`starRadiusL2`. -/
theorem vertex_dissipation_star_radius_c2_implies_clf {n_x n_u f_1 f_2 v e : ℕ} [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    {σ : ℝ} (hσ : 0 ≤ σ)
    {DG : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] ℝ}
    (hL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry L ∘ euclidPairEquiv.symm) (DG p) p)
    (hDL : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DG p - DG q‖ ≤ σ * ‖p - q‖)
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ 2) 𝕎,
        ((L (T.vertex z i) (u i) + σ * (starRadiusL2 T z u i) ^ 2 : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ γ * (starRadiusL2 T z u i) ^ 2) (fun i ↦ mul_nonneg hγ (sq_nonneg _))
    (fun i ↦ σ * (starRadiusL2 T z u i) ^ 2) hvert ?_
  intro idx θ hθ hnbr hv_in_X
  obtain ⟨a₀, ha₀_min, _⟩ := starRadiusL2_simplex_min T z u idx hnbr
  exact ⟨starRadiusL2_c2_jensen_norm h𝕏 h𝕌 hγ hf hDF T z u hu idx θ hθ hnbr hv_in_X,
    stageCost_defect_le_starRadiusL2 T z u idx hθ hσ 2 a₀ ha₀_min
      (starRadiusL2_c2_jensen_norm h𝕏 h𝕌 hσ hL hDL T z u hu idx θ hθ hnbr hv_in_X a₀)⟩

/-- General-dimension unscaled star-radius Theorem 1 for $C^2$ dynamics
(`α = 2`) and jointly convex stage cost (`σ = 0`) in the Euclidean pair norm `starRadiusL2`. -/
theorem vertex_dissipation_star_radius_c2_convex_implies_clf {n_x n_u f_1 f_2 v e : ℕ}
    [NeZero f_2]
    {f : (Fin n_x → ℝ) → (Fin n_u → ℝ) → (Fin n_x → ℝ)}
    {L : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ}
    {𝕏 : Set (Fin n_x → ℝ)} (h𝕏 : Convex ℝ 𝕏)
    {𝕌 : Set (Fin n_u → ℝ)} (h𝕌 : Convex ℝ 𝕌)
    {𝕎 : Set (Fin n_x → ℝ)} (h𝕎 : 𝕎.Nonempty)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {DF : EuclideanSpace ℝ (Fin (n_x + n_u)) →
      EuclideanSpace ℝ (Fin (n_x + n_u)) →L[ℝ] (Fin n_x → ℝ)}
    (hf : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      HasFDerivAt (Function.uncurry f ∘ euclidPairEquiv.symm) (DF p) p)
    (hDF : ∀ p ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌), ∀ q ∈ euclidPairEquiv '' (𝕏 ×ˢ 𝕌),
      ‖DF p - DF q‖ ≤ γ * ‖p - q‖)
    (hL_conv : ConvexOn ℝ (𝕏 ×ˢ 𝕌) (Function.uncurry L))
    (T : PolyhedralEpigraphTemplate n_x f_1 f_2 v e)
    {z : Fin (f_1 + f_2) → ℝ} (hz : ∀ r, (T.E *ᵥ z) r ≤ 0)
    (d : ℝ) (u : Fin v → (Fin n_u → ℝ)) (hu : ∀ i, u i ∈ 𝕌)
    (hvert : ∀ i : Fin v,
      ⨆ δ ∈ disturbanceInflation (γ * (starRadiusL2 T z u i) ^ 2) 𝕎,
        ((L (T.vertex z i) (u i) : ℝ) : EReal) +
          indicatorEReal 𝕏 (T.vertex z i) +
          pwaCLF T.G₁ T.G₂ T.h₂ z (f (T.vertex z i) (u i) + δ) ≤
        pwaCLF T.G₁ T.G₂ T.h₂ z (T.vertex z i) + (d : EReal)) :
    SatisfiesCLFDissipation f L 𝕏 𝕌 𝕎 (pwaCLF T.G₁ T.G₂ T.h₂ z) d := by
  refine vertex_dissipation_simplex_core h𝕏 h𝕌 h𝕎 T hz d u hu
    (fun i ↦ γ * (starRadiusL2 T z u i) ^ 2) (fun i ↦ mul_nonneg hγ (sq_nonneg _))
    (fun _ ↦ 0) (by simpa using hvert) ?_
  intro idx θ hθ hnbr hv_in_X
  refine ⟨starRadiusL2_c2_jensen_norm h𝕏 h𝕌 hγ hf hDF T z u hu idx θ hθ hnbr hv_in_X, ?_⟩
  obtain ⟨hθ_nonneg, hθ_sum⟩ := mem_unitSimplex_iff.mp hθ
  have hle := hL_conv.map_sum_le (p := fun b ↦ (T.vertex z (idx b), u (idx b)))
    (fun b _ ↦ hθ_nonneg b) hθ_sum (fun b _ ↦ ⟨hv_in_X b, hu (idx b)⟩)
  have hsum_pair : ∑ b, θ b • (T.vertex z (idx b), u (idx b)) =
      (∑ a, θ a • T.vertex z (idx a), ∑ a, θ a • u (idx a)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum_pair] at hle
  simpa [smul_eq_mul, add_zero] using hle

end Papers.arxiv_2512_11256
