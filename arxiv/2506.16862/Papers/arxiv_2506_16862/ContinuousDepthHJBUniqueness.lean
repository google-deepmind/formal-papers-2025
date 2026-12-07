module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Qi, "Optimal Depth of Neural
   Networks", arXiv:2506.16862 (v1), https://arxiv.org/abs/2506.16862. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Papers.arxiv_2506_16862.ContinuousDepthHJB
public import Papers.arxiv_2506_16862.ResNetProcess

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import PaperLib.Analysis.Viscosity.ObstacleComparison
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous-Depth HJB Uniqueness and Free-Boundary Analysis

Formalizes the viscosity uniqueness and free-boundary characterizations discussed in
Section 7, Remark 7.1 (`neurips_2025.tex:380-395`) of Qian Qi,
*"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`), clarifying the exact regularity and
growth conditions required:

1. **Viscosity comparison and uniqueness under Lipschitz/growth hypotheses**:
   * `isHJBVariationalSolutionOn_iff_isEvolutiveObstacleHJSolutionOn`: equivalence between
     `IsHJBVariationalSolutionOn (fun h _ ↦ f₀ h) g c I Ω V` and
     `HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn (fun x p ↦ c - ⟪p, f₀ x⟫_ℝ) g I Ω
       (fun t x ↦ V x t)`.
   * `hjb_viscosity_comparison`, `hjb_viscosity_uniqueness`, and
     `contValueFn_eq_of_isHJBVariationalSolutionOn`: on `EuclideanSpace ℝ (Fin d)`, for an
     autonomous Lipschitz vector field `f₀`, bounded Lipschitz utility `g`, and `0 < T`,
     `contValueFn Φ g c T` is continuous on `[0, T] × E` and is the unique continuous
     linearly-growing viscosity solution of the HJB variational inequality (Eq. (14),
     `neurips_2025.tex:382-384`) satisfying `V h T = g h`.
   * `not_unique_hjb_viscosity_solution_without_regularity`: counterexample showing that without
     Lipschitz/ODE-uniqueness conditions, `IsODEFlowOn f Φ T` and `Continuous g` alone do not
     determine a unique viscosity solution with terminal condition `V h T = g h`.
2. **Simultaneous vanishing on the free boundary**:
   * `hjb_simultaneous_vanishing_on_freeBoundary`: where `V = contValueFn Φ g c T` is `C^1` on
     `(0, T) × E` and `f` and `g` are continuous, both terms of Eq. (14) vanish simultaneously at
     every free-boundary point `p ∈ freeBoundary V g T` with `0 < p.2 < T` (witnessed
     non-vacuously by `exists_hjb_simultaneous_vanishing_witness_fin1`).
   * `exists_freeBoundary_not_differentiable_fin1` and
     `exists_simultaneous_zero_not_mem_freeBoundary`: counterexamples showing that even for `C^∞`,
     bounded (`IsBoundedUtility`), globally Lipschitz (`LipschitzWith`) data, `V` can fail to be
     differentiable along `∂𝒞`, and the locus where both terms of Eq. (14) vanish can strictly
     contain `∂𝒞`.

## Main declarations

* `Papers.arxiv_2506_16862.isHJBVariationalSolutionOn_iff_isEvolutiveObstacleHJSolutionOn`
* `Papers.arxiv_2506_16862.hjb_viscosity_comparison`
* `Papers.arxiv_2506_16862.hjb_viscosity_uniqueness`
* `Papers.arxiv_2506_16862.continuousOn_contValueFn_of_lipschitzWith`
* `Papers.arxiv_2506_16862.contValueFn_eq_of_isHJBVariationalSolutionOn`
* `Papers.arxiv_2506_16862.not_unique_hjb_viscosity_solution_without_regularity`
* `Papers.arxiv_2506_16862.hjb_simultaneous_vanishing_on_freeBoundary`
* `Papers.arxiv_2506_16862.exists_hjb_simultaneous_vanishing_witness_fin1`
* `Papers.arxiv_2506_16862.exists_freeBoundary_not_differentiable_fin1`
* `Papers.arxiv_2506_16862.exists_simultaneous_zero_not_mem_freeBoundary`

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the regularity/growth hypotheses required by
Remark 7.1 (`neurips_2025.tex:380-395`).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2506_16862

/-! ### Section 1: Viscosity Comparison and Uniqueness -/

section ViscosityUniqueness

/-- Subsolution equivalence between `IsHJBVariationalSubsolutionOn` for autonomous `f₀` and
`HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn` for `H x p = c - ⟪p, f₀ x⟫_ℝ`. -/
theorem isHJBVariationalSubsolutionOn_iff_isEvolutiveObstacleHJSubsolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f₀ : E → E) (g : E → ℝ) (c : ℝ) (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSubsolutionOn (fun h _ ↦ f₀ h) g c I Ω V ↔
      HamiltonJacobi.IsEvolutiveObstacleHJSubsolutionOn
        (fun x p ↦ c - ⟪p, f₀ x⟫_ℝ) g I Ω (fun t x ↦ V x t) := by
  rw [isHJBVariationalSubsolutionOn_iff, HamiltonJacobi.isEvolutiveObstacleHJSubsolutionOn_iff]
  refine forall₃_congr fun t₀ h₀ φ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have h1 : -deriv (fun t ↦ φ t h₀) t₀ + (c - ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ) =
      -(deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ - c) := by ring
  have h2 : V h₀ t₀ - g h₀ = -(g h₀ - V h₀ t₀) := by ring
  rw [h1, h2, min_neg_neg, neg_nonpos]

/-- Supersolution equivalence between `IsHJBVariationalSupersolutionOn` for autonomous `f₀` and
`HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn` for `H x p = c - ⟪p, f₀ x⟫_ℝ`. -/
theorem isHJBVariationalSupersolutionOn_iff_isEvolutiveObstacleHJSupersolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f₀ : E → E) (g : E → ℝ) (c : ℝ) (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSupersolutionOn (fun h _ ↦ f₀ h) g c I Ω V ↔
      HamiltonJacobi.IsEvolutiveObstacleHJSupersolutionOn
        (fun x p ↦ c - ⟪p, f₀ x⟫_ℝ) g I Ω (fun t x ↦ V x t) := by
  rw [isHJBVariationalSupersolutionOn_iff,
    HamiltonJacobi.isEvolutiveObstacleHJSupersolutionOn_iff]
  refine forall₃_congr fun t₀ h₀ φ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have h1 : -deriv (fun t ↦ φ t h₀) t₀ + (c - ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ) =
      -(deriv (fun s ↦ φ s h₀) t₀ + ⟪gradient (φ t₀) h₀, f₀ h₀⟫_ℝ - c) := by ring
  have h2 : V h₀ t₀ - g h₀ = -(g h₀ - V h₀ t₀) := by ring
  rw [h1, h2, min_neg_neg, neg_nonneg]

/-- Solution equivalence between `IsHJBVariationalSolutionOn` for autonomous `f₀` and
`HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn` for `H x p = c - ⟪p, f₀ x⟫_ℝ`. -/
theorem isHJBVariationalSolutionOn_iff_isEvolutiveObstacleHJSolutionOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f₀ : E → E) (g : E → ℝ) (c : ℝ) (I : Set ℝ) (Ω : Set E) (V : E → ℝ → ℝ) :
    IsHJBVariationalSolutionOn (fun h _ ↦ f₀ h) g c I Ω V ↔
      HamiltonJacobi.IsEvolutiveObstacleHJSolutionOn
        (fun x p ↦ c - ⟪p, f₀ x⟫_ℝ) g I Ω (fun t x ↦ V x t) := by
  rw [isHJBVariationalSolutionOn_iff, HamiltonJacobi.isEvolutiveObstacleHJSolutionOn_iff]
  exact and_congr
    (isHJBVariationalSubsolutionOn_iff_isEvolutiveObstacleHJSubsolutionOn f₀ g c I Ω V)
    (isHJBVariationalSupersolutionOn_iff_isEvolutiveObstacleHJSupersolutionOn f₀ g c I Ω V)

/-- Comparison principle for the continuous-depth HJB variational inequality (Remark 7.1,
`neurips_2025.tex:380-385`) on `EuclideanSpace ℝ (Fin d)` for an autonomous Lipschitz vector
field `f₀`, continuous utility `g`, and continuous linearly-growing sub/supersolutions. -/
theorem hjb_viscosity_comparison {d : ℕ} {T M c : ℝ} {L : NNReal}
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hT : 0 < T) (hf₀ : LipschitzWith L f₀) (hg : Continuous g)
    (hV₁_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ q.2 q.1)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hV₂_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₂ q.2 q.1)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hV_growth : ∀ t ∈ Set.Icc 0 T, ∀ h, |V₁ h t| + |V₂ h t| ≤ M * (1 + ‖h‖))
    (hV₁_sub : IsHJBVariationalSubsolutionOn (fun h _ ↦ f₀ h) g c (Set.Ioo 0 T) Set.univ V₁)
    (hV₂_sup : IsHJBVariationalSupersolutionOn (fun h _ ↦ f₀ h) g c (Set.Ioo 0 T) Set.univ V₂)
    (hT_le : ∀ h, V₁ h T ≤ V₂ h T) :
    ∀ t ∈ Set.Icc 0 T, ∀ h, V₁ h t ≤ V₂ h t := by
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x p ↦ c - ⟪p, f₀ x⟫_ℝ
  have hH_x : ∀ x y p, |H x p - H y p| ≤ (L : ℝ) * (1 + ‖p‖) * ‖x - y‖ := by
    intro x y p
    have hsub : H x p - H y p = ⟪p, f₀ y - f₀ x⟫_ℝ := by
      simp only [H, inner_sub_right]
      ring
    rw [hsub]
    calc
      |⟪p, f₀ y - f₀ x⟫_ℝ| ≤ ‖p‖ * ‖f₀ y - f₀ x‖ := abs_real_inner_le_norm p (f₀ y - f₀ x)
      _ ≤ ‖p‖ * ((L : ℝ) * ‖y - x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
        simpa only [dist_eq_norm] using hf₀.dist_le_mul y x
      _ = (L : ℝ) * ‖p‖ * ‖x - y‖ := by rw [norm_sub_rev]; ring
      _ ≤ (L : ℝ) * (1 + ‖p‖) * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) L.coe_nonneg
  let C₁ : ℝ := max ‖f₀ 0‖ (L : ℝ)
  have hH_p : ∀ x p q, |H x p - H x q| ≤ C₁ * (1 + ‖x‖) * ‖p - q‖ := by
    intro x p q
    have hsub : H x p - H x q = ⟪q - p, f₀ x⟫_ℝ := by
      simp only [H, inner_sub_left]
      ring
    rw [hsub]
    have hfx : ‖f₀ x‖ ≤ C₁ * (1 + ‖x‖) := by
      have htri : ‖f₀ x‖ ≤ ‖f₀ 0‖ + ‖f₀ x - f₀ 0‖ := by
        simpa only [sub_add_cancel] using norm_le_norm_add_norm_sub' (f₀ x) (f₀ 0)
      have hlip : ‖f₀ x - f₀ 0‖ ≤ (L : ℝ) * ‖x‖ := by
        simpa only [dist_eq_norm, sub_zero] using hf₀.dist_le_mul x 0
      have h0 : ‖f₀ 0‖ ≤ C₁ := le_max_left _ _
      have hL : (L : ℝ) ≤ C₁ := le_max_right _ _
      have hC₁ : 0 ≤ C₁ := (norm_nonneg (f₀ 0)).trans h0
      nlinarith [norm_nonneg x]
    calc
      |⟪q - p, f₀ x⟫_ℝ| ≤ ‖q - p‖ * ‖f₀ x‖ := abs_real_inner_le_norm (q - p) (f₀ x)
      _ = ‖f₀ x‖ * ‖p - q‖ := by rw [norm_sub_rev, mul_comm]
      _ ≤ C₁ * (1 + ‖x‖) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_right hfx (norm_nonneg (p - q))
  have hsub' :=
    (isHJBVariationalSubsolutionOn_iff_isEvolutiveObstacleHJSubsolutionOn
      f₀ g c (Set.Ioo 0 T) Set.univ V₁).mp hV₁_sub
  have hsup' :=
    (isHJBVariationalSupersolutionOn_iff_isEvolutiveObstacleHJSupersolutionOn
      f₀ g c (Set.Ioo 0 T) Set.univ V₂).mp hV₂_sup
  exact HamiltonJacobi.le_of_isEvolutiveObstacleHJSolutionOn
    hT hH_x hH_p hg hV₁_cont hV₂_cont hV_growth hsub' hsup' hT_le

/-- Uniqueness theorem for continuous linearly-growing viscosity solutions of the HJB variational
inequality (Remark 7.1, `neurips_2025.tex:380-385`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem hjb_viscosity_uniqueness {d : ℕ} {T M c : ℝ} {L : NNReal}
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hT : 0 < T) (hf₀ : LipschitzWith L f₀) (hg : Continuous g)
    (hV₁_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₁ q.2 q.1)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hV₂_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V₂ q.2 q.1)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hV_growth : ∀ t ∈ Set.Icc 0 T, ∀ h, |V₁ h t| + |V₂ h t| ≤ M * (1 + ‖h‖))
    (hV₁_sol : IsHJBVariationalSolutionOn (fun h _ ↦ f₀ h) g c (Set.Ioo 0 T) Set.univ V₁)
    (hV₂_sol : IsHJBVariationalSolutionOn (fun h _ ↦ f₀ h) g c (Set.Ioo 0 T) Set.univ V₂)
    (hT_eq : ∀ h, V₁ h T = V₂ h T) :
    ∀ t ∈ Set.Icc 0 T, ∀ h, V₁ h t = V₂ h t := by
  rw [isHJBVariationalSolutionOn_iff] at hV₁_sol hV₂_sol
  have hle₁ := hjb_viscosity_comparison hT hf₀ hg hV₁_cont hV₂_cont hV_growth
    hV₁_sol.1 hV₂_sol.2 (fun h ↦ (hT_eq h).le)
  have hV_growth' : ∀ t ∈ Set.Icc 0 T, ∀ h, |V₂ h t| + |V₁ h t| ≤ M * (1 + ‖h‖) := by
    intro t ht h
    rw [add_comm]
    exact hV_growth t ht h
  have hle₂ := hjb_viscosity_comparison hT hf₀ hg hV₂_cont hV₁_cont hV_growth'
    hV₂_sol.1 hV₁_sol.2 (fun h ↦ (hT_eq h).symm.le)
  intro t ht h
  exact le_antisymm (hle₁ t ht h) (hle₂ t ht h)

private lemma hasDerivWithinAt_Ici_of_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) {t s u : ℝ}
    (ht0 : 0 ≤ t) (htu : t ≤ u) (hus : u < s) (hsT : s ≤ T) (h : E) :
    HasDerivWithinAt (fun r ↦ Φ r t h) (f₀ (Φ u t h)) (Set.Ici u) u := by
  have hderiv := (isODEFlowOn_iff.mp hFlow).2.2 t u ht0 htu (hus.le.trans hsT) h
  have hmem : Set.Icc t T ∈ 𝓝[Set.Ici u] u := by
    have hIio : Set.Iio T ∈ 𝓝 u := Iio_mem_nhds (hus.trans_le hsT)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici u) hIio) ?_
    intro r ⟨hr1, hr2⟩
    exact ⟨htu.trans hr1, hr2.le⟩
  exact hderiv.mono_of_mem_nhdsWithin hmem

private lemma continuousOn_flow_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {T : ℝ}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) {t s : ℝ} (ht0 : 0 ≤ t) (hsT : s ≤ T) (h : E) :
    ContinuousOn (fun u ↦ Φ u t h) (Set.Icc t s) := by
  have hcont : ContinuousOn (fun u ↦ Φ u t h) (Set.Icc t T) := by
    intro u hu
    exact ((isODEFlowOn_iff.mp hFlow).2.2 t u ht0 hu.1 hu.2 h).continuousWithinAt
  exact hcont.mono (Set.Icc_subset_Icc_right hsT)

private lemma dist_flow_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {T : ℝ} {L : NNReal}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) (hf₀ : LipschitzWith L f₀)
    {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hsT : s ≤ T) (h₁ h₂ : E) :
    dist (Φ s t h₁) (Φ s t h₂) ≤ dist h₁ h₂ * Real.exp ((L : ℝ) * (s - t)) := by
  have hΦt1 : Φ t t h₁ = h₁ := (isODEFlowOn_iff.mp hFlow).1 t ht0 (hts.trans hsT) h₁
  have hΦt2 : Φ t t h₂ = h₂ := (isODEFlowOn_iff.mp hFlow).1 t ht0 (hts.trans hsT) h₂
  have ha : dist (Φ t t h₁) (Φ t t h₂) ≤ dist h₁ h₂ := by rw [hΦt1, hΦt2]
  exact dist_le_of_trajectories_ODE_of_mem
    (v := fun _ x ↦ f₀ x) (s := fun _ ↦ Set.univ)
    (fun _ _ ↦ hf₀.lipschitzOnWith)
    (continuousOn_flow_Icc hFlow ht0 hsT h₁)
    (fun u hu ↦ hasDerivWithinAt_Ici_of_flow hFlow ht0 hu.1 hu.2 hsT h₁)
    (fun _ _ ↦ Set.mem_univ _)
    (continuousOn_flow_Icc hFlow ht0 hsT h₂)
    (fun u hu ↦ hasDerivWithinAt_Ici_of_flow hFlow ht0 hu.1 hu.2 hsT h₂)
    (fun _ _ ↦ Set.mem_univ _)
    ha s ⟨hts, le_rfl⟩

private lemma norm_flow_sub_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {T : ℝ} {L : NNReal}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) (hf₀ : LipschitzWith L f₀)
    {t s : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hsT : s ≤ T) (h : E) :
    ‖Φ s t h - h‖ ≤ gronwallBound 0 (L : ℝ) ‖f₀ h‖ (s - t) := by
  have hΦt : Φ t t h = h := (isODEFlowOn_iff.mp hFlow).1 t ht0 (hts.trans hsT) h
  have hcont : ContinuousOn (fun u ↦ Φ u t h - h) (Set.Icc t s) :=
    (continuousOn_flow_Icc hFlow ht0 hsT h).sub continuousOn_const
  have hderiv : ∀ u ∈ Set.Ico t s,
      HasDerivWithinAt (fun r ↦ Φ r t h - h) (f₀ (Φ u t h)) (Set.Ici u) u :=
    fun u hu ↦ (hasDerivWithinAt_Ici_of_flow hFlow ht0 hu.1 hu.2 hsT h).sub_const h
  have ha : ‖Φ t t h - h‖ ≤ 0 := by rw [hΦt, sub_self, norm_zero]
  have hbd : ∀ u ∈ Set.Ico t s, ‖f₀ (Φ u t h)‖ ≤ (L : ℝ) * ‖Φ u t h - h‖ + ‖f₀ h‖ := by
    intro u _
    have htri : ‖f₀ (Φ u t h)‖ ≤ ‖f₀ h‖ + ‖f₀ (Φ u t h) - f₀ h‖ := by
      simpa only [sub_add_cancel] using norm_le_norm_add_norm_sub' (f₀ (Φ u t h)) (f₀ h)
    have hlip : ‖f₀ (Φ u t h) - f₀ h‖ ≤ (L : ℝ) * ‖Φ u t h - h‖ := by
      simpa only [dist_eq_norm] using hf₀.dist_le_mul (Φ u t h) h
    linarith
  exact norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv ha hbd s ⟨hts, le_rfl⟩

private lemma gronwallBound_zero_mono_eps {K ε₁ ε₂ x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hε : ε₁ ≤ ε₂) : gronwallBound 0 K ε₁ x ≤ gronwallBound 0 K ε₂ x := by
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · simp only [gronwallBound_K0, zero_add]
    exact mul_le_mul_of_nonneg_right hε hx
  · simp only [gronwallBound_of_K_ne_0 hKpos.ne', zero_mul, zero_add]
    have hexp : 0 ≤ Real.exp (K * x) - 1 := by
      have : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx)
      linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε hK) hexp

private lemma continuousOn_comp_flow' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g) {t : ℝ} (ht0 : 0 ≤ t) (h : E) :
    ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T) :=
  hg.continuousOn.comp
    (fun u hu ↦ ((isODEFlowOn_iff.mp hFlow).2.2 t u ht0 hu.1 hu.2 h).continuousWithinAt)
    (Set.mapsTo_univ _ _)

private lemma bddAbove_payoff_image' {E : Type*}
    {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T t : ℝ} {h : E}
    (hcont : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T)) :
    BddAbove ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T) := by
  have hc : ContinuousOn (fun s ↦ g (Φ s t h) - c * (s - t)) (Set.Icc t T) :=
    hcont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  exact (isCompact_Icc.image_of_continuousOn hc).bddAbove

private lemma contValueFn_sub_le_of_lipschitzWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ} {L Kg : NNReal}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) (hf₀ : LipschitzWith L f₀)
    (hg : LipschitzWith Kg g) {t t' : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (ht'0 : 0 ≤ t') (ht'T : t' ≤ T) (h h' : E) :
    contValueFn Φ g c T h t - contValueFn Φ g c T h' t' ≤
      (Kg : ℝ) *
          (dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'|) *
          Real.exp ((L : ℝ) * T) +
        2 * |c| * |t - t'| := by
  have hg_cont : Continuous g := hg.continuous
  have hcont_t' : ContinuousOn (fun s ↦ g (Φ s t' h')) (Set.Icc t' T) :=
    continuousOn_comp_flow' hFlow hg_cont ht'0 h'
  have hbdd_t' : BddAbove ((fun s ↦ g (Φ s t' h') - c * (s - t')) '' Set.Icc t' T) :=
    bddAbove_payoff_image' hcont_t'
  have hne_t : ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T).Nonempty :=
    (Set.nonempty_Icc.mpr htT).image _
  rw [contValueFn_def, contValueFn_def, sub_le_iff_le_add]
  refine csSup_le hne_t ?_
  rintro _ ⟨s, hs, rfl⟩
  let s' : ℝ := max t' s
  have hs'_mem : s' ∈ Set.Icc t' T := ⟨le_max_left _ _, max_le ht'T hs.2⟩
  have hs'_sub : |s' - s| ≤ |t - t'| := by
    rw [abs_le]
    rcases le_total t' s with h1 | h1
    · have hs'_eq : s' = s := max_eq_right h1
      rw [hs'_eq, sub_self]
      exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    · have hs'_eq : s' = t' := max_eq_left h1
      rw [hs'_eq]
      constructor
      · linarith [h1, abs_nonneg (t - t')]
      · linarith [hs.1, le_abs_self (t' - t), abs_sub_comm t t']
  have hM_ge_h : ‖f₀ h‖ ≤ max ‖f₀ h‖ ‖f₀ h'‖ := le_max_left _ _
  have hM_ge_h' : ‖f₀ h'‖ ≤ max ‖f₀ h‖ ‖f₀ h'‖ := le_max_right _ _
  have hexp_ge1 : 1 ≤ Real.exp ((L : ℝ) * T) :=
    Real.one_le_exp (mul_nonneg L.coe_nonneg (ht0.trans htT))
  have hdist_flow :
      dist (Φ s t h) (Φ s' t' h') ≤
        (dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'|) *
          Real.exp ((L : ℝ) * T) := by
    rcases le_total t t' with htt' | ht't
    · have ht_abs : t' - t = |t - t'| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htt')]
      rcases le_total t' s with ht's | hst'
      · have hs'_eq : s' = s := max_eq_right ht's
        rw [hs'_eq]
        have hcomp : Φ s t h = Φ s t' (Φ t' t h) :=
          ((isODEFlowOn_iff.mp hFlow).2.1 t t' s ht0 htt' ht's hs.2 h).symm
        rw [hcomp]
        have h1 : dist (Φ s t' (Φ t' t h)) (Φ s t' h') ≤
            dist (Φ t' t h) h' * Real.exp ((L : ℝ) * (s - t')) :=
          dist_flow_le_of_lipschitzWith hFlow hf₀ ht'0 ht's hs.2 (Φ t' t h) h'
        have h2 : dist (Φ t' t h) h' ≤ dist (Φ t' t h) h + dist h h' := dist_triangle _ _ _
        have h3 : dist (Φ t' t h) h ≤
            gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'| := by
          rw [dist_eq_norm, ← ht_abs]
          exact (norm_flow_sub_self_le hFlow hf₀ ht0 htt' ht'T h).trans
            (gronwallBound_zero_mono_eps L.coe_nonneg (sub_nonneg.mpr htt') hM_ge_h)
        have h4 : Real.exp ((L : ℝ) * (s - t')) ≤ Real.exp ((L : ℝ) * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) L.coe_nonneg)
        have hnonneg : 0 ≤ dist (Φ t' t h) h' := dist_nonneg
        calc
          dist (Φ s t' (Φ t' t h)) (Φ s t' h') ≤ dist (Φ t' t h) h' * Real.exp ((L : ℝ) * T) :=
            h1.trans (mul_le_mul_of_nonneg_left h4 hnonneg)
          _ ≤ (dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'|) *
              Real.exp ((L : ℝ) * T) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · have hs'_eq : s' = t' := max_eq_left hst'
        rw [hs'_eq, (isODEFlowOn_iff.mp hFlow).1 t' ht'0 ht'T h']
        have htri : dist (Φ s t h) h' ≤ dist (Φ s t h) h + dist h h' := dist_triangle _ _ _
        have hgron : dist (Φ s t h) h ≤
            gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'| := by
          rw [dist_eq_norm]
          have h1 := norm_flow_sub_self_le hFlow hf₀ ht0 hs.1 hs.2 h
          have h2 := gronwallBound_mono (le_rfl : (0 : ℝ) ≤ 0) (norm_nonneg (f₀ h)) L.coe_nonneg
            (show s - t ≤ |t - t'| by rw [← ht_abs]; linarith)
          exact (h1.trans h2).trans
            (gronwallBound_zero_mono_eps L.coe_nonneg (abs_nonneg _) hM_ge_h)
        have hnonneg : 0 ≤ dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'| := by
          have := dist_nonneg (x := Φ s t h) (y := h)
          linarith [dist_nonneg (x := h) (y := h')]
        nlinarith
    · have ht_abs : t - t' = |t - t'| := (abs_of_nonneg (sub_nonneg.mpr ht't)).symm
      have hs'_eq : s' = s := max_eq_right (ht't.trans hs.1)
      rw [hs'_eq]
      have hcomp : Φ s t' h' = Φ s t (Φ t t' h') :=
        ((isODEFlowOn_iff.mp hFlow).2.1 t' t s ht'0 ht't hs.1 hs.2 h').symm
      rw [hcomp]
      have h1 : dist (Φ s t h) (Φ s t (Φ t t' h')) ≤
          dist h (Φ t t' h') * Real.exp ((L : ℝ) * (s - t)) :=
        dist_flow_le_of_lipschitzWith hFlow hf₀ ht0 hs.1 hs.2 h (Φ t t' h')
      have h2 : dist h (Φ t t' h') ≤ dist h h' + dist h' (Φ t t' h') := dist_triangle _ _ _
      have h3 : dist h' (Φ t t' h') ≤
          gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'| := by
        rw [dist_comm, dist_eq_norm, ← ht_abs]
        exact (norm_flow_sub_self_le hFlow hf₀ ht'0 ht't htT h').trans
          (gronwallBound_zero_mono_eps L.coe_nonneg (sub_nonneg.mpr ht't) hM_ge_h')
      have h4 : Real.exp ((L : ℝ) * (s - t)) ≤ Real.exp ((L : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) L.coe_nonneg)
      calc
        dist (Φ s t h) (Φ s t (Φ t t' h')) ≤ dist h (Φ t t' h') * Real.exp ((L : ℝ) * T) :=
          h1.trans (mul_le_mul_of_nonneg_left h4 dist_nonneg)
        _ ≤ (dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'|) *
            Real.exp ((L : ℝ) * T) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hg_diff : g (Φ s t h) - g (Φ s' t' h') ≤ (Kg : ℝ) * dist (Φ s t h) (Φ s' t' h') := by
    have hdist := hg.dist_le_mul (Φ s t h) (Φ s' t' h')
    rw [Real.dist_eq] at hdist
    exact (le_abs_self _).trans hdist
  have hc_diff : -c * (s - t) - (-c * (s' - t')) ≤ 2 * |c| * |t - t'| := by
    have heq : -c * (s - t) - (-c * (s' - t')) = c * ((s' - s) + (t - t')) := by ring
    rw [heq]
    calc
      c * ((s' - s) + (t - t')) ≤ |c * ((s' - s) + (t - t'))| := le_abs_self _
      _ = |c| * |(s' - s) + (t - t')| := abs_mul _ _
      _ ≤ |c| * (|s' - s| + |t - t'|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg c)
      _ ≤ |c| * (|t - t'| + |t - t'|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
      _ = 2 * |c| * |t - t'| := by ring
  have hle_sup : g (Φ s' t' h') - c * (s' - t') ≤ contValueFn Φ g c T h' t' := by
    rw [contValueFn_def]
    exact le_csSup hbdd_t' ⟨s', hs'_mem, rfl⟩
  rw [contValueFn_def] at hle_sup
  have hmul : (Kg : ℝ) * dist (Φ s t h) (Φ s' t' h') ≤
      (Kg : ℝ) *
        ((dist h h' + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h'‖) |t - t'|) *
          Real.exp ((L : ℝ) * T)) :=
    mul_le_mul_of_nonneg_left hdist_flow Kg.coe_nonneg
  linarith

/-- Joint continuity of `contValueFn Φ g c T` on `[0, T] × E` when `f₀` is globally Lipschitz
and `g` is globally Lipschitz. -/
theorem continuousOn_contValueFn_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → E} {Φ : ℝ → ℝ → E → E} {g : E → ℝ} {c T : ℝ} {L Kg : NNReal}
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T) (hf₀ : LipschitzWith L f₀)
    (hg : LipschitzWith Kg g) :
    ContinuousOn (fun q : ℝ × E ↦ contValueFn Φ g c T q.2 q.1) (Set.Icc 0 T ×ˢ Set.univ) := by
  intro q₀ hq₀
  rcases q₀ with ⟨t₀, h₀⟩
  rcases hq₀ with ⟨⟨ht₀0, ht₀T⟩, _⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max (‖f₀ h₀‖ + (L : ℝ)) ‖f₀ h₀‖
  have hM_ge_h₀ : ‖f₀ h₀‖ ≤ M := le_max_right _ _
  let B : ℝ → E → ℝ := fun t h ↦
    (Kg : ℝ) * (dist h h₀ + gronwallBound 0 (L : ℝ) M |t - t₀|) * Real.exp ((L : ℝ) * T) +
      2 * |c| * |t - t₀|
  have hB_cont : Continuous (fun q : ℝ × E ↦ B q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × E ↦ dist q.2 h₀) :=
      continuous_snd.dist continuous_const
    have h2 : Continuous (fun q : ℝ × E ↦ gronwallBound 0 (L : ℝ) M |q.1 - t₀|) := by
      rcases eq_or_lt_of_le (L.coe_nonneg : (0 : ℝ) ≤ L) with hL0 | hLpos
      · simp only [← hL0, gronwallBound_K0, zero_add]
        exact continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_const))
      · simp only [gronwallBound_of_K_ne_0 hLpos.ne', zero_mul, zero_add]
        exact continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_abs.comp (continuous_fst.sub continuous_const)))).sub continuous_const)
    have h3 : Continuous (fun q : ℝ × E ↦ 2 * |c| * |q.1 - t₀|) :=
      continuous_const.mul (continuous_abs.comp (continuous_fst.sub continuous_const))
    exact ((continuous_const.mul (h1.add h2)).mul continuous_const).add h3
  have hB_zero : B t₀ h₀ = 0 := by
    simp [B, dist_self, sub_self, gronwallBound_x0]
  have hB_lt : ∀ᶠ q : ℝ × E in 𝓝 (t₀, h₀), B q.1 q.2 < ε :=
    (hB_cont.continuousAt.tendsto.eventually (Iio_mem_nhds (by simpa [hB_zero] using hε)))
  have hball : ∀ᶠ q : ℝ × E in 𝓝 (t₀, h₀), dist q.2 h₀ < 1 :=
    (continuous_snd.dist continuous_const).continuousAt.tendsto.eventually
      (Iio_mem_nhds (by simp))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hB_lt, hball] with q hBq hq_ball hq_mem
  rcases q with ⟨t, h⟩
  rcases hq_mem with ⟨⟨ht0, htT⟩, _⟩
  dsimp only
  have hfh : ‖f₀ h‖ ≤ ‖f₀ h₀‖ + (L : ℝ) := by
    have htri : ‖f₀ h‖ ≤ ‖f₀ h₀‖ + ‖f₀ h - f₀ h₀‖ := by
      simpa only [sub_add_cancel] using norm_le_norm_add_norm_sub' (f₀ h) (f₀ h₀)
    have hlip : ‖f₀ h - f₀ h₀‖ ≤ (L : ℝ) * dist h h₀ := by
      simpa only [dist_eq_norm] using hf₀.dist_le_mul h h₀
    have hmul : (L : ℝ) * dist h h₀ ≤ (L : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hq_ball.le L.coe_nonneg
    linarith
  have hmax_le : max ‖f₀ h‖ ‖f₀ h₀‖ ≤ M := max_le (hfh.trans (le_max_left _ _)) hM_ge_h₀
  have h1 := contValueFn_sub_le_of_lipschitzWith (c := c) hFlow hf₀ hg ht0 htT ht₀0 ht₀T h h₀
  have h2 := contValueFn_sub_le_of_lipschitzWith (c := c) hFlow hf₀ hg ht₀0 ht₀T ht0 htT h₀ h
  have hgron_le : gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h₀‖) |t - t₀| ≤
      gronwallBound 0 (L : ℝ) M |t - t₀| :=
    gronwallBound_zero_mono_eps L.coe_nonneg (abs_nonneg _) hmax_le
  have hexp_pos : 0 ≤ Real.exp ((L : ℝ) * T) := (Real.exp_pos _).le
  have hbd1 : contValueFn Φ g c T h t - contValueFn Φ g c T h₀ t₀ ≤ B t h := by
    have hm : (Kg : ℝ) * (dist h h₀ + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h₀‖) |t - t₀|) *
        Real.exp ((L : ℝ) * T) ≤
        (Kg : ℝ) * (dist h h₀ + gronwallBound 0 (L : ℝ) M |t - t₀|) * Real.exp ((L : ℝ) * T) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgron_le) Kg.coe_nonneg) hexp_pos
    exact h1.trans (add_le_add hm le_rfl)
  have hbd2 : contValueFn Φ g c T h₀ t₀ - contValueFn Φ g c T h t ≤ B t h := by
    rw [dist_comm h₀ h, max_comm ‖f₀ h₀‖ ‖f₀ h‖, abs_sub_comm t₀ t] at h2
    have hm : (Kg : ℝ) * (dist h h₀ + gronwallBound 0 (L : ℝ) (max ‖f₀ h‖ ‖f₀ h₀‖) |t - t₀|) *
        Real.exp ((L : ℝ) * T) ≤
        (Kg : ℝ) * (dist h h₀ + gronwallBound 0 (L : ℝ) M |t - t₀|) * Real.exp ((L : ℝ) * T) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hgron_le) Kg.coe_nonneg) hexp_pos
    exact h2.trans (add_le_add hm le_rfl)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Uniqueness of `contValueFn` as viscosity solution (Remark 7.1, `neurips_2025.tex:380-385`)**:
on `EuclideanSpace ℝ (Fin d)` over `[0, T]` (`0 < T`), for an autonomous Lipschitz vector field
`f₀` generating `Φ` (`IsODEFlowOn`) and a bounded Lipschitz utility `g`, `contValueFn Φ g c T` is
the unique continuous linearly-growing viscosity solution of the HJB variational inequality
(Eq. (14)) with terminal condition `V h T = g h`. -/
theorem contValueFn_eq_of_isHJBVariationalSolutionOn {d : ℕ} {T gMin gMax M c : ℝ}
    {L Kg : NNReal}
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hT : 0 < T) (hf₀ : LipschitzWith L f₀)
    (hFlow : IsODEFlowOn (fun h _ ↦ f₀ h) Φ T)
    (hg_bdd : IsBoundedUtility g gMin gMax) (hg_lip : LipschitzWith Kg g)
    (hV_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ V q.2 q.1)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hV_growth : ∀ t ∈ Set.Icc 0 T, ∀ h, |V h t| ≤ M * (1 + ‖h‖))
    (hV_sol : IsHJBVariationalSolutionOn (fun h _ ↦ f₀ h) g c (Set.Ioo 0 T) Set.univ V)
    (hV_term : ∀ h, V h T = g h) :
    ∀ t ∈ Set.Icc 0 T, ∀ h, V h t = contValueFn Φ g c T h t := by
  have hg_cont : Continuous g := hg_lip.continuous
  have hcont_val :
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ contValueFn Φ g c T q.2 q.1)
        (Set.Icc 0 T ×ˢ Set.univ) :=
    continuousOn_contValueFn_of_lipschitzWith hFlow hf₀ hg_lip
  let M' : ℝ := max M 0 + max |gMin| |gMax| + |c| * T
  have hgrowth_both : ∀ t ∈ Set.Icc 0 T, ∀ h,
      |V h t| + |contValueFn Φ g c T h t| ≤ M' * (1 + ‖h‖) := by
    intro t ht h
    have hV_bd : |V h t| ≤ max M 0 * (1 + ‖h‖) :=
      (hV_growth t ht h).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
    have hval_bd : |contValueFn Φ g c T h t| ≤ max |gMin| |gMax| + |c| * T := by
      have hcont_s : ContinuousOn (fun s ↦ g (Φ s t h)) (Set.Icc t T) :=
        hg_cont.continuousOn.comp (continuousOn_flow_Icc hFlow ht.1 le_rfl h)
          (Set.mapsTo_univ _ _)
      have hne : ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T).Nonempty :=
        (Set.nonempty_Icc.mpr ht.2).image _
      have hbdd : BddAbove ((fun s ↦ g (Φ s t h) - c * (s - t)) '' Set.Icc t T) :=
        bddAbove_payoff_image' hcont_s
      rw [abs_le]
      constructor
      · have hle_base := le_contValueFn hFlow hg_cont (c := c) h ht.1 ht.2
        have h1 : gMin ≤ g h := (hg_bdd h).1
        have h2 : -(max |gMin| |gMax| + |c| * T) ≤ gMin := by
          have : -max |gMin| |gMax| ≤ -|gMin| := neg_le_neg (le_max_left _ _)
          have : -|gMin| ≤ gMin := neg_abs_le gMin
          have : 0 ≤ |c| * T := mul_nonneg (abs_nonneg c) hT.le
          linarith
        linarith
      · rw [contValueFn_def]
        refine csSup_le hne ?_
        rintro _ ⟨s, hs, rfl⟩
        have h1 : g (Φ s t h) ≤ max |gMin| |gMax| :=
          (hg_bdd _).2.trans ((le_abs_self _).trans (le_max_right _ _))
        have h2 : -c * (s - t) ≤ |c| * T := by
          have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
          have hstT : s - t ≤ T := by linarith [ht.1, hs.2]
          calc
            -c * (s - t) ≤ |(-c) * (s - t)| := le_abs_self _
            _ = |c| * (s - t) := by rw [abs_mul, abs_neg, abs_of_nonneg hst]
            _ ≤ |c| * T := mul_le_mul_of_nonneg_left hstT (abs_nonneg c)
        linarith
    have hval_bd' : |contValueFn Φ g c T h t| ≤ (max |gMin| |gMax| + |c| * T) * (1 + ‖h‖) :=
      hval_bd.trans (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg h]))
    linarith
  exact hjb_viscosity_uniqueness hT hf₀ hg_cont hV_cont hcont_val hgrowth_both
    hV_sol (hjb_viscosity_solution hFlow hg_cont)
    (fun h ↦ (hV_term h).trans (contValueFn_terminal hFlow hT.le h).symm)

private def nonLipField (h : ℝ) (_ : ℝ) : ℝ :=
  2 * Real.sqrt (max 0 h)

private def nonLipFlow1 (s t h : ℝ) : ℝ :=
  if 0 ≤ h then (Real.sqrt h + (s - t)) ^ 2 else h

private def nonLipFlow2 (s t h : ℝ) : ℝ :=
  if 0 < h then (Real.sqrt h + (s - t)) ^ 2 else h

private lemma isODEFlowOn_nonLipFlow1 : IsODEFlowOn nonLipField nonLipFlow1 1 := by
  rw [isODEFlowOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t _ _ h
    simp only [nonLipFlow1, sub_self, add_zero]
    split_ifs with hh
    · exact Real.sq_sqrt hh
    · rfl
  · intro t r s _ htr hrs _ h
    simp only [nonLipFlow1]
    by_cases hh : 0 ≤ h
    · have hrt : 0 ≤ r - t := sub_nonneg.mpr htr
      have h1 : 0 ≤ (Real.sqrt h + (r - t)) ^ 2 := sq_nonneg _
      have h2 : Real.sqrt ((Real.sqrt h + (r - t)) ^ 2) = Real.sqrt h + (r - t) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg h) hrt)
      simp only [hh, ↓reduceIte, h1, h2]
      congr 1
      ring
    · simp only [hh, ↓reduceIte]
  · intro t s _ hts _ h
    simp only [nonLipFlow1]
    by_cases hh : 0 ≤ h
    · have heq : (fun u ↦ if 0 ≤ h then (Real.sqrt h + (u - t)) ^ 2 else h) =
          (fun u ↦ (Real.sqrt h + (u - t)) ^ 2) := by
        ext u; simp only [hh, ↓reduceIte]
      rw [heq]
      simp only [hh, ↓reduceIte]
      have hsqrt : Real.sqrt (max 0 ((Real.sqrt h + (s - t)) ^ 2)) = Real.sqrt h + (s - t) := by
        rw [max_eq_right (sq_nonneg _)]
        exact Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg h) (sub_nonneg.mpr hts))
      have hd : HasDerivAt (fun u ↦ (Real.sqrt h + (u - t)) ^ 2)
          (2 * (Real.sqrt h + (s - t))) s := by
        have hlin : HasDerivAt (fun u ↦ Real.sqrt h + (u - t)) 1 s :=
          ((hasDerivAt_id s).sub_const t).const_add (Real.sqrt h)
        simpa only [pow_two, one_mul, mul_one, two_mul] using hlin.fun_mul hlin
      have hf_eq : nonLipField ((Real.sqrt h + (s - t)) ^ 2) s = 2 * (Real.sqrt h + (s - t)) := by
        rw [nonLipField, hsqrt]
      rw [hf_eq]
      exact hd.hasDerivWithinAt
    · have heq : (fun u ↦ if 0 ≤ h then (Real.sqrt h + (u - t)) ^ 2 else h) =
          (fun _ ↦ h) := by
        ext u; simp only [hh, ↓reduceIte]
      rw [heq]
      simp only [hh, ↓reduceIte]
      have hf_eq : nonLipField h s = 0 := by
        rw [nonLipField, max_eq_left (le_of_not_ge hh), Real.sqrt_zero, mul_zero]
      rw [hf_eq]
      exact hasDerivWithinAt_const s _ h

private lemma isODEFlowOn_nonLipFlow2 : IsODEFlowOn nonLipField nonLipFlow2 1 := by
  rw [isODEFlowOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t _ _ h
    simp only [nonLipFlow2, sub_self, add_zero]
    split_ifs with hh
    · exact Real.sq_sqrt hh.le
    · rfl
  · intro t r s _ htr hrs _ h
    simp only [nonLipFlow2]
    by_cases hh : 0 < h
    · have hrt : 0 ≤ r - t := sub_nonneg.mpr htr
      have hpos : 0 < Real.sqrt h + (r - t) := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hh) hrt
      have h1 : 0 < (Real.sqrt h + (r - t)) ^ 2 := sq_pos_of_pos hpos
      have h2 : Real.sqrt ((Real.sqrt h + (r - t)) ^ 2) = Real.sqrt h + (r - t) :=
        Real.sqrt_sq hpos.le
      simp only [hh, ↓reduceIte, h1, h2]
      congr 1
      ring
    · simp only [hh, ↓reduceIte]
  · intro t s _ hts _ h
    simp only [nonLipFlow2]
    by_cases hh : 0 < h
    · have heq : (fun u ↦ if 0 < h then (Real.sqrt h + (u - t)) ^ 2 else h) =
          (fun u ↦ (Real.sqrt h + (u - t)) ^ 2) := by
        ext u; simp only [hh, ↓reduceIte]
      rw [heq]
      simp only [hh, ↓reduceIte]
      have hsqrt : Real.sqrt (max 0 ((Real.sqrt h + (s - t)) ^ 2)) = Real.sqrt h + (s - t) := by
        rw [max_eq_right (sq_nonneg _)]
        exact Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg h) (sub_nonneg.mpr hts))
      have hd : HasDerivAt (fun u ↦ (Real.sqrt h + (u - t)) ^ 2)
          (2 * (Real.sqrt h + (s - t))) s := by
        have hlin : HasDerivAt (fun u ↦ Real.sqrt h + (u - t)) 1 s :=
          ((hasDerivAt_id s).sub_const t).const_add (Real.sqrt h)
        simpa only [pow_two, one_mul, mul_one, two_mul] using hlin.fun_mul hlin
      have hf_eq : nonLipField ((Real.sqrt h + (s - t)) ^ 2) s = 2 * (Real.sqrt h + (s - t)) := by
        rw [nonLipField, hsqrt]
      rw [hf_eq]
      exact hd.hasDerivWithinAt
    · have heq : (fun u ↦ if 0 < h then (Real.sqrt h + (u - t)) ^ 2 else h) =
          (fun _ ↦ h) := by
        ext u; simp only [hh, ↓reduceIte]
      rw [heq]
      simp only [hh, ↓reduceIte]
      have hf_eq : nonLipField h s = 0 := by
        rw [nonLipField, max_eq_left (le_of_not_gt hh), Real.sqrt_zero, mul_zero]
      rw [hf_eq]
      exact hasDerivWithinAt_const s _ h

/-- Counterexample showing that without regularity/Lipschitz and ODE-uniqueness conditions,
Remark 7.1's viscosity uniqueness claim (`neurips_2025.tex:380-385`) fails: the non-Lipschitz
continuous vector field `f(h, t) = 2 * sqrt(max 0 h)` on `ℝ` admits two distinct `IsODEFlowOn`
flows `Φ₁, Φ₂`, producing two distinct viscosity solutions `V₁ ≠ V₂` of `IsHJBVariationalSolutionOn`
with bounded continuous utility `g` and identical terminal condition `V₁ h 1 = g h = V₂ h 1`. -/
theorem not_unique_hjb_viscosity_solution_without_regularity :
    ∃ (f : ℝ → ℝ → ℝ) (Φ₁ Φ₂ : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ),
      Continuous (fun q : ℝ × ℝ ↦ f q.1 q.2) ∧
      Continuous g ∧
      IsBoundedUtility g 0 1 ∧
      IsODEFlowOn f Φ₁ 1 ∧
      IsODEFlowOn f Φ₂ 1 ∧
      IsHJBVariationalSolutionOn f g (1 / 2) (Set.Ioo 0 1) Set.univ
        (contValueFn Φ₁ g (1 / 2) 1) ∧
      IsHJBVariationalSolutionOn f g (1 / 2) (Set.Ioo 0 1) Set.univ
        (contValueFn Φ₂ g (1 / 2) 1) ∧
      (∀ h, contValueFn Φ₁ g (1 / 2) 1 h 1 = g h) ∧
      (∀ h, contValueFn Φ₂ g (1 / 2) 1 h 1 = g h) ∧
      contValueFn Φ₁ g (1 / 2) 1 0 (1 / 4) ≠ contValueFn Φ₂ g (1 / 2) 1 0 (1 / 4) := by
  let g : ℝ → ℝ := fun h ↦ min 1 (max 0 h)
  have hg_cont : Continuous g :=
    continuous_const.min (continuous_const.max continuous_id)
  have hg_bdd : IsBoundedUtility g 0 1 := by
    intro h
    exact ⟨le_min zero_le_one (le_max_left 0 h), min_le_left 1 _⟩
  have hf_cont : Continuous (fun q : ℝ × ℝ ↦ nonLipField q.1 q.2) :=
    continuous_const.mul ((continuous_const.max continuous_fst).sqrt)
  have h1 := isODEFlowOn_nonLipFlow1
  have h2 := isODEFlowOn_nonLipFlow2
  refine ⟨nonLipField, nonLipFlow1, nonLipFlow2, g, hf_cont, hg_cont, hg_bdd, h1, h2,
    hjb_viscosity_solution h1 hg_cont, hjb_viscosity_solution h2 hg_cont,
    fun h ↦ contValueFn_terminal h1 zero_le_one h,
    fun h ↦ contValueFn_terminal h2 zero_le_one h, ?_⟩
  have hv1 : 3 / 16 ≤ contValueFn nonLipFlow1 g (1 / 2) 1 0 (1 / 4) := by
    have hcont : ContinuousOn (fun s ↦ g (nonLipFlow1 s (1 / 4) 0)) (Set.Icc (1 / 4) 1) :=
      continuousOn_comp_flow' h1 hg_cont (by norm_num) 0
    have hle := le_csSup (bddAbove_payoff_image' (c := 1 / 2) hcont)
      ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    dsimp only at hle
    rw [← contValueFn_def] at hle
    have hflow1 : nonLipFlow1 1 (1 / 4) 0 = 9 / 16 := by
      simp [nonLipFlow1]
      norm_num
    rw [hflow1] at hle
    have hg1 : g (9 / 16 : ℝ) = 9 / 16 := by
      simp only [g]
      norm_num
    rw [hg1] at hle
    linarith
  have hv2 : contValueFn nonLipFlow2 g (1 / 2) 1 0 (1 / 4) = 0 := by
    have hle_zero : contValueFn nonLipFlow2 g (1 / 2) 1 0 (1 / 4) ≤ 0 := by
      rw [contValueFn_def]
      refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (1 / 4 : ℝ) ≤ 1)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      have hflow2 : nonLipFlow2 s (1 / 4) 0 = 0 := by simp [nonLipFlow2]
      have hg0 : g 0 = 0 := by simp [g]
      dsimp only
      rw [hflow2, hg0]
      linarith [hs.1]
    have hge_zero : 0 ≤ contValueFn nonLipFlow2 g (1 / 2) 1 0 (1 / 4) := by
      have h := le_contValueFn h2 hg_cont (c := 1 / 2) (T := (1 : ℝ)) 0 (t := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)
      simpa [g] using h
    exact le_antisymm hle_zero hge_zero
  linarith

end ViscosityUniqueness

/-! ### Section 2: Free-Boundary Simultaneous Vanishing and Counterexamples -/

section FreeBoundaryAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Simultaneous vanishing on the free boundary under `C^1` regularity** (Remark 7.1,
`neurips_2025.tex:394-395`): if `V = contValueFn Φ g c T` is `C^1` on `(0, T) × E` and `f` and
`g` are continuous, then at every free-boundary point `p ∈ freeBoundary V g T` with `0 < p.2 < T`,
both terms in Eq. (14) vanish simultaneously. -/
theorem hjb_simultaneous_vanishing_on_freeBoundary {f : E → ℝ → E} {Φ : ℝ → ℝ → E → E}
    {g : E → ℝ} {c T : ℝ}
    (hFlow : IsODEFlowOn f Φ T) (hg : Continuous g)
    (hf : Continuous (fun q : E × ℝ ↦ f q.1 q.2))
    (hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ contValueFn Φ g c T q.2 q.1)
      (Set.Ioo 0 T ×ˢ Set.univ))
    {p : E × ℝ} (hp : p ∈ freeBoundary (contValueFn Φ g c T) g T)
    (hp0 : 0 < p.2) (hpT : p.2 < T) :
    deriv (fun s ↦ contValueFn Φ g c T p.1 s) p.2 +
      ⟪gradient (fun x ↦ contValueFn Φ g c T x p.2) p.1, f p.1 p.2⟫_ℝ - c = 0 ∧
      g p.1 - contValueFn Φ g c T p.1 p.2 = 0 := by
  let V := contValueFn Φ g c T
  let u : ℝ × E → ℝ := fun q ↦ V q.2 q.1
  let D : E × ℝ → ℝ := fun q ↦
    deriv (fun s ↦ V q.1 s) q.2 + ⟪gradient (fun x ↦ V x q.2) q.1, f q.1 q.2⟫_ℝ - c
  have hIoo_open : IsOpen (Set.Ioo 0 T ×ˢ (Set.univ : Set E)) :=
    isOpen_Ioo.prod isOpen_univ
  have hswap_at : ContinuousAt (fun q : E × ℝ ↦ (q.2, q.1)) p :=
    (continuous_snd.prodMk continuous_fst).continuousAt
  have hp_mem : (p.2, p.1) ∈ Set.Ioo 0 T ×ˢ (Set.univ : Set E) := ⟨⟨hp0, hpT⟩, Set.mem_univ _⟩
  have hp_cd : ContDiffAt ℝ 1 u (p.2, p.1) :=
    hV_cd.contDiffAt (hIoo_open.mem_nhds hp_mem)
  have hV_at : ContinuousAt (Function.uncurry V) p :=
    ContinuousAt.comp (g := u) (f := fun q : E × ℝ ↦ (q.2, q.1)) hp_cd.continuousAt hswap_at
  have heq_obs : g p.1 - V p.1 p.2 = 0 :=
    sub_eq_zero.mpr (eq_on_freeBoundary hV_at hg hp hp0 hpT).symm
  refine ⟨?_, heq_obs⟩
  have hfderiv_cont : ContinuousOn (fderiv ℝ u) (Set.Ioo 0 T ×ˢ Set.univ) :=
    hV_cd.continuousOn_fderiv_of_isOpen hIoo_open le_rfl
  have hfderiv_at : ContinuousAt (fun q : E × ℝ ↦ fderiv ℝ u (q.2, q.1)) p :=
    ContinuousAt.comp (g := fderiv ℝ u) (f := fun q : E × ℝ ↦ (q.2, q.1))
      (hfderiv_cont.continuousAt (hIoo_open.mem_nhds hp_mem)) hswap_at
  have hD_eq : ∀ q : E × ℝ, q.2 ∈ Set.Ioo 0 T →
      D q = fderiv ℝ u (q.2, q.1) (1, 0) +
        ⟪(InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ u (q.2, q.1) ∘L ContinuousLinearMap.inr ℝ ℝ E), f q.1 q.2⟫_ℝ - c := by
    intro q hq
    have hq_cd : ContDiffAt ℝ 1 u (q.2, q.1) :=
      hV_cd.contDiffAt (hIoo_open.mem_nhds ⟨hq, Set.mem_univ _⟩)
    have hq_diff : DifferentiableAt ℝ u (q.2, q.1) := hq_cd.differentiableAt one_ne_zero
    have ht_line : HasDerivAt (fun s : ℝ ↦ (s, q.1)) (1, 0) q.2 :=
      (hasDerivAt_id q.2).prodMk (hasDerivAt_const q.2 q.1)
    have ht_deriv : deriv (fun s ↦ V q.1 s) q.2 = fderiv ℝ u (q.2, q.1) (1, 0) := by
      have hcomp := hq_diff.hasFDerivAt.comp_hasDerivAt q.2 ht_line
      exact hcomp.deriv
    have hx_line : HasFDerivAt (fun x : E ↦ (q.2, x)) (ContinuousLinearMap.inr ℝ ℝ E) q.1 :=
      (hasFDerivAt_const q.2 q.1).prodMk (hasFDerivAt_id q.1)
    have hx_fderiv : fderiv ℝ (fun x ↦ V x q.2) q.1 =
        fderiv ℝ u (q.2, q.1) ∘L ContinuousLinearMap.inr ℝ ℝ E :=
      (hq_diff.hasFDerivAt.comp q.1 hx_line).fderiv
    simp only [D, ht_deriv, gradient, hx_fderiv]
  let D' : E × ℝ → ℝ := fun q ↦
    fderiv ℝ u (q.2, q.1) (1, 0) +
      ⟪(InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ u (q.2, q.1) ∘L ContinuousLinearMap.inr ℝ ℝ E), f q.1 q.2⟫_ℝ - c
  have hD'_cont : ContinuousAt D' p := by
    have h1 : ContinuousAt (fun q : E × ℝ ↦ fderiv ℝ u (q.2, q.1) (1, 0)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp hfderiv_at
    have h2 : ContinuousAt (fun q : E × ℝ ↦
        (InnerProductSpace.toDual ℝ E).symm
          (fderiv ℝ u (q.2, q.1) ∘L ContinuousLinearMap.inr ℝ ℝ E)) p := by
      have hcomp : ContinuousAt (fun q : E × ℝ ↦
          fderiv ℝ u (q.2, q.1) ∘L ContinuousLinearMap.inr ℝ ℝ E) p :=
        ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp hfderiv_at
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hcomp
    exact ((h1.add (h2.inner hf.continuousAt)).sub continuousAt_const)
  have hclosure : p ∈ closure (continuationRegion V g T) := (mem_freeBoundary_iff.mp hp).1
  have hne : (𝓝[continuationRegion V g T] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hstrip : ∀ᶠ q in 𝓝[continuationRegion V g T] p, q.2 ∈ Set.Ioo 0 T :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hp0, hpT⟩)
  have hzero_ev : ∀ᶠ q in 𝓝[continuationRegion V g T] p, D' q = 0 := by
    filter_upwards [self_mem_nhdsWithin, hstrip] with q hqC hqIoo
    have hq_cd : ContDiffAt ℝ 1 u (q.2, q.1) :=
      hV_cd.contDiffAt (hIoo_open.mem_nhds ⟨hqIoo, Set.mem_univ _⟩)
    have hq_diffV : DifferentiableAt ℝ (Function.uncurry V) q := by
      have hswap : DifferentiableAt ℝ (fun r : E × ℝ ↦ (r.2, r.1)) q :=
        differentiableAt_snd.prodMk differentiableAt_fst
      exact (hq_cd.differentiableAt one_ne_zero).comp q hswap
    have h_eq := hjb_eq_on_continuation hFlow hg hqC hqIoo.2 hq_diffV
    have hD0 : D q = 0 := by
      dsimp only [D]
      linarith
    dsimp only [D']
    rw [← hD_eq q hqIoo, hD0]
  have hD'_p : D' p = 0 :=
    tendsto_nhds_unique (hD'_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (by filter_upwards [hzero_ev] with q hq; exact hq.symm))
  change D p = 0
  rw [hD_eq p ⟨hp0, hpT⟩]
  exact hD'_p

private def linearShiftField (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private def linearShiftFlow (s t : ℝ) (h : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  h + (s - t) • EuclideanSpace.single 0 1

private lemma isODEFlowOn_linearShift : IsODEFlowOn linearShiftField linearShiftFlow 1 := by
  rw [isODEFlowOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t _ _ h; simp [linearShiftFlow]
  · intro t r s _ _ _ _ h
    simp only [linearShiftFlow, add_assoc, ← add_smul]
    congr 2
    ring
  · intro t s _ _ _ h
    have h1 : HasDerivAt (fun u ↦ h + (u - t) • EuclideanSpace.single (0 : Fin 1) 1)
        ((1 : ℝ) • EuclideanSpace.single (0 : Fin 1) 1) s := by
      have hu : HasDerivAt (fun u : ℝ ↦ u - t) 1 s := (hasDerivAt_id s).sub_const t
      simpa using (hu.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).const_add h
    simpa [linearShiftFlow, linearShiftField] using h1.hasDerivWithinAt

private lemma linearShiftField_ne_zero : linearShiftField ≠ 0 := by
  intro h0
  have := congrFun (congrFun h0 0) 0
  simp [linearShiftField] at this

private lemma linearShiftFlow_apply_zero (s t : ℝ) (h : EuclideanSpace ℝ (Fin 1)) :
    (linearShiftFlow s t h) 0 = h 0 + (s - t) := by
  simp [linearShiftFlow]

private def quadNeg1D (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -(1 / 2 : ℝ) * (h 0) ^ 2

private def quadNeg1DPiecewise (t : ℝ) (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if -1 ≤ h 0 then -(1 / 2 : ℝ) * (h 0) ^ 2
  else if t - 2 ≤ h 0 then h 0 + 1 / 2
  else -(1 / 2 : ℝ) * (h 0 + (1 - t)) ^ 2 - (1 - t)

private lemma continuous_quadNeg1D : Continuous quadNeg1D := by
  have hproj : Continuous (fun h : EuclideanSpace ℝ (Fin 1) ↦ h 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous
  exact continuous_const.mul (hproj.pow 2)

private lemma contValueFn_quadNeg1D_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : EuclideanSpace ℝ (Fin 1)) :
    contValueFn linearShiftFlow quadNeg1D 1 1 h t = quadNeg1DPiecewise t h := by
  have hFlow := isODEFlowOn_linearShift
  have hg := continuous_quadNeg1D
  have hcont : ContinuousOn (fun s ↦ quadNeg1D (linearShiftFlow s t h)) (Set.Icc t 1) :=
    continuousOn_comp_flow' hFlow hg ht0 h
  have hne : ((fun s ↦ quadNeg1D (linearShiftFlow s t h) - 1 * (s - t)) ''
      Set.Icc t 1).Nonempty := (Set.nonempty_Icc.mpr ht1).image _
  have hbdd := bddAbove_payoff_image' (c := 1) hcont
  by_cases h1 : -1 ≤ h 0
  · simp only [quadNeg1DPiecewise, h1, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · rw [contValueFn_def]
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only; rw [quadNeg1D, linearShiftFlow_apply_zero, one_mul]
      have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
      nlinarith
    · simpa [quadNeg1D] using le_contValueFn hFlow hg (c := 1) h ht0 ht1
  · by_cases h2 : t - 2 ≤ h 0
    · simp only [quadNeg1DPiecewise, h1, ↓reduceIte, h2]
      refine le_antisymm ?_ ?_
      · rw [contValueFn_def]
        refine csSup_le hne ?_
        rintro _ ⟨s, _, rfl⟩
        dsimp only; rw [quadNeg1D, linearShiftFlow_apply_zero, one_mul]
        nlinarith [sq_nonneg (h 0 + (s - t) + 1)]
      · rw [contValueFn_def]
        have hle := le_csSup hbdd ⟨t - (h 0 + 1), ⟨by linarith, by linarith⟩, rfl⟩
        dsimp only at hle; rw [quadNeg1D, linearShiftFlow_apply_zero, one_mul] at hle
        linarith
    · simp only [quadNeg1DPiecewise, h1, ↓reduceIte, h2]
      refine le_antisymm ?_ ?_
      · rw [contValueFn_def]
        refine csSup_le hne ?_
        rintro _ ⟨s, hs, rfl⟩
        dsimp only; rw [quadNeg1D, linearShiftFlow_apply_zero, one_mul]
        have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have hneg : 2 * h 0 + 3 + s - 2 * t ≤ 0 := by linarith [hs.2]
        nlinarith
      · rw [contValueFn_def]
        have hle := le_csSup hbdd ⟨1, ⟨ht1, le_rfl⟩, rfl⟩
        dsimp only at hle; rwa [quadNeg1D, linearShiftFlow_apply_zero, one_mul] at hle

private def posPartSq (y : ℝ) : ℝ :=
  (max 0 y) ^ 2

private lemma hasDerivAt_posPartSq (y : ℝ) : HasDerivAt posPartSq (2 * max 0 y) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hev : posPartSq =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [posPartSq, max_eq_left hz.le]
    rw [max_eq_left hy.le, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero' (g := fun z : ℝ ↦ |z|)
      (Eventually.of_forall fun z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
      ?_ ?_
    · refine Eventually.of_forall fun z ↦ ?_
      simp only [posPartSq, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, mul_zero,
        Real.norm_eq_abs]
      have hsq : (max 0 z) ^ 2 ≤ z ^ 2 := by
        by_cases hz : 0 ≤ z
        · rw [max_eq_right hz]
        · rw [max_eq_left (le_of_not_ge hz), zero_pow two_ne_zero]; exact sq_nonneg z
      have h1 : |z|⁻¹ * |(max 0 z) ^ 2| ≤ |z|⁻¹ * z ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg (max 0 z))]
        exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg _))
      have h2 : |z|⁻¹ * z ^ 2 = |z| := by
        by_cases hz : z = 0
        · simp [hz]
        · rw [← sq_abs z]; field_simp
      exact h1.trans_eq h2
    · simpa using continuous_abs.tendsto (0 : ℝ)
  · have hev : posPartSq =ᶠ[𝓝 y] fun z ↦ z ^ 2 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [posPartSq, max_eq_right hz.le]
    rw [max_eq_right hy.le]
    simpa using (hasDerivAt_pow 2 y).congr_of_eventuallyEq hev

private lemma contDiff_posPartSq : ContDiff ℝ 1 posPartSq := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiff_succ_iff_hasFDerivAt]
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun z ↦ (2 * max 0 z) • ContinuousLinearMap.id ℝ ℝ
  have hL_cont : Continuous L :=
    (continuous_const.mul (continuous_const.max continuous_id)).smul continuous_const
  refine ⟨L, (contDiffOn_univ.mp (contDiffOn_zero.mpr hL_cont.continuousOn)), fun z ↦ ?_⟩
  convert (hasDerivAt_posPartSq z).hasFDerivAt using 1
  ext; simp [L]

private lemma quadNeg1DPiecewise_eq_posPartSq {t : ℝ} (ht1 : t ≤ 1)
    (h : EuclideanSpace ℝ (Fin 1)) :
    quadNeg1DPiecewise t h =
      -(1 / 2 : ℝ) * (h 0) ^ 2 + (1 / 2 : ℝ) * posPartSq (-1 - h 0) -
        (1 / 2 : ℝ) * posPartSq (t - 2 - h 0) := by
  by_cases h1 : -1 ≤ h 0
  · have h2' : t - 2 - h 0 ≤ 0 := by linarith
    simp [quadNeg1DPiecewise, h1, posPartSq, max_eq_left h2']
  · by_cases h2 : t - 2 ≤ h 0
    · have h1' : 0 ≤ -1 - h 0 := by linarith
      simp [quadNeg1DPiecewise, h1, h2, posPartSq, max_eq_right h1']; ring
    · have h1' : 0 ≤ -1 - h 0 := by linarith
      have h2' : 0 ≤ t - 2 - h 0 := by linarith
      simp [quadNeg1DPiecewise, h1, h2, posPartSq, max_eq_right h1', max_eq_right h2']; ring

/-- Non-vacuity witness for `hjb_simultaneous_vanishing_on_freeBoundary`: on
`EuclideanSpace ℝ (Fin 1)`, with `f ≡ e₀`, `g(h) = -(1/2) * (h 0)^2`, `c = 1`, `T = 1`, the value
function `V = contValueFn Φ g 1 1` is `C^1` on `(0, 1) × E`, `(-e₀, 1/2) ∈ freeBoundary V g 1`,
and `hjb_simultaneous_vanishing_on_freeBoundary` applies non-vacuously at `(-e₀, 1/2)`. -/
theorem exists_hjb_simultaneous_vanishing_witness_fin1 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) × ℝ),
      IsODEFlowOn f Φ 1 ∧
      f ≠ 0 ∧
      Continuous g ∧
      Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f q.1 q.2) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ contValueFn Φ g 1 1 q.2 q.1)
        (Set.Ioo 0 1 ×ˢ Set.univ) ∧
      p ∈ freeBoundary (contValueFn Φ g 1 1) g 1 ∧
      0 < p.2 ∧ p.2 < 1 ∧
      deriv (fun s ↦ contValueFn Φ g 1 1 p.1 s) p.2 +
        ⟪gradient (fun x ↦ contValueFn Φ g 1 1 x p.2) p.1, f p.1 p.2⟫_ℝ - 1 = 0 ∧
      g p.1 - contValueFn Φ g 1 1 p.1 p.2 = 0 := by
  let V := contValueFn linearShiftFlow quadNeg1D 1 1
  have hFlow := isODEFlowOn_linearShift
  have hg := continuous_quadNeg1D
  have hf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ linearShiftField q.1 q.2) :=
    continuous_const
  have hV_cd : ContDiffOn ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ V q.2 q.1)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
    let pSnd : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      proj₀.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))
    let pFst : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))
    have h1 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        -(1 / 2 : ℝ) * (pSnd q) ^ 2) :=
      contDiff_const.mul (pSnd.contDiff.pow 2)
    have h2 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * posPartSq (-1 - pSnd q)) :=
      contDiff_const.mul (contDiff_posPartSq.comp (contDiff_const.sub pSnd.contDiff))
    have h3 : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * posPartSq (pFst q - 2 - pSnd q)) :=
      contDiff_const.mul
        (contDiff_posPartSq.comp ((pFst.contDiff.sub contDiff_const).sub pSnd.contDiff))
    refine ((h1.add h2).sub h3).contDiffOn.congr fun q hq ↦ ?_
    exact (contValueFn_quadNeg1D_eq hq.1.1.le hq.1.2.le q.2).trans
      (quadNeg1DPiecewise_eq_posPartSq hq.1.2.le q.2)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : EuclideanSpace ℝ (Fin 1) × ℝ := (-e₀, 1 / 2)
  have hp_mem : p ∈ freeBoundary V quadNeg1D 1 := by
    rw [mem_freeBoundary_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (1 / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
      let q : EuclideanSpace ℝ (Fin 1) × ℝ := (((-1 - δ) : ℝ) • e₀, 1 / 2)
      refine ⟨q, ?_, ?_⟩
      · rw [mem_continuationRegion_iff]
        refine ⟨by norm_num, by norm_num, ?_⟩
        have hq0 : q.1 0 = -1 - δ := by simp [q, e₀]
        have hval := contValueFn_quadNeg1D_eq (t := 1 / 2) (by norm_num) (by norm_num) q.1
        have hnot1 : ¬ (-1 ≤ q.1 0) := by linarith
        have hyes2 : (1 / 2 : ℝ) - 2 ≤ q.1 0 := by linarith [min_le_left (1 / 2) (ε / 2)]
        simp only [quadNeg1DPiecewise, hnot1, ↓reduceIte, hyes2] at hval
        change quadNeg1D q.1 < V q.1 (1 / 2)
        dsimp only [V]; rw [hval, quadNeg1D, hq0]; nlinarith [sq_pos_of_pos hδ_pos]
      · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : p.1 - q.1 = δ • e₀ := by
          simp only [p, q, show (-e₀) = (-1 : ℝ) • e₀ by simp, ← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le,
          show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
        linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
    · intro hint
      have hC := interior_subset hint
      rw [mem_continuationRegion_iff] at hC
      have hp0 : p.1 0 = -1 := by simp [p, e₀]
      have hval := contValueFn_quadNeg1D_eq (t := 1 / 2) (by norm_num) (by norm_num) p.1
      simp only [quadNeg1DPiecewise, show (-1 : ℝ) ≤ p.1 0 by linarith, ↓reduceIte] at hval
      have hlt : quadNeg1D p.1 < V p.1 (1 / 2) := hC.2.2
      dsimp only [V] at hlt; rw [hval, quadNeg1D] at hlt; exact lt_irrefl _ hlt
  have hvan := hjb_simultaneous_vanishing_on_freeBoundary hFlow hg hf_cont hV_cd hp_mem
    (by norm_num) (by norm_num)
  exact ⟨linearShiftField, linearShiftFlow, quadNeg1D, p, hFlow, linearShiftField_ne_zero, hg,
    hf_cont, hV_cd, hp_mem, by norm_num, by norm_num, hvan.1, hvan.2⟩

private def ratBellUtility (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (65 / 14 : ℝ) / (1 + (h 0) ^ 2)

private lemma contDiff_ratBellUtility : ContDiff ℝ ⊤ ratBellUtility := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact contDiff_const.div (contDiff_const.add (proj₀.contDiff.pow 2)) (fun h ↦ by positivity)

private lemma isBoundedUtility_ratBellUtility :
    IsBoundedUtility ratBellUtility 0 (65 / 14) := by
  intro h; refine ⟨by rw [ratBellUtility]; positivity, ?_⟩
  rw [ratBellUtility, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (h 0)]

private lemma lipschitzWith_ratBellUtility : LipschitzWith (65 / 14) ratBellUtility := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro h₁ h₂
  rw [Real.dist_eq, ratBellUtility, ratBellUtility]
  have hd1 : 0 < 1 + (h₁ 0) ^ 2 := by positivity
  have hd2 : 0 < 1 + (h₂ 0) ^ 2 := by positivity
  have hrew : (65 / 14 : ℝ) / (1 + (h₁ 0) ^ 2) - (65 / 14 : ℝ) / (1 + (h₂ 0) ^ 2) =
      (65 / 14 : ℝ) * ((h₂ 0 - h₁ 0) * ((h₁ 0 + h₂ 0) /
        ((1 + (h₁ 0) ^ 2) * (1 + (h₂ 0) ^ 2)))) := by field_simp; ring
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 65 / 14), abs_mul, abs_div,
    abs_of_pos (mul_pos hd1 hd2)]
  have hfrac : ∀ a : ℝ, |a| / (1 + a ^ 2) ≤ 1 / 2 := fun a ↦ by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (|a| - 1), sq_abs a]
  have hmid : |h₁ 0 + h₂ 0| / ((1 + (h₁ 0) ^ 2) * (1 + (h₂ 0) ^ 2)) ≤ 1 := by
    calc
      |h₁ 0 + h₂ 0| / ((1 + (h₁ 0) ^ 2) * (1 + (h₂ 0) ^ 2))
          ≤ (|h₁ 0| + |h₂ 0|) / ((1 + (h₁ 0) ^ 2) * (1 + (h₂ 0) ^ 2)) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hd1 hd2).le
      _ = (|h₁ 0| / (1 + (h₁ 0) ^ 2)) / (1 + (h₂ 0) ^ 2) +
          (|h₂ 0| / (1 + (h₂ 0) ^ 2)) / (1 + (h₁ 0) ^ 2) := by field_simp
      _ ≤ (1 / 2) / 1 + (1 / 2) / 1 := add_le_add
          (div_le_div₀ (by norm_num) (hfrac (h₁ 0)) zero_lt_one (by linarith [sq_nonneg (h₂ 0)]))
          (div_le_div₀ (by norm_num) (hfrac (h₂ 0)) zero_lt_one (by linarith [sq_nonneg (h₁ 0)]))
      _ = 1 := by norm_num
  have hcoord : |h₂ 0 - h₁ 0| ≤ dist h₁ h₂ := by
    rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs]
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (h₂ - h₁) 0
  have hprod : |h₂ 0 - h₁ 0| * (|h₁ 0 + h₂ 0| / ((1 + (h₁ 0) ^ 2) * (1 + (h₂ 0) ^ 2))) ≤
      dist h₁ h₂ :=
    (mul_le_mul_of_nonneg_left hmid (abs_nonneg _)).trans (by simpa using hcoord)
  exact mul_le_mul_of_nonneg_left hprod (by norm_num)

private lemma ratBell_convex_le {x u : ℝ} (hx : x ≤ -3 / 2) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (65 / 14 : ℝ) / (1 + (x + u) ^ 2) ≤
      (1 - 2 * u) * ((65 / 14 : ℝ) / (1 + x ^ 2)) +
        2 * u * ((65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2)) := by
  have ha : 0 < 1 + x ^ 2 := by positivity
  have hb : 0 < 1 + (x + 1 / 2) ^ 2 := by positivity
  have hy : 0 < 1 + (x + u) ^ 2 := by positivity
  have hpoly : (1 - 2 * u) * (1 + (x + 1 / 2) ^ 2) * (1 + (x + u) ^ 2) +
      2 * u * (1 + x ^ 2) * (1 + (x + u) ^ 2) - (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2) =
      (2 * u) * (1 - 2 * u) * (1 / 4) * (x * (x + 1 / 2) + (2 * x + 1 / 2) * (x + u) - 1) := by
    ring
  have hpos_factor : 0 ≤ x * (x + 1 / 2) + (2 * x + 1 / 2) * (x + u) - 1 := by
    have hb1 : x + 1 / 2 ≤ -1 := by linarith
    have hy1 : x + u ≤ -1 := by linarith
    have hm1 : 2 * x + 1 / 2 ≤ -5 / 2 := by linarith
    nlinarith
  have hnum_nonneg : 0 ≤ (1 - 2 * u) * (1 + (x + 1 / 2) ^ 2) * (1 + (x + u) ^ 2) +
      2 * u * (1 + x ^ 2) * (1 + (x + u) ^ 2) - (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2) := by
    rw [hpoly]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) hpos_factor
  have hdiv : 1 / (1 + (x + u) ^ 2) ≤
      (1 - 2 * u) / (1 + x ^ 2) + 2 * u / (1 + (x + 1 / 2) ^ 2) := by
    rw [← sub_nonneg]
    have hrew : (1 - 2 * u) / (1 + x ^ 2) + 2 * u / (1 + (x + 1 / 2) ^ 2) -
        1 / (1 + (x + u) ^ 2) =
        ((1 - 2 * u) * (1 + (x + 1 / 2) ^ 2) * (1 + (x + u) ^ 2) +
          2 * u * (1 + x ^ 2) * (1 + (x + u) ^ 2) - (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2)) /
        ((1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2) * (1 + (x + u) ^ 2)) := by field_simp
    rw [hrew]; exact div_nonneg hnum_nonneg (mul_pos (mul_pos ha hb) hy).le
  calc
    (65 / 14 : ℝ) / (1 + (x + u) ^ 2) = (65 / 14 : ℝ) * (1 / (1 + (x + u) ^ 2)) := by ring
    _ ≤ (65 / 14 : ℝ) * ((1 - 2 * u) / (1 + x ^ 2) + 2 * u / (1 + (x + 1 / 2) ^ 2)) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = (1 - 2 * u) * ((65 / 14 : ℝ) / (1 + x ^ 2)) +
        2 * u * ((65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2)) := by ring

private lemma ratBell_endpoint_sign (x : ℝ) :
    (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2 - (65 / 14 : ℝ) / (1 + x ^ 2) =
      -((x + 2) * (28 * x ^ 3 - 28 * x ^ 2 + 119 * x + 50)) /
        (56 * (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2)) := by
  have ha : 0 < 1 + x ^ 2 := by positivity
  have hb : 0 < 1 + (x + 1 / 2) ^ 2 := by positivity
  field_simp; ring

private lemma ratBell_endpoint_le {x : ℝ} (hx : x ≤ -2) :
    (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2 ≤ (65 / 14 : ℝ) / (1 + x ^ 2) := by
  rw [← sub_nonneg]
  have hQ : 28 * x ^ 3 - 28 * x ^ 2 + 119 * x + 50 ≤ 0 := by nlinarith [sq_nonneg x]
  have hnonpos : -((x + 2) * (28 * x ^ 3 - 28 * x ^ 2 + 119 * x + 50)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) hQ)
  have hden : 0 < 56 * (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2) := by positivity
  have hle : (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2 - (65 / 14 : ℝ) / (1 + x ^ 2) ≤ 0 := by
    rw [ratBell_endpoint_sign]; exact div_nonpos_of_nonpos_of_nonneg hnonpos hden.le
  linarith

private lemma ratBell_endpoint_lt {x : ℝ} (hx2 : -2 < x) (hx32 : x ≤ -3 / 2) :
    (65 / 14 : ℝ) / (1 + x ^ 2) < (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2 := by
  rw [← sub_pos]
  have hQ : 28 * x ^ 3 - 28 * x ^ 2 + 119 * x + 50 < 0 := by nlinarith [sq_nonneg x]
  have hpos : 0 < -((x + 2) * (28 * x ^ 3 - 28 * x ^ 2 + 119 * x + 50)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hQ)
  have hden : 0 < 56 * (1 + x ^ 2) * (1 + (x + 1 / 2) ^ 2) := by positivity
  have hgt : 0 < (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2 - (65 / 14 : ℝ) / (1 + x ^ 2) := by
    rw [ratBell_endpoint_sign]; exact div_pos hpos hden
  linarith

/-- Counterexample showing that even for `C^∞`, bounded (`IsBoundedUtility`, Assumption A1),
globally Lipschitz (`LipschitzWith`) data `f` and `g`, the continuous-depth value function `V` can
fail to be differentiable at a free-boundary point `p ∈ freeBoundary V g T` (`0 < p.2 < T`), so
the classical differential term in Remark 7.1's implicit free-boundary characterization
(`neurips_2025.tex:394-395`) need not exist on `∂𝒞` without smooth-fit regularity. -/
theorem exists_freeBoundary_not_differentiable_fin1 :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (p : EuclideanSpace ℝ (Fin 1) × ℝ)
      (gMin gMax : ℝ) (Kg : NNReal),
      IsODEFlowOn f Φ 1 ∧
      f ≠ 0 ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f q.1 q.2) ∧
      ContDiff ℝ ⊤ g ∧
      IsBoundedUtility g gMin gMax ∧
      LipschitzWith Kg g ∧
      0 < p.2 ∧ p.2 < 1 ∧
      p ∈ freeBoundary (contValueFn Φ g 1 1) g 1 ∧
      ¬ DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) p := by
  let V := contValueFn linearShiftFlow ratBellUtility 1 1
  have hFlow := isODEFlowOn_linearShift
  have hf_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ linearShiftField q.1 q.2) :=
    contDiff_const
  have hg_cd := contDiff_ratBellUtility
  have hg_cont : Continuous ratBellUtility := hg_cd.continuous
  have hg_bdd := isBoundedUtility_ratBellUtility
  have hg_lip := lipschitzWith_ratBellUtility
  have hval_le : ∀ {h : EuclideanSpace ℝ (Fin 1)}, h 0 ≤ -2 → V h (1 / 2) = ratBellUtility h := by
    intro h hh_hi
    refine le_antisymm ?_ (le_contValueFn hFlow hg_cont (c := 1) h (by norm_num) (by norm_num))
    dsimp only [V]; rw [contValueFn_def]
    refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only; rw [ratBellUtility, linearShiftFlow_apply_zero, one_mul]
    have hconv := ratBell_convex_le (x := h 0) (u := s - 1 / 2) (by linarith)
      (sub_nonneg.mpr hs.1) (by linarith [hs.2])
    have hend := ratBell_endpoint_le hh_hi
    have hu0 : 0 ≤ 2 * (s - 1 / 2) := by linarith [hs.1]
    have hu1 : 0 ≤ 1 - 2 * (s - 1 / 2) := by linarith [hs.2]
    rw [ratBellUtility]; nlinarith
  have hval_ge : ∀ {h : EuclideanSpace ℝ (Fin 1)}, -2 ≤ h 0 → h 0 ≤ -3 / 2 →
      V h (1 / 2) = (65 / 14 : ℝ) / (1 + (h 0 + 1 / 2) ^ 2) - 1 / 2 := by
    intro h hh_lo hh_hi
    have hcont : ContinuousOn (fun s ↦ ratBellUtility (linearShiftFlow s (1 / 2) h))
        (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_comp_flow' hFlow hg_cont (by norm_num) h
    refine le_antisymm ?_ ?_
    · dsimp only [V]; rw [contValueFn_def]
      refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only; rw [ratBellUtility, linearShiftFlow_apply_zero, one_mul]
      have hconv := ratBell_convex_le (x := h 0) (u := s - 1 / 2) hh_hi
        (sub_nonneg.mpr hs.1) (by linarith [hs.2])
      have hend : (65 / 14 : ℝ) / (1 + (h 0) ^ 2) ≤
          (65 / 14 : ℝ) / (1 + (h 0 + 1 / 2) ^ 2) - 1 / 2 := by
        rcases eq_or_lt_of_le hh_lo with h2 | h2
        · rw [← h2]; norm_num
        · exact (ratBell_endpoint_lt h2 hh_hi).le
      have hu0 : 0 ≤ 1 - 2 * (s - 1 / 2) := by linarith [hs.2]
      nlinarith
    · have hle := le_csSup (bddAbove_payoff_image' (c := 1) hcont)
        ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
      dsimp only at hle; rw [ratBellUtility, linearShiftFlow_apply_zero, one_mul] at hle
      norm_num at hle; simpa [V, contValueFn_def] using hle
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : EuclideanSpace ℝ (Fin 1) × ℝ := ((-2 : ℝ) • e₀, 1 / 2)
  have hp_mem : p ∈ freeBoundary V ratBellUtility 1 := by
    rw [mem_freeBoundary_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := min (1 / 4) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
      let q : EuclideanSpace ℝ (Fin 1) × ℝ := (((-2 + δ) : ℝ) • e₀, 1 / 2)
      refine ⟨q, ?_, ?_⟩
      · rw [mem_continuationRegion_iff]
        refine ⟨by norm_num, by norm_num, ?_⟩
        have hq0 : q.1 0 = -2 + δ := by simp [q, e₀]
        have hvalq := hval_ge (h := q.1) (by linarith)
          (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])
        change ratBellUtility q.1 < V q.1 (1 / 2)
        rw [hvalq, ratBellUtility]
        exact ratBell_endpoint_lt (by linarith) (by linarith [min_le_left (1 / 4 : ℝ) (ε / 2)])
      · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : p.1 - q.1 = (-δ) • e₀ := by
          simp only [p, q, ← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_of_nonpos (by linarith),
          show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
        linarith [min_le_right (1 / 4 : ℝ) (ε / 2)]
    · intro hint
      have hC := interior_subset hint; rw [mem_continuationRegion_iff] at hC
      have hp0 : p.1 0 = -2 := by simp [p, e₀]
      linarith [hC.2.2, hval_le (h := p.1) (by linarith)]
  refine ⟨linearShiftField, linearShiftFlow, ratBellUtility, p, 0, 65 / 14, 65 / 14, hFlow,
    linearShiftField_ne_zero, hf_cd, hg_cd, hg_bdd, hg_lip, by norm_num, by norm_num, hp_mem, ?_⟩
  intro hdiff
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) × ℝ := fun x ↦ (x • e₀, 1 / 2)
  have hγ_diff : HasDerivAt γ (e₀, (0 : ℝ)) (-2 : ℝ) := by
    simpa [γ] using (((hasDerivAt_id (-2 : ℝ)).smul_const e₀).hasFDerivAt.prodMk
      (hasDerivAt_const (-2 : ℝ) (1 / 2 : ℝ)).hasFDerivAt).hasDerivAt
  have hcomp_diff : DifferentiableAt ℝ (fun x ↦ V (x • e₀) (1 / 2)) (-2 : ℝ) := by
    change DifferentiableAt ℝ (Function.uncurry V ∘ γ) (-2 : ℝ)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (-2 : ℝ) hγ_diff).differentiableAt
  have hleft : HasDerivWithinAt (fun x ↦ V (x • e₀) (1 / 2)) (26 / 35 : ℝ)
      (Set.Icc (-5 / 2 : ℝ) (-2 : ℝ)) (-2 : ℝ) := by
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * (-2 : ℝ)) (-2 : ℝ) := by
      simpa using ((hasDerivAt_pow 2 (-2 : ℝ)).const_add 1)
    have hfun : HasDerivAt (fun x : ℝ ↦ (65 / 14 : ℝ) / (1 + x ^ 2)) (26 / 35 : ℝ) (-2 : ℝ) := by
      convert (hasDerivAt_const (-2 : ℝ) (65 / 14 : ℝ)).div hden (by norm_num) using 1; norm_num
    have heq : Set.EqOn (fun x ↦ V (x • e₀) (1 / 2)) (fun x : ℝ ↦ (65 / 14 : ℝ) / (1 + x ^ 2))
        (Set.Icc (-5 / 2 : ℝ) (-2 : ℝ)) := by
      intro x hx; have hx0 : (x • e₀) 0 = x := by simp [e₀]
      dsimp only; rw [hval_le (h := x • e₀) (by linarith [hx.2]), ratBellUtility, hx0]
    exact hfun.hasDerivWithinAt.congr heq (heq ⟨by norm_num, le_rfl⟩)
  have hright : HasDerivWithinAt (fun x ↦ V (x • e₀) (1 / 2)) (120 / 91 : ℝ)
      (Set.Icc (-2 : ℝ) (-3 / 2 : ℝ)) (-2 : ℝ) := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1 / 2) 1 (-2 : ℝ) :=
      (hasDerivAt_id (-2 : ℝ)).add_const (1 / 2 : ℝ)
    have hden : HasDerivAt (fun x : ℝ ↦ 1 + (x + 1 / 2) ^ 2) (2 * (-2 + 1 / 2) * 1) (-2 : ℝ) := by
      simpa using ((hlin.pow 2).const_add 1)
    have hfun : HasDerivAt (fun x : ℝ ↦ (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2)
        (120 / 91 : ℝ) (-2 : ℝ) := by
      convert ((hasDerivAt_const (-2 : ℝ) (65 / 14 : ℝ)).div hden (by norm_num)).sub_const
        (1 / 2 : ℝ) using 1
      norm_num
    have heq : Set.EqOn (fun x ↦ V (x • e₀) (1 / 2))
        (fun x : ℝ ↦ (65 / 14 : ℝ) / (1 + (x + 1 / 2) ^ 2) - 1 / 2)
        (Set.Icc (-2 : ℝ) (-3 / 2 : ℝ)) := by
      intro x hx; have hx0 : (x • e₀) 0 = x := by simp [e₀]
      dsimp only; rw [hval_ge (h := x • e₀) (by linarith [hx.1]) (by linarith [hx.2]), hx0]
    exact hfun.hasDerivWithinAt.congr heq (heq ⟨le_rfl, by norm_num⟩)
  have hd_left : (26 / 35 : ℝ) = deriv (fun x ↦ V (x • e₀) (1 / 2)) (-2 : ℝ) :=
    (hleft.derivWithin (uniqueDiffOn_Icc (by norm_num) (-2) ⟨by norm_num, le_rfl⟩)).symm.trans
      (hcomp_diff.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) (-2) ⟨by norm_num, le_rfl⟩))
  have hd_right : (120 / 91 : ℝ) = deriv (fun x ↦ V (x • e₀) (1 / 2)) (-2 : ℝ) :=
    (hright.derivWithin (uniqueDiffOn_Icc (by norm_num) (-2) ⟨le_rfl, by norm_num⟩)).symm.trans
      (hcomp_diff.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) (-2) ⟨le_rfl, by norm_num⟩))
  linarith

private def arctanUtility (h : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.arctan (h 0)

private lemma contDiff_arctanUtility : ContDiff ℝ ⊤ arctanUtility :=
  Real.contDiff_arctan.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff

private lemma isBoundedUtility_arctanUtility :
    IsBoundedUtility arctanUtility (-(Real.pi / 2)) (Real.pi / 2) :=
  fun _ ↦ ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

private lemma lipschitzWith_arctanUtility : LipschitzWith 1 arctanUtility := by
  have harc : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_arctan x).differentiableAt) ?_
    intro x
    rw [(Real.hasDerivAt_arctan x).deriv, Real.nnNorm_of_nonneg (by positivity)]
    change (1 / (1 + x ^ 2) : ℝ) ≤ 1
    rw [div_le_one (by positivity)]; linarith [sq_nonneg x]
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hproj : LipschitzWith 1 proj₀ := by
    rw [lipschitzWith_iff_dist_le_mul]; intro h₁ h₂
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
    simpa [proj₀, PiLp.sub_apply] using PiLp.norm_apply_le (h₁ - h₂) 0
  have hcomp : LipschitzWith (1 * 1) arctanUtility := harc.comp hproj
  rwa [mul_one] at hcomp

/-- Counterexample showing that the converse direction of Remark 7.1's free-boundary
characterization (`neurips_2025.tex:394-395`) does not hold even for `C^∞`, bounded
(`IsBoundedUtility`, Assumption A1), globally Lipschitz (`LipschitzWith`) data: for
`f ≡ e₀`, positive cost `c = 1`, and `g(h) = arctan (h 0)`, the value function `V(h, t) = g(h)`
is `C^∞` on `(0, 1) × E` and both terms of Eq. (14) vanish simultaneously at `(0, t)` for all
`t ∈ (0, 1)`, yet `freeBoundary V g 1 = ∅`. -/
theorem exists_simultaneous_zero_not_mem_freeBoundary :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gMin gMax : ℝ) (Kg : NNReal)
      (h : EuclideanSpace ℝ (Fin 1)),
      IsODEFlowOn f Φ 1 ∧
      f ≠ 0 ∧
      ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f q.1 q.2) ∧
      ContDiff ℝ ⊤ g ∧
      IsBoundedUtility g gMin gMax ∧
      LipschitzWith Kg g ∧
      ContDiffOn ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ contValueFn Φ g 1 1 q.2 q.1)
        (Set.Ioo 0 1 ×ˢ Set.univ) ∧
      freeBoundary (contValueFn Φ g 1 1) g 1 = ∅ ∧
      ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
        DifferentiableAt ℝ (Function.uncurry (contValueFn Φ g 1 1)) (h, t) ∧
        deriv (fun s ↦ contValueFn Φ g 1 1 h s) t +
          ⟪gradient (fun x ↦ contValueFn Φ g 1 1 x t) h, f h t⟫_ℝ - 1 = 0 ∧
        g h - contValueFn Φ g 1 1 h t = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hFlow := isODEFlowOn_linearShift
  have hf_cd : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ linearShiftField q.1 q.2) :=
    contDiff_const
  have hg_cd := contDiff_arctanUtility
  have hg_cont : Continuous arctanUtility := hg_cd.continuous
  have hg_bdd := isBoundedUtility_arctanUtility
  have hg_lip := lipschitzWith_arctanUtility
  have hval_eq : ∀ h (t : ℝ), t ≤ 1 →
      contValueFn linearShiftFlow arctanUtility 1 1 h t = arctanUtility h := by
    intro h t ht1
    rw [contValueFn_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.nonempty_Icc.mpr ht1).image _) ?_
      rintro _ ⟨s, hs, rfl⟩; dsimp only
      have hlip := hg_lip.dist_le_mul (linearShiftFlow s t h) h
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hlip
      have hsub : linearShiftFlow s t h - h = (s - t) • e₀ := by simp [linearShiftFlow, e₀]
      have hnorm : ‖linearShiftFlow s t h - h‖ = s - t := by
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.1),
          show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
      rw [hnorm] at hlip; linarith [(abs_le.mp hlip).2]
    · have hcont : ContinuousOn (fun s ↦ arctanUtility (linearShiftFlow s t h)) (Set.Icc t 1) :=
        hg_cont.continuousOn.comp (continuous_const.add
          ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn
          (Set.mapsTo_univ _ _)
      have hle := le_csSup (bddAbove_payoff_image' (c := 1) hcont) ⟨t, ⟨le_rfl, ht1⟩, rfl⟩
      simpa [linearShiftFlow] using hle
  have hV_cd : ContDiffOn ℝ ⊤
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        contValueFn linearShiftFlow arctanUtility 1 1 q.2 q.1)
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (hg_cd.comp contDiff_snd).contDiffOn.congr (fun q hq ↦ hval_eq q.2 q.1 hq.1.2.le)
  have hfb_empty : freeBoundary (contValueFn linearShiftFlow arctanUtility 1 1) arctanUtility 1 =
      ∅ := by
    have hC_empty : continuationRegion (contValueFn linearShiftFlow arctanUtility 1 1)
        arctanUtility 1 = ∅ := by
      ext p; simp only [mem_continuationRegion_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro _ hp1; rw [hval_eq p.1 p.2 hp1]
    rw [freeBoundary_def, hC_empty, frontier_empty]
  refine ⟨linearShiftField, linearShiftFlow, arctanUtility, -(Real.pi / 2), Real.pi / 2, 1, 0,
    hFlow, linearShiftField_ne_zero, hf_cd, hg_cd, hg_bdd, hg_lip, hV_cd, hfb_empty, ?_⟩
  intro t ht
  have hIoo_open : IsOpen (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isOpen_Ioo.prod isOpen_univ
  have hdiff_at : DifferentiableAt ℝ
      (Function.uncurry (contValueFn linearShiftFlow arctanUtility 1 1)) (0, t) := by
    have hswap : DifferentiableAt ℝ
        (fun r : EuclideanSpace ℝ (Fin 1) × ℝ ↦ (r.2, r.1)) (0, t) :=
      differentiableAt_snd.prodMk differentiableAt_fst
    have hcd_at := hV_cd.contDiffAt (x := (t, (0 : EuclideanSpace ℝ (Fin 1))))
      (hIoo_open.mem_nhds ⟨ht, Set.mem_univ _⟩)
    exact (hcd_at.differentiableAt (by simp)).comp ((0 : EuclideanSpace ℝ (Fin 1)), t) hswap
  have h_obs : arctanUtility 0 - contValueFn linearShiftFlow arctanUtility 1 1 0 t = 0 := by
    rw [hval_eq _ t ht.2.le]; exact sub_self _
  have hderiv_t : deriv (fun s ↦ contValueFn linearShiftFlow arctanUtility 1 1 0 s) t = 0 := by
    have hev : (fun s ↦ contValueFn linearShiftFlow arctanUtility 1 1 0 s) =ᶠ[𝓝 t]
        fun _ ↦ arctanUtility 0 := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs; exact hval_eq 0 s hs.le
    rw [hev.deriv_eq, deriv_const]
  have hgrad_x : gradient (fun x ↦ contValueFn linearShiftFlow arctanUtility 1 1 x t) 0 = e₀ := by
    rw [show (fun x ↦ contValueFn linearShiftFlow arctanUtility 1 1 x t) = arctanUtility from
      funext fun x ↦ hval_eq x t ht.2.le]
    let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hfd : HasFDerivAt arctanUtility proj₀ 0 := by
      change HasFDerivAt (Real.arctan ∘ proj₀) proj₀ 0
      have harc := Real.hasDerivAt_arctan (proj₀ 0)
      rw [show proj₀ 0 = 0 by simp [proj₀]] at harc
      simpa using harc.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) proj₀.hasFDerivAt
    rw [gradient, hfd.fderiv]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    ext x; simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      proj₀, PiLp.proj_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀]
  have hinner : ⟪e₀, linearShiftField 0 t⟫_ℝ = 1 := by
    simp only [linearShiftField, e₀]; rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
  refine ⟨hdiff_at, ?_, h_obs⟩
  rw [hderiv_t, hgrad_x, hinner]; ring

end FreeBoundaryAnalysis

end Papers.arxiv_2506_16862
