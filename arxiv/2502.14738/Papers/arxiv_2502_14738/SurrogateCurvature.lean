module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanth Bhargav, Shreyas Sundaram, Mahsa
   Ghasemi, "Robust Information Selection for Hypothesis Testing with Misclassification
   Penalties", arXiv:2502.14738 (v2), https://arxiv.org/abs/2502.14738. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.GeneralizedCurvature
public import Papers.arxiv_2502_14738.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Submodularity and Curvature of the Surrogate M-RMPIS Objective

This module formalizes the submodularity and submodular curvature properties of the per-hypothesis
surrogate total-penalty utility `g_{θ_p}` and aggregate Modified R-MPIS (M-RMPIS) objective `Γ`
from Section 4 of:

* Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for
  Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2`.

## Source Correspondence

* Section 4.1, Lemma 3:
  marginal-gain set-difference identity `g_{θ_p}(I₁ ∪ {j}) - g_{θ_p}(I₁) =
  ∑_{θ_i ∈ F_{θ_p}(I₁) \ F_{θ_p}({j})} ξ_{pi}`, antitone marginal returns, submodularity of
  `surrogateClassUtility M Xi θ_p` (`lma_surr`), and polymatroid / submodularity properties of
  `mrmpisObjective M Xi` (`mrmpisObjective_submodular`, `mrmpisObjective_isPolymatroidFn`).
* Definition 7 and Equation (51):
  `[0, 1]` range bounds, explicit minimum-ratio curvature formula (`eq_curvature_formula`,
  `eq_curvature_mrmpisObjective`), modularity at curvature `0`, and active-element redundancy
  characterization at curvature `1`.
* Lemma 4, Equations (52)–(56):
  in `arXiv:2502.14738v2`, the proof of Lemma 4 substitutes the max-penalty R-MPIS utility into
  the surrogate curvature ratio. As a consequence:
  1. In Equation (53), the un-guarded minimum `min_{θ_i, θ_j ∈ Θ}
     |ξ_{pi} - ξ_{pj}|` vanishes at `θ_i = θ_j`, and even over distinct pairs `θ_i ≠ θ_j` dividing
     by `max_{θ_j ∈ Θ} ξ_{pj}` can strictly underestimate the true curvature of `g_{θ_p}` because
     the singleton surrogate utility `g_{θ_p}({e}) = ∑_{θ_i ∉ F_{θ_p}({e})} ξ_{pi}` can exceed
     `max_{θ_j ∈ Θ} ξ_{pj}` (up to the unit row sum `1`). In addition, inactive elements with
     `g_{θ_p}({i}) = 0` satisfy `g_{θ_p}(D) = g_{θ_p}(D \ {i})` without forcing curvature `1`.
  2. In Equation (52), the curvature `c_Γ` of the sum `Γ = ∑_{θ_p ∈ Θ} g_{θ_p}` satisfies the
     upper bound `c_Γ ≤ max_{θ_p ∈ Θ} c_{gp}`, which can be strict when distinct hypotheses
     attain their minimum marginal ratios at different sources.
  We formalize the sharp repaired bounds (`minOffDiagPenalty`, `minPairwisePenaltyDiff`,
  `repairedClassCurvBound`, `lma_surrogate_curvature`), which preserve the downstream monotone
  resilient-greedy approximation guarantee, together with genuine M-RMPIS counterexamples
  (`counterexample_lma_cgp_formula`, `counterexample_lma_cGamma_strict`) witnessing both
  discrepancies under all standing assumptions.

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_14738

open scoped BigOperators

/-! ### 1. Marginal-Gain Identity and Submodularity of `g_{θ_p}` and `Γ` (Lemma 3) -/

section Submodularity

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)]

/-- For nested source subsets `I₁ ⊆ I₂`, the surrogate utility increment
`g_{θ_p}(I₂) - g_{θ_p}(I₁)` equals the sum of misclassification penalties over hypotheses
distinguishable under `I₂` but not under `I₁`. -/
theorem surrogateClassUtility_sub_of_subset [DecidableEq Θ] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) {I₁ I₂ : Finset ι}
    (hsub : I₁ ⊆ I₂) :
    surrogateClassUtility M Xi θ_p I₂ - surrogateClassUtility M Xi θ_p I₁ =
      ∑ θ_i ∈ M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p I₂, Xi θ_p θ_i := by
  rw [surrogateClassUtility_apply, surrogateClassUtility_apply, sub_sub_sub_cancel_left,
    totalPenalty_apply, totalPenalty_apply,
    ← Finset.sum_sdiff (M.obsEquivSet_antitone θ_p hsub), add_sub_cancel_right]

/-- De Morgan / intersection set-difference identity on observationally equivalent sets:
`F_{θ_p}(I₁) \ F_{θ_p}(insert j I₁) = F_{θ_p}(I₁) \ F_{θ_p}({j})`. -/
theorem obsEquivSet_sdiff_insert [DecidableEq Θ] [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (θ_p : Θ)
    (I₁ : Finset ι) (j : ι) :
    M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p (insert j I₁) =
      M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p {j} := by
  rw [M.obsEquivSet_insert θ_p j I₁, Finset.inter_comm, Finset.sdiff_inter_self_left]

/-- Exact singleton-insertion marginal-gain formula for the surrogate utility `g_{θ_p}`:
`g_{θ_p}(insert j I₁) - g_{θ_p}(I₁) = ∑_{θ_i ∈ F_{θ_p}(I₁) \ F_{θ_p}({j})} Xi_{p, i}`. -/
theorem surrogateClassUtility_insert_sub [DecidableEq Θ] [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I₁ : Finset ι) (j : ι) :
    surrogateClassUtility M Xi θ_p (insert j I₁) - surrogateClassUtility M Xi θ_p I₁ =
      ∑ θ_i ∈ M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p {j}, Xi θ_p θ_i := by
  rw [surrogateClassUtility_sub_of_subset M Xi θ_p (Finset.subset_insert j I₁),
    obsEquivSet_sdiff_insert]

/-- Discrete `marginalReturn` form of the singleton-insertion formula for `g_{θ_p}`. -/
theorem marginalReturn_surrogateClassUtility [DecidableEq Θ] [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (j : ι) (I₁ : Finset ι) :
    marginalReturn (surrogateClassUtility M Xi θ_p) j I₁ =
      ∑ θ_i ∈ M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p {j}, Xi θ_p θ_i := by
  rw [marginalReturn_def, surrogateClassUtility_insert_sub]

/-- Union-singleton form `g_{θ_p}(I₁ ∪ {j}) - g_{θ_p}(I₁)` of the marginal-gain identity. -/
theorem surrogateClassUtility_union_singleton_sub [DecidableEq Θ] [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (I₁ : Finset ι) (j : ι) :
    surrogateClassUtility M Xi θ_p (I₁ ∪ {j}) - surrogateClassUtility M Xi θ_p I₁ =
      ∑ θ_i ∈ M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p {j}, Xi θ_p θ_i := by
  rw [Finset.union_comm, Finset.singleton_union, surrogateClassUtility_insert_sub]

/-- Single-source removal decrement `g_{θ_p}(D) - g_{θ_p}(D \ {e})` expressed over
`F_{θ_p}(D \ {e}) \ F_{θ_p}(D)`. -/
theorem surrogateClassUtility_sub_sdiff_singleton [DecidableEq Θ] [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (θ_p : Θ) (D : Finset ι) (e : ι) :
    surrogateClassUtility M Xi θ_p D - surrogateClassUtility M Xi θ_p (D \ {e}) =
      ∑ θ_i ∈ M.obsEquivSet θ_p (D \ {e}) \ M.obsEquivSet θ_p D, Xi θ_p θ_i :=
  surrogateClassUtility_sub_of_subset M Xi θ_p Finset.sdiff_subset

/-- Inclusion `F_{θ_p}(I₂) \ F_{θ_p}({j}) ⊆ F_{θ_p}(I₁) \ F_{θ_p}({j})` for `I₁ ⊆ I₂`. -/
theorem obsEquivSet_sdiff_subset_of_subset [DecidableEq Θ] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) (θ_p : Θ) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) (j : ι) :
    M.obsEquivSet θ_p I₂ \ M.obsEquivSet θ_p {j} ⊆
      M.obsEquivSet θ_p I₁ \ M.obsEquivSet θ_p {j} :=
  Finset.sdiff_subset_sdiff (M.obsEquivSet_antitone θ_p hsub) (Finset.Subset.refl _)

/-- Diminishing marginal returns of `surrogateClassUtility` under source-set inclusion
`I₁ ⊆ I₂`. -/
theorem surrogateClassUtility_marginalReturn_antitone [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) (j : ι) :
    marginalReturn (surrogateClassUtility M Xi θ_p) j I₂ ≤
      marginalReturn (surrogateClassUtility M Xi θ_p) j I₁ := by
  classical
  rw [marginalReturn_surrogateClassUtility, marginalReturn_surrogateClassUtility]
  exact Finset.sum_le_sum_of_subset_of_nonneg (obsEquivSet_sdiff_subset_of_subset M θ_p hsub j)
    fun θ_i _ _ ↦ hXi.entry_nonneg θ_p θ_i

/-- Diminishing marginal returns in union-singleton form `g_{θ_p}(I₂ ∪ {j}) - g_{θ_p}(I₂) ≤
g_{θ_p}(I₁ ∪ {j}) - g_{θ_p}(I₁)` for `I₁ ⊆ I₂`. -/
theorem surrogateClassUtility_union_singleton_sub_le [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {I₁ I₂ : Finset ι} (hsub : I₁ ⊆ I₂) (j : ι) :
    surrogateClassUtility M Xi θ_p (I₂ ∪ {j}) - surrogateClassUtility M Xi θ_p I₂ ≤
      surrogateClassUtility M Xi θ_p (I₁ ∪ {j}) - surrogateClassUtility M Xi θ_p I₁ := by
  classical
  rw [surrogateClassUtility_union_singleton_sub, surrogateClassUtility_union_singleton_sub]
  exact Finset.sum_le_sum_of_subset_of_nonneg (obsEquivSet_sdiff_subset_of_subset M θ_p hsub j)
    fun θ_i _ _ ↦ hXi.entry_nonneg θ_p θ_i

/-- The per-hypothesis surrogate utility `g_{θ_p}` is submodular for every hypothesis
`θ_p ∈ Θ`. -/
theorem lma_surr [DecidableEq ι] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    TauCeti.IsSubmodular (surrogateClassUtility M Xi θ_p) :=
  isSubmodular_iff_marginalReturn_antitone.mpr fun _ _ hST e _ ↦
    surrogateClassUtility_marginalReturn_antitone M hXi θ_p hST e

/-- For every `θ_p ∈ Θ`, `surrogateClassUtility M Xi θ_p` is a normalized monotone submodular
(polymatroid) set function. -/
theorem surrogateClassUtility_isPolymatroidFn [DecidableEq ι]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    IsPolymatroidFn (surrogateClassUtility M Xi θ_p) :=
  isPolymatroidFn_iff.mpr
    ⟨surrogateClassUtility_empty M hXi θ_p,
      fun _ _ hsub ↦ surrogateClassUtility_mono M hXi θ_p hsub,
      lma_surr M hXi θ_p⟩

/-- The aggregate M-RMPIS surrogate objective `Γ(I) = ∑_{θ_p ∈ Θ} g_{θ_p}(I)` is submodular. -/
theorem mrmpisObjective_submodular [DecidableEq ι] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) :
    TauCeti.IsSubmodular (mrmpisObjective M Xi) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e _
  rw [mrmpisObjective_def, marginalReturn_sum, marginalReturn_sum]
  exact Finset.sum_le_sum fun θ_p _ ↦
    surrogateClassUtility_marginalReturn_antitone M hXi θ_p hST e

/-- The aggregate M-RMPIS surrogate objective `Γ` is a normalized monotone submodular
(polymatroid) set function. -/
theorem mrmpisObjective_isPolymatroidFn [DecidableEq ι] [∀ i, DiscreteMeasurableSpace (O i)]
    (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) :
    IsPolymatroidFn (mrmpisObjective M Xi) :=
  isPolymatroidFn_iff.mpr
    ⟨mrmpisObjective_empty M hXi,
      fun _ _ hsub ↦ mrmpisObjective_mono M hXi hsub,
      mrmpisObjective_submodular M hXi⟩

end Submodularity

/-! ### 2. Submodular Curvature Formulas and Extremal Regimes (Definition 7) -/

section CurvatureProperties

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι] [∀ i, Fintype (O i)]
  [∀ i, MeasurableSpace (O i)] [∀ i, DiscreteMeasurableSpace (O i)]

/-- For any monotone set function `g`, `submodularCurvature g D = 1` if and only if some active
element `e ∈ activeCurvatureElems g D` loses all marginal contribution at `D`. -/
theorem submodularCurvature_eq_one_iff_exists_mem_active {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg_mono : Monotone g) (D : Finset E) :
    Optimization.submodularCurvature g D = 1 ↔
      ∃ e ∈ Optimization.activeCurvatureElems g D, g D = g (D \ {e}) := by
  constructor
  · intro hcurv
    by_cases hne : (Optimization.activeCurvatureElems g D).Nonempty
    · rw [Optimization.submodularCurvature_def] at hcurv
      simp only [hne, ↓reduceDIte] at hcurv
      have hinf_zero :
          (Optimization.activeCurvatureElems g D).inf' hne
            (fun e ↦ (g D - g (D \ {e})) / marginalReturn g e ∅) = 0 := by
        linarith
      obtain ⟨e, he, he_eq⟩ := Finset.exists_mem_eq_inf' hne
        (fun x ↦ (g D - g (D \ {x})) / marginalReturn g x ∅)
      rw [hinf_zero] at he_eq
      have he_mr : marginalReturn g e ∅ ≠ 0 :=
        (Optimization.mem_activeCurvatureElems_iff.mp he).2
      have hsub_zero : g D - g (D \ {e}) = 0 := by
        rcases div_eq_zero_iff.mp he_eq.symm with hnum | hden
        · exact hnum
        · exact (he_mr hden).elim
      exact ⟨e, he, sub_eq_zero.mp hsub_zero⟩
    · rw [Optimization.submodularCurvature_def] at hcurv
      simp only [hne, ↓reduceDIte] at hcurv
      norm_num at hcurv
  · rintro ⟨e, he, heq⟩
    exact Optimization.submodularCurvature_eq_one_of_mem_active hg_mono he heq

/-- Any polymatroid set function `g` with `submodularCurvature g D = 0` is modular (additive over
singletons) across all subsets `S ⊆ D`. -/
theorem eq_sum_singleton_of_submodularCurvature_eq_zero {E : Type*} [DecidableEq E]
    {g : Finset E → ℝ} (hg : IsPolymatroidFn g) {D : Finset E}
    (hcurv : Optimization.submodularCurvature g D = 0) {S : Finset E} (hSD : S ⊆ D) :
    g S = ∑ e ∈ S, g {e} := by
  apply le_antisymm (hg.le_sum_singleton S)
  have hle := Optimization.one_sub_submodularCurvature_mul_sum_le hg.monotone hg.submodular
    (Finset.empty_subset D) hSD (Finset.disjoint_empty_left S)
  rw [hcurv, sub_zero, one_mul, Finset.empty_union, hg.map_empty, sub_zero] at hle
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).symm.trans_le hle
  exact marginalReturn_empty_of_map_empty hg.map_empty e

/-- Nonnegativity `0 ≤ c_{g_p}(D)` of the submodular curvature of `surrogateClassUtility`. -/
theorem submodularCurvature_surrogateClassUtility_nonneg (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (D : Finset ι) :
    0 ≤ Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D :=
  Optimization.submodularCurvature_nonneg
    (fun _ _ hsub ↦ surrogateClassUtility_mono M hXi θ_p hsub) (lma_surr M hXi θ_p) D

/-- Upper bound `c_{g_p}(D) ≤ 1` on the submodular curvature of `surrogateClassUtility`. -/
theorem submodularCurvature_surrogateClassUtility_le_one (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (D : Finset ι) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤ 1 :=
  Optimization.submodularCurvature_le_one
    (fun _ _ hsub ↦ surrogateClassUtility_mono M hXi θ_p hsub) D

omit [∀ i, DiscreteMeasurableSpace (O i)] in
/-- Explicit curvature formula `1 - min_{e ∈ D} (g_{θ_p}(D) - g_{θ_p}(D \ {e})) / g_{θ_p}({e})`
when `D` is nonempty and every singleton in `D` has nonzero surrogate utility. -/
theorem eq_curvature_formula (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {D : Finset ι} (hD : D.Nonempty)
    (hpos : ∀ e ∈ D, surrogateClassUtility M Xi θ_p {e} ≠ 0) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D =
      1 - D.inf' hD (fun e ↦
        (surrogateClassUtility M Xi θ_p D - surrogateClassUtility M Xi θ_p (D \ {e})) /
          surrogateClassUtility M Xi θ_p {e}) :=
  Optimization.submodularCurvature_eq_of_map_empty (surrogateClassUtility_empty M hXi θ_p) hD hpos

/-- Characterization of unit curvature `c_{g_p}(D) = 1` via redundancy of an active source in
`D`. -/
theorem submodularCurvature_surrogateClassUtility_eq_one_iff (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) (D : Finset ι) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D = 1 ↔
      ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
        surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i}) := by
  rw [submodularCurvature_eq_one_iff_exists_mem_active
    (fun _ _ hsub ↦ surrogateClassUtility_mono M hXi θ_p hsub) D]
  refine exists_congr fun i ↦ ?_
  rw [Optimization.mem_activeCurvatureElems_iff,
    marginalReturn_empty_of_map_empty (surrogateClassUtility_empty M hXi θ_p), and_assoc]

/-- Zero curvature `c_{g_p}(D) = 0` implies singleton modularity of `surrogateClassUtility` on all
subsets `S ⊆ D`. -/
theorem surrogateClassUtility_modular_of_curv_eq_zero (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) {D : Finset ι}
    (hcurv : Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D = 0)
    {S : Finset ι} (hSD : S ⊆ D) :
    surrogateClassUtility M Xi θ_p S = ∑ e ∈ S, surrogateClassUtility M Xi θ_p {e} :=
  eq_sum_singleton_of_submodularCurvature_eq_zero
    (surrogateClassUtility_isPolymatroidFn M hXi θ_p) hcurv hSD

/-- Nonnegativity `0 ≤ c_Γ(D)` of the submodular curvature of `mrmpisObjective`. -/
theorem submodularCurvature_mrmpisObjective_nonneg (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (D : Finset ι) :
    0 ≤ Optimization.submodularCurvature (mrmpisObjective M Xi) D :=
  Optimization.submodularCurvature_nonneg (fun _ _ hsub ↦ mrmpisObjective_mono M hXi hsub)
    (mrmpisObjective_submodular M hXi) D

/-- Upper bound `c_Γ(D) ≤ 1` on the submodular curvature of `mrmpisObjective`. -/
theorem submodularCurvature_mrmpisObjective_le_one (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (D : Finset ι) :
    Optimization.submodularCurvature (mrmpisObjective M Xi) D ≤ 1 :=
  Optimization.submodularCurvature_le_one (fun _ _ hsub ↦ mrmpisObjective_mono M hXi hsub) D

omit [∀ i, DiscreteMeasurableSpace (O i)] in
/-- Explicit curvature formula `1 - min_{e ∈ D} (Γ(D) - Γ(D \ {e})) / Γ({e})` for the aggregate
M-RMPIS objective `Γ` when `D` is nonempty and every singleton in `D` has `Γ({e}) ≠ 0`. -/
theorem eq_curvature_mrmpisObjective (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {D : Finset ι} (hD : D.Nonempty)
    (hpos : ∀ e ∈ D, mrmpisObjective M Xi {e} ≠ 0) :
    Optimization.submodularCurvature (mrmpisObjective M Xi) D =
      1 - D.inf' hD (fun e ↦
        (mrmpisObjective M Xi D - mrmpisObjective M Xi (D \ {e})) /
          mrmpisObjective M Xi {e}) :=
  Optimization.submodularCurvature_eq_of_map_empty (mrmpisObjective_empty M hXi) hD hpos

/-- The curvature `c_Γ(D)` of the aggregate M-RMPIS objective `Γ` is at most the maximum of the
individual per-hypothesis curvatures `max_{θ_p ∈ Θ} c_{g_p}(D)`. -/
theorem submodularCurvature_mrmpisObjective_le_sup [Nonempty Θ] (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (D : Finset ι) :
    Optimization.submodularCurvature (mrmpisObjective M Xi) D ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D) := by
  rw [mrmpisObjective_def]
  exact Optimization.submodularCurvature_sum_le Finset.univ Finset.univ_nonempty
    (fun θ_p ↦ surrogateClassUtility M Xi θ_p)
    (fun θ_p _ _ _ hsub ↦ surrogateClassUtility_mono M hXi θ_p hsub)
    (fun θ_p _ ↦ lma_surr M hXi θ_p) D

end CurvatureProperties

/-! ### 3. Sharp Repaired Curvature Bounds for `g_{θ_p}` and `Γ` (Repaired Lemma 4) -/

section RepairedCurvatureBounds

/-- Minimum off-diagonal misclassification penalty `min_{θ_j ≠ θ_p} Xi_{p, j}` in row `θ_p` of
`Xi`, defaulting to `0` when `Θ` has no element distinct from `θ_p`. -/
noncomputable def minOffDiagPenalty {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ.erase θ_p).Nonempty then
    (Finset.univ.erase θ_p).inf' h (fun θ_j ↦ Xi θ_p θ_j)
  else 0

theorem minOffDiagPenalty_def {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (Xi : Matrix Θ Θ ℝ) :
    minOffDiagPenalty Xi = fun θ_p ↦
      if h : (Finset.univ.erase θ_p).Nonempty then
        (Finset.univ.erase θ_p).inf' h (fun θ_j ↦ Xi θ_p θ_j)
      else 0 := by rfl

theorem minOffDiagPenalty_apply {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    minOffDiagPenalty Xi θ_p =
      if h : (Finset.univ.erase θ_p).Nonempty then
        (Finset.univ.erase θ_p).inf' h (fun θ_j ↦ Xi θ_p θ_j)
      else 0 := by rfl

/-- Minimum pairwise absolute penalty difference `min_{θ_i ≠ θ_j} |Xi_{p, i} - Xi_{p, j}|` in row
`θ_p` of `Xi`, defaulting to `0` when `offDiag` is empty. -/
noncomputable def minPairwisePenaltyDiff {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : ℝ :=
  if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
    (Finset.univ : Finset Θ).offDiag.inf' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
  else 0

theorem minPairwisePenaltyDiff_def {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) :
    minPairwisePenaltyDiff Xi = fun θ_p ↦
      if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
        (Finset.univ : Finset Θ).offDiag.inf' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
      else 0 := by rfl

theorem minPairwisePenaltyDiff_apply {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) :
    minPairwisePenaltyDiff Xi θ_p =
      if h : (Finset.univ : Finset Θ).offDiag.Nonempty then
        (Finset.univ : Finset Θ).offDiag.inf' h (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
      else 0 := by rfl

theorem minPairwisePenaltyDiff_nonneg {Θ : Type*} [Fintype Θ]
    (Xi : Matrix Θ Θ ℝ) (θ_p : Θ) : 0 ≤ minPairwisePenaltyDiff Xi θ_p := by
  rw [minPairwisePenaltyDiff_apply]
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl

theorem minOffDiagPenalty_le_of_ne {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (Xi : Matrix Θ Θ ℝ) {θ_p θ_j : Θ} (hne : θ_j ≠ θ_p) :
    minOffDiagPenalty Xi θ_p ≤ Xi θ_p θ_j := by
  have hmem : θ_j ∈ Finset.univ.erase θ_p :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ θ_j⟩
  have hnonempty : (Finset.univ.erase θ_p).Nonempty := ⟨θ_j, hmem⟩
  rw [minOffDiagPenalty_apply]
  simp only [hnonempty, ↓reduceDIte]
  exact Finset.inf'_le (fun x ↦ Xi θ_p x) hmem

theorem minOffDiagPenalty_nonneg {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    0 ≤ minOffDiagPenalty Xi θ_p := by
  rw [minOffDiagPenalty_apply]
  split_ifs with h
  · exact Finset.le_inf' h _ fun θ_j _ ↦ hXi.entry_nonneg θ_p θ_j
  · exact le_rfl

theorem minOffDiagPenalty_le_one {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    minOffDiagPenalty Xi θ_p ≤ 1 := by
  rw [minOffDiagPenalty_apply]
  split_ifs with h
  · obtain ⟨θ_j, hθ_j⟩ := h
    exact (Finset.inf'_le (fun x ↦ Xi θ_p x) hθ_j).trans (hXi.entry_le_one θ_p θ_j)
  · exact zero_le_one

/-- Because `Xi_{p, p} = 0` and entries are nonnegative, every off-diagonal entry satisfies
`Xi_{p, j} = |Xi_{p, j} - Xi_{p, p}| ≥ minPairwisePenaltyDiff Xi θ_p`. -/
theorem minPairwisePenaltyDiff_le_minOffDiagPenalty {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    minPairwisePenaltyDiff Xi θ_p ≤ minOffDiagPenalty Xi θ_p := by
  have _ : Nonempty Θ := ⟨θ_p⟩
  have _ : Nontrivial Θ := hXi.nontrivial
  obtain ⟨θ₀, hθ₀⟩ := exists_ne θ_p
  have herase : (Finset.univ.erase θ_p).Nonempty :=
    ⟨θ₀, Finset.mem_erase.mpr ⟨hθ₀, Finset.mem_univ θ₀⟩⟩
  have hoff : (Finset.univ : Finset Θ).offDiag.Nonempty :=
    ⟨(θ₀, θ_p), Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ₀, Finset.mem_univ θ_p, hθ₀⟩⟩
  rw [minOffDiagPenalty_apply, minPairwisePenaltyDiff_apply]
  simp only [herase, hoff, ↓reduceDIte, Finset.le_inf'_iff]
  intro θ_j hθ_j
  have hne : θ_j ≠ θ_p := (Finset.mem_erase.mp hθ_j).1
  have hmem_off : (θ_j, θ_p) ∈ (Finset.univ : Finset Θ).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ_j, Finset.mem_univ θ_p, hne⟩
  calc
    (Finset.univ : Finset Θ).offDiag.inf' hoff (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|)
        ≤ |Xi θ_p θ_j - Xi θ_p θ_p| :=
      Finset.inf'_le (fun q ↦ |Xi θ_p q.1 - Xi θ_p q.2|) hmem_off
    _ = Xi θ_p θ_j := by
      rw [hXi.diag_eq_zero θ_p, sub_zero, abs_of_nonneg (hXi.entry_nonneg θ_p θ_j)]

theorem minPairwisePenaltyDiff_le_one {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (θ_p : Θ) :
    minPairwisePenaltyDiff Xi θ_p ≤ 1 := by
  classical
  exact (minPairwisePenaltyDiff_le_minOffDiagPenalty hXi θ_p).trans
    (minOffDiagPenalty_le_one hXi θ_p)

/-- Under `IsPenaltyMatrix` and `HasUniquePenalties`, `minPairwisePenaltyDiff Xi θ_p` is strictly
positive. -/
theorem minPairwisePenaltyDiff_pos {Θ : Type*} [Fintype Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    0 < minPairwisePenaltyDiff Xi θ_p := by
  have _ : Nonempty Θ := ⟨θ_p⟩
  have _ : Nontrivial Θ := hXi.nontrivial
  obtain ⟨θ₀, hθ₀⟩ := exists_ne θ_p
  have hoff : (Finset.univ : Finset Θ).offDiag.Nonempty :=
    ⟨(θ₀, θ_p), Finset.mem_offDiag.mpr ⟨Finset.mem_univ θ₀, Finset.mem_univ θ_p, hθ₀⟩⟩
  rw [minPairwisePenaltyDiff_apply]
  simp only [hoff, ↓reduceDIte, Finset.lt_inf'_iff]
  rw [hasUniquePenalties_iff] at huniq
  intro q hq
  exact abs_sub_pos.mpr (huniq θ_p q.1 q.2 (Finset.mem_offDiag.mp hq).2.2)

/-- Under `IsPenaltyMatrix` and positive off-diagonal entries in row `θ_p`, `minOffDiagPenalty` is
strictly positive. -/
theorem minOffDiagPenalty_pos_of_forall_ne {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) {θ_p : Θ}
    (hpos : ∀ θ_j : Θ, θ_j ≠ θ_p → 0 < Xi θ_p θ_j) :
    0 < minOffDiagPenalty Xi θ_p := by
  have _ : Nonempty Θ := ⟨θ_p⟩
  have _ : Nontrivial Θ := hXi.nontrivial
  obtain ⟨θ₀, hθ₀⟩ := exists_ne θ_p
  have herase : (Finset.univ.erase θ_p).Nonempty :=
    ⟨θ₀, Finset.mem_erase.mpr ⟨hθ₀, Finset.mem_univ θ₀⟩⟩
  rw [minOffDiagPenalty_apply]
  simp only [herase, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun θ_j hθ_j ↦ hpos θ_j (Finset.mem_erase.mp hθ_j).1

/-- Under `IsPenaltyMatrix` and `HasUniquePenalties`, `minOffDiagPenalty Xi θ_p` is strictly
positive. -/
theorem minOffDiagPenalty_pos {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (θ_p : Θ) :
    0 < minOffDiagPenalty Xi θ_p :=
  (minPairwisePenaltyDiff_pos hXi huniq θ_p).trans_le
    (minPairwisePenaltyDiff_le_minOffDiagPenalty hXi θ_p)

variable {Θ ι : Type*} {O : ι → Type*} [Fintype Θ] [DecidableEq ι]
  [∀ i, Fintype (O i)] [∀ i, MeasurableSpace (O i)]

/-- Repaired piecewise upper bound on the per-hypothesis surrogate curvature `c_{g_p}(D)`: equal
to `1` when some active source `i ∈ D` (`g_{θ_p}({i}) ≠ 0`) has zero marginal contribution at `D`,
and `1 - minPairwisePenaltyDiff Xi θ_p` otherwise. -/
noncomputable def repairedClassCurvBound (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (θ_p : Θ) : ℝ :=
  if ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i}) then
    1
  else
    1 - minPairwisePenaltyDiff Xi θ_p

theorem repairedClassCurvBound_def (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) :
    repairedClassCurvBound M Xi D = fun θ_p ↦
      if ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
        surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i}) then
        1
      else
        1 - minPairwisePenaltyDiff Xi θ_p := by rfl

theorem repairedClassCurvBound_apply (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (θ_p : Θ) :
    repairedClassCurvBound M Xi D θ_p =
      if ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
        surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i}) then
        1
      else
        1 - minPairwisePenaltyDiff Xi θ_p := by rfl

theorem repairedClassCurvBound_of_redundant (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    {D : Finset ι} {θ_p : Θ}
    (hred : ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) :
    repairedClassCurvBound M Xi D θ_p = 1 := by
  rw [repairedClassCurvBound_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h hred).elim

theorem repairedClassCurvBound_of_nonredundant (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    {D : Finset ι} {θ_p : Θ}
    (hnonred : ¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) :
    repairedClassCurvBound M Xi D θ_p = 1 - minPairwisePenaltyDiff Xi θ_p := by
  rw [repairedClassCurvBound_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hnonred h).elim

theorem repairedClassCurvBound_nonneg (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (D : Finset ι) (θ_p : Θ) :
    0 ≤ repairedClassCurvBound M Xi D θ_p := by
  rw [repairedClassCurvBound_apply]
  split_ifs
  · exact zero_le_one
  · exact sub_nonneg.mpr (minPairwisePenaltyDiff_le_one hXi θ_p)

theorem repairedClassCurvBound_le_one (M : ObservationModel Θ ι O) (Xi : Matrix Θ Θ ℝ)
    (D : Finset ι) (θ_p : Θ) :
    repairedClassCurvBound M Xi D θ_p ≤ 1 := by
  rw [repairedClassCurvBound_apply]
  split_ifs
  · exact le_rfl
  · exact sub_le_self 1 (minPairwisePenaltyDiff_nonneg Xi θ_p)

/-- Under `IsPenaltyMatrix` and `HasUniquePenalties`, `repairedClassCurvBound M Xi D θ_p < 1`
holds if and only if no active source in `D` is redundant at `D`. -/
theorem repairedClassCurvBound_lt_one_iff (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (D : Finset ι) (θ_p : Θ) :
    repairedClassCurvBound M Xi D θ_p < 1 ↔
      ¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
        surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i}) := by
  rw [repairedClassCurvBound_apply]
  split_ifs with hred
  · exact ⟨fun h ↦ (lt_irrefl 1 h).elim, fun h ↦ (h hred).elim⟩
  · exact ⟨fun _ ↦ hred, fun _ ↦ sub_lt_self 1 (minPairwisePenaltyDiff_pos hXi huniq θ_p)⟩

/-- Whenever `g_{θ_p}(D) ≠ g_{θ_p}(D \ {e})`, the marginal decrement
`g_{θ_p}(D) - g_{θ_p}(D \ {e})` is bounded below by `minOffDiagPenalty Xi θ_p` (and hence by
`minPairwisePenaltyDiff Xi θ_p`). -/
theorem surrogateClassUtility_sdiff_singleton_lb [DecidableEq Θ]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {θ_p : Θ} {D : Finset ι} {e : ι}
    (hne : surrogateClassUtility M Xi θ_p D ≠ surrogateClassUtility M Xi θ_p (D \ {e})) :
    minOffDiagPenalty Xi θ_p ≤
      surrogateClassUtility M Xi θ_p D - surrogateClassUtility M Xi θ_p (D \ {e}) := by
  have hdiff_ne : surrogateClassUtility M Xi θ_p D - surrogateClassUtility M Xi θ_p (D \ {e}) ≠
      0 := sub_ne_zero.mpr hne
  rw [surrogateClassUtility_sub_sdiff_singleton] at hdiff_ne ⊢
  obtain ⟨θ_j, hθ_j, hXi_ne⟩ :
      ∃ θ_j ∈ M.obsEquivSet θ_p (D \ {e}) \ M.obsEquivSet θ_p D, Xi θ_p θ_j ≠ 0 := by
    by_contra! hall
    exact hdiff_ne (Finset.sum_eq_zero hall)
  have hjp : θ_j ≠ θ_p := by
    intro heq
    rw [heq, hXi.diag_eq_zero θ_p] at hXi_ne
    exact hXi_ne rfl
  exact (minOffDiagPenalty_le_of_ne Xi hjp).trans
    (Finset.single_le_sum (fun θ_k _ ↦ hXi.entry_nonneg θ_p θ_k) hθ_j)

/-- In the non-redundant case, the per-hypothesis surrogate curvature is bounded above by the
tighter off-diagonal bound `1 - minOffDiagPenalty Xi θ_p`. -/
theorem submodularCurvature_surrogateClassUtility_le_one_sub_minOffDiagPenalty
    [DecidableEq Θ] [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O)
    {Xi : Matrix Θ Θ ℝ} (hXi : IsPenaltyMatrix Xi) {θ_p : Θ} {D : Finset ι}
    (hnonred : ¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤
      1 - minOffDiagPenalty Xi θ_p := by
  set g := surrogateClassUtility M Xi θ_p
  by_cases hact : (Optimization.activeCurvatureElems g D).Nonempty
  · rw [Optimization.submodularCurvature_def]
    simp only [hact, ↓reduceDIte]
    suffices hle : minOffDiagPenalty Xi θ_p ≤
        (Optimization.activeCurvatureElems g D).inf' hact
          (fun e ↦ (g D - g (D \ {e})) / marginalReturn g e ∅) by linarith
    rw [Finset.le_inf'_iff]
    intro e he
    rcases Optimization.mem_activeCurvatureElems_iff.mp he with ⟨heD, hmr_ne⟩
    have hmr_eq : marginalReturn g e ∅ = g {e} :=
      marginalReturn_empty_of_map_empty (surrogateClassUtility_empty M hXi θ_p) e
    have hge_ne : g {e} ≠ 0 := hmr_eq ▸ hmr_ne
    have hge_pos : 0 < g {e} :=
      lt_of_le_of_ne (surrogateClassUtility_nonneg M hXi θ_p {e}) (Ne.symm hge_ne)
    have hD_ne : g D ≠ g (D \ {e}) := fun heq ↦ hnonred ⟨e, heD, hge_ne, heq⟩
    rw [hmr_eq, le_div_iff₀ hge_pos]
    calc
      minOffDiagPenalty Xi θ_p * g {e}
          ≤ minOffDiagPenalty Xi θ_p * 1 :=
        mul_le_mul_of_nonneg_left (surrogateClassUtility_le_one M hXi θ_p {e})
          (minOffDiagPenalty_nonneg hXi θ_p)
      _ = minOffDiagPenalty Xi θ_p := mul_one _
      _ ≤ g D - g (D \ {e}) := surrogateClassUtility_sdiff_singleton_lb M hXi hD_ne
  · rw [Optimization.submodularCurvature_def]
    simp only [hact, ↓reduceDIte]
    exact sub_nonneg.mpr (minOffDiagPenalty_le_one hXi θ_p)

/-- In the non-redundant case, the per-hypothesis surrogate curvature is bounded above by
`1 - minPairwisePenaltyDiff Xi θ_p`. -/
theorem submodularCurvature_surrogateClassUtility_le_one_sub_minPairwisePenaltyDiff
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) {θ_p : Θ} {D : Finset ι}
    (hnonred : ¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤
      1 - minPairwisePenaltyDiff Xi θ_p := by
  classical
  refine (submodularCurvature_surrogateClassUtility_le_one_sub_minOffDiagPenalty
    M hXi hnonred).trans ?_
  exact sub_le_sub_left (minPairwisePenaltyDiff_le_minOffDiagPenalty hXi θ_p) 1

/-- Unified upper bound `c_{g_p}(D) ≤ repairedClassCurvBound M Xi D θ_p` across both the redundant
and non-redundant regimes. -/
theorem submodularCurvature_surrogateClassUtility_le_repairedClassCurvBound
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (D : Finset ι) (θ_p : Θ) :
    Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤
      repairedClassCurvBound M Xi D θ_p := by
  by_cases hred : ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
      surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})
  · rw [repairedClassCurvBound_of_redundant M Xi hred]
    exact submodularCurvature_surrogateClassUtility_le_one M hXi θ_p D
  · rw [repairedClassCurvBound_of_nonredundant M Xi hred]
    exact submodularCurvature_surrogateClassUtility_le_one_sub_minPairwisePenaltyDiff M hXi hred

/-- Closed-form penalty-matrix upper bound `c_Γ(D) ≤ max_{θ_p ∈ Θ} repairedClassCurvBound M Xi D
θ_p` on the curvature of the aggregate M-RMPIS objective `Γ`. -/
theorem submodularCurvature_mrmpisObjective_le_sup_repairedClassCurvBound [Nonempty Θ]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (D : Finset ι) :
    Optimization.submodularCurvature (mrmpisObjective M Xi) D ≤
      Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ repairedClassCurvBound M Xi D θ_p) :=
  (submodularCurvature_mrmpisObjective_le_sup M hXi D).trans
    (Finset.sup'_le _ _ fun θ_p hθ_p ↦
      (submodularCurvature_surrogateClassUtility_le_repairedClassCurvBound M hXi D θ_p).trans
        (Finset.le_sup' (fun q ↦ repairedClassCurvBound M Xi D q) hθ_p))

/-- Sharp repaired curvature characterization and upper bounds for `surrogateClassUtility` and
`mrmpisObjective` under `IsPenaltyMatrix` and `HasUniquePenalties`:
1. Exact unit-curvature characterization `c_{g_p}(D) = 1` via redundancy of an active source;
2. Strict sub-unit curvature chain `c_{g_p}(D) ≤ 1 - minOffDiagPenalty Xi θ_p ≤
   1 - minPairwisePenaltyDiff Xi θ_p < 1` in the non-redundant case;
3. Unified bound `c_{g_p}(D) ≤ repairedClassCurvBound M Xi D θ_p`; and
4. Aggregate bound `c_Γ(D) ≤ max_{θ_p} c_{g_p}(D) ≤ max_{θ_p} repairedClassCurvBound M Xi D
   θ_p`. -/
theorem lma_surrogate_curvature [DecidableEq Θ] [Nonempty Θ]
    [∀ i, DiscreteMeasurableSpace (O i)] (M : ObservationModel Θ ι O) {Xi : Matrix Θ Θ ℝ}
    (hXi : IsPenaltyMatrix Xi) (huniq : HasUniquePenalties Xi) (D : Finset ι) :
    (∀ θ_p : Θ,
      Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D = 1 ↔
        ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
          surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) ∧
    (∀ θ_p : Θ,
      (¬ ∃ i ∈ D, surrogateClassUtility M Xi θ_p {i} ≠ 0 ∧
        surrogateClassUtility M Xi θ_p D = surrogateClassUtility M Xi θ_p (D \ {i})) →
        Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤
          1 - minOffDiagPenalty Xi θ_p ∧
        1 - minOffDiagPenalty Xi θ_p ≤ 1 - minPairwisePenaltyDiff Xi θ_p ∧
        1 - minPairwisePenaltyDiff Xi θ_p < 1) ∧
    (∀ θ_p : Θ,
      Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D ≤
        repairedClassCurvBound M Xi D θ_p) ∧
    Optimization.submodularCurvature (mrmpisObjective M Xi) D ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D) ∧
    Finset.univ.sup' Finset.univ_nonempty
      (fun θ_p ↦ Optimization.submodularCurvature (surrogateClassUtility M Xi θ_p) D) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun θ_p ↦ repairedClassCurvBound M Xi D θ_p) := by
  refine ⟨fun θ_p ↦ submodularCurvature_surrogateClassUtility_eq_one_iff M hXi θ_p D,
    fun θ_p hnonred ↦ ⟨
      submodularCurvature_surrogateClassUtility_le_one_sub_minOffDiagPenalty M hXi hnonred,
      sub_le_sub_left (minPairwisePenaltyDiff_le_minOffDiagPenalty hXi θ_p) 1,
      sub_lt_self 1 (minPairwisePenaltyDiff_pos hXi huniq θ_p)⟩,
    submodularCurvature_surrogateClassUtility_le_repairedClassCurvBound M hXi D,
    submodularCurvature_mrmpisObjective_le_sup M hXi D,
    Finset.sup'_le _ _ fun θ_p hθ_p ↦
      (submodularCurvature_surrogateClassUtility_le_repairedClassCurvBound M hXi D θ_p).trans
        (Finset.le_sup' (fun q ↦ repairedClassCurvBound M Xi D q) hθ_p)⟩

end RepairedCurvatureBounds

/-! ### 4. Genuine-Carrier Counterexamples to the Unrepaired Curvature Claims -/

section Counterexamples

private lemma fin2_univ_inf' (f : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · rw [Finset.le_inf'_iff]
    intro x _
    fin_cases x <;> simp

private noncomputable def cex1RowWeights : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 / 10
  | 2 => 4 / 10
  | 3 => 5 / 10

private noncomputable def cex1PenaltyMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun p q ↦ cex1RowWeights (q - p)

private lemma cex1PenaltyMatrix_isPenaltyMatrix : IsPenaltyMatrix cex1PenaltyMatrix := by
  rw [isPenaltyMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [cex1PenaltyMatrix]
    generalize j - i = k
    fin_cases k <;> norm_num [cex1RowWeights]
  · dsimp only [cex1PenaltyMatrix]
    exact ((Equiv.subRight i).sum_comp cex1RowWeights).trans
      (by norm_num [Fin.sum_univ_four, cex1RowWeights])
  · simp [cex1PenaltyMatrix, cex1RowWeights]

private lemma cex1PenaltyMatrix_hasUniquePenalties : HasUniquePenalties cex1PenaltyMatrix := by
  rw [hasUniquePenalties_iff]
  have hw_inj : Function.Injective cex1RowWeights := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; norm_num [cex1RowWeights] at hab)
  intro p i j hij heq
  exact hij (sub_left_injective (hw_inj heq))

private noncomputable def cex1ObsModel :
    ObservationModel (Fin 4) (Fin 2) (fun _ ↦ Fin 2) where
  lik i θ o :=
    if i = 0 then
      if θ = 0 ∨ θ = 2 then 1 / 2
      else if o = 0 then 1 / 4 else 3 / 4
    else
      if θ = 0 ∨ θ = 1 then 1 / 2
      else if o = 0 then 1 / 4 else 3 / 4
  lik_pos i θ o := by fin_cases i <;> fin_cases θ <;> fin_cases o <;> norm_num
  sum_lik_eq_one i θ := by
    fin_cases i <;> fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num

private lemma cex1ObsModel_obsEquivSet_zero_s0 :
    cex1ObsModel.obsEquivSet 0 {0} = ({0, 2} : Finset (Fin 4)) := by
  ext θ
  rw [cex1ObsModel.mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [cex1ObsModel, Fin.forall_fin_two]

private lemma cex1ObsModel_obsEquivSet_zero_s1 :
    cex1ObsModel.obsEquivSet 0 {1} = ({0, 1} : Finset (Fin 4)) := by
  ext θ
  rw [cex1ObsModel.mem_obsEquivSet_singleton_iff]
  fin_cases θ <;> simp [cex1ObsModel, Fin.forall_fin_two]

private lemma cex1ObsModel_obsEquivSet_zero_univ :
    cex1ObsModel.obsEquivSet 0 Finset.univ = ({0} : Finset (Fin 4)) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0} ∪ {1} := by decide
  rw [huniv, cex1ObsModel.obsEquivSet_union, cex1ObsModel_obsEquivSet_zero_s0,
    cex1ObsModel_obsEquivSet_zero_s1]
  decide

private lemma cex1_surrogate_values :
    surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 {0} = 3 / 5 ∧
    surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 {1} = 9 / 10 ∧
    surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 Finset.univ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [surrogateClassUtility_apply, totalPenalty_apply, cex1ObsModel_obsEquivSet_zero_s0]
    norm_num [cex1PenaltyMatrix, cex1RowWeights]
  · rw [surrogateClassUtility_apply, totalPenalty_apply, cex1ObsModel_obsEquivSet_zero_s1]
    norm_num [cex1PenaltyMatrix, cex1RowWeights]
  · rw [surrogateClassUtility_apply, totalPenalty_apply, cex1ObsModel_obsEquivSet_zero_univ]
    norm_num [cex1PenaltyMatrix, cex1RowWeights]

/-- Genuine 4-hypothesis, 2-sensor M-RMPIS instance satisfying `IsPenaltyMatrix`,
`HasUniquePenalties`, nonzero singleton utilities, and non-redundancy of every sensor, on which:
* the true class curvature `c_{g, 0}(D)` equals `5 / 6`;
* the literal un-guarded pairwise-minimum formula `1 - min_{θ_i, θ_j ∈ Θ} |ξ_{0i} - ξ_{0j}| /
  max_{θ_j} ξ_{0j}` evaluates to `1 ≠ 5 / 6`; and
* even the distinct-pair formula `1 - min_{θ_i ≠ θ_j} |ξ_{0i} - ξ_{0j}| / max_{θ_j} ξ_{0j}`
  evaluates to `4 / 5 < 5 / 6`, refuting both equality and upper-bound validity. -/
theorem counterexample_lma_cgp_formula :
    ∃ (M : ObservationModel (Fin 4) (Fin 2) (fun _ ↦ Fin 2))
      (Xi : Matrix (Fin 4) (Fin 4) ℝ),
      IsPenaltyMatrix Xi ∧
      HasUniquePenalties Xi ∧
      (∀ e ∈ (Finset.univ : Finset (Fin 2)), surrogateClassUtility M Xi 0 {e} ≠ 0) ∧
      (¬ ∃ i ∈ (Finset.univ : Finset (Fin 2)),
        surrogateClassUtility M Xi 0 Finset.univ =
          surrogateClassUtility M Xi 0 (Finset.univ \ {i})) ∧
      Optimization.submodularCurvature (surrogateClassUtility M Xi 0) Finset.univ = 5 / 6 ∧
      1 - ((Finset.univ : Finset (Fin 4)) ×ˢ Finset.univ).inf'
          (Finset.univ_nonempty.product Finset.univ_nonempty)
          (fun q ↦ |Xi 0 q.1 - Xi 0 q.2|) /
        Finset.univ.sup' Finset.univ_nonempty (fun θ_j ↦ Xi 0 θ_j) = 1 ∧
      1 - minPairwisePenaltyDiff Xi 0 /
        Finset.univ.sup' Finset.univ_nonempty (fun θ_j ↦ Xi 0 θ_j) = 4 / 5 ∧
      1 - minPairwisePenaltyDiff Xi 0 /
        Finset.univ.sup' Finset.univ_nonempty (fun θ_j ↦ Xi 0 θ_j) <
        Optimization.submodularCurvature (surrogateClassUtility M Xi 0) Finset.univ := by
  rcases cex1_surrogate_values with ⟨hg0, hg1, hguniv⟩
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  have hpos : ∀ e ∈ (Finset.univ : Finset (Fin 2)),
      surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 {e} ≠ 0 := by
    intro e _
    fin_cases e
    · dsimp only [Fin.zero_eta]; rw [hg0]; norm_num
    · dsimp only [Fin.mk_one]; rw [hg1]; norm_num
  have hnonred : ¬ ∃ i ∈ (Finset.univ : Finset (Fin 2)),
      surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 Finset.univ =
        surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0 (Finset.univ \ {i}) := by
    rintro ⟨i, _, hi⟩
    fin_cases i
    · dsimp only [Fin.zero_eta] at hi; rw [hguniv, hs0, hg1] at hi; norm_num at hi
    · dsimp only [Fin.mk_one] at hi; rw [hguniv, hs1, hg0] at hi; norm_num at hi
  have hcurv : Optimization.submodularCurvature
      (surrogateClassUtility cex1ObsModel cex1PenaltyMatrix 0) Finset.univ = 5 / 6 := by
    rw [eq_curvature_formula cex1ObsModel cex1PenaltyMatrix_isPenaltyMatrix 0
      Finset.univ_nonempty hpos, fin2_univ_inf', hguniv, hs0, hs1, hg0, hg1]
    norm_num
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun θ_j : Fin 4 ↦ cex1PenaltyMatrix 0 θ_j) = 1 / 2 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro θ_j _
      fin_cases θ_j <;> norm_num [cex1PenaltyMatrix, cex1RowWeights]
    · refine le_trans ?_
        (Finset.le_sup' (fun θ_j : Fin 4 ↦ cex1PenaltyMatrix 0 θ_j) (Finset.mem_univ 3))
      norm_num [cex1PenaltyMatrix, cex1RowWeights]
  have hprod_inf : ((Finset.univ : Finset (Fin 4)) ×ˢ Finset.univ).inf'
      (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun q ↦ |cex1PenaltyMatrix 0 q.1 - cex1PenaltyMatrix 0 q.2|) = 0 := by
    apply le_antisymm
    · have h00 : ((0 : Fin 4), (0 : Fin 4)) ∈ (Finset.univ : Finset (Fin 4)) ×ˢ Finset.univ :=
        Finset.mem_product.mpr ⟨Finset.mem_univ 0, Finset.mem_univ 0⟩
      refine (Finset.inf'_le
        (fun q : Fin 4 × Fin 4 ↦ |cex1PenaltyMatrix 0 q.1 - cex1PenaltyMatrix 0 q.2|)
        h00).trans ?_
      simp
    · rw [Finset.le_inf'_iff]
      exact fun _ _ ↦ abs_nonneg _
  have hmin_diff : minPairwisePenaltyDiff cex1PenaltyMatrix 0 = 1 / 10 := by
    have hoff : (Finset.univ : Finset (Fin 4)).offDiag.Nonempty := by decide
    rw [minPairwisePenaltyDiff_apply]
    simp only [hoff, ↓reduceDIte]
    apply le_antisymm
    · have h10 : ((1 : Fin 4), (0 : Fin 4)) ∈ (Finset.univ : Finset (Fin 4)).offDiag := by decide
      refine (Finset.inf'_le
        (fun q : Fin 4 × Fin 4 ↦ |cex1PenaltyMatrix 0 q.1 - cex1PenaltyMatrix 0 q.2|)
        h10).trans ?_
      norm_num [cex1PenaltyMatrix, cex1RowWeights]
    · rw [Finset.le_inf'_iff]
      rintro ⟨a, b⟩ hab
      have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
      fin_cases a <;> fin_cases b
      all_goals first | exact (hne rfl).elim | norm_num [cex1PenaltyMatrix, cex1RowWeights]
  refine ⟨cex1ObsModel, cex1PenaltyMatrix, cex1PenaltyMatrix_isPenaltyMatrix,
    cex1PenaltyMatrix_hasUniquePenalties, hpos, hnonred, hcurv, ?_, ?_, ?_⟩
  · rw [hprod_inf, hmax]; norm_num
  · rw [hmin_diff, hmax]; norm_num
  · rw [hmin_diff, hmax, hcurv]; norm_num

private noncomputable def cex2PenaltyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 / 3 | 0, 2 => 2 / 3
    | 1, 0 => 1 / 3 | 1, 1 => 0 | 1, 2 => 2 / 3
    | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | 2, 2 => 0

private lemma cex2PenaltyMatrix_isPenaltyMatrix : IsPenaltyMatrix cex2PenaltyMatrix := by
  rw [isPenaltyMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [cex2PenaltyMatrix]
  · fin_cases i <;> norm_num [cex2PenaltyMatrix, Fin.sum_univ_three]
  · fin_cases i <;> simp [cex2PenaltyMatrix]

private lemma cex2PenaltyMatrix_hasUniquePenalties : HasUniquePenalties cex2PenaltyMatrix := by
  rw [hasUniquePenalties_iff]
  intro p i j hij
  fin_cases p <;> fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | norm_num [cex2PenaltyMatrix]

private noncomputable def cex2ObsModel :
    ObservationModel (Fin 3) (Fin 2) (fun _ ↦ Fin 2) where
  lik i θ o :=
    if i = 0 then
      if θ = 2 then (if o = 0 then 1 / 4 else 3 / 4) else 1 / 2
    else
      if θ = 0 then (if o = 0 then 1 / 4 else 3 / 4) else 1 / 2
  lik_pos i θ o := by fin_cases i <;> fin_cases θ <;> fin_cases o <;> norm_num
  sum_lik_eq_one i θ := by
    fin_cases i <;> fin_cases θ <;> simp [Fin.sum_univ_two] <;> norm_num

private lemma cex2_obsEquivSets :
    cex2ObsModel.obsEquivSet 0 {0} = ({0, 1} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 0 {1} = ({0} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 1 {0} = ({0, 1} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 1 {1} = ({1, 2} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 2 {0} = ({2} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 2 {1} = ({1, 2} : Finset (Fin 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext θ; rw [cex2ObsModel.mem_obsEquivSet_singleton_iff];
      fin_cases θ <;> simp [cex2ObsModel, Fin.forall_fin_two])

private lemma cex2_obsEquivSets_univ :
    cex2ObsModel.obsEquivSet 0 Finset.univ = ({0} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 1 Finset.univ = ({1} : Finset (Fin 3)) ∧
    cex2ObsModel.obsEquivSet 2 Finset.univ = ({2} : Finset (Fin 3)) := by
  rcases cex2_obsEquivSets with ⟨h00, h01, h10, h11, h20, h21⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = {0} ∪ {1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [huniv, cex2ObsModel.obsEquivSet_union, h00, h01]; decide
  · rw [huniv, cex2ObsModel.obsEquivSet_union, h10, h11]; decide
  · rw [huniv, cex2ObsModel.obsEquivSet_union, h20, h21]; decide

/-- Genuine 3-hypothesis, 2-sensor M-RMPIS instance satisfying `IsPenaltyMatrix`,
`HasUniquePenalties`, and nonzero singleton utilities for every hypothesis and aggregate
objective, on which `c_Γ(D) = 3 / 5 < 1 = max_{θ_p ∈ Θ} c_{g_p}(D)`, refuting exact equality
between aggregate and maximum class curvature. -/
theorem counterexample_lma_cGamma_strict :
    ∃ (M : ObservationModel (Fin 3) (Fin 2) (fun _ ↦ Fin 2))
      (Xi : Matrix (Fin 3) (Fin 3) ℝ),
      IsPenaltyMatrix Xi ∧
      HasUniquePenalties Xi ∧
      (∀ (θ_p : Fin 3) (e : Fin 2), surrogateClassUtility M Xi θ_p {e} ≠ 0) ∧
      (∀ e : Fin 2, mrmpisObjective M Xi {e} ≠ 0) ∧
      Optimization.submodularCurvature (mrmpisObjective M Xi) Finset.univ = 3 / 5 ∧
      Finset.univ.sup' Finset.univ_nonempty
        (fun θ_p ↦ Optimization.submodularCurvature
          (surrogateClassUtility M Xi θ_p) Finset.univ) = 1 ∧
      Optimization.submodularCurvature (mrmpisObjective M Xi) Finset.univ <
        Finset.univ.sup' Finset.univ_nonempty
          (fun θ_p ↦ Optimization.submodularCurvature
            (surrogateClassUtility M Xi θ_p) Finset.univ) := by
  rcases cex2_obsEquivSets with ⟨h00, h01, h10, h11, h20, h21⟩
  rcases cex2_obsEquivSets_univ with ⟨hu0, hu1, hu2⟩
  have hs0 : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
  have hg00 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 0 {0} = 2 / 3 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h00]; norm_num [cex2PenaltyMatrix]
  have hg01 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 0 {1} = 1 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h01]; norm_num [cex2PenaltyMatrix]
  have hg0u : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 0 Finset.univ = 1 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, hu0]; norm_num [cex2PenaltyMatrix]
  have hg10 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 1 {0} = 2 / 3 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h10]; norm_num [cex2PenaltyMatrix]
  have hg11 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 1 {1} = 1 / 3 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h11]; norm_num [cex2PenaltyMatrix]
  have hg1u : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 1 Finset.univ = 1 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, hu1]; norm_num [cex2PenaltyMatrix]
  have hg20 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 2 {0} = 1 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h20]; norm_num [cex2PenaltyMatrix]
  have hg21 : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 2 {1} = 1 / 3 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, h21]; norm_num [cex2PenaltyMatrix]
  have hg2u : surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 2 Finset.univ = 1 := by
    rw [surrogateClassUtility_apply, totalPenalty_apply, hu2]; norm_num [cex2PenaltyMatrix]
  have hpos_class : ∀ (θ_p : Fin 3) (e : Fin 2),
      surrogateClassUtility cex2ObsModel cex2PenaltyMatrix θ_p {e} ≠ 0 := by
    intro θ_p e
    fin_cases θ_p <;> fin_cases e <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hg00]; norm_num
    · rw [hg01]; norm_num
    · rw [hg10]; norm_num
    · rw [hg11]; norm_num
    · rw [hg20]; norm_num
    · rw [hg21]; norm_num
  have hΓ0 : mrmpisObjective cex2ObsModel cex2PenaltyMatrix {0} = 7 / 3 := by
    rw [mrmpisObjective_apply, Fin.sum_univ_three, hg00, hg10, hg20]; norm_num
  have hΓ1 : mrmpisObjective cex2ObsModel cex2PenaltyMatrix {1} = 5 / 3 := by
    rw [mrmpisObjective_apply, Fin.sum_univ_three, hg01, hg11, hg21]; norm_num
  have hΓu : mrmpisObjective cex2ObsModel cex2PenaltyMatrix Finset.univ = 3 := by
    rw [mrmpisObjective_apply, Fin.sum_univ_three, hg0u, hg1u, hg2u]; norm_num
  have hpos_Γ : ∀ e : Fin 2, mrmpisObjective cex2ObsModel cex2PenaltyMatrix {e} ≠ 0 := by
    intro e
    fin_cases e
    · dsimp only [Fin.zero_eta]; rw [hΓ0]; norm_num
    · dsimp only [Fin.mk_one]; rw [hΓ1]; norm_num
  have hcΓ : Optimization.submodularCurvature
      (mrmpisObjective cex2ObsModel cex2PenaltyMatrix) Finset.univ = 3 / 5 := by
    rw [eq_curvature_mrmpisObjective cex2ObsModel cex2PenaltyMatrix_isPenaltyMatrix
      Finset.univ_nonempty (fun e _ ↦ hpos_Γ e), fin2_univ_inf', hΓu, hs0, hs1, hΓ0, hΓ1]
    norm_num
  have hc0 : Optimization.submodularCurvature
      (surrogateClassUtility cex2ObsModel cex2PenaltyMatrix 0) Finset.univ = 1 := by
    rw [submodularCurvature_surrogateClassUtility_eq_one_iff cex2ObsModel
      cex2PenaltyMatrix_isPenaltyMatrix 0 Finset.univ]
    exact ⟨0, Finset.mem_univ 0, hpos_class 0 0, by rw [hg0u, hs0, hg01]⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun θ_p : Fin 3 ↦ Optimization.submodularCurvature
        (surrogateClassUtility cex2ObsModel cex2PenaltyMatrix θ_p) Finset.univ) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun θ_p _ ↦
        submodularCurvature_surrogateClassUtility_le_one cex2ObsModel
          cex2PenaltyMatrix_isPenaltyMatrix θ_p Finset.univ
    · exact hc0.symm.trans_le (Finset.le_sup'
        (fun θ_p : Fin 3 ↦ Optimization.submodularCurvature
          (surrogateClassUtility cex2ObsModel cex2PenaltyMatrix θ_p) Finset.univ)
        (Finset.mem_univ 0))
  exact ⟨cex2ObsModel, cex2PenaltyMatrix, cex2PenaltyMatrix_isPenaltyMatrix,
    cex2PenaltyMatrix_hasUniquePenalties, hpos_class, hpos_Γ, hcΓ, hsup,
    by rw [hcΓ, hsup]; norm_num⟩

end Counterexamples

end Papers.arxiv_2502_14738
