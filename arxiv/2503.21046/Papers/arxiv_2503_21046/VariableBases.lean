module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fletcher Gates, Scott Rodney, "Geometric
   Structure in Weighted Alpert Wavelets", arXiv:2503.21046, https://arxiv.org/abs/2503.21046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21046.TowersAndProjections
import Mathlib.Analysis.PSeries

/-!
# Variable Alpert Bases: Completeness and $L^2(\mu)$ Expansion (`arXiv:2503.21046`, Section 5)

This module completes the formalization of Section 5 ("Variable Alpert Bases", `main.tex`
lines 308–371) of Fletcher Gates and Scott Rodney, *Geometric Structure in Weighted Alpert
Wavelets* (`arXiv:2503.21046`):

- Mutual orthogonality of all subspaces in the variable Alpert decomposition
  (`pairwise_orthogonal_variableAlpert`) and operator-level projection identities
  (`variableAlpertProj_comp_self`, `variableAlpertProj_isSymmetric`,
  `variableAlpertProj_comp_eq_zero_of_ne`, `variableAlpertProj_diff_eq_sub`).
- Completeness in $L^2(\mu)$ (`eq_zero_of_orthogonal_variableAlpert`,
  `iSup_variableAlpert_topologicalClosure_eq_top`) and Hilbert direct sum decomposition
  (`isHilbertSum_variableAlpert`).
- Unconditional $L^2(\mu)$ series expansion (`variable_alpert_hasSum_L2`,
  `variable_alpert_tsum_decomposition`), simultaneous $L^2(\mu)$ and $\mu$-almost everywhere
  convergence (`variable_alpert_exists_exhaustion_tendsto_L2_and_ae`), unified Theorem 3
  (`variable_alpert_bases`), and orthonormal Hilbert basis construction
  (`variableAlpertHilbertBasis`).
- Joint non-vacuity witness (`variableAlpertWitnessFamily`, `isVariableAlpertFamily_witness`).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_21046

/-- Index type for the three families of projections in Theorem 3 (`main.tex` line 329): `Sum.inl
Q` indexes $\triangle^\mu_{Q, U_Q, U_Q}$ ($Q \in D$), `Sum.inr (Sum.inl Q)` indexes
$\mathbb{E}^\mu_{Q, U_Q} - \mathbb{E}^\mu_{Q, U_{P(Q)}}$ ($Q \in D$), and `Sum.inr (Sum.inr T)`
indexes $\mathbb{E}^\mu_{T, U_T}$ ($T \in \tau(D)$). -/
abbrev VariableAlpertIndex {n : ℕ} (D : Set (Set (Fin n → ℝ))) : Type := ↥D ⊕ ↥D ⊕ ↥(dyadicTops D)

/-- The subspace of $L^2(\mu)$ corresponding to each index in `VariableAlpertIndex D` (`main.tex`
lines 329, 358). -/
noncomputable def variableAlpertSubspace {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n →
    ℝ))) (U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)) : VariableAlpertIndex D → Submodule ℝ (Lp ℝ
    2 μ)
  | Sum.inl Q => alpertSpace μ D Q.1 (U Q.1) (U Q.1)
  | Sum.inr (Sum.inl Q) => diffComponentSpace μ Q.1 (U Q.1) (U (parent D Q.1))
  | Sum.inr (Sum.inr T) => componentSpace μ T.1 (topFunctions D U T.1)

/-- The orthogonal projection on $L^2(\mu)$ corresponding to each index in `VariableAlpertIndex D`
(`main.tex` line 329). -/
noncomputable def variableAlpertProj {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set (Fin n → ℝ)))
    (U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)) : VariableAlpertIndex D → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2
    μ)
  | Sum.inl Q => alpertProj μ D Q.1 (U Q.1) (U Q.1)
  | Sum.inr (Sum.inl Q) => diffComponentProj μ Q.1 (U Q.1) (U (parent D Q.1))
  | Sum.inr (Sum.inr T) => componentProj μ T.1 (topFunctions D U T.1)

private theorem variableAlpertProj_eq_orthoProj {n : ℕ} (μ : Measure (Fin n → ℝ)) (D : Set (Set
    (Fin n → ℝ))) (U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)) (i : VariableAlpertIndex D) :
    variableAlpertProj μ D U i = orthoProj (variableAlpertSubspace μ D U i) := by
  rcases i with Q | Q | T
  · exact alpertProj_def μ D Q.1 (U Q.1) (U Q.1)
  · exact diffComponentProj_def μ Q.1 (U Q.1) (U (parent D Q.1))
  · exact componentProj_def μ T.1 (topFunctions D U T.1)

theorem finiteDimensional_variableAlpertSubspace {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set
    (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) (i : VariableAlpertIndex D) : FiniteDimensional ℝ
    (variableAlpertSubspace μ D U i) := by
  rcases i with ⟨Q, hQ⟩ | ⟨Q, hQ⟩ | ⟨T, hT⟩
  · exact finiteDimensional_alpertSpace μ hD hQ (hU.finite Q hQ) (U Q)
  · exact finiteDimensional_diffComponentSpace μ Q (hU.finite Q hQ) (U (parent D Q))
  · exact finiteDimensional_componentSpace μ T (hU.finite_topFunctions hT)

theorem hasOrthogonalProjection_variableAlpertSubspace {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set
    (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) (i : VariableAlpertIndex D) : (variableAlpertSubspace μ D U
    i).HasOrthogonalProjection := by
  have := finiteDimensional_variableAlpertSubspace μ hD hU i
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private theorem isOrtho_of_le_L2Cube_of_subset {n : ℕ} {μ : Measure (Fin n → ℝ)} {Q₁ S₂ : Set (Fin
    n → ℝ)} {W₁ W₂ : Set ((Fin n → ℝ) → ℝ)} {K₁ K₂ : Submodule ℝ (Lp ℝ 2 μ)} (hQ₁ : MeasurableSet
    Q₁) (hK₁ : K₁ ≤ L2Cube μ Q₁ ⊓ (componentSpace μ Q₁ W₁)ᗮ) (hK₂ : K₂ ≤ componentSpace μ S₂ W₂)
    (hsub : Q₁ ⊆ S₂) (hW : W₂ ⊆ W₁) : K₁ ⟂ K₂ := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro f hf g hg; have hf' := hK₁ hf
  rw [inner_eq_inner_restrictLpToSet_of_mem_L2Cube hQ₁ hf'.1 g]
  exact (Submodule.mem_orthogonal' _ _).mp hf'.2 _ (componentSpace_mono hW
    (restrictLpToSet_mem_componentSpace_of_subset hQ₁ hsub (hK₂ hg)))

private theorem parent_subset_and_exists_child_of_ssubset {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD
    : IsDyadicGrid D) {Q₁ Q₂ : Set (Fin n → ℝ)} (h₁ : Q₁ ∈ D) (h₂ : Q₂ ∈ D) (hsub : Q₁ ⊆ Q₂) (hne
    : Q₁ ≠ Q₂) : parent D Q₁ ⊆ Q₂ ∧ ∃ Q₂' ∈ children D Q₂, Q₁ ⊆ Q₂' := by
  rcases (mem_tower_iff_exists_iterate_parent hD h₁).mp (mem_tower_iff.mpr ⟨h₂, hsub⟩) with ⟨k, rfl⟩
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact hne rfl)
  refine ⟨?_, (parent D)^[k - 1] Q₁, ?_, hD.subset_iterate_parent h₁ (k - 1)⟩
  · simpa using hD.iterate_parent_subset_of_le h₁ hk
  · rw [hD.mem_children_iff_parent_eq (hD.iterate_parent_mem h₁ k)]
    refine ⟨hD.iterate_parent_mem h₁ (k - 1), ?_⟩
    rw [← Function.iterate_succ_apply' (parent D) (k - 1) Q₁, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hk]

private theorem isOrtho_alpertSpace_of_le_L2Cube_of_ssubset {n : ℕ} {μ : Measure (Fin n → ℝ)} {D :
    Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {Q₁ Q₂ : Set (Fin n → ℝ)} (h₁ : Q₁ ∈ D) (h₂ : Q₂
    ∈ D) (hsub : Q₁ ⊆ Q₂) (hne : Q₁ ≠ Q₂) {W₁ U₂ V₂ : Set ((Fin n → ℝ) → ℝ)} {K₁ : Submodule ℝ (Lp
    ℝ 2 μ)} (hK₁ : K₁ ≤ L2Cube μ Q₁ ⊓ (componentSpace μ Q₁ W₁)ᗮ) (hW : U₂ ⊆ W₁) : K₁ ⟂ alpertSpace
    μ D Q₂ U₂ V₂ := by
  rcases (parent_subset_and_exists_child_of_ssubset hD h₁ h₂ hsub hne).2 with ⟨Q₂', hQ₂'c, hQ₁Q₂'⟩
  have hQ₁meas : MeasurableSet Q₁ := (hD.isCube Q₁ h₁).measurableSet
  have hle_amb : alpertSpace μ D Q₂ U₂ V₂ ≤ alpertAmbientSpace μ D Q₂ U₂ := fun _ hf =>
    (mem_alpertSpace_iff_inner.mp hf).1
  refine Submodule.IsOrtho.mono le_rfl hle_amb ?_
  rw [Submodule.isOrtho_comm, Submodule.isOrtho_iff_le, alpertAmbientSpace_def]
  refine iSup₂_le fun R hR => ?_
  rw [← Submodule.isOrtho_iff_le, Submodule.isOrtho_comm]
  by_cases hRQ₂' : R = Q₂'
  · subst hRQ₂'; exact isOrtho_of_le_L2Cube_of_subset hQ₁meas hK₁ le_rfl hQ₁Q₂' hW
  · have hdisj : Disjoint Q₁ R := (hD.pairwiseDisjoint_children h₂ hQ₂'c hR (Ne.symm
      hRQ₂')).mono_left hQ₁Q₂'
    exact (L2Cube_isOrtho_of_disjoint hdisj).mono (hK₁.trans inf_le_left) componentSpace_le_L2Cube

private theorem alpertSpace_le_L2Cube_inf_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set
    (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) : alpertSpace μ D Q (U Q) (U
    Q) ≤ L2Cube μ Q ⊓ (componentSpace μ Q (U Q))ᗮ := by
  rw [alpertSpace_eq_inf_orthogonal (hD.isCube Q hQ) (hU.subset_l2Loc Q hQ)]
  exact inf_le_inf_right _ alpertAmbientSpace_le_L2Cube

private theorem diffComponentSpace_le_L2Cube_inf_orthogonal {n : ℕ} {μ : Measure (Fin n → ℝ)} (Q :
    Set (Fin n → ℝ)) (V U : Set ((Fin n → ℝ) → ℝ)) : diffComponentSpace μ Q V U ≤ L2Cube μ Q ⊓
    (componentSpace μ Q U)ᗮ := by
  rw [diffComponentSpace_def]
  exact inf_le_inf_right _ componentSpace_le_L2Cube

/-- Mutual orthogonality of all subspaces in the variable Alpert decomposition of $L^2(\mu)$
(`main.tex` lines 329, 358). -/
theorem pairwise_orthogonal_variableAlpert {n : ℕ} (μ : Measure (Fin n → ℝ)) {D : Set (Set (Fin n
    → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) : Pairwise fun i j : VariableAlpertIndex D =>
    variableAlpertSubspace μ D U i ⟂ variableAlpertSubspace μ D U j := by
  have hAT : ∀ (Q : D) (T : dyadicTops D), alpertSpace μ D Q.1 (U Q.1) (U Q.1) ⟂ componentSpace μ
      T.1 (topFunctions D U T.1) := by
    rintro ⟨Q, hQ⟩ ⟨T, hT⟩
    by_cases hTQ : T = towerTop D Q
    · subst hTQ
      exact isOrtho_of_le_L2Cube_of_subset (hD.isCube Q hQ).measurableSet
        (alpertSpace_le_L2Cube_inf_orthogonal hD hU hQ) le_rfl (subset_towerTop_self hQ)
        (topFunctions_subset_of_subset hQ (subset_towerTop_self hQ))
    · have hdisj : Disjoint Q T := (pairwiseDisjoint_dyadicTops hD
        (mem_dyadicTops_iff.mpr ⟨Q, hQ, rfl⟩) hT (Ne.symm hTQ)).mono_left (subset_towerTop_self hQ)
      exact (L2Cube_isOrtho_of_disjoint hdisj).mono alpertSpace_le_L2Cube componentSpace_le_L2Cube
  have hDT : ∀ (Q : D) (T : dyadicTops D), diffComponentSpace μ Q.1 (U Q.1) (U (parent D Q.1)) ⟂
      componentSpace μ T.1 (topFunctions D U T.1) := by
    rintro ⟨Q, hQ⟩ ⟨T, hT⟩
    by_cases hTQ : T = towerTop D Q
    · subst hTQ
      have hPsub : parent D Q ⊆ towerTop D Q := fun _ hx => mem_towerTop_iff.mpr ⟨parent D Q,
        mem_tower_iff.mpr ⟨hD.parent_mem hQ, hD.subset_parent hQ⟩, hx⟩
      exact isOrtho_of_le_L2Cube_of_subset (hD.isCube Q hQ).measurableSet
        (diffComponentSpace_le_L2Cube_inf_orthogonal Q (U Q) (U (parent D Q))) le_rfl
        (subset_towerTop_self hQ) (topFunctions_subset_of_subset (hD.parent_mem hQ) hPsub)
    · have hdisj : Disjoint Q T := (pairwiseDisjoint_dyadicTops hD
        (mem_dyadicTops_iff.mpr ⟨Q, hQ, rfl⟩) hT (Ne.symm hTQ)).mono_left (subset_towerTop_self hQ)
      exact (L2Cube_isOrtho_of_disjoint hdisj).mono diffComponentSpace_le_L2Cube
        componentSpace_le_L2Cube
  have hAD : ∀ (Q₁ Q₂ : D), alpertSpace μ D Q₁.1 (U Q₁.1) (U Q₁.1) ⟂ diffComponentSpace μ Q₂.1 (U
      Q₂.1) (U (parent D Q₂.1)) := by
    rintro ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩
    by_cases hdisj : Disjoint Q₁ Q₂
    · exact (L2Cube_isOrtho_of_disjoint hdisj).mono alpertSpace_le_L2Cube
        diffComponentSpace_le_L2Cube
    · rcases hD.subset_or_subset_of_not_disjoint h₁ h₂ hdisj with h12 | h21
      · exact isOrtho_of_le_L2Cube_of_subset (hD.isCube Q₁ h₁).measurableSet
          (alpertSpace_le_L2Cube_inf_orthogonal hD hU h₁) diffComponentSpace_le_componentSpace h12
          (hU.anti_of_subset hD h₁ h₂ h12)
      · by_cases hne : Q₂ = Q₁
        · subst hne
          exact isOrtho_of_le_L2Cube_of_subset (hD.isCube Q₂ h₂).measurableSet
            (alpertSpace_le_L2Cube_inf_orthogonal hD hU h₂) diffComponentSpace_le_componentSpace
            Subset.rfl Subset.rfl
        · have hPsub := (parent_subset_and_exists_child_of_ssubset hD h₂ h₁ h21 hne).1
          exact (isOrtho_alpertSpace_of_le_L2Cube_of_ssubset hD h₂ h₁ h21 hne
            (diffComponentSpace_le_L2Cube_inf_orthogonal Q₂ (U Q₂) (U (parent D Q₂)))
            (hU.anti_of_subset hD (hD.parent_mem h₂) h₁ hPsub)).symm
  rintro (⟨Q₁, h₁⟩ | ⟨Q₁, h₁⟩ | ⟨T₁, h₁⟩) (⟨Q₂, h₂⟩ | ⟨Q₂, h₂⟩ | ⟨T₂, h₂⟩) hne
  · have hQne : Q₁ ≠ Q₂ := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    by_cases hdisj : Disjoint Q₁ Q₂
    · exact (L2Cube_isOrtho_of_disjoint hdisj).mono alpertSpace_le_L2Cube alpertSpace_le_L2Cube
    · rcases hD.subset_or_subset_of_not_disjoint h₁ h₂ hdisj with h12 | h21
      · exact isOrtho_alpertSpace_of_le_L2Cube_of_ssubset hD h₁ h₂ h12 hQne
          (alpertSpace_le_L2Cube_inf_orthogonal hD hU h₁) (hU.anti_of_subset hD h₁ h₂ h12)
      · exact (isOrtho_alpertSpace_of_le_L2Cube_of_ssubset hD h₂ h₁ h21 (Ne.symm hQne)
          (alpertSpace_le_L2Cube_inf_orthogonal hD hU h₂) (hU.anti_of_subset hD h₂ h₁ h21)).symm
  · exact hAD ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩
  · exact hAT ⟨Q₁, h₁⟩ ⟨T₂, h₂⟩
  · exact (hAD ⟨Q₂, h₂⟩ ⟨Q₁, h₁⟩).symm
  · have hQne : Q₁ ≠ Q₂ := fun h => hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h))
    by_cases hdisj : Disjoint Q₁ Q₂
    · exact (L2Cube_isOrtho_of_disjoint hdisj).mono diffComponentSpace_le_L2Cube
        diffComponentSpace_le_L2Cube
    · rcases hD.subset_or_subset_of_not_disjoint h₁ h₂ hdisj with h12 | h21
      · have hPsub := (parent_subset_and_exists_child_of_ssubset hD h₁ h₂ h12 hQne).1
        exact isOrtho_of_le_L2Cube_of_subset (hD.isCube Q₁ h₁).measurableSet
          (diffComponentSpace_le_L2Cube_inf_orthogonal Q₁ (U Q₁) (U (parent D Q₁)))
          diffComponentSpace_le_componentSpace h12
          (hU.anti_of_subset hD (hD.parent_mem h₁) h₂ hPsub)
      · have hPsub := (parent_subset_and_exists_child_of_ssubset hD h₂ h₁ h21 (Ne.symm hQne)).1
        exact (isOrtho_of_le_L2Cube_of_subset (hD.isCube Q₂ h₂).measurableSet
          (diffComponentSpace_le_L2Cube_inf_orthogonal Q₂ (U Q₂) (U (parent D Q₂)))
          diffComponentSpace_le_componentSpace h21
          (hU.anti_of_subset hD (hD.parent_mem h₂) h₁ hPsub)).symm
  · exact hDT ⟨Q₁, h₁⟩ ⟨T₂, h₂⟩
  · exact (hAT ⟨Q₂, h₂⟩ ⟨T₁, h₁⟩).symm
  · exact (hDT ⟨Q₂, h₂⟩ ⟨T₁, h₁⟩).symm
  · have hTne : T₁ ≠ T₂ := fun h => hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h))
    exact (L2Cube_isOrtho_of_disjoint (pairwiseDisjoint_dyadicTops hD h₁ h₂ hTne)).mono
      componentSpace_le_L2Cube componentSpace_le_L2Cube

/-- Idempotence of each projection in the variable Alpert decomposition (`main.tex` line 329). -/
theorem variableAlpertProj_comp_self {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (i : VariableAlpertIndex D) :
    (variableAlpertProj μ D U i).comp (variableAlpertProj μ D U i) =
      variableAlpertProj μ D U i := by
  have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
  rw [variableAlpertProj_eq_orthoProj]
  exact orthoProj_comp_self _

/-- Self-adjointness of each projection in the variable Alpert decomposition
(`main.tex` line 329). -/
theorem variableAlpertProj_isSymmetric {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (i : VariableAlpertIndex D) (f g : Lp ℝ 2 μ) :
    inner ℝ (variableAlpertProj μ D U i f) g = inner ℝ f (variableAlpertProj μ D U i g) := by
  have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
  rw [variableAlpertProj_eq_orthoProj]
  exact orthoProj_inner_eq_inner_orthoProj _ f g

/-- Mutual orthogonality of distinct projections in the variable Alpert decomposition
(`main.tex` line 329). -/
theorem variableAlpertProj_comp_eq_zero_of_ne {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {i j : VariableAlpertIndex D} (hij : i ≠ j) :
    (variableAlpertProj μ D U i).comp (variableAlpertProj μ D U j) = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
  rw [ContinuousLinearMap.comp_apply, zero_apply,
    variableAlpertProj_eq_orthoProj, orthoProj_eq_zero_iff]
  have hmem : variableAlpertProj μ D U j f ∈ variableAlpertSubspace μ D U j := by
    rw [variableAlpertProj_eq_orthoProj]
    exact orthoProj_apply_mem _ f
  exact (Submodule.isOrtho_iff_le.mp (pairwise_orthogonal_variableAlpert μ hD hU hij.symm)) hmem

/-- Explicit difference-of-projections form for the middle family of `variableAlpertProj`
(`main.tex` lines 319, 329). -/
theorem variableAlpertProj_diff_eq_sub {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) :
    variableAlpertProj μ D U (Sum.inr (Sum.inl ⟨Q, hQ⟩)) =
      componentProj μ Q (U Q) - componentProj μ Q (U (parent D Q)) :=
  diffComponentProj_eq_sub μ Q (hU.finite Q hQ) (hU.finite (parent D Q) (hD.parent_mem hQ))
    (hU.subset_of_parent hD hQ)

private theorem componentProj_eq_restrictLpToSet_iterate_parent_of_ortho {n : ℕ} {μ : Measure (Fin
    n → ℝ)} {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n →
    ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) {f : Lp ℝ 2 μ} (halpert : ∀ Q ∈ D, alpertProj μ D
    Q (U Q) (U Q) f = 0) (hdiff : ∀ Q ∈ D, diffComponentProj μ Q (U Q) (U (parent D Q)) f = 0) {Q₀
    : Set (Fin n → ℝ)} (hQ₀ : Q₀ ∈ D) {j k : ℕ} (hjk : j ≤ k) : componentProj μ ((parent D)^[j]
    Q₀) (U ((parent D)^[j] Q₀)) f = restrictLpToSet μ ((parent D)^[j] Q₀) (componentProj μ
    ((parent D)^[k] Q₀) (U ((parent D)^[k] Q₀)) f) := by
  have hone : ∀ Q ∈ D, componentProj μ Q (U Q) f = restrictLpToSet μ Q (componentProj μ (parent D
      Q) (U (parent D Q)) f) := fun Q hQ => by
    have hP : parent D Q ∈ D := hD.parent_mem hQ
    have hQc : Q ∈ children D (parent D Q) := (hD.mem_children_iff_parent_eq hP).mpr ⟨hQ, rfl⟩
    have hd := hdiff Q hQ
    rw [diffComponentProj_eq_sub μ Q (hU.finite Q hQ) (hU.finite (parent D Q) hP)
      (hU.subset_of_parent hD hQ), sub_apply] at hd
    have hstep := componentProj_child_eq_restrictLpToSet_alpertProj_add_diff_add hD hU hP hQc f
    rw [halpert (parent D Q) hP, restrictLpToSet_zero, hd, zero_add, zero_add] at hstep
    exact hstep
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    exact (restrictLpToSet_eq_self_of_mem_L2Cube (hD.isCube _ (hD.iterate_parent_mem hQ₀
      j)).measurableSet (componentSpace_le_L2Cube (componentProj_apply_mem μ _ _ f))).symm
  | succ d ih =>
    have hjd : (parent D)^[j + d] Q₀ ∈ D := hD.iterate_parent_mem hQ₀ (j + d)
    rw [ih (Nat.le_add_right j d), hone ((parent D)^[j + d] Q₀) hjd, ←
      Function.iterate_succ_apply' (parent D) (j + d) Q₀, ← Nat.add_assoc,
      restrictLpToSet_restrictLpToSet_of_subset (hD.isCube _ (hD.iterate_parent_mem hQ₀
      j)).measurableSet (hD.isCube _ hjd).measurableSet (hD.iterate_parent_subset_of_le hQ₀
      (Nat.le_add_right j d))]

private theorem exists_stabilized_U_iterate_parent {n : ℕ} {μ : Measure (Fin n → ℝ)} {D : Set (Set
    (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU :
    IsVariableAlpertFamily μ D U) {Q₀ : Set (Fin n → ℝ)} (hQ₀ : Q₀ ∈ D) : ∃ K₀ : ℕ, ∀ k ≥ K₀, U
    ((parent D)^[k] Q₀) = topFunctions D U (towerTop D Q₀) := by
  classical
  let S : ℕ → Set (Fin n → ℝ) := fun k => (parent D)^[k] Q₀
  let T := towerTop D Q₀
  have hSsubT : ∀ k : ℕ, S k ⊆ T := fun k => by
    change S k ⊆ towerTop D Q₀
    rw [towerTop_eq_iUnion_iterate_parent hD hQ₀]; exact subset_iUnion S k
  have htop_eq : topFunctions D U T = ⋂ m : ℕ, U (S m) := by
    ext p; simp only [mem_topFunctions_iff, mem_iInter]
    refine ⟨fun h m => h (S m) (hD.iterate_parent_mem hQ₀ m) (hSsubT m), fun h Q hQD hQT => ?_⟩
    rcases (hD.isCube Q hQD).nonempty with ⟨x, hxQ⟩; have hxT : x ∈ ⋃ m : ℕ, S m := by
      rw [← towerTop_eq_iUnion_iterate_parent hD hQ₀]; exact hQT hxQ
    rcases mem_iUnion.mp hxT with ⟨m, hxSm⟩
    have hnd : ¬Disjoint Q (S m) := Set.not_disjoint_iff.mpr ⟨x, hxQ, hxSm⟩
    rcases hD.subset_or_subset_of_not_disjoint hQD (hD.iterate_parent_mem hQ₀ m) hnd with
      hsub | hsub
    · exact hU.anti_of_subset hD hQD (hD.iterate_parent_mem hQ₀ m) hsub (h m)
    · rcases (mem_tower_iff_exists_iterate_parent hD hQ₀).mp (mem_tower_iff.mpr
        ⟨hQD, (hD.subset_iterate_parent hQ₀ m).trans hsub⟩) with ⟨r, rfl⟩
      exact h r
  have hfin₀ := hU.finite Q₀ hQ₀
  let bad := hfin₀.toFinset.filter (fun p => p ∉ topFunctions D U T)
  have hbad : ∀ p : (Fin n → ℝ) → ℝ, ∃ m : ℕ, p ∈ bad → p ∉ U (S m) := fun p => by
    by_cases hp : p ∈ bad
    · have hpnot : p ∉ ⋂ m : ℕ, U (S m) := htop_eq ▸ (Finset.mem_filter.mp hp).2
      simp only [mem_iInter, not_forall] at hpnot
      rcases hpnot with ⟨m, hm⟩; exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose m hm using hbad
  refine ⟨bad.sup m, fun k hk => Subset.antisymm (fun p hp => ?_) (topFunctions_subset_of_subset
    (hD.iterate_parent_mem hQ₀ k) (hSsubT k))⟩
  by_contra hpnot
  have hpbad : p ∈ bad := Finset.mem_filter.mpr ⟨hfin₀.mem_toFinset.mpr
    (hU.subset_of_iterate_parent hD hQ₀ k hp), hpnot⟩
  have hmk : m p ≤ k := le_trans (Finset.le_sup hpbad) hk
  exact hm p hpbad (hU.anti_of_subset hD (hD.iterate_parent_mem hQ₀ (m p)) (hD.iterate_parent_mem
    hQ₀ k) (hD.iterate_parent_subset_of_le hQ₀ hmk) hp)

private theorem exists_stabilized_antitone_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : ℕ → Submodule ℝ V) (hN : Antitone N) (K₀ : ℕ) : ∃ K₁ ≥ K₀, ∀ k ≥
    K₁, N k = N K₁ := by
  suffices h : ∀ d : ℕ, ∀ K ≥ K₀, Module.finrank ℝ (N K) ≤ d → ∃ K₁ ≥ K₀, ∀ k ≥ K₁, N k = N K₁
      from h (Module.finrank ℝ (N K₀)) K₀ le_rfl le_rfl
  intro d; induction d with
  | zero =>
    intro K hK hd
    refine ⟨K, hK, fun k hk => Submodule.eq_of_le_of_finrank_eq (hN hk) ?_⟩
    have h1 := Submodule.finrank_mono (hN hk); omega
  | succ d ih =>
    intro K hK hd
    by_cases hstab : ∀ k ≥ K, N k = N K
    · exact ⟨K, hK, hstab⟩
    · push Not at hstab; rcases hstab with ⟨K', hKK', hne⟩
      have hlt : Module.finrank ℝ (N K') < Module.finrank ℝ (N K) := lt_of_le_of_ne
        (Submodule.finrank_mono (hN hKK')) (fun heq => hne (Submodule.eq_of_le_of_finrank_eq (hN
        hKK') heq))
      exact ih K' (le_trans hK hKK') (by omega)

private noncomputable def spanToComponentLinearMap {n : ℕ} (μ : Measure (Fin n → ℝ)) (S : Set (Fin
    n → ℝ)) (W : Set ((Fin n → ℝ) → ℝ)) (hW : ∀ p ∈ W, MemLp (S.indicator p) 2 μ) : Submodule.span
    ℝ W →ₗ[ℝ] Lp ℝ 2 μ where
  toFun p := restrictToLp μ S p.1
  map_add' p q := by
    have hp := memLp_indicator_of_mem_span hW p.2; have hq := memLp_indicator_of_mem_span hW q.2
    have hpq := memLp_indicator_of_mem_span hW (Submodule.add_mem _ p.2 q.2)
    dsimp; rw [restrictToLp_of_memLp hp, restrictToLp_of_memLp hq, restrictToLp_of_memLp hpq, ←
      MemLp.toLp_add hp hq]
    exact MemLp.toLp_congr hpq (hp.add hq) (Filter.EventuallyEq.of_eq (Set.indicator_add S p.1
      q.1))
  map_smul' c p := by
    have hp := memLp_indicator_of_mem_span hW p.2
    have hcp := memLp_indicator_of_mem_span hW (Submodule.smul_mem _ c p.2)
    dsimp; rw [restrictToLp_of_memLp hp, restrictToLp_of_memLp hcp, ← MemLp.toLp_const_smul c hp]
    exact MemLp.toLp_congr hcp (hp.const_smul c) (Filter.EventuallyEq.of_eq
      (Set.indicator_const_smul S c p.1))

private theorem restrictLpToSet_restrictToLp_of_subset {n : ℕ} {μ : Measure (Fin n → ℝ)} {S₁ S₂ :
    Set (Fin n → ℝ)} (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂) {p : (Fin n → ℝ) → ℝ} (hp₁ : MemLp
    (S₁.indicator p) 2 μ) (hp₂ : MemLp (S₂.indicator p) 2 μ) : restrictLpToSet μ S₁ (restrictToLp
    μ S₂ p) = restrictToLp μ S₁ p := by
  ext1
  filter_upwards [coeFn_restrictLpToSet hS₁ (restrictToLp μ S₂ p), coeFn_restrictToLp hp₂,
    coeFn_restrictToLp hp₁] with x hx1 hx2 hx3
  rw [hx1, hx3]; by_cases hx : x ∈ S₁
  · simp [hx, hx2, hsub hx]
  · simp [hx]

private theorem exists_stabilized_span_rep_iterate_parent {n : ℕ} {μ : Measure (Fin n → ℝ)} {D :
    Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU
    : IsVariableAlpertFamily μ D U) {f : Lp ℝ 2 μ} (halpert : ∀ Q ∈ D, alpertProj μ D Q (U Q) (U
    Q) f = 0) (hdiff : ∀ Q ∈ D, diffComponentProj μ Q (U Q) (U (parent D Q)) f = 0) {Q₀ : Set (Fin
    n → ℝ)} (hQ₀ : Q₀ ∈ D) : ∃ (K₁ : ℕ) (p : Submodule.span ℝ (topFunctions D U (towerTop D Q₀))),
    ∀ k ≥ K₁, U ((parent D)^[k] Q₀) = topFunctions D U (towerTop D Q₀) ∧ componentProj μ ((parent
    D)^[k] Q₀) (U ((parent D)^[k] Q₀)) f = restrictToLp μ ((parent D)^[k] Q₀) p.1 := by
  rcases exists_stabilized_U_iterate_parent hD hU hQ₀ with ⟨K₀, hK₀⟩
  let S : ℕ → Set (Fin n → ℝ) := fun k => (parent D)^[k] Q₀
  let T := towerTop D Q₀; let UT := topFunctions D U T
  have hUTfin : UT.Finite := hU.finite_topFunctions (mem_dyadicTops_iff.mpr ⟨Q₀, hQ₀, rfl⟩)
  have : FiniteDimensional ℝ (Submodule.span ℝ UT) := FiniteDimensional.span_of_finite ℝ hUTfin
  have hUT_memLp : ∀ (k : ℕ), ∀ q ∈ UT, MemLp ((S k).indicator q) 2 μ := fun k q hq => by
    have hqloc : MemL2Loc μ q := mem_l2Loc_iff.mp (hU.subset_l2Loc Q₀ hQ₀
      (topFunctions_subset_of_subset hQ₀ (subset_towerTop_self hQ₀) hq))
    exact hqloc.memLp_indicator_cube (hD.isCube (S k) (hD.iterate_parent_mem hQ₀ k))
  let Ψ : ∀ k : ℕ, Submodule.span ℝ UT →ₗ[ℝ] Lp ℝ 2 μ := fun k => spanToComponentLinearMap μ (S k)
    UT (hUT_memLp k)
  have hΨ_res : ∀ {j k : ℕ}, j ≤ k → ∀ p : Submodule.span ℝ UT, restrictLpToSet μ (S j) (Ψ k p) =
      Ψ j p := fun {j k} hjk p => restrictLpToSet_restrictToLp_of_subset (hD.isCube (S j)
      (hD.iterate_parent_mem hQ₀ j)).measurableSet (hD.iterate_parent_subset_of_le hQ₀ hjk)
      (memLp_indicator_of_mem_span (hUT_memLp j) p.2) (memLp_indicator_of_mem_span (hUT_memLp k)
      p.2)
  have hker_anti : Antitone (fun k => LinearMap.ker (Ψ k)) := fun j k hjk p hp => by
    rw [LinearMap.mem_ker] at hp ⊢; rw [← hΨ_res hjk p, hp, restrictLpToSet_zero]
  rcases exists_stabilized_antitone_submodule (fun k => LinearMap.ker (Ψ k)) hker_anti K₀ with
    ⟨K₁, hK₀K₁, hK₁⟩
  have hmem_range : ∀ k : ℕ, ∃ p : Submodule.span ℝ UT, Ψ k p = componentProj μ (S k) UT f := fun
      k => by
    rcases mem_componentSpace_iff.mp (componentProj_apply_mem μ (S k) UT f) with ⟨p, hp, hLp, heq⟩
    refine ⟨⟨p, hp⟩, ?_⟩; dsimp [Ψ, spanToComponentLinearMap]; rw [restrictToLp_of_memLp hLp, heq]
  rcases hmem_range K₁ with ⟨p, hpK₁⟩
  refine ⟨K₁, p, fun k hk => ⟨hK₀ k (le_trans hK₀K₁ hk), ?_⟩⟩
  rw [hK₀ k (le_trans hK₀K₁ hk)]; rcases hmem_range k with ⟨pk, hpk⟩
  have hdiff_ker : pk - p ∈ LinearMap.ker (Ψ K₁) := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, ← hΨ_res hk pk, hpk, hpK₁]
    have hcomp := componentProj_eq_restrictLpToSet_iterate_parent_of_ortho hD hU halpert hdiff hQ₀
      hk
    change componentProj μ (S K₁) (U (S K₁)) f = restrictLpToSet μ (S K₁) (componentProj μ (S k)
      (U (S k)) f) at hcomp
    rw [hK₀ K₁ hK₀K₁, hK₀ k (le_trans hK₀K₁ hk)] at hcomp; exact hcomp.symm
  rw [← hK₁ k hk, LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff_ker
  rw [← hpk, hdiff_ker]; rfl

private theorem tendsto_iterate_parent_indicator {n : ℕ} {D : Set (Set (Fin n → ℝ))} (hD :
    IsDyadicGrid D) {Q₀ : Set (Fin n → ℝ)} (hQ₀ : Q₀ ∈ D) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Tendsto (fun k : ℕ => ((parent D)^[k] Q₀).indicator g x) atTop (𝓝 ((towerTop D Q₀).indicator g
    x)) := by
  have hT : towerTop D Q₀ = ⋃ k : ℕ, (parent D)^[k] Q₀ := towerTop_eq_iUnion_iterate_parent hD hQ₀
  by_cases hx : x ∈ towerTop D Q₀
  · rw [Set.indicator_of_mem hx]
    rcases mem_iUnion.mp (hT ▸ hx) with ⟨k₀, hxk₀⟩
    exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => Set.indicator_of_mem
      (hD.iterate_parent_subset_of_le hQ₀ hk hxk₀) g
  · rw [Set.indicator_of_notMem hx]
    have hnot : ∀ k : ℕ, ((parent D)^[k] Q₀).indicator g x = 0 := fun k => Set.indicator_of_notMem
      (fun hxk => hx (hT ▸ mem_iUnion.mpr ⟨k, hxk⟩)) g
    simp [hnot]

/-- Completeness of the variable Alpert projections in Theorem 3 (`main.tex` lines 329–330,
355–359): any $f \in L^2(\mu)$ annihilated by all $\triangle^\mu_{Q, U_Q, U_Q}$ ($Q \in D$), all
$\mathbb{E}^\mu_{Q, U_Q} - \mathbb{E}^\mu_{Q, U_{P(Q)}}$ ($Q \in D$), and all $\mathbb{E}^\mu_{T,
U_T}$ ($T \in \tau(D)$) is zero. -/
theorem eq_zero_of_orthogonal_variableAlpert {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n →
    ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) {f : Lp ℝ 2 μ} (halpert : ∀ Q
    ∈ D, alpertProj μ D Q (U Q) (U Q) f = 0) (hdiff : ∀ Q ∈ D, diffComponentProj μ Q (U Q) (U
    (parent D Q)) f = 0) (htop : ∀ T ∈ dyadicTops D, componentProj μ T (topFunctions D U T) f = 0)
    : f = 0 := by
  have hcomp_zero : ∀ Q₀ ∈ D, componentProj μ Q₀ (U Q₀) f = 0 := fun Q₀ hQ₀ => by
    let S : ℕ → Set (Fin n → ℝ) := fun k => (parent D)^[k] Q₀
    let T := towerTop D Q₀; let UT := topFunctions D U T
    rcases exists_stabilized_span_rep_iterate_parent hD hU halpert hdiff hQ₀ with ⟨K₁, p, hK₁⟩
    have hUT_memLp : ∀ k : ℕ, MemLp ((S k).indicator p.1) 2 μ := fun k => by
      refine memLp_indicator_of_mem_span (fun q hq => ?_) p.2
      have hqloc : MemL2Loc μ q := mem_l2Loc_iff.mp (hU.subset_l2Loc Q₀ hQ₀
        (topFunctions_subset_of_subset hQ₀ (subset_towerTop_self hQ₀) hq))
      exact hqloc.memLp_indicator_cube (hD.isCube (S k) (hD.iterate_parent_mem hQ₀ k))
    have hae_meas : AEStronglyMeasurable (T.indicator p.1) μ := aestronglyMeasurable_of_tendsto_ae
      atTop (fun k => (hUT_memLp k).aestronglyMeasurable) (ae_of_all μ
      (tendsto_iterate_parent_indicator hD hQ₀ p.1))
    have hbound : ∀ᶠ k in atTop, eLpNorm ((S k).indicator p.1) 2 μ ≤ ENNReal.ofReal ‖f‖ := by
      rw [eventually_atTop]; refine ⟨K₁, fun k hk => ?_⟩
      have hrep : componentProj μ (S k) (U (S k)) f = restrictToLp μ (S k) p.1 := (hK₁ k hk).2
      rw [restrictToLp_of_memLp (hUT_memLp k)] at hrep
      have hnorm : ‖(hUT_memLp k).toLp ((S k).indicator p.1)‖ ≤ ‖f‖ := by
        have := hasOrthogonalProjection_componentSpace μ (S k) (hU.finite (S k)
          (hD.iterate_parent_mem hQ₀ k))
        rw [← hrep, componentProj_eq_starProjection]
        exact (componentSpace μ (S k) (U (S k))).norm_starProjection_apply_le f
      have heLp : eLpNorm ((S k).indicator p.1) 2 μ = ENNReal.ofReal ‖(hUT_memLp k).toLp ((S
          k).indicator p.1)‖ := by
        rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hUT_memLp k).eLpNorm_ne_top]
      rw [heLp]; exact ENNReal.ofReal_le_ofReal hnorm
    have hTp : MemLp (T.indicator p.1) 2 μ := (Lp.eLpNorm_le_of_ae_tendsto hbound (fun k =>
      (hUT_memLp k).aestronglyMeasurable) hae_meas (ae_of_all μ (tendsto_iterate_parent_indicator
      hD hQ₀ p.1))).trans_lt ENNReal.ofReal_lt_top
    let gT : Lp ℝ 2 μ := hTp.toLp (T.indicator p.1)
    have hgT_mem : gT ∈ componentSpace μ T UT := mem_componentSpace_iff.mpr ⟨p.1, p.2, hTp, rfl⟩
    have hT_top : T ∈ dyadicTops D := mem_dyadicTops_iff.mpr ⟨Q₀, hQ₀, rfl⟩
    have := hasOrthogonalProjection_componentSpace μ T (hU.finite_topFunctions hT_top)
    have hf_ortho_T : f ∈ (componentSpace μ T UT)ᗮ := by
      have htopT := htop T hT_top
      rw [componentProj_def] at htopT
      exact (orthoProj_eq_zero_iff (componentSpace μ T UT)).mp htopT
    have hinner_gT : inner ℝ f gT = 0 := (Submodule.mem_orthogonal' _ _).mp hf_ortho_T gT hgT_mem
    have hfgT_int : Integrable (fun x => inner ℝ (f x) (gT x)) μ := (Lp.memLp f).integrable_inner
      (Lp.memLp gT)
    have h_int_tendsto : Tendsto (fun k : ℕ => ∫ x, (S k).indicator (fun x => inner ℝ (f x) (gT
        x)) x ∂μ) atTop (𝓝 (∫ x, T.indicator (fun x => inner ℝ (f x) (gT x)) x ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun x => ‖inner ℝ (f x) (gT x)‖) (fun k =>
        hfgT_int.aestronglyMeasurable.indicator (hD.isCube (S k) (hD.iterate_parent_mem hQ₀
        k)).measurableSet) hfgT_int.norm (fun k => ae_of_all μ fun x =>
        norm_indicator_le_norm_self _ x) (ae_of_all μ (tendsto_iterate_parent_indicator hD hQ₀
        (fun x => inner ℝ (f x) (gT x))))
    have h_lim_eq : ∫ x, T.indicator (fun x => inner ℝ (f x) (gT x)) x ∂μ = 0 := by
      have h1 : ∫ x, T.indicator (fun x => inner ℝ (f x) (gT x)) x ∂μ = inner ℝ f gT := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hTp.coeFn_toLp] with x hx
        change T.indicator (fun x => inner ℝ (f x) (gT x)) x = inner ℝ (f x) (gT x)
        by_cases hxT : x ∈ T
        · rw [Set.indicator_of_mem hxT]
        · rw [Set.indicator_of_notMem hxT, hx, Set.indicator_of_notMem hxT, inner_zero_right]
      rw [h1, hinner_gT]
    rw [h_lim_eq] at h_int_tendsto
    have h_le : ∀ᶠ k in atTop, ‖componentProj μ Q₀ (U Q₀) f‖ ^ 2 ≤ ∫ x, (S k).indicator (fun x =>
        inner ℝ (f x) (gT x)) x ∂μ := by
      rw [eventually_atTop]; refine ⟨K₁, fun k hk => ?_⟩
      have hSkD : S k ∈ D := hD.iterate_parent_mem hQ₀ k
      have := hasOrthogonalProjection_componentSpace μ (S k) (hU.finite (S k) hSkD)
      have hres : componentProj μ Q₀ (U Q₀) f = restrictLpToSet μ Q₀ (componentProj μ (S k) (U (S
          k)) f) := componentProj_eq_restrictLpToSet_iterate_parent_of_ortho hD hU halpert hdiff
          hQ₀ (j := 0) (k := k) (Nat.zero_le k)
      have hnorm_res : ‖componentProj μ Q₀ (U Q₀) f‖ ≤ ‖componentProj μ (S k) (U (S k)) f‖ := by
        rw [hres, Lp.norm_def, Lp.norm_def]; refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        have h_ae := coeFn_restrictLpToSet (hD.isCube Q₀ hQ₀).measurableSet (componentProj μ (S k)
          (U (S k)) f)
        rw [eLpNorm_congr_ae h_ae]
        exact eLpNorm_indicator_le _ (hD.isCube Q₀ hQ₀).measurableSet.nullMeasurableSet
      have hsq_le : ‖componentProj μ Q₀ (U Q₀) f‖ ^ 2 ≤ ‖componentProj μ (S k) (U (S k)) f‖ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_norm, abs_norm])
      have hgk_sq : ‖componentProj μ (S k) (U (S k)) f‖ ^ 2 = inner ℝ f (componentProj μ (S k) (U
          (S k)) f) := by
        have hmem : componentProj μ (S k) (U (S k)) f ∈ componentSpace μ (S k) (U (S k)) :=
          componentProj_apply_mem μ (S k) (U (S k)) f
        have hortho : inner ℝ (f - componentProj μ (S k) (U (S k)) f) (componentProj μ (S k) (U (S
            k)) f) = 0 := by
          rw [componentProj_def]
          exact (Submodule.mem_orthogonal' _ _).mp (sub_orthoProj_mem_orthogonal
            (componentSpace μ (S k) (U (S k))) f) _ (by rwa [← componentProj_def])
        rw [inner_sub_left, sub_eq_zero] at hortho; rw [hortho, real_inner_self_eq_norm_sq]
      have hgk_int : inner ℝ f (componentProj μ (S k) (U (S k)) f) = ∫ x, (S k).indicator (fun x
          => inner ℝ (f x) (gT x)) x ∂μ := by
        have hrep : componentProj μ (S k) (U (S k)) f = restrictToLp μ (S k) p.1 := (hK₁ k hk).2
        rw [hrep, restrictToLp_of_memLp (hUT_memLp k), L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(hUT_memLp k).coeFn_toLp, hTp.coeFn_toLp] with x hxk hxT
        change inner ℝ (f x) (((hUT_memLp k).toLp ((S k).indicator p.1)) x) = (S k).indicator (fun
          x => inner ℝ (f x) (gT x)) x
        have hsub : S k ⊆ T := by
          change S k ⊆ towerTop D Q₀
          rw [towerTop_eq_iUnion_iterate_parent hD hQ₀]; exact subset_iUnion S k
        by_cases hx : x ∈ S k
        · rw [hxk, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hxT, Set.indicator_of_mem
            (hsub hx)]
        · rw [hxk, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, inner_zero_right]
      linarith
    have hsq_nonpos : ‖componentProj μ Q₀ (U Q₀) f‖ ^ 2 ≤ 0 := ge_of_tendsto h_int_tendsto h_le
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))
  apply Lp.ext
  rcases hD.isCountablySpanning with ⟨s, hsD, hsU⟩
  have hfi : ∀ k : ℕ, IntegrableOn f (s k) μ := fun k =>
    integrableOn_Lp_of_measure_ne_top f (by norm_num) ((hD.isCube (s k) (hsD k)).measure_ne_top μ)
  refine (TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    hD.measurableSpace_eq_generateFrom hD.isPiSystem s hsD hsU hfi ?_).trans
    (Lp.coeFn_zero ℝ 2 μ).symm
  intro Q hQ; have hQcube := hD.isCube Q hQ
  have := hasOrthogonalProjection_componentSpace μ Q (hU.finite Q hQ)
  have hf_ortho : f ∈ (componentSpace μ Q (U Q))ᗮ := by
    have hcz := hcomp_zero Q hQ
    rw [componentProj_def] at hcz
    exact (orthoProj_eq_zero_iff (componentSpace μ Q (U Q))).mp hcz
  have h0 : inner ℝ f (restrictToLp μ Q 1) = 0 := (Submodule.mem_orthogonal' _ _).mp hf_ortho _
    (restrictToLp_mem_componentSpace (hU.one_mem Q hQ))
  rw [inner_restrictToLp f hQcube.measurableSet ((memL2Loc_one μ).memLp_indicator_cube hQcube)]
    at h0
  simpa using h0

/-- The topological closure of the sum of all variable Alpert subspaces is the whole space
$L^2(\mu)$ (`main.tex` lines 329–330, 358). -/
theorem iSup_variableAlpert_topologicalClosure_eq_top {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n →
    ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) : (⨆ i : VariableAlpertIndex
    D, variableAlpertSubspace μ D U i).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  have hi : ∀ i : VariableAlpertIndex D, variableAlpertProj μ D U i f = 0 := fun i => by
    have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
    rw [variableAlpertProj_eq_orthoProj, orthoProj_eq_zero_iff]
    exact Submodule.orthogonal_le (le_iSup (variableAlpertSubspace μ D U) i) hf
  exact eq_zero_of_orthogonal_variableAlpert μ hD hU (fun Q hQ => hi (Sum.inl ⟨Q, hQ⟩)) (fun Q hQ
    => hi (Sum.inr (Sum.inl ⟨Q, hQ⟩))) (fun T hT => hi (Sum.inr (Sum.inr ⟨T, hT⟩)))

/-- The variable Alpert subspaces form an internal Hilbert direct sum decomposition of $L^2(\mu)$
(`main.tex` line 358). -/
theorem isHilbertSum_variableAlpert {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) →
    ℝ)} (hU : IsVariableAlpertFamily μ D U) : IsHilbertSum ℝ (fun i : VariableAlpertIndex D =>
    variableAlpertSubspace μ D U i) (fun i => (variableAlpertSubspace μ D U i).subtypeₗᵢ) := by
  have : ∀ i : VariableAlpertIndex D, CompleteSpace (variableAlpertSubspace μ D U i) := fun i =>
      by
    have := finiteDimensional_variableAlpertSubspace μ hD hU i
    exact FiniteDimensional.completeSpace ℝ _
  refine IsHilbertSum.mkInternal (F := variableAlpertSubspace μ D U) ?_ ?_
  · intro i j hij u v
    exact (Submodule.isOrtho_iff_inner_eq.mp (pairwise_orthogonal_variableAlpert μ hD hU hij)) u
      u.2 v v.2
  · rw [iSup_variableAlpert_topologicalClosure_eq_top μ hD hU]

/-- Theorem 3 $L^2(\mu)$ Unconditional Orthogonal Series Expansion (`main.tex` lines 331–332):
every $f \in L^2(\mu)$ is the unconditionally convergent $L^2(\mu)$-sum of its projections onto
the variable Alpert subspaces. -/
theorem variable_alpert_hasSum_L2 {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ] {D
    : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)}
    (hU : IsVariableAlpertFamily μ D U) (f : Lp ℝ 2 μ) : HasSum (fun i : VariableAlpertIndex D =>
    variableAlpertProj μ D U i f) f := by
  classical
  have hH := isHilbertSum_variableAlpert μ hD hU; let w := hH.linearIsometryEquiv f
  have hw : HasSum (fun j : VariableAlpertIndex D => (w j : Lp ℝ 2 μ)) f := by
    have h1 := hH.hasSum_linearIsometryEquiv_symm w
    rwa [LinearIsometryEquiv.symm_apply_apply] at h1
  have hterm : (fun i : VariableAlpertIndex D => variableAlpertProj μ D U i f) = fun i => (w i :
      Lp ℝ 2 μ) := funext fun i => by
    have hmap := hw.mapL (variableAlpertProj μ D U i)
    have hite : (fun j : VariableAlpertIndex D => variableAlpertProj μ D U i (w j : Lp ℝ 2 μ)) =
        fun j => if j = i then (w i : Lp ℝ 2 μ) else 0 := funext fun j => by
      have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
      rw [variableAlpertProj_eq_orthoProj]
      split_ifs with hji
      · subst hji; exact orthoProj_eq_self_of_mem _ (w j).2
      · rw [orthoProj_eq_zero_iff]
        exact (Submodule.isOrtho_iff_le.mp (pairwise_orthogonal_variableAlpert μ hD hU hji)) (w
          j).2
    rw [hite] at hmap; exact hmap.unique (hasSum_ite_eq i (w i : Lp ℝ 2 μ))
  rwa [hterm]

/-- Three-sum $L^2(\mu)$ decomposition of Theorem 3 (`main.tex` line 331):
$$f = \sum_{Q \in D} \triangle^\mu_{Q, U_Q, U_Q} f + \sum_{Q \in D}
(\mathbb{E}^\mu_{Q, U_Q} - \mathbb{E}^\mu_{Q, U_{P(Q)}}) f + \sum_{T \in \tau(D)}
\mathbb{E}^\mu_{T, U_T} f.$$ -/
theorem variable_alpert_tsum_decomposition {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n →
    ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) (f : Lp ℝ 2 μ) : Summable (fun
    Q : D => alpertProj μ D Q.1 (U Q.1) (U Q.1) f) ∧ Summable (fun Q : D => diffComponentProj μ
    Q.1 (U Q.1) (U (parent D Q.1)) f) ∧ Summable (fun T : dyadicTops D => componentProj μ T.1
    (topFunctions D U T.1) f) ∧ f = (∑' Q : D, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) + (∑' Q : D,
    diffComponentProj μ Q.1 (U Q.1) (U (parent D Q.1)) f) + (∑' T : dyadicTops D, componentProj μ
    T.1 (topFunctions D U T.1) f) := by
  let g : VariableAlpertIndex D → Lp ℝ 2 μ := fun i => variableAlpertProj μ D U i f
  have hsum : HasSum g f := variable_alpert_hasSum_L2 μ hD hU f
  have hS : Summable g := hsum.summable
  have hS1 : Summable (g ∘ Sum.inl) := hS.comp_injective Sum.inl_injective
  have hSr : Summable (g ∘ Sum.inr) := hS.comp_injective Sum.inr_injective
  have hS2 : Summable ((g ∘ Sum.inr) ∘ Sum.inl) := hSr.comp_injective Sum.inl_injective
  have hS3 : Summable ((g ∘ Sum.inr) ∘ Sum.inr) := hSr.comp_injective Sum.inr_injective
  refine ⟨hS1, hS2, hS3, ?_⟩
  calc f = ∑' i, g i := hsum.tsum_eq.symm
    _ = (∑' i, g (Sum.inl i)) + (∑' j, (g ∘ Sum.inr) j) := Summable.tsum_sum (f := g) hS1 hSr
    _ = (∑' i, g (Sum.inl i)) + ((∑' i, (g ∘ Sum.inr) (Sum.inl i)) + (∑' i, (g ∘ Sum.inr) (Sum.inr
          i))) := by
        rw [Summable.tsum_sum (f := g ∘ Sum.inr) hS2 hS3]
    _ = _ := by rw [add_assoc]; rfl

/-- Simultaneous $L^2(\mu)$ and pointwise $\mu$-almost everywhere convergence of the variable
Alpert series expansion along an $f$-dependent exhausting sequence of finite index sets
(`main.tex` lines 331–332). Because `main.tex` leaves the summation order unspecified and
unconditional $\mu$-a.e. convergence fails in general (see
`erratum_line332_unconditional_ae_counterexample`), passing to an $f$-dependent subsequence via
`exists_seq_tendsto_ae` captures the sharp $\mu$-a.e. conclusion derivable from $L^2(\mu)$
convergence. -/
theorem variable_alpert_exists_exhaustion_tendsto_L2_and_ae {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D) {U : Set (Fin n →
    ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) (f : Lp ℝ 2 μ) : ∃ F : ℕ →
    Finset (VariableAlpertIndex D), Monotone F ∧ (∀ i : VariableAlpertIndex D, ∃ N : ℕ, i ∈ F N) ∧
    Tendsto (fun N : ℕ => ∑ i ∈ F N, variableAlpertProj μ D U i f) atTop (𝓝 f) ∧ (∀ᵐ x ∂μ, Tendsto
    (fun N : ℕ => (∑ i ∈ F N, variableAlpertProj μ D U i f) x) atTop (𝓝 (f x))) := by
  classical
  have : Countable D := hD.countable.to_subtype
  have : Countable (dyadicTops D) := hD.countable_dyadicTops.to_subtype
  rcases exists_injective_nat (VariableAlpertIndex D) with ⟨e, he⟩
  let E : ℕ → Finset (VariableAlpertIndex D) := fun k => (Finset.range k).preimage e he.injOn
  have hE_mono : Monotone E := fun k₁ k₂ hk i hi => by
    simp only [E, Finset.mem_preimage, Finset.mem_range] at hi ⊢; exact lt_of_lt_of_le hi hk
  have hE_top : Tendsto E atTop atTop := tendsto_atTop_atTop.mpr fun s => ⟨s.sup e + 1, fun k hk i
    hi => by
        simp only [E, Finset.mem_preimage, Finset.mem_range]
        exact lt_of_le_of_lt (Finset.le_sup hi) (lt_of_lt_of_le (Nat.lt_succ_self _) hk)⟩
  have hE_L2 : Tendsto (fun k : ℕ => ∑ i ∈ E k, variableAlpertProj μ D U i f) atTop (𝓝 f) :=
    (variable_alpert_hasSum_L2 μ hD hU f).comp hE_top
  have hE_meas : TendstoInMeasure μ (fun k : ℕ => ⇑(∑ i ∈ E k, variableAlpertProj μ D U i f))
      atTop ⇑f := tendstoInMeasure_of_tendsto_Lp hE_L2
  rcases hE_meas.exists_seq_tendsto_ae with ⟨ns, hns, hae⟩
  refine ⟨fun N => E (ns N), hE_mono.comp hns.monotone, fun i => ⟨e i + 1, ?_⟩, hE_L2.comp
    hns.tendsto_atTop, hae⟩
  have hi : i ∈ E (e i + 1) := by simp [E]
  exact hE_mono (hns.id_le (e i + 1)) hi

/-- Simultaneous $L^2(\mu)$ and pointwise $\mu$-almost everywhere convergence of the three-sum
variable Alpert series expansion (`main.tex` lines 331–332) along exhausting finite subsets of $D$
and $\tau(D)$. -/
theorem variable_alpert_exists_three_exhaustion_tendsto_L2_and_ae {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (f : Lp ℝ 2 μ) :
    ∃ (F₁ F₂ : ℕ → Finset D) (F₃ : ℕ → Finset (dyadicTops D)),
      Monotone F₁ ∧ Monotone F₂ ∧ Monotone F₃ ∧
      (∀ Q : D, ∃ N : ℕ, Q ∈ F₁ N) ∧
      (∀ Q : D, ∃ N : ℕ, Q ∈ F₂ N) ∧
      (∀ T : dyadicTops D, ∃ N : ℕ, T ∈ F₃ N) ∧
      Tendsto (fun N : ℕ =>
        (∑ Q ∈ F₁ N, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) +
        (∑ Q ∈ F₂ N, (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f) +
        (∑ T ∈ F₃ N, componentProj μ T.1 (topFunctions D U T.1) f)) atTop (𝓝 f) ∧
      (∀ᵐ x ∂μ, Tendsto (fun N : ℕ =>
        ((∑ Q ∈ F₁ N, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) +
        (∑ Q ∈ F₂ N, (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f) +
        (∑ T ∈ F₃ N, componentProj μ T.1 (topFunctions D U T.1) f)) x) atTop (𝓝 (f x))) := by
  classical
  rcases variable_alpert_exists_exhaustion_tendsto_L2_and_ae μ hD hU f with
    ⟨F, hF_mono, hF_ex, hF_L2, hF_ae⟩
  let emb₁ : D ↪ VariableAlpertIndex D := ⟨Sum.inl, Sum.inl_injective⟩
  let emb₂ : D ↪ VariableAlpertIndex D :=
    ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩
  let emb₃ : dyadicTops D ↪ VariableAlpertIndex D :=
    ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩
  let F₁ : ℕ → Finset D := fun N => (F N).preimage emb₁ emb₁.injective.injOn
  let F₂ : ℕ → Finset D := fun N => (F N).preimage emb₂ emb₂.injective.injOn
  let F₃ : ℕ → Finset (dyadicTops D) := fun N => (F N).preimage emb₃ emb₃.injective.injOn
  have hsum_eq : ∀ N : ℕ,
      (∑ Q ∈ F₁ N, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) +
      (∑ Q ∈ F₂ N, (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f) +
      (∑ T ∈ F₃ N, componentProj μ T.1 (topFunctions D U T.1) f) =
        ∑ i ∈ F N, variableAlpertProj μ D U i f := fun N => by
    have hs₁ : (∑ Q ∈ F₁ N, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) =
        ∑ i ∈ (F₁ N).map emb₁, variableAlpertProj μ D U i f := by
      rw [Finset.sum_map]; rfl
    have hs₂ : (∑ Q ∈ F₂ N,
          (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f) =
        ∑ i ∈ (F₂ N).map emb₂, variableAlpertProj μ D U i f := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun Q _ => ?_
      exact congrArg (· f) (variableAlpertProj_diff_eq_sub μ hD hU Q.2).symm
    have hs₃ : (∑ T ∈ F₃ N, componentProj μ T.1 (topFunctions D U T.1) f) =
        ∑ i ∈ (F₃ N).map emb₃, variableAlpertProj μ D U i f := by
      rw [Finset.sum_map]; rfl
    have hdisj₁₂ : Disjoint ((F₁ N).map emb₁) ((F₂ N).map emb₂) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩
      cases h
    have hdisj₁₂₃ : Disjoint ((F₁ N).map emb₁ ∪ (F₂ N).map emb₂) ((F₃ N).map emb₃) := by
      rw [Finset.disjoint_left]; intro x hx₁₂ hx₃
      rcases Finset.mem_map.mp hx₃ with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hx₁₂ with hx₁ | hx₂
      · rcases Finset.mem_map.mp hx₁ with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩; cases h
    have hunion : (F₁ N).map emb₁ ∪ (F₂ N).map emb₂ ∪ (F₃ N).map emb₃ = F N := by
      ext i
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, F₁, F₂, F₃, emb₁, emb₂,
        emb₃, Function.Embedding.coeFn_mk, Function.comp_apply]
      rcases i with Q | Q | T
      · simp
      · simp
      · simp
    rw [hs₁, hs₂, hs₃, ← Finset.sum_union hdisj₁₂, ← Finset.sum_union hdisj₁₂₃, hunion]
  refine ⟨F₁, F₂, F₃,
    fun _ _ h _ hi => Finset.mem_preimage.mpr (hF_mono h (Finset.mem_preimage.mp hi)),
    fun _ _ h _ hi => Finset.mem_preimage.mpr (hF_mono h (Finset.mem_preimage.mp hi)),
    fun _ _ h _ hi => Finset.mem_preimage.mpr (hF_mono h (Finset.mem_preimage.mp hi)),
    fun Q => let ⟨N, hN⟩ := hF_ex (emb₁ Q); ⟨N, Finset.mem_preimage.mpr hN⟩,
    fun Q => let ⟨N, hN⟩ := hF_ex (emb₂ Q); ⟨N, Finset.mem_preimage.mpr hN⟩,
    fun T => let ⟨N, hN⟩ := hF_ex (emb₃ T); ⟨N, Finset.mem_preimage.mpr hN⟩,
    ?_, ?_⟩
  · simpa only [hsum_eq] using hF_L2
  · filter_upwards [hF_ae] with x hx
    simpa only [hsum_eq] using hx

/-- Theorem 3 (`main.tex` lines 321–336):
For a locally finite Borel measure $\mu$, a dyadic grid $D$ on $\mathbb{R}^n$, and a nested
family $\{U_Q\}_{Q \in D}$ of finite subsets of $L^2_{\mathrm{loc}}(\mu)$ containing $1$, the
projections $\{\triangle^\mu_{Q, U_Q, U_Q}\}_{Q \in D}$,
$\{\mathbb{E}^\mu_{Q, U_Q} - \mathbb{E}^\mu_{Q, U_{P(Q)}}\}_{Q \in D}$, and
$\{\mathbb{E}^\mu_{T, U_T}\}_{T \in \tau(D)}$ form a complete mutually orthogonal family of
orthogonal projections in $L^2(\mu)$, yielding $L^2(\mu)$ and $\mu$-a.e. expansions, the
set-based telescoping identities, and the orthogonality conditions against $U_Q$. -/
theorem variable_alpert_bases {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) :
    (∀ i : VariableAlpertIndex D,
      (variableAlpertProj μ D U i).comp (variableAlpertProj μ D U i) =
        variableAlpertProj μ D U i) ∧
    (∀ (i : VariableAlpertIndex D) (f g : Lp ℝ 2 μ),
      inner ℝ (variableAlpertProj μ D U i f) g = inner ℝ f (variableAlpertProj μ D U i g)) ∧
    (∀ {i j : VariableAlpertIndex D}, i ≠ j →
      (variableAlpertProj μ D U i).comp (variableAlpertProj μ D U j) = 0) ∧
    (∀ {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D),
      variableAlpertProj μ D U (Sum.inr (Sum.inl ⟨Q, hQ⟩)) =
        componentProj μ Q (U Q) - componentProj μ Q (U (parent D Q))) ∧
    IsHilbertSum ℝ (fun i : VariableAlpertIndex D => variableAlpertSubspace μ D U i)
      (fun i => (variableAlpertSubspace μ D U i).subtypeₗᵢ) ∧
    (∀ f : Lp ℝ 2 μ, HasSum (fun i : VariableAlpertIndex D => variableAlpertProj μ D U i f) f) ∧
    (∀ f : Lp ℝ 2 μ,
      f = (∑' Q : D, alpertProj μ D Q.1 (U Q.1) (U Q.1) f) +
        (∑' Q : D, (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f) +
        (∑' T : dyadicTops D, componentProj μ T.1 (topFunctions D U T.1) f)) ∧
    (∀ f : Lp ℝ 2 μ, ∃ F : ℕ → Finset (VariableAlpertIndex D), Monotone F ∧
      (∀ i : VariableAlpertIndex D, ∃ N : ℕ, i ∈ F N) ∧
      Tendsto (fun N : ℕ => ∑ i ∈ F N, variableAlpertProj μ D U i f) atTop (𝓝 f) ∧
      (∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ F N, variableAlpertProj μ D U i f) x)
        atTop (𝓝 (f x)))) ∧
    (∀ {Q R : Set (Fin n → ℝ)} (hQ : Q ∈ D) (hR : R ∈ D) (hQR : Q ⊂ R), U Q = U R →
      ∀ f : Lp ℝ 2 μ,
        restrictLpToSet μ Q (∑ P ∈ (finite_between_cubes hD hQ hR hQR).toFinset,
          alpertProj μ D P (U P) (U P) f) =
          componentProj μ Q (U Q) f - restrictLpToSet μ Q (componentProj μ R (U R) f)) ∧
    (∀ {Q : Set (Fin n → ℝ)}, Q ∈ D → ∀ {p : (Fin n → ℝ) → ℝ}, p ∈ U Q → ∀ f : Lp ℝ 2 μ,
      ∫ x, (alpertProj μ D Q (U Q) (U Q) f) x * p x ∂μ = 0) := by
  refine ⟨variableAlpertProj_comp_self μ hD hU, variableAlpertProj_isSymmetric μ hD hU,
    fun hij => variableAlpertProj_comp_eq_zero_of_ne μ hD hU hij,
    fun hQ => variableAlpertProj_diff_eq_sub μ hD hU hQ,
    isHilbertSum_variableAlpert μ hD hU, variable_alpert_hasSum_L2 μ hD hU, fun f => ?_,
    variable_alpert_exists_exhaustion_tendsto_L2_and_ae μ hD hU,
    fun hQ hR hQR heq f => variable_alpert_telescoping_set hD hU hQ hR hQR heq f,
    fun hQ _ hp f => alpertProj_integral_mul_eq_zero μ hD hU.subset_l2Loc hQ hp f⟩
  have htsum := (variable_alpert_tsum_decomposition μ hD hU f).2.2.2
  have hdiff_eq : (fun Q : D => diffComponentProj μ Q.1 (U Q.1) (U (parent D Q.1)) f) =
      fun Q : D => (componentProj μ Q.1 (U Q.1) - componentProj μ Q.1 (U (parent D Q.1))) f :=
    funext fun Q => congrArg (· f) (variableAlpertProj_diff_eq_sub μ hD hU Q.2)
  rwa [← hdiff_eq]

private noncomputable def variableAlpertBasisVec {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (α : Σ i : VariableAlpertIndex D,
      Fin (Module.finrank ℝ (variableAlpertSubspace μ D U i))) : Lp ℝ 2 μ :=
  have : FiniteDimensional ℝ (variableAlpertSubspace μ D U α.1) :=
    finiteDimensional_variableAlpertSubspace μ hD hU α.1
  (stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U α.1) α.2 : Lp ℝ 2 μ)

private theorem variableAlpertBasisVec_mem {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (i : VariableAlpertIndex D)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U i))) :
    variableAlpertBasisVec μ hD hU ⟨i, k⟩ ∈ variableAlpertSubspace μ D U i := by
  have : FiniteDimensional ℝ (variableAlpertSubspace μ D U i) :=
    finiteDimensional_variableAlpertSubspace μ hD hU i
  exact (stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U i) k).2

private theorem variableAlpertBasisVec_orthonormal {n : ℕ} (μ : Measure (Fin n → ℝ))
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) :
    Orthonormal ℝ (variableAlpertBasisVec μ hD hU) := by
  refine ⟨fun ⟨i, k⟩ => ?_, fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne => ?_⟩
  · have : FiniteDimensional ℝ (variableAlpertSubspace μ D U i) :=
      finiteDimensional_variableAlpertSubspace μ hD hU i
    exact (stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U i)).orthonormal.1 k
  · by_cases hi : i₁ = i₂
    · subst hi
      have hk : k₁ ≠ k₂ := fun h => hne (congrArg (Sigma.mk i₁) h)
      have : FiniteDimensional ℝ (variableAlpertSubspace μ D U i₁) :=
        finiteDimensional_variableAlpertSubspace μ hD hU i₁
      exact (stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U i₁)).orthonormal.2 hk
    · exact (Submodule.isOrtho_iff_inner_eq.mp (pairwise_orthogonal_variableAlpert μ hD hU hi)) _
        (SetLike.mem_coe.mpr (variableAlpertBasisVec_mem μ hD hU i₁ k₁)) _
        (SetLike.mem_coe.mpr (variableAlpertBasisVec_mem μ hD hU i₂ k₂))

private theorem top_le_topologicalClosure_span_variableAlpertBasisVec {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsLocallyFiniteMeasure μ]
    {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (variableAlpertBasisVec μ hD hU))).topologicalClosure := by
  have hsub : ⨆ i : VariableAlpertIndex D, variableAlpertSubspace μ D U i ≤
      Submodule.span ℝ (Set.range (variableAlpertBasisVec μ hD hU)) := by
    refine iSup_le fun i x hx => ?_
    have : FiniteDimensional ℝ (variableAlpertSubspace μ D U i) :=
      finiteDimensional_variableAlpertSubspace μ hD hU i
    let b := stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U i)
    have hmem : (⟨x, hx⟩ : variableAlpertSubspace μ D U i) ∈
        Submodule.span ℝ (Set.range b) := by
      rw [← b.sum_repr ⟨x, hx⟩]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmap : x ∈ Submodule.map (variableAlpertSubspace μ D U i).subtype
        (Submodule.span ℝ (Set.range b)) :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨⟨i, k⟩, rfl⟩
  rw [← iSup_variableAlpert_topologicalClosure_eq_top μ hD hU]
  exact Submodule.topologicalClosure_mono hsub

/-- Orthonormal Hilbert basis of $L^2(\mu)$ constructed from orthonormal bases of each Alpert space
$L^2_{Q, U_Q, U_Q}(\mu)$, each component-difference space
$P_{Q, U_Q}(\mu) \ominus P_{Q, U_{P(Q)}}(\mu)$, and each dyadic top space $P_{T, U_T}(\mu)$
(`main.tex` lines 91–100). -/
noncomputable def variableAlpertHilbertBasis {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) :
    HilbertBasis
      (Σ i : VariableAlpertIndex D, Fin (Module.finrank ℝ (variableAlpertSubspace μ D U i)))
      ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mk (variableAlpertBasisVec_orthonormal μ hD hU)
    (top_le_topologicalClosure_span_variableAlpertBasisVec μ hD hU)

private theorem variableAlpertHilbertBasis_apply {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (α : Σ i : VariableAlpertIndex D,
      Fin (Module.finrank ℝ (variableAlpertSubspace μ D U i))) :
    variableAlpertHilbertBasis μ hD hU α = variableAlpertBasisVec μ hD hU α :=
  congrFun (HilbertBasis.coe_mk (variableAlpertBasisVec_orthonormal μ hD hU)
    (top_le_topologicalClosure_span_variableAlpertBasisVec μ hD hU)) α

theorem variableAlpertHilbertBasis_mem {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (i : VariableAlpertIndex D)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U i))) :
    variableAlpertHilbertBasis μ hD hU ⟨i, k⟩ ∈ variableAlpertSubspace μ D U i := by
  rw [variableAlpertHilbertBasis_apply]
  exact variableAlpertBasisVec_mem μ hD hU i k

theorem variableAlpertHilbertBasis_alpert_mem {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U (Sum.inl ⟨Q, hQ⟩)))) :
    variableAlpertHilbertBasis μ hD hU ⟨Sum.inl ⟨Q, hQ⟩, k⟩ ∈
      alpertSpace μ D Q (U Q) (U Q) :=
  variableAlpertHilbertBasis_mem μ hD hU (Sum.inl ⟨Q, hQ⟩) k

theorem variableAlpertHilbertBasis_diff_mem {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U (Sum.inr (Sum.inl ⟨Q, hQ⟩))))) :
    variableAlpertHilbertBasis μ hD hU ⟨Sum.inr (Sum.inl ⟨Q, hQ⟩), k⟩ ∈
      diffComponentSpace μ Q (U Q) (U (parent D Q)) :=
  variableAlpertHilbertBasis_mem μ hD hU (Sum.inr (Sum.inl ⟨Q, hQ⟩)) k

theorem variableAlpertHilbertBasis_top_mem {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {T : Set (Fin n → ℝ)} (hT : T ∈ dyadicTops D)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U (Sum.inr (Sum.inr ⟨T, hT⟩))))) :
    variableAlpertHilbertBasis μ hD hU ⟨Sum.inr (Sum.inr ⟨T, hT⟩), k⟩ ∈
      componentSpace μ T (topFunctions D U T) :=
  variableAlpertHilbertBasis_mem μ hD hU (Sum.inr (Sum.inr ⟨T, hT⟩)) k

/-- Orthogonality of each Alpert wavelet in `variableAlpertHilbertBasis` against $U_Q$
(`main.tex` lines 99, 335). -/
theorem variableAlpertHilbertBasis_integral_mul_eq_zero {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    {Q : Set (Fin n → ℝ)} (hQ : Q ∈ D) {p : (Fin n → ℝ) → ℝ} (hp : p ∈ U Q)
    (k : Fin (Module.finrank ℝ (variableAlpertSubspace μ D U (Sum.inl ⟨Q, hQ⟩)))) :
    ∫ x, (variableAlpertHilbertBasis μ hD hU ⟨Sum.inl ⟨Q, hQ⟩, k⟩) x * p x ∂μ = 0 := by
  have hQcube := hD.isCube Q hQ
  have hmem := variableAlpertHilbertBasis_alpert_mem μ hD hU hQ k
  have hsupp : variableAlpertHilbertBasis μ hD hU ⟨Sum.inl ⟨Q, hQ⟩, k⟩ ∈ L2Cube μ Q :=
    alpertSpace_le_L2Cube hmem
  have h_ind : (fun x => (variableAlpertHilbertBasis μ hD hU ⟨Sum.inl ⟨Q, hQ⟩, k⟩) x * p x) =ᵐ[μ]
      Q.indicator (fun x =>
        (variableAlpertHilbertBasis μ hD hU ⟨Sum.inl ⟨Q, hQ⟩, k⟩) x * p x) := by
    filter_upwards [mem_L2Cube_iff.mp hsupp] with x hfx
    by_cases hxQ : x ∈ Q <;> simp [hxQ, hfx]
  rw [integral_congr_ae h_ind, integral_indicator hQcube.measurableSet]
  exact ((mem_alpertSpace_iff hQcube (hU.subset_l2Loc Q hQ)).mp hmem).2 p hp

/-- Each block `i : VariableAlpertIndex D` of `variableAlpertHilbertBasis` spans
`variableAlpertSubspace μ D U i` (`main.tex` lines 94–98). -/
theorem variableAlpertHilbertBasis_span_subspace {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (i : VariableAlpertIndex D) :
    Submodule.span ℝ (Set.range fun k => variableAlpertHilbertBasis μ hD hU ⟨i, k⟩) =
      variableAlpertSubspace μ D U i := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact variableAlpertHilbertBasis_mem μ hD hU i k
  · intro x hx
    have : FiniteDimensional ℝ (variableAlpertSubspace μ D U i) :=
      finiteDimensional_variableAlpertSubspace μ hD hU i
    let b := stdOrthonormalBasis ℝ (variableAlpertSubspace μ D U i)
    have hmem : (⟨x, hx⟩ : variableAlpertSubspace μ D U i) ∈
        Submodule.span ℝ (Set.range b) := by
      rw [← b.sum_repr ⟨x, hx⟩]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have hmap : x ∈ Submodule.map (variableAlpertSubspace μ D U i).subtype
        (Submodule.span ℝ (Set.range b)) :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨k, ?_⟩
    dsimp only
    rw [variableAlpertHilbertBasis_apply]
    rfl

theorem variableAlpertHilbertBasis_orthonormal {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U) :
    Orthonormal ℝ (variableAlpertHilbertBasis μ hD hU) :=
  (variableAlpertHilbertBasis μ hD hU).orthonormal

theorem variableAlpertHilbertBasis_hasSum {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsLocallyFiniteMeasure μ] {D : Set (Set (Fin n → ℝ))} (hD : IsDyadicGrid D)
    {U : Set (Fin n → ℝ) → Set ((Fin n → ℝ) → ℝ)} (hU : IsVariableAlpertFamily μ D U)
    (f : Lp ℝ 2 μ) :
    HasSum (fun α => ⟪variableAlpertHilbertBasis μ hD hU α, f⟫ •
      variableAlpertHilbertBasis μ hD hU α) f := by
  have h := (variableAlpertHilbertBasis μ hD hU).hasSum_repr f
  have heq : (fun α => ((variableAlpertHilbertBasis μ hD hU).repr f) α •
      variableAlpertHilbertBasis μ hD hU α) =
      fun α => ⟪variableAlpertHilbertBasis μ hD hU α, f⟫ •
        variableAlpertHilbertBasis μ hD hU α := by
    funext α
    rw [HilbertBasis.repr_apply_apply]
  exact heq ▸ h

/-- A genuinely scale-varying polynomial generator family on `standardDyadicGrid n`: constant
polynomials $F^n_1$ on coarse cubes ($l(Q) \ge 1$) and linear polynomials $F^n_2$ on fine cubes
($l(Q) < 1$). -/
noncomputable def variableAlpertWitnessFamily (n : ℕ) (Q : Set (Fin n → ℝ)) : Set ((Fin n → ℝ) →
    ℝ) := if 1 ≤ sideLength Q then monomialFunctions n 1 else monomialFunctions n 2

private theorem monomialFunctions_mono (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : monomialFunctions n k₁
    ⊆ monomialFunctions n k₂ := by
  intro f hf
  rcases mem_monomialFunctions_iff.mp hf with ⟨α, hα, rfl⟩
  exact mem_monomialFunctions_iff.mpr
    ⟨α, mem_monomialExponents.mpr (lt_of_lt_of_le (mem_monomialExponents.mp hα) hk), rfl⟩

private theorem one_mem_monomialFunctions (n : ℕ) {k : ℕ} (hk : 1 ≤ k) : (1 : (Fin n → ℝ) → ℝ) ∈
    monomialFunctions n k := by
  refine mem_monomialFunctions_iff.mpr ⟨0, mem_monomialExponents.mpr (by simp; omega), ?_⟩
  ext x; simp

/-- Joint non-vacuity witness for Theorem 3 (`main.tex` lines 321–336): on
$\mathbb{R}^n$ ($n \ge 1$) equipped with the standard dyadic grid `standardDyadicGrid n` and
Lebesgue measure `volume`, `variableAlpertWitnessFamily n` satisfies all hypotheses of Theorem 3,
genuinely varies across scales ($U_{Q_{\mathrm{coarse}}} \ne U_{Q_{\mathrm{fine}}}$), and yields a
complete mutually orthogonal decomposition of $L^2(\mathrm{volume})$. -/
theorem isVariableAlpertFamily_witness (n : ℕ) [NeZero n] : IsDyadicGrid (standardDyadicGrid n) ∧
    IsVariableAlpertFamily (volume : Measure (Fin n → ℝ)) (standardDyadicGrid n)
    (variableAlpertWitnessFamily n) ∧ (∃ Q₁ ∈ standardDyadicGrid n, ∃ Q₂ ∈ standardDyadicGrid n,
    variableAlpertWitnessFamily n Q₁ ≠ variableAlpertWitnessFamily n Q₂) ∧ (⨆ i :
    VariableAlpertIndex (standardDyadicGrid n), variableAlpertSubspace (volume : Measure (Fin n →
    ℝ)) (standardDyadicGrid n) (variableAlpertWitnessFamily n) i).topologicalClosure = ⊤ := by
  have hD := isDyadicGrid_standardDyadicGrid n
  have hU : IsVariableAlpertFamily (volume : Measure (Fin n → ℝ)) (standardDyadicGrid n)
      (variableAlpertWitnessFamily n) := by
    refine ⟨fun Q _ => by dsimp [variableAlpertWitnessFamily]; split_ifs <;>
        exact finite_monomialFunctions n _,
      fun Q _ => by dsimp [variableAlpertWitnessFamily]; split_ifs <;>
        exact monomialFunctions_subset_l2Loc volume _,
      fun Q _ => by dsimp [variableAlpertWitnessFamily]; split_ifs <;>
        exact one_mem_monomialFunctions n (by omega),
      fun Q hQ Q' hQ' => ?_⟩
    dsimp [variableAlpertWitnessFamily]
    have hlen := (mem_children_iff.mp hQ').2.2; have hpos := (hD.isCube Q hQ).sideLength_pos
    split_ifs with h1 h2
    · exact Subset.rfl
    · exact monomialFunctions_mono n (by norm_num)
    · linarith
    · exact Subset.rfl
  refine ⟨hD, hU, ?_, iSup_variableAlpert_topologicalClosure_eq_top volume hD hU⟩
  let Q₀ := TauCeti.dyadicCube (0 : ℤ) (0 : Fin n → ℤ)
  let Q₁ := TauCeti.dyadicCube (-1 : ℤ) (0 : Fin n → ℤ)
  have hQ₀ : Q₀ ∈ standardDyadicGrid n := mem_standardDyadicGrid_iff.mpr ⟨0, 0, rfl⟩
  have hQ₁ : Q₁ ∈ standardDyadicGrid n := mem_standardDyadicGrid_iff.mpr ⟨-1, 0, rfl⟩
  have hlen₀ : sideLength Q₀ = 1 := by
    dsimp [Q₀]; rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity), zpow_zero]
  have hlen₁ : sideLength Q₁ = 2⁻¹ := by
    dsimp [Q₁]; rw [dyadicCube_eq_cube, sideLength_cube _ (by positivity), zpow_neg_one]
  refine ⟨Q₀, hQ₀, Q₁, hQ₁, ?_⟩
  have hU₀ : variableAlpertWitnessFamily n Q₀ = monomialFunctions n 1 := by
    simp [variableAlpertWitnessFamily, hlen₀]
  have hU₁ : variableAlpertWitnessFamily n Q₁ = monomialFunctions n 2 := by
    have hnot : ¬((1 : ℝ) ≤ 2⁻¹) := by norm_num
    simp [variableAlpertWitnessFamily, hlen₁, hnot]
  rw [hU₀, hU₁]; intro heq; let α : Fin n →₀ ℕ := Finsupp.single 0 1
  have hα2 : (fun x : Fin n → ℝ => MvPolynomial.eval x (MvPolynomial.monomial α 1)) ∈
      monomialFunctions n 2 := mem_monomialFunctions_iff.mpr
    ⟨α, mem_monomialExponents.mpr (by simp [α, Finsupp.degree_single]), rfl⟩
  rw [← heq] at hα2; rcases mem_monomialFunctions_iff.mp hα2 with ⟨β, hβ, hfun⟩
  have hβ0 : β = 0 := by
    have hdeg := mem_monomialExponents.mp hβ; ext i; have hi : β i ≤ β.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  subst hβ0
  have heval := congrFun hfun (fun _ => (2 : ℝ))
  simp [α, MvPolynomial.eval_monomial] at heval

/-! ## Counterexample for Unconditional $\mu$-a.e. Convergence (`main.tex` lines 331–332) -/

private noncomputable def unitHaarLeft (k j : ℕ) : Set (Fin 1 → ℝ) :=
  TauCeti.dyadicCube (-(k + 1 : ℤ)) (fun _ => 2 * (j : ℤ))

private noncomputable def unitHaarRight (k j : ℕ) : Set (Fin 1 → ℝ) :=
  TauCeti.dyadicCube (-(k + 1 : ℤ)) (fun _ => 2 * (j : ℤ) + 1)

private noncomputable def unitHaarCube (k j : ℕ) : Set (Fin 1 → ℝ) :=
  TauCeti.dyadicCube (-(k : ℤ)) (fun _ => (j : ℤ))

private lemma unitHaar_mem_grid (k j : ℕ) :
    unitHaarLeft k j ∈ standardDyadicGrid 1 ∧ unitHaarRight k j ∈ standardDyadicGrid 1 ∧
      unitHaarCube k j ∈ standardDyadicGrid 1 :=
  ⟨mem_standardDyadicGrid_iff.mpr ⟨_, _, rfl⟩, mem_standardDyadicGrid_iff.mpr ⟨_, _, rfl⟩,
    mem_standardDyadicGrid_iff.mpr ⟨_, _, rfl⟩⟩

private lemma unitHaar_pow_two (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
  rw [show (-(k : ℤ)) = -(k + 1 : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one, mul_comm]

private lemma unitHaar_children_spec (k j : ℕ) :
    unitHaarLeft k j ∈ children (standardDyadicGrid 1) (unitHaarCube k j) ∧
      unitHaarRight k j ∈ children (standardDyadicGrid 1) (unitHaarCube k j) ∧
      Disjoint (unitHaarLeft k j) (unitHaarRight k j) ∧
      unitHaarCube k j = unitHaarLeft k j ∪ unitHaarRight k j := by
  have hp := unitHaar_pow_two k
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have hLsub : unitHaarLeft k j ⊆ unitHaarCube k j := fun x hx => by
    simp only [unitHaarLeft, unitHaarCube, dyadicCube_eq_cube, mem_cube_iff] at hx ⊢
    intro i; have hxi := hx i; rw [hp]; push_cast at hxi ⊢; constructor <;> linarith
  have hRsub : unitHaarRight k j ⊆ unitHaarCube k j := fun x hx => by
    simp only [unitHaarRight, unitHaarCube, dyadicCube_eq_cube, mem_cube_iff] at hx ⊢
    intro i; have hxi := hx i; rw [hp]; push_cast at hxi ⊢; constructor <;> linarith
  have hside : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by linarith
  rw [mem_children_iff, mem_children_iff]
  refine ⟨⟨(unitHaar_mem_grid k j).1, hLsub, ?_⟩, ⟨(unitHaar_mem_grid k j).2.1, hRsub, ?_⟩,
      ?_, ?_⟩
  · simp only [unitHaarLeft, unitHaarCube, dyadicCube_eq_cube]
    rw [sideLength_cube _ (by positivity), sideLength_cube _ (by positivity)]
    exact hside
  · simp only [unitHaarRight, unitHaarCube, dyadicCube_eq_cube]
    rw [sideLength_cube _ (by positivity), sideLength_cube _ (by positivity)]
    exact hside
  · rw [Set.disjoint_left]; intro x hxL hxR
    simp only [unitHaarLeft, unitHaarRight, dyadicCube_eq_cube, mem_cube_iff] at hxL hxR
    have hL := hxL 0; have hR := hxR 0; push_cast at hL hR; linarith
  · refine Subset.antisymm ?_ (Set.union_subset hLsub hRsub)
    intro x hx
    simp only [unitHaarCube, unitHaarLeft, unitHaarRight, dyadicCube_eq_cube, Set.mem_union,
      mem_cube_iff] at hx ⊢
    have hx0 := hx 0
    by_cases hmid : x 0 < ((2 * (j : ℝ) + 1) * (2 : ℝ) ^ (-(k + 1 : ℤ)))
    · left; intro i; fin_cases i; push_cast at hx0 ⊢
      have hj2 : (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
          2 * (j : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by rw [hp]; ring
      constructor <;> linarith
    · right; intro i; fin_cases i; push_cast at hx0 ⊢
      have hj2 : (j : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
          2 * (j : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by rw [hp]; ring
      have hmid' : (2 * (j : ℝ) + 1) * (2 : ℝ) ^ (-(k + 1 : ℤ)) + (2 : ℝ) ^ (-(k + 1 : ℤ)) =
          2 * (j : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) + 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by ring
      constructor <;> linarith

private noncomputable def unitHaarVec (k j : ℕ) : Lp ℝ 2 (volume : Measure (Fin 1 → ℝ)) :=
  restrictToLp volume (unitHaarLeft k j) 1 - restrictToLp volume (unitHaarRight k j) 1

private lemma inner_restrictToLp_unitCube (a : Fin 1 → ℝ) {l : ℝ} (hl : 0 < l) :
    ‖restrictToLp (volume : Measure (Fin 1 → ℝ)) (cube a l) 1‖ ^ 2 = l := by
  have h1 := (memL2Loc_one (volume : Measure (Fin 1 → ℝ))).memLp_indicator_cube (isCube_cube a hl)
  rw [← real_inner_self_eq_norm_sq, inner_restrictToLp _ (measurableSet_cube a l) h1,
    ← integral_indicator (measurableSet_cube a l)]
  simp only [Pi.one_apply, mul_one]
  have hae : (cube a l).indicator
      (fun x => (restrictToLp (volume : Measure (Fin 1 → ℝ)) (cube a l) 1) x) =ᵐ[volume]
      (cube a l).indicator 1 := by
    filter_upwards [coeFn_restrictToLp h1] with x hx
    by_cases hxc : x ∈ cube a l <;> simp [hxc, hx]
  rw [integral_congr_ae hae, integral_indicator (measurableSet_cube a l)]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Measure.real, volume_cube a hl.le,
    ENNReal.toReal_ofReal (pow_nonneg hl.le 1), pow_one, smul_eq_mul, mul_one]

private lemma unitHaarVec_mem (k j : ℕ) :
    unitHaarVec k j ∈ alpertSpace (volume : Measure (Fin 1 → ℝ)) (standardDyadicGrid 1)
      (unitHaarCube k j) {(1 : (Fin 1 → ℝ) → ℝ)} {(1 : (Fin 1 → ℝ) → ℝ)} := by
  have hD := isDyadicGrid_standardDyadicGrid 1
  have hQcube := hD.isCube _ (unitHaar_mem_grid k j).2.2
  have hspec := unitHaar_children_spec k j
  rw [mem_alpertSpace_iff_inner]
  refine ⟨Submodule.sub_mem _ ?_ ?_, fun q hq => ?_⟩
  · rw [alpertAmbientSpace_def]
    exact le_iSup₂ (f := fun Q' _ => componentSpace (volume : Measure (Fin 1 → ℝ)) Q' {1})
      (unitHaarLeft k j) hspec.1 (restrictToLp_mem_componentSpace (Set.mem_singleton _))
  · rw [alpertAmbientSpace_def]
    exact le_iSup₂ (f := fun Q' _ => componentSpace (volume : Measure (Fin 1 → ℝ)) Q' {1})
      (unitHaarRight k j) hspec.2.1 (restrictToLp_mem_componentSpace (Set.mem_singleton _))
  · rw [Set.mem_singleton_iff] at hq; subst hq
    have h1Q := (memL2Loc_one (volume : Measure (Fin 1 → ℝ))).memLp_indicator_cube hQcube
    have hinner_child : ∀ C ∈ children (standardDyadicGrid 1) (unitHaarCube k j),
        inner ℝ (restrictToLp (volume : Measure (Fin 1 → ℝ)) C 1)
          (restrictToLp (volume : Measure (Fin 1 → ℝ)) (unitHaarCube k j) 1) =
          (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
      intro C hC
      have hC' := mem_children_iff.mp hC
      have hCcube := hD.isCube _ hC'.1
      have h1C := (memL2Loc_one (volume : Measure (Fin 1 → ℝ))).memLp_indicator_cube hCcube
      rw [inner_restrictToLp _ hQcube.measurableSet h1Q, ← integral_indicator hQcube.measurableSet]
      simp only [Pi.one_apply, mul_one]
      have hae : (unitHaarCube k j).indicator
          (fun x => (restrictToLp (volume : Measure (Fin 1 → ℝ)) C 1) x) =ᵐ[volume]
          C.indicator 1 := by
        filter_upwards [coeFn_restrictToLp h1C] with x hx
        by_cases hxC : x ∈ C
        · simp [hxC, hC'.2.1 hxC, hx]
        · by_cases hxQ : x ∈ unitHaarCube k j <;> simp [hxC, hxQ, hx]
      rw [integral_congr_ae hae, integral_indicator hCcube.measurableSet]
      simp only [Pi.one_apply]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      rcases isCube_iff.mp hCcube with ⟨a, l, hl, rfl⟩
      have hlen : l = (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
        have hlen' := hC'.2.2
        rw [sideLength_cube a hl] at hlen'
        simp only [unitHaarCube, dyadicCube_eq_cube] at hlen'
        rw [sideLength_cube _ (by positivity)] at hlen'
        linarith [unitHaar_pow_two k]
      rw [volume_cube a hl.le, ENNReal.toReal_ofReal (pow_nonneg hl.le 1), pow_one, hlen]
    dsimp only [unitHaarVec]
    rw [inner_sub_left, hinner_child _ hspec.1, hinner_child _ hspec.2.1, sub_self]

private lemma norm_sq_unitHaarVec (k j : ℕ) :
    ‖unitHaarVec k j‖ ^ 2 = (2 : ℝ) ^ (-(k : ℤ)) := by
  have horth : inner ℝ (restrictToLp (volume : Measure (Fin 1 → ℝ)) (unitHaarLeft k j) 1)
      (restrictToLp (volume : Measure (Fin 1 → ℝ)) (unitHaarRight k j) 1) = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp (L2Cube_isOrtho_of_disjoint
      (unitHaar_children_spec k j).2.2.1)) _
      (componentSpace_le_L2Cube (restrictToLp_mem_componentSpace (Set.mem_singleton _))) _
      (componentSpace_le_L2Cube (restrictToLp_mem_componentSpace (Set.mem_singleton _)))
  dsimp only [unitHaarVec]
  rw [norm_sub_sq_real, horth, mul_zero, sub_zero]
  simp only [unitHaarLeft, unitHaarRight, dyadicCube_eq_cube]
  rw [inner_restrictToLp_unitCube _ (by positivity), inner_restrictToLp_unitCube _ (by positivity)]
  linarith [unitHaar_pow_two k]

private lemma unitHaarCube_injective :
    Function.Injective (fun p : Σ k : ℕ, Fin (2 ^ k) => unitHaarCube p.1 p.2.1) := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
  simp only [unitHaarCube, dyadicCube_eq_cube] at heq
  obtain ⟨horigin, hlen⟩ := cube_origin_and_length_unique (by positivity) (by positivity) heq
  have hk : k₁ = k₂ := by
    have hinj := Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2) |>.injective
    have h' : (-(k₁ : ℤ) : ℝ) = (-(k₂ : ℤ) : ℝ) := hinj (by simpa [Real.rpow_intCast] using hlen)
    have h'' : (k₁ : ℤ) = k₂ := Int.cast_injective (by linarith : ((k₁ : ℤ) : ℝ) = ((k₂ : ℤ) : ℝ))
    omega
  subst hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k₁ : ℤ)) := by positivity
  have hjr : (j₁.1 : ℝ) = (j₂.1 : ℝ) :=
    mul_right_cancel₀ hpos.ne' (by simpa using congrFun horigin 0)
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.cast_injective hjr)))

/-- Counterexample showing that unconditional pointwise $\mu$-almost everywhere convergence of the
Theorem 3 series (`main.tex` lines 331–332) fails in general, even on $\mathbb{R}^1$ with
Lebesgue measure `volume`, `standardDyadicGrid 1`, and the constant family $U_Q = \{1\}$:
there exists $f \in L^2(\mathrm{volume})$ whose Theorem 3 projection series fails to be summable
(and hence fails to converge unconditionally via `HasSum`) at $\mathrm{volume}$-almost every
$x \in [0, 1)$. -/
theorem erratum_line332_unconditional_ae_counterexample :
    ∃ (U : Set (Fin 1 → ℝ) → Set ((Fin 1 → ℝ) → ℝ)),
      IsVariableAlpertFamily (volume : Measure (Fin 1 → ℝ)) (standardDyadicGrid 1) U ∧
      ∃ f : Lp ℝ 2 (volume : Measure (Fin 1 → ℝ)),
        ¬ (∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)),
          Summable (fun i : VariableAlpertIndex (standardDyadicGrid 1) =>
            (variableAlpertProj (volume : Measure (Fin 1 → ℝ)) (standardDyadicGrid 1) U i f) x)) ∧
        ¬ (∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)),
          HasSum (fun i : VariableAlpertIndex (standardDyadicGrid 1) =>
            (variableAlpertProj (volume : Measure (Fin 1 → ℝ)) (standardDyadicGrid 1) U i f) x)
            (f x)) := by
  classical
  let μ : Measure (Fin 1 → ℝ) := volume
  let D : Set (Set (Fin 1 → ℝ)) := standardDyadicGrid 1
  let U : Set (Fin 1 → ℝ) → Set ((Fin 1 → ℝ) → ℝ) := fun _ => {(1 : (Fin 1 → ℝ) → ℝ)}
  have hD := isDyadicGrid_standardDyadicGrid 1
  have hU : IsVariableAlpertFamily μ D U :=
    ⟨fun _ _ => Set.finite_singleton _,
      fun _ _ => Set.singleton_subset_iff.mpr (mem_l2Loc_iff.mpr (memL2Loc_one _)),
      fun _ _ => Set.mem_singleton _, fun _ _ _ _ => Subset.rfl⟩
  let emb : (Σ k : ℕ, Fin (2 ^ k)) ↪ VariableAlpertIndex D :=
    ⟨fun p => Sum.inl ⟨unitHaarCube p.1 p.2.1, (unitHaar_mem_grid p.1 p.2.1).2.2⟩, fun p₁ p₂ h =>
      unitHaarCube_injective (by injection h with h'; exact congrArg Subtype.val h')⟩
  have hw_mem_emb : ∀ p : Σ k : ℕ, Fin (2 ^ k),
      unitHaarVec p.1 p.2.1 ∈ variableAlpertSubspace μ D U (emb p) :=
    fun p => unitHaarVec_mem p.1 p.2.1
  let wFun : ∀ i : VariableAlpertIndex D, variableAlpertSubspace μ D U i := fun i =>
    if h : ∃ p : Σ k : ℕ, Fin (2 ^ k), emb p = i then
      ((h.choose.1 + 1 : ℝ)⁻¹) •
        ⟨unitHaarVec h.choose.1 h.choose.2.1,
          (congrArg (fun idx => unitHaarVec h.choose.1 h.choose.2.1 ∈
            variableAlpertSubspace μ D U idx) h.choose_spec).mp (hw_mem_emb h.choose)⟩
    else 0
  have hwFun_emb : ∀ p : Σ k : ℕ, Fin (2 ^ k),
      (wFun (emb p) : Lp ℝ 2 μ) = ((p.1 + 1 : ℝ)⁻¹) • unitHaarVec p.1 p.2.1 := fun p => by
    have hex : ∃ q, emb q = emb p := ⟨p, rfl⟩
    dsimp only [wFun]
    rw [dite_eq_left_of_eq_true (eq_true hex), SetLike.val_smul]
    change ((hex.choose.1 + 1 : ℝ)⁻¹) • unitHaarVec hex.choose.1 hex.choose.2.1 = _
    have hch : hex.choose = p := emb.injective hex.choose_spec
    rw [hch]
  have hw_mem : Memℓp wFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hsum_nat : Summable (fun k : ℕ => ((k + 1 : ℝ)⁻¹) ^ (2 : ℝ)) := by
      have h2 := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
      refine ((summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) 1).mpr h2).congr
        fun k => ?_
      rw [Real.rpow_two, inv_pow]; norm_cast
    have hsum_sigma : Summable (fun p : Σ k : ℕ, Fin (2 ^ k) => ‖wFun (emb p)‖ ^ (2 : ℝ)) := by
      refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
        ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
      refine hsum_nat.congr fun k => ?_
      have hterm : ∀ j : Fin (2 ^ k),
          ‖wFun (emb ⟨k, j⟩)‖ ^ (2 : ℝ) = ((k + 1 : ℝ)⁻¹) ^ (2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) :=
        fun j => by
          change ‖(wFun (emb ⟨k, j⟩) : Lp ℝ 2 μ)‖ ^ (2 : ℝ) = _
          rw [hwFun_emb ⟨k, j⟩, norm_smul, Real.norm_of_nonneg (by positivity), Real.rpow_two,
            mul_pow, Real.rpow_two, norm_sq_unitHaarVec k j]
      simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hpow : ((2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
        simp
      rw [mul_left_comm, hpow, mul_one]
    refine (Function.Injective.summable_iff (f := fun i => ‖wFun i‖ ^ (2 : ℝ)) emb.injective
      fun i hi => ?_).mp hsum_sigma
    have hno : ¬∃ p, emb p = i := fun ⟨p, hp⟩ => hi ⟨p, hp⟩
    dsimp only [wFun]
    rw [dite_eq_right_of_eq_false (eq_false hno)]
    simp
  let w : lp (fun i : VariableAlpertIndex D => variableAlpertSubspace μ D U i) 2 := ⟨wFun, hw_mem⟩
  let hH := isHilbertSum_variableAlpert μ hD hU
  let f : Lp ℝ 2 μ := hH.linearIsometryEquiv.symm w
  have hw_hasSum : HasSum (fun i : VariableAlpertIndex D => (w i : Lp ℝ 2 μ)) f :=
    hH.hasSum_linearIsometryEquiv_symm w
  have hproj : ∀ i : VariableAlpertIndex D, variableAlpertProj μ D U i f = (w i : Lp ℝ 2 μ) :=
    fun i => by
      have hmap := hw_hasSum.mapL (variableAlpertProj μ D U i)
      have hite : (fun j => variableAlpertProj μ D U i (w j : Lp ℝ 2 μ)) =
          fun j => if j = i then (w i : Lp ℝ 2 μ) else 0 := funext fun j => by
        have := hasOrthogonalProjection_variableAlpertSubspace μ hD hU i
        rw [variableAlpertProj_eq_orthoProj]
        split_ifs with hji
        · subst hji; exact orthoProj_eq_self_of_mem _ (w j).2
        · rw [orthoProj_eq_zero_iff]
          exact (Submodule.isOrtho_iff_le.mp (pairwise_orthogonal_variableAlpert μ hD hU hji))
            (w j).2
      rw [hite] at hmap; exact hmap.unique (hasSum_ite_eq i (w i : Lp ℝ 2 μ))
  have hae_haar : ∀ᵐ x ∂μ, ∀ (k : ℕ) (j : Fin (2 ^ k)),
      (variableAlpertProj μ D U (emb ⟨k, j⟩) f) x =
        ((k + 1 : ℝ)⁻¹) * ((unitHaarLeft k j).indicator 1 x -
          (unitHaarRight k j).indicator 1 x) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j
    have heq_vec : variableAlpertProj μ D U (emb ⟨k, j⟩) f =
        ((k + 1 : ℝ)⁻¹) • unitHaarVec k j := by
      rw [hproj (emb ⟨k, j⟩)]; exact hwFun_emb ⟨k, j⟩
    have h1L := (memL2Loc_one μ).memLp_indicator_cube (hD.isCube _ (unitHaar_mem_grid k j).1)
    have h1R := (memL2Loc_one μ).memLp_indicator_cube (hD.isCube _ (unitHaar_mem_grid k j).2.1)
    have hsub : ⇑(unitHaarVec k j) =ᵐ[μ]
        fun x => (unitHaarLeft k j).indicator 1 x - (unitHaarRight k j).indicator 1 x := by
      filter_upwards [Lp.coeFn_sub (restrictToLp μ (unitHaarLeft k j) 1)
          (restrictToLp μ (unitHaarRight k j) 1),
        coeFn_restrictToLp h1L, coeFn_restrictToLp h1R] with x hsub hxL hxR
      dsimp only [unitHaarVec]; rw [hsub, Pi.sub_apply, hxL, hxR]
    filter_upwards [Lp.coeFn_smul ((k + 1 : ℝ)⁻¹) (unitHaarVec k j), hsub] with x hsmul hxLR
    rw [heq_vec, hsmul, Pi.smul_apply, smul_eq_mul, hxLR]
  let Q₀ : Set (Fin 1 → ℝ) := TauCeti.dyadicCube (0 : ℤ) (0 : Fin 1 → ℤ)
  have hQ₀_pos : μ Q₀ ≠ 0 := by
    dsimp [μ, Q₀]; rw [dyadicCube_eq_cube, volume_cube _ (by norm_num)]; simp
  have hnot_summable : ¬ (∀ᵐ x ∂μ, Summable (fun i : VariableAlpertIndex D =>
      (variableAlpertProj μ D U i f) x)) := by
    intro hsum_ae
    have hboth := hae_haar.and hsum_ae
    let good : Set (Fin 1 → ℝ) := {x | (∀ (k : ℕ) (j : Fin (2 ^ k)),
        (variableAlpertProj μ D U (emb ⟨k, j⟩) f) x =
          ((k + 1 : ℝ)⁻¹) * ((unitHaarLeft k j).indicator 1 x -
            (unitHaarRight k j).indicator 1 x)) ∧
        Summable (fun i : VariableAlpertIndex D => (variableAlpertProj μ D U i f) x)}
    have hne : (Q₀ ∩ good).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Q₀ ⊆ {x | x ∉ good} := fun x hxQ hxGood =>
        (Set.eq_empty_iff_forall_notMem.mp hempty) x ⟨hxQ, hxGood⟩
      exact hQ₀_pos (measure_mono_null hsub (ae_iff.mp hboth))
    rcases hne with ⟨x, hxQ₀, hx_haar, hx_sum⟩
    have hx_bounds : 0 ≤ x 0 ∧ x 0 < 1 := by
      simp only [Q₀, dyadicCube_eq_cube, mem_cube_iff] at hxQ₀; simpa using hxQ₀ 0
    have hj_lt : ∀ k : ℕ, Nat.floor (x 0 * (2 : ℝ) ^ k) < 2 ^ k := fun k => by
      rw [Nat.floor_lt (mul_nonneg hx_bounds.1 (by positivity))]
      calc x 0 * (2 : ℝ) ^ k < 1 * (2 : ℝ) ^ k :=
            mul_lt_mul_of_pos_right hx_bounds.2 (by positivity)
        _ = ((2 ^ k : ℕ) : ℝ) := by simp
    let idx : ℕ → VariableAlpertIndex D := fun k =>
      emb ⟨k, ⟨Nat.floor (x 0 * (2 : ℝ) ^ k), hj_lt k⟩⟩
    have hidx_inj : Function.Injective idx := fun _ _ h => congrArg Sigma.fst (emb.injective h)
    have hterm_abs : ∀ k : ℕ, |(variableAlpertProj μ D U (idx k) f) x| = (k + 1 : ℝ)⁻¹ :=
      fun k => by
        let j : Fin (2 ^ k) := ⟨Nat.floor (x 0 * (2 : ℝ) ^ k), hj_lt k⟩
        have hx_cube : x ∈ unitHaarCube k j := by
          simp only [unitHaarCube, dyadicCube_eq_cube, mem_cube_iff, Fin.forall_fin_one]
          push_cast
          have hfl : (Nat.floor (x 0 * (2 : ℝ) ^ k) : ℝ) ≤ x 0 * (2 : ℝ) ^ k :=
            Nat.floor_le (mul_nonneg hx_bounds.1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k))
          have hfl_lt := Nat.lt_floor_add_one (x 0 * (2 : ℝ) ^ k)
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
          have h2inv : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℤ)) = 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]; simp
          have hj_eq : ((j : ℕ) : ℝ) = (Nat.floor (x 0 * (2 : ℝ) ^ k) : ℝ) := rfl
          rw [hj_eq]
          constructor
          · calc (Nat.floor (x 0 * (2 : ℝ) ^ k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))
                ≤ (x 0 * (2 : ℝ) ^ k) * (2 : ℝ) ^ (-(k : ℤ)) :=
                  mul_le_mul_of_nonneg_right hfl h2pos.le
              _ = x 0 := by rw [mul_assoc, h2inv, mul_one]
          · calc x 0 = (x 0 * (2 : ℝ) ^ k) * (2 : ℝ) ^ (-(k : ℤ)) := by
                  rw [mul_assoc, h2inv, mul_one]
              _ < ((Nat.floor (x 0 * (2 : ℝ) ^ k) : ℝ) + 1) * (2 : ℝ) ^ (-(k : ℤ)) :=
                  mul_lt_mul_of_pos_right hfl_lt h2pos
              _ = (Nat.floor (x 0 * (2 : ℝ) ^ k) : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) +
                    (2 : ℝ) ^ (-(k : ℤ)) := by ring
        have hx_lr : x ∈ unitHaarLeft k j ∨ x ∈ unitHaarRight k j := by
          rw [(unitHaar_children_spec k j).2.2.2] at hx_cube; exact hx_cube
        change |(variableAlpertProj μ D U (emb ⟨k, j⟩) f) x| = (k + 1 : ℝ)⁻¹
        rw [hx_haar k j, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹)]
        rcases hx_lr with hxL | hxR
        · simp [hxL, (Set.disjoint_left.mp (unitHaar_children_spec k j).2.2.1) hxL]
        · simp [hxR, (Set.disjoint_right.mp (unitHaar_children_spec k j).2.2.1) hxR]
    have hsum_abs : Summable (fun k : ℕ => (k + 1 : ℝ)⁻¹) :=
      (hx_sum.abs.comp_injective hidx_inj).congr (fun k => hterm_abs k)
    exact Real.not_summable_natCast_inv
      ((summable_nat_add_iff (f := fun k : ℕ => (k : ℝ)⁻¹) 1).mp
        (hsum_abs.congr fun k => by norm_cast))
  refine ⟨U, hU, f, hnot_summable, fun hhas => hnot_summable ?_⟩
  filter_upwards [hhas] with x hx; exact hx.summable

end Papers.arxiv_2503_21046
