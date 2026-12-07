module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.DiagramHopf
public import Papers.arxiv_2501_08151.InsertionDuality
public import Papers.arxiv_2501_08151.WickGaussian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multi-Index Coproduct Intertwining, Coassociativity, and BPHZ Renormalisation

Formalizes Section 4.2 of Bruned and Hou (`arXiv:2501.08151v3`, `multi_indices_QFT.tex`
L2713–2789) under standard Lean axioms:

- `deltaM_mapPAlg` (`them:main2`, L2738–2772) and `deltaFLin_mapPAlg`: intertwining of the
  reduced extraction-contraction coproducts along `\mathcal{P} \otimes \mathcal{P}`.
- `deltaMMinusAlg_mapPAlg` and `deltaMHat_mapPAlg` (`main_diagram`, L2780–2788): intertwining
  of `\Delta_\mathbf{M}^-` and `\hat{\Delta}_\mathbf{M}^-` with `\Delta_\mathbf{F}^-` and
  `\hat{\Delta}_\mathbf{F}^-`.
- `mapPRetractAlg`, `mapPRetractAlg_comp_mapPAlg`, `deltaMMinusAlg_coassoc`, `deltaMHat_coassoc`:
  left retraction of `\mathcal{P}` and coassociativity of `\Delta_\mathbf{M}^-` and
  `\hat{\Delta}_\mathbf{M}^-`.
- `mulM`, `mapPAlg_comp_antipodeM`, `mapPAlg_comp_antipodeMHat`, `renormMHat`,
  `renormMHat_eq_unproj`, `renormFHat_comp_mapPAlg`, `renorm_commute_theorem` (`them:main`,
  L2725–2734), and `piMAlg_renormMHat_of_negDeg`: intertwining of twisted antipodes and BPHZ
  renormalisation maps `\Pi_\mathbf{M} \circ \hat{M}_\mathbf{M} = \Pi_\mathbf{F} \circ
  \hat{M}_\mathbf{F} \circ \mathcal{P}`.

## Source correspondence

- `them:main` (`multi_indices_QFT.tex`, L2725–2734)
- `them:main2` (`multi_indices_QFT.tex`, L2738–2772)
- `main_diagram` (`multi_indices_QFT.tex`, L2776–2789)

## Formalization Notes

None (Note 1 and Note 2 are proved in `WickGaussian.lean`, `DiagramHopf.lean`, and
`MultiIndexHopf.lean`).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct
open MeasureTheory

private theorem tensorInnerF_comm (x y : DiagramForestAlg ⊗[ℝ] DiagramForestAlg) :
    tensorInnerF x y = tensorInnerF y x := by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction y using TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simp only [tensorInnerF_tmul, forestInnerF_comm a₁ a₂, forestInnerF_comm b₁ b₂]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

private theorem forestInnerF_X_forestMonomialF_eq_zero {Γ : FeynmanDiagram}
    {F : DiagramForest} (hF : ∀ Γbar : FeynmanDiagram, F ≠ Finsupp.single Γbar 1) :
    forestInnerF (MvPolynomial.X Γ) (forestMonomialF F) = 0 := by
  rw [← forestMonomialF_single_one Γ]
  exact forestInnerF_monomial_ne fun h ↦ hF Γ h.symm

private theorem forestInnerF_mapPAlg_X_forestMonomialF_eq_zero (γ : MultiIndex)
    {F : DiagramForest} (hF : ∀ Γbar : FeynmanDiagram, F ≠ Finsupp.single Γbar 1) :
    forestInnerF (mapPAlg (MvPolynomial.X γ)) (forestMonomialF F) = 0 := by
  rw [mapPAlg_X, ← forestInnerFBilin_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun Γ _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, forestInnerFBilin_apply,
    forestInnerF_X_forestMonomialF_eq_zero hF, mul_zero]

private theorem tensorInnerF_deltaM_mapPAlg_of_not_single (d : ℕ) (ℓ : ℝ) (β : MultiIndex)
    (F₁ : DiagramForest) {F₂ : DiagramForest}
    (hF₂ : ∀ Γbar : FeynmanDiagram, F₂ ≠ Finsupp.single Γbar 1) :
    tensorInnerF ((Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β))
        (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂) = 0 := by
  rw [deltaM_def, deltaMWhere_def, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    tensorInnerF_tmul, forestInnerF_mapPAlg_X_forestMonomialF_eq_zero p.2 hF₂, mul_zero, mul_zero]

private theorem tensorInnerF_deltaF_of_not_single (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram)
    (F₁ : DiagramForest) {F₂ : DiagramForest}
    (hF₂ : ∀ Γbar : FeynmanDiagram, F₂ ≠ Finsupp.single Γbar 1) :
    tensorInnerF (deltaF d ℓ Γ) (forestMonomialF F₁ ⊗ₜ[ℝ] forestMonomialF F₂) = 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaF_mk, concreteDeltaF_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hS
    · rw [tensorInnerF_tmul, forestInnerF_X_forestMonomialF_eq_zero hF₂, mul_zero]
    · simp

public section

/-! ### Reduced Coproduct Intertwining (`them:main2`) -/

/-- Reduced extraction-contraction coproduct intertwining (`them:main2`, L2738–2772):
`(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}(z^\beta) =
\Delta_\mathbf{F}(\mathcal{P}(z^\beta))`. -/
theorem deltaM_mapPAlg (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β) =
      ∑ Γ ∈ fiberFinset β, ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) • deltaF d ℓ Γ := by
  classical
  refine eq_of_tensorInnerF_monomial_eq fun F₁ F₂ ↦ ?_
  by_cases hF₂ : ∃ Γbar : FeynmanDiagram, F₂ = Finsupp.single Γbar 1
  · obtain ⟨Γbar, rfl⟩ := hF₂
    rw [forestMonomialF_single_one]
    have hlhs :
        tensorInnerF ((Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β))
            (forestMonomialF F₁ ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
          forestInnerF (simInsertF d ℓ F₁ Γbar) (mapPAlg (MvPolynomial.X β)) := by
      rw [tensorInnerF_comm]
      have hmap :
          (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β) =
            TensorProduct.map mapPAlg.toLinearMap mapPAlg.toLinearMap (deltaM d ℓ β) := rfl
      rw [hmap, ← tensorInnerM_map_countingMapAlg, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, countingMapAlg_forestMonomialF,
        countingMapAlg_X, tensorInnerM_deltaM_eq_forestInnerM_simInsertM,
        ← counting_map_morphism_negDeg, forestInnerM_countingMapAlg]
    have hrhs :
        tensorInnerF
            (∑ Γ ∈ fiberFinset β, ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) • deltaF d ℓ Γ)
            (forestMonomialF F₁ ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
          forestInnerF (simInsertF d ℓ F₁ Γbar) (mapPAlg (MvPolynomial.X β)) := by
      rw [map_sum, LinearMap.sum_apply, mapPAlg_X, ← forestInnerFBilin_apply, map_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, adjoint_feynman, map_smul, smul_eq_mul,
        forestInnerFBilin_apply]
    exact hlhs.trans hrhs.symm
  · push Not at hF₂
    rw [tensorInnerF_deltaM_mapPAlg_of_not_single d ℓ β F₁ hF₂, map_sum, LinearMap.sum_apply]
    symm
    refine Finset.sum_eq_zero fun Γ _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
      tensorInnerF_deltaF_of_not_single d ℓ Γ F₁ hF₂, mul_zero]

/-- Linear-extension formulation of `them:main2`:
`\Delta_\mathbf{F}(\mathcal{P}(z^\beta)) = (\mathcal{P} \otimes \mathcal{P})(\Delta_\mathbf{M}
z^\beta)`. -/
theorem deltaFLin_mapPAlg (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaFLin d ℓ (mapPAlg (MvPolynomial.X β)) =
      (Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β) := by
  rw [mapPAlg_X, map_sum]
  simp_rw [map_smul, deltaFLin_X]
  exact (deltaM_mapPAlg d ℓ β).symm

/-! ### Full and Projected Coproduct Intertwining (`main_diagram`) -/

/-- Intertwining of the full extraction-contraction coproduct (`main_diagram`, L2780–2786):
`(\mathcal{P} \otimes \mathcal{P}) \circ \Delta_\mathbf{M}^- =
\Delta_\mathbf{F}^- \circ \mathcal{P}`. -/
theorem deltaMMinusAlg_mapPAlg (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map mapPAlg mapPAlg).comp (deltaMMinusAlg d ℓ) =
      (deltaFMinusAlg d ℓ).comp mapPAlg := by
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  simp only [AlgHom.comp_apply, deltaMMinusAlg_X, deltaMMinus_def, map_add,
    Algebra.TensorProduct.map_tmul, map_one, deltaM_mapPAlg, mapPAlg_X, map_sum, map_smul,
    deltaFMinusAlg_X, deltaFMinus_def]
  have h1 :
      (1 : DiagramForestAlg) ⊗ₜ[ℝ]
          ∑ Γ ∈ fiberFinset β,
            ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) •
              (MvPolynomial.X Γ : DiagramForestAlg) =
        ∑ Γ ∈ fiberFinset β,
          ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) •
            ((1 : DiagramForestAlg) ⊗ₜ[ℝ] (MvPolynomial.X Γ : DiagramForestAlg)) := by
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ TensorProduct.tmul_smul _ _ _
  have h2 :
      mapPAlg (projNegM d ℓ (MvPolynomial.X β)) ⊗ₜ[ℝ] (1 : DiagramForestAlg) =
        ∑ Γ ∈ fiberFinset β,
          ((symmFactorM β : ℝ) / (symmFactorF Γ : ℝ)) •
            (projNegF d ℓ (MvPolynomial.X Γ) ⊗ₜ[ℝ] (1 : DiagramForestAlg)) := by
    rw [← AlgHom.comp_apply, ← projNegF_comp_mapPAlg, AlgHom.comp_apply, mapPAlg_X, map_sum,
      TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [map_smul, ← TensorProduct.smul_tmul']
  rw [h1, h2]
  simp_rw [smul_add, Finset.sum_add_distrib]

/-- Intertwining of the projected Hopf coproduct:
`(\mathcal{P} \otimes \mathcal{P}) \circ \hat{\Delta}_\mathbf{M}^- =
\hat{\Delta}_\mathbf{F}^- \circ \mathcal{P}`. -/
theorem deltaMHat_mapPAlg (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map mapPAlg mapPAlg).comp (deltaMHat d ℓ) =
      (deltaFHat d ℓ).comp mapPAlg := by
  have hHatM : deltaMHat d ℓ =
      (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)).comp
        (deltaMMinusAlg d ℓ) := deltaMHat_def d ℓ
  have hHatF : deltaFHat d ℓ =
      (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)).comp
        (deltaFMinusAlg d ℓ) := AlgHom.ext (deltaFHat_apply d ℓ)
  rw [hHatM, hHatF, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    AlgHom.comp_id, ← projNegF_comp_mapPAlg]
  have hsplit : Algebra.TensorProduct.map mapPAlg ((projNegF d ℓ).comp mapPAlg) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)).comp
        (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  rw [hsplit, AlgHom.comp_assoc, deltaMMinusAlg_mapPAlg, ← AlgHom.comp_assoc]

/-! ### Left Retraction of `\mathcal{P}` and Coassociativity -/

/-- Explicit algebra retraction `mapPRetractAlg : \langle \mathcal{F} \rangle \to
\langle \mathcal{M} \rangle` satisfying `mapPRetractAlg \circ \mathcal{P} = \mathrm{id}`,
selecting one canonical diagram representative per `\Phi`-fiber. -/
noncomputable def mapPRetractAlg : DiagramForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval fun Γ ↦ by
    classical
    exact if Γ = (fiberFinset_nonempty (countingMap Γ)).choose then
      ((symmFactorF Γ : ℝ) / (symmFactorM (countingMap Γ) : ℝ)) • MvPolynomial.X (countingMap Γ)
    else 0

/-- Unfolding lemma for `mapPRetractAlg`. -/
theorem mapPRetractAlg_def :
    mapPRetractAlg = MvPolynomial.aeval fun Γ ↦ by
      classical
      exact if Γ = (fiberFinset_nonempty (countingMap Γ)).choose then
        ((symmFactorF Γ : ℝ) / (symmFactorM (countingMap Γ) : ℝ)) • MvPolynomial.X (countingMap Γ)
      else 0 := by rfl

@[simp]
theorem mapPRetractAlg_X (Γ : FeynmanDiagram) :
    mapPRetractAlg (MvPolynomial.X Γ) = by
      classical
      exact if Γ = (fiberFinset_nonempty (countingMap Γ)).choose then
        ((symmFactorF Γ : ℝ) / (symmFactorM (countingMap Γ) : ℝ)) • MvPolynomial.X (countingMap Γ)
      else 0 := by
  classical
  simp [mapPRetractAlg]

/-- Left-inverse property `mapPRetractAlg \circ \mathcal{P} = \mathrm{id}` on
`MultiIndexForestAlg`. -/
theorem mapPRetractAlg_comp_mapPAlg :
    mapPRetractAlg.comp mapPAlg = AlgHom.id ℝ MultiIndexForestAlg := by
  classical
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, mapPAlg_X, map_sum]
  let Γ₀ := (fiberFinset_nonempty β).choose
  have hΓ₀_mem : Γ₀ ∈ fiberFinset β := (fiberFinset_nonempty β).choose_spec
  rw [Finset.sum_eq_single Γ₀]
  · have hΓ₀_eq : countingMap Γ₀ = β := mem_fiberFinset.mp hΓ₀_mem
    have hself : Γ₀ = (fiberFinset_nonempty (countingMap Γ₀)).choose := by
      rw [hΓ₀_eq]
    rw [map_smul, mapPRetractAlg_X, ite_eq_left_iff.mpr fun hn ↦ absurd hself hn, hΓ₀_eq,
      smul_smul]
    have hF : (symmFactorF Γ₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorF_pos Γ₀).ne'
    have hM : (symmFactorM β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorM_pos β).ne'
    rw [div_mul_div_cancel₀ hF, div_self hM, one_smul]
  · intro Γ hΓ hne
    have hΓeq : countingMap Γ = β := mem_fiberFinset.mp hΓ
    have hnot : Γ ≠ (fiberFinset_nonempty (countingMap Γ)).choose := by
      rw [hΓeq]; exact hne
    rw [map_smul, mapPRetractAlg_X, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, smul_zero]
  · intro hnot; exact absurd hΓ₀_mem hnot

/-- Pointwise left-inverse property `mapPRetractAlg (\mathcal{P}(x)) = x`. -/
@[simp]
theorem mapPRetractAlg_mapPAlg (x : MultiIndexForestAlg) :
    mapPRetractAlg (mapPAlg x) = x :=
  AlgHom.congr_fun mapPRetractAlg_comp_mapPAlg x

private noncomputable def emb3PM :
    MultiIndexForestAlg ⊗[ℝ] (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) →ₐ[ℝ]
      DiagramForestAlg ⊗[ℝ] (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) :=
  Algebra.TensorProduct.map mapPAlg (Algebra.TensorProduct.map mapPAlg mapPAlg)

private noncomputable def ret3MP :
    DiagramForestAlg ⊗[ℝ] (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) →ₐ[ℝ]
      MultiIndexForestAlg ⊗[ℝ] (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) :=
  Algebra.TensorProduct.map mapPRetractAlg
    (Algebra.TensorProduct.map mapPRetractAlg mapPRetractAlg)

private theorem ret3MP_comp_emb3PM :
    ret3MP.comp emb3PM =
      AlgHom.id ℝ (MultiIndexForestAlg ⊗[ℝ] (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg)) := by
  rw [ret3MP, emb3PM, ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
    mapPRetractAlg_comp_mapPAlg, Algebra.TensorProduct.map_id, Algebra.TensorProduct.map_id]

private theorem emb3PM_comp_assocM :
    emb3PM.comp (Algebra.TensorProduct.assoc ℝ ℝ ℝ
        MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg).toAlgHom =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ
        DiagramForestAlg DiagramForestAlg DiagramForestAlg).toAlgHom.comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map mapPAlg mapPAlg) mapPAlg) := by
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext <;>
      · refine MvPolynomial.algHom_ext fun a ↦ ?_
        simp [emb3PM]
  · refine MvPolynomial.algHom_ext fun c ↦ ?_
    simp [emb3PM, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]

/-- Coaction coassociativity of `\Delta_\mathbf{M}^-` on `MultiIndexForestAlg` (`L2954–2956`):
`(\mathrm{id} \otimes \Delta_\mathbf{M}^-) \circ \Delta_\mathbf{M}^- =
\mathrm{assoc} \circ (\hat{\Delta}_\mathbf{M}^- \otimes \mathrm{id}) \circ
\Delta_\mathbf{M}^-`. -/
theorem deltaMMinusAlg_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMMinusAlg d ℓ)).comp
        (deltaMMinusAlg d ℓ) =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ
          MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map (deltaMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
          (deltaMMinusAlg d ℓ)) := by
  let idM := AlgHom.id ℝ MultiIndexForestAlg
  let idF := AlgHom.id ℝ DiagramForestAlg
  let assocM := (Algebra.TensorProduct.assoc ℝ ℝ ℝ
    MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg).toAlgHom
  let assocF := (Algebra.TensorProduct.assoc ℝ ℝ ℝ
    DiagramForestAlg DiagramForestAlg DiagramForestAlg).toAlgHom
  have hL :
      emb3PM.comp ((Algebra.TensorProduct.map idM (deltaMMinusAlg d ℓ)).comp
          (deltaMMinusAlg d ℓ)) =
        ((Algebra.TensorProduct.map idF (deltaFMinusAlg d ℓ)).comp (deltaFMinusAlg d ℓ)).comp
          mapPAlg := by
    rw [emb3PM, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      deltaMMinusAlg_mapPAlg]
    have hsplit : Algebra.TensorProduct.map mapPAlg ((deltaFMinusAlg d ℓ).comp mapPAlg) =
        (Algebra.TensorProduct.map idF (deltaFMinusAlg d ℓ)).comp
          (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, deltaMMinusAlg_mapPAlg, ← AlgHom.comp_assoc]
  have hR :
      emb3PM.comp (assocM.comp ((Algebra.TensorProduct.map (deltaMHat d ℓ) idM).comp
          (deltaMMinusAlg d ℓ))) =
        (assocF.comp ((Algebra.TensorProduct.map (deltaFHat d ℓ) idF).comp
          (deltaFMinusAlg d ℓ))).comp mapPAlg := by
    rw [← AlgHom.comp_assoc, emb3PM_comp_assocM, AlgHom.comp_assoc,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map (Algebra.TensorProduct.map mapPAlg mapPAlg)
        mapPAlg),
      ← Algebra.TensorProduct.map_comp, deltaMHat_mapPAlg, AlgHom.comp_id]
    have hsplit : Algebra.TensorProduct.map ((deltaFHat d ℓ).comp mapPAlg) mapPAlg =
        (Algebra.TensorProduct.map (deltaFHat d ℓ) idF).comp
          (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, deltaMMinusAlg_mapPAlg]
    simp only [AlgHom.comp_assoc]
    rfl
  have hemb :
      emb3PM.comp ((Algebra.TensorProduct.map idM (deltaMMinusAlg d ℓ)).comp
          (deltaMMinusAlg d ℓ)) =
        emb3PM.comp (assocM.comp ((Algebra.TensorProduct.map (deltaMHat d ℓ) idM).comp
          (deltaMMinusAlg d ℓ))) := by
    rw [hL, hR, deltaFMinusAlg_coassoc d ℓ]
  have hfinal := congrArg (ret3MP.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, ret3MP_comp_emb3PM, AlgHom.id_comp] using hfinal

/-- Pointwise coaction coassociativity of `\Delta_\mathbf{M}^-` on `MultiIndexForestAlg`. -/
theorem deltaMMinusAlg_coassoc_apply (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMMinusAlg d ℓ)
        (deltaMMinusAlg d ℓ x) =
      Algebra.TensorProduct.assoc ℝ ℝ ℝ MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg
        (Algebra.TensorProduct.map (deltaMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMMinusAlg d ℓ x)) :=
  AlgHom.congr_fun (deltaMMinusAlg_coassoc d ℓ) x

/-- Hopf coassociativity of `\hat{\Delta}_\mathbf{M}^-` on `MultiIndexForestAlg`. -/
theorem deltaMHat_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ
          MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map (deltaMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
          (deltaMHat d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMHat d ℓ)).comp
        (deltaMHat d ℓ) := by
  let idM := AlgHom.id ℝ MultiIndexForestAlg
  let idF := AlgHom.id ℝ DiagramForestAlg
  let assocM := (Algebra.TensorProduct.assoc ℝ ℝ ℝ
    MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg).toAlgHom
  let assocF := (Algebra.TensorProduct.assoc ℝ ℝ ℝ
    DiagramForestAlg DiagramForestAlg DiagramForestAlg).toAlgHom
  have hL :
      emb3PM.comp (assocM.comp ((Algebra.TensorProduct.map (deltaMHat d ℓ) idM).comp
          (deltaMHat d ℓ))) =
        (assocF.comp ((Algebra.TensorProduct.map (deltaFHat d ℓ) idF).comp
          (deltaFHat d ℓ))).comp mapPAlg := by
    rw [← AlgHom.comp_assoc, emb3PM_comp_assocM, AlgHom.comp_assoc,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map (Algebra.TensorProduct.map mapPAlg mapPAlg)
        mapPAlg),
      ← Algebra.TensorProduct.map_comp, deltaMHat_mapPAlg, AlgHom.comp_id]
    have hsplit : Algebra.TensorProduct.map ((deltaFHat d ℓ).comp mapPAlg) mapPAlg =
        (Algebra.TensorProduct.map (deltaFHat d ℓ) idF).comp
          (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, deltaMHat_mapPAlg]
    simp only [AlgHom.comp_assoc]
    rfl
  have hR :
      emb3PM.comp ((Algebra.TensorProduct.map idM (deltaMHat d ℓ)).comp (deltaMHat d ℓ)) =
        ((Algebra.TensorProduct.map idF (deltaFHat d ℓ)).comp (deltaFHat d ℓ)).comp mapPAlg := by
    rw [emb3PM, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      deltaMHat_mapPAlg]
    have hsplit : Algebra.TensorProduct.map mapPAlg ((deltaFHat d ℓ).comp mapPAlg) =
        (Algebra.TensorProduct.map idF (deltaFHat d ℓ)).comp
          (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, deltaMHat_mapPAlg, ← AlgHom.comp_assoc]
  have hemb :
      emb3PM.comp (assocM.comp ((Algebra.TensorProduct.map (deltaMHat d ℓ) idM).comp
          (deltaMHat d ℓ))) =
        emb3PM.comp ((Algebra.TensorProduct.map idM (deltaMHat d ℓ)).comp (deltaMHat d ℓ)) := by
    rw [hL, hR, deltaFHat_coassoc d ℓ]
  have hfinal := congrArg (ret3MP.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, ret3MP_comp_emb3PM, AlgHom.id_comp] using hfinal

/-- Pointwise Hopf coassociativity of `\hat{\Delta}_\mathbf{M}^-` on `MultiIndexForestAlg`. -/
theorem deltaMHat_coassoc_apply (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    Algebra.TensorProduct.assoc ℝ ℝ ℝ MultiIndexForestAlg MultiIndexForestAlg MultiIndexForestAlg
        (Algebra.TensorProduct.map (deltaMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMHat d ℓ x)) =
      Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMHat d ℓ)
        (deltaMHat d ℓ x) :=
  AlgHom.congr_fun (deltaMHat_coassoc d ℓ) x

/-! ### Twisted Antipode and BPHZ Renormalisation Intertwining (`them:main`) -/

/-- Multiplication map `\mu_\mathbf{M}` on `MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg`. -/
noncomputable def mulM :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  Algebra.TensorProduct.lmul' ℝ

/-- Unfolding lemma for `mulM`. -/
theorem mulM_def :
    mulM = (Algebra.TensorProduct.lmul' ℝ :
      MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg) := by rfl

@[simp]
theorem mulM_tmul (a b : MultiIndexForestAlg) : mulM (a ⊗ₜ[ℝ] b) = a * b := by rfl

private theorem mapPAlg_comp_mulM :
    mapPAlg.comp mulM = mulF.comp (Algebra.TensorProduct.map mapPAlg mapPAlg) := by
  apply Algebra.TensorProduct.ext <;> refine MvPolynomial.algHom_ext fun _ ↦ ?_ <;>
    simp [mulM_tmul, mulF_tmul]

/-- Intertwining of twisted antipodes (`them:main`, L2725–2737):
`\mathcal{P} \circ \mathcal{A}_\mathbf{M} = \mathcal{A}_\mathbf{F} \circ \mathcal{P}`. -/
theorem mapPAlg_comp_antipodeM (d : ℕ) (ℓ : ℝ) :
    mapPAlg.comp (antipodeM d ℓ) = (antipodeF d ℓ).comp mapPAlg := by
  suffices h : ∀ n : ℕ, ∀ β : MultiIndex, multiNorm β.1 < n →
      mapPAlg (antipodeM d ℓ (MvPolynomial.X β)) = antipodeF d ℓ (mapPAlg (MvPolynomial.X β)) from
    MvPolynomial.algHom_ext fun β ↦ h (multiNorm β.1 + 1) β (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro β hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hlt
    by_cases hβ : IsNegDegMultiIndex d ℓ β
    · have hih_mon : ∀ p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β,
          mapPAlg (antipodeM d ℓ (forestMonomialM p.1)) =
            antipodeF d ℓ (mapPAlg (forestMonomialM p.1)) := by
        intro p hp
        rw [algHom_forestMonomialM, algHom_forestMonomialM, map_prod, map_prod]
        refine Finset.prod_congr rfl fun γ hγ ↦ ?_
        rw [map_pow, map_pow, ih γ (Nat.lt_of_lt_of_le (multiNorm_lt_of_mem_deltaMSupportNeg hp hγ)
          (Nat.le_of_lt_succ hlt))]
      have hterm :
          Algebra.TensorProduct.map (mapPAlg.comp (antipodeM d ℓ)) mapPAlg (deltaM d ℓ β) =
            Algebra.TensorProduct.map (antipodeF d ℓ) (AlgHom.id ℝ DiagramForestAlg)
              ((Algebra.TensorProduct.map mapPAlg mapPAlg) (deltaM d ℓ β)) := by
        rw [deltaM_def, deltaMWhere_def, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.id_apply,
          hih_mon p hp]
      rw [antipodeM_X_of_negDeg hβ, map_sub, map_neg,
        ← AlgHom.comp_apply mapPAlg (Algebra.TensorProduct.lmul' ℝ),
        show (Algebra.TensorProduct.lmul' ℝ :
          MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg) = mulM from rfl,
        mapPAlg_comp_mulM, AlgHom.comp_apply,
        ← AlgHom.comp_apply (Algebra.TensorProduct.map mapPAlg mapPAlg),
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      change -mapPAlg (MvPolynomial.X β) - mulF (Algebra.TensorProduct.map
          (mapPAlg.comp (antipodeM d ℓ)) mapPAlg (deltaM d ℓ β)) = _
      rw [hterm, deltaM_mapPAlg, map_sum, map_sum, mapPAlg_X, map_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
      have hΓdeg : IsNegDegDiagram d ℓ Γ :=
        (isNegDegDiagram_iff_multiIndex d ℓ Γ).mpr ((mem_fiberFinset.mp hΓ) ▸ hβ)
      rw [map_smul, map_smul, map_smul, antipodeF_X_of_negDeg hΓdeg, smul_sub, smul_neg]
    · rw [antipodeM_X_of_not_negDeg hβ, map_zero, mapPAlg_X, map_sum]
      symm
      refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
      have hΓnot : ¬ IsNegDegDiagram d ℓ Γ := fun h ↦
        hβ ((mem_fiberFinset.mp hΓ) ▸ (isNegDegDiagram_iff_multiIndex d ℓ Γ).mp h)
      rw [map_smul, antipodeF_X_of_not_negDeg hΓnot, smul_zero]

/-- Intertwining of the projected Hopf antipodes:
`\mathcal{P} \circ \hat{\mathcal{A}}_\mathbf{M} =
\hat{\mathcal{A}}_\mathbf{F} \circ \mathcal{P}`. -/
theorem mapPAlg_comp_antipodeMHat (d : ℕ) (ℓ : ℝ) :
    mapPAlg.comp (antipodeMHat d ℓ) = (antipodeFHat d ℓ).comp mapPAlg := by
  have hhatF : antipodeFHat d ℓ = (projNegF d ℓ).comp (antipodeF d ℓ) :=
    AlgHom.ext (antipodeFHat_apply d ℓ)
  rw [← projNegM_comp_antipodeM_eq_antipodeMHat, ← AlgHom.comp_assoc, ← projNegF_comp_mapPAlg,
    AlgHom.comp_assoc, mapPAlg_comp_antipodeM, ← AlgHom.comp_assoc, ← hhatF]

/-- Multi-index BPHZ renormalisation map
`\hat{M}_\mathbf{M} = (\Pi_\mathbf{M} \circ \mathcal{A}_\mathbf{M} \otimes \mathrm{id}) \circ
\Delta_\mathbf{M}^-` (`them:main`, L2728). -/
noncomputable def renormMHat (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
    ((Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
      (AlgHom.id ℝ MultiIndexForestAlg)).comp (deltaMMinusAlg d ℓ))

/-- Unfolding lemma for `renormMHat`. -/
theorem renormMHat_def (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    renormMHat d ℓ Λ K X P =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
          (AlgHom.id ℝ MultiIndexForestAlg)).comp (deltaMMinusAlg d ℓ)) := by rfl

/-- Pointwise action of `renormMHat`. -/
theorem renormMHat_apply (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (x : MultiIndexForestAlg) :
    renormMHat d ℓ Λ K X P x =
      Algebra.TensorProduct.lid ℝ MultiIndexForestAlg
        (Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
          (AlgHom.id ℝ MultiIndexForestAlg) (deltaMMinusAlg d ℓ x)) := by rfl

/-- Projecting the primitive term in `\Delta_\mathbf{M}^-` leaves `\hat{M}_\mathbf{M}`
unchanged, since `\mathcal{A}_\mathbf{M} \circ \pi_\mathbf{M}^- = \mathcal{A}_\mathbf{M}`. -/
theorem renormMHat_eq_unproj (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    renormMHat d ℓ Λ K X P =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
          (AlgHom.id ℝ MultiIndexForestAlg)).comp (deltaMMinusUnprojAlg d ℓ)) := by
  rw [renormMHat_def]
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  simp only [AlgHom.comp_apply, deltaMMinusAlg_X, deltaMMinusUnprojAlg_X, deltaMMinus_def,
    deltaMMinusUnproj_def, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  congr 2
  have hcomp :
      ((piMAlg Λ K X P).comp (antipodeM d ℓ)) (projNegM d ℓ (MvPolynomial.X β)) =
        ((piMAlg Λ K X P).comp (antipodeM d ℓ)) (MvPolynomial.X β) := by
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc, antipodeM_comp_projNegM]
  exact congrArg (fun z ↦ (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom
    (z ⊗ₜ[ℝ] (1 : MultiIndexForestAlg))) hcomp

/-- BPHZ renormalisation intertwining on forest algebras (`main_diagram`, L2780–2788):
`\hat{M}_\mathbf{F} \circ \mathcal{P} = \mathcal{P} \circ \hat{M}_\mathbf{M}`. -/
theorem renormFHat_comp_mapPAlg (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] :
    (renormFHat d ℓ Λ K hG.kernel_symm).comp mapPAlg =
      mapPAlg.comp (renormMHat d ℓ Λ K X P) := by
  have hlid :
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg) =
        mapPAlg.comp (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · ext
    · refine MvPolynomial.algHom_ext fun β ↦ ?_
      simp
  rw [renormFHat_eq_comp_deltaFMinusAlg, renormMHat_def, AlgHom.comp_assoc, AlgHom.comp_assoc,
    ← deltaMMinusAlg_mapPAlg,
    ← AlgHom.comp_assoc (Algebra.TensorProduct.map ((piFAlg Λ K hG.kernel_symm).comp
      (antipodeF d ℓ)) (AlgHom.id ℝ DiagramForestAlg)),
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_assoc,
    ← mapPAlg_comp_antipodeM, ← AlgHom.comp_assoc (piFAlg Λ K hG.kernel_symm),
    ← coro_commute_alg Λ K X P]
  have hsplit : Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ)) mapPAlg =
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg).comp
        (Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
          (AlgHom.id ℝ MultiIndexForestAlg)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [hsplit, AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg),
    ← AlgHom.comp_assoc, hlid, AlgHom.comp_assoc]

/-- Main equivalence theorem (`them:main`, L2725–2734):
`\Pi_\mathbf{M} \circ \hat{M}_\mathbf{M} =
\Pi_\mathbf{F} \circ \hat{M}_\mathbf{F} \circ \mathcal{P}`. -/
theorem renorm_commute_theorem (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] :
    (piMAlg Λ K X P).comp (renormMHat d ℓ Λ K X P) =
      (piFAlg Λ K hG.kernel_symm).comp ((renormFHat d ℓ Λ K hG.kernel_symm).comp mapPAlg) := by
  rw [renormFHat_comp_mapPAlg d ℓ Λ K X P, ← AlgHom.comp_assoc, ← coro_commute_alg Λ K X P]

/-- Pointwise evaluation of `renorm_commute_theorem` (`them:main`, L2732). -/
theorem renorm_commute_theorem_apply (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (x : MultiIndexForestAlg) :
    piMAlg Λ K X P (renormMHat d ℓ Λ K X P x) =
      piFAlg Λ K hG.kernel_symm (renormFHat d ℓ Λ K hG.kernel_symm (mapPAlg x)) :=
  AlgHom.congr_fun (renorm_commute_theorem d ℓ Λ K X P) x

/-- Multi-index BPHZ vanishing identity:
`\Pi_\mathbf{M}(\hat{M}_\mathbf{M}(z^\beta)) = 0` for every negative-degree multi-index
`z^\beta \in \mathbf{M}_-`. -/
theorem piMAlg_renormMHat_of_negDeg {d : ℕ} {ℓ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    {β : MultiIndex} (hβ : IsNegDegMultiIndex d ℓ β) :
    piMAlg Λ K X P (renormMHat d ℓ Λ K X P (MvPolynomial.X β)) = 0 := by
  have hcomm :
      (piMAlg Λ K X P).comp
          ((Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
            (Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
              (AlgHom.id ℝ MultiIndexForestAlg))) =
        (piMAlg Λ K X P).comp (mulM.comp
          (Algebra.TensorProduct.map (antipodeM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg))) := by
    apply Algebra.TensorProduct.ext <;>
      · refine MvPolynomial.algHom_ext fun _ ↦ ?_
        simp [mulM_tmul]
  rw [renormMHat_def, AlgHom.comp_apply, AlgHom.comp_apply, deltaMMinusAlg_X]
  change ((piMAlg Λ K X P).comp
      ((Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
        (Algebra.TensorProduct.map ((piMAlg Λ K X P).comp (antipodeM d ℓ))
          (AlgHom.id ℝ MultiIndexForestAlg)))) (deltaMMinus d ℓ β) = 0
  rw [hcomm, AlgHom.comp_apply, AlgHom.comp_apply, mulM_def, lmul_antipodeM_deltaMMinus hβ,
    map_zero]

end

end Papers.arxiv_2501_08151
