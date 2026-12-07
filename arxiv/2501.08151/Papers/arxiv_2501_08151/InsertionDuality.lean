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

public import Papers.arxiv_2501_08151.DiagramCoassoc
public import Papers.arxiv_2501_08151.ExtractionWitness
public import Papers.arxiv_2501_08151.InsertionMorphism

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# Extraction-Insertion Duality and Projection Intertwining

Formalizes the Feynman diagram adjointness theorem (`them: adjoint_Feyman`) together with its
empty-forest and unrestricted extensions, linear coproduct extensions (`deltaFLin`,
`deltaFFullLin`), and the negative-degree projection intertwining `projNegF_comp_mapPAlg` under
standard Lean axioms, following Bruned and Hou (`arXiv:2501.08151v3`, Section 4.1–4.2,
`multi_indices_QFT.tex` L2545–2668, L2738–2788).

## Main declarations

- `tensorInnerF_deltaFFull_eq_forestInnerF_simInsertFFull`, `adjoint_feynman`,
  `adjoint_feynman_single`, `adjoint_feynman_bar_some`, `adjoint_feynman_bar_none`: adjointness
  between extraction-contraction coproducts and simultaneous / single / bar-extended insertions
  (`them: adjoint_Feyman`, Corollary L2656, Remark L2666).
- `deltaFLin`, `deltaFLin_X`, `deltaFFullLin`, `deltaFFullLin_X`, `projNegF_comp_mapPAlg`:
  linear coproduct extensions and projection intertwining `\pi_\mathbf{F}^- \circ \mathcal{P} =
  \mathcal{P} \circ \pi_\mathbf{M}^-`.

## Source correspondence

- `them: adjoint_Feyman`, `eq:mn` (`multi_indices_QFT.tex`, L2545–2668)
- `\pi_\mathbf{F}^-` and `\pi_\mathbf{M}^-` intertwining (`multi_indices_QFT.tex`, L2780–2788)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

/-! ### Feynman Diagram Adjointness (`them: adjoint_Feyman`) -/

public section

/-- Unrestricted duality between `deltaFFull` and `simInsertFFull` for nonempty `F`. -/
theorem tensorInnerF_deltaFFull_eq_forestInnerF_simInsertFFull {F : DiagramForest} (hF : F ≠ 0)
    (Γbar Γ : FeynmanDiagram) :
    tensorInnerF (deltaFFull Γ) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
      forestInnerF (simInsertFFull F Γbar) (MvPolynomial.X Γ) := by
  rw [tensorInnerF_deltaFFull, ← forestMonomialF_single_one Γ, forestInnerF_monomial_right,
    forestSymmFactorF_single_one, coeff_simInsertFFull_eq_insertCountFull]
  exact_mod_cast extractCountFull_mul_symmFactorF hF Γbar Γ

/-- Feynman diagram adjointness (`them: adjoint_Feyman`, L2545): for every diagram forest `F`
and diagrams `Γ, Γbar`, `\langle \Delta_\mathbf{F} \Gamma, F \otimes \bar\Gamma \rangle =
\langle F \star_\mathbf{F} \bar\Gamma, \Gamma \rangle`. -/
theorem adjoint_feynman (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γbar Γ : FeynmanDiagram) :
    tensorInnerF (deltaF d ℓ Γ) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
      forestInnerF (simInsertF d ℓ F Γbar) (MvPolynomial.X Γ) := by
  classical
  rw [tensorInnerF_deltaF, simInsertF_def]
  by_cases hF : IsNegDegForest d ℓ F
  · have hne : F ≠ 0 := ((isNegDegForest_iff d ℓ F).mp hF).1
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hF hn, ite_eq_left_iff.mpr fun hn ↦ absurd hF hn]
    rw [← forestMonomialF_single_one Γ, forestInnerF_monomial_right, forestSymmFactorF_single_one,
      coeff_simInsertFFull_eq_insertCountFull]
    exact_mod_cast extractCountFull_mul_symmFactorF hne Γbar Γ
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hF, ite_eq_right_iff.mpr fun hp ↦ absurd hp hF,
      forestInnerF_def, MvPolynomial.support_zero, Finset.sum_empty]

/-- Single-insertion specialization of unrestricted adjointness between `deltaFFull` and
`insertFFull`. -/
theorem adjoint_feynman_single (Γ₁ Γbar Γ : FeynmanDiagram) :
    tensorInnerF (deltaFFull Γ) (MvPolynomial.X Γ₁ ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
      forestInnerF (insertFFull Γ₁ Γbar) (MvPolynomial.X Γ) := by
  rw [← forestMonomialF_single_one Γ₁, insertFFull_def]
  exact tensorInnerF_deltaFFull_eq_forestInnerF_simInsertFFull
    (Finsupp.single_ne_zero.mpr Nat.one_ne_zero) Γbar Γ

private theorem forestInnerF_zero_left (y : DiagramForestAlg) : forestInnerF 0 y = 0 := by
  simp [forestInnerF_def]

private theorem forestInnerF_X_one (Γ : FeynmanDiagram) :
    forestInnerF (MvPolynomial.X Γ) 1 = 0 := by
  rw [← forestMonomialF_single_one Γ, ← forestMonomialF_zero]
  exact forestInnerF_monomial_ne (Finsupp.single_ne_zero.mpr Nat.one_ne_zero)

private theorem forestInnerF_one_X (Γ : FeynmanDiagram) :
    forestInnerF 1 (MvPolynomial.X Γ) = 0 := by
  rw [forestInnerF_comm, forestInnerF_X_one]

private theorem forestInnerF_X_ne {Γ₁ Γ₂ : FeynmanDiagram} (h : Γ₁ ≠ Γ₂) :
    forestInnerF (MvPolynomial.X Γ₁) (MvPolynomial.X Γ₂) = 0 := by
  rw [← forestMonomialF_single_one Γ₁, ← forestMonomialF_single_one Γ₂]
  exact forestInnerF_monomial_ne fun heq ↦ h ((Finsupp.single_left_inj Nat.one_ne_zero).mp heq)

private theorem tensorInnerF_deltaF_one (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γ : FeynmanDiagram) :
    tensorInnerF (deltaF d ℓ Γ) (forestMonomialF F ⊗ₜ[ℝ] 1) = 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaF_mk, concreteDeltaF_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hS
    · rw [tensorInnerF_tmul, forestInnerF_X_one, mul_zero]
    · simp

/-- Adjointness of `deltaFMinus` and `barSimInsertF` on non-empty right components (`some Γbar`,
Corollary L2656). -/
theorem adjoint_feynman_bar_some (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γbar Γ : FeynmanDiagram) :
    tensorInnerF (deltaFMinus d ℓ Γ) (forestMonomialF F ⊗ₜ[ℝ] MvPolynomial.X Γbar) =
      forestInnerF (barSimInsertF d ℓ F (some Γbar)) (MvPolynomial.X Γ) := by
  classical
  rw [deltaFMinus_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    tensorInnerF_tmul, tensorInnerF_tmul, forestInnerF_one_X, mul_zero, add_zero,
    barSimInsertF_some]
  by_cases hF0 : F = 0
  · subst hF0
    rw [← forestMonomialF_zero, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn,
      forestInnerF_monomial_self, forestSymmFactorF_zero, Nat.cast_one, one_mul]
    have hnot : ¬ IsNegDegForest d ℓ 0 := fun h ↦ ((isNegDegForest_iff d ℓ 0).mp h).1 rfl
    rw [tensorInnerF_deltaF, ite_eq_right_iff.mpr fun hp ↦ absurd hp hnot, add_zero]
    by_cases hEq : Γ = Γbar
    · subst hEq
      rw [← forestMonomialF_single_one Γ, forestInnerF_monomial_self]
    · rw [forestInnerF_X_ne hEq, forestInnerF_X_ne (Ne.symm hEq)]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hF0, ← forestMonomialF_zero,
      forestInnerF_monomial_ne (Ne.symm hF0), zero_mul, zero_add, adjoint_feynman, simInsertF_def]

/-- Adjointness of `deltaFMinus` and `barSimInsertF` on the empty right forest (`none`,
Corollary L2656). -/
theorem adjoint_feynman_bar_none (d : ℕ) (ℓ : ℝ) (F : DiagramForest) (Γ : FeynmanDiagram) :
    tensorInnerF (deltaFMinus d ℓ Γ) (forestMonomialF F ⊗ₜ[ℝ] 1) =
      forestInnerF (barSimInsertF d ℓ F none) (MvPolynomial.X Γ) := by
  classical
  rw [deltaFMinus_def, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    tensorInnerF_tmul, tensorInnerF_tmul, forestInnerF_X_one, mul_zero, zero_add,
    tensorInnerF_deltaF_one, add_zero, ← forestMonomialF_zero, forestInnerF_monomial_self,
    forestSymmFactorF_zero, Nat.cast_one, mul_one, barSimInsertF_none, projNegF_X]
  by_cases hF : F = Finsupp.single Γ 1
  · subst hF
    have hiff : IsNegDegForestOrEmpty d ℓ (Finsupp.single Γ 1) ↔ IsNegDegDiagram d ℓ Γ := by
      rw [isNegDegForestOrEmpty_iff]
      refine ⟨fun h ↦ h Γ (Finsupp.mem_support_iff.mpr (by simp)), fun h Δ hΔ ↦ ?_⟩
      have hEq : Δ = Γ := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hΔ (Finsupp.single_eq_of_ne hne)
      exact hEq ▸ h
    rw [hiff]
    split_ifs with hdeg
    · rw [forestMonomialF_single_one]
    · rw [forestInnerF_zero_left, forestInnerF_zero_left]
  · split_ifs with hdeg₁ hdeg₂ hdeg₂
    · rw [← forestMonomialF_single_one Γ, forestInnerF_monomial_ne (Ne.symm hF),
        forestInnerF_monomial_ne hF]
    · rw [← forestMonomialF_single_one Γ, forestInnerF_monomial_ne (Ne.symm hF),
        forestInnerF_zero_left]
    · rw [forestInnerF_zero_left, ← forestMonomialF_single_one Γ, forestInnerF_monomial_ne hF]
    · rw [forestInnerF_zero_left, forestInnerF_zero_left]

end

/-! ### Linear Coproduct Extensions and Projection Intertwining -/

private noncomputable def basisFToPair
    (f : FeynmanDiagram → DiagramForestAlg ⊗[ℝ] DiagramForestAlg)
    (F : DiagramForest) : DiagramForestAlg ⊗[ℝ] DiagramForestAlg := by
  classical
  exact if h : ∃ Γ : FeynmanDiagram, F = Finsupp.single Γ 1 then f h.choose else 0

private noncomputable def linFromSingleF
    (f : FeynmanDiagram → DiagramForestAlg ⊗[ℝ] DiagramForestAlg) :
    DiagramForestAlg →ₗ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  (AddMonoidAlgebra.basis DiagramForest ℝ).constr ℝ (basisFToPair f)

private theorem linFromSingleF_X (f : FeynmanDiagram → DiagramForestAlg ⊗[ℝ] DiagramForestAlg)
    (Γ : FeynmanDiagram) : linFromSingleF f (MvPolynomial.X Γ) = f Γ := by
  classical
  have hb : AddMonoidAlgebra.basis DiagramForest ℝ (Finsupp.single Γ 1) =
      (MvPolynomial.X Γ : DiagramForestAlg) := by
    rw [AddMonoidAlgebra.basis_apply]; rfl
  have h : ∃ Δ : FeynmanDiagram, Finsupp.single Γ 1 = Finsupp.single Δ 1 := ⟨Γ, rfl⟩
  rw [← hb, linFromSingleF, Module.Basis.constr_basis]
  dsimp only [basisFToPair]
  rw [dite_eq_left h]
  exact congrArg f ((Finsupp.single_left_inj Nat.one_ne_zero).mp h.choose_spec).symm

public section

/-- Linear extension of the degree-restricted reduced coproduct `deltaF d ℓ` from connected
generators `MvPolynomial.X Γ` to `DiagramForestAlg` (vanishing on non-unit forest monomials). -/
noncomputable def deltaFLin (d : ℕ) (ℓ : ℝ) :
    DiagramForestAlg →ₗ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  linFromSingleF (deltaF d ℓ)

/-- Action of `deltaFLin d ℓ` on a connected diagram generator `MvPolynomial.X Γ`. -/
@[simp] theorem deltaFLin_X (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    deltaFLin d ℓ (MvPolynomial.X Γ) = deltaF d ℓ Γ :=
  linFromSingleF_X (deltaF d ℓ) Γ

/-- Linear extension of the unrestricted reduced coproduct `deltaFFull` from connected generators
to `DiagramForestAlg`. -/
noncomputable def deltaFFullLin :
    DiagramForestAlg →ₗ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  linFromSingleF deltaFFull

/-- Action of `deltaFFullLin` on a connected diagram generator `MvPolynomial.X Γ`. -/
@[simp] theorem deltaFFullLin_X (Γ : FeynmanDiagram) :
    deltaFFullLin (MvPolynomial.X Γ) = deltaFFull Γ :=
  linFromSingleF_X deltaFFull Γ

/-- Intertwining of the negative-degree projection along `\mathcal{P}`:
`\pi_\mathbf{F}^- \circ \mathcal{P} = \mathcal{P} \circ \pi_\mathbf{M}^-` (`main_diagram`). -/
theorem projNegF_comp_mapPAlg (d : ℕ) (ℓ : ℝ) :
    (projNegF d ℓ).comp mapPAlg = mapPAlg.comp (projNegM d ℓ) := by
  classical
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, projNegM_X]
  by_cases hβ : IsNegDegMultiIndex d ℓ β
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hβ hn, mapPAlg_X, map_sum]
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    have hΓeq : countingMap Γ = β := mem_fiberFinset.mp hΓ
    have hΓneg : IsNegDegDiagram d ℓ Γ := (isNegDegDiagram_iff_multiIndex d ℓ Γ).mpr (hΓeq ▸ hβ)
    rw [map_smul, projNegF_X_of_negDeg hΓneg]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hβ, map_zero, mapPAlg_X, map_sum]
    refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
    have hΓeq : countingMap Γ = β := mem_fiberFinset.mp hΓ
    have hΓnot : ¬ IsNegDegDiagram d ℓ Γ := fun h ↦
      hβ (hΓeq ▸ (isNegDegDiagram_iff_multiIndex d ℓ Γ).mp h)
    rw [map_smul, projNegF_X_of_not_negDeg hΓnot, smul_zero]

end

end Papers.arxiv_2501_08151
