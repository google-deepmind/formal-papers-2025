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

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Papers.arxiv_2501_08151.ExponentialRenormAdj

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential / Renormalised-Measure Theorem (`prop:exponential`)

Formalizes Theorem `prop:exponential` from Section 4.2 of Yvain Bruned and Yingtong Hou,
*Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`,
`multi_indices_QFT.tex`, `L2845–2939`) under standard Lean axioms, building on
`ExponentialRenormSeries` and `ExponentialRenormAdj`:

- Rule-restricted multi-index renormalisation `renormMHatRule`, the degree-`n` algebraic adjoint
  identity `sum_renormMHatRule_eq` (`L2897–2898`), the full formal cumulant theorem
  `prop_exponential_multi` (`L2855`, `L2878–2889`), the closed-rule Feynman-diagram reduction
  `prop_exponential_diagram` via `renorm_commute_theorem`, and the subcritical finite-sum
  specialization `gammaReal` / `prop_exponential_subcritical_coeff` /
  `prop_exponential_subcritical_trunc`.

## Source correspondence

- Exponential / renormalised-measure theorem (`multi_indices_QFT.tex`, `prop:exponential`,
  `L2845–2939`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct
open MeasureTheory

public section

/-! ### 4. Main Theorem `prop:exponential` and Subcritical Specialization -/

/-- Rule-restricted multi-index renormalisation map
`\hat{M}_{\mathbf{M}_\mathcal{R}} = (\chi \otimes \mathrm{id}) \circ
\Delta_{\mathbf{M}_\mathcal{R}}^-`. -/
noncomputable def renormMHatRule (d : ℕ) (ℓ : ℝ) (R : Set ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
    ((Algebra.TensorProduct.map χ (AlgHom.id ℝ MultiIndexForestAlg)).comp
      (deltaMMinusRuleAlg d ℓ R))

/-- Unfolding lemma for `renormMHatRule`. -/
theorem renormMHatRule_def (d : ℕ) (ℓ : ℝ) (R : Set ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) :
    renormMHatRule d ℓ R χ =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map χ (AlgHom.id ℝ MultiIndexForestAlg)).comp
          (deltaMMinusRuleAlg d ℓ R)) := by rfl

/-- Pointwise action of `renormMHatRule`. -/
theorem renormMHatRule_apply (d : ℕ) (ℓ : ℝ) (R : Set ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (x : MultiIndexForestAlg) :
    renormMHatRule d ℓ R χ x =
      Algebra.TensorProduct.lid ℝ MultiIndexForestAlg
        (Algebra.TensorProduct.map χ (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMMinusRuleAlg d ℓ R x)) := by rfl

/-- Action of `renormMHatRule` on a generator `z^\beta` satisfying rule `R`. -/
theorem renormMHatRule_X_of_rule (d : ℕ) (ℓ : ℝ) (R : Set ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) {β : MultiIndex} (hβ : IsRuleMultiIndex R β.1) :
    renormMHatRule d ℓ R χ (MvPolynomial.X β) =
      MvPolynomial.X β + χ (projNegM d ℓ (MvPolynomial.X β)) • (1 : MultiIndexForestAlg) +
        ∑ p ∈ deltaMSupportWhere
            (fun M α ↦ IsNegDegMultiForest d ℓ M ∧ IsRuleMultiIndex R α.1) β,
          (extractCoeffM p.1 p.2 β * χ (forestMonomialM p.1)) • MvPolynomial.X p.2 := by
  classical
  rw [renormMHatRule_apply, deltaMMinusRuleAlg_X, deltaMMinusRule_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hβ h, deltaMRule_eq_deltaMWhere d ℓ R hβ, deltaMWhere_def,
    map_add, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgHom.id_apply,
    Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.lid_tmul, one_smul, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_smul,
    Algebra.TensorProduct.lid_tmul, smul_smul, mul_comm]

private theorem coeff_mapAlgHom {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (n : ℕ) (p : PowerSeries A) :
    PowerSeries.coeff n (PowerSeries.mapAlgHom φ p) = φ (PowerSeries.coeff n p) := rfl

private theorem rawInnerM_barSimInsertMRawRule_eq {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    {β θ : MultiIndex} (hβ : IsRuleMultiIndex (S : Set ℕ) β.1) (M : MultiIndexForest) :
    rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1) (MvPolynomial.monomial β.1 1) =
      by classical exact if IsRuleMultiIndex (S : Set ℕ) θ.1 ∧ IsNegDegMultiForestOrEmpty d ℓ M
        then extractCoeffM M θ β * ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))
        else 0 := by
  classical
  rw [barSimInsertMRawRule_def, rawInnerM_monomial_right]
  by_cases h1 : IsRuleMultiIndex (S : Set ℕ) θ.1
  · by_cases h2 : IsNegDegMultiForestOrEmpty d ℓ M
    · simp only [h1, h2, and_self, ↓reduceIte, coeff_projRuleRaw, hβ, barSimInsertMRaw_def,
        extractCoeffM_eq, symmFactorM_def]
      field_simp [Nat.cast_ne_zero.mpr (rawSymmFactorM_pos θ.1).ne',
        Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne']
    · simp only [h1, h2, and_false, ↓reduceIte, coeff_projRuleRaw, hβ, barSimInsertMRaw_def,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]
  · simp only [h1, false_and, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      zero_mul]

private theorem renormMHatRule_X_eq_sum_barSimInsert {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) {n : ℕ} {β : MultiIndex}
    (hβ : β ∈ multiIndexOfSizeWithRule S n) :
    renormMHatRule d ℓ (S : Set ℕ) χ (MvPolynomial.X β) =
      χ (projNegM d ℓ (MvPolynomial.X β)) • (1 : MultiIndexForestAlg) +
        ∑ m ∈ Finset.Icc 2 n, ∑ θ ∈ multiIndexOfSizeWithRule S m,
          ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
            (χ (forestMonomialM M) *
              rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) /
              ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) • MvPolynomial.X θ := by
  classical
  obtain ⟨hβn, hβS⟩ := mem_multiIndexOfSizeWithRule.mp hβ
  have hβR : IsRuleMultiIndex (S : Set ℕ) β.1 := isRuleMultiIndex_coe_finset_iff.mpr hβS
  rw [renormMHatRule_X_of_rule d ℓ (S : Set ℕ) χ hβR, add_comm (MvPolynomial.X β), add_assoc]
  congr 1
  have hβ2 := β.two_le_multiNorm
  have hm_n : n ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hM0 : ∀ θ : MultiIndex, (0 : MultiIndexForest) ∈
      negDegForestBound d ℓ S (multiNorm θ.1) n := fun θ ↦
    mem_negDegForestBound.mpr ⟨by simp, (isNegDegMultiForestOrEmpty_iff d ℓ 0).mpr (by simp),
      fun _ h ↦ by simp at h⟩
  have hraw0_ne : ∀ {θ : MultiIndex}, θ ≠ β →
      rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) 0 θ.1) (MvPolynomial.monomial β.1 1) = 0 :=
    fun {θ} hne ↦ by
      rw [rawInnerM_barSimInsertMRawRule_eq hβR]
      split_ifs with h
      · rw [extractCoeffM_eq, simInsertMRaw_zero, MvPolynomial.coeff_monomial,
          ite_eq_right_iff.mpr fun hEq ↦ absurd (Subtype.ext hEq) hne]; simp
      · rfl
  have hzero_term :
      (MvPolynomial.X β : MultiIndexForestAlg) =
        ∑ m ∈ Finset.Icc 2 n, ∑ θ ∈ multiIndexOfSizeWithRule S m,
          (χ (forestMonomialM 0) *
            rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) 0 θ.1)
              (MvPolynomial.monomial β.1 1) /
            ((symmFactorM θ : ℝ) * (forestSymmFactorM 0 : ℝ))) • MvPolynomial.X θ := by
    symm
    rw [Finset.sum_eq_single n (fun m _ hmn ↦ Finset.sum_eq_zero fun θ hθ ↦ by
        rw [hraw0_ne fun h ↦ hmn ((mem_multiIndexOfSizeWithRule.mp hθ).1.symm.trans
          (by rw [h, hβn])), mul_zero, zero_div, zero_smul]) (fun h ↦ absurd hm_n h),
      Finset.sum_eq_single β (fun θ _ hne ↦ by
        rw [hraw0_ne hne, mul_zero, zero_div, zero_smul]) (fun h ↦ absurd hβ h),
      forestMonomialM_zero, map_one, one_mul, forestSymmFactorM_zero, Nat.cast_one, mul_one,
      barSimInsertMRawRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hβR h, barSimInsertMRaw_zero,
      projRuleRaw_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hβR h, rawInnerM_monomial_self,
      symmFactorM_def, div_self (Nat.cast_ne_zero.mpr (rawSymmFactorM_pos β.1).ne'), one_smul]
  have hsplit_M0 :
      (∑ m ∈ Finset.Icc 2 n, ∑ θ ∈ multiIndexOfSizeWithRule S m,
        ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
          (χ (forestMonomialM M) *
            rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
              (MvPolynomial.monomial β.1 1) /
            ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) • MvPolynomial.X θ) =
      (MvPolynomial.X β : MultiIndexForestAlg) +
        ∑ m ∈ Finset.Icc 2 n, ∑ θ ∈ multiIndexOfSizeWithRule S m,
          ∑ M ∈ (negDegForestBound d ℓ S (multiNorm θ.1) n).erase 0,
            (χ (forestMonomialM M) *
              rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) /
              ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) • MvPolynomial.X θ := by
    have hstep : ∀ m ∈ Finset.Icc 2 n,
        (∑ θ ∈ multiIndexOfSizeWithRule S m,
          ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
            (χ (forestMonomialM M) *
              rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) /
              ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) •
              (MvPolynomial.X θ : MultiIndexForestAlg)) =
        (∑ θ ∈ multiIndexOfSizeWithRule S m,
          (χ (forestMonomialM 0) *
            rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) 0 θ.1)
              (MvPolynomial.monomial β.1 1) /
            ((symmFactorM θ : ℝ) * (forestSymmFactorM 0 : ℝ))) •
            (MvPolynomial.X θ : MultiIndexForestAlg)) +
          ∑ θ ∈ multiIndexOfSizeWithRule S m,
            ∑ M ∈ (negDegForestBound d ℓ S (multiNorm θ.1) n).erase 0,
              (χ (forestMonomialM M) *
                rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                  (MvPolynomial.monomial β.1 1) /
                ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) •
                (MvPolynomial.X θ : MultiIndexForestAlg) :=
      fun m _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun θ _ ↦ (Finset.add_sum_erase _ _ (hM0 θ)).symm
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← hzero_term]
  rw [hsplit_M0]; congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun p _ _ ↦ (⟨⟨multiNorm p.2.1, p.2⟩, p.1⟩ : Σ _ : Σ _ : ℕ, MultiIndex, MultiIndexForest))
    ?_ ?_ ?_ ?_
  · rintro ⟨M, θ⟩ hp _
    rw [mem_deltaMSupportWhere] at hp
    have hsup := mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp.2.2
    have hlt := (multiNorm_lt_of_mem_support_simInsertMRaw hp.1 hsup).1
    have hMdeg : IsNegDegMultiForestOrEmpty d ℓ M :=
      (isNegDegMultiForestOrEmpty_iff d ℓ M).mpr ((isNegDegMultiForest_iff d ℓ M).mp hp.2.1.1).2
    have hbar_ne : (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1).coeff β.1 ≠ 0 := by
      rw [barSimInsertMRawRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hp.2.1.2 h,
        coeff_projRuleRaw, ite_eq_left_iff.mpr fun h ↦ absurd hβR h, barSimInsertMRaw_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hMdeg h]
      exact MvPolynomial.mem_support_iff.mp hsup
    exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨θ.two_le_multiNorm, by dsimp at hlt ⊢; omega⟩,
        mem_multiIndexOfSizeWithRule.mpr ⟨rfl, isRuleMultiIndex_coe_finset_iff.mp hp.2.1.2⟩⟩,
      Finset.mem_erase.mpr ⟨hp.1, (mem_negDegForestBound_of_barSimInsert hβn hbar_ne).1⟩⟩
  · rintro ⟨M₁, θ₁⟩ _ _ ⟨M₂, θ₂⟩ _ _ heq
    have h1 : θ₁ = θ₂ := congrArg (fun x ↦ x.1.2) heq
    have h2 : M₁ = M₂ := congrArg (fun x ↦ x.2) heq
    subst h1; subst h2; rfl
  · rintro ⟨⟨m, θ⟩, M⟩ hmem hne
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_erase] at hmem
    obtain ⟨⟨_, hθm⟩, hM0_ne, hMbd⟩ := hmem
    have hθnorm : multiNorm θ.1 = m := (mem_multiIndexOfSizeWithRule.mp hθm).1
    have hθS : IsRuleMultiIndex (S : Set ℕ) θ.1 :=
      isRuleMultiIndex_coe_finset_iff.mpr (mem_multiIndexOfSizeWithRule.mp hθm).2
    have hMdeg := (mem_negDegForestBound.mp hMbd).2.1
    rw [rawInnerM_barSimInsertMRawRule_eq hβR,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθS, hMdeg⟩ h] at hne
    have hSθ : (symmFactorM θ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorM_pos θ).ne'
    have hFM : (forestSymmFactorM M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne'
    have hex_ne : extractCoeffM M θ β ≠ 0 := fun hex0 ↦ hne (by simp [hex0])
    refine ⟨⟨M, θ⟩, mem_deltaMSupportWhere.mpr ⟨hM0_ne,
      ⟨(isNegDegMultiForest_iff d ℓ M).mpr
        ⟨hM0_ne, (isNegDegMultiForestOrEmpty_iff d ℓ M).mp hMdeg⟩, hθS⟩, hex_ne⟩, ?_, ?_⟩
    · intro h0; apply hne
      have hval : χ (forestMonomialM M) *
          (extractCoeffM M θ β * ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) /
          ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ)) =
          extractCoeffM M θ β * χ (forestMonomialM M) := by field_simp [hSθ, hFM]
      rw [hval]; exact h0
    · subst hθnorm; rfl
  · rintro ⟨M, θ⟩ hp _
    rw [mem_deltaMSupportWhere] at hp
    have hMdeg : IsNegDegMultiForestOrEmpty d ℓ M :=
      (isNegDegMultiForestOrEmpty_iff d ℓ M).mpr ((isNegDegMultiForest_iff d ℓ M).mp hp.2.1.1).2
    rw [rawInnerM_barSimInsertMRawRule_eq hβR,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp.2.1.2, hMdeg⟩ h]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (symmFactorM_pos θ).ne',
      Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne']

/-- Algebraic adjoint identity at every order `n : ℕ` (`L2897–2898`, `L2938`):
`\sum_{|z^\beta| = n} \frac{\Upsilon^\alpha(z^\beta)}{\hat{S}_\mathbf{M}(z^\beta)}
\hat{M}_{\mathbf{M}_\mathcal{R}} z^\beta = -\gamma_{0,n} \cdot 1 +
\sum_{2 \le m \le n} \sum_{|z^\theta| = m} \frac{[T^n] \Upsilon^{\alpha + \gamma}(z^\theta)}
{\hat{S}_\mathbf{M}(z^\theta)} z^\theta`. -/
theorem sum_renormMHatRule_eq (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (n : ℕ) :
    ∑ β ∈ multiIndexOfSizeWithRule S n,
      (upsilonM α β / (hatSymmFactorM β : ℝ)) •
        renormMHatRule d ℓ (S : Set ℕ) χ (MvPolynomial.X β) =
      (-gammaCoeffAt d ℓ S χ α 0 n) • (1 : MultiIndexForestAlg) +
        ∑ m ∈ Finset.Icc 2 n, ∑ θ ∈ multiIndexOfSizeWithRule S m,
          (PowerSeries.coeff n
              (upsilonSeries (renormCouplingSeries d ℓ S χ α) θ.1) /
            (hatSymmFactorM θ : ℝ)) • MvPolynomial.X θ := by
  classical
  have h0_part :
      (∑ β ∈ multiIndexOfSizeWithRule S n,
        (upsilonM α β / (hatSymmFactorM β : ℝ)) •
          (χ (projNegM d ℓ (MvPolynomial.X β)) • (1 : MultiIndexForestAlg))) =
      (-gammaCoeffAt d ℓ S χ α 0 n) • (1 : MultiIndexForestAlg) := by
    rw [gammaCoeffAt_zero, neg_neg, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hneg : IsNegDegMultiIndex d ℓ β
    · rw [projNegM_X_of_negDeg hneg, ite_eq_left_iff.mpr fun h ↦ absurd hneg h, smul_smul]
      congr 1; ring
    · rw [projNegM_X_of_not_negDeg hneg, ite_eq_right_iff.mpr fun h ↦ absurd h hneg,
        map_zero, zero_smul, smul_zero]
  rw [Finset.sum_congr rfl fun β hβ ↦ by rw [renormMHatRule_X_eq_sum_barSimInsert χ hβ, smul_add],
    Finset.sum_add_distrib, h0_part]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  have hθR : IsRuleMultiIndex (S : Set ℕ) θ.1 :=
    isRuleMultiIndex_coe_finset_iff.mpr (mem_multiIndexOfSizeWithRule.mp hθ).2
  have haeval := congrArg (PowerSeries.coeff n) (aeval_renormMHatAdj d ℓ S χ α θ.1)
  rw [coeff_mapAlgHom, coeff_renormMHatAdj_eq_barSimInsert χ hθR n, map_sum] at haeval
  simp_rw [map_sum] at haeval
  have hcoeff_eq :
      (∑ β ∈ multiIndexOfSizeWithRule S n,
        ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
          (upsilonM α β / (hatSymmFactorM β : ℝ)) •
            ((χ (forestMonomialM M) *
              rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) /
              ((symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ))) •
              (MvPolynomial.X θ : MultiIndexForestAlg))) =
      ((hatSymmFactorM θ : ℝ)⁻¹ *
        ∑ β ∈ multiIndexOfSizeWithRule S n,
          ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
            (MvPolynomial.aeval fun j : ℕ ↦ -α j)
              ((χ (forestMonomialM M) *
                (rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                    (MvPolynomial.monomial β.1 1) *
                  (hatSymmFactorM θ : ℝ) /
                  ((hatSymmFactorM β : ℝ) * (symmFactorM θ : ℝ) *
                    (forestSymmFactorM M : ℝ)))) •
                MvPolynomial.monomial β.1 (1 : ℝ))) •
        (MvPolynomial.X θ : MultiIndexForestAlg) := by
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [smul_smul, map_smul, smul_eq_mul, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, one_mul, Finsupp.prod, ← upsilonRaw_def, ← upsilonM_def]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (hatSymmFactorM_pos θ).ne']
  rw [hcoeff_eq, ← haeval, div_eq_inv_mul]

/-- Multi-index BPHZ character
`\ell_\mathbf{M}^\BPHZ = \Pi_\mathbf{M} \circ \mathcal{A}_\mathbf{M}`. -/
noncomputable def bphzCharacterM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (d' : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] ℝ :=
  (piMAlg Λ K X P).comp (antipodeM d' ℓ)

/-- Unfolding lemma for `bphzCharacterM`. -/
theorem bphzCharacterM_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (d' : ℕ) (ℓ : ℝ) :
    bphzCharacterM Λ K X P d' ℓ = (piMAlg Λ K X P).comp (antipodeM d' ℓ) := by rfl

@[simp]
theorem bphzCharacterM_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (d' : ℕ) (ℓ : ℝ)
    (x : MultiIndexForestAlg) :
    bphzCharacterM Λ K X P d' ℓ x = piMAlg Λ K X P (antipodeM d' ℓ x) := by rfl

/-- Formal series of BPHZ-renormalised multi-index cumulants under rule `S` (`L2888`). -/
noncomputable def renormCumulantSeriesM (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ∑ β ∈ multiIndexOfSizeWithRule S n,
    (upsilonM α β / (hatSymmFactorM β : ℝ)) *
      piMAlg Λ K X P
        (renormMHatRule d ℓ (S : Set ℕ) (bphzCharacterM Λ K X P d ℓ) (MvPolynomial.X β))

/-- Unfolding lemma for `renormCumulantSeriesM`. -/
theorem renormCumulantSeriesM_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) :
    renormCumulantSeriesM d ℓ S Λ K X P α =
      PowerSeries.mk fun n ↦ ∑ β ∈ multiIndexOfSizeWithRule S n,
        (upsilonM α β / (hatSymmFactorM β : ℝ)) *
          piMAlg Λ K X P
            (renormMHatRule d ℓ (S : Set ℕ) (bphzCharacterM Λ K X P d ℓ) (MvPolynomial.X β)) := by
  rfl

@[simp]
theorem coeff_renormCumulantSeriesM (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (n : ℕ) :
    PowerSeries.coeff n (renormCumulantSeriesM d ℓ S Λ K X P α) =
      ∑ β ∈ multiIndexOfSizeWithRule S n,
        (upsilonM α β / (hatSymmFactorM β : ℝ)) *
          piMAlg Λ K X P
            (renormMHatRule d ℓ (S : Set ℕ) (bphzCharacterM Λ K X P d ℓ) (MvPolynomial.X β)) := by
  rw [renormCumulantSeriesM_def, PowerSeries.coeff_mk]

/-- Formal `m`-vertex shifted-coupling cumulant series contribution in `prop:exponential`. -/
noncomputable def shiftedCumulantTerm (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (m : ℕ) : PowerSeries ℝ :=
  ∑ θ ∈ multiIndexOfSizeWithRule S m,
    (piM Λ K X P θ / (hatSymmFactorM θ : ℝ)) •
      upsilonSeries (renormCouplingSeries d ℓ S (bphzCharacterM Λ K X P d ℓ) α) θ.1

/-- Unfolding lemma for `shiftedCumulantTerm`. -/
theorem shiftedCumulantTerm_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (m : ℕ) :
    shiftedCumulantTerm d ℓ S Λ K X P α m =
      ∑ θ ∈ multiIndexOfSizeWithRule S m,
        (piM Λ K X P θ / (hatSymmFactorM θ : ℝ)) •
          upsilonSeries (renormCouplingSeries d ℓ S (bphzCharacterM Λ K X P d ℓ) α) θ.1 := by rfl

/-- `shiftedCumulantTerm` vanishes in degrees strictly below `m`. -/
theorem coeff_shiftedCumulantTerm_lt (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) {m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (shiftedCumulantTerm d ℓ S Λ K X P α m) = 0 := by
  rw [shiftedCumulantTerm_def, map_sum]
  refine Finset.sum_eq_zero fun θ hθ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul,
    coeff_upsilonSeries_lt_multiNorm
      (fun k ↦ coeff_renormCouplingSeries_zero d ℓ S _ α k) θ.1
      ((mem_multiIndexOfSizeWithRule.mp hθ).1.symm ▸ h),
    mul_zero]

/-- **Theorem `prop:exponential` (multi-index cumulant form, `L2855`, `L2878–2889`, `L2938`)**:
at every vertex-order `n`, the BPHZ-renormalised cumulant series under rule `S` equals the vacuum
counterterm `-\gamma_0(T)` plus the shifted multi-index cumulants with couplings
`\alpha_k T + \gamma_k(T)`. -/
theorem prop_exponential_multi (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (n : ℕ) :
    PowerSeries.coeff n (renormCumulantSeriesM d ℓ S Λ K X P α) =
      -PowerSeries.coeff n (gammaSeries d ℓ S (bphzCharacterM Λ K X P d ℓ) α 0) +
        ∑ m ∈ Finset.Icc 2 n, PowerSeries.coeff n (shiftedCumulantTerm d ℓ S Λ K X P α m) := by
  have hpi := congrArg (piMAlg Λ K X P)
    (sum_renormMHatRule_eq d ℓ S (bphzCharacterM Λ K X P d ℓ) α n)
  rw [map_sum, map_add, map_smul, map_one, smul_eq_mul, mul_one, map_sum] at hpi
  rw [coeff_renormCumulantSeriesM, coeff_gammaSeries]
  rw [Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, smul_eq_mul]] at hpi
  rw [hpi]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, shiftedCumulantTerm_def, map_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [map_smul, piMAlg_X, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]; ring

/-- When rule `S` is closed under `deltaM` extraction, `deltaMMinusRule` agrees with
`deltaMMinus` on generators in `\mathbf{M}_S`. -/
theorem deltaMMinusRule_eq_deltaMMinus_of_closed {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    (hclosed : ∀ β : MultiIndex, IsRuleMultiIndex (S : Set ℕ) β.1 →
      ∀ p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β,
        IsRuleMultiIndex (S : Set ℕ) p.2.1)
    {β : MultiIndex} (hβ : IsRuleMultiIndex (S : Set ℕ) β.1) :
    deltaMMinusRule d ℓ (S : Set ℕ) β = deltaMMinus d ℓ β := by
  classical
  rw [deltaMMinusRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, deltaMMinus_def,
    deltaMRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, deltaM_def, deltaMWhere_def, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projRuleM_X,
    ite_eq_left_iff.mpr fun h ↦ absurd (hclosed β hβ p hp) h]

/-- When rule `S` is closed under `deltaM` extraction, `renormMHatRule` agrees with `renormMHat`
on generators in `\mathbf{M}_S`. -/
theorem renormMHatRule_eq_renormMHat_of_closed {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    (hclosed : ∀ β : MultiIndex, IsRuleMultiIndex (S : Set ℕ) β.1 →
      ∀ p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β,
        IsRuleMultiIndex (S : Set ℕ) p.2.1)
    {β : MultiIndex} (hβ : IsRuleMultiIndex (S : Set ℕ) β.1) :
    renormMHatRule d ℓ (S : Set ℕ) (bphzCharacterM Λ K X P d ℓ) (MvPolynomial.X β) =
      renormMHat d ℓ Λ K X P (MvPolynomial.X β) := by
  rw [renormMHatRule_apply, renormMHat_apply, deltaMMinusRuleAlg_X, deltaMMinusAlg_X,
    deltaMMinusRule_eq_deltaMMinus_of_closed hclosed hβ, bphzCharacterM_def]

/-- BPHZ-renormalised Feynman-diagram cumulant series (`L2888`). -/
noncomputable def bphzCumulantSeriesF (d : ℕ) (ℓ : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ∑ Γ ∈ diagramOfSizeWithRule α.support n,
    (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
      piFAlg Λ K hK (renormFHat d ℓ Λ K hK (MvPolynomial.X Γ))

/-- Unfolding lemma for `bphzCumulantSeriesF`. -/
theorem bphzCumulantSeriesF_def (d : ℕ) (ℓ : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) (α : ℕ →₀ ℝ) :
    bphzCumulantSeriesF d ℓ Λ K hK α =
      PowerSeries.mk fun n ↦ ∑ Γ ∈ diagramOfSizeWithRule α.support n,
        (upsilonF α Γ * (diagramPairingCount Γ : ℝ) / (hatSymmFactorF Γ : ℝ)) *
          piFAlg Λ K hK (renormFHat d ℓ Λ K hK (MvPolynomial.X Γ)) := by rfl

/-- Under `deltaM`-closure of `S` and `α.support ⊆ S`, `renormCumulantSeriesM` equals the BPHZ
Feynman-diagram cumulant series `bphzCumulantSeriesF` (`them:main`, `L2885–2889`). -/
theorem prop_exponential_diagram (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) [hG : IsCenteredGaussianField Λ K X P] {α : ℕ →₀ ℝ}
    (hαS : α.support ⊆ S)
    (hclosed : ∀ β : MultiIndex, IsRuleMultiIndex (S : Set ℕ) β.1 →
      ∀ p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β,
        IsRuleMultiIndex (S : Set ℕ) p.2.1) (n : ℕ) :
    PowerSeries.coeff n (bphzCumulantSeriesF d ℓ Λ K hG.kernel_symm α) =
      PowerSeries.coeff n (renormCumulantSeriesM d ℓ S Λ K X P α) := by
  classical
  rw [bphzCumulantSeriesF_def, PowerSeries.coeff_mk, coeff_renormCumulantSeriesM]
  have hsub : multiIndexOfSizeWithRule α.support n ⊆ multiIndexOfSizeWithRule S n :=
    fun β hβ ↦ mem_multiIndexOfSizeWithRule.mpr
      ⟨(mem_multiIndexOfSizeWithRule.mp hβ).1, (mem_multiIndexOfSizeWithRule.mp hβ).2.trans hαS⟩
  have hzero : ∀ β ∈ multiIndexOfSizeWithRule S n, β ∉ multiIndexOfSizeWithRule α.support n →
      (upsilonM α β / (hatSymmFactorM β : ℝ)) *
        piMAlg Λ K X P
          (renormMHatRule d ℓ (S : Set ℕ) (bphzCharacterM Λ K X P d ℓ) (MvPolynomial.X β)) =
      0 := fun β hβ hnot ↦ by
    obtain ⟨k, hkβ, hkα⟩ := Finset.not_subset.mp fun hsub' ↦
      hnot (mem_multiIndexOfSizeWithRule.mpr ⟨(mem_multiIndexOfSizeWithRule.mp hβ).1, hsub'⟩)
    have hu0 : upsilonM α β = 0 := by
      rw [upsilonM_def, upsilonRaw_def]
      exact Finset.prod_eq_zero hkβ (by
        simp [Finsupp.notMem_support_iff.mp hkα, Finsupp.mem_support_iff.mp hkβ])
    rw [hu0, zero_div, zero_mul]
  have hdiag : diagramOfSizeWithRule α.support n =
      (multiIndexOfSizeWithRule α.support n).biUnion fiberFinset := by
    ext Γ
    simp only [mem_diagramOfSizeWithRule, Finset.mem_biUnion, mem_multiIndexOfSizeWithRule,
      mem_fiberFinset]
    exact ⟨fun ⟨hnv, hs⟩ ↦ ⟨countingMap Γ, ⟨by rw [countingMap_val, multiNorm_countingMapRaw, hnv],
        hs⟩, rfl⟩,
      fun ⟨β, ⟨hnorm, hs⟩, hEq⟩ ↦ ⟨by rw [← multiNorm_countingMapRaw, ← countingMap_val, hEq,
        hnorm], by rw [hEq]; exact hs⟩⟩
  rw [← Finset.sum_subset hsub hzero, hdiag, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hβR : IsRuleMultiIndex (S : Set ℕ) β.1 :=
      isRuleMultiIndex_coe_finset_iff.mpr (mem_multiIndexOfSizeWithRule.mp (hsub hβ)).2
    rw [renormMHatRule_eq_renormMHat_of_closed Λ K X P hclosed hβR,
      renorm_commute_theorem_apply d ℓ Λ K X P (MvPolynomial.X β),
      mapPAlg_X_eq_sum_diagramPairingCount, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, ← mem_fiberFinset.mp hΓ, upsilonM_countingMap,
      hatSymmFactorM_countingMap]
    ring
  · intro β₁ _ β₂ _ hne
    exact Finset.disjoint_left.mpr fun Γ h1 h2 ↦
      hne ((mem_fiberFinset.mp h1).symm.trans (mem_fiberFinset.mp h2))

/-! #### Subcritical / Finite-Sum Specialization (`gammaReal`) -/

/-- Finite-sum real counterterm `\gamma_k = \sum_{n=0}^N \gamma_{k,n}` for subcritical models
where `\gamma_{k,n} = 0` for `n > N` (e.g. `N = 3` in `\Phi^4_3`). -/
noncomputable def gammaReal (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), gammaCoeffAt d ℓ S χ α k n

/-- Unfolding lemma for `gammaReal`. -/
theorem gammaReal_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) :
    gammaReal d ℓ S χ α N k = ∑ n ∈ Finset.range (N + 1), gammaCoeffAt d ℓ S χ α k n := by rfl

/-- Polynomial truncation of `\gamma_k(T)` up to vertex order `N`. -/
noncomputable def gammaPoly (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) : Polynomial ℝ :=
  (gammaSeries d ℓ S χ α k).trunc (N + 1)

/-- Unfolding lemma for `gammaPoly`. -/
theorem gammaPoly_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) :
    gammaPoly d ℓ S χ α N k = (gammaSeries d ℓ S χ α k).trunc (N + 1) := by rfl

/-- Under `\gamma_{k,n} = 0` for `n > N`, `gammaSeries` equals `gammaPoly`. -/
theorem gammaSeries_eq_coe_poly {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    {χ : MultiIndexForestAlg →ₐ[ℝ] ℝ} {α : ℕ →₀ ℝ} {N k : ℕ}
    (hvan : ∀ n > N, gammaCoeffAt d ℓ S χ α k n = 0) :
    gammaSeries d ℓ S χ α k = (gammaPoly d ℓ S χ α N k : PowerSeries ℝ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [Polynomial.coeff_coe, gammaPoly_def, PowerSeries.coeff_trunc, coeff_gammaSeries]
  split_ifs with hn
  · rfl
  · exact hvan n (by omega)

/-- Evaluating `gammaPoly` at `T = 1` recovers `gammaReal`. -/
theorem eval_gammaPoly_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) :
    (gammaPoly d ℓ S χ α N k).eval 1 = gammaReal d ℓ S χ α N k := by
  change Polynomial.eval₂ (RingHom.id ℝ) 1 ((gammaSeries d ℓ S χ α k).trunc (N + 1)) =
    gammaReal d ℓ S χ α N k
  rw [PowerSeries.eval₂_trunc_eq_sum_range, gammaReal_def]
  simp [coeff_gammaSeries]

/-- Shifted coupling polynomial `\alpha_k T + \gamma_k(T)` up to order `N`. -/
noncomputable def renormCouplingPoly (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) : Polynomial ℝ :=
  Polynomial.C (α k) * Polynomial.X + gammaPoly d ℓ S χ α N k

/-- Unfolding lemma for `renormCouplingPoly`. -/
theorem renormCouplingPoly_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) :
    renormCouplingPoly d ℓ S χ α N k =
      Polynomial.C (α k) * Polynomial.X + gammaPoly d ℓ S χ α N k := by rfl

/-- Under `∀ n > N, \gamma_{k,n} = 0`, `renormCouplingSeries` equals `renormCouplingPoly`. -/
theorem renormCouplingSeries_eq_coe_poly {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    {χ : MultiIndexForestAlg →ₐ[ℝ] ℝ} {α : ℕ →₀ ℝ} {N k : ℕ}
    (hvan : ∀ n > N, gammaCoeffAt d ℓ S χ α k n = 0) :
    renormCouplingSeries d ℓ S χ α k = (renormCouplingPoly d ℓ S χ α N k : PowerSeries ℝ) := by
  rw [renormCouplingSeries_def, renormCouplingPoly_def, gammaSeries_eq_coe_poly hvan,
    Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

/-- Evaluating `renormCouplingPoly` at `T = 1` equals `\alpha_k + \gamma_k`. -/
theorem eval_renormCouplingPoly_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N k : ℕ) :
    (renormCouplingPoly d ℓ S χ α N k).eval 1 = α k + gammaReal d ℓ S χ α N k := by
  simp [renormCouplingPoly_def, eval_gammaPoly_one]

/-- Polynomial shifted weight `\prod_k (-renormCouplingPoly k)^{\theta(k)}`. -/
noncomputable def upsilonCouplingPoly (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N : ℕ) (θ : RawMultiIndex) :
    Polynomial ℝ :=
  ∏ k ∈ θ.support, (-renormCouplingPoly d ℓ S χ α N k) ^ (θ k)

/-- Unfolding lemma for `upsilonCouplingPoly`. -/
theorem upsilonCouplingPoly_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (N : ℕ) (θ : RawMultiIndex) :
    upsilonCouplingPoly d ℓ S χ α N θ =
      ∏ k ∈ θ.support, (-renormCouplingPoly d ℓ S χ α N k) ^ (θ k) := by rfl

/-- Polynomial `m`-vertex shifted cumulant term for subcritical models. -/
noncomputable def shiftedCumulantPoly (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (N m : ℕ) : Polynomial ℝ :=
  ∑ θ ∈ multiIndexOfSizeWithRule S m,
    (piM Λ K X P θ / (hatSymmFactorM θ : ℝ)) •
      upsilonCouplingPoly d ℓ S (bphzCharacterM Λ K X P d ℓ) α N θ.1

/-- Unfolding lemma for `shiftedCumulantPoly`. -/
theorem shiftedCumulantPoly_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) (α : ℕ →₀ ℝ) (N m : ℕ) :
    shiftedCumulantPoly d ℓ S Λ K X P α N m =
      ∑ θ ∈ multiIndexOfSizeWithRule S m,
        (piM Λ K X P θ / (hatSymmFactorM θ : ℝ)) •
          upsilonCouplingPoly d ℓ S (bphzCharacterM Λ K X P d ℓ) α N θ.1 := by rfl

private theorem polynomial_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    ((∑ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i ∈ s, (f i : PowerSeries ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

private theorem polynomial_coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    ((∏ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∏ i ∈ s, (f i : PowerSeries ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, Polynomial.coe_mul, ih]

private theorem polynomial_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (x : ℝ) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-- Under subcritical vanishing of counterterms beyond order `N`, `shiftedCumulantTerm` equals
`shiftedCumulantPoly`, whose evaluation at `T = 1` equals the `m`-th coefficient of
`PowerSeries.logOf (diagramMomentSeries Λ K X P α')` for `α' k = α k + gammaReal ... k`. -/
theorem prop_exponential_subcritical_coeff (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (h0 : 0 ∉ S)
    {Ω : Type*} [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) [hG : IsCenteredGaussianField Λ K X P]
    {α α' : ℕ →₀ ℝ} {N : ℕ}
    (hvan : ∀ k ∈ S, ∀ n > N, gammaCoeffAt d ℓ S (bphzCharacterM Λ K X P d ℓ) α k n = 0)
    (hα' : ∀ k, α' k = if k ∈ S then α k + gammaReal d ℓ S (bphzCharacterM Λ K X P d ℓ) α N k
      else 0) (m : ℕ) :
    shiftedCumulantTerm d ℓ S Λ K X P α m =
      (shiftedCumulantPoly d ℓ S Λ K X P α N m : PowerSeries ℝ) ∧
    (shiftedCumulantPoly d ℓ S Λ K X P α N m).eval 1 =
      PowerSeries.coeff m (PowerSeries.logOf (diagramMomentSeries Λ K X P α')) := by
  have hα'0 : α' 0 = 0 := by rw [hα' 0, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hα'S : α'.support ⊆ S := fun k hk ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hk ((hα' k).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hnot))
  have hterm_eq :
      shiftedCumulantTerm d ℓ S Λ K X P α m =
        (shiftedCumulantPoly d ℓ S Λ K X P α N m : PowerSeries ℝ) := by
    rw [shiftedCumulantTerm_def, shiftedCumulantPoly_def, polynomial_coe_finset_sum]
    refine Finset.sum_congr rfl fun θ hθ ↦ ?_
    have hθS := (mem_multiIndexOfSizeWithRule.mp hθ).2
    rw [Polynomial.coe_smul, upsilonSeries_def, upsilonCouplingPoly_def, polynomial_coe_finset_prod]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Polynomial.coe_pow, Polynomial.coe_neg,
      renormCouplingSeries_eq_coe_poly (hvan k (hθS hk))]
  refine ⟨hterm_eq, ?_⟩
  rw [shiftedCumulantPoly_def, polynomial_eval_finset_sum]
  have heval_θ : ∀ θ ∈ multiIndexOfSizeWithRule S m,
      ((piM Λ K X P θ / (hatSymmFactorM θ : ℝ)) •
          upsilonCouplingPoly d ℓ S (bphzCharacterM Λ K X P d ℓ) α N θ.1).eval 1 =
        (upsilonM α' θ / (hatSymmFactorM θ : ℝ)) * piM Λ K X P θ := fun θ hθ ↦ by
    have hθS := (mem_multiIndexOfSizeWithRule.mp hθ).2
    rw [Polynomial.eval_smul, smul_eq_mul, upsilonCouplingPoly_def, Polynomial.eval_prod]
    have hprod : (∏ k ∈ θ.1.support,
        ((-renormCouplingPoly d ℓ S (bphzCharacterM Λ K X P d ℓ) α N k) ^ (θ.1 k)).eval 1) =
        upsilonM α' θ := by
      rw [upsilonM_def, upsilonRaw_def]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_neg, eval_renormCouplingPoly_one, hα' k,
        ite_eq_left_iff.mpr fun h ↦ absurd (hθS hk) h]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl heval_θ]
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm_cases : m = 0 ∨ m = 1 := by omega
    have hempty : multiIndexOfSizeWithRule S m = ∅ := Finset.eq_empty_of_forall_notMem
      fun θ hθ ↦ by
        have := (mem_multiIndexOfSizeWithRule.mp hθ).1; have := θ.two_le_multiNorm; omega
    rw [hempty, Finset.sum_empty, prop_cumulant_M Λ K X P hα'0]
    rcases hm_cases with rfl | rfl <;> simp
  · rw [coeff_logOf_diagramMomentSeries_multi Λ K X P hα'0 (by omega)]
    refine (Finset.sum_subset (fun θ hθ ↦ mem_multiIndexOfSizeWithRule.mpr
      ⟨(mem_multiIndexOfSizeWithRule.mp hθ).1,
        (mem_multiIndexOfSizeWithRule.mp hθ).2.trans hα'S⟩)
      fun θ hθ hnot ↦ ?_).symm
    obtain ⟨k, hkθ, hkα'⟩ := Finset.not_subset.mp fun hsub' ↦
      hnot (mem_multiIndexOfSizeWithRule.mpr ⟨(mem_multiIndexOfSizeWithRule.mp hθ).1, hsub'⟩)
    have hu0 : upsilonM α' θ = 0 := by
      rw [upsilonM_def, upsilonRaw_def]
      exact Finset.prod_eq_zero hkθ (by
        simp [Finsupp.notMem_support_iff.mp hkα', Finsupp.mem_support_iff.mp hkθ])
    rw [hu0, zero_div, zero_mul]

/-- Truncated subcritical identity summing over vertex orders `m ≤ M_cut`: evaluating the
shifted multi-index cumulants at `T = 1` matches `PowerSeries.logOf (diagramMomentSeries ... α')`
up to order `M_cut`. -/
theorem prop_exponential_subcritical_trunc (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (h0 : 0 ∉ S)
    {Ω : Type*} [MeasurableSpace Ω] (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (P : Measure Ω) [hG : IsCenteredGaussianField Λ K X P]
    {α α' : ℕ →₀ ℝ} {N : ℕ}
    (hvan : ∀ k ∈ S, ∀ n > N, gammaCoeffAt d ℓ S (bphzCharacterM Λ K X P d ℓ) α k n = 0)
    (hα' : ∀ k, α' k = if k ∈ S then α k + gammaReal d ℓ S (bphzCharacterM Λ K X P d ℓ) α N k
      else 0) (M_cut : ℕ) :
    (∑ m ∈ Finset.range (M_cut + 1), shiftedCumulantPoly d ℓ S Λ K X P α N m).eval 1 =
      ((PowerSeries.logOf (diagramMomentSeries Λ K X P α')).trunc (M_cut + 1)).eval 1 := by
  change (∑ m ∈ Finset.range (M_cut + 1), shiftedCumulantPoly d ℓ S Λ K X P α N m).eval 1 =
    Polynomial.eval₂ (RingHom.id ℝ) 1
      ((PowerSeries.logOf (diagramMomentSeries Λ K X P α')).trunc (M_cut + 1))
  rw [polynomial_eval_finset_sum, PowerSeries.eval₂_trunc_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [RingHom.id_apply, one_pow, mul_one,
    (prop_exponential_subcritical_coeff d ℓ S h0 Λ K X P hvan hα' m).2]

end

end Papers.arxiv_2501_08151
