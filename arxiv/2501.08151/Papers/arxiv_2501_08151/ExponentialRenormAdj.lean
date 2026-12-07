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

public import Papers.arxiv_2501_08151.ExponentialRenormSeries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graded Adjoint Operator `\hat{M}_\mathbf{M}^*` (`prop:exponential`)

Formalizes the graded adjoint operator `\hat{M}_\mathbf{M}^*` (`renormMHatAdjX` / `renormMHatAdj`),
its multiplicativity (`renormMHatAdj_add`), explicit simultaneous forest-insertion expansion
(`coeff_renormMHatAdj_eq_barSimInsert`), and evaluation under `\Upsilon^\alpha`
(`aeval_renormMHatAdjX`, `aeval_renormMHatAdj`) from Section 4.2 of Yvain Bruned and Yingtong Hou,
*Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`, `multi_indices_QFT.tex`,
`L2907–2937`) under standard Lean axioms.

## Source correspondence

- Graded adjoint operator `\hat{M}_\mathbf{M}^*` and evaluation under `\Upsilon^\alpha`
  (`multi_indices_QFT.tex`, `prop:exponential`, `L2907–2937`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators

public section

/-! ### 3. Graded Adjoint Operator `\hat{M}_\mathbf{M}^*` (`L2907–2937`) -/

/-- Single-variable adjoint series `\hat{M}_\mathbf{M}^* z_k` (`L2924–2927`). -/
noncomputable def renormMHatAdjX (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) : PowerSeries (MvPolynomial ℕ ℝ) :=
  PowerSeries.mk fun n ↦
    if n = 1 then MvPolynomial.X k
    else
      ∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
        ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
          (χ (MvPolynomial.X δ) *
            (rawInnerM (derivD^[k] (MvPolynomial.monomial δ.1 1)) (MvPolynomial.monomial γ 1) /
              ((k.factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ)))) •
            MvPolynomial.monomial γ 1

/-- Unfolding lemma for `renormMHatAdjX`. -/
theorem renormMHatAdjX_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) :
    renormMHatAdjX d ℓ S χ k =
      PowerSeries.mk fun n ↦
        if n = 1 then MvPolynomial.X k
        else
          ∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
            ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
              (χ (MvPolynomial.X δ) *
                (rawInnerM (derivD^[k] (MvPolynomial.monomial δ.1 1))
                    (MvPolynomial.monomial γ 1) /
                  ((k.factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) *
                    (symmFactorM δ : ℝ)))) •
                MvPolynomial.monomial γ 1 := by rfl

@[simp]
theorem coeff_renormMHatAdjX_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) :
    PowerSeries.coeff 0 (renormMHatAdjX d ℓ S χ k) = 0 := by
  rw [renormMHatAdjX_def, PowerSeries.coeff_mk]; simp

@[simp]
theorem coeff_renormMHatAdjX_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) :
    PowerSeries.coeff 1 (renormMHatAdjX d ℓ S χ k) = MvPolynomial.X k := by
  rw [renormMHatAdjX_def, PowerSeries.coeff_mk]; simp

/-- Coefficient of `renormMHatAdjX` at order `n ≠ 1`. -/
theorem coeff_renormMHatAdjX_of_ne_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) {n : ℕ} (hn : n ≠ 1) :
    PowerSeries.coeff n (renormMHatAdjX d ℓ S χ k) =
      ∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
        ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
          (χ (MvPolynomial.X δ) *
            (rawInnerM (derivD^[k] (MvPolynomial.monomial δ.1 1)) (MvPolynomial.monomial γ 1) /
              ((k.factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ)))) •
            MvPolynomial.monomial γ 1 := by
  rw [renormMHatAdjX_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Multiplicative graded adjoint `\hat{M}_\mathbf{M}^* z^\theta` (`L2921`). -/
noncomputable def renormMHatAdj (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (θ : RawMultiIndex) :
    PowerSeries (MvPolynomial ℕ ℝ) :=
  ∏ k ∈ θ.support, (renormMHatAdjX d ℓ S χ k) ^ (θ k)

/-- Unfolding lemma for `renormMHatAdj`. -/
theorem renormMHatAdj_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (θ : RawMultiIndex) :
    renormMHatAdj d ℓ S χ θ =
      ∏ k ∈ θ.support, (renormMHatAdjX d ℓ S χ k) ^ (θ k) := by rfl

@[simp]
theorem renormMHatAdj_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) :
    renormMHatAdj d ℓ S χ 0 = 1 := by simp [renormMHatAdj_def]

@[simp]
theorem renormMHatAdj_single (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k c : ℕ) :
    renormMHatAdj d ℓ S χ (Finsupp.single k c) = (renormMHatAdjX d ℓ S χ k) ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [renormMHatAdj_def]
  · simp [renormMHatAdj_def, Finsupp.support_single, hc]

/-- Multiplicativity of `\hat{M}_\mathbf{M}^*` (`L2921`). -/
@[simp]
theorem renormMHatAdj_add (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (θ₁ θ₂ : RawMultiIndex) :
    renormMHatAdj d ℓ S χ (θ₁ + θ₂) =
      renormMHatAdj d ℓ S χ θ₁ * renormMHatAdj d ℓ S χ θ₂ := by
  rw [renormMHatAdj_def, renormMHatAdj_def, renormMHatAdj_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

private theorem coeff_mapAlgHom {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℝ A] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (n : ℕ) (p : PowerSeries A) :
    PowerSeries.coeff n (PowerSeries.mapAlgHom φ p) = φ (PowerSeries.coeff n p) := rfl

private noncomputable def bareAdjX (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (k : ℕ) : PowerSeries (MvPolynomial ℕ ℝ) :=
  PowerSeries.mk fun n ↦
    if n = 1 then MvPolynomial.X k
    else
      ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
        (χ (MvPolynomial.X δ) / (symmFactorM δ : ℝ)) •
          derivD^[k] (MvPolynomial.monomial δ.1 1)

private theorem renormMHatAdjX_eq_mapAlgHom {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) {k : ℕ} (hk : k ∈ S) :
    renormMHatAdjX d ℓ S χ k =
      ((k.factorial : ℝ)⁻¹) •
        PowerSeries.mapAlgHom symmRatioAlg
          (PowerSeries.mapAlgHom (projRuleRawAlgHom (S : Set ℕ)) (bareAdjX d ℓ S χ k)) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_smul, coeff_mapAlgHom, coeff_mapAlgHom]
  by_cases hn : n = 1
  · subst hn
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [coeff_renormMHatAdjX_one, bareAdjX, PowerSeries.coeff_mk]
    simp only [↓reduceIte, projRuleRawAlgHom_X, Finset.mem_coe.mpr hk, symmRatioAlg_X,
      smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · rw [coeff_renormMHatAdjX_of_ne_one d ℓ S χ k hn, bareAdjX, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn, map_sum, map_sum, Finset.smul_sum,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hδn := (mem_negDegMultiIndexOfSizeForRule.mp hδ).2.1
    set p := derivD^[k] (MvPolynomial.monomial δ.1 (1 : ℝ))
    have hproj : projRuleRaw (S : Set ℕ) p =
        ∑ γ ∈ rawMultiIndexOfSizeWithRule S n, p.coeff γ • MvPolynomial.monomial γ (1 : ℝ) := by
      ext γ
      rw [coeff_projRuleRaw, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq']
      by_cases hmem : γ ∈ rawMultiIndexOfSizeWithRule S n
      · have hR : IsRuleMultiIndex (S : Set ℕ) γ :=
          isRuleMultiIndex_coe_finset_iff.mpr (mem_rawMultiIndexOfSizeWithRule.mp hmem).2
        simp only [hmem, hR, ↓reduceIte]
      · by_cases hR : IsRuleMultiIndex (S : Set ℕ) γ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
          by_contra h0
          have hsup := derivD_iterate_support_norm_edgeSum
            (MvPolynomial.mem_support_iff.mpr h0)
          exact hmem (mem_rawMultiIndexOfSizeWithRule.mpr
            ⟨hsup.1.trans hδn, isRuleMultiIndex_coe_finset_iff.mp hR⟩)
        · simp only [hR, hmem, ↓reduceIte]
    rw [projRuleRawAlgHom_apply, projRuleRaw_smul, hproj, map_smul, map_sum, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, symmRatioAlg_monomial, smul_smul, smul_smul, smul_smul, rawInnerM_monomial_right]
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos γ).ne',
      Nat.cast_ne_zero.mpr (symmFactorM_pos δ).ne']

private theorem simInsertListOn_nil (s : Finset ℕ) (p : MvPolynomial ℕ ℝ) :
    simInsertListOn s [] p = p := by
  rw [simInsertListOn_eq_sum_fin]
  simp

private theorem simInsertListOn_cons (s : Finset ℕ) (β : MultiIndex) (L : List MultiIndex)
    (p : MvPolynomial ℕ ℝ) :
    simInsertListOn s (β :: L) p =
      ∑ k ∈ s, derivD^[k] (MvPolynomial.monomial β.1 1) *
        simInsertListOn s L (MvPolynomial.pderiv k p) := by
  rw [simInsertListOn_eq_sum_fin]
  simp_rw [simInsertListOn_eq_sum_fin, Finset.mul_sum]
  rw [← Finset.sum_product']
  let e : (ℕ × (Fin L.length → ℕ)) ≃ (Fin (β :: L).length → ℕ) :=
    { toFun := fun x ↦ Fin.cons x.1 x.2
      invFun := fun k ↦ (k 0, fun i ↦ k i.succ)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun k ↦ by ext i; cases i using Fin.cases <;> simp }
  refine (Finset.sum_equiv e (fun ⟨k₀, k'⟩ ↦ ?_) (fun ⟨k₀, k'⟩ _ ↦ ?_)).symm
  · simp only [Finset.mem_product, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
    refine ⟨fun ⟨h0, h'⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩⟩
    cases i using Fin.cases <;> simp [h0, h']
  · simp only [e, Equiv.coe_fn_mk, List.length_cons, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, List.ofFn_succ, pderivList_cons, mul_assoc]
    rfl

private theorem simInsertMRaw_eq_simInsertListOn {M : MultiIndexForest} {L : List MultiIndex}
    (hL : (L : Multiset MultiIndex) = forestToMultiset M) (α : RawMultiIndex) :
    simInsertMRaw M α = simInsertListOn α.support L (MvPolynomial.monomial α 1) := by
  rw [simInsertMRaw_eq_sum_fin hL, simInsertListOn_eq_sum_fin]

private theorem simInsertListOn_zero (s : Finset ℕ) (L : List MultiIndex) :
    simInsertListOn s L 0 = 0 := by
  induction L with
  | nil => exact simInsertListOn_nil s 0
  | cons β L ih => simp [simInsertListOn_cons, ih]

private theorem simInsertListOn_smul (s : Finset ℕ) (L : List MultiIndex)
    (c : ℝ) (p : MvPolynomial ℕ ℝ) :
    simInsertListOn s L (c • p) = c • simInsertListOn s L p := by
  induction L generalizing p with
  | nil => rw [simInsertListOn_nil, simInsertListOn_nil]
  | cons β L ih =>
    rw [simInsertListOn_cons, simInsertListOn_cons, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(MvPolynomial.pderiv k).map_smul, ih, mul_smul_comm]

private theorem simInsertListOn_eq_of_subset (L : List MultiIndex) :
    ∀ (α : RawMultiIndex) {s : Finset ℕ}, α.support ⊆ s →
      simInsertListOn s L (MvPolynomial.monomial α 1) =
        simInsertListOn α.support L (MvPolynomial.monomial α 1) := by
  induction L with
  | nil => intros; rw [simInsertListOn_nil, simInsertListOn_nil]
  | cons β L ih =>
    intro α s hsub
    simp only [simInsertListOn_cons]
    refine (Finset.sum_subset hsub fun k _ hk ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ ?_)
    · rw [MvPolynomial.pderiv_monomial, Finsupp.notMem_support_iff.mp hk, Nat.cast_zero,
        mul_zero, MvPolynomial.monomial_zero, simInsertListOn_zero, mul_zero]
    · have hle : (α - Finsupp.single k 1).support ⊆ α.support := fun j hj ↦ by
        rw [Finsupp.mem_support_iff] at hj ⊢
        intro h0; apply hj; simp [h0]
      have hsm : MvPolynomial.monomial (α - Finsupp.single k 1) ((1 : ℝ) * (α k : ℝ)) =
          (α k : ℝ) • MvPolynomial.monomial (α - Finsupp.single k 1) (1 : ℝ) := by
        simp [MvPolynomial.smul_monomial]
      rw [MvPolynomial.pderiv_monomial, hsm, simInsertListOn_smul, simInsertListOn_smul,
        ih _ hle, ih _ (hle.trans hsub)]

private noncomputable def rawOfFinset {V : Type*} (arity : V → ℕ) (W : Finset V) :
    RawMultiIndex :=
  ∑ v ∈ W, Finsupp.single (arity v) 1

private theorem rawOfFinset_apply {V : Type*} (arity : V → ℕ)
    (W : Finset V) (k : ℕ) :
    rawOfFinset arity W k = (W.filter fun v ↦ arity v = k).card := by
  classical
  change (Finsupp.applyAddHom k) (∑ v ∈ W, Finsupp.single (arity v) 1) = _
  rw [map_sum, Finset.card_filter]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Finsupp.single_apply, eq_comm]

private theorem simInsertMRaw_add_single {V : Type*} [DecidableEq V] (arity : V → ℕ)
    (M' : MultiIndexForest) (β₀ : MultiIndex) (W : Finset V) :
    simInsertMRaw (M' + Finsupp.single β₀ 1) (rawOfFinset arity W) =
      ∑ v₀ ∈ W, derivD^[arity v₀] (MvPolynomial.monomial β₀.1 1) *
        simInsertMRaw M' (rawOfFinset arity (W.erase v₀)) := by
  classical
  obtain ⟨L', hL'⟩ := Quotient.exists_rep (forestToMultiset M')
  have hL'_eq : (L' : Multiset MultiIndex) = forestToMultiset M' := hL'
  have hL : ((β₀ :: L' : List MultiIndex) : Multiset MultiIndex) =
      forestToMultiset (M' + Finsupp.single β₀ 1) := by
    rw [forestToMultiset_add, forestToMultiset_single, Multiset.replicate_one, add_comm,
      Multiset.singleton_add, ← hL'_eq]
    rfl
  rw [simInsertMRaw_eq_simInsertListOn hL, simInsertListOn_cons]
  have hstep : ∀ k ∈ (rawOfFinset arity W).support,
      derivD^[k] (MvPolynomial.monomial β₀.1 1) *
        simInsertListOn (rawOfFinset arity W).support L'
          (MvPolynomial.pderiv k (MvPolynomial.monomial (rawOfFinset arity W) 1)) =
      ∑ v₀ ∈ W with arity v₀ = k,
        derivD^[arity v₀] (MvPolynomial.monomial β₀.1 1) *
          simInsertMRaw M' (rawOfFinset arity (W.erase v₀)) := fun k _ ↦ by
    rw [MvPolynomial.pderiv_monomial, rawOfFinset_apply]
    have hsm : MvPolynomial.monomial (rawOfFinset arity W - Finsupp.single k 1)
          ((1 : ℝ) * ((W.filter fun v ↦ arity v = k).card : ℝ)) =
        ((W.filter fun v ↦ arity v = k).card : ℝ) •
          MvPolynomial.monomial (rawOfFinset arity W - Finsupp.single k 1) (1 : ℝ) := by
      simp [MvPolynomial.smul_monomial]
    rw [hsm, simInsertListOn_smul, mul_smul_comm, Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v₀ hv₀ ↦ ?_
    obtain ⟨hv₀W, rfl⟩ := Finset.mem_filter.mp hv₀
    have herase : rawOfFinset arity W - Finsupp.single (arity v₀) 1 =
        rawOfFinset arity (W.erase v₀) :=
      tsub_eq_of_eq_add ((add_comm _ _).trans
        (Finset.add_sum_erase W (fun v ↦ Finsupp.single (arity v) 1) hv₀W)).symm
    have hsub : (rawOfFinset arity (W.erase v₀)).support ⊆ (rawOfFinset arity W).support := by
      intro j hj
      rw [Finsupp.mem_support_iff, rawOfFinset_apply] at hj ⊢
      exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hj)
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v₀ W))))
    rw [herase, simInsertListOn_eq_of_subset L' _ hsub, ← simInsertMRaw_eq_simInsertListOn hL'_eq]
  rw [Finset.sum_congr rfl hstep]
  exact Finset.sum_fiberwise_of_maps_to (fun v₀ hv₀ ↦ by
    rw [Finsupp.mem_support_iff, rawOfFinset_apply, Finset.card_ne_zero]
    exact ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, rfl⟩⟩) _

private noncomputable def forestOfAssign {V : Type*} [Fintype V]
    (f : V → Option MultiIndex) : MultiIndexForest :=
  ∑ v : V, match f v with | none => 0 | some δ => Finsupp.single δ 1

private theorem forestOfAssign_apply {V : Type*} [Fintype V]
    (f : V → Option MultiIndex) (δ : MultiIndex) :
    forestOfAssign f δ = (Finset.univ.filter fun v ↦ f v = some δ).card := by
  classical
  change (Finsupp.applyAddHom δ) (∑ v : V, _) = _
  rw [map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases f v <;> simp [Finsupp.single_apply, eq_comm]

private theorem mem_support_forestOfAssign_iff {V : Type*} [Fintype V]
    {f : V → Option MultiIndex} {δ : MultiIndex} :
    δ ∈ (forestOfAssign f).support ↔ ∃ v : V, f v = some δ := by
  classical
  rw [Finsupp.mem_support_iff, forestOfAssign_apply, ← Nat.pos_iff_ne_zero, Finset.card_pos,
    Finset.filter_nonempty_iff]
  simp

private theorem forestOfAssign_sum_eq {V : Type*} [Fintype V]
    (f : V → Option MultiIndex) (g : MultiIndex → ℕ) :
    (forestOfAssign f).sum (fun δ c ↦ c * g δ) =
      ∑ v : V, match f v with | none => 0 | some δ => g δ := by
  classical
  rw [Finsupp.sum, Finset.sum_congr rfl fun δ _ ↦ by
    rw [forestOfAssign_apply, Finset.card_filter, Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases hfv : f v with
  | none => exact Finset.sum_eq_zero fun _ _ ↦ by simp
  | some δ₀ =>
    have hmem : δ₀ ∈ (forestOfAssign f).support := mem_support_forestOfAssign_iff.mpr ⟨v, hfv⟩
    rw [Finset.sum_eq_single δ₀ (fun δ _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hmem h)]
    simp

private theorem prod_forestOfAssign {V : Type*} [Fintype V]
    (f : V → Option MultiIndex) (g : MultiIndex → ℝ) :
    ∏ δ ∈ (forestOfAssign f).support, (g δ) ^ (forestOfAssign f δ) =
      ∏ v : V, match f v with | none => 1 | some δ => g δ := by
  classical
  have h1 : ∀ δ ∈ (forestOfAssign f).support,
      (g δ) ^ (forestOfAssign f δ) = ∏ v : V, if f v = some δ then g δ else 1 := fun δ _ ↦ by
    rw [forestOfAssign_apply, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  cases hfv : f v with
  | none => exact Finset.prod_eq_one fun _ _ ↦ by simp
  | some δ₀ =>
    have hmem : δ₀ ∈ (forestOfAssign f).support := mem_support_forestOfAssign_iff.mpr ⟨v, hfv⟩
    rw [Finset.prod_eq_single δ₀ (fun δ _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hmem h)]
    simp

private theorem prod_factorial_add_single (M' : MultiIndexForest) (δ₀ : MultiIndex) :
    ∏ δ ∈ (M' + Finsupp.single δ₀ (1 : ℕ)).support, ((M' + Finsupp.single δ₀ (1 : ℕ)) δ).factorial =
      (M' δ₀ + 1) * ∏ δ ∈ M'.support, (M' δ).factorial := by
  classical
  have hsup : (M' + Finsupp.single δ₀ (1 : ℕ)).support = insert δ₀ M'.support := by
    ext δ
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
    by_cases h : δ = δ₀ <;> simp [h, Ne.symm]
  rw [hsup]
  by_cases hmem : δ₀ ∈ M'.support
  · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase _ _ hmem,
      ← Finset.mul_prod_erase M'.support _ hmem]
    have hrest : (∏ δ ∈ M'.support.erase δ₀, ((M' + Finsupp.single δ₀ (1 : ℕ)) δ).factorial) =
        ∏ δ ∈ M'.support.erase δ₀, (M' δ).factorial :=
      Finset.prod_congr rfl fun δ hδ ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hδ), add_zero]
    rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  · rw [Finset.prod_insert hmem, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.notMem_support_iff.mp hmem]
    have hrest : (∏ δ ∈ M'.support, ((M' + Finsupp.single δ₀ (1 : ℕ)) δ).factorial) =
        ∏ δ ∈ M'.support, (M' δ).factorial :=
      Finset.prod_congr rfl fun δ hδ ↦ by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ by subst h; exact hmem hδ),
          add_zero]
    rw [hrest]; simp

private noncomputable def assignFiber {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (M : MultiIndexForest) : Finset (V → Option MultiIndex) :=
  (Fintype.piFinset fun v : V ↦
      if v ∈ W then insert none (M.support.image some) else {none}).filter
    fun f ↦ forestOfAssign f = M

private theorem mem_assignFiber_iff {V : Type*} [Fintype V] [DecidableEq V]
    {W : Finset V} {M : MultiIndexForest} {f : V → Option MultiIndex} :
    f ∈ assignFiber W M ↔ (∀ v ∉ W, f v = none) ∧ forestOfAssign f = M := by
  classical
  rw [assignFiber, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨hpi, hfm⟩ ↦ ⟨fun v hv ↦ by
      have hv' := hpi v; simp only [hv, ↓reduceIte, Finset.mem_singleton] at hv'; exact hv', hfm⟩,
    fun ⟨hout, hfm⟩ ↦ ⟨fun v ↦ ?_, hfm⟩⟩
  by_cases hv : v ∈ W
  · simp only [hv, ↓reduceIte]
    cases hfv : f v with
    | none => exact Finset.mem_insert_self _ _
    | some δ =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨δ, hfm ▸ mem_support_forestOfAssign_iff.mpr ⟨v, hfv⟩, rfl⟩)
  · simp [hv, hout v hv]

private theorem forestOfAssign_update_of_none {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → Option MultiIndex} {v₀ : V} (hv₀ : f v₀ = none) (δ₀ : MultiIndex) :
    forestOfAssign (Function.update f v₀ (some δ₀)) =
      forestOfAssign f + Finsupp.single δ₀ 1 := by
  rw [forestOfAssign, forestOfAssign,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
  simp only [Function.update_self, hv₀, zero_add]
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)],
    add_comm]

private theorem simInsertMRaw_eq_smul_sum_assignFiber {V : Type*} [Fintype V] [DecidableEq V]
    (arity : V → ℕ) :
    ∀ (c : ℕ) (M : MultiIndexForest), forestCard M = c → ∀ (W : Finset V),
      (∏ δ ∈ M.support, (M δ).factorial : ℝ) •
          ∑ f ∈ assignFiber (V := V) W M,
            ∏ v ∈ W, (match f v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)) =
        simInsertMRaw M (rawOfFinset arity W) := by
  classical
  intro c
  induction c with
  | zero =>
    intro M hM W
    obtain rfl : M = 0 := (forestCard_eq_zero_iff M).mp hM
    have hfib : assignFiber (V := V) W 0 = {fun _ ↦ none} := by
      ext f
      rw [mem_assignFiber_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, hf⟩ ↦ funext fun v ↦ ?_, fun hf ↦ ?_⟩
      · by_contra hne
        obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.mp hne
        have := mem_support_forestOfAssign_iff.mpr ⟨v, hδ⟩
        rw [hf] at this; simp at this
      · subst hf
        refine ⟨fun _ _ ↦ rfl, ?_⟩
        rw [forestOfAssign]
        exact Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hfib, Finset.sum_singleton, Finsupp.support_zero, Finset.prod_empty,
      one_smul, simInsertMRaw_zero, rawOfFinset, monomial_sum_single_eq_prod]
  | succ c ih =>
    intro M hc W
    have hne0 : M ≠ 0 := fun h ↦ by simp [h] at hc
    obtain ⟨β₀, hβ₀⟩ := Finsupp.support_nonempty_iff.mpr hne0
    let M' : MultiIndexForest := M - Finsupp.single β₀ 1
    have hM_eq : M = M' + Finsupp.single β₀ 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβ₀)))).symm
    have hM'_card : forestCard M' = c := by
      have := congrArg forestCard hM_eq
      rw [forestCard_add, forestCard_single, hc] at this; omega
    have hih := fun v₀ ↦ ih M' hM'_card (W.erase v₀)
    have hfac : (∏ δ ∈ M.support, (M δ).factorial : ℝ) =
        (∏ δ ∈ M'.support, (M' δ).factorial : ℝ) * ((M' β₀ + 1 : ℕ) : ℝ) := by
      rw [hM_eq, ← Nat.cast_prod, prod_factorial_add_single, Nat.cast_mul, Nat.cast_prod, mul_comm]
    rw [hfac, mul_smul]
    conv_rhs => rw [hM_eq, simInsertMRaw_add_single]
    simp_rw [← hih, mul_smul_comm, ← Finset.smul_sum]
    congr 1
    let g : (Σ v₀ : V, V → Option MultiIndex) → V → Option MultiIndex :=
      fun p ↦ Function.update p.2 p.1 (some β₀)
    have hmaps : ∀ p ∈ W.sigma (fun v₀ ↦ assignFiber (V := V) (W.erase v₀) M'),
        g p ∈ assignFiber (V := V) W M := by
      rintro ⟨v₀, f'⟩ hp
      obtain ⟨hv₀W, hf'⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hf'out, hf'M⟩ := mem_assignFiber_iff.mp hf'
      refine mem_assignFiber_iff.mpr ⟨fun v hv ↦ ?_, ?_⟩
      · dsimp only [g]
        rw [Function.update_of_ne (fun h ↦ by subst h; exact hv hv₀W)]
        exact hf'out v (fun h ↦ hv (Finset.mem_of_mem_erase h))
      · dsimp only [g]
        rw [forestOfAssign_update_of_none (hf'out v₀ (Finset.notMem_erase v₀ W)) β₀, hf'M,
          ← hM_eq]
    have hterm : ∀ p ∈ W.sigma (fun v₀ ↦ assignFiber (V := V) (W.erase v₀) M'),
        derivD^[arity p.1] (MvPolynomial.monomial β₀.1 1) *
          (∏ v ∈ W.erase p.1, (match p.2 v with
            | none => MvPolynomial.X (arity v)
            | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1))) =
        ∏ v ∈ W, (match g p v with
          | none => MvPolynomial.X (arity v)
          | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)) := by
      rintro ⟨v₀, f'⟩ hp
      obtain ⟨hv₀W, _⟩ := Finset.mem_sigma.mp hp
      conv_rhs => rw [← Finset.mul_prod_erase W _ hv₀W]
      simp only [g, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    have hsigma :
        (∑ v₀ ∈ W, derivD^[arity v₀] (MvPolynomial.monomial β₀.1 1) *
          ∑ f' ∈ assignFiber (V := V) (W.erase v₀) M',
            ∏ v ∈ W.erase v₀, (match f' v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1))) =
        ∑ f ∈ assignFiber (V := V) W M,
          ∑ p ∈ (W.sigma (fun v₀ ↦ assignFiber (V := V) (W.erase v₀) M')).filter
              (fun p ↦ g p = f),
            ∏ v ∈ W, (match f v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_congr rfl hterm,
        ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hsigma, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hfout, hfM⟩ := mem_assignFiber_iff.mp hf
    have hcard_fib :
        ((W.sigma (fun v₀ ↦ assignFiber (V := V) (W.erase v₀) M')).filter
            (fun p ↦ g p = f)).card = M' β₀ + 1 := by
      have hbij : ((W.sigma (fun v₀ ↦ assignFiber (V := V) (W.erase v₀) M')).filter
            (fun p ↦ g p = f)).card =
          (W.filter fun v₀ ↦ f v₀ = some β₀).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · rintro ⟨v₀, f'⟩ hp
          obtain ⟨hp_sig, hgp⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨(Finset.mem_sigma.mp hp_sig).1, ?_⟩
          rw [← hgp]; exact Function.update_self v₀ (some β₀) f'
        · rintro ⟨v₁, f₁⟩ h₁ ⟨v₂, f₂⟩ h₂ (rfl : v₁ = v₂)
          obtain ⟨hs₁, hg₁⟩ := Finset.mem_filter.mp h₁
          obtain ⟨hs₂, hg₂⟩ := Finset.mem_filter.mp h₂
          have h1n : f₁ v₁ = none :=
            (mem_assignFiber_iff.mp (Finset.mem_sigma.mp hs₁).2).1 v₁ (Finset.notMem_erase _ _)
          have h2n : f₂ v₁ = none :=
            (mem_assignFiber_iff.mp (Finset.mem_sigma.mp hs₂).2).1 v₁ (Finset.notMem_erase _ _)
          congr 1; funext v
          by_cases hv : v = v₁
          · subst hv; exact h1n.trans h2n.symm
          · have e1 := congrFun hg₁ v; have e2 := congrFun hg₂ v
            simp only [g, Function.update_of_ne hv] at e1 e2
            exact e1.trans e2.symm
        · intro v₀ hv₀
          obtain ⟨hv₀W, hfv₀⟩ := Finset.mem_filter.mp hv₀
          let f' := Function.update f v₀ none
          have hf'm : f' ∈ assignFiber (V := V) (W.erase v₀) M' := by
            refine mem_assignFiber_iff.mpr ⟨fun v hv ↦ ?_, ?_⟩
            · by_cases h : v = v₀
              · subst h; exact Function.update_self v _ _
              · dsimp only [f']
                rw [Function.update_of_ne h]
                exact hfout v fun hvW ↦ hv (Finset.mem_erase.mpr ⟨h, hvW⟩)
            · have heq : Function.update f' v₀ (some β₀) = f := by
                funext v
                by_cases h : v = v₀
                · subst h; rw [Function.update_self, hfv₀]
                · rw [Function.update_of_ne h]
                  dsimp only [f']
                  rw [Function.update_of_ne h]
              have hup := forestOfAssign_update_of_none (Function.update_self v₀ none f) β₀
              rw [heq, hfM, hM_eq] at hup
              exact (add_right_cancel hup).symm
          refine ⟨⟨v₀, f'⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_sigma.mpr ⟨hv₀W, hf'm⟩, ?_⟩, rfl⟩
          funext v
          by_cases h : v = v₀
          · subst h; dsimp only [g]; rw [Function.update_self, hfv₀]
          · simp [g, f', Function.update_of_ne h]
      have hW_eq : (W.filter fun v₀ ↦ f v₀ = some β₀) =
          Finset.univ.filter fun v₀ ↦ f v₀ = some β₀ := by
        ext v₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hfv₀
        by_contra hnot
        rw [hfout v₀ hnot] at hfv₀; simp at hfv₀
      rw [hbij, hW_eq, ← forestOfAssign_apply, hfM, hM_eq, Finsupp.add_apply,
        Finsupp.single_eq_same]
    rw [Finset.sum_const, hcard_fib, Nat.cast_smul_eq_nsmul ℝ]

private noncomputable def bareOptUniverse (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (n : ℕ) :
    Finset (Option MultiIndex) :=
  insert none (((Finset.range (n + 1)).biUnion (negDegMultiIndexOfSizeForRule d ℓ S)).image some)

private def bareOptNorm : Option MultiIndex → ℕ :=
  Option.elim' 1 (fun δ ↦ multiNorm δ.1)

private noncomputable def bareTerm {V : Type*} (arity : V → ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (v : V) : Option MultiIndex → MvPolynomial ℕ ℝ
  | none => MvPolynomial.X (arity v)
  | some δ => (χ (MvPolynomial.X δ) / (symmFactorM δ : ℝ)) •
      derivD^[arity v] (MvPolynomial.monomial δ.1 1)

private noncomputable def bareAssignSet {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (n : ℕ) : Finset (V → Option MultiIndex) :=
  (Fintype.piFinset fun _ : V ↦ bareOptUniverse d ℓ S n).filter fun f ↦
    ∑ v : V, bareOptNorm (f v) = n

private theorem prod_univ_sum_piFinset {V κ R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (t : V → Finset κ) (f : V → κ → R) :
    (∏ v : V, ∑ o ∈ t v, f v o) =
      ∑ g ∈ Fintype.piFinset t, ∏ v : V, f v (g v) := by
  classical
  simp_rw [← Finset.sum_coe_sort (t _)]
  rw [Fintype.prod_sum]
  refine Finset.sum_bij (fun g _ v ↦ (g v).1)
    (fun g _ ↦ Fintype.mem_piFinset.mpr fun v ↦ (g v).2)
    (fun _ _ _ _ heq ↦ funext fun v ↦ Subtype.ext (congrFun heq v))
    (fun g hg ↦ ⟨fun v ↦ ⟨g v, (Fintype.mem_piFinset.mp hg) v⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private theorem bareAdjX_prod_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ)
    (arity : V → ℕ) (n : ℕ) :
    PowerSeries.coeff n (∏ v : V, bareAdjX d ℓ S χ (arity v)) =
      ∑ f ∈ bareAssignSet (V := V) d ℓ S n, ∏ v : V, bareTerm arity χ v (f v) := by
  classical
  have hcoeff : ∀ (v : V) {m : ℕ}, m ≤ n →
      PowerSeries.coeff m (bareAdjX d ℓ S χ (arity v)) =
        ∑ o ∈ bareOptUniverse d ℓ S n,
          if bareOptNorm o = m then bareTerm arity χ v o else 0 := fun v m hm ↦ by
    rw [bareOptUniverse, Finset.sum_insert (by simp)]
    have himg : (∑ o ∈ ((Finset.range (n + 1)).biUnion
          (negDegMultiIndexOfSizeForRule d ℓ S)).image some,
        if bareOptNorm o = m then bareTerm arity χ v o else 0) =
      ∑ δ ∈ (Finset.range (n + 1)).biUnion (negDegMultiIndexOfSizeForRule d ℓ S),
        if multiNorm δ.1 = m then bareTerm arity χ v (some δ) else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; rfl
    rw [himg]
    by_cases hm1 : m = 1
    · subst hm1
      simp only [bareOptNorm, Option.elim'_none, ↓reduceIte, bareAdjX, PowerSeries.coeff_mk,
        bareTerm]
      rw [Finset.sum_eq_zero fun δ _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := δ.two_le_multiNorm; omega, add_zero]
    · simp only [bareOptNorm, Option.elim'_none, Ne.symm hm1, hm1, ↓reduceIte, zero_add, bareAdjX,
        PowerSeries.coeff_mk, bareTerm]
      refine Finset.sum_subset_zero_on_sdiff
        (fun δ hδ ↦ Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hδ⟩)
        (fun δ hδ ↦ ite_eq_right_iff.mpr fun hnorm ↦ by
          obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hδ
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hmem
          have hr_eq : r = m := (mem_negDegMultiIndexOfSizeForRule.mp hr).2.1.symm.trans hnorm
          exact absurd (hr_eq ▸ hr) hnot)
        (fun δ hδ ↦ (ite_eq_left_iff.mpr fun h ↦
          absurd (mem_negDegMultiIndexOfSizeForRule.mp hδ).2.1 h).symm)
  rw [PowerSeries.coeff_prod]
  have h1 : ∀ l ∈ Finset.univ.finsuppAntidiag n,
      (∏ v : V, PowerSeries.coeff (l v) (bareAdjX d ℓ S χ (arity v))) =
        ∑ f ∈ Fintype.piFinset (fun _ : V ↦ bareOptUniverse d ℓ S n),
          ∏ v : V, if bareOptNorm (f v) = l v then bareTerm arity χ v (f v) else 0 :=
    fun l hl ↦ by
      have hl_le : ∀ v : V, l v ≤ n := fun v ↦ by
        rw [← (Finset.mem_finsuppAntidiag.mp hl).1]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      rw [Finset.prod_congr rfl fun v _ ↦ hcoeff v (hl_le v), prod_univ_sum_piFinset]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ f ∈ Fintype.piFinset (fun _ : V ↦ bareOptUniverse d ℓ S n),
      (∑ l ∈ Finset.univ.finsuppAntidiag n,
        ∏ v : V, if bareOptNorm (f v) = l v then bareTerm arity χ v (f v) else 0) =
      if ∑ v : V, bareOptNorm (f v) = n then ∏ v : V, bareTerm arity χ v (f v) else 0 := by
    intro f _
    let l₀ : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v ↦ bareOptNorm (f v)
    have hprod_ite : ∀ l : V →₀ ℕ,
        (∏ v : V, if bareOptNorm (f v) = l v then bareTerm arity χ v (f v) else 0) =
          if l₀ = l then ∏ v : V, bareTerm arity χ v (f v) else 0 := fun l ↦ by
      by_cases heq : l₀ = l
      · subst heq; simp [l₀]
      · have hne : ∃ v : V, bareOptNorm (f v) ≠ l v := by
          by_contra hall; push Not at hall; apply heq; ext v; exact hall v
        obtain ⟨v, hv⟩ := hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_iff.mpr fun h ↦ absurd h hv)
    rw [Finset.sum_congr rfl fun l _ ↦ hprod_ite l, Finset.sum_ite_eq]
    simp [Finset.mem_finsuppAntidiag, l₀]
  rw [Finset.sum_congr rfl h2, bareAssignSet, Finset.sum_filter]

private theorem sum_optNorm_eq_of_forestOfAssign {V : Type*} [Fintype V] {θ : MultiIndex}
    (hcardV : Fintype.card V = multiNorm θ.1) {f : V → Option MultiIndex} {M : MultiIndexForest}
    (hfm : forestOfAssign f = M) :
    (∑ v : V, bareOptNorm (f v)) + forestCard M = forestMultiNorm M + multiNorm θ.1 := by
  have h1 : ∑ v : V, bareOptNorm (f v) =
      (∑ v : V, match f v with | none => 0 | some δ => multiNorm δ.1) +
        (∑ v : V, match f v with | none => 1 | some _ => 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by cases f v <;> simp [bareOptNorm]
  have h2 : (∑ v : V, match f v with | none => 0 | some δ => multiNorm δ.1) =
      forestMultiNorm M := by rw [← hfm, forestMultiNorm_def, forestOfAssign_sum_eq]
  have h3 : (∑ v : V, match f v with | none => (1 : ℕ) | some _ => 0) +
      forestCard M = multiNorm θ.1 := by
    rw [← hfm, forestCard_def]
    have hfc : (forestOfAssign f).sum (fun _ c ↦ c) = (forestOfAssign f).sum (fun _ c ↦ c * 1) := by
      simp [Finsupp.sum]
    rw [hfc, forestOfAssign_sum_eq, ← hcardV, ← Finset.card_univ, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by cases f v <;> simp
  omega

private theorem bareAdjX_fiber_projRule {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {ℓ : ℝ} {S : Finset ℕ} (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ)
    {θ : MultiIndex} (hθ : IsRuleMultiIndex (S : Set ℕ) θ.1)
    (arity : V → ℕ) (hθ_sum : θ.1 = rawOfFinset arity Finset.univ)
    (hcardV : Fintype.card V = multiNorm θ.1) (n : ℕ)
    {M : MultiIndexForest} (hM : M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n) :
    projRuleRaw (S : Set ℕ)
        (∑ f ∈ (bareAssignSet (V := V) d ℓ S n).filter fun f ↦ forestOfAssign f = M,
          ∏ v : V, bareTerm arity χ v (f v)) =
      (if forestMultiNorm M + multiNorm θ.1 = n + forestCard M then
        (χ (forestMonomialM M) / (forestSymmFactorM M : ℝ)) •
          barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1
      else 0) := by
  classical
  obtain ⟨_, hMdeg, hMbd⟩ := mem_negDegForestBound.mp hM
  by_cases hnorm_M : forestMultiNorm M + multiNorm θ.1 = n + forestCard M
  · simp only [hnorm_M, ↓reduceIte]
    have hbar_M : barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1 =
        projRuleRaw (S : Set ℕ) (simInsertMRaw M θ.1) := by
      rw [barSimInsertMRawRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
        barSimInsertMRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hMdeg h]
    rw [hbar_M]
    have hsim_fib := simInsertMRaw_eq_smul_sum_assignFiber arity (forestCard M) M rfl Finset.univ
    rw [← hθ_sum] at hsim_fib
    by_cases hM_edge_ok : ∀ δ ∈ M.support, multiEdgeSum δ.1 ≤ multiNorm δ.1 * S.sup id
    · have hfilt : ((bareAssignSet (V := V) d ℓ S n).filter fun f ↦ forestOfAssign f = M) =
          assignFiber (V := V) Finset.univ M := by
        ext f
        rw [Finset.mem_filter, mem_assignFiber_iff, bareAssignSet, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨fun ⟨_, hfm⟩ ↦ ⟨fun _ h ↦ absurd (Finset.mem_univ _) h, hfm⟩, fun ⟨_, hfm⟩ ↦ ?_⟩
        have hsum_eq := sum_optNorm_eq_of_forestOfAssign (θ := θ) hcardV hfm
        refine ⟨⟨fun v ↦ ?_, by omega⟩, hfm⟩
        cases hfv : f v with
        | none => exact Finset.mem_insert_self _ _
        | some δ =>
          have hδM : δ ∈ M.support := hfm ▸ mem_support_forestOfAssign_iff.mpr ⟨v, hfv⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨δ, Finset.mem_biUnion.mpr
            ⟨multiNorm δ.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (hMbd δ hδM).1),
              mem_negDegMultiIndexOfSizeForRule.mpr
                ⟨(isNegDegMultiForestOrEmpty_iff d ℓ M).mp hMdeg δ hδM, rfl,
                  hM_edge_ok δ hδM⟩⟩, rfl⟩)
      have hscalar : ∀ f : V → Option MultiIndex, forestOfAssign f = M →
          (∏ v : V, bareTerm arity χ v (f v)) =
            (χ (forestMonomialM M) / ∏ δ ∈ M.support, (symmFactorM δ : ℝ) ^ (M δ)) •
              ∏ v : V, (match f v with
                | none => MvPolynomial.X (arity v)
                | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)) := fun f hfm ↦ by
        have hsplit : (∏ v : V, bareTerm arity χ v (f v)) =
            (∏ v : V, (match f v with
              | none => (1 : ℝ)
              | some δ => χ (MvPolynomial.X δ) / (symmFactorM δ : ℝ))) •
            ∏ v : V, (match f v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)) := by
          rw [← Finset.prod_smul]
          exact Finset.prod_congr rfl fun v _ ↦ by cases f v <;> simp [bareTerm]
        rw [hsplit]; congr 1
        have hdiv : (∏ v : V, (match f v with
              | none => (1 : ℝ)
              | some δ => χ (MvPolynomial.X δ) / (symmFactorM δ : ℝ))) =
            (∏ v : V, (match f v with | none => (1 : ℝ) | some δ => χ (MvPolynomial.X δ))) /
              ∏ v : V, (match f v with | none => (1 : ℝ) | some δ => (symmFactorM δ : ℝ)) := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun v _ ↦ by cases f v <;> simp
        rw [hdiv]
        have hnum := prod_forestOfAssign f (fun δ ↦ χ (MvPolynomial.X δ))
        have hden := prod_forestOfAssign f (fun δ ↦ (symmFactorM δ : ℝ))
        rw [hfm] at hnum hden
        rw [← algHom_forestMonomialM] at hnum
        rw [← hnum, ← hden]
      have h1 : (∏ δ ∈ M.support, (M δ).factorial : ℝ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (∏ δ ∈ M.support, (symmFactorM δ : ℝ) ^ (M δ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun δ _ ↦
          pow_ne_zero _ (Nat.cast_ne_zero.mpr (symmFactorM_pos δ).ne')
      have hsum_eq :
          (∑ f ∈ assignFiber (V := V) Finset.univ M,
            ∏ v : V, (match f v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1))) =
          ((∏ δ ∈ M.support, (M δ).factorial : ℝ)⁻¹) • simInsertMRaw M θ.1 := by
        rw [← hsim_fib, smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [hfilt, Finset.sum_congr rfl fun f hf ↦ hscalar f (mem_assignFiber_iff.mp hf).2,
        ← Finset.smul_sum, hsum_eq, smul_smul, projRuleRaw_smul, forestSymmFactorM_def]
      congr 1
      rw [Nat.cast_prod]; simp only [Nat.cast_mul, Nat.cast_pow, Finset.prod_mul_distrib]
      field_simp [h1, h2]
    · have hzero_lhs : ((bareAssignSet (V := V) d ℓ S n).filter fun f ↦
          forestOfAssign f = M) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun f hf ↦ hM_edge_ok fun δ hδ ↦ ?_
        rw [Finset.mem_filter, bareAssignSet, Finset.mem_filter, Fintype.mem_piFinset] at hf
        obtain ⟨v, hv⟩ := mem_support_forestOfAssign_iff.mp (hf.2 ▸ hδ)
        have hfv := hf.1.1 v
        rw [hv, bareOptUniverse] at hfv
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion, Option.some.injEq,
          reduceCtorEq, false_or] at hfv
        obtain ⟨δ', ⟨r, _, hδ'r⟩, rfl⟩ := hfv
        obtain ⟨_, hnorm, hedge⟩ := mem_negDegMultiIndexOfSizeForRule.mp hδ'r
        rwa [hnorm]
      push Not at hM_edge_ok
      obtain ⟨δ₀, hδ₀, hgt⟩ := hM_edge_ok
      have hzero_rhs : projRuleRaw (S : Set ℕ) (simInsertMRaw M θ.1) = 0 := by
        rw [← hsim_fib, projRuleRaw_smul, ← projRuleRawAlgHom_apply, map_sum]
        have hsum0 : (∑ f ∈ assignFiber (V := V) Finset.univ M,
            projRuleRawAlgHom (S : Set ℕ) (∏ v : V, (match f v with
              | none => MvPolynomial.X (arity v)
              | some δ => derivD^[arity v] (MvPolynomial.monomial δ.1 1)))) = 0 := by
          refine Finset.sum_eq_zero fun f hf ↦ ?_
          obtain ⟨v₀, hv₀⟩ := mem_support_forestOfAssign_iff.mp
            ((mem_assignFiber_iff.mp hf).2 ▸ hδ₀)
          rw [projRuleRawAlgHom_apply, projRuleRaw_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
          rw [hv₀]
          ext γ
          rw [coeff_projRuleRaw, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          split_ifs with hγR
          · by_contra hne
            obtain ⟨hN, hE⟩ := derivD_iterate_support_norm_edgeSum
              (MvPolynomial.mem_support_iff.mpr hne)
            have hle := multiEdgeSum_le_of_support_subset (isRuleMultiIndex_coe_finset_iff.mp hγR)
            have hmle : multiNorm γ * S.sup id ≤ multiNorm δ₀.1 * S.sup id :=
              Nat.mul_le_mul_right _ (le_of_eq hN)
            omega
          · rfl
        rw [hsum0, smul_zero]
      rw [hzero_lhs, Finset.sum_empty, ← projRuleRawAlgHom_apply, map_zero, hzero_rhs, smul_zero]
  · simp only [hnorm_M, ↓reduceIte]
    have hzero_lhs : ((bareAssignSet (V := V) d ℓ S n).filter fun f ↦
        forestOfAssign f = M) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun f hf ↦ hnorm_M ?_
      rw [Finset.mem_filter, bareAssignSet, Finset.mem_filter] at hf
      have hsum_eq := sum_optNorm_eq_of_forestOfAssign (θ := θ) hcardV hf.2
      have hsum_n := hf.1.2
      omega
    rw [hzero_lhs, Finset.sum_empty, ← projRuleRawAlgHom_apply, map_zero]

/-- Explicit forest-insertion expansion of `\hat{M}_\mathbf{M}^* z^\theta` (`L2915–2918`)
at every degree `n : ℕ` for `θ : MultiIndex` satisfying rule `S`. -/
theorem coeff_renormMHatAdj_eq_barSimInsert {d : ℕ} {ℓ : ℝ} {S : Finset ℕ}
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) {θ : MultiIndex}
    (hθ : IsRuleMultiIndex (S : Set ℕ) θ.1) (n : ℕ) :
    PowerSeries.coeff n (renormMHatAdj d ℓ S χ θ.1) =
      ∑ β ∈ multiIndexOfSizeWithRule S n,
        ∑ M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n,
          (χ (forestMonomialM M) *
            (rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) *
              (hatSymmFactorM θ : ℝ) /
              ((hatSymmFactorM β : ℝ) * (symmFactorM θ : ℝ) * (forestSymmFactorM M : ℝ)))) •
            MvPolynomial.monomial β.1 1 := by
  classical
  let V := Σ k : θ.1.support, Fin (θ.1 k)
  let arity : V → ℕ := fun v ↦ v.1.1
  have harity_mem : ∀ v : V, arity v ∈ S :=
    fun v ↦ (isRuleMultiIndex_iff (S : Set ℕ) θ.1).mp hθ v.1.1 v.1.2
  have hθ_sum : θ.1 = rawOfFinset arity Finset.univ := by
    ext k
    change θ.1 k = _
    rw [rawOfFinset_apply, Finset.card_filter]
    by_cases hk : k ∈ θ.1.support
    · rw [Fintype.sum_sigma, Fintype.sum_eq_single (⟨k, hk⟩ : θ.1.support)]
      · simp [arity]
      · intro r hr
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hr
    · rw [Finsupp.notMem_support_iff.mp hk]
      exact (Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ v.1.2) hk).symm
  have hcardV : Fintype.card V = multiNorm θ.1 := by
    have hn := congrArg multiNorm hθ_sum
    rw [rawOfFinset, multiNorm_sum] at hn
    simpa using hn.symm
  have hren_eq : renormMHatAdj d ℓ S χ θ.1 =
      ((hatSymmFactorM θ : ℝ) / (symmFactorM θ : ℝ)) •
        PowerSeries.mapAlgHom symmRatioAlg
          (PowerSeries.mapAlgHom (projRuleRawAlgHom (S : Set ℕ))
            (∏ v : V, bareAdjX d ℓ S χ (arity v))) := by
    have hV_prod : renormMHatAdj d ℓ S χ θ.1 = ∏ v : V, renormMHatAdjX d ℓ S χ (arity v) := by
      rw [renormMHatAdj_def, ← Finset.prod_coe_sort θ.1.support, Fintype.prod_sigma]
      simp [Finset.prod_const, arity]
    have hfac_prod : (∏ v : V, ((arity v).factorial : ℝ)⁻¹) =
        (hatSymmFactorM θ : ℝ) / (symmFactorM θ : ℝ) := by
      have hVfac : (∏ v : V, ((arity v).factorial : ℝ)) =
          ∏ k ∈ θ.1.support, (k.factorial : ℝ) ^ (θ.1 k) := by
        rw [← Finset.prod_coe_sort θ.1.support, Fintype.prod_sigma]
        simp [Finset.prod_const, arity]
      rw [Finset.prod_inv_distrib, hVfac, ← symmFactorM_div_hat, inv_div]
    rw [hV_prod]
    simp_rw [renormMHatAdjX_eq_mapAlgHom χ (harity_mem _)]
    rw [Finset.prod_smul, map_prod, map_prod, hfac_prod]
  have hmaps : ∀ f ∈ bareAssignSet (V := V) d ℓ S n,
      forestOfAssign f ∈ negDegForestBound d ℓ S (multiNorm θ.1) n := by
    intro f hf
    rw [bareAssignSet, Finset.mem_filter, Fintype.mem_piFinset] at hf
    have hfc : forestCard (forestOfAssign f) = (forestOfAssign f).sum (fun _ c ↦ c * 1) := by
      simp [forestCard_def, Finsupp.sum]
    refine mem_negDegForestBound.mpr ⟨?_, (isNegDegMultiForestOrEmpty_iff d ℓ _).mpr ?_, ?_⟩
    · rw [hfc, forestOfAssign_sum_eq, ← hcardV, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v _ ↦ by cases f v <;> simp
    · intro δ hδ
      obtain ⟨v, hv⟩ := mem_support_forestOfAssign_iff.mp hδ
      have hfv := hf.1 v
      rw [hv, bareOptUniverse] at hfv
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion, Option.some.injEq,
        reduceCtorEq, false_or] at hfv
      obtain ⟨δ', ⟨r, _, hδ'r⟩, rfl⟩ := hfv
      exact (mem_negDegMultiIndexOfSizeForRule.mp hδ'r).1
    · intro δ hδ
      obtain ⟨v, hv⟩ := mem_support_forestOfAssign_iff.mp hδ
      have hfv := hf.1 v
      rw [hv, bareOptUniverse] at hfv
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion, Option.some.injEq,
        reduceCtorEq, false_or] at hfv
      obtain ⟨δ', ⟨r, hr, hδ'r⟩, rfl⟩ := hfv
      obtain ⟨_, hnorm, hedge⟩ := mem_negDegMultiIndexOfSizeForRule.mp hδ'r
      have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact ⟨hnorm ▸ hrle, le_trans hedge (Nat.mul_le_mul_right _ hrle)⟩
  rw [hren_eq, PowerSeries.coeff_smul, coeff_mapAlgHom, coeff_mapAlgHom, bareAdjX_prod_coeff,
    ← Finset.sum_fiberwise_of_maps_to (g := forestOfAssign)
      (t := negDegForestBound d ℓ S (multiNorm θ.1) n) hmaps,
    map_sum]
  simp_rw [projRuleRawAlgHom_apply]
  rw [Finset.sum_congr rfl fun M hM ↦
    bareAdjX_fiber_projRule χ hθ arity hθ_sum hcardV n hM]
  rw [map_sum, Finset.smul_sum]
  ext γ
  simp_rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  by_cases hnorm_M : forestMultiNorm M + multiNorm θ.1 = n + forestCard M
  · simp only [hnorm_M, ↓reduceIte, map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      coeff_symmRatioAlg]
    have hterm_β : ∀ β ∈ multiIndexOfSizeWithRule S n,
        (χ (forestMonomialM M) *
            (rawInnerM (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1)
                (MvPolynomial.monomial β.1 1) * (hatSymmFactorM θ : ℝ) /
              ((hatSymmFactorM β : ℝ) * (symmFactorM θ : ℝ) *
                (forestSymmFactorM M : ℝ)))) *
          (MvPolynomial.monomial β.1 (1 : ℝ)).coeff γ =
        if β.1 = γ then
          ((hatSymmFactorM θ : ℝ) / (symmFactorM θ : ℝ)) *
            ((χ (forestMonomialM M) / (forestSymmFactorM M : ℝ)) *
              ((barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1).coeff γ *
                ((rawSymmFactorM γ : ℝ) / (rawHatSymmFactorM γ : ℝ))))
        else 0 := fun β _ ↦ by
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hEq
      · subst hEq
        simp only [mul_one, rawInnerM_monomial_right, symmFactorM_def, hatSymmFactorM_def]
        field_simp [Nat.cast_ne_zero.mpr (symmFactorM_pos θ).ne',
          Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne',
          Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos β.1).ne']
      · simp
    rw [Finset.sum_congr rfl hterm_β]
    by_cases hγ : ∃ β ∈ multiIndexOfSizeWithRule S n, β.1 = γ
    · obtain ⟨β, hβ, rfl⟩ := hγ
      rw [Finset.sum_eq_single β
        (fun β' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne)
        (fun hnot ↦ absurd hβ hnot)]
      simp
    · rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨β, hβ, heq⟩ hγ]
      by_cases hcoeff : (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1).coeff γ = 0
      · simp [hcoeff]
      · exfalso
        have hMdeg := (mem_negDegForestBound.mp hM).2.1
        rw [barSimInsertMRawRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h,
          coeff_projRuleRaw] at hcoeff
        split_ifs at hcoeff with hγR
        · rw [barSimInsertMRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hMdeg h] at hcoeff
          have hsupp := MvPolynomial.mem_support_iff.mpr hcoeff
          have hpop := isPopulatedMultiIndex_of_mem_support_simInsertMRaw hsupp
          have hinv := simInsertMRaw_support_invariants hsupp
          exact hγ ⟨⟨γ, hpop⟩, mem_multiIndexOfSizeWithRule.mpr
            ⟨by dsimp; omega, isRuleMultiIndex_coe_finset_iff.mp hγR⟩, rfl⟩
        · exact hcoeff rfl
  · simp only [hnorm_M, ↓reduceIte, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      smul_zero]
    symm
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with hEq
    · have hβnorm := (mem_multiIndexOfSizeWithRule.mp hβ).1
      have hMdeg := (mem_negDegForestBound.mp hM).2.1
      have h0 : (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1).coeff β.1 = 0 := by
        rw [barSimInsertMRawRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h, coeff_projRuleRaw]
        split_ifs with hβR
        · rw [barSimInsertMRaw_def, ite_eq_left_iff.mpr fun h ↦ absurd hMdeg h]
          by_contra hne
          have hinv := simInsertMRaw_support_invariants (MvPolynomial.mem_support_iff.mpr hne)
          omega
        · rfl
      rw [rawInnerM_monomial_right, h0]; simp
    · simp

/-- Evaluation of `\hat{M}_\mathbf{M}^* z_k` under `\Upsilon^\alpha` yields
`-\alpha_k T - \gamma_k(T)` (`L2935`). -/
theorem aeval_renormMHatAdjX (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    PowerSeries.mapAlgHom (MvPolynomial.aeval fun j : ℕ ↦ -α j) (renormMHatAdjX d ℓ S χ k) =
      -renormCouplingSeries d ℓ S χ α k := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_mapAlgHom, map_neg]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; simp
  · rw [coeff_renormMHatAdjX_one, coeff_renormCouplingSeries_one, MvPolynomial.aeval_X]
  · rw [coeff_renormMHatAdjX_of_ne_one d ℓ S χ k (by omega),
      coeff_renormCouplingSeries_of_two_le d ℓ S χ α k hn2, gammaCoeffAt_def, neg_neg, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [map_smul, smul_eq_mul, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
      RingHom.id_apply, one_mul, Finsupp.prod, upsilonRaw_def]

/-- Evaluation of `\hat{M}_\mathbf{M}^* z^\theta` under `\Upsilon^\alpha` yields
`\Upsilon^{\alpha + \gamma}(z^\theta)` (`L2931`). -/
theorem aeval_renormMHatAdj (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (θ : RawMultiIndex) :
    PowerSeries.mapAlgHom (MvPolynomial.aeval fun j : ℕ ↦ -α j) (renormMHatAdj d ℓ S χ θ) =
      upsilonSeries (renormCouplingSeries d ℓ S χ α) θ := by
  rw [renormMHatAdj_def, map_prod, upsilonSeries_def]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, aeval_renormMHatAdjX]

end

end Papers.arxiv_2501_08151
