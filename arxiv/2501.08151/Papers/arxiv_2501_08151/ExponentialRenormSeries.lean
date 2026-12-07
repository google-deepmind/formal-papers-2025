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

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2501_08151.CumulantExpansion
public import Papers.arxiv_2501_08151.Renormalisation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Counterterm Formal Power Series and Rule Projections (`prop:exponential`)

Formalizes the structural symmetry-factor ratios, rule-projection algebra homomorphism, bounded
negative-degree multi-index/forest finsets, and formal counterterm and shifted-coupling power
series `\gamma_k(T)` and `\Upsilon^{\alpha + \gamma}` used in Theorem `prop:exponential` of
Yvain Bruned and Yingtong Hou, *Renormalising Feynman diagrams with multi-indices*
(`arXiv:2501.08151v3`, `multi_indices_QFT.tex`, `L2845–2939`) under standard Lean axioms.

## Source correspondence

- Structural symmetry factors, rule projections, and counterterm series `\gamma_k(T)`
  (`multi_indices_QFT.tex`, `prop:exponential`, `L2845–2939`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators

public section

/-! ### 1. Structural Symmetry-Factor, Rule, and Finset Lemmas -/

/-- Multiplicative ratio `S_\mathbf{M}(z^\beta) / \hat{S}_\mathbf{M}(z^\beta)` (`L2919`). -/
theorem rawSymmFactorM_div_hat (β : RawMultiIndex) :
    (rawSymmFactorM β : ℝ) / (rawHatSymmFactorM β : ℝ) =
      ∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k) := by
  have hmul : (rawSymmFactorM β : ℝ) =
      (rawHatSymmFactorM β : ℝ) * ∏ k ∈ β.support, (k.factorial : ℝ) ^ (β k) := by
    exact_mod_cast rawSymmFactorM_eq_hat_mul β
  rw [hmul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos β).ne')]

/-- Populated multi-index ratio `S_\mathbf{M}(z^\beta) / \hat{S}_\mathbf{M}(z^\beta)`. -/
theorem symmFactorM_div_hat (β : MultiIndex) :
    (symmFactorM β : ℝ) / (hatSymmFactorM β : ℝ) =
      ∏ k ∈ β.1.support, (k.factorial : ℝ) ^ (β.1 k) := by
  rw [symmFactorM_def, hatSymmFactorM_def]
  exact rawSymmFactorM_div_hat β.1

/-- The zero multi-index satisfies any rule. -/
theorem isRuleMultiIndex_zero (R : Set ℕ) : IsRuleMultiIndex R 0 := by simp

/-- Rule membership of a single-arity monomial. -/
theorem isRuleMultiIndex_single_iff (R : Set ℕ) (k c : ℕ) :
    IsRuleMultiIndex R (Finsupp.single k c) ↔ c = 0 ∨ k ∈ R := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · simp [Finsupp.support_single, hc]

/-- Rule factorization across sums of raw multi-indices. -/
theorem isRuleMultiIndex_add_iff (R : Set ℕ) (a b : RawMultiIndex) :
    IsRuleMultiIndex R (a + b) ↔ IsRuleMultiIndex R a ∧ IsRuleMultiIndex R b := by
  simp only [isRuleMultiIndex_iff, Finsupp.mem_support_iff, Finsupp.add_apply, ne_eq,
    Nat.add_eq_zero_iff, not_and_or]
  exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), fun k hk ↦ h k (Or.inr hk)⟩,
    fun ⟨ha, hb⟩ k hk ↦ hk.elim (ha k) (hb k)⟩

/-- Finite sums preserve rule membership. -/
theorem isRuleMultiIndex_sum {ι : Type*} (R : Set ℕ) (s : Finset ι) (f : ι → RawMultiIndex)
    (hf : ∀ i ∈ s, IsRuleMultiIndex R (f i)) :
    IsRuleMultiIndex R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, isRuleMultiIndex_add_iff]
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Monotonicity of rule membership under pointwise `≤`. -/
theorem isRuleMultiIndex_mono {R : Set ℕ} {a b : RawMultiIndex} (hle : a ≤ b)
    (hb : IsRuleMultiIndex R b) : IsRuleMultiIndex R a := by
  rw [← add_tsub_cancel_of_le hle, isRuleMultiIndex_add_iff] at hb
  exact hb.1

/-- For a finite arity set `S`, `IsRuleMultiIndex (S : Set ℕ) β` is support inclusion. -/
theorem isRuleMultiIndex_coe_finset_iff {S : Finset ℕ} {β : RawMultiIndex} :
    IsRuleMultiIndex (S : Set ℕ) β ↔ β.support ⊆ S := by
  rw [isRuleMultiIndex_iff]; rfl

/-- Total half-edge bound `multiEdgeSum β ≤ multiNorm β * S.sup id` for `β.support ⊆ S`. -/
theorem multiEdgeSum_le_of_support_subset {S : Finset ℕ} {β : RawMultiIndex}
    (hsub : β.support ⊆ S) :
    multiEdgeSum β ≤ multiNorm β * S.sup id := by
  calc
    multiEdgeSum β = ∑ k ∈ β.support, k * β k := by rw [multiEdgeSum_def, Finsupp.sum]
    _ ≤ ∑ k ∈ β.support, S.sup id * β k :=
      Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ (Finset.le_sup (f := id) (hsub hk))
    _ = S.sup id * multiNorm β := by rw [← Finset.mul_sum, multiNorm_def, Finsupp.sum]
    _ = multiNorm β * S.sup id := mul_comm _ _

/-- Algebra-homomorphism presentation of the rule projection `projRuleRaw R`. -/
noncomputable def projRuleRawAlgHom (R : Set ℕ) :
    MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ :=
  MvPolynomial.aeval fun k ↦ by
    classical exact if k ∈ R then MvPolynomial.X k else 0

/-- Unfolding lemma for `projRuleRawAlgHom`. -/
theorem projRuleRawAlgHom_def (R : Set ℕ) :
    projRuleRawAlgHom R = MvPolynomial.aeval fun k ↦ by
      classical exact if k ∈ R then MvPolynomial.X k else 0 := by rfl

@[simp]
theorem projRuleRawAlgHom_X (R : Set ℕ) (k : ℕ) :
    projRuleRawAlgHom R (MvPolynomial.X k) = by
      classical exact if k ∈ R then MvPolynomial.X k else 0 := by
  simp [projRuleRawAlgHom]

private theorem projRuleRawAlgHom_monomial (R : Set ℕ) (γ : RawMultiIndex) :
    projRuleRawAlgHom R (MvPolynomial.monomial γ (1 : ℝ)) =
      by classical exact if IsRuleMultiIndex R γ then MvPolynomial.monomial γ 1 else 0 := by
  classical
  rw [projRuleRawAlgHom_def, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  split_ifs with hR
  · conv_rhs => rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_congr rfl fun k hk ↦
      by rw [ite_eq_left_iff.mpr fun h ↦ absurd ((isRuleMultiIndex_iff R γ).mp hR k hk) h]
  · obtain ⟨k, hk⟩ := not_forall.mp ((isRuleMultiIndex_iff R γ).not.mp hR)
    rw [not_imp] at hk
    exact Finset.prod_eq_zero hk.1 (by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk.2,
        zero_pow (Finsupp.mem_support_iff.mp hk.1)])

/-- `projRuleRawAlgHom R` coincides pointwise with `projRuleRaw R`. -/
theorem projRuleRawAlgHom_apply (R : Set ℕ) (p : MvPolynomial ℕ ℝ) :
    projRuleRawAlgHom R p = projRuleRaw R p := by
  classical
  ext β
  rw [coeff_projRuleRaw]
  conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ p.support,
      (projRuleRawAlgHom R (MvPolynomial.monomial γ (p.coeff γ))).coeff β =
        if γ = β then (if IsRuleMultiIndex R β then p.coeff β else 0) else 0 := fun γ _ ↦ by
    have hsm : MvPolynomial.monomial γ (p.coeff γ) =
        p.coeff γ • MvPolynomial.monomial γ (1 : ℝ) := by simp [MvPolynomial.smul_monomial]
    rw [hsm, map_smul, projRuleRawAlgHom_monomial]
    by_cases hγ : γ = β
    · subst hγ
      by_cases hR : IsRuleMultiIndex R γ <;> simp only [hR, ↓reduceIte] <;> simp
    · split_ifs <;> simp [MvPolynomial.coeff_monomial, hγ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem hR
  · rfl
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · rfl

/-- `projRuleRaw R` acts multiplicatively on raw polynomials. -/
theorem projRuleRaw_mul (R : Set ℕ) (p q : MvPolynomial ℕ ℝ) :
    projRuleRaw R (p * q) = projRuleRaw R p * projRuleRaw R q := by
  rw [← projRuleRawAlgHom_apply, map_mul, projRuleRawAlgHom_apply, projRuleRawAlgHom_apply]

/-- `projRuleRaw R` commutes with finite products. -/
theorem projRuleRaw_prod {ι : Type*} (R : Set ℕ) (s : Finset ι) (f : ι → MvPolynomial ℕ ℝ) :
    projRuleRaw R (∏ i ∈ s, f i) = ∏ i ∈ s, projRuleRaw R (f i) := by
  simp_rw [← projRuleRawAlgHom_apply, map_prod]

/-- `projRuleRaw R` commutes with scalar multiplication. -/
theorem projRuleRaw_smul (R : Set ℕ) (c : ℝ) (p : MvPolynomial ℕ ℝ) :
    projRuleRaw R (c • p) = c • projRuleRaw R p := by
  rw [← projRuleRawAlgHom_apply, map_smul, projRuleRawAlgHom_apply]

/-- `projRuleRaw R` on a monomial. -/
theorem projRuleRaw_monomial (R : Set ℕ) (γ : RawMultiIndex) (a : ℝ) :
    projRuleRaw R (MvPolynomial.monomial γ a) = by
      classical exact if IsRuleMultiIndex R γ then MvPolynomial.monomial γ a else 0 := by
  classical
  have hsm : MvPolynomial.monomial γ a = a • MvPolynomial.monomial γ (1 : ℝ) := by
    simp [MvPolynomial.smul_monomial]
  rw [← projRuleRawAlgHom_apply, hsm, map_smul, projRuleRawAlgHom_monomial]
  split_ifs <;> simp [MvPolynomial.smul_monomial]

/-- Algebra homomorphism scaling `z_k \mapsto k! z_k`, multiplying monomials `z^\beta` by
`S_\mathbf{M}(z^\beta) / \hat{S}_\mathbf{M}(z^\beta)`. -/
noncomputable def symmRatioAlg : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ :=
  MvPolynomial.aeval fun k ↦ (k.factorial : ℝ) • MvPolynomial.X k

/-- Unfolding lemma for `symmRatioAlg`. -/
theorem symmRatioAlg_def :
    symmRatioAlg = MvPolynomial.aeval fun k ↦ (k.factorial : ℝ) • MvPolynomial.X k := by rfl

@[simp]
theorem symmRatioAlg_X (k : ℕ) :
    symmRatioAlg (MvPolynomial.X k) = (k.factorial : ℝ) • MvPolynomial.X k := by
  simp [symmRatioAlg]

/-- Action of `symmRatioAlg` on any monomial. -/
theorem symmRatioAlg_monomial (γ : RawMultiIndex) (a : ℝ) :
    symmRatioAlg (MvPolynomial.monomial γ a) =
      (a * ((rawSymmFactorM γ : ℝ) / (rawHatSymmFactorM γ : ℝ))) •
        MvPolynomial.monomial γ 1 := by
  have hsm : MvPolynomial.monomial γ a = a • MvPolynomial.monomial γ (1 : ℝ) := by
    simp [MvPolynomial.smul_monomial]
  rw [hsm, map_smul, symmRatioAlg_def, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  have hprod : (∏ k ∈ γ.support, ((k.factorial : ℝ) • (MvPolynomial.X k : MvPolynomial ℕ ℝ)) ^
        γ k) =
      (∏ k ∈ γ.support, (k.factorial : ℝ) ^ γ k) • MvPolynomial.monomial γ (1 : ℝ) := by
    simp_rw [Algebra.smul_def, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      ← Algebra.smul_def]
    congr 1; rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  rw [hprod, smul_smul, rawSymmFactorM_div_hat]

/-- Coefficients of `symmRatioAlg p`. -/
theorem coeff_symmRatioAlg (p : MvPolynomial ℕ ℝ) (β : RawMultiIndex) :
    (symmRatioAlg p).coeff β =
      p.coeff β * ((rawSymmFactorM β : ℝ) / (rawHatSymmFactorM β : ℝ)) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ γ ∈ p.support,
      (symmRatioAlg (MvPolynomial.monomial γ (p.coeff γ))).coeff β =
        if γ = β then
          p.coeff β * ((rawSymmFactorM β : ℝ) / (rawHatSymmFactorM β : ℝ))
        else 0 := fun γ _ ↦ by
    rw [symmRatioAlg_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]

/-- Finite set of negative-degree populated multi-indices with bounded norm `≤ N` and bounded
total half-edge count `≤ E`. -/
noncomputable def negDegBounded (d : ℕ) (ℓ : ℝ) (N E : ℕ) : Finset MultiIndex := by
  classical exact (finite_multiIndex_le N E).toFinset.filter (IsNegDegMultiIndex d ℓ)

/-- Unfolding lemma for `negDegBounded`. -/
theorem negDegBounded_def (d : ℕ) (ℓ : ℝ) (N E : ℕ) :
    negDegBounded d ℓ N E = by
      classical exact (finite_multiIndex_le N E).toFinset.filter (IsNegDegMultiIndex d ℓ) := by
  rfl

@[simp]
theorem mem_negDegBounded {d : ℕ} {ℓ : ℝ} {N E : ℕ} {δ : MultiIndex} :
    δ ∈ negDegBounded d ℓ N E ↔
      IsNegDegMultiIndex d ℓ δ ∧ multiNorm δ.1 ≤ N ∧ multiEdgeSum δ.1 ≤ E := by
  classical
  simp only [negDegBounded, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  tauto

/-- Finite set of negative-degree populated multi-indices of exact norm `n` that can map into
rule-`S` monomials under `D^k`. -/
noncomputable def negDegMultiIndexOfSizeForRule (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (n : ℕ) :
    Finset MultiIndex :=
  (negDegBounded d ℓ n (n * S.sup id)).filter fun δ ↦ multiNorm δ.1 = n

/-- Unfolding lemma for `negDegMultiIndexOfSizeForRule`. -/
theorem negDegMultiIndexOfSizeForRule_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (n : ℕ) :
    negDegMultiIndexOfSizeForRule d ℓ S n =
      (negDegBounded d ℓ n (n * S.sup id)).filter fun δ ↦ multiNorm δ.1 = n := by rfl

@[simp]
theorem mem_negDegMultiIndexOfSizeForRule {d : ℕ} {ℓ : ℝ} {S : Finset ℕ} {n : ℕ}
    {δ : MultiIndex} :
    δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n ↔
      IsNegDegMultiIndex d ℓ δ ∧ multiNorm δ.1 = n ∧ multiEdgeSum δ.1 ≤ n * S.sup id := by
  simp only [negDegMultiIndexOfSizeForRule, Finset.mem_filter, mem_negDegBounded]
  exact ⟨fun ⟨⟨hdeg, _, hedge⟩, hnorm⟩ ↦ ⟨hdeg, hnorm, hedge⟩,
    fun ⟨hdeg, hnorm, hedge⟩ ↦ ⟨⟨hdeg, le_of_eq hnorm, hedge⟩, hnorm⟩⟩

@[simp]
theorem negDegMultiIndexOfSizeForRule_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) :
    negDegMultiIndexOfSizeForRule d ℓ S 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun δ hδ ↦ by
    have := (mem_negDegMultiIndexOfSizeForRule.mp hδ).2.1
    have := δ.two_le_multiNorm; omega

@[simp]
theorem negDegMultiIndexOfSizeForRule_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) :
    negDegMultiIndexOfSizeForRule d ℓ S 1 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun δ hδ ↦ by
    have := (mem_negDegMultiIndexOfSizeForRule.mp hδ).2.1
    have := δ.two_le_multiNorm; omega

/-- Negative-degree multi-index `δ` whose `D^k z^\delta` hits `γ ∈ rawMultiIndexOfSizeWithRule S n`
belongs to `negDegMultiIndexOfSizeForRule d ℓ S n`. -/
theorem mem_negDegMultiIndexOfSizeForRule_of_derivD {d : ℕ} {ℓ : ℝ} {S : Finset ℕ} {n k : ℕ}
    {δ : MultiIndex} (hdeg : IsNegDegMultiIndex d ℓ δ)
    {γ : RawMultiIndex} (hγ : γ ∈ rawMultiIndexOfSizeWithRule S n)
    (hne : (derivD^[k] (MvPolynomial.monomial δ.1 1)).coeff γ ≠ 0) :
    δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n := by
  obtain ⟨hγ_norm, hγ_sub⟩ := mem_rawMultiIndexOfSizeWithRule.mp hγ
  obtain ⟨hN, hE⟩ := derivD_iterate_support_norm_edgeSum (MvPolynomial.mem_support_iff.mpr hne)
  have hbd : multiEdgeSum γ ≤ n * S.sup id := by
    rw [← hγ_norm]; exact multiEdgeSum_le_of_support_subset hγ_sub
  exact mem_negDegMultiIndexOfSizeForRule.mpr ⟨hdeg, by omega, by omega⟩

/-- Finite set of negative-degree multi-index forests with cardinality `≤ cMax` and bounded
component norm `≤ n` and edge sum `≤ n * S.sup id`. -/
noncomputable def negDegForestBound (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (cMax n : ℕ) :
    Finset MultiIndexForest := by
  classical
  exact (Finset.range (cMax + 1)).biUnion
    (Finset.finsuppAntidiag (negDegBounded d ℓ n (n * S.sup id)))

/-- Unfolding lemma for `negDegForestBound`. -/
theorem negDegForestBound_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ) (cMax n : ℕ) :
    negDegForestBound d ℓ S cMax n = by
      classical
      exact (Finset.range (cMax + 1)).biUnion
        (Finset.finsuppAntidiag (negDegBounded d ℓ n (n * S.sup id))) := by rfl

/-- Membership characterization for `negDegForestBound`. -/
theorem mem_negDegForestBound {d : ℕ} {ℓ : ℝ} {S : Finset ℕ} {cMax n : ℕ}
    {M : MultiIndexForest} :
    M ∈ negDegForestBound d ℓ S cMax n ↔
      forestCard M ≤ cMax ∧ IsNegDegMultiForestOrEmpty d ℓ M ∧
        ∀ δ ∈ M.support, multiNorm δ.1 ≤ n ∧ multiEdgeSum δ.1 ≤ n * S.sup id := by
  classical
  simp only [negDegForestBound, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨c, hc, hsum, hsub⟩
    have hcard : forestCard M = c := by
      rw [forestCard_def, Finsupp.sum]
      exact (Finset.sum_subset hsub fun δ _ hδ ↦ Finsupp.notMem_support_iff.mp hδ).trans hsum
    exact ⟨by omega, (isNegDegMultiForestOrEmpty_iff d ℓ M).mpr fun δ hδ ↦
      (mem_negDegBounded.mp (hsub hδ)).1, fun δ hδ ↦ (mem_negDegBounded.mp (hsub hδ)).2⟩
  · rintro ⟨hcard, hdeg, hbd⟩
    have hdeg' := (isNegDegMultiForestOrEmpty_iff d ℓ M).mp hdeg
    refine ⟨forestCard M, Nat.lt_succ_of_le hcard, ?_, fun δ hδ ↦
      mem_negDegBounded.mpr ⟨hdeg' δ hδ, hbd δ hδ⟩⟩
    rw [forestCard_def, Finsupp.sum]
    exact (Finset.sum_subset (fun δ hδ ↦ mem_negDegBounded.mpr ⟨hdeg' δ hδ, hbd δ hδ⟩)
      fun δ _ hδ ↦ Finsupp.notMem_support_iff.mp hδ).symm

/-- Every monomial in `barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1` of norm `n` forces
`M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n` and `β` populated with rule `S`. -/
theorem mem_negDegForestBound_of_barSimInsert {d : ℕ} {ℓ : ℝ} {S : Finset ℕ} {n : ℕ}
    {M : MultiIndexForest} {θ : MultiIndex} {β : RawMultiIndex}
    (hβnorm : multiNorm β = n)
    (hne : (barSimInsertMRawRule d ℓ (S : Set ℕ) M θ.1).coeff β ≠ 0) :
    M ∈ negDegForestBound d ℓ S (multiNorm θ.1) n ∧
      IsPopulatedMultiIndex β ∧ IsRuleMultiIndex (S : Set ℕ) β ∧
      IsRuleMultiIndex (S : Set ℕ) θ.1 ∧ IsNegDegMultiForestOrEmpty d ℓ M := by
  classical
  rw [barSimInsertMRawRule_def] at hne
  split_ifs at hne with hθ
  · rw [coeff_projRuleRaw] at hne
    split_ifs at hne with hβR
    · rw [barSimInsertMRaw_def] at hne
      split_ifs at hne with hM
      · have hsupp := MvPolynomial.mem_support_iff.mpr hne
        have hpop := isPopulatedMultiIndex_of_mem_support_simInsertMRaw hsupp
        obtain ⟨hcard, hnorm, hedge⟩ := simInsertMRaw_support_invariants hsupp
        have hβE : multiEdgeSum β ≤ n * S.sup id := by
          rw [← hβnorm]
          exact multiEdgeSum_le_of_support_subset (isRuleMultiIndex_coe_finset_iff.mp hβR)
        refine ⟨mem_negDegForestBound.mpr ⟨hcard, hM, fun δ hδ ↦ ?_⟩, hpop, hβR, hθ, hM⟩
        have h1 : 1 ≤ M δ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hδ)
        have hδnorm : multiNorm δ.1 ≤ forestMultiNorm M := by
          rw [forestMultiNorm_def, Finsupp.sum]
          exact le_trans (Nat.le_mul_of_pos_left _ h1)
            (Finset.single_le_sum (f := fun γ ↦ M γ * multiNorm γ.1) (fun _ _ ↦ Nat.zero_le _) hδ)
        have hδedge : multiEdgeSum δ.1 ≤ forestMultiEdgeSum M := by
          rw [forestMultiEdgeSum_def, Finsupp.sum]
          exact le_trans (Nat.le_mul_of_pos_left _ h1)
            (Finset.single_le_sum (f := fun γ ↦ M γ * multiEdgeSum γ.1)
              (fun _ _ ↦ Nat.zero_le _) hδ)
        exact ⟨by omega, by omega⟩
      · simp at hne
    · simp at hne
  · simp at hne

/-! ### 2. Counterterm Series `\gamma_k(T)` and Shifted Coupling Series -/

/-- Degree-`n` counterterm coefficient `\gamma_{k,n}` from `prop:exponential` (`L2864–2868`). -/
noncomputable def gammaCoeffAt (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k n : ℕ) : ℝ :=
  - ∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
      ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
        χ (MvPolynomial.X δ) *
          (rawInnerM (derivD^[k] (MvPolynomial.monomial δ.1 1)) (MvPolynomial.monomial γ 1) /
            ((k.factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ))) *
          upsilonRaw α γ

/-- Unfolding lemma for `gammaCoeffAt`. -/
theorem gammaCoeffAt_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k n : ℕ) :
    gammaCoeffAt d ℓ S χ α k n =
      - ∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
          ∑ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
            χ (MvPolynomial.X δ) *
              (rawInnerM (derivD^[k] (MvPolynomial.monomial δ.1 1))
                (MvPolynomial.monomial γ 1) /
                ((k.factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ))) *
              upsilonRaw α γ := by rfl

/-- Formal counterterm power series `\gamma_k(T) = \sum_{n \ge 2} \gamma_{k,n} T^n`. -/
noncomputable def gammaSeries (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (gammaCoeffAt d ℓ S χ α k)

/-- Unfolding lemma for `gammaSeries`. -/
theorem gammaSeries_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    gammaSeries d ℓ S χ α k = PowerSeries.mk (gammaCoeffAt d ℓ S χ α k) := by rfl

@[simp]
theorem coeff_gammaSeries (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k n : ℕ) :
    PowerSeries.coeff n (gammaSeries d ℓ S χ α k) = gammaCoeffAt d ℓ S χ α k n := by
  rw [gammaSeries_def, PowerSeries.coeff_mk]

/-- Constant term of `gammaSeries` vanishes (`multiNorm \ge 2`). -/
theorem gammaSeries_coeff_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    PowerSeries.coeff 0 (gammaSeries d ℓ S χ α k) = 0 := by
  rw [coeff_gammaSeries, gammaCoeffAt_def]; simp

/-- Linear term of `gammaSeries` vanishes (`multiNorm \ge 2`). -/
theorem gammaSeries_coeff_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    PowerSeries.coeff 1 (gammaSeries d ℓ S χ α k) = 0 := by
  rw [coeff_gammaSeries, gammaCoeffAt_def]; simp

/-- Explicit `k = 0` vacuum counterterm formula (`L2938`). -/
theorem gammaCoeffAt_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (n : ℕ) :
    gammaCoeffAt d ℓ S χ α 0 n =
      - ∑ δ ∈ multiIndexOfSizeWithRule S n, by
        classical
        exact if IsNegDegMultiIndex d ℓ δ then
          χ (MvPolynomial.X δ) * (upsilonM α δ / (hatSymmFactorM δ : ℝ))
        else 0 := by
  classical
  rw [gammaCoeffAt_def, Finset.sum_comm]
  congr 1
  have hin : ∀ δ ∈ negDegMultiIndexOfSizeForRule d ℓ S n,
      (∑ γ ∈ rawMultiIndexOfSizeWithRule S n,
        χ (MvPolynomial.X δ) *
          (rawInnerM (derivD^[0] (MvPolynomial.monomial δ.1 1)) (MvPolynomial.monomial γ 1) /
            (((0 : ℕ).factorial : ℝ) * (rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ))) *
          upsilonRaw α γ) =
      if δ ∈ multiIndexOfSizeWithRule S n then
        χ (MvPolynomial.X δ) * (upsilonM α δ / (hatSymmFactorM δ : ℝ))
      else 0 := fun δ hδ ↦ by
    simp only [Function.iterate_zero, id_eq, rawInnerM_monomial_right, MvPolynomial.coeff_monomial,
      Nat.factorial_zero, Nat.cast_one, one_mul]
    have hδ_norm := (mem_negDegMultiIndexOfSizeForRule.mp hδ).2.1
    have hterm : ∀ γ ∈ rawMultiIndexOfSizeWithRule S n,
        χ (MvPolynomial.X δ) *
          ((if δ.1 = γ then (1 : ℝ) else 0) * (rawSymmFactorM γ : ℝ) /
            ((rawHatSymmFactorM γ : ℝ) * (symmFactorM δ : ℝ))) * upsilonRaw α γ =
        if γ = δ.1 then
          χ (MvPolynomial.X δ) * (upsilonM α δ / (hatSymmFactorM δ : ℝ))
        else 0 := fun γ _ ↦ by
      by_cases hEq : γ = δ.1
      · subst hEq
        have hS : (rawSymmFactorM δ.1 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (rawSymmFactorM_pos δ.1).ne'
        have hH : (rawHatSymmFactorM δ.1 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (rawHatSymmFactorM_pos δ.1).ne'
        rw [symmFactorM_def, hatSymmFactorM_def, upsilonM_def,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        field_simp [hS, hH]
      · simp [Ne.symm hEq, hEq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [mem_rawMultiIndexOfSizeWithRule, mem_multiIndexOfSizeWithRule, hδ_norm, true_and]
  rw [Finset.sum_congr rfl hin, ← Finset.sum_filter]
  have hsub : (negDegMultiIndexOfSizeForRule d ℓ S n).filter (· ∈ multiIndexOfSizeWithRule S n) ⊆
      multiIndexOfSizeWithRule S n := fun _ h ↦ (Finset.mem_filter.mp h).2
  refine (Finset.sum_congr rfl fun δ hδ ↦ ?_).trans (Finset.sum_subset hsub fun δ hδ hnot ↦ ?_)
  · exact (ite_eq_left_iff.mpr fun h ↦
      absurd (mem_negDegMultiIndexOfSizeForRule.mp (Finset.mem_filter.mp hδ).1).1 h).symm
  · obtain ⟨hnorm, hsubS⟩ := mem_multiIndexOfSizeWithRule.mp hδ
    have hnotdeg : ¬ IsNegDegMultiIndex d ℓ δ := fun hdeg ↦ hnot <|
      Finset.mem_filter.mpr ⟨mem_negDegMultiIndexOfSizeForRule.mpr
        ⟨hdeg, hnorm, by rw [← hnorm]; exact multiEdgeSum_le_of_support_subset hsubS⟩, hδ⟩
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnotdeg

/-- Shifted formal coupling series `\alpha_k T + \gamma_k(T)`. -/
noncomputable def renormCouplingSeries (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) : PowerSeries ℝ :=
  PowerSeries.C (α k) * PowerSeries.X + gammaSeries d ℓ S χ α k

/-- Unfolding lemma for `renormCouplingSeries`. -/
theorem renormCouplingSeries_def (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    renormCouplingSeries d ℓ S χ α k =
      PowerSeries.C (α k) * PowerSeries.X + gammaSeries d ℓ S χ α k := by rfl

@[simp]
theorem coeff_renormCouplingSeries_zero (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    PowerSeries.coeff 0 (renormCouplingSeries d ℓ S χ α k) = 0 := by
  rw [renormCouplingSeries_def, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    gammaSeries_coeff_zero]
  simp

@[simp]
theorem coeff_renormCouplingSeries_one (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) :
    PowerSeries.coeff 1 (renormCouplingSeries d ℓ S χ α k) = α k := by
  rw [renormCouplingSeries_def, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    gammaSeries_coeff_one]
  simp

@[simp]
theorem coeff_renormCouplingSeries_of_two_le (d : ℕ) (ℓ : ℝ) (S : Finset ℕ)
    (χ : MultiIndexForestAlg →ₐ[ℝ] ℝ) (α : ℕ →₀ ℝ) (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (renormCouplingSeries d ℓ S χ α k) = gammaCoeffAt d ℓ S χ α k n := by
  rw [renormCouplingSeries_def, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    ite_eq_right_iff.mpr (by omega), mul_zero, zero_add, coeff_gammaSeries]

/-- Multiplicative series weight `\Upsilon^f(z^\beta) = \prod_k (-f_k)^{\beta(k)}`. -/
noncomputable def upsilonSeries {A : Type*} [CommRing A] (f : ℕ → PowerSeries A)
    (β : RawMultiIndex) : PowerSeries A :=
  ∏ k ∈ β.support, (-f k) ^ (β k)

/-- Unfolding lemma for `upsilonSeries`. -/
theorem upsilonSeries_def {A : Type*} [CommRing A] (f : ℕ → PowerSeries A)
    (β : RawMultiIndex) :
    upsilonSeries f β = ∏ k ∈ β.support, (-f k) ^ (β k) := by rfl

@[simp]
theorem upsilonSeries_zero {A : Type*} [CommRing A] (f : ℕ → PowerSeries A) :
    upsilonSeries f 0 = 1 := by simp [upsilonSeries_def]

@[simp]
theorem upsilonSeries_single {A : Type*} [CommRing A] (f : ℕ → PowerSeries A) (k c : ℕ) :
    upsilonSeries f (Finsupp.single k c) = (-f k) ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [upsilonSeries_def]
  · simp [upsilonSeries_def, Finsupp.support_single, hc]

@[simp]
theorem upsilonSeries_add {A : Type*} [CommRing A] (f : ℕ → PowerSeries A)
    (β₁ β₂ : RawMultiIndex) :
    upsilonSeries f (β₁ + β₂) = upsilonSeries f β₁ * upsilonSeries f β₂ := by
  rw [upsilonSeries_def, upsilonSeries_def, upsilonSeries_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- If every `f k` has zero constant coefficient, `upsilonSeries f β` vanishes in degrees
`< multiNorm β`. -/
theorem coeff_upsilonSeries_lt_multiNorm {A : Type*} [CommRing A] {f : ℕ → PowerSeries A}
    (hf0 : ∀ k, PowerSeries.coeff 0 (f k) = 0) (β : RawMultiIndex) {n : ℕ}
    (hn : n < multiNorm β) :
    PowerSeries.coeff n (upsilonSeries f β) = 0 := by
  classical
  have hXdvd : (PowerSeries.X : PowerSeries A) ^ (multiNorm β) ∣ upsilonSeries f β := by
    rw [upsilonSeries_def, multiNorm_def, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ pow_dvd_pow_of_dvd ?_ (β k)
    exact PowerSeries.X_dvd_iff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, hf0 k, neg_zero])
  obtain ⟨q, hq⟩ := hXdvd
  rw [hq, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun h ↦ by omega

end

end Papers.arxiv_2501_08151
