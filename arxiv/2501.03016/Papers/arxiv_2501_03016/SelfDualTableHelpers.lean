module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.SelfDualCodes

import Papers.arxiv_2501_03016.MDSLCDTableHelpers
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Verification and Exhaustiveness Helpers for Self-Dual Classification Tables

This module provides canonical systematic-form reduction lemmas, self-duality criteria, and
finite exhaustive case-elimination helpers supporting Tables 7–10 in `SelfDualTables.lean`.

## Source correspondence

- Section 4, Tables 7–10
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 928–1075).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

lemma epMonomialEquiv_of_isFree_resCode
    {p n k : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hfree : IsFreeEpCode C) (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hres : TauCeti.IsMonomialEquivalent (resCode C) G.generatedBy) :
    IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix p G)) := by
  rw [isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent hfree
    (isFreeEpCode_epSpanMatrix_liftMatrix G), resCode_epSpanMatrix_liftMatrix]
  exact hres

lemma zmod23_dotProduct_monomialEquiv {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    (u : Fin n → (ZMod p)ˣ) (e : Fin n ≃ Fin n) (x y : Fin n → ZMod p) :
    TauCeti.monomialEquiv u e x ⬝ᵥ TauCeti.monomialEquiv u e y = x ⬝ᵥ y := by
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have h2 : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
  have hex : ∀ i : Fin n, ∃ v : ℤˣ, (v : ZMod p) = (u i : ZMod p) := fun i ↦ by
    rcases hp23 with rfl | rfl
    · exact ⟨1, by simp [h1 _ (u i).ne_zero]⟩
    · rcases h2 _ (u i).ne_zero with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
  choose v hv using hex
  rw [TauCeti.monomialEquiv_eq_signedEquiv_of_intUnits u e v hv]
  exact TauCeti.dotProduct_signedEquiv v e x y

lemma isSelfDual_of_isMonomialEquivalent_zmod23
    {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {D₁ D₂ : LinearCode (ZMod p) (Fin n)}
    (h : TauCeti.IsMonomialEquivalent D₁ D₂) (hSD : D₁.IsSelfDual) :
    D₂.IsSelfDual := by
  rcases TauCeti.isMonomialEquivalent_iff.mp h with ⟨u, e, rfl⟩
  let f : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) := TauCeti.monomialEquiv u e
  have hso : (D₁.map f.toLinearMap).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_coe, zmod23_dotProduct_monomialEquiv hp23 u e x y]
    exact (Submodule.isSelfOrthogonal_iff.mp hSD.isSelfOrthogonal) x hx y hy
  have hdim : 2 * Module.finrank (ZMod p) (D₁.map f.toLinearMap) = Fintype.card (Fin n) := by
    rw [LinearEquiv.finrank_map_eq]
    exact (Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mp hSD).2
  exact Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr ⟨hso, hdim⟩

/-- Systematic generator matrix `[I_k | A]` of size `k × (2 * k)` over `ZMod p`. -/
@[expose] def sdSys {p k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod p)) :
    Matrix (Fin k) (Fin (2 * k)) (ZMod p) :=
  fun i j ↦ if hj : j.1 < k then (if i.1 = j.1 then 1 else 0) else A i ⟨j.1 - k, by omega⟩

lemma sdSys_apply {p k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod p)) (i : Fin k) (j : Fin (2 * k)) :
    sdSys A i j = if _ : j.1 < k then (if i.1 = j.1 then 1 else 0) else A i ⟨j.1 - k, by omega⟩ :=
  rfl

lemma linearIndependent_sdSys {p k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin k) (Fin k) (ZMod p)) :
    LinearIndependent (ZMod p) (sdSys A).row := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h := congrFun hg ⟨i.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, sdSys, i.isLt, ↓reduceDIte,
    smul_eq_mul, Fin.val_inj] at h
  simpa [Finset.sum_ite_eq'] using h

lemma finrank_sdSys_generatedBy {p k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin k) (Fin k) (ZMod p)) :
    Module.finrank (ZMod p) (sdSys A).generatedBy = k := by
  have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (sdSys A)) (linearIndependent_sdSys A)).symm
  simpa [Fintype.card_fin] using h

lemma resCode_leftSD_bounds {p n : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    1 ≤ Module.finrank (ZMod p) (resCode C) ∧
    2 * Module.finrank (ZMod p) (resCode C) = n ∧
    Module.finrank (ZMod p) (resCode C) ≤
      Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) := by
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  have h2k : 2 * Module.finrank (ZMod p) (resCode C) = n := by
    simpa [Fintype.card_fin] using
      (Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mp hres_sd).2
  have hk_pos : 1 ≤ Module.finrank (ZMod p) (resCode C) := by
    rcases hclass with hMDS | hAMDS
    · rcases (TauCeti.isMDS_def (resCode C)).mp (hSD.isEpMDS_iff_resCode.mp hMDS) with ⟨hne, _⟩
      exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    · rcases (TauCeti.isAMDS_def (resCode C)).mp (hSD.isEpAMDS_iff_resCode.mp hAMDS) with ⟨hne, _⟩
      exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
  have hd_le : Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) ≤ n := by
    have hne : resCode C ≠ ⊥ := fun h0 ↦ by
      have : Module.finrank (ZMod p) (resCode C) = 0 := h0 ▸ finrank_bot (ZMod p) _
      omega
    obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
      by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
    have hdv : hammingNorm v ≤ n := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0)
    exact (Set.hammingMinDist_le_hammingNorm (resCode C).zero_mem hv hv0).trans hdv
  have hdn : n - Module.finrank (ZMod p) (resCode C) ≤
      Set.hammingMinDist (resCode C : Set (Fin n → ZMod p)) := by
    rcases hclass with hMDS | hAMDS
    · rcases (TauCeti.isMDS_def (resCode C)).mp (hSD.isEpMDS_iff_resCode.mp hMDS) with ⟨_, hdim⟩
      rw [Fintype.card_fin] at hdim; omega
    · rcases (TauCeti.isAMDS_def (resCode C)).mp (hSD.isEpAMDS_iff_resCode.mp hAMDS) with ⟨_, hdim⟩
      rw [Fintype.card_fin] at hdim; omega
  exact ⟨hk_pos, h2k, by omega⟩

lemma exists_sdSys_of_isSelfDual
    {p k dmin : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {D : LinearCode (ZMod p) (Fin (2 * k))}
    (hdim : Module.finrank (ZMod p) D = k) (hSD : D.IsSelfDual)
    (hd : dmin ≤ Set.hammingMinDist (D : Set (Fin (2 * k) → ZMod p))) :
    ∃ A : Matrix (Fin k) (Fin k) (ZMod p),
      TauCeti.IsMonomialEquivalent D (sdSys A).generatedBy ∧
      (sdSys A) * (sdSys A)ᵀ = 0 ∧
      ∀ a : Fin k → ZMod p, a ≠ 0 → dmin ≤ hammingNorm (Matrix.vecMul a (sdSys A)) := by
  classical
  rcases TauCeti.exists_isInformationSet D with ⟨s, hsfin, hinfo⟩
  have := hsfin.fintype
  have hcard_s : Fintype.card s = k := by
    rw [← hsfin.card_toFinset, ← Set.ncard_eq_toFinset_card s hsfin, hinfo.ncard_eq_finrank, hdim]
  have hcard_sc : Fintype.card ↥(sᶜ) = k := by
    have hsum : Fintype.card s + Fintype.card ↥(sᶜ) = 2 * k := by
      simpa [Fintype.card_fin] using (Fintype.card_sum (α := s) (β := ↥(sᶜ))).symm.trans
        (Fintype.card_congr (Equiv.Set.sumCompl s))
    omega
  let e₁ : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let e₂ : Fin k ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hcard_sc).symm
  let σ₀ : Fin k ⊕ Fin k ≃ Fin (2 * k) := (Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl s)
  let τ : Equiv.Perm (Fin (2 * k)) :=
    (finCongr (by omega : 2 * k = k + k)).trans (finSumFinEquiv.symm.trans σ₀)
  let A : Matrix (Fin k) (Fin k) (ZMod p) :=
    fun r c ↦ (hinfo.equiv.symm (Pi.single (e₁ r) 1) : Fin (2 * k) → ZMod p) (e₂ c).1
  have hmeq : TauCeti.IsMonomialEquivalent D (sdSys A).generatedBy := by
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨1, τ.symm, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      rcases Matrix.mem_generatedBy_iff.mp hy with ⟨a, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨∑ r : Fin k, a r • (hinfo.equiv.symm (Pi.single (e₁ r) 1) : Fin (2 * k) → ZMod p),
          D.sum_mem (fun r _ ↦ D.smul_mem (a r) (Submodule.coe_mem _)), ?_⟩
      funext j
      simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Pi.one_apply, Units.val_one,
        one_mul, Equiv.symm_symm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      by_cases hj : j.1 < k
      · have hfin : finSumFinEquiv.symm (finCongr (by omega : 2 * k = k + k) j) =
            Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]
        have hτ : τ j = (e₁ ⟨j.1, hj⟩).1 := by
          dsimp only [τ]; rw [Equiv.trans_apply, Equiv.trans_apply, hfin]; rfl
        rw [hτ, hinfo.equiv_symm_apply (Pi.single (e₁ r) (1 : ZMod p)) (e₁ ⟨j.1, hj⟩)]
        simp only [sdSys, hj, ↓reduceDIte, Pi.single_apply, e₁.injective.eq_iff, Fin.ext_iff]
        by_cases hr : r.1 = j.1
        · simp [hr]
        · simp [hr, Ne.symm hr]
      · have hj' : j.1 - k < k := by omega
        have hfin : finSumFinEquiv.symm (finCongr (by omega : 2 * k = k + k) j) =
            Sum.inr ⟨j.1 - k, hj'⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        have hτ : τ j = (e₂ ⟨j.1 - k, hj'⟩).1 := by
          dsimp only [τ]; rw [Equiv.trans_apply, Equiv.trans_apply, hfin]; rfl
        rw [hτ]
        simp [sdSys, hj, A]
    · rw [finrank_sdSys_generatedBy A, LinearEquiv.finrank_map_eq, hdim]
  have hsd_sys : (sdSys A).generatedBy.IsSelfDual :=
    isSelfDual_of_isMonomialEquivalent_zmod23 hp23 hmeq hSD
  have hgram : sdSys A * (sdSys A)ᵀ = 0 := by
    ext i j
    have hi : (sdSys A).row i ∈ (sdSys A).generatedBy :=
      Matrix.mem_generatedBy_iff.mpr ⟨Pi.single i 1, by
        funext c; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq']⟩
    have hj : (sdSys A).row j ∈ (sdSys A).generatedBy :=
      Matrix.mem_generatedBy_iff.mpr ⟨Pi.single j 1, by
        funext c; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq']⟩
    have hdot := (Submodule.isSelfOrthogonal_iff.mp hsd_sys.isSelfOrthogonal) _ hi _ hj
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hdot
  have hmin : ∀ a : Fin k → ZMod p, a ≠ 0 → dmin ≤ hammingNorm (Matrix.vecMul a (sdSys A)) := by
    intro a ha0
    have hveq : Matrix.vecMul a (sdSys A) ≠ 0 := by
      intro hz
      have hlin := linearIndependent_sdSys A
      rw [Fintype.linearIndependent_iff] at hlin
      rw [Matrix.vecMul_eq_sum] at hz
      exact ha0 (funext (hlin a hz))
    have hdist_eq := hmeq.hammingMinDist_eq
    exact (hd.trans hdist_eq.le).trans
      (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) hveq)
  exact ⟨A, hmeq, hgram, hmin⟩

lemma sdSys_row_hammingNorm {p k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (i : Fin k) :
    hammingNorm ((sdSys A).row i) = 1 + hammingNorm (A.row i) := by
  let emb : Fin k ↪ Fin (2 * k) :=
    ⟨fun c ↦ ⟨k + c.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hemb : ∀ c : Fin k, (emb c).1 = k + c.1 := fun _ ↦ rfl
  have hfilt : (Finset.univ.filter fun j : Fin (2 * k) ↦ (sdSys A).row i j ≠ 0) =
      insert ⟨i.1, by omega⟩
        ((Finset.univ.filter fun c : Fin k ↦ A.row i c ≠ 0).map emb) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    by_cases hj : j.1 < k
    · constructor
      · intro hnz
        left; ext1
        simp only [Matrix.row_apply, sdSys, hj, ↓reduceDIte] at hnz
        split_ifs at hnz with h
        · exact h.symm
        · exact (hnz rfl).elim
      · rintro (rfl | ⟨c, _, hc⟩)
        · simp [Matrix.row_apply, sdSys, i.isLt]
        · have h1 := congrArg Fin.val hc
          rw [hemb] at h1; omega
    · constructor
      · intro hnz
        right; refine ⟨⟨j.1 - k, by omega⟩, ?_, Fin.ext (by rw [hemb]; dsimp; omega)⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [Matrix.row_apply, sdSys, hj] using hnz⟩
      · rintro (h0 | ⟨c, hc, rfl⟩)
        · have := congrArg Fin.val h0; dsimp at this; omega
        · rw [Finset.mem_filter] at hc
          have hnk : ¬ (emb c).1 < k := by rw [hemb]; omega
          have hidx : (⟨(emb c).1 - k, by omega⟩ : Fin k) = c :=
            Fin.ext (show (emb c).1 - k = c.1 by rw [hemb]; omega)
          simp only [Matrix.row_apply, sdSys_apply, hnk, ↓reduceDIte, hidx]
          exact hc.2
  have hnotmem : ⟨i.1, by omega⟩ ∉
      (Finset.univ.filter fun c : Fin k ↦ A.row i c ≠ 0).map emb := by
    rw [Finset.mem_map]
    rintro ⟨c, _, hc⟩
    have := congrArg Fin.val hc
    change k + c.1 = i.1 at this
    omega
  rw [hammingNorm, hfilt, Finset.card_insert_of_notMem hnotmem, Finset.card_map, add_comm]
  rfl

lemma two_dvd_hammingNorm_of_dot_zero_zmod2 {n : ℕ} (x : Fin n → ZMod 2)
    (h : x ⬝ᵥ x = 0) : 2 ∣ hammingNorm x := by
  have hsq : ∀ z : ZMod 2, z ≠ 0 → z * z = 1 := by decide
  have hcast : ((hammingNorm x : ℕ) : ZMod 2) = 0 := by
    rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have h1 : (∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0), (1 : ZMod 2)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0), x j * x j :=
      Finset.sum_congr rfl fun j hj ↦ (hsq _ (Finset.mem_filter.mp hj).2).symm
    rw [h1, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with h0
      · exact rfl
      · simp [not_ne_iff.mp h0]).trans h
  exact (ZMod.natCast_eq_zero_iff _ 2).mp hcast

lemma three_dvd_hammingNorm_of_dot_zero_zmod3 {n : ℕ} (x : Fin n → ZMod 3)
    (h : x ⬝ᵥ x = 0) : 3 ∣ hammingNorm x := by
  have hsq : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := by decide
  have hcast : ((hammingNorm x : ℕ) : ZMod 3) = 0 := by
    rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have h1 : (∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0), (1 : ZMod 3)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0), x j * x j :=
      Finset.sum_congr rfl fun j hj ↦ (hsq _ (Finset.mem_filter.mp hj).2).symm
    rw [h1, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with h0
      · exact rfl
      · simp [not_ne_iff.mp h0]).trans h
  exact (ZMod.natCast_eq_zero_iff _ 3).mp hcast

lemma sdSys_gram_dot {p k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod p))
    (hgram : sdSys A * (sdSys A)ᵀ = 0) (i j : Fin k) :
    (sdSys A).row i ⬝ᵥ (sdSys A).row j = 0 := by
  have h0 := congrArg (fun M : Matrix (Fin k) (Fin k) (ZMod p) ↦ M i j) hgram
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h0

lemma sdSys_right_mul_transpose {p k : ℕ}
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (hgram : sdSys A * (sdSys A)ᵀ = 0) :
    A * Aᵀ + 1 = 0 := by
  ext i j
  have h0 := sdSys_gram_dot A hgram i j
  have hsum : (sdSys A).row i ⬝ᵥ (sdSys A).row j =
      (if i = j then (1 : ZMod p) else 0) + (A * Aᵀ) i j := by
    rw [dotProduct]
    let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
      finSumFinEquiv.trans (finCongr (by omega : k + k = 2 * k))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    · have hsimp : ∀ x : Fin k, (sdSys A).row i (e (Sum.inl x)) = if i = x then 1 else 0 := by
        intro x; simp [sdSys, e, x.isLt, Fin.ext_iff]
      have hsimp_j : ∀ x : Fin k, (sdSys A).row j (e (Sum.inl x)) = if j = x then 1 else 0 := by
        intro x; simp [sdSys, e, x.isLt, Fin.ext_iff]
      simp only [hsimp, hsimp_j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [sdSys, e]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply]
  rw [h0] at hsum
  rw [add_comm, ← hsum]

lemma sdSys_perm_equiv {p k : ℕ} [Fact p.Prime]
    (A : Matrix (Fin k) (Fin k) (ZMod p)) (G : Matrix (Fin k) (Fin (2 * k)) (ZMod p))
    (hG : Module.finrank (ZMod p) G.generatedBy = k)
    (u : Fin (2 * k) → Bool) (perm inv : Fin (2 * k) → Fin (2 * k))
    (hperm : ∀ j, perm (inv j) = j) (hinv : ∀ j, inv (perm j) = j)
    (C_coeff : Matrix (Fin k) (Fin k) (ZMod p))
    (hmatch : ∀ i j, (if u (inv j) then (1 : ZMod p) else -1) * sdSys A i (inv j) =
      ∑ r, C_coeff i r * G r j) :
    TauCeti.IsMonomialEquivalent (sdSys A).generatedBy G.generatedBy :=
  isMonomialEquivalent_of_row_eq_vecMul (sdSys A) G (finrank_sdSys_generatedBy A) hG
    u perm inv hperm hinv C_coeff hmatch

lemma det_selfDual_right_odd_impossible {k : ℕ} (hk : Odd k)
    (A : Matrix (Fin k) (Fin k) (ZMod 3)) (hgram : sdSys A * (sdSys A)ᵀ = 0) : False := by
  have hAA := sdSys_right_mul_transpose A hgram
  have hneg : A * Aᵀ = (-1 : ZMod 3) • (1 : Matrix (Fin k) (Fin k) (ZMod 3)) := by
    rw [eq_neg_of_add_eq_zero_left hAA]
    ext i j; simp
  have hdet := congrArg Matrix.det hneg
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin, hk.neg_one_pow] at hdet
  have hnsq : ∀ z : ZMod 3, z * z ≠ -1 := by decide
  exact hnsq A.det hdet

lemma table7_E2_n8_aux
    (G : Matrix (Fin 4) (Fin 8) (ZMod 2))
    (hdim : Module.finrank (ZMod 2) G.generatedBy = 4)
    (hG : ∀ (i : Fin 4) (j : Fin 8), G i j =
      if _hj : j.1 < 4 then (if i.1 = j.1 then 1 else 0)
      else (if i.1 = j.1 - 4 then 0 else 1))
    {C : EpCode 2 (Fin 8)} (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 G)) := by
  have hfree : IsFreeEpCode C := hSD.isFreeEpCode
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  obtain ⟨hk1, h2k, hkd⟩ := resCode_leftSD_bounds hSD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 h2k hkd
  have hk4 : k = 4 := by omega
  subst hk4
  obtain ⟨A, hmeq, hgram, hmin⟩ :=
    exists_sdSys_of_isSelfDual (p := 2) (k := 4) (dmin := 4) (Or.inl rfl) (D := resCode C)
      hk hres_sd hkd
  have hwt : ∀ i : Fin 4, hammingNorm (A.row i) = 3 := fun i ↦ by
    have hge := hmin (Pi.single i (1 : ZMod 2))
      (fun h0 ↦ by have h1 := congrFun h0 i; simp at h1)
    have hveq : Matrix.vecMul (Pi.single i (1 : ZMod 2)) (sdSys A) = (sdSys A).row i := by
      funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
    rw [hveq, sdSys_row_hammingNorm] at hge
    have heven := two_dvd_hammingNorm_of_dot_zero_zmod2 _ (sdSys_gram_dot A hgram i i)
    rw [sdSys_row_hammingNorm] at heven
    have hle : hammingNorm (A.row i) ≤ 4 := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun c : Fin 4 ↦ A.row i c ≠ 0)
    omega
  have hz_uniq : ∀ i : Fin 4, ∃! c : Fin 4, A i c = 0 := fun i ↦ by
    have hz_card : (Finset.univ.filter fun c : Fin 4 ↦ A i c = 0).card = 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun c : Fin 4 ↦ A i c = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp
      have hw : (Finset.univ.filter fun c : Fin 4 ↦ ¬ A i c = 0).card = 3 := by
        rw [← hwt i, hammingNorm]; congr 1
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hz_card
    have hcmem : c ∈ Finset.univ.filter fun c : Fin 4 ↦ A i c = 0 := by
      rw [hc]; exact Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_filter.mp hcmem).2, fun d hd ↦ ?_⟩
    have hm : d ∈ Finset.univ.filter fun c : Fin 4 ↦ A i c = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
    rw [hc, Finset.mem_singleton] at hm
    exact hm
  choose z hz hz_u using hz_uniq
  have hz_inj : Function.Injective z := by
    intro i₁ i₂ hzeq
    by_contra hne
    have hAA := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ M i₁ i₂)
      (sdSys_right_mul_transpose A hgram)
    have hrow_eq : A.row i₁ = A.row i₂ := by
      ext c
      by_cases hc : c = z i₁
      · subst hc; rw [Matrix.row_apply, Matrix.row_apply, hz i₁, hzeq, hz i₂]
      · have hz2 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
        have h1 : A i₁ c ≠ 0 := fun h0 ↦ hc (hz_u i₁ c h0)
        have h2 : A i₂ c ≠ 0 := fun h0 ↦ hc ((hz_u i₂ c h0).trans hzeq.symm)
        exact (hz2 _ h1).trans (hz2 _ h2).symm
    have hAA_ii : (A * Aᵀ) i₁ i₁ = 1 := by
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ M i₁ i₁)
        (sdSys_right_mul_transpose A hgram)
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h0
      have h2 : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
      exact h2 _ h0
    have hAA_ij : (A * Aᵀ) i₁ i₂ = 0 := by
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, add_zero, Matrix.zero_apply] at hAA
      exact hAA
    have hsame : (A * Aᵀ) i₁ i₂ = (A * Aᵀ) i₁ i₁ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have := congrFun hrow_eq c
      simp only [Matrix.row_apply] at this
      rw [this]
    rw [hAA_ij, hAA_ii] at hsame
    exact zero_ne_one hsame
  let eR : Equiv.Perm (Fin 4) := Equiv.ofBijective z
    ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz_inj, rfl⟩)
  let perm : Fin 8 → Fin 8 := fun j ↦
    if hj : j.1 < 4 then j
    else ⟨4 + (eR.symm ⟨j.1 - 4, by omega⟩).1, by omega⟩
  let inv : Fin 8 → Fin 8 := fun j ↦
    if hj : j.1 < 4 then j
    else ⟨4 + (eR ⟨j.1 - 4, by omega⟩).1, by omega⟩
  have hperm : ∀ j, perm (inv j) = j := fun j ↦ by
    by_cases hj : j.1 < 4
    · simp [perm, inv, hj]
    · have hge : ¬ 4 + (eR ⟨j.1 - 4, by omega⟩).1 < 4 := by omega
      simp only [perm, inv, hj, ↓reduceDIte, hge, show 4 + (eR ⟨j.1 - 4, by omega⟩).1 - 4 =
        (eR ⟨j.1 - 4, by omega⟩).1 by omega, Fin.eta, Equiv.symm_apply_apply]
      ext; dsimp; omega
  have hinv : ∀ j, inv (perm j) = j := fun j ↦ by
    by_cases hj : j.1 < 4
    · simp [perm, inv, hj]
    · have hge : ¬ 4 + (eR.symm ⟨j.1 - 4, by omega⟩).1 < 4 := by omega
      simp only [perm, inv, hj, ↓reduceDIte, hge,
        show 4 + (eR.symm ⟨j.1 - 4, by omega⟩).1 - 4 =
          (eR.symm ⟨j.1 - 4, by omega⟩).1 by omega, Fin.eta, Equiv.apply_symm_apply]
      ext; dsimp; omega
  refine epMonomialEquiv_of_isFree_resCode hfree G (hmeq.trans ?_)
  refine sdSys_perm_equiv A G hdim (fun _ ↦ true) perm inv hperm hinv 1 ?_
  intro i j
  simp only [↓reduceIte, one_mul, Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ]
  by_cases hj : j.1 < 4
  · have hij : inv j = j := by simp [inv, hj]
    rw [hij, hG i j]
    simp [sdSys, hj]
  · have hge : ¬ (inv j).1 < 4 := by simp [inv, hj]
    have hsub : (inv j).1 - 4 = (eR ⟨j.1 - 4, by omega⟩).1 := by
      simp [inv, hj]
    simp only [sdSys, hge, ↓reduceDIte, show (⟨(inv j).1 - 4, by omega⟩ : Fin 4) =
      eR ⟨j.1 - 4, by omega⟩ from Fin.ext hsub]
    simp only [hG i j, hj, ↓reduceDIte]
    change A i (z ⟨j.1 - 4, by omega⟩) = _
    split_ifs with h
    · rw [show (⟨j.1 - 4, by omega⟩ : Fin 4) = i from Fin.ext h.symm, hz]
    · have hz2 : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
      exact hz2 _ fun h0 ↦ h (congrArg Fin.val (hz_inj (hz_u i _ h0)).symm)

lemma table7_E2_n12_impossible
    {C : EpCode 2 (Fin 12)} (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    False := by
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  obtain ⟨hk1, h2k, hkd⟩ := resCode_leftSD_bounds hSD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 h2k hkd
  have hk6 : k = 6 := by omega
  subst hk6
  obtain ⟨A, _, hgram, hmin⟩ :=
    exists_sdSys_of_isSelfDual (p := 2) (k := 6) (dmin := 6) (Or.inl rfl) (D := resCode C)
      hk hres_sd hkd
  have hwt : ∀ i : Fin 6, hammingNorm (A.row i) = 5 := fun i ↦ by
    have hge := hmin (Pi.single i (1 : ZMod 2))
      (fun h0 ↦ by have h1 := congrFun h0 i; simp at h1)
    have hveq : Matrix.vecMul (Pi.single i (1 : ZMod 2)) (sdSys A) = (sdSys A).row i := by
      funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
    rw [hveq, sdSys_row_hammingNorm] at hge
    have heven := two_dvd_hammingNorm_of_dot_zero_zmod2 _ (sdSys_gram_dot A hgram i i)
    rw [sdSys_row_hammingNorm] at heven
    have hle : hammingNorm (A.row i) ≤ 6 := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun c : Fin 6 ↦ A.row i c ≠ 0)
    omega
  have hz_ex : ∀ i : Fin 6, ∃ c : Fin 6, A i c = 0 := fun i ↦ by
    have hz_card : (Finset.univ.filter fun c : Fin 6 ↦ A i c = 0).card = 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun c : Fin 6 ↦ A i c = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp
      have hw : (Finset.univ.filter fun c : Fin 6 ↦ ¬ A i c = 0).card = 5 := by
        rw [← hwt i, hammingNorm]; congr 1
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hz_card
    have hcmem : c ∈ Finset.univ.filter fun c : Fin 6 ↦ A i c = 0 := by
      rw [hc]; exact Finset.mem_singleton_self c
    exact ⟨c, (Finset.mem_filter.mp hcmem).2⟩
  let a : Fin 6 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1
  have ha0 : a ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [a] at h0
  have hge := hmin a ha0
  have hnorm_le : hammingNorm (Matrix.vecMul a (sdSys A)) ≤ 4 := by
    rcases hz_ex 0 with ⟨c0, hc0⟩
    rcases hz_ex 1 with ⟨c1, hc1⟩
    let S : Finset (Fin 12) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨6 + c0.1, by omega⟩, ⟨6 + c1.1, by omega⟩}
    have hsub : (Finset.univ.filter fun j : Fin 12 ↦ Matrix.vecMul a (sdSys A) j ≠ 0) ⊆ S := by
      intro j hj
      have hnz := (Finset.mem_filter.mp hj).2
      by_cases hj6 : j.1 < 6
      · have hjv : j.1 = 0 ∨ j.1 = 1 := by
          by_contra h01; push Not at h01; apply hnz
          rw [Matrix.vecMul, dotProduct]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          simp only [sdSys, hj6, ↓reduceDIte]
          split_ifs with hx
          · have hx0 : x ≠ 0 := fun h ↦ by subst h; exact h01.1 hx.symm
            have hx1 : x ≠ 1 := fun h ↦ by subst h; exact h01.2 hx.symm
            simp [a, hx0, hx1]
          · simp
        rcases hjv with h0 | h1
        · have : j = ⟨0, by decide⟩ := Fin.ext h0
          rw [this]; exact Finset.mem_insert_self _ _
        · have : j = ⟨1, by decide⟩ := Fin.ext h1
          rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hz2 : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x + y = 0 := by decide
        have hc_eq : j.1 - 6 = c0.1 ∨ j.1 - 6 = c1.1 := by
          by_contra hne
          push Not at hne
          have hnz0 : A 0 ⟨j.1 - 6, by omega⟩ ≠ 0 := by
            intro h0
            have hcard : (Finset.univ.filter fun c : Fin 6 ↦ A.row 0 c = 0).card = 1 := by
              have hcomp : (Finset.univ.filter fun c : Fin 6 ↦ A.row 0 c = 0).card +
                  (Finset.univ.filter fun c : Fin 6 ↦ A.row 0 c ≠ 0).card = 6 := by
                simpa [Fintype.card_fin] using
                  Finset.card_filter_add_card_filter_not (s := Finset.univ)
                    (p := fun c : Fin 6 ↦ A.row 0 c = 0)
              have hw0 := hwt 0; rw [hammingNorm] at hw0; omega
            obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
            have m1 : c0 ∈ Finset.univ.filter fun c : Fin 6 ↦ A.row 0 c = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩
            have m2 : (⟨j.1 - 6, by omega⟩ : Fin 6) ∈
                Finset.univ.filter fun c : Fin 6 ↦ A.row 0 c = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [hd, Finset.mem_singleton] at m1 m2
            exact hne.1 (congrArg Fin.val (m2.trans m1.symm))
          have hnz1 : A 1 ⟨j.1 - 6, by omega⟩ ≠ 0 := by
            intro h0
            have hcard : (Finset.univ.filter fun c : Fin 6 ↦ A.row 1 c = 0).card = 1 := by
              have hcomp : (Finset.univ.filter fun c : Fin 6 ↦ A.row 1 c = 0).card +
                  (Finset.univ.filter fun c : Fin 6 ↦ A.row 1 c ≠ 0).card = 6 := by
                simpa [Fintype.card_fin] using
                  Finset.card_filter_add_card_filter_not (s := Finset.univ)
                    (p := fun c : Fin 6 ↦ A.row 1 c = 0)
              have hw1 := hwt 1; rw [hammingNorm] at hw1; omega
            obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard
            have m1 : c1 ∈ Finset.univ.filter fun c : Fin 6 ↦ A.row 1 c = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
            have m2 : (⟨j.1 - 6, by omega⟩ : Fin 6) ∈
                Finset.univ.filter fun c : Fin 6 ↦ A.row 1 c = 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [hd, Finset.mem_singleton] at m1 m2
            exact hne.2 (congrArg Fin.val (m2.trans m1.symm))
          apply hnz
          have hvm : Matrix.vecMul a (sdSys A) j =
              A 0 ⟨j.1 - 6, by omega⟩ + A 1 ⟨j.1 - 6, by omega⟩ := by
            simp [a, Matrix.vecMul, dotProduct, sdSys, hj6, Pi.single_apply,
              add_mul, Finset.sum_add_distrib]
          rw [hvm]
          exact hz2 _ _ hnz0 hnz1
        rcases hc_eq with h0 | h1
        · have : j = ⟨6 + c0.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; simp [S]
        · have : j = ⟨6 + c1.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this]; simp [S]
    have hScard : S.card ≤ 4 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    exact (Finset.card_le_card hsub).trans hScard
  omega

/-- All 16 quadruples over `{1, 2} ⊆ ZMod 3`. -/
private def allVals4Z3 : List (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :=
  [1, 2].flatMap fun a ↦ [1, 2].flatMap fun b ↦
    [1, 2].flatMap fun c ↦ [1, 2].map fun d ↦ (a, b, c, d)

private lemma mem_allVals4Z3 : ∀ a b c d : ZMod 3,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → (a, b, c, d) ∈ allVals4Z3 := by decide

private def mkGolayRow (i : Fin 5) (a b c d : ZMod 3) : Fin 6 → ZMod 3 :=
  match i.1 with
  | 0 => ![2, 0, a, b, c, d]
  | 1 => ![2, a, 0, b, c, d]
  | 2 => ![2, a, b, 0, c, d]
  | 3 => ![2, a, b, c, 0, d]
  | _ => ![2, a, b, c, d, 0]

/-- Candidate rows `1..5` (normalized with `v 0 = 2`, `v (i + 1) = 0`, all other entries nonzero,
and orthogonal to `(0, 1, 1, 1, 1, 1)`) for the $6 \times 6$ ternary Golay parity submatrix. -/
private def golayCands (i : Fin 5) : List (Fin 6 → ZMod 3) :=
  (allVals4Z3.map fun (a, b, c, d) ↦ mkGolayRow i a b c d).filter fun v ↦
    decide (v ⬝ᵥ (![(0 : ZMod 3), 1, 1, 1, 1, 1]) = 0)

private lemma mem_golayCands_of_prop (i : Fin 5) (v : Fin 6 → ZMod 3)
    (hv0 : v 0 = 2) (hvi : v i.succ = 0) (hvnz : ∀ j : Fin 6, j ≠ i.succ → v j ≠ 0)
    (horth : v ⬝ᵥ (![(0 : ZMod 3), 1, 1, 1, 1, 1]) = 0) :
    v ∈ golayCands i := by
  rw [golayCands, List.mem_filter, List.mem_map, decide_eq_true_eq]
  refine ⟨?_, horth⟩
  fin_cases i
  · exact ⟨(v 2, v 3, v 4, v 5), mem_allVals4Z3 _ _ _ _ (hvnz 2 (by decide))
      (hvnz 3 (by decide)) (hvnz 4 (by decide)) (hvnz 5 (by decide)),
      funext fun j ↦ by fin_cases j <;> simp [mkGolayRow, hv0, show v 1 = 0 from hvi]⟩
  · exact ⟨(v 1, v 3, v 4, v 5), mem_allVals4Z3 _ _ _ _ (hvnz 1 (by decide))
      (hvnz 3 (by decide)) (hvnz 4 (by decide)) (hvnz 5 (by decide)),
      funext fun j ↦ by fin_cases j <;> simp [mkGolayRow, hv0, show v 2 = 0 from hvi]⟩
  · exact ⟨(v 1, v 2, v 4, v 5), mem_allVals4Z3 _ _ _ _ (hvnz 1 (by decide))
      (hvnz 2 (by decide)) (hvnz 4 (by decide)) (hvnz 5 (by decide)),
      funext fun j ↦ by fin_cases j <;> simp [mkGolayRow, hv0, show v 3 = 0 from hvi]⟩
  · exact ⟨(v 1, v 2, v 3, v 5), mem_allVals4Z3 _ _ _ _ (hvnz 1 (by decide))
      (hvnz 2 (by decide)) (hvnz 3 (by decide)) (hvnz 5 (by decide)),
      funext fun j ↦ by fin_cases j <;> simp [mkGolayRow, hv0, show v 4 = 0 from hvi]⟩
  · exact ⟨(v 1, v 2, v 3, v 4), mem_allVals4Z3 _ _ _ _ (hvnz 1 (by decide))
      (hvnz 2 (by decide)) (hvnz 3 (by decide)) (hvnz 4 (by decide)),
      funext fun j ↦ by fin_cases j <;> simp [mkGolayRow, hv0, show v 5 = 0 from hvi]⟩

/-- Permutations (and their inverses) on `Fin 6` realizing all normalized orthogonal
completions up to simultaneous row/column permutation. -/
private def golayPerms : List ((Fin 6 → Fin 6) × (Fin 6 → Fin 6)) := [
  (![0, 1, 2, 5, 3, 4], ![0, 1, 2, 4, 5, 3]),
  (![0, 1, 2, 5, 4, 3], ![0, 1, 2, 5, 4, 3]),
  (![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4]),
  (![0, 1, 2, 4, 5, 3], ![0, 1, 2, 5, 3, 4]),
  (![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5]),
  (![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 3, 5]),
  (![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 5, 4]),
  (![0, 1, 3, 5, 2, 4], ![0, 1, 4, 2, 5, 3]),
  (![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5]),
  (![0, 1, 3, 5, 4, 2], ![0, 1, 5, 2, 4, 3]),
  (![0, 1, 3, 4, 2, 5], ![0, 1, 4, 2, 3, 5]),
  (![0, 1, 3, 4, 5, 2], ![0, 1, 5, 2, 3, 4])]

private lemma golayPerms_inv : ∀ p ∈ golayPerms,
    (∀ i, p.1 (p.2 i) = i) ∧ (∀ i, p.2 (p.1 i) = i) := by
  intro p hp
  simp only [golayPerms, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Exhaustive boolean search verifying that every normalized pairwise-orthogonal `6 × 6`
completion of row `(0, 1, 1, 1, 1, 1)` matches `P` up to `golayPerms` conjugation. -/
private def checkGolayAll (P : Matrix (Fin 6) (Fin 6) (ZMod 3)) : Bool :=
  (golayCands 0).all fun r1 ↦
    (golayCands 1).all fun r2 ↦
      if r1 ⬝ᵥ r2 != 0 then true else
      (golayCands 2).all fun r3 ↦
        if r1 ⬝ᵥ r3 != 0 || r2 ⬝ᵥ r3 != 0 then true else
        (golayCands 3).all fun r4 ↦
          if r1 ⬝ᵥ r4 != 0 || r2 ⬝ᵥ r4 != 0 || r3 ⬝ᵥ r4 != 0 then true else
          (golayCands 4).all fun r5 ↦
            if r1 ⬝ᵥ r5 != 0 || r2 ⬝ᵥ r5 != 0 ||
               r3 ⬝ᵥ r5 != 0 || r4 ⬝ᵥ r5 != 0 then true else
            golayPerms.any fun p ↦
              decide (∀ (r c : Fin 6),
                (![![(0 : ZMod 3), 1, 1, 1, 1, 1], r1, r2, r3, r4, r5] :
                  Fin 6 → Fin 6 → ZMod 3) r c = P (p.1 r) (p.1 c))

lemma table8_E3_exhaustive_n12_aux
    (G : Matrix (Fin 6) (Fin 12) (ZMod 3)) (P : Matrix (Fin 6) (Fin 6) (ZMod 3))
    (hdim : Module.finrank (ZMod 3) G.generatedBy = 6)
    (hG_left : ∀ (i j : Fin 6), G i ⟨j.1, by omega⟩ = if i = j then 1 else 0)
    (hG_right : ∀ (i j : Fin 6), G i ⟨6 + j.1, by omega⟩ = P i j)
    (hP_eq : P = Matrix.of ![![0, 1, 1, 1, 1, 1], ![2, 0, 1, 2, 2, 1],
      ![2, 1, 0, 1, 2, 2], ![2, 2, 1, 0, 1, 2], ![2, 2, 2, 1, 0, 1],
      ![2, 1, 2, 2, 1, 0]])
    (C : EpCode 3 (Fin 12)) (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 3 G)) := by
  have hfree : IsFreeEpCode C := hSD.isFreeEpCode
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  obtain ⟨hk1, h2k, hkd⟩ := resCode_leftSD_bounds hSD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 3) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 h2k hkd
  have hk6 : k = 6 := by omega
  subst hk6
  obtain ⟨A, hmeq, hgram, hmin⟩ :=
    exists_sdSys_of_isSelfDual (p := 3) (k := 6) (dmin := 6) (Or.inr rfl) (D := resCode C)
      hk hres_sd hkd
  have hwt : ∀ i : Fin 6, hammingNorm (A.row i) = 5 := fun i ↦ by
    have hge := hmin (Pi.single i (1 : ZMod 3))
      (fun h0 ↦ by have h1 := congrFun h0 i; simp at h1)
    have hveq : Matrix.vecMul (Pi.single i (1 : ZMod 3)) (sdSys A) = (sdSys A).row i := by
      funext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_ite_eq']
    rw [hveq, sdSys_row_hammingNorm] at hge
    have h3dvd := three_dvd_hammingNorm_of_dot_zero_zmod3 _ (sdSys_gram_dot A hgram i i)
    rw [sdSys_row_hammingNorm] at h3dvd
    have hle : hammingNorm (A.row i) ≤ 6 := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun c : Fin 6 ↦ A.row i c ≠ 0)
    omega
  have hz_uniq : ∀ i : Fin 6, ∃! c : Fin 6, A i c = 0 := fun i ↦ by
    have hz_card : (Finset.univ.filter fun c : Fin 6 ↦ A i c = 0).card = 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun c : Fin 6 ↦ A i c = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hcomp
      have hw : (Finset.univ.filter fun c : Fin 6 ↦ ¬ A i c = 0).card = 5 := by
        rw [← hwt i, hammingNorm]; congr 1
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hz_card
    have hcmem : c ∈ Finset.univ.filter fun c : Fin 6 ↦ A i c = 0 := by
      rw [hc]; exact Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_filter.mp hcmem).2, fun d hd ↦ ?_⟩
    have hm : d ∈ Finset.univ.filter fun c : Fin 6 ↦ A i c = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
    rw [hc, Finset.mem_singleton] at hm
    exact hm
  choose z hz hz_u using hz_uniq
  have hz_inj : Function.Injective z := by
    intro i₁ i₂ hzeq
    by_contra hne
    let S₁ : Finset (Fin 6) := Finset.univ.filter fun c ↦ c ≠ z i₁ ∧ A i₁ c = A i₂ c
    let S₂ : Finset (Fin 6) := Finset.univ.filter fun c ↦ c ≠ z i₁ ∧ A i₁ c = -A i₂ c
    have hz3 : ∀ u v : ZMod 3, u ≠ 0 → v ≠ 0 → u = v ∨ u = -v := by decide
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun c _ h1 h2 ↦ by
      have h20 : A i₂ c = 0 := by
        have hsum := congrArg (· + A i₂ c) (h1.2.symm.trans h2.2)
        have htwo : ∀ x : ZMod 3, x + x = 0 → x = 0 := by decide
        exact htwo _ (by simpa [add_assoc] using hsum)
      exact h1.1 (hzeq ▸ hz_u i₂ c h20)
    have hunion : S₁ ∪ S₂ = (Finset.univ.erase (z i₁)) := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, S₁, S₂]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact ⟨hc, trivial⟩
      · rintro ⟨hc, _⟩
        have h1 : A i₁ c ≠ 0 := fun h0 ↦ hc (hz_u i₁ c h0)
        have h2 : A i₂ c ≠ 0 := fun h0 ↦ hc (hzeq ▸ hz_u i₂ c h0)
        rcases hz3 _ _ h1 h2 with heq | heq
        · exact Or.inl ⟨hc, heq⟩
        · exact Or.inr ⟨hc, heq⟩
    have hsum5 : S₁.card + S₂.card = 5 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hdot0 : (A * Aᵀ) i₁ i₂ = 0 := by
      have hAA := congrArg (fun M : Matrix (Fin 6) (Fin 6) (ZMod 3) ↦ M i₁ i₂)
        (sdSys_right_mul_transpose A hgram)
      simpa [Matrix.add_apply, Matrix.one_apply_ne hne] using hAA
    have hdot_eval : (A * Aᵀ) i₁ i₂ = (S₁.card : ZMod 3) + 2 * (S₂.card : ZMod 3) := by
      have hsq1 : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
      have hsq2 : ∀ x : ZMod 3, x ≠ 0 → (-x) * x = 2 := by decide
      rw [Matrix.mul_apply]
      have hsplit : ∑ c : Fin 6, A i₁ c * Aᵀ c i₂ =
          (∑ c ∈ S₁, A i₁ c * A i₂ c) + (∑ c ∈ S₂, A i₁ c * A i₂ c) := by
        rw [← Finset.sum_union hdisj, hunion,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (z i₁))]
        simp [hz i₁]
      rw [hsplit]
      have hs1 : ∑ c ∈ S₁, A i₁ c * A i₂ c = (S₁.card : ZMod 3) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have h1 := (Finset.mem_filter.mp hc).2
        rw [h1.2]
        exact hsq1 _ (fun h0 ↦ h1.1 (hzeq ▸ hz_u i₂ c h0))
      have hs2 : ∑ c ∈ S₂, A i₁ c * A i₂ c = 2 * (S₂.card : ZMod 3) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have h2 := (Finset.mem_filter.mp hc).2
        rw [h2.2, mul_one]
        exact hsq2 _ (fun h0 ↦ h2.1 (hzeq ▸ hz_u i₂ c h0))
      rw [hs1, hs2]
    have hcard_cases : S₁.card = 4 ∨ S₂.card = 4 := by
      rw [hdot_eval] at hdot0
      have hmod : ∀ a b : Fin 6, a.1 + b.1 = 5 →
          ((a.1 : ZMod 3) + 2 * (b.1 : ZMod 3)) = 0 → a.1 = 4 ∨ b.1 = 4 := by decide
      exact hmod ⟨S₁.card, by omega⟩ ⟨S₂.card, by omega⟩ hsum5 hdot0
    rcases hcard_cases with h4 | h4
    · let v : Fin 6 → ZMod 3 := Pi.single i₁ 1 - Pi.single i₂ 1
      have hv0 : v ≠ 0 :=
        fun h0 ↦ by have h1 := congrFun h0 i₁; simp [v, hne] at h1
      have hge := hmin v hv0
      let R : Finset (Fin 12) := Finset.univ.filter fun j : Fin 12 ↦ Matrix.vecMul v (sdSys A) j ≠ 0
      have hdis : S₁ ⊆ Finset.univ.erase (z i₁) := fun c hc ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ _⟩
      obtain ⟨c_rem, hc_rem⟩ : ∃ c_rem : Fin 6, ∀ c : Fin 6, c ≠ z i₁ → c ∉ S₁ → c = c_rem := by
        have hdiff : ((Finset.univ.erase (z i₁)) \ S₁).card = 1 := by
          rw [Finset.card_sdiff_of_subset hdis,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, h4]
        obtain ⟨c_rem, hc_eq⟩ := Finset.card_eq_one.mp hdiff
        refine ⟨c_rem, fun c hc1 hc2 ↦ ?_⟩
        have hm : c ∈ (Finset.univ.erase (z i₁)) \ S₁ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ _⟩, hc2⟩
        rw [hc_eq, Finset.mem_singleton] at hm; exact hm
      have hRsub : R ⊆ {⟨i₁.1, by omega⟩, ⟨i₂.1, by omega⟩, ⟨6 + c_rem.1, by omega⟩} := by
        intro j hj
        have hnz := (Finset.mem_filter.mp hj).2
        by_cases hj6 : j.1 < 6
        · have hjv : j.1 = i₁.1 ∨ j.1 = i₂.1 := by
            by_contra h12; push Not at h12; apply hnz
            rw [Matrix.vecMul, dotProduct]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp only [sdSys, hj6, ↓reduceDIte]
            split_ifs with hx
            · have hx1 : x ≠ i₁ := fun h ↦ by subst h; exact h12.1 hx.symm
              have hx2 : x ≠ i₂ := fun h ↦ by subst h; exact h12.2 hx.symm
              simp [v, hx1, hx2]
            · simp
          rcases hjv with h0 | h1
          · rw [show j = ⟨i₁.1, by omega⟩ from Fin.ext h0]; simp
          · rw [show j = ⟨i₂.1, by omega⟩ from Fin.ext h1]; simp
        · let c : Fin 6 := ⟨j.1 - 6, by omega⟩
          have hc_eq : c = c_rem := by
            refine hc_rem c (fun hz0 ↦ hnz ?_) (fun hs ↦ hnz ?_)
            · have hm : Matrix.vecMul v (sdSys A) j = A i₁ c - A i₂ c := by
                simp [v, Matrix.vecMul, dotProduct, sdSys, hj6, c, Pi.single_apply,
                  sub_mul, Finset.sum_sub_distrib]
              rw [hm, hz0, hz i₁, hzeq, hz i₂, sub_self]
            · have hm : Matrix.vecMul v (sdSys A) j = A i₁ c - A i₂ c := by
                simp [v, Matrix.vecMul, dotProduct, sdSys, hj6, c, Pi.single_apply,
                  sub_mul, Finset.sum_sub_distrib]
              rw [hm, (Finset.mem_filter.mp hs).2.2, sub_self]
          have hc_val : j.1 - 6 = c_rem.1 := congrArg Fin.val hc_eq
          have hj_eq : j = ⟨6 + c_rem.1, by omega⟩ :=
            Fin.ext (show j.1 = 6 + c_rem.1 by omega)
          rw [hj_eq]; simp
      have hRle : hammingNorm (Matrix.vecMul v (sdSys A)) ≤ 3 :=
        (Finset.card_le_card hRsub).trans ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      omega
    · let v : Fin 6 → ZMod 3 := Pi.single i₁ 1 + Pi.single i₂ 1
      have hv0 : v ≠ 0 :=
        fun h0 ↦ by have h1 := congrFun h0 i₁; simp [v, hne] at h1
      have hge := hmin v hv0
      let R : Finset (Fin 12) := Finset.univ.filter fun j : Fin 12 ↦ Matrix.vecMul v (sdSys A) j ≠ 0
      have hdis : S₂ ⊆ Finset.univ.erase (z i₁) := fun c hc ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ _⟩
      obtain ⟨c_rem, hc_rem⟩ : ∃ c_rem : Fin 6, ∀ c : Fin 6, c ≠ z i₁ → c ∉ S₂ → c = c_rem := by
        have hdiff : ((Finset.univ.erase (z i₁)) \ S₂).card = 1 := by
          rw [Finset.card_sdiff_of_subset hdis,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, h4]
        obtain ⟨c_rem, hc_eq⟩ := Finset.card_eq_one.mp hdiff
        refine ⟨c_rem, fun c hc1 hc2 ↦ ?_⟩
        have hm : c ∈ (Finset.univ.erase (z i₁)) \ S₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ _⟩, hc2⟩
        rw [hc_eq, Finset.mem_singleton] at hm; exact hm
      have hRsub : R ⊆ {⟨i₁.1, by omega⟩, ⟨i₂.1, by omega⟩, ⟨6 + c_rem.1, by omega⟩} := by
        intro j hj
        have hnz := (Finset.mem_filter.mp hj).2
        by_cases hj6 : j.1 < 6
        · have hjv : j.1 = i₁.1 ∨ j.1 = i₂.1 := by
            by_contra h12; push Not at h12; apply hnz
            rw [Matrix.vecMul, dotProduct]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            simp only [sdSys, hj6, ↓reduceDIte]
            split_ifs with hx
            · have hx1 : x ≠ i₁ := fun h ↦ by subst h; exact h12.1 hx.symm
              have hx2 : x ≠ i₂ := fun h ↦ by subst h; exact h12.2 hx.symm
              simp [v, hx1, hx2]
            · simp
          rcases hjv with h0 | h1
          · rw [show j = ⟨i₁.1, by omega⟩ from Fin.ext h0]; simp
          · rw [show j = ⟨i₂.1, by omega⟩ from Fin.ext h1]; simp
        · let c : Fin 6 := ⟨j.1 - 6, by omega⟩
          have hc_eq : c = c_rem := by
            refine hc_rem c (fun hz0 ↦ hnz ?_) (fun hs ↦ hnz ?_)
            · have hm : Matrix.vecMul v (sdSys A) j = A i₁ c + A i₂ c := by
                simp [v, Matrix.vecMul, dotProduct, sdSys, hj6, c, Pi.single_apply,
                  add_mul, Finset.sum_add_distrib]
              rw [hm, hz0, hz i₁, hzeq, hz i₂, add_zero]
            · have hm : Matrix.vecMul v (sdSys A) j = A i₁ c + A i₂ c := by
                simp [v, Matrix.vecMul, dotProduct, sdSys, hj6, c, Pi.single_apply,
                  add_mul, Finset.sum_add_distrib]
              rw [hm, (Finset.mem_filter.mp hs).2.2, neg_add_cancel]
          have hc_val : j.1 - 6 = c_rem.1 := congrArg Fin.val hc_eq
          have hj_eq : j = ⟨6 + c_rem.1, by omega⟩ :=
            Fin.ext (show j.1 = 6 + c_rem.1 by omega)
          rw [hj_eq]; simp
      have hRle : hammingNorm (Matrix.vecMul v (sdSys A)) ≤ 3 :=
        (Finset.card_le_card hRsub).trans ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
      omega
  let eR : Equiv.Perm (Fin 6) := Equiv.ofBijective z
    ((Fintype.bijective_iff_injective_and_card z).mpr ⟨hz_inj, rfl⟩)
  let B : Matrix (Fin 6) (Fin 6) (ZMod 3) := fun i c ↦ A i (eR c)
  have hB_diag : ∀ i : Fin 6, B i i = 0 := fun i ↦ hz i
  have hB_nz : ∀ i c : Fin 6, c ≠ i → B i c ≠ 0 := fun i c hc h0 ↦
    hc (eR.injective (hz_u i (eR c) h0))
  have hB_orth : ∀ i j : Fin 6, i ≠ j → B.row i ⬝ᵥ B.row j = 0 := fun i j hij ↦ by
    have hAA := congrArg (fun M : Matrix (Fin 6) (Fin 6) (ZMod 3) ↦ M i j)
      (sdSys_right_mul_transpose A hgram)
    simp only [Matrix.add_apply, Matrix.one_apply_ne hij, add_zero, Matrix.zero_apply] at hAA
    rw [← hAA, dotProduct, Matrix.mul_apply]
    simp only [B, Matrix.transpose_apply]
    exact Equiv.sum_comp eR (fun x ↦ A i x * A j x)
  let cR : Fin 6 → (ZMod 3)ˣ := fun j ↦
    if hj : j = 0 then 1 else Units.mk0 (B 0 j)⁻¹ (inv_ne_zero (hB_nz 0 j hj))
  let B₁ : Matrix (Fin 6) (Fin 6) (ZMod 3) := fun i j ↦ (cR j : ZMod 3) * B i j
  have hB1_row0 : ∀ j : Fin 6, B₁ 0 j = if j = 0 then 0 else 1 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [B₁, hB_diag 0]
    · simp [B₁, cR, hj, inv_mul_cancel₀ (hB_nz 0 j hj)]
  have hB1_nz : ∀ i c : Fin 6, c ≠ i → B₁ i c ≠ 0 := fun i c hc ↦
    mul_ne_zero (cR c).ne_zero (hB_nz i c hc)
  have hB1_orth : ∀ i j : Fin 6, i ≠ j → B₁.row i ⬝ᵥ B₁.row j = 0 := fun i j hij ↦ by
    have hsq1 : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) * (u : ZMod 3) = 1 := fun u ↦ by
      have h : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := by decide
      exact h _ u.ne_zero
    have hdot := hB_orth i j hij
    rw [← hdot, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [B₁, Matrix.row_apply]
    calc ((cR c : ZMod 3) * B i c) * ((cR c : ZMod 3) * B j c)
        = ((cR c : ZMod 3) * (cR c : ZMod 3)) * (B i c * B j c) := by ring
      _ = B i c * B j c := by rw [hsq1, one_mul]
  let cL : Fin 6 → (ZMod 3)ˣ := fun i ↦
    if hi : i = 0 then 1
    else Units.mk0 (2 * (B₁ i 0)⁻¹)
      (mul_ne_zero (by decide) (inv_ne_zero (hB1_nz i 0 (Ne.symm hi))))
  let B₂ : Matrix (Fin 6) (Fin 6) (ZMod 3) := fun i j ↦ (cL i : ZMod 3) * B₁ i j
  have hB2_row0 : B₂.row 0 = ![0, 1, 1, 1, 1, 1] := by
    ext j
    change (cL 0 : ZMod 3) * B₁ 0 j = ![0, 1, 1, 1, 1, 1] j
    fin_cases j <;> simp [cL, hB1_row0]
  have hB2_col0 : ∀ i : Fin 5, B₂ i.succ 0 = 2 := fun i ↦ by
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [B₂, cL, hne, mul_assoc, inv_mul_cancel₀ (hB1_nz i.succ 0 hne.symm)]
  have hB2_diag : ∀ i : Fin 5, B₂ i.succ i.succ = 0 := fun i ↦ by
    simp [B₂, B₁, hB_diag i.succ]
  have hB2_nz : ∀ i : Fin 5, ∀ j : Fin 6, j ≠ i.succ → B₂ i.succ j ≠ 0 := fun i j hj ↦
    mul_ne_zero (cL i.succ).ne_zero (hB1_nz i.succ j hj)
  have hB2_orth : ∀ i j : Fin 6, i ≠ j → B₂.row i ⬝ᵥ B₂.row j = 0 := fun i j hij ↦ by
    have hdot := hB1_orth i j hij
    change (∑ c : Fin 6, B₁ i c * B₁ j c) = 0 at hdot
    change (∑ c : Fin 6, B₂ i c * B₂ j c) = 0
    have hpull : (∑ c : Fin 6, B₂ i c * B₂ j c) =
        (cL i : ZMod 3) * (cL j : ZMod 3) * ∑ c : Fin 6, B₁ i c * B₁ j c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by dsimp [B₂]; ring
    rw [hpull, hdot, mul_zero]
  have hB2_mem : ∀ i : Fin 5, B₂.row i.succ ∈ golayCands i := fun i ↦
    mem_golayCands_of_prop i (B₂.row i.succ) (hB2_col0 i) (hB2_diag i) (hB2_nz i)
      (by rw [← hB2_row0]; exact hB2_orth i.succ 0 (Fin.succ_ne_zero i))
  have hcall : checkGolayAll P = true := hP_eq ▸ (by decide)
  simp only [checkGolayAll, List.all_eq_true] at hcall
  have hres1 := hcall _ (hB2_mem 0) _ (hB2_mem 1)
  have h12 : (B₂.row (0 : Fin 5).succ ⬝ᵥ B₂.row (1 : Fin 5).succ != 0) = false := by
    rw [hB2_orth _ _ (by decide)]; rfl
  simp only [h12, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hres1
  have hres2 := hres1 _ (hB2_mem 2)
  have h13 : (B₂.row (0 : Fin 5).succ ⬝ᵥ B₂.row (2 : Fin 5).succ != 0 ||
      B₂.row (1 : Fin 5).succ ⬝ᵥ B₂.row (2 : Fin 5).succ != 0) = false := by
    rw [hB2_orth _ _ (by decide), hB2_orth _ _ (by decide)]; rfl
  simp only [h13, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hres2
  have hres3 := hres2 _ (hB2_mem 3)
  have h14 : (B₂.row (0 : Fin 5).succ ⬝ᵥ B₂.row (3 : Fin 5).succ != 0 ||
      B₂.row (1 : Fin 5).succ ⬝ᵥ B₂.row (3 : Fin 5).succ != 0 ||
      B₂.row (2 : Fin 5).succ ⬝ᵥ B₂.row (3 : Fin 5).succ != 0) = false := by
    rw [hB2_orth _ _ (by decide), hB2_orth _ _ (by decide), hB2_orth _ _ (by decide)]; rfl
  simp only [h14, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hres3
  have hres4 := hres3 _ (hB2_mem 4)
  have h15 : (B₂.row (0 : Fin 5).succ ⬝ᵥ B₂.row (4 : Fin 5).succ != 0 ||
      B₂.row (1 : Fin 5).succ ⬝ᵥ B₂.row (4 : Fin 5).succ != 0 ||
      B₂.row (2 : Fin 5).succ ⬝ᵥ B₂.row (4 : Fin 5).succ != 0 ||
      B₂.row (3 : Fin 5).succ ⬝ᵥ B₂.row (4 : Fin 5).succ != 0) = false := by
    rw [hB2_orth _ _ (by decide), hB2_orth _ _ (by decide), hB2_orth _ _ (by decide),
      hB2_orth _ _ (by decide)]; rfl
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at hres4
  obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hres4
  rw [decide_eq_true_eq] at hp_eq
  obtain ⟨hp1, hp2⟩ := golayPerms_inv p hp_mem
  have hB2_eq_vec : ∀ r c : Fin 6, B₂ r c = P (p.1 r) (p.1 c) := fun r c ↦ by
    fin_cases r
    · have h0c := hp_eq 0 c; dsimp at h0c
      exact (congrFun hB2_row0 c).trans h0c
    · exact hp_eq 1 c
    · exact hp_eq 2 c
    · exact hp_eq 3 c
    · exact hp_eq 4 c
    · exact hp_eq 5 c
  let inv12 : Fin 12 → Fin 12 := fun j ↦
    if hj : j.1 < 6 then ⟨(p.2 ⟨j.1, hj⟩).1, by omega⟩
    else ⟨6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1, by omega⟩
  let perm12 : Fin 12 → Fin 12 := fun j ↦
    if hj : j.1 < 6 then ⟨(p.1 ⟨j.1, hj⟩).1, by omega⟩
    else ⟨6 + (p.1 (eR.symm ⟨j.1 - 6, by omega⟩)).1, by omega⟩
  have hperm12 : ∀ j, perm12 (inv12 j) = j := fun j ↦ by
    by_cases hj : j.1 < 6
    · have hlt : (p.2 ⟨j.1, hj⟩).1 < 6 := (p.2 ⟨j.1, hj⟩).isLt
      simp only [perm12, inv12, hj, ↓reduceDIte, hlt, Fin.eta, hp1]
    · have hge : ¬ 6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 < 6 := by omega
      simp only [perm12, inv12, hj, ↓reduceDIte, hge,
        show 6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 - 6 =
          (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 by omega,
        Fin.eta, Equiv.symm_apply_apply, hp1]
      ext; dsimp; omega
  have hinv12 : ∀ j, inv12 (perm12 j) = j := fun j ↦ by
    by_cases hj : j.1 < 6
    · have hlt : (p.1 ⟨j.1, hj⟩).1 < 6 := (p.1 ⟨j.1, hj⟩).isLt
      simp only [perm12, inv12, hj, ↓reduceDIte, hlt, Fin.eta, hp2]
    · have hge : ¬ 6 + (p.1 (eR.symm ⟨j.1 - 6, by omega⟩)).1 < 6 := by omega
      simp only [perm12, inv12, hj, ↓reduceDIte, hge,
        show 6 + (p.1 (eR.symm ⟨j.1 - 6, by omega⟩)).1 - 6 =
          (p.1 (eR.symm ⟨j.1 - 6, by omega⟩)).1 by omega,
        Fin.eta, hp2, Equiv.apply_symm_apply]
      ext; dsimp; omega
  let u12 : Fin 12 → Bool := fun j ↦
    if hj : j.1 < 6 then ((cL ⟨j.1, hj⟩ : ZMod 3) == 1)
    else ((cR (eR.symm ⟨j.1 - 6, by omega⟩) : ZMod 3) == 1)
  have hu_spec : ∀ u : (ZMod 3)ˣ,
      (if (u : ZMod 3) == 1 then (1 : ZMod 3) else -1) = (u : ZMod 3) := fun u ↦ by
    have h2 : ∀ z : ZMod 3, z ≠ 0 → (if z == 1 then (1 : ZMod 3) else -1) = z := by decide
    exact h2 _ u.ne_zero
  let C_coeff : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
    fun r k ↦ if k = p.1 r then (cL r : ZMod 3)⁻¹ else 0
  refine epMonomialEquiv_of_isFree_resCode hfree G (hmeq.trans ?_)
  refine sdSys_perm_equiv A G hdim u12 perm12 inv12 hperm12 hinv12 C_coeff ?_
  intro i j
  have hsum : ∑ k : Fin 6, C_coeff i k * G k j = (cL i : ZMod 3)⁻¹ * G (p.1 i) j := by
    rw [Finset.sum_eq_single (p.1 i)]
    · simp only [C_coeff, ↓reduceIte]
    · intro k _ hk; simp only [C_coeff, hk, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases hj : j.1 < 6
  · have hlt : (p.2 ⟨j.1, hj⟩).1 < 6 := (p.2 ⟨j.1, hj⟩).isLt
    have hinv_j : inv12 j = ⟨(p.2 ⟨j.1, hj⟩).1, by omega⟩ := by
      simp only [inv12, hj, ↓reduceDIte]
    have hu_eq : (if u12 (inv12 j) then (1 : ZMod 3) else -1) =
        (cL (p.2 ⟨j.1, hj⟩) : ZMod 3) := by
      have hu' : u12 (inv12 j) = ((cL (p.2 ⟨j.1, hj⟩) : ZMod 3) == 1) := by
        simp only [u12, hinv_j, hlt, ↓reduceDIte, Fin.eta]
      rw [hu']; exact hu_spec _
    have hsys_eq : sdSys A i (inv12 j) = if i = p.2 ⟨j.1, hj⟩ then 1 else 0 := by
      simp only [sdSys, hinv_j, hlt, ↓reduceDIte, Fin.ext_iff]
    have hrhs_eq : G (p.1 i) j = if p.1 i = ⟨j.1, hj⟩ then 1 else 0 := by
      simpa only using hG_left (p.1 i) ⟨j.1, hj⟩
    rw [hu_eq, hsys_eq, hrhs_eq]
    by_cases hij : i = p.2 ⟨j.1, hj⟩
    · have hz3 : ∀ z : ZMod 3, z ≠ 0 → z = z⁻¹ := fun z hz ↦ by
        have hcases : z.val < 3 := ZMod.val_lt z
        have hne : z.val ≠ 0 := fun h ↦ hz (by rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
        rcases (show z.val = 1 ∨ z.val = 2 by omega) with hv | hv
        · have h1 : z = 1 := by rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_one]
          rw [h1, inv_one]
        · have h2 : z = 2 := by rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_ofNat]
          rw [h2]; exact (inv_eq_of_mul_eq_one_left (by decide : (2 : ZMod 3) * 2 = 1)).symm
      simp only [hij, hp1, ↓reduceIte, mul_one]
      exact hz3 _ (cL _).ne_zero
    · have hp_nij : p.1 i ≠ ⟨j.1, hj⟩ := fun h ↦ hij (by
        have := congrArg p.2 h; rwa [hp2] at this)
      simp only [hij, hp_nij, ↓reduceIte, mul_zero]
  · have hge : ¬ (inv12 j).1 < 6 := by simp only [inv12, hj, ↓reduceDIte]; omega
    have hinv_j : inv12 j = ⟨6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1, by omega⟩ := by
      simp only [inv12, hj, ↓reduceDIte]
    have hsub : (inv12 j).1 - 6 = (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 := by
      simp only [inv12, hj, ↓reduceDIte, Fin.val_mk]; omega
    have hu_eq : (if u12 (inv12 j) then (1 : ZMod 3) else -1) =
        (cR (p.2 ⟨j.1 - 6, by omega⟩) : ZMod 3) := by
      have hnotlt : ¬ 6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 < 6 := by omega
      have hu' : u12 (inv12 j) = ((cR (p.2 ⟨j.1 - 6, by omega⟩) : ZMod 3) == 1) := by
        simp only [u12, hinv_j, hnotlt, ↓reduceDIte,
          show 6 + (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 - 6 =
            (eR (p.2 ⟨j.1 - 6, by omega⟩)).1 by omega,
          Fin.eta, Equiv.symm_apply_apply]
      rw [hu']; exact hu_spec _
    have hsys_eq : sdSys A i (inv12 j) = B i (p.2 ⟨j.1 - 6, by omega⟩) := by
      simp only [sdSys, hge, ↓reduceDIte, B, show (⟨(inv12 j).1 - 6, by omega⟩ : Fin 6) =
        eR (p.2 ⟨j.1 - 6, by omega⟩) from Fin.ext hsub]
    have hrhs_eq : G (p.1 i) j = P (p.1 i) ⟨j.1 - 6, by omega⟩ := by
      have := hG_right (p.1 i) ⟨j.1 - 6, by omega⟩
      simpa only [show 6 + (j.1 - 6) = j.1 by omega, Fin.eta] using this
    have hB2_use := hB2_eq_vec i (p.2 ⟨j.1 - 6, by omega⟩)
    rw [hp1] at hB2_use
    have hB2_expand : B₂ i (p.2 ⟨j.1 - 6, by omega⟩) =
        (cL i : ZMod 3) * ((cR (p.2 ⟨j.1 - 6, by omega⟩) : ZMod 3) *
          B i (p.2 ⟨j.1 - 6, by omega⟩)) := rfl
    rw [hu_eq, hsys_eq, hrhs_eq, ← hB2_use, hB2_expand, ← mul_assoc,
      inv_mul_cancel₀ (cL i).ne_zero, one_mul]

lemma twoSidedSD_dist_bounds {p n : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hSD : IsTwoSidedSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    Even n ∧ 2 * Module.finrank (ZMod p) (resCode C) ≤ n ∧
    n ≤ 2 * Set.hammingMinDist (C : Set (Fin n → Ep p)) := by
  have hev := even_card_and_even_m2_of_isEpMDS_or_isEpAMDS_of_isTwoSidedSelfDual hSD hclass
  have hqsd := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hSD
  obtain ⟨_, htor⟩ := (isQuasiSelfDual_iff_resCode_torCode C).mp hqsd
  have hsum := Submodule.finrank_add_finrank_euclideanDual (resCode C)
  have hle : Module.finrank (ZMod p) (resCode C) ≤
      Module.finrank (ZMod p) (resCode C).euclideanDual := by
    rw [← htor]; exact Submodule.finrank_mono (resCode_le_torCode C)
  rw [Fintype.card_fin] at hev hsum
  have hd : n ≤ 2 * Set.hammingMinDist (C : Set (Fin n → Ep p)) := by
    rcases hclass with hMDS | hAMDS
    · have h := hev.1 hMDS; omega
    · have h := hev.2.1 hAMDS; omega
  exact ⟨hev.2.2.1, by omega, hd⟩

lemma isEpMonomialEquivalent_refl_local {p n : ℕ} [Fact p.Prime] (C : EpCode p (Fin n)) :
    IsEpMonomialEquivalent C C := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv]
  refine ⟨fun _ ↦ 1, Equiv.refl _, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨x, hx, ?_⟩
    funext j
    simp
  · rintro ⟨x₁, hx₁, rfl⟩
    convert hx₁ using 1
    funext j
    simp

lemma twoSidedSD_free_of_two_mul_finrank_eq
    {p n : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hSD : IsTwoSidedSelfDual C) (h2k : 2 * Module.finrank (ZMod p) (resCode C) = n) :
    IsLeftSelfDual C := by
  have hqsd := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hSD
  obtain ⟨hso, htor⟩ := (isQuasiSelfDual_iff_resCode_torCode C).mp hqsd
  have hres_sd : (resCode C).IsSelfDual :=
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
      ⟨hso, by simpa [Fintype.card_fin] using h2k⟩
  have hfree : IsFreeEpCode C := by
    rw [isFreeEpCode_iff, htor]
    exact Submodule.isSelfDual_iff.mp hres_sd
  exact (isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mpr ⟨hfree, hres_sd⟩

lemma table9_E2_n6_nonfree_impossible
    {C : EpCode 2 (Fin 6)} (hSD : IsTwoSidedSelfDual C)
    (hclass : IsEpMDS C ∨ IsEpAMDS C)
    (hk_lt : Module.finrank (ZMod 2) (resCode C) < 3) : False := by
  have hnd := (twoSidedSD_dist_bounds hSD hclass).2.2
  have hqsd := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hSD
  obtain ⟨_, htor⟩ := (isQuasiSelfDual_iff_resCode_torCode C).mp hqsd
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk_lt
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hbot : resCode C = ⊥ := Submodule.finrank_eq_zero.mp hk
    have htop : torCode C = ⊤ := by rw [htor, hbot, Submodule.euclideanDual_bot_eq_top]
    have hCtop : C = ofResTor ⊥ ⊤ bot_le := by
      ext x
      change x ∈ C ↔ x ∈ ofResTor ⊥ ⊤ bot_le
      rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hbot, htop]
    have hrsd : IsRightSelfDual C := (isRightSelfDual_iff_eq_tTop C).mpr hCtop
    have hd1 := (card_and_hammingMinDist_of_isRightSelfDual hrsd).2
    omega
  · have hwt2 : ∃ w ∈ (resCode C).euclideanDual, w ≠ 0 ∧ hammingNorm w ≤ 2 := by
      have hne_bot : resCode C ≠ ⊥ := fun h0 ↦ by have := h0 ▸ hk; simp at this
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
        by_contra h; push Not at h; exact hne_bot ((Submodule.eq_bot_iff _).mpr h)
      have hspan : Submodule.span (ZMod 2) {v} = resCode C :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
          (by rw [finrank_span_singleton hv0, hk])
      by_cases hex0 : ∃ j : Fin 6, v j = 0
      · rcases hex0 with ⟨j, hj⟩
        let w : Fin 6 → ZMod 2 := fun i ↦ if i = j then 1 else 0
        refine ⟨w, ?_, fun h0 ↦ by have h1 := congrFun h0 j; simp [w] at h1, ?_⟩
        · rw [Submodule.mem_euclideanDual, ← hspan]
          intro u hu; rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          simp [w, dotProduct, hj]
        · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ w i ≠ 0) = {j} := by
            ext i; simp [w]
          rw [hammingNorm, hflt, Finset.card_singleton]; decide
      · push Not at hex0
        have hv01 : v 0 = v 1 := by
          have hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact (hz2 _ (hex0 0)).trans (hz2 _ (hex0 1)).symm
        let w : Fin 6 → ZMod 2 := fun i ↦ (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)
        refine ⟨w, ?_, fun h0 ↦ by have h1 := congrFun h0 0; simp [w] at h1, ?_⟩
        · rw [Submodule.mem_euclideanDual, ← hspan]
          intro u hu; rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          have hs : (c • v) ⬝ᵥ w = c * v 0 + c * v 1 := by
            simp only [w, dotProduct, Pi.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_one,
              mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hs, hv01]
          have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
          exact h2 _
        · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ w i ≠ 0) ⊆ {0, 1} := by
            intro i hi; have hnz := (Finset.mem_filter.mp hi).2
            by_contra h01
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h01
            exact hnz (by simp only [w, h01.1, h01.2, ↓reduceIte, add_zero])
          exact (Finset.card_le_card hflt).trans (by simp)
    rcases hwt2 with ⟨w, hw, hw0, hwn⟩
    let t_w : Fin 6 → Ep 2 := fun j ↦ w j • Ep.tEp 2
    have hmemC : t_w ∈ C := by
      rw [mem_iff_alpha_beta, htor]
      have ha : (fun j ↦ Ep.alpha 2 (t_w j)) = 0 := by funext j; simp [t_w]
      have hb : (fun j ↦ Ep.beta 2 (t_w j)) = w := by funext j; simp [t_w]
      rw [ha, hb]
      exact ⟨Submodule.zero_mem _, hw⟩
    have htw0 : t_w ≠ 0 := fun h0 ↦ hw0 (funext fun j ↦ by
      have hb := congrArg (Ep.beta 2) (congrFun h0 j)
      simpa [t_w] using hb)
    have htw_norm : hammingNorm t_w ≤ 2 := by
      have hsub : (Finset.univ.filter fun j : Fin 6 ↦ t_w j ≠ 0) ⊆
          Finset.univ.filter fun j : Fin 6 ↦ w j ≠ 0 := by
        intro j hj
        have hnz := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hnz ?_⟩
        simp [t_w, h0]
      exact (Finset.card_le_card hsub).trans hwn
    have hle := (Set.hammingMinDist_le_hammingNorm C.zero_mem hmemC htw0).trans htw_norm
    omega
  · have hex : ∃ w ∈ (resCode C).euclideanDual, w ≠ 0 ∧ hammingNorm w ≤ 2 := by
      let b := Module.finBasis (ZMod 2) (resCode C)
      let f : Fin 6 → Fin 2 → ZMod 2 := fun j r ↦ (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) j
      by_cases hzero : ∃ j : Fin 6, f j = 0
      · rcases hzero with ⟨j, hj⟩
        let w : Fin 6 → ZMod 2 := fun i ↦ if i = j then 1 else 0
        refine ⟨w, ?_, fun h0 ↦ by have h1 := congrFun h0 j; simp [w] at h1, ?_⟩
        · rw [Submodule.mem_euclideanDual]
          intro u hu
          have hu_span : u = ∑ r : Fin 2, b.repr ⟨u, hu⟩ (Fin.cast hk.symm r) •
              (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) := by
            have hsum := b.sum_repr ⟨u, hu⟩
            have hval := congrArg Subtype.val hsum
            simpa [← (Fin.castOrderIso hk.symm).toEquiv.sum_comp] using hval.symm
          rw [hu_span]
          have hf0 : ∀ r : Fin 2, (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) j = 0 :=
            fun r ↦ congrFun hj r
          simp [w, dotProduct, Finset.sum_apply, hf0]
        · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ w i ≠ 0) ⊆ {j} := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
            by_contra hij; exact hi.2 (by simp [w, hij])
          exact (Finset.card_le_card hflt).trans (by simp)
      · push Not at hzero
        have hcard : Fintype.card { x : Fin 2 → ZMod 2 // x ≠ 0 } < Fintype.card (Fin 6) := by
          have : Fintype.card { x : Fin 2 → ZMod 2 // x ≠ 0 } = 3 := by decide
          rw [Fintype.card_fin]; omega
        let f' : Fin 6 → { x : Fin 2 → ZMod 2 // x ≠ 0 } := fun j ↦ ⟨f j, hzero j⟩
        obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hcard
        have hfeq' : f j₁ = f j₂ := congrArg Subtype.val hfeq
        let w : Fin 6 → ZMod 2 := fun i ↦ (if i = j₁ then 1 else 0) + (if i = j₂ then 1 else 0)
        refine ⟨w, ?_,
          fun h0 ↦ by have h1 := congrFun h0 j₁; simp [w, hjne] at h1, ?_⟩
        · rw [Submodule.mem_euclideanDual]
          intro u hu
          have hu_span : u = ∑ r : Fin 2, b.repr ⟨u, hu⟩ (Fin.cast hk.symm r) •
              (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) := by
            have hsum := b.sum_repr ⟨u, hu⟩
            have hval := congrArg Subtype.val hsum
            simpa [← (Fin.castOrderIso hk.symm).toEquiv.sum_comp] using hval.symm
          have hdot_b : ∀ r : Fin 2, (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) ⬝ᵥ w = 0 := by
            intro r
            have heq := congrFun hfeq' r
            simp only [f] at heq
            have hs : (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) ⬝ᵥ w =
                (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) j₁ +
                (b (Fin.cast hk.symm r) : Fin 6 → ZMod 2) j₂ := by
              simp only [w, dotProduct, mul_add, mul_ite, mul_one, mul_zero,
                Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hs, heq]
            have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
            exact h2 _
          rw [hu_span, dotProduct]
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [← Finset.mul_sum]
          have hr := hdot_b r
          rw [dotProduct] at hr
          rw [hr, mul_zero]
        · have hflt : (Finset.univ.filter fun i : Fin 6 ↦ w i ≠ 0) ⊆ {j₁, j₂} := by
            intro i hi; have hnz := (Finset.mem_filter.mp hi).2
            by_contra h01
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h01
            exact hnz (by simp only [w, h01.1, h01.2, ↓reduceIte, add_zero])
          exact (Finset.card_le_card hflt).trans (Finset.card_le_two)
    rcases hex with ⟨w, hw, hw0, hwn⟩
    let t_w : Fin 6 → Ep 2 := fun j ↦ w j • Ep.tEp 2
    have hmemC : t_w ∈ C := by
      rw [mem_iff_alpha_beta, htor]
      have ha : (fun j ↦ Ep.alpha 2 (t_w j)) = 0 := by funext j; simp [t_w]
      have hb : (fun j ↦ Ep.beta 2 (t_w j)) = w := by funext j; simp [t_w]
      rw [ha, hb]
      exact ⟨Submodule.zero_mem _, hw⟩
    have htw0 : t_w ≠ 0 := fun h0 ↦ hw0 (funext fun j ↦ by
      have hb := congrArg (Ep.beta 2) (congrFun h0 j)
      simpa [t_w] using hb)
    have htw_norm : hammingNorm t_w ≤ 2 := by
      have hsub : (Finset.univ.filter fun j : Fin 6 ↦ t_w j ≠ 0) ⊆
          Finset.univ.filter fun j : Fin 6 ↦ w j ≠ 0 := by
        intro j hj
        have hnz := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ hnz ?_⟩
        simp [t_w, h0]
      exact (Finset.card_le_card hsub).trans hwn
    have hle := (Set.hammingMinDist_le_hammingNorm C.zero_mem hmemC htw0).trans htw_norm
    omega

lemma dotProduct_vecMul_vecMul {F : Type*} [CommRing F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (a b : Fin k → F) :
    (Matrix.vecMul a G) ⬝ᵥ (Matrix.vecMul b G) = (Matrix.vecMul a (G * Gᵀ)) ⬝ᵥ b := by
  conv_lhs => rhs; rw [← Matrix.mulVec_transpose G b]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

lemma dotProduct_vecMul_vecMul_right {F : Type*} [CommRing F] {k₁ k₂ n : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n) F) (G₂ : Matrix (Fin k₂) (Fin n) F)
    (a : Fin k₁ → F) (b : Fin k₂ → F) :
    (Matrix.vecMul a G₁) ⬝ᵥ (Matrix.vecMul b G₂) = (Matrix.vecMul a (G₁ * G₂ᵀ)) ⬝ᵥ b := by
  conv_lhs => rhs; rw [← Matrix.mulVec_transpose G₂ b]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

lemma linearIndependent_row_of_mul_eq_one {F : Type*} [Ring F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (H : Matrix (Fin n) (Fin k) F) (hGH : G * H = 1) :
    LinearIndependent F G.row := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hgv : Matrix.vecMul g G = 0 := by
    funext j
    simpa [Matrix.vecMul, dotProduct] using congrFun hg j
  have hmul : g = 0 := by
    calc g = Matrix.vecMul g 1 := (Matrix.vecMul_one g).symm
      _ = Matrix.vecMul g (G * H) := by rw [hGH]
      _ = Matrix.vecMul (Matrix.vecMul g G) H := (Matrix.vecMul_vecMul g G H).symm
      _ = 0 := by rw [hgv, Matrix.zero_vecMul]
  exact fun i ↦ congrFun hmul i

lemma verify_free_leftSelfDual_mds_or_amds
    {p k n d : ℕ} [Fact p.Prime] [NeZero k]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hk2 : 2 * k = n)
    (horth : G * Gᵀ = 0)
    (hlin : LinearIndependent (ZMod p) G.row)
    (hmin : ∀ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 → d ≤ hammingNorm (Matrix.vecMul a G))
    (hex : ∃ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 ∧ hammingNorm (Matrix.vecMul a G) = d) :
    IsLeftSelfDual (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d ∧
    (k + d = n + 1 → IsEpMDS (epSpanMatrix (liftMatrix p G))) ∧
    (k + d = n → IsEpAMDS (epSpanMatrix (liftMatrix p G))) := by
  classical
  have hso : G.generatedBy.IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    intro x hx y hy
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    rcases Matrix.mem_generatedBy_iff.mp hy with ⟨b, rfl⟩
    rw [dotProduct_vecMul_vecMul G a b, horth, Matrix.vecMul_zero, zero_dotProduct]
  have hdim : Module.finrank (ZMod p) G.generatedBy = k := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
    rwa [Fintype.card_fin] at h
  have hres_sd : G.generatedBy.IsSelfDual := by
    rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq, hdim, Fintype.card_fin]
    exact ⟨hso, hk2⟩
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hSD : IsLeftSelfDual (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftSelfDual_iff_isFree_and_resCode_isSelfDual, resCode_epSpanMatrix_liftMatrix]
    exact ⟨hfree, hres_sd⟩
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank (ZMod p) (⊥ : LinearCode (ZMod p) (Fin n)) = k := hbot ▸ hdim
    simp only [finrank_bot] at h1
    exact NeZero.ne k h1.symm
  have hd_res : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod p)) = d := by
    apply le_antisymm
    · rcases hex with ⟨a, ha0, hawt⟩
      exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem G.generatedBy)
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) ha0).trans hawt.le
    · refine (Set.le_hammingMinDist_iff_hammingNorm (E := G.generatedBy.toAddSubgroup)
        (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := d)).mpr ?_
      intro u hu hu0
      rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
      exact hmin a hu0
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix]; exact hne_bot)
  have hd_C : Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d := by
    rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hd_res]
  refine ⟨hSD, hd_C, ?_, ?_⟩
  · intro hmds_eq
    rw [hSD.isEpMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hmds_eq
  · intro hamds_eq
    rw [hSD.isEpAMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isAMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hamds_eq

lemma verify_free_twoSidedSelfDual_mds_or_amds
    {p k n d : ℕ} [Fact p.Prime] [NeZero k]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hk2 : 2 * k = n)
    (horth : G * Gᵀ = 0)
    (hlin : LinearIndependent (ZMod p) G.row)
    (hmin : ∀ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 → d ≤ hammingNorm (Matrix.vecMul a G))
    (hex : ∃ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 ∧ hammingNorm (Matrix.vecMul a G) = d) :
    IsTwoSidedSelfDual (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d ∧
    (k + d = n + 1 → IsEpMDS (epSpanMatrix (liftMatrix p G))) ∧
    (k + d = n → IsEpAMDS (epSpanMatrix (liftMatrix p G))) := by
  have hL := verify_free_leftSelfDual_mds_or_amds G hk2 horth hlin hmin hex
  have hSD : IsTwoSidedSelfDual (epSpanMatrix (liftMatrix p G)) := by
    rw [← isQuasiSelfDual_iff_isTwoSidedSelfDual, isQuasiSelfDual_iff_resCode_torCode,
      resCode_epSpanMatrix_liftMatrix, torCode_epSpanMatrix_liftMatrix]
    have hres_sd : G.generatedBy.IsSelfDual := by
      have h := ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual
        (epSpanMatrix (liftMatrix p G))).mp hL.1).2
      simpa [resCode_epSpanMatrix_liftMatrix] using h
    exact ⟨hres_sd.isSelfOrthogonal, Submodule.isSelfDual_iff.mp hres_sd⟩
  exact ⟨hSD, hL.2⟩

lemma isGeneratorMatrix_tI2 (p : ℕ) [NeZero p] :
    (ofResTor ⊥ (⊤ : LinearCode (ZMod p) (Fin 2)) bot_le).IsGeneratorMatrix
      (Matrix.of ![![Ep.tEp p, 0], ![0, Ep.tEp p]]) := by
  refine isGeneratorMatrix_of_zmod_sum ?_ ?_
  · intro k
    rw [mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor]
    refine ⟨?_, Submodule.mem_top⟩
    rw [Submodule.mem_bot]
    funext j
    fin_cases k <;> fin_cases j <;> simp
  · intro x hx
    rw [mem_iff_alpha_beta, resCode_ofResTor] at hx
    have hax : ∀ j : Fin 2, Ep.alpha p (x j) = 0 := fun j ↦ congrFun hx.1 j
    refine ⟨![Ep.beta p (x 0), Ep.beta p (x 1)], ?_⟩
    funext j
    rw [Ep.tAdic_decomp (x j), hax j, zero_smul, zero_add]
    fin_cases j <;> simp [Fin.sum_univ_two]

end EpCode

end Papers.arxiv_2501_03016
