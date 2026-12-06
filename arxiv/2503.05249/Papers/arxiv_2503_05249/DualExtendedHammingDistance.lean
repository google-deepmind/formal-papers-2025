module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.DualExtendedHamming

import Mathlib.Data.ZMod.Basic

/-!
# Exact Code Distance `D = 3` of the Quantum Dual Extended Hamming Code

Proof that for `2 ≤ r`, the concatenated code `dualCode r hr` (`[[2^{r+1}, 2^r - (r+1), 3]]`)
has exact Pauli distance `3`:
1. Distance lower bound `dualCode_dist_lower_bound` (`3 ≤ pauliElementWeight E` for every
   logical operator `E ∈ normalizer \ phaseStabilizer`) via the classical extended Hamming code
   (`TauCeti.extendedBinaryHammingCode r`).
2. Logical weight-`3` witness `dualWitnessErr` ($X_{2^{r-1}-1} Z_{2^{r-1}} X_{2^{r-1}-1+2^r}$,
   line 311) with weight `3`, lying in `normalizer \ phaseStabilizer`.
3. Exact equality `dualCode_dist_eq_three` (`codeDistanceENat = 3` and `codeDistance = 3`).

## Source correspondence

- `arxiv.tex`, Section III (`Quantum dual extended Hamming code`,
  lines 307-312) (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation TauCeti

/-! ### Exact Code Distance `D = 3` for `2 ≤ r` -/

section DistanceThree

private lemma dotProduct_outerXMaskBitVec_zero_imp_mem_extendedHamming {r : ℕ} (hr : 1 ≤ r)
    {u : (Fin r → ZMod 2) → ZMod 2}
    (hdot : ∀ i : Fin (r + 1), dotProduct (outerXMaskBitVec r i) u = 0) :
    u ∈ TauCeti.extendedBinaryHammingCode r := by
  rw [TauCeti.mem_extendedBinaryHammingCode_iff]
  let ones : (Fin r → ZMod 2) → ZMod 2 := fun _ ↦ 1
  have hones_eq : ones = outerXMaskBitVec r 0 + outerXMaskBitVec r (Fin.succ ⟨0, hr⟩) := by
    ext x; rw [Pi.add_apply, outerXMaskBitVec_zero hr, outerXMaskBitVec_succ ⟨0, hr⟩,
      congrArg x (Fin.ext (Nat.sub_zero _))]
    dsimp only [ones]; generalize x ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ = v; revert v; decide
  have hones_dot : dotProduct ones u = 0 := by
    rw [hones_eq, add_dotProduct, hdot 0, hdot (Fin.succ ⟨0, hr⟩), add_zero]
  refine ⟨funext fun j ↦ ?_, by simpa [dotProduct, ones] using hones_dot⟩
  let m : Fin r := ⟨r - 1 - j.1, by omega⟩
  have hm_eq : (⟨r - 1 - m.1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp [m]; omega)
  have hcoord : (fun x : Fin r → ZMod 2 ↦ x j) = outerXMaskBitVec r m.succ + ones := by
    ext x; rw [Pi.add_apply, outerXMaskBitVec_succ m, hm_eq]; dsimp only [ones]
    generalize x j = v; revert v; decide
  have hcoord_dot : dotProduct (fun x : Fin r → ZMod 2 ↦ x j) u = 0 := by
    rw [hcoord, add_dotProduct, hdot m.succ, hones_dot, add_zero]
  simpa [dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using hcoord_dot

private lemma zmod2_bool_eq_of_add_eq_zero {a b : Bool}
    (h : (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) = 0) : a = b := by
  revert a b h; decide

/-- **Code Distance Lower Bound**: for `2 ≤ r`, every element of
`(dualCode r _).normalizer \ (dualCode r _).phaseStabilizer` has Pauli weight at least `3`. -/
theorem dualCode_dist_lower_bound {r : ℕ} (hr : 2 ≤ r) (E : pauliQubitGroup (2 ^ (r + 1)))
    (hN : E ∈ (dualCode r (by omega)).normalizer)
    (hS : E ∉ (dualCode r (by omega)).phaseStabilizer) :
    3 ≤ pauliElementWeight E := by
  obtain ⟨k, x, z, hE⟩ := mem_pauliQubitGroup_iff.mp E.2
  have hE' : E = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hE
  rw [hE', pauliElementWeight_pauliNUnitary]; by_contra hlt
  have hw2 : pauliWeight x z ≤ 2 := by omega
  let xL := leftHalf x; let xR := rightHalf x; let zL := leftHalf z; let zR := rightHalf z
  have hcomm_gen : ∀ idx : Fin (r + 1 + 2 ^ r),
      Commute (dualCodeGen r idx) E := by
    rw [dualCode_def, mem_normalizer_ofGenerators_iff] at hN
    exact hN
  have hxLR : xL = xR := funext fun q ↦ by
    have hc := congrArg Subtype.val (hcomm_gen (Fin.natAdd (r + 1) q)).eq
    rw [Subgroup.coe_mul, Subgroup.coe_mul, dualCodeGen_natAdd, dualGenCDR_def, hE'] at hc
    have hsymp := (commute_pauliNUnitary_iff 2 k _ _ x z).mp hc
    rw [symplecticInner_half_split, leftHalf_dualCDRZ, rightHalf_dualCDRZ] at hsymp
    have h0L : leftHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false :=
      funext fun q' ↦ leftHalf_apply _ q'
    have h0R : rightHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false :=
      funext fun q' ↦ rightHalf_apply _ q'
    rw [h0L, h0R] at hsymp
    have hsum : (if xL q then (1 : ZMod 2) else 0) + (if xR q then 1 else 0) = 0 := by
      have hl : symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q)) xL zL =
          if xL q then 1 else 0 := by
        rw [symplecticInner_def, Finset.sum_eq_single q]
        · simp [xL]
        · intro q' _ hq'; simp [hq']
        · intro hmem; exact absurd (Finset.mem_univ q) hmem
      have hr' : symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q)) xR zR =
          if xR q then 1 else 0 := by
        rw [symplecticInner_def, Finset.sum_eq_single q]
        · simp [xR]
        · intro q' _ hq'; simp [hq']
        · intro hmem; exact absurd (Finset.mem_univ q) hmem
      change symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q)) xL zL +
        symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q)) xR zR = 0 at hsymp
      simpa [hl, hr'] using hsymp
    exact zmod2_bool_eq_of_add_eq_zero hsum
  by_cases hxL0 : xL = fun _ ↦ false
  · have hxR0 : xR = fun _ ↦ false := hxLR.symm.trans hxL0
    let u : (Fin r → ZMod 2) → ZMod 2 := fun v ↦
      let q := (finPowTwoEquivBitVec r).symm v
      (if zL q then 1 else 0) + (if zR q then 1 else 0)
    have hdot : ∀ i : Fin (r + 1), dotProduct (outerXMaskBitVec r i) u = 0 := fun i ↦ by
      have hc := congrArg Subtype.val (hcomm_gen (Fin.castAdd (2 ^ r) i)).eq
      rw [Subgroup.coe_mul, Subgroup.coe_mul, dualCodeGen_castAdd, dualGenOuter_def, hE'] at hc
      have hsymp := (commute_pauliNUnitary_iff 0 k _ _ x z).mp hc
      rw [symplecticInner_half_split, leftHalf_dualOuterX, leftHalf_dualOuterZ,
        rightHalf_dualOuterX, rightHalf_dualOuterZ] at hsymp
      have hxl_val : ∀ q, leftHalf x q = false := fun q ↦ congrFun hxL0 q
      have hxr_val : ∀ q, rightHalf x q = false := fun q ↦ congrFun hxR0 q
      rw [dotProduct, ← (finPowTwoEquivBitVec r).sum_comp]
      convert hsymp using 1
      rw [symplecticInner_def, symplecticInner_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [u, Equiv.symm_apply_apply, outerXMaskBitVec_def, hxl_val, hxr_val,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact (by decide : ∀ a b c : Bool,
        (if a then (1 : ZMod 2) else 0) * ((if b then 1 else 0) + (if c then 1 else 0)) =
          (if a && b then 1 else 0) + (if a && c then 1 else 0)) _ _ _
    have hu_mem : u ∈ TauCeti.extendedBinaryHammingCode r :=
      dotProduct_outerXMaskBitVec_zero_imp_mem_extendedHamming (by omega) hdot
    have hu_norm : hammingNorm u ≤ 2 := by
      have hc1 : hammingNorm u =
          (Finset.univ.filter fun q : Fin (2 ^ r) ↦ u (finPowTwoEquivBitVec r q) ≠ 0).card := by
        rw [hammingNorm]
        exact Finset.card_bij (fun v _ ↦ (finPowTwoEquivBitVec r).symm v)
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h ↦ (finPowTwoEquivBitVec r).symm.injective h)
          (fun q hq ↦ ⟨finPowTwoEquivBitVec r q, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
            (finPowTwoEquivBitVec r).symm_apply_apply q⟩)
      have hsub : (Finset.univ.filter fun q : Fin (2 ^ r) ↦ u (finPowTwoEquivBitVec r q) ≠ 0) ⊆
          (Finset.univ.filter fun q : Fin (2 ^ r) ↦ xL q || zL q) ∪
            (Finset.univ.filter fun q : Fin (2 ^ r) ↦ xR q || zR q) := fun q hq ↦ by
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [u, Equiv.symm_apply_apply] at hq'
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnone
        push Not at hnone
        have hzL : zL q = false := Bool.eq_false_iff.mpr fun ht ↦ hnone.1 (by simp [ht])
        have hzR : zR q = false := Bool.eq_false_iff.mpr fun ht ↦ hnone.2 (by simp [ht])
        simp [hzL, hzR] at hq'
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [← hc1] at hle
      rw [pauliWeight_half_split, pauliWeight_def, pauliWeight_def] at hw2
      exact hle.trans hw2
    have hu0 : u = 0 := by
      by_contra hne
      have h4 := TauCeti.four_le_hammingNorm_of_mem_extendedBinaryHammingCode hu_mem hne
      omega
    have hzLR : zL = zR := funext fun q ↦ by
      have hq := congrFun hu0 (finPowTwoEquivBitVec r q)
      simp only [u, Equiv.symm_apply_apply, Pi.zero_apply] at hq
      exact zmod2_bool_eq_of_add_eq_zero hq
    apply hS; rw [dualCode_def, mem_phaseStabilizer_ofGenerators_iff]
    let f : Fin (r + 1 + 2 ^ r) → ZMod 2 :=
      fun idx ↦ Sum.elim (fun _ ↦ 0) (fun q ↦ if zR q then 1 else 0) (finSumFinEquiv.symm idx)
    refine ⟨f, ?_⟩
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    have hleft_zero : (∑ i : Fin (r + 1), f (finSumFinEquiv (Sum.inl i)) •
        pauliSympVec (dualCodeGen r (finSumFinEquiv (Sum.inl i)))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [f]
    rw [hleft_zero, zero_add, hE', pauliSympVec_pauliNUnitary]
    ext p
    · have hp : x p = false := by
        have h := congrArg x ((halfIdxEquiv r).apply_symm_apply p).symm
        rcases hs : (halfIdxEquiv r).symm p with q | q <;> rw [hs] at h
        · rw [← leftHalf_apply x q] at h; exact h.trans (congrFun hxL0 q)
        · rw [← rightHalf_apply x q] at h; exact h.trans (congrFun hxR0 q)
      simp [hp, dualGenCDR_def, Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        dualCodeGen_def, Equiv.symm_apply_apply, Sum.elim_inr, dualGenCDR_def,
        pauliSympVec_pauliNUnitary, f]
      rcases hp : (halfIdxEquiv r).symm p with q | q
      · have hp' : p = halfIdxEquiv r (Sum.inl q) := (halfIdxEquiv r).symm_apply_eq.mp hp
        rw [hp', Finset.sum_eq_single q]
        · have hz_eq : z (halfIdxEquiv r (Sum.inl q)) = zR q := by
            have := congrFun hzLR q; simpa [zL, zR, leftHalf_apply] using this
          simp [dualCDRZ_def, hz_eq]
        · intro q' _ hq'
          have h1 : halfIdxEquiv r (Sum.inl q) ≠ halfIdxEquiv r (Sum.inl q') := fun h ↦
            hq'.symm (Sum.inl.inj ((halfIdxEquiv r).injective h))
          have h2 : halfIdxEquiv r (Sum.inl q) ≠ halfIdxEquiv r (Sum.inr q') :=
            halfIdxEquiv_inl_ne_inr r q q'
          simp [dualCDRZ_def, h1, h2]
        · intro hmem; exact absurd (Finset.mem_univ q) hmem
      · have hp' : p = halfIdxEquiv r (Sum.inr q) := (halfIdxEquiv r).symm_apply_eq.mp hp
        rw [hp', Finset.sum_eq_single q]
        · have hz_eq : z (halfIdxEquiv r (Sum.inr q)) = zR q := (rightHalf_apply z q).symm
          simp [dualCDRZ_def, hz_eq]
        · intro q' _ hq'
          have h1 : halfIdxEquiv r (Sum.inr q) ≠ halfIdxEquiv r (Sum.inl q') :=
            (halfIdxEquiv_inl_ne_inr r q' q).symm
          have h2 : halfIdxEquiv r (Sum.inr q) ≠ halfIdxEquiv r (Sum.inr q') := fun h ↦
            hq'.symm (Sum.inr.inj ((halfIdxEquiv r).injective h))
          simp [dualCDRZ_def, h1, h2]
        · intro hmem; exact absurd (Finset.mem_univ q) hmem
  · obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hxL0
    have hxq₀ : xL q₀ = true := Bool.eq_true_of_not_eq_false hq₀
    have hxr₀ : xR q₀ = true := by simpa [hxLR] using hxq₀
    have hwL_pos : 1 ≤ pauliWeight xL zL := by
      rw [pauliWeight_def]
      exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxq₀]⟩⟩
    have hwR_pos : 1 ≤ pauliWeight xR zR := by
      rw [pauliWeight_def]
      exact Finset.card_pos.mpr ⟨q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxr₀]⟩⟩
    rw [pauliWeight_half_split] at hw2
    change pauliWeight xL zL + pauliWeight xR zR ≤ 2 at hw2
    have hwL1 : pauliWeight xL zL = 1 := by omega
    have hwR1 : pauliWeight xR zR = 1 := by omega
    obtain ⟨qL, hotherL, -⟩ := (pauliWeight_eq_one_iff xL zL).mp hwL1
    obtain ⟨qR, hotherR, -⟩ := (pauliWeight_eq_one_iff xR zR).mp hwR1
    have hqL_eq : q₀ = qL := by
      by_contra hne; exact absurd hxq₀ (by simp [(hotherL q₀ hne).1])
    have hqR_eq : q₀ = qR := by
      by_contra hne; exact absurd hxr₀ (by simp [(hotherR q₀ hne).1])
    have hotherL' : ∀ q ≠ q₀, xL q = false ∧ zL q = false := fun q hq ↦ hotherL q (hqL_eq ▸ hq)
    have hotherR' : ∀ q ≠ q₀, xR q = false ∧ zR q = false := fun q hq ↦ hotherR q (hqR_eq ▸ hq)
    have h01 : outerXMask r 0 q₀ ≠ outerXMask r ⟨1, by omega⟩ q₀ := by
      rw [outerXMask_testBit_zero (by omega),
        show (⟨1, by omega⟩ : Fin (r + 1)) = Fin.succ ⟨0, by omega⟩ from rfl,
        outerXMask_testBit_succ]
      simp
    have hex_false : ∃ i : Fin (r + 1), outerXMask r i q₀ = false := by
      cases h0 : outerXMask r 0 q₀
      · exact ⟨0, h0⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        cases h1 : outerXMask r ⟨1, by omega⟩ q₀
        · rfl
        · exact absurd (h0.trans h1.symm) h01
    obtain ⟨i, hi⟩ := hex_false
    have hc := congrArg Subtype.val (hcomm_gen (Fin.castAdd (2 ^ r) i)).eq
    rw [Subgroup.coe_mul, Subgroup.coe_mul, dualCodeGen_castAdd, dualGenOuter_def, hE'] at hc
    have hsymp := (commute_pauliNUnitary_iff 0 k _ _ x z).mp hc
    rw [symplecticInner_half_split, leftHalf_dualOuterX, leftHalf_dualOuterZ,
      rightHalf_dualOuterX, rightHalf_dualOuterZ] at hsymp
    have hL : symplecticInner (outerXMask r i) (outerZMask r i) xL zL = 1 := by
      rw [symplecticInner_def, Finset.sum_eq_single q₀]
      · simp [hi, hxq₀]
      · intro q _ hq; obtain ⟨hxq, hzq⟩ := hotherL' q hq; simp [hxq, hzq]
      · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
    have hR : symplecticInner (outerXMask r i) (fun _ ↦ false) xR zR = 0 := by
      rw [symplecticInner_def, Finset.sum_eq_single q₀]
      · simp [hi]
      · intro q _ hq; obtain ⟨hxq, hzq⟩ := hotherR' q hq; simp [hxq, hzq]
      · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
    rw [hL, hR] at hsymp; revert hsymp; decide

private lemma dualQ0_lt (r : ℕ) : 2 ^ (r - 1) - 1 < 2 ^ r :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos (r - 1)) Nat.zero_lt_one)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1))

private lemma dualQ1_lt {r : ℕ} (hr : 1 ≤ r) : 2 ^ (r - 1) < 2 ^ r :=
  Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hr Nat.zero_lt_one)

/-- Weight-`3` logical witness `X_{2^{r-1}-1} Z_{2^{r-1}} X_{2^{r-1}-1+2^r}` (line 311 of
`arXiv:2503.05249v1`). -/
@[nolint defsWithUnderscore]
noncomputable def dualWitnessErr (r : ℕ) (hr : 2 ≤ r) : pauliQubitGroup (2 ^ (r + 1)) :=
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, dualQ0_lt r⟩
  let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1), dualQ1_lt (by omega)⟩
  ⟨pauliNUnitary 0
      (fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₀) ∨ p = halfIdxEquiv r (Sum.inr q₀)))
      (fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₁))),
    pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩

theorem dualWitnessErr_def (r : ℕ) (hr : 2 ≤ r) :
    dualWitnessErr r hr =
      let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1,
        lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos (r - 1)) Nat.zero_lt_one)
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1))⟩
      let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1),
        Nat.pow_lt_pow_right (by decide) (Nat.sub_lt (by omega) Nat.zero_lt_one)⟩
      ⟨pauliNUnitary 0
          (fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₀) ∨ p = halfIdxEquiv r (Sum.inr q₀)))
          (fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₁))),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ := by rfl

/-- `dualWitnessErr r hr` has Pauli weight `3`. -/
theorem dualWitnessErr_weight (r : ℕ) (hr : 2 ≤ r) :
    pauliElementWeight (dualWitnessErr r hr) = 3 := by
  rw [dualWitnessErr_def, pauliElementWeight_pauliNUnitary, pauliWeight_half_split]
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, dualQ0_lt r⟩
  let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1), dualQ1_lt (by omega)⟩
  have hne : q₀ ≠ q₁ := by
    simp only [q₀, q₁, Fin.ext_iff, ne_eq]; have := Nat.two_pow_pos (r - 1); omega
  have hL : pauliWeight
      (leftHalf fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₀) ∨
        p = halfIdxEquiv r (Sum.inr q₀)))
      (leftHalf fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₁))) = 2 := by
    rw [pauliWeight_def]; simp_rw [leftHalf_apply]
    have hfilt : (Finset.univ.filter fun q : Fin (2 ^ r) ↦
        decide (halfIdxEquiv r (Sum.inl q) = halfIdxEquiv r (Sum.inl q₀) ∨
          halfIdxEquiv r (Sum.inl q) = halfIdxEquiv r (Sum.inr q₀)) ||
        decide (halfIdxEquiv r (Sum.inl q) = halfIdxEquiv r (Sum.inl q₁))) = {q₀, q₁} := by
      ext q; simp [(halfIdxEquiv r).injective.eq_iff]
    rw [hfilt, Finset.card_pair hne]
  have hR : pauliWeight
      (rightHalf fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₀) ∨
        p = halfIdxEquiv r (Sum.inr q₀)))
      (rightHalf fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₁))) = 1 := by
    rw [pauliWeight_def]; simp_rw [rightHalf_apply]
    have hfilt : (Finset.univ.filter fun q : Fin (2 ^ r) ↦
        decide (halfIdxEquiv r (Sum.inr q) = halfIdxEquiv r (Sum.inl q₀) ∨
          halfIdxEquiv r (Sum.inr q) = halfIdxEquiv r (Sum.inr q₀)) ||
        decide (halfIdxEquiv r (Sum.inr q) = halfIdxEquiv r (Sum.inl q₁))) = {q₀} := by
      ext q; simp [(halfIdxEquiv r).injective.eq_iff]
    rw [hfilt, Finset.card_singleton]
  rw [hL, hR]

/-- `dualWitnessErr r hr` commutes with every stabilizer of `dualCode r _`. -/
theorem dualWitnessErr_mem_normalizer (r : ℕ) (hr : 2 ≤ r) :
    dualWitnessErr r hr ∈ (dualCode r (by omega)).normalizer := by
  rw [PauliStabilizerCode.mem_normalizer_iff]; intro g hg
  have hphase : g ∈ (dualCode r (by omega)).phaseStabilizer :=
    (PauliStabilizerCode.mem_phaseStabilizer_iff _ g).mpr ⟨0, g, hg, by
      rw [show (⟨pauliNUnitary (0 : ZMod 4) (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ : pauliQubitGroup (2 ^ (r + 1))) = 1 from
        Subtype.ext pauliNUnitary_zero_false_false, one_mul]⟩
  rw [dualCode_def, mem_phaseStabilizer_ofGenerators_iff] at hphase
  obtain ⟨f, hf⟩ := hphase; obtain ⟨k, x, z, hg_eq⟩ := mem_pauliQubitGroup_iff.mp g.2
  have hg' : g = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hg_eq
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, dualQ0_lt r⟩
  let q₁ : Fin (2 ^ r) := ⟨2 ^ (r - 1), dualQ1_lt (by omega)⟩
  let xw : Fin (2 ^ (r + 1)) → Bool := fun p ↦
    decide (p = halfIdxEquiv r (Sum.inl q₀) ∨ p = halfIdxEquiv r (Sum.inr q₀))
  let zw : Fin (2 ^ (r + 1)) → Bool := fun p ↦ decide (p = halfIdxEquiv r (Sum.inl q₁))
  have hq01 : ∀ i : Fin (r + 1), outerZMask r i q₀ = outerXMask r i q₁ := fun i ↦ by
    rw [outerZMask_eq_rev (by omega)]; congr 1; ext
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have := Nat.two_pow_pos (r - 1); dsimp [q₀, q₁]; omega
  have hne : q₀ ≠ q₁ := by
    simp only [q₀, q₁, Fin.ext_iff, ne_eq]; have := Nat.two_pow_pos (r - 1); omega
  have houter_symp : ∀ i : Fin (r + 1),
      symplecticInner (dualOuterX r i) (dualOuterZ r i) xw zw = 0 := fun i ↦ by
    rw [symplecticInner_half_split, leftHalf_dualOuterX, leftHalf_dualOuterZ,
      rightHalf_dualOuterX, rightHalf_dualOuterZ]
    have hL : symplecticInner (outerXMask r i) (outerZMask r i) (leftHalf xw) (leftHalf zw) =
        0 := by
      rw [symplecticInner_def, ← Finset.sum_subset (Finset.subset_univ {q₀, q₁}) fun q _ hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp [xw, zw, (halfIdxEquiv r).injective.eq_iff, hq.1, hq.2], Finset.sum_pair hne]
      have hxL0 : leftHalf xw q₀ = true := by simp [xw]
      have hxL1 : leftHalf xw q₁ = false := by
        simp [xw, hne.symm, (halfIdxEquiv r).injective.eq_iff]
      have hzL0 : leftHalf zw q₀ = false := by
        simp [zw, hne, (halfIdxEquiv r).injective.eq_iff]
      have hzL1 : leftHalf zw q₁ = true := by simp [zw]
      rw [hxL0, hxL1, hzL0, hzL1, hq01 i]
      simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
      generalize outerXMask r i q₁ = b; revert b; decide
    have hR : symplecticInner (outerXMask r i) (fun _ ↦ false) (rightHalf xw) (rightHalf zw) =
        0 := by
      rw [symplecticInner_def]; refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [zw]
    rw [hL, hR, add_zero]
  have hcdr_symp : ∀ q : Fin (2 ^ r),
      symplecticInner (fun _ ↦ false) (dualCDRZ r q) xw zw = 0 := fun q ↦ by
    rw [symplecticInner_half_split, leftHalf_dualCDRZ, rightHalf_dualCDRZ]
    have h0L : leftHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false :=
      funext fun q' ↦ leftHalf_apply _ q'
    have h0R : rightHalf (fun _ : Fin (2 ^ (r + 1)) ↦ false) = fun _ ↦ false :=
      funext fun q' ↦ rightHalf_apply _ q'
    rw [h0L, h0R]
    have hl : symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q))
        (leftHalf xw) (leftHalf zw) = if q = q₀ then 1 else 0 := by
      rw [symplecticInner_def, Finset.sum_eq_single q]
      · simp [xw, (halfIdxEquiv r).injective.eq_iff, eq_comm]
      · intro q' _ hq'; simp [hq']
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    have hr' : symplecticInner (fun _ ↦ false) (fun q' ↦ decide (q' = q))
        (rightHalf xw) (rightHalf zw) = if q = q₀ then 1 else 0 := by
      rw [symplecticInner_def, Finset.sum_eq_single q]
      · simp [xw, (halfIdxEquiv_inl_ne_inr r q₀ q).symm,
          (halfIdxEquiv r).injective.eq_iff, eq_comm]
      · intro q' _ hq'; simp [hq']
      · intro hmem; exact absurd (Finset.mem_univ q) hmem
    rw [hl, hr']; split_ifs <;> decide
  rw [hg', pauliSympVec_pauliNUnitary, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at hf
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, dualCodeGen_castAdd,
    dualCodeGen_natAdd, dualGenOuter_def, dualGenCDR_def, pauliSympVec_pauliNUnitary] at hf
  have hmul_b : ∀ a b : Bool, (if a && b then (1 : ZMod 2) else 0) =
      (if a then 1 else 0) * (if b then 1 else 0) := by decide
  have hx_eq : ∀ p, (if x p then (1 : ZMod 2) else 0) =
      ∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) *
        (if dualOuterX r i p then 1 else 0) := fun p ↦ by
    have h1 := congrFun (congrArg Prod.fst hf) p
    simpa [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, mul_zero] using h1
  have hz_eq : ∀ p, (if z p then (1 : ZMod 2) else 0) =
      (∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) *
        (if dualOuterZ r i p then 1 else 0)) +
      (∑ q : Fin (2 ^ r), f (Fin.natAdd (r + 1) q) *
        (if dualCDRZ r q p then 1 else 0)) := fun p ↦ by
    have h2 := congrFun (congrArg Prod.snd hf) p
    simpa [Prod.snd_add, Prod.snd_sum, Prod.smul_snd] using h2
  have hsymp : symplecticInner x z xw zw = 0 := by
    rw [symplecticInner_def]
    simp_rw [hmul_b, hx_eq, hz_eq, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    have hsum1 : (∑ p : Fin (2 ^ (r + 1)), ∑ i : Fin (r + 1),
        f (Fin.castAdd (2 ^ r) i) * (if dualOuterX r i p then 1 else 0) *
          (if zw p then 1 else 0)) +
      (∑ p : Fin (2 ^ (r + 1)), ∑ i : Fin (r + 1),
        f (Fin.castAdd (2 ^ r) i) * (if dualOuterZ r i p then 1 else 0) *
          (if xw p then 1 else 0)) = 0 := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      trans f (Fin.castAdd (2 ^ r) i) * symplecticInner (dualOuterX r i) (dualOuterZ r i) xw zw
      · rw [symplecticInner_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by simp_rw [hmul_b]; ring
      · rw [houter_symp i, mul_zero]
    have hsum2 : (∑ p : Fin (2 ^ (r + 1)), ∑ q : Fin (2 ^ r),
        f (Fin.natAdd (r + 1) q) * (if dualCDRZ r q p then 1 else 0) *
          (if xw p then 1 else 0)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      trans f (Fin.natAdd (r + 1) q) * symplecticInner (fun _ ↦ false) (dualCDRZ r q) xw zw
      · rw [symplecticInner_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by simp_rw [hmul_b]; simp
      · rw [hcdr_symp q, mul_zero]
    rw [← add_assoc, hsum1, zero_add, hsum2]
  exact Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg_eq, dualWitnessErr_def]
    exact ((commute_pauliNUnitary_iff k 0 x z xw zw).mpr hsymp).eq)

/-- `dualWitnessErr r hr` does not lie in `(dualCode r _).phaseStabilizer`. -/
theorem dualWitnessErr_notMem_phaseStabilizer (r : ℕ) (hr : 2 ≤ r) :
    dualWitnessErr r hr ∉ (dualCode r (by omega)).phaseStabilizer := by
  rw [dualCode_def, mem_phaseStabilizer_ofGenerators_iff]; rintro ⟨f, hf⟩
  let q₀ : Fin (2 ^ r) := ⟨2 ^ (r - 1) - 1, dualQ0_lt r⟩
  have hsum : (∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) •
      fun q : Fin (2 ^ r) ↦ if outerXMask r i q then (1 : ZMod 2) else 0) = Pi.single q₀ 1 := by
    ext q
    have hq := congrFun (congrArg Prod.fst hf) (halfIdxEquiv r (Sum.inl q))
    rw [dualWitnessErr_def, pauliSympVec_pauliNUnitary] at hq
    have hq' : (if decide (q = q₀) then (1 : ZMod 2) else 0) =
        ∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) *
          (if outerXMask r i q then (1 : ZMod 2) else 0) := by
      have hleft : (∑ idx : Fin (r + 1 + 2 ^ r), f idx • pauliSympVec (dualCodeGen r idx)).1
          (halfIdxEquiv r (Sum.inl q)) = ∑ i : Fin (r + 1), f (Fin.castAdd (2 ^ r) i) *
            (if outerXMask r i q then (1 : ZMod 2) else 0) := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Prod.fst_add, Prod.fst_sum,
          dualGenOuter_def, dualGenCDR_def, dualOuterX_def]
      rw [hleft] at hq
      simpa [(halfIdxEquiv r).injective.eq_iff] using hq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hq']; by_cases heq : q = q₀ <;> simp [heq]
  exact outerXMask_not_singleton hr (fun i ↦ f (Fin.castAdd (2 ^ r) i)) q₀ hsum

/-- **Exact Code Distance `D = 3`**: for `2 ≤ r`, `(dualCode r _).codeDistanceENat = 3` and
`(dualCode r _).codeDistance = 3`. -/
theorem dualCode_dist_eq_three (r : ℕ) (hr : 2 ≤ r) :
    (dualCode r (by omega)).codeDistanceENat = 3 ∧
      (dualCode r (by omega)).codeDistance = 3 := by
  have hen : (dualCode r (by omega)).codeDistanceENat = 3 := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, PauliStabilizerCode.codeDistanceENat_eq_iff]
    exact ⟨fun E hN hS ↦ dualCode_dist_lower_bound hr E hN hS,
      ⟨dualWitnessErr r hr, dualWitnessErr_mem_normalizer r hr,
        dualWitnessErr_notMem_phaseStabilizer r hr, dualWitnessErr_weight r hr⟩⟩
  exact ⟨hen, PauliStabilizerCode.codeDistance_eq_of_codeDistanceENat_eq _ hen⟩

end DistanceThree

end Papers.arxiv_2503_05249
