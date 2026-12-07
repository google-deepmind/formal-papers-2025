module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06003.SunTwoMsg
public import Papers.arxiv_2511_06003.SchemeConfirmation

import Mathlib.Tactic

/-!
# Privacy, Query Injectivity, and Download Rank Bounds for the 2-Message Vandermonde PIR Scheme

Proves $T$-colluding privacy (`card_feasibleFactors_sunTwoMsgQuery_eq`), single-server privacy at
$T = 1$ (`card_feasibleFactorsSingle_sunTwoMsgQuery_eq`), injectivity of the query constructor
(`linearQueryConstructor_sunTwoMsgQuery_injective`), and expected per-server download rank upper
bounds (`sunTwoMsgQuery_expectedServerDownloadRank_le` and
`sunTwoMsgQuery_restrictServers_expectedServerDownloadRank_le`) for the unified 2-message
Vandermonde PIR scheme `sunTwoMsgQuery`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

section SunTwoMsgPrivacy

/-- **$T$-Colluding Privacy (`T ≥ 1`)**: for any $T$-server subset
$\mathcal{T} \subseteq \mathrm{Fin}\ N$ with $|\mathcal{T}| = T$, the feasible random-factor count
`|(feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m T_set qT)|` is independent
of the desired message index $m \in \mathrm{Fin}\ 2$. -/
theorem card_feasibleFactors_sunTwoMsgQuery_eq
    {N S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hTS : T < S) {z : Fin (N * S) → K} (hz : Function.Injective z)
    (T_set : Finset (Fin N)) (hT_card : T_set.card = T)
    (m m' : Fin 2)
    (qT : T_set → (Fin 2 → Matrix (Fin (S + T)) (Fin (S * S)) K)) :
    (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m T_set qT).card =
      (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m' T_set qT).card := by
  classical
  have hm01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
  suffices h01 :
      (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) 0 T_set qT).card =
        (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) 1 T_set qT).card by
    rcases hm01 m with rfl | rfl <;> rcases hm01 m' with rfl | rfl
    · rfl
    · exact h01
    · exact h01.symm
    · rfl
  let eT : Fin T ≃ T_set :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hT_card, Fintype.card_fin])).symm
  let eTS : Fin T × Fin S ≃ Fin (T * S) := finProdFinEquiv
  let idxT : Fin (T * S) → Fin (N * S) := fun p ↦
    let ts := eTS.symm p
    sunSlot (eT ts.1).1 ts.2
  have hidxT : Function.Injective idxT := by
    intro p₁ p₂ h
    have hpair := @sunSlot_injective N S
      ((eT (eTS.symm p₁).1).1, (eTS.symm p₁).2)
      ((eT (eTS.symm p₂).1).1, (eTS.symm p₂).2) h
    exact eTS.symm.injective
      (Prod.ext (eT.injective (Subtype.ext (Prod.mk.inj hpair).1)) (Prod.mk.inj hpair).2)
  let VintT : Matrix (Fin (T * S)) (Fin (T * S)) K := (sunVInt (T := T) z).submatrix idxT id
  have hVintT_unit : IsUnit VintT.det := isUnit_det_sunVInt_submatrix hz hidxT
  let VfullT : Matrix (Fin (T * S)) (Fin (S * S)) K := (sunVFull z).submatrix idxT id
  have hVfullT_rank : VfullT.rank = T * S :=
    rank_sunVFull_submatrix_eq (Nat.mul_le_mul_right S hTS.le) hz hidxT
  let rowOfSlotA : Fin S → Fin (S + T) := fun s ↦
    if hs : s.1 < T then ⟨s.1, by omega⟩ else ⟨T + s.1, by omega⟩
  let rowOfSlotB : Fin S → Fin (S + T) := fun s ↦ ⟨T + s.1, by omega⟩
  let XA : Matrix (Fin (T * S)) (Fin (S * S)) K := Matrix.of fun p c ↦
    let ts := eTS.symm p
    qT (eT ts.1) 0 (rowOfSlotA ts.2) c
  let XB : Matrix (Fin (T * S)) (Fin (S * S)) K := Matrix.of fun p c ↦
    let ts := eTS.symm p
    qT (eT ts.1) 1 (rowOfSlotB ts.2) c
  let zeroBlocksOK : Prop :=
    ∀ (j : T_set) (r : Fin (S + T)) (c : Fin (S * S)),
      (r.1 < T → qT j 1 r c = 0) ∧
      (¬(r.1 < T) → r.1 < 2 * T → qT j 0 r c = 0)
  have hmem_iff : ∀ (m₀ : Fin 2) (f : SunTwoMsgFactor S T K),
      f ∈ feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m₀ T_set qT ↔
        zeroBlocksOK ∧
          (if m₀ = 0 then VfullT * f.1.1 = XA ∧ VintT * f.2.1 = XB
           else VfullT * f.1.1 = XB ∧ VintT * f.2.1 = XA) := by
    intro m₀ f
    rw [mem_feasibleFactors_iff]
    have hVfull_entry : ∀ (P : Matrix (Fin (S * S)) (Fin (S * S)) K) (t : Fin T) (s : Fin S)
        (c : Fin (S * S)),
        (VfullT * P) (eTS (t, s)) c = (sunVFull z * P) (sunSlot (eT t).1 s) c := by
      intro P t s c
      rw [← submatrix_mul_left_id (sunVFull z) P idxT, Matrix.submatrix_apply]
      simp [idxT]
    have hVint_entry : ∀ (W : Matrix (Fin (T * S)) (Fin (S * S)) K) (t : Fin T) (s : Fin S)
        (c : Fin (S * S)),
        (VintT * W) (eTS (t, s)) c = (sunVInt (T := T) z * W) (sunSlot (eT t).1 s) c := by
      intro W t s c
      rw [← submatrix_mul_left_id (sunVInt (T := T) z) W idxT, Matrix.submatrix_apply]
      simp [idxT]
    have hblk_A : ∀ (t : Fin T) (s : Fin S) (c : Fin (S * S)),
        (sunTwoMsgQuery hTS z m₀ f).block (eT t).1 0 (rowOfSlotA s) c =
          (if m₀ = 0 then sunVFull z * f.1.1 else sunVInt (T := T) z * f.2.1)
            (sunSlot (eT t).1 s) c := by
      intro t s c
      rw [sunTwoMsgQuery_block_apply]
      by_cases hs : s.1 < T
      · have hval : (rowOfSlotA s).1 = s.1 := by simp [rowOfSlotA, hs]
        simp only [hval, hs, ↓reduceDIte, ↓reduceIte]
      · have hr1 : ¬(rowOfSlotA s).1 < T := by simp [rowOfSlotA, hs]
        have hr2 : ¬(rowOfSlotA s).1 < 2 * T := by simp [rowOfSlotA, hs]; omega
        have hsub : (rowOfSlotA s).1 - T = s.1 := by simp [rowOfSlotA, hs]
        simp only [hr1, hr2, ↓reduceDIte, ↓reduceIte, hsub]
    have hblk_B : ∀ (t : Fin T) (s : Fin S) (c : Fin (S * S)),
        (sunTwoMsgQuery hTS z m₀ f).block (eT t).1 1 (rowOfSlotB s) c =
          (if m₀ = 1 then sunVFull z * f.1.1 else sunVInt (T := T) z * f.2.1)
            (sunSlot (eT t).1 s) c := by
      intro t s c
      rw [sunTwoMsgQuery_block_apply]
      have hr1 : ¬(rowOfSlotB s).1 < T := by simp [rowOfSlotB]
      have hsub : (rowOfSlotB s).1 - T = s.1 := by simp [rowOfSlotB]
      by_cases hr2 : (rowOfSlotB s).1 < 2 * T
      · simp only [hr1, hr2, ↓reduceDIte, ↓reduceIte, hsub]
      · simp only [hr1, hr2, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte, hsub]
    constructor
    · intro hq
      have hblk : ∀ (j : T_set) (k : Fin 2) (r : Fin (S + T)) (c : Fin (S * S)),
          (sunTwoMsgQuery hTS z m₀ f).block j.1 k r c = qT j k r c := fun j k r c ↦
        congr_fun (congr_fun (congr_fun (congr_fun hq j) k) r) c
      have hzero : zeroBlocksOK := fun j r c ↦ ⟨
        fun hr1 ↦ by rw [← hblk j 1 r c, sunTwoMsgQuery_block_apply]; simp [hr1],
        fun hr1 hr2 ↦ by rw [← hblk j 0 r c, sunTwoMsgQuery_block_apply]; simp [hr1, hr2]⟩
      refine ⟨hzero, ?_⟩
      have hEqA : (if m₀ = 0 then VfullT * f.1.1 else VintT * f.2.1) = XA := by
        ext p c
        obtain ⟨⟨t, s⟩, rfl⟩ := eTS.surjective p
        dsimp [XA]
        rw [Equiv.symm_apply_apply, ← hblk (eT t) 0 (rowOfSlotA s) c, hblk_A]
        rcases hm01 m₀ with rfl | rfl
        · simp [hVfull_entry]
        · simp [hVint_entry]
      have hEqB : (if m₀ = 1 then VfullT * f.1.1 else VintT * f.2.1) = XB := by
        ext p c
        obtain ⟨⟨t, s⟩, rfl⟩ := eTS.surjective p
        dsimp [XB]
        rw [Equiv.symm_apply_apply, ← hblk (eT t) 1 (rowOfSlotB s) c, hblk_B]
        rcases hm01 m₀ with rfl | rfl
        · simp [hVint_entry]
        · simp [hVfull_entry]
      rcases hm01 m₀ with rfl | rfl
      · simpa using And.intro hEqA hEqB
      · simpa using And.intro hEqB hEqA
    · rintro ⟨hzero, hmat⟩
      funext j k r c
      obtain ⟨t, rfl⟩ := eT.surjective j
      simp only [subsetQuery_apply, linearQueryConstructor_apply]
      have hA_entry : ∀ (s : Fin S),
          (sunTwoMsgQuery hTS z m₀ f).block (eT t).1 0 (rowOfSlotA s) c =
            qT (eT t) 0 (rowOfSlotA s) c := by
        intro s
        rw [hblk_A]
        have hEqA : (if m₀ = 0 then VfullT * f.1.1 else VintT * f.2.1) = XA := by
          rcases hm01 m₀ with rfl | rfl
          · simpa using hmat.1
          · simpa using hmat.2
        have hp := congr_fun (congr_fun hEqA (eTS (t, s))) c
        dsimp [XA] at hp
        rw [Equiv.symm_apply_apply] at hp
        rcases hm01 m₀ with rfl | rfl
        · simpa [hVfull_entry] using hp
        · simpa [hVint_entry] using hp
      have hB_entry : ∀ (s : Fin S),
          (sunTwoMsgQuery hTS z m₀ f).block (eT t).1 1 (rowOfSlotB s) c =
            qT (eT t) 1 (rowOfSlotB s) c := by
        intro s
        rw [hblk_B]
        have hEqB : (if m₀ = 1 then VfullT * f.1.1 else VintT * f.2.1) = XB := by
          rcases hm01 m₀ with rfl | rfl
          · simpa using hmat.2
          · simpa using hmat.1
        have hp := congr_fun (congr_fun hEqB (eTS (t, s))) c
        dsimp [XB] at hp
        rw [Equiv.symm_apply_apply] at hp
        rcases hm01 m₀ with rfl | rfl
        · simpa [hVint_entry] using hp
        · simpa [hVfull_entry] using hp
      have hk01 : k = 0 ∨ k = 1 := by omega
      by_cases hr1 : r.1 < T
      · rcases hk01 with rfl | rfl
        · let s : Fin S := ⟨r.1, lt_trans hr1 hTS⟩
          have hrow : rowOfSlotA s = r := by ext; simp [rowOfSlotA, s, hr1]
          simpa [hrow] using hA_entry s
        · rw [sunTwoMsgQuery_block_apply]
          simp [hr1, (hzero (eT t) r c).1 hr1]
      · by_cases hr2 : r.1 < 2 * T
        · rcases hk01 with rfl | rfl
          · rw [sunTwoMsgQuery_block_apply]
            simp [hr1, hr2, (hzero (eT t) r c).2 hr1 hr2]
          · let s : Fin S := ⟨r.1 - T, by omega⟩
            have hrow : rowOfSlotB s = r := by ext; simp [rowOfSlotB, s]; omega
            simpa [hrow] using hB_entry s
        · rcases hk01 with rfl | rfl
          · let s : Fin S := ⟨r.1 - T, by omega⟩
            have hnot_s : ¬(s.1 < T) := by simp [s]; omega
            have hrow : rowOfSlotA s = r := by ext; simp [rowOfSlotA, s, hnot_s]; omega
            simpa [hrow] using hA_entry s
          · let s : Fin S := ⟨r.1 - T, by omega⟩
            have hrow : rowOfSlotB s = r := by ext; simp [rowOfSlotB, s]; omega
            simpa [hrow] using hB_entry s
  by_cases hcond : zeroBlocksOK ∧ XA.rank = T * S ∧ XB.rank = T * S
  · rcases hcond with ⟨hzero, hrankA, hrankB⟩
    obtain ⟨g, hg⟩ := exists_gl_mul_eq_of_rank_eq hrankA hrankB
    have hunit_inv : IsUnit VintT⁻¹.det := by
      rw [Matrix.det_nonsing_inv]
      exact hVintT_unit.ringInverse
    let WA : FullRankMatrix (T * S) (S * S) K :=
      ⟨VintT⁻¹ * XA, by rw [Matrix.rank_mul_eq_right_of_isUnit_det VintT⁻¹ XA hunit_inv, hrankA]⟩
    let WB : FullRankMatrix (T * S) (S * S) K :=
      ⟨VintT⁻¹ * XB, by rw [Matrix.rank_mul_eq_right_of_isUnit_det VintT⁻¹ XB hunit_inv, hrankB]⟩
    have hWA_mul : VintT * WA.1 = XA := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVintT_unit, Matrix.one_mul]
    have hWB_mul : VintT * WB.1 = XB := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hVintT_unit, Matrix.one_mul]
    refine Finset.card_nbij' (fun f ↦ (f.1 * g, WA)) (fun f' ↦ (f'.1 * g⁻¹, WB))
      (fun f hf ↦ ?_) (fun f' hf' ↦ ?_) (fun f hf ↦ ?_) (fun f' hf' ↦ ?_)
    · rw [Finset.mem_coe, hmem_iff] at hf ⊢
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.GeneralLinearGroup.coe_mul] at hf ⊢
      exact ⟨hzero, by rw [← Matrix.mul_assoc, hf.2.1, hg], hWA_mul⟩
    · rw [Finset.mem_coe, hmem_iff] at hf' ⊢
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_inv] at hf' ⊢
      refine ⟨hzero, ?_, hWB_mul⟩
      rw [← Matrix.mul_assoc, hf'.2.1, ← hg, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)),
        Matrix.mul_one]
    · rw [Finset.mem_coe, hmem_iff] at hf
      simp only [↓reduceIte] at hf
      have hW_eq : f.2 = WB := Subtype.ext (by
        calc f.2.1 = VintT⁻¹ * (VintT * f.2.1) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVintT_unit, Matrix.one_mul]
          _ = VintT⁻¹ * XB := by rw [hf.2.2])
      exact Prod.ext (by simp [mul_assoc]) hW_eq.symm
    · rw [Finset.mem_coe, hmem_iff] at hf'
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hf'
      have hW_eq : f'.2 = WA := Subtype.ext (by
        calc f'.2.1 = VintT⁻¹ * (VintT * f'.2.1) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVintT_unit, Matrix.one_mul]
          _ = VintT⁻¹ * XA := by rw [hf'.2.2])
      exact Prod.ext (by simp [mul_assoc]) hW_eq.symm
  · have h_empty : ∀ m₀ : Fin 2,
        feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m₀ T_set qT = ∅ := by
      intro m₀
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      rw [hmem_iff] at hf
      apply hcond
      refine ⟨hf.1, ?_⟩
      have hP_unit : IsUnit f.1.1.det :=
        isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero f.1)
      have hfull_rank : (VfullT * f.1.1).rank = T * S := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det f.1.1 VfullT hP_unit, hVfullT_rank]
      have hint_rank : (VintT * f.2.1).rank = T * S := by
        rw [Matrix.rank_mul_eq_right_of_isUnit_det VintT f.2.1 hVintT_unit, f.2.2]
      rcases hm01 m₀ with rfl | rfl
      · simp only [↓reduceIte] at hf
        exact ⟨hf.2.1 ▸ hfull_rank, hf.2.2 ▸ hint_rank⟩
      · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hf
        exact ⟨hf.2.2 ▸ hint_rank, hf.2.1 ▸ hfull_rank⟩
    rw [h_empty 0, h_empty 1]

/-- **Single-Server Privacy at `T = 1`**: for `1 < S ≤ N` and injective `z`, the single-server
feasible random-factor count
`|(feasibleFactorsSingle (linearQueryConstructor (sunTwoMsgQuery (T := 1) hTS z)) m j qj)|`
is independent of $m \in \mathrm{Fin}\ 2$. -/
theorem card_feasibleFactorsSingle_sunTwoMsgQuery_eq
    {N S : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hTS : 1 < S) (hSN : S ≤ N)
    {z : Fin (N * S) → K} (hz : Function.Injective z)
    (j : Fin N) (m m' : Fin 2)
    (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K) :
    (feasibleFactorsSingle (linearQueryConstructor (sunTwoMsgQuery (T := 1) hTS z)) m j qj).card =
      (feasibleFactorsSingle
        (linearQueryConstructor (sunTwoMsgQuery (T := 1) hTS z)) m' j qj).card :=
  card_feasibleFactorsSingle_of_colluding le_rfl (by omega : 1 ≤ N)
    (linearQueryConstructor (sunTwoMsgQuery (T := 1) hTS z))
    (fun T_set hT_card m₁ m₂ qT ↦
      card_feasibleFactors_sunTwoMsgQuery_eq hTS hz T_set hT_card m₁ m₂ qT)
    j m m' qj

/-- **Injectivity of `linearQueryConstructor (sunTwoMsgQuery hTS z)`**: for `T < S ≤ N` and
injective `z`, distinct `(m, f)` pairs produce distinct full query realizations across the `N`
servers. -/
theorem linearQueryConstructor_sunTwoMsgQuery_injective
    {N S T : ℕ} {K : Type*} [Field K]
    (hTS : T < S) (hSN : S ≤ N)
    {z : Fin (N * S) → K} (hz : Function.Injective z) :
    Function.Injective (linearQueryConstructor (sunTwoMsgQuery hTS z)) := by
  rintro ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ hEq
  have hblk : ∀ (j : Fin N) (k : Fin 2) (r : Fin (S + T)) (c : Fin (S * S)),
      (sunTwoMsgQuery hTS z m₁ f₁).block j k r c =
        (sunTwoMsgQuery hTS z m₂ f₂).block j k r c := fun j k r c ↦
    congr_fun (congr_fun (congr_fun (congr_fun hEq j) k) r) c
  let eAll : Fin S × Fin S ≃ Fin (S * S) := finProdFinEquiv
  let idxS : Fin (S * S) → Fin (N * S) := fun p ↦
    let js := eAll.symm p; sunSlot (Fin.castLE hSN js.1) js.2
  have hidxS : Function.Injective idxS := by
    intro p₁ p₂ h
    have hpair := @sunSlot_injective N S
      (Fin.castLE hSN (eAll.symm p₁).1, (eAll.symm p₁).2)
      (Fin.castLE hSN (eAll.symm p₂).1, (eAll.symm p₂).2) h
    exact eAll.symm.injective
      (Prod.ext (Fin.castLE_injective hSN (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2)
  let VfullS : Matrix (Fin (S * S)) (Fin (S * S)) K := (sunVFull z).submatrix idxS id
  have hVfullS_unit : IsUnit VfullS.det := isUnit_det_sunVFull_submatrix hz hidxS
  let VintS : Matrix (Fin (S * S)) (Fin (T * S)) K := (sunVInt (T := T) z).submatrix idxS id
  let rowOfSlotA : Fin S → Fin (S + T) := fun s ↦
    if hs : s.1 < T then ⟨s.1, by omega⟩ else ⟨T + s.1, by omega⟩
  have hEA_eq :
      (if m₁ = 0 then VfullS * f₁.1.1 else VintS * f₁.2.1) =
        (if m₂ = 0 then VfullS * f₂.1.1 else VintS * f₂.2.1) := by
    ext p c
    obtain ⟨⟨j, s⟩, rfl⟩ := eAll.surjective p
    have hidx_p : idxS (eAll (j, s)) = sunSlot (Fin.castLE hSN j) s := by simp [idxS]
    rw [← submatrix_mul_left_id (sunVFull z) f₁.1.1 idxS,
      ← submatrix_mul_left_id (sunVInt (T := T) z) f₁.2.1 idxS,
      ← submatrix_mul_left_id (sunVFull z) f₂.1.1 idxS,
      ← submatrix_mul_left_id (sunVInt (T := T) z) f₂.2.1 idxS]
    have hblock_row := hblk (Fin.castLE hSN j) 0 (rowOfSlotA s) c
    rw [sunTwoMsgQuery_block_apply, sunTwoMsgQuery_block_apply] at hblock_row
    by_cases hs : s.1 < T
    · have hval : (rowOfSlotA s).1 = s.1 := by simp [rowOfSlotA, hs]
      simp only [hval, hs, ↓reduceDIte, ↓reduceIte] at hblock_row
      rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl <;>
        rcases (by omega : m₂ = 0 ∨ m₂ = 1) with rfl | rfl <;>
        simpa [hidx_p] using hblock_row
    · have hr1 : ¬(rowOfSlotA s).1 < T := by simp [rowOfSlotA, hs]
      have hr2 : ¬(rowOfSlotA s).1 < 2 * T := by simp [rowOfSlotA, hs]; omega
      have hsub : (rowOfSlotA s).1 - T = s.1 := by simp [rowOfSlotA, hs]
      simp only [hr1, hr2, ↓reduceDIte, ↓reduceIte, hsub] at hblock_row
      rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl <;>
        rcases (by omega : m₂ = 0 ∨ m₂ = 1) with rfl | rfl <;>
        simpa [hidx_p] using hblock_row
  have hm_eq : m₁ = m₂ := by
    by_contra hm_ne
    have hrank_eq := congrArg Matrix.rank hEA_eq
    have hlt_TS : T * S < S * S := Nat.mul_lt_mul_of_pos_right hTS (by omega)
    have hVfullS_rank : VfullS.rank = S * S := by
      rw [Matrix.rank_of_isUnit VfullS ((Matrix.isUnit_iff_isUnit_det VfullS).mpr hVfullS_unit),
        Fintype.card_fin]
    rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl <;>
      rcases (by omega : m₂ = 0 ∨ m₂ = 1) with rfl | rfl
    · exact hm_ne rfl
    · simp only [↓reduceIte, Fin.isValue, one_ne_zero] at hrank_eq
      have h1 : (VfullS * f₁.1.1).rank = S * S := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det f₁.1.1 VfullS
          (isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero f₁.1)), hVfullS_rank]
      have h2 := (Matrix.rank_mul_le_right VintS f₂.2.1).trans_eq f₂.2.2
      omega
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hrank_eq
      have h1 := (Matrix.rank_mul_le_right VintS f₁.2.1).trans_eq f₁.2.2
      have h2 : (VfullS * f₂.1.1).rank = S * S := by
        rw [Matrix.rank_mul_eq_left_of_isUnit_det f₂.1.1 VfullS
          (isUnit_iff_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero f₂.1)), hVfullS_rank]
      omega
    · exact hm_ne rfl
  subst hm_eq
  let eTS : Fin T × Fin S ≃ Fin (T * S) := finProdFinEquiv
  let idxT : Fin (T * S) → Fin (N * S) := fun p ↦
    let ts := eTS.symm p; sunSlot (Fin.castLE (le_trans hTS.le hSN) ts.1) ts.2
  have hidxT : Function.Injective idxT := by
    intro p₁ p₂ h
    have hpair := @sunSlot_injective N S
      (Fin.castLE (le_trans hTS.le hSN) (eTS.symm p₁).1, (eTS.symm p₁).2)
      (Fin.castLE (le_trans hTS.le hSN) (eTS.symm p₂).1, (eTS.symm p₂).2) h
    exact eTS.symm.injective (Prod.ext
      (Fin.castLE_injective (le_trans hTS.le hSN) (Prod.mk.inj hpair).1) (Prod.mk.inj hpair).2)
  let VintT : Matrix (Fin (T * S)) (Fin (T * S)) K := (sunVInt (T := T) z).submatrix idxT id
  have hVintT_unit : IsUnit VintT.det := isUnit_det_sunVInt_submatrix hz hidxT
  let rowOfSlotB : Fin S → Fin (S + T) := fun s ↦ ⟨T + s.1, by omega⟩
  have hEB_0 : m₁ = 0 → VintT * f₁.2.1 = VintT * f₂.2.1 := by
    rintro rfl
    ext p c; obtain ⟨⟨t, s⟩, rfl⟩ := eTS.surjective p
    have hidx_p : idxT (eTS (t, s)) = sunSlot (Fin.castLE (le_trans hTS.le hSN) t) s := by
      simp [idxT]
    rw [← submatrix_mul_left_id (sunVInt (T := T) z) f₁.2.1 idxT,
      ← submatrix_mul_left_id (sunVInt (T := T) z) f₂.2.1 idxT]
    have hblock_row := hblk (Fin.castLE (le_trans hTS.le hSN) t) 1 (rowOfSlotB s) c
    rw [sunTwoMsgQuery_block_apply, sunTwoMsgQuery_block_apply] at hblock_row
    have hr1 : ¬(rowOfSlotB s).1 < T := by simp [rowOfSlotB]
    have hsub : (rowOfSlotB s).1 - T = s.1 := by simp [rowOfSlotB]
    by_cases hr2 : (rowOfSlotB s).1 < 2 * T
    · simp only [hr1, hr2, ↓reduceDIte, Fin.isValue, zero_ne_one, ↓reduceIte, hsub] at hblock_row
      simpa [hidx_p] using hblock_row
    · simp only [hr1, hr2, ↓reduceDIte, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
        hsub] at hblock_row
      simpa [hidx_p] using hblock_row
  have hEB_1 : m₁ = 1 → VfullS * f₁.1.1 = VfullS * f₂.1.1 := by
    rintro rfl
    ext p c; obtain ⟨⟨j, s⟩, rfl⟩ := eAll.surjective p
    have hidx_p : idxS (eAll (j, s)) = sunSlot (Fin.castLE hSN j) s := by simp [idxS]
    rw [← submatrix_mul_left_id (sunVFull z) f₁.1.1 idxS,
      ← submatrix_mul_left_id (sunVFull z) f₂.1.1 idxS]
    have hblock_row := hblk (Fin.castLE hSN j) 1 (rowOfSlotB s) c
    rw [sunTwoMsgQuery_block_apply, sunTwoMsgQuery_block_apply] at hblock_row
    have hr1 : ¬(rowOfSlotB s).1 < T := by simp [rowOfSlotB]
    have hsub : (rowOfSlotB s).1 - T = s.1 := by simp [rowOfSlotB]
    by_cases hr2 : (rowOfSlotB s).1 < 2 * T
    · simp only [hr1, hr2, ↓reduceDIte, ↓reduceIte, hsub] at hblock_row
      simpa [hidx_p] using hblock_row
    · simp only [hr1, hr2, ↓reduceDIte, Fin.isValue, one_ne_zero, ↓reduceIte, hsub] at hblock_row
      simpa [hidx_p] using hblock_row
  have hcancel_full : ∀ {A B : Matrix (Fin (S * S)) (Fin (S * S)) K},
      VfullS * A = VfullS * B → A = B := fun {A B} h ↦ by
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVfullS_unit] using
      congrArg (VfullS⁻¹ * ·) h
  have hcancel_int : ∀ {A B : Matrix (Fin (T * S)) (Fin (S * S)) K},
      VintT * A = VintT * B → A = B := fun {A B} h ↦ by
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVintT_unit] using
      congrArg (VintT⁻¹ * ·) h
  have hf1_eq : f₁.1 = f₂.1 := Matrix.GeneralLinearGroup.ext fun i j ↦ by
    have hmul : VfullS * f₁.1.1 = VfullS * f₂.1.1 := by
      rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl
      · simpa using hEA_eq
      · exact hEB_1 rfl
    rw [hcancel_full hmul]
  have hf2_eq : f₁.2 = f₂.2 := Subtype.ext (hcancel_int (by
    rcases (by omega : m₁ = 0 ∨ m₁ = 1) with rfl | rfl
    · exact hEB_0 rfl
    · have hmul : VintS * f₁.2.1 = VintS * f₂.2.1 := by simpa using hEA_eq
      ext p c; obtain ⟨⟨t, s⟩, rfl⟩ := eTS.surjective p
      have hidx_eq : idxT (eTS (t, s)) = idxS (eAll (Fin.castLE hTS.le t, s)) := by
        simp [idxT, idxS]
      have hpt := congr_fun (congr_fun hmul (eAll (Fin.castLE hTS.le t, s))) c
      dsimp only [VintT]
      dsimp only [VintS] at hpt
      rw [← submatrix_mul_left_id (sunVInt (T := T) z) f₁.2.1 idxT,
        ← submatrix_mul_left_id (sunVInt (T := T) z) f₂.2.1 idxT]
      rw [← submatrix_mul_left_id (sunVInt (T := T) z) f₁.2.1 idxS,
        ← submatrix_mul_left_id (sunVInt (T := T) z) f₂.2.1 idxS] at hpt
      simpa [hidx_eq] using hpt))
  exact Prod.ext rfl (Prod.ext hf1_eq hf2_eq)

/-- Every server's query matrix with `Lq` rows has expected download rank at most `Lq`. -/
private lemma expectedServerDownloadRank_le_of_height
    {S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [Nonempty F] [Field K]
    (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M) (j : Fin S) :
    expectedServerDownloadRank Q m j ≤ (Lq : ℝ) := by
  rw [expectedServerDownloadRank_def]
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hF_pos]
  calc ∑ f : F, (((Q m f).serverSubmatrix j Finset.univ).rank : ℝ)
      ≤ ∑ _f : F, (Lq : ℝ) := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        have hle := ((Q m f).serverSubmatrix j Finset.univ).rank_le_card_height
        rw [Fintype.card_fin] at hle
        exact_mod_cast hle
    _ = (Lq : ℝ) * (Fintype.card F : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Every server's query matrix in `sunTwoMsgQuery hTS z m f` has `S + T` rows, so its
expected server download rank is at most `(S + T : ℝ)`. -/
theorem sunTwoMsgQuery_expectedServerDownloadRank_le
    {N S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hTS : T < S) (z : Fin (N * S) → K) (m : Fin 2) (j : Fin N) :
    expectedServerDownloadRank (sunTwoMsgQuery hTS z) m j ≤ (S + T : ℝ) := by
  have : Nonempty (SunTwoMsgFactor S T K) := sunTwoMsgFactor_nonempty hTS
  simpa using expectedServerDownloadRank_le_of_height (sunTwoMsgQuery hTS z) m j

/-- Restricting `sunTwoMsgQuery hTS z` to any $S$-server subset $\kappa$ gives expected server
download rank at most `(S + T : ℝ)` on every server in $\kappa$. -/
theorem sunTwoMsgQuery_restrictServers_expectedServerDownloadRank_le
    {N S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hTS : T < S) (z : Fin (N * S) → K)
    {κ : Finset (Fin N)} (e : Fin S ≃ κ) (m : Fin 2) (j : Fin S) :
    expectedServerDownloadRank
      (fun m' f ↦ (sunTwoMsgQuery hTS z m' f).restrictServers e) m j ≤ (S + T : ℝ) := by
  have : Nonempty (SunTwoMsgFactor S T K) := sunTwoMsgFactor_nonempty hTS
  simpa using expectedServerDownloadRank_le_of_height
    (fun m' f ↦ (sunTwoMsgQuery hTS z m' f).restrictServers e) m j

end SunTwoMsgPrivacy

end Papers.arxiv_2511_06003

end
