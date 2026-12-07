module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Optimum 1-Step
   Majority-Logic Decoding of Binary Reed-Muller Codes", arXiv:2508.08736 (v3),
   https://arxiv.org/abs/2508.08736. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08736.RecoverySets
public import Papers.arxiv_2508_08736.Transversal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimum 1-Step Majority-Logic Error and Erasure Decoding of Binary Reed–Muller Codes

This module formalizes Section 5 (Box 1, Theorem 7, Theorem 9, and Corollary 1) of Hoang Ly and
Emina Soljanin, *"Optimum 1-Step Majority-Logic Decoding of Binary Reed–Muller Codes"*
(`arXiv:2508.08736v3`).

## Main declarations

- `Papers.arxiv_2508_08736.boxRecoveryFamily`: the family of `1 + qBinom 2 (m - ℓ) (r + 1 - ℓ)`
  recovery sets used by Box 1 for message symbol `S` (the kernel subspace `rmKernelFinset S.1`
  together with all `(r + 1)`-subspace complements `rmPetalFinset S.1 F`).
- `Papers.arxiv_2508_08736.rmOneStepErrorMLD`,
  `Papers.arxiv_2508_08736.optimal_error_decoder`,
  `Papers.arxiv_2508_08736.optimal_error_decoder_of_two_add_le`: simultaneous 1-step majority-
  logic error decoder correcting up to `d_min / 4` errors uniformly over all `(r, m)` with
  `r + 1 ≤ m` (Theorem 7).
- `Papers.arxiv_2508_08736.erasedCoords`,
  `Papers.arxiv_2508_08736.rmOneStepErasureMLD`,
  `Papers.arxiv_2508_08736.min_blocking_erasures_boxRecoveryFamily`,
  `Papers.arxiv_2508_08736.exists_unblocked_boxRecoveryFamily`,
  `Papers.arxiv_2508_08736.optimal_erasure_decoder`: simultaneous 1-step erasure decoder
  recovering all message symbols from any erasure pattern of weight up to `2^(m - r) - 1`
  (Theorem 9).
- `Papers.arxiv_2508_08736.errorCorrectionRatio`,
  `Papers.arxiv_2508_08736.errorCorrectionRatio_eq`,
  `Papers.arxiv_2508_08736.errorCorrectionRatio_strictMono`,
  `Papers.arxiv_2508_08736.errorCorrectionRatio_mono`,
  `Papers.arxiv_2508_08736.erasure_vs_error_corollary`: comparison of constant erasure threshold
  and increasing error-correction ratio with order `ℓ` (Corollary 1).

## Source correspondence

- `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`, Section 5):
  - Box 1: `boxRecoveryFamily`, `card_boxRecoveryFamily`, `boxRecoveryFamily_injective`,
    `isMinimalRecoverySet_boxRecoveryFamily`, `boxRecoveryFamily_vote_hit_count`.
  - Theorem 7: `rmOneStepErrorMLD`, `card_rmPetalSubspaces_mul_sub_eq`, `optimal_error_decoder`,
    `optimal_error_decoder_of_two_add_le` (for `m = r + 1`, `d_min = 2` gives
    `e ≤ 2 ^ (m - r) / 4 = 0`, handled via `4 * e ≤ 2 ^ (m - r)` to avoid natural-subtraction
    truncation at `2 ^ (m - r - 2)`).
  - Theorem 9: `erasedCoords`, `rmOneStepErasureMLD`, `min_blocking_erasures_boxRecoveryFamily`,
    `exists_sharp_blocking_set_boxRecoveryFamily`, `exists_unblocked_boxRecoveryFamily`,
    `optimal_erasure_decoder`.
  - Corollary 1: `errorCorrectionRatio`, `errorCorrectionRatio_eq`,
    `errorCorrectionRatio_strictMono`, `errorCorrectionRatio_mono`, `erasure_vs_error_corollary`
    (`errorCorrectionRatio r m ℓ` is constant `1 / 2` at `m = r + 1` and strictly increasing in `ℓ`
    for `r + 2 ≤ m`).
-/

public section

namespace Papers.arxiv_2508_08736

/-! ### 1. Recovery sets of Box 1 -/

section BoxRecovery

/-- The Box 1 recovery-set family for message symbol `S` of binary `RM(r, m)`, indexed by
`Option (rmPetalSubspaces r S.1)`: `none` is the kernel subspace `rmKernelFinset S.1` of size
`2 ^ S.1.card`, and `some F` is the complement `rmPetalFinset S.1 F.1` of size
`2 ^ (r + 1) - 2 ^ S.1.card`. -/
noncomputable def boxRecoveryFamily (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    Option (rmPetalSubspaces r S.1) → Finset (Fin m → ZMod 2)
  | none => rmKernelFinset S.1
  | some F => rmPetalFinset S.1 F.1

/-- Definitional values of `boxRecoveryFamily` on `none` and `some F`. -/
@[simp, grind =]
theorem boxRecoveryFamily_none (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    boxRecoveryFamily r m S none = rmKernelFinset S.1 := (rfl)

/-- Definitional evaluation of `boxRecoveryFamily` on `some F`. -/
@[simp, grind =]
theorem boxRecoveryFamily_some (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r})
    (F : rmPetalSubspaces r S.1) :
    boxRecoveryFamily r m S (some F) = rmPetalFinset S.1 F.1 := (rfl)

/-- Total number of recovery sets in `boxRecoveryFamily r m S` is
`1 + qBinom 2 (m - S.1.card) (r + 1 - S.1.card)`. -/
theorem card_boxRecoveryFamily (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    Fintype.card (Option (rmPetalSubspaces r S.1)) =
      1 + qBinom 2 (m - S.1.card) (r + 1 - S.1.card) := by
  rw [Fintype.card_option, Fintype.card_coe, card_rmPetalSubspaces (Nat.le_succ_of_le S.2),
    add_comm]

/-- Distinct indices in `Option (rmPetalSubspaces r S.1)` give distinct recovery sets. -/
theorem boxRecoveryFamily_injective (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    Function.Injective (boxRecoveryFamily r m S) := by
  rintro (_ | F₁) (_ | F₂) heq
  · rfl
  · exfalso
    rw [boxRecoveryFamily_none, boxRecoveryFamily_some] at heq
    have h0 : (0 : Fin m → ZMod 2) ∈ rmPetalFinset S.1 F₂.1 :=
      heq ▸ zero_mem_rmKernelFinset S.1
    exact (mem_rmPetalFinset_iff.mp h0).2 (zero_mem_rmKernelFinset S.1)
  · exfalso
    rw [boxRecoveryFamily_some, boxRecoveryFamily_none] at heq
    have h0 : (0 : Fin m → ZMod 2) ∈ rmPetalFinset S.1 F₁.1 :=
      heq.symm ▸ zero_mem_rmKernelFinset S.1
    exact (mem_rmPetalFinset_iff.mp h0).2 (zero_mem_rmKernelFinset S.1)
  · exact congrArg some (Subtype.ext (rmPetalFinset_injOn r S.1 F₁.2 F₂.2 heq))

/-- Every member of `boxRecoveryFamily r m S` has generator-matrix columns summing to
`Pi.single S 1`. -/
theorem sum_col_rmGenMatrix_boxRecoveryFamily {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) (b : Option (rmPetalSubspaces r S.1)) :
    ∑ x ∈ boxRecoveryFamily r m S b, (rmGenMatrix r m).col x = Pi.single S 1 := by
  rcases b with _ | F
  · exact sum_col_rmGenMatrix_rmKernelFinset S
  · exact sum_col_rmGenMatrix_rmPetalFinset hrm F.2

/-- Every member of `boxRecoveryFamily r m S` is a minimal recovery set for `S`. -/
theorem isMinimalRecoverySet_boxRecoveryFamily {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) (b : Option (rmPetalSubspaces r S.1)) :
    TauCeti.IsMinimalRecoverySet (rmGenMatrix r m) S (boxRecoveryFamily r m S b) := by
  rcases b with _ | F
  · exact isMinimalRecoverySet_rmKernelFinset hrm S
  · exact isMinimalRecoverySet_rmPetalFinset hrm F.2

/-- Exact number of Box 1 votes hit by coordinate `x`: `1` if `x ∈ rmKernelFinset S.1`, and
`qBinom 2 (m - S.1.card - 1) (r - S.1.card)` if `x ∉ rmKernelFinset S.1`. -/
theorem boxRecoveryFamily_vote_hit_count {r m : ℕ}
    (S : {S : Finset (Fin m) // S.card ≤ r}) (x : Fin m → ZMod 2)
    [DecidablePred fun b : Option (rmPetalSubspaces r S.1) ↦ x ∈ boxRecoveryFamily r m S b] :
    (Finset.univ.filter fun b : Option (rmPetalSubspaces r S.1) ↦
        x ∈ boxRecoveryFamily r m S b).card =
      if x ∈ rmKernelFinset S.1 then 1 else qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
  classical
  rw [Finset.filter_congr_decidable]
  by_cases hx : x ∈ rmKernelFinset S.1
  · split_ifs
    have hfilt : (Finset.univ.filter fun b : Option (rmPetalSubspaces r S.1) ↦
        x ∈ boxRecoveryFamily r m S b) = {none} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases b with _ | F
      · simp [hx]
      · simp only [boxRecoveryFamily_some, mem_rmPetalFinset_iff, hx, not_true_eq_false,
          and_false, reduceCtorEq]
    rw [hfilt, Finset.card_singleton]
  · split_ifs
    have hbij : (Finset.univ.filter fun b : Option (rmPetalSubspaces r S.1) ↦
        x ∈ boxRecoveryFamily r m S b).card =
        ((rmPetalFamily r m S.1).filter fun T ↦ x ∈ T).card := by
      refine Finset.card_bij (fun b _ ↦ boxRecoveryFamily r m S b) ?_ ?_ ?_
      · intro b hb
        have hxb : x ∈ boxRecoveryFamily r m S b := (Finset.mem_filter.mp hb).2
        rcases b with _ | F
        · exact False.elim (hx hxb)
        · exact Finset.mem_filter.mpr
            ⟨mem_rmPetalFamily_iff.mpr ⟨F.1, F.2, rfl⟩, hxb⟩
      · intro b₁ _ b₂ _ heq
        exact boxRecoveryFamily_injective r m S heq
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTfam, hxT⟩
        obtain ⟨F, hF, rfl⟩ := mem_rmPetalFamily_iff.mp hTfam
        exact ⟨some ⟨F, hF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩, rfl⟩
    rw [hbij, card_rmPetalFamily_filter_mem S.2 hx]

end BoxRecovery

/-! ### 2. Optimum 1-Step Majority-Logic Error Decoder (Theorem 7) -/

section OptimalErrorDecoder

/-- Simultaneous 1-step majority-logic error decoder for `RM(r, m)`: decodes all message symbols
`S : {S : Finset (Fin m) // S.card ≤ r}` directly in parallel from the received word `y` using
the Box 1 recovery sets `boxRecoveryFamily r m S`. -/
noncomputable def rmOneStepErrorMLD (r m : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    {S : Finset (Fin m) // S.card ≤ r} → ZMod 2 :=
  fun S ↦ oneStepMLDSymbol (boxRecoveryFamily r m S) y

/-- Definitional formula for `rmOneStepErrorMLD`. -/
theorem rmOneStepErrorMLD_def (r m : ℕ) (y : (Fin m → ZMod 2) → ZMod 2)
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    rmOneStepErrorMLD r m y S = oneStepMLDSymbol (boxRecoveryFamily r m S) y := (rfl)

/-- Double-counting incidence identity for Box 1 petals:
`qBinom 2 (m - ℓ) (r + 1 - ℓ) * (2 ^ (r + 1) - 2 ^ ℓ) =`
`(2 ^ m - 2 ^ ℓ) * qBinom 2 (m - ℓ - 1) (r - ℓ)`. -/
theorem card_rmPetalSubspaces_mul_sub_eq {r m : ℕ}
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    qBinom 2 (m - S.1.card) (r + 1 - S.1.card) * (2 ^ (r + 1) - 2 ^ S.1.card) =
      (2 ^ m - 2 ^ S.1.card) * qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
  classical
  let outer := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ x ∉ rmKernelFinset S.1
  have hcomm :
      (∑ T ∈ rmPetalFamily r m S.1, ∑ x ∈ outer, if x ∈ T then (1 : ℕ) else 0) =
        ∑ x ∈ outer, ∑ T ∈ rmPetalFamily r m S.1, if x ∈ T then (1 : ℕ) else 0 :=
    Finset.sum_comm
  have hLHS :
      (∑ T ∈ rmPetalFamily r m S.1, ∑ x ∈ outer, if x ∈ T then (1 : ℕ) else 0) =
        qBinom 2 (m - S.1.card) (r + 1 - S.1.card) * (2 ^ (r + 1) - 2 ^ S.1.card) := by
    have hinner : ∀ T ∈ rmPetalFamily r m S.1,
        (∑ x ∈ outer, if x ∈ T then (1 : ℕ) else 0) = 2 ^ (r + 1) - 2 ^ S.1.card := by
      intro T hT
      obtain ⟨F, hF, rfl⟩ := mem_rmPetalFamily_iff.mp hT
      have hsub : rmPetalFinset S.1 F ⊆ outer := fun x hx ↦
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, Finset.disjoint_left.mp (disjoint_rmPetalFinset S.1 F) hx⟩
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, smul_eq_mul, mul_one, card_rmPetalFinset hF]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      card_rmPetalFamily (Nat.le_succ_of_le S.2)]
  have hRHS :
      (∑ x ∈ outer, ∑ T ∈ rmPetalFamily r m S.1, if x ∈ T then (1 : ℕ) else 0) =
        (2 ^ m - 2 ^ S.1.card) * qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
    have hinner : ∀ x ∈ outer,
        (∑ T ∈ rmPetalFamily r m S.1, if x ∈ T then (1 : ℕ) else 0) =
          qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
      intro x hx
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact card_rmPetalFamily_filter_mem S.2 (Finset.mem_filter.mp hx).2
    have houter_card : outer.card = 2 ^ m - 2 ^ S.1.card := by
      have hpart : outer = Finset.univ \ rmKernelFinset S.1 := by
        ext x; simp [outer]
      rw [hpart, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, card_rmKernelFinset]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, houter_card]
  exact hLHS.symm.trans (hcomm.trans hRHS)

private lemma two_mul_error_mul_qBinom_lt {r m e ℓ : ℕ} (hrm : r + 1 ≤ m) (hℓ : ℓ ≤ r)
    (he : 4 * e ≤ 2 ^ (m - r))
    (hid : qBinom 2 (m - ℓ) (r + 1 - ℓ) * (2 ^ (r + 1) - 2 ^ ℓ) =
      (2 ^ m - 2 ^ ℓ) * qBinom 2 (m - ℓ - 1) (r - ℓ)) :
    2 * e * qBinom 2 (m - ℓ - 1) (r - ℓ) < 1 + qBinom 2 (m - ℓ) (r + 1 - ℓ) := by
  have hBpos : 0 < qBinom 2 (m - ℓ - 1) (r - ℓ) := Nat.qBinom_pos 2 (by omega)
  have hpow_ℓr : 2 ^ ℓ < 2 ^ (r + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow_rm : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrm
  have hdiff_pos : 0 < 2 ^ (r + 1) - 2 ^ ℓ := by omega
  suffices hle : 2 * e * qBinom 2 (m - ℓ - 1) (r - ℓ) ≤ qBinom 2 (m - ℓ) (r + 1 - ℓ) by
    omega
  apply Nat.le_of_mul_le_mul_right _ hdiff_pos
  have hsub_ineq : 2 * e * (2 ^ (r + 1) - 2 ^ ℓ) ≤ 2 ^ m - 2 ^ ℓ := by
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp
    · have hpow_prod : 2 ^ (m - r) * 2 ^ r = 2 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hmul_le : 2 * e * 2 ^ (r + 1) ≤ 2 ^ m := by
        calc 2 * e * 2 ^ (r + 1) = (4 * e) * 2 ^ r := by rw [pow_succ']; ring
          _ ≤ 2 ^ (m - r) * 2 ^ r := Nat.mul_le_mul_right _ he
          _ = 2 ^ m := hpow_prod
      have hℓ_le : 2 ^ ℓ ≤ 2 * e * 2 ^ ℓ := by
        calc 2 ^ ℓ = 1 * 2 ^ ℓ := (one_mul _).symm
          _ ≤ (2 * e) * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_sub_left_distrib]
      omega
  calc 2 * e * qBinom 2 (m - ℓ - 1) (r - ℓ) * (2 ^ (r + 1) - 2 ^ ℓ)
      = (2 * e * (2 ^ (r + 1) - 2 ^ ℓ)) * qBinom 2 (m - ℓ - 1) (r - ℓ) := by ring
    _ ≤ (2 ^ m - 2 ^ ℓ) * qBinom 2 (m - ℓ - 1) (r - ℓ) := Nat.mul_le_mul_right _ hsub_ineq
    _ = qBinom 2 (m - ℓ) (r + 1 - ℓ) * (2 ^ (r + 1) - 2 ^ ℓ) := hid.symm

/-- **Theorem 7**: for any `r + 1 ≤ m`, `rmOneStepErrorMLD r m`
simultaneously recovers the entire message `a` from any received word `y` differing from
`rmEncode r m a` in at most `2 ^ (m - r) / 4` coordinates
(`4 * hammingDist y (rmEncode r m a) ≤ 2 ^ (m - r)`). -/
theorem optimal_error_decoder {r m : ℕ} (hrm : r + 1 ≤ m)
    {a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2} {y : (Fin m → ZMod 2) → ZMod 2}
    (herr : 4 * hammingDist y (rmEncode r m a) ≤ 2 ^ (m - r)) :
    rmOneStepErrorMLD r m y = a := by
  classical
  ext S
  rw [rmOneStepErrorMLD_def]
  refine oneStepMLDSymbol_eq_of_two_mul_hit_lt
    (G := rmGenMatrix r m) (a := a) (j := S)
    (fun b ↦ sum_col_rmGenMatrix_boxRecoveryFamily hrm S b) ?_
  let E : Finset (Fin m → ZMod 2) := Finset.univ.filter fun x ↦ y x ≠ rmEncode r m a x
  let hit : Finset (Option (rmPetalSubspaces r S.1)) :=
    Finset.univ.filter fun b ↦ ∃ x ∈ boxRecoveryFamily r m S b, y x ≠ rmEncode r m a x
  have hsub : hit ⊆ E.biUnion fun x ↦
      Finset.univ.filter fun b ↦ x ∈ boxRecoveryFamily r m S b := by
    intro b hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨x, hxR, hxy⟩
    exact Finset.mem_biUnion.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxR⟩⟩
  have hBpos : 1 ≤ qBinom 2 (m - S.1.card - 1) (r - S.1.card) :=
    Nat.qBinom_pos 2 (by omega)
  have hhit_le : hit.card ≤ E.card * qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
    calc hit.card
        ≤ (E.biUnion fun x ↦ Finset.univ.filter fun b ↦ x ∈ boxRecoveryFamily r m S b).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ E, (Finset.univ.filter fun b ↦ x ∈ boxRecoveryFamily r m S b).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ E, qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [boxRecoveryFamily_vote_hit_count S x]
          split_ifs
          · exact hBpos
          · exact le_rfl
      _ = E.card * qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hEcard : E.card = hammingDist y (rmEncode r m a) := rfl
  have hlt := two_mul_error_mul_qBinom_lt (e := E.card) hrm S.2 (by rw [hEcard]; exact herr)
    (card_rmPetalSubspaces_mul_sub_eq S)
  rw [card_boxRecoveryFamily r m S]
  have hmul : 2 * hit.card ≤ 2 * E.card * qBinom 2 (m - S.1.card - 1) (r - S.1.card) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hhit_le
  have hhit' : 2 * (Finset.univ.filter fun b : Option (rmPetalSubspaces r S.1) ↦
      ∃ i ∈ boxRecoveryFamily r m S b, y i ≠ Matrix.vecMul a (rmGenMatrix r m) i).card =
      2 * hit.card := by
    congr 2
    ext b
    simp only [hit, rmEncode_eq_vecMul]
  rw [hhit']
  omega

/-- Specialization of `optimal_error_decoder` for `r + 2 ≤ m`,
where `d_min / 4 = 2 ^ (m - r - 2)`. -/
theorem optimal_error_decoder_of_two_add_le {r m : ℕ} (hrm : r + 2 ≤ m)
    {a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2} {y : (Fin m → ZMod 2) → ZMod 2}
    (herr : hammingDist y (rmEncode r m a) ≤ 2 ^ (m - r - 2)) :
    rmOneStepErrorMLD r m y = a := by
  refine optimal_error_decoder (by omega) ?_
  calc 4 * hammingDist y (rmEncode r m a) ≤ 4 * 2 ^ (m - r - 2) := Nat.mul_le_mul_left 4 herr
    _ = 2 ^ (m - r) := by
        conv_rhs =>
          rw [show m - r = (m - r - 2) + 2 by omega, pow_add, show 2 ^ 2 = 4 by decide]
        ring

end OptimalErrorDecoder

/-! ### 3. Optimum 1-Step Erasure Decoder (Theorem 9) -/

section OptimalErasureDecoder

/-- The set of erased coordinates (`y x = none`) of a partially erased received word
`y : (Fin m → ZMod 2) → Option (ZMod 2)`. -/
def erasedCoords {m : ℕ} (y : (Fin m → ZMod 2) → Option (ZMod 2)) : Set (Fin m → ZMod 2) :=
  {x | y x = none}

/-- Definitional formula for `erasedCoords`. -/
theorem erasedCoords_def {m : ℕ} (y : (Fin m → ZMod 2) → Option (ZMod 2)) :
    erasedCoords y = {x | y x = none} := (rfl)

/-- Membership criterion for `erasedCoords`. -/
@[simp, grind =]
theorem mem_erasedCoords_iff {m : ℕ} {y : (Fin m → ZMod 2) → Option (ZMod 2)}
    {x : Fin m → ZMod 2} : x ∈ erasedCoords y ↔ y x = none := Iff.rfl

/-- Simultaneous 1-step erasure decoder using the Box 1 recovery sets: for each message symbol `S`,
picks an unblocked recovery set `b : Option (rmPetalSubspaces r S.1)` (if one exists) and sums its
received coordinates (defaulting to `0` if every recovery set is blocked). -/
noncomputable def rmOneStepErasureMLD (r m : ℕ) (y : (Fin m → ZMod 2) → Option (ZMod 2)) :
    {S : Finset (Fin m) // S.card ≤ r} → ZMod 2 :=
  fun S ↦
    if h : ∃ b : Option (rmPetalSubspaces r S.1),
        ∀ x ∈ boxRecoveryFamily r m S b, (y x).isSome then
      ∑ x ∈ boxRecoveryFamily r m S (Classical.choose h), (y x).getD 0
    else 0

/-- Definitional formula for `rmOneStepErasureMLD`. -/
theorem rmOneStepErasureMLD_def (r m : ℕ) (y : (Fin m → ZMod 2) → Option (ZMod 2))
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    rmOneStepErasureMLD r m y S =
      if h : ∃ b : Option (rmPetalSubspaces r S.1),
          ∀ x ∈ boxRecoveryFamily r m S b, (y x).isSome then
        ∑ x ∈ boxRecoveryFamily r m S (Classical.choose h), (y x).getD 0
      else 0 := (rfl)

/-- Any set `T : Set (Fin m → ZMod 2)` that blocks every recovery set in `boxRecoveryFamily r m S`
must contain at least `2 ^ (m - r)` coordinates. -/
theorem min_blocking_erasures_boxRecoveryFamily {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) {T : Set (Fin m → ZMod 2)}
    (hblock : ∀ b : Option (rmPetalSubspaces r S.1),
      ((boxRecoveryFamily r m S b : Set (Fin m → ZMod 2)) ∩ T).Nonempty) :
    2 ^ (m - r) ≤ T.ncard := by
  obtain ⟨x₀, hx₀K, hx₀T⟩ := hblock none
  let T' : Set (Fin m → ZMod 2) := T \ {x₀}
  have htrans : IsTransversal (truncatedSubspaces (ZMod 2) (rmKernelSubmodule S.1) (r + 1)) T' := by
    rw [isTransversal_iff]
    intro C hC
    obtain ⟨F, hFdim, hSF, rfl⟩ := mem_truncatedSubspaces_iff.mp hC
    have hFmem : F ∈ rmPetalSubspaces r S.1 := mem_rmPetalSubspaces_iff.mpr ⟨hSF, hFdim⟩
    obtain ⟨x, hxP, hxT⟩ := hblock (some ⟨F, hFmem⟩)
    rw [Finset.mem_coe, boxRecoveryFamily_some, mem_rmPetalFinset_iff] at hxP
    have hne : x ≠ x₀ := by
      rintro rfl
      exact hxP.2 (Finset.mem_coe.mp hx₀K)
    refine ⟨x, ⟨hxT, hne⟩, hxP.1, fun hxS ↦ ?_⟩
    exact hxP.2 (mem_rmKernelFinset_iff.mpr (mem_rmKernelSubmodule_iff.mp hxS))
  have hSr : Module.finrank (ZMod 2) (rmKernelSubmodule S.1) < r + 1 := by
    rw [finrank_rmKernelSubmodule]
    exact Nat.lt_succ_of_le S.2
  have hlb := pow_sub_one_le_ncard_of_isTransversal_fin hSr hrm htrans
  have hexp : m - (r + 1) + 1 = m - r := by omega
  rw [hexp] at hlb
  have hcard_split : T'.ncard + 1 = T.ncard := by
    have hsub : {x₀} ⊆ T := Set.singleton_subset_iff.mpr hx₀T
    rw [← Set.ncard_singleton x₀, ← Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite T)]
  have hpos : 1 ≤ 2 ^ (m - r) := Nat.one_le_pow (m - r) 2 (by decide)
  omega

/-- Sharpness witness for `min_blocking_erasures_boxRecoveryFamily`: there exists a blocking set of
size `2 ^ (m - r)` intersecting `rmKernelFinset S.1` at `0` and blocking every petal. -/
theorem exists_sharp_blocking_set_boxRecoveryFamily {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    ∃ T : Set (Fin m → ZMod 2),
      T.ncard = 2 ^ (m - r) ∧
        ∀ b : Option (rmPetalSubspaces r S.1),
          ((boxRecoveryFamily r m S b : Set (Fin m → ZMod 2)) ∩ T).Nonempty := by
  have hSr : Module.finrank (ZMod 2) (rmKernelSubmodule S.1) < r + 1 := by
    rw [finrank_rmKernelSubmodule]
    exact Nat.lt_succ_of_le S.2
  obtain ⟨U, hUdim, hUS, _, _⟩ :=
    exists_subspace_optimal_transversal_zmod_two hSr
      (by simpa [Module.finrank_fin_fun] using hrm)
  have htrans :=
    (isTransversal_sdiff_singleton_of_finrank_eq_of_inf_eq_bot_fin hSr hrm
      (by simpa [Module.finrank_fin_fun, show m - (r + 1) + 1 = m - r by omega] using hUdim)
      hUS).1
  refine ⟨(U : Set (Fin m → ZMod 2)), ?_, fun b ↦ ?_⟩
  · rw [← Nat.card_coe_set_eq]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := U)).trans
      (by simpa [Nat.card_zmod, Module.finrank_fin_fun, show m - (r + 1) + 1 = m - r by omega]
        using hUdim)
  · rcases b with _ | F
    · exact ⟨0, zero_mem_rmKernelFinset S.1, U.zero_mem⟩
    · have hFmem : (F.1 : Set (Fin m → ZMod 2)) \ (rmKernelSubmodule S.1 : Set _) ∈
          truncatedSubspaces (ZMod 2) (rmKernelSubmodule S.1) (r + 1) := by
        obtain ⟨hSF, hFdim⟩ := mem_rmPetalSubspaces_iff.mp F.2
        exact mem_truncatedSubspaces_iff.mpr ⟨F.1, hFdim, hSF, rfl⟩
      obtain ⟨v, hvU, hvF⟩ := isTransversal_iff.mp htrans _ hFmem
      refine ⟨v, Finset.mem_coe.mpr (mem_rmPetalFinset_iff.mpr ⟨hvF.1, fun hvK ↦ hvF.2 ?_⟩),
        hvU.1⟩
      exact mem_rmKernelSubmodule_iff.mpr (mem_rmKernelFinset_iff.mp hvK)

/-- Any erasure pattern of weight at most `d_min - 1 = 2 ^ (m - r) - 1` leaves at least one
recovery set in `boxRecoveryFamily r m S` completely unerased. -/
theorem exists_unblocked_boxRecoveryFamily {r m : ℕ} (hrm : r + 1 ≤ m)
    (S : {S : Finset (Fin m) // S.card ≤ r}) (y : (Fin m → ZMod 2) → Option (ZMod 2))
    (her : (erasedCoords y).ncard ≤ 2 ^ (m - r) - 1) :
    ∃ b : Option (rmPetalSubspaces r S.1), ∀ x ∈ boxRecoveryFamily r m S b, (y x).isSome := by
  by_contra hnone
  push Not at hnone
  have hblock : ∀ b : Option (rmPetalSubspaces r S.1),
      ((boxRecoveryFamily r m S b : Set (Fin m → ZMod 2)) ∩ erasedCoords y).Nonempty := by
    intro b
    obtain ⟨x, hxR, hxn⟩ := hnone b
    refine ⟨x, Finset.mem_coe.mpr hxR, mem_erasedCoords_iff.mpr ?_⟩
    cases h : y x
    · rfl
    · simp [h] at hxn
  have hlb := min_blocking_erasures_boxRecoveryFamily hrm S hblock
  have hpos : 1 ≤ 2 ^ (m - r) := Nat.one_le_pow (m - r) 2 (by decide)
  omega

/-- **Theorem 9**: for `r + 1 ≤ m`, `rmOneStepErasureMLD r m`
recovers the full message `a` whenever `y` agrees with `rmEncode r m a` on all unerased
coordinates and at most `d_min - 1 = 2 ^ (m - r) - 1` coordinates are erased. -/
theorem optimal_erasure_decoder {r m : ℕ} (hrm : r + 1 ≤ m)
    {a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2}
    {y : (Fin m → ZMod 2) → Option (ZMod 2)}
    (hconsistent : ∀ x v, y x = some v → v = rmEncode r m a x)
    (her : (erasedCoords y).ncard ≤ 2 ^ (m - r) - 1) :
    rmOneStepErasureMLD r m y = a := by
  ext S
  rw [rmOneStepErasureMLD_def]
  split_ifs with h
  · set b := Classical.choose h
    have hb : ∀ x ∈ boxRecoveryFamily r m S b, (y x).isSome := Classical.choose_spec h
    have hsum : ∑ x ∈ boxRecoveryFamily r m S b, (y x).getD 0 =
        ∑ x ∈ boxRecoveryFamily r m S b, rmEncode r m a x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hb x hx)
      rw [hv, Option.getD_some, hconsistent x v hv]
    rw [hsum]
    exact sum_rmEncode_eq_of_sum_col_eq a (sum_col_rmGenMatrix_boxRecoveryFamily hrm S b)
  · exact False.elim (h (exists_unblocked_boxRecoveryFamily hrm S y her))

end OptimalErasureDecoder

/-! ### 4. Comparison of erasure and error capabilities (Corollary 1) -/

section CorollaryComparison

/-- Error-correction ratio
`qBinom 2 (m - ℓ) (r + 1 - ℓ) / (2 * qBinom 2 (m - ℓ - 1) (r - ℓ))` from the paper's Section 5
corollary. -/
noncomputable def errorCorrectionRatio (r m ℓ : ℕ) : ℝ :=
  ((qBinom 2 (m - ℓ) (r + 1 - ℓ) : ℕ) : ℝ) /
    (2 * ((qBinom 2 (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ))

/-- Definitional formula for `errorCorrectionRatio`. -/
theorem errorCorrectionRatio_def (r m ℓ : ℕ) :
    errorCorrectionRatio r m ℓ =
      ((qBinom 2 (m - ℓ) (r + 1 - ℓ) : ℕ) : ℝ) /
        (2 * ((qBinom 2 (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ)) := (rfl)

/-- Closed-form algebraic evaluation of `errorCorrectionRatio r m ℓ`:
`errorCorrectionRatio r m ℓ = ((2 ^ m : ℝ) - 2 ^ ℓ) / (2 * ((2 ^ (r + 1) : ℝ) - 2 ^ ℓ))`
for `ℓ ≤ r` and `r + 1 ≤ m`. -/
theorem errorCorrectionRatio_eq {r m ℓ : ℕ} (hrm : r + 1 ≤ m) (hℓ : ℓ ≤ r) :
    errorCorrectionRatio r m ℓ =
      ((2 ^ m : ℝ) - (2 ^ ℓ : ℝ)) / (2 * ((2 ^ (r + 1) : ℝ) - (2 ^ ℓ : ℝ))) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < ℓ
  have hS : S.card = ℓ := by
    have hbij : S = Finset.univ.image (Fin.castLE (by omega : ℓ ≤ m)) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have hid := card_rmPetalSubspaces_mul_sub_eq (r := r) ⟨S, by rw [hS]; exact hℓ⟩
  rw [hS] at hid
  have hidR : ((qBinom 2 (m - ℓ) (r + 1 - ℓ) : ℕ) : ℝ) * ((2 ^ (r + 1) : ℝ) - (2 ^ ℓ : ℝ)) =
      ((2 ^ m : ℝ) - (2 ^ ℓ : ℝ)) * ((qBinom 2 (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ) := by
    have hpow1 : 2 ^ ℓ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ ℓ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hcast :
        ((qBinom 2 (m - ℓ) (r + 1 - ℓ) * (2 ^ (r + 1) - 2 ^ ℓ) : ℕ) : ℝ) =
          (((2 ^ m - 2 ^ ℓ) * qBinom 2 (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hid
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpow1, Nat.cast_sub hpow2] at hcast
    simpa [Nat.cast_pow] using hcast
  have hBpos : (0 : ℝ) < ((qBinom 2 (m - ℓ - 1) (r - ℓ) : ℕ) : ℝ) := by
    exact_mod_cast Nat.qBinom_pos 2 (by omega : r - ℓ ≤ m - ℓ - 1)
  have hDpos : (0 : ℝ) < (2 ^ (r + 1) : ℝ) - (2 ^ ℓ : ℝ) := by
    have : 2 ^ ℓ < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hR : (2 ^ ℓ : ℝ) < (2 ^ (r + 1) : ℝ) := by exact_mod_cast this
    linarith
  rw [errorCorrectionRatio_def]
  field_simp [ne_of_gt hBpos, ne_of_gt hDpos]
  linarith

/-- For `r + 2 ≤ m`, `errorCorrectionRatio r m` is strictly increasing on `ℓ ∈ [0, r]`. -/
theorem errorCorrectionRatio_strictMono {r m ℓ₁ ℓ₂ : ℕ} (hrm : r + 2 ≤ m)
    (h12 : ℓ₁ < ℓ₂) (h2r : ℓ₂ ≤ r) :
    errorCorrectionRatio r m ℓ₁ < errorCorrectionRatio r m ℓ₂ := by
  rw [errorCorrectionRatio_eq (by omega) (by omega), errorCorrectionRatio_eq (by omega) h2r]
  have hd₁ : (0 : ℝ) < (2 ^ (r + 1) : ℝ) - (2 ^ ℓ₁ : ℝ) := by
    have : (2 ^ ℓ₁ : ℝ) < (2 ^ (r + 1) : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega)
    linarith
  have hd₂ : (0 : ℝ) < (2 ^ (r + 1) : ℝ) - (2 ^ ℓ₂ : ℝ) := by
    have : (2 ^ ℓ₂ : ℝ) < (2 ^ (r + 1) : ℝ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega)
    linarith
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have h2lt : (2 ^ ℓ₁ : ℝ) < (2 ^ ℓ₂ : ℝ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide) h12
  have hrmlt : (2 ^ (r + 1) : ℝ) < (2 ^ m : ℝ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide) hrm
  nlinarith

/-- For all `r + 1 ≤ m`, `errorCorrectionRatio r m` is monotone non-decreasing on `ℓ ∈ [0, r]`,
and equals `1 / 2` everywhere when `m = r + 1`. -/
theorem errorCorrectionRatio_mono {r m ℓ₁ ℓ₂ : ℕ} (hrm : r + 1 ≤ m)
    (h12 : ℓ₁ ≤ ℓ₂) (h2r : ℓ₂ ≤ r) :
    errorCorrectionRatio r m ℓ₁ ≤ errorCorrectionRatio r m ℓ₂ := by
  rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · rcases Nat.eq_or_lt_of_le hrm with rfl | hmgt
    · rw [errorCorrectionRatio_eq (r := r) (m := r + 1) le_rfl (hlt.le.trans h2r),
        errorCorrectionRatio_eq (r := r) (m := r + 1) le_rfl h2r]
      have hd₁ : (2 ^ (r + 1) : ℝ) - (2 ^ ℓ₁ : ℝ) ≠ 0 := by
        have : (2 ^ ℓ₁ : ℝ) < (2 ^ (r + 1) : ℝ) := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega)
        linarith
      have hd₂ : (2 ^ (r + 1) : ℝ) - (2 ^ ℓ₂ : ℝ) ≠ 0 := by
        have : (2 ^ ℓ₂ : ℝ) < (2 ^ (r + 1) : ℝ) := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide) (by omega)
        linarith
      field_simp [hd₁, hd₂]
      exact le_rfl
    · exact (errorCorrectionRatio_strictMono hmgt hlt h2r).le

/-- **Corollary 1 (Section 5)**: for fixed `r + 1 ≤ m`, the erasure-blocking threshold of Box 1 is
constant at `2 ^ (m - r)` for every message symbol `S` (realized by an `(m - r)`-dimensional
blocking set and beating any `< 2 ^ (m - r)` erasure pattern), whereas `errorCorrectionRatio r m`
is monotone in the symbol order `ℓ` (strictly increasing for `r + 2 ≤ m`). -/
theorem erasure_vs_error_corollary {r m : ℕ} (hrm : r + 1 ≤ m) :
    (∀ S : {S : Finset (Fin m) // S.card ≤ r},
        (∀ y : (Fin m → ZMod 2) → Option (ZMod 2),
          (erasedCoords y).ncard ≤ 2 ^ (m - r) - 1 →
          ∃ b : Option (rmPetalSubspaces r S.1),
            ∀ x ∈ boxRecoveryFamily r m S b, (y x).isSome) ∧
        (∃ T : Set (Fin m → ZMod 2), T.ncard = 2 ^ (m - r) ∧
          ∀ b : Option (rmPetalSubspaces r S.1),
            ((boxRecoveryFamily r m S b : Set (Fin m → ZMod 2)) ∩ T).Nonempty)) ∧
      (∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ r →
        errorCorrectionRatio r m ℓ₁ ≤ errorCorrectionRatio r m ℓ₂) ∧
      (r + 2 ≤ m → ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → ℓ₂ ≤ r →
        errorCorrectionRatio r m ℓ₁ < errorCorrectionRatio r m ℓ₂) :=
  ⟨fun S ↦ ⟨fun y hy ↦ exists_unblocked_boxRecoveryFamily hrm S y hy,
      exists_sharp_blocking_set_boxRecoveryFamily hrm S⟩,
    fun _ _ h12 h2r ↦ errorCorrectionRatio_mono hrm h12 h2r,
    fun hmgt _ _ h12 h2r ↦ errorCorrectionRatio_strictMono hmgt h12 h2r⟩

end CorollaryComparison

end Papers.arxiv_2508_08736
