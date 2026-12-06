module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13678.Defs

import Mathlib.Tactic.FinCases

/-!
# Rotated Surface Code Parameters and Buffer-Round Fault Tolerance

Formalizes the rotated medial surface code parameters and syndrome-extraction buffer-round
fault tolerance from Section 4 (`simulation.tex:3, 12-39`) and Figure 4 (`sc_d3.tex`) of Mayer
et al., *Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`):

1. Rotated `[[9, 1, 3]]` medial surface code `rotatedSurfaceCode3`,
   commutativity, logical dimension `k = 1`, logical operators `rotatedSurfaceCode3LogicalZ` and
   `rotatedSurfaceCode3LogicalX`, minimum distance `d = 3`, and `syndromeExtractionRounds`.
2. General odd-distance `[[(2k+1)^2, 1, 2k+1]]` rotated medial surface code family
   `rotatedSurfaceCode`: universal commutativity `rotatedSurfaceCode_commutes`, logical
   dimension `rotatedSurfaceCode_logicalDim`, row/column logical indicators `rowIndicator` and
   `colIndicator`, and exact minimum distance `rotatedSurfaceCode_dist` for all `k : ℕ`.
3. Syndrome-extraction round lower bound `syndromeExtractionRounds_le_self` and buffer-round
   fault-tolerance property `card_compl_lt_faultThreshold`.
-/

public section

open scoped BigOperators Matrix
open Finset QuantumCoding QuantumInformation

namespace Papers.arxiv_2509_13678

/-! ### 1. Rotated `[[9, 1, 3]]` surface code (`simulation.tex:12-23`, Fig. 4) -/

section RotatedSurfaceCode3

/-- `X`-type parity-check matrix of the rotated `[[9, 1, 3]]` medial surface code on a `3 × 3`
qubit grid (`0..8` row-major) from `simulation.tex` Figure 4. -/
@[expose] def rotatedSurfaceCode3HX : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 1, 1, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1]]

/-- `Z`-type parity-check matrix of the rotated `[[9, 1, 3]]` medial surface code from
`simulation.tex` Figure 4. -/
@[expose] def rotatedSurfaceCode3HZ : Matrix (Fin 4) (Fin 9) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 1],
    ![0, 0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1, 0, 0]]

/-- The rotated `[[9, 1, 3]]` medial surface code (`simulation.tex`, Fig. 3,
`figures/sc_d3.tex`). -/
@[expose] def rotatedSurfaceCode3 : CSSCode (Fin 9) (Fin 4) (Fin 4) where
  hX := rotatedSurfaceCode3HX
  hZ := rotatedSurfaceCode3HZ

/-- Every `X`-check commutes with every `Z`-check on `rotatedSurfaceCode3`. -/
theorem rotatedSurfaceCode3_commutes : rotatedSurfaceCode3.Commutes := by
  rw [CSSCode.commutes_iff_dotProduct]; intro j k; fin_cases j <;> fin_cases k <;> decide

private lemma rotatedSurfaceCode3_rank_eq {H : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    (R : Matrix (Fin 9) (Fin 4) (ZMod 2)) (hmul : H * R = 1) : H.rank = 4 := by
  have hge : 4 ≤ H.rank := by
    calc 4 = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
      _ = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).rank := Matrix.rank_one.symm
      _ = (H * R).rank := by rw [hmul]
      _ ≤ H.rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm (by simpa using Matrix.rank_le_card_height H) hge

/-- `rotatedSurfaceCode3` encodes `k = 1` logical qubit. -/
theorem rotatedSurfaceCode3_logicalDim : rotatedSurfaceCode3.logicalDim = 1 := by
  have hX : rotatedSurfaceCode3.hX.rank = 4 := rotatedSurfaceCode3_rank_eq (Matrix.of ![
    ![0, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]])
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hZ : rotatedSurfaceCode3.hZ.rank = 4 := rotatedSurfaceCode3_rank_eq (Matrix.of ![
    ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
    ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  rw [CSSCode.logicalDim_def, Fintype.card_fin, hX, hZ]

/-- Canonical logical `Z` operator on `rotatedSurfaceCode3` (top horizontal row `{0, 1, 2}`). -/
@[expose] def rotatedSurfaceCode3LogicalZ : Fin 9 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0, 0, 0]

/-- Canonical logical `X` operator on `rotatedSurfaceCode3` (left vertical column `{0, 3, 6}`). -/
@[expose] def rotatedSurfaceCode3LogicalX : Fin 9 → ZMod 2 := ![1, 0, 0, 1, 0, 0, 1, 0, 0]

/-- `rotatedSurfaceCode3LogicalZ` commutes with all `X`-checks (`∈ zNormalizerCode`). -/
theorem rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode :
    rotatedSurfaceCode3LogicalZ ∈ rotatedSurfaceCode3.zNormalizerCode := by
  rw [CSSCode.mem_zNormalizerCode_iff]; ext j; fin_cases j <;> decide

/-- `rotatedSurfaceCode3LogicalX` commutes with all `Z`-checks (`∈ xNormalizerCode`). -/
theorem rotatedSurfaceCode3LogicalX_mem_xNormalizerCode :
    rotatedSurfaceCode3LogicalX ∈ rotatedSurfaceCode3.xNormalizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff]; ext k; fin_cases k <;> decide

/-- `rotatedSurfaceCode3LogicalZ` and `rotatedSurfaceCode3LogicalX` anti-commute
(`dotProduct = 1`). -/
theorem rotatedSurfaceCode3LogicalZ_dot_logicalX :
    rotatedSurfaceCode3LogicalZ ⬝ᵥ rotatedSurfaceCode3LogicalX = 1 := by decide

private lemma notMem_generatedBy_of_dot_one {H : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    {v w : Fin 9 → ZMod 2} (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w = 1) : v ∉ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨a, ha⟩
  have hdot : (a ᵥ* H) ⬝ᵥ w = v ⬝ᵥ w := congrArg (· ⬝ᵥ w) ha
  rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero, hvw] at hdot
  revert hdot; decide

/-- `rotatedSurfaceCode3LogicalZ` is not a `Z`-stabilizer. -/
theorem rotatedSurfaceCode3LogicalZ_notMem_zStabilizerCode :
    rotatedSurfaceCode3LogicalZ ∉ rotatedSurfaceCode3.zStabilizerCode :=
  notMem_generatedBy_of_dot_one
    ((CSSCode.mem_xNormalizerCode_iff _ _).mp rotatedSurfaceCode3LogicalX_mem_xNormalizerCode)
    rotatedSurfaceCode3LogicalZ_dot_logicalX

/-- `rotatedSurfaceCode3LogicalX` is not an `X`-stabilizer. -/
theorem rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode :
    rotatedSurfaceCode3LogicalX ∉ rotatedSurfaceCode3.xStabilizerCode :=
  notMem_generatedBy_of_dot_one
    ((CSSCode.mem_zNormalizerCode_iff _ _).mp rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode)
    (by rw [dotProduct_comm, rotatedSurfaceCode3LogicalZ_dot_logicalX])

/-- `rotatedSurfaceCode3LogicalZ` is a nontrivial `Z`-logical operator. -/
theorem rotatedSurfaceCode3LogicalZ_mem :
    rotatedSurfaceCode3LogicalZ ∈
      (rotatedSurfaceCode3.zNormalizerCode : Set (Fin 9 → ZMod 2)) \
        rotatedSurfaceCode3.zStabilizerCode :=
  ⟨rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode,
    rotatedSurfaceCode3LogicalZ_notMem_zStabilizerCode⟩

/-- `rotatedSurfaceCode3LogicalX` is a nontrivial `X`-logical operator. -/
theorem rotatedSurfaceCode3LogicalX_mem :
    rotatedSurfaceCode3LogicalX ∈
      (rotatedSurfaceCode3.xNormalizerCode : Set (Fin 9 → ZMod 2)) \
        rotatedSurfaceCode3.xStabilizerCode :=
  ⟨rotatedSurfaceCode3LogicalX_mem_xNormalizerCode,
    rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode⟩

private def vecOfNat (n m : ℕ) : Fin n → ZMod 2 := fun i ↦ if Nat.testBit m i.1 then 1 else 0
private def all512 (f : ℕ → Bool) : Bool :=
  (List.range 16).all fun q ↦ (List.range 32).all fun r ↦ f (32 * q + r)

private lemma all512_spec {f : ℕ → Bool} (h : all512 f = true) {m : ℕ} (hm : m < 512) :
    f m = true := by
  have h1 := List.all_eq_true.mp h (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  rwa [Nat.div_add_mod] at h2

private lemma exists_vecOfNat9 (v : Fin 9 → ZMod 2) : ∃ m : ℕ, m < 512 ∧ vecOfNat 9 m = v := by
  have hall : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 : ZMod 2),
      let w : Fin 9 → ZMod 2 := ![x0, x1, x2, x3, x4, x5, x6, x7, x8]
      let m : ℕ := ∑ j : Fin 9, if w j = 1 then 2 ^ j.1 else 0
      m < 512 ∧ vecOfNat 9 m = w := by decide
  have hv : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] := by ext j; fin_cases j <;> rfl
  have h := hall (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
  exact ⟨_, h.1, hv ▸ h.2⟩

private lemma kernel_weight_lt_three_of_all512 {Hcheck Hstab : Matrix (Fin 4) (Fin 9) (ZMod 2)}
    (hall : all512 (fun k ↦
      !(decide (Hcheck *ᵥ vecOfNat 9 k = 0) && decide (hammingNorm (vecOfNat 9 k) < 3)) ||
      ((List.range 16).any fun a ↦ decide (vecOfNat 4 a ᵥ* Hstab = vecOfNat 9 k))) = true)
    {v : Fin 9 → ZMod 2} (hv : Hcheck *ᵥ v = 0) (hw : hammingNorm v < 3) :
    v ∈ Hstab.generatedBy := by
  obtain ⟨m, hm, rfl⟩ := exists_vecOfNat9 v
  have hrow := all512_spec hall hm
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hrow
  rcases hrow with (h1 | h2) | ⟨a, _, ha⟩
  · exact absurd hv h1
  · exact absurd hw h2
  · exact (Matrix.mem_generatedBy_iff (G := Hstab)).mpr ⟨vecOfNat 4 a, ha⟩

/-- `rotatedSurfaceCode3` has minimum CSS distance `d = 3`, confirming the `[[9, 1, 3]]`
parameters of Figure 4 (`simulation.tex:15`). -/
theorem rotatedSurfaceCode3_dist : rotatedSurfaceCode3.dist = 3 := by
  have hz_le : rotatedSurfaceCode3.zDistENat ≤ 3 := by
    simpa [show hammingNorm rotatedSurfaceCode3LogicalZ = 3 by decide] using
      rotatedSurfaceCode3.zDistENat_le_hammingNorm
        rotatedSurfaceCode3LogicalZ_mem_zNormalizerCode
        rotatedSurfaceCode3LogicalZ_notMem_zStabilizerCode
  have hx_le : rotatedSurfaceCode3.xDistENat ≤ 3 := by
    simpa [show hammingNorm rotatedSurfaceCode3LogicalX = 3 by decide] using
      rotatedSurfaceCode3.xDistENat_le_hammingNorm
        rotatedSurfaceCode3LogicalX_mem_xNormalizerCode
        rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode
  have hz_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.zDistENat := by
    rw [CSSCode.le_zDistENat_iff]; intro v hv1 hv2; by_contra hlt
    exact hv2 (kernel_weight_lt_three_of_all512 (by decide)
      ((CSSCode.mem_zNormalizerCode_iff _ _).mp hv1) (by exact_mod_cast lt_of_not_ge hlt))
  have hx_ge : (3 : ℕ∞) ≤ rotatedSurfaceCode3.xDistENat := by
    rw [CSSCode.le_xDistENat_iff]; intro v hv1 hv2; by_contra hlt
    exact hv2 (kernel_weight_lt_three_of_all512 (by decide)
      ((CSSCode.mem_xNormalizerCode_iff _ _).mp hv1) (by exact_mod_cast lt_of_not_ge hlt))
  have hz_eq : rotatedSurfaceCode3.zDist = 3 := by
    rw [CSSCode.zDist_def, le_antisymm hz_le hz_ge]; rfl
  have hx_eq : rotatedSurfaceCode3.xDist = 3 := by
    rw [CSSCode.xDist_def, le_antisymm hx_le hx_ge]; rfl
  rw [CSSCode.dist_def, hx_eq, hz_eq, min_self]

/-- Number of noisy syndrome-extraction rounds `r = 2d` used for logical-idle simulation
(`simulation.tex:27, 31`). -/
@[expose] def syndromeExtractionRounds (d : ℕ) : ℕ := 2 * d
theorem syndromeExtractionRounds_def (d : ℕ) : syndromeExtractionRounds d = 2 * d := rfl
end RotatedSurfaceCode3

/-! ### 2. General `[[(2k+1)^2, 1, 2k+1]]` rotated surface code (`simulation.tex:3, 15-18`) -/

section GeneralRotatedSurfaceCode

/-- Rectangular indicator `1` on `[r₀, r₁] × [c₀, c₁]` and `0` elsewhere on the `(2k+1) × (2k+1)`
data-qubit grid. -/
@[expose] def rectIndicator (k r₀ r₁ c₀ c₁ : ℕ)
    (q : Fin (2 * k + 1) × Fin (2 * k + 1)) : ZMod 2 :=
  if r₀ ≤ q.1.1 ∧ q.1.1 ≤ r₁ ∧ c₀ ≤ q.2.1 ∧ q.2.1 ≤ c₁ then 1 else 0

theorem rectIndicator_def (k r₀ r₁ c₀ c₁ : ℕ) :
    rectIndicator k r₀ r₁ c₀ c₁ = fun q : Fin (2 * k + 1) × Fin (2 * k + 1) ↦
      if r₀ ≤ q.1.1 ∧ q.1.1 ≤ r₁ ∧ c₀ ≤ q.2.1 ∧ q.2.1 ≤ c₁ then 1 else 0 := rfl

@[simp]
theorem rectIndicator_apply (k r₀ r₁ c₀ c₁ : ℕ) (q : Fin (2 * k + 1) × Fin (2 * k + 1)) :
    rectIndicator k r₀ r₁ c₀ c₁ q =
      if r₀ ≤ q.1.1 ∧ q.1.1 ≤ r₁ ∧ c₀ ≤ q.2.1 ∧ q.2.1 ≤ c₁ then 1 else 0 := rfl

/-- `X`-type parity-check matrix of the rotated `[[(2k+1)^2, 1, 2k+1]]` medial surface code. -/
@[expose] def rotatedSurfaceCodeHX (k : ℕ) :
    Matrix ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k)
      (Fin (2 * k + 1) × Fin (2 * k + 1)) (ZMod 2) :=
  Matrix.of fun c q ↦ match c with
    | .inl (i, j) => rectIndicator k (2 * i.1) (2 * i.1 + 1) (2 * j.1 + 1) (2 * j.1 + 2) q
    | .inr (.inl (i, j)) => rectIndicator k (2 * i.1 + 1) (2 * i.1 + 2) (2 * j.1) (2 * j.1 + 1) q
    | .inr (.inr (.inl j)) => rectIndicator k 0 0 (2 * j.1) (2 * j.1 + 1) q
    | .inr (.inr (.inr j)) => rectIndicator k (2 * k) (2 * k) (2 * j.1 + 1) (2 * j.1 + 2) q

/-- `Z`-type parity-check matrix of the rotated `[[(2k+1)^2, 1, 2k+1]]` medial surface code. -/
@[expose] def rotatedSurfaceCodeHZ (k : ℕ) :
    Matrix ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k)
      (Fin (2 * k + 1) × Fin (2 * k + 1)) (ZMod 2) :=
  Matrix.of fun c q ↦ match c with
    | .inl (i, j) => rectIndicator k (2 * i.1) (2 * i.1 + 1) (2 * j.1) (2 * j.1 + 1) q
    | .inr (.inl (i, j)) =>
        rectIndicator k (2 * i.1 + 1) (2 * i.1 + 2) (2 * j.1 + 1) (2 * j.1 + 2) q
    | .inr (.inr (.inl i)) => rectIndicator k (2 * i.1) (2 * i.1 + 1) (2 * k) (2 * k) q
    | .inr (.inr (.inr i)) => rectIndicator k (2 * i.1 + 1) (2 * i.1 + 2) 0 0 q

/-- The general odd-distance `[[(2k+1)^2, 1, 2k+1]]` rotated medial surface code family
(`simulation.tex:3, 15-18`). -/
@[expose] def rotatedSurfaceCode (k : ℕ) :
    CSSCode (Fin (2 * k + 1) × Fin (2 * k + 1))
      ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k)
      ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k) where
  hX := rotatedSurfaceCodeHX k
  hZ := rotatedSurfaceCodeHZ k

private def segFinset (k a b : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.filter fun r ↦ a ≤ r.1 ∧ r.1 ≤ b

private lemma mem_segFinset {k a b : ℕ} {r : Fin (2 * k + 1)} :
    r ∈ segFinset k a b ↔ a ≤ r.1 ∧ r.1 ≤ b := by simp [segFinset]

private lemma even_card_segFinset_disjoint (k a b c d : ℕ) (h : b < c ∨ d < a) :
    Even (segFinset k a b ∩ segFinset k c d).card := by
  have hdisj : Disjoint (segFinset k a b) (segFinset k c d) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2; rw [mem_segFinset] at hr1 hr2; omega
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
  exact Even.zero

private lemma even_card_segFinset_pair_inter (k s : ℕ) (hs : s ≤ 1) (i j : Fin k) :
    Even (segFinset k (2 * i.1 + s) (2 * i.1 + s + 1) ∩
      segFinset k (2 * j.1 + s) (2 * j.1 + s + 1)).card := by
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · exact even_card_segFinset_disjoint k _ _ _ _ (Or.inl (by omega))
  · have hij' : i = j := Fin.ext hij
    subst hij'
    rw [Finset.inter_self]
    let r0 : Fin (2 * k + 1) := ⟨2 * i.1 + s, by omega⟩
    let r1 : Fin (2 * k + 1) := ⟨2 * i.1 + s + 1, by omega⟩
    have hset : segFinset k (2 * i.1 + s) (2 * i.1 + s + 1) = {r0, r1} := by
      ext r; simp only [mem_segFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, r0, r1]
      omega
    rw [hset, Finset.card_pair (by simp [r0, r1, Fin.ext_iff])]
    exact ⟨1, rfl⟩
  · exact even_card_segFinset_disjoint k _ _ _ _ (Or.inr (by omega))

private lemma rectIndicator_dotProduct_eq_zero {k r₀ r₁ c₀ c₁ s₀ s₁ d₀ d₁ : ℕ}
    (h : Even ((segFinset k r₀ r₁ ∩ segFinset k s₀ s₁).card *
      (segFinset k c₀ c₁ ∩ segFinset k d₀ d₁).card)) :
    rectIndicator k r₀ r₁ c₀ c₁ ⬝ᵥ rectIndicator k s₀ s₁ d₀ d₁ = 0 := by
  have heq : ∀ a b e f : ℕ, rectIndicator k a b e f =
      CSSCode.ofSupport (segFinset k a b ×ˢ segFinset k e f) := by
    intro a b e f; ext ⟨r, c⟩
    simp [rectIndicator_apply, CSSCode.ofSupport_apply, Finset.mem_product, mem_segFinset,
      and_assoc]
  rw [heq, heq, CSSCode.dotProduct_eq_zero_iff_even_card_inter, CSSCode.support_ofSupport,
    CSSCode.support_ofSupport, Finset.product_inter_product, Finset.card_product]
  exact h

/-- Every `X`-check commutes with every `Z`-check on `rotatedSurfaceCode k` for all `k : ℕ`. -/
theorem rotatedSurfaceCode_commutes (k : ℕ) : (rotatedSurfaceCode k).Commutes := by
  rw [CSSCode.commutes_iff_dotProduct]
  rintro (⟨i, j⟩ | ⟨i, j⟩ | j | j) (⟨a, b⟩ | ⟨a, b⟩ | a | a) <;>
    refine rectIndicator_dotProduct_eq_zero ?_
  · exact (even_card_segFinset_pair_inter k 0 (by omega) i a).mul_right _
  · exact (even_card_segFinset_pair_inter k 1 (by omega) j b).mul_left _
  · exact (even_card_segFinset_pair_inter k 0 (by omega) i a).mul_right _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inr (by omega))).mul_left _
  · exact (even_card_segFinset_pair_inter k 0 (by omega) j b).mul_left _
  · exact (even_card_segFinset_pair_inter k 1 (by omega) i a).mul_right _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inl (by omega))).mul_left _
  · exact (even_card_segFinset_pair_inter k 1 (by omega) i a).mul_right _
  · exact (even_card_segFinset_pair_inter k 0 (by omega) j b).mul_left _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inl (by omega))).mul_right _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inl (by omega))).mul_left _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inl (by omega))).mul_right _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inr (by omega))).mul_right _
  · exact (even_card_segFinset_pair_inter k 1 (by omega) j b).mul_left _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inr (by omega))).mul_right _
  · exact (even_card_segFinset_disjoint k _ _ _ _ (Or.inr (by omega))).mul_left _

private lemma card_rotatedSurfaceCode_checks (k : ℕ) :
    Fintype.card ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k) =
      2 * k * k + 2 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

private lemma card_rotatedSurfaceCode_qubits (k : ℕ) :
    Fintype.card (Fin (2 * k + 1) × Fin (2 * k + 1)) = 4 * k * k + 4 * k + 1 := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- The general odd-distance rotated surface code encodes at least `1` logical qubit. -/
theorem rotatedSurfaceCode_one_le_logicalDim (k : ℕ) :
    1 ≤ (rotatedSurfaceCode k).logicalDim := by
  rw [CSSCode.logicalDim_def]
  have hX : (rotatedSurfaceCode k).hX.rank ≤ 2 * k * k + 2 * k :=
    (Matrix.rank_le_card_height (rotatedSurfaceCode k).hX).trans_eq
      (card_rotatedSurfaceCode_checks k)
  have hZ : (rotatedSurfaceCode k).hZ.rank ≤ 2 * k * k + 2 * k :=
    (Matrix.rank_le_card_height (rotatedSurfaceCode k).hZ).trans_eq
      (card_rotatedSurfaceCode_checks k)
  rw [card_rotatedSurfaceCode_qubits]
  have hsum : (2 * k * k + 2 * k) + (2 * k * k + 2 * k) + 1 = 4 * k * k + 4 * k + 1 := by ring
  omega

private lemma linearIndependent_rectIndicator {α : Type*} [Finite α] (k : ℕ)
    (r₀ r₁ c₀ c₁ : α → ℕ)
    (H : Matrix α (Fin (2 * k + 1) × Fin (2 * k + 1)) (ZMod 2))
    (hH : ∀ x q, H x q = rectIndicator k (r₀ x) (r₁ x) (c₀ x) (c₁ x) q)
    (hr₀ : ∀ x, r₀ x ≤ r₁ x) (hrk : ∀ x, r₀ x < 2 * k + 1)
    (hc₀ : ∀ x, c₀ x ≤ c₁ x) (hck : ∀ x, c₀ x < 2 * k + 1)
    (hinj : Function.Injective fun x ↦ (r₀ x, c₀ x)) :
    LinearIndependent (ZMod 2) H.row := by
  classical
  cases nonempty_fintype α
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmain : ∀ m : ℕ, ∀ x : α, r₀ x * (2 * k + 1) + c₀ x = m → a x = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro x hmx
      let q : Fin (2 * k + 1) × Fin (2 * k + 1) := (⟨r₀ x, hrk x⟩, ⟨c₀ x, hck x⟩)
      have hq : (∑ y : α, a y • H.row y) q = 0 := congrFun ha q
      rw [Finset.sum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)] at hq
      have hdiag : (a x • H.row x) q = a x := by
        simp only [Pi.smul_apply, Matrix.row_apply, hH x q, rectIndicator_apply, smul_eq_mul]
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨le_rfl, hr₀ x, le_rfl, hc₀ x⟩ hnot), mul_one]
      have hoff : ∑ y ∈ Finset.univ.erase x, (a y • H.row y) q = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        simp only [Pi.smul_apply, Matrix.row_apply, hH y q, rectIndicator_apply, smul_eq_mul]
        split_ifs with hcond
        · have hq1 : q.1.1 = r₀ x := rfl
          have hq2 : q.2.1 = c₀ x := rfl
          rw [hq1, hq2] at hcond
          have hxy_ne : (r₀ y, c₀ y) ≠ (r₀ x, c₀ x) := fun heq ↦ hyx (hinj heq)
          have hwy_lt : r₀ y * (2 * k + 1) + c₀ y < m := by
            rw [← hmx]
            rcases Nat.lt_or_eq_of_le hcond.1 with hr_lt | hr_eq
            · have h1 : r₀ y * (2 * k + 1) + (2 * k + 1) ≤ r₀ x * (2 * k + 1) := by
                rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr_lt
              have hcy : c₀ y < 2 * k + 1 := hck y
              omega
            · have hc_lt : c₀ y < c₀ x := by
                rcases Nat.lt_or_eq_of_le hcond.2.2.1 with hc_lt | hc_eq
                · exact hc_lt
                · exact absurd (Prod.ext hr_eq hc_eq) hxy_ne
              rw [hr_eq]; omega
          rw [ih _ hwy_lt y rfl, zero_mul]
        · exact mul_zero _
      rw [hdiag, hoff, add_zero] at hq
      exact hq
  exact fun x ↦ hmain _ x rfl

private lemma rotatedSurfaceCodeHX_row_linearIndependent (k : ℕ) :
    LinearIndependent (ZMod 2) (rotatedSurfaceCodeHX k).row := by
  let r₀ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.1.1)
      (Sum.elim (fun p ↦ 2 * p.1.1 + 1) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2 * k)))
  let r₁ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.1.1 + 1)
      (Sum.elim (fun p ↦ 2 * p.1.1 + 2) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 2 * k)))
  let c₀ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.2.1 + 1)
      (Sum.elim (fun p ↦ 2 * p.2.1) (Sum.elim (fun j ↦ 2 * j.1) (fun j ↦ 2 * j.1 + 1)))
  let c₁ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.2.1 + 2)
      (Sum.elim (fun p ↦ 2 * p.2.1 + 1) (Sum.elim (fun j ↦ 2 * j.1 + 1) (fun j ↦ 2 * j.1 + 2)))
  refine linearIndependent_rectIndicator k r₀ r₁ c₀ c₁ (rotatedSurfaceCodeHX k) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x q; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;> rfl
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;>
      simp only [r₀, r₁, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;>
      simp only [r₀, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;>
      simp only [c₀, c₁, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;>
      simp only [c₀, Sum.elim_inl, Sum.elim_inr] <;> omega
  · rintro (⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨j₁, hj₁⟩ | ⟨j₁, hj₁⟩)
      (⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨j₂, hj₂⟩ | ⟨j₂, hj₂⟩) h <;>
      dsimp only [r₀, c₀] at h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
      first
      | omega
      | (obtain ⟨h1, h2⟩ := h;
          first | (congr 1; ext <;> dsimp only <;> omega) | (congr 2; ext <;> dsimp only <;> omega))
      | (congr 3; ext; dsimp only; omega)

private lemma rotatedSurfaceCodeHZ_row_linearIndependent (k : ℕ) :
    LinearIndependent (ZMod 2) (rotatedSurfaceCodeHZ k).row := by
  let r₀ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.1.1)
      (Sum.elim (fun p ↦ 2 * p.1.1 + 1) (Sum.elim (fun i ↦ 2 * i.1) (fun i ↦ 2 * i.1 + 1)))
  let r₁ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.1.1 + 1)
      (Sum.elim (fun p ↦ 2 * p.1.1 + 2) (Sum.elim (fun i ↦ 2 * i.1 + 1) (fun i ↦ 2 * i.1 + 2)))
  let c₀ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.2.1)
      (Sum.elim (fun p ↦ 2 * p.2.1 + 1) (Sum.elim (fun _ ↦ 2 * k) (fun _ ↦ 0)))
  let c₁ : (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ Fin k ⊕ Fin k → ℕ :=
    Sum.elim (fun p ↦ 2 * p.2.1 + 1)
      (Sum.elim (fun p ↦ 2 * p.2.1 + 2) (Sum.elim (fun _ ↦ 2 * k) (fun _ ↦ 0)))
  refine linearIndependent_rectIndicator k r₀ r₁ c₀ c₁ (rotatedSurfaceCodeHZ k) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x q; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;> rfl
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;>
      simp only [r₀, r₁, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;>
      simp only [r₀, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;>
      simp only [c₀, c₁, Sum.elim_inl, Sum.elim_inr] <;> omega
  · intro x; rcases x with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;>
      simp only [c₀, Sum.elim_inl, Sum.elim_inr] <;> omega
  · rintro (⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ | ⟨i₁, hi₁⟩ | ⟨i₁, hi₁⟩)
      (⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ | ⟨i₂, hi₂⟩ | ⟨i₂, hi₂⟩) h <;>
      dsimp only [r₀, c₀] at h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
      first
      | omega
      | (obtain ⟨h1, h2⟩ := h;
          first | (congr 1; ext <;> dsimp only <;> omega) | (congr 2; ext <;> dsimp only <;> omega))
      | (congr 3; ext; dsimp only; omega)

/-- The general odd-distance `[[(2k+1)^2, 1, 2k+1]]` rotated surface code encodes `1` logical
qubit for every `k : ℕ`. -/
theorem rotatedSurfaceCode_logicalDim (k : ℕ) : (rotatedSurfaceCode k).logicalDim = 1 := by
  rw [CSSCode.logicalDim_def]
  have hX : (rotatedSurfaceCode k).hX.rank = 2 * k * k + 2 * k :=
    (rotatedSurfaceCodeHX_row_linearIndependent k).rank_matrix.trans
      (card_rotatedSurfaceCode_checks k)
  have hZ : (rotatedSurfaceCode k).hZ.rank = 2 * k * k + 2 * k :=
    (rotatedSurfaceCodeHZ_row_linearIndependent k).rank_matrix.trans
      (card_rotatedSurfaceCode_checks k)
  rw [card_rotatedSurfaceCode_qubits, hX, hZ]
  have hsum : (2 * k * k + 2 * k) + (2 * k * k + 2 * k) + 1 = 4 * k * k + 4 * k + 1 := by ring
  omega

/-- Indicator vector of row `r₀` on the `(2k+1) × (2k+1)` data-qubit grid. -/
@[expose] def rowIndicator (k : ℕ) (r₀ : Fin (2 * k + 1)) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  fun q ↦ if q.1 = r₀ then 1 else 0

theorem rowIndicator_def (k : ℕ) (r₀ : Fin (2 * k + 1)) :
    rowIndicator k r₀ =
      fun q : Fin (2 * k + 1) × Fin (2 * k + 1) ↦ if q.1 = r₀ then 1 else 0 := rfl

@[simp]
theorem rowIndicator_apply (k : ℕ) (r₀ : Fin (2 * k + 1))
    (q : Fin (2 * k + 1) × Fin (2 * k + 1)) :
    rowIndicator k r₀ q = if q.1 = r₀ then 1 else 0 := rfl

/-- Indicator vector of column `c₀` on the `(2k+1) × (2k+1)` data-qubit grid. -/
@[expose] def colIndicator (k : ℕ) (c₀ : Fin (2 * k + 1)) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  fun q ↦ if q.2 = c₀ then 1 else 0

theorem colIndicator_def (k : ℕ) (c₀ : Fin (2 * k + 1)) :
    colIndicator k c₀ =
      fun q : Fin (2 * k + 1) × Fin (2 * k + 1) ↦ if q.2 = c₀ then 1 else 0 := rfl

@[simp]
theorem colIndicator_apply (k : ℕ) (c₀ : Fin (2 * k + 1))
    (q : Fin (2 * k + 1) × Fin (2 * k + 1)) :
    colIndicator k c₀ q = if q.2 = c₀ then 1 else 0 := rfl

/-- Canonical logical `Z` operator on `rotatedSurfaceCode k` (row `0`). -/
@[expose] def rotatedSurfaceCodeLogicalZ (k : ℕ) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  rowIndicator k 0

theorem rotatedSurfaceCodeLogicalZ_def (k : ℕ) :
    rotatedSurfaceCodeLogicalZ k = rowIndicator k 0 := rfl

@[simp]
theorem rotatedSurfaceCodeLogicalZ_apply (k : ℕ)
    (q : Fin (2 * k + 1) × Fin (2 * k + 1)) :
    rotatedSurfaceCodeLogicalZ k q = if q.1 = 0 then 1 else 0 := rfl

/-- Canonical logical `X` operator on `rotatedSurfaceCode k` (column `0`). -/
@[expose] def rotatedSurfaceCodeLogicalX (k : ℕ) :
    Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2 :=
  colIndicator k 0

theorem rotatedSurfaceCodeLogicalX_def (k : ℕ) :
    rotatedSurfaceCodeLogicalX k = colIndicator k 0 := rfl

@[simp]
theorem rotatedSurfaceCodeLogicalX_apply (k : ℕ)
    (q : Fin (2 * k + 1) × Fin (2 * k + 1)) :
    rotatedSurfaceCodeLogicalX k q = if q.2 = 0 then 1 else 0 := rfl

private lemma rowIndicator_eq_rectIndicator (k : ℕ) (r₀ : Fin (2 * k + 1)) :
    rowIndicator k r₀ = rectIndicator k r₀.1 r₀.1 0 (2 * k) := by
  ext q; have := q.1.isLt; have := q.2.isLt
  simp only [rowIndicator_apply, rectIndicator_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma colIndicator_eq_rectIndicator (k : ℕ) (c₀ : Fin (2 * k + 1)) :
    colIndicator k c₀ = rectIndicator k 0 (2 * k) c₀.1 c₀.1 := by
  ext q; have := q.1.isLt; have := q.2.isLt
  simp only [colIndicator_apply, rectIndicator_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma even_card_segFinset_pair (k a : ℕ) (ha : a + 1 ≤ 2 * k) :
    Even (segFinset k a (a + 1) ∩ segFinset k 0 (2 * k)).card := by
  let x0 : Fin (2 * k + 1) := ⟨a, by omega⟩
  let x1 : Fin (2 * k + 1) := ⟨a + 1, by omega⟩
  have hset : segFinset k a (a + 1) ∩ segFinset k 0 (2 * k) = {x0, x1} := by
    ext x
    simp only [Finset.mem_inter, mem_segFinset, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, x0, x1]
    omega
  rw [hset, Finset.card_pair (by simp [x0, x1, Fin.ext_iff])]
  exact ⟨1, rfl⟩

/-- Every row indicator commutes with all `X`-checks (`∈ zNormalizerCode`). -/
theorem rowIndicator_mem_zNormalizerCode (k : ℕ) (r₀ : Fin (2 * k + 1)) :
    rowIndicator k r₀ ∈ (rotatedSurfaceCode k).zNormalizerCode := by
  rw [CSSCode.mem_zNormalizerCode_iff]
  ext c
  rw [Matrix.mulVec_apply, Pi.zero_apply, rowIndicator_eq_rectIndicator]
  rcases c with ⟨i, j⟩ | ⟨i, j⟩ | j | j <;>
    exact rectIndicator_dotProduct_eq_zero
      ((even_card_segFinset_pair k _ (by omega)).mul_left _)

/-- Every column indicator commutes with all `Z`-checks (`∈ xNormalizerCode`). -/
theorem colIndicator_mem_xNormalizerCode (k : ℕ) (c₀ : Fin (2 * k + 1)) :
    colIndicator k c₀ ∈ (rotatedSurfaceCode k).xNormalizerCode := by
  rw [CSSCode.mem_xNormalizerCode_iff]
  ext c
  rw [Matrix.mulVec_apply, Pi.zero_apply, colIndicator_eq_rectIndicator]
  rcases c with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;>
    exact rectIndicator_dotProduct_eq_zero
      ((even_card_segFinset_pair k _ (by omega)).mul_right _)

/-- Every row indicator and column indicator anti-commute (`dotProduct = 1`). -/
@[simp]
theorem rowIndicator_dot_colIndicator (k : ℕ) (r₀ c₀ : Fin (2 * k + 1)) :
    rowIndicator k r₀ ⬝ᵥ colIndicator k c₀ = 1 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [rowIndicator_apply, colIndicator_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every row indicator has Hamming weight `2 * k + 1`. -/
@[simp]
theorem hammingNorm_rowIndicator (k : ℕ) (r₀ : Fin (2 * k + 1)) :
    hammingNorm (rowIndicator k r₀) = 2 * k + 1 := by
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsup : CSSCode.support (rowIndicator k r₀) = ({r₀} : Finset _) ×ˢ Finset.univ := by
    ext ⟨r, c⟩
    simp [CSSCode.mem_support_iff, rowIndicator_apply, eq_comm]
  rw [hsup, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
    one_mul]

/-- Every column indicator has Hamming weight `2 * k + 1`. -/
@[simp]
theorem hammingNorm_colIndicator (k : ℕ) (c₀ : Fin (2 * k + 1)) :
    hammingNorm (colIndicator k c₀) = 2 * k + 1 := by
  rw [← CSSCode.card_support_eq_hammingNorm]
  have hsup : CSSCode.support (colIndicator k c₀) = Finset.univ ×ˢ ({c₀} : Finset _) := by
    ext ⟨r, c⟩
    simp [CSSCode.mem_support_iff, colIndicator_apply, eq_comm]
  rw [hsup, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton,
    mul_one]

private lemma notMem_generatedBy_of_dot_ne_zero {Q C : Type*} [Fintype Q] [Fintype C]
    {H : Matrix C Q (ZMod 2)} {v w : Q → ZMod 2} (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w ≠ 0) :
    v ∉ H.generatedBy := by
  rw [Matrix.mem_generatedBy_iff]
  rintro ⟨a, rfl⟩
  rw [← Matrix.dotProduct_mulVec, hw, dotProduct_zero] at hvw
  exact hvw rfl

private lemma exists_sub_smul_mem_of_finrank_quotient_eq_one {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] {N S : Submodule (ZMod 2) M}
    (hdim : Module.finrank (ZMod 2) (N ⧸ S.comap N.subtype) = 1)
    {x₀ : M} (hx₀N : x₀ ∈ N) (hx₀S : x₀ ∉ S) {v : M} (hv : v ∈ N) :
    ∃ a : ZMod 2, v - a • x₀ ∈ S := by
  let q₀ : N ⧸ S.comap N.subtype := Submodule.Quotient.mk ⟨x₀, hx₀N⟩
  have hq₀ : q₀ ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h0
    exact hx₀S h0
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' q₀ hq₀).mp hdim (Submodule.Quotient.mk ⟨v, hv⟩)
  refine ⟨a, ?_⟩
  have hsub : (Submodule.Quotient.mk (⟨v, hv⟩ - a • ⟨x₀, hx₀N⟩) : N ⧸ S.comap N.subtype) = 0 := by
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ha, sub_self]
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hsub
  exact hsub

private lemma mem_stabilizer_of_finrank_quotient_eq_one_of_dot {Q C : Type*}
    [Fintype Q] [Fintype C] {H : Matrix C Q (ZMod 2)} {N : Submodule (ZMod 2) (Q → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) (N ⧸ H.generatedBy.comap N.subtype) = 1)
    {x₀ w v : Q → ZMod 2} (hx₀N : x₀ ∈ N) (hx₀S : x₀ ∉ H.generatedBy)
    (hvN : v ∈ N) (hw : H *ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) (hx₀w : x₀ ⬝ᵥ w = 1) :
    v ∈ H.generatedBy := by
  obtain ⟨a, ha⟩ := exists_sub_smul_mem_of_finrank_quotient_eq_one hdim hx₀N hx₀S hvN
  have hdot0 : (v - a • x₀) ⬝ᵥ w = 0 := by
    obtain ⟨b, hb⟩ := (Matrix.mem_generatedBy_iff (G := H)).mp ha
    rw [← hb, ← Matrix.dotProduct_mulVec, hw, dotProduct_zero]
  rw [sub_dotProduct, smul_dotProduct, hvw, hx₀w, smul_eq_mul, mul_one,
    zero_sub, neg_eq_zero] at hdot0
  rwa [hdot0, zero_smul, sub_zero] at ha

private lemma exists_dot_colIndicator_eq_zero_of_hammingNorm_lt (k : ℕ)
    {v : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2} (hv : hammingNorm v < 2 * k + 1) :
    ∃ c₀ : Fin (2 * k + 1), v ⬝ᵥ colIndicator k c₀ = 0 := by
  have hcard : (Finset.image Prod.snd (CSSCode.support v)).card <
      (Finset.univ : Finset (Fin (2 * k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (by simpa [CSSCode.card_support_eq_hammingNorm] using hv)
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c₀, Finset.sum_eq_zero fun ⟨r, c⟩ _ ↦ ?_⟩
  by_cases hc : c = c₀
  · subst hc
    have hvr : v (r, c) = 0 := by
      by_contra hnz; exact hc₀ (Finset.mem_image.mpr ⟨(r, c), CSSCode.mem_support_iff.mpr hnz, rfl⟩)
    rw [hvr, zero_mul]
  · rw [colIndicator_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_zero]

private lemma exists_rowIndicator_dot_eq_zero_of_hammingNorm_lt (k : ℕ)
    {v : Fin (2 * k + 1) × Fin (2 * k + 1) → ZMod 2} (hv : hammingNorm v < 2 * k + 1) :
    ∃ r₀ : Fin (2 * k + 1), rowIndicator k r₀ ⬝ᵥ v = 0 := by
  have hcard : (Finset.image Prod.fst (CSSCode.support v)).card <
      (Finset.univ : Finset (Fin (2 * k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_le.trans_lt (by simpa [CSSCode.card_support_eq_hammingNorm] using hv)
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨r₀, Finset.sum_eq_zero fun ⟨r, c⟩ _ ↦ ?_⟩
  by_cases hr : r = r₀
  · subst hr
    have hvc : v (r, c) = 0 := by
      by_contra hnz; exact hr₀ (Finset.mem_image.mpr ⟨(r, c), CSSCode.mem_support_iff.mpr hnz, rfl⟩)
    rw [hvc, mul_zero]
  · rw [rowIndicator_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hr), zero_mul]

/-- The `Z`-distance of `rotatedSurfaceCode k` is `2 * k + 1` for every `k : ℕ`. -/
theorem rotatedSurfaceCode_zDist (k : ℕ) : (rotatedSurfaceCode k).zDist = 2 * k + 1 := by
  have hz_norm := rowIndicator_mem_zNormalizerCode k 0
  have hz_notStab : rowIndicator k 0 ∉ (rotatedSurfaceCode k).zStabilizerCode :=
    notMem_generatedBy_of_dot_ne_zero
      ((CSSCode.mem_xNormalizerCode_iff _ _).mp (colIndicator_mem_xNormalizerCode k 0))
      (by rw [rowIndicator_dot_colIndicator]; exact one_ne_zero)
  have hz_le : (rotatedSurfaceCode k).zDistENat ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
    simpa [hammingNorm_rowIndicator] using
      (rotatedSurfaceCode k).zDistENat_le_hammingNorm hz_norm hz_notStab
  have hdim := (rotatedSurfaceCode_commutes k).logicalDim_eq_finrank_quotient.symm.trans
    (rotatedSurfaceCode_logicalDim k)
  have hz_ge : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (rotatedSurfaceCode k).zDistENat := by
    rw [CSSCode.le_zDistENat_iff]
    intro v hv_norm hv_notStab; by_contra hlt
    obtain ⟨c₀, hc₀⟩ := exists_dot_colIndicator_eq_zero_of_hammingNorm_lt k
      (by exact_mod_cast lt_of_not_ge hlt)
    exact hv_notStab (mem_stabilizer_of_finrank_quotient_eq_one_of_dot hdim hz_norm hz_notStab
      hv_norm ((CSSCode.mem_xNormalizerCode_iff _ _).mp (colIndicator_mem_xNormalizerCode k c₀))
      hc₀ (rowIndicator_dot_colIndicator k 0 c₀))
  rw [CSSCode.zDist_def, le_antisymm hz_le hz_ge]; rfl

/-- The `X`-distance of `rotatedSurfaceCode k` is `2 * k + 1` for every `k : ℕ`. -/
theorem rotatedSurfaceCode_xDist (k : ℕ) : (rotatedSurfaceCode k).xDist = 2 * k + 1 := by
  have hx_norm := colIndicator_mem_xNormalizerCode k 0
  have hx_notStab : colIndicator k 0 ∉ (rotatedSurfaceCode k).xStabilizerCode :=
    notMem_generatedBy_of_dot_ne_zero
      ((CSSCode.mem_zNormalizerCode_iff _ _).mp (rowIndicator_mem_zNormalizerCode k 0))
      (by rw [dotProduct_comm, rowIndicator_dot_colIndicator]; exact one_ne_zero)
  have hx_le : (rotatedSurfaceCode k).xDistENat ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
    simpa [hammingNorm_colIndicator] using
      (rotatedSurfaceCode k).xDistENat_le_hammingNorm hx_norm hx_notStab
  have hdim := (rotatedSurfaceCode_commutes k).logicalDim_eq_finrank_xQuotient.symm.trans
    (rotatedSurfaceCode_logicalDim k)
  have hx_ge : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (rotatedSurfaceCode k).xDistENat := by
    rw [CSSCode.le_xDistENat_iff]
    intro v hv_norm hv_notStab; by_contra hlt
    obtain ⟨r₀, hr₀⟩ := exists_rowIndicator_dot_eq_zero_of_hammingNorm_lt k
      (by exact_mod_cast lt_of_not_ge hlt)
    exact hv_notStab (mem_stabilizer_of_finrank_quotient_eq_one_of_dot hdim hx_norm hx_notStab
      hv_norm ((CSSCode.mem_zNormalizerCode_iff _ _).mp (rowIndicator_mem_zNormalizerCode k r₀))
      (by rw [dotProduct_comm, hr₀]) (by rw [dotProduct_comm, rowIndicator_dot_colIndicator]))
  rw [CSSCode.xDist_def, le_antisymm hx_le hx_ge]; rfl

/-- The general odd-distance rotated surface code `rotatedSurfaceCode k` has minimum CSS distance
`d = 2 * k + 1` for every `k : ℕ` (`simulation.tex:3, 15-18`). -/
theorem rotatedSurfaceCode_dist (k : ℕ) : (rotatedSurfaceCode k).dist = 2 * k + 1 := by
  rw [CSSCode.dist_def, rotatedSurfaceCode_xDist, rotatedSurfaceCode_zDist, min_self]

end GeneralRotatedSurfaceCode

/-! ### 3. Syndrome-extraction buffer rounds (`simulation.tex:27-39`) -/

section BufferRounds

/-- Total syndrome-extraction rounds `2d` are at least `d`. -/
theorem syndromeExtractionRounds_le_self (d : ℕ) : d ≤ syndromeExtractionRounds d := by
  rw [syndromeExtractionRounds_def]
  omega

/-- **Buffer-round fault-tolerance property (`simulation.tex:27-39`)**: for `0 < d` and any
faulty-round subset `S : Finset (Fin (syndromeExtractionRounds d))` with
`S.card < faultThreshold d`, strictly more than `d / 2` of the latter `d` buffer rounds are
fault-free. -/
theorem card_compl_lt_faultThreshold (d : ℕ) (hd : 0 < d)
    (S : Finset (Fin (syndromeExtractionRounds d))) (hS : S.card < faultThreshold d) :
    d / 2 <
      (Finset.univ.filter fun r : Fin (syndromeExtractionRounds d) ↦ d ≤ r.1 ∧ r ∉ S).card := by
  classical
  let B : Finset (Fin (syndromeExtractionRounds d)) := Finset.univ.filter fun r ↦ d ≤ r.1
  have hB_card : B.card = d := by
    let f : Fin d → Fin (syndromeExtractionRounds d) :=
      fun i ↦ ⟨d + i.1, by rw [syndromeExtractionRounds_def]; omega⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      Fin.ext (by have := Fin.ext_iff.mp h; dsimp [f] at this; omega)
    have hB_eq : B = Finset.univ.image f := by
      ext r
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff, f]
      constructor
      · intro hr
        have hlt : r.1 < 2 * d := by simpa [syndromeExtractionRounds_def] using r.isLt
        exact ⟨⟨r.1 - d, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨i, hi⟩; omega
    rw [hB_eq, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_univ,
      Fintype.card_fin]
  have hfilt : (Finset.univ.filter fun r : Fin (syndromeExtractionRounds d) ↦ d ≤ r.1 ∧ r ∉ S) =
      B \ S := by ext r; simp [B]
  have hsum := Finset.card_sdiff_add_card_inter B S
  have hinter : (B ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have hhalf : d / 2 < d := Nat.div_lt_self hd (by decide)
  rw [faultThreshold_def] at hS
  rw [hfilt]; omega

end BufferRounds

attribute [nolint defsWithUnderscore]
  rotatedSurfaceCode3HX rotatedSurfaceCode3HZ rotatedSurfaceCode3
  rotatedSurfaceCode3LogicalZ rotatedSurfaceCode3LogicalX syndromeExtractionRounds
  rectIndicator rotatedSurfaceCodeHX rotatedSurfaceCodeHZ rotatedSurfaceCode
  rowIndicator colIndicator rotatedSurfaceCodeLogicalZ rotatedSurfaceCodeLogicalX

end Papers.arxiv_2509_13678
