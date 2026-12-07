module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.GramDeterminants

/-!
# Explicit Small-Spin Dual Partitions

Formalizes all explicit small-spin dual partition formulas and Gram matrix evaluations in Sections
4, 5, and 6 of `arXiv:2504.05850v2` (`gft2.tex`).

## Main declarations

* `pairPartition0Fin2`, `dualPartition0_fin2`: spin-2 one-point dual (`\label{ex1pt}`,
  `\label{ex1pta}`).
* `π12_34`, `π13_24`, `π14_23`, `dualPartition0_fin4_π12_34`: spin-4 one-point duals
  (`\label{ex1pt}`, `\label{ex1pta}`).
* `pSing1`, `dualPartition1_fin1`, `pPair`, `pSing`, `dualPartition1_fin2_pPair`,
  `dualPartition1_fin2_pSing`, `p12_3`, `p13_2`, `p23_1`, `pSing3`, `dualPartition1_fin3_p12_3`,
  `dualPartition1_fin3_pSing3`: two-point duals for $|\alpha| = 1, 2, 3$ (`\label{ex2pta}`).
* `qSlot1`, `qSlot2`, `pairBilinMatrix2_fin1_entries`, `pairBilinMatrix2_fin1_det`,
  `dualPartition2_fin1_qSlot1`, `dualPartition2_fin1_qSlot2`: three-point spin-1 Gram matrix,
  determinant, and duals (`\label{zz}`).

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(lines 519--555), Section 5 (lines 671--686), and Section 6 (lines 760--774).
-/

public section

namespace Papers.arxiv_2504_05850

section SmallSpinDuals

private theorem ratFunc_X_sub_C_ne_zero (c : ℚ) : (RatFunc.X : RatFunc ℚ) - RatFunc.C c ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have hp : (Polynomial.X - Polynomial.C c : Polynomial ℚ) = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (h.trans (map_zero _).symm)
  have hd := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_X_sub_C] at hd
  exact one_ne_zero hd

private theorem ratFunc_X_add_C_ne_zero (c : ℚ) : (RatFunc.X : RatFunc ℚ) + RatFunc.C c ≠ 0 := by
  have h := ratFunc_X_sub_C_ne_zero (-c)
  simpa [sub_neg_eq_add] using h

/-- The unique pair partition `{01}` in `PairPartition0 (Fin 2)`. -/
def pairPartition0Fin2 : PairPartition0 (Fin 2) :=
  ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)⟩

/-- Unfolding `pairPartition0Fin2`. -/
theorem pairPartition0Fin2_def :
    pairPartition0Fin2 =
      ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)⟩ := by rfl

/-- Every element of `PairPartition0 (Fin 2)` equals `pairPartition0Fin2`. -/
theorem eq_pairPartition0Fin2 (π : PairPartition0 (Fin 2)) : π = pairPartition0Fin2 := by
  have hcard : ({pairPartition0Fin2} : Finset (PairPartition0 (Fin 2))).card =
      Fintype.card (PairPartition0 (Fin 2)) := by
    rw [Finset.card_singleton, card_pairPartition0_fin_two]
  have hmem : π ∈ ({pairPartition0Fin2} : Finset (PairPartition0 (Fin 2))) := by
    rw [Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ π
  exact Finset.mem_singleton.mp hmem

/-- Example 5 (`\label{ex1pt}`, `\label{ex1pta}`, `gft2.tex:519--522, 550`): for `I = Fin 2`,
the dual of `{12}` is `(1 / D) {12}`. -/
theorem dualPartition0_fin2 :
    dualPartition0 (Fin 2) pairPartition0Fin2 pairPartition0Fin2 = (RatFunc.X)⁻¹ := by
  have h := eq_dualPartition0_of_biorthogonal pairPartition0Fin2
    (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (fun σ => by
      have hσ : σ = pairPartition0Fin2 := eq_pairPartition0Fin2 σ
      subst hσ
      have huniv : (Finset.univ : Finset (PairPartition0 (Fin 2))) = {pairPartition0Fin2} := by
        ext τ; simp [eq_pairPartition0Fin2 τ]
      rw [huniv, Finset.sum_singleton, pairBilin0_def, pairBilinPoly0_diag]
      change algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 1) * (RatFunc.X)⁻¹ =
        if pairPartition0Fin2 = pairPartition0Fin2 then 1 else 0
      rw [pow_one, RatFunc.algebraMap_X, mul_inv_cancel₀ RatFunc.X_ne_zero, ite_eq_left rfl])
  exact (congr_fun h pairPartition0Fin2).symm

/-- Pair partition `{01, 23}` (`{12, 34}` in 1-indexed notation) in `PairPartition0 (Fin 4)`. -/
def π12_34 : PairPartition0 (Fin 4) :=
  ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)⟩

/-- Pair partition `{02, 13}` (`{13, 24}` in 1-indexed notation) in `PairPartition0 (Fin 4)`. -/
def π13_24 : PairPartition0 (Fin 4) :=
  ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)⟩

/-- Pair partition `{03, 12}` (`{14, 23}` in 1-indexed notation) in `PairPartition0 (Fin 4)`. -/
def π14_23 : PairPartition0 (Fin 4) :=
  ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)⟩

/-- Unfolding `π12_34`. -/
theorem π12_34_def :
    π12_34 =
      ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)⟩ := by
  rfl

/-- Unfolding `π13_24`. -/
theorem π13_24_def :
    π13_24 =
      ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)⟩ := by
  rfl

/-- Unfolding `π14_23`. -/
theorem π14_23_def :
    π14_23 =
      ⟨TauCeti.PerfectMatching.mk (Equiv.swap 0 3 * Equiv.swap 1 2) (by decide) (by decide)⟩ := by
  rfl

private theorem π12_34_ne_π13_24 : π12_34 ≠ π13_24 := by
  intro h
  have h0 := congrArg (fun π : PairPartition0 (Fin 4) => π.toPerfectMatching.val 0) h
  rw [π12_34_def, π13_24_def] at h0
  simp only [TauCeti.PerfectMatching.val_mk] at h0
  revert h0; decide

private theorem π12_34_ne_π14_23 : π12_34 ≠ π14_23 := by
  intro h
  have h0 := congrArg (fun π : PairPartition0 (Fin 4) => π.toPerfectMatching.val 0) h
  rw [π12_34_def, π14_23_def] at h0
  simp only [TauCeti.PerfectMatching.val_mk] at h0
  revert h0; decide

private theorem π13_24_ne_π14_23 : π13_24 ≠ π14_23 := by
  intro h
  have h0 := congrArg (fun π : PairPartition0 (Fin 4) => π.toPerfectMatching.val 0) h
  rw [π13_24_def, π14_23_def] at h0
  simp only [TauCeti.PerfectMatching.val_mk] at h0
  revert h0; decide

/-- `PairPartition0 (Fin 4)` consists of the three partitions `π12_34`, `π13_24`, `π14_23`. -/
theorem univ_pairPartition0_fin4 :
    (Finset.univ : Finset (PairPartition0 (Fin 4))) = {π12_34, π13_24, π14_23} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_insert_of_notMem, Finset.card_pair π13_24_ne_π14_23, card_pairPartition0_fin_four]
  simp [π12_34_ne_π13_24, π12_34_ne_π14_23]

private theorem pairBilin0_fin4_eq (π₁ π₂ : PairPartition0 (Fin 4)) :
    pairBilin0 π₁ π₂ = if π₁ = π₂ then RatFunc.X ^ 2 else RatFunc.X := by
  split_ifs with h
  · subst h
    rw [pairBilin0_def, pairBilinPoly0_diag]
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2) = RatFunc.X ^ 2
    rw [map_pow, RatFunc.algebraMap_X]
  · have hlt : (pairBilinPoly0 π₁ π₂).natDegree < 2 := pairBilinPoly0_natDegree_lt_of_ne h
    rw [pairBilinPoly0_def, Polynomial.natDegree_X_pow] at hlt
    have hge : 1 ≤ loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val := by
      classical
      rw [loopCount_eq_card]
      refine Finset.card_pos.mpr ⟨Quotient.mk'' (0 : Fin 4), ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun x _ => ⟨π₁.apply_ne x, π₂.apply_ne x⟩⟩
    have heq1 : loopCount π₁.toPerfectMatching.val π₂.toPerfectMatching.val = 1 := by omega
    rw [pairBilin0_def, pairBilinPoly0_def, heq1, pow_one, RatFunc.algebraMap_X]

/-- Examples 5 & 6 (`\label{ex1pt}`, `\label{ex1pta}`, `gft2.tex:523--532, 551--552`): explicit
rational dual $\hat\pi_1 = ((D + 1)\pi_1 - \pi_2 - \pi_3) / ((D - 1) D (D + 2))$ of `π12_34` in
`PairPartition0 (Fin 4)`. -/
theorem dualPartition0_fin4_π12_34 (σ : PairPartition0 (Fin 4)) :
    dualPartition0 (Fin 4) π12_34 σ =
      if σ = π12_34 then
        (RatFunc.X + 1) / ((RatFunc.X - 1) * RatFunc.X * (RatFunc.X + 2))
      else
        -1 / ((RatFunc.X - 1) * RatFunc.X * (RatFunc.X + 2)) := by
  let D : RatFunc ℚ := RatFunc.X
  let v : PairPartition0 (Fin 4) → RatFunc ℚ := fun τ =>
    if τ = π12_34 then (D + 1) / ((D - 1) * D * (D + 2))
    else -1 / ((D - 1) * D * (D + 2))
  have hX : D ≠ 0 := RatFunc.X_ne_zero
  have hXm1 : D - 1 ≠ 0 := by simpa [D] using ratFunc_X_sub_C_ne_zero 1
  have hXp2 : D + 2 ≠ 0 := by simpa [D] using ratFunc_X_add_C_ne_zero 2
  have hden : (D - 1) * D * (D + 2) ≠ 0 := mul_ne_zero (mul_ne_zero hXm1 hX) hXp2
  have hv : v = dualPartition0 (Fin 4) π12_34 := by
    refine eq_dualPartition0_of_biorthogonal π12_34 v fun τ => ?_
    have hmem : τ ∈ ({π12_34, π13_24, π14_23} : Finset (PairPartition0 (Fin 4))) := by
      rw [← univ_pairPartition0_fin4]
      exact Finset.mem_univ τ
    rw [univ_pairPartition0_fin4, Finset.sum_insert, Finset.sum_pair π13_24_ne_π14_23]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · simp only [pairBilin0_fin4_eq, v, ↓reduceIte, π12_34_ne_π13_24,
          π12_34_ne_π14_23, π12_34_ne_π13_24.symm, π12_34_ne_π14_23.symm]
        change D ^ 2 * ((D + 1) / ((D - 1) * D * (D + 2))) +
          (D * (-1 / ((D - 1) * D * (D + 2))) + D * (-1 / ((D - 1) * D * (D + 2)))) = 1
        calc D ^ 2 * ((D + 1) / ((D - 1) * D * (D + 2))) +
              (D * (-1 / ((D - 1) * D * (D + 2))) + D * (-1 / ((D - 1) * D * (D + 2))))
            = (D ^ 2 * (D + 1) - 2 * D) / ((D - 1) * D * (D + 2)) := by ring
          _ = ((D - 1) * D * (D + 2)) / ((D - 1) * D * (D + 2)) := by congr 1; ring
          _ = 1 := div_self hden
      · simp only [pairBilin0_fin4_eq, v, ↓reduceIte,
          π12_34_ne_π14_23.symm, π13_24_ne_π14_23, π12_34_ne_π13_24.symm]
        change D * ((D + 1) / ((D - 1) * D * (D + 2))) +
          (D ^ 2 * (-1 / ((D - 1) * D * (D + 2))) + D * (-1 / ((D - 1) * D * (D + 2)))) = 0
        ring
      · simp only [pairBilin0_fin4_eq, v, ↓reduceIte,
          π12_34_ne_π13_24.symm, π13_24_ne_π14_23.symm, π12_34_ne_π14_23.symm]
        change D * ((D + 1) / ((D - 1) * D * (D + 2))) +
          (D * (-1 / ((D - 1) * D * (D + 2))) + D ^ 2 * (-1 / ((D - 1) * D * (D + 2)))) = 0
        ring
    · simp [π12_34_ne_π13_24, π12_34_ne_π14_23]
  exact (congr_fun hv σ).symm

/-- Value of `dualPartition0 (Fin 4) π12_34` at `π12_34`. -/
theorem dualPartition0_fin4_π12_34_self :
    dualPartition0 (Fin 4) π12_34 π12_34 =
      (RatFunc.X + 1) / ((RatFunc.X - 1) * RatFunc.X * (RatFunc.X + 2)) := by
  rw [dualPartition0_fin4_π12_34, ite_eq_left rfl]

/-- Value of `dualPartition0 (Fin 4) π12_34` at `π13_24`. -/
theorem dualPartition0_fin4_π12_34_π13_24 :
    dualPartition0 (Fin 4) π12_34 π13_24 =
      -1 / ((RatFunc.X - 1) * RatFunc.X * (RatFunc.X + 2)) := by
  rw [dualPartition0_fin4_π12_34, ite_eq_right π12_34_ne_π13_24.symm]

/-- Value of `dualPartition0 (Fin 4) π12_34` at `π14_23`. -/
theorem dualPartition0_fin4_π12_34_π14_23 :
    dualPartition0 (Fin 4) π12_34 π14_23 =
      -1 / ((RatFunc.X - 1) * RatFunc.X * (RatFunc.X + 2)) := by
  rw [dualPartition0_fin4_π12_34, ite_eq_right π12_34_ne_π14_23.symm]

/-- Unique partition `(∅, 1)` in `PairPartition1 (Fin 1)`. -/
def pSing1 : PairPartition1 (Fin 1) := ⟨1, fun _ => rfl⟩

/-- Unfolding `pSing1`. -/
theorem pSing1_def : pSing1 = ⟨1, fun _ => rfl⟩ := by rfl

/-- Every element of `PairPartition1 (Fin 1)` equals `pSing1`. -/
theorem eq_pSing1 (π : PairPartition1 (Fin 1)) : π = pSing1 := by
  have hcard : ({pSing1} : Finset (PairPartition1 (Fin 1))).card =
      Fintype.card (PairPartition1 (Fin 1)) := by
    rw [Finset.card_singleton, card_pairPartition1_one]
  have hmem : π ∈ ({pSing1} : Finset (PairPartition1 (Fin 1))) := by
    rw [Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ π
  exact Finset.mem_singleton.mp hmem

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:671`): for `I = Fin 1`, `dualPartition1` is `1`. -/
theorem dualPartition1_fin1 : dualPartition1 (Fin 1) pSing1 pSing1 = 1 := by
  have h := eq_dualPartition1_of_biorthogonal pSing1 (fun _ => 1) fun σ => by
    have hσ : σ = pSing1 := eq_pSing1 σ
    subst hσ
    have huniv : (Finset.univ : Finset (PairPartition1 (Fin 1))) = {pSing1} := by
      ext τ; simp [eq_pSing1 τ]
    rw [huniv, Finset.sum_singleton, pairBilin1_def,
      pairBilinPoly1_eq_one_of_pairCount_eq_zero (Or.inl (by rw [pSing1_def]; decide))]
    simp
  exact (congr_fun h pSing1).symm

/-- Pair partition `({01}, ∅)` (`({12}, ∅)` in 1-indexed notation) in `PairPartition1 (Fin 2)`. -/
def pPair : PairPartition1 (Fin 2) :=
  ⟨Equiv.swap 0 1, fun x => Equiv.swap_apply_self 0 1 x⟩

/-- Singleton partition `(∅, 01)` (`(∅, 12)` in 1-indexed notation) in `PairPartition1 (Fin 2)`. -/
def pSing : PairPartition1 (Fin 2) := ⟨1, fun _ => rfl⟩

/-- Unfolding `pPair`. -/
theorem pPair_def : pPair = ⟨Equiv.swap 0 1, fun x => Equiv.swap_apply_self 0 1 x⟩ := by rfl

/-- Unfolding `pSing`. -/
theorem pSing_def : pSing = ⟨1, fun _ => rfl⟩ := by rfl

private theorem pPair_ne_pSing : pPair ≠ pSing := by
  intro h
  have h0 := congrArg (fun π : PairPartition1 (Fin 2) => π.pair 0) h
  rw [pPair_def, pSing_def] at h0
  revert h0; decide

/-- `PairPartition1 (Fin 2)` consists of `pPair` and `pSing`. -/
theorem univ_pairPartition1_fin2 :
    (Finset.univ : Finset (PairPartition1 (Fin 2))) = {pPair, pSing} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_pair pPair_ne_pSing, card_pairPartition1_eq_sum]
  decide

private theorem pairBilin1_fin2_eq (π₁ π₂ : PairPartition1 (Fin 2)) :
    pairBilin1 π₁ π₂ = if π₁ = pPair ∧ π₂ = pPair then RatFunc.X else 1 := by
  have hmem1 : π₁ ∈ ({pPair, pSing} : Finset (PairPartition1 (Fin 2))) := by
    rw [← univ_pairPartition1_fin2]; exact Finset.mem_univ π₁
  have hmem2 : π₂ ∈ ({pPair, pSing} : Finset (PairPartition1 (Fin 2))) := by
    rw [← univ_pairPartition1_fin2]; exact Finset.mem_univ π₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
  · rw [ite_eq_left ⟨rfl, rfl⟩, pairBilin1_def, pairBilinPoly1_diag]
    have hp : pPair.pairCount = 1 := by rw [pPair_def]; decide
    rw [hp, pow_one, RatFunc.algebraMap_X]
  · rw [ite_eq_right (fun h => pPair_ne_pSing h.2.symm), pairBilin1_def,
      pairBilinPoly1_eq_one_of_pairCount_eq_zero (Or.inr (by rw [pSing_def]; decide)), map_one]
  · rw [ite_eq_right (fun h => pPair_ne_pSing h.1.symm), pairBilin1_def,
      pairBilinPoly1_eq_one_of_pairCount_eq_zero (Or.inl (by rw [pSing_def]; decide)), map_one]
  · rw [ite_eq_right (fun h => pPair_ne_pSing h.1.symm), pairBilin1_def,
      pairBilinPoly1_eq_one_of_pairCount_eq_zero (Or.inl (by rw [pSing_def]; decide)), map_one]

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:673--677`): explicit dual of `pPair` in
`PairPartition1 (Fin 2)` has coefficients `(1 / (D - 1), -1 / (D - 1))`. -/
theorem dualPartition1_fin2_pPair (σ : PairPartition1 (Fin 2)) :
    dualPartition1 (Fin 2) pPair σ =
      if σ = pPair then 1 / (RatFunc.X - 1) else -1 / (RatFunc.X - 1) := by
  let D : RatFunc ℚ := RatFunc.X
  have hXm1 : D - 1 ≠ 0 := by simpa [D] using ratFunc_X_sub_C_ne_zero 1
  let v : PairPartition1 (Fin 2) → RatFunc ℚ := fun τ =>
    if τ = pPair then 1 / (D - 1) else -1 / (D - 1)
  have hv : v = dualPartition1 (Fin 2) pPair := by
    refine eq_dualPartition1_of_biorthogonal pPair v fun τ => ?_
    have hmem : τ ∈ ({pPair, pSing} : Finset (PairPartition1 (Fin 2))) := by
      rw [← univ_pairPartition1_fin2]; exact Finset.mem_univ τ
    rw [univ_pairPartition1_fin2, Finset.sum_pair pPair_ne_pSing]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp only [pairBilin1_fin2_eq, v, true_and, ↓reduceIte, pPair_ne_pSing.symm]
      change D * (1 / (D - 1)) + 1 * (-1 / (D - 1)) = 1
      calc D * (1 / (D - 1)) + 1 * (-1 / (D - 1))
          = (D - 1) / (D - 1) := by ring
        _ = 1 := div_self hXm1
    · simp only [pairBilin1_fin2_eq, v, pPair_ne_pSing.symm, false_and, ↓reduceIte]
      change 1 * (1 / (D - 1)) + 1 * (-1 / (D - 1)) = 0
      ring
  exact (congr_fun hv σ).symm

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:673--677`): explicit dual of `pSing` in
`PairPartition1 (Fin 2)` has coefficients `(-1 / (D - 1), D / (D - 1))`. -/
theorem dualPartition1_fin2_pSing (σ : PairPartition1 (Fin 2)) :
    dualPartition1 (Fin 2) pSing σ =
      if σ = pPair then -1 / (RatFunc.X - 1) else RatFunc.X / (RatFunc.X - 1) := by
  let D : RatFunc ℚ := RatFunc.X
  have hXm1 : D - 1 ≠ 0 := by simpa [D] using ratFunc_X_sub_C_ne_zero 1
  let v : PairPartition1 (Fin 2) → RatFunc ℚ := fun τ =>
    if τ = pPair then -1 / (D - 1) else D / (D - 1)
  have hv : v = dualPartition1 (Fin 2) pSing := by
    refine eq_dualPartition1_of_biorthogonal pSing v fun τ => ?_
    have hmem : τ ∈ ({pPair, pSing} : Finset (PairPartition1 (Fin 2))) := by
      rw [← univ_pairPartition1_fin2]; exact Finset.mem_univ τ
    rw [univ_pairPartition1_fin2, Finset.sum_pair pPair_ne_pSing]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp only [pairBilin1_fin2_eq, v, true_and, ↓reduceIte, pPair_ne_pSing,
        pPair_ne_pSing.symm]
      change D * (-1 / (D - 1)) + 1 * (D / (D - 1)) = 0
      ring
    · simp only [pairBilin1_fin2_eq, v, pPair_ne_pSing.symm, false_and, ↓reduceIte]
      change 1 * (-1 / (D - 1)) + 1 * (D / (D - 1)) = 1
      calc 1 * (-1 / (D - 1)) + 1 * (D / (D - 1))
          = (D - 1) / (D - 1) := by ring
        _ = 1 := div_self hXm1
  exact (congr_fun hv σ).symm

/-- Partition `({01}, 2)` (`({12}, 3)` in 1-indexed notation) in `PairPartition1 (Fin 3)`. -/
def p12_3 : PairPartition1 (Fin 3) :=
  ⟨Equiv.swap 0 1, fun x => Equiv.swap_apply_self 0 1 x⟩

/-- Partition `({02}, 1)` (`({13}, 2)` in 1-indexed notation) in `PairPartition1 (Fin 3)`. -/
def p13_2 : PairPartition1 (Fin 3) :=
  ⟨Equiv.swap 0 2, fun x => Equiv.swap_apply_self 0 2 x⟩

/-- Partition `({12}, 0)` (`({23}, 1)` in 1-indexed notation) in `PairPartition1 (Fin 3)`. -/
def p23_1 : PairPartition1 (Fin 3) :=
  ⟨Equiv.swap 1 2, fun x => Equiv.swap_apply_self 1 2 x⟩

/-- Singleton partition `(∅, 012)` (`(∅, 123)` in 1-indexed notation) in
`PairPartition1 (Fin 3)`. -/
def pSing3 : PairPartition1 (Fin 3) := ⟨1, fun _ => rfl⟩

/-- Unfolding `p12_3`. -/
theorem p12_3_def : p12_3 = ⟨Equiv.swap 0 1, fun x => Equiv.swap_apply_self 0 1 x⟩ := by rfl

/-- Unfolding `p13_2`. -/
theorem p13_2_def : p13_2 = ⟨Equiv.swap 0 2, fun x => Equiv.swap_apply_self 0 2 x⟩ := by rfl

/-- Unfolding `p23_1`. -/
theorem p23_1_def : p23_1 = ⟨Equiv.swap 1 2, fun x => Equiv.swap_apply_self 1 2 x⟩ := by rfl

/-- Unfolding `pSing3`. -/
theorem pSing3_def : pSing3 = ⟨1, fun _ => rfl⟩ := by rfl

private theorem fin3_parts_ne :
    p12_3 ≠ p13_2 ∧ p12_3 ≠ p23_1 ∧ p12_3 ≠ pSing3 ∧
      p13_2 ≠ p23_1 ∧ p13_2 ≠ pSing3 ∧ p23_1 ≠ pSing3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h;
     have h0 := congrArg (fun π : PairPartition1 (Fin 3) => π.pair 0) h;
     have h1 := congrArg (fun π : PairPartition1 (Fin 3) => π.pair 1) h;
     try rw [p12_3_def] at h0 h1;
     try rw [p13_2_def] at h0 h1;
     try rw [p23_1_def] at h0 h1;
     try rw [pSing3_def] at h0 h1;
     revert h0 h1; decide)

/-- `PairPartition1 (Fin 3)` consists of `p12_3`, `p13_2`, `p23_1`, and `pSing3`. -/
theorem univ_pairPartition1_fin3 :
    (Finset.univ : Finset (PairPartition1 (Fin 3))) = {p12_3, p13_2, p23_1, pSing3} := by
  rcases fin3_parts_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34,
    card_pairPartition1_eq_sum]
  · decide
  · simp [h23, h24]
  · simp [h12, h13, h14]

private theorem pairBilin1_fin3_eq (π₁ π₂ : PairPartition1 (Fin 3)) :
    pairBilin1 π₁ π₂ = if π₁ = π₂ ∧ π₁ ≠ pSing3 then RatFunc.X else 1 := by
  have hp_le : ∀ π : PairPartition1 (Fin 3), π.pairCount ≤ 1 := by
    intro π
    have h := π.two_mul_pairCount_add_singletonCount
    rw [Fintype.card_fin] at h
    omega
  by_cases heq : π₁ = π₂
  · subst heq
    by_cases hs : π₁ = pSing3
    · subst hs
      rw [ite_eq_right (fun h => h.2 rfl), pairBilin1_def,
        pairBilinPoly1_eq_one_of_pairCount_eq_zero (Or.inl (by rw [pSing3_def]; decide)), map_one]
    · rw [ite_eq_left ⟨rfl, hs⟩, pairBilin1_def, pairBilinPoly1_diag]
      have hmem : π₁ ∈ ({p12_3, p13_2, p23_1, pSing3} : Finset (PairPartition1 (Fin 3))) := by
        rw [← univ_pairPartition1_fin3]; exact Finset.mem_univ π₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hp1 : π₁.pairCount = 1 := by
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [p12_3_def]; decide
        · rw [p13_2_def]; decide
        · rw [p23_1_def]; decide
        · exact False.elim (hs rfl)
      rw [hp1, pow_one, RatFunc.algebraMap_X]
  · rw [ite_eq_right (fun h => heq h.1)]
    have hlt := pairBilinPoly1_natDegree_lt_max_of_ne heq
    have hmax : max π₁.pairCount π₂.pairCount ≤ 1 := max_le (hp_le π₁) (hp_le π₂)
    rw [pairBilinPoly1_def, Polynomial.natDegree_X_pow] at hlt
    have h0 : loopCount π₁.pair π₂.pair = 0 := by omega
    rw [pairBilin1_def, pairBilinPoly1_def, h0, pow_zero, map_one]

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:680--681`): explicit dual of `p12_3` in
`PairPartition1 (Fin 3)` has coefficients `(1 / (D - 1), 0, 0, -1 / (D - 1))`. -/
theorem dualPartition1_fin3_p12_3 (σ : PairPartition1 (Fin 3)) :
    dualPartition1 (Fin 3) p12_3 σ =
      if σ = p12_3 then 1 / (RatFunc.X - 1)
      else if σ = pSing3 then -1 / (RatFunc.X - 1)
      else 0 := by
  rcases fin3_parts_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  let D : RatFunc ℚ := RatFunc.X
  have hXm1 : D - 1 ≠ 0 := by simpa [D] using ratFunc_X_sub_C_ne_zero 1
  let v : PairPartition1 (Fin 3) → RatFunc ℚ := fun τ =>
    if τ = p12_3 then 1 / (D - 1) else if τ = pSing3 then -1 / (D - 1) else 0
  have hv : v = dualPartition1 (Fin 3) p12_3 := by
    refine eq_dualPartition1_of_biorthogonal p12_3 v fun τ => ?_
    have hmem : τ ∈ ({p12_3, p13_2, p23_1, pSing3} : Finset (PairPartition1 (Fin 3))) := by
      rw [← univ_pairPartition1_fin3]; exact Finset.mem_univ τ
    rw [univ_pairPartition1_fin3, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h34]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h12, h13, h14, h12.symm, h13.symm, h14.symm, h24, h34, not_false_eq_true, false_and]
        change D * (1 / (D - 1)) + (1 * 0 + (1 * 0 + 1 * (-1 / (D - 1)))) = 1
        calc D * (1 / (D - 1)) + (1 * 0 + (1 * 0 + 1 * (-1 / (D - 1))))
            = (D - 1) / (D - 1) := by ring
          _ = 1 := div_self hXm1
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h12.symm, h13.symm, h23, h24, h34, h14.symm, not_false_eq_true, false_and]
        ring
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h12.symm, h13.symm, h23.symm, h24, h34, h14.symm, not_false_eq_true, false_and]
        ring
      · simp only [pairBilin1_fin3_eq, v, ne_eq, ↓reduceIte,
          h12.symm, h13.symm, h24, h34, h14.symm, h24.symm, h34.symm, not_true_eq_false,
          and_false]
        ring
    · simp [h23, h24]
    · simp [h12, h13, h14]
  exact (congr_fun hv σ).symm

/-- Example 9 (`\label{ex2pta}`, `gft2.tex:682--683`): explicit dual of `pSing3` in
`PairPartition1 (Fin 3)` has coefficients
`(-1 / (D - 1), -1 / (D - 1), -1 / (D - 1), (D + 2) / (D - 1))`. -/
theorem dualPartition1_fin3_pSing3 (σ : PairPartition1 (Fin 3)) :
    dualPartition1 (Fin 3) pSing3 σ =
      if σ = pSing3 then (RatFunc.X + 2) / (RatFunc.X - 1)
      else -1 / (RatFunc.X - 1) := by
  rcases fin3_parts_ne with ⟨h12, h13, h14, h23, h24, h34⟩
  let D : RatFunc ℚ := RatFunc.X
  have hXm1 : D - 1 ≠ 0 := by simpa [D] using ratFunc_X_sub_C_ne_zero 1
  let v : PairPartition1 (Fin 3) → RatFunc ℚ := fun τ =>
    if τ = pSing3 then (D + 2) / (D - 1) else -1 / (D - 1)
  have hv : v = dualPartition1 (Fin 3) pSing3 := by
    refine eq_dualPartition1_of_biorthogonal pSing3 v fun τ => ?_
    have hmem : τ ∈ ({p12_3, p13_2, p23_1, pSing3} : Finset (PairPartition1 (Fin 3))) := by
      rw [← univ_pairPartition1_fin3]; exact Finset.mem_univ τ
    rw [univ_pairPartition1_fin3, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair h34]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h12, h13, h14, h24, h34, not_false_eq_true, false_and]
        ring
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h12.symm, h23, h24, h14, h34, not_false_eq_true, false_and]
        ring
      · simp only [pairBilin1_fin3_eq, v, true_and, ne_eq, ↓reduceIte,
          h13.symm, h23.symm, h34, h14, h24, not_false_eq_true, false_and]
        ring
      · simp only [pairBilin1_fin3_eq, v, ne_eq, ↓reduceIte,
          h14, h14.symm, h24, h24.symm, h34, h34.symm, not_true_eq_false, and_false]
        change 1 * (-1 / (D - 1)) +
          (1 * (-1 / (D - 1)) + (1 * (-1 / (D - 1)) + 1 * ((D + 2) / (D - 1)))) = 1
        calc 1 * (-1 / (D - 1)) +
              (1 * (-1 / (D - 1)) + (1 * (-1 / (D - 1)) + 1 * ((D + 2) / (D - 1))))
            = (D - 1) / (D - 1) := by ring
          _ = 1 := div_self hXm1
    · simp [h23, h24]
    · simp [h12, h13, h14]
  exact (congr_fun hv σ).symm

/-- Slot-`0` singleton partition `(∅, 1, ∅)` in `PairPartition2 (Fin 1)`. -/
def qSlot1 : PairPartition2 (Fin 1) :=
  ⟨1, fun _ => rfl, fun _ => some 0, fun _ => by simp⟩

/-- Slot-`1` singleton partition `(∅, ∅, 1)` in `PairPartition2 (Fin 1)`. -/
def qSlot2 : PairPartition2 (Fin 1) :=
  ⟨1, fun _ => rfl, fun _ => some 1, fun _ => by simp⟩

/-- Unfolding `qSlot1`. -/
theorem qSlot1_def : qSlot1 = ⟨1, fun _ => rfl, fun _ => some 0, fun _ => by simp⟩ := by rfl

/-- Unfolding `qSlot2`. -/
theorem qSlot2_def : qSlot2 = ⟨1, fun _ => rfl, fun _ => some 1, fun _ => by simp⟩ := by rfl

private theorem qSlot1_ne_qSlot2 : qSlot1 ≠ qSlot2 := by
  intro h
  have h0 := congrArg (fun π : PairPartition2 (Fin 1) => π.slot 0) h
  rw [qSlot1_def, qSlot2_def] at h0
  simp at h0

/-- Equivalence between `Fin 2` and `PairPartition2 (Fin 1)` sending `0 ↦ qSlot1` and
`1 ↦ qSlot2`. -/
def fin2EquivPairPartition2Fin1 : Fin 2 ≃ PairPartition2 (Fin 1) := by
  have huniv : ({qSlot1, qSlot2} : Finset (PairPartition2 (Fin 1))) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_pair qSlot1_ne_qSlot2, card_pairPartition2_fin_one]
  exact
    { toFun := ![qSlot1, qSlot2]
      invFun := fun π => if π = qSlot1 then 0 else 1
      left_inv := fun i => by
        fin_cases i
        · simp
        · simp [qSlot1_ne_qSlot2.symm]
      right_inv := fun π => by
        have hmem : π ∈ ({qSlot1, qSlot2} : Finset (PairPartition2 (Fin 1))) := by
          rw [huniv]; exact Finset.mem_univ π
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · simp
        · simp [qSlot1_ne_qSlot2.symm] }

@[simp]
theorem fin2EquivPairPartition2Fin1_zero : fin2EquivPairPartition2Fin1 0 = qSlot1 := by rfl

@[simp]
theorem fin2EquivPairPartition2Fin1_one : fin2EquivPairPartition2Fin1 1 = qSlot2 := by rfl

/-- `PairPartition2 (Fin 1)` consists of `qSlot1` and `qSlot2`. -/
theorem univ_pairPartition2_fin1 :
    (Finset.univ : Finset (PairPartition2 (Fin 1))) = {qSlot1, qSlot2} := by
  symm
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_pair qSlot1_ne_qSlot2, card_pairPartition2_fin_one]

/-- Canonical variable $z = X_1$ in `FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
noncomputable def zFrac : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 1)

/-- Canonical variable $\bar z = X_2$ in `FractionRing (MvPolynomial (Fin 3) ℚ)`. -/
noncomputable def zBarFrac : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 2)

/-- Unfolding `zFrac`. -/
theorem zFrac_def :
    zFrac = algebraMap (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 1) := by rfl

/-- Unfolding `zBarFrac`. -/
theorem zBarFrac_def :
    zBarFrac = algebraMap (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 2) := by rfl

private theorem zFrac_sub_zBarFrac_ne_zero : zFrac - zBarFrac ≠ 0 := by
  rw [zFrac_def, zBarFrac_def, ← map_sub]
  intro h
  have hp : (MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 3) ℚ)
      (FractionRing (MvPolynomial (Fin 3) ℚ)) (h.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval ![0, (1 : ℚ), 0]) hp
  simp at hev

private theorem pairBilinPoly2_fin1_eq (π₁ π₂ : PairPartition2 (Fin 1))
    (h1 : π₁.pair = 1) (h2 : π₂.pair = 1) :
    pairBilinPoly2 π₁ π₂ =
      openStringWeightPoly (fixedSlot π₁ ⟨0, by simp [h1]⟩)
        (fixedSlot π₂ ⟨0, by simp [h2]⟩) := by
  classical
  have hl0 : loopCount π₁.pair π₂.pair = 0 := by
    rw [h1, h2]
    have hle := loopCount_le_pairCount (σ₁ := (1 : Equiv.Perm (Fin 1)))
      (σ₂ := (1 : Equiv.Perm (Fin 1))) (fun _ => rfl)
    have hp0 : pairCount (1 : Equiv.Perm (Fin 1)) = 0 := by decide
    omega
  rw [pairBilinPoly2_def, hl0, pow_zero, one_mul]
  have hid := map_openStringPoly (RingHom.id (MvPolynomial (Fin 3) ℚ)) π₁ π₂
  rw [RingHom.id_apply] at hid
  rw [hid]
  let E := {x : Fin 1 // π₁.pair x = x} ⊕ {y : Fin 1 // π₂.pair y = y}
  let vL : E := Sum.inl ⟨0, by simp [h1]⟩
  let vR : E := Sum.inr ⟨0, by simp [h2]⟩
  have hMvL : (openStringMatching π₁.involutive π₂.involutive).val vL = vR :=
    openStringMatching_isolated_inl π₁.involutive π₂.involutive (by simp [h1]) (by simp [h2])
  have hv_all : ∀ v : E, v = vL ∨ v = vR := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact Or.inl (congrArg Sum.inl (Subtype.ext (Fin.eq_zero x)))
    · exact Or.inr (congrArg Sum.inr (Subtype.ext (Fin.eq_zero y)))
  have hsingle : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid
      (openStringMatching π₁.involutive π₂.involutive).val), q = Quotient.mk'' vL := by
    intro q
    induction q using Quotient.ind with | _ v
    apply Quotient.sound
    change (openStringMatching π₁.involutive π₂.involutive).val.SameCycle v vL
    rw [Equiv.Perm.sameCycle_comm, involutive_sameCycle_iff _
      (openStringMatching π₁.involutive π₂.involutive).apply_apply]
    rcases hv_all v with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hMvL.symm
  refine Finset.prod_eq_single (Quotient.mk'' vL) ?_ ?_ |>.trans ?_
  · intro q _ hq
    exact False.elim (hq (hsingle q))
  · intro hnot
    exact False.elim (hnot (by convert Finset.mem_univ _))
  · change openStringWeightPoly (endpointSlot π₁ π₂ vL)
      (endpointSlot π₁ π₂ ((openStringMatching π₁.involutive π₂.involutive).val vL)) = _
    rw [hMvL]
    rfl

private theorem algebraMap_mvPoly_C_half :
    algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
      (MvPolynomial.C (1 / 2 : ℚ)) = (1 / 2 : FractionRing (MvPolynomial (Fin 3) ℚ)) := by
  have h2 : (2 : FractionRing (MvPolynomial (Fin 3) ℚ)) ≠ 0 := two_ne_zero
  apply mul_right_cancel₀ h2
  have hc2 : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial (Fin 3) ℚ) * (2 : MvPolynomial (Fin 3) ℚ) =
      1 := by
    rw [show (2 : MvPolynomial (Fin 3) ℚ) = MvPolynomial.C (2 : ℚ) from
      (map_ofNat MvPolynomial.C 2).symm, ← map_mul]
    norm_num
  have hmul : algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
      (MvPolynomial.C (1 / 2 : ℚ)) * 2 = 1 := by
    rw [show (2 : FractionRing (MvPolynomial (Fin 3) ℚ)) =
      algebraMap (MvPolynomial (Fin 3) ℚ) _ (2 : MvPolynomial (Fin 3) ℚ) from
      (map_ofNat (algebraMap (MvPolynomial (Fin 3) ℚ) _) 2).symm,
      ← map_mul, hc2, map_one]
  rw [hmul]
  norm_num

/-- Example 11 (`\label{zz}`, `gft2.tex:760--766`): the `2 × 2` Gram matrix entries of
`pairBilinMatrix2 (Fin 1)` on `qSlot1` and `qSlot2` are `1`, `(z + z̄) / 2`, `(z + z̄) / 2`, and
`z * z̄`. -/
theorem pairBilinMatrix2_fin1_entries :
    pairBilinMatrix2 (Fin 1) qSlot1 qSlot1 = 1 ∧
      pairBilinMatrix2 (Fin 1) qSlot1 qSlot2 = (zFrac + zBarFrac) / 2 ∧
      pairBilinMatrix2 (Fin 1) qSlot2 qSlot1 = (zFrac + zBarFrac) / 2 ∧
      pairBilinMatrix2 (Fin 1) qSlot2 qSlot2 = zFrac * zBarFrac := by
  have hs1 : fixedSlot qSlot1 ⟨0, rfl⟩ = 0 := by rw [fixedSlot_def]; rfl
  have hs2 : fixedSlot qSlot2 ⟨0, rfl⟩ = 1 := by rw [fixedSlot_def]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairBilinMatrix2_apply, pairBilin2_def, pairBilinPoly2_fin1_eq qSlot1 qSlot1 rfl rfl,
      hs1, openStringWeightPoly_zero_zero, map_one]
  · rw [pairBilinMatrix2_apply, pairBilin2_def, pairBilinPoly2_fin1_eq qSlot1 qSlot2 rfl rfl,
      hs1, hs2, openStringWeightPoly_zero_one, map_mul, map_add, ← zFrac_def, ← zBarFrac_def,
      algebraMap_mvPoly_C_half]
    ring
  · rw [pairBilinMatrix2_apply, pairBilin2_def, pairBilinPoly2_fin1_eq qSlot2 qSlot1 rfl rfl,
      hs1, hs2, openStringWeightPoly_one_zero, map_mul, map_add, ← zFrac_def, ← zBarFrac_def,
      algebraMap_mvPoly_C_half]
    ring
  · rw [pairBilinMatrix2_apply, pairBilin2_def, pairBilinPoly2_fin1_eq qSlot2 qSlot2 rfl rfl,
      hs2, openStringWeightPoly_one_one, map_mul, ← zFrac_def, ← zBarFrac_def]

/-- Example 11 (`\label{zz}`, `gft2.tex:767`): `(pairBilinMatrix2 (Fin 1)).det` equals
`-(z - z̄) ^ 2 / 4`. -/
theorem pairBilinMatrix2_fin1_det :
    (pairBilinMatrix2 (Fin 1)).det = -(zFrac - zBarFrac) ^ 2 / 4 := by
  rw [← Matrix.det_reindex_self fin2EquivPairPartition2Fin1.symm (pairBilinMatrix2 (Fin 1)),
    Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    fin2EquivPairPartition2Fin1_zero, fin2EquivPairPartition2Fin1_one]
  rcases pairBilinMatrix2_fin1_entries with ⟨h11, h12, h21, h22⟩
  rw [h11, h12, h21, h22]
  ring

/-- Example 11 (`\label{zz}`, `gft2.tex:770`): explicit rational-function dual of `qSlot1` in
`PairPartition2 (Fin 1)`. -/
theorem dualPartition2_fin1_qSlot1 (σ : PairPartition2 (Fin 1)) :
    dualPartition2 (Fin 1) qSlot1 σ =
      if σ = qSlot1 then -4 * zFrac * zBarFrac / (zFrac - zBarFrac) ^ 2
      else 2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2 := by
  have hne : (zFrac - zBarFrac) ^ 2 ≠ 0 := pow_ne_zero 2 zFrac_sub_zBarFrac_ne_zero
  rcases pairBilinMatrix2_fin1_entries with ⟨h11, h12, h21, h22⟩
  let v : PairPartition2 (Fin 1) → FractionRing (MvPolynomial (Fin 3) ℚ) := fun τ =>
    if τ = qSlot1 then -4 * zFrac * zBarFrac / (zFrac - zBarFrac) ^ 2
    else 2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2
  have hv : v = dualPartition2 (Fin 1) qSlot1 := by
    refine eq_dualPartition2_of_biorthogonal qSlot1 v fun τ => ?_
    have hmem : τ ∈ ({qSlot1, qSlot2} : Finset (PairPartition2 (Fin 1))) := by
      rw [← univ_pairPartition2_fin1]; exact Finset.mem_univ τ
    rw [univ_pairPartition2_fin1, Finset.sum_pair qSlot1_ne_qSlot2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · change pairBilinMatrix2 (Fin 1) qSlot1 qSlot1 * v qSlot1 +
        pairBilinMatrix2 (Fin 1) qSlot1 qSlot2 * v qSlot2 = if qSlot1 = qSlot1 then 1 else 0
      rw [h11, h12]
      simp only [v, ↓reduceIte, qSlot1_ne_qSlot2.symm]
      rw [one_mul]
      calc -4 * zFrac * zBarFrac / (zFrac - zBarFrac) ^ 2 +
            (zFrac + zBarFrac) / 2 * (2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2)
          = (-4 * zFrac * zBarFrac + (zFrac + zBarFrac) ^ 2) / (zFrac - zBarFrac) ^ 2 := by ring
        _ = (zFrac - zBarFrac) ^ 2 / (zFrac - zBarFrac) ^ 2 := by congr 1; ring
        _ = 1 := div_self hne
    · change pairBilinMatrix2 (Fin 1) qSlot2 qSlot1 * v qSlot1 +
        pairBilinMatrix2 (Fin 1) qSlot2 qSlot2 * v qSlot2 = if qSlot2 = qSlot1 then 1 else 0
      rw [h21, h22]
      simp only [v, ↓reduceIte, qSlot1_ne_qSlot2.symm]
      ring
  exact (congr_fun hv σ).symm

/-- Example 11 (`\label{zz}`, `gft2.tex:771`): explicit rational-function dual of `qSlot2` in
`PairPartition2 (Fin 1)`. -/
theorem dualPartition2_fin1_qSlot2 (σ : PairPartition2 (Fin 1)) :
    dualPartition2 (Fin 1) qSlot2 σ =
      if σ = qSlot1 then 2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2
      else -4 / (zFrac - zBarFrac) ^ 2 := by
  have hne : (zFrac - zBarFrac) ^ 2 ≠ 0 := pow_ne_zero 2 zFrac_sub_zBarFrac_ne_zero
  rcases pairBilinMatrix2_fin1_entries with ⟨h11, h12, h21, h22⟩
  let v : PairPartition2 (Fin 1) → FractionRing (MvPolynomial (Fin 3) ℚ) := fun τ =>
    if τ = qSlot1 then 2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2
    else -4 / (zFrac - zBarFrac) ^ 2
  have hv : v = dualPartition2 (Fin 1) qSlot2 := by
    refine eq_dualPartition2_of_biorthogonal qSlot2 v fun τ => ?_
    have hmem : τ ∈ ({qSlot1, qSlot2} : Finset (PairPartition2 (Fin 1))) := by
      rw [← univ_pairPartition2_fin1]; exact Finset.mem_univ τ
    rw [univ_pairPartition2_fin1, Finset.sum_pair qSlot1_ne_qSlot2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · change pairBilinMatrix2 (Fin 1) qSlot1 qSlot1 * v qSlot1 +
        pairBilinMatrix2 (Fin 1) qSlot1 qSlot2 * v qSlot2 = if qSlot1 = qSlot2 then 1 else 0
      rw [h11, h12]
      simp only [v, ↓reduceIte, qSlot1_ne_qSlot2, qSlot1_ne_qSlot2.symm]
      ring
    · change pairBilinMatrix2 (Fin 1) qSlot2 qSlot1 * v qSlot1 +
        pairBilinMatrix2 (Fin 1) qSlot2 qSlot2 * v qSlot2 = if qSlot2 = qSlot2 then 1 else 0
      rw [h21, h22]
      simp only [v, ↓reduceIte, qSlot1_ne_qSlot2.symm]
      calc (zFrac + zBarFrac) / 2 * (2 * (zFrac + zBarFrac) / (zFrac - zBarFrac) ^ 2) +
            zFrac * zBarFrac * (-4 / (zFrac - zBarFrac) ^ 2)
          = ((zFrac + zBarFrac) ^ 2 - 4 * zFrac * zBarFrac) / (zFrac - zBarFrac) ^ 2 := by ring
        _ = (zFrac - zBarFrac) ^ 2 / (zFrac - zBarFrac) ^ 2 := by congr 1; ring
        _ = 1 := div_self hne
  exact (congr_fun hv σ).symm

end SmallSpinDuals

end Papers.arxiv_2504_05850
