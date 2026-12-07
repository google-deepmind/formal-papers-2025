module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phuc Tran, Nisheeth K. Vishnoi,
   "Perturbation Bounds for Low-Rank Inverse Approximations under Noise", arXiv:2510.25571 (v1),
   https://arxiv.org/abs/2510.25571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25571.Counterexamples

/-!
# Counterexample to Un-Repaired Theorem 5.1 (`arXiv:2510.25571v1`)

This module proves `erratum_theo_main0_counterexample`, documenting the statement discrepancy in
the un-repaired doubling definition `r = min {r₁, r₂}` and the condition `2 λ_k ≤ λ_{k - r₁}` in
Theorem 5.1 (`inverse-arxiv.tex`, lines 983–987; see
`README.md`, `## Formalization Notes`):

- Even when `x = 0` and all hypotheses of Theorem 5.1 hold strictly on a `7 × 7` invertible real
  symmetric family (`k = 5, p = 4, k₁ = 3, r₁ = 3, r₂ = 1, I_r = {2, 3, 4, 5}`), off-diagonal
  coupling between `I_r` and `I_rᶜ` causes a constant `Θ(1)` singular-subspace rotation error
  `‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖ > 1 / 50`, violating `C * (‖E‖ / (σ₇ σ_{7-r})
  + ...)` as `‖E‖ = O(δ) → 0` for both `r = min r₁ r₂ = 1` and `r = I_r.card = 4`.

## Source correspondence

- `inverse-arxiv.tex`, Theorem 5.1, lines
  983–987 (`erratum_theo_main0_counterexample`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2510_25571

section CounterexampleMain0

private noncomputable def dMain0 (δ : ℝ) : Fin 7 → ℝ :=
  ![21, 10 + δ, 10, 6, 5 + δ / 4, -(6 / 5), -20]

private noncomputable def eigAE (δ : ℝ) : Fin 7 → ℝ :=
  ![21, 10 + (1600 / 1519) * δ, 10 - (81 / 1519) * δ, 6, 5 + δ / 4, -(6 / 5), -20]

private noncomputable def qBlock41 : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 40 / 41
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 9 / 41
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 9 / 41
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then -(40 / 41)
    else if i = j then 1 else 0

private lemma qBlock41_transpose : qBlock41ᵀ = qBlock41 := by
  ext i j
  simp only [Matrix.transpose_apply, qBlock41, Matrix.of_apply]
  by_cases h11 : (j : ℕ) = 1 ∧ (i : ℕ) = 1
  · simp [h11.1, h11.2]
  · by_cases h12 : (j : ℕ) = 1 ∧ (i : ℕ) = 2
    · simp [h12.1, h12.2]
    · by_cases h21 : (j : ℕ) = 2 ∧ (i : ℕ) = 1
      · simp [h21.1, h21.2]
      · by_cases h22 : (j : ℕ) = 2 ∧ (i : ℕ) = 2
        · simp [h22.1, h22.2]
        · have hne1 : ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 1) := by tauto
          have hne2 : ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 2) := by tauto
          have hne3 : ¬ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) := by tauto
          have hne4 : ¬ ((i : ℕ) = 2 ∧ (j : ℕ) = 2) := by tauto
          simp [h11, h12, h21, h22, hne1, hne2, hne3, hne4, eq_comm]

private lemma qBlock41_mul_diag_mul_transpose (f : Fin 7 → ℝ) (i j : Fin 7) :
    (qBlock41 * Matrix.diagonal f * qBlock41ᵀ) i j =
      if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (1600 / 1681 : ℝ) * f 1 + (81 / 1681) * f 2
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then (360 / 1681 : ℝ) * f 1 - (360 / 1681) * f 2
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then (360 / 1681 : ℝ) * f 1 - (360 / 1681) * f 2
      else if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then (81 / 1681 : ℝ) * f 1 + (1600 / 1681) * f 2
      else if i = j then f i else 0 := by
  have hsum : (qBlock41 * Matrix.diagonal f * qBlock41ᵀ) i j =
      ∑ a : Fin 7, qBlock41 i a * f a * qBlock41 j a := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [hsum]
  by_cases hi : (i : ℕ) = 1 ∨ (i : ℕ) = 2
  · have hni1 : ¬ ((i : ℕ) ≠ 1 ∧ (i : ℕ) ≠ 2) := by tauto
    by_cases hj : (j : ℕ) = 1 ∨ (j : ℕ) = 2
    · have h12_sum : (∑ a : Fin 7, qBlock41 i a * f a * qBlock41 j a) =
          qBlock41 i 1 * f 1 * qBlock41 j 1 + qBlock41 i 2 * f 2 * qBlock41 j 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 7)),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (2 : Fin 7)⟩)]
        have hrest : ∑ a ∈ (Finset.univ.erase (1 : Fin 7)).erase (2 : Fin 7),
            qBlock41 i a * f a * qBlock41 j a = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have ha2 : (a : ℕ) ≠ 2 := fun h ↦
            Finset.ne_of_mem_erase ha (Fin.ext h)
          have ha1 : (a : ℕ) ≠ 1 := fun h ↦
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha) (Fin.ext h)
          have hia : i ≠ a := fun h ↦ by subst h; rcases hi with h | h <;> omega
          have h0 : qBlock41 i a = 0 := by
            dsimp [qBlock41]; simp [ha1, ha2, hia]
          rw [h0, zero_mul, zero_mul]
        rw [hrest, add_zero]
      rw [h12_sum]
      rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
      · simp only [hi1, hj1, and_self, ↓reduceIte, qBlock41, Matrix.of_apply]
        norm_num; ring
      · simp only [hi1, hj2, and_self, ↓reduceIte, qBlock41, Matrix.of_apply]
        norm_num; ring
      · simp only [hi2, hj1, and_self, ↓reduceIte, qBlock41, Matrix.of_apply]
        norm_num; ring
      · simp only [hi2, hj2, and_self, ↓reduceIte, qBlock41, Matrix.of_apply]
        norm_num; ring
    · have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Or.inl h)
      have hj2 : (j : ℕ) ≠ 2 := fun h ↦ hj (Or.inr h)
      have hzero : (∑ a : Fin 7, qBlock41 i a * f a * qBlock41 j a) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha : (a : ℕ) = 1 ∨ (a : ℕ) = 2
        · have hja : j ≠ a := fun h ↦ by subst h; exact hj ha
          have hq0 : qBlock41 j a = 0 := by
            dsimp [qBlock41]
            simp [hj1, hj2, hja]
          rw [hq0, mul_zero]
        · have ha1 : (a : ℕ) ≠ 1 := fun h ↦ ha (Or.inl h)
          have ha2 : (a : ℕ) ≠ 2 := fun h ↦ ha (Or.inr h)
          have hia : i ≠ a := fun h ↦ by subst h; exact ha hi
          have hq0 : qBlock41 i a = 0 := by
            dsimp [qBlock41]
            simp [ha1, ha2, hia]
          rw [hq0, zero_mul, zero_mul]
      have hne11 : ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 1) := by tauto
      have hne12 : ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 2) := by tauto
      have hne21 : ¬ ((i : ℕ) = 2 ∧ (j : ℕ) = 1) := by tauto
      have hne22 : ¬ ((i : ℕ) = 2 ∧ (j : ℕ) = 2) := by tauto
      have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
      simp [hzero, hne11, hne12, hne21, hne22, hij]
  · have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi (Or.inl h)
    have hi2 : (i : ℕ) ≠ 2 := fun h ↦ hi (Or.inr h)
    have hsingle : (∑ a : Fin 7, qBlock41 i a * f a * qBlock41 j a) = f i * qBlock41 j i := by
      rw [Finset.sum_eq_single i]
      · have hqii : qBlock41 i i = 1 := by dsimp [qBlock41]; simp [hi1, hi2]
        rw [hqii, one_mul]
      · intro a _ hai
        have hqia : qBlock41 i a = 0 := by
          dsimp [qBlock41]; simp [hi1, hi2, hai.symm]
        rw [hqia, zero_mul, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsingle]
    have hqji : qBlock41 j i = if i = j then 1 else 0 := by
      dsimp [qBlock41]; simp [hi1, hi2, eq_comm]
    rw [hqji]
    by_cases hij : i = j
    · subst hij; simp [hi1, hi2]
    · simp [hi1, hi2, hij]

private lemma qBlock41_orth : qBlock41ᵀ * qBlock41 = 1 := by
  have h : qBlock41 * Matrix.diagonal (fun _ : Fin 7 ↦ (1 : ℝ)) * qBlock41ᵀ = 1 := by
    ext i j
    rw [qBlock41_mul_diag_mul_transpose, Matrix.one_apply]
    by_cases h11 : (i : ℕ) = 1 ∧ (j : ℕ) = 1
    · have hij : i = j := Fin.ext (by omega)
      simp [h11, hij]; norm_num
    · by_cases h12 : (i : ℕ) = 1 ∧ (j : ℕ) = 2
      · have hij : i ≠ j := fun h ↦ by subst h; omega
        simp [h12, hij]
      · by_cases h21 : (i : ℕ) = 2 ∧ (j : ℕ) = 1
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp [h21, hij]
        · by_cases h22 : (i : ℕ) = 2 ∧ (j : ℕ) = 2
          · have hij : i = j := Fin.ext (by omega)
            simp [h22, hij]; norm_num
          · by_cases hij : i = j
            · subst hij
              have hi1 : (i : ℕ) ≠ 1 := fun h ↦ h11 ⟨h, h⟩
              have hi2 : (i : ℕ) ≠ 2 := fun h ↦ h22 ⟨h, h⟩
              simp [hi1, hi2]
            · simp [h11, h12, h21, h22, hij]
  simpa [qBlock41_transpose] using h

private def σpMain0 : Equiv.Perm (Fin 7) where
  toFun := ![0, 6, 1, 2, 3, 4, 5]
  invFun := ![0, 2, 3, 4, 5, 6, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def σpAEInv : Equiv.Perm (Fin 7) where
  toFun := ![5, 4, 3, 2, 1, 6, 0]
  invFun := ![6, 4, 3, 2, 1, 0, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def σpAInv : Equiv.Perm (Fin 7) where
  toFun := ![5, 4, 3, 2, 1, 6, 0]
  invFun := ![6, 4, 3, 2, 1, 0, 5]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma main0_gap_data {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    let d := dMain0 δ
    let A := Matrix.diagonal d
    let E := offDiagPair 7 1 2 ((360 / 1519) * δ)
    let hA : A.IsHermitian := isHermitian_diagonal d
    IsUnit A ∧ E.IsHermitian ∧
      (∀ i : Fin (Fintype.card (Fin 7)), (i : ℕ) < 5 ↔ 0 < hA.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card (Fin 7)),
        ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 6) → |hA.eigenvalues₀ i| ≤ A.singularValue 3) ∧
        (((i : ℕ) < 2 ∨ 6 ≤ (i : ℕ)) → A.singularValue 2 ≤ |hA.eigenvalues₀ i|)) ∧
      2 * hA.eigenvalues₀ 4 ≤ hA.eigenvalues₀ 1 ∧
      2 * |hA.eigenvalues₀ 5| ≤ |hA.eigenvalues₀ 6| ∧
      4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 5) (A.singularValue 6)) ∧
      2 * ‖E‖ < A.singularValue 2 - A.singularValue 3 ∧
      interactionParam (eigenbasis₀ hA) E
        (Finset.univ.filter (fun i ↦ 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 5)) = 0 ∧
      ‖E‖ = (360 / 1519) * δ ∧
      A.singularValue 6 = 6 / 5 ∧
      A.singularValue 5 = 5 + δ / 4 ∧
      A.singularValue 2 = 10 + δ ∧
      (1 / 50 : ℝ) < ‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖ := by
  intro d A E hA
  have hE : E.IsHermitian := offDiagPair_isHermitian 7 1 2 ((360 / 1519) * δ)
  have hd_ne0 : ∀ i, d i ≠ 0 := fun i ↦ by fin_cases i <;> dsimp [d, dMain0] <;> linarith
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ hd_ne0 i)
  have hd_strict : StrictAnti d := strictAnti_fin_of_succ fun i hi ↦ by
    have hi6 : i < 6 := by omega
    interval_cases i <;> dsimp [d, dMain0] <;> linarith
  have hd_anti : Antitone d := hd_strict.antitone
  have hd_inj : Function.Injective d := hd_strict.injective
  have heig : ∀ (i : Fin (Fintype.card (Fin 7))) (j : Fin 7), (i : ℕ) = (j : ℕ) →
      hA.eigenvalues₀ i = d j :=
    diagonal_eigenvalues₀_apply_nat d hd_anti
  let sA : Fin 7 → ℝ := ![21, 20, 10 + δ, 10, 6, 5 + δ / 4, 6 / 5]
  have hsA_eq : ∀ k : Fin 7, |d (σpMain0 k)| = sA k := fun k ↦ by
    fin_cases k
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_pos (by linarith)]
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_neg (by linarith)]; ring
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_pos (by linarith)]
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_pos (by linarith)]
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_pos (by linarith)]
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_pos (by linarith)]
    · dsimp [σpMain0, d, dMain0, sA]; rw [abs_of_neg (by linarith)]; ring
  have hanti_A : Antitone fun k : Fin 7 ↦ |d (σpMain0 k)| :=
    (strictAnti_fin_of_succ fun i hi ↦ by
      rw [hsA_eq, hsA_eq]
      have hi6 : i < 6 := by omega
      interval_cases i <;> dsimp [sA] <;> linarith).antitone
  have hsv : ∀ k : Fin 7, A.singularValue (k : ℕ) = |d (σpMain0 k)| :=
    diagonal_singularValue_eq_of_perm d σpMain0 hanti_A
  have hsv2 : A.singularValue 2 = 10 + δ := (hsv 2).trans ((hsA_eq 2).trans rfl)
  have hsv3 : A.singularValue 3 = 10 := (hsv 3).trans ((hsA_eq 3).trans rfl)
  have hsv5 : A.singularValue 5 = 5 + δ / 4 := (hsv 5).trans ((hsA_eq 5).trans rfl)
  have hsv6 : A.singularValue 6 = 6 / 5 := (hsv 6).trans ((hsA_eq 6).trans rfl)
  have hnormE : ‖E‖ = (360 / 1519) * δ := by
    dsimp only [E]
    rw [offDiagPair_l2_opNorm (by decide) (by decide) (by decide), abs_of_pos (by positivity)]
  have hsign : ∀ i : Fin (Fintype.card (Fin 7)), (i : ℕ) < 5 ↔ 0 < hA.eigenvalues₀ i := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 7, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 7)⟩, rfl⟩
    rw [heig i j hj, hj]
    fin_cases j <;> dsimp [d, dMain0] <;> constructor <;> intro h <;> first | omega | linarith
  have hwin : ∀ i : Fin (Fintype.card (Fin 7)),
      ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 6) → |hA.eigenvalues₀ i| ≤ A.singularValue 3) ∧
      (((i : ℕ) < 2 ∨ 6 ≤ (i : ℕ)) → A.singularValue 2 ≤ |hA.eigenvalues₀ i|) := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 7, (i : ℕ) = (j : ℕ) :=
      ⟨⟨i, i.isLt.trans_eq (Fintype.card_fin 7)⟩, rfl⟩
    rw [heig i j hj, hj, hsv3, hsv2]
    fin_cases j <;> dsimp [d, dMain0] <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      first | omega | (rw [abs_le]; constructor <;> norm_num <;> linarith) |
        (rw [abs_of_pos (by norm_num)]; linarith) |
        (rw [abs_of_neg (by norm_num)]; linarith) | exact le_abs_self _
  have hr1 : 2 * hA.eigenvalues₀ 4 ≤ hA.eigenvalues₀ 1 := by
    rw [heig 4 4 (by simp), heig 1 1 (by simp)]; dsimp [d, dMain0]; linarith
  have hr2 : 2 * |hA.eigenvalues₀ 5| ≤ |hA.eigenvalues₀ 6| := by
    rw [heig 5 5 (by simp), heig 6 6 (by simp)]; dsimp [d, dMain0]; norm_num
  have hpert1 : 4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 5) (A.singularValue 6)) := by
    rw [eigGap_of_lt _ (by simp), eigGap_of_lt _ (by simp), heig _ 1 (by simp),
      heig _ 2 (by simp), heig _ 5 (by simp), heig _ 6 (by simp), hsv6, hnormE]
    dsimp [d, dMain0]
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hpert2 : 2 * ‖E‖ < A.singularValue 2 - A.singularValue 3 := by
    rw [hsv2, hsv3, hnormE]; linarith
  let I_r : Finset (Fin (Fintype.card (Fin 7))) :=
    Finset.univ.filter (fun i ↦ 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 5)
  have hx0 : interactionParam (eigenbasis₀ hA) E I_r = 0 := by
    refine le_antisymm ?_ (interactionParam_nonneg _ _ _)
    rw [interactionParam_def]
    let two7 : Fin (Fintype.card (Fin 7)) := ⟨2, by simp⟩
    have hne : (I_r ×ˢ I_r).Nonempty := ⟨(two7, two7), Finset.mem_product.mpr ⟨by
      simp [I_r, two7], by simp [I_r, two7]⟩⟩
    simp only [hne, ↓reduceDIte]
    refine Finset.sup'_le hne _ fun p hp ↦ ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hi1 := (Finset.mem_filter.mp hp1).2
    have hj1 := (Finset.mem_filter.mp hp2).2
    let k₁ : Fin 7 := ⟨p.1, p.1.isLt.trans_eq (Fintype.card_fin 7)⟩
    let k₂ : Fin 7 := ⟨p.2, p.2.isLt.trans_eq (Fintype.card_fin 7)⟩
    obtain ⟨α₁, hα₁⟩ := diagonal_eigenbasis₀_eigenvector hd_anti hd_inj heig (i := p.1)
      (k := k₁) rfl
    obtain ⟨α₂, hα₂⟩ := diagonal_eigenbasis₀_eigenvector hd_anti hd_inj heig (i := p.2)
      (k := k₂) rfl
    have hk1_ne1 : (k₁ : ℕ) ≠ 1 := by change (p.1 : ℕ) ≠ 1; omega
    have hk2_ne1 : (k₂ : ℕ) ≠ 1 := by change (p.2 : ℕ) ≠ 1; omega
    have hE0 : E k₁ k₂ = 0 := by
      dsimp [E]; rw [offDiagPair_apply]; simp [hk1_ne1, hk2_ne1]
    have hin : ⟪eigenbasis₀ hA p.1, E.toEuclideanLin (eigenbasis₀ hA p.2)⟫_ℝ = 0 := by
      rw [hα₁, hα₂, inner_smul_left, map_smul, inner_smul_right]
      have hbas : ⟪EuclideanSpace.basisFun (Fin 7) ℝ k₁,
          E.toEuclideanLin (EuclideanSpace.basisFun (Fin 7) ℝ k₂)⟫_ℝ = E k₁ k₂ := by
        change ⟪EuclideanSpace.basisFun (Fin 7) ℝ k₁,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) E) (EuclideanSpace.basisFun (Fin 7) ℝ k₂)⟫_ℝ = _
        rw [Matrix.inner_toEuclideanCLM]
        simp [dotProduct, Matrix.mulVec]
      rw [hbas, hE0, mul_zero, mul_zero]
    rw [hin, abs_zero]
  have hAE_eq : A + E = qBlock41 * Matrix.diagonal (eigAE δ) * qBlock41ᵀ := by
    dsimp only [A, E]
    ext i j
    rw [qBlock41_mul_diag_mul_transpose, Matrix.add_apply]
    by_cases h11 : (i : ℕ) = 1 ∧ (j : ℕ) = 1
    · have hi1 : i = 1 := Fin.ext h11.1
      have hj1 : j = 1 := Fin.ext h11.2
      subst hi1; subst hj1
      rw [Matrix.diagonal_apply, ite_eq_left rfl, offDiagPair_apply]
      simp only [Fin.val_one, and_self, ↓reduceIte]
      dsimp [d, dMain0, eigAE]; norm_num; ring
    · by_cases h12 : (i : ℕ) = 1 ∧ (j : ℕ) = 2
      · have hi1 : i = 1 := Fin.ext h12.1
        have hj2 : j = 2 := Fin.ext h12.2
        subst hi1; subst hj2
        rw [Matrix.diagonal_apply, ite_eq_right (by decide), offDiagPair_apply]
        simp only [Fin.val_one, Fin.val_two, and_self, true_or, ↓reduceIte]
        dsimp [eigAE]; norm_num; ring
      · by_cases h21 : (i : ℕ) = 2 ∧ (j : ℕ) = 1
        · have hi2 : i = 2 := Fin.ext h21.1
          have hj1 : j = 1 := Fin.ext h21.2
          subst hi2; subst hj1
          rw [Matrix.diagonal_apply, ite_eq_right (by decide), offDiagPair_apply]
          simp only [Fin.val_two, Fin.val_one, and_self, or_true, ↓reduceIte]
          dsimp [eigAE]; norm_num; ring
        · by_cases h22 : (i : ℕ) = 2 ∧ (j : ℕ) = 2
          · have hi2 : i = 2 := Fin.ext h22.1
            have hj2 : j = 2 := Fin.ext h22.2
            subst hi2; subst hj2
            rw [Matrix.diagonal_apply, ite_eq_left rfl, offDiagPair_apply]
            simp only [Fin.val_two, and_self, ↓reduceIte]
            dsimp [d, dMain0, eigAE]; norm_num; ring
          · have hE0 : offDiagPair 7 1 2 ((360 / 1519) * δ) i j = 0 := by
              rw [offDiagPair_apply]; simp [h12, h21]
            rw [hE0, add_zero]
            by_cases hij : i = j
            · subst hij
              rw [Matrix.diagonal_apply, ite_eq_left rfl]
              have hi1 : (i : ℕ) ≠ 1 := fun h ↦ h11 ⟨h, h⟩
              have hi2 : (i : ℕ) ≠ 2 := fun h ↦ h22 ⟨h, h⟩
              simp only [h11, h12, h21, h22, ↓reduceIte]
              fin_cases i <;>
                first | exact absurd rfl hi1 | exact absurd rfl hi2 | rfl
            · rw [Matrix.diagonal_apply, ite_eq_right hij]
              simp [h11, h12, h21, h22, hij]
  have hAE_ne0 : ∀ k : Fin 7, eigAE δ k ≠ 0 := fun k ↦ by
    fin_cases k <;> dsimp [eigAE] <;> linarith
  have hAE_inv_eq : (A + E)⁻¹ =
      qBlock41 * Matrix.diagonal (fun k ↦ (eigAE δ k)⁻¹) * qBlock41ᵀ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hAE_eq]
    have hqq : qBlock41ᵀ * qBlock41 = 1 := qBlock41_orth
    have hdd : Matrix.diagonal (fun k ↦ (eigAE δ k)⁻¹) * Matrix.diagonal (eigAE δ) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; rw [Matrix.one_apply]; by_cases hij : i = j <;> simp [hij, hAE_ne0]
    calc qBlock41 * Matrix.diagonal (fun k ↦ (eigAE δ k)⁻¹) * qBlock41ᵀ *
          (qBlock41 * Matrix.diagonal (eigAE δ) * qBlock41ᵀ)
        = qBlock41 * Matrix.diagonal (fun k ↦ (eigAE δ k)⁻¹) * (qBlock41ᵀ * qBlock41) *
            Matrix.diagonal (eigAE δ) * qBlock41ᵀ := by simp only [Matrix.mul_assoc]
      _ = qBlock41 * (Matrix.diagonal (fun k ↦ (eigAE δ k)⁻¹) * Matrix.diagonal (eigAE δ)) *
            qBlock41ᵀ := by rw [hqq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = qBlock41 * qBlock41ᵀ := by rw [hdd, Matrix.mul_one]
      _ = 1 := by simpa [qBlock41_transpose] using qBlock41_orth
  let dAEinv : Fin 7 → ℝ := fun k ↦ (eigAE δ k)⁻¹
  have hAE_sv : ∀ k : Fin 7, (A + E)⁻¹.singularValue (k : ℕ) = |dAEinv (σpAEInv k)| := by
    refine fun k ↦ ?_
    rw [hAE_inv_eq]
    refine orthoConj_sv_eq_of_perm qBlock41_orth dAEinv σpAEInv ?_ k
    refine (strictAnti_fin_of_succ fun i hi ↦ ?_).antitone
    have h10l : (0 : ℝ) < 10 - (81 / 1519) * δ := by linarith
    have h10r : (0 : ℝ) < 10 + (1600 / 1519) * δ := by linarith
    have h5d : (0 : ℝ) < 5 + δ / 4 := by linarith
    have hi6 : i < 6 := by omega
    interval_cases i <;> dsimp [σpAEInv, dAEinv, eigAE]
    · rw [abs_of_pos (inv_pos.mpr h5d), abs_inv, abs_neg, abs_of_pos (by norm_num)]
      exact (inv_lt_inv₀ h5d (by norm_num)).mpr (by linarith)
    · rw [abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr h5d)]
      exact (inv_lt_inv₀ (by norm_num) h5d).mpr (by linarith)
    · rw [abs_of_pos (inv_pos.mpr h10l), abs_of_pos (by norm_num)]
      exact (inv_lt_inv₀ h10l (by norm_num)).mpr (by linarith)
    · rw [abs_of_pos (inv_pos.mpr h10r), abs_of_pos (inv_pos.mpr h10l)]
      exact (inv_lt_inv₀ h10r h10l).mpr (by linarith)
    · rw [abs_inv, abs_neg, abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr h10r)]
      exact (inv_lt_inv₀ (by norm_num) h10r).mpr (by linarith)
    · norm_num
  have hAE_trunc : ((A + E)⁻¹).truncatedSVD 4 =
      qBlock41 * Matrix.diagonal (fun k ↦ if 0 < |dAEinv k| ∧ (1 / 10 : ℝ) ≤ |dAEinv k|
        then dAEinv k else 0) * qBlock41ᵀ := by
    have hlo : ∀ i : ℕ, i < 4 → (1 / 10 : ℝ) ≤ ((A + E)⁻¹.toEuclideanLin).singularValues i := by
      intro i hi
      rw [← Matrix.singularValue_def, hAE_sv ⟨i, by omega⟩]
      have h10l : (0 : ℝ) < 10 - (81 / 1519) * δ := by linarith
      have h5d : (0 : ℝ) < 5 + δ / 4 := by linarith
      interval_cases i <;> dsimp [σpAEInv, dAEinv, eigAE]
      · rw [abs_of_neg (by norm_num)]; norm_num
      · rw [abs_of_pos (inv_pos.mpr h5d), one_div]
        exact inv_anti₀ h5d (by linarith)
      · norm_num
      · rw [abs_of_pos (inv_pos.mpr h10l), one_div]
        exact inv_anti₀ h10l (by linarith)
    have hhi : ((A + E)⁻¹.toEuclideanLin).singularValues 4 < (1 / 10 : ℝ) := by
      rw [← Matrix.singularValue_def, hAE_sv ⟨4, by decide⟩]
      have h10r : (0 : ℝ) < 10 + (1600 / 1519) * δ := by linarith
      dsimp [σpAEInv, dAEinv, eigAE]
      rw [abs_of_pos (inv_pos.mpr h10r), one_div]
      exact (inv_lt_inv₀ h10r (by norm_num)).mpr (by linarith)
    rw [← Matrix.truncSvdTol_eq_truncatedSVD ((A + E)⁻¹) hlo hhi]
    let sgn : Fin 7 → ℝ := fun k ↦ if 0 ≤ dAEinv k then 1 else -1
    let U : Matrix (Fin 7) (Fin 7) ℝ := qBlock41 * Matrix.diagonal sgn
    have hU : Uᴴ * U = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [U]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc qBlock41ᵀ qBlock41, qBlock41_orth, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext k; dsimp only [sgn]; split_ifs <;> norm_num
    have hV : qBlock41ᴴ * qBlock41 = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact qBlock41_orth
    have hsvd : (A + E)⁻¹ = U * Matrix.diagonal (fun k ↦ |dAEinv k|) * qBlock41ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAE_inv_eq]
      dsimp only [U]
      rw [Matrix.mul_assoc qBlock41 (Matrix.diagonal sgn), Matrix.diagonal_mul_diagonal]
      congr 3; ext k; dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_neg]
    have htrunc := Matrix.truncSvdTol_eq_of_svd (σ := fun k ↦ |dAEinv k|)
      hsvd hU hV (fun _ ↦ abs_nonneg _) (1 / 10)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htrunc
    rw [htrunc, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [U]
    rw [Matrix.mul_assoc qBlock41 (Matrix.diagonal sgn), Matrix.diagonal_mul_diagonal]
    congr 3; ext k; dsimp only [sgn]
    by_cases hcond : 0 < |dAEinv k| ∧ (1 / 10 : ℝ) ≤ |dAEinv k|
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hsign : 0 ≤ dAEinv k
      · rw [ite_eq_left hsign, one_mul, abs_of_nonneg hsign]
      · rw [ite_eq_right hsign, abs_of_neg (lt_of_not_ge hsign), neg_one_mul, neg_neg]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  have hA_trunc : (A⁻¹).truncatedSVD 4 =
      Matrix.diagonal (fun k ↦ if 0 < |(d k)⁻¹| ∧ (1 / 10 : ℝ) ≤ |(d k)⁻¹|
        then (d k)⁻¹ else 0) := by
    have hAinv_eq : A⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := diagonal_inv_eq d hd_ne0
    have hsv_inv : ∀ k : Fin 7, (A⁻¹).singularValue (k : ℕ) = |(d (σpAInv k))⁻¹| := by
      intro k; rw [hAinv_eq]
      let e7 : Fin (Fintype.card (Fin 7)) ≃ Fin 7 := finCongr (Fintype.card_fin 7)
      have heq := diagonal_singularValue_eq_of_perm (fun i ↦ (d i)⁻¹) (e7.trans σpAInv)
        ((strictAnti_fin_of_succ fun i hi ↦ by
          have h5d : (0 : ℝ) < 5 + δ / 4 := by linarith
          have h10d : (0 : ℝ) < 10 + δ := by linarith
          have hi6 : i < 6 := by rw [Fintype.card_fin] at hi; omega
          change |((d (σpAInv ⟨i + 1, by omega⟩))⁻¹)| < |((d (σpAInv ⟨i, by omega⟩))⁻¹)|
          interval_cases i <;> dsimp [σpAInv, d, dMain0]
          · rw [abs_of_pos (inv_pos.mpr h5d), abs_inv, abs_neg, abs_of_pos (by norm_num)]
            exact (inv_lt_inv₀ h5d (by norm_num)).mpr (by linarith)
          · rw [abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr h5d)]
            exact (inv_lt_inv₀ (by norm_num) h5d).mpr (by linarith)
          · norm_num
          · rw [abs_of_pos (inv_pos.mpr h10d), abs_of_pos (by norm_num)]
            exact (inv_lt_inv₀ h10d (by norm_num)).mpr (by linarith)
          · rw [abs_inv, abs_neg, abs_of_pos (by norm_num), abs_of_pos (inv_pos.mpr h10d)]
            exact (inv_lt_inv₀ (by norm_num) h10d).mpr (by linarith)
          · norm_num).antitone) (e7.symm k)
      simpa [e7] using heq
    have hlo : ∀ i : ℕ, i < 4 → (1 / 10 : ℝ) ≤ (A⁻¹.toEuclideanLin).singularValues i := by
      intro i hi
      rw [← Matrix.singularValue_def, hsv_inv ⟨i, by omega⟩]
      have h5d : (0 : ℝ) < 5 + δ / 4 := by linarith
      interval_cases i <;> dsimp [σpAInv, d, dMain0]
      · rw [abs_of_neg (by norm_num)]; norm_num
      · rw [abs_of_pos (inv_pos.mpr h5d), one_div]; exact inv_anti₀ h5d (by linarith)
      · norm_num
      · norm_num
    have hhi : (A⁻¹.toEuclideanLin).singularValues 4 < (1 / 10 : ℝ) := by
      rw [← Matrix.singularValue_def, hsv_inv ⟨4, by decide⟩]
      have h10d : (0 : ℝ) < 10 + δ := by linarith
      dsimp [σpAInv, d, dMain0]
      rw [abs_of_pos (inv_pos.mpr h10d), one_div]
      exact (inv_lt_inv₀ h10d (by norm_num)).mpr (by linarith)
    rw [← Matrix.truncSvdTol_eq_truncatedSVD (A⁻¹) hlo hhi]
    let sgn : Fin 7 → ℝ := fun k ↦ if 0 ≤ (d k)⁻¹ then 1 else -1
    let U : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal sgn
    have hU : Uᴴ * U = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [U]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext k; dsimp only [sgn]; split_ifs <;> norm_num
    have hsvd : A⁻¹ = U * Matrix.diagonal (fun k ↦ |(d k)⁻¹|) *
        (1 : Matrix (Fin 7) (Fin 7) ℝ)ᴴ := by
      rw [hAinv_eq, Matrix.conjTranspose_one, Matrix.mul_one]
      dsimp only [U]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext k; dsimp only [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h), neg_one_mul, neg_neg]
    have htrunc := Matrix.truncSvdTol_eq_of_svd (σ := fun k ↦ |(d k)⁻¹|)
      hsvd hU (by simp) (fun _ ↦ abs_nonneg _) (1 / 10)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htrunc
    rw [htrunc, Matrix.conjTranspose_one, Matrix.mul_one]
    dsimp only [U]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k; dsimp only [sgn]
    by_cases hcond : 0 < |(d k)⁻¹| ∧ (1 / 10 : ℝ) ≤ |(d k)⁻¹|
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hsign : 0 ≤ (d k)⁻¹
      · rw [ite_eq_left hsign, one_mul, abs_of_nonneg hsign]
      · rw [ite_eq_right hsign, abs_of_neg (lt_of_not_ge hsign), neg_one_mul, neg_neg]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  have h12_val : (((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4) 1 2 =
      -(360 / 1681 : ℝ) * (10 - (81 / 1519) * δ)⁻¹ := by
    rw [Matrix.sub_apply, hAE_trunc, hA_trunc, Matrix.diagonal_apply_ne _ (by decide), sub_zero,
      qBlock41_mul_diag_mul_transpose]
    have hf1 : (if 0 < |dAEinv 1| ∧ (1 / 10 : ℝ) ≤ |dAEinv 1| then dAEinv 1 else 0) = 0 := by
      have h10r : (0 : ℝ) < 10 + (1600 / 1519) * δ := by linarith
      have hlt : |dAEinv 1| < 1 / 10 := by
        dsimp [dAEinv, eigAE]
        rw [abs_of_pos (inv_pos.mpr h10r), one_div]
        exact (inv_lt_inv₀ h10r (by norm_num)).mpr (by linarith)
      exact ite_eq_right fun h ↦ not_le.mpr hlt h.2
    have hf2 : (if 0 < |dAEinv 2| ∧ (1 / 10 : ℝ) ≤ |dAEinv 2| then dAEinv 2 else 0) =
        (10 - (81 / 1519) * δ)⁻¹ := by
      have h10l : (0 : ℝ) < 10 - (81 / 1519) * δ := by linarith
      have hge : (1 / 10 : ℝ) ≤ |dAEinv 2| := by
        dsimp [dAEinv, eigAE]
        rw [abs_of_pos (inv_pos.mpr h10l), one_div]
        exact inv_anti₀ h10l (by linarith)
      have hpos : 0 < |dAEinv 2| := lt_of_lt_of_le (by norm_num) hge
      exact ite_eq_left ⟨hpos, hge⟩
    simp only [Fin.val_one, Fin.val_two, hf1, hf2, mul_zero, zero_sub]
    norm_num
  have hnorm_low : (1 / 50 : ℝ) < ‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖ := by
    have h10l : (0 : ℝ) < 10 - (81 / 1519) * δ := by linarith
    have hinv_ge : (1 / 10 : ℝ) ≤ (10 - (81 / 1519) * δ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ h10l (by linarith)
    have habs : (1 / 50 : ℝ) < |(((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4) 1 2| := by
      rw [h12_val, abs_mul, abs_neg, abs_of_pos (by norm_num),
        abs_of_pos (inv_pos.mpr h10l)]
      nlinarith
    exact habs.trans_le (abs_entry_le_l2_opNorm _ 1 2)
  exact ⟨hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0, hnormE, hsv6, hsv5, hsv2, hnorm_low⟩

/-- **Counterexample to un-repaired Theorem 5.1 (`inverse-arxiv.tex`,
lines 983–987)**: for every `C > 0`, there exist a `7 × 7` invertible real symmetric matrix `A`
(`k = 5, p = 4, k₁ = 3`), a symmetric perturbation `E`, and the paper's minimal doubling parameters
`r₁ = 3, r₂ = 1` (`I_r = {2, 3, 4, 5}`, `x = 0`) satisfying all hypotheses of Theorem 5.1
strictly, yet `‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖` strictly exceeds `C` times the
claimed right-hand side for both `r = min r₁ r₂ = 1` and `r = I_r.card = 4`. -/
theorem erratum_theo_main0_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (A E : Matrix (Fin 7) (Fin 7) ℝ) (hA : A.IsHermitian), IsUnit A ∧ E.IsHermitian ∧
      (∀ i : Fin (Fintype.card (Fin 7)), (i : ℕ) < 5 ↔ 0 < hA.eigenvalues₀ i) ∧
      (∀ i : Fin (Fintype.card (Fin 7)),
        ((2 ≤ (i : ℕ) ∧ (i : ℕ) < 6) → |hA.eigenvalues₀ i| ≤ A.singularValue 3) ∧
        (((i : ℕ) < 2 ∨ 6 ≤ (i : ℕ)) → A.singularValue 2 ≤ |hA.eigenvalues₀ i|)) ∧
      2 * hA.eigenvalues₀ 4 ≤ hA.eigenvalues₀ 1 ∧
      2 * |hA.eigenvalues₀ 5| ≤ |hA.eigenvalues₀ 6| ∧
      4 * ‖E‖ < min (eigGap hA 1) (min (eigGap hA 5) (A.singularValue 6)) ∧
      2 * ‖E‖ < A.singularValue 2 - A.singularValue 3 ∧
      let I_r : Finset (Fin (Fintype.card (Fin 7))) :=
        Finset.univ.filter (fun i ↦ 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 5)
      let x := interactionParam (eigenbasis₀ hA) E I_r
      x = 0 ∧
      C * (‖E‖ / (A.singularValue 6 * A.singularValue 5) +
          (1 : ℝ) ^ 2 * x / hA.eigenvalues₀ 4 ^ 2 +
          (1 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1) +
          (1 : ℝ) ^ 2 * x / |hA.eigenvalues₀ 5| ^ 2 +
          (1 : ℝ) ^ 2 * x / (|hA.eigenvalues₀ 6| * eigGap hA 5)) <
        ‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖ ∧
      C * (‖E‖ / (A.singularValue 6 * A.singularValue 2) +
          (4 : ℝ) ^ 2 * x / hA.eigenvalues₀ 4 ^ 2 +
          (4 : ℝ) ^ 2 * x / (hA.eigenvalues₀ 1 * eigGap hA 1) +
          (4 : ℝ) ^ 2 * x / |hA.eigenvalues₀ 5| ^ 2 +
          (4 : ℝ) ^ 2 * x / (|hA.eigenvalues₀ 6| * eigGap hA 5)) <
        ‖((A + E)⁻¹).truncatedSVD 4 - (A⁻¹).truncatedSVD 4‖ := by
  let δ : ℝ := min (1 / 4) (1 / (3 * C + 1))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδC : C * δ < 1 / 3 := by
    have hle : δ ≤ 1 / (3 * C + 1) := min_le_right _ _
    calc C * δ ≤ C * (1 / (3 * C + 1)) := mul_le_mul_of_nonneg_left hle hC.le
      _ = C / (3 * C + 1) := by ring
      _ < 1 / 3 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let d := dMain0 δ
  let A := Matrix.diagonal d
  let E := offDiagPair 7 1 2 ((360 / 1519) * δ)
  have hA : A.IsHermitian := isHermitian_diagonal d
  obtain ⟨hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0,
    hnormE, hsv6, hsv5, hsv2, hlow⟩ := main0_gap_data hδ0 hδ1
  have hrhs1 : C * (‖E‖ / (A.singularValue 6 * A.singularValue 5) +
      (1 : ℝ) ^ 2 * 0 / hA.eigenvalues₀ 4 ^ 2 +
      (1 : ℝ) ^ 2 * 0 / (hA.eigenvalues₀ 1 * eigGap hA 1) +
      (1 : ℝ) ^ 2 * 0 / |hA.eigenvalues₀ 5| ^ 2 +
      (1 : ℝ) ^ 2 * 0 / (|hA.eigenvalues₀ 6| * eigGap hA 5)) < 1 / 50 := by
    rw [hnormE, hsv6, hsv5]
    simp only [mul_zero, zero_div, add_zero]
    have hfrac : ((360 / 1519 : ℝ) * δ) / ((6 / 5) * (5 + δ / 4)) ≤ δ / 24 := by
      have hden : (6 : ℝ) ≤ (6 / 5) * (5 + δ / 4) := by linarith
      have hnum : (360 / 1519 : ℝ) * δ ≤ (1 / 4 : ℝ) * δ := by nlinarith
      calc ((360 / 1519 : ℝ) * δ) / ((6 / 5) * (5 + δ / 4))
          ≤ ((1 / 4 : ℝ) * δ) / 6 := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = δ / 24 := by ring
    calc C * (((360 / 1519 : ℝ) * δ) / ((6 / 5) * (5 + δ / 4)))
        ≤ C * (δ / 24) := mul_le_mul_of_nonneg_left hfrac hC.le
      _ = (C * δ) / 24 := by ring
      _ < (1 / 3) / 24 := by linarith
      _ < 1 / 50 := by norm_num
  have hrhs4 : C * (‖E‖ / (A.singularValue 6 * A.singularValue 2) +
      (4 : ℝ) ^ 2 * 0 / hA.eigenvalues₀ 4 ^ 2 +
      (4 : ℝ) ^ 2 * 0 / (hA.eigenvalues₀ 1 * eigGap hA 1) +
      (4 : ℝ) ^ 2 * 0 / |hA.eigenvalues₀ 5| ^ 2 +
      (4 : ℝ) ^ 2 * 0 / (|hA.eigenvalues₀ 6| * eigGap hA 5)) < 1 / 50 := by
    rw [hnormE, hsv6, hsv2]
    simp only [mul_zero, zero_div, add_zero]
    have hfrac : ((360 / 1519 : ℝ) * δ) / ((6 / 5) * (10 + δ)) ≤ δ / 24 := by
      have hden : (6 : ℝ) ≤ (6 / 5) * (10 + δ) := by linarith
      have hnum : (360 / 1519 : ℝ) * δ ≤ (1 / 4 : ℝ) * δ := by nlinarith
      calc ((360 / 1519 : ℝ) * δ) / ((6 / 5) * (10 + δ))
          ≤ ((1 / 4 : ℝ) * δ) / 6 := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = δ / 24 := by ring
    calc C * (((360 / 1519 : ℝ) * δ) / ((6 / 5) * (10 + δ)))
        ≤ C * (δ / 24) := mul_le_mul_of_nonneg_left hfrac hC.le
      _ = (C * δ) / 24 := by ring
      _ < (1 / 3) / 24 := by linarith
      _ < 1 / 50 := by norm_num
  refine ⟨A, E, hA, hunit, hE, hsign, hwin, hr1, hr2, hpert1, hpert2, hx0, ?_, ?_⟩
  · rw [hx0]; exact hrhs1.trans hlow
  · rw [hx0]; exact hrhs4.trans hlow

end CounterexampleMain0

end Papers.arxiv_2510_25571
