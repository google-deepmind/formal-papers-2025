module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08293.DifferentialRelativePlucker

/-!
# Counterexamples to Unrestricted Corollary 3.4(3) (`arXiv:2504.08293v2`)

In K. Aokage, E. Shinkawa, and H.-F. Yamada, *"Skew Plücker Relations"*, SIGMA 21 (2025), 080
(`arXiv:2504.08293v2`), Section 3, Corollary 3.4(3) (`line 772`) states that for all
$r_1, r_2 \ge 0$ (without restricting $m \ge 0$),
$$\sum_{i = 0}^{n + m} (-1)^i S_{r_1}(-\tilde{\partial}) S_{k_0 \dots k_{n-2} \ell_i}(u)
  \cdot S_{r_2}(\tilde{\partial}) S_{\ell_0 \dots \widehat{\ell_i} \dots \ell_{n+m}}(u) = 0.$$

As proved in `differentialRelativePlucker_3`, this identity holds if and only if
$m \ge 2$, or $m = 1$ with $r_1 = 0$ or $r_2 = 0$, or $m = 0$ with $r_1 = r_2 = 0$.
This module commits explicit non-vanishing counterexamples on genuine Schur polynomials
$S_L(u) \in R[u_1, u_2, \dots]$ with strictly decreasing index tuples $K, L$ in every excluded
regime:
- `differentialRelativePlucker_3_counterexample_m0_left` ($m = 0, r_1 = 1, r_2 = 0$),
- `differentialRelativePlucker_3_counterexample_m0_right` ($m = 0, r_1 = 0, r_2 = 1$),
- `differentialRelativePlucker_3_counterexample_m0_both_pos` ($m = 0, r_1 = 2, r_2 = 1$),
- `differentialRelativePlucker_3_counterexample_m1` ($m = 1, r_1 = 2, r_2 = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open scoped BigOperators
open MvPolynomial

section Counterexamples

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma det_fin_zero_add_one {α : Type*} [CommRing α]
    (f : Fin (0 + 1) → Fin (0 + 1) → α) :
    (Matrix.of f).det = f 0 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_one]; simp

private lemma det_fin_add_one {α : Type*} [CommRing α] (f : Fin (1 + 1) → Fin (1 + 1) → α) :
    (Matrix.of f).det = f 0 0 * f 1 1 - f 0 1 * f 1 0 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_two]
  simp [Matrix.det_unique]; ring

private lemma uHomPoly_rat_one : uHomPoly ℚ 1 = X 1 := by
  change PowerSeries.coeff 1 (expProdU ℚ 1) = X 1
  rw [expProdU_def, Finset.Icc_self, Finset.prod_singleton]
  simp [expSingleU_def, PowerSeries.coeff_mk]

private lemma uHomPoly_rat_two :
    uHomPoly ℚ 2 = algebraMap ℚ (MvPolynomial ℕ ℚ) (2⁻¹ : ℚ) * X 1 ^ 2 + X 2 := by
  change PowerSeries.coeff 2 (expProdU ℚ 2) = _
  rw [expProdU_def, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, expSingleU_def, PowerSeries.coeff_mk, Nat.factorial]
  ring

private lemma uHomPoly_rat_three :
    uHomPoly ℚ 3 =
      algebraMap ℚ (MvPolynomial ℕ ℚ) (6⁻¹ : ℚ) * X 1 ^ 3 + X 1 * X 2 + X 3 := by
  change PowerSeries.coeff 3 (expProdU ℚ 3) = _
  rw [expProdU_def, show Finset.Icc 1 3 = insert 3 {1, 2} by decide,
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, expSingleU_def, PowerSeries.coeff_mk, Nat.factorial]
  ring

private lemma uHomPoly_rat_four :
    uHomPoly ℚ 4 =
      algebraMap ℚ (MvPolynomial ℕ ℚ) (24⁻¹ : ℚ) * X 1 ^ 4 +
        algebraMap ℚ (MvPolynomial ℕ ℚ) (2⁻¹ : ℚ) * X 1 ^ 2 * X 2 +
        algebraMap ℚ (MvPolynomial ℕ ℚ) (2⁻¹ : ℚ) * X 2 ^ 2 + X 1 * X 3 + X 4 := by
  change PowerSeries.coeff 4 (expProdU ℚ 4) = _
  rw [expProdU_def, show Finset.Icc 1 4 = insert 4 (insert 3 {1, 2}) by decide,
    Finset.prod_insert (by decide : (4 : ℕ) ∉ insert 3 ({1, 2} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, expSingleU_def, PowerSeries.coeff_mk, Nat.factorial]
  ring

/-- Counterexample to unrestricted Corollary 3.4(3) (`arXiv:2504.08293v2`, `line 772`) at
$m = 0, r_1 = 1, r_2 = 0$: for $n = 1$, $K = \emptyset$, and $L = (1, 0)$ (strictly decreasing),
the alternating sum equals $-1 \ne 0$. -/
theorem differentialRelativePlucker_3_counterexample_m0_left [Nontrivial R] :
    (∑ i : Fin 2, (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      sHookNegTildeDeriv R 1 (schurPolyU R (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (![1, 0] i))) *
      sHookTildeDeriv R 0 (schurPolyU R (![1, 0] ∘ i.succAbove))) ≠ 0 := by
  have hval :
      (∑ i : Fin 2, (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
        sHookNegTildeDeriv R 1 (schurPolyU R (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (![1, 0] i))) *
        sHookTildeDeriv R 0 (schurPolyU R (![1, 0] ∘ i.succAbove))) = -1 := by
    rw [Fin.sum_univ_two, sHookTildeDeriv_zero,
      sHookNegTildeDeriv_schurPolyU (N := 1) R le_rfl _ 1,
      sHookNegTildeDeriv_schurPolyU (N := 1) R le_rfl _ 1]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, one_ne_zero, ↓reduceIte,
      Nat.sub_self, LinearMap.id_apply, skewSchurHookU_def, schurPolyU_def,
      seqSkewHook_of_ne_zero _ _ one_ne_zero, seqSkewDet_eq_det, seqSkewDet_elim0_right,
      det_fin_zero_add_one, hookSeq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succAbove_zero]
    have hs0 : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 1 : Fin 1 → ℕ) 0 = 1 := rfl
    have hs1 : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 0 : Fin 1 → ℕ) 0 = 0 := rfl
    have hh0 : (Fin.snoc (α := fun _ ↦ ℕ)
        (fun j : Fin 0 ↦ (j : ℕ) + 1) (0 + 1) : Fin 1 → ℕ) 0 = 1 := rfl
    rw [hs0, hs1, hh0]
    simp [uHomPoly_zero, uHomPoly_neg R (by omega : (-1 : ℤ) < 0)]
  rw [hval]
  exact neg_ne_zero.mpr one_ne_zero

/-- Counterexample to unrestricted Corollary 3.4(3) (`arXiv:2504.08293v2`, `line 772`) at
$m = 0, r_1 = 0, r_2 = 1$: for $n = 1$, $K = \emptyset$, and $L = (1, 0)$ (strictly decreasing),
the alternating sum equals $-1 \ne 0$. -/
theorem differentialRelativePlucker_3_counterexample_m0_right [Nontrivial R] :
    (∑ i : Fin 2, (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
      sHookNegTildeDeriv R 0 (schurPolyU R (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (![1, 0] i))) *
      sHookTildeDeriv R 1 (schurPolyU R (![1, 0] ∘ i.succAbove))) ≠ 0 := by
  have hval :
      (∑ i : Fin 2, (-1 : MvPolynomial ℕ R) ^ (i : ℕ) *
        sHookNegTildeDeriv R 0 (schurPolyU R (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) (![1, 0] i))) *
        sHookTildeDeriv R 1 (schurPolyU R (![1, 0] ∘ i.succAbove))) = -1 := by
    rw [Fin.sum_univ_two, sHookNegTildeDeriv_zero,
      sHookTildeDeriv_schurPolyU (N := 1) R le_rfl _ 1,
      sHookTildeDeriv_schurPolyU (N := 1) R le_rfl _ 1]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, one_ne_zero, ↓reduceIte,
      LinearMap.id_apply, skewSchurHookU_def, schurPolyU_def,
      seqSkewHook_of_ne_zero _ _ one_ne_zero, seqSkewDet_eq_det, seqSkewDet_elim0_right,
      det_fin_zero_add_one, hookSeq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succAbove_zero]
    have hs0 : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 1 : Fin 1 → ℕ) 0 = 1 := rfl
    have hs1 : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) 0 : Fin 1 → ℕ) 0 = 0 := rfl
    have hh0 : (Fin.snoc (α := fun _ ↦ ℕ)
        (fun j : Fin 0 ↦ (j : ℕ) + 1) (0 + 1) : Fin 1 → ℕ) 0 = 1 := rfl
    rw [hs0, hs1, hh0]
    simp [uHomPoly_zero, uHomPoly_neg R (by omega : (-1 : ℤ) < 0)]
  rw [hval]
  exact neg_ne_zero.mpr one_ne_zero

/-- Counterexample to unrestricted Corollary 3.4(3) (`arXiv:2504.08293v2`, `line 772`) at
$m = 0, r_1 = 2, r_2 = 1$: for $n = 2$, $K = (5)$, and $L = (4, 3, 2)$ (strictly decreasing),
the alternating sum has $(X_3)^3$ coefficient $1 \ne 0$. -/
theorem differentialRelativePlucker_3_counterexample_m0_both_pos :
    (∑ i : Fin 3, (-1 : MvPolynomial ℕ ℚ) ^ (i : ℕ) *
      sHookNegTildeDeriv ℚ 2 (schurPolyU ℚ (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] i))) *
      sHookTildeDeriv ℚ 1 (schurPolyU ℚ (![4, 3, 2] ∘ i.succAbove))) ≠ 0 := by
  have h1 : ∀ i : Fin 3,
      sHookNegTildeDeriv ℚ 2 (schurPolyU ℚ (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] i))) =
        skewSchurHookU ℚ (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] i)) 1 1 := by
    intro i
    rw [sHookNegTildeDeriv_schurPolyU (N := 2) ℚ (by omega) _ 2]
    simp
  have h2 : ∀ i : Fin 3,
      sHookTildeDeriv ℚ 1 (schurPolyU ℚ (![4, 3, 2] ∘ i.succAbove)) =
        skewSchurHookU ℚ (![4, 3, 2] ∘ i.succAbove) 1 0 := by
    intro i
    rw [sHookTildeDeriv_schurPolyU ℚ (by omega) _ 1]
    simp
  simp_rw [h1, h2, skewSchurHookU_def, seqSkewHook_of_ne_zero _ _ one_ne_zero]
  change (∑ i : Fin 3, (-1 : MvPolynomial ℕ ℚ) ^ (i : ℕ) *
      skewSchurPolyU ℚ (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] i)) (hookSeq 1 1) *
      skewSchurPolyU ℚ (![4, 3, 2] ∘ i.succAbove) (padSeq 2 (by omega) (hookSeq 1 0))) ≠ 0
  simp_rw [skewSchurPolyU_eq_det]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
    one_mul, neg_mul, det_fin_add_one]
  have hs00 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 0) : Fin 2 → ℕ) 0 = 5 := rfl
  have hs01 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 0) : Fin 2 → ℕ) 1 = 4 := rfl
  have hs10 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 1) : Fin 2 → ℕ) 0 = 5 := rfl
  have hs11 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 1) : Fin 2 → ℕ) 1 = 3 := rfl
  have hs20 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 2) : Fin 2 → ℕ) 0 = 5 := rfl
  have hs21 : (Fin.snoc (![5] : Fin 1 → ℕ) (![4, 3, 2] 2) : Fin 2 → ℕ) 1 = 2 := rfl
  have hc00 : (![4, 3, 2] ∘ (0 : Fin 3).succAbove) 0 = 3 := rfl
  have hc01 : (![4, 3, 2] ∘ (0 : Fin 3).succAbove) 1 = 2 := rfl
  have hc10 : (![4, 3, 2] ∘ (1 : Fin 3).succAbove) 0 = 4 := rfl
  have hc11 : (![4, 3, 2] ∘ (1 : Fin 3).succAbove) 1 = 2 := rfl
  have hc20 : (![4, 3, 2] ∘ (2 : Fin 3).succAbove) 0 = 4 := rfl
  have hc21 : (![4, 3, 2] ∘ (2 : Fin 3).succAbove) 1 = 3 := rfl
  have hh0 : hookSeq 1 1 0 = 1 := rfl
  have hh1 : hookSeq 1 1 1 = 2 := rfl
  have hg0 : padSeq 2 (by omega) (hookSeq 1 0) 0 = 0 := rfl
  have hg1 : padSeq 2 (by omega) (hookSeq 1 0) 1 = 2 := rfl
  rw [hs00, hs01, hs10, hs11, hs20, hs21, hc00, hc01, hc10, hc11, hc20, hc21,
    hh0, hh1, hg0, hg1]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num only
  simp only [uHomPoly_zero]
  rw [uHomPoly_rat_one, uHomPoly_rat_two, uHomPoly_rat_three, uHomPoly_rat_four]
  intro hzero
  have heval := congrArg (eval fun k : ℕ ↦ if k = 3 then (1 : ℚ) else 0) hzero
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, eval_X] at heval
  norm_num at heval

/-- Counterexample to unrestricted Corollary 3.4(3) (`arXiv:2504.08293v2`, `line 772`) at
$m = 1, r_1 = 2, r_2 = 1$: for $n = 2$, $K = (1)$, and $L = (4, 3, 2, 0)$ (strictly decreasing),
the alternating sum equals $2 u_1 u_2 \ne 0$. -/
theorem differentialRelativePlucker_3_counterexample_m1 :
    (∑ i : Fin 4, (-1 : MvPolynomial ℕ ℚ) ^ (i : ℕ) *
      sHookNegTildeDeriv ℚ 2 (schurPolyU ℚ (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] i))) *
      sHookTildeDeriv ℚ 1 (schurPolyU ℚ (![4, 3, 2, 0] ∘ i.succAbove))) ≠ 0 := by
  have h1 : ∀ i : Fin 4,
      sHookNegTildeDeriv ℚ 2 (schurPolyU ℚ (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] i))) =
        skewSchurHookU ℚ (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] i)) 1 1 := by
    intro i
    rw [sHookNegTildeDeriv_schurPolyU (N := 2) ℚ (by omega) _ 2]
    simp
  have h2 : ∀ i : Fin 4,
      sHookTildeDeriv ℚ 1 (schurPolyU ℚ (![4, 3, 2, 0] ∘ i.succAbove)) =
        skewSchurHookU ℚ (![4, 3, 2, 0] ∘ i.succAbove) 1 0 := by
    intro i
    rw [sHookTildeDeriv_schurPolyU ℚ (by omega) _ 1]
    simp
  simp_rw [h1, h2, skewSchurHookU_def, seqSkewHook_of_ne_zero _ _ one_ne_zero]
  change (∑ i : Fin 4, (-1 : MvPolynomial ℕ ℚ) ^ (i : ℕ) *
      skewSchurPolyU ℚ (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] i)) (hookSeq 1 1) *
      skewSchurPolyU ℚ (![4, 3, 2, 0] ∘ i.succAbove) (padSeq 3 (by omega) (hookSeq 1 0))) ≠ 0
  simp_rw [skewSchurPolyU_eq_det]
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    pow_zero, pow_one, pow_two,
    show (-1 : MvPolynomial ℕ ℚ) ^ 3 = -1 by norm_num,
    one_mul, neg_mul, det_fin_add_one, Matrix.det_fin_three, Matrix.of_apply]
  have hs00 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 0) : Fin 2 → ℕ) 0 = 1 := rfl
  have hs01 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 0) : Fin 2 → ℕ) 1 = 4 := rfl
  have hs10 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 1) : Fin 2 → ℕ) 0 = 1 := rfl
  have hs11 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 1) : Fin 2 → ℕ) 1 = 3 := rfl
  have hs20 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 2) : Fin 2 → ℕ) 0 = 1 := rfl
  have hs21 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 2) : Fin 2 → ℕ) 1 = 2 := rfl
  have hs30 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 3) : Fin 2 → ℕ) 0 = 1 := rfl
  have hs31 : (Fin.snoc (![1] : Fin 1 → ℕ) (![4, 3, 2, 0] 3) : Fin 2 → ℕ) 1 = 0 := rfl
  have hc00 : (![4, 3, 2, 0] ∘ (0 : Fin 4).succAbove) 0 = 3 := rfl
  have hc01 : (![4, 3, 2, 0] ∘ (0 : Fin 4).succAbove) 1 = 2 := rfl
  have hc02 : (![4, 3, 2, 0] ∘ (0 : Fin 4).succAbove) 2 = 0 := rfl
  have hc10 : (![4, 3, 2, 0] ∘ (1 : Fin 4).succAbove) 0 = 4 := rfl
  have hc11 : (![4, 3, 2, 0] ∘ (1 : Fin 4).succAbove) 1 = 2 := rfl
  have hc12 : (![4, 3, 2, 0] ∘ (1 : Fin 4).succAbove) 2 = 0 := rfl
  have hc20 : (![4, 3, 2, 0] ∘ (2 : Fin 4).succAbove) 0 = 4 := rfl
  have hc21 : (![4, 3, 2, 0] ∘ (2 : Fin 4).succAbove) 1 = 3 := rfl
  have hc22 : (![4, 3, 2, 0] ∘ (2 : Fin 4).succAbove) 2 = 0 := rfl
  have hc30 : (![4, 3, 2, 0] ∘ (3 : Fin 4).succAbove) 0 = 4 := rfl
  have hc31 : (![4, 3, 2, 0] ∘ (3 : Fin 4).succAbove) 1 = 3 := rfl
  have hc32 : (![4, 3, 2, 0] ∘ (3 : Fin 4).succAbove) 2 = 2 := rfl
  have hh0 : hookSeq 1 1 0 = 1 := rfl
  have hh1 : hookSeq 1 1 1 = 2 := rfl
  have hg0 : padSeq 3 (by omega) (hookSeq 1 0) 0 = 0 := rfl
  have hg1 : padSeq 3 (by omega) (hookSeq 1 0) 1 = 1 := rfl
  have hg2 : padSeq 3 (by omega) (hookSeq 1 0) 2 = 3 := rfl
  rw [hs00, hs01, hs10, hs11, hs20, hs21, hs30, hs31,
    hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22, hc30, hc31, hc32,
    hh0, hh1, hg0, hg1, hg2]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  norm_num only
  simp only [uHomPoly_zero,
    uHomPoly_neg ℚ (by omega : (-1 : ℤ) < 0),
    uHomPoly_neg ℚ (by omega : (-2 : ℤ) < 0),
    uHomPoly_neg ℚ (by omega : (-3 : ℤ) < 0)]
  rw [uHomPoly_rat_one, uHomPoly_rat_two, uHomPoly_rat_three]
  intro hzero
  have heval := congrArg (eval fun k : ℕ ↦ if k = 1 ∨ k = 2 then (1 : ℚ) else 0) hzero
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, eval_X] at heval
  norm_num at heval

end Counterexamples

end Papers.arxiv_2504_08293
