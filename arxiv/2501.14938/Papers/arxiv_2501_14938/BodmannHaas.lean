/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14938.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Bodmann--Haas Weighted `2`-Designs from Sidon Sets (`arXiv:2501.14938`)

Matrix-decomposition characterization showing that the Bodmann--Haas construction applied to
any nonempty additive Sidon set `S` in a finite abelian group `G` yields a weighted `2`-design
for `ℂℙ^{|S|-1}`, together with binary-powers nonemptiness witnesses, the bound
`n(d) ≤ m(d) + d`, the Sidon pigeonhole bound, and the lower bounds `d^2 - d + 1 ≤ m(d)` and
`d^2 + 1 ≤ m(d) + d`.

## Main declarations

* `symmetricProjMatrix`, `bhMatrixA`, `bhMatrixB`, `bhMatrixX`, `bhMatrixE`
* `bodmannHaasVectors_isWeightedTwoDesignOn`, `minWeightedTwoDesignSize_le_of_isAddSidon`
* `binaryPowersSidon`, `exists_isAddSidon_of_pos`, `exists_isWeightedTwoDesign_of_pos`,
  `exists_isWeightedTwoDesign_minWeightedTwoDesignSize`
* `minWeightedTwoDesignSize_le_minSidonGroupSize_add`
* `isAddSidon_iff_difference_injective`, `card_mul_pred_le_card_sub_one_of_isAddSidon`
* `sq_sub_add_one_le_minSidonGroupSize`, `sq_add_one_le_minSidonGroupSize_add`

## Source correspondence

* `main.tex` (`arXiv:2501.14938`):
  * `\label{thm.Sidon characterization}` (`main.tex:142-220`):
    `bodmannHaasVectors_isWeightedTwoDesignOn`, `minWeightedTwoDesignSize_le_of_isAddSidon`.
  * `\label{cor.bound from sidon}` (`main.tex:227-230`):
    `minWeightedTwoDesignSize_le_minSidonGroupSize_add`.
  * Difference characterization and `\label{eq.bound on sidon sets}` (`main.tex:234-248`):
    `isAddSidon_iff_difference_injective`, `card_mul_pred_le_card_sub_one_of_isAddSidon`.
  * Discussion lower bounds (`main.tex:324-326`):
    `sq_sub_add_one_le_minSidonGroupSize`, `sq_add_one_le_minSidonGroupSize_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14938

open scoped BigOperators

/-! ### 1. Matrix Decomposition and the Bodmann--Haas Sidon Characterization -/

noncomputable section MatrixProof

private lemma finset_pair_eq_pair_iff {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ha : a = c ∨ a = d := by
      have hm : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hb : b = c ∨ b = d := by
      have hm : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hc : c = a ∨ c = b := by
      have hm : c ∈ ({a, b} : Finset α) := by rw [h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hd : d = a ∨ d = b := by
      have hm : d ∈ ({a, b} : Finset α) := by rw [h]; simp
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Finset.pair_comm a b

/-- Matrix `P` of `symmetricProj` in the standard basis `{e_s ⊗ e_{s'}}`. -/
def symmetricProjMatrix {G : Type*} (S : Finset G) [DecidableEq G] :
    Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℂ) *
      ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0))

/-- Matrix `A` supported on off-diagonal equal pairs `{s, s'} = {t, t'}`. -/
def bhMatrixA {G : Type*} (S : Finset G) [DecidableEq G] :
    Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦
    if p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then (1 : ℂ) else 0

/-- Matrix `B` supported on diagonal entries `s = s' = t = t'`. -/
def bhMatrixB {G : Type*} (S : Finset G) [DecidableEq G] :
    Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = p.2 ∧ q.1 = q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then (1 : ℂ) else 0

/-- Matrix `X := ∑ α, (x_α^{\otimes 2})(x_α^{\otimes 2})^*`. -/
def bhMatrixX (G : Type*) [AddCommGroup G] [Fintype G] (S : Finset G) :
    Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦
    ∑ α : AddChar G ℂ,
      (bodmannHaasCharVec S α p.1 * bodmannHaasCharVec S α p.2) *
        star (bodmannHaasCharVec S α q.1 * bodmannHaasCharVec S α q.2)

/-- Matrix `E := ∑ r ∈ S, (e_r^{\otimes 2})(e_r^{\otimes 2})^*`. -/
def bhMatrixE {G : Type*} (S : Finset G) :
    Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun p q ↦
    ∑ r : S,
      (bodmannHaasBasisVec S r p.1 * bodmannHaasBasisVec S r p.2) *
        star (bodmannHaasBasisVec S r q.1 * bodmannHaasBasisVec S r q.2)

/-- Entrywise evaluation of `symmetricProjMatrix`. -/
@[simp]
theorem symmetricProjMatrix_apply {G : Type*} (S : Finset G) [DecidableEq G] (p q : S × S) :
    symmetricProjMatrix S p q =
      (1 / 2 : ℂ) *
        ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) +
          (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)) := by
  rfl

/-- Entrywise evaluation of `bhMatrixA`. -/
@[simp]
theorem bhMatrixA_apply {G : Type*} (S : Finset G) [DecidableEq G] (p q : S × S) :
    bhMatrixA S p q =
      if p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then (1 : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `bhMatrixB`. -/
@[simp]
theorem bhMatrixB_apply {G : Type*} (S : Finset G) [DecidableEq G] (p q : S × S) :
    bhMatrixB S p q =
      if p.1 = p.2 ∧ q.1 = q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then (1 : ℂ) else 0 := by
  rfl

/-- Entrywise evaluation of `bhMatrixX`. -/
@[simp]
theorem bhMatrixX_apply (G : Type*) [AddCommGroup G] [Fintype G]
    (S : Finset G) (p q : S × S) :
    bhMatrixX G S p q =
      ∑ α : AddChar G ℂ,
        (bodmannHaasCharVec S α p.1 * bodmannHaasCharVec S α p.2) *
          star (bodmannHaasCharVec S α q.1 * bodmannHaasCharVec S α q.2) := by
  rfl

/-- Entrywise evaluation of `bhMatrixE`. -/
@[simp]
theorem bhMatrixE_apply {G : Type*} (S : Finset G) (p q : S × S) :
    bhMatrixE S p q =
      ∑ r : S,
        (bodmannHaasBasisVec S r p.1 * bodmannHaasBasisVec S r p.2) *
          star (bodmannHaasBasisVec S r q.1 * bodmannHaasBasisVec S r q.2) := by
  rfl

/-- Matrix decomposition `P = (1 / 2) • A + B`. -/
theorem symmetricProjMatrix_eq_half_A_add_B {G : Type*} (S : Finset G) [DecidableEq G] :
    symmetricProjMatrix S = (1 / 2 : ℂ) • bhMatrixA S + bhMatrixB S := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, symmetricProjMatrix_apply,
    bhMatrixA_apply, bhMatrixB_apply, finset_pair_eq_pair_iff]
  by_cases h1 : s = t <;> by_cases h2 : s' = t' <;> by_cases h3 : s = t' <;>
    by_cases h4 : s' = t <;> simp_all; norm_num

/-- Standard-basis outer-product sum `E = B`. -/
theorem bhMatrixE_eq_B {G : Type*} (S : Finset G) [DecidableEq G] :
    bhMatrixE S = bhMatrixB S := by
  ext ⟨s, s'⟩ ⟨t, t'⟩
  simp only [bhMatrixE_apply, bhMatrixB_apply, finset_pair_eq_pair_iff, bodmannHaasBasisVec_apply]
  by_cases h : s = s' ∧ s = t ∧ s = t'
  · rcases h with ⟨rfl, rfl, rfl⟩
    rw [Finset.sum_eq_single s]
    · simp
    · intro r _ hrs
      simp [Ne.symm hrs]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  · have hzero : (∑ r : S,
        ((if s = r then (1 : ℂ) else 0) * if s' = r then 1 else 0) *
          star ((if t = r then (1 : ℂ) else 0) * if t' = r then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hrs : s = r
      · subst hrs
        by_cases hrs' : s' = s <;> by_cases hrt : t = s <;> by_cases hrt' : t' = s <;>
          simp_all
      · simp [hrs]
    rw [hzero]
    symm
    refine ite_eq_right_iff.mpr fun ⟨h1, h2, h3⟩ ↦ False.elim (h ?_)
    rcases h3 with ⟨hst, _⟩ | ⟨hst', _⟩
    · exact ⟨h1, hst, hst.trans h2⟩
    · exact ⟨h1, hst'.trans h2.symm, hst'⟩

/-- Matrix entries of `X` computed via character orthogonality. -/
theorem bhMatrixX_apply_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (p q : S × S) :
    bhMatrixX G S p q =
      if (p.1 : G) + (p.2 : G) = (q.1 : G) + (q.2 : G) then
        (Fintype.card G : ℂ) / (S.card : ℂ) ^ 2
      else 0 := by
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hinv : (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) =
      ((S.card : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hS_pos.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hcoef : ((((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)) *
      ((((Real.sqrt S.card)⁻¹ : ℝ) : ℂ) * (((Real.sqrt S.card)⁻¹ : ℝ) : ℂ)) =
      ((S.card : ℂ) ^ 2)⁻¹ := by
    rw [hinv, ← mul_inv, sq]
  rw [bhMatrixX_apply]
  have hterm (α : AddChar G ℂ) :
      (bodmannHaasCharVec S α p.1 * bodmannHaasCharVec S α p.2) *
          star (bodmannHaasCharVec S α q.1 * bodmannHaasCharVec S α q.2) =
        ((S.card : ℂ) ^ 2)⁻¹ *
          (star (α ((q.1 : G) + (q.2 : G))) * α ((p.1 : G) + (p.2 : G))) := by
    simp only [bodmannHaasCharVec_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      AddChar.map_add_eq_mul]
    rw [← hcoef]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    AddChar.sum_char_star_mul_eq_ite (x := (q.1 : G) + (q.2 : G)) (y := (p.1 : G) + (p.2 : G))]
  by_cases heq : (p.1 : G) + (p.2 : G) = (q.1 : G) + (q.2 : G)
  · simp [heq, div_eq_inv_mul, mul_comm]
  · simp [heq, Ne.symm heq]

/-- When `S` is an additive Sidon set, `X = (|G| / |S|^2) • (A + B)`. -/
theorem bhMatrixX_eq_of_isAddSidon {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hS_ne : S.Nonempty) (hS : Set.IsAddSidon (S : Set G)) :
    bhMatrixX G S = ((Fintype.card G : ℂ) / (S.card : ℂ) ^ 2) • (bhMatrixA S + bhMatrixB S) := by
  ext p q
  rw [bhMatrixX_apply_eq_ite hS_ne p q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    bhMatrixA_apply, bhMatrixB_apply]
  have hequiv : (p.1 : G) + (p.2 : G) = (q.1 : G) + (q.2 : G) ↔
      ({p.1, p.2} : Finset S) = {q.1, q.2} := by
    rw [finset_pair_eq_pair_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hS p.1.2 p.2.2 q.1.2 q.2.2 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
  by_cases h : ({p.1, p.2} : Finset S) = {q.1, q.2}
  · have hsum : (p.1 : G) + (p.2 : G) = (q.1 : G) + (q.2 : G) := hequiv.mpr h
    simp only [hsum, ↓reduceIte]
    have hAB : ((if p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then
          (1 : ℂ) else 0) +
        (if p.1 = p.2 ∧ q.1 = q.2 ∧ ({p.1, p.2} : Finset S) = {q.1, q.2} then (1 : ℂ) else 0)) =
        1 := by
      rcases (finset_pair_eq_pair_iff p.1 p.2 q.1 q.2).mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hq : q.1 = q.2 <;> simp [h1, h2, hq]
      · by_cases hq : q.1 = q.2 <;> simp [h1, h2, hq, Finset.pair_comm, eq_comm]
    rw [hAB, mul_one]
  · have hsum : (p.1 : G) + (p.2 : G) ≠ (q.1 : G) + (q.2 : G) := mt hequiv.mp h
    simp [hsum, h]

/-- For any finite abelian group `G` and any nonempty additive Sidon set `S ⊆ G`, the
Bodmann--Haas construction `{x_α}_{α ∈ Ĝ} ∪ {e_r}_{r ∈ S}` forms a weighted `2`-design for
`ℂℙ^{|S|-1}` with weights `w_α = |S|^2 / (2 |G|)` and `w_r = 1 / 2`. -/
theorem bodmannHaasVectors_isWeightedTwoDesignOn {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS_ne : S.Nonempty) (hS : Set.IsAddSidon (S : Set G)) :
    IsWeightedTwoDesignOn S (AddChar G ℂ ⊕ S) (bodmannHaasVectors S)
      (Sum.elim (fun _ ↦ (S.card : ℝ) ^ 2 / (2 * (Fintype.card G : ℝ))) (fun _ ↦ 1 / 2)) := by
  classical
  rw [isWeightedTwoDesignOn_iff_matrix_entries]
  refine ⟨fun i ↦ norm_bodmannHaasVectors hS_ne i, fun i ↦ ?_, fun s s' t t' ↦ ?_⟩
  · rcases i with α | r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  · have hcomb : ((S.card : ℂ) ^ 2 / (2 * (Fintype.card G : ℂ))) • bhMatrixX G S +
        (1 / 2 : ℂ) • bhMatrixE S = symmetricProjMatrix S := by
      rw [bhMatrixX_eq_of_isAddSidon hS_ne hS, bhMatrixE_eq_B S,
        symmetricProjMatrix_eq_half_A_add_B S, smul_smul]
      have hG_ne : (Fintype.card G : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hS_ne' : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
      have hmul : (S.card : ℂ) ^ 2 / (2 * (Fintype.card G : ℂ)) *
          ((Fintype.card G : ℂ) / (S.card : ℂ) ^ 2) = (1 / 2 : ℂ) := by
        field_simp [hG_ne, hS_ne']
      rw [hmul, smul_add, add_assoc, ← add_smul]
      norm_num
    have hmat := congrArg (fun M : Matrix (S × S) (S × S) ℂ ↦ M (s, s') (t, t')) hcomb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bhMatrixX_apply, bhMatrixE_apply,
      symmetricProjMatrix_apply] at hmat
    rw [Fintype.sum_sum_type]
    simpa only [Sum.elim_inl, Sum.elim_inr, bodmannHaasVectors_inl, bodmannHaasVectors_inr,
      Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one, mul_assoc] using hmat

/-- For any nonempty additive Sidon set `S` in a finite abelian group `G`,
`n(|S|) ≤ |G| + |S|`. -/
theorem minWeightedTwoDesignSize_le_of_isAddSidon {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS_ne : S.Nonempty) (hS : Set.IsAddSidon (S : Set G)) :
    minWeightedTwoDesignSize S.card ≤ Fintype.card G + S.card := by
  classical
  have hdes := bodmannHaasVectors_isWeightedTwoDesignOn hS_ne hS
  have hle := minWeightedTwoDesignSize_le_card_of_isWeightedTwoDesignOn
    (Fintype.card_coe S) hdes
  rwa [Fintype.card_sum, AddChar.card_eq, Fintype.card_coe] at hle

end MatrixProof

/-! ### 2. Binary-Power Witnesses, Weighted `2`-Design Upper Bound, and Sidon Lower Bounds -/

section CorollaryAndBounds

private lemma pow_two_add_pow_two_eq_iff {i j k l : ℕ} (h : 2 ^ i + 2 ^ j = 2 ^ k + 2 ^ l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have wlog_le : ∀ {a b c d : ℕ}, a ≤ b → c ≤ d →
      2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d → a = c ∧ b = d := by
    intro a b c d hab hcd heq
    have hbd : b = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 2 ^ a + 2 ^ b ≤ 2 ^ b + 2 ^ b :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hab) _
        have h2 : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
        have h3 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hlt
        have h4 : 0 < 2 ^ c := Nat.two_pow_pos c
        omega
      · have h1 : 2 ^ c + 2 ^ d ≤ 2 ^ d + 2 ^ d :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hcd) _
        have h2 : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
        have h3 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hgt
        have h4 : 0 < 2 ^ a := Nat.two_pow_pos a
        omega
    subst hbd
    have hac : 2 ^ a = 2 ^ c := by omega
    exact ⟨Nat.pow_right_injective (by omega) hac, rfl⟩
  rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl
  · exact Or.inl (wlog_le hij hkl h)
  · have hres := wlog_le hij hkl (h.trans (add_comm _ _))
    exact Or.inr hres
  · have hres := wlog_le hij hkl ((add_comm _ _).trans h)
    exact Or.inr ⟨hres.2, hres.1⟩
  · have hres := wlog_le hij hkl ((add_comm _ _).trans (h.trans (add_comm _ _)))
    exact Or.inl ⟨hres.2, hres.1⟩

/-- The binary-powers Sidon set `{2^0, ..., 2^{d-1}} ⊆ ZMod (2 ^ (d + 1))`. -/
def binaryPowersSidon (d : ℕ) : Finset (ZMod (2 ^ (d + 1))) :=
  (Finset.range d).image fun i ↦ ((2 ^ i : ℕ) : ZMod (2 ^ (d + 1)))

/-- Definitional unfolding of `binaryPowersSidon`. -/
theorem binaryPowersSidon_def (d : ℕ) :
    binaryPowersSidon d = (Finset.range d).image fun i ↦ ((2 ^ i : ℕ) : ZMod (2 ^ (d + 1))) := by
  rfl

/-- `binaryPowersSidon d` has cardinality `d`. -/
@[simp]
theorem card_binaryPowersSidon (d : ℕ) : (binaryPowersSidon d).card = d := by
  rw [binaryPowersSidon, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hlti : 2 ^ i < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hltj : 2 ^ j < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hval := congrArg ZMod.val hij
  dsimp only at hval
  rw [ZMod.val_natCast_of_lt hlti, ZMod.val_natCast_of_lt hltj] at hval
  exact Nat.pow_right_injective (by omega) hval

/-- `binaryPowersSidon d` is an additive Sidon set in `ZMod (2 ^ (d + 1))`. -/
theorem isAddSidon_binaryPowersSidon (d : ℕ) :
    Set.IsAddSidon (binaryPowersSidon d : Set (ZMod (2 ^ (d + 1)))) := by
  intro _ ha _ hb _ hc _ hd habcd
  simp only [Finset.mem_coe, binaryPowersSidon, Finset.mem_image, Finset.mem_range]
    at ha hb hc hd
  rcases ha with ⟨i, hi, rfl⟩
  rcases hb with ⟨j, hj, rfl⟩
  rcases hc with ⟨k, hk, rfl⟩
  rcases hd with ⟨l, hl, rfl⟩
  have hlt1 : 2 ^ i + 2 ^ j < 2 ^ (d + 1) := by
    have hi' : 2 ^ i ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have hj' : 2 ^ j < 2 ^ d := Nat.pow_lt_pow_right (by omega) hj
    have hpow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
    omega
  have hlt2 : 2 ^ k + 2 ^ l < 2 ^ (d + 1) := by
    have hk' : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    have hl' : 2 ^ l < 2 ^ d := Nat.pow_lt_pow_right (by omega) hl
    have hpow : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by ring
    omega
  have hval := congrArg ZMod.val habcd
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt1,
    ZMod.val_natCast_of_lt hlt2] at hval
  rcases pow_two_add_pow_two_eq_iff hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Nonemptiness of the defining set of `minSidonGroupSize d` for every `1 ≤ d`. -/
theorem exists_isAddSidon_of_pos {d : ℕ} (hd : 1 ≤ d) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
      S.Nonempty ∧ S.card = d ∧ Set.IsAddSidon (S : Set G) := by
  have hcard : (binaryPowersSidon d).card = d := card_binaryPowersSidon d
  have hne : (binaryPowersSidon d).Nonempty := Finset.card_pos.mp (hcard.symm ▸ hd)
  exact ⟨ZMod (2 ^ (d + 1)), inferInstance, inferInstance, binaryPowersSidon d, hne, hcard,
    isAddSidon_binaryPowersSidon d⟩

/-- Every dimension `1 ≤ d` admits a finite weighted `2`-design for `ℂℙ^{d-1}`. -/
theorem exists_isWeightedTwoDesign_of_pos {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n : ℕ) (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ),
      IsWeightedTwoDesign d n x w := by
  classical
  have hcard : (binaryPowersSidon d).card = d := card_binaryPowersSidon d
  have hne : (binaryPowersSidon d).Nonempty := Finset.card_pos.mp (hcard.symm ▸ hd)
  have hdes := bodmannHaasVectors_isWeightedTwoDesignOn hne (isAddSidon_binaryPowersSidon d)
  have eι : Fin d ≃ binaryPowersSidon d :=
    (Fin.castOrderIso (by rw [Fintype.card_coe, hcard])).toEquiv.trans (Fintype.equivFin _).symm
  have eκ : Fin (Fintype.card (AddChar (ZMod (2 ^ (d + 1))) ℂ ⊕ binaryPowersSidon d)) ≃
      AddChar (ZMod (2 ^ (d + 1))) ℂ ⊕ binaryPowersSidon d :=
    (Fintype.equivFin _).symm
  exact ⟨_, _, _, isWeightedTwoDesign_iff.mpr (hdes.congr eι eκ)⟩

/-- Witness achievement for `minWeightedTwoDesignSize d`: when `1 ≤ d`, there exists a
weighted `2`-design of size `n(d)`. -/
theorem exists_isWeightedTwoDesign_minWeightedTwoDesignSize {d : ℕ} (hd : 1 ≤ d) :
    ∃ (x : Fin (minWeightedTwoDesignSize d) → EuclideanSpace ℂ (Fin d))
      (w : Fin (minWeightedTwoDesignSize d) → ℝ),
      IsWeightedTwoDesign d (minWeightedTwoDesignSize d) x w := by
  have hne : {n : ℕ | ∃ (x : Fin n → EuclideanSpace ℂ (Fin d)) (w : Fin n → ℝ),
      IsWeightedTwoDesign d n x w}.Nonempty := exists_isWeightedTwoDesign_of_pos hd
  have hmem := Nat.sInf_mem hne
  rwa [← minWeightedTwoDesignSize_def] at hmem

/-- Bodmann--Haas upper bound in terms of `minSidonGroupSize`: for every `1 ≤ d`,
`n(d) ≤ m(d) + d`. -/
theorem minWeightedTwoDesignSize_le_minSidonGroupSize_add {d : ℕ} (hd : 1 ≤ d) :
    minWeightedTwoDesignSize d ≤ minSidonGroupSize d + d := by
  obtain ⟨G, _, _, S, hSne, hScard, hS⟩ := exists_isAddSidon_of_pos hd
  have hne : {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = N ∧ S.Nonempty ∧ S.card = d ∧ Set.IsAddSidon (S : Set G)}.Nonempty :=
    ⟨Fintype.card G, G, inferInstance, inferInstance, S, rfl, hSne, hScard, hS⟩
  obtain ⟨G₀, _, _, S₀, hG₀, hS₀ne, hS₀card, hS₀⟩ := Nat.sInf_mem hne
  have hle := minWeightedTwoDesignSize_le_of_isAddSidon hS₀ne hS₀
  rw [hS₀card, hG₀, ← minSidonGroupSize_def] at hle
  exact hle

/-- Difference characterization of additive Sidon sets (`a - b = c - d` with `a ≠ b` implies
`a = c` and `b = d`). -/
theorem isAddSidon_iff_difference_injective {G : Type*} [AddCommGroup G] (S : Set G) :
    Set.IsAddSidon S ↔
      ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S →
        a ≠ b → a - b = c - d → a = c ∧ b = d :=
  Set.isAddSidon_iff_sub_eq_sub

/-- Pigeonhole lower bound for Sidon sets: any nonempty additive Sidon subset `S` of a finite
abelian group `G` satisfies `|S| * (|S| - 1) ≤ |G| - 1`. -/
theorem card_mul_pred_le_card_sub_one_of_isAddSidon {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hSne : S.Nonempty) (hS : Set.IsAddSidon (S : Set G)) :
    S.card * (S.card - 1) ≤ Fintype.card G - 1 := by
  have h := Finset.card_mul_pred_add_one_le_card_of_isAddSidon hSne hS
  omega

/-- Every finite abelian group containing an additive Sidon set of size `d` (`1 ≤ d`) has order
at least `d ^ 2 - d + 1`, so `d ^ 2 - d + 1 ≤ m(d)`. -/
theorem sq_sub_add_one_le_minSidonGroupSize {d : ℕ} (hd : 1 ≤ d) :
    d ^ 2 - d + 1 ≤ minSidonGroupSize d := by
  obtain ⟨G, _, _, S, hSne, hScard, hS⟩ := exists_isAddSidon_of_pos hd
  have hne : {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = N ∧ S.Nonempty ∧ S.card = d ∧ Set.IsAddSidon (S : Set G)}.Nonempty :=
    ⟨Fintype.card G, G, inferInstance, inferInstance, S, rfl, hSne, hScard, hS⟩
  obtain ⟨G₀, _, _, S₀, hG₀, hS₀ne, hS₀card, hS₀⟩ := Nat.sInf_mem hne
  have hbound := Finset.card_mul_pred_add_one_le_card_of_isAddSidon hS₀ne hS₀
  rw [hS₀card, hG₀, ← minSidonGroupSize_def] at hbound
  have hsq : d ^ 2 - d + 1 = d * (d - 1) + 1 := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
  exact hsq ▸ hbound

/-- For every `1 ≤ d`, the Bodmann--Haas bound `m(d) + d` satisfies `d ^ 2 + 1 ≤ m(d) + d`. -/
theorem sq_add_one_le_minSidonGroupSize_add {d : ℕ} (hd : 1 ≤ d) :
    d ^ 2 + 1 ≤ minSidonGroupSize d + d := by
  have hle := sq_sub_add_one_le_minSidonGroupSize hd
  have hdd : d ≤ d ^ 2 := by nlinarith
  omega

end CorollaryAndBounds

end Papers.arxiv_2501_14938
