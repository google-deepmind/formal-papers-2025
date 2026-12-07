module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Compression and
   complexity for sumset sizes in additive number theory", arXiv:2505.20998 (v2),
   https://arxiv.org/abs/2505.20998v2, DOI: https://doi.org/10.1016/j.jnt.2025.09.025. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetCompression.Threshold
public import PaperLib.Combinatorics.Additive.SumsetSizes
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Combinatorics.Additive.SumsetSize.InnerSlab
import PaperLib.Combinatorics.Additive.SumsetRace
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Section 1 Identities, Metric Diameter, and Worked Sumset Examples (`arXiv:2505.20998v2`)

Formalization of Section 1 of Melvyn B. Nathanson, *Compression and complexity for sumset sizes
in additive number theory* (`arXiv:2505.20998v2`, `Compression_of_sumsets.tex`, lines 215–315):
affine invariance, `ℕ`/`ℤ`/`ℚ` domain equalities in one and `n` dimensions, extremal sumset
sizes over `ℤ` and `ℝ` via `Finset.sumsetSizeSet` and `Finset.pnatSumset`, small-parameter
evaluations, real metric diameter of finite integer sets, and all Section 1 five-element numerical
examples (`{0, 1, 3, 20, b}` and shifted sets `{0, 1, 3, 20 - c, 81 - c}`).

## Main declarations

* `Papers.arxiv_2505_20998.diam_image_intCast_of_card_eq`: metric diameter of the real
  embedding of a nonempty `k`-element finite integer set equals `a_{k-1} - a_0`.
* `Papers.arxiv_2505_20998.card_nsmul_affine_real_mem_sumsetSizeSet`: affine invariance.
* `Papers.arxiv_2505_20998.sumsetSizeSet_nat_eq_int_eq_rat`,
  `Papers.arxiv_2505_20998.sumsetSizeSet_pi_nat_eq_int_eq_rat`: domain equalities.
* `Papers.arxiv_2505_20998.isLeast_sumsetSizeSet_int_and_real`,
  `Papers.arxiv_2505_20998.isGreatest_sumsetSizeSet_int_and_real`: common extremals.
* `Papers.arxiv_2505_20998.sumsetSizeSet_int_small_cases`: inclusion, finiteness, and exact
  small-parameter evaluations (`k = 1, 2`, `h = 1, 2`).
* `Papers.arxiv_2505_20998.card_four_nsmul_ge_81`,
  `Papers.arxiv_2505_20998.card_four_nsmul_200`,
  `Papers.arxiv_2505_20998.card_four_nsmul_80`,
  `Papers.arxiv_2505_20998.card_four_nsmul_shift_le_seven`,
  `Papers.arxiv_2505_20998.card_four_nsmul_shift_eight`: Section 1 worked examples.

## Source correspondence

* `Compression_of_sumsets.tex`:
  - Affine invariance (lines 231–235): `card_nsmul_affine_real_mem_sumsetSizeSet`.
  - `\eqref{compression:1-dim}` (lines 236–240): `sumsetSizeSet_nat_eq_int_eq_rat`.
  - `\eqref{compression:n-dim}` (lines 241–243): `sumsetSizeSet_pi_nat_eq_int_eq_rat`.
  - `\eqref{compression:Z-min}` (lines 244–247): `isLeast_sumsetSizeSet_int_and_real`.
  - `\eqref{compression:Z-max}` (lines 248–251): `isGreatest_sumsetSizeSet_int_and_real`.
  - Lines 257–278: `sumsetSizeSet_int_small_cases`.
  - Lines 288–298: `diam_image_intCast_of_card_eq`.
  - Lines 299–315: `card_four_nsmul_ge_81`, `card_four_nsmul_200`, `card_four_nsmul_80`,
    `card_four_nsmul_shift_le_seven`, `card_four_nsmul_shift_eight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_20998

open Finset
open scoped Pointwise

section SectionOneIdentities

/-- The metric diameter of the real embedding of a nonempty `k`-element finite integer set equals
`a_{k-1} - a_0` as a real number. -/
theorem diam_image_intCast_of_card_eq {k : ℕ} (hk : 1 ≤ k) {A : Finset ℤ} (hA : #A = k) :
    Metric.diam ((A.image (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) =
      ((A.orderEmbOfFin hA ⟨k - 1, by omega⟩ - A.orderEmbOfFin hA ⟨0, by omega⟩ : ℤ) : ℝ) := by
  let a := A.orderEmbOfFin hA
  let S : Set ℝ := (A.image (Int.cast : ℤ → ℝ) : Finset ℝ)
  have hS_bdd : Bornology.IsBounded S := (Finset.finite_toSet _).isBounded
  have h0_mem : (a ⟨0, by omega⟩ : ℝ) ∈ S :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem A hA _))
  have hk1_mem : (a ⟨k - 1, by omega⟩ : ℝ) ∈ S :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem A hA _))
  have hdiff_nn :
      (0 : ℝ) ≤ ((a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩ : ℤ) : ℝ) :=
    Int.cast_nonneg (sub_nonneg.mpr (a.monotone (Fin.mk_le_mk.mpr (by omega))))
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hdiff_nn fun x hx y hy ↦ ?_
    obtain ⟨px, hpx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨py, hpy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [← Finset.image_orderEmbOfFin_univ A hA] at hpx hpy
    obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hpx
    obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hpy
    have hix0 : (a ⟨0, by omega⟩ : ℝ) ≤ (a ix : ℝ) :=
      Int.cast_le.mpr (a.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hixk : (a ix : ℝ) ≤ (a ⟨k - 1, by omega⟩ : ℝ) :=
      Int.cast_le.mpr (a.monotone (Fin.mk_le_mk.mpr (by omega)))
    have hiy0 : (a ⟨0, by omega⟩ : ℝ) ≤ (a iy : ℝ) :=
      Int.cast_le.mpr (a.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hiyk : (a iy : ℝ) ≤ (a ⟨k - 1, by omega⟩ : ℝ) :=
      Int.cast_le.mpr (a.monotone (Fin.mk_le_mk.mpr (by omega)))
    rw [Real.dist_eq, abs_le, Int.cast_sub]
    constructor <;> linarith
  · have hdist :
        ((a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩ : ℤ) : ℝ) =
          dist (a ⟨k - 1, by omega⟩ : ℝ) (a ⟨0, by omega⟩ : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by rw [← Int.cast_sub]; exact hdiff_nn), Int.cast_sub]
    rw [hdist]
    exact Metric.dist_le_diam_of_mem hS_bdd hk1_mem h0_mem

/-- An affine map `x ↦ lam * x + μ` with `lam ≠ 0` preserves `#A` and `#(pnatSumset h A)` and
realizes the sumset cardinality inside `Finset.sumsetSizeSet ℝ h (#A)`. -/
theorem card_nsmul_affine_real_mem_sumsetSizeSet (h : ℕ+) {lam : ℝ} (hlam : lam ≠ 0) (μ : ℝ)
    (A : Finset ℝ) :
    let A' : Finset ℝ := A.image fun x ↦ lam * x + μ
    #A' = #A ∧ #(pnatSumset h A') = #(pnatSumset h A) ∧
      #(pnatSumset h A') ∈ sumsetSizeSet ℝ h (#A) := by
  intro A'
  obtain ⟨hc, hs⟩ := card_nsmul_affine_real (h : ℕ) hlam μ A
  rw [← pnatSumset_eq_nsmul h A', ← pnatSumset_eq_nsmul h A] at hs
  exact ⟨hc, hs, mem_sumsetSizeSet_iff.mpr ⟨A', hc, rfl⟩⟩

/-- One-dimensional sumset-size equality across `ℕ`, `ℤ`, and `ℚ`. -/
theorem sumsetSizeSet_nat_eq_int_eq_rat (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℕ h k = sumsetSizeSet ℤ h k ∧
      sumsetSizeSet ℤ h k = sumsetSizeSet ℚ h k :=
  ⟨sumsetSizeSet_nat_eq_int_pnat h k, sumsetSizeSet_int_eq_rat_pnat h k⟩

/-- Lattice sumset-size equality across `Fin n → ℕ`, `Fin n → ℤ`, and `Fin n → ℚ`. -/
theorem sumsetSizeSet_pi_nat_eq_int_eq_rat (n : ℕ) (h : ℕ+) (k : ℕ) :
    sumsetSizeSet (Fin n → ℕ) h k = sumsetSizeSet (Fin n → ℤ) h k ∧
      sumsetSizeSet (Fin n → ℤ) h k = sumsetSizeSet (Fin n → ℚ) h k :=
  ⟨sumsetSizeSet_pi_nat_eq_int_pnat n h k, sumsetSizeSet_pi_int_eq_rat_pnat n h k⟩

/-- Common least element `(h : ℕ) * k - (h : ℕ) + 1` of `Finset.sumsetSizeSet ℤ h k` and
`Finset.sumsetSizeSet ℝ h k` for `1 ≤ k`. -/
theorem isLeast_sumsetSizeSet_int_and_real (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (sumsetSizeSet ℤ h k) ((h : ℕ) * k - (h : ℕ) + 1) ∧
      IsLeast (sumsetSizeSet ℝ h k) ((h : ℕ) * k - (h : ℕ) + 1) :=
  ⟨isLeast_sumsetSizeSet_int_pnat h hk, isLeast_sumsetSizeSet_real_pnat h hk⟩

/-- Common greatest element `((h : ℕ) + k - 1).choose (k - 1)` of `Finset.sumsetSizeSet ℤ h k` and
`Finset.sumsetSizeSet ℝ h k` for `1 ≤ k`. -/
theorem isGreatest_sumsetSizeSet_int_and_real (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest (sumsetSizeSet ℤ h k) (((h : ℕ) + k - 1).choose (k - 1)) ∧
      IsGreatest (sumsetSizeSet ℝ h k) (((h : ℕ) + k - 1).choose (k - 1)) := by
  have hle : (h : ℕ) ≤ k + (h : ℕ) - 1 := Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_left hk)
  have hch : (k + (h : ℕ) - 1).choose (h : ℕ) = ((h : ℕ) + k - 1).choose (k - 1) := by
    rw [← Nat.choose_symm hle]
    congr 1 <;> omega
  rw [← hch]
  exact ⟨isGreatest_sumsetSizeSet_int_pnat h k, isGreatest_sumsetSizeSet_real_pnat h k⟩

/-- Inclusion in `Finset.sumsetSizeSet ℝ`, finiteness, and exact small-parameter values of
`Finset.sumsetSizeSet ℤ`. -/
theorem sumsetSizeSet_int_small_cases (h : ℕ+) (k : ℕ) :
    sumsetSizeSet ℤ h k ⊆ sumsetSizeSet ℝ h k ∧
      (sumsetSizeSet ℤ h k).Finite ∧
      sumsetSizeSet ℤ h 1 = {1} ∧
      sumsetSizeSet ℤ h 2 = {(h : ℕ) + 1} ∧
      sumsetSizeSet ℤ 1 k = {k} ∧
      (1 ≤ k → sumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) ((k + 1).choose 2)) :=
  ⟨sumsetSizeSet_int_subset_real_pnat h k, finite_sumsetSizeSet_pnat ℤ h k,
    sumsetSizeSet_one_right_pnat ℤ h, sumsetSizeSet_int_two_right_pnat h,
    sumsetSizeSet_one_left_pnat ℤ k, fun hk ↦ by
      rw [two_sumsetSizeSet_int_eq hk, Nat.choose_two_right (k + 1), Nat.add_sub_cancel,
        Nat.mul_comm (k + 1) k]⟩

end SectionOneIdentities

section SectionOneExamples

private lemma card_nsmul_insert_of_mul_le {S : Finset ℤ} {M w : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hM : 0 < M) (h0 : (0 : ℤ) ∈ S) (hMS : M ∈ S)
    (hbound : ∀ x ∈ S, 0 ≤ x ∧ x ≤ M) (hw : (m : ℤ) * M ≤ w) :
    #(m • insert w S) =
      (∑ i ∈ Finset.range (m + 1), #((m - i) • S)) - if (m : ℤ) * M = w then 1 else 0 := by
  have hw_pos : 0 < w := by
    have hm1 : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm
    nlinarith
  let piece : ℕ → Finset ℤ := fun i ↦ ((i : ℤ) * w) +ᵥ ((m - i) • S)
  have hpiece_eq (i : ℕ) : (m - i) • S + i • ({w} : Finset ℤ) = piece i := by
    ext z
    simp only [piece, mem_add, nsmul_singleton, mem_singleton, mem_vadd_finset, vadd_eq_add,
      nsmul_eq_mul]
    constructor
    · rintro ⟨a, ha, b, rfl, rfl⟩
      exact ⟨a, ha, add_comm ((i : ℤ) * w) a⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (i : ℤ) * w, rfl, add_comm a ((i : ℤ) * w)⟩
  have hdecomp : m • insert w S = piece 0 ∪ (Finset.Icc 1 m).biUnion piece := by
    rw [insert_eq, union_comm, nsmul_union_eq_biUnion m S {w}]
    ext z
    simp only [mem_biUnion, mem_range, mem_union, mem_Icc, hpiece_eq]
    constructor
    · rintro ⟨i, hi, hz⟩
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · exact Or.inl hz
      · exact Or.inr ⟨i, ⟨hi_pos, by omega⟩, hz⟩
    · rintro (hz | ⟨i, hi, hz⟩)
      · exact ⟨0, by omega, hz⟩
      · exact ⟨i, by omega, hz⟩
  have hpiece_range (i : ℕ) {z : ℤ} (hz : z ∈ piece i) :
      (i : ℤ) * w ≤ z ∧ z ≤ (i : ℤ) * w + ((m - i : ℕ) : ℤ) * M := by
    obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hz
    have hslab := mem_nsmul_slab_range (AddMonoidHom.id ℤ) hbound (m - i) ha
    simp only [AddMonoidHom.id_apply, nsmul_eq_mul, vadd_eq_add] at hslab ⊢
    exact ⟨by linarith [hslab.1], by linarith [hslab.2]⟩
  have hdisj_tail : Set.PairwiseDisjoint (Finset.Icc 1 m : Set ℕ) piece := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [mem_coe, mem_Icc] at hi₁ hi₂
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact (this hi₂ hi₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have h1 := hpiece_range i₁ hz1
    have h2 := hpiece_range i₂ hz2
    have hsub_lt : ((m - i₁ : ℕ) : ℤ) * M < w := by
      have hle1 : ((m - i₁ : ℕ) : ℤ) ≤ (m : ℤ) - 1 := by omega
      have h1' : ((m - i₁ : ℕ) : ℤ) * M ≤ ((m : ℤ) - 1) * M := mul_le_mul_of_nonneg_right hle1 hM.le
      linarith
    have hij : (i₁ : ℤ) + 1 ≤ (i₂ : ℤ) := by exact_mod_cast hlt
    have hstep : (i₁ : ℤ) * w + w ≤ (i₂ : ℤ) * w := by nlinarith
    linarith
  have htail_card : #((Finset.Icc 1 m).biUnion piece) = ∑ i ∈ Finset.Icc 1 m, #((m - i) • S) := by
    rw [card_biUnion hdisj_tail]
    exact Finset.sum_congr rfl fun i _ ↦ card_vadd_finset _ _
  have hsum_split :
      ∑ i ∈ Finset.range (m + 1), #((m - i) • S) =
        #(m • S) + ∑ i ∈ Finset.Icc 1 m, #((m - i) • S) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
    simp only [Nat.sub_zero]
    congr 1
  have h0_eq : piece 0 = m • S := by ext z; simp [piece]
  rw [hdecomp, h0_eq, hsum_split]
  split_ifs with heq
  · have hinter : m • S ∩ (Finset.Icc 1 m).biUnion piece = {w} := by
      ext z
      simp only [mem_inter, mem_biUnion, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨hz0, i, hi, hzi⟩
        have h0r := hpiece_range 0 (h0_eq ▸ hz0)
        have hir := hpiece_range i hzi
        simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero] at h0r
        have hle_iw : w ≤ (i : ℤ) * w := by
          have : (1 : ℤ) ≤ i := Int.ofNat_le.mpr hi.1
          nlinarith
        linarith
      · intro hzw
        rw [hzw]
        refine ⟨?_, 1, ⟨le_rfl, hm⟩, ?_⟩
        · rw [← heq]
          have hpow : (m : ℤ) * M = m • M := by rw [nsmul_eq_mul]
          rw [hpow]
          exact nsmul_mem_nsmul hMS
        · simp only [piece, Nat.cast_one, one_mul, mem_vadd_finset, vadd_eq_add]
          exact ⟨0, zero_mem_nsmul h0, add_zero w⟩
    have hcard_u := card_union_add_card_inter (m • S) ((Finset.Icc 1 m).biUnion piece)
    rw [hinter, card_singleton, htail_card] at hcard_u
    exact Nat.eq_sub_of_add_eq hcard_u
  · have hlt : (m : ℤ) * M < w := lt_of_le_of_ne hw heq
    have hdisj0 : Disjoint (m • S) ((Finset.Icc 1 m).biUnion piece) := by
      refine Finset.disjoint_left.mpr fun z hz0 hzt ↦ ?_
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hzt
      rw [mem_Icc] at hi
      have h0r := hpiece_range 0 (h0_eq ▸ hz0)
      have hir := hpiece_range i hzi
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero] at h0r
      have hle_iw : w ≤ (i : ℤ) * w := by
        have : (1 : ℤ) ≤ i := Int.ofNat_le.mpr hi.1
        nlinarith
      linarith
    rw [card_union_of_disjoint hdisj0, htail_card, Nat.sub_zero]

private lemma card_four_nsmul_two_params {u v : ℤ} (hu : 12 ≤ u) (hv : 4 * u ≤ v) :
    #({0, 1, 3, u, v} : Finset ℤ) = 5 ∧
      #((4 : ℕ) • ({0, 1, 3, u, v} : Finset ℤ)) =
        65 - (if 12 = u then 1 else 0) - (if 4 * u = v then 1 else 0) := by
  let B₀ : Finset ℤ := {0, 1, 3}
  let D : Finset ℤ := insert u B₀
  have hB0_0 : (0 : ℤ) ∈ B₀ := by decide
  have hB0_3 : (3 : ℤ) ∈ B₀ := by decide
  have hB0_bd : ∀ x ∈ B₀, (0 : ℤ) ≤ x ∧ x ≤ 3 := by decide
  have hB0_0c : #(0 • B₀) = 1 := by decide
  have hB0_1c : #(1 • B₀) = 3 := by decide
  have hB0_2c : #(2 • B₀) = 6 := by decide
  have hB0_3c : #(3 • B₀) = 9 := by decide
  have hB0_4c : #(4 • B₀) = 12 := by decide
  have hD0c : #(0 • D) = 1 := by simp
  have hD1c : #(1 • D) = 4 := by
    have := card_nsmul_insert_of_mul_le (S := B₀) (M := 3) (w := u) (m := 1)
      le_rfl (by omega) hB0_0 hB0_3 hB0_bd (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    simp only [Nat.sub_zero, Nat.sub_self, hB0_0c, hB0_1c] at this
    split_ifs at this with heq <;> omega
  have hD2c : #(2 • D) = 10 := by
    have := card_nsmul_insert_of_mul_le (S := B₀) (M := 3) (w := u) (m := 2)
      (by omega) (by omega) hB0_0 hB0_3 hB0_bd (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at this
    simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self,
      hB0_0c, hB0_1c, hB0_2c] at this
    split_ifs at this with heq <;> omega
  have hD3c : #(3 • D) = 19 := by
    have := card_nsmul_insert_of_mul_le (S := B₀) (M := 3) (w := u) (m := 3)
      (by omega) (by omega) hB0_0 hB0_3 hB0_bd (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at this
    simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self,
      hB0_0c, hB0_1c, hB0_2c, hB0_3c] at this
    split_ifs at this with heq <;> omega
  have hD4c : #(4 • D) = 31 - (if 12 = u then 1 else 0) := by
    have := card_nsmul_insert_of_mul_le (S := B₀) (M := 3) (w := u) (m := 4)
      (by omega) (by omega) hB0_0 hB0_3 hB0_bd (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at this
    simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
      show 4 - 3 = 1 by rfl, Nat.sub_self, hB0_0c, hB0_1c, hB0_2c, hB0_3c, hB0_4c] at this
    simpa [show ((4 : ℕ) : ℤ) * 3 = 12 by ring] using this
  have hD_bd : ∀ x ∈ D, (0 : ℤ) ≤ x ∧ x ≤ u := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨by omega, le_rfl⟩
    · have := hB0_bd x hx
      omega
  have hset_eq : ({0, 1, 3, u, v} : Finset ℤ) = insert v D := by
    ext x
    simp only [D, B₀, mem_insert, mem_singleton]
    exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
      fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
  have hcard5 : #({0, 1, 3, u, v} : Finset ℤ) = 5 := by
    have hv_not : v ∉ D := fun hm ↦ by have := (hD_bd v hm).2; omega
    have hu_not : u ∉ B₀ := fun hm ↦ by have := (hB0_bd u hm).2; omega
    have hB0_card : #B₀ = 3 := by decide
    rw [hset_eq, card_insert_of_notMem hv_not, card_insert_of_notMem hu_not, hB0_card]
  have hmain := card_nsmul_insert_of_mul_le (S := D) (M := u) (w := v) (m := 4)
    (by omega) (by omega) (mem_insert_of_mem hB0_0) (mem_insert_self u B₀) hD_bd
    (by simpa using hv)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hmain
  simp only [Nat.sub_zero, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
    show 4 - 3 = 1 by rfl, Nat.sub_self, hD0c, hD1c, hD2c, hD3c, hD4c] at hmain
  refine ⟨hcard5, ?_⟩
  rw [hset_eq, hmain]
  split_ifs with heq1 heq2 <;> omega

/-- For every integer `b ≥ 81`, `{0, 1, 3, 20, b}` has cardinality `5` and `4`-fold sumset
cardinality `65`. -/
theorem card_four_nsmul_ge_81 (b : ℤ) (hb : 81 ≤ b) :
    #({0, 1, 3, 20, b} : Finset ℤ) = 5 ∧ #((4 : ℕ) • ({0, 1, 3, 20, b} : Finset ℤ)) = 65 := by
  have h := card_four_nsmul_two_params (u := 20) (v := b) (by omega) (by omega)
  simp only [show (12 : ℤ) ≠ 20 by omega, show (4 : ℤ) * 20 ≠ b by omega, ↓reduceIte] at h
  exact h

/-- Both `{0, 1, 3, 20, 200}` and `{0, 1, 3, 20, 81}` have cardinality `5` and `4`-fold sumset
cardinality `65`. -/
theorem card_four_nsmul_200 :
    #({0, 1, 3, 20, 200} : Finset ℤ) = 5 ∧
      #((4 : ℕ) • ({0, 1, 3, 20, 200} : Finset ℤ)) = 65 ∧
      #({0, 1, 3, 20, 81} : Finset ℤ) = 5 ∧
      #((4 : ℕ) • ({0, 1, 3, 20, 81} : Finset ℤ)) = 65 :=
  ⟨(card_four_nsmul_ge_81 200 (by omega)).1, (card_four_nsmul_ge_81 200 (by omega)).2,
    (card_four_nsmul_ge_81 81 (by omega)).1, (card_four_nsmul_ge_81 81 (by omega)).2⟩

/-- The threshold example `{0, 1, 3, 20, 80}` has cardinality `5` and `4`-fold sumset
cardinality `64`. -/
theorem card_four_nsmul_80 :
    #({0, 1, 3, 20, 80} : Finset ℤ) = 5 ∧ #((4 : ℕ) • ({0, 1, 3, 20, 80} : Finset ℤ)) = 64 := by
  have h := card_four_nsmul_two_params (u := 20) (v := 80) (by omega) (by omega)
  simp only [show (12 : ℤ) ≠ 20 by omega, show (4 : ℤ) * 20 = 80 by omega, ↓reduceIte] at h
  exact h

/-- For every integer `c` with `0 ≤ c ≤ 7`, the shifted set `{0, 1, 3, 20 - c, 81 - c}` has
cardinality `5` and `4`-fold sumset cardinality `65`. -/
theorem card_four_nsmul_shift_le_seven (c : ℤ) (hc0 : 0 ≤ c) (hc7 : c ≤ 7) :
    #({0, 1, 3, 20 - c, 81 - c} : Finset ℤ) = 5 ∧
      #((4 : ℕ) • ({0, 1, 3, 20 - c, 81 - c} : Finset ℤ)) = 65 := by
  have h := card_four_nsmul_two_params (u := 20 - c) (v := 81 - c) (by omega) (by omega)
  have hne1 : (12 : ℤ) ≠ 20 - c := by omega
  have hne2 : (4 : ℤ) * (20 - c) ≠ 81 - c := by omega
  simp only [hne1, hne2, ↓reduceIte] at h
  exact h

/-- At `c = 8`, `{0, 1, 3, 12, 73}` has cardinality `5` and `4`-fold sumset cardinality `64`. -/
theorem card_four_nsmul_shift_eight :
    #({0, 1, 3, 12, 73} : Finset ℤ) = 5 ∧ #((4 : ℕ) • ({0, 1, 3, 12, 73} : Finset ℤ)) = 64 := by
  have h := card_four_nsmul_two_params (u := 12) (v := 73) (by omega) (by omega)
  simp only [show (4 : ℤ) * 12 ≠ 73 by omega, ↓reduceIte] at h
  exact h

end SectionOneExamples

end Papers.arxiv_2505_20998
