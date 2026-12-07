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
import Papers.arxiv_2501_03016.SelfDualTableHelpers

/-!
# Tables 7, 8, 9, and 10: Classified Self-Dual MDS and AMDS Codes over $E_2$ and $E_3$

This module formalizes the classification tables of Section 4 of `arXiv:2501.03016`:

- Table 7 (`table7_E2_valid`, `table7_E2_exhaustive`, using the repaired $[8, 4, 4]$ extended
  Hamming generator matrix for $n = 8$; see `Errata.lean` for the printed $n = 8$ counterexample):
  left self-dual MDS/AMDS codes over $E_2$ for lengths $n \le 12$.
- Table 8 (`table8_E3_valid`, `table8_E3_exhaustive`): left self-dual MDS/AMDS codes over $E_3$ for
  lengths $n \le 12$ (and the $n = 12$ extended ternary Golay code).
- Table 9 (`table9_E2_valid`, `table9_E2_n2_inequiv`, `table9_E2_n4_inequiv`,
  `table9_E2_exhaustive`): two-sided self-dual MDS/AMDS codes over $E_2$ for lengths $n \le 6$,
  including the printed matrices `e2SdTI2Matrix` and `e2SdN4NonfreeMatrix`, the non-free
  length-$4$ code `e2SdN4Nonfree`, and monomial inequivalence at both $n = 2$ and $n = 4$.
- Table 10 (`table10_E3_valid`, `table10_E3_exhaustive`): two-sided self-dual MDS/AMDS codes over
  $E_3$ for lengths $n \le 4$, including the printed matrix `e3SdTI2Matrix`.

## Source correspondence

- Section 4, Tables 7–10
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 928–1075): Monomial inequivalent MDS and AMDS left self-dual and two-sided self-dual
  codes over $E_2$ and $E_3$.

## Formalization Notes

- In Table 7 (lines 948–954), the printed $4 \times 8$ generator matrix has rows 3 and 4 equal to
  $(0, 0, 0, r, r, r, 0, r)$ and $(0, 0, 0, r, r, r, r, r)$, which is neither left self-dual nor
  AMDS; `table7_E2_valid` uses the repaired $[8, 4, 4]$ extended Hamming lift with rows 3–4
  $(0, 0, r, 0, r, r, 0, r)$ and $(0, 0, 0, r, r, r, r, 0)$, while `Errata.lean` documents the
  printed-matrix counterexample.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section Tables7And8

/-- Table 7 entry ($n = 2, k = 1, d = 2$, MDS). -/
def e2LsdN2 : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of ![![1, 1]]

/-- Table 7 entry ($n = 4, k = 2, d = 2$, AMDS). -/
def e2LsdN4 : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- Repaired Table 7 entry ($n = 8, k = 4, d = 4$, AMDS extended Hamming lift). -/
def e2LsdN8Repaired : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 1, 1, 1],
    ![0, 1, 0, 0, 1, 0, 1, 1],
    ![0, 0, 1, 0, 1, 1, 0, 1],
    ![0, 0, 0, 1, 1, 1, 1, 0]]

/-- Table 8 entry ($n = 4, k = 2, d = 3$, MDS). -/
def e3LsdN4 : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 2]]

/-- Table 8 entry ($n = 12, k = 6, d = 6$, AMDS extended ternary Golay lift). -/
def e3LsdN12 : Matrix (Fin 6) (Fin 12) (ZMod 3) :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 1, 0, 0, 0, 0, 2, 0, 1, 2, 2, 1],
    ![0, 0, 1, 0, 0, 0, 2, 1, 0, 1, 2, 2],
    ![0, 0, 0, 1, 0, 0, 2, 2, 1, 0, 1, 2],
    ![0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 0, 1],
    ![0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 1, 0]]

/-- Verification of Table 7 (with the repaired $[8,4,4]$ extended Hamming lift for
$n = 8$): left self-dual MDS/AMDS codes over $E_2$ for $n \in \{2, 4, 8\}$. -/
theorem table7_E2_valid :
    (IsLeftSelfDual (epSpanMatrix (liftMatrix 2 e2LsdN2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2LsdN2) : Set (Fin 2 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2LsdN2))) ∧
    (IsLeftSelfDual (epSpanMatrix (liftMatrix 2 e2LsdN4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2LsdN4) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2LsdN4))) ∧
    (IsLeftSelfDual (epSpanMatrix (liftMatrix 2 e2LsdN8Repaired)) ∧
      Set.hammingMinDist
        (epSpanMatrix (liftMatrix 2 e2LsdN8Repaired) : Set (Fin 8 → Ep 2)) = 4 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2LsdN8Repaired))) := by
  have h2 := verify_free_leftSelfDual_mds_or_amds (d := 2) e2LsdN2 rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0
      simp only [Finset.sum_apply, Fin.sum_univ_one, Fin.isValue, Pi.smul_apply,
        Matrix.row_apply, e2LsdN2, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
        mul_one, Pi.zero_apply] at h0
      fin_cases i; exact h0)
    (by decide) ⟨![1], by decide⟩
  have h4 := verify_free_leftSelfDual_mds_or_amds (d := 2) e2LsdN4 rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0
      have h2' := congrFun hg 2
      fin_cases i
      · simpa [e2LsdN4] using h0
      · simpa [e2LsdN4] using h2')
    (by decide) ⟨![1, 0], by decide⟩
  have h8 := verify_free_leftSelfDual_mds_or_amds (d := 4) e2LsdN8Repaired rfl (by decide)
    (linearIndependent_row_of_mul_eq_one e2LsdN8Repaired
      (Matrix.of ![
        ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
        ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]) (by decide))
    (by decide) ⟨![1, 0, 0, 0], by decide⟩
  exact ⟨⟨h2.1, h2.2.1, h2.2.2.1 rfl⟩, ⟨h4.1, h4.2.1, h4.2.2.2 rfl⟩,
    ⟨h8.1, h8.2.1, h8.2.2.2 rfl⟩⟩

private def e3_lsd_n12_P : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  Matrix.of fun i j ↦ e3LsdN12 i ⟨j.1 + 6, by omega⟩

private lemma e3_lsd_n12_check12 : ∀ (j₁ j₂ : Fin 6) (d₂ : ZMod 3),
    (Finset.univ.filter fun col : Fin 12 ↦
      Matrix.vecMul (fun i ↦
        (if i = j₁ then (1 : ZMod 3) else 0) +
        (if i = j₂ ∧ i ≠ j₁ then d₂ else 0)) e3LsdN12 col ≠ 0).card ≠ 3 := by
  decide

private lemma e3_lsd_n12_weight_ge_six (a : Fin 6 → ZMod 3)
    (ha : Matrix.vecMul a e3LsdN12 ≠ 0) :
    6 ≤ hammingNorm (Matrix.vecMul a e3LsdN12) := by
  classical
  have ha_ne : a ≠ 0 := by
    intro h0; subst h0; exact ha (Matrix.zero_vecMul _)
  have horth : e3LsdN12 * e3LsdN12ᵀ = 0 := by decide
  have hall_sq : ∀ x : Fin 12 → ZMod 3,
      (x ∈ e3LsdN12.generatedBy) → ∑ j : Fin 12, x j * x j = 0 := by
    intro x hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨b, rfl⟩
    change (Matrix.vecMul b e3LsdN12) ⬝ᵥ (Matrix.vecMul b e3LsdN12) = 0
    rw [dotProduct_vecMul_vecMul e3LsdN12 b b, horth, Matrix.vecMul_zero, zero_dotProduct]
  have hmod3 : ((hammingNorm (Matrix.vecMul a e3LsdN12) : ℕ) : ZMod 3) = 0 := by
    have hsq1 : ∀ z : ZMod 3, z ≠ 0 → z * z = 1 := by decide
    have hsum := hall_sq (Matrix.vecMul a e3LsdN12)
      (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
    rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    have hsub :
        (∑ _j ∈ Finset.univ.filter (fun j : Fin 12 ↦ Matrix.vecMul a e3LsdN12 j ≠ 0),
          (1 : ZMod 3)) =
        ∑ j : Fin 12, Matrix.vecMul a e3LsdN12 j * Matrix.vecMul a e3LsdN12 j := by
      have h1 :
          (∑ _j ∈ Finset.univ.filter (fun j : Fin 12 ↦ Matrix.vecMul a e3LsdN12 j ≠ 0),
            (1 : ZMod 3)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin 12 ↦ Matrix.vecMul a e3LsdN12 j ≠ 0),
            Matrix.vecMul a e3LsdN12 j * Matrix.vecMul a e3LsdN12 j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact (hsq1 _ (Finset.mem_filter.mp hj).2).symm
      rw [h1]
      exact Finset.sum_filter_of_ne fun j _ hnz h0 ↦ hnz (by simp [h0])
    rw [hsub]
    exact hsum
  have h3dvd : 3 ∣ hammingNorm (Matrix.vecMul a e3LsdN12) :=
    (ZMod.natCast_eq_zero_iff _ 3).mp hmod3
  have hwt_pos : 0 < hammingNorm (Matrix.vecMul a e3LsdN12) := by
    rw [hammingNorm, Finset.card_pos]
    by_contra hemp
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
      Finset.mem_univ, not_not, forall_true_left] at hemp
    exact ha (funext hemp)
  have hfirst6 : ∀ i : Fin 6, Matrix.vecMul a e3LsdN12 ⟨i.1, by omega⟩ = a i := by
    intro i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, e3LsdN12, Fin.sum_univ_six]
  have hPPt : e3_lsd_n12_P * e3_lsd_n12_Pᵀ =
      (2 : ZMod 3) • (1 : Matrix (Fin 6) (Fin 6) (ZMod 3)) := by decide
  have hlast6_nz : ∃ j : Fin 6, Matrix.vecMul a e3LsdN12 ⟨j.1 + 6, by omega⟩ ≠ 0 := by
    by_contra h0
    push Not at h0
    have hvecP : Matrix.vecMul a e3_lsd_n12_P = 0 := by
      funext j
      simpa [e3_lsd_n12_P, Matrix.vecMul, dotProduct] using h0 j
    have hmul : Matrix.vecMul (Matrix.vecMul a e3_lsd_n12_P) e3_lsd_n12_Pᵀ = 0 := by
      rw [hvecP, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, hPPt] at hmul
    have h2a : (2 : ZMod 3) • a = 0 := by
      simpa [Matrix.vecMul_smul, Matrix.vecMul_one] using hmul
    have ha0 : a = 0 := by
      have h22 : ((2 : ZMod 3) * (2 : ZMod 3)) • a = 0 := by
        rw [mul_smul, h2a, smul_zero]
      have h1 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      rwa [h1, one_smul] at h22
    exact ha_ne ha0
  have hne3 : hammingNorm (Matrix.vecMul a e3LsdN12) ≠ 3 := by
    intro h3
    rcases hlast6_nz with ⟨j_last, hj_last⟩
    let j0 : Fin 12 := ⟨j_last.1 + 6, by omega⟩
    let img6 : Finset (Fin 12) := (Finset.univ.filter fun i : Fin 6 ↦ a i ≠ 0).image
      (fun i : Fin 6 ↦ (⟨i.1, by omega⟩ : Fin 12))
    have hinj : Function.Injective (fun i : Fin 6 ↦ (⟨i.1, by omega⟩ : Fin 12)) := by
      intro i₁ i₂ h; ext1; exact Fin.mk.inj h
    have hj0_not : j0 ∉ img6 := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      have hlt : i.1 = j_last.1 + 6 := congrArg Fin.val hi
      omega
    have hsub_all : insert j0 img6 ⊆
        Finset.univ.filter fun j : Fin 12 ↦ Matrix.vecMul a e3LsdN12 j ≠ 0 := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj_img
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_last⟩
      · rcases Finset.mem_image.mp hj_img with ⟨i, hi, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hfirst6 i]
        exact (Finset.mem_filter.mp hi).2
    have hcard_a : (Finset.univ.filter fun i : Fin 6 ↦ a i ≠ 0).card ≤ 2 := by
      have hle := Finset.card_le_card hsub_all
      rw [Finset.card_insert_of_notMem hj0_not, Finset.card_image_of_injective _ hinj] at hle
      have hnorm : hammingNorm (Matrix.vecMul a e3LsdN12) =
          (Finset.univ.filter fun j : Fin 12 ↦ Matrix.vecMul a e3LsdN12 j ≠ 0).card := rfl
      omega
    let S := Finset.univ.filter fun i : Fin 6 ↦ a i ≠ 0
    have hex2 : ∃ i₁ i₂ : Fin 6, S ⊆ {i₁, i₂} := by
      rcases S.eq_empty_or_nonempty with h0 | hne
      · exact ⟨0, 0, by rw [h0]; exact Finset.empty_subset _⟩
      · obtain ⟨i₁, hi₁⟩ := hne
        rcases (S.erase i₁).eq_empty_or_nonempty with h1 | hne1
        · refine ⟨i₁, i₁, fun x hx ↦ ?_⟩
          by_contra hx1
          have hxne : x ≠ i₁ := fun h ↦ hx1 (by simp [h])
          have hxm : x ∈ S.erase i₁ := Finset.mem_erase.mpr ⟨hxne, hx⟩
          rw [h1] at hxm
          exact Finset.notMem_empty x hxm
        · obtain ⟨i₂, hi₂⟩ := hne1
          have hsub2 : {i₁, i₂} ⊆ S := by
            intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hi₁
            · exact Finset.mem_of_mem_erase hi₂
          have hi₁₂ : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂).1.symm
          have hSeq : {i₁, i₂} = S :=
            Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hi₁₂]; exact hcard_a)
          exact ⟨i₁, i₂, hSeq.symm.subset⟩
    rcases hex2 with ⟨i₁, i₂, hsub⟩
    have hscale_wt : ∀ (u : Fin 6 → ZMod 3) (c : ZMod 3), c ≠ 0 →
        hammingNorm (Matrix.vecMul (c • u) e3LsdN12) =
          hammingNorm (Matrix.vecMul u e3LsdN12) := by
      intro u c hc
      rw [Matrix.smul_vecMul]
      simp only [hammingNorm]
      refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
          smul_eq_mul, mul_ne_zero_iff] at hj ⊢
        exact hj.2
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
          smul_eq_mul, mul_ne_zero_iff] at hj ⊢
        exact ⟨j, ⟨hc, hj⟩, rfl⟩
    rcases S.eq_empty_or_nonempty with hemp | hne_S
    · have : ∀ i, a i = 0 := fun i ↦ by
        by_contra h
        have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hemp] at hm
        exact Finset.notMem_empty i hm
      exact ha_ne (funext this)
    · have hex_nz : (a i₁ ≠ 0) ∨ (a i₂ ≠ 0) := by
        obtain ⟨k, hk⟩ := hne_S
        have hk0 : a k ≠ 0 := (Finset.mem_filter.mp hk).2
        have hk12 : k = i₁ ∨ k = i₂ := by
          have := hsub hk
          rwa [Finset.mem_insert, Finset.mem_singleton] at this
        rcases hk12 with rfl | rfl
        · left; exact hk0
        · right; exact hk0
      have hpair : ∃ k₁ k₂ : Fin 6, a k₁ ≠ 0 ∧ S ⊆ {k₁, k₂} := by
        rcases hex_nz with h1 | h2
        · exact ⟨i₁, i₂, h1, hsub⟩
        · refine ⟨i₂, i₁, h2, fun x hx ↦ ?_⟩
          have hmem := hsub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          exact hmem.symm
      rcases hpair with ⟨k₁, k₂, hk₁, hsub'⟩
      let c_inv := (a k₁)⁻¹
      have hc_inv : c_inv ≠ 0 := inv_ne_zero hk₁
      have ha_form : c_inv • a = fun i ↦
          (if i = k₁ then (1 : ZMod 3) else 0) +
          (if i = k₂ ∧ i ≠ k₁ then c_inv * a k₂ else 0) := by
        funext i
        by_cases h1 : i = k₁
        · subst h1; simp [c_inv, inv_mul_cancel₀ hk₁]
        · by_cases h2 : i = k₂
          · subst h2; simp [h1, smul_eq_mul]
          · have hnot : i ∉ S := fun hm ↦ by
              have := hsub' hm; simp [h1, h2] at this
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [h1, h2, hnot, smul_eq_mul]
      have h3' := (hscale_wt a c_inv hc_inv).trans h3
      rw [ha_form] at h3'
      exact e3_lsd_n12_check12 k₁ k₂ (c_inv * a k₂) h3'
  rcases h3dvd with ⟨k, hk⟩
  omega

private lemma e3_lsd_n4_row_li : LinearIndependent (ZMod 3) e3LsdN4.row :=
  linearIndependent_row_of_mul_eq_one e3LsdN4
    (Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]) (by decide)

private lemma e3_lsd_n12_row_li : LinearIndependent (ZMod 3) e3LsdN12.row :=
  linearIndependent_row_of_mul_eq_one e3LsdN12
    (Matrix.of ![
      ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]) (by decide)

/-- Verification of Table 8: left self-dual MDS/AMDS codes over $E_3$ for
$n \in \{4, 12\}$. -/
theorem table8_E3_valid :
    (IsLeftSelfDual (epSpanMatrix (liftMatrix 3 e3LsdN4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3LsdN4) : Set (Fin 4 → Ep 3)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3LsdN4))) ∧
    (IsLeftSelfDual (epSpanMatrix (liftMatrix 3 e3LsdN12)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3LsdN12) : Set (Fin 12 → Ep 3)) = 6 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 3 e3LsdN12))) := by
  have h4 := verify_free_leftSelfDual_mds_or_amds (d := 3) e3LsdN4 rfl (by decide)
    e3_lsd_n4_row_li (by decide) ⟨![1, 0], by decide⟩
  have h12 := verify_free_leftSelfDual_mds_or_amds (d := 6) e3LsdN12 rfl (by decide)
    e3_lsd_n12_row_li e3_lsd_n12_weight_ge_six ⟨![1, 0, 0, 0, 0, 0], by decide⟩
  exact ⟨⟨h4.1, h4.2.1, h4.2.2.1 rfl⟩, ⟨h12.1, h12.2.1, h12.2.2.2 rfl⟩⟩

end Tables7And8

section Tables9And10

/-- Table 9 ($n=4$ non-free code): generated by $r (1, 1, 1, 1)$ together with
$t (1, 0, 0, 1)$, $t (0, 1, 0, 1)$, and $t (0, 0, 1, 1)$ over $E_2$. -/
def e2SdN4Nonfree : EpCode 2 (Fin 4) :=
  let res : LinearCode (ZMod 2) (Fin 4) := (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).generatedBy
  let tor : LinearCode (ZMod 2) (Fin 4) :=
    (Matrix.of ![![(1 : ZMod 2), 1, 1, 1], ![1, 0, 0, 1], ![0, 1, 0, 1],
      ![0, 0, 1, 1]]).generatedBy
  ofResTor res tor (by
    intro x hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0, 0, 0], ?_⟩
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])

/-- Defining equation for `e2SdN4Nonfree`. -/
theorem e2_sd_n4_nonfree_eq :
    e2SdN4Nonfree =
      ofResTor
        ((Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).generatedBy)
        ((Matrix.of ![![(1 : ZMod 2), 1, 1, 1], ![1, 0, 0, 1], ![0, 1, 0, 1],
          ![0, 0, 1, 1]]).generatedBy)
        (by
          intro x hx
          rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
          refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0, 0, 0], ?_⟩
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]) := by
  rfl

/-- Residue code of `e2SdN4Nonfree`. -/
@[simp] theorem resCode_e2_sd_n4_nonfree :
    resCode e2SdN4Nonfree = (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).generatedBy := by
  rw [e2_sd_n4_nonfree_eq, resCode_ofResTor]

/-- Torsion code of `e2SdN4Nonfree`. -/
@[simp] theorem torCode_e2_sd_n4_nonfree :
    torCode e2SdN4Nonfree =
      (Matrix.of ![![(1 : ZMod 2), 1, 1, 1], ![1, 0, 0, 1], ![0, 1, 0, 1],
        ![0, 0, 1, 1]]).generatedBy := by
  rw [e2_sd_n4_nonfree_eq, torCode_ofResTor]

/-- Table 9 ($n = 2$ non-free code): printed generator matrix $t I_2$ over $E_2$. -/
def e2SdTI2Matrix : Matrix (Fin 2) (Fin 2) (Ep 2) :=
  Matrix.of ![![Ep.tEp 2, 0], ![0, Ep.tEp 2]]

/-- Defining equation for `e2SdTI2Matrix`. -/
theorem e2_sd_tI2_matrix_eq :
    e2SdTI2Matrix = Matrix.of ![![Ep.tEp 2, 0], ![0, Ep.tEp 2]] := by rfl

/-- Table 9 ($n = 4$ free code): generated by $r (1, 0, 1, 0)$ and $r (0, 1, 0, 1)$ over $E_2$. -/
def e2SdN4Free : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]

/-- Table 9 ($n = 4$ non-free code): printed $4 \times 4$ generator matrix over $E_2$. -/
def e2SdN4NonfreeMatrix : Matrix (Fin 4) (Fin 4) (Ep 2) :=
  Matrix.of ![
    ![Ep.tEp 2, 0, 0, Ep.tEp 2],
    ![Ep.rEp 2, Ep.rEp 2, Ep.rEp 2, Ep.rEp 2],
    ![0, Ep.tEp 2, 0, Ep.tEp 2],
    ![0, 0, Ep.tEp 2, Ep.tEp 2]]

/-- Defining equation for `e2SdN4NonfreeMatrix`. -/
theorem e2_sd_n4_nonfree_matrix_eq :
    e2SdN4NonfreeMatrix = Matrix.of ![
      ![Ep.tEp 2, 0, 0, Ep.tEp 2],
      ![Ep.rEp 2, Ep.rEp 2, Ep.rEp 2, Ep.rEp 2],
      ![0, Ep.tEp 2, 0, Ep.tEp 2],
      ![0, 0, Ep.tEp 2, Ep.tEp 2]] := by rfl

/-- Table 10 ($n = 2$ non-free code): printed generator matrix $t I_2$ over $E_3$. -/
def e3SdTI2Matrix : Matrix (Fin 2) (Fin 2) (Ep 3) :=
  Matrix.of ![![Ep.tEp 3, 0], ![0, Ep.tEp 3]]

/-- Defining equation for `e3SdTI2Matrix`. -/
theorem e3_sd_tI2_matrix_eq :
    e3SdTI2Matrix = Matrix.of ![![Ep.tEp 3, 0], ![0, Ep.tEp 3]] := by rfl

/-- Table 10 ($n = 4$ free code): generated by $r (1, 0, 2, 2)$ and $r (0, 1, 2, 1)$ over
$E_3$. -/
def e3SdN4 : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of ![![1, 0, 2, 2], ![0, 1, 2, 1]]

/-- Monomial inequivalence of the two length-$2$ two-sided self-dual codes in Table 9. -/
theorem table9_E2_n2_inequiv :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix 2 e2LsdN2))
      (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) := by
  intro heq
  have h1 := (verify_free_twoSidedSelfDual_mds_or_amds (d := 2) e2LsdN2 rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0
      fin_cases i; simpa [e2LsdN2] using h0)
    (by decide) ⟨![1], by decide⟩).2.1
  have hrsd : IsRightSelfDual (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) :=
    (isRightSelfDual_iff_eq_tTop _).mpr rfl
  have h2 := (card_and_hammingMinDist_of_isRightSelfDual hrsd).2
  have hd := h1.symm.trans (heq.hammingMinDist_eq.trans h2)
  norm_num at hd

/-- Monomial inequivalence of the free and non-free length-$4$ two-sided self-dual codes in
Table 9. -/
theorem table9_E2_n4_inequiv :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix 2 e2SdN4Free)) e2SdN4Nonfree := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv]
  rintro ⟨u, e, hset⟩
  have hres_dim : Module.finrank (ZMod 2) (resCode e2SdN4Nonfree) = 1 := by
    rw [resCode_e2_sd_n4_nonfree]
    have hlin : LinearIndependent (ZMod 2) (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; simpa using congrFun hg 0
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
    rwa [Fintype.card_fin] at h
  have hcard_res_free :
      Nat.card (resCode (epSpanMatrix (liftMatrix 2 e2SdN4Free))) = 4 := by
    rw [resCode_epSpanMatrix_liftMatrix, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
    have hlin : LinearIndependent (ZMod 2) e2SdN4Free.row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i
        · simpa [e2SdN4Free] using congrFun hg 0
        · simpa [e2SdN4Free] using congrFun hg 1
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy e2SdN4Free) hlin).symm
    rw [Fintype.card_fin] at h
    rw [h]
    norm_num
  have hcard_res_nonfree : Nat.card (resCode e2SdN4Nonfree) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hres_dim]
    norm_num
  have hres_eq_card : Nat.card (resCode (epSpanMatrix (liftMatrix 2 e2SdN4Free))) =
      Nat.card (resCode e2SdN4Nonfree) := by
    have hu1 : ∀ i : Fin 4, u i = 1 := fun i ↦ Subsingleton.elim (u i) 1
    have hres_map : (resCode (epSpanMatrix (liftMatrix 2 e2SdN4Free)) :
          Set (Fin 4 → ZMod 2)) =
        TauCeti.monomialEquiv u e '' (resCode e2SdN4Nonfree : Set (Fin 4 → ZMod 2)) := by
      ext w
      simp only [SetLike.mem_coe, Set.mem_image, mem_resCode_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxim : x ∈ epMonomialAction u e '' (e2SdN4Nonfree : Set (Fin 4 → Ep 2)) :=
          hset ▸ hx
        rcases hxim with ⟨y, hy, rfl⟩
        refine ⟨fun i ↦ Ep.alpha 2 (y i), ⟨y, hy, rfl⟩, ?_⟩
        funext j
        simp [epMonomialAction_apply, hu1]
      · rintro ⟨v, ⟨y, hy, rfl⟩, rfl⟩
        have hx : epMonomialAction u e y ∈ epSpanMatrix (liftMatrix 2 e2SdN4Free) := by
          rw [← SetLike.mem_coe, hset]
          exact ⟨y, hy, rfl⟩
        refine ⟨epMonomialAction u e y, hx, ?_⟩
        funext j
        simp [epMonomialAction_apply, hu1]
    have hbij : Set.BijOn (TauCeti.monomialEquiv u e)
        (resCode e2SdN4Nonfree : Set (Fin 4 → ZMod 2))
        (resCode (epSpanMatrix (liftMatrix 2 e2SdN4Free)) : Set (Fin 4 → ZMod 2)) := by
      rw [hres_map]
      exact (TauCeti.monomialEquiv u e).injective.injOn.bijOn_image
    exact (Nat.card_congr hbij.equiv).symm
  omega

/-- Verification of Table 9: two-sided self-dual MDS/AMDS codes over $E_2$ for
$n \in \{2, 4\}$, including generator-matrix verification for the non-free codes and monomial
inequivalence at both $n = 2$ and $n = 4$. -/
theorem table9_E2_valid :
    (IsTwoSidedSelfDual (epSpanMatrix (liftMatrix 2 e2LsdN2)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 2 e2LsdN2) : Set (Fin 2 → Ep 2)) = 2 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 2 e2LsdN2))) ∧
    ((ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le).IsGeneratorMatrix e2SdTI2Matrix ∧
      IsTwoSidedSelfDual (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) ∧
      Set.hammingMinDist
        (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le)) ∧
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix 2 e2LsdN2))
      (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) ∧
    (IsTwoSidedSelfDual (epSpanMatrix (liftMatrix 2 e2SdN4Free)) ∧
      Set.hammingMinDist
        (epSpanMatrix (liftMatrix 2 e2SdN4Free) : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS (epSpanMatrix (liftMatrix 2 e2SdN4Free))) ∧
    (e2SdN4Nonfree.IsGeneratorMatrix e2SdN4NonfreeMatrix ∧
      IsTwoSidedSelfDual e2SdN4Nonfree ∧
      Set.hammingMinDist (e2SdN4Nonfree : Set (Fin 4 → Ep 2)) = 2 ∧
      IsEpAMDS e2SdN4Nonfree) ∧
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix 2 e2SdN4Free)) e2SdN4Nonfree := by
  have h2_1 := verify_free_twoSidedSelfDual_mds_or_amds (d := 2) e2LsdN2 rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have h0 := congrFun hg 0
      fin_cases i; simpa [e2LsdN2] using h0)
    (by decide) ⟨![1], by decide⟩
  have h2_2_gen :
      (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le).IsGeneratorMatrix
        e2SdTI2Matrix := by
    rw [e2_sd_tI2_matrix_eq]
    exact isGeneratorMatrix_tI2 2
  have h2_2 : IsTwoSidedSelfDual (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) ∧
      Set.hammingMinDist
        (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le : Set (Fin 2 → Ep 2)) = 1 ∧
      IsEpAMDS (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le) := by
    let C : EpCode 2 (Fin 2) := ofResTor ⊥ ⊤ bot_le
    have hqsd : IsQuasiSelfDual C := by
      rw [isQuasiSelfDual_iff_resCode_torCode, resCode_ofResTor, torCode_ofResTor]
      exact ⟨Submodule.isSelfOrthogonal_bot, Submodule.euclideanDual_bot_eq_top.symm⟩
    have hsd : IsTwoSidedSelfDual C := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mp hqsd
    have hrsd : IsRightSelfDual C := (isRightSelfDual_iff_eq_tTop C).mpr rfl
    have hcard_dist := card_and_hammingMinDist_of_isRightSelfDual hrsd
    have hamds : IsEpAMDS C := (isEpAMDS_iff_card_eq_two_of_isRightSelfDual hrsd).mpr rfl
    exact ⟨hsd, hcard_dist.2, hamds⟩
  have h4_1 := verify_free_twoSidedSelfDual_mds_or_amds (d := 2) e2SdN4Free rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i
      · simpa [e2SdN4Free] using congrFun hg 0
      · simpa [e2SdN4Free] using congrFun hg 1)
    (by decide) ⟨![1, 0], by decide⟩
  have hres_eq := resCode_e2_sd_n4_nonfree
  have htor_eq := torCode_e2_sd_n4_nonfree
  have hrow_nf : ∀ k : Fin 4, e2SdN4NonfreeMatrix.row k ∈ e2SdN4Nonfree := by
    intro k
    rw [mem_iff_alpha_beta, hres_eq, htor_eq, e2_sd_n4_nonfree_matrix_eq]
    fin_cases k
    · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], ?_⟩⟩ <;>
        (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
    · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨![1], ?_⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩⟩ <;>
        (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct])
    · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1, 0], ?_⟩⟩ <;>
        (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
    · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 0, 1], ?_⟩⟩ <;>
        (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
  have h4_2_gen : e2SdN4Nonfree.IsGeneratorMatrix e2SdN4NonfreeMatrix := by
    refine isGeneratorMatrix_of_zmod_sum hrow_nf fun x hx ↦ ?_
    rcases (mem_iff_alpha_beta e2SdN4Nonfree x).mp hx with ⟨ha, hb⟩
    rw [hres_eq] at ha; rw [htor_eq] at hb
    rcases Matrix.mem_generatedBy_iff.mp ha with ⟨a, ha_eq⟩
    rcases Matrix.mem_generatedBy_iff.mp hb with ⟨b, hb_eq⟩
    refine ⟨![b 0 + b 1, a 0, b 0 + b 2, b 0 + b 3], ?_⟩
    funext j
    rw [Ep.tAdic_decomp (x j), ← congrFun ha_eq j, ← congrFun hb_eq j,
      e2_sd_n4_nonfree_matrix_eq]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.of_apply]
    fin_cases j
    · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using
        add_comm (a 0 • Ep.rEp 2) ((b 0 + b 1) • Ep.tEp 2)
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · have h3 : (3 : ZMod 2) = 1 := by decide
      have hcoeff : b 0 + b 1 + b 2 + b 3 =
          b 0 + b 1 + (b 0 + b 2) + (b 0 + b 3) := by
        calc b 0 + b 1 + b 2 + b 3
            = 3 * b 0 + b 1 + b 2 + b 3 := by rw [h3, one_mul]
          _ = b 0 + b 1 + (b 0 + b 2) + (b 0 + b 3) := by ring
      have hsep : a 0 • Ep.rEp 2 + (b 0 + b 1 + b 2 + b 3) • Ep.tEp 2 =
          (b 0 + b 1) • Ep.tEp 2 + a 0 • Ep.rEp 2 + (b 0 + b 2) • Ep.tEp 2 +
            (b 0 + b 3) • Ep.tEp 2 := by
        rw [hcoeff, add_smul, add_smul]
        abel
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using hsep
  have hres_dim : Module.finrank (ZMod 2) (resCode e2SdN4Nonfree) = 1 := by
    rw [hres_eq]
    have hlin : LinearIndependent (ZMod 2) (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; simpa using congrFun hg 0
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
    rwa [Fintype.card_fin] at h
  have htor_B : torCode e2SdN4Nonfree =
      (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]).generatedBy := by
    rw [htor_eq]
    apply le_antisymm
    · rw [Matrix.generatedBy_le_iff]
      intro r; fin_cases r
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![1, 1, 1], by decide⟩
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![1, 0, 0], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
    · rw [Matrix.generatedBy_le_iff]
      intro r; fin_cases r
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1, 0], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
      · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 0, 1], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
  have htor_dim : Module.finrank (ZMod 2) (torCode e2SdN4Nonfree) = 3 := by
    rw [htor_B]
    have hlin : LinearIndependent (ZMod 2)
        (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]).row :=
      linearIndependent_row_of_mul_eq_one
        (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]])
        (Matrix.of ![![(1 : ZMod 2), 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]) (by decide)
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
    rwa [Fintype.card_fin] at h
  have h4_2_sd : IsTwoSidedSelfDual e2SdN4Nonfree := by
    rw [← isQuasiSelfDual_iff_isTwoSidedSelfDual, isQuasiSelfDual_iff_resCode_torCode]
    refine ⟨?_, ?_⟩
    · rw [Submodule.isSelfOrthogonal_iff, hres_eq]
      intro x hx y hy
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      rcases Matrix.mem_generatedBy_iff.mp hy with ⟨b, rfl⟩
      have hMM : (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]) *
          (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]])ᵀ = 0 := by decide
      rw [dotProduct_vecMul_vecMul _ a b, hMM, Matrix.vecMul_zero, zero_dotProduct]
    · have hle : torCode e2SdN4Nonfree ≤ (resCode e2SdN4Nonfree).euclideanDual := by
        rw [htor_B, hres_eq, Matrix.generatedBy_le_iff]
        intro r
        rw [Submodule.mem_euclideanDual]
        intro x hx
        rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
        have hBM : (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]) *
            (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]])ᵀ = 0 := by decide
        have hdot0 : (Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]])) ⬝ᵥ
            (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]).row r =
            (Matrix.vecMul (Pi.single r 1)
              (Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]])) ⬝ᵥ
            (Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]])) := by
          rw [dotProduct_comm]
          congr 1
          funext j
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        rw [hdot0, dotProduct_vecMul_vecMul_right _ _ (Pi.single r 1) a, hBM,
          Matrix.vecMul_zero, zero_dotProduct]
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have hsum := Submodule.finrank_add_finrank_euclideanDual (resCode e2SdN4Nonfree)
      rw [hres_dim, Fintype.card_fin] at hsum
      omega
  have h4_2_dist : Set.hammingMinDist (e2SdN4Nonfree : Set (Fin 4 → Ep 2)) = 2 := by
    let w : Fin 4 → Ep 2 := ![Ep.tEp 2, 0, 0, Ep.tEp 2]
    have hw_mem : w ∈ e2SdN4Nonfree := by
      rw [mem_iff_alpha_beta, hres_eq, htor_B]
      refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, by
          ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct]⟩,
        Matrix.mem_generatedBy_iff.mpr ⟨![1, 0, 0], by
          ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩⟩
    have ht2_ne : Ep.tEp 2 ≠ 0 := by intro h; have := congrArg Ep.snd h; simp at this
    have hw_ne : w ≠ 0 := by intro h; exact ht2_ne (congrFun h 0)
    have hw_norm : hammingNorm w = 2 := by
      have hflt : (Finset.univ.filter fun i : Fin 4 ↦ w i ≠ 0) = {0, 3} := by
        ext i; fin_cases i <;> simp [w, ht2_ne]
      rw [hammingNorm, hflt]; decide
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm e2SdN4Nonfree.zero_mem hw_mem hw_ne).trans
        hw_norm.le
    · classical
      have hcarrier : (e2SdN4Nonfree.toZModSubmodule.toAddSubgroup : Set (Fin 4 → Ep 2)) =
          (e2SdN4Nonfree : Set (Fin 4 → Ep 2)) := Set.ext fun _ ↦ mem_toZModSubmodule
      rw [← hcarrier]
      refine (Set.le_hammingMinDist_iff_hammingNorm
        (E := e2SdN4Nonfree.toZModSubmodule.toAddSubgroup)
        (fun h ↦ by
          have h0 : w ∈ e2SdN4Nonfree.toZModSubmodule.toAddSubgroup :=
            mem_toZModSubmodule.mpr hw_mem
          rw [h, AddSubgroup.mem_bot] at h0
          exact hw_ne h0) (d := 2)).mpr ?_
      intro x hx hx0
      have hxC : x ∈ e2SdN4Nonfree := mem_toZModSubmodule.mp hx
      rcases (mem_iff_alpha_beta e2SdN4Nonfree x).mp hxC with ⟨ha, hb⟩
      rw [hres_eq] at ha; rw [htor_B] at hb
      rcases Matrix.mem_generatedBy_iff.mp ha with ⟨a, ha_eq⟩
      rcases Matrix.mem_generatedBy_iff.mp hb with ⟨b, hb_eq⟩
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
      by_cases ha0 : a 0 = 1
      · have hall : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ 0) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, iff_true]
          intro hj0
          have h1 := congrArg (Ep.alpha 2) hj0
          have h2 := congrFun ha_eq j
          have hax : Ep.alpha 2 (x j) = 1 := by
            rw [← h2]; fin_cases j <;> simp [Matrix.vecHead, ha0]
          rw [hax] at h1; simp at h1
        rw [hammingNorm, hall, Finset.card_univ, Fintype.card_fin]
        norm_num
      · have ha0' : a 0 = 0 := (hz2 (a 0)).resolve_right ha0
        have ha_zero : ∀ j : Fin 4, Ep.alpha 2 (x j) = 0 := by
          intro j; rw [← congrFun ha_eq j]; fin_cases j <;> simp [Matrix.vecHead, ha0']
        have hsum_zero : ∑ j : Fin 4, Ep.beta 2 (x j) = 0 := by
          rw [Fin.sum_univ_four, ← congrFun hb_eq 0, ← congrFun hb_eq 1,
            ← congrFun hb_eq 2, ← congrFun hb_eq 3]
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h2 : (2 : ZMod 2) = 0 := by decide
          calc (b 0 * 1 + b 1 * 0 + b 2 * 0) + (b 0 * 0 + b 1 * 1 + b 2 * 0) +
              (b 0 * 0 + b 1 * 0 + b 2 * 1) + (b 0 * 1 + b 1 * 1 + b 2 * 1)
              = b 0 * 2 + b 1 * 2 + b 2 * 2 := by ring
            _ = 0 := by rw [h2]; simp
        have hcard_ge : ∃ i j : Fin 4, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 := by
          by_contra hno
          push Not at hno
          have hx_sub : ∀ i j : Fin 4, x i ≠ 0 → x j ≠ 0 → i = j := by
            intro i j hi hj; by_contra hij; exact hj (hno i j hij hi)
          have huniq : ∀ i : Fin 4, x i ≠ 0 → ∀ j : Fin 4, j ≠ i → x j = 0 := by
            intro i hi j hji; by_contra hj; exact hji (hx_sub j i hj hi)
          apply hx0
          funext i
          by_cases hi : x i = 0
          · exact hi
          · exfalso
            have hbi0 : Ep.beta 2 (x i) = 0 := by
              rw [← hsum_zero]
              symm
              refine Finset.sum_eq_single i ?_ (fun hm ↦ False.elim (hm (Finset.mem_univ i)))
              intro j _ hji
              rw [huniq i hi j hji]; simp
            apply hi
            rw [Ep.tAdic_decomp (x i), ha_zero i, hbi0]; simp
        rcases hcard_ge with ⟨i, j, hij, hi, hj⟩
        have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hk with rfl | rfl <;> assumption
        calc 2 = ({i, j} : Finset (Fin 4)).card := (Finset.card_pair hij).symm
          _ ≤ hammingNorm x := Finset.card_le_card hsub
  have h4_2_amds : IsEpAMDS e2SdN4Nonfree := by
    rw [isEpAMDS_iff]
    refine ⟨?_, ?_⟩
    · intro hbot
      have hcard1 : Nat.card e2SdN4Nonfree = 1 := by
        have hsub : Subsingleton e2SdN4Nonfree := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
          rw [hbot, mem_bot] at hx hy; exact Subtype.ext (hx.trans hy.symm)⟩
        exact @Nat.card_unique e2SdN4Nonfree ⟨⟨0, e2SdN4Nonfree.zero_mem⟩⟩ hsub
      rw [natCard_eq_pow, hres_dim, htor_dim] at hcard1
      norm_num at hcard1
    · rw [natCard_eq_pow, Ep.card_eq, h4_2_dist, hres_dim, htor_dim, Fintype.card_fin]
      norm_num
  exact ⟨⟨h2_1.1, h2_1.2.1, h2_1.2.2.1 rfl⟩, ⟨h2_2_gen, h2_2.1, h2_2.2.1, h2_2.2.2⟩,
    table9_E2_n2_inequiv, ⟨h4_1.1, h4_1.2.1, h4_1.2.2.2 rfl⟩,
    ⟨h4_2_gen, h4_2_sd, h4_2_dist, h4_2_amds⟩, table9_E2_n4_inequiv⟩

/-- Verification of Table 10: two-sided self-dual MDS/AMDS codes over $E_3$ for
$n \in \{2, 4\}$, including generator-matrix verification for the non-free $n = 2$ code. -/
theorem table10_E3_valid :
    ((ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le).IsGeneratorMatrix e3SdTI2Matrix ∧
      IsTwoSidedSelfDual (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le) ∧
      Set.hammingMinDist
        (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le : Set (Fin 2 → Ep 3)) = 1 ∧
      IsEpAMDS (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le)) ∧
    (IsTwoSidedSelfDual (epSpanMatrix (liftMatrix 3 e3SdN4)) ∧
      Set.hammingMinDist (epSpanMatrix (liftMatrix 3 e3SdN4) : Set (Fin 4 → Ep 3)) = 3 ∧
      IsEpMDS (epSpanMatrix (liftMatrix 3 e3SdN4))) := by
  have h2_gen :
      (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le).IsGeneratorMatrix
        e3SdTI2Matrix := by
    rw [e3_sd_tI2_matrix_eq]
    exact isGeneratorMatrix_tI2 3
  have h2 : IsTwoSidedSelfDual (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le) ∧
      Set.hammingMinDist
        (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le : Set (Fin 2 → Ep 3)) = 1 ∧
      IsEpAMDS (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le) := by
    let C : EpCode 3 (Fin 2) := ofResTor ⊥ ⊤ bot_le
    have hqsd : IsQuasiSelfDual C := by
      rw [isQuasiSelfDual_iff_resCode_torCode, resCode_ofResTor, torCode_ofResTor]
      exact ⟨Submodule.isSelfOrthogonal_bot, Submodule.euclideanDual_bot_eq_top.symm⟩
    have hsd : IsTwoSidedSelfDual C := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mp hqsd
    have hrsd : IsRightSelfDual C := (isRightSelfDual_iff_eq_tTop C).mpr rfl
    have hcard_dist := card_and_hammingMinDist_of_isRightSelfDual hrsd
    have hamds : IsEpAMDS C := (isEpAMDS_iff_card_eq_two_of_isRightSelfDual hrsd).mpr rfl
    exact ⟨hsd, hcard_dist.2, hamds⟩
  have h4 := verify_free_twoSidedSelfDual_mds_or_amds (d := 3) e3SdN4 rfl (by decide)
    (Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i
      · simpa [e3SdN4] using congrFun hg 0
      · simpa [e3SdN4] using congrFun hg 1)
    (by decide) ⟨![1, 0], by decide⟩
  exact ⟨⟨h2_gen, h2.1, h2.2.1, h2.2.2⟩, ⟨h4.1, h4.2.1, h4.2.2.1 rfl⟩⟩

end Tables9And10

section Tables7To10Exhaustiveness

/-- Disjunction of all Table 7 representatives up to $E_2$-monomial equivalence for length `n`. -/
def IsTable7Representative (n : ℕ) (C : EpCode 2 (Fin n)) : Prop :=
  match n with
  | 2 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2LsdN2))
  | 4 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2LsdN4))
  | 8 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2LsdN8Repaired))
  | _ => False

/-- Exhaustiveness of Table 7: every MDS or AMDS left self-dual code over $E_2$ of length
$1 \le n \le 12$ is monomial equivalent over $E_2$ to one of the three listed codes ($n = 2, 4, 8$).
-/
theorem table7_E2_exhaustive {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12)
    (C : EpCode 2 (Fin n)) (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsTable7Representative n C := by
  have hfree : IsFreeEpCode C := hSD.isFreeEpCode
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  obtain ⟨hk1, h2k, hkd⟩ := resCode_leftSD_bounds hSD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 h2k hkd
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hk1' : k = 1 := by omega
    subst hk1'
    obtain ⟨A, hmeq, hgram, _⟩ :=
      exists_sdSys_of_isSelfDual (p := 2) (k := 1) (dmin := 1) (Or.inl rfl) (D := resCode C)
        hk hres_sd hkd
    have hA_eq : A = Matrix.of ![![A 0 0]] := by
      ext i j; fin_cases i; fin_cases j; rfl
    have hck : ∀ a : ZMod 2,
        sdSys (Matrix.of ![![a]]) * (sdSys (Matrix.of ![![a]]))ᵀ = 0 → a = 1 := by decide
    have hA := hck (A 0 0) (hA_eq ▸ hgram)
    refine epMonomialEquiv_of_isFree_resCode hfree e2LsdN2 (hmeq.trans ?_)
    have hlin2 : LinearIndependent (ZMod 2) e2LsdN2.row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i; simpa [e2LsdN2] using congrFun hg 0
    have hdim2 : Module.finrank (ZMod 2) e2LsdN2.generatedBy = 1 := by
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy e2LsdN2) hlin2).symm
      simpa [Fintype.card_fin] using h
    rw [hA_eq, hA]
    exact sdSys_perm_equiv _ e2LsdN2 hdim2 (fun _ ↦ true) id id (fun _ ↦ rfl) (fun _ ↦ rfl)
      1 (by decide)
  · omega
  · have hk2 : k = 2 := by omega
    subst hk2
    obtain ⟨A, hmeq, hgram, _⟩ :=
      exists_sdSys_of_isSelfDual (p := 2) (k := 2) (dmin := 2) (Or.inl rfl) (D := resCode C)
        hk hres_sd hkd
    have hlin4 : LinearIndependent (ZMod 2) e2LsdN4.row :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i
        · simpa [e2LsdN4] using congrFun hg 0
        · simpa [e2LsdN4] using congrFun hg 2
    have hdim4 : Module.finrank (ZMod 2) e2LsdN4.generatedBy = 2 := by
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy e2LsdN4) hlin4).symm
      simpa [Fintype.card_fin] using h
    have hA_eq : A = Matrix.of ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hck : ∀ a00 a01 a10 a11 : ZMod 2,
        sdSys (Matrix.of ![![a00, a01], ![a10, a11]]) *
          (sdSys (Matrix.of ![![a00, a01], ![a10, a11]]))ᵀ = 0 →
        (a00 = 1 ∧ a01 = 0 ∧ a10 = 0 ∧ a11 = 1) ∨
        (a00 = 0 ∧ a01 = 1 ∧ a10 = 1 ∧ a11 = 0) := by decide
    rcases hck _ _ _ _ (hA_eq ▸ hgram) with ⟨h00, h01, h10, h11⟩ | ⟨h00, h01, h10, h11⟩
    · refine epMonomialEquiv_of_isFree_resCode hfree e2LsdN4 (hmeq.trans ?_)
      rw [hA_eq, h00, h01, h10, h11]
      exact sdSys_perm_equiv _ e2LsdN4 hdim4 (fun _ ↦ true)
        ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide) 1 (by decide)
    · refine epMonomialEquiv_of_isFree_resCode hfree e2LsdN4 (hmeq.trans ?_)
      rw [hA_eq, h00, h01, h10, h11]
      exact sdSys_perm_equiv _ e2LsdN4 hdim4 (fun _ ↦ true)
        ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide) 1 (by decide)
  · omega
  · have hk3 : k = 3 := by omega
    subst hk3
    obtain ⟨A, _, hgram, hmin⟩ :=
      exists_sdSys_of_isSelfDual (p := 2) (k := 3) (dmin := 3) (Or.inl rfl) (D := resCode C)
        hk hres_sd hkd
    have hwt : ∀ i : Fin 3, hammingNorm (A.row i) = 3 := fun i ↦ by
      have hge := hmin (fun x ↦ if x = i then (1 : ZMod 2) else 0)
        (fun h0 ↦ one_ne_zero (by simpa only [Pi.zero_apply, ↓reduceIte] using congrFun h0 i))
      have hveq : Matrix.vecMul (fun x ↦ if x = i then (1 : ZMod 2) else 0) (sdSys A) =
          (sdSys A).row i := by
        funext j; simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.row_apply]
      rw [hveq, sdSys_row_hammingNorm] at hge
      have heven := two_dvd_hammingNorm_of_dot_zero_zmod2 _ (sdSys_gram_dot A hgram i i)
      rw [sdSys_row_hammingNorm] at heven
      have hle : hammingNorm (A.row i) ≤ 3 := by
        simpa [hammingNorm, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun c : Fin 3 ↦ A.row i c ≠ 0)
      omega
    have hall1 : ∀ i c : Fin 3, A i c = 1 := fun i c ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ A.row i j ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hammingNorm, Fintype.card_fin] using hwt i)
      have hm : c ∈ Finset.univ.filter fun j : Fin 3 ↦ A.row i j ≠ 0 := by
        rw [hfilt]; exact Finset.mem_univ c
      have hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact hz2 _ (Finset.mem_filter.mp hm).2
    have hdot := sdSys_gram_dot A hgram 0 1
    have hsum : (sdSys A).row 0 ⬝ᵥ (sdSys A).row 1 = 1 := by
      have hrow0 : (sdSys A).row 0 = ![1, 0, 0, 1, 1, 1] := by
        funext j; fin_cases j <;> simp [Matrix.row_apply, sdSys_apply, hall1]
      have hrow1 : (sdSys A).row 1 = ![0, 1, 0, 1, 1, 1] := by
        funext j; fin_cases j <;> simp [Matrix.row_apply, sdSys_apply, hall1]
      rw [hrow0, hrow1]; decide
    rw [hdot] at hsum; exact absurd hsum zero_ne_one
  · omega
  · have hlin8 : LinearIndependent (ZMod 2) e2LsdN8Repaired.row :=
      linearIndependent_row_of_mul_eq_one e2LsdN8Repaired
        (Matrix.of ![
          ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]) (by decide)
    have hdim8 : Module.finrank (ZMod 2) e2LsdN8Repaired.generatedBy = 4 := by
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy e2LsdN8Repaired) hlin8).symm
      simpa [Fintype.card_fin] using h
    exact table7_E2_n8_aux e2LsdN8Repaired hdim8
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) hSD hclass
  · omega
  · have hk5 : k = 5 := by omega
    subst hk5
    obtain ⟨A, _, hgram, hmin⟩ :=
      exists_sdSys_of_isSelfDual (p := 2) (k := 5) (dmin := 5) (Or.inl rfl) (D := resCode C)
        hk hres_sd hkd
    have hwt : ∀ i : Fin 5, hammingNorm (A.row i) = 5 := fun i ↦ by
      have hge := hmin (fun x ↦ if x = i then (1 : ZMod 2) else 0)
        (fun h0 ↦ one_ne_zero (by simpa only [Pi.zero_apply, ↓reduceIte] using congrFun h0 i))
      have hveq : Matrix.vecMul (fun x ↦ if x = i then (1 : ZMod 2) else 0) (sdSys A) =
          (sdSys A).row i := by
        funext j; simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.row_apply]
      rw [hveq, sdSys_row_hammingNorm] at hge
      have heven := two_dvd_hammingNorm_of_dot_zero_zmod2 _ (sdSys_gram_dot A hgram i i)
      rw [sdSys_row_hammingNorm] at heven
      have hle : hammingNorm (A.row i) ≤ 5 := by
        simpa [hammingNorm, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun c : Fin 5 ↦ A.row i c ≠ 0)
      omega
    have hall1 : ∀ i c : Fin 5, A i c = 1 := fun i c ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin 5 ↦ A.row i j ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hammingNorm, Fintype.card_fin] using hwt i)
      have hm : c ∈ Finset.univ.filter fun j : Fin 5 ↦ A.row i j ≠ 0 := by
        rw [hfilt]; exact Finset.mem_univ c
      have hz2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact hz2 _ (Finset.mem_filter.mp hm).2
    have hdot := sdSys_gram_dot A hgram 0 1
    have hsum : (sdSys A).row 0 ⬝ᵥ (sdSys A).row 1 = 1 := by
      have hrow0 : (sdSys A).row 0 = ![1, 0, 0, 0, 0, 1, 1, 1, 1, 1] := by
        funext j; fin_cases j <;> simp [Matrix.row_apply, sdSys_apply, hall1]
      have hrow1 : (sdSys A).row 1 = ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1] := by
        funext j; fin_cases j <;> simp [Matrix.row_apply, sdSys_apply, hall1]
      rw [hrow0, hrow1]; decide
    rw [hdot] at hsum; exact absurd hsum zero_ne_one
  · omega
  · exact table7_E2_n12_impossible hSD hclass

/-- Disjunction of all Table 8 representatives up to $E_3$-monomial equivalence for length `n`. -/
def IsTable8Representative (n : ℕ) (C : EpCode 3 (Fin n)) : Prop :=
  match n with
  | 4 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 3 e3LsdN4))
  | 12 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 3 e3LsdN12))
  | _ => False

/-- Exhaustiveness of Table 8: every MDS or AMDS left self-dual code over $E_3$ of length
$1 \le n \le 12$ is monomial equivalent over $E_3$ to one of the two listed codes ($n = 4, 12$). -/
theorem table8_E3_exhaustive {n : ℕ} (hn1 : 1 ≤ n) (hn12 : n ≤ 12)
    (C : EpCode 3 (Fin n)) (hSD : IsLeftSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsTable8Representative n C := by
  have hfree : IsFreeEpCode C := hSD.isFreeEpCode
  have hres_sd : (resCode C).IsSelfDual :=
    ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2
  obtain ⟨hk1, h2k, hkd⟩ := resCode_leftSD_bounds hSD hclass
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 3) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at hk1 h2k hkd
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hk1' : k = 1 := by omega
    subst hk1'
    obtain ⟨A, _, hgram, _⟩ :=
      exists_sdSys_of_isSelfDual (p := 3) (k := 1) (dmin := 1) (Or.inr rfl) (D := resCode C)
        hk hres_sd hkd
    exact det_selfDual_right_odd_impossible (by decide) A hgram
  · omega
  · have hk2 : k = 2 := by omega
    subst hk2
    obtain ⟨A, hmeq, hgram, hmin⟩ :=
      exists_sdSys_of_isSelfDual (p := 3) (k := 2) (dmin := 2) (Or.inr rfl) (D := resCode C)
        hk hres_sd hkd
    have hwt : ∀ i : Fin 2, hammingNorm (A.row i) = 2 := fun i ↦ by
      have hge := hmin (fun x ↦ if x = i then (1 : ZMod 3) else 0)
        (fun h0 ↦ one_ne_zero (by simpa only [Pi.zero_apply, ↓reduceIte] using congrFun h0 i))
      have hveq : Matrix.vecMul (fun x ↦ if x = i then (1 : ZMod 3) else 0) (sdSys A) =
          (sdSys A).row i := by
        funext j; simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.row_apply]
      rw [hveq, sdSys_row_hammingNorm] at hge
      have h3dvd := three_dvd_hammingNorm_of_dot_zero_zmod3 _ (sdSys_gram_dot A hgram i i)
      rw [sdSys_row_hammingNorm] at h3dvd
      have hle : hammingNorm (A.row i) ≤ 2 := by
        simpa [hammingNorm, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun c : Fin 2 ↦ A.row i c ≠ 0)
      omega
    have hnz : ∀ i c : Fin 2, A i c ≠ 0 := fun i c ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ A.row i j ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hammingNorm, Fintype.card_fin] using hwt i)
      have hm : c ∈ Finset.univ.filter fun j : Fin 2 ↦ A.row i j ≠ 0 := by
        rw [hfilt]; exact Finset.mem_univ c
      exact (Finset.mem_filter.mp hm).2
    have hdim4 : Module.finrank (ZMod 3) e3LsdN4.generatedBy = 2 := by
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy e3LsdN4) e3_lsd_n4_row_li).symm
      simpa [Fintype.card_fin] using h
    have hdot01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) ↦ M 0 1)
        (sdSys_right_mul_transpose A hgram)
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h0
    have ha_cases : ∀ a00 a01 a10 a11 : ZMod 3,
        a00 ≠ 0 → a01 ≠ 0 → a10 ≠ 0 → a11 ≠ 0 → a00 * a10 + a01 * a11 = 0 →
        ∀ i : Fin 2, ∀ j : Fin 4,
          (if (![true, a00 * a10 == 1, a00 == 1, a01 == 1] : Fin 4 → Bool) j
            then (1 : ZMod 3) else -1) *
            sdSys (Matrix.of ![![a00, a01], ![a10, a11]]) i j =
          ∑ r, (Matrix.of ![![1, 0], ![0, if a00 * a10 == 1 then (1 : ZMod 3) else 2]]) i r *
            e3LsdN4 r j := by decide
    have hA_eq : A = Matrix.of ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine epMonomialEquiv_of_isFree_resCode hfree e3LsdN4 (hmeq.trans ?_)
    refine sdSys_perm_equiv A e3LsdN4 hdim4
      ![true, A 0 0 * A 1 0 == 1, A 0 0 == 1, A 0 1 == 1]
      id id (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Matrix.of ![![1, 0], ![0, if A 0 0 * A 1 0 == 1 then (1 : ZMod 3) else 2]]) ?_
    intro i j; rw [hA_eq]
    exact ha_cases (A 0 0) (A 0 1) (A 1 0) (A 1 1)
      (hnz 0 0) (hnz 0 1) (hnz 1 0) (hnz 1 1) hdot01 i j
  · omega
  · have hk3 : k = 3 := by omega
    subst hk3
    obtain ⟨A, _, hgram, _⟩ :=
      exists_sdSys_of_isSelfDual (p := 3) (k := 3) (dmin := 3) (Or.inr rfl) (D := resCode C)
        hk hres_sd hkd
    exact det_selfDual_right_odd_impossible (by decide) A hgram
  · omega
  · have hk4 : k = 4 := by omega
    subst hk4
    obtain ⟨A, _, hgram, hmin⟩ :=
      exists_sdSys_of_isSelfDual (p := 3) (k := 4) (dmin := 4) (Or.inr rfl) (D := resCode C)
        hk hres_sd hkd
    have hge := hmin (fun x ↦ if x = 0 then (1 : ZMod 3) else 0)
      (fun h0 ↦ one_ne_zero (by simpa only [Pi.zero_apply, ↓reduceIte] using congrFun h0 0))
    have hveq : Matrix.vecMul (fun x ↦ if x = 0 then (1 : ZMod 3) else 0) (sdSys A) =
        (sdSys A).row 0 := by
      funext j; simp only [Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.row_apply]
    rw [hveq, sdSys_row_hammingNorm] at hge
    have h3dvd := three_dvd_hammingNorm_of_dot_zero_zmod3 _ (sdSys_gram_dot A hgram 0 0)
    rw [sdSys_row_hammingNorm] at h3dvd
    have hle : hammingNorm (A.row 0) ≤ 4 := by
      simpa [hammingNorm, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun c : Fin 4 ↦ A.row 0 c ≠ 0)
    omega
  · omega
  · have hk5 : k = 5 := by omega
    subst hk5
    obtain ⟨A, _, hgram, _⟩ :=
      exists_sdSys_of_isSelfDual (p := 3) (k := 5) (dmin := 5) (Or.inr rfl) (D := resCode C)
        hk hres_sd hkd
    exact det_selfDual_right_odd_impossible (by decide) A hgram
  · omega
  · have hdim12 : Module.finrank (ZMod 3) e3LsdN12.generatedBy = 6 := by
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy e3LsdN12) e3_lsd_n12_row_li).symm
      simpa [Fintype.card_fin] using h
    exact table8_E3_exhaustive_n12_aux e3LsdN12 e3_lsd_n12_P hdim12
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (fun i j ↦ by simp only [e3_lsd_n12_P, Matrix.of_apply, Nat.add_comm])
      (by ext i j; fin_cases i <;> fin_cases j <;> decide) C hSD hclass

/-- Disjunction of all Table 9 representatives up to $E_2$-monomial equivalence for length `n`. -/
def IsTable9Representative (n : ℕ) (C : EpCode 2 (Fin n)) : Prop :=
  match n with
  | 2 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2LsdN2)) ∨
      IsEpMonomialEquivalent C (ofResTor ⊥ (⊤ : LinearCode (ZMod 2) (Fin 2)) bot_le)
  | 4 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 2 e2SdN4Free)) ∨
      IsEpMonomialEquivalent C e2SdN4Nonfree
  | _ => False

/-- Exhaustiveness of Table 9: every MDS or AMDS two-sided self-dual code over $E_2$ of length
$1 \le n \le 6$ is monomial equivalent over $E_2$ to one of the four listed codes ($n = 2, 4$). -/
theorem table9_E2_exhaustive {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6)
    (C : EpCode 2 (Fin n)) (hSD : IsTwoSidedSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsTable9Representative n C := by
  obtain ⟨hev, h2k_le, hnd⟩ := twoSidedSD_dist_bounds hSD hclass
  have hqsd := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hSD
  obtain ⟨_, htor⟩ := (isQuasiSelfDual_iff_resCode_torCode C).mp hqsd
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at h2k_le
  have hn_cases : n = 2 ∨ n = 4 ∨ n = 6 := by
    rcases hev with ⟨m, hm⟩; omega
  rcases hn_cases with rfl | rfl | rfl
  · have hk_le : k ≤ 1 := by omega
    interval_cases k
    · have hbot : resCode C = ⊥ := Submodule.finrank_eq_zero.mp hk
      have htop : torCode C = ⊤ := by rw [htor, hbot, Submodule.euclideanDual_bot_eq_top]
      have hCeq : C = ofResTor ⊥ ⊤ bot_le := by
        ext x
        change x ∈ C ↔ x ∈ ofResTor ⊥ ⊤ bot_le
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hbot, htop]
      exact Or.inr (hCeq ▸ isEpMonomialEquivalent_refl_local _)
    · exact Or.inl (table7_E2_exhaustive (by decide) (by decide) C
        (twoSidedSD_free_of_two_mul_finrank_eq hSD (by omega)) hclass)
  · have hk_le : k ≤ 2 := by omega
    interval_cases k
    · have hbot : resCode C = ⊥ := Submodule.finrank_eq_zero.mp hk
      have htop : torCode C = ⊤ := by rw [htor, hbot, Submodule.euclideanDual_bot_eq_top]
      have hCtop : C = ofResTor ⊥ ⊤ bot_le := by
        ext x
        change x ∈ C ↔ x ∈ ofResTor ⊥ ⊤ bot_le
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hbot, htop]
      have hrsd : IsRightSelfDual C := (isRightSelfDual_iff_eq_tTop C).mpr hCtop
      have hd1 := (card_and_hammingMinDist_of_isRightSelfDual hrsd).2
      omega
    · have hne_bot : resCode C ≠ ⊥ := fun h0 ↦ by have := h0 ▸ hk; simp at this
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
        by_contra h; push Not at h; exact hne_bot ((Submodule.eq_bot_iff _).mpr h)
      have hv_all : ∀ j : Fin 4, v j = 1 := fun j ↦ by
        by_contra hj
        have hz2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
        have hvj0 := hz2 _ hj
        let ej : Fin 4 → ZMod 2 := fun i ↦ if i = j then 1 else 0
        have hmem_dual : ej ∈ (resCode C).euclideanDual := by
          rw [Submodule.mem_euclideanDual]
          intro u hu
          have hspan : Submodule.span (ZMod 2) {v} = resCode C :=
            Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
              (by rw [finrank_span_singleton hv0, hk])
          rw [← hspan, Submodule.mem_span_singleton] at hu
          rcases hu with ⟨c, rfl⟩
          simp [ej, dotProduct, mul_ite, mul_one, mul_zero, hvj0]
        let t_ej : Fin 4 → Ep 2 := fun i ↦ ej i • Ep.tEp 2
        have hmemC : t_ej ∈ C := by
          rw [mem_iff_alpha_beta, htor]
          have ha : (fun i ↦ Ep.alpha 2 (t_ej i)) = 0 := by funext i; simp [t_ej]
          have hb : (fun i ↦ Ep.beta 2 (t_ej i)) = ej := by funext i; simp [t_ej]
          rw [ha, hb]
          exact ⟨Submodule.zero_mem _, hmem_dual⟩
        have ht2_ne : Ep.tEp 2 ≠ 0 := by intro h; have := congrArg Ep.snd h; simp at this
        have ht_ne0 : t_ej ≠ 0 := fun h0 ↦ ht2_ne (by simpa [t_ej, ej] using congrFun h0 j)
        have ht_norm : hammingNorm t_ej = 1 := by
          have hflt : (Finset.univ.filter fun i : Fin 4 ↦ t_ej i ≠ 0) = {j} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, t_ej]
            constructor
            · intro hne; by_contra hij; exact hne (by simp [ej, hij])
            · rintro rfl; simpa [ej] using ht2_ne
          rw [hammingNorm, hflt, Finset.card_singleton]
        have hle := (Set.hammingMinDist_le_hammingNorm C.zero_mem hmemC ht_ne0).trans ht_norm.le
        omega
      have hv_eq : v = ![1, 1, 1, 1] := funext fun j ↦ by fin_cases j <;> simp [hv_all]
      have hres_eq : resCode C = resCode e2SdN4Nonfree := by
        rw [resCode_e2_sd_n4_nonfree]
        apply Submodule.eq_of_le_of_finrank_eq
        · have hspan : resCode C = Submodule.span (ZMod 2) {v} :=
            (Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
              (by rw [hk, finrank_span_singleton hv0])).symm
          rw [hspan, Submodule.span_le, Set.singleton_subset_iff, hv_eq]
          exact Matrix.mem_generatedBy_iff.mpr ⟨![1], by decide⟩
        · have hlin : LinearIndependent (ZMod 2) (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).row :=
            Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
              fin_cases i; simpa using congrFun hg 0
          have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
            (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
          rw [Fintype.card_fin] at h; rw [hk, h]
      have hsd_nf := (isQuasiSelfDual_iff_resCode_torCode e2SdN4Nonfree).mp
        ((isQuasiSelfDual_iff_isTwoSidedSelfDual e2SdN4Nonfree).mpr
          table9_E2_valid.2.2.2.2.1.2.1)
      have htor_eq : torCode C = torCode e2SdN4Nonfree := by
        rw [htor, hres_eq, hsd_nf.2]
      have hCeq : C = e2SdN4Nonfree := by
        ext x
        change x ∈ C ↔ x ∈ e2SdN4Nonfree
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, hres_eq, htor_eq]
      exact Or.inr (hCeq ▸ isEpMonomialEquivalent_refl_local _)
    · have h7 := table7_E2_exhaustive (by decide) (by decide) C
        (twoSidedSD_free_of_two_mul_finrank_eq hSD (by omega)) hclass
      refine Or.inl (h7.trans ?_)
      rw [isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix _) (isFreeEpCode_epSpanMatrix_liftMatrix _),
        resCode_epSpanMatrix_liftMatrix, resCode_epSpanMatrix_liftMatrix]
      have hlin4 : LinearIndependent (ZMod 2) e2LsdN4.row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          fin_cases i
          · simpa [e2LsdN4] using congrFun hg 0
          · simpa [e2LsdN4] using congrFun hg 2
      have hdim_lsd4 : Module.finrank (ZMod 2) e2LsdN4.generatedBy = 2 := by
        have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
          (Matrix.isGeneratorMatrix_generatedBy e2LsdN4) hlin4).symm
        simpa [Fintype.card_fin] using h
      have hlin_sd4 : LinearIndependent (ZMod 2) e2SdN4Free.row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          fin_cases i
          · simpa [e2SdN4Free] using congrFun hg 0
          · simpa [e2SdN4Free] using congrFun hg 1
      have hdim_sd4 : Module.finrank (ZMod 2) e2SdN4Free.generatedBy = 2 := by
        have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
          (Matrix.isGeneratorMatrix_generatedBy e2SdN4Free) hlin_sd4).symm
        simpa [Fintype.card_fin] using h
      exact isMonomialEquivalent_of_row_eq_vecMul e2LsdN4 e2SdN4Free hdim_lsd4 hdim_sd4
        (fun _ ↦ true) ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide) 1 (by decide)
  · exfalso
    have hk_le3 : k ≤ 3 := by omega
    by_cases hk3 : k < 3
    · exact table9_E2_n6_nonfree_impossible hSD hclass (hk.symm ▸ hk3)
    · have hk3' : 2 * Module.finrank (ZMod 2) (resCode C) = 6 := by omega
      exact table7_E2_exhaustive (by decide) (by decide) C
        (twoSidedSD_free_of_two_mul_finrank_eq hSD hk3') hclass

/-- Disjunction of all Table 10 representatives up to $E_3$-monomial equivalence for length `n`. -/
def IsTable10Representative (n : ℕ) (C : EpCode 3 (Fin n)) : Prop :=
  match n with
  | 2 => IsEpMonomialEquivalent C (ofResTor ⊥ (⊤ : LinearCode (ZMod 3) (Fin 2)) bot_le)
  | 4 => IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix 3 e3SdN4))
  | _ => False

/-- Exhaustiveness of Table 10: every MDS or AMDS two-sided self-dual code over $E_3$ of length
$1 \le n \le 4$ is monomial equivalent over $E_3$ to one of the two listed codes ($n = 2, 4$). -/
theorem table10_E3_exhaustive {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (C : EpCode 3 (Fin n)) (hSD : IsTwoSidedSelfDual C) (hclass : IsEpMDS C ∨ IsEpAMDS C) :
    IsTable10Representative n C := by
  obtain ⟨hev, h2k_le, hnd⟩ := twoSidedSD_dist_bounds hSD hclass
  have hqsd := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hSD
  obtain ⟨hso, htor⟩ := (isQuasiSelfDual_iff_resCode_torCode C).mp hqsd
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 3) (resCode C) = k := ⟨_, rfl⟩
  rw [hk] at h2k_le
  have hn_cases : n = 2 ∨ n = 4 := by rcases hev with ⟨m, hm⟩; omega
  rcases hn_cases with rfl | rfl
  · have hk_le : k ≤ 1 := by omega
    interval_cases k
    · have hbot : resCode C = ⊥ := Submodule.finrank_eq_zero.mp hk
      have htop : torCode C = ⊤ := by rw [htor, hbot, Submodule.euclideanDual_bot_eq_top]
      have hCeq : C = ofResTor ⊥ ⊤ bot_le := by
        ext x
        change x ∈ C ↔ x ∈ ofResTor ⊥ ⊤ bot_le
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hbot, htop]
      exact hCeq ▸ isEpMonomialEquivalent_refl_local _
    · exact False.elim (table8_E3_exhaustive (by decide) (by decide) C
        (twoSidedSD_free_of_two_mul_finrank_eq hSD (by omega)) hclass)
  · have hk_le : k ≤ 2 := by omega
    interval_cases k
    · have hbot : resCode C = ⊥ := Submodule.finrank_eq_zero.mp hk
      have htop : torCode C = ⊤ := by rw [htor, hbot, Submodule.euclideanDual_bot_eq_top]
      have hCtop : C = ofResTor ⊥ ⊤ bot_le := by
        ext x
        change x ∈ C ↔ x ∈ ofResTor ⊥ ⊤ bot_le
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hbot, htop]
      have hrsd : IsRightSelfDual C := (isRightSelfDual_iff_eq_tTop C).mpr hCtop
      have hd1 := (card_and_hammingMinDist_of_isRightSelfDual hrsd).2
      omega
    · exfalso
      have hne_bot : resCode C ≠ ⊥ := fun h0 ↦ by have := h0 ▸ hk; simp at this
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ resCode C, v ≠ 0 := by
        by_contra h; push Not at h; exact hne_bot ((Submodule.eq_bot_iff _).mpr h)
      have h3dvd := three_dvd_hammingNorm_of_dot_zero_zmod3 v
        ((Submodule.isSelfOrthogonal_iff.mp hso) v hv v hv)
      have hv_pos : 0 < hammingNorm v := by
        rw [hammingNorm, Finset.card_pos]
        by_contra hemp; simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
          Finset.mem_univ, not_not, forall_true_left] at hemp
        exact hv0 (funext hemp)
      have hv_le : hammingNorm v ≤ 4 := by
        simpa [hammingNorm, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun j : Fin 4 ↦ v j ≠ 0)
      have hv3 : hammingNorm v = 3 := by omega
      have hz_card : (Finset.univ.filter fun j : Fin 4 ↦ v j = 0).card = 1 := by
        have hcomp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin 4 ↦ v j = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hcomp
        have hw : (Finset.univ.filter fun j : Fin 4 ↦ ¬ v j = 0).card = 3 := by
          simpa [hammingNorm, ne_eq] using hv3
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hz_card
      have hjmem : j ∈ Finset.univ.filter fun j : Fin 4 ↦ v j = 0 := by
        rw [hj]; exact Finset.mem_singleton_self j
      have hvj0 : v j = 0 := (Finset.mem_filter.mp hjmem).2
      let ej : Fin 4 → ZMod 3 := fun i ↦ if i = j then 1 else 0
      have hmem_dual : ej ∈ (resCode C).euclideanDual := by
        rw [Submodule.mem_euclideanDual]
        intro u hu
        have hspan : Submodule.span (ZMod 3) {v} = resCode C :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
            (by rw [finrank_span_singleton hv0, hk])
        rw [← hspan, Submodule.mem_span_singleton] at hu
        rcases hu with ⟨c, rfl⟩
        simp [ej, dotProduct, mul_ite, mul_one, mul_zero, hvj0]
      let t_ej : Fin 4 → Ep 3 := fun i ↦ ej i • Ep.tEp 3
      have hmemC : t_ej ∈ C := by
        rw [mem_iff_alpha_beta, htor]
        have ha : (fun i ↦ Ep.alpha 3 (t_ej i)) = 0 := by funext i; simp [t_ej]
        have hb : (fun i ↦ Ep.beta 3 (t_ej i)) = ej := by funext i; simp [t_ej]
        rw [ha, hb]
        exact ⟨Submodule.zero_mem _, hmem_dual⟩
      have ht3_ne : Ep.tEp 3 ≠ 0 := by intro h; have := congrArg Ep.snd h; simp at this
      have ht_ne0 : t_ej ≠ 0 := fun h0 ↦ ht3_ne (by simpa [t_ej, ej] using congrFun h0 j)
      have ht_norm : hammingNorm t_ej = 1 := by
        have hflt : (Finset.univ.filter fun i : Fin 4 ↦ t_ej i ≠ 0) = {j} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, t_ej]
          constructor
          · intro hne; by_contra hij; exact hne (by simp [ej, hij])
          · rintro rfl; simpa [ej] using ht3_ne
        rw [hammingNorm, hflt, Finset.card_singleton]
      have hle := (Set.hammingMinDist_le_hammingNorm C.zero_mem hmemC ht_ne0).trans ht_norm.le
      omega
    · have h8 := table8_E3_exhaustive (by decide) (by decide) C
        (twoSidedSD_free_of_two_mul_finrank_eq hSD (by omega)) hclass
      refine h8.trans ?_
      rw [isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix _) (isFreeEpCode_epSpanMatrix_liftMatrix _),
        resCode_epSpanMatrix_liftMatrix, resCode_epSpanMatrix_liftMatrix]
      have hlin_sd4 : LinearIndependent (ZMod 3) e3SdN4.row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
          fin_cases i
          · simpa [e3SdN4] using congrFun hg 0
          · simpa [e3SdN4] using congrFun hg 1
      have hdim_lsd4 : Module.finrank (ZMod 3) e3LsdN4.generatedBy = 2 := by
        have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
          (Matrix.isGeneratorMatrix_generatedBy e3LsdN4) e3_lsd_n4_row_li).symm
        simpa [Fintype.card_fin] using h
      have hdim_sd4 : Module.finrank (ZMod 3) e3SdN4.generatedBy = 2 := by
        have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
          (Matrix.isGeneratorMatrix_generatedBy e3SdN4) hlin_sd4).symm
        simpa [Fintype.card_fin] using h
      exact isMonomialEquivalent_of_row_eq_vecMul e3LsdN4 e3SdN4 hdim_lsd4 hdim_sd4
        ![true, true, false, false] id id (fun _ ↦ rfl) (fun _ ↦ rfl) 1 (by decide)

end Tables7To10Exhaustiveness

end EpCode

end Papers.arxiv_2501_03016
