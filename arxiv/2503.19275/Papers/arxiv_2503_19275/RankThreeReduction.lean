module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.RankThreeMinors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maximal Rank 3 Column Reduction and Triple Independence (Section 5 of arXiv:2503.19275)

Formalization of `Lemma 5.1`, `Lemma 5.2`,
and `Corollary 5.3` of David Whiting, *Boundary measurements of positive
networks on a cylinder of maximal rank 2 and 3*, `arXiv:2503.19275`, including explicit
counterexamples for zero-column removal and same-width positive-minor generators.
-/

public section

namespace Papers.arxiv_2503_19275

/-! ### Consecutive Triple Reduction and Independence -/

private lemma col_rem_at_one {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 3)) ℝ)
    (hM : ∀ r c, 0 ≤ M r c) (h3 : HasNonnegThreeMinors M) (hrank : 3 ≤ M.rank)
    (hv0 : M.col 0 ≠ 0) (hv2 : M.col 2 ≠ 0)
    (hdep : ¬ LinearIndependent ℝ ![M.col 0, M.col 1, M.col 2]) :
    ∃ a ≥ 0, ∃ b ≥ 0, ∀ r, M r 1 = a * M r 0 + b * M r 2 := by
  by_cases hv1 : M.col 1 = 0
  · exact ⟨0, le_rfl, 0, le_rfl, fun r ↦ by simpa [Matrix.col_apply] using congrFun hv1 r⟩
  by_cases h01 : ¬ LinearIndependent ℝ ![M.col 0, M.col 1]
  · obtain ⟨a, ha, hr⟩ := linearIndependent_pair_nonneg_col_dep (M.col 0) (M.col 1)
      (fun r ↦ hM r 0) (fun r ↦ hM r 1) hv0 h01
    exact ⟨a, ha, 0, le_rfl, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
  by_cases h12 : ¬ LinearIndependent ℝ ![M.col 1, M.col 2]
  · obtain ⟨b, hb, hr⟩ := linearIndependent_pair_nonneg_col_dep (M.col 2) (M.col 1)
      (fun r ↦ hM r 2) (fun r ↦ hM r 1) hv2 fun h ↦ h12 <| by
        let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
        have hp : ![M.col 1, M.col 2] = ![M.col 2, M.col 1] ∘ σ := by
          ext i r; fin_cases i <;> simp [σ]
        exact hp ▸ h.comp σ σ.injective
    exact ⟨0, le_rfl, b, hb, fun r ↦ by simpa [Matrix.col_apply] using hr r⟩
  push Not at h01 h12
  obtain ⟨α, β, hcomb⟩ := dep_triple_eq_comb (M.col 0) (M.col 1) (M.col 2) h01 hdep
  have hv2_eq : ∀ r, M r 2 = α * M r 0 + β * M r 1 := fun r ↦ by
    simpa [Matrix.col_apply] using congrFun hcomb r
  have hα_ne : α ≠ 0 := by
    intro hα
    have hd : (-β) • M.col 1 + (1 : ℝ) • M.col 2 = 0 := by
      ext r; simp [Matrix.col_apply, hv2_eq r, hα]
    have hz := Fintype.linearIndependent_iff.1 h12 ![-β, 1] (by simpa [Fin.sum_univ_two] using hd)
    have h1 := hz 1; simp at h1
  let S2 : Submodule ℝ (Fin m → ℝ) := Submodule.span ℝ ({M.col 0, M.col 1} : Set (Fin m → ℝ))
  have hk_ex : ∃ k : Fin (n + 3), M.col k ∉ S2 := by
    by_contra hcon
    push Not at hcon
    have hr1 : M.rank ≤ Module.finrank ℝ S2 := by
      rw [Matrix.rank_eq_finrank_span_cols]
      exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hcon))
    have hr2 : Module.finrank ℝ S2 ≤ 2 := by
      have hfin := finrank_span_le_card (R := ℝ) ({M.col 0, M.col 1} : Set (Fin m → ℝ))
      have hcard : ({M.col 0, M.col 1} : Set (Fin m → ℝ)).toFinset.card ≤ 2 := by
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact (Finset.card_insert_le _ _).trans (by norm_num)
      exact hfin.trans hcard
    omega
  obtain ⟨k, hk⟩ := hk_ex
  have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ Submodule.subset_span (by simp))
  have hk1 : k ≠ 1 := fun h ↦ hk (h ▸ Submodule.subset_span (by simp))
  have hk2 : k ≠ 2 := fun h ↦ hk <| h ▸ hcomb ▸ S2.add_mem
    (S2.smul_mem α (Submodule.subset_span (by simp)))
    (S2.smul_mem β (Submodule.subset_span (by simp)))
  have hk2lt : (2 : Fin (n + 3)) < k := by
    rw [Fin.lt_def]
    have h0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have h1' : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
    have h2' : k.1 ≠ 2 := fun h ↦ hk2 (Fin.ext h)
    change 2 < k.1; omega
  let B : Matrix (Fin m) (Fin 3) ℝ := M.submatrix id ![0, 1, k]
  have hB : LinearIndependent ℝ B.col := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hsumB : d 0 • M.col 0 + d 1 • M.col 1 + d 2 • M.col k = 0 := by
      have h0 : B.col 0 = M.col 0 := rfl
      have h1 : B.col 1 = M.col 1 := rfl
      have h2 : B.col 2 = M.col k := rfl
      rwa [Fin.sum_univ_three, h0, h1, h2] at hd
    have hd2 : d 2 = 0 := by
      by_contra h2
      apply hk
      have hck : M.col k = (-(d 0 / d 2)) • M.col 0 + (-(d 1 / d 2)) • M.col 1 := by
        ext r; have hr := congrFun hsumB r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
        field_simp [h2]; linarith
      rw [hck]
      exact S2.add_mem (S2.smul_mem _ (Submodule.subset_span (by simp)))
        (S2.smul_mem _ (Submodule.subset_span (by simp)))
    have hd01 := Fintype.linearIndependent_iff.1 h01 ![d 0, d 1] (by
      simpa [Fin.sum_univ_two, hd2] using hsumB)
    intro x; fin_cases x <;> [exact hd01 0; exact hd01 1; exact hd2]
  obtain ⟨r, hr⟩ := exists_orderEmb_det_ne_zero_of_linearIndependent B hB
  have h01 : (0 : Fin (n + 3)) < 1 := by rw [Fin.lt_def]; change 0 < 1; omega
  have h12 : (1 : Fin (n + 3)) < 2 := by rw [Fin.lt_def]; change 1 < 2; omega
  let c01k := orderEmbFin3 h01 (h12.trans hk2lt)
  let c12k := orderEmbFin3 h12 hk2lt
  have hBmat : B.submatrix r id = M.submatrix r c01k := by ext x y; fin_cases y <;> rfl
  have hd01k_pos : 0 < (M.submatrix r c01k).det := lt_of_le_of_ne (h3 r c01k) (hBmat ▸ hr).symm
  have hd12k_nonneg : 0 ≤ (M.submatrix r c12k).det := h3 r c12k
  have hdet_rel : (M.submatrix r c12k).det = -α * (M.submatrix r c01k).det := by
    have ha0 : c01k 0 = 0 := rfl; have ha1 : c01k 1 = 1 := rfl; have ha2 : c01k 2 = k := rfl
    have hb0 : c12k 0 = 1 := rfl; have hb1 : c12k 1 = 2 := rfl; have hb2 : c12k 2 = k := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv2_eq (r 0), hv2_eq (r 1), hv2_eq (r 2)]; ring
  have hα_neg : α < 0 := lt_of_le_of_ne (by nlinarith) hα_ne
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin m, M r0 0 ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv0 (funext hcon)
  have hm0_pos : 0 < M r0 0 := lt_of_le_of_ne (hM r0 0) hr0.symm
  have hβ_pos : 0 < β := by
    have hm2 : 0 ≤ α * M r0 0 + β * M r0 1 := hv2_eq r0 ▸ hM r0 2
    have hbm1 : 0 < β * M r0 1 := by nlinarith
    have hm1 : 0 ≤ M r0 1 := hM r0 1
    nlinarith
  refine ⟨-α / β, div_nonneg (neg_nonneg.mpr hα_neg.le) hβ_pos.le,
    1 / β, one_div_nonneg.mpr hβ_pos.le, fun r' ↦ ?_⟩
  have h2 := hv2_eq r'; field_simp [hβ_pos.ne']; linarith

private lemma finCycle_submatrix_col_consec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    [NeZero n] (i : Fin n) :
    let M₁ := M.submatrix id (finCycle (i - 1))
    ![M₁.col 0, M₁.col 1, M₁.col 2] =
      ![fun r ↦ M r ((finRotate n).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate n i)] := by
  ext j r
  fin_cases j
  · change M r (0 + (i - 1)) = M r ((finRotate n).symm i)
    rw [zero_add, finRotate_symm_apply]
  · change M r (1 + (i - 1)) = M r i
    rw [add_comm, sub_add_cancel]
  · change M r (2 + (i - 1)) = M r (finRotate n i)
    rw [finRotate_apply]
    congr 1
    have h2 : (2 : Fin n) = (1 : Fin n) + 1 := Fin.ext (by
      change 2 % n = (1 % n + 1 % n) % n; rw [← Nat.add_mod])
    rw [h2, add_assoc, add_comm 1 (i - 1), sub_add_cancel, add_comm]

private lemma finRotate_symm_ne_self {n : ℕ} (i : Fin (n + 3)) :
    (finRotate (n + 3)).symm i ≠ i := by
  intro heq
  have h1 := congrArg (finRotate (n + 3)) heq
  rw [Equiv.apply_symm_apply, finRotate_apply] at h1
  have hv := congrArg Fin.val h1
  have hlt := i.isLt
  rw [Fin.val_add_one] at hv
  split_ifs at hv with hlast
  · rw [hlast, Fin.val_last] at hv; omega
  · omega

private lemma finRotate_ne_self {n : ℕ} (i : Fin (n + 3)) :
    finRotate (n + 3) i ≠ i := by
  intro heq
  rw [finRotate_apply] at heq
  have hv := congrArg Fin.val heq
  have hlt := i.isLt
  rw [Fin.val_add_one] at hv
  split_ifs at hv with hlast
  · rw [hlast, Fin.val_last] at hv; omega
  · omega

/-- Removing a linearly dependent column whose cyclic neighbors are nonzero expresses it as a
nonnegative combination of its two neighbors and preserves matrix rank. -/
theorem col_rem {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 3)) ℝ)
    (hM : ∀ r c, 0 ≤ M r c) (h3 : HasNonnegThreeMinors M) (hrank : 3 ≤ M.rank)
    (i : Fin (n + 3))
    (hprev : M.col ((finRotate (n + 3)).symm i) ≠ 0)
    (hnext : M.col (finRotate (n + 3) i) ≠ 0)
    (hdep : ¬ LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate (n + 3)).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate (n + 3) i)]) :
    (∃ a ≥ 0, ∃ b ≥ 0,
      ∀ r, M r i = a * M r ((finRotate (n + 3)).symm i) +
        b * M r (finRotate (n + 3) i)) ∧
    (M.submatrix id i.succAbove).rank = M.rank := by
  let M₁ : Matrix (Fin m) (Fin (n + 3)) ℝ := M.submatrix id (finCycle (i - 1))
  have hcols := finCycle_submatrix_col_consec M i
  have hc0 : M₁.col 0 = M.col ((finRotate (n + 3)).symm i) := congrFun hcols 0
  have hc1 : M₁.col 1 = M.col i := congrFun hcols 1
  have hc2 : M₁.col 2 = M.col (finRotate (n + 3) i) := congrFun hcols 2
  obtain ⟨a, ha, b, hb, hcomb⟩ := col_rem_at_one M₁ (fun r c ↦ hM r _)
    ((hasNonnegThreeMinors_submatrix_finCycle_iff M (i - 1)).2 h3)
    (by rwa [rank_submatrix_equiv_right]) (hc0 ▸ hprev) (hc2 ▸ hnext) (hcols ▸ hdep)
  have hcomb' : ∀ r, M r i = a * M r ((finRotate (n + 3)).symm i) +
      b * M r (finRotate (n + 3) i) := fun r ↦ by
    have hr := hcomb r
    have h0r : M₁ r 0 = M r ((finRotate (n + 3)).symm i) := by
      simpa [Matrix.col_apply] using congrFun hc0 r
    have h1r : M₁ r 1 = M r i := by simpa [Matrix.col_apply] using congrFun hc1 r
    have h2r : M₁ r 2 = M r (finRotate (n + 3) i) := by
      simpa [Matrix.col_apply] using congrFun hc2 r
    rwa [h0r, h1r, h2r] at hr
  refine ⟨⟨a, ha, b, hb, hcomb'⟩, ?_⟩
  obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq (finRotate_symm_ne_self i)
  obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq (finRotate_ne_self i)
  refine rank_submatrix_succAbove_of_col_mem_span M i ?_
  have hcol_eq : M.col i =
      a • (M.submatrix id i.succAbove).col j1 + b • (M.submatrix id i.succAbove).col j2 := by
    ext r; simp [Matrix.col_apply, hj1, hj2, hcomb' r]
  rw [hcol_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨j1, rfl⟩))
    (Submodule.smul_mem _ b (Submodule.subset_span ⟨j2, rfl⟩))

/-- Specialization of column removal to matrices with no zero columns. -/
theorem col_rem_of_no_zero_col {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 3)) ℝ)
    (hM : ∀ r c, 0 ≤ M r c) (h3 : HasNonnegThreeMinors M) (hrank : 3 ≤ M.rank)
    (hnz : ∀ c : Fin (n + 3), M.col c ≠ 0) (i : Fin (n + 3))
    (hdep : ¬ LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate (n + 3)).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate (n + 3) i)]) :
    (∃ a ≥ 0, ∃ b ≥ 0,
      ∀ r, M r i = a * M r ((finRotate (n + 3)).symm i) +
        b * M r (finRotate (n + 3) i)) ∧
    (M.submatrix id i.succAbove).rank = M.rank :=
  col_rem M hM h3 hrank i (hnz _) (hnz _) hdep

/-- Removing a zero column writes it as `0 • v_{i-1} + 0 • v_{i+1}` and preserves matrix rank. -/
theorem col_rem_zero_col {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (hzero : M.col i = 0) :
    (∀ r, M r i = 0 * M r ((finRotate (n + 1)).symm i) + 0 * M r (finRotate (n + 1) i)) ∧
    (M.submatrix id i.succAbove).rank = M.rank := by
  refine ⟨fun r ↦ ?_, rank_submatrix_succAbove_of_col_mem_span M i (by rw [hzero]; simp)⟩
  simpa [Matrix.col_apply] using congrFun hzero r

/-- Counterexample showing that omitting the nonzero-column hypothesis makes neighbor-combination
column removal false: `M = [0 | e_0 | e_1 | e_2]`. -/
def zeroColCounterexample : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    if c = 1 ∧ r = 0 then 1
    else if c = 2 ∧ r = 1 then 1
    else if c = 3 ∧ r = 2 then 1
    else 0

private lemma zeroColCounterexample_apply (r : Fin 3) (c : Fin 4) :
    zeroColCounterexample r c =
      if c = 1 ∧ r = 0 then 1
      else if c = 2 ∧ r = 1 then 1
      else if c = 3 ∧ r = 2 then 1
      else 0 := rfl

/-- `zeroColCounterexample` is nonnegative, has rank `3`, has nonnegative `3 × 3` minors, and
has linearly dependent consecutive columns `(v_0, v_1, v_2)` even though `v_1` is not a linear
combination of `v_0` and `v_2`. -/
theorem exists_zeroCol_counterexample_col_rem :
    (∀ r c, 0 ≤ zeroColCounterexample r c) ∧
    HasNonnegThreeMinors zeroColCounterexample ∧
    zeroColCounterexample.rank = 3 ∧
    ¬ LinearIndependent ℝ
      ![fun r ↦ zeroColCounterexample r ((finRotate 4).symm 1),
        fun r ↦ zeroColCounterexample r 1,
        fun r ↦ zeroColCounterexample r (finRotate 4 1)] ∧
    ¬ ∃ a b : ℝ, ∀ r, zeroColCounterexample r 1 =
      a * zeroColCounterexample r ((finRotate 4).symm 1) +
        b * zeroColCounterexample r (finRotate 4 1) := by
  refine ⟨fun r c ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases r <;> fin_cases c <;> simp [zeroColCounterexample_apply]
  · rw [hasNonnegThreeMinors_fin3_iff]
    intro c
    have hlt1 : c 0 < c 1 := c.strictMono (by decide)
    have hlt2 : c 1 < c 2 := c.strictMono (by decide)
    by_cases h0 : c 0 = 0
    · rw [Matrix.det_eq_zero_of_column_eq_zero 0 fun r ↦ by simp [zeroColCounterexample_apply, h0]]
    · have hid : zeroColCounterexample.submatrix id c = 1 := by
        have hv0 : c 0 = 1 := Fin.ext (by
          have := (c 2).isLt; have := Fin.val_ne_of_ne h0
          have : (c 0 : ℕ) < c 1 := hlt1; have : (c 1 : ℕ) < c 2 := hlt2; omega)
        have hv1 : c 1 = 2 := Fin.ext (by
          have := (c 2).isLt; have : (c 0 : ℕ) < c 1 := hlt1
          have : (c 1 : ℕ) < c 2 := hlt2; omega)
        have hv2 : c 2 = 3 := Fin.ext (by
          have := (c 2).isLt; have : (c 1 : ℕ) < c 2 := hlt2; omega)
        ext r j; fin_cases r <;> fin_cases j <;> simp [zeroColCounterexample_apply, hv0, hv1, hv2]
      rw [hid, Matrix.det_one]; norm_num
  · refine le_antisymm (by simpa using zeroColCounterexample.rank_le_card_height) ?_
    let c : Fin 3 ↪ Fin 4 := ⟨![1, 2, 3], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
    have hdet : (zeroColCounterexample.submatrix id c).det ≠ 0 := by
      have hid : zeroColCounterexample.submatrix id c = 1 := by
        ext r j; fin_cases r <;> fin_cases j <;> rfl
      rw [hid, Matrix.det_one]; norm_num
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
      ⟨(RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding, c, hdet⟩
  · intro hli
    have hz := Fintype.linearIndependent_iff.1 hli ![1, 0, 0] (by
      ext r; fin_cases r <;> simp [Fin.sum_univ_three, zeroColCounterexample_apply])
    have hz0 := hz 0; simp at hz0
  · rintro ⟨a, b, hab⟩
    have h0 := hab 0; norm_num [zeroColCounterexample_apply] at h0

private lemma linearIndependent_pair_of_triple {m : ℕ} {u v w : Fin m → ℝ}
    (h : LinearIndependent ℝ ![u, v, w]) :
    LinearIndependent ℝ ![u, v] ∧ LinearIndependent ℝ ![v, w] := by
  refine ⟨?_, ?_⟩
  · have hsub : ![u, v] = ![u, v, w] ∘ Fin.castSucc := by ext i r; fin_cases i <;> rfl
    exact hsub ▸ h.comp Fin.castSucc (fun _ _ h ↦ Fin.castSucc_inj.mp h)
  · have hsub : ![v, w] = ![u, v, w] ∘ Fin.succ := by ext i r; fin_cases i <;> rfl
    exact hsub ▸ h.comp Fin.succ (fun _ _ h ↦ Fin.succ_inj.mp h)

private lemma col_indep_triple_124 {m k : ℕ} (M : Matrix (Fin m) (Fin (k + 5)) ℝ)
    (h3 : HasNonnegThreeMinors M)
    (h012 : LinearIndependent ℝ ![M.col 0, M.col 1, M.col 2])
    (h123 : LinearIndependent ℝ ![M.col 1, M.col 2, M.col 3])
    (h234 : LinearIndependent ℝ ![M.col 2, M.col 3, M.col 4]) :
    LinearIndependent ℝ ![M.col 1, M.col 2, M.col 4] := by
  by_contra hdep
  obtain ⟨a, b, hcomb⟩ := dep_triple_eq_comb (M.col 1) (M.col 2) (M.col 4)
    (linearIndependent_pair_of_triple h012).2 hdep
  have hv4 : ∀ r, M r 4 = a * M r 1 + b * M r 2 := fun r ↦ by
    simpa [Matrix.col_apply] using congrFun hcomb r
  have h01 : (0 : Fin (k + 5)) < 1 := by rw [Fin.lt_def]; change 0 < 1; omega
  have h12 : (1 : Fin (k + 5)) < 2 := by rw [Fin.lt_def]; change 1 < 2; omega
  have h23 : (2 : Fin (k + 5)) < 3 := by rw [Fin.lt_def]; change 2 < 3; omega
  have h34 : (3 : Fin (k + 5)) < 4 := by rw [Fin.lt_def]; change 3 < 4; omega
  let c012 := orderEmbFin3 h01 h12
  let c123 := orderEmbFin3 h12 h23
  let c234 := orderEmbFin3 h23 h34
  let c014 := orderEmbFin3 h01 (h12.trans (h23.trans h34))
  let c134 := orderEmbFin3 (h12.trans h23) h34
  let c024 := orderEmbFin3 (h01.trans h12) (h23.trans h34)
  obtain ⟨r1, hr1⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c012) (by
    convert h012 using 1; ext j r; fin_cases j <;> rfl)
  obtain ⟨r2, hr2⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c123) (by
    convert h123 using 1; ext j r; fin_cases j <;> rfl)
  obtain ⟨r3, hr3⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c234) (by
    convert h234 using 1; ext j r; fin_cases j <;> rfl)
  have hd014 : (M.submatrix r1 c014).det = b * (M.submatrix r1 c012).det := by
    have ha0 : c014 0 = 0 := rfl; have ha1 : c014 1 = 1 := rfl; have ha2 : c014 2 = 4 := rfl
    have hb0 : c012 0 = 0 := rfl; have hb1 : c012 1 = 1 := rfl; have hb2 : c012 2 = 2 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv4 (r1 0), hv4 (r1 1), hv4 (r1 2)]; ring
  have hd134 : (M.submatrix r2 c134).det = -b * (M.submatrix r2 c123).det := by
    have ha0 : c134 0 = 1 := rfl; have ha1 : c134 1 = 3 := rfl; have ha2 : c134 2 = 4 := rfl
    have hb0 : c123 0 = 1 := rfl; have hb1 : c123 1 = 2 := rfl; have hb2 : c123 2 = 3 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv4 (r2 0), hv4 (r2 1), hv4 (r2 2)]; ring
  have hb_zero : b = 0 := by
    have := h3 r1 c014; have := h3 r2 c134
    exact le_antisymm (by nlinarith) (by nlinarith)
  have hd024 : (M.submatrix r1 c024).det = -a * (M.submatrix r1 c012).det := by
    have ha0 : c024 0 = 0 := rfl; have ha1 : c024 1 = 2 := rfl; have ha2 : c024 2 = 4 := rfl
    have hb0 : c012 0 = 0 := rfl; have hb1 : c012 1 = 1 := rfl; have hb2 : c012 2 = 2 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv4 (r1 0), hv4 (r1 1), hv4 (r1 2), hb_zero]; ring
  have hd234 : (M.submatrix r3 c234).det = a * (M.submatrix r3 c123).det := by
    have ha0 : c234 0 = 2 := rfl; have ha1 : c234 1 = 3 := rfl; have ha2 : c234 2 = 4 := rfl
    have hb0 : c123 0 = 1 := rfl; have hb1 : c123 1 = 2 := rfl; have hb2 : c123 2 = 3 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv4 (r3 0), hv4 (r3 1), hv4 (r3 2), hb_zero]; ring
  have := h3 r1 c024; have := h3 r3 c123; nlinarith

private lemma col_indep_triple_023 {m k : ℕ} (M : Matrix (Fin m) (Fin (k + 5)) ℝ)
    (h3 : HasNonnegThreeMinors M)
    (h012 : LinearIndependent ℝ ![M.col 0, M.col 1, M.col 2])
    (h123 : LinearIndependent ℝ ![M.col 1, M.col 2, M.col 3])
    (h234 : LinearIndependent ℝ ![M.col 2, M.col 3, M.col 4]) :
    LinearIndependent ℝ ![M.col 0, M.col 2, M.col 3] := by
  by_contra hdep
  obtain ⟨a, b, hcomb⟩ := dep_triple_eq_comb (M.col 2) (M.col 3) (M.col 0)
    (linearIndependent_pair_of_triple h234).1 fun h ↦ hdep <| by
      let σ : Fin 3 ≃ Fin 3 := ⟨![2, 0, 1], ![1, 2, 0],
        fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
      have hp : ![M.col 0, M.col 2, M.col 3] = ![M.col 2, M.col 3, M.col 0] ∘ σ := by
        ext i r; fin_cases i <;> dsimp [σ] <;> rfl
      exact hp ▸ h.comp σ σ.injective
  have hv0 : ∀ r, M r 0 = a * M r 2 + b * M r 3 := fun r ↦ by
    simpa [Matrix.col_apply] using congrFun hcomb r
  have h01 : (0 : Fin (k + 5)) < 1 := by rw [Fin.lt_def]; change 0 < 1; omega
  have h12 : (1 : Fin (k + 5)) < 2 := by rw [Fin.lt_def]; change 1 < 2; omega
  have h23 : (2 : Fin (k + 5)) < 3 := by rw [Fin.lt_def]; change 2 < 3; omega
  have h34 : (3 : Fin (k + 5)) < 4 := by rw [Fin.lt_def]; change 3 < 4; omega
  let c012 := orderEmbFin3 h01 h12
  let c123 := orderEmbFin3 h12 h23
  let c234 := orderEmbFin3 h23 h34
  let c034 := orderEmbFin3 (h01.trans (h12.trans h23)) h34
  let c013 := orderEmbFin3 h01 (h12.trans h23)
  let c024 := orderEmbFin3 (h01.trans h12) (h23.trans h34)
  obtain ⟨r1, hr1⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c012) (by
    convert h012 using 1; ext j r; fin_cases j <;> rfl)
  obtain ⟨r2, hr2⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c234) (by
    convert h234 using 1; ext j r; fin_cases j <;> rfl)
  obtain ⟨r3, hr3⟩ := exists_rowEmb_det_pos_of_linearIndependent h3 (c := c123) (by
    convert h123 using 1; ext j r; fin_cases j <;> rfl)
  have hd034 : (M.submatrix r2 c034).det = a * (M.submatrix r2 c234).det := by
    have ha0 : c034 0 = 0 := rfl; have ha1 : c034 1 = 3 := rfl; have ha2 : c034 2 = 4 := rfl
    have hb0 : c234 0 = 2 := rfl; have hb1 : c234 1 = 3 := rfl; have hb2 : c234 2 = 4 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv0 (r2 0), hv0 (r2 1), hv0 (r2 2)]; ring
  have hd013 : (M.submatrix r3 c013).det = -a * (M.submatrix r3 c123).det := by
    have ha0 : c013 0 = 0 := rfl; have ha1 : c013 1 = 1 := rfl; have ha2 : c013 2 = 3 := rfl
    have hb0 : c123 0 = 1 := rfl; have hb1 : c123 1 = 2 := rfl; have hb2 : c123 2 = 3 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv0 (r3 0), hv0 (r3 1), hv0 (r3 2)]; ring
  have ha_zero : a = 0 := by
    have := h3 r2 c034; have := h3 r3 c013
    exact le_antisymm (by nlinarith) (by nlinarith)
  have hd024 : (M.submatrix r2 c024).det = -b * (M.submatrix r2 c234).det := by
    have ha0 : c024 0 = 0 := rfl; have ha1 : c024 1 = 2 := rfl; have ha2 : c024 2 = 4 := rfl
    have hb0 : c234 0 = 2 := rfl; have hb1 : c234 1 = 3 := rfl; have hb2 : c234 2 = 4 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv0 (r2 0), hv0 (r2 1), hv0 (r2 2), ha_zero]; ring
  have hd012 : (M.submatrix r1 c012).det = b * (M.submatrix r1 c123).det := by
    have ha0 : c012 0 = 0 := rfl; have ha1 : c012 1 = 1 := rfl; have ha2 : c012 2 = 2 := rfl
    have hb0 : c123 0 = 1 := rfl; have hb1 : c123 1 = 2 := rfl; have hb2 : c123 2 = 3 := rfl
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, ha0, ha1, ha2, hb0, hb1, hb2]
    rw [hv0 (r1 0), hv0 (r1 1), hv0 (r1 2), ha_zero]; ring
  have := h3 r2 c024; have := h3 r1 c123; nlinarith

private lemma vecCons3_eq_iff {α : Type*} (a₀ a₁ a₂ b₀ b₁ b₂ : α) :
    (![a₀, a₁, a₂] : Fin 3 → α) = ![b₀, b₁, b₂] ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h₀, h₁, h₂⟩ ↦ ?_⟩
  ext x; fin_cases x <;> assumption

private lemma consec_indep_finCycle {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) [NeZero n]
    (h : ∀ i : Fin n, LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate n).symm i), fun r ↦ M r i, fun r ↦ M r (finRotate n i)])
    (k : Fin n) :
    ∀ i : Fin n, LinearIndependent ℝ
      ![fun r ↦ (M.submatrix id (finCycle k)) r ((finRotate n).symm i),
        fun r ↦ (M.submatrix id (finCycle k)) r i,
        fun r ↦ (M.submatrix id (finCycle k)) r (finRotate n i)] := by
  intro i
  have hp :
      ![fun r ↦ (M.submatrix id (finCycle k)) r ((finRotate n).symm i),
        fun r ↦ (M.submatrix id (finCycle k)) r i,
        fun r ↦ (M.submatrix id (finCycle k)) r (finRotate n i)] =
      ![fun r ↦ M r ((finRotate n).symm (i + k)),
        fun r ↦ M r (i + k),
        fun r ↦ M r (finRotate n (i + k))] := by
    rw [vecCons3_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext r; simp only [Matrix.submatrix_apply, id_eq, finCycle_apply, finRotate_symm_apply]
      congr 1; abel
    · ext r; simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
    · ext r; simp only [Matrix.submatrix_apply, id_eq, finCycle_apply, finRotate_apply]
      congr 1; abel
  rw [hp]
  exact h (i + k)

private lemma consec_triple_fin5 {m k : ℕ} (M : Matrix (Fin m) (Fin (k + 5)) ℝ)
    (h : ∀ i : Fin (k + 5), LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate (k + 5)).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate (k + 5) i)]) :
    LinearIndependent ℝ ![M.col 0, M.col 1, M.col 2] ∧
    LinearIndependent ℝ ![M.col 1, M.col 2, M.col 3] ∧
    LinearIndependent ℝ ![M.col 2, M.col 3, M.col 4] := by
  have hk : ∀ (i a b c : Fin (k + 5)),
      (finRotate (k + 5)).symm i = a → i = b → finRotate (k + 5) i = c →
      LinearIndependent ℝ ![M.col a, M.col b, M.col c] := by
    intro i a b c ha hb hc
    subst ha hb hc
    exact h i
  refine ⟨hk 1 0 1 2 (by simp) rfl (by apply Fin.ext; rw [finRotate_apply, Fin.val_add]; simp),
    hk 2 1 2 3 (by {
        apply Fin.ext; rw [finRotate_symm_apply, Fin.val_sub]
        simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.add_one_sub_one, Nat.add_mod_mod]
        rw [show k + 4 + 2 = (k + 5) + 1 by omega]; simp }) rfl
      (by apply Fin.ext; rw [finRotate_apply, Fin.val_add]; simp),
    hk 3 2 3 4 (by {
        apply Fin.ext; rw [finRotate_symm_apply, Fin.val_sub]
        simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.add_one_sub_one, Nat.add_mod_mod]
        rw [show k + 4 + 3 = (k + 5) + 2 by omega]; simp }) rfl
      (by apply Fin.ext; rw [finRotate_apply, Fin.val_add]; simp)⟩

private lemma consec_indep_submatrix_castSucc {m k : ℕ} (M : Matrix (Fin m) (Fin (k + 4)) ℝ)
    (h3 : HasNonnegThreeMinors M)
    (hconsec : ∀ i : Fin (k + 4), LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate (k + 4)).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate (k + 4) i)]) :
    ∀ j : Fin (k + 3), LinearIndependent ℝ
      ![fun r ↦ (M.submatrix id Fin.castSucc) r ((finRotate (k + 3)).symm j),
        fun r ↦ (M.submatrix id Fin.castSucc) r j,
        fun r ↦ (M.submatrix id Fin.castSucc) r (finRotate (k + 3) j)] := by
  intro j
  by_cases hj0 : j = 0
  · rcases hj0 with rfl
    rcases k with _ | k'
    · have hp : ![fun r ↦ (M.submatrix id Fin.castSucc) r ((finRotate 3).symm 0),
          fun r ↦ (M.submatrix id Fin.castSucc) r 0,
          fun r ↦ (M.submatrix id Fin.castSucc) r (finRotate 3 0)] =
          (![fun r ↦ M r ((finRotate 4).symm 1), fun r ↦ M r 1,
            fun r ↦ M r (finRotate 4 1)]) ∘ (finRotate 3).symm := by
        ext x r; fin_cases x <;> rfl
      rw [hp]; exact (hconsec 1).comp _ (finRotate 3).symm.injective
    · let shift : Fin (k' + 5) := ⟨k' + 3, by omega⟩
      let M₁ := M.submatrix id (finCycle shift)
      obtain ⟨t012, t123, t234⟩ := consec_triple_fin5 M₁ (consec_indep_finCycle M hconsec shift)
      have htri := col_indep_triple_023 M₁
        ((hasNonnegThreeMinors_submatrix_finCycle_iff M shift).2 h3) t012 t123 t234
      have hp :
          ![fun r ↦ (M.submatrix id Fin.castSucc) r ((finRotate (k' + 4)).symm 0),
            fun r ↦ (M.submatrix id Fin.castSucc) r 0,
            fun r ↦ (M.submatrix id Fin.castSucc) r (finRotate (k' + 4) 0)] =
          ![M₁.col 0, M₁.col 2, M₁.col 3] := by
        rw [vecCons3_eq_iff]
        refine ⟨?_, ?_, ?_⟩
        · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq, finRotate_symm_apply]
          congr 1; apply Fin.ext
          change (0 - 1 : Fin (k' + 4)).val = ((0 : Fin (k' + 5)) + shift).val
          rw [Fin.val_sub, Fin.val_add]
          simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.add_one_sub_one, Nat.zero_mod,
            add_zero, Nat.mod_succ, zero_add, shift]
          exact (Nat.mod_eq_of_lt (by omega)).symm
        · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq]
          congr 1; apply Fin.ext
          change (0 : Fin (k' + 4)).val = ((2 : Fin (k' + 5)) + shift).val
          rw [Fin.val_add]; simp [shift, show 2 + (k' + 3) = k' + 5 by omega]
        · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq, finRotate_apply]
          congr 1; apply Fin.ext
          change (0 + 1 : Fin (k' + 4)).val = ((3 : Fin (k' + 5)) + shift).val
          rw [Fin.val_add, Fin.val_add]; simp [shift, show 3 + (k' + 3) = (k' + 5) + 1 by omega]
      rw [hp]; exact htri
  · by_cases hjlast : j = Fin.last (k + 2)
    · rcases hjlast with rfl
      rcases k with _ | k'
      · have hp : ![fun r ↦ (M.submatrix id Fin.castSucc) r ((finRotate 3).symm (Fin.last 2)),
            fun r ↦ (M.submatrix id Fin.castSucc) r (Fin.last 2),
            fun r ↦ (M.submatrix id Fin.castSucc) r (finRotate 3 (Fin.last 2))] =
            (![fun r ↦ M r ((finRotate 4).symm 1), fun r ↦ M r 1,
              fun r ↦ M r (finRotate 4 1)]) ∘ finRotate 3 := by
          ext x r; fin_cases x <;> rfl
        rw [hp]; exact (hconsec 1).comp _ (finRotate 3).injective
      · let shift : Fin (k' + 5) := ⟨k' + 1, by omega⟩
        let M₁ := M.submatrix id (finCycle shift)
        obtain ⟨t012, t123, t234⟩ := consec_triple_fin5 M₁ (consec_indep_finCycle M hconsec shift)
        have htri := col_indep_triple_124 M₁
          ((hasNonnegThreeMinors_submatrix_finCycle_iff M shift).2 h3) t012 t123 t234
        have hp :
            ![fun r ↦ (M.submatrix id Fin.castSucc) r
                ((finRotate (k' + 4)).symm (Fin.last (k' + 3))),
              fun r ↦ (M.submatrix id Fin.castSucc) r (Fin.last (k' + 3)),
              fun r ↦ (M.submatrix id Fin.castSucc) r
                (finRotate (k' + 4) (Fin.last (k' + 3)))] =
            ![M₁.col 1, M₁.col 2, M₁.col 4] := by
          rw [vecCons3_eq_iff]
          refine ⟨?_, ?_, ?_⟩
          · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq, finRotate_symm_apply]
            congr 1; apply Fin.ext
            change (Fin.last (k' + 3) - 1 : Fin (k' + 4)).val = ((1 : Fin (k' + 5)) + shift).val
            rw [Fin.val_sub, Fin.val_add]
            simp [shift, show k' + 3 + (k' + 3) = (k' + 4) + (k' + 2) by omega,
              Nat.mod_eq_of_lt (by omega : k' + 2 < k' + 4),
              Nat.mod_eq_of_lt (by omega : 1 + (k' + 1) < k' + 5)]
            omega
          · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq]
            congr 1; apply Fin.ext
            change (Fin.last (k' + 3) : Fin (k' + 4)).val = ((2 : Fin (k' + 5)) + shift).val
            rw [Fin.val_add]
            simp [shift, Nat.mod_eq_of_lt (by omega : 2 + (k' + 1) < k' + 5)]
            omega
          · ext r; simp only [Matrix.col_apply, Matrix.submatrix_apply, id_eq, finRotate_apply]
            congr 1; apply Fin.ext
            change (Fin.last (k' + 3) + 1 : Fin (k' + 4)).val = ((4 : Fin (k' + 5)) + shift).val
            rw [Fin.val_add, Fin.val_add]; simp [shift, show 4 + (k' + 1) = k' + 5 by omega]
        rw [hp]; exact htri
    · have hp :
          ![fun r ↦ (M.submatrix id Fin.castSucc) r ((finRotate (k + 3)).symm j),
            fun r ↦ (M.submatrix id Fin.castSucc) r j,
            fun r ↦ (M.submatrix id Fin.castSucc) r (finRotate (k + 3) j)] =
          ![fun r ↦ M r ((finRotate (k + 4)).symm j.castSucc),
            fun r ↦ M r j.castSucc,
            fun r ↦ M r (finRotate (k + 4) j.castSucc)] := by
        rw [vecCons3_eq_iff]
        refine ⟨?_, rfl, ?_⟩
        · ext r; simp only [Matrix.submatrix_apply, id_eq, finRotate_symm_apply]
          congr 1; apply Fin.ext
          have hjpos : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne hj0
          have hjc0 : j.castSucc ≠ 0 := Fin.ne_of_val_ne (by simp [hjpos])
          rw [Fin.val_castSucc, Fin.val_sub_one_of_ne_zero hj0,
            Fin.val_sub_one_of_ne_zero hjc0, Fin.val_castSucc]
        · ext r; simp only [Matrix.submatrix_apply, id_eq, finRotate_apply]
          congr 1; apply Fin.ext
          have hjlt : j < Fin.last (k + 2) := lt_of_le_of_ne (Fin.le_last j) hjlast
          have hjclt : j.castSucc < Fin.last (k + 3) := by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]
            exact (Fin.lt_def.1 hjlt).trans (by omega)
          rw [Fin.val_castSucc, Fin.val_add_one_of_lt hjlt,
            Fin.val_add_one_of_lt hjclt, Fin.val_castSucc]
      rw [hp]; exact hconsec j.castSucc

private lemma submatrix_succAbove_eq_finCycle_castSucc {m k : ℕ}
    (M : Matrix (Fin m) (Fin (k + 4)) ℝ) (i : Fin (k + 4)) :
    let shift : Fin (k + 3) := -⟨i.1 % (k + 3), Nat.mod_lt _ (by omega)⟩
    M.submatrix id i.succAbove =
      ((M.submatrix id (finCycle (i + 1))).submatrix id Fin.castSucc).submatrix id
        (finCycle shift) := by
  intro shift
  ext r j
  simp only [Matrix.submatrix_apply, id_eq, finCycle_apply]
  congr 1; apply Fin.ext
  have hi : i.1 < k + 4 := i.isLt; have hj : j.1 < k + 3 := j.isLt
  have hi1_val : ((i + 1 : Fin (k + 4)) : ℕ) = (i.1 + 1) % (k + 4) := by
    rw [Fin.val_add, Fin.val_one']; simp [Nat.mod_eq_of_lt (by omega : 1 < k + 4)]
  by_cases hilast : i.1 = k + 3
  · have hsh0 : shift = 0 := by
      apply Fin.ext; dsimp [shift]; rw [Fin.val_neg]; simp [hilast]
    rw [hsh0, add_zero, Fin.val_add, Fin.val_castSucc, hi1_val,
      show i = Fin.last (k + 3) from Fin.ext hilast, Fin.succAbove_last]
    have h4m : (k + 3 + 1) % (k + 4) = 0 := by
      have : k + 3 + 1 = k + 4 := by omega
      rw [this, Nat.mod_self]
    simp [h4m, Nat.mod_eq_of_lt (by omega : j.1 < k + 4)]
  · have himod : i.1 % (k + 3) = i.1 := Nat.mod_eq_of_lt (by omega)
    have h1mod : (i.1 + 1) % (k + 4) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hi0 : i.1 = 0
    · have hsh0 : shift = 0 := by
        apply Fin.ext; dsimp [shift]; rw [Fin.val_neg]; simp [hi0]
      rw [hsh0, add_zero]
      rw [show (i.succAbove j).1 = j.1 + 1 from by
        rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc]; omega)]; rfl]
      rw [Fin.val_add, Fin.val_castSucc, hi1_val, h1mod, hi0]
      simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 4)]
    · have hsh_val : shift.1 = k + 3 - i.1 := by
        dsimp [shift]; rw [Fin.val_neg]
        simp only [Fin.ext_iff, Fin.val_zero, himod, hi0, ↓reduceIte]
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_add, hsh_val, hi1_val, h1mod]
      by_cases hji : j.1 < i.1
      · rw [show (i.succAbove j).1 = j.1 from by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; exact hji)]
          rfl]
        have hsub : (j.1 + (k + 3 - i.1)) % (k + 3) = j.1 + (k + 3 - i.1) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have htot : j.1 + (k + 3 - i.1) + (i.1 + 1) = j.1 + (k + 4) := by omega
        rw [htot, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 < k + 4)]
      · rw [show (i.succAbove j).1 = j.1 + 1 from by
          rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def, Fin.val_castSucc]; omega)]; rfl]
        have hsub : (j.1 + (k + 3 - i.1)) % (k + 3) = j.1 - i.1 := by
          have : j.1 + (k + 3 - i.1) = (j.1 - i.1) + (k + 3) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - i.1 < k + 3)]
        rw [hsub]
        have htot : j.1 - i.1 + (i.1 + 1) = j.1 + 1 := by omega
        rw [htot, Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 4)]

/-- If every 3 cyclically consecutive columns of `M` are linearly independent and
`HasNonnegThreeMinors M` with `3 ≤ M.rank`, then every 3 distinct columns are linearly
independent. -/
theorem col_indep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (h3 : HasNonnegThreeMinors M) (hrank : 3 ≤ M.rank)
    (hconsec : ∀ i : Fin n, LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate n).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate n i)]) :
    ∀ c : Fin 3 ↪ Fin n, LinearIndependent ℝ (fun a r ↦ M r (c a)) := by
  have hn : 3 ≤ n := hrank.trans (by simpa using M.rank_le_card_width)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hrank hn
  induction k with
  | zero =>
    intro c
    let τ : Fin 3 ≃ Fin 3 :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).2 ⟨c.injective, rfl⟩)
    have hp : (fun a r ↦ M r (c a)) =
        (![fun r ↦ M r ((finRotate 3).symm 1), fun r ↦ M r 1,
          fun r ↦ M r (finRotate 3 1)]) ∘ τ := by
      ext a r
      simp only [Function.comp_apply, τ, Equiv.ofBijective_apply]
      generalize hx : c a = x
      fin_cases x <;> dsimp only [] <;> rfl
    rw [hp]
    exact (hconsec 1).comp τ τ.injective
  | succ k ih =>
    intro c
    have hex : ∃ i : Fin (k + 4), i ∉ Set.range c := by
      have hcard : (Finset.univ.image c).card < (Finset.univ : Finset (Fin (k + 4))).card := by
        rw [Finset.card_image_of_injective _ c.injective]; simp
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      exact ⟨i, by simpa using hi⟩
    obtain ⟨i, hi⟩ := hex
    choose c'f hc'f using fun a : Fin 3 ↦
      Fin.exists_succAbove_eq (fun h : c a = i ↦ hi ⟨a, h⟩)
    let c' : Fin 3 ↪ Fin (k + 3) := ⟨c'f, fun a b hab ↦
      c.injective ((hc'f a).symm.trans ((congrArg i.succAbove hab).trans (hc'f b)))⟩
    let M' := M.submatrix id i.succAbove
    have hconsec' : ∀ j : Fin (k + 3), LinearIndependent ℝ
        ![fun r ↦ M' r ((finRotate (k + 3)).symm j),
          fun r ↦ M' r j,
          fun r ↦ M' r (finRotate (k + 3) j)] := by
      rw [show M' = ((M.submatrix id (finCycle (i + 1))).submatrix id Fin.castSucc).submatrix id
          (finCycle _) from submatrix_succAbove_eq_finCycle_castSucc M i]
      exact consec_indep_finCycle _ (consec_indep_submatrix_castSucc _
        ((hasNonnegThreeMinors_submatrix_finCycle_iff M (i + 1)).2 h3)
        (consec_indep_finCycle M hconsec (i + 1))) _
    have hc_eq : (fun a r ↦ M r (c a)) = (fun a r ↦ M' r (c' a)) := by
      ext a r
      exact congrArg (M r) (hc'f a).symm
    rw [hc_eq]
    exact ih M' (hasNonnegThreeMinors_submatrix_succAbove h3 i) hconsec' c'

/-- For a `3 × n` matrix of rank `3` with nonnegative `3 × 3` minors, consecutive triple linear
independence implies `HasPosMaximalThreeMinors`. -/
theorem hasPosMaximalThreeMinors_of_consecutive_linearIndependent {n : ℕ}
    (M : Matrix (Fin 3) (Fin n) ℝ) (h3 : HasNonnegThreeMinors M) (hrank : M.rank = 3)
    (hconsec : ∀ i : Fin n, LinearIndependent ℝ
      ![fun r ↦ M r ((finRotate n).symm i),
        fun r ↦ M r i,
        fun r ↦ M r (finRotate n i)]) :
    HasPosMaximalThreeMinors M := by
  intro c
  have hli := col_indep M h3 (by omega) hconsec c.toEmbedding
  have hne : (M.submatrix id c).det ≠ 0 := by
    intro hz
    let A := M.submatrix id c
    have hliA : LinearIndependent ℝ A.col := hli
    have hrankA : 3 ≤ A.rank := by
      rw [Matrix.rank_eq_finrank_span_cols]
      change 3 ≤ Set.finrank ℝ (Set.range A.col)
      rw [← linearIndependent_iff_card_eq_finrank_span.1 hliA]
      simp
    have hlt : A.rank < 3 := by
      by_contra hge
      obtain ⟨r0, c0, hne'⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 (not_lt.1 hge)
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective r0 ((Fintype.bijective_iff_injective_and_card r0).2 ⟨r0.injective, rfl⟩)
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective c0 ((Fintype.bijective_iff_injective_and_card c0).2 ⟨c0.injective, rfl⟩)
      have hm : A.submatrix r0 c0 = (A.submatrix id τ).submatrix σ id := by
        ext x y; simp [σ, τ]
      rw [hm, Matrix.det_permute, Matrix.det_permute', hz] at hne'; simp at hne'
    omega
  exact lt_of_le_of_ne ((hasNonnegThreeMinors_fin3_iff M).1 h3 c) hne.symm

/-- Structural induction principle for `Corollary 5.3`: every nonnegative `3 × n` matrix of rank `3`
with nonnegative `3 × 3` minors reduces by deleting columns that are nonnegative combinations of
their two cyclic neighbors to a nonnegative `3 × n'` matrix with `HasPosMaximalThreeMinors` and
rank `3`. -/
theorem cor_3x3_pos_induction (P : ∀ n : ℕ, Matrix (Fin 3) (Fin n) ℝ → Prop)
    (hbase : ∀ {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ),
      (∀ r c, 0 ≤ M r c) → HasPosMaximalThreeMinors M → M.rank = 3 → P n M)
    (hstep : ∀ {n : ℕ} (M : Matrix (Fin 3) (Fin (n + 4)) ℝ) (i : Fin (n + 4)) (a b : ℝ),
      0 ≤ a → 0 ≤ b →
      (∀ r, M r i = a * M r ((finRotate (n + 4)).symm i) + b * M r (finRotate (n + 4) i)) →
      P (n + 3) (M.submatrix id i.succAbove) → P (n + 4) M)
    {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ) (hM : ∀ r c, 0 ≤ M r c)
    (h3 : HasNonnegThreeMinors M) (hrank : M.rank = 3) : P n M := by
  have hn : 3 ≤ n := hrank ▸ (by simpa using M.rank_le_card_width)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    refine hbase M hM (fun c ↦ ?_) hrank
    rw [orderEmb_fin3_eq_id c]
    have hdet : M.det ≠ 0 := by
      intro hz
      have hlt : M.rank < 3 := by
        by_contra hge
        obtain ⟨r0, c0, hne⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.1 (not_lt.1 hge)
        let σ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective r0 ((Fintype.bijective_iff_injective_and_card r0).2 ⟨r0.injective, rfl⟩)
        let τ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective c0 ((Fintype.bijective_iff_injective_and_card c0).2 ⟨c0.injective, rfl⟩)
        have hm : M.submatrix r0 c0 = (M.submatrix id τ).submatrix σ id := by
          ext x y; simp [σ, τ]
        rw [hm, Matrix.det_permute, Matrix.det_permute', hz] at hne; simp at hne
      omega
    exact lt_of_le_of_ne ((hasNonnegThreeMinors_fin3_iff M).1 h3 (RelEmbedding.refl (· ≤ ·)))
      hdet.symm
  | succ k ih =>
    by_cases hpos : HasPosMaximalThreeMinors M
    · exact hbase M hM hpos hrank
    · by_cases hzero : ∃ i : Fin (k + 4), M.col i = 0
      · obtain ⟨i, hi⟩ := hzero
        obtain ⟨hcomb, hrk⟩ := col_rem_zero_col M i hi
        exact hstep M i 0 0 le_rfl le_rfl hcomb (ih (M.submatrix id i.succAbove)
          (fun r c ↦ hM r _) (hasNonnegThreeMinors_submatrix_succAbove h3 i) (hrk.trans hrank))
      · push Not at hzero
        have hnotconsec : ¬ ∀ i : Fin (k + 4), LinearIndependent ℝ
            ![fun r ↦ M r ((finRotate (k + 4)).symm i),
              fun r ↦ M r i,
              fun r ↦ M r (finRotate (k + 4) i)] := fun hc ↦
          hpos (hasPosMaximalThreeMinors_of_consecutive_linearIndependent M h3 hrank hc)
        push Not at hnotconsec
        obtain ⟨i, hdep⟩ := hnotconsec
        obtain ⟨⟨a, ha, b, hb, hcomb⟩, hrk⟩ := col_rem M hM h3 (by omega) i (hzero _) (hzero _) hdep
        exact hstep M i a b ha hb hcomb (ih (M.submatrix id i.succAbove)
          (fun r c ↦ hM r _) (hasNonnegThreeMinors_submatrix_succAbove h3 i) (hrk.trans hrank))

private lemma fin3_fin4_perm_contradiction (M₁ : Matrix (Fin 3) (Fin 4) ℝ)
    (hM₁ : ∀ r c, 0 ≤ M₁ r c)
    (hc012 : 0 < M₁ 0 0 * M₁ 1 1 * M₁ 2 2 - M₁ 0 0 * M₁ 1 2 * M₁ 2 1 -
      M₁ 0 1 * M₁ 1 0 * M₁ 2 2 + M₁ 0 1 * M₁ 1 2 * M₁ 2 0 +
      M₁ 0 2 * M₁ 1 0 * M₁ 2 1 - M₁ 0 2 * M₁ 1 1 * M₁ 2 0)
    (hc023 : 0 < M₁ 0 0 * M₁ 1 2 * M₁ 2 3 - M₁ 0 0 * M₁ 1 3 * M₁ 2 2 -
      M₁ 0 2 * M₁ 1 0 * M₁ 2 3 + M₁ 0 2 * M₁ 1 3 * M₁ 2 0 +
      M₁ 0 3 * M₁ 1 0 * M₁ 2 2 - M₁ 0 3 * M₁ 1 2 * M₁ 2 0)
    (p0 p1 p2 : Fin 4) (hp0ne : p0 ≠ 3) (hp1ne : p1 ≠ 3) (hp2ne : p2 ≠ 3)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (he0 : ∀ r ≠ 0, M₁ r p0 = 0) (he1 : ∀ r ≠ 1, M₁ r p1 = 0) (he2 : ∀ r ≠ 2, M₁ r p2 = 0)
    (hm0 : 0 < M₁ 0 p0) (hm1 : 0 < M₁ 1 p1) (hm2 : 0 < M₁ 2 p2) : False := by
  have hlt3 : ∀ x : Fin 4, x ≠ 3 → x = 0 ∨ x = 1 ∨ x = 2 := fun x hx ↦ by fin_cases x <;> simp_all
  rcases hlt3 p0 hp0ne with rfl | rfl | rfl <;> rcases hlt3 p1 hp1ne with rfl | rfl | rfl <;>
    rcases hlt3 p2 hp2ne with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hp01
    | exact absurd rfl hp02
    | exact absurd rfl hp12
    | (simp only [he0 1 (by decide), he0 2 (by decide), he1 0 (by decide), he1 2 (by decide),
         he2 0 (by decide), he2 1 (by decide), zero_mul, mul_zero, sub_zero, add_zero,
         zero_sub, zero_add] at hc012 hc023
       nlinarith [hm0, hm1, hm2, mul_pos hm0 hm1, mul_pos hm0 hm2, mul_pos hm1 hm2,
         mul_pos (mul_pos hm0 hm1) hm2, hM₁ 0 3, hM₁ 1 3, hM₁ 2 3])

/-- Counterexample showing that a same-width (`3 × 4`) generator with strictly positive `3 × 3`
minors need not exist in general: `M = [e_0 | e_0 | e_1 | e_2]` is nonnegative of rank `3` with
nonnegative `3 × 3` minors, yet no nonnegative `3 × 4` matrix `M'` with `HasPosMaximalThreeMinors`
contains all columns of `M` in the nonnegative cone of its columns. -/
theorem exists_fin3_fin4_no_same_width_posThreeMinors_cone :
    ∃ M : Matrix (Fin 3) (Fin 4) ℝ,
      (∀ r c, 0 ≤ M r c) ∧
      HasNonnegThreeMinors M ∧
      M.rank = 3 ∧
      ¬ ∃ M' : Matrix (Fin 3) (Fin 4) ℝ,
        (∀ r c, 0 ≤ M' r c) ∧
        HasPosMaximalThreeMinors M' ∧
        ∀ c : Fin 4, ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧
          ∀ r : Fin 3, (∑ j : Fin 4, w j * M' r j) = M r c := by
  let M : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun r c ↦
    if (c = 0 ∨ c = 1) ∧ r = 0 then 1
    else if c = 2 ∧ r = 1 then 1
    else if c = 3 ∧ r = 2 then 1
    else 0
  refine ⟨M, fun r c ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases r <;> fin_cases c <;> simp [M]
  · rw [hasNonnegThreeMinors_fin3_iff]
    intro c
    have hlt1 : c 0 < c 1 := c.strictMono (by decide)
    have hlt2 : c 1 < c 2 := c.strictMono (by decide)
    by_cases h01 : c 0 = 0 ∧ c 1 = 1
    · rw [Matrix.det_zero_of_column_eq (by decide : (0 : Fin 3) ≠ 1) fun r ↦ by
        simp [M, h01.1, h01.2]]
    · have hc1 : c 1 = 2 := by
        by_contra hne; apply h01
        have := (c 2).isLt; have : (c 0 : ℕ) < c 1 := hlt1; have : (c 1 : ℕ) < c 2 := hlt2
        have h1ne : (c 1 : ℕ) ≠ 2 := fun h ↦ hne (Fin.ext h)
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have hc2 : c 2 = 3 := Fin.ext (by
        have := (c 2).isLt; have : (c 1 : ℕ) < c 2 := hlt2; omega)
      have hc0 : c 0 = 0 ∨ c 0 = 1 := by
        have : (c 0 : ℕ) < c 1 := hlt1; rw [hc1] at this
        rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : (c 0 : ℕ) < 2) with h | h
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext h
      have hid : M.submatrix id c = 1 := by
        rcases hc0 with hc0 | hc0 <;>
          (ext r j; fin_cases r <;> fin_cases j <;> simp [M, hc0, hc1, hc2])
      rw [hid, Matrix.det_one]; norm_num
  · refine le_antisymm (by simpa using M.rank_le_card_height) ?_
    let c : Fin 3 ↪ Fin 4 := ⟨![1, 2, 3], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
    have hdet : (M.submatrix id c).det ≠ 0 := by
      have hid : M.submatrix id c = 1 := by ext r j; fin_cases r <;> fin_cases j <;> rfl
      rw [hid, Matrix.det_one]; norm_num
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
      ⟨(RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding, c, hdet⟩
  · rintro ⟨M', hM', hpos, hcone⟩
    have hbasis : ∀ k : Fin 3, ∃ j : Fin 4, 0 < M' k j ∧ ∀ r ≠ k, M' r j = 0 := by
      intro k
      obtain ⟨w, hw, hsum⟩ := hcone k.succ
      have hk1 : ∑ j : Fin 4, w j * M' k j = 1 := by
        rw [hsum k]; fin_cases k <;> simp [M]
      have hex : ∃ j : Fin 4, 0 < w j * M' k j := by
        by_contra hcon; push Not at hcon
        have hle : ∑ j : Fin 4, w j * M' k j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hcon j
        linarith
      obtain ⟨j, hj⟩ := hex
      have hwj : 0 < w j := by
        by_contra hle; have : w j = 0 := le_antisymm (not_lt.1 hle) (hw j); simp [this] at hj
      have hmk : 0 < M' k j := by
        by_contra hle; have : M' k j = 0 := le_antisymm (not_lt.1 hle) (hM' k j); simp [this] at hj
      refine ⟨j, hmk, fun r hr ↦ ?_⟩
      have hsr : ∑ j' : Fin 4, w j' * M' r j' = 0 := by
        rw [hsum r]; fin_cases k <;> fin_cases r <;> simp_all [M]
      have hge : ∀ j' ∈ Finset.univ, 0 ≤ w j' * M' r j' := fun j' _ ↦ mul_nonneg (hw j') (hM' r j')
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hge).1 hsr j (Finset.mem_univ j)
      exact (mul_eq_zero.1 hterm).resolve_left hwj.ne'
    obtain ⟨j0, hj0pos, hj0z⟩ := hbasis 0
    obtain ⟨j1, hj1pos, hj1z⟩ := hbasis 1
    obtain ⟨j2, hj2pos, hj2z⟩ := hbasis 2
    have hj01 : j0 ≠ j1 := fun h ↦ by have := hj1z 0 (by decide); rw [← h] at this; linarith
    have hj02 : j0 ≠ j2 := fun h ↦ by have := hj2z 0 (by decide); rw [← h] at this; linarith
    have hj12 : j1 ≠ j2 := fun h ↦ by have := hj2z 1 (by decide); rw [← h] at this; linarith
    have hex3 : ∃ j3 : Fin 4, j3 ≠ j0 ∧ j3 ≠ j1 ∧ j3 ≠ j2 := by
      have hcard : ({j0, j1, j2} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
        have h1 := Finset.card_insert_le j0 ({j1, j2} : Finset (Fin 4))
        have h2 := Finset.card_insert_le j1 ({j2} : Finset (Fin 4))
        simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h1 h2 ⊢; omega
      obtain ⟨j3, _, hj3⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj3
      exact ⟨j3, hj3.1, hj3.2.1, hj3.2.2⟩
    obtain ⟨j3, h30, h31, h32⟩ := hex3
    let sh : Fin 4 := j3 + 1
    let M₁ := M'.submatrix id (finCycle sh)
    have hM₁ : ∀ r c, 0 ≤ M₁ r c := fun r c ↦ hM' r _
    have hpos₁ : HasPosMaximalThreeMinors M₁ :=
      (hasPosMaximalThreeMinors_submatrix_finCycle_iff M' sh).2 hpos
    obtain ⟨p0, hp0d⟩ : ∃ p0 : Fin 4, p0 = (finCycle sh).symm j0 := ⟨_, rfl⟩
    obtain ⟨p1, hp1d⟩ : ∃ p1 : Fin 4, p1 = (finCycle sh).symm j1 := ⟨_, rfl⟩
    obtain ⟨p2, hp2d⟩ : ∃ p2 : Fin 4, p2 = (finCycle sh).symm j2 := ⟨_, rfl⟩
    have hp3 : (finCycle sh) 3 = j3 := by
      simp only [finCycle_apply, sh]; rw [Fin.ext_iff, Fin.val_add]; simp only [Fin.val_add]
      have := j3.isLt; omega
    have hp0ne : p0 ≠ 3 := fun h ↦ h30 (by
      rw [← hp3, ← h, hp0d]; exact (finCycle sh).apply_symm_apply j0)
    have hp1ne : p1 ≠ 3 := fun h ↦ h31 (by
      rw [← hp3, ← h, hp1d]; exact (finCycle sh).apply_symm_apply j1)
    have hp2ne : p2 ≠ 3 := fun h ↦ h32 (by
      rw [← hp3, ← h, hp2d]; exact (finCycle sh).apply_symm_apply j2)
    have hp01 : p0 ≠ p1 := fun h ↦ hj01
      ((finCycle sh).symm.injective (hp0d.symm.trans (h.trans hp1d)))
    have hp02 : p0 ≠ p2 := fun h ↦ hj02
      ((finCycle sh).symm.injective (hp0d.symm.trans (h.trans hp2d)))
    have hp12 : p1 ≠ p2 := fun h ↦ hj12
      ((finCycle sh).symm.injective (hp1d.symm.trans (h.trans hp2d)))
    have hc012 : 0 < (M₁.submatrix id (orderEmbFin3 (by decide : (0 : Fin 4) < 1)
        (by decide : (1 : Fin 4) < 2))).det := hpos₁ _
    have hc023 : 0 < (M₁.submatrix id (orderEmbFin3 (by decide : (0 : Fin 4) < 2)
        (by decide : (2 : Fin 4) < 3))).det := hpos₁ _
    have he0 : ∀ r ≠ 0, M₁ r p0 = 0 := fun r hr ↦ by
      change M' r (finCycle sh p0) = 0; rw [hp0d, (finCycle sh).apply_symm_apply]; exact hj0z r hr
    have he1 : ∀ r ≠ 1, M₁ r p1 = 0 := fun r hr ↦ by
      change M' r (finCycle sh p1) = 0; rw [hp1d, (finCycle sh).apply_symm_apply]; exact hj1z r hr
    have he2 : ∀ r ≠ 2, M₁ r p2 = 0 := fun r hr ↦ by
      change M' r (finCycle sh p2) = 0; rw [hp2d, (finCycle sh).apply_symm_apply]; exact hj2z r hr
    have hm0 : 0 < M₁ 0 p0 := by
      change 0 < M' 0 (finCycle sh p0); rwa [hp0d, (finCycle sh).apply_symm_apply]
    have hm1 : 0 < M₁ 1 p1 := by
      change 0 < M' 1 (finCycle sh p1); rwa [hp1d, (finCycle sh).apply_symm_apply]
    have hm2 : 0 < M₁ 2 p2 := by
      change 0 < M' 2 (finCycle sh p2); rwa [hp2d, (finCycle sh).apply_symm_apply]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq] at hc012 hc023
    have h0' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)) 0 = 0 := rfl
    have h1' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)) 1 = 1 := rfl
    have h2' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)) 2 = 2 := rfl
    have g0' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)) 0 = 0 := rfl
    have g1' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)) 1 = 2 := rfl
    have g2' :
        (orderEmbFin3 (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)) 2 = 3 := rfl
    rw [h0', h1', h2'] at hc012; rw [g0', g1', g2'] at hc023
    exact fin3_fin4_perm_contradiction M₁ hM₁ hc012 hc023 p0 p1 p2 hp0ne hp1ne hp2ne hp01 hp02 hp12
      he0 he1 he2 hm0 hm1 hm2

end Papers.arxiv_2503_19275

