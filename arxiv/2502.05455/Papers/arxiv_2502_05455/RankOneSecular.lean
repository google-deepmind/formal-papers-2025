module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Exactly solvable
   multicomponent spinless fermions", arXiv:2502.05455 (v2), https://arxiv.org/abs/2502.05455v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RankOnePerturbation
public import PaperLib.Analysis.Matrix.SecularPerturbation
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Unsorted Rank-One Secular Eigenvalue & Eigenvector Bridge

Bridges `PaperLib.Analysis.Matrix.RankOnePerturbation` and
`PaperLib.Analysis.Matrix.SecularPerturbation` from strictly ordered diagonal matrices to
arbitrary injective diagonal entries `d : Fin n → ℝ` and generalized non-symmetric rank-one
perturbations `diagonal d ± vecMulVec a b` (`a k * b k = w k > 0`).

## Main declarations

* `rankOneAddSortedEig`, `rankOneAddSortedEig_charDet_iff`, `rankOneAdd_orth_rows`,
  `rankOneAdd_spectral_entry`, `rankOneAdd_sum_inv_eig_normSq`: sorted interlacing eigenvalues,
  characteristic determinant equivalence, eigenvector completeness, spectral reconstruction, and
  Sherman–Morrison inverse trace for `diagonal d + vecMulVec a b`.
* `rankOneSubSortedEig`, `rankOneSubSortedEig_gt_of_lt_one`,
  `rankOneSubSortedEig_zero_eq_of_eq_one`, `rankOneSubSortedEig_zero_lt_of_one_lt`,
  `rankOneSubSortedEig_charDet_iff`, `rankOneSub_orth_rows`, `rankOneSub_spectral_entry`,
  `rankOneSub_sum_inv_eig_normSq`: sorted interlacing eigenvalues, lower bounds and zero
  classification, characteristic determinant equivalence, eigenvector completeness, spectral
  reconstruction, and Sherman–Morrison inverse trace for `diagonal d - vecMulVec a b`.

## Source correspondence

Supports the eigenvalue/eigenvector analysis of `F(p)` in `(I.3.14)` (`main.tex:246`), `F(c)` in
`(I.4.15)` (`main.tex:431`), `F^(1)(α, β)` in `(II.3.7)` (`main.tex:683`), and `F^(2)(α, β)`
in `(II.3.12)` (`main.tex:793`) of `arXiv:2502.05455v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2502_05455

section SharedHelpers

variable {n : ℕ}

private lemma strictMono_sort_comp {d : Fin n → ℝ} (hd : Function.Injective d) :
    StrictMono (d ∘ Tuple.sort d) :=
  (Tuple.monotone_sort d).strictMono_of_injective (hd.comp (Tuple.sort d).injective)

private lemma rev_sort_strictAnti {d : Fin n → ℝ} (hd : Function.Injective d) :
    StrictAnti (fun k : Fin n ↦ d (Tuple.sort d (Fin.rev k))) :=
  fun _ _ h ↦ strictMono_sort_comp hd (Fin.rev_lt_rev.mpr h)

private lemma sqrt_ne_zero_of_pos {w : Fin n → ℝ} (hw : ∀ k, 0 < w k)
    (f : Fin n → Fin n) (k : Fin n) : Real.sqrt (w (f k)) ≠ 0 :=
  (Real.sqrt_pos.mpr (hw (f k))).ne'

private lemma orth_rows_of_orth_cols (q : Fin n → Fin n → ℝ)
    (hcol : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (i i' : Fin n) :
    ∑ j : Fin n, q j i * q j i' = if i = i' then 1 else 0 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ q j k
  have hQQt : Q * Qᵀ = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Q, dotProduct, Matrix.transpose_apply] using hcol r s
  have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQt
  simpa [Q, Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply] using
    congr_fun (congr_fun hQtQ i) i'

private lemma parseval_of_orth_rows (q : Fin n → Fin n → ℝ)
    (hrow : ∀ i i', ∑ j : Fin n, q j i * q j i' = if i = i' then 1 else 0)
    (v z : Fin n → ℝ) :
    v ⬝ᵥ z = ∑ j : Fin n, (q j ⬝ᵥ v) * (q j ⬝ᵥ z) := by
  have hrhs : ∑ j : Fin n, (q j ⬝ᵥ v) * (q j ⬝ᵥ z) =
      ∑ i : Fin n, ∑ k : Fin n, (∑ j : Fin n, q j i * q j k) * (v i * z k) := by
    simp_rw [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrhs]
  simp_rw [hrow]
  simp [dotProduct]

private lemma spectral_entry_of_orth_rows (A : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (q : Fin n → Fin n → ℝ) (heig : ∀ j, A *ᵥ q j = ξ j • q j)
    (hrow : ∀ i i', ∑ j : Fin n, q j i * q j i' = if i = i' then 1 else 0) (i i' : Fin n) :
    ∑ j : Fin n, ξ j * q j i * q j i' = A i i' := by
  have he : ∀ j, ∑ k, A i k * q j k = ξ j * q j i := fun j ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (heig j) i
  calc ∑ j, ξ j * q j i * q j i'
      = ∑ j, (∑ k, A i k * q j k) * q j i' := by simp_rw [he]
    _ = ∑ k, A i k * (∑ j, q j k * q j i') := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = A i i' := by simp [hrow]

private lemma inv_trace_of_orth_system (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ N : Fin n → ℝ) (q : Fin n → Fin n → ℝ) (v z : Fin n → ℝ)
    (hAsym : Aᵀ = A) (hAz : A *ᵥ z = v) (heig : ∀ j, A *ᵥ q j = ξ j • q j)
    (hrow : ∀ i i', ∑ j, q j i * q j i' = if i = i' then 1 else 0)
    (hξ_ne : ∀ j, ξ j ≠ 0) (hqv : ∀ j, (q j ⬝ᵥ v) ^ 2 = (N j)⁻¹) :
    ∑ j : Fin n, (ξ j * N j)⁻¹ = v ⬝ᵥ z := by
  have hqz : ∀ j, q j ⬝ᵥ z = (q j ⬝ᵥ v) / ξ j := fun j ↦ by
    apply eq_div_of_mul_eq (hξ_ne j)
    calc (q j ⬝ᵥ z) * ξ j = ξ j * (q j ⬝ᵥ z) := mul_comm _ _
      _ = (ξ j • q j) ⬝ᵥ z := by rw [smul_dotProduct, smul_eq_mul]
      _ = (A *ᵥ q j) ⬝ᵥ z := by rw [heig j]
      _ = (q j ᵥ* Aᵀ) ⬝ᵥ z := by rw [vecMul_transpose]
      _ = q j ⬝ᵥ (A *ᵥ z) := by rw [dotProduct_mulVec, hAsym]
      _ = q j ⬝ᵥ v := by rw [hAz]
  rw [parseval_of_orth_rows q hrow v z]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hqz j, mul_div_assoc', ← sq, hqv j, mul_inv, div_eq_mul_inv, mul_comm]

private lemma det_add_vecMulVec_at_pole_ne_zero {d a b : Fin n → ℝ} (hd : Function.Injective d)
    (hab : ∀ k, a k * b k ≠ 0) (k : Fin n) :
    (diagonal d + vecMulVec a b - d k • (1 : Matrix (Fin n) (Fin n) ℝ)).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have row_k := congr_fun hy_ker k
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, op_smul_eq_smul] at row_k
  have hak : a k ≠ 0 := left_ne_zero_of_mul (hab k)
  have hdot : b ⬝ᵥ y = 0 := by
    have : (b ⬝ᵥ y) * a k = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hak
  have hy_all : ∀ i, i ≠ k → y i = 0 := fun i hik ↦ by
    have row_i := congr_fun hy_ker i
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal,
      Matrix.vecMulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, op_smul_eq_smul, hdot, zero_mul, add_zero]
      at row_i
    have hdi : d i - d k ≠ 0 := sub_ne_zero.mpr fun h ↦ hik (hd h)
    exact (mul_eq_zero.mp (by linarith : (d i - d k) * y i = 0)).resolve_left hdi
  have hbk : b k ≠ 0 := right_ne_zero_of_mul (hab k)
  have hyk : y k = 0 := by
    have hsum : b ⬝ᵥ y = b k * y k := by
      simp only [dotProduct]
      exact Finset.sum_eq_single k (fun i _ hik ↦ by rw [hy_all i hik, mul_zero]) (by simp)
    rw [hdot] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_left hbk
  apply hy_ne; ext i
  by_cases hik : i = k
  · subst hik; exact hyk
  · exact hy_all i hik

end SharedHelpers

section AdditivePerturbation

variable {n : ℕ} {d w : Fin n → ℝ}

/-- Canonical strictly increasing interlacing eigenvalues of `diagonal d + vecMulVec a b`
with `a k * b k = w k > 0` for injective `d : Fin n → ℝ`. -/
def rankOneAddSortedEig (hd : Function.Injective d) (hw : ∀ k, 0 < w k) : Fin n → ℝ :=
  fun j ↦
    Matrix.rankOneAddEig (rev_sort_strictAnti hd)
      (sqrt_ne_zero_of_pos hw (fun k ↦ Tuple.sort d (Fin.rev k))) zero_lt_one (Fin.rev j)

/-- Unfolding lemma for `rankOneAddSortedEig`. -/
theorem rankOneAddSortedEig_def (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    rankOneAddSortedEig hd hw j =
      Matrix.rankOneAddEig
        (fun _ _ h ↦ (Tuple.monotone_sort d).strictMono_of_injective
          (hd.comp (Tuple.sort d).injective) (Fin.rev_lt_rev.mpr h))
        (fun k ↦ (Real.sqrt_pos.mpr (hw (Tuple.sort d (Fin.rev k)))).ne') zero_lt_one
        (Fin.rev j) :=
  (rfl)

/-- The eigenvalues `rankOneAddSortedEig` are strictly increasing. -/
theorem rankOneAddSortedEig_strictMono (hd : Function.Injective d) (hw : ∀ k, 0 < w k) :
    StrictMono (rankOneAddSortedEig hd hw) := by
  intro i j hij
  exact (Matrix.rankOneAddEig_strictAnti (rev_sort_strictAnti hd) _ zero_lt_one).1
    (Fin.rev_lt_rev.mpr hij)

/-- Each additive sorted eigenvalue strictly exceeds the corresponding sorted diagonal entry. -/
theorem rankOneAddSortedEig_gt (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    d (Tuple.sort d j) < rankOneAddSortedEig hd hw j := by
  simpa [rankOneAddSortedEig_def, Fin.rev_rev] using
    Matrix.rankOneAddEig_gt (rev_sort_strictAnti hd)
      (sqrt_ne_zero_of_pos hw (fun k ↦ Tuple.sort d (Fin.rev k))) zero_lt_one (Fin.rev j)

/-- Each additive sorted eigenvalue (except the top one) lies below the next diagonal entry. -/
theorem rankOneAddSortedEig_lt_next (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (j : Fin n) (hj : j.1 + 1 < n) :
    rankOneAddSortedEig hd hw j < d (Tuple.sort d ⟨j.1 + 1, hj⟩) := by
  have hrev_pos : 0 < (Fin.rev j).1 := by simp [Fin.val_rev]; omega
  have hlt := Matrix.rankOneAddEig_lt (rev_sort_strictAnti hd)
    (sqrt_ne_zero_of_pos hw (fun k ↦ Tuple.sort d (Fin.rev k))) zero_lt_one hrev_pos
  have hidx : Fin.rev ⟨(Fin.rev j).1 - 1, by omega⟩ = (⟨j.1 + 1, hj⟩ : Fin n) := by
    ext; simp [Fin.val_rev]; omega
  rw [hidx] at hlt
  exact hlt

/-- Every additive sorted eigenvalue avoids all diagonal poles `d k`. -/
theorem rankOneAddSortedEig_ne_pole (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (j k : Fin n) : d k ≠ rankOneAddSortedEig hd hw j := by
  obtain ⟨k', rfl⟩ := (Tuple.sort d).surjective k
  rcases lt_trichotomy k' j with hlt | h_eq | hgt
  · exact ne_of_lt (((strictMono_sort_comp hd).monotone hlt.le).trans_lt
      (rankOneAddSortedEig_gt hd hw j))
  · exact h_eq ▸ (rankOneAddSortedEig_gt hd hw j).ne
  · have hj_lt : j.1 + 1 < n := by omega
    have hle : (⟨j.1 + 1, hj_lt⟩ : Fin n) ≤ k' := Fin.mk_le_mk.mpr (by omega)
    exact ((rankOneAddSortedEig_lt_next hd hw j hj_lt).trans_le
      ((strictMono_sort_comp hd).monotone hle)).ne'

/-- Secular equation `∑ k, w k / (ξ j - d k) = 1` for every `rankOneAddSortedEig`. -/
theorem rankOneAddSortedEig_secular (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    Matrix.addRationalSecular d w (rankOneAddSortedEig hd hw j) = 1 := by
  have hsec := Matrix.rankOneAddEig_secular (rev_sort_strictAnti hd)
    (sqrt_ne_zero_of_pos hw (fun k ↦ Tuple.sort d (Fin.rev k))) zero_lt_one (Fin.rev j)
  rw [one_mul, Matrix.addRationalSecular_def] at hsec
  rw [Matrix.addRationalSecular_def]
  let e : Fin n ≃ Fin n := Fin.revPerm.trans (Tuple.sort d)
  have he := Equiv.sum_comp e (fun k ↦ w k / (rankOneAddSortedEig hd hw j - d k))
  rw [← he]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hsec
  simp only [e, Equiv.trans_apply, Fin.revPerm_apply, rankOneAddSortedEig_def,
    Real.sq_sqrt (hw _).le]

/-- Determinant factorization for generalized additive rank-one perturbations
`diagonal d + vecMulVec a b - μ • 1` away from diagonal poles. -/
theorem det_add_vecMulVec_diagonal_asymm (d a b : Fin n → ℝ) (μ : ℝ) (hμ : ∀ k, d k ≠ μ) :
    (diagonal d + vecMulVec a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      (∏ k, (d k - μ)) * (1 - Matrix.addRationalSecular d (fun k ↦ a k * b k) μ) := by
  let u : Fin n → ℝ := fun k ↦ -(a k) / (d k - μ)
  have hfac : diagonal d + vecMulVec a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun k ↦ d k - μ) * (1 - vecMulVec u b) := by
    ext i j
    have hne : d i - μ ≠ 0 := sub_ne_zero.mpr (hμ i)
    rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, u]; field_simp; ring
    · simp only [hij, ↓reduceIte, mul_zero, zero_sub, u]; field_simp; ring
  rw [hfac, det_mul, det_diagonal, TauCeti.det_one_sub_vecMulVec]
  congr 2
  simp only [dotProduct, Matrix.addRationalSecular_def, u]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : d k - μ ≠ 0 := sub_ne_zero.mpr (hμ k)
  have hne' : μ - d k ≠ 0 := sub_ne_zero.mpr (hμ k).symm
  field_simp; ring

/-- Exact eigenvalue characterization for any generalized additive rank-one perturbation
`diagonal d + vecMulVec a b` with `∀ k, a k * b k = w k`. -/
theorem rankOneAddSortedEig_charDet_iff (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    {a b : Fin n → ℝ} (hab : ∀ k, a k * b k = w k) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - (diagonal d + vecMulVec a b)).det = 0 ↔
      ∃ j, μ = rankOneAddSortedEig hd hw j := by
  have hneg : μ • (1 : Matrix (Fin n) (Fin n) ℝ) - (diagonal d + vecMulVec a b) =
      -(diagonal d + vecMulVec a b - μ • 1) := by ext i j; simp
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  have hsign : ((-1 : ℝ) ^ n * (diagonal d + vecMulVec a b - μ • 1).det = 0) ↔
      (diagonal d + vecMulVec a b - μ • 1).det = 0 := by simp
  rw [hsign]
  constructor
  · intro hdet
    have hμ : ∀ k, d k ≠ μ := fun k hk ↦ by
      subst hk
      exact det_add_vecMulVec_at_pole_ne_zero hd (fun l ↦ (hab l).symm ▸ (hw l).ne') k hdet
    rw [det_add_vecMulVec_diagonal_asymm d a b μ hμ] at hdet
    have hprod_ne : (∏ k, (d k - μ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hμ k)
    have hsec : Matrix.addRationalSecular d w μ = 1 := by
      have hsub := (mul_eq_zero.mp hdet).resolve_left hprod_ne
      have : (fun k ↦ a k * b k) = w := funext hab
      rw [this] at hsub
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd hsec (by simp [Matrix.addRationalSecular_def])
    · let ds := d ∘ Tuple.sort d
      have hds : StrictMono ds := strictMono_sort_comp hd
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hnot_lt0 : ¬ μ < d (Tuple.sort d ⟨0, hn⟩) := by
        intro hlt
        have hall_neg : ∀ k, w k / (μ - d k) < 0 := fun k ↦ by
          obtain ⟨k', rfl⟩ := (Tuple.sort d).surjective k
          have hk' : d (Tuple.sort d ⟨0, hn⟩) ≤ d (Tuple.sort d k') :=
            hds.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          exact div_neg_of_pos_of_neg (hw _) (by linarith)
        have hsum_neg : Matrix.addRationalSecular d w μ < 0 := by
          rw [Matrix.addRationalSecular_def]
          have hlt_sum := Finset.sum_lt_sum_of_nonempty hne_univ (fun k _ ↦ hall_neg k)
          simpa using hlt_sum
        linarith
      have hex_j : ∃ j : Fin n,
          d (Tuple.sort d j) < μ ∧ ∀ (hj : j.1 + 1 < n), μ < d (Tuple.sort d ⟨j.1 + 1, hj⟩) := by
        have hmem : ∃ j : Fin n, d (Tuple.sort d j) < μ :=
          ⟨⟨0, hn⟩, lt_of_le_of_ne (not_lt.mp hnot_lt0) (hμ (Tuple.sort d ⟨0, hn⟩))⟩
        let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ d (Tuple.sort d j) < μ)
        have hS : S.Nonempty :=
          let ⟨j, hj⟩ := hmem; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let j := S.max' hS
        refine ⟨j, (Finset.mem_filter.mp (S.max'_mem hS)).2, fun hj ↦ ?_⟩
        have hj1_not : ⟨j.1 + 1, hj⟩ ∉ S := fun hm ↦ by
          have hle : (⟨j.1 + 1, hj⟩ : Fin n) ≤ j := Finset.le_max' S ⟨j.1 + 1, hj⟩ hm
          exact absurd hle (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1_not
        exact lt_of_le_of_ne hj1_not (hμ (Tuple.sort d ⟨j.1 + 1, hj⟩)).symm
      obtain ⟨j, hj_gt, hj_lt⟩ := hex_j
      refine ⟨j, ?_⟩
      let ξ := rankOneAddSortedEig hd hw j
      let lamRev : Fin n → ℝ := fun k ↦ d (Tuple.sort d (Fin.rev k))
      let wRev : Fin n → ℝ := fun k ↦ w (Tuple.sort d (Fin.rev k))
      have hwRev : ∀ k, 0 < wRev k := fun k ↦ hw _
      have hsec_rev : Matrix.addRationalSecular lamRev wRev μ = 1 := by
        simpa [Matrix.addRationalSecular_def] using
          (Equiv.sum_comp (Fin.revPerm.trans (Tuple.sort d))
            (fun k ↦ w k / (μ - d k))).trans hsec
      have hξ_rev : Matrix.addRationalSecular lamRev wRev ξ = 1 := by
        simpa [Matrix.addRationalSecular_def] using
          (Equiv.sum_comp (Fin.revPerm.trans (Tuple.sort d))
            (fun k ↦ w k / (ξ - d k))).trans (rankOneAddSortedEig_secular hd hw j)
      by_cases hlast : j.1 + 1 = n
      · have hj_rev0 : Fin.rev j = ⟨0, hn⟩ := by ext; simp [Fin.val_rev]; omega
        have hanti := Matrix.addRationalSecular_strictAntiOn_Ioi (rev_sort_strictAnti hd)
          hwRev hn
        have hμ_mem : μ ∈ Set.Ioi (lamRev ⟨0, hn⟩) := by
          rw [← hj_rev0]; simpa [lamRev, Fin.rev_rev] using hj_gt
        have hξ_mem : ξ ∈ Set.Ioi (lamRev ⟨0, hn⟩) := by
          rw [← hj_rev0]; simpa [lamRev, Fin.rev_rev] using rankOneAddSortedEig_gt hd hw j
        exact hanti.injOn hμ_mem hξ_mem (hsec_rev.trans hξ_rev.symm)
      · have hj_lt_n : j.1 + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt j.2) hlast
        have hrev_pos : 0 < (Fin.rev j).1 := by simp [Fin.val_rev]; omega
        have hanti := Matrix.addRationalSecular_strictAntiOn_Ioo (rev_sort_strictAnti hd)
          hwRev hrev_pos
        have hidx : (⟨(Fin.rev j).1 - 1, by omega⟩ : Fin n) = Fin.rev ⟨j.1 + 1, hj_lt_n⟩ := by
          ext; simp [Fin.val_rev]; omega
        have hμ_mem : μ ∈ Set.Ioo (lamRev (Fin.rev j))
            (lamRev ⟨(Fin.rev j).1 - 1, by omega⟩) := by
          rw [hidx]; simpa [lamRev, Fin.rev_rev] using ⟨hj_gt, hj_lt hj_lt_n⟩
        have hξ_mem : ξ ∈ Set.Ioo (lamRev (Fin.rev j))
            (lamRev ⟨(Fin.rev j).1 - 1, by omega⟩) := by
          rw [hidx]
          simpa [lamRev, Fin.rev_rev] using
            ⟨rankOneAddSortedEig_gt hd hw j, rankOneAddSortedEig_lt_next hd hw j hj_lt_n⟩
        exact hanti.injOn hμ_mem hξ_mem (hsec_rev.trans hξ_rev.symm)
  · rintro ⟨j, rfl⟩
    rw [det_add_vecMulVec_diagonal_asymm d a b _ (fun k ↦ rankOneAddSortedEig_ne_pole hd hw j k)]
    have : (fun k ↦ a k * b k) = w := funext hab
    rw [this, rankOneAddSortedEig_secular hd hw j, sub_self, mul_zero]

/-- If every diagonal entry `d k` is positive, every `rankOneAddSortedEig` is positive. -/
theorem rankOneAddSortedEig_pos_of_pos (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hd_pos : ∀ k, 0 < d k) (j : Fin n) : 0 < rankOneAddSortedEig hd hw j :=
  (hd_pos (Tuple.sort d j)).trans (rankOneAddSortedEig_gt hd hw j)

/-- Normalized eigenvector component for `diagonal d + vecMulVec (√w) (√w)` at `μ`. -/
def rankOneAddOrthVec (d w : Fin n → ℝ) (μ : ℝ) (k : Fin n) : ℝ :=
  (Real.sqrt (w k) / (μ - d k)) / Real.sqrt (∑ l, w l / (μ - d l) ^ 2)

/-- Unfolding lemma for `rankOneAddOrthVec`. -/
theorem rankOneAddOrthVec_def (d w : Fin n → ℝ) (μ : ℝ) (k : Fin n) :
    rankOneAddOrthVec d w μ k =
      (Real.sqrt (w k) / (μ - d k)) / Real.sqrt (∑ l, w l / (μ - d l) ^ 2) :=
  (rfl)

private lemma rankOneAddOrthVec_eq (hw : ∀ k, 0 < w k) (μ : ℝ) :
    rankOneAddOrthVec d w μ = Matrix.rankOneAddEigenvector d (fun k ↦ Real.sqrt (w k)) μ := by
  ext k
  simp only [rankOneAddOrthVec_def, Matrix.rankOneAddEigenvector_def]
  congr 2
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.sq_sqrt (hw l).le]

/-- Eigenvector equation for `rankOneAddOrthVec`. -/
theorem rankOneAddOrthVec_eig (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    (diagonal d + vecMulVec (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k))) *ᵥ
        rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) =
      rankOneAddSortedEig hd hw j • rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) := by
  rw [rankOneAddOrthVec_eq hw]
  simpa using Matrix.rankOneAdd_mulVec_eigenvector (lam := d) (b := fun k ↦ Real.sqrt (w k))
    (α := 1) (μ := rankOneAddSortedEig hd hw j)
    (fun k ↦ rankOneAddSortedEig_ne_pole hd hw j k)
    (by rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneAddSortedEig_secular hd hw j)

/-- Orthonormality of eigenvectors `rankOneAddOrthVec` across modes. -/
theorem rankOneAdd_orth_cols (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (i j : Fin n) :
    rankOneAddOrthVec d w (rankOneAddSortedEig hd hw i) ⬝ᵥ
        rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) =
      if i = j then 1 else 0 := by
  rw [rankOneAddOrthVec_eq hw, rankOneAddOrthVec_eq hw]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · exact Matrix.dotProduct_rankOneAddEigenvector
      ⟨⟨0, hn⟩, (Real.sqrt_pos.mpr (hw ⟨0, hn⟩)).ne'⟩
      (rankOneAddSortedEig_strictMono hd hw).injective
      (fun r k ↦ rankOneAddSortedEig_ne_pole hd hw r k)
      (fun r ↦ by
        rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneAddSortedEig_secular hd hw r) i j

/-- Row completeness of the eigenvectors `rankOneAddOrthVec`. -/
theorem rankOneAdd_orth_rows (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (i i' : Fin n) :
    ∑ j : Fin n,
        rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) i *
          rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) i' =
      if i = i' then 1 else 0 :=
  orth_rows_of_orth_cols (fun j ↦ rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j))
    (rankOneAdd_orth_cols hd hw) i i'

private lemma rankOneAdd_sq_dot (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    (rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) ⬝ᵥ fun k ↦ Real.sqrt (w k)) ^ 2 =
      (∑ l, w l / (rankOneAddSortedEig hd hw j - d l) ^ 2)⁻¹ := by
  rw [rankOneAddOrthVec_eq hw, dotProduct_comm]
  have hsq := Matrix.sq_dotProduct_rankOneAddEigenvector_eq (lam := d)
    (b := fun k ↦ Real.sqrt (w k)) (α := 1) (μ := rankOneAddSortedEig hd hw j)
    (by rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneAddSortedEig_secular hd hw j)
  simpa [Real.sq_sqrt (hw _).le] using hsq

/-- Parseval identity `∑ j, (∑ l, w l / (ξ j - d l)^2)⁻¹ = ∑ i, w i`. -/
theorem rankOneAdd_sum_normSq_inv (hd : Function.Injective d) (hw : ∀ k, 0 < w k) :
    ∑ j : Fin n, (∑ l, w l / (rankOneAddSortedEig hd hw j - d l) ^ 2)⁻¹ = ∑ i, w i := by
  simp_rw [← rankOneAdd_sq_dot hd hw]
  have hp := Matrix.sum_sq_dotProduct_orthonormal_eq_sum_sq
    (w := fun j ↦ rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j))
    (rankOneAdd_orth_cols hd hw) (fun k ↦ Real.sqrt (w k))
  simpa [Real.sq_sqrt (hw _).le, dotProduct_comm] using hp

/-- Sherman–Morrison inverse trace identity for positive additive rank-one perturbations. -/
theorem rankOneAdd_sum_inv_eig_normSq (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hd_pos : ∀ k, 0 < d k) :
    ∑ j : Fin n,
        (rankOneAddSortedEig hd hw j * ∑ l, w l / (rankOneAddSortedEig hd hw j - d l) ^ 2)⁻¹ =
      (∑ i, w i / d i) / (1 + ∑ i, w i / d i) := by
  set S : ℝ := ∑ i, w i / d i
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ div_nonneg (hw i).le (hd_pos i).le
  have h1S_pos : 0 < 1 + S := by linarith
  let v : Fin n → ℝ := fun k ↦ Real.sqrt (w k)
  let A : Matrix (Fin n) (Fin n) ℝ := diagonal d + vecMulVec v v
  let z : Fin n → ℝ := fun k ↦ (v k / d k) / (1 + S)
  have hvz : v ⬝ᵥ z = S / (1 + S) := by
    simp only [dotProduct, v, z, S]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc Real.sqrt (w k) * (Real.sqrt (w k) / d k / (1 + ∑ i, w i / d i))
        = (Real.sqrt (w k) * Real.sqrt (w k)) / d k / (1 + ∑ i, w i / d i) := by ring
      _ = w k / d k / (1 + ∑ i, w i / d i) := by rw [Real.mul_self_sqrt (hw k).le]
  have hAz : A *ᵥ z = v := by
    ext i
    simp only [A, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Pi.add_apply,
      Matrix.mulVec_diagonal, op_smul_eq_smul, hvz]
    have hdi := (hd_pos i).ne'
    dsimp [z]
    field_simp [hdi, h1S_pos.ne']
  have hAsym : Aᵀ = A := by simp [A, transpose_add, diagonal_transpose, transpose_vecMulVec]
  rw [← hvz]
  exact inv_trace_of_orth_system A (rankOneAddSortedEig hd hw)
    (fun j ↦ ∑ l, w l / (rankOneAddSortedEig hd hw j - d l) ^ 2)
    (fun j ↦ rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j)) v z
    hAsym hAz (rankOneAddOrthVec_eig hd hw) (rankOneAdd_orth_rows hd hw)
    (fun j ↦ (rankOneAddSortedEig_pos_of_pos hd hw hd_pos j).ne')
    (rankOneAdd_sq_dot hd hw)

/-- Spectral entry reconstruction `∑ j, ξ j * q j i * q j i' = A i i'`. -/
theorem rankOneAdd_spectral_entry (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (i i' : Fin n) :
    ∑ j : Fin n,
        rankOneAddSortedEig hd hw j *
          rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) i *
          rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j) i' =
      (if i = i' then d i else 0) + Real.sqrt (w i) * Real.sqrt (w i') := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    diagonal d + vecMulVec (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k))
  have hspec := spectral_entry_of_orth_rows A (rankOneAddSortedEig hd hw)
    (fun j ↦ rankOneAddOrthVec d w (rankOneAddSortedEig hd hw j))
    (rankOneAddOrthVec_eig hd hw) (rankOneAdd_orth_rows hd hw) i i'
  simpa [A, Matrix.diagonal_apply, Matrix.vecMulVec_apply] using hspec

end AdditivePerturbation

section SubtractivePerturbation

variable {n : ℕ} {d w : Fin n → ℝ}

/-- Canonical strictly increasing interlacing eigenvalues of `diagonal d - vecMulVec a b`
with `a k * b k = w k > 0` for injective `d : Fin n → ℝ`. -/
def rankOneSubSortedEig (hd : Function.Injective d) (hw : ∀ k, 0 < w k) : Fin n → ℝ :=
  (Matrix.existsUnique_rankOneSub_eig (strictMono_sort_comp hd)
    (sqrt_ne_zero_of_pos hw (Tuple.sort d)) zero_lt_one).exists.choose

/-- Unfolding lemma for `rankOneSubSortedEig`. -/
theorem rankOneSubSortedEig_def (hd : Function.Injective d) (hw : ∀ k, 0 < w k) :
    rankOneSubSortedEig hd hw =
      (Matrix.existsUnique_rankOneSub_eig
        ((Tuple.monotone_sort d).strictMono_of_injective (hd.comp (Tuple.sort d).injective))
        (fun k ↦ (Real.sqrt_pos.mpr (hw (Tuple.sort d k))).ne') zero_lt_one).exists.choose :=
  (rfl)

/-- Each subtractive sorted eigenvalue lies strictly below the corresponding sorted pole. -/
theorem rankOneSubSortedEig_lt (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    rankOneSubSortedEig hd hw j < d (Tuple.sort d j) :=
  (Matrix.existsUnique_rankOneSub_eig (strictMono_sort_comp hd)
    (sqrt_ne_zero_of_pos hw (Tuple.sort d)) zero_lt_one).exists.choose_spec.1 j

/-- Each subtractive sorted eigenvalue (above index `0`) strictly exceeds the previous pole. -/
theorem rankOneSubSortedEig_prev_lt (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    {j : Fin n} (hj : 0 < j.1) :
    d (Tuple.sort d ⟨j.1 - 1, by omega⟩) < rankOneSubSortedEig hd hw j :=
  (Matrix.existsUnique_rankOneSub_eig (strictMono_sort_comp hd)
    (sqrt_ne_zero_of_pos hw (Tuple.sort d)) zero_lt_one).exists.choose_spec.2.1 j hj

/-- The eigenvalues `rankOneSubSortedEig` are strictly increasing. -/
theorem rankOneSubSortedEig_strictMono (hd : Function.Injective d) (hw : ∀ k, 0 < w k) :
    StrictMono (rankOneSubSortedEig hd hw) :=
  (Matrix.strictMono_of_rankOneSub_interlacing (strictMono_sort_comp hd)
    (rankOneSubSortedEig_lt hd hw) (fun _ hj ↦ rankOneSubSortedEig_prev_lt hd hw hj)).1

/-- Every subtractive sorted eigenvalue avoids all diagonal poles `d k`. -/
theorem rankOneSubSortedEig_ne_pole (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (j k : Fin n) : d k ≠ rankOneSubSortedEig hd hw j := by
  obtain ⟨k', rfl⟩ := (Tuple.sort d).surjective k
  exact (Matrix.strictMono_of_rankOneSub_interlacing (strictMono_sort_comp hd)
    (rankOneSubSortedEig_lt hd hw) (fun _ hj ↦ rankOneSubSortedEig_prev_lt hd hw hj)).2 j k'

/-- Secular equation `∑ k, w k / (d k - ξ j) = 1` for every `rankOneSubSortedEig`. -/
theorem rankOneSubSortedEig_secular (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    Matrix.rationalSecular d w (rankOneSubSortedEig hd hw j) = 1 := by
  have hsec := (Matrix.existsUnique_rankOneSub_eig (strictMono_sort_comp hd)
    (sqrt_ne_zero_of_pos hw (Tuple.sort d)) zero_lt_one).exists.choose_spec.2.2 j
  rw [one_mul, Matrix.rationalSecular_def] at hsec
  rw [Matrix.rationalSecular_def]
  have he := Equiv.sum_comp (Tuple.sort d) (fun k ↦ w k / (d k - rankOneSubSortedEig hd hw j))
  rw [← he]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hsec
  have hsq : Real.sqrt (w (Tuple.sort d k)) ^ 2 = w (Tuple.sort d k) :=
    Real.sq_sqrt (hw (Tuple.sort d k)).le
  simp [rankOneSubSortedEig_def, hsq]

private lemma sorted_secular_eq (d w : Fin n → ℝ) (x : ℝ) :
    Matrix.rationalSecular (d ∘ Tuple.sort d) (fun k ↦ w (Tuple.sort d k)) x =
      ∑ k, w k / (d k - x) := by
  rw [Matrix.rationalSecular_def]
  exact Equiv.sum_comp (Tuple.sort d) (fun k ↦ w k / (d k - x))

private lemma rankOneSub_zero_cmp_aux (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hn : 0 < n) {a : ℝ} (ha : ∀ k, a < d k) :
    (∑ k, w k / (d k - a) < 1 → a < rankOneSubSortedEig hd hw ⟨0, hn⟩) ∧
    (∑ k, w k / (d k - a) = 1 → rankOneSubSortedEig hd hw ⟨0, hn⟩ = a) ∧
    (1 < ∑ k, w k / (d k - a) → rankOneSubSortedEig hd hw ⟨0, hn⟩ < a) := by
  have hmono := Matrix.rationalSecular_strictMonoOn_Iio (strictMono_sort_comp hd)
    (fun k ↦ hw (Tuple.sort d k)) hn
  have ha_mem : a ∈ Set.Iio ((d ∘ Tuple.sort d) ⟨0, hn⟩) := ha (Tuple.sort d ⟨0, hn⟩)
  have h0_mem : rankOneSubSortedEig hd hw ⟨0, hn⟩ ∈ Set.Iio ((d ∘ Tuple.sort d) ⟨0, hn⟩) :=
    rankOneSubSortedEig_lt hd hw ⟨0, hn⟩
  have hval_a := sorted_secular_eq d w a
  have hval_0 : Matrix.rationalSecular (d ∘ Tuple.sort d) (fun k ↦ w (Tuple.sort d k))
      (rankOneSubSortedEig hd hw ⟨0, hn⟩) = 1 :=
    (sorted_secular_eq d w _).trans (by
      simpa [Matrix.rationalSecular_def] using rankOneSubSortedEig_secular hd hw ⟨0, hn⟩)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra! hle
    have hle' := hmono.monotoneOn h0_mem ha_mem hle
    linarith
  · exact hmono.injOn h0_mem ha_mem (hval_0.trans (hval_a.trans heq).symm)
  · by_contra! hle
    have hle' := hmono.monotoneOn ha_mem h0_mem hle
    linarith

/-- If `a < d k` for all `k` and `∑ k, w k / (d k - a) < 1`, all eigenvalues strictly exceed `a`. -/
theorem rankOneSubSortedEig_gt_of_lt_one (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    {a : ℝ} (ha : ∀ k, a < d k) (hsec_lt : ∑ k, w k / (d k - a) < 1) (j : Fin n) :
    a < rankOneSubSortedEig hd hw j := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hlt0 := (rankOneSub_zero_cmp_aux hd hw hn ha).1 hsec_lt
  exact hlt0.trans_le ((rankOneSubSortedEig_strictMono hd hw).monotone
    (Fin.mk_le_mk.mpr (Nat.zero_le j.1)))

/-- If `a < d k` for all `k` and `∑ k, w k / (d k - a) = 1`, the smallest eigenvalue equals `a`. -/
theorem rankOneSubSortedEig_zero_eq_of_eq_one (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hn : 0 < n) {a : ℝ} (ha : ∀ k, a < d k) (hsec_eq : ∑ k, w k / (d k - a) = 1) :
    rankOneSubSortedEig hd hw ⟨0, hn⟩ = a :=
  (rankOneSub_zero_cmp_aux hd hw hn ha).2.1 hsec_eq

/-- If `a < d k` for all `k` and `1 < ∑ k, w k / (d k - a)`, the smallest eigenvalue is `< a`. -/
theorem rankOneSubSortedEig_zero_lt_of_one_lt (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hn : 0 < n) {a : ℝ} (ha : ∀ k, a < d k) (hsec_gt : 1 < ∑ k, w k / (d k - a)) :
    rankOneSubSortedEig hd hw ⟨0, hn⟩ < a :=
  (rankOneSub_zero_cmp_aux hd hw hn ha).2.2 hsec_gt

/-- Positivity criterion for all eigenvalues of `diagonal d - vecMulVec a b`. -/
theorem rankOneSubSortedEig_pos_of_pos_of_lt_one (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hd_pos : ∀ k, 0 < d k) (hsum : ∑ k, w k / d k < 1) (j : Fin n) :
    0 < rankOneSubSortedEig hd hw j :=
  rankOneSubSortedEig_gt_of_lt_one hd hw hd_pos (by simpa using hsum) j

/-- Determinant factorization for generalized subtractive rank-one perturbations
`diagonal d - vecMulVec a b - μ • 1` away from diagonal poles. -/
theorem det_sub_vecMulVec_diagonal_asymm (d a b : Fin n → ℝ) (μ : ℝ) (hμ : ∀ k, d k ≠ μ) :
    (diagonal d - vecMulVec a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      (∏ k, (d k - μ)) * (1 - Matrix.rationalSecular d (fun k ↦ a k * b k) μ) := by
  have hmat : diagonal d - vecMulVec a b - μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      diagonal d + vecMulVec (-a) b - μ • 1 := by
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [hmat, det_add_vecMulVec_diagonal_asymm d (-a) b μ hμ]
  congr 1
  simp only [Matrix.addRationalSecular_def, Matrix.rationalSecular_def, Pi.neg_apply, neg_mul]
  have hsum : ∑ k, -(a k * b k) / (μ - d k) = ∑ k, a k * b k / (d k - μ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : d k - μ ≠ 0 := sub_ne_zero.mpr (hμ k)
    have hne' : μ - d k ≠ 0 := sub_ne_zero.mpr (hμ k).symm
    field_simp; ring
  rw [hsum]

/-- Exact eigenvalue characterization for any generalized subtractive rank-one perturbation
`diagonal d - vecMulVec a b` with `∀ k, a k * b k = w k`. -/
theorem rankOneSubSortedEig_charDet_iff (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    {a b : Fin n → ℝ} (hab : ∀ k, a k * b k = w k) (μ : ℝ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℝ) - (diagonal d - vecMulVec a b)).det = 0 ↔
      ∃ j, μ = rankOneSubSortedEig hd hw j := by
  have hneg : μ • (1 : Matrix (Fin n) (Fin n) ℝ) - (diagonal d - vecMulVec a b) =
      -(diagonal d - vecMulVec a b - μ • 1) := by ext i j; simp
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  have hsign : ((-1 : ℝ) ^ n * (diagonal d - vecMulVec a b - μ • 1).det = 0) ↔
      (diagonal d - vecMulVec a b - μ • 1).det = 0 := by simp
  rw [hsign]
  constructor
  · intro hdet
    have hμ : ∀ k, d k ≠ μ := fun k hk ↦ by
      subst hk
      have hmat : diagonal d - vecMulVec a b - d k • (1 : Matrix (Fin n) (Fin n) ℝ) =
          diagonal d + vecMulVec (-a) b - d k • 1 := by
        ext i j; simp [Matrix.vecMulVec_apply]; ring
      rw [hmat] at hdet
      exact det_add_vecMulVec_at_pole_ne_zero hd
        (fun l ↦ by simp [(hab l).symm ▸ (hw l).ne']) k hdet
    rw [det_sub_vecMulVec_diagonal_asymm d a b μ hμ] at hdet
    have hprod_ne : (∏ k, (d k - μ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hμ k)
    have hsec : Matrix.rationalSecular d w μ = 1 := by
      have hsub := (mul_eq_zero.mp hdet).resolve_left hprod_ne
      have : (fun k ↦ a k * b k) = w := funext hab
      rw [this] at hsub
      linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd hsec (by simp [Matrix.rationalSecular_def])
    · let ds := d ∘ Tuple.sort d
      have hds : StrictMono ds := strictMono_sort_comp hd
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hnot_gt_last : ¬ d (Tuple.sort d ⟨n - 1, by omega⟩) < μ := by
        intro hgt
        have hall_neg : ∀ k, w k / (d k - μ) < 0 := fun k ↦ by
          obtain ⟨k', rfl⟩ := (Tuple.sort d).surjective k
          have hk' : d (Tuple.sort d k') ≤ d (Tuple.sort d ⟨n - 1, by omega⟩) :=
            hds.monotone (Fin.mk_le_mk.mpr (by omega))
          exact div_neg_of_pos_of_neg (hw _) (by linarith)
        have hsum_neg : Matrix.rationalSecular d w μ < 0 := by
          rw [Matrix.rationalSecular_def]
          have hlt_sum := Finset.sum_lt_sum_of_nonempty hne_univ (fun k _ ↦ hall_neg k)
          simpa using hlt_sum
        linarith
      have hex_j : ∃ j : Fin n,
          μ < d (Tuple.sort d j) ∧ ∀ (hj : 0 < j.1), d (Tuple.sort d ⟨j.1 - 1, by omega⟩) < μ := by
        have hmem : ∃ j : Fin n, μ < d (Tuple.sort d j) :=
          ⟨⟨n - 1, by omega⟩,
            lt_of_le_of_ne (not_lt.mp hnot_gt_last) (hμ (Tuple.sort d ⟨n - 1, by omega⟩)).symm⟩
        let S : Finset (Fin n) := Finset.univ.filter (fun j ↦ μ < d (Tuple.sort d j))
        have hS : S.Nonempty :=
          let ⟨j, hj⟩ := hmem; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let j := S.min' hS
        refine ⟨j, (Finset.mem_filter.mp (S.min'_mem hS)).2, fun hj ↦ ?_⟩
        have hj1_not : ⟨j.1 - 1, by omega⟩ ∉ S := fun hm ↦ by
          have hle : j ≤ (⟨j.1 - 1, by omega⟩ : Fin n) := Finset.min'_le S ⟨j.1 - 1, by omega⟩ hm
          have hlt_fin : (⟨j.1 - 1, by omega⟩ : Fin n) < j :=
            Fin.mk_lt_mk.mpr (Nat.sub_lt hj Nat.one_pos)
          exact absurd hle (not_le_of_gt hlt_fin)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1_not
        exact lt_of_le_of_ne hj1_not (hμ (Tuple.sort d ⟨j.1 - 1, by omega⟩))
      obtain ⟨j, hj_lt, hj_gt⟩ := hex_j
      refine ⟨j, ?_⟩
      let ξ := rankOneSubSortedEig hd hw j
      let wSorted : Fin n → ℝ := fun k ↦ w (Tuple.sort d k)
      have hwSorted : ∀ k, 0 < wSorted k := fun k ↦ hw _
      have hsec_s : Matrix.rationalSecular ds wSorted μ = 1 :=
        (sorted_secular_eq d w μ).trans (by simpa [Matrix.rationalSecular_def] using hsec)
      have hξ_s : Matrix.rationalSecular ds wSorted ξ = 1 :=
        (sorted_secular_eq d w ξ).trans (by
          simpa [Matrix.rationalSecular_def] using rankOneSubSortedEig_secular hd hw j)
      by_cases hj0 : j.1 = 0
      · have hj0' : j = ⟨0, hn⟩ := Fin.ext hj0
        have hmono := Matrix.rationalSecular_strictMonoOn_Iio hds hwSorted hn
        have hμ_mem : μ ∈ Set.Iio (ds ⟨0, hn⟩) := hj0' ▸ hj_lt
        have hξ_mem : ξ ∈ Set.Iio (ds ⟨0, hn⟩) := hj0' ▸ rankOneSubSortedEig_lt hd hw j
        exact hmono.injOn hμ_mem hξ_mem (hsec_s.trans hξ_s.symm)
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hmono := Matrix.rationalSecular_strictMonoOn_Ioo hds hwSorted hj_pos
        have hμ_mem : μ ∈ Set.Ioo (ds ⟨j.1 - 1, by omega⟩) (ds j) := ⟨hj_gt hj_pos, hj_lt⟩
        have hξ_mem : ξ ∈ Set.Ioo (ds ⟨j.1 - 1, by omega⟩) (ds j) :=
          ⟨rankOneSubSortedEig_prev_lt hd hw hj_pos, rankOneSubSortedEig_lt hd hw j⟩
        exact hmono.injOn hμ_mem hξ_mem (hsec_s.trans hξ_s.symm)
  · rintro ⟨j, rfl⟩
    rw [det_sub_vecMulVec_diagonal_asymm d a b _ (fun k ↦ rankOneSubSortedEig_ne_pole hd hw j k)]
    have : (fun k ↦ a k * b k) = w := funext hab
    rw [this, rankOneSubSortedEig_secular hd hw j, sub_self, mul_zero]

/-- Normalized eigenvector component for `diagonal d - vecMulVec (√w) (√w)` at `μ`. -/
def rankOneSubOrthVec (d w : Fin n → ℝ) (μ : ℝ) (k : Fin n) : ℝ :=
  (Real.sqrt (w k) / (d k - μ)) / Real.sqrt (∑ l, w l / (d l - μ) ^ 2)

/-- Unfolding lemma for `rankOneSubOrthVec`. -/
theorem rankOneSubOrthVec_def (d w : Fin n → ℝ) (μ : ℝ) (k : Fin n) :
    rankOneSubOrthVec d w μ k =
      (Real.sqrt (w k) / (d k - μ)) / Real.sqrt (∑ l, w l / (d l - μ) ^ 2) :=
  (rfl)

private lemma rankOneSubOrthVec_eq (hw : ∀ k, 0 < w k) (μ : ℝ) :
    rankOneSubOrthVec d w μ = Matrix.rankOneSubEigenvector d (fun k ↦ Real.sqrt (w k)) μ := by
  ext k
  simp only [rankOneSubOrthVec_def, Matrix.rankOneSubEigenvector_def]
  congr 2
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Real.sq_sqrt (hw l).le]

/-- Eigenvector equation for `rankOneSubOrthVec`. -/
theorem rankOneSubOrthVec_eig (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    (diagonal d - vecMulVec (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k))) *ᵥ
        rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) =
      rankOneSubSortedEig hd hw j • rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) := by
  rw [rankOneSubOrthVec_eq hw]
  simpa using Matrix.rankOneSub_mulVec_eigenvector (a := d) (v := fun k ↦ Real.sqrt (w k))
    (c := 1) (ξ := rankOneSubSortedEig hd hw j)
    (fun k ↦ rankOneSubSortedEig_ne_pole hd hw j k)
    (by rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneSubSortedEig_secular hd hw j)

/-- Orthonormality of eigenvectors `rankOneSubOrthVec` across modes. -/
theorem rankOneSub_orth_cols (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (i j : Fin n) :
    rankOneSubOrthVec d w (rankOneSubSortedEig hd hw i) ⬝ᵥ
        rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) =
      if i = j then 1 else 0 := by
  rw [rankOneSubOrthVec_eq hw, rankOneSubOrthVec_eq hw]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · exact Matrix.dotProduct_rankOneSubEigenvector
      ⟨⟨0, hn⟩, (Real.sqrt_pos.mpr (hw ⟨0, hn⟩)).ne'⟩
      (rankOneSubSortedEig_strictMono hd hw).injective
      (fun r k ↦ rankOneSubSortedEig_ne_pole hd hw r k)
      (fun r ↦ by
        rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneSubSortedEig_secular hd hw r) i j

/-- Row completeness of the eigenvectors `rankOneSubOrthVec`. -/
theorem rankOneSub_orth_rows (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (i i' : Fin n) :
    ∑ j : Fin n,
        rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) i *
          rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) i' =
      if i = i' then 1 else 0 :=
  orth_rows_of_orth_cols (fun j ↦ rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j))
    (rankOneSub_orth_cols hd hw) i i'

private lemma rankOneSub_sq_dot (hd : Function.Injective d) (hw : ∀ k, 0 < w k) (j : Fin n) :
    (rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) ⬝ᵥ fun k ↦ Real.sqrt (w k)) ^ 2 =
      (∑ l, w l / (d l - rankOneSubSortedEig hd hw j) ^ 2)⁻¹ := by
  rw [rankOneSubOrthVec_eq hw, dotProduct_comm]
  have hsq := Matrix.sq_dotProduct_rankOneSubEigenvector_eq (a := d)
    (v := fun k ↦ Real.sqrt (w k)) (c := 1) (ξ := rankOneSubSortedEig hd hw j)
    (by rw [one_mul]; simpa [Real.sq_sqrt (hw _).le] using rankOneSubSortedEig_secular hd hw j)
  simpa [Real.sq_sqrt (hw _).le] using hsq

/-- Parseval identity `∑ j, (∑ l, w l / (d l - ξ j)^2)⁻¹ = ∑ i, w i`. -/
theorem rankOneSub_sum_normSq_inv (hd : Function.Injective d) (hw : ∀ k, 0 < w k) :
    ∑ j : Fin n, (∑ l, w l / (d l - rankOneSubSortedEig hd hw j) ^ 2)⁻¹ = ∑ i, w i := by
  simp_rw [← rankOneSub_sq_dot hd hw]
  have hp := Matrix.sum_sq_dotProduct_orthonormal_eq_sum_sq
    (w := fun j ↦ rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j))
    (rankOneSub_orth_cols hd hw) (fun k ↦ Real.sqrt (w k))
  simpa [Real.sq_sqrt (hw _).le, dotProduct_comm] using hp

/-- Sherman–Morrison inverse trace identity for nonsingular subtractive rank-one perturbations. -/
theorem rankOneSub_sum_inv_eig_normSq (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (hd_ne : ∀ k, d k ≠ 0) (hξ_ne : ∀ j, rankOneSubSortedEig hd hw j ≠ 0)
    (h1S_ne : 1 - ∑ i, w i / d i ≠ 0) :
    ∑ j : Fin n,
        (rankOneSubSortedEig hd hw j * ∑ l, w l / (d l - rankOneSubSortedEig hd hw j) ^ 2)⁻¹ =
      (∑ i, w i / d i) / (1 - ∑ i, w i / d i) := by
  set S : ℝ := ∑ i, w i / d i
  let v : Fin n → ℝ := fun k ↦ Real.sqrt (w k)
  let A : Matrix (Fin n) (Fin n) ℝ := diagonal d - vecMulVec v v
  let z : Fin n → ℝ := fun k ↦ (v k / d k) / (1 - S)
  have hvz : v ⬝ᵥ z = S / (1 - S) := by
    simp only [dotProduct, v, z, S]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc Real.sqrt (w k) * (Real.sqrt (w k) / d k / (1 - ∑ i, w i / d i))
        = (Real.sqrt (w k) * Real.sqrt (w k)) / d k / (1 - ∑ i, w i / d i) := by ring
      _ = w k / d k / (1 - ∑ i, w i / d i) := by rw [Real.mul_self_sqrt (hw k).le]
  have hAz : A *ᵥ z = v := by
    ext i
    simp only [A, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, Pi.sub_apply,
      Matrix.mulVec_diagonal, op_smul_eq_smul, hvz]
    have hdi := hd_ne i
    dsimp [z]
    field_simp [hdi, h1S_ne]
  have hAsym : Aᵀ = A := by simp [A, transpose_sub, diagonal_transpose, transpose_vecMulVec]
  rw [← hvz]
  exact inv_trace_of_orth_system A (rankOneSubSortedEig hd hw)
    (fun j ↦ ∑ l, w l / (d l - rankOneSubSortedEig hd hw j) ^ 2)
    (fun j ↦ rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j)) v z
    hAsym hAz (rankOneSubOrthVec_eig hd hw) (rankOneSub_orth_rows hd hw) hξ_ne
    (rankOneSub_sq_dot hd hw)

/-- Spectral entry reconstruction `∑ j, ξ j * q j i * q j i' = A i i'`. -/
theorem rankOneSub_spectral_entry (hd : Function.Injective d) (hw : ∀ k, 0 < w k)
    (i i' : Fin n) :
    ∑ j : Fin n,
        rankOneSubSortedEig hd hw j *
          rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) i *
          rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j) i' =
      (if i = i' then d i else 0) - Real.sqrt (w i) * Real.sqrt (w i') := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    diagonal d - vecMulVec (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k))
  have hspec := spectral_entry_of_orth_rows A (rankOneSubSortedEig hd hw)
    (fun j ↦ rankOneSubOrthVec d w (rankOneSubSortedEig hd hw j))
    (rankOneSubOrthVec_eig hd hw) (rankOneSub_orth_rows hd hw) i i'
  simpa [A, Matrix.diagonal_apply, Matrix.vecMulVec_apply] using hspec

end SubtractivePerturbation

end Papers.arxiv_2502_05455
