module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.MetricCodes
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Rank-Singleton Bound, $\mathrm{GL}_n(F)$ Action, and Code Equivalence

This module formalizes the Rank-Singleton bound, the $\mathrm{GL}_n(F)$ characterization of
minimum rank distance, and Hamming and rank code equivalence from Section 2.1 of Hassan Ou-azzou,
Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite
Fields* (`arXiv:2507.17571v2`).

## Main declarations

1. **$\mathrm{GL}_n(F)$ action and minimum rank distance via Hamming weight**:
   - `vecMulGL`, `vecMulGLEquiv`, `rankWeight_le_hammingWeight_vecMulGL`,
     `exists_hammingWeight_vecMulGL_eq_rankWeight`, `minRankDistOver_eq_sInf_minHammingDist`,
     `minRankDist_eq_sInf_minHammingDist`, and `minRankDist_le_minHammingDist`.
2. **Rank-Singleton bound and MRD codes**:
   - Both halves and combined form of the Rank-Singleton bound
     ($\dim_F(C) \le \max\{n, m\}(\min\{n, m\} - d_R(C) + 1)$) for general $F$-linear codes
     (`finrank_le_rankSingleton`) and $K$-linear codes (`finrank_base_le_rankSingleton`), plus
     MRD characterization `isMRD_iff_finrank_add_minRankDist_eq_of_le`.
3. **Equivalence of codes**:
   - `IsHammingEquivalentCode`, `IsRankEquivalentCode`, equivalence relation proofs, and
     invariance of dimension, minimum Hamming distance, and minimum rank distance.

## Source correspondence

- Theorem 2.5 (`Version_2.tex:207-213`): `finrank_le_finrank_field_mul_sub_minRankDistOver`,
  `finrank_le_length_mul_finrank_field_sub_minRankDistOver`, `finrank_le_rankSingleton`,
  `finrank_base_le_mul_sub_minRankDist_add_one`,
  `finrank_base_le_length_mul_sub_minRankDist_add_one`, `finrank_base_le_rankSingleton`,
  `isMRD_of_finrank_add_minRankDist_eq`, `isMRD_iff_finrank_add_minRankDist_eq_of_le`.
- Proposition 2.6 (`\label{Prop_Hamming_rank}`, `Version_2.tex:217-222`):
  `minRankDistOver_eq_sInf_minHammingDist`, `minRankDist_eq_sInf_minHammingDist`.
- Definition 2.7 (`Version_2.tex:234-240`): `IsHammingEquivalentCode`, `IsRankEquivalentCode`,
  `IsHammingEquivalentCode.finrank_and_minHammingDist_eq`,
  `IsRankEquivalentCode.finrank_and_minRankDist_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2507_17571

/-! ### §2.1 GL action, Proposition 2.6, and Rank-Singleton bound (Theorem 2.5) -/

section GLAndBounds

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Right action of $M \in \mathrm{GL}_n(F)$ on row vectors $x \in K^n$:
$(x \cdot M)_j = \sum_i x_i M_{i, j}$. -/
@[expose]
def vecMulGL {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) : Fin n → K :=
  fun j ↦ ∑ i : Fin n, x i * algebraMap F K (M.1 i j)

theorem vecMulGL_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    vecMulGL M x = fun j ↦ ∑ i : Fin n, x i * algebraMap F K (M.1 i j) := by rfl

@[simp, grind =]
theorem vecMulGL_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K)
    (j : Fin n) :
    vecMulGL M x j = ∑ i : Fin n, x i * algebraMap F K (M.1 i j) := by rfl

@[simp]
theorem vecMulGL_zero {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) :
    vecMulGL (K := K) M 0 = 0 := by
  ext j; simp

@[simp]
theorem vecMulGL_one {n : ℕ} (x : Fin n → K) :
    vecMulGL (1 : Matrix.GeneralLinearGroup (Fin n) F) x = x := by
  ext j; simp [Matrix.one_apply]

theorem vecMulGL_smul {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (c : K) (x : Fin n → K) :
    vecMulGL M (c • x) = c • vecMulGL M x := by
  ext j; simp [Finset.mul_sum, mul_assoc]

theorem vecMulGL_mul {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    vecMulGL N (vecMulGL M x) = vecMulGL (M * N) x := by
  ext k
  simp only [vecMulGL_apply]
  calc
    ∑ j : Fin n, (∑ i : Fin n, x i * algebraMap F K (M.1 i j)) * algebraMap F K (N.1 j k)
        = ∑ j : Fin n, ∑ i : Fin n,
            x i * (algebraMap F K (M.1 i j) * algebraMap F K (N.1 j k)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i : Fin n, x i * algebraMap F K (∑ j : Fin n, M.1 i j * N.1 j k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← map_mul, ← Finset.mul_sum, map_sum]

/-- Right multiplication by $M \in \mathrm{GL}_n(F)$ as a $K$-linear equivalence on $K^n$. -/
@[expose]
def vecMulGLEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) where
  toFun := vecMulGL M
  invFun := vecMulGL M⁻¹
  map_add' x y := funext fun _ ↦ by simp [vecMulGL_def, add_mul, Finset.sum_add_distrib]
  map_smul' c x := funext fun _ ↦ by simp [vecMulGL_def, mul_assoc, Finset.mul_sum]
  left_inv x := by rw [vecMulGL_mul, mul_inv_cancel, vecMulGL_one]
  right_inv x := by rw [vecMulGL_mul, inv_mul_cancel, vecMulGL_one]

@[simp, grind =]
theorem vecMulGLEquiv_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    vecMulGLEquiv M x = vecMulGL M x := by rfl

@[simp, grind =]
theorem vecMulGLEquiv_symm {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) :
    (vecMulGLEquiv (K := K) M).symm = vecMulGLEquiv M⁻¹ := by rfl

/-- Right multiplication by $M \in \mathrm{GL}_n(F)$ preserves the coordinate span over $F$. -/
@[simp]
theorem coordSpan_vecMulGL {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    coordSpan F (vecMulGL M x) = coordSpan F x := by
  have hle : ∀ (N : Matrix.GeneralLinearGroup (Fin n) F) (y : Fin n → K),
      coordSpan F (vecMulGL N y) ≤ coordSpan F y := fun N y ↦ by
    rw [coordSpan_def, coordSpan_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; rw [vecMulGL_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine le_antisymm (hle M x) ?_
  have hinv := hle M⁻¹ (vecMulGL M x)
  rwa [show vecMulGL M⁻¹ (vecMulGL M x) = x from (vecMulGLEquiv M).left_inv x] at hinv

/-- Right multiplication by $M \in \mathrm{GL}_n(F)$ preserves `rankWeight F`. -/
@[simp, grind =]
theorem rankWeight_vecMulGL {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    rankWeight F (vecMulGL M x) = rankWeight F x := by
  rw [rankWeight_def, rankWeight_def, coordSpan_vecMulGL]

/-- For every $M \in \mathrm{GL}_n(F)$ and $x \in K^n$, $w_r(x) \le w_H(x \cdot M)$. -/
theorem rankWeight_le_hammingWeight_vecMulGL [DecidableEq K] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) (x : Fin n → K) :
    rankWeight F x ≤ hammingWeight (vecMulGL M x) := by
  rw [← rankWeight_vecMulGL M x]
  exact rankWeight_le_hammingWeight (vecMulGL M x)

/-- For every vector $x \in K^n$, there exists an invertible matrix $M \in \mathrm{GL}_n(F)$ such
that $w_H(x \cdot M) = w_r(x)$. -/
theorem exists_hammingWeight_vecMulGL_eq_rankWeight [DecidableEq K] {n : ℕ} (x : Fin n → K) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) F, hammingWeight (vecMulGL M x) = rankWeight F x := by
  classical
  let φ : (Fin n → F) →ₗ[F] K :=
    { toFun := fun v ↦ ∑ i : Fin n, algebraMap F K (v i) * x i
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul,
          mul_assoc, Finset.mul_sum] }
  have hrange : LinearMap.range φ = coordSpan F x := by
    rw [coordSpan_def]
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v, rfl⟩; dsimp [φ]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [φ, Pi.single_apply]⟩
  let ker := LinearMap.ker φ
  obtain ⟨compl, hcompl⟩ := Submodule.exists_isCompl ker
  let bKer := Module.finBasis F ker
  let bCompl := Module.finBasis F compl
  have hdim_sum : Module.finrank F compl + Module.finrank F ker = n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hcompl.symm
  have hdim_compl : Module.finrank F compl = rankWeight F x := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, Module.finrank_fin_fun] at hrk
    change Module.finrank F (coordSpan F x) + Module.finrank F ker = n at hrk
    rw [rankWeight_def]; omega
  let eProd : (compl × ker) ≃ₗ[F] (Fin n → F) :=
    Submodule.prodEquivOfIsCompl compl ker hcompl.symm
  let bSum : Module.Basis (Fin (Module.finrank F compl) ⊕ Fin (Module.finrank F ker)) F
      (Fin n → F) := (bCompl.prod bKer).map eProd
  let eIdx : Fin n ≃ Fin (Module.finrank F compl) ⊕ Fin (Module.finrank F ker) :=
    (finCongr hdim_sum.symm).trans finSumFinEquiv.symm
  let b : Module.Basis (Fin n) F (Fin n → F) := bSum.reindex eIdx.symm
  let eStd : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    (Pi.basisFun F (Fin n)).equiv b (Equiv.refl (Fin n))
  let eMat := LinearMap.toMatrixAlgEquiv (Pi.basisFun F (Fin n))
  let A : Matrix (Fin n) (Fin n) F := eMat eStd.toLinearMap
  let B : Matrix (Fin n) (Fin n) F := eMat eStd.symm.toLinearMap
  have hAB : A * B = 1 := by
    dsimp [A, B]; rw [← map_mul]; change eMat (eStd.toLinearMap.comp eStd.symm.toLinearMap) = 1
    simp; rfl
  have hBA : B * A = 1 := by
    dsimp [A, B]; rw [← map_mul]; change eMat (eStd.symm.toLinearMap.comp eStd.toLinearMap) = 1
    simp; rfl
  let M : Matrix.GeneralLinearGroup (Fin n) F := ⟨A, B, hAB, hBA⟩
  refine ⟨M, le_antisymm ?_ (rankWeight_le_hammingWeight_vecMulGL M x)⟩
  have hval : ∀ j : Fin n, vecMulGL M x j = φ (b j) := fun j ↦ by
    rw [vecMulGL_apply]; dsimp [M, A, eMat, φ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, LinearMap.toMatrixAlgEquiv_apply]
    have he : ((Pi.basisFun F (Fin n)).repr (eStd.toLinearMap (Pi.basisFun F (Fin n) j))) i =
        b j i := by
      dsimp [eStd]; rw [Module.Basis.equiv_apply]; rfl
    rw [he]
  have hzero_of_inr : ∀ (j : Fin n) (k : Fin (Module.finrank F ker)),
      eIdx j = Sum.inr k → vecMulGL M x j = 0 := fun j k he ↦ by
    rw [hval j, show b j = (bKer k : Fin n → F) by
      simp [b, Module.Basis.reindex_apply, Equiv.symm_symm, he, bSum, eProd]]
    exact (bKer k).2
  let S : Finset (Fin n) :=
    Finset.univ.image fun k : Fin (Module.finrank F compl) ↦ eIdx.symm (Sum.inl k)
  have hsupp : (Finset.univ.filter fun j : Fin n ↦ vecMulGL M x j ≠ 0) ⊆ S := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    rcases h : eIdx j with k | k
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [← h, Equiv.symm_apply_apply]⟩
    · exact (hj.2 (hzero_of_inr j k h)).elim
  have hS : S.card ≤ rankWeight F x := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin (Module.finrank F compl))).card := Finset.card_image_le
      _ = rankWeight F x := by simp [hdim_compl]
  have hcard : hammingWeight (vecMulGL M x) ≤ S.card := by
    simpa [hammingWeight_eq_hammingNorm, hammingNorm] using Finset.card_le_card hsupp
  exact hcard.trans hS

/-- For a nonzero $F$-linear code $C \subseteq K^n$, the set of nonzero rank weights is nonempty. -/
theorem nonempty_rankWeight_set_of_ne_bot_over {n : ℕ} {C : Submodule F (Fin n → K)}
    (hC : C ≠ ⊥) : {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w}.Nonempty := by
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact ⟨rankWeight F x, x, hxC, hx0, rfl⟩

/-- For a nonzero $K$-linear code $C \subseteq K^n$, the set of nonzero rank weights is nonempty. -/
theorem nonempty_rankWeight_set_of_ne_bot {n : ℕ} {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w}.Nonempty :=
  nonempty_rankWeight_set_of_ne_bot_over (C := C.restrictScalars F) (fun h ↦ hC (by
    rw [eq_bot_iff]; intro x hx
    exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx))))

theorem minRankDistOver_le_rankWeight {n : ℕ} {C : Submodule F (Fin n → K)} {x : Fin n → K}
    (hx : x ∈ C) (hx0 : x ≠ 0) :
    minRankDistOver F C ≤ rankWeight F x := by
  rw [minRankDistOver_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

theorem minRankDist_le_rankWeight {n : ℕ} {C : Submodule K (Fin n → K)} {x : Fin n → K}
    (hx : x ∈ C) (hx0 : x ≠ 0) :
    minRankDist F C ≤ rankWeight F x := by
  rw [minRankDist_def]
  exact Nat.sInf_le ⟨x, hx, hx0, rfl⟩

theorem le_minRankDistOver_iff {n : ℕ} {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDistOver F C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ rankWeight F x := by
  rw [minRankDistOver_def, le_csInf_iff' (nonempty_rankWeight_set_of_ne_bot_over hC)]
  exact ⟨fun h x hx hx0 ↦ h (rankWeight F x) ⟨x, hx, hx0, rfl⟩,
    by rintro h _ ⟨x, hx, hx0, rfl⟩; exact h x hx hx0⟩

theorem le_minRankDist_iff {n : ℕ} {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDist F C ↔ ∀ x ∈ C, x ≠ 0 → d ≤ rankWeight F x := by
  rw [minRankDist_def, le_csInf_iff' (nonempty_rankWeight_set_of_ne_bot hC)]
  exact ⟨fun h x hx hx0 ↦ h (rankWeight F x) ⟨x, hx, hx0, rfl⟩,
    by rintro h _ ⟨x, hx, hx0, rfl⟩; exact h x hx hx0⟩

/-- For any nonzero $F$-linear code $C \subseteq K^n$,
$d_R(C) = \min \{d_H(C \cdot M) : M \in \mathrm{GL}_n(F)\}$. -/
theorem minRankDistOver_eq_sInf_minHammingDist [DecidableEq K] {n : ℕ}
    {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) :
    minRankDistOver F C =
      sInf {d : ℕ | ∃ M : Matrix.GeneralLinearGroup (Fin n) F,
        minHammingDistOver F
          (C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap) = d} := by
  have hne : {d : ℕ | ∃ M : Matrix.GeneralLinearGroup (Fin n) F,
      minHammingDistOver F
        (C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap) = d}.Nonempty :=
    ⟨_, 1, rfl⟩
  have hCM_ne_bot : ∀ M : Matrix.GeneralLinearGroup (Fin n) F,
      C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap ≠ ⊥ := fun M hbot ↦ by
    obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    have hmem : vecMulGLEquiv M x ∈ (⊥ : Submodule F (Fin n → K)) :=
      hbot ▸ Submodule.mem_map_of_mem hxC
    rw [Submodule.mem_bot] at hmem
    exact hx0 ((vecMulGLEquiv M).injective (hmem.trans (map_zero (vecMulGLEquiv M)).symm))
  refine le_antisymm ?_ ?_
  · rw [le_csInf_iff' hne]
    rintro _ ⟨M, rfl⟩
    have hM' : (C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap).toAddSubgroup ≠
        ⊥ := fun h ↦ hCM_ne_bot M (Submodule.toAddSubgroup_injective h)
    obtain ⟨y, hy, hy0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist
        (E := (C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap).toAddSubgroup) hM'
    obtain ⟨x, hxC, hxy⟩ := Submodule.mem_map.mp hy
    change vecMulGLEquiv M x = y at hxy
    subst hxy
    have hx0 : x ≠ 0 := by rintro rfl; exact hy0 (map_zero (vecMulGLEquiv M))
    rw [minHammingDistOver_def]
    rw [vecMulGLEquiv_apply, ← hammingWeight_eq_hammingNorm, Submodule.coe_toAddSubgroup] at hwt
    exact (minRankDistOver_le_rankWeight hxC hx0).trans
      ((rankWeight_le_hammingWeight_vecMulGL M x).trans hwt.le)
  · have hmem_inf : minRankDistOver F C ∈ {w : ℕ | ∃ x ∈ C, x ≠ 0 ∧ rankWeight F x = w} := by
      rw [minRankDistOver_def]
      exact Nat.sInf_mem (nonempty_rankWeight_set_of_ne_bot_over (F := F) hC)
    rcases hmem_inf with ⟨x, hxC, hx0, hwx⟩
    obtain ⟨M, hM⟩ := exists_hammingWeight_vecMulGL_eq_rankWeight (F := F) x
    rw [← hwx, ← hM]
    refine le_trans (Nat.sInf_le ⟨M, rfl⟩) ?_
    have hyC : vecMulGL M x ∈
        C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap :=
      Submodule.mem_map_of_mem hxC
    have hy0 : vecMulGL M x ≠ 0 := fun h ↦
      hx0 ((vecMulGLEquiv M).injective (h.trans (map_zero (vecMulGLEquiv M)).symm))
    rw [minHammingDistOver_def, hammingWeight_eq_hammingNorm]
    exact Set.hammingMinDist_le_hammingNorm
      (show (0 : Fin n → K) ∈
          (C.map ((vecMulGLEquiv (K := K) M).restrictScalars F).toLinearMap : Set (Fin n → K)) from
        Submodule.zero_mem _)
      hyC hy0

/-- For any nonzero $K$-linear code $C \subseteq K^n$,
$d_R(C) = \min \{d_H(C \cdot M) : M \in \mathrm{GL}_n(F)\}$. -/
theorem minRankDist_eq_sInf_minHammingDist [DecidableEq K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    minRankDist F C =
      sInf {d : ℕ | ∃ M : Matrix.GeneralLinearGroup (Fin n) F,
        minHammingDist (C.map (vecMulGLEquiv (K := K) M).toLinearMap) = d} := by
  have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hC (by
    rw [eq_bot_iff]; intro x hx
    exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
  rw [minRankDist_eq_minRankDistOver, minRankDistOver_eq_sInf_minHammingDist hC']
  simp only [minHammingDistOver_def, minHammingDist_def]
  rfl

/-- For any nonzero $K$-linear code $C \subseteq K^n$, $d_R(C) \le d_H(C)$. -/
theorem minRankDist_le_minHammingDist [DecidableEq K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    minRankDist F C ≤ minHammingDist C := by
  rw [minRankDist_eq_sInf_minHammingDist hC]
  have h1 : C.map (vecMulGLEquiv (K := K) (1 : Matrix.GeneralLinearGroup (Fin n) F)).toLinearMap =
      C := by ext x; simp
  exact le_trans (Nat.sInf_le ⟨1, rfl⟩) (by rw [h1])

private lemma card_filter_le_fin (k n : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)).card = n - k := by
  rw [← Finset.card_range (n - k)]
  refine Finset.card_bij (fun (j : Fin n) _ ↦ (j : ℕ) - k) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun t ht ↦ ?_)
  · rw [Finset.mem_filter] at hj
    exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_filter] at hj₁ hj₂
    exact Fin.ext (by omega)
  · rw [Finset.mem_range] at ht
    refine ⟨⟨k + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    dsimp; omega

/-- For any nonzero $F$-linear code $C \subseteq K^n$ over a finite extension $K/F$,
$1 \le d_R(C) \le \min\{n, [K : F]\}$. -/
theorem one_le_minRankDistOver_and_le_min [FiniteDimensional F K] {n : ℕ}
    {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) :
    1 ≤ minRankDistOver F C ∧ minRankDistOver F C ≤ min n (Module.finrank F K) := by
  classical
  have hd_pos : 1 ≤ minRankDistOver F C :=
    (le_minRankDistOver_iff hC).mpr fun _ _ hx0 ↦
      Nat.pos_of_ne_zero (rankWeight_eq_zero_iff.not.mpr hx0)
  obtain ⟨x, hxC, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hx_le_n : rankWeight F x ≤ n :=
    (rankWeight_le_hammingWeight x).trans (hammingWeight_le_length x)
  have hx_le_m : rankWeight F x ≤ Module.finrank F K := by
    rw [rankWeight_def]; exact Submodule.finrank_le (coordSpan F x)
  exact ⟨hd_pos, le_min ((minRankDistOver_le_rankWeight hxC hx0).trans hx_le_n)
    ((minRankDistOver_le_rankWeight hxC hx0).trans hx_le_m)⟩

/-- Coordinate-puncturing Rank-Singleton bound for nonzero $F$-linear codes $C \subseteq K^n$
over a finite extension $K$ of $F$: $\dim_F(C) \le [K : F] (n - d_R(C) + 1)$. -/
theorem finrank_le_finrank_field_mul_sub_minRankDistOver [FiniteDimensional F K] {n : ℕ}
    {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ Module.finrank F K * (n - minRankDistOver F C + 1) := by
  classical
  set d := minRankDistOver F C
  have ⟨hd_pos, hd_min⟩ := one_le_minRankDistOver_and_le_min (F := F) hC
  have hd_le_n : d ≤ n := hd_min.trans (min_le_left _ _)
  let k := n - d + 1
  have hk_le : k ≤ n := by omega
  let proj : (Fin n → K) →ₗ[F] (Fin k → K) :=
    { toFun := fun x i ↦ x ⟨(i : ℕ), lt_of_lt_of_le i.2 hk_le⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.comp C.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hxC⟩ hx0
    have hlow : ∀ j : Fin n, (j : ℕ) < k → x j = 0 := fun j hj ↦ congrFun hx0 ⟨(j : ℕ), hj⟩
    have hsupp : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) ⊆
        Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ) := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, by by_contra hlt; exact hj.2 (hlow j (not_le.mp hlt))⟩
    have hcard_tail := card_filter_le_fin k n hk_le
    have hwt : rankWeight F x ≤ d - 1 := by
      refine (rankWeight_le_hammingWeight x).trans ?_
      rw [hammingWeight_eq_hammingNorm]
      change (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0).card ≤ d - 1
      exact (Finset.card_le_card hsupp).trans (by rw [hcard_tail]; omega)
    have hx_eq0 : x = 0 := by
      by_contra hxne
      have hd_le := (le_minRankDistOver_iff hC).mp (le_refl d) x hxC hxne
      omega
    exact Subtype.ext hx_eq0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi_fintype, k, mul_comm] using hle

/-- Field-basis Rank-Singleton bound for nonzero $F$-linear codes $C \subseteq K^n$ over a finite
extension $K$ of $F$: $\dim_F(C) \le n ([K : F] - d_R(C) + 1)$. -/
theorem finrank_le_length_mul_finrank_field_sub_minRankDistOver [FiniteDimensional F K] {n : ℕ}
    {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ n * (Module.finrank F K - minRankDistOver F C + 1) := by
  classical
  set d := minRankDistOver F C
  set m := Module.finrank F K
  have ⟨hd_pos, hd_min⟩ := one_le_minRankDistOver_and_le_min (F := F) hC
  have hd_le_m : d ≤ m := hd_min.trans (min_le_right _ _)
  let k := m - d + 1
  have hk_le : k ≤ m := by omega
  let b : Module.Basis (Fin m) F K := Module.finBasis F K
  let proj : (Fin n → K) →ₗ[F] (Fin n → Fin k → F) :=
    { toFun := fun x i j ↦ b.equivFun (x i) ⟨(j : ℕ), lt_of_lt_of_le j.2 hk_le⟩
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }
  have hinj : Function.Injective (proj.comp C.subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hxC⟩ hx0
    have hlow : ∀ (i : Fin n) (j : Fin m), (j : ℕ) < k → b.equivFun (x i) j = 0 := fun i j hj ↦
      congrFun (congrFun hx0 i) ⟨(j : ℕ), hj⟩
    let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ k ≤ (j : ℕ)
    have hspan : coordSpan F x ≤ Submodule.span F ((S.image b : Finset K) : Set K) := by
      rw [coordSpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← b.sum_equivFun (x i)]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < k
      · rw [hlow i j hj, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hj⟩,
            rfl⟩)))
    have hcard_S : S.card = m - k := card_filter_le_fin k m hk_le
    have hwt : rankWeight F x ≤ d - 1 := by
      rw [rankWeight_def]
      have hcard : Module.finrank F (Submodule.span F ((S.image b : Finset K) : Set K)) ≤
          (S.image b).card := finrank_span_finset_le_card (R := F) (S.image b)
      exact (Submodule.finrank_mono hspan).trans (hcard.trans (Finset.card_image_le.trans
        (by rw [hcard_S]; omega)))
    have hx_eq0 : x = 0 := by
      by_contra hxne
      have hd_le := (le_minRankDistOver_iff hC).mp (le_refl d) x hxC hxne
      omega
    exact Subtype.ext hx_eq0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi_fintype, k] using hle

/-- **Rank-Singleton bound for $F$-linear codes**: For any nonzero $F$-linear code
$C \subseteq K^n$ over a finite extension $K$ of $F$ of degree $m = [K : F]$,
$\dim_F(C) \le \max\{n, m\}(\min\{n, m\} - d_R(C) + 1)$. -/
theorem finrank_le_rankSingleton [FiniteDimensional F K] {n : ℕ}
    {C : Submodule F (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤
      max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDistOver F C + 1) := by
  by_cases hnm : n ≤ Module.finrank F K
  · rw [max_eq_right hnm, min_eq_left hnm]
    exact finrank_le_finrank_field_mul_sub_minRankDistOver hC
  · have hmn : Module.finrank F K ≤ n := le_of_not_ge hnm
    rw [max_eq_left hmn, min_eq_right hmn]
    exact finrank_le_length_mul_finrank_field_sub_minRankDistOver hC

/-- For any nonzero $K$-linear code $C \subseteq K^n$, $\dim_K(C) + d_R(C) \le n + 1$. -/
theorem finrank_add_minRankDist_le {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank K C + minRankDist F C ≤ n + 1 := by
  classical
  exact (Nat.add_le_add_left (minRankDist_le_minHammingDist (F := F) hC) _).trans
    (minHammingDist_le_singleton hC)

/-- Coordinate-puncturing Rank-Singleton bound for nonzero $K$-linear codes $C \subseteq K^n$:
$\dim_F(C) \le \dim_F(K) (n - d_R(C) + 1)$. -/
theorem finrank_base_le_mul_sub_minRankDist_add_one {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ Module.finrank F K * (n - minRankDist F C + 1) := by
  rw [← Module.finrank_mul_finrank F K C]
  have h := finrank_add_minRankDist_le (F := F) hC
  have hd_pos : 1 ≤ minRankDist F C :=
    (le_minRankDist_iff hC).mpr fun _ _ hx0 ↦
      Nat.pos_of_ne_zero (rankWeight_eq_zero_iff.not.mpr hx0)
  exact Nat.mul_le_mul_left (Module.finrank F K) (by omega)

private lemma finrank_restrictScalars_eq {n : ℕ} (C : Submodule K (Fin n → K)) :
    Module.finrank F C = Module.finrank F (C.restrictScalars F) :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Field-basis Rank-Singleton bound for nonzero $K$-linear codes $C \subseteq K^n$ over a finite
extension $K$ of $F$: $\dim_F(C) \le n ([K : F] - d_R(C) + 1)$. -/
theorem finrank_base_le_length_mul_sub_minRankDist_add_one [FiniteDimensional F K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤ n * (Module.finrank F K - minRankDist F C + 1) := by
  have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hC (by
    rw [eq_bot_iff]; intro x hx
    exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
  rw [finrank_restrictScalars_eq, minRankDist_eq_minRankDistOver]
  exact finrank_le_length_mul_finrank_field_sub_minRankDistOver (F := F) hC'

/-- **Rank-Singleton bound for $K$-linear codes**: For any nonzero $K$-linear code
$C \subseteq K^n$ over a finite extension $K$ of $F$ of degree $m = [K : F]$,
$\dim_F(C) \le \max\{n, m\}(\min\{n, m\} - d_R(C) + 1)$. -/
theorem finrank_base_le_rankSingleton [FiniteDimensional F K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥) :
    Module.finrank F C ≤
      max n (Module.finrank F K) * (min n (Module.finrank F K) - minRankDist F C + 1) := by
  have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hC (by
    rw [eq_bot_iff]; intro x hx
    exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
  rw [finrank_restrictScalars_eq, minRankDist_eq_minRankDistOver]
  exact finrank_le_rankSingleton (F := F) hC'

/-- Any nonzero $K$-linear code attaining $\dim_K(C) + d_R(C) = n + 1$ satisfies the
Singleton-like rank bound equality (`IsMRD F C`, automatically forcing $n \le [K : F]$ whenever
$d_R(C) \ge 2$). -/
theorem isMRD_of_finrank_add_minRankDist_eq [FiniteDimensional F K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hC : C ≠ ⊥)
    (hsum : Module.finrank K C + minRankDist F C = n + 1) : IsMRD F C := by
  refine ⟨inferInstance, hC, ?_⟩
  have hnpos : 1 ≤ n := by
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
    obtain ⟨i, _⟩ := Function.ne_iff.mp hx0
    exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hd_pos : 1 ≤ minRankDist F C := (le_minRankDist_iff hC).mpr fun _ _ hx0 ↦
    Nat.pos_of_ne_zero (rankWeight_eq_zero_iff.not.mpr hx0)
  have hm_pos : 1 ≤ Module.finrank F K := Module.finrank_pos
  have hc_pos : 1 ≤ Module.finrank K C := by
    exact Nat.pos_of_ne_zero fun h0 ↦ hC (Submodule.finrank_eq_zero.mp h0)
  have hk_le : Module.finrank K C ≤ n := by simpa using Submodule.finrank_le C
  have hdn : minRankDist F C ≤ n := by omega
  have hdim_F : Module.finrank F C = Module.finrank F K * Module.finrank K C :=
    (Module.finrank_mul_finrank F K C).symm
  by_cases hd1 : minRankDist F C = 1
  · have hk_eq : Module.finrank K C = n := by omega
    rw [hdim_F, hk_eq, hd1, Nat.sub_add_cancel (le_min hnpos hm_pos)]
    by_cases hnm : n ≤ Module.finrank F K
    · rw [max_eq_right hnm, min_eq_left hnm]
    · have hmn : Module.finrank F K ≤ n := le_of_not_ge hnm
      rw [max_eq_left hmn, min_eq_right hmn, mul_comm]
  · have hlen := finrank_base_le_length_mul_sub_minRankDist_add_one (F := F) hC
    rw [hdim_F] at hlen
    have hdm : minRankDist F C ≤ Module.finrank F K := by
      have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hC (by
        rw [eq_bot_iff]; intro x hx
        exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
      rw [minRankDist_eq_minRankDistOver]
      exact (one_le_minRankDistOver_and_le_min (F := F) hC').2.trans (min_le_right _ _)
    have hnm : n ≤ Module.finrank F K := by
      have h1 : Module.finrank F K * (n - minRankDist F C + 1) ≤
          n * (Module.finrank F K - minRankDist F C + 1) := by
        rw [show n - minRankDist F C + 1 = Module.finrank K C by omega]; exact hlen
      zify [hd_pos, hdn, hdm] at h1
      have hd2 : (2 : ℤ) ≤ minRankDist F C := by omega
      nlinarith
    rw [hdim_F, max_eq_right hnm, min_eq_left hnm]
    congr 1; omega

/-- When $n \le [K : F]$, a $K$-linear code $C \subseteq K^n$ is MRD over $F$ if and only if
$C \ne \perp$ and $\dim_K(C) + d_R(C) = n + 1$. -/
theorem isMRD_iff_finrank_add_minRankDist_eq_of_le [FiniteDimensional F K] {n : ℕ}
    {C : Submodule K (Fin n → K)} (hnm : n ≤ Module.finrank F K) :
    IsMRD F C ↔ C ≠ ⊥ ∧ Module.finrank K C + minRankDist F C = n + 1 := by
  refine ⟨fun ⟨_, hC, heq⟩ ↦ ⟨hC, ?_⟩, fun ⟨hC, hsum⟩ ↦ isMRD_of_finrank_add_minRankDist_eq hC hsum⟩
  rw [max_eq_right hnm, min_eq_left hnm, ← Module.finrank_mul_finrank F K C] at heq
  have hm_pos : 0 < Module.finrank F K := Module.finrank_pos
  have hk_eq : Module.finrank K C = n - minRankDist F C + 1 := Nat.eq_of_mul_eq_mul_left hm_pos heq
  have hd_pos : 1 ≤ minRankDist F C := (le_minRankDist_iff hC).mpr fun _ _ hx0 ↦
    Nat.pos_of_ne_zero (rankWeight_eq_zero_iff.not.mpr hx0)
  have hle : minRankDist F C ≤ n := by
    have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hC (by
      rw [eq_bot_iff]; intro x hx
      exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
    rw [minRankDist_eq_minRankDistOver]
    exact (one_le_minRankDistOver_and_le_min (F := F) hC').2.trans (min_le_left _ _)
  omega

end GLAndBounds

/-! ### §2.1 Equivalence of codes (Definition 2.7) -/

section CodeEquivalence

variable {K : Type*}

/-- Two linear codes $C_1, C_2 \subseteq K^n$ are Hamming equivalent if there exists a monomial
equivalence carrying $C_2$ onto $C_1$. -/
def IsHammingEquivalentCode [Field K] {n : ℕ} (C₁ C₂ : Submodule K (Fin n → K)) : Prop :=
  TauCeti.IsMonomialEquivalent C₂ C₁

/-- Two linear codes $C_1, C_2 \subseteq K^n$ are rank equivalent over $F$ if there exist
$P \in \mathrm{GL}_n(F)$ and $\lambda \in K^\times$ such that $C_1 = \lambda C_2 P$. -/
def IsRankEquivalentCode (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C₁ C₂ : Submodule K (Fin n → K)) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin n) F) (u : Kˣ),
    C₁ = C₂.map ((LinearEquiv.smulOfUnit u).toLinearMap.comp
      (vecMulGLEquiv (K := K) P).toLinearMap)

theorem isHammingEquivalentCode_iff [Field K] {n : ℕ} (C₁ C₂ : Submodule K (Fin n → K)) :
    IsHammingEquivalentCode C₁ C₂ ↔ TauCeti.IsMonomialEquivalent C₂ C₁ := by exact Iff.rfl

theorem isRankEquivalentCode_iff (F : Type*) [Field F] [Field K] [Algebra F K] {n : ℕ}
    (C₁ C₂ : Submodule K (Fin n → K)) :
    IsRankEquivalentCode F C₁ C₂ ↔
      ∃ (P : Matrix.GeneralLinearGroup (Fin n) F) (u : Kˣ),
        C₁ = C₂.map ((LinearEquiv.smulOfUnit u).toLinearMap.comp
          (vecMulGLEquiv (K := K) P).toLinearMap) := by exact Iff.rfl

/-- Hamming-equivalent codes have equal dimension and equal minimum Hamming distance. -/
theorem IsHammingEquivalentCode.finrank_and_minHammingDist_eq [Field K] [DecidableEq K] {n : ℕ}
    {C₁ C₂ : Submodule K (Fin n → K)} (h : IsHammingEquivalentCode C₁ C₂) :
    Module.finrank K C₁ = Module.finrank K C₂ ∧ minHammingDist C₁ = minHammingDist C₂ := by
  rw [isHammingEquivalentCode_iff] at h
  exact ⟨h.finrank_eq.symm, by rw [minHammingDist_def, minHammingDist_def, h.hammingMinDist_eq]⟩

/-- `IsHammingEquivalentCode` is an equivalence relation on `Submodule K (Fin n → K)`. -/
theorem isEquivalence_isHammingEquivalentCode [Field K] {n : ℕ} :
    Equivalence (IsHammingEquivalentCode (K := K) (n := n)) where
  refl C := TauCeti.IsMonomialEquivalent.refl C
  symm h := TauCeti.IsMonomialEquivalent.symm h
  trans hab hbc := TauCeti.IsMonomialEquivalent.trans hbc hab

/-- `IsRankEquivalentCode F` is an equivalence relation on `Submodule K (Fin n → K)`. -/
theorem isEquivalence_isRankEquivalentCode (F : Type*) [Field F] [Field K] [Algebra F K]
    {n : ℕ} :
    Equivalence (IsRankEquivalentCode F (K := K) (n := n)) where
  refl C := ⟨1, 1, by ext x; simp [LinearEquiv.smulOfUnit]⟩
  symm := by
    rintro _ C ⟨P, u, rfl⟩
    refine ⟨P⁻¹, u⁻¹, ?_⟩
    have hcomp : ∀ x : Fin n → K,
        ((u⁻¹ : Kˣ) : K) • vecMulGL P⁻¹ ((u : K) • vecMulGL P x) = x := fun x ↦ by
      rw [vecMulGL_smul, vecMulGL_mul, mul_inv_cancel, vecMulGL_one, smul_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    ext x
    simp only [Submodule.mem_map, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      vecMulGLEquiv_apply, LinearEquiv.smulOfUnit_apply]
    exact ⟨fun hx ↦ ⟨(u : K) • vecMulGL P x, ⟨x, hx, rfl⟩, hcomp x⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ (hcomp z ▸ hy) ▸ hz⟩
  trans := by
    rintro _ _ C₃ ⟨P₁, u₁, rfl⟩ ⟨P₂, u₂, rfl⟩
    refine ⟨P₂ * P₁, u₁ * u₂, ?_⟩
    have hcomp : ∀ z : Fin n → K,
        (u₁ : K) • vecMulGL P₁ ((u₂ : K) • vecMulGL P₂ z) =
          ((u₁ * u₂ : Kˣ) : K) • vecMulGL (P₂ * P₁) z := fun z ↦ by
      rw [vecMulGL_smul, smul_smul, Units.val_mul, vecMulGL_mul]
    ext x
    simp only [Submodule.mem_map, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      vecMulGLEquiv_apply, LinearEquiv.smulOfUnit_apply]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, (hcomp z).symm.trans hy⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨(u₂ : K) • vecMulGL P₂ z, ⟨z, hz, rfl⟩, (hcomp z).trans hy⟩⟩

/-- Rank-equivalent codes have equal $K$-dimension and equal minimum rank distance over $F$. -/
theorem IsRankEquivalentCode.finrank_and_minRankDist_eq {F : Type*} [Field F] [Field K]
    [Algebra F K] {n : ℕ} {C₁ C₂ : Submodule K (Fin n → K)}
    (h : IsRankEquivalentCode F C₁ C₂) :
    Module.finrank K C₁ = Module.finrank K C₂ ∧ minRankDist F C₁ = minRankDist F C₂ := by
  rcases h with ⟨P, u, rfl⟩
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    (vecMulGLEquiv (K := K) P).trans (LinearEquiv.smulOfUnit u)
  have hmap : C₂.map e.toLinearMap =
      C₂.map ((LinearEquiv.smulOfUnit u).toLinearMap.comp
        (vecMulGLEquiv (K := K) P).toLinearMap) := rfl
  refine ⟨hmap ▸ LinearEquiv.finrank_map_eq e C₂, ?_⟩
  rw [minRankDist_def, minRankDist_def]
  congr 1; ext w
  refine ⟨fun ⟨y, hy, hy0, hwt⟩ ↦ ?_, fun ⟨x, hx, hx0, hwt⟩ ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    change (u : K) • vecMulGL P x = y at hxy
    subst hxy
    have hx0 : x ≠ 0 := by rintro rfl; simp at hy0
    refine ⟨x, hx, hx0, ?_⟩
    simpa [rankWeight_smul_unit, rankWeight_vecMulGL] using hwt
  · refine ⟨(u : K) • vecMulGL P x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
    · intro h0
      have hvec : vecMulGL P x = 0 := by
        simpa [Units.smul_def] using congrArg (fun v ↦ ((u⁻¹ : Kˣ) : K) • v) h0
      exact hx0 ((vecMulGLEquiv P).injective (hvec.trans (map_zero (vecMulGLEquiv P)).symm))
    · simpa [rankWeight_smul_unit, rankWeight_vecMulGL] using hwt

/-- Rank-equivalent $K$-linear codes also have equal $F$-dimension. -/
theorem IsRankEquivalentCode.finrank_base_eq {F : Type*} [Field F] [Field K]
    [Algebra F K] {n : ℕ} {C₁ C₂ : Submodule K (Fin n → K)}
    (h : IsRankEquivalentCode F C₁ C₂) :
    Module.finrank F C₁ = Module.finrank F C₂ := by
  rw [← Module.finrank_mul_finrank F K C₁, ← Module.finrank_mul_finrank F K C₂,
    h.finrank_and_minRankDist_eq.1]

end CodeEquivalence

end Papers.arxiv_2507_17571
