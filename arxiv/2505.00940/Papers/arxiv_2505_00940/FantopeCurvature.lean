module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.FantopeTightness
public import Papers.arxiv_2505_00940.MirrorProxStablePCA

/-!
# Fantope Curvature and Nuclear-Frobenius Discrepancy

This module formalizes the deterministic Fantope curvature inequality and nuclear-Frobenius
projection discrepancy bound from Appendix B.6 of Wang, Liu, Lei, Bach, and Guo
(`arXiv:2505.00940v3`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Vu et al. Fantope curvature (Lemma 7)**:
   `vu_fantope_curvature` and `vu_fantope_curvature_eigengap`.
2. **Nuclear-Frobenius projection discrepancy bound**:
   `traceNorm_sub_topKProjector_le`, `traceNorm_sub_symmTopKProjector_le`, and
   `traceNorm_sq_sub_symmTopKProjector_le`.

## Main declarations

- `Papers.arxiv_2505_00940.vu_fantope_curvature`,
  `Papers.arxiv_2505_00940.vu_fantope_curvature_eigengap`: Vu et al. Lemma 3.1 Fantope curvature
  inequality (Lemma 7).
- `Papers.arxiv_2505_00940.traceNorm_sub_topKProjector_le`,
  `Papers.arxiv_2505_00940.traceNorm_sub_symmTopKProjector_le`,
  `Papers.arxiv_2505_00940.traceNorm_sq_sub_symmTopKProjector_le`: nuclear-Frobenius projection
  discrepancy bounds.

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`), Appendix B.6 (Lemma 7 and nuclear-Frobenius discrepancy,
  lines 2241–2374): all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset Real
open scoped BigOperators InnerProductSpace Matrix

/-! ### Fantope Curvature (`\label{lemma: curvation}`) and Nuclear-Frobenius Discrepancy -/

section CurvatureAndNuclearBound

open scoped Matrix.Norms.Frobenius

private lemma sum_fin_castLE_eq_sum_filter_lt_fc {d k : ℕ} (hk : k ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin k, f (Fin.castLE hk i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), f i := by
  have himg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]

private lemma card_filter_lt_eq_fc {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ i.1 < k)).card = k := by
  have himg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨i, rfl⟩; exact i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

private lemma frobenius_norm_orthogonal_conj {d : ℕ} (A U : Matrix (Fin d) (Fin d) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖U * A * Uᵀ‖ = ‖A‖ := by
  have hU_orth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  rw [hU_orth.frobenius_norm_mul_transpose_right (U * A),
    hU_orth.frobenius_norm_mul_left_eq A]

private lemma frobenius_norm_sq_le_of_mem_fantope {d k : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    (hD : D ∈ fantope d k) : ‖D‖ ^ 2 ≤ (k : ℝ) := by
  obtain ⟨gam, W, heigD⟩ := (isHermitian_of_mem_fantope hD).exists_isSortedEigenDecomp
  obtain ⟨hIcc, hsum⟩ := eigenvalues_mem_Icc_and_sum_of_mem_fantope heigD hD
  rw [frobenius_norm_sq_eq_sum_sq_of_isSortedEigenDecomp heigD, ← hsum]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [(hIcc i).1, (hIcc i).2]

private lemma traceInner_topKDiag_eq {d k : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    traceInner (topKDiag d k) D =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), D i i := by
  rw [traceInner_apply, topKDiag_def]
  have hrow : ∀ i : Fin d, (∑ j : Fin d,
      Matrix.diagonal (fun r : Fin d ↦ if (r : ℕ) < k then (1 : ℝ) else 0) i j * D i j) =
      if i.1 < k then D i i else 0 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · by_cases hi : i.1 < k <;> simp [hi]
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · simp
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.sum_filter]

/-- **Vu et al. Lemma 3.1 Fantope curvature inequality (`\label{lemma: curvation}`)**:
for `k ≤ d`, any symmetric matrix `A` with sorted eigendecomposition `(lam, U)` separated across
`k` by `δA ≥ 0` (`δA ≤ lam i - lam j` for `i < k ≤ j`), and any `F ∈ fantope d k`,
`(δA / 2) * ‖topKProjector k U - F‖ ^ 2 ≤ traceInner A (topKProjector k U - F)`. -/
theorem vu_fantope_curvature {d k : ℕ} (hk : k ≤ d)
    {A U F : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hF : F ∈ fantope d k)
    {δA : ℝ} (hδA : 0 ≤ δA)
    (hgap : ∀ i j : Fin d, i.1 < k → k ≤ j.1 → δA ≤ lam i - lam j) :
    (δA / 2) * ‖topKProjector k U - F‖ ^ 2 ≤
      traceInner A (topKProjector k U - F) := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  let D : Matrix (Fin d) (Fin d) ℝ := Uᵀ * F * U
  have hD : D ∈ fantope d k := orthogonal_conj_mem_fantope hF hU
  let Fk : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < k)
  have hcard : (Fk.card : ℝ) = (k : ℝ) := by exact_mod_cast card_filter_lt_eq_fc hk
  have hs_eq : ∑ i ∈ Fk, (1 - D i i) = ∑ j ∈ Fkᶜ, D j j := by
    have h1 : ∑ i ∈ Fk, (1 - D i i) = (k : ℝ) - ∑ i ∈ Fk, D i i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have h2 : (∑ i ∈ Fk, D i i) + ∑ j ∈ Fkᶜ, D j j = (k : ℝ) := by
      rw [Finset.sum_add_sum_compl Fk (fun i ↦ D i i)]
      exact trace_of_mem_fantope hD
    linarith
  have htr_proj : traceInner F (topKProjector k U) = ∑ i ∈ Fk, D i i := by
    have htr_conj : traceInner F (topKProjector k U) = traceInner (topKDiag d k) D := by
      rw [traceInner_comm, traceInner_eq_trace_transpose_mul,
        traceInner_eq_trace_transpose_mul, topKProjector_def, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, topKDiag_def,
        Matrix.diagonal_transpose, ← topKDiag_def]
      calc (U * (topKDiag d k * Uᵀ) * F).trace
        _ = (topKDiag d k * (Uᵀ * F * U)).trace := by
          rw [Matrix.mul_assoc U, Matrix.trace_mul_comm U]
          simp only [Matrix.mul_assoc]
        _ = (topKDiag d k * D).trace := rfl
    rw [htr_conj, traceInner_topKDiag_eq]
  have hfrob_le : ‖topKProjector k U - F‖ ^ 2 ≤ 2 * ∑ j ∈ Fkᶜ, D j j := by
    rw [frobeniusNormSq_sub_eq_of_mem_rankKProjectors (topKProjector_mem_rankKProjectors hk hU),
      htr_proj]
    have hF_frob := frobenius_norm_sq_le_of_mem_fantope hF
    have h1 : ∑ i ∈ Fk, (1 - D i i) = (k : ℝ) - ∑ i ∈ Fk, D i i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith
  have htr_eq : traceInner A (topKProjector k U - F) =
      (∑ i ∈ Fk, lam i * (1 - D i i)) - ∑ j ∈ Fkᶜ, lam j * D j j := by
    rw [traceInner_sub_right, traceInner_topKProjector_eq_sum_top_eigenvalues heig hk,
      sum_fin_castLE_eq_sum_filter_lt_fc hk,
      traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp heig,
      ← Finset.sum_add_sum_compl Fk (fun i ↦ lam i * D i i)]
    have h1 : ∑ i ∈ Fk, lam i * (1 - D i i) =
        (∑ i ∈ Fk, lam i) - ∑ i ∈ Fk, lam i * D i i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hFk : Fk = ∅ := by ext i; simp [Fk]
    have hs0 : ∑ j ∈ Fkᶜ, D j j = 0 := by rw [← hs_eq, hFk, Finset.sum_empty]
    have hD0 : ∀ j : Fin d, D j j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ diag_nonneg_of_mem_fantope hD r).mp
        hs0 j (by simp [hFk])
    have htr0 : traceInner A (topKProjector 0 U - F) = 0 := by
      rw [htr_eq, hFk, Finset.sum_empty, zero_sub,
        Finset.sum_eq_zero fun j _ ↦ by rw [hD0 j, mul_zero], neg_zero]
    have hfrob0 : ‖topKProjector 0 U - F‖ ^ 2 = 0 :=
      le_antisymm (by rw [hs0, mul_zero] at hfrob_le; exact hfrob_le) (sq_nonneg _)
    rw [htr0, hfrob0, mul_zero]
  rcases hk.eq_or_lt with rfl | hkd
  · have hFkc : Fkᶜ = ∅ := by ext i; simp [Fk]
    have hs0 : ∑ i ∈ Fk, (1 - D i i) = 0 := by rw [hs_eq, hFkc, Finset.sum_empty]
    have h1D0 : ∀ i ∈ Fk, 1 - D i i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        sub_nonneg.mpr (diag_le_one_of_mem_fantope hD i)).mp hs0
    have htr0 : traceInner A (topKProjector k U - F) = 0 := by
      rw [htr_eq, hFkc, Finset.sum_empty, sub_zero]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [h1D0 i hi, mul_zero]
    have hfrob0 : ‖topKProjector k U - F‖ ^ 2 = 0 :=
      le_antisymm (by simpa [hFkc] using hfrob_le) (sq_nonneg _)
    rw [htr0, hfrob0, mul_zero]
  let i₀ : Fin d := ⟨k - 1, by omega⟩
  let j₀ : Fin d := ⟨k, hkd⟩
  have hleft : lam i₀ * ∑ i ∈ Fk, (1 - D i i) ≤ ∑ i ∈ Fk, lam i * (1 - D i i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (diag_le_one_of_mem_fantope hD i))
    exact hanti (Fin.mk_le_mk.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
  have hright : ∑ j ∈ Fkᶜ, lam j * D j j ≤ lam j₀ * ∑ j ∈ Fkᶜ, D j j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right ?_
      (diag_nonneg_of_mem_fantope hD j)
    have hnot := Finset.mem_compl.mp hj
    simp only [Fk, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hanti (Fin.mk_le_mk.mpr hnot)
  have hs_nn : 0 ≤ ∑ j ∈ Fkᶜ, D j j :=
    Finset.sum_nonneg fun j _ ↦ diag_nonneg_of_mem_fantope hD j
  have hgap_ij : δA ≤ lam i₀ - lam j₀ := hgap i₀ j₀ (by dsimp [i₀]; omega) le_rfl
  have htr_ge : δA * ∑ j ∈ Fkᶜ, D j j ≤ traceInner A (topKProjector k U - F) := by
    calc δA * ∑ j ∈ Fkᶜ, D j j
      _ ≤ (lam i₀ - lam j₀) * ∑ j ∈ Fkᶜ, D j j := mul_le_mul_of_nonneg_right hgap_ij hs_nn
      _ = lam i₀ * (∑ i ∈ Fk, (1 - D i i)) - lam j₀ * ∑ j ∈ Fkᶜ, D j j := by
        rw [hs_eq]; ring
      _ ≤ (∑ i ∈ Fk, lam i * (1 - D i i)) - ∑ j ∈ Fkᶜ, lam j * D j j :=
        sub_le_sub hleft hright
      _ = traceInner A (topKProjector k U - F) := htr_eq.symm
  calc (δA / 2) * ‖topKProjector k U - F‖ ^ 2
    _ ≤ (δA / 2) * (2 * ∑ j ∈ Fkᶜ, D j j) := mul_le_mul_of_nonneg_left hfrob_le (by linarith)
    _ = δA * ∑ j ∈ Fkᶜ, D j j := by ring
    _ ≤ traceInner A (topKProjector k U - F) := htr_ge

/-- Specialization of `vu_fantope_curvature` (`\label{lemma: curvation}`) to `0 < k < d` with
adjacent spectral gap `δA = lam ⟨k - 1, _⟩ - lam ⟨k, hkd⟩`. -/
theorem vu_fantope_curvature_eigengap {d k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    {A U F : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hF : F ∈ fantope d k) :
    let δA := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
    (δA / 2) * ‖topKProjector k U - F‖ ^ 2 ≤ traceInner A (topKProjector k U - F) := by
  have hanti : Antitone lam := (Matrix.isSortedEigenDecomp_iff.mp heig).2.1
  have hδA : 0 ≤ lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩ :=
    sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  refine vu_fantope_curvature hkd.le heig hF hδA fun i j hi hj ↦ ?_
  have h1 : lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ ≤ lam i :=
    hanti (Fin.mk_le_mk.mpr (by omega))
  have h2 : lam j ≤ lam ⟨k, hkd⟩ := hanti (Fin.mk_le_mk.mpr hj)
  linarith

/-- **Nuclear-Frobenius projection discrepancy bound (`\label{eq: Delta_T nuclear}`)**:
for `k ≤ d`, `M ∈ fantope d k`, and any sorted eigendecomposition
`Matrix.IsSortedEigenDecomp M lam U`,
`‖M - topKProjector k U‖_* ≤ 2 * √k * ‖M - topKProjector k U‖`. -/
theorem traceNorm_sub_topKProjector_le {d k : ℕ} (hk : k ≤ d)
    {M U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hM : M ∈ fantope d k) (heig : Matrix.IsSortedEigenDecomp M lam U) :
    (M - topKProjector k U).traceNorm ≤
      2 * Real.sqrt (k : ℝ) * ‖M - topKProjector k U‖ := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hM_eq : M = U * Matrix.diagonal lam * Uᵀ := (Matrix.isSortedEigenDecomp_iff.mp heig).2.2
  let μ : Fin d → ℝ := fun i ↦ lam i - if i.1 < k then 1 else 0
  have hΔ_eq : M - topKProjector k U = U * Matrix.diagonal μ * Uᵀ := by
    rw [hM_eq, topKProjector_def, topKDiag_def]
    have hdiag_sub : Matrix.diagonal lam -
        Matrix.diagonal (fun i : Fin d ↦ if i.1 < k then (1 : ℝ) else 0) =
        Matrix.diagonal μ := by
      ext i j
      by_cases hij : i = j <;> simp [μ, hij]
    rw [← hdiag_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hUt_unit : Uᵀ ∈ Matrix.unitaryGroup (Fin d) ℝ := by
    have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hUtU
  have htrNorm : (M - topKProjector k U).traceNorm = ∑ i : Fin d, |μ i| := by
    conv_lhs => rw [hΔ_eq]
    rw [Matrix.traceNorm_mul_unitary _ ⟨Uᵀ, hUt_unit⟩,
      Matrix.traceNorm_unitary_mul ⟨U, hU⟩, Matrix.traceNorm_diagonal]
    simp
  have hfrobSq : ‖M - topKProjector k U‖ ^ 2 = ∑ i : Fin d, (μ i) ^ 2 := by
    rw [hΔ_eq, frobenius_norm_orthogonal_conj _ U hU, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  obtain ⟨hIcc, hsum⟩ := eigenvalues_mem_Icc_and_sum_of_mem_fantope heig hM
  let Fk : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < k)
  have hcard : (Fk.card : ℝ) = (k : ℝ) := by exact_mod_cast card_filter_lt_eq_fc hk
  have hμ_fk : ∀ i ∈ Fk, μ i ≤ 0 ∧ |μ i| = 1 - lam i := fun i hi ↦ by
    have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
    have hle : lam i - 1 ≤ 0 := sub_nonpos.mpr (hIcc i).2
    have hμi : μ i = lam i - 1 := by simp [μ, hilt]
    rw [hμi, abs_of_nonpos hle]
    exact ⟨hle, by ring⟩
  have hμ_fkc : ∀ j ∈ Fkᶜ, 0 ≤ μ j ∧ |μ j| = lam j := fun j hj ↦ by
    have hge : ¬ j.1 < k := by
      have hnot := Finset.mem_compl.mp hj
      simpa [Fk] using hnot
    have hμj : μ j = lam j := by simp [μ, hge]
    rw [hμj, abs_of_nonneg (hIcc j).1]
    exact ⟨(hIcc j).1, rfl⟩
  have hsum_zero : ∑ i : Fin d, μ i = 0 := by
    have h1 : ∑ i : Fin d, (if i.1 < k then (1 : ℝ) else 0) = (k : ℝ) := by
      simpa [Fk, Finset.sum_filter] using hcard
    simp only [μ, Finset.sum_sub_distrib, hsum, h1, sub_self]
  have htr_two : (M - topKProjector k U).traceNorm = 2 * ∑ i ∈ Fk, |μ i| := by
    rw [htrNorm, ← Finset.sum_add_sum_compl Fk (fun i ↦ |μ i|)]
    have hsum_split : (∑ i ∈ Fk, μ i) + ∑ j ∈ Fkᶜ, μ j = 0 := by
      rwa [Finset.sum_add_sum_compl Fk μ]
    have h1 : ∑ i ∈ Fk, |μ i| = -∑ i ∈ Fk, μ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ abs_of_nonpos (hμ_fk i hi).1
    have h2 : ∑ j ∈ Fkᶜ, |μ j| = ∑ j ∈ Fkᶜ, μ j :=
      Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (hμ_fkc j hj).1
    linarith
  have hcs : (∑ i ∈ Fk, |μ i|) ^ 2 ≤ (k : ℝ) * ‖M - topKProjector k U‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Fk (fun _ ↦ (1 : ℝ)) (fun i ↦ |μ i|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, sq_abs] at h1
    have hsub_sq : ∑ i ∈ Fk, (μ i) ^ 2 ≤ ∑ i : Fin d, (μ i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fk) fun _ _ _ ↦ sq_nonneg _
    rw [hfrobSq]
    exact h1.trans (mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg k))
  have hsqrt : ∑ i ∈ Fk, |μ i| ≤ Real.sqrt (k : ℝ) * ‖M - topKProjector k U‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (M - topKProjector k U)),
      ← Real.sqrt_mul (Nat.cast_nonneg k)]
    exact Real.le_sqrt_of_sq_le hcs
  linarith

/-- Specialization of `traceNorm_sub_topKProjector_le` (`\label{eq: Delta_T nuclear}`) to the
canonical Frobenius rank-`k` projection `symmTopKProjector k M`. -/
theorem traceNorm_sub_symmTopKProjector_le {d k : ℕ} (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    (M - symmTopKProjector k M).traceNorm ≤
      2 * Real.sqrt (k : ℝ) * ‖M - symmTopKProjector k M‖ := by
  obtain ⟨_, U, heig, hproj⟩ := exists_isSortedEigenDecomp_symmTopKProjector k
    (isHermitian_of_mem_fantope hM)
  rw [hproj]
  exact traceNorm_sub_topKProjector_le hk hM heig

/-- Squared nuclear-Frobenius bound `(‖M - symmTopKProjector k M‖_*)^2 ≤ 4 * k * ‖M - P‖^2`. -/
theorem traceNorm_sq_sub_symmTopKProjector_le {d k : ℕ} (hk : k ≤ d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ fantope d k) :
    (M - symmTopKProjector k M).traceNorm ^ 2 ≤
      4 * (k : ℝ) * ‖M - symmTopKProjector k M‖ ^ 2 := by
  have hle := traceNorm_sub_symmTopKProjector_le hk hM
  have hsq : (M - symmTopKProjector k M).traceNorm ^ 2 ≤
      (2 * Real.sqrt (k : ℝ) * ‖M - symmTopKProjector k M‖) ^ 2 :=
    pow_le_pow_left₀ (Matrix.traceNorm_nonneg _) hle 2
  calc (M - symmTopKProjector k M).traceNorm ^ 2
    _ ≤ (2 * Real.sqrt (k : ℝ) * ‖M - symmTopKProjector k M‖) ^ 2 := hsq
    _ = 4 * (Real.sqrt (k : ℝ)) ^ 2 * ‖M - symmTopKProjector k M‖ ^ 2 := by ring
    _ = 4 * (k : ℝ) * ‖M - symmTopKProjector k M‖ ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg k)]

end CurvatureAndNuclearBound

end Papers.arxiv_2505_00940
