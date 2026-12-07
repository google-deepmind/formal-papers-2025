module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2512_17258.LagrangeReduction

import Mathlib.Topology.Order.IntermediateValue

/-!
# Regular Graph Spectra, Cone-Join QEC, and Canonical Family $\omega$ / $\psi$ Formulas

Closed-form $\omega_H$, $\lambda_*$, $\psi_H$, $\psi_{H*}^{-1}$, and $\mathrm{QEC}(K_1 + H)$ for
regular graphs, plus spectra of disjoint unions, empty/complete/even-cycle graphs, and
$p_1 K_{q_1} \cup p_2 K_{q_2}$ for Ferdi, Edy Tri Baskoro, Nobuaki Obata, and Aditya Purwa Santika,
*Quadratic Embedding Constants of Corona Graphs*
(`FBOS_QEC_CoronaGraph_20251219.tex`, Subsection 4.4 and Section 5).

## Main declarations

- **Regular graph spectra & $\omega_H$ / $\psi_H$**:
  `Papers.arxiv_2512_17258.isRegularOfDegree_abs_le_of_mem_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_neg_le_and_le_of_mem_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_mem_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_mainEigenvalues_eq_singleton`,
  `Papers.arxiv_2512_17258.ncard_mainEigenvalues_eq_one_iff_isRegularOfDegree`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaOmegaPoles_eq`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaOmega_eq`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaOmega_eq_one_add`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaOmegaZeroSet_eq`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaLambdaStar_eq`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaPsi_eq`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_coronaPsiInv_eq`.
- **Cone-join QEC & sign trichotomy**:
  `Papers.arxiv_2512_17258.isRegularOfDegree_qec_join_completeGraph_unit`
  (and `_nonneg_iff`, `_pos_iff`, `_nonpos_iff`, `_neg_iff`, `_eq_zero_iff`).
- **Disjoint unions & canonical families**:
  `Papers.arxiv_2512_17258.instDecidableRelDisjointUnionAdj`,
  `Papers.arxiv_2512_17258.instLocallyFiniteDisjointUnion`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_disjointUnion`,
  `Papers.arxiv_2512_17258.instLocallyFiniteSum`,
  `Papers.arxiv_2512_17258.isRegularOfDegree_sum`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_disjointUnion`,
  `Papers.arxiv_2512_17258.mainEigenvalues_disjointUnion`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_sum`,
  `Papers.arxiv_2512_17258.mainEigenvalues_sum`,
  `Papers.arxiv_2512_17258.mainEigenvalues_bot`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_bot`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_bot`,
  `Papers.arxiv_2512_17258.mainEigenvalues_completeGraph`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_completeGraph_of_unique`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_completeGraph_of_nontrivial`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_completeGraph_of_nontrivial`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_cycleGraph_of_even`,
  `Papers.arxiv_2512_17258.twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.spectrum_adjMatrix_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.mainEigenvalues_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.not_exists_isRegularOfDegree_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.coronaOmega_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.coronaOmega_twoCliqueUnionGraph_eq_add`,
  `Papers.arxiv_2512_17258.coronaPsi_twoCliqueUnionGraph`,
  `Papers.arxiv_2512_17258.coronaLambdaStar_twoCliqueUnionGraph_mem_Ioo`.

## Source correspondence

Corresponds to `FBOS_QEC_CoronaGraph_20251219.tex`:
- Subsection 4.4: Sections 1–3.
- Section 5 (`\label{05ex:H=empty graph}`, `lines 2401–2445`): Sections 4–6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open Set SimpleGraph Matrix
open scoped Matrix

/-! ### 1. Regular Graphs: Main Eigenvalues and Adjacency Eigenvalue Bounds -/

section RegularMainEigenvalues

private lemma ncard_neighborSet_of_reg {V₂ : Type*} {H : SimpleGraph V₂} [LocallyFinite H]
    {κ : ℕ} (hH : H.IsRegularOfDegree κ) (x : V₂) : (H.neighborSet x).ncard = κ := by
  rw [H.ncard_neighborSet, hH x]

private lemma adjMatrix_mulVec_apply_filter {V₂ : Type*} [Fintype V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (v : V₂ → ℝ) (x : V₂) :
    (H.adjMatrix ℝ *ᵥ v) x = ∑ y ∈ Finset.univ.filter (H.Adj x), v y := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_filter]

private lemma card_filter_adj_eq_ncard {V₂ : Type*} [Fintype V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (x : V₂) :
    (Finset.univ.filter (H.Adj x)).card = (H.neighborSet x).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [mem_neighborSet]

private lemma adjMatrix_mulVec_one_of_isRegularOfDegree {V₂ : Type*} [Fintype V₂]
    {H : SimpleGraph V₂} [LocallyFinite H] [DecidableRel H.Adj] {κ : ℕ}
    (hH : H.IsRegularOfDegree κ) : H.adjMatrix ℝ *ᵥ (1 : V₂ → ℝ) = (κ : ℝ) • (1 : V₂ → ℝ) := by
  ext x
  rw [adjMatrix_mulVec_apply_filter]
  simp [card_filter_adj_eq_ncard, ncard_neighborSet_of_reg hH x]

private lemma mul_sum_eq_of_eig {V₂ : Type*} [Fintype V₂] {H : SimpleGraph V₂} [LocallyFinite H]
    [DecidableRel H.Adj] {κ : ℕ} (hH : H.IsRegularOfDegree κ) {α : ℝ} {v : V₂ → ℝ}
    (hAv : H.adjMatrix ℝ *ᵥ v = α • v) : α * ∑ x : V₂, v x = (κ : ℝ) * ∑ x : V₂, v x := by
  have h1 : dotProduct (1 : V₂ → ℝ) (H.adjMatrix ℝ *ᵥ v) = α * ∑ x : V₂, v x := by
    rw [hAv, dotProduct_smul, smul_eq_mul]
    simp [dotProduct]
  have h2 : dotProduct (1 : V₂ → ℝ) (H.adjMatrix ℝ *ᵥ v) = (κ : ℝ) * ∑ x : V₂, v x := by
    rw [(H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      adjMatrix_mulVec_one_of_isRegularOfDegree hH, dotProduct_smul, smul_eq_mul]
    simp [dotProduct]
  exact h1.symm.trans h2

/-- Every real adjacency eigenvalue `α` of a `κ`-regular finite simple graph satisfies `|α| ≤ κ`. -/
theorem isRegularOfDegree_abs_le_of_mem_spectrum_adjMatrix {V₂ : Type*} [Fintype V₂]
    [DecidableEq V₂]
    {H : SimpleGraph V₂} [LocallyFinite H] [DecidableRel H.Adj] {κ : ℕ}
    (hH : H.IsRegularOfDegree κ) {α : ℝ} (hα : α ∈ spectrum ℝ (H.adjMatrix ℝ)) :
    |α| ≤ (κ : ℝ) := by
  have hncard := ncard_neighborSet_of_reg hH
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hα
  obtain ⟨v, hv0, hAv⟩ := hα
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hv0
  obtain ⟨x₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun x ↦ |v x|) ⟨x₁, Finset.mem_univ x₁⟩
  have hval := congrFun hAv x₀
  rw [adjMatrix_mulVec_apply_filter, Pi.smul_apply, smul_eq_mul] at hval
  refine le_of_mul_le_mul_right (calc
    |α| * |v x₀| = |∑ y ∈ Finset.univ.filter (H.Adj x₀), v y| :=
        (abs_mul α (v x₀)).symm.trans (congrArg abs hval).symm
    _ ≤ ∑ y ∈ Finset.univ.filter (H.Adj x₀), |v y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ Finset.univ.filter (H.Adj x₀), |v x₀| :=
        Finset.sum_le_sum fun y _ ↦ hmax y (Finset.mem_univ y)
    _ = (κ : ℝ) * |v x₀| := by simp [card_filter_adj_eq_ncard, hncard x₀])
    (lt_of_lt_of_le (abs_pos.mpr hx₁) (hmax x₁ (Finset.mem_univ x₁)))

/-- Every real adjacency eigenvalue `α` of a `κ`-regular finite simple graph lies in `[-κ, κ]`. -/
theorem isRegularOfDegree_neg_le_and_le_of_mem_spectrum_adjMatrix {V₂ : Type*} [Fintype V₂]
    [DecidableEq V₂] {H : SimpleGraph V₂} [LocallyFinite H] [DecidableRel H.Adj] {κ : ℕ}
    (hH : H.IsRegularOfDegree κ) :
    ∀ α ∈ spectrum ℝ (H.adjMatrix ℝ), -(κ : ℝ) ≤ α ∧ α ≤ (κ : ℝ) :=
  fun _ hα ↦ abs_le.mp (isRegularOfDegree_abs_le_of_mem_spectrum_adjMatrix hH hα)

section NonemptyRegular

variable {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {H : SimpleGraph V₂} [LocallyFinite H] {κ : ℕ}

private lemma mem_mainEigenvalues_of_reg [DecidableRel H.Adj] (hH : H.IsRegularOfDegree κ) :
    (κ : ℝ) ∈ H.mainEigenvalues := by
  rw [H.mem_mainEigenvalues_iff, H.isMainEigenvalue_iff]
  exact ⟨1, adjMatrix_mulVec_one_of_isRegularOfDegree hH, by simp [Fintype.card_ne_zero]⟩

/-- If `H` is `κ`-regular on a nonempty finite vertex type,
`(κ : ℝ) ∈ spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem isRegularOfDegree_mem_spectrum_adjMatrix [DecidableEq V₂] [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) : (κ : ℝ) ∈ spectrum ℝ (H.adjMatrix ℝ) :=
  mainEigenvalues_subset_spectrum_adjMatrix H (mem_mainEigenvalues_of_reg hH)

/-- For `κ`-regular `H` on a nonempty finite vertex type, `H.mainEigenvalues = {(κ : ℝ)}`. -/
theorem isRegularOfDegree_mainEigenvalues_eq_singleton [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) : H.mainEigenvalues = {(κ : ℝ)} := by
  refine Set.Subset.antisymm (fun α hα ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr (mem_mainEigenvalues_of_reg hH))
  rw [H.mem_mainEigenvalues_iff, H.isMainEigenvalue_iff] at hα
  obtain ⟨v, hAv, hsum⟩ := hα
  exact mul_right_cancel₀ hsum (mul_sum_eq_of_eig hH hAv)

end NonemptyRegular

/-- A finite simple graph on a nonempty vertex type has one main eigenvalue iff it is regular. -/
theorem ncard_mainEigenvalues_eq_one_iff_isRegularOfDegree {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    (H : SimpleGraph V₂) [LocallyFinite H] [DecidableRel H.Adj] :
    H.mainEigenvalues.ncard = 1 ↔ ∃ κ : ℕ, H.IsRegularOfDegree κ := by
  have hreg : ∀ d : ℕ, H.IsRegularOfDegree d ↔ ∀ x : V₂, (H.neighborSet x).ncard = d :=
    fun _ ↦ forall_congr' fun x ↦ by rw [← H.ncard_neighborSet]
  simp_rw [hreg]
  rw [H.ncard_mainEigenvalues_eq_one_iff]
  exact exists_congr fun _ ↦ forall_congr' fun x ↦ by rw [← H.ncard_neighborSet]

end RegularMainEigenvalues

/-! ### 2. Closed-Form $\omega_H$, $\lambda_*$, $\psi_H$, and $\psi_{H*}^{-1}$ for Regular Graphs -/

section RegularOmegaPsi

variable {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {H : SimpleGraph V₂} [LocallyFinite H] {κ : ℕ}

/-- For `κ`-regular `H` on a nonempty finite vertex type, `coronaOmegaPoles H = {-(κ : ℝ) - 2}`. -/
theorem isRegularOfDegree_coronaOmegaPoles_eq (hH : H.IsRegularOfDegree κ) :
    coronaOmegaPoles H = {-(κ : ℝ) - 2} := by
  let _ := Classical.decRel H.Adj
  rw [coronaOmegaPoles_eq_image H, isRegularOfDegree_mainEigenvalues_eq_singleton hH]
  have hs : ({(κ : ℝ)} \ {-2} : Set ℝ) = {(κ : ℝ)} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    linarith [Nat.cast_nonneg (α := ℝ) κ]
  rw [hs, Set.image_singleton]

/-- Combined rational closed form of `coronaOmega H lam` for `κ`-regular `H` (`lam ≠ -κ - 2`). -/
theorem isRegularOfDegree_coronaOmega_eq (hH : H.IsRegularOfDegree κ) {lam : ℝ}
    (hlam : lam ≠ -(κ : ℝ) - 2) : coronaOmega H lam =
      (((Fintype.card V₂ : ℝ) + 1) * lam + ((κ : ℝ) + 2)) / ((κ : ℝ) + 2 + lam) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  let A := H.adjMatrix ℝ
  have hA : A.IsSymm := H.isSymm_adjMatrix (α := ℝ)
  have hmain : matrixMainEigenvalues A = {(κ : ℝ)} :=
    (matrixMainEigenvalues_adjMatrix H).trans (isRegularOfDegree_mainEigenvalues_eq_singleton hH)
  have hw0 : projAllOnesSq A (-2) = 0 := (projAllOnesSq_eq_zero_iff A (-2)).mpr
    (by rw [hmain, Set.mem_singleton_iff]; linarith [Nat.cast_nonneg (α := ℝ) κ])
  have hother : matrixMainOtherFinset A = {(κ : ℝ)} := by
    ext α
    rw [mem_matrixMainOtherFinset_iff, hmain, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by subst h; linarith [Nat.cast_nonneg (α := ℝ) κ]⟩⟩
  have hwk : projAllOnesSq A (κ : ℝ) = Fintype.card V₂ := by
    have hs := one_add_projAllOnesSq_add_sum_other hA
    rw [hw0, hother, Finset.sum_singleton] at hs
    linarith
  rw [← coronaOmega_adjMatrix H, matrixCoronaOmega_def, hw0, hother, Finset.sum_singleton, hwk]
  field_simp [show (κ : ℝ) + 2 + lam ≠ 0 from fun h0 ↦ hlam (by linarith)]
  ring

/-- Partial-fraction closed form of `coronaOmega H lam` for `κ`-regular `H` (`lam ≠ -κ - 2`). -/
theorem isRegularOfDegree_coronaOmega_eq_one_add (hH : H.IsRegularOfDegree κ) {lam : ℝ}
    (hlam : lam ≠ -(κ : ℝ) - 2) :
    coronaOmega H lam = 1 + (Fintype.card V₂ : ℝ) * lam / ((κ : ℝ) + 2 + lam) := by
  rw [isRegularOfDegree_coronaOmega_eq hH hlam]
  field_simp [show (κ : ℝ) + 2 + lam ≠ 0 from fun h0 ↦ hlam (by linarith)]
  ring

/-- Singleton zero-set formula for `coronaOmegaZeroSet H` of `κ`-regular `H`. -/
theorem isRegularOfDegree_coronaOmegaZeroSet_eq (hH : H.IsRegularOfDegree κ) :
    coronaOmegaZeroSet H = {-((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)} := by
  let n : ℝ := Fintype.card V₂
  have hn_pos : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn1_ne : n + 1 ≠ 0 := by linarith
  ext lam
  rw [mem_coronaOmegaZeroSet_iff, isRegularOfDegree_coronaOmegaPoles_eq hH, Set.mem_singleton_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hlam, hom0⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · rw [isRegularOfDegree_coronaOmega_eq hH hlam, div_eq_zero_iff] at hom0
    exact (eq_div_iff hn1_ne).mpr (by linarith [hom0.resolve_right fun h0 ↦ hlam (by linarith)])
  · subst hEq
    have hne : -((κ : ℝ) + 2) / (n + 1) ≠ -(κ : ℝ) - 2 := fun h ↦ by
      nlinarith [(div_eq_iff hn1_ne).mp h, show (0 : ℝ) < (κ : ℝ) + 2 by positivity]
    refine ⟨hne, ?_⟩
    rw [isRegularOfDegree_coronaOmega_eq hH hne]
    have hnum : (n + 1) * (-((κ : ℝ) + 2) / (n + 1)) + ((κ : ℝ) + 2) = 0 := by
      field_simp [hn1_ne]
      ring
    dsimp [n] at hnum
    rw [hnum, zero_div]

/-- Closed form `coronaLambdaStar H = -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)`. -/
theorem isRegularOfDegree_coronaLambdaStar_eq (hH : H.IsRegularOfDegree κ) :
    coronaLambdaStar H = -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1) := by
  rw [coronaLambdaStar_eq_sSup, isRegularOfDegree_coronaOmegaZeroSet_eq hH, csSup_singleton]

/-- Closed-form rational expression for `coronaPsi H lam` of `κ`-regular `H` (`lam ≠ λ_*`). -/
theorem isRegularOfDegree_coronaPsi_eq (hH : H.IsRegularOfDegree κ) {lam : ℝ}
    (hlam : lam ≠ -((κ : ℝ) + 2) / ((Fintype.card V₂ : ℝ) + 1)) : coronaPsi H lam =
      lam * (lam + (κ : ℝ) + 2) / (((Fintype.card V₂ : ℝ) + 1) * lam + ((κ : ℝ) + 2)) := by
  by_cases hpole : lam = -(κ : ℝ) - 2
  · subst hpole
    let _ := Classical.decEq V₂
    let _ := Classical.decRel H.Adj
    have hmem : (κ : ℝ) ∈ matrixMainEigenvalues (H.adjMatrix ℝ) \ {-2} := by
      rw [matrixMainEigenvalues_adjMatrix H, isRegularOfDegree_mainEigenvalues_eq_singleton hH]
      exact ⟨Set.mem_singleton _, fun h ↦ by
        rw [Set.mem_singleton_iff] at h
        linarith [Nat.cast_nonneg (α := ℝ) κ]⟩
    rw [← coronaPsi_adjMatrix H, matrixCoronaPsi_neg_sub_two (H.adjMatrix ℝ) hmem,
      show -(κ : ℝ) - 2 + (κ : ℝ) + 2 = 0 by ring, mul_zero, zero_div]
  · have hnp : lam ∉ coronaOmegaPoles H := by
      rw [isRegularOfDegree_coronaOmegaPoles_eq hH]
      exact hpole
    have hn1_ne : (Fintype.card V₂ : ℝ) + 1 ≠ 0 := by positivity
    have hnum_ne : ((Fintype.card V₂ : ℝ) + 1) * lam + ((κ : ℝ) + 2) ≠ 0 := fun h0 ↦
      hlam ((eq_div_iff hn1_ne).mpr (by linarith))
    rw [coronaPsi_eq_div_coronaOmega H hnp, isRegularOfDegree_coronaOmega_eq hH hpole]
    field_simp [hnum_ne, show (κ : ℝ) + 2 + lam ≠ 0 from fun h0 ↦ hpole (by linarith)]
    ring

/-- Closed-form quadratic radical expression for `coronaPsiInv H y` of `κ`-regular `H`. -/
theorem isRegularOfDegree_coronaPsiInv_eq (hH : H.IsRegularOfDegree κ) (y : ℝ) :
    coronaPsiInv H y = ((((Fintype.card V₂ : ℝ) + 1) * y - ((κ : ℝ) + 2)) +
      Real.sqrt ((((Fintype.card V₂ : ℝ) + 1) * y - ((κ : ℝ) + 2)) ^ 2 +
        4 * ((κ : ℝ) + 2) * y)) / 2 := by
  let n : ℝ := Fintype.card V₂
  let c : ℝ := (κ : ℝ) + 2
  let D : ℝ := ((n + 1) * y - c) ^ 2 + 4 * c * y
  have hn1 : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hc2 : 2 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) κ]
  have hD_pos : 0 < D := by
    by_cases hy0 : y = 0
    · dsimp [D]
      rw [hy0]
      nlinarith
    · rw [show D = ((n - 1) * y - c) ^ 2 + 4 * n * y ^ 2 by dsimp [D]; ring]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (sq_pos_of_ne_zero hy0))
  let s : ℝ := Real.sqrt D
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  let r : ℝ := (((n + 1) * y - c) + s) / 2
  have hn1_pos : 0 < n + 1 := by linarith
  have hr_gt : coronaLambdaStar H < r := by
    rw [isRegularOfDegree_coronaLambdaStar_eq hH]
    change -c / (n + 1) < (((n + 1) * y - c) + s) / 2
    rw [div_lt_div_iff₀ hn1_pos zero_lt_two]
    suffices -((n + 1) ^ 2 * y - (n - 1) * c) < (n + 1) * s by linarith
    by_cases hneg : -((n + 1) ^ 2 * y - (n - 1) * c) ≤ 0
    · exact lt_of_le_of_lt hneg (mul_pos hn1_pos hs_pos)
    · push Not at hneg
      nlinarith [mul_pos hn1_pos hs_pos, show 0 < 4 * n * c ^ 2 by positivity,
        show ((n + 1) * s) ^ 2 - (-((n + 1) ^ 2 * y - (n - 1) * c)) ^ 2 = 4 * n * c ^ 2 by
          rw [mul_pow, hs_sq]; dsimp [D]; ring]
  have hl_eq : coronaLambdaStar H = -c / (n + 1) := isRegularOfDegree_coronaLambdaStar_eq hH
  have hden_pos : 0 < (n + 1) * r + c := by linarith [(div_lt_iff₀ hn1_pos).mp (hl_eq ▸ hr_gt)]
  have hpsi_r : coronaPsi H r = y := by
    rw [isRegularOfDegree_coronaPsi_eq hH (by linarith : r ≠ -c / (n + 1)),
      show r + (κ : ℝ) + 2 = r + c by dsimp [c]; ring]
    change r * (r + c) / ((n + 1) * r + c) = y
    rw [div_eq_iff hden_pos.ne']
    have hquad : D = (2 * r - ((n + 1) * y - c)) ^ 2 := by
      rw [← show s = 2 * r - ((n + 1) * y - c) by dsimp [r]; ring, hs_sq]
    dsimp [D] at hquad
    linarith [show r * (r + c) - y * ((n + 1) * r + c) =
      ((2 * r - ((n + 1) * y - c)) ^ 2 - (((n + 1) * y - c) ^ 2 + 4 * c * y)) / 4 by ring]
  conv_lhs => rw [← hpsi_r]
  exact coronaPsiInv_coronaPsi H hr_gt

end RegularOmegaPsi

/-! ### 3. Cone-Join `QEC(K₁ + H)` and Sign Trichotomy for Regular Graphs -/

section ConeJoinQEC

private lemma sInf_spectrum_adjMatrix_mul_sum_sq_le {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] (v : V₂ → ℝ) :
    sInf (spectrum ℝ (H.adjMatrix ℝ)) * ∑ x : V₂, v x ^ 2 ≤ dotProduct v (H.adjMatrix ℝ *ᵥ v) := by
  let A := H.adjMatrix ℝ
  have hH : A.IsHermitian := H.isHermitian_adjMatrix_real
  have hproj_nn : ∀ α : ℝ, 0 ≤ dotProduct v (A.realSpectralProj α *ᵥ v) := fun α ↦ by
    have h := Matrix.dotProduct_mulVec (A.realSpectralProj α *ᵥ v) (A.realSpectralProj α) v
    rw [← Matrix.mulVec_transpose, A.realSpectralProj_transpose, Matrix.mulVec_mulVec,
      A.realSpectralProj_mul_self] at h
    rw [dotProduct_comm, ← h]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hv_sq : ∑ x : V₂, v x ^ 2 =
      ∑ α ∈ A.charpoly.roots.toFinset, dotProduct v (A.realSpectralProj α *ᵥ v) := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, Matrix.sum_realSpectralProj_eq_one hH,
      Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hAv : dotProduct v (A *ᵥ v) =
      ∑ α ∈ A.charpoly.roots.toFinset, α * dotProduct v (A.realSpectralProj α *ᵥ v) := by
    conv_lhs => rw [← Matrix.sum_smul_realSpectralProj_eq hH]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hv_sq, Finset.mul_sum, hAv]
  refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_right ?_ (hproj_nn α)
  exact (isLeast_sInf_spectrum_adjMatrix H).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hα)))

private lemma dotProduct_cone_zero_sum_eq {V₂ : Type*} [Fintype V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (b : V₂ → ℝ) :
    dotProduct (Sum.elim (fun _ : Unit ↦ -∑ x : V₂, b x) b)
        ((((completeGraph Unit).join H).distanceMatrix ℝ) *ᵥ
          Sum.elim (fun _ : Unit ↦ -∑ x : V₂, b x) b) =
      -2 * (∑ x : V₂, b x ^ 2) - dotProduct b (H.adjMatrix ℝ *ᵥ b) := by
  classical
  let g : Unit ⊕ V₂ → ℝ := Sum.elim (fun _ ↦ -∑ x : V₂, b x) b
  have hg0 : allOnesMatrix (Unit ⊕ V₂) ℝ *ᵥ g = 0 := by
    ext u
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, g]
  change dotProduct g ((((completeGraph Unit).join H).distanceMatrix ℝ) *ᵥ g) = _
  rw [distanceMatrix_join_completeGraph_unit H, two_nsmul, two_nsmul, Matrix.sub_mulVec,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hg0, add_zero, Matrix.one_mulVec]
  have hinl : (((completeGraph Unit).join H).adjMatrix ℝ *ᵥ g) (Sum.inl ()) = ∑ y : V₂, b y := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, g]
  have hinr : ∀ x : V₂, (((completeGraph Unit).join H).adjMatrix ℝ *ᵥ g) (Sum.inr x) =
      -(∑ y : V₂, b y) + (H.adjMatrix ℝ *ᵥ b) x := fun x ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, g]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Pi.sub_apply, Pi.add_apply,
    Pi.zero_apply, hinl, hinr, g, Sum.elim_inl, Sum.elim_inr]
  simp_rw [show ∀ x : V₂, b x * (0 - (b x + b x) - (-(∑ y : V₂, b y) + (H.adjMatrix ℝ *ᵥ b) x)) =
      b x * ∑ y : V₂, b y - 2 * b x ^ 2 - b x * (H.adjMatrix ℝ *ᵥ b) x from fun _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma cone_rayleigh_div_le_qec {V₂ : Type*} [Fintype V₂] [Nonempty V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] {b : V₂ → ℝ} (hb : b ≠ 0) :
    (-2 * ∑ x : V₂, b x ^ 2 - dotProduct b (H.adjMatrix ℝ *ᵥ b)) /
      ((∑ x : V₂, b x) ^ 2 + ∑ x : V₂, b x ^ 2) ≤ ((completeGraph Unit).join H).qec := by
  obtain ⟨x₀⟩ := ‹Nonempty V₂›
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hb
  have : Nontrivial (Unit ⊕ V₂) := ⟨⟨Sum.inl (), Sum.inr x₀, Sum.inl_ne_inr⟩⟩
  let N : ℝ := (∑ x : V₂, b x) ^ 2 + ∑ x : V₂, b x ^ 2
  have hN_pos : 0 < N := add_pos_of_nonneg_of_pos (sq_nonneg _)
    (lt_of_lt_of_le (sq_pos_of_ne_zero hx₁)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (b x)) (Finset.mem_univ x₁)))
  let s : ℝ := (Real.sqrt N)⁻¹
  let b' : V₂ → ℝ := s • b
  have hs2 : s ^ 2 = N⁻¹ := by dsimp [s]; rw [inv_pow, Real.sq_sqrt hN_pos.le]
  have hb'_sum : ∑ x : V₂, b' x = s * ∑ x : V₂, b x := by
    rw [show (∑ x : V₂, b' x) = ∑ x : V₂, s * b x from rfl, ← Finset.mul_sum]
  have hb'_sq : ∑ x : V₂, b' x ^ 2 = s ^ 2 * ∑ x : V₂, b x ^ 2 := by
    dsimp [b']
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let g : Unit ⊕ V₂ → ℝ := Sum.elim (fun _ ↦ -∑ x : V₂, b' x) b'
  have hg : g ∈ qecSphere (Unit ⊕ V₂) := mem_qecSphere_iff.mpr ⟨by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, g, Sum.elim_inl, Sum.elim_inr]
    rw [hb'_sum, hb'_sq, show (-(s * ∑ x : V₂, b x)) ^ 2 + s ^ 2 * ∑ x : V₂, b x ^ 2 = s ^ 2 * N by
      dsimp [N]; ring, hs2, inv_mul_cancel₀ hN_pos.ne'], by simp [Fintype.sum_sum_type, g]⟩
  refine (le_of_eq ?_).trans (dotProduct_cone_zero_sum_eq H b' ▸
    ((completeGraph Unit).join H).le_qec_of_mem_qecSphere hg)
  rw [hb'_sq, show H.adjMatrix ℝ *ᵥ b' = s • (H.adjMatrix ℝ *ᵥ b) by
      dsimp [b']; rw [Matrix.mulVec_smul],
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, ← hs2]
  ring

section ConeJoinRegular

variable {V₂ : Type*} [Fintype V₂] [Nonempty V₂] {H : SimpleGraph V₂} [LocallyFinite H] {κ : ℕ}

private lemma le_qec_cone_const_branch (hH : H.IsRegularOfDegree κ) :
    -2 + (2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1) ≤
      ((completeGraph Unit).join H).qec := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V₂›
  let n : ℝ := Fintype.card V₂
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V₂)
  refine (le_of_eq ?_).trans
    (cone_rayleigh_div_le_qec H (fun h0 ↦ by simpa using congrFun h0 x₀ : (1 : V₂ → ℝ) ≠ 0))
  rw [adjMatrix_mulVec_one_of_isRegularOfDegree hH, dotProduct_smul, smul_eq_mul]
  simp only [Pi.one_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    dotProduct]
  change -2 + (2 * n - (κ : ℝ)) / (n + 1) = (-2 * n - (κ : ℝ) * n) / (n ^ 2 + n)
  field_simp [hn.ne', (by linarith : n + 1 ≠ 0), (by nlinarith : n ^ 2 + n ≠ 0)]
  ring

private lemma le_qec_cone_eigen_branch [DecidableEq V₂] [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    -2 + (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ≤ ((completeGraph Unit).join H).qec := by
  obtain ⟨x₀⟩ := ‹Nonempty V₂›
  let α₀ := sInf (spectrum ℝ (H.adjMatrix ℝ))
  by_cases hα : α₀ = (κ : ℝ)
  · let A := H.adjMatrix ℝ
    have hH' : A.IsHermitian := H.isHermitian_adjMatrix_real
    have hA_eq : A = (κ : ℝ) • 1 := by
      rw [← Matrix.sum_smul_realSpectralProj_eq hH', ← Matrix.sum_realSpectralProj_eq_one hH',
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα_mem ↦ ?_
      have hm : α ∈ spectrum ℝ (H.adjMatrix ℝ) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hα_mem))
      rw [le_antisymm (isRegularOfDegree_neg_le_and_le_of_mem_spectrum_adjMatrix hH α hm).2
        (hα ▸ (isLeast_sInf_spectrum_adjMatrix H).2 hm)]
    have hx₀ : (0 : ℝ) = (κ : ℝ) := by simpa [A] using congrFun (congrFun hA_eq x₀) x₀
    have hconst := le_qec_cone_const_branch hH
    have hnn : (0 : ℝ) ≤ (2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1) := by
      rw [← hx₀, sub_zero]
      positivity
    change -2 + -α₀ ≤ _
    rw [hα, ← hx₀, neg_zero]
    linarith
  · have hmem : α₀ ∈ spectrum ℝ (H.adjMatrix ℝ) := (isLeast_sInf_spectrum_adjMatrix H).1
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmem
    obtain ⟨w, hw0, hAw⟩ := hmem
    have hw_sum : ∑ x : V₂, w x = 0 :=
      (mul_eq_zero.mp (by linarith [mul_sum_eq_of_eig hH hAw] :
        (α₀ - (κ : ℝ)) * ∑ x : V₂, w x = 0)).resolve_left (sub_ne_zero.mpr hα)
    have hS_ne : ∑ x : V₂, w x ^ 2 ≠ 0 := by
      obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hw0
      exact (lt_of_lt_of_le (sq_pos_of_ne_zero hx₁)
        (Finset.single_le_sum (fun x _ ↦ sq_nonneg (w x)) (Finset.mem_univ x₁))).ne'
    refine (le_of_eq ?_).trans (cone_rayleigh_div_le_qec H hw0)
    rw [hw_sum, hAw, dotProduct_smul, smul_eq_mul,
      show dotProduct w w = ∑ x : V₂, w x ^ 2 by simp [dotProduct, sq]]
    field_simp [hS_ne]
    ring

/-- Exact quadratic embedding constant of `(completeGraph Unit).join H` (`K₁ + H`) for `κ`-regular
`H` on a nonempty finite vertex type. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit [DecidableEq V₂] [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    ((completeGraph Unit).join H).qec = -2 + max (-sInf (spectrum ℝ (H.adjMatrix ℝ)))
      ((2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1)) := by
  obtain ⟨x₀⟩ := ‹Nonempty V₂›
  have : Nontrivial (Unit ⊕ V₂) := ⟨⟨Sum.inl (), Sum.inr x₀, Sum.inl_ne_inr⟩⟩
  let n : ℝ := Fintype.card V₂
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hn1_pos : 0 < n + 1 := by linarith
  let M : ℝ := -2 + max (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ((2 * n - (κ : ℝ)) / (n + 1))
  refine le_antisymm (qec_le_iff.mpr fun g hg ↦ ?_) ?_
  · obtain ⟨hg_sq, hg_sum⟩ := mem_qecSphere_iff.mp hg
    let b : V₂ → ℝ := fun x ↦ g (Sum.inr x)
    have hg_eq : g = Sum.elim (fun _ ↦ -∑ x : V₂, b x) b := by
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hg_sum
      ext (⟨⟩ | x)
      · simp only [Sum.elim_inl]; dsimp [b]; linarith
      · rfl
    let c : ℝ := (∑ x : V₂, b x) / n
    let w : V₂ → ℝ := fun x ↦ b x - c
    have hsum_b : ∑ x : V₂, b x = c * n := by dsimp [c]; exact (div_mul_cancel₀ _ hn_pos.ne').symm
    have hw_sum : ∑ x : V₂, w x = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [n] at hsum_b
      linarith
    have hb_sq : ∑ x : V₂, b x ^ 2 = c ^ 2 * n + ∑ x : V₂, w x ^ 2 := by
      simp_rw [show ∀ x : V₂, b x ^ 2 = c ^ 2 + 2 * c * w x + w x ^ 2 from fun x ↦ by
        rw [show b x = c + w x by simp [w]]; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
        hw_sum, mul_zero, add_zero]
      simp [n, mul_comm]
    have hnorm : c ^ 2 * n * (n + 1) + ∑ x : V₂, w x ^ 2 = 1 := by
      rw [hg_eq, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at hg_sq
      simp only [Sum.elim_inl, Sum.elim_inr] at hg_sq
      rw [hsum_b, hb_sq] at hg_sq
      linarith [show (-(c * n)) ^ 2 + c ^ 2 * n = c ^ 2 * n * (n + 1) by ring]
    have hw1 : dotProduct w (1 : V₂ → ℝ) = 0 := by simpa [dotProduct] using hw_sum
    have h1Aw : dotProduct (1 : V₂ → ℝ) (H.adjMatrix ℝ *ᵥ w) = 0 := by
      rw [(H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
        adjMatrix_mulVec_one_of_isRegularOfDegree hH, dotProduct_smul, hw1, smul_zero]
    have hdot_b : dotProduct b (H.adjMatrix ℝ *ᵥ b) =
        c ^ 2 * n * (κ : ℝ) + dotProduct w (H.adjMatrix ℝ *ᵥ w) := by
      rw [show b = c • (1 : V₂ → ℝ) + w from funext fun x ↦ by simp [w], Matrix.mulVec_add,
        Matrix.mulVec_smul, adjMatrix_mulVec_one_of_isRegularOfDegree hH]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hw1, h1Aw, show dotProduct (1 : V₂ → ℝ) 1 = n by simp [dotProduct, n]]
      ring
    have hM1 : -2 + (2 * n - (κ : ℝ)) / (n + 1) ≤ M := by
      dsimp [M]
      linarith [le_max_right (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ((2 * n - (κ : ℝ)) / (n + 1))]
    have hM2 : -2 + (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ≤ M := by
      dsimp [M]
      linarith [le_max_left (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ((2 * n - (κ : ℝ)) / (n + 1))]
    have hc_le := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ c ^ 2 * n * (n + 1))
    have hw_nn : 0 ≤ ∑ x : V₂, w x ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg (w x)
    have hc_eq : -c ^ 2 * n * ((κ : ℝ) + 2) =
        (-2 + (2 * n - (κ : ℝ)) / (n + 1)) * (c ^ 2 * n * (n + 1)) := by
      field_simp [hn1_pos.ne']
      ring
    change _ ≤ M
    rw [hg_eq, dotProduct_cone_zero_sum_eq H b, hb_sq, hdot_b, ← mul_one M, ← hnorm, mul_add]
    linarith [sInf_spectrum_adjMatrix_mul_sum_sq_le H w, hc_le,
      mul_le_mul_of_nonneg_right hM2 hw_nn, hc_eq]
  · rcases max_choice (-sInf (spectrum ℝ (H.adjMatrix ℝ))) ((2 * n - (κ : ℝ)) / (n + 1)) with
        hEq | hEq <;>
      dsimp [M] <;> rw [hEq]
    · exact le_qec_cone_eigen_branch hH
    · exact le_qec_cone_const_branch hH

private lemma two_mul_card_sub_div_lt_two :
    (2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1) < 2 := by
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (Fintype.card V₂ : ℝ) + 1)]
  linarith [Nat.cast_nonneg (α := ℝ) κ]

/-- Nonnegativity criterion `0 ≤ ((completeGraph Unit).join H).qec ↔ sInf ≤ -2`. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit_nonneg_iff [DecidableEq V₂]
    [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    0 ≤ ((completeGraph Unit).join H).qec ↔ sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤ -2 := by
  rw [isRegularOfDegree_qec_join_completeGraph_unit hH]
  have hlt := two_mul_card_sub_div_lt_two (V₂ := V₂) (κ := κ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmax : 2 ≤ max (-sInf (spectrum ℝ (H.adjMatrix ℝ)))
        ((2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1)) := by linarith
    rcases le_max_iff.mp hmax with h1 | h2 <;> linarith
  · linarith [le_max_left (-sInf (spectrum ℝ (H.adjMatrix ℝ)))
      ((2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1))]

/-- Strict positivity criterion `0 < ((completeGraph Unit).join H).qec ↔ sInf < -2`. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit_pos_iff [DecidableEq V₂] [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    0 < ((completeGraph Unit).join H).qec ↔ sInf (spectrum ℝ (H.adjMatrix ℝ)) < -2 := by
  rw [isRegularOfDegree_qec_join_completeGraph_unit hH]
  have hlt := two_mul_card_sub_div_lt_two (V₂ := V₂) (κ := κ)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmax : 2 < max (-sInf (spectrum ℝ (H.adjMatrix ℝ)))
        ((2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1)) := by linarith
    rcases lt_max_iff.mp hmax with h1 | h2 <;> linarith
  · linarith [le_max_left (-sInf (spectrum ℝ (H.adjMatrix ℝ)))
      ((2 * (Fintype.card V₂ : ℝ) - (κ : ℝ)) / ((Fintype.card V₂ : ℝ) + 1))]

/-- Nonpositivity criterion `((completeGraph Unit).join H).qec ≤ 0 ↔ -2 ≤ sInf`. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit_nonpos_iff [DecidableEq V₂]
    [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    ((completeGraph Unit).join H).qec ≤ 0 ↔ -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) := by
  rw [← not_lt, isRegularOfDegree_qec_join_completeGraph_unit_pos_iff hH, not_lt]

/-- Negativity criterion `((completeGraph Unit).join H).qec < 0 ↔ -2 < sInf`. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit_neg_iff [DecidableEq V₂] [DecidableRel H.Adj]
    (hH : H.IsRegularOfDegree κ) :
    ((completeGraph Unit).join H).qec < 0 ↔ -2 < sInf (spectrum ℝ (H.adjMatrix ℝ)) := by
  rw [← not_le, isRegularOfDegree_qec_join_completeGraph_unit_nonneg_iff hH, not_le]

/-- Vanishing criterion `((completeGraph Unit).join H).qec = 0 ↔ sInf = -2`. -/
theorem isRegularOfDegree_qec_join_completeGraph_unit_eq_zero_iff [DecidableEq V₂]
    [DecidableRel H.Adj] (hH : H.IsRegularOfDegree κ) :
    ((completeGraph Unit).join H).qec = 0 ↔ sInf (spectrum ℝ (H.adjMatrix ℝ)) = -2 := by
  rw [le_antisymm_iff, isRegularOfDegree_qec_join_completeGraph_unit_nonpos_iff hH,
    isRegularOfDegree_qec_join_completeGraph_unit_nonneg_iff hH, and_comm, ← le_antisymm_iff]

end ConeJoinRegular

end ConeJoinQEC

/-! ### 4. Disjoint-Union and Binary-Sum Regularity and Spectra -/

section DisjointUnionAndSum

/-- Constructive decidability of adjacency in `SimpleGraph.disjointUnion G`. -/
scoped instance instDecidableRelDisjointUnionAdj {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (disjointUnion G).Adj := fun x y ↦
  decidable_of_iff _ (disjointUnion_adj G x y).symm

/-- `SimpleGraph.disjointUnion G` is locally finite whenever every `G i` is locally finite. -/
scoped instance instLocallyFiniteDisjointUnion {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, LocallyFinite (G i)] : LocallyFinite (disjointUnion G) :=
  fun ⟨i, u⟩ ↦ Fintype.ofBijective (fun y : (G i).neighborSet u ↦ ⟨⟨i, y.1⟩, ⟨rfl, y.2⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (sigma_mk_injective (congrArg Subtype.val h)),
     fun ⟨⟨_, v⟩, ⟨h, hadj⟩⟩ ↦ by dsimp only at h hadj; subst h; exact ⟨⟨v, hadj⟩, rfl⟩⟩

/-- If every component `G i` is `κ`-regular, then `disjointUnion G` is `κ`-regular. -/
theorem isRegularOfDegree_disjointUnion {ι : Type*} {W : ι → Type*} {G : ∀ i, SimpleGraph (W i)}
    [∀ i, LocallyFinite (G i)] {κ : ℕ} (hG : ∀ i, (G i).IsRegularOfDegree κ) :
    (disjointUnion G).IsRegularOfDegree κ := fun ⟨i, u⟩ ↦ by
  have heq : (disjointUnion G).neighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).neighborSet u := by
    ext ⟨j, v⟩
    simp only [mem_neighborSet, disjointUnion_adj, Set.mem_image]
    exact ⟨fun ⟨h, hadj⟩ ↦ by subst h; exact ⟨v, hadj, rfl⟩,
      fun ⟨w, hw, he⟩ ↦ by cases he; exact ⟨rfl, hw⟩⟩
  rw [← ncard_neighborSet, heq, Set.ncard_image_of_injective _ sigma_mk_injective,
    ncard_neighborSet, hG i u]

/-- `G₁ ⊕g G₂` is locally finite whenever `G₁` and `G₂` are locally finite. -/
scoped instance instLocallyFiniteSum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [LocallyFinite G₁] [LocallyFinite G₂] : LocallyFinite (G₁ ⊕g G₂)
  | .inl u => Fintype.ofBijective (fun y : G₁.neighborSet u ↦ ⟨.inl y.1, y.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)),
       fun | ⟨.inl v, hy⟩ => ⟨⟨v, hy⟩, rfl⟩
           | ⟨.inr w, hy⟩ => False.elim (@not_adj_sum_inl_inr V₁ V₂ G₁ G₂ u w hy)⟩
  | .inr w => Fintype.ofBijective (fun y : G₂.neighborSet w ↦ ⟨.inr y.1, y.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)),
       fun | ⟨.inl u, hy⟩ =>
               False.elim (@not_adj_sum_inl_inr V₁ V₂ G₁ G₂ u w ((G₁ ⊕g G₂).adj_symm hy))
           | ⟨.inr v, hy⟩ => ⟨⟨v, hy⟩, rfl⟩⟩

/-- If `G₁` and `G₂` are both `κ`-regular, then `G₁ ⊕g G₂` is `κ`-regular. -/
theorem isRegularOfDegree_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [LocallyFinite G₁] [LocallyFinite G₂] {κ : ℕ}
    (h₁ : G₁.IsRegularOfDegree κ) (h₂ : G₂.IsRegularOfDegree κ) : (G₁ ⊕g G₂).IsRegularOfDegree κ
  | .inl u => by rw [← ncard_neighborSet, neighborSet_sum_inl,
      Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet, h₁ u]
  | .inr w => by rw [← ncard_neighborSet, neighborSet_sum_inr,
      Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet, h₂ w]

section DisjointUnionSpectra

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i))

private lemma adjMatrix_disjointUnion_mulVec_apply [∀ i, DecidableRel (G i).Adj]
    [DecidableRel (disjointUnion G).Adj] (v : (Σ i, W i) → ℝ) (i : ι) (u : W i) :
    ((disjointUnion G).adjMatrix ℝ *ᵥ v) ⟨i, u⟩ = ((G i).adjMatrix ℝ *ᵥ fun w ↦ v ⟨i, w⟩) u := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, adjMatrix_apply]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hji.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

private def sigmaFiberSingle [DecidableEq ι] (i₀ : ι) (u₀ : W i₀ → ℝ) : (Σ i, W i) → ℝ :=
  fun x ↦ if h : x.1 = i₀ then u₀ (h ▸ x.2) else 0

private lemma sigmaFiberSingle_eig [DecidableEq ι] [∀ i, DecidableRel (G i).Adj]
    {i₀ : ι} {u₀ : W i₀ → ℝ} {α : ℝ} (hAu₀ : (G i₀).adjMatrix ℝ *ᵥ u₀ = α • u₀) :
    (disjointUnion G).adjMatrix ℝ *ᵥ sigmaFiberSingle i₀ u₀ = α • sigmaFiberSingle i₀ u₀ := by
  ext ⟨j, w⟩
  rw [adjMatrix_disjointUnion_mulVec_apply]
  by_cases hj : j = i₀
  · subst hj
    rw [show (fun z : W j ↦ sigmaFiberSingle j u₀ ⟨j, z⟩) = u₀ from
      funext fun _ ↦ by simp [sigmaFiberSingle], hAu₀]
    simp [sigmaFiberSingle]
  · rw [show (fun z : W j ↦ sigmaFiberSingle i₀ u₀ ⟨j, z⟩) = 0 from
      funext fun _ ↦ by simp [sigmaFiberSingle, hj], Matrix.mulVec_zero]
    simp [sigmaFiberSingle, hj]

/-- `spectrum ℝ ((disjointUnion G).adjMatrix ℝ) = ⋃ i, spectrum ℝ ((G i).adjMatrix ℝ)`. -/
@[simp] theorem spectrum_adjMatrix_disjointUnion [DecidableEq ι] [∀ i, DecidableEq (W i)]
    [∀ i, DecidableRel (G i).Adj] :
    spectrum ℝ ((disjointUnion G).adjMatrix ℝ) = ⋃ i : ι, spectrum ℝ ((G i).adjMatrix ℝ) := by
  ext α
  simp only [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Set.mem_iUnion]
  refine ⟨fun ⟨v, hv0, hAv⟩ ↦ ?_, fun ⟨i₀, u₀, hu₀, hAu₀⟩ ↦ ?_⟩
  · obtain ⟨⟨i, u⟩, hvu⟩ := Function.ne_iff.mp hv0
    exact ⟨i, fun w ↦ v ⟨i, w⟩, fun h0 ↦ hvu (congrFun h0 u),
      funext fun w ↦ by rw [← adjMatrix_disjointUnion_mulVec_apply G v i w, hAv]; rfl⟩
  · obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hu₀
    exact ⟨sigmaFiberSingle i₀ u₀,
      fun h0 ↦ hw₀ (by simpa [sigmaFiberSingle] using congrFun h0 ⟨i₀, w₀⟩),
      sigmaFiberSingle_eig G hAu₀⟩

/-- `(disjointUnion G).mainEigenvalues = ⋃ i, (G i).mainEigenvalues`. -/
@[simp] theorem mainEigenvalues_disjointUnion [DecidableEq ι] [∀ i, DecidableRel (G i).Adj] :
    (disjointUnion G).mainEigenvalues = ⋃ i : ι, (G i).mainEigenvalues := by
  ext α
  simp only [mem_mainEigenvalues_iff, isMainEigenvalue_iff, Set.mem_iUnion]
  refine ⟨fun ⟨v, hAv, hsum⟩ ↦ ?_, fun ⟨i₀, u₀, hAu₀, hsum₀⟩ ↦ ?_⟩
  · rw [Fintype.sum_sigma] at hsum
    obtain ⟨i, -, hsum_i⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact ⟨i, fun w ↦ v ⟨i, w⟩,
      funext fun w ↦ by rw [← adjMatrix_disjointUnion_mulVec_apply G v i w, hAv]; rfl, hsum_i⟩
  · refine ⟨sigmaFiberSingle i₀ u₀, sigmaFiberSingle_eig G hAu₀, ?_⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single i₀
      (fun j _ hji ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [sigmaFiberSingle, hji])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
    simpa [sigmaFiberSingle] using hsum₀

end DisjointUnionSpectra

section SumSpectra

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

private lemma adjMatrix_sum_mulVec_inl [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (v : V₁ ⊕ V₂ → ℝ) (x : V₁) :
    ((G₁ ⊕g G₂).adjMatrix ℝ *ᵥ v) (.inl x) = (G₁.adjMatrix ℝ *ᵥ (v ∘ Sum.inl)) x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply]

private lemma adjMatrix_sum_mulVec_inr [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    (v : V₁ ⊕ V₂ → ℝ) (y : V₂) :
    ((G₁ ⊕g G₂).adjMatrix ℝ *ᵥ v) (.inr y) = (G₂.adjMatrix ℝ *ᵥ (v ∘ Sum.inr)) y := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply]

private lemma sum_elim_zero_eig_left [DecidableRel G₁.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    {v₁ : V₁ → ℝ} {α : ℝ} (h : G₁.adjMatrix ℝ *ᵥ v₁ = α • v₁) :
    (G₁ ⊕g G₂).adjMatrix ℝ *ᵥ Sum.elim v₁ (0 : V₂ → ℝ) = α • Sum.elim v₁ (0 : V₂ → ℝ) := by
  classical
  ext (x | y)
  · rw [adjMatrix_sum_mulVec_inl, show (Sum.elim v₁ (0 : V₂ → ℝ) ∘ Sum.inl) = v₁ from rfl, h]
    rfl
  · rw [adjMatrix_sum_mulVec_inr, show (Sum.elim v₁ (0 : V₂ → ℝ) ∘ Sum.inr) = 0 from rfl,
      Matrix.mulVec_zero]
    simp

private lemma sum_elim_zero_eig_right [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj]
    {v₂ : V₂ → ℝ} {α : ℝ} (h : G₂.adjMatrix ℝ *ᵥ v₂ = α • v₂) :
    (G₁ ⊕g G₂).adjMatrix ℝ *ᵥ Sum.elim (0 : V₁ → ℝ) v₂ = α • Sum.elim (0 : V₁ → ℝ) v₂ := by
  classical
  ext (x | y)
  · rw [adjMatrix_sum_mulVec_inl, show (Sum.elim (0 : V₁ → ℝ) v₂ ∘ Sum.inl) = 0 from rfl,
      Matrix.mulVec_zero]
    simp
  · rw [adjMatrix_sum_mulVec_inr, show (Sum.elim (0 : V₁ → ℝ) v₂ ∘ Sum.inr) = v₂ from rfl, h]
    rfl

@[instance_reducible]
private def decidableRelSumAdj {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : DecidableRel (G₁ ⊕g G₂).Adj
  | .inl u, .inl v => decidable_of_iff (G₁.Adj u v) sum_adj_inl.symm
  | .inr w, .inr z => decidable_of_iff (G₂.Adj w z) sum_adj_inr.symm
  | .inl u, .inr w => isFalse (not_adj_sum_inl_inr u w)
  | .inr w, .inl u => isFalse fun h ↦ not_adj_sum_inl_inr u w h.symm

/-- `spectrum ℝ ((G₁ ⊕g G₂).adjMatrix ℝ) =
spectrum ℝ (G₁.adjMatrix ℝ) ∪ spectrum ℝ (G₂.adjMatrix ℝ)`. -/
@[simp] theorem spectrum_adjMatrix_sum [DecidableEq V₁] [DecidableEq V₂]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊕g G₂).Adj] :
    spectrum ℝ ((G₁ ⊕g G₂).adjMatrix ℝ) =
      spectrum ℝ (G₁.adjMatrix ℝ) ∪ spectrum ℝ (G₂.adjMatrix ℝ) := by
  ext α
  simp only [Set.mem_union, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun ⟨v, hv0, hAv⟩ ↦ ?_, ?_⟩
  · rcases Function.ne_iff.mp hv0 with ⟨x | y, hne⟩
    · exact Or.inl ⟨v ∘ Sum.inl, fun h0 ↦ hne (congrFun h0 x),
        funext fun z ↦ by rw [← adjMatrix_sum_mulVec_inl G₁ G₂ v z, hAv]; rfl⟩
    · exact Or.inr ⟨v ∘ Sum.inr, fun h0 ↦ hne (congrFun h0 y),
        funext fun z ↦ by rw [← adjMatrix_sum_mulVec_inr G₁ G₂ v z, hAv]; rfl⟩
  · rintro (⟨v₁, hv₁, hAv₁⟩ | ⟨v₂, hv₂, hAv₂⟩)
    · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv₁
      exact ⟨Sum.elim v₁ 0, fun h0 ↦ hx₀ (congrFun h0 (.inl x₀)), sum_elim_zero_eig_left G₁ G₂ hAv₁⟩
    · obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hv₂
      exact ⟨Sum.elim 0 v₂, fun h0 ↦ hy₀ (congrFun h0 (.inr y₀)),
        sum_elim_zero_eig_right G₁ G₂ hAv₂⟩

/-- `(G₁ ⊕g G₂).mainEigenvalues = G₁.mainEigenvalues ∪ G₂.mainEigenvalues`. -/
@[simp] theorem mainEigenvalues_sum [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊕g G₂).Adj] :
    (G₁ ⊕g G₂).mainEigenvalues = G₁.mainEigenvalues ∪ G₂.mainEigenvalues := by
  ext α
  simp only [Set.mem_union, mem_mainEigenvalues_iff, isMainEigenvalue_iff]
  refine ⟨fun ⟨v, hAv, hsum⟩ ↦ ?_, ?_⟩
  · rw [Fintype.sum_sum_type] at hsum
    by_cases h1 : ∑ x : V₁, v (.inl x) = 0
    · refine Or.inr ⟨v ∘ Sum.inr,
        funext fun y ↦ by rw [← adjMatrix_sum_mulVec_inr G₁ G₂ v y, hAv]; rfl, ?_⟩
      exact fun h0 ↦ hsum (by dsimp [Function.comp_def] at h0; rw [h1, h0, add_zero])
    · exact Or.inl ⟨v ∘ Sum.inl,
        funext fun x ↦ by rw [← adjMatrix_sum_mulVec_inl G₁ G₂ v x, hAv]; rfl, h1⟩
  · rintro (⟨v₁, hAv₁, hsum₁⟩ | ⟨v₂, hAv₂, hsum₂⟩)
    · exact ⟨Sum.elim v₁ 0, sum_elim_zero_eig_left G₁ G₂ hAv₁,
        by simpa [Fintype.sum_sum_type] using hsum₁⟩
    · exact ⟨Sum.elim 0 v₂, sum_elim_zero_eig_right G₁ G₂ hAv₂,
        by simpa [Fintype.sum_sum_type] using hsum₂⟩

end SumSpectra

end DisjointUnionAndSum

/-! ### 5. Empty Graphs, Complete Graphs, and Even Cycle Graphs -/

section CanonicalGraphSpectra

/-- On a nonempty finite vertex type, `(⊥ : SimpleGraph V₂).mainEigenvalues = {0}`. -/
@[simp] theorem mainEigenvalues_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] :
    (⊥ : SimpleGraph V₂).mainEigenvalues = {0} := by
  simpa using isRegularOfDegree_mainEigenvalues_eq_singleton (IsRegularOfDegree.bot (V := V₂))

/-- On a nonempty finite vertex type, `spectrum ℝ ((⊥ : SimpleGraph V₂).adjMatrix ℝ) = {0}`. -/
theorem spectrum_adjMatrix_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] :
    spectrum ℝ ((⊥ : SimpleGraph V₂).adjMatrix ℝ) = {0} := by
  simp

/-- On a nonempty finite vertex type,
`sInf (spectrum ℝ ((⊥ : SimpleGraph V₂).adjMatrix ℝ)) = 0`. -/
theorem sInf_spectrum_adjMatrix_bot {V₂ : Type*} [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] :
    sInf (spectrum ℝ ((⊥ : SimpleGraph V₂).adjMatrix ℝ)) = 0 := by
  rw [spectrum_adjMatrix_bot, csInf_singleton]

/-- On nonempty finite `V₂`, `completeGraph V₂` has unique main eigenvalue `card V₂ - 1`. -/
theorem mainEigenvalues_completeGraph {V₂ : Type*} [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] :
    (completeGraph V₂).mainEigenvalues = {(Fintype.card V₂ : ℝ) - 1} := by
  have h := isRegularOfDegree_mainEigenvalues_eq_singleton (IsRegularOfDegree.top (V := V₂))
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h

/-- On a `Unique` finite vertex type,
`spectrum ℝ ((completeGraph V₂).adjMatrix ℝ) = {0}`. -/
theorem spectrum_adjMatrix_completeGraph_of_unique {V₂ : Type*} [Fintype V₂] [Unique V₂]
    [DecidableEq V₂] : spectrum ℝ ((completeGraph V₂).adjMatrix ℝ) = {0} := by
  have hbot : (completeGraph V₂).adjMatrix ℝ = (⊥ : SimpleGraph V₂).adjMatrix ℝ := by
    ext u v
    simp [Subsingleton.elim u v]
  rw [hbot, spectrum_adjMatrix_bot]

/-- On nontrivial finite `V₂`,
`spectrum ℝ ((completeGraph V₂).adjMatrix ℝ) = {-1, card V₂ - 1}`. -/
theorem spectrum_adjMatrix_completeGraph_of_nontrivial {V₂ : Type*} [Fintype V₂] [Nontrivial V₂]
    [DecidableEq V₂] :
    spectrum ℝ ((completeGraph V₂).adjMatrix ℝ) = {-1, (Fintype.card V₂ : ℝ) - 1} := by
  have hmul : ∀ (v : V₂ → ℝ) (x : V₂),
      ((completeGraph V₂).adjMatrix ℝ *ᵥ v) x = (∑ y : V₂, v y) - v x := fun v x ↦ by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, top_adj, ne_eq, ite_not, ite_mul,
      zero_mul, one_mul]
    simp_rw [show ∀ y : V₂, (if x = y then 0 else v y) = v y - if x = y then v y else 0 from
      fun y ↦ by split_ifs <;> ring]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ x v]
    simp
  refine Set.Subset.antisymm (fun α hα ↦ ?_) (fun α hα ↦ ?_)
  · rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hα
    obtain ⟨v, hv0, hAv⟩ := hα
    let S : ℝ := ∑ y : V₂, v y
    have hpt : ∀ x : V₂, (α + 1) * v x = S := fun x ↦ by
      have hx := congrFun hAv x
      rw [hmul, Pi.smul_apply, smul_eq_mul] at hx
      dsimp [S]
      linarith
    by_cases hS : S = 0
    · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv0
      have h0 := hpt x₀
      rw [hS] at h0
      exact Set.mem_insert_iff.mpr (Or.inl (by linarith [(mul_eq_zero.mp h0).resolve_right hx₀]))
    · have hsum : (α + 1) * S = (Fintype.card V₂ : ℝ) * S :=
        calc (α + 1) * S = ∑ x : V₂, (α + 1) * v x := by dsimp [S]; rw [Finset.mul_sum]
          _ = ∑ _x : V₂, S := Finset.sum_congr rfl fun x _ ↦ hpt x
          _ = (Fintype.card V₂ : ℝ) * S := by simp
      exact Set.mem_insert_iff.mpr
        (Or.inr (Set.mem_singleton_iff.mpr (by linarith [mul_right_cancel₀ hS hsum])))
  · rcases Set.mem_insert_iff.mp hα with rfl | htop
    · obtain ⟨u, w, huw⟩ := exists_pair_ne V₂
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      let v : V₂ → ℝ := Pi.single u 1 - Pi.single w 1
      refine ⟨v, fun h0 ↦ by have := congrFun h0 u; simp [v, huw] at this, funext fun x ↦ ?_⟩
      rw [hmul, show ∑ y : V₂, v y = 0 by simp [v]]
      simp
    · rw [Set.mem_singleton_iff.mp htop]
      exact mainEigenvalues_subset_spectrum_adjMatrix (completeGraph V₂)
        (by rw [mainEigenvalues_completeGraph]; exact Set.mem_singleton _)

/-- On a `Nontrivial` finite vertex type,
`sInf (spectrum ℝ ((completeGraph V₂).adjMatrix ℝ)) = -1`. -/
theorem sInf_spectrum_adjMatrix_completeGraph_of_nontrivial {V₂ : Type*} [Fintype V₂]
    [Nontrivial V₂] [DecidableEq V₂] :
    sInf (spectrum ℝ ((completeGraph V₂).adjMatrix ℝ)) = -1 := by
  have hcard : 2 ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := V₂)
  refine IsLeast.csInf_eq ⟨by rw [spectrum_adjMatrix_completeGraph_of_nontrivial]; simp,
    fun α hα ↦ ?_⟩
  rw [spectrum_adjMatrix_completeGraph_of_nontrivial] at hα
  rcases Set.mem_insert_iff.mp hα with rfl | hEq
  · exact le_rfl
  · rw [Set.mem_singleton_iff.mp hEq]
    linarith

/-- For every even integer `q ≥ 4`,
`sInf (spectrum ℝ ((cycleGraph q).adjMatrix ℝ)) = -2`. -/
theorem sInf_spectrum_adjMatrix_cycleGraph_of_even {q : ℕ} (hq : 4 ≤ q) (heven : Even q) :
    sInf (spectrum ℝ ((cycleGraph q).adjMatrix ℝ)) = -2 := by
  have h3 : 3 ≤ q := by omega
  have hmem : (-2 : ℝ) ∈ spectrum ℝ ((cycleGraph q).adjMatrix ℝ) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨cycleAltVec q, fun h0 ↦ ?_, adjMatrix_mulVec_cycleAltVec h3 heven⟩
    have hv := congrFun h0 ⟨0, by omega⟩
    simp [cycleAltVec_apply] at hv
  exact IsLeast.csInf_eq ⟨hmem, fun α hα ↦ by
    simpa using (isRegularOfDegree_neg_le_and_le_of_mem_spectrum_adjMatrix
      (isRegularOfDegree_cycleGraph h3) α hα).1⟩

end CanonicalGraphSpectra

/-! ### 6. Non-Regular Two-Clique-Size Disjoint Union $p_1 K_{q_1} \cup p_2 K_{q_2}$ -/

section TwoCliqueUnion

/-- Graph $p_1 K_{q_1} \cup p_2 K_{q_2}$ on `(Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)`. -/
@[expose] def twoCliqueUnionGraph (p₁ q₁ p₂ q₂ : ℕ) :
    SimpleGraph ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :=
  (disjointUnion fun _ : Fin p₁ ↦ completeGraph (Fin q₁)) ⊕g
    (disjointUnion fun _ : Fin p₂ ↦ completeGraph (Fin q₂))

/-- Definitional unfolding of `twoCliqueUnionGraph`. -/
theorem twoCliqueUnionGraph_def (p₁ q₁ p₂ q₂ : ℕ) : twoCliqueUnionGraph p₁ q₁ p₂ q₂ =
    (disjointUnion fun _ : Fin p₁ ↦ completeGraph (Fin q₁)) ⊕g
      (disjointUnion fun _ : Fin p₂ ↦ completeGraph (Fin q₂)) := rfl

@[simp, grind =] theorem twoCliqueUnionGraph_adj_inl_inl (p₁ q₁ p₂ q₂ : ℕ)
    (x y : Σ _ : Fin p₁, Fin q₁) :
    (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj (.inl x) (.inl y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rcases x, y with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rw [twoCliqueUnionGraph_def, sum_adj_inl, disjointUnion_adj]
  exact ⟨fun ⟨h, ha⟩ ↦ by cases h; exact ⟨rfl, ha⟩, fun ⟨h, hne⟩ ↦ by cases h; exact ⟨rfl, hne⟩⟩

@[simp, grind =] theorem twoCliqueUnionGraph_adj_inr_inr (p₁ q₁ p₂ q₂ : ℕ)
    (x y : Σ _ : Fin p₂, Fin q₂) :
    (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj (.inr x) (.inr y) ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rcases x, y with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rw [twoCliqueUnionGraph_def, sum_adj_inr, disjointUnion_adj]
  exact ⟨fun ⟨h, ha⟩ ↦ by cases h; exact ⟨rfl, ha⟩, fun ⟨h, hne⟩ ↦ by cases h; exact ⟨rfl, hne⟩⟩

@[simp, grind .] theorem twoCliqueUnionGraph_adj_inl_inr (p₁ q₁ p₂ q₂ : ℕ)
    (x : Σ _ : Fin p₁, Fin q₁) (y : Σ _ : Fin p₂, Fin q₂) :
    ¬ (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj (.inl x) (.inr y) :=
  twoCliqueUnionGraph_def p₁ q₁ p₂ q₂ ▸ not_adj_sum_inl_inr x y

@[simp, grind .] theorem twoCliqueUnionGraph_adj_inr_inl (p₁ q₁ p₂ q₂ : ℕ)
    (x : Σ _ : Fin p₂, Fin q₂) (y : Σ _ : Fin p₁, Fin q₁) :
    ¬ (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj (.inr x) (.inl y) := fun h ↦
  twoCliqueUnionGraph_adj_inl_inr p₁ q₁ p₂ q₂ y x h.symm

/-- Full adjacency characterization of `twoCliqueUnionGraph p₁ q₁ p₂ q₂`. -/
theorem twoCliqueUnionGraph_adj (p₁ q₁ p₂ q₂ : ℕ)
    (u v : (Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :
    (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj u v ↔
      (∃ x y : Σ _ : Fin p₁, Fin q₁, u = .inl x ∧ v = .inl y ∧ x.1 = y.1 ∧ x.2 ≠ y.2) ∨
        ∃ x y : Σ _ : Fin p₂, Fin q₂, u = .inr x ∧ v = .inr y ∧ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rcases u with x | x <;> rcases v with y | y <;> simp

/-- Constructive decidability of adjacency in `twoCliqueUnionGraph p₁ q₁ p₂ q₂`. -/
instance instDecidableRelTwoCliqueUnionGraphAdj (p₁ q₁ p₂ q₂ : ℕ) :
    DecidableRel (twoCliqueUnionGraph p₁ q₁ p₂ q₂).Adj
  | .inl x, .inl y => decidable_of_iff _ (twoCliqueUnionGraph_adj_inl_inl p₁ q₁ p₂ q₂ x y).symm
  | .inr x, .inr y => decidable_of_iff _ (twoCliqueUnionGraph_adj_inr_inr p₁ q₁ p₂ q₂ x y).symm
  | .inl x, .inr y => isFalse (twoCliqueUnionGraph_adj_inl_inr p₁ q₁ p₂ q₂ x y)
  | .inr x, .inl y => isFalse (twoCliqueUnionGraph_adj_inr_inl p₁ q₁ p₂ q₂ x y)

/-- Constructive local finiteness of `twoCliqueUnionGraph p₁ q₁ p₂ q₂`. -/
instance instLocallyFiniteTwoCliqueUnionGraph (p₁ q₁ p₂ q₂ : ℕ) :
    (twoCliqueUnionGraph p₁ q₁ p₂ q₂).LocallyFinite := inferInstance

/-- Adjacency eigenvalue set `{-1, (q₁ : ℝ) - 1, (q₂ : ℝ) - 1}` of `twoCliqueUnionGraph`. -/
theorem spectrum_adjMatrix_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    spectrum ℝ ((twoCliqueUnionGraph p₁ q₁ p₂ q₂).adjMatrix ℝ) =
      {-1, (q₁ : ℝ) - 1, (q₂ : ℝ) - 1} := by
  have : Nonempty (Fin p₁) := ⟨⟨0, hp₁⟩⟩
  have : Nonempty (Fin p₂) := ⟨⟨0, hp₂⟩⟩
  have : Nontrivial (Fin q₂) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let G₁ := disjointUnion fun _ : Fin p₁ ↦ completeGraph (Fin q₁)
  let G₂ := disjointUnion fun _ : Fin p₂ ↦ completeGraph (Fin q₂)
  let _ : DecidableRel (G₁ ⊕g G₂).Adj := decidableRelSumAdj
  have hadj : (twoCliqueUnionGraph p₁ q₁ p₂ q₂).adjMatrix ℝ = (G₁ ⊕g G₂).adjMatrix ℝ := by
    ext u v
    simp only [adjMatrix_apply]
    congr 1
  rw [hadj, spectrum_adjMatrix_sum, spectrum_adjMatrix_disjointUnion,
    spectrum_adjMatrix_disjointUnion, Set.iUnion_const, Set.iUnion_const,
    spectrum_adjMatrix_completeGraph_of_nontrivial (V₂ := Fin q₂), Fintype.card_fin]
  rcases eq_or_lt_of_le hq₁ with rfl | hq₁_gt
  · rw [spectrum_adjMatrix_completeGraph_of_unique (V₂ := Fin 1), Nat.cast_one, sub_self]
    ext α
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · have : Nontrivial (Fin q₁) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    rw [spectrum_adjMatrix_completeGraph_of_nontrivial (V₂ := Fin q₁), Fintype.card_fin]
    ext α
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- Main eigenvalue set `{(q₁ : ℝ) - 1, (q₂ : ℝ) - 1}` of `twoCliqueUnionGraph`. -/
theorem mainEigenvalues_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    (twoCliqueUnionGraph p₁ q₁ p₂ q₂).mainEigenvalues = {(q₁ : ℝ) - 1, (q₂ : ℝ) - 1} := by
  have : Nonempty (Fin p₁) := ⟨⟨0, hp₁⟩⟩
  have : Nonempty (Fin p₂) := ⟨⟨0, hp₂⟩⟩
  have : Nonempty (Fin q₁) := ⟨⟨0, hq₁⟩⟩
  have : Nonempty (Fin q₂) := ⟨⟨0, by omega⟩⟩
  let G₁ := disjointUnion fun _ : Fin p₁ ↦ completeGraph (Fin q₁)
  let G₂ := disjointUnion fun _ : Fin p₂ ↦ completeGraph (Fin q₂)
  let _ : DecidableRel (G₁ ⊕g G₂).Adj := decidableRelSumAdj
  have hmain : (twoCliqueUnionGraph p₁ q₁ p₂ q₂).mainEigenvalues = (G₁ ⊕g G₂).mainEigenvalues := by
    ext α
    simp only [mem_mainEigenvalues_iff, isMainEigenvalue_iff]
    refine exists_congr fun x ↦ and_congr_left fun _ ↦ ?_
    have hadj : (twoCliqueUnionGraph p₁ q₁ p₂ q₂).adjMatrix ℝ = (G₁ ⊕g G₂).adjMatrix ℝ := by
      ext u v
      simp only [adjMatrix_apply]
      congr 1
    rw [hadj]
  rw [hmain, mainEigenvalues_sum, mainEigenvalues_disjointUnion,
    mainEigenvalues_disjointUnion, Set.iUnion_const, Set.iUnion_const,
    mainEigenvalues_completeGraph, mainEigenvalues_completeGraph, Fintype.card_fin,
    Fintype.card_fin]
  rfl

/-- For `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ q₁`, `q₁ < q₂`, `twoCliqueUnionGraph` is not regular. -/
theorem not_exists_isRegularOfDegree_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    ¬ ∃ κ : ℕ, (twoCliqueUnionGraph p₁ q₁ p₂ q₂).IsRegularOfDegree κ := fun ⟨κ, hreg⟩ ↦ by
  have : Nonempty ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :=
    ⟨.inl ⟨⟨0, hp₁⟩, ⟨0, hq₁⟩⟩⟩
  have heq := (mainEigenvalues_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂).symm.trans
    (isRegularOfDegree_mainEigenvalues_eq_singleton hreg)
  have h1 : (q₁ : ℝ) - 1 = κ := Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert _ _)
  have h2 : (q₂ : ℝ) - 1 = κ := Set.mem_singleton_iff.mp (heq ▸ .inr rfl)
  linarith [Nat.cast_lt (α := ℝ).mpr hq₁₂]

/-- Minimum adjacency eigenvalue `sInf = -1` of `twoCliqueUnionGraph p₁ q₁ p₂ q₂`. -/
theorem sInf_spectrum_adjMatrix_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    sInf (spectrum ℝ ((twoCliqueUnionGraph p₁ q₁ p₂ q₂).adjMatrix ℝ)) = -1 := by
  have h1 : (1 : ℝ) ≤ q₁ := mod_cast hq₁
  have h2 : (q₁ : ℝ) < q₂ := mod_cast hq₁₂
  refine IsLeast.csInf_eq ⟨by rw [spectrum_adjMatrix_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂]; simp,
    fun α hα ↦ ?_⟩
  rw [spectrum_adjMatrix_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂] at hα
  rcases hα with rfl | rfl | hEq
  · exact le_rfl
  · linarith
  · rw [Set.mem_singleton_iff.mp hEq]
    linarith

private lemma coronaOmegaPoles_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    coronaOmegaPoles (twoCliqueUnionGraph p₁ q₁ p₂ q₂) = {-(q₁ : ℝ) - 1, -(q₂ : ℝ) - 1} := by
  have h1 : (1 : ℝ) ≤ q₁ := mod_cast hq₁
  have h2 : (q₁ : ℝ) < q₂ := mod_cast hq₁₂
  rw [coronaOmegaPoles_eq_image (twoCliqueUnionGraph p₁ q₁ p₂ q₂),
    mainEigenvalues_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂]
  have hs : ({(q₁ : ℝ) - 1, (q₂ : ℝ) - 1} \ {-2} : Set ℝ) = {(q₁ : ℝ) - 1, (q₂ : ℝ) - 1} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> linarith
  rw [hs, Set.image_insert_eq, Set.image_singleton]
  congr 1
  · ring
  · congr 1; ring

/-- Combined quadratic-numerator rational formula for `coronaOmega` of `twoCliqueUnionGraph`. -/
theorem coronaOmega_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) {lam : ℝ}
    (hlam₁ : lam ≠ -(q₁ : ℝ) - 1) (hlam₂ : lam ≠ -(q₂ : ℝ) - 1) :
    coronaOmega (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam =
      (((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) + 1) * lam ^ 2 +
        ((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) +
          ((p₁ : ℝ) + (p₂ : ℝ)) * (q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) + (q₂ : ℝ) + 2) * lam +
        ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1)) / ((lam + (q₁ : ℝ) + 1) * (lam + (q₂ : ℝ) + 1)) := by
  classical
  let G₁ := disjointUnion fun _ : Fin p₁ ↦ completeGraph (Fin q₁)
  let G₂ := disjointUnion fun _ : Fin p₂ ↦ completeGraph (Fin q₂)
  let H := twoCliqueUnionGraph p₁ q₁ p₂ q₂
  let A := H.adjMatrix ℝ
  have hA : A.IsSymm := H.isSymm_adjMatrix (α := ℝ)
  have hA_eq : A = (G₁ ⊕g G₂).adjMatrix ℝ := by ext u v; simp only [A, adjMatrix_apply]; congr 1
  have hq1R : (1 : ℝ) ≤ q₁ := mod_cast hq₁
  have hq12R : (q₁ : ℝ) < q₂ := mod_cast hq₁₂
  have hmain : matrixMainEigenvalues A = {(q₁ : ℝ) - 1, (q₂ : ℝ) - 1} :=
    (matrixMainEigenvalues_adjMatrix H).trans
      (mainEigenvalues_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂)
  have hne12 : (q₁ : ℝ) - 1 ≠ (q₂ : ℝ) - 1 := by linarith
  have hw0 : projAllOnesSq A (-2) = 0 := (projAllOnesSq_eq_zero_iff A (-2)).mpr
    (by rw [hmain]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨by linarith, by linarith⟩)
  have hother : matrixMainOtherFinset A = {(q₁ : ℝ) - 1, (q₂ : ℝ) - 1} := by
    ext α
    rw [mem_matrixMainOtherFinset_iff, hmain]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> linarith⟩⟩
  have hG₁ : G₁.IsRegularOfDegree (q₁ - 1) :=
    isRegularOfDegree_disjointUnion fun _ ↦ by simpa using IsRegularOfDegree.top (V := Fin q₁)
  have hG₂ : G₂.IsRegularOfDegree (q₂ - 1) :=
    isRegularOfDegree_disjointUnion fun _ ↦ by simpa using IsRegularOfDegree.top (V := Fin q₂)
  let e₁ : ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) → ℝ := Sum.elim 1 0
  let e₂ : ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) → ℝ := Sum.elim 0 1
  have he₁ : A *ᵥ e₁ = ((q₁ : ℝ) - 1) • e₁ := by
    rw [hA_eq, show (q₁ : ℝ) - 1 = ((q₁ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hq₁, Nat.cast_one]]
    exact sum_elim_zero_eig_left G₁ G₂ (adjMatrix_mulVec_one_of_isRegularOfDegree hG₁)
  have he₂ : A *ᵥ e₂ = ((q₂ : ℝ) - 1) • e₂ := by
    rw [hA_eq, show (q₂ : ℝ) - 1 = ((q₂ - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (hq₁.trans hq₁₂.le), Nat.cast_one]]
    exact sum_elim_zero_eig_right G₁ G₂ (adjMatrix_mulVec_one_of_isRegularOfDegree hG₂)
  have he12 : A.realSpectralProj ((q₁ : ℝ) - 1) *ᵥ e₂ = 0 := by
    rw [← A.realSpectralProj_mulVec_eq_self he₂, Matrix.mulVec_mulVec,
      Matrix.realSpectralProj_mul_realSpectralProj_of_ne H.isHermitian_adjMatrix_real hne12,
      Matrix.zero_mulVec]
  have hproj1 : A.realSpectralProj ((q₁ : ℝ) - 1) *ᵥ 1 = e₁ := by
    rw [show (1 : ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) → ℝ) = e₁ + e₂ by
        ext (x | y) <;> simp [e₁, e₂], Matrix.mulVec_add,
      A.realSpectralProj_mulVec_eq_self he₁, he12, add_zero]
  have hw1 : projAllOnesSq A ((q₁ : ℝ) - 1) = (p₁ : ℝ) * (q₁ : ℝ) := by
    rw [projAllOnesSq_eq_dotProduct_one, hproj1]
    simp [e₁, dotProduct, Fintype.sum_sum_type]
  have hw2 : projAllOnesSq A ((q₂ : ℝ) - 1) = (p₂ : ℝ) * (q₂ : ℝ) := by
    have hs := one_add_projAllOnesSq_add_sum_other hA
    rw [hw0, hother, Finset.sum_pair hne12, hw1,
      show (Fintype.card ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) : ℝ) =
        (p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) by simp [Fintype.card_sum]] at hs
    linarith
  change coronaOmega H lam = _
  rw [← coronaOmega_adjMatrix H, matrixCoronaOmega_def, hw0, hother, Finset.sum_pair hne12, hw1,
    hw2,
    show (q₁ : ℝ) - 1 + 2 + lam = lam + (q₁ : ℝ) + 1 by ring,
    show (q₂ : ℝ) - 1 + 2 + lam = lam + (q₂ : ℝ) + 1 by ring]
  field_simp [show lam + (q₁ : ℝ) + 1 ≠ 0 from fun h0 ↦ hlam₁ (by linarith),
    show lam + (q₂ : ℝ) + 1 ≠ 0 from fun h0 ↦ hlam₂ (by linarith)]
  ring

/-- Partial-fraction formula for `coronaOmega (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam`. -/
theorem coronaOmega_twoCliqueUnionGraph_eq_add {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) {lam : ℝ}
    (hlam₁ : lam ≠ -(q₁ : ℝ) - 1) (hlam₂ : lam ≠ -(q₂ : ℝ) - 1) :
    coronaOmega (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam =
      1 + (p₁ : ℝ) * (q₁ : ℝ) * lam / (lam + (q₁ : ℝ) + 1) +
        (p₂ : ℝ) * (q₂ : ℝ) * lam / (lam + (q₂ : ℝ) + 1) := by
  rw [coronaOmega_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂ hlam₁ hlam₂]
  field_simp [show lam + (q₁ : ℝ) + 1 ≠ 0 from fun h0 ↦ hlam₁ (by linarith),
    show lam + (q₂ : ℝ) + 1 ≠ 0 from fun h0 ↦ hlam₂ (by linarith)]
  ring

private def twoCliqueOmegaQuadNum (p₁ q₁ p₂ q₂ : ℕ) (lam : ℝ) : ℝ :=
  ((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) + 1) * lam ^ 2 +
    ((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) +
      ((p₁ : ℝ) + (p₂ : ℝ)) * (q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) + (q₂ : ℝ) + 2) * lam +
    ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1)

private lemma twoCliqueOmegaQuadNum_factored (p₁ q₁ p₂ q₂ : ℕ) (lam : ℝ) :
    twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam = (lam + (q₁ : ℝ) + 1) * (lam + (q₂ : ℝ) + 1) +
      (p₁ : ℝ) * (q₁ : ℝ) * lam * (lam + (q₂ : ℝ) + 1) +
      (p₂ : ℝ) * (q₂ : ℝ) * lam * (lam + (q₁ : ℝ) + 1) := by
  dsimp [twoCliqueOmegaQuadNum]
  ring

private lemma mem_coronaOmegaZeroSet_twoCliqueUnionGraph_iff {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) (lam : ℝ) :
    lam ∈ coronaOmegaZeroSet (twoCliqueUnionGraph p₁ q₁ p₂ q₂) ↔
      twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam = 0 := by
  have hp1R : (1 : ℝ) ≤ p₁ := mod_cast hp₁
  have hp2R : (1 : ℝ) ≤ p₂ := mod_cast hp₂
  have hq1R : (1 : ℝ) ≤ q₁ := mod_cast hq₁
  have hq12R : (q₁ : ℝ) < q₂ := mod_cast hq₁₂
  rw [mem_coronaOmegaZeroSet_iff (twoCliqueUnionGraph p₁ q₁ p₂ q₂),
    coronaOmegaPoles_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  refine ⟨fun ⟨⟨h1, h2⟩, hom0⟩ ↦ (div_eq_zero_iff.mp
      (coronaOmega_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂ h1 h2 ▸ hom0)).resolve_right
    (mul_ne_zero (fun h0 ↦ h1 (by linarith)) (fun h0 ↦ h2 (by linarith))), fun hQ ↦ ?_⟩
  have h1 : lam ≠ -(q₁ : ℝ) - 1 := fun h ↦ by
    subst h
    rw [twoCliqueOmegaQuadNum_factored,
      show -(q₁ : ℝ) - 1 + (q₁ : ℝ) + 1 = 0 by ring] at hQ
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hQ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
      (by linarith) hQ
  have h2 : lam ≠ -(q₂ : ℝ) - 1 := fun h ↦ by
    subst h
    rw [twoCliqueOmegaQuadNum_factored,
      show -(q₂ : ℝ) - 1 + (q₂ : ℝ) + 1 = 0 by ring] at hQ
    simp only [mul_zero, zero_add] at hQ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
      (by linarith) hQ
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [coronaOmega_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂ h1 h2]
  change twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam / _ = 0
  rw [hQ, zero_div]

/-- Rational formula for `coronaPsi` of `twoCliqueUnionGraph` outside `coronaOmegaZeroSet`. -/
theorem coronaPsi_twoCliqueUnionGraph {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) {lam : ℝ}
    (hlam : lam ∉ coronaOmegaZeroSet (twoCliqueUnionGraph p₁ q₁ p₂ q₂)) :
    coronaPsi (twoCliqueUnionGraph p₁ q₁ p₂ q₂) lam =
      lam * (lam + (q₁ : ℝ) + 1) * (lam + (q₂ : ℝ) + 1) /
        (((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) + 1) * lam ^ 2 +
          ((p₁ : ℝ) * (q₁ : ℝ) + (p₂ : ℝ) * (q₂ : ℝ) +
            ((p₁ : ℝ) + (p₂ : ℝ)) * (q₁ : ℝ) * (q₂ : ℝ) + (q₁ : ℝ) + (q₂ : ℝ) + 2) * lam +
          ((q₁ : ℝ) + 1) * ((q₂ : ℝ) + 1)) := by
  let H := twoCliqueUnionGraph p₁ q₁ p₂ q₂
  have hQ_ne : twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam ≠ 0 :=
    mt (mem_coronaOmegaZeroSet_twoCliqueUnionGraph_iff hp₁ hp₂ hq₁ hq₁₂ lam).mpr hlam
  by_cases hp : lam ∈ coronaOmegaPoles H
  · have hp' := hp
    rw [coronaOmegaPoles_eq_image H] at hp'
    rcases hp' with ⟨α, hα, rfl⟩
    have hα_adj : α ∈ matrixMainEigenvalues (H.adjMatrix ℝ) \ {-2} := by
      rwa [matrixMainEigenvalues_adjMatrix H]
    change coronaPsi H (-α - 2) = _
    rw [← coronaPsi_adjMatrix H, matrixCoronaPsi_neg_sub_two (H.adjMatrix ℝ) hα_adj]
    rw [coronaOmegaPoles_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂] at hp
    rcases hp with hEq | hEq
    · rw [hEq, show -(q₁ : ℝ) - 1 + (q₁ : ℝ) + 1 = 0 by ring, mul_zero, zero_mul, zero_div]
    · rw [Set.mem_singleton_iff.mp hEq, show -(q₂ : ℝ) - 1 + (q₂ : ℝ) + 1 = 0 by ring, mul_zero,
        zero_div]
  · have hp_not : lam ≠ -(q₁ : ℝ) - 1 ∧ lam ≠ -(q₂ : ℝ) - 1 := by
      rwa [coronaOmegaPoles_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hp
    change coronaPsi H lam =
      lam * (lam + (q₁ : ℝ) + 1) * (lam + (q₂ : ℝ) + 1) / twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam
    rw [coronaPsi_eq_div_coronaOmega H hp,
      coronaOmega_twoCliqueUnionGraph hp₁ hp₂ hq₁ hq₁₂ hp_not.1 hp_not.2]
    change lam / (twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂ lam /
      ((lam + (q₁ : ℝ) + 1) * (lam + (q₂ : ℝ) + 1))) = _
    field_simp [hQ_ne, show lam + (q₁ : ℝ) + 1 ≠ 0 from fun h0 ↦ hp_not.1 (by linarith),
      show lam + (q₂ : ℝ) + 1 ≠ 0 from fun h0 ↦ hp_not.2 (by linarith)]

/-- For `1 ≤ p₁`, `1 ≤ p₂`, `1 ≤ q₁`, and `q₁ < q₂`,
`coronaLambdaStar (twoCliqueUnionGraph p₁ q₁ p₂ q₂) ∈ Set.Ioo (-1) 0`. -/
theorem coronaLambdaStar_twoCliqueUnionGraph_mem_Ioo {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hq₁ : 1 ≤ q₁) (hq₁₂ : q₁ < q₂) :
    coronaLambdaStar (twoCliqueUnionGraph p₁ q₁ p₂ q₂) ∈ Set.Ioo (-1) 0 := by
  let H := twoCliqueUnionGraph p₁ q₁ p₂ q₂
  have : Nonempty ((Σ _ : Fin p₁, Fin q₁) ⊕ (Σ _ : Fin p₂, Fin q₂)) :=
    ⟨.inl ⟨⟨0, hp₁⟩, ⟨0, hq₁⟩⟩⟩
  have hp1R : (1 : ℝ) ≤ p₁ := mod_cast hp₁
  have hp2R : (1 : ℝ) ≤ p₂ := mod_cast hp₂
  have hq1R : (1 : ℝ) ≤ q₁ := mod_cast hq₁
  have hq12R : (q₁ : ℝ) < q₂ := mod_cast hq₁₂
  let Q := twoCliqueOmegaQuadNum p₁ q₁ p₂ q₂
  have hQ_neg1 : Q (-1) < 0 := by
    rw [show Q (-1) = (1 - (p₁ : ℝ) - (p₂ : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) by
      dsimp [Q]; rw [twoCliqueOmegaQuadNum_factored]; ring]
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hQ_cont : Continuous Q := by unfold Q twoCliqueOmegaQuadNum; fun_prop
  obtain ⟨z, hzI, hQz⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hQ_cont.continuousOn
    ⟨hQ_neg1.le, (by dsimp [Q, twoCliqueOmegaQuadNum]; positivity : (0 : ℝ) ≤ Q 0)⟩
  have hz_gt : -1 < z := lt_of_le_of_ne hzI.1 fun hEq ↦ by subst hEq; linarith
  have hl_ge : z ≤ coronaLambdaStar H := (isGreatest_coronaOmegaZeroSet_coronaLambdaStar H).2
    ((mem_coronaOmegaZeroSet_twoCliqueUnionGraph_iff hp₁ hp₂ hq₁ hq₁₂ z).mpr hQz)
  have hl_mem : Q (coronaLambdaStar H) = 0 :=
    (mem_coronaOmegaZeroSet_twoCliqueUnionGraph_iff hp₁ hp₂ hq₁ hq₁₂ (coronaLambdaStar H)).mp
      (isGreatest_coronaOmegaZeroSet_coronaLambdaStar H).1
  refine ⟨lt_of_lt_of_le hz_gt hl_ge, by_contra fun hnn ↦ ?_⟩
  push Not at hnn
  dsimp [Q, twoCliqueOmegaQuadNum] at hl_mem
  linarith [show 0 ≤ ((p₁ : ℝ) * q₁ + p₂ * q₂ + 1) * coronaLambdaStar H ^ 2 by positivity,
    show 0 ≤ ((p₁ : ℝ) * q₁ + p₂ * q₂ + (p₁ + p₂) * q₁ * q₂ + q₁ + q₂ + 2) *
      coronaLambdaStar H by positivity, show 0 < ((q₁ : ℝ) + 1) * (q₂ + 1) by positivity]

end TwoCliqueUnion

end Papers.arxiv_2512_17258
