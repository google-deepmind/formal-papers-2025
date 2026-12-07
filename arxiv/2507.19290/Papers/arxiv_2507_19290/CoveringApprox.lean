module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.BinarySearch
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom

import all Papers.arxiv_2507_19290.BinarySearch
import all Papers.arxiv_2507_19290.BinarySearchAlg
import all Papers.arxiv_2507_19290.HutchinsonSketching
import all Papers.arxiv_2507_19290.QueryModel
import all Papers.arxiv_2507_19290.TwoSidedSimAlg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Infinite Families via Covering and Linear Matrix Families

Formalizes Section 5 (`\label{sec:covering}`, `main.tex`
L772–847):

1. **Covering number approximation (`thm_covering_number_approximation`,
   `exists_covering_approx_alg`)**: for any nonempty matrix family `S ⊆ ℝ^{n × n}` equipped with
   a finite `α`-cover `N ⊆ S` (`Metric.IsCover α.toNNReal S N`), `binSearchAlg` returns `B̃ ∈ S`
   satisfying `‖A - B̃‖_F ≤ (3 + ε) * optFrobSet A S + (3 + ε) * α` with probability `> 1 - δ`
   using `binSearchQueries N ε δ` two-sided matvec queries.
2. **Linear matrix family approximation (`linearApproxAlg`, `cor_linear`,
   `exists_linear_family_alg`)**: for any `q`-dimensional linear matrix family `L ⊆ ℝ^{n × n}`
   (`IsLinearMatrixFamily L q`) and `α, ε, δ ∈ (0, 1)`, constructs an `(α / 24)`-net on the
   unit Frobenius ball of `L` of cardinality at most `(1 + 48 / α) ^ q` via
   `ProbabilityTheory.exists_net_closedBall_submodule`, estimates `R₀ = 4 ‖A Π₀‖_F` using a
   `O(log (1 / δ))`-column Rademacher sketch (`fact_hutch_standard`), and invokes `binSearchAlg`
   on `R₀⁻¹ • A` to return `B̃ ∈ L` satisfying
   `‖A - B̃‖_F ≤ (3 + ε) * optFrobSet A L + α * ‖A‖_F` with probability `> 1 - δ` in
   `O(√(q log (1 / α)) * log (q log (1 / α) / (δ * ε)) * log (q log (1 / α) / ε) / ε ^ 2)`
   two-sided matvec queries.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - `\label{def:cover}` (L781–783): `isCover_frobenius_iff` (`QueryModel.lean`).
  - `\label{thm:covering-number-approximation}` (L787–804):
    `thm_covering_number_approximation`, `exists_covering_approx_alg`.
  - `\label{def:linear}` (L808–811): `IsLinearMatrixFamily` (`QueryModel.lean`).
  - `\label{cor:linear}` (L262–268, L813–846): `linearApproxQueries`, `linearApproxAlg`,
    `linearApproxMeasure`, `isMeasurable_linearApproxAlg`, `linearApproxQueries_le`,
    `cor_linear`, `exists_linear_family_alg`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2507_19290

/-! ### 1. General Covering Number Approximation -/

section CoveringNumberApprox

private lemma frobenius_norm_sub_le {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖X - Z‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖X - Y‖) +
        (open scoped Matrix.Norms.Frobenius in ‖Y - Z‖) := by
  open scoped Matrix.Norms.Frobenius in
  simpa [sub_add_sub_cancel] using norm_add_le (X - Y) (Y - Z)

private lemma frobenius_norm_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖c • M‖) =
      |c| * (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [norm_smul, Real.norm_eq_abs]

/-- Every nonempty set admitting a Frobenius `α`-cover `N` satisfies `N.Nonempty`. -/
lemma nonempty_of_isCover {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (hS : S.Nonempty)
    {N : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hcov : open scoped Matrix.Norms.Frobenius in
      Metric.IsCover α.toNNReal S (N : Set (Matrix (Fin n) (Fin n) ℝ))) :
    N.Nonempty := by
  obtain ⟨X, hX⟩ := hS
  obtain ⟨Y, hY, _⟩ := (isCover_frobenius_iff hα).mp hcov X hX
  exact ⟨Y, hY⟩

/-- For any nonempty `S` with Frobenius `α`-cover `N`, `optFrob A N ≤ optFrobSet A S + α`. -/
theorem optFrob_cover_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {α : ℝ} (hα : 0 ≤ α)
    {S : Set (Matrix (Fin n) (Fin n) ℝ)} (hS : S.Nonempty)
    {N : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hcov : open scoped Matrix.Norms.Frobenius in
      Metric.IsCover α.toNNReal S (N : Set (Matrix (Fin n) (Fin n) ℝ))) :
    optFrob A N ≤ optFrobSet A S + α := by
  let _ : Nonempty S := hS.to_subtype
  rw [optFrobSet_eq_ciInf A hS, ← sub_le_iff_le_add]
  refine le_ciInf fun ⟨B, hBS⟩ ↦ sub_le_iff_le_add.mpr ?_
  obtain ⟨B', hB'N, hBB'⟩ := (isCover_frobenius_iff hα).mp hcov B hBS
  have h1 := optFrob_le_norm_sub A hB'N
  have h2 := frobenius_norm_sub_le A B B'
  linarith only [h1, h2, hBB']

/-- **Covering Number Approximation (`\label{thm:covering-number-approximation}`,
`main.tex` L787–804)**: given a nonempty matrix family `S ⊆ ℝ^{n × n}` and a finite `α`-cover
`N ⊆ S`, `binSearchAlg N` returns `B̃ ∈ S` with
`‖A - B̃‖_F ≤ (3 + ε) * optFrobSet A S + (3 + ε) * α` with probability `> 1 - δ`. -/
theorem thm_covering_number_approximation {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hS : S.Nonempty) {α : ℝ} (hα : 0 < α) {N : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hNS : (N : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ S)
    (hcov : open scoped Matrix.Norms.Frobenius in
      Metric.IsCover α.toNNReal S (N : Set (Matrix (Fin n) (Fin n) ℝ)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let hN := nonempty_of_isCover hα.le hS hcov
    1 - δ < (binSearchMeasure N ε δ).real
      {ω | (binSearchAlg N hN ε δ).run ω A ∈ S ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (binSearchAlg N hN ε δ).run ω A‖) ≤
            (3 + ε) * optFrobSet A S + (3 + ε) * α} := by
  intro hN
  have hrob := thm_robust hN hε0 hε1 hδ0 hδ1 A
  have hopt_le := optFrob_cover_le A hα.le hS hcov
  refine lt_of_lt_of_le hrob (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  refine ⟨hNS hω.1, ?_⟩
  calc (open scoped Matrix.Norms.Frobenius in ‖A - (binSearchAlg N hN ε δ).run ω A‖)
      ≤ (3 + ε) * optFrob A N := hω.2
    _ ≤ (3 + ε) * (optFrobSet A S + α) :=
        mul_le_mul_of_nonneg_left hopt_le (by linarith only [hε0])
    _ = (3 + ε) * optFrobSet A S + (3 + ε) * α := by ring

/-- Existential formulation of `\label{thm:covering-number-approximation}` matching the query
complexity bound in terms of `Γ_α = N.card`. -/
theorem exists_covering_approx_alg {n : ℕ} {S : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hS : S.Nonempty) {α : ℝ} (hα : 0 < α) {N : Finset (Matrix (Fin n) (Fin n) ℝ)}
    (hNS : (N : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ S)
    (hcov : open scoped Matrix.Norms.Frobenius in
      Metric.IsCover α.toNNReal S (N : Set (Matrix (Fin n) (Fin n) ℝ)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      IsProbabilityMeasure P ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 10 ^ 13 * Real.sqrt (Real.log (N.card : ℝ)) *
        Real.log (max 2 (Real.log (N.card : ℝ)) / (δ * ε)) *
        Real.log (max 2 (Real.log (N.card : ℝ)) / ε) / ε ^ 2 ∧
      (16 ≤ N.card ∨ ε ≤ 1 / 4 →
        (m : ℝ) ≤ 10 ^ 13 * Real.sqrt (Real.log (N.card : ℝ)) *
          Real.log (Real.log (N.card : ℝ) / (δ * ε)) *
          Real.log (Real.log (N.card : ℝ) / ε) / ε ^ 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ S ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤
            (3 + ε) * optFrobSet A S + (3 + ε) * α} := by
  let hN := nonempty_of_isCover hα.le hS hcov
  exact ⟨binSearchQueries N ε δ, BinarySearchSpace N ε δ, inferInstance,
    binSearchMeasure N ε δ, binSearchAlg N hN ε δ, inferInstance,
    isMeasurable_binSearchAlg N hN ε δ,
    (binSearchQueries_le hN hε0 hε1 hδ0 hδ1).1,
    (binSearchQueries_le hN hε0 hε1 hδ0 hδ1).2,
    fun A ↦ thm_covering_number_approximation hS hα hNS hcov hε0 hε1 hδ0 hδ1 A⟩

end CoveringNumberApprox

/-! ### 2. Volumetric Unit-Ball Net for Linear Matrix Families -/

section LinearNet

private lemma frobenius_norm_sq_eq_sum_sq' {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) = ∑ i : Fin n, ∑ j : Fin n, M i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

private def matToEucLin (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n * n)) where
  toFun M := WithLp.toLp 2 fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' A B := by ext idx; simp
  map_smul' c A := by ext idx; simp
  left_inv M := by ext i j; simp
  right_inv v := by
    ext idx
    change (Matrix.of fun i j ↦ v (finProdFinEquiv (i, j)))
      (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 = v idx
    simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

private lemma norm_matToEucLin_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖matToEucLin n A - matToEucLin n B‖ =
      (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := by
  have hsq : ‖matToEucLin n A - matToEucLin n B‖ ^ 2 =
      (open scoped Matrix.Norms.Frobenius in ‖A - B‖ ^ 2) := by
    rw [← map_sub, EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq']
    calc ∑ idx : Fin (n * n), ‖(matToEucLin n (A - B)) idx‖ ^ 2
        = ∑ idx : Fin (n * n),
            ((A - B) (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) ^ 2 := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          simp [matToEucLin, Real.norm_eq_abs, sq_abs]
      _ = ∑ p : Fin n × Fin n, ((A - B) p.1 p.2) ^ 2 :=
          finProdFinEquiv.symm.sum_comp (fun p : Fin n × Fin n ↦ ((A - B) p.1 p.2) ^ 2)
      _ = ∑ i : Fin n, ∑ j : Fin n, (A - B) i j ^ 2 := Fintype.sum_prod_type _
  have hnn_l : 0 ≤ ‖matToEucLin n A - matToEucLin n B‖ := norm_nonneg _
  have hnn_r : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖A - B‖) :=
    open scoped Matrix.Norms.Frobenius in norm_nonneg _
  exact (le_of_sq_le_sq hsq.le hnn_r).antisymm (le_of_sq_le_sq hsq.symm.le hnn_l)

private lemma norm_matToEucLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖matToEucLin n M‖ = (open scoped Matrix.Norms.Frobenius in ‖M‖) := by
  have h := norm_matToEucLin_sub M 0
  rwa [map_zero, sub_zero, sub_zero] at h

private lemma exists_linear_unit_net {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) :
    ∃ N : Finset (Matrix (Fin n) (Fin n) ℝ),
      N.Nonempty ∧
      (∀ Y ∈ N, Y ∈ L ∧ (open scoped Matrix.Norms.Frobenius in ‖Y‖) ≤ 1) ∧
      (∀ B ∈ L, (open scoped Matrix.Norms.Frobenius in ‖B‖) ≤ 1 →
        ∃ Y ∈ N, (open scoped Matrix.Norms.Frobenius in ‖B - Y‖) ≤ α / 24) ∧
      (N.card : ℝ) ≤ (1 + 48 / α) ^ q := by
  classical
  rcases hL with ⟨S, rfl, hS_rank⟩
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n * n))) := S.map (matToEucLin n).toLinearMap
  have hW_rank : Module.finrank ℝ W = q :=
    (S.equivMapOfInjective (matToEucLin n).toLinearMap
      (matToEucLin n).injective).symm.finrank_eq.trans hS_rank
  obtain ⟨N_euc, hball, hcov, hcard⟩ :=
    ProbabilityTheory.exists_net_closedBall_submodule W (R := 1) (ε := α / 24) one_pos
      (by positivity)
  let N : Finset (Matrix (Fin n) (Fin n) ℝ) := N_euc.image (matToEucLin n).symm
  have h0_mem : 0 ∈ W := W.zero_mem
  obtain ⟨y₀, hy₀, _⟩ := hcov 0 h0_mem (by simp)
  refine ⟨N, ⟨(matToEucLin n).symm y₀, Finset.mem_image_of_mem _ hy₀⟩, ?_, ?_, ?_⟩
  · intro Y hY
    rcases Finset.mem_image.mp hY with ⟨y, hyN, rfl⟩
    obtain ⟨hyW, hy_norm⟩ := hball y hyN
    rcases Submodule.mem_map.mp hyW with ⟨B, hBS, hBy⟩
    refine ⟨?_, ?_⟩
    · have hBeq : B = (matToEucLin n).symm y := by
        rw [← hBy]
        exact ((matToEucLin n).symm_apply_apply B).symm
      exact hBeq ▸ hBS
    · have hnm := norm_matToEucLin ((matToEucLin n).symm y)
      rw [LinearEquiv.apply_symm_apply] at hnm
      linarith only [hnm, hy_norm]
  · intro B hBL hB_norm
    have hBW : matToEucLin n B ∈ W := Submodule.mem_map.mpr ⟨B, hBL, rfl⟩
    have hBeuc_norm : ‖matToEucLin n B‖ ≤ 1 := by rwa [norm_matToEucLin]
    obtain ⟨y, hyN, hdist⟩ := hcov (matToEucLin n B) hBW hBeuc_norm
    refine ⟨(matToEucLin n).symm y, Finset.mem_image_of_mem _ hyN, ?_⟩
    have hnm := norm_matToEucLin_sub B ((matToEucLin n).symm y)
    rw [LinearEquiv.apply_symm_apply] at hnm
    exact hnm ▸ hdist
  · have hcast : (N.card : ℝ) ≤ (N_euc.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    refine hcast.trans (hcard.trans_eq ?_)
    rw [hW_rank, show (1 + 2 * 1 / (α / 24) : ℝ) = 1 + 48 / α by field_simp [hα.ne']; ring]

/-- Canonical finite `(α / 24)`-net in the unit Frobenius ball of a `q`-dimensional linear matrix
family `L`. -/
def linearUnitNet {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) :
    Finset (Matrix (Fin n) (Fin n) ℝ) :=
  Classical.choose (exists_linear_unit_net hL hα)

private lemma linearUnitNet_nonempty {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) :
    (linearUnitNet hL hα).Nonempty :=
  (Classical.choose_spec (exists_linear_unit_net hL hα)).1

private lemma linearUnitNet_mem {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y ∈ linearUnitNet hL hα) :
    Y ∈ L ∧ (open scoped Matrix.Norms.Frobenius in ‖Y‖) ≤ 1 :=
  (Classical.choose_spec (exists_linear_unit_net hL hα)).2.1 Y hY

private lemma linearUnitNet_cover {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBL : B ∈ L)
    (hB : (open scoped Matrix.Norms.Frobenius in ‖B‖) ≤ 1) :
    ∃ Y ∈ linearUnitNet hL hα, (open scoped Matrix.Norms.Frobenius in ‖B - Y‖) ≤ α / 24 :=
  (Classical.choose_spec (exists_linear_unit_net hL hα)).2.2.1 B hBL hB

private lemma linearUnitNet_card_le {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) :
    ((linearUnitNet hL hα).card : ℝ) ≤ (1 + 48 / α) ^ q :=
  (Classical.choose_spec (exists_linear_unit_net hL hα)).2.2.2

end LinearNet

/-! ### 3. Two-Stage Linear Family Approximation Algorithm and `\label{cor:linear}` -/

section LinearApproxAlg

/-- Number of columns `ℓ₀` for the Stage-1 Frobenius-norm sketch in `linearApproxAlg`. -/
def linearStage1Cols (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (41 * Real.log (4 / δ) / (1 / 2 : ℝ) ^ 2))

private lemma linearStage1Cols_ge_spec (δ : ℝ) :
    41 * Real.log (2 / (δ / 2)) / (1 / 2 : ℝ) ^ 2 ≤ (linearStage1Cols δ : ℝ) := by
  dsimp only [linearStage1Cols]
  rw [show (2 : ℝ) / (δ / 2) = 4 / δ by ring]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Total adaptive two-sided matvec queries issued by `linearApproxAlg`. -/
def linearApproxQueries {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) : ℕ :=
  if q = 0 then 0
  else linearStage1Cols δ + binSearchQueries (linearUnitNet hL hα) ε (δ / 2)

/-- Product randomness space for `linearApproxAlg` (`Stage 1` Rademacher sketch × `Stage 2`
`BinarySearchSpace`). -/
abbrev LinearApproxSpace {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :=
  (Fin (linearStage1Cols δ) × Fin n → ℝ) ×
    BinarySearchSpace (linearUnitNet hL hα) ε (δ / 2)

/-- Product probability measure for `linearApproxAlg`. -/
def linearApproxMeasure {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :
    Measure (LinearApproxSpace hL hα ε δ) :=
  (rademacherSketchMeasure n (linearStage1Cols δ)).prod
    (binSearchMeasure (linearUnitNet hL hα) ε (δ / 2))

private lemma linearApproxMeasure_def {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :
    linearApproxMeasure hL hα ε δ =
      (rademacherSketchMeasure n (linearStage1Cols δ)).prod
        (binSearchMeasure (linearUnitNet hL hα) ε (δ / 2)) := rfl

instance instIsProbabilityMeasure_linearApproxMeasure {n q : ℕ}
    {L : Set (Matrix (Fin n) (Fin n) ℝ)} (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α)
    (ε δ : ℝ) : IsProbabilityMeasure (linearApproxMeasure hL hα ε δ) := by
  rw [linearApproxMeasure_def]; infer_instance

/-- Core two-stage algorithm for linear matrix families (`0 < q`): Stage 1 computes
`R₀ = 4 ‖A Π₀‖_F`; Stage 2 runs `binSearchAlg` on `R₀⁻¹ • A` (scaling answers by `R₀⁻¹`) and
outputs `R₀ • B̃_unit` (returning `0` when `R₀ = 0`). -/
def linearApproxCoreAlg {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :
    AdaptiveMatvecAlg n
      (linearStage1Cols δ + binSearchQueries (linearUnitNet hL hα) ε (δ / 2))
      (LinearApproxSpace hL hα ε δ) (Matrix (Fin n) (Fin n) ℝ) where
  step k ω prev :=
    let ℓ₀ := linearStage1Cols δ
    let N := linearUnitNet hL hα
    let hN := linearUnitNet_nonempty hL hα
    if hk : k.1 < ℓ₀ then
      (false, fun row ↦ ω.1 (⟨k.1, hk⟩, row) / √(ℓ₀ : ℝ))
    else
      let W₀ := matFromCols (extractSub (m := ℓ₀) 0 (by dsimp only [ℓ₀]; omega) prev)
      let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖W₀‖)
      if hR : R₀ = 0 then (false, 0)
      else
        let subPrev : Fin (k.1 - ℓ₀) → Fin n → ℝ := fun a ↦
          R₀⁻¹ • prev ⟨ℓ₀ + a.1, by omega⟩
        (binSearchAlg N hN ε (δ / 2)).step ⟨k.1 - ℓ₀, by dsimp only [ℓ₀, N]; omega⟩ ω.2 subPrev
  output ω answers :=
    let ℓ₀ := linearStage1Cols δ
    let N := linearUnitNet hL hα
    let hN := linearUnitNet_nonempty hL hα
    let W₀ := matFromCols (extractSub (m := ℓ₀) 0 (by dsimp only [ℓ₀, N]; omega) answers)
    let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖W₀‖)
    if hR : R₀ = 0 then 0
    else
      let subAns : Fin (binSearchQueries N ε (δ / 2)) → Fin n → ℝ := fun a ↦
        R₀⁻¹ • answers ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩
      R₀ • (binSearchAlg N hN ε (δ / 2)).output ω.2 subAns

/-- Two-sided adaptive matvec algorithm for approximating a matrix `A` from a `q`-dimensional
linear matrix family `L`, returning `0` in `0` queries when `q = 0` and
running `linearApproxCoreAlg` otherwise. -/
def linearApproxAlg {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :
    AdaptiveMatvecAlg n (linearApproxQueries hL hα ε δ)
      (LinearApproxSpace hL hα ε δ) (Matrix (Fin n) (Fin n) ℝ) :=
  if hq : q = 0 then
    AdaptiveMatvecAlg.castQueries (by simp [linearApproxQueries, hq])
      ⟨fun k _ _ ↦ Fin.elim0 k, fun _ _ ↦ 0⟩
  else
    AdaptiveMatvecAlg.castQueries (by simp [linearApproxQueries, hq])
      (linearApproxCoreAlg hL hα ε δ)

private lemma measurable_linearRadius {n ℓ₀ k : ℕ} (hk : ℓ₀ ≤ k) {Ω : Type*}
    [MeasurableSpace Ω] :
    Measurable fun p : Ω × (Fin k → Fin n → ℝ) ↦
      4 * (open scoped Matrix.Norms.Frobenius in
        ‖matFromCols (extractSub (m := ℓ₀) 0 (by omega) p.2)‖) := by
  refine Measurable.const_mul (measurable_frobeniusNorm _ fun r c ↦ ?_) 4
  simp only [matFromCols_apply, extractSub_apply, zero_add]
  exact (measurable_pi_apply r).comp
    ((measurable_pi_apply (⟨c.1, lt_of_lt_of_le c.isLt hk⟩ : Fin k)).comp measurable_snd)

/-- `linearApproxAlg` is jointly measurable. -/
theorem isMeasurable_linearApproxAlg {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ) :
    (linearApproxAlg hL hα ε δ).IsMeasurable := by
  dsimp only [linearApproxAlg]
  split_ifs with hq
  · exact AdaptiveMatvecAlg.isMeasurable_castQueries _ ⟨fun k ↦ Fin.elim0 k, measurable_const⟩
  · refine AdaptiveMatvecAlg.isMeasurable_castQueries _ ?_
    let ℓ₀ := linearStage1Cols δ
    let N := linearUnitNet hL hα
    let hN := linearUnitNet_nonempty hL hα
    let halg2 := isMeasurable_binSearchAlg N hN ε (δ / 2)
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [linearApproxCoreAlg]
      split_ifs with hk
      · exact Measurable.prodMk measurable_const (measurable_pi_iff.mpr fun row ↦
          ((measurable_pi_apply ((⟨k.1, hk⟩ : Fin ℓ₀), row)).comp (measurable_fst.comp
            measurable_fst)).div_const _)
      · have hk_ge : ℓ₀ ≤ k.1 := Nat.le_of_not_lt hk
        let R_fn (p : LinearApproxSpace hL hα ε δ × (Fin k.1 → Fin n → ℝ)) : ℝ :=
          4 * (open scoped Matrix.Norms.Frobenius in
            ‖matFromCols (extractSub (m := ℓ₀) 0 (by omega) p.2)‖)
        have hR : Measurable R_fn := measurable_linearRadius hk_ge
        have hsub : Measurable fun p : LinearApproxSpace hL hα ε δ × (Fin k.1 → Fin n → ℝ) ↦
            (fun a : Fin (k.1 - ℓ₀) ↦ (R_fn p)⁻¹ • p.2 ⟨ℓ₀ + a.1, by omega⟩) :=
          measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun row ↦
            (hR.inv).mul ((measurable_pi_apply row).comp
              ((measurable_pi_apply (⟨ℓ₀ + a.1, by omega⟩ : Fin k.1)).comp measurable_snd))
        have hstep := (halg2.step_measurable ⟨k.1 - ℓ₀, by dsimp only [ℓ₀, N]; omega⟩).comp
          ((measurable_snd.comp measurable_fst).prodMk hsub)
        exact Measurable.ite (hR (measurableSet_singleton 0)) measurable_const hstep
    · dsimp only [linearApproxCoreAlg]
      have hℓ_le : ℓ₀ ≤ ℓ₀ + binSearchQueries N ε (δ / 2) := Nat.le_add_right _ _
      let R_fn (p : LinearApproxSpace hL hα ε δ ×
          (Fin (ℓ₀ + binSearchQueries N ε (δ / 2)) → Fin n → ℝ)) : ℝ :=
        4 * (open scoped Matrix.Norms.Frobenius in
          ‖matFromCols (extractSub (m := ℓ₀) 0 (by omega) p.2)‖)
      have hR : Measurable R_fn := measurable_linearRadius hℓ_le
      have hsub : Measurable fun p : LinearApproxSpace hL hα ε δ ×
            (Fin (ℓ₀ + binSearchQueries N ε (δ / 2)) → Fin n → ℝ) ↦
          (fun a : Fin (binSearchQueries N ε (δ / 2)) ↦
            (R_fn p)⁻¹ • p.2 ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩) :=
        measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun row ↦
          (hR.inv).mul ((measurable_pi_apply row).comp
            ((measurable_pi_apply (⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩ :
              Fin (ℓ₀ + binSearchQueries N ε (δ / 2)))).comp measurable_snd))
      have hout := halg2.output_measurable.comp ((measurable_snd.comp measurable_fst).prodMk hsub)
      have hscaled : Measurable fun p : LinearApproxSpace hL hα ε δ ×
            (Fin (ℓ₀ + binSearchQueries N ε (δ / 2)) → Fin n → ℝ) ↦
          R_fn p • (binSearchAlg N hN ε (δ / 2)).output p.1.2
            (fun a ↦ (R_fn p)⁻¹ • p.2 ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          hR.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hout))
      exact Measurable.ite (hR (measurableSet_singleton 0)) measurable_const hscaled

private lemma linearApproxAlg_run_zero {n : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L 0) {α : ℝ} (hα : 0 < α) (ε δ : ℝ)
    (ω : LinearApproxSpace hL hα ε δ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearApproxAlg hL hα ε δ).run ω A = 0 := by
  dsimp only [linearApproxAlg]
  rw [dite_eq_left (rfl : (0 : ℕ) = 0), AdaptiveMatvecAlg.run_castQueries,
    AdaptiveMatvecAlg.run_def]

private lemma matvecSide_smul_mulVec {n : ℕ} (side : Bool) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    matvecSide side (c • A) *ᵥ x = c • (matvecSide side A *ᵥ x) := by
  cases side
  · simp [matvecSide_false, Matrix.smul_mulVec]
  · simp [matvecSide_true, Matrix.transpose_smul, Matrix.smul_mulVec]

private lemma linearApproxCoreAlg_step_ge {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α : ℝ} (hα : 0 < α) (ε δ : ℝ)
    {k : Fin (linearStage1Cols δ + binSearchQueries (linearUnitNet hL hα) ε (δ / 2))}
    (hk : ¬ k.1 < linearStage1Cols δ) (ω : LinearApproxSpace hL hα ε δ)
    (prev : Fin k.1 → Fin n → ℝ) :
    (linearApproxCoreAlg hL hα ε δ).step k ω prev =
      let ℓ₀ := linearStage1Cols δ
      let N := linearUnitNet hL hα
      let hN := linearUnitNet_nonempty hL hα
      let W₀ := matFromCols (extractSub (m := ℓ₀) 0 (by omega) prev)
      let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖W₀‖)
      if _ : R₀ = 0 then (false, 0)
      else
        let subPrev : Fin (k.1 - ℓ₀) → Fin n → ℝ := fun a ↦
          R₀⁻¹ • prev ⟨ℓ₀ + a.1, by omega⟩
        (binSearchAlg N hN ε (δ / 2)).step ⟨k.1 - ℓ₀, by dsimp only [ℓ₀, N]; omega⟩ ω.2
          subPrev := by
  dsimp only [linearApproxCoreAlg]
  rw [dite_eq_right hk]

private lemma linearApproxAlg_run_pos {n q : ℕ} (hq : q ≠ 0)
    {L : Set (Matrix (Fin n) (Fin n) ℝ)} (hL : IsLinearMatrixFamily L q)
    {α : ℝ} (hα : 0 < α) (ε δ : ℝ) (ω : LinearApproxSpace hL hα ε δ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    let sk₀ := scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)
    let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖)
    (linearApproxAlg hL hα ε δ).run ω A =
      if R₀ = 0 then 0
      else R₀ • (binSearchAlg (linearUnitNet hL hα) (linearUnitNet_nonempty hL hα) ε
        (δ / 2)).run ω.2 (R₀⁻¹ • A) := by
  let alg := linearApproxCoreAlg hL hα ε δ
  let ℓ₀ := linearStage1Cols δ
  let N := linearUnitNet hL hα
  let hN := linearUnitNet_nonempty hL hα
  let subAlg := binSearchAlg N hN ε (δ / 2)
  let m := ℓ₀ + binSearchQueries N ε (δ / 2)
  have hcast_eq : (linearApproxAlg hL hα ε δ).run ω A = alg.run ω A := by
    dsimp only [linearApproxAlg]
    rw [dite_eq_right hq, AdaptiveMatvecAlg.run_castQueries]
  rw [hcast_eq]
  have hphase1 (c : Fin ℓ₀) :
      alg.evalAnswers ω A ⟨c.1, Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right _ _)⟩ =
        A *ᵥ fun row ↦ ω.1 (c, row) / √(ℓ₀ : ℝ) := by
    have hk_lt : c.1 + 1 ≤ m := Nat.le_trans c.isLt (Nat.le_add_right _ _)
    have hpre : alg.evalAnswers ω A ⟨c.1, Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right _ _)⟩ =
        alg.evalPrefix ω A (c.1 + 1) hk_lt (Fin.last c.1) :=
      evalPrefix_eq_of_le alg ω A hk_lt le_rfl (Fin.last c.1)
    rw [hpre, alg.evalPrefix_last]
    have hstep : alg.step ⟨c.1, hk_lt⟩ ω (alg.evalPrefix ω A c.1 (by omega)) =
        (false, fun row ↦ ω.1 (c, row) / √(ℓ₀ : ℝ)) := by
      dsimp only [alg, linearApproxCoreAlg]
      rw [dite_eq_left c.isLt]
    rw [hstep]; rfl
  let sk₀ := scaledRademacherSketch n ℓ₀ fun c r ↦ ω.1 (c, r)
  have hW₀ : matFromCols (extractSub (m := ℓ₀) 0 (by dsimp only [ℓ₀, N, m]; omega)
      (alg.evalAnswers ω A)) = A * sk₀ := by
    have hext : extractSub (m := ℓ₀) 0 (by dsimp only [ℓ₀, N, m]; omega) (alg.evalAnswers ω A) =
        fun c ↦ A *ᵥ fun row ↦ ω.1 (c, row) / √(ℓ₀ : ℝ) := funext fun c ↦ by
      simpa only [extractSub_apply, zero_add] using hphase1 c
    rw [hext]
    exact matFromCols_mulVec_sketch A fun c row ↦ ω.1 (c, row)
  let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖)
  by_cases hR : R₀ = 0
  · rw [AdaptiveMatvecAlg.run_def]
    change (if 4 * (open scoped Matrix.Norms.Frobenius in
        ‖matFromCols (extractSub (m := ℓ₀) 0 _ (alg.evalAnswers ω A))‖) = 0 then 0 else _) =
      if R₀ = 0 then 0 else _
    rw [hW₀]
    change (if R₀ = 0 then 0 else _) = if R₀ = 0 then 0 else _
    simp only [hR, ↓reduceIte]
  · have hsub : ∀ (j : ℕ) (hj : j ≤ binSearchQueries N ε (δ / 2)) (a : Fin j),
        R₀⁻¹ • alg.evalAnswers ω A ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N] at hj ⊢; omega⟩ =
          subAlg.evalPrefix ω.2 (R₀⁻¹ • A) j hj a := by
      intro j; induction j with
      | zero => intro _ a; exact Fin.elim0 a
      | succ j ih =>
        intro hj a
        have ih' := ih (Nat.le_of_succ_le hj)
        refine Fin.lastCases ?_ (fun b ↦ ?_) a
        · simp only [Fin.val_last]
          have hk_lt : ℓ₀ + j + 1 ≤ m := by omega
          have hpre : alg.evalAnswers ω A ⟨ℓ₀ + j, hk_lt⟩ =
              alg.evalPrefix ω A (ℓ₀ + j + 1) hk_lt (Fin.last (ℓ₀ + j)) :=
            evalPrefix_eq_of_le alg ω A hk_lt le_rfl (Fin.last (ℓ₀ + j))
          rw [hpre, alg.evalPrefix_last, subAlg.evalPrefix_last]
          have hk_le : ℓ₀ + j ≤ m := Nat.le_of_lt hk_lt
          have hstep : alg.step ⟨ℓ₀ + j, hk_lt⟩ ω (alg.evalPrefix ω A (ℓ₀ + j) hk_le) =
              subAlg.step ⟨j, hj⟩ ω.2 (subAlg.evalPrefix ω.2 (R₀⁻¹ • A) j
                (Nat.le_of_succ_le hj)) := by
            have hn : ¬ (ℓ₀ + j < linearStage1Cols δ) := by dsimp only [ℓ₀]; omega
            have hW_pre : matFromCols (extractSub (m := ℓ₀) 0 (by omega : 0 + ℓ₀ ≤ ℓ₀ + j)
                (alg.evalPrefix ω A (ℓ₀ + j) hk_le)) = A * sk₀ := by
              rw [← hW₀]
              congr 1; funext c
              simp only [extractSub_apply, AdaptiveMatvecAlg.evalAnswers_def, zero_add]
              exact (evalPrefix_eq_of_le alg ω A hk_le le_rfl ⟨c.1, by omega⟩).symm
            have hsub_eq : ∀ b : Fin (ℓ₀ + j - ℓ₀),
                R₀⁻¹ • alg.evalPrefix ω A (ℓ₀ + j) hk_le ⟨ℓ₀ + b.1, by omega⟩ =
                  subAlg.evalPrefix ω.2 (R₀⁻¹ • A) j (Nat.le_of_succ_le hj) ⟨b.1, by omega⟩ := by
              intro b
              rw [← evalPrefix_eq_of_le alg ω A hk_le le_rfl (⟨ℓ₀ + b.1, by omega⟩ : Fin (ℓ₀ + j))]
              exact ih' ⟨b.1, by omega⟩
            have hstep_congr :
                ∀ (k' : ℕ) (hk' : k' < binSearchQueries N ε (δ / 2)) (hk_eq : k' = j)
                  (v : Fin k' → Fin n → ℝ)
                  (hv : ∀ b : Fin k',
                    v b = subAlg.evalPrefix ω.2 (R₀⁻¹ • A) j (Nat.le_of_succ_le hj)
                      ⟨b.1, by omega⟩),
                  subAlg.step ⟨k', hk'⟩ ω.2 v =
                    subAlg.step ⟨j, hj⟩ ω.2
                      (subAlg.evalPrefix ω.2 (R₀⁻¹ • A) j (Nat.le_of_succ_le hj)) := by
              rintro k' hk' rfl v hv
              congr 1
              exact funext fun b ↦ by simpa only [Fin.eta] using hv b
            dsimp only [alg]
            rw [linearApproxCoreAlg_step_ge hL hα ε δ hn]
            change (if _ : 4 * (open scoped Matrix.Norms.Frobenius in
                ‖matFromCols (extractSub (m := ℓ₀) 0 _ (alg.evalPrefix ω A (ℓ₀ + j) hk_le))‖) =
                  0 then (false, 0) else _) = _
            rw [hW_pre, dite_eq_right hR]
            exact hstep_congr (ℓ₀ + j - ℓ₀) (by dsimp only [ℓ₀, N] at hj ⊢; omega)
              (Nat.add_sub_cancel_left ℓ₀ j) _ hsub_eq
          rw [hstep]
          exact (matvecSide_smul_mulVec _ R₀⁻¹ A _).symm
        · simp only [Fin.val_castSucc]
          rw [subAlg.evalPrefix_castSucc]
          exact ih' b
    rw [AdaptiveMatvecAlg.run_def]
    change (if h : 4 * (open scoped Matrix.Norms.Frobenius in
        ‖matFromCols (extractSub (m := ℓ₀) 0 _ (alg.evalAnswers ω A))‖) = 0 then 0 else _) =
      if R₀ = 0 then 0 else _
    rw [hW₀, dite_eq_right hR]
    simp only [hR, ↓reduceIte]
    have hans_eq : (fun a : Fin (binSearchQueries N ε (δ / 2)) ↦
        R₀⁻¹ • alg.evalAnswers ω A ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩) =
        subAlg.evalAnswers ω.2 (R₀⁻¹ • A) :=
      funext fun a ↦ hsub _ le_rfl a
    change R₀ • subAlg.output ω.2 (fun a ↦
        R₀⁻¹ • alg.evalAnswers ω A ⟨ℓ₀ + a.1, by dsimp only [ℓ₀, N]; omega⟩) =
      R₀ • subAlg.run ω.2 (R₀⁻¹ • A)
    rw [hans_eq, AdaptiveMatvecAlg.run_def]

/-- Query complexity bound for `linearApproxQueries` matching `\label{cor:linear}`. -/
theorem linearApproxQueries_le {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Q := (q : ℝ) * Real.log (max 2 (1 / α))
    (linearApproxQueries hL hα0 ε δ : ℝ) ≤
        10 ^ 16 * Real.sqrt Q * Real.log (max 2 Q / (δ * ε)) * Real.log (max 2 Q / ε) / ε ^ 2 ∧
      (α ≤ 1 / 2 → 16 ≤ q ∨ ε ≤ 1 / 4 →
        (linearApproxQueries hL hα0 ε δ : ℝ) ≤
          10 ^ 16 * Real.sqrt ((q : ℝ) * Real.log (1 / α)) *
            Real.log ((q : ℝ) * Real.log (1 / α) / (δ * ε)) *
            Real.log ((q : ℝ) * Real.log (1 / α) / ε) / ε ^ 2) := by
  by_cases hq : q = 0
  · simp [linearApproxQueries, hq]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    let N := linearUnitNet hL hα0
    have hN := linearUnitNet_nonempty hL hα0
    let Lα : ℝ := Real.log (max 2 (1 / α))
    let Q : ℝ := (q : ℝ) * Lα
    let M : ℝ := max 2 Q
    let Alog : ℝ := Real.log (M / (δ * ε))
    let Blog : ℝ := Real.log (M / ε)
    have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hLα_log2 : Real.log 2 ≤ Lα := Real.log_le_log two_pos (le_max_left 2 _)
    have hLα_ge : (0.69 : ℝ) ≤ Lα := hlog2_ge.trans hLα_log2
    have hQ_ge : (0.69 : ℝ) ≤ Q := by nlinarith only [hqr, hLα_ge]
    have hM2 : (2 : ℝ) ≤ M := le_max_left 2 Q
    have hM_pos : 0 < M := by linarith only [hM2]
    have hMε_ge : (2 : ℝ) ≤ M / ε := (le_div_iff₀ hε0).mpr (by nlinarith only [hM2, hε0, hε1])
    have hMδε_ge : (2 : ℝ) ≤ M / (δ * ε) :=
      (le_div_iff₀ (mul_pos hδ0 hε0)).mpr (by
        have hδε : δ * ε ≤ 1 := by nlinarith only [hδ0, hδ1, hε0, hε1]
        nlinarith only [hM2, hδε])
    have hAlog_ge : (0.69 : ℝ) ≤ Alog := hlog2_ge.trans (Real.log_le_log two_pos hMδε_ge)
    have hBlog_ge : (0.69 : ℝ) ≤ Blog := hlog2_ge.trans (Real.log_le_log two_pos hMε_ge)
    have hsqrtQ_ge : (0.8 : ℝ) ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le (by linarith only [hQ_ge])
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    have h_pos_core : 0 ≤ Real.sqrt Q * Alog * Blog / ε ^ 2 := by positivity
    have h4_div_δ : 4 / δ ≤ (M / (δ * ε)) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hδ0 (sq_pos_of_pos (mul_pos hδ0 hε0))]
      have h4_le_M2 : 4 ≤ M ^ 2 := by nlinarith only [hM2]
      calc 4 * (δ * ε) ^ 2 = (4 * ε ^ 2 * δ) * δ := by ring
        _ ≤ (M ^ 2 * 1 * 1) * δ := by
            have h_inner : 4 * ε ^ 2 * δ ≤ M ^ 2 * 1 * 1 := by
              nlinarith only [h4_le_M2, hδ0, hδ1, hε2_le1]
            exact mul_le_mul_of_nonneg_right h_inner hδ0.le
        _ = M ^ 2 * δ := by ring
    have hlog_4δ : Real.log (4 / δ) ≤ 2 * Alog :=
      (Real.log_le_log (by positivity) h4_div_δ).trans_eq (by rw [Real.log_pow]; norm_num; rfl)
    have hℓ₀_le : (linearStage1Cols δ : ℝ) ≤
        10 ^ 4 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by
      have h4_ge : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by nlinarith only [hδ0, hδ1])
      have hlog4_ge : (1.38 : ℝ) ≤ Real.log 4 := by
        have h4 : Real.log (2 ^ 2 : ℝ) = 2 * Real.log 2 := Real.log_pow 2 2
        norm_num at h4
        linarith only [hlog2_ge, h4]
      have hlog4 : (1.38 : ℝ) ≤ Real.log (4 / δ) :=
        hlog4_ge.trans (Real.log_le_log (by norm_num) h4_ge)
      have hpos_r : 0 ≤ 41 * Real.log (4 / δ) / (1 / 2 : ℝ) ^ 2 := by positivity
      have hceil : (linearStage1Cols δ : ℝ) ≤ 164 * Real.log (4 / δ) + 1 := by
        dsimp only [linearStage1Cols]
        rw [Nat.cast_max, Nat.cast_one]
        refine max_le (by linarith only [hlog4]) ?_
        calc (Nat.ceil (41 * Real.log (4 / δ) / (1 / 2 : ℝ) ^ 2) : ℝ)
            ≤ 41 * Real.log (4 / δ) / (1 / 2 : ℝ) ^ 2 + 1 := (Nat.ceil_lt_add_one hpos_r).le
          _ = 164 * Real.log (4 / δ) + 1 := by ring
      have hAB : 0.55 ≤ Real.sqrt Q * Blog := by nlinarith only [hsqrtQ_ge, hBlog_ge]
      have h1_le : (1 : ℝ) ≤ 3 * Real.sqrt Q * Alog * Blog := by
        have h3 : (1 : ℝ) ≤ 3 * (Real.sqrt Q * Blog) * Alog := by nlinarith only [hAB, hAlog_ge]
        linarith only [h3]
      have hA_le : 328 * Alog ≤ 1000 * (Real.sqrt Q * Alog * Blog) := by
        have h1_4 : 1 ≤ 3 * (Real.sqrt Q * Blog) := by linarith only [hAB]
        calc 328 * Alog = 328 * Alog * 1 := by ring
          _ ≤ 328 * Alog * (3 * (Real.sqrt Q * Blog)) := by gcongr
          _ = 984 * (Real.sqrt Q * Alog * Blog) := by ring
          _ ≤ 1000 * (Real.sqrt Q * Alog * Blog) := by
              have : 0 ≤ Real.sqrt Q * Alog * Blog := by positivity
              linarith only [this]
      calc (linearStage1Cols δ : ℝ) ≤ 164 * Real.log (4 / δ) + 1 := hceil
        _ ≤ 164 * (2 * Alog) + 3 * Real.sqrt Q * Alog * Blog := by linarith only [hlog_4δ, h1_le]
        _ ≤ 1000 * (Real.sqrt Q * Alog * Blog) + 3 * (Real.sqrt Q * Alog * Blog) := by
            linarith only [hA_le]
        _ ≤ 10 ^ 4 * (Real.sqrt Q * Alog * Blog) := by
            have : 0 ≤ Real.sqrt Q * Alog * Blog := by positivity
            linarith only [this]
        _ ≤ 10 ^ 4 * (Real.sqrt Q * Alog * Blog) / ε ^ 2 :=
            le_div_self (by positivity) (sq_pos_of_pos hε0) hε2_le1
        _ = 10 ^ 4 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by ring
    have hbs_le : (binSearchQueries N ε (δ / 2) : ℝ) ≤
        6 * 10 ^ 14 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by
      by_cases hN1 : N.card ≤ 1
      · rw [show binSearchQueries N ε (δ / 2) = 0 by
            simp only [binSearchQueries_def, hN1, ↓reduceIte], Nat.cast_zero]
        positivity
      · have hN2 : 2 ≤ N.card := by omega
        have hN2r : (2 : ℝ) ≤ N.card := by exact_mod_cast hN2
        let LN : ℝ := Real.log (N.card : ℝ)
        have hLN_pos : 0 < LN :=
          (show (0 : ℝ) < 0.69 by norm_num).trans_le (hlog2_ge.trans (Real.log_le_log two_pos hN2r))
        have h1_α : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
        have h49 : 1 + 48 / α ≤ 49 * (1 / α) := by
          rw [show (48 : ℝ) / α = 48 * (1 / α) by ring]
          linarith only [h1_α]
        have hpow_card : (N.card : ℝ) ≤ (max 2 (1 / α)) ^ (7 * q) := by
          have h49_pow : (49 : ℝ) ≤ (max 2 (1 / α)) ^ 6 :=
            (by norm_num : (49 : ℝ) ≤ 2 ^ 6).trans
              (pow_le_pow_left₀ (by norm_num) (le_max_left 2 _) 6)
          have hbase : 1 + 48 / α ≤ (max 2 (1 / α)) ^ 7 := calc
            1 + 48 / α ≤ 49 * (1 / α) := h49
            _ ≤ (max 2 (1 / α)) ^ 6 * max 2 (1 / α) :=
                mul_le_mul h49_pow (le_max_right 2 _) (by positivity) (by positivity)
            _ = (max 2 (1 / α)) ^ 7 := by ring
          calc (N.card : ℝ) ≤ (1 + 48 / α) ^ q := linearUnitNet_card_le hL hα0
            _ ≤ ((max 2 (1 / α)) ^ 7) ^ q := pow_le_pow_left₀ (by positivity) hbase q
            _ = (max 2 (1 / α)) ^ (7 * q) := by rw [← pow_mul]
        have hLN_le : LN ≤ 7 * Q := by
          have hcard_pos : (0 : ℝ) < N.card := by positivity
          calc LN ≤ Real.log ((max 2 (1 / α)) ^ (7 * q)) := Real.log_le_log hcard_pos hpow_card
            _ = ((7 * q : ℕ) : ℝ) * Lα := Real.log_pow _ _
            _ = 7 * Q := by push_cast; dsimp only [Q]; ring
        have hsqrt_N : Real.sqrt LN ≤ 3 * Real.sqrt Q := calc
          Real.sqrt LN ≤ Real.sqrt (9 * Q) := Real.sqrt_le_sqrt (by linarith only [hLN_le, hQ_ge])
          _ = Real.sqrt (3 ^ 2) * Real.sqrt Q := by
              rw [show (9 : ℝ) * Q = 3 ^ 2 * Q by ring, Real.sqrt_mul (by positivity)]
          _ = 3 * Real.sqrt Q := by rw [Real.sqrt_sq (by norm_num)]
        have hM_N : max 2 LN ≤ 7 * M := max_le (by linarith only [hM2])
          (hLN_le.trans (mul_le_mul_of_nonneg_left (le_max_right 2 Q) (by norm_num)))
        have hlog_A : Real.log (max 2 LN / ((δ / 2) * ε)) ≤ 5 * Alog := by
          have h14_pow : (14 : ℝ) ≤ (M / (δ * ε)) ^ 4 :=
            (by norm_num : (14 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hMδε_ge 4)
          have hpow : max 2 LN / ((δ / 2) * ε) ≤ (M / (δ * ε)) ^ 5 := calc
            max 2 LN / ((δ / 2) * ε) = 2 * (max 2 LN / (δ * ε)) := by ring
            _ ≤ 2 * ((7 * M) / (δ * ε)) := by gcongr
            _ = 14 * (M / (δ * ε)) := by ring
            _ ≤ (M / (δ * ε)) ^ 4 * (M / (δ * ε)) :=
                mul_le_mul_of_nonneg_right h14_pow (by positivity)
            _ = (M / (δ * ε)) ^ 5 := by ring
          exact (Real.log_le_log (by positivity) hpow).trans_eq
            (by rw [Real.log_pow]; norm_num; rfl)
        have hlog_B : Real.log (max 2 LN / ε) ≤ 4 * Blog := by
          have h7_pow : (7 : ℝ) ≤ (M / ε) ^ 3 :=
            (by norm_num : (7 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hMε_ge 3)
          have hpow : max 2 LN / ε ≤ (M / ε) ^ 4 := calc
            max 2 LN / ε ≤ (7 * M) / ε := div_le_div_of_nonneg_right hM_N hε0.le
            _ = 7 * (M / ε) := by ring
            _ ≤ (M / ε) ^ 3 * (M / ε) := mul_le_mul_of_nonneg_right h7_pow (by positivity)
            _ = (M / ε) ^ 4 := by ring
          exact (Real.log_le_log (by positivity) hpow).trans_eq
            (by rw [Real.log_pow]; norm_num; rfl)
        have hbs := (binSearchQueries_le hN hε0 hε1 (half_pos hδ0) (by linarith only [hδ1])).1
        have h1_le_max : (1 : ℝ) ≤ max 2 LN := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left 2 LN)
        have hlogA_nn : 0 ≤ Real.log (max 2 LN / ((δ / 2) * ε)) :=
          Real.log_nonneg ((one_le_div (mul_pos (half_pos hδ0) hε0)).mpr (by
            have hle : (δ / 2) * ε ≤ 1 := by nlinarith only [hδ0, hδ1, hε0, hε1]
            exact hle.trans h1_le_max))
        have hlogB_nn : 0 ≤ Real.log (max 2 LN / ε) :=
          Real.log_nonneg ((one_le_div hε0).mpr (hε1.le.trans h1_le_max))
        calc (binSearchQueries N ε (δ / 2) : ℝ)
            ≤ 10 ^ 13 * Real.sqrt LN * Real.log (max 2 LN / ((δ / 2) * ε)) *
                Real.log (max 2 LN / ε) / ε ^ 2 := hbs
          _ ≤ 10 ^ 13 * (3 * Real.sqrt Q) * (5 * Alog) * (4 * Blog) / ε ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_N (by positivity))
                hlog_A hlogA_nn (by positivity)) hlog_B hlogB_nn (by positivity)
          _ = 6 * 10 ^ 14 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by ring
    have htot_max : (linearApproxQueries hL hα0 ε δ : ℝ) ≤
        10 ^ 15 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by
      simp only [linearApproxQueries, hq, ↓reduceIte, Nat.cast_add]
      calc (linearStage1Cols δ : ℝ) + (binSearchQueries N ε (δ / 2) : ℝ)
          ≤ 10 ^ 4 * Real.sqrt Q * Alog * Blog / ε ^ 2 +
              6 * 10 ^ 14 * Real.sqrt Q * Alog * Blog / ε ^ 2 := add_le_add hℓ₀_le hbs_le
        _ = (10 ^ 4 + 6 * 10 ^ 14) * (Real.sqrt Q * Alog * Blog / ε ^ 2) := by ring
        _ ≤ 10 ^ 15 * (Real.sqrt Q * Alog * Blog / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) h_pos_core
        _ = 10 ^ 15 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by ring
    have htot_16 : (linearApproxQueries hL hα0 ε δ : ℝ) ≤
        10 ^ 16 * Real.sqrt Q * Alog * Blog / ε ^ 2 :=
      htot_max.trans (by
        calc 10 ^ 15 * Real.sqrt Q * Alog * Blog / ε ^ 2
            = 10 ^ 15 * (Real.sqrt Q * Alog * Blog / ε ^ 2) := by ring
          _ ≤ 10 ^ 16 * (Real.sqrt Q * Alog * Blog / ε ^ 2) :=
              mul_le_mul_of_nonneg_right (by norm_num) h_pos_core
          _ = 10 ^ 16 * Real.sqrt Q * Alog * Blog / ε ^ 2 := by ring)
    refine ⟨htot_16, fun hα_half hcond ↦ ?_⟩
    have hinv_α : (2 : ℝ) ≤ 1 / α := (le_div_iff₀ hα0).mpr (by linarith only [hα_half])
    have hLα_eq : Lα = Real.log (1 / α) := by dsimp [Lα]; rw [max_eq_right hinv_α]
    let Q₀ := (q : ℝ) * Real.log (1 / α)
    have hQ_eq : Q = Q₀ := by dsimp [Q, Q₀]; rw [hLα_eq]
    have hQ₀_ge : (0.69 : ℝ) ≤ Q₀ := hQ_eq ▸ hQ_ge
    rcases hcond with hq16 | hε4
    · have hq16r : (16 : ℝ) ≤ q := by exact_mod_cast hq16
      have hQ₀_2 : 2 ≤ Q₀ := by
        have h2 : (2 : ℝ) ≤ 16 * Real.log 2 := by linarith only [hlog2_ge]
        exact h2.trans (mul_le_mul hq16r (hLα_eq ▸ hLα_log2) (by positivity) (by positivity))
      have hMeq : M = Q₀ := by dsimp [M]; rw [hQ_eq, max_eq_right hQ₀_2]
      have hAeq : Alog = Real.log (Q₀ / (δ * ε)) := by dsimp [Alog]; rw [hMeq]
      have hBeq : Blog = Real.log (Q₀ / ε) := by dsimp [Blog]; rw [hMeq]
      rwa [hQ_eq, hAeq, hBeq] at htot_16
    · have hQε_ge : (2.7 : ℝ) ≤ Q₀ / ε := by
        rw [le_div_iff₀ hε0]; nlinarith only [hQ₀_ge, hε4, hε0]
      have hM_le_4Q : M ≤ 4 * Q₀ := by
        rw [show M = max 2 Q₀ by dsimp [M]; rw [hQ_eq]]
        exact max_le (by linarith only [hQ₀_ge]) (by linarith only [hQ₀_ge])
      have h4_le_Qε2 : (4 : ℝ) ≤ (Q₀ / ε) ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ 2.7 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hQε_ge 2)
      have hBlog_3 : Blog ≤ 3 * Real.log (Q₀ / ε) := by
        have hpow : M / ε ≤ (Q₀ / ε) ^ 3 := calc
          M / ε ≤ (4 * Q₀) / ε := div_le_div_of_nonneg_right hM_le_4Q hε0.le
          _ = 4 * (Q₀ / ε) := by ring
          _ ≤ (Q₀ / ε) ^ 2 * (Q₀ / ε) := mul_le_mul_of_nonneg_right h4_le_Qε2 (by positivity)
          _ = (Q₀ / ε) ^ 3 := by ring
        exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
      have hQδε_ge : (2.7 : ℝ) ≤ Q₀ / (δ * ε) := by
        have hδε : δ * ε ≤ ε := mul_le_of_le_one_left hε0.le hδ1.le
        have : Q₀ / ε ≤ Q₀ / (δ * ε) := by
          rw [div_le_div_iff₀ hε0 (mul_pos hδ0 hε0)]
          exact mul_le_mul_of_nonneg_left hδε (by linarith only [hQ₀_ge])
        linarith only [hQε_ge, this]
      have h4_le_Qδε2 : (4 : ℝ) ≤ (Q₀ / (δ * ε)) ^ 2 :=
        (by norm_num : (4 : ℝ) ≤ 2.7 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hQδε_ge 2)
      have hAlog_3 : Alog ≤ 3 * Real.log (Q₀ / (δ * ε)) := by
        have hpow : M / (δ * ε) ≤ (Q₀ / (δ * ε)) ^ 3 := calc
          M / (δ * ε) ≤ (4 * Q₀) / (δ * ε) :=
              div_le_div_of_nonneg_right hM_le_4Q (mul_pos hδ0 hε0).le
          _ = 4 * (Q₀ / (δ * ε)) := by ring
          _ ≤ (Q₀ / (δ * ε)) ^ 2 * (Q₀ / (δ * ε)) :=
              mul_le_mul_of_nonneg_right h4_le_Qδε2 (by positivity)
          _ = (Q₀ / (δ * ε)) ^ 3 := by ring
        exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
      have hlogQε_nn : 0 ≤ Real.log (Q₀ / ε) := Real.log_nonneg (by linarith only [hQε_ge])
      have hlogQδε_nn : 0 ≤ Real.log (Q₀ / (δ * ε)) := Real.log_nonneg (by linarith only [hQδε_ge])
      have hBlog_nn : 0 ≤ Blog := by linarith only [hBlog_ge]
      calc (linearApproxQueries hL hα0 ε δ : ℝ)
          ≤ 10 ^ 15 * Real.sqrt Q * Alog * Blog / ε ^ 2 := htot_max
        _ ≤ 10 ^ 15 * Real.sqrt Q₀ * (3 * Real.log (Q₀ / (δ * ε))) *
              (3 * Real.log (Q₀ / ε)) / ε ^ 2 := by
            rw [hQ_eq]
            refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hε0).le
            refine mul_le_mul (mul_le_mul_of_nonneg_left hAlog_3 (by positivity))
              hBlog_3 hBlog_nn (by positivity)
        _ = (9 * 10 ^ 15) *
              (Real.sqrt Q₀ * Real.log (Q₀ / (δ * ε)) * Real.log (Q₀ / ε) / ε ^ 2) := by ring
        _ ≤ 10 ^ 16 *
              (Real.sqrt Q₀ * Real.log (Q₀ / (δ * ε)) * Real.log (Q₀ / ε) / ε ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 10 ^ 16 * Real.sqrt Q₀ * Real.log (Q₀ / (δ * ε)) *
              Real.log (Q₀ / ε) / ε ^ 2 := by ring

private lemma optFrobSet_inter_ball_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {L : Set (Matrix (Fin n) (Fin n) ℝ)} (h0L : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ L) :
    let S_ball := {B ∈ L | (open scoped Matrix.Norms.Frobenius in ‖B‖) ≤
      2 * (open scoped Matrix.Norms.Frobenius in ‖A‖)}
    optFrobSet A S_ball = optFrobSet A L := by
  intro S_ball
  have hS_ne : S_ball.Nonempty := ⟨0, h0L, by open scoped Matrix.Norms.Frobenius in simp⟩
  have hL_ne : L.Nonempty := ⟨0, h0L⟩
  refine le_antisymm ?_ ?_
  · let _ : Nonempty L := hL_ne.to_subtype
    rw [optFrobSet_eq_ciInf A hL_ne]
    refine le_ciInf fun ⟨B, hBL⟩ ↦ ?_
    by_cases hB : (open scoped Matrix.Norms.Frobenius in ‖B‖) ≤
        2 * (open scoped Matrix.Norms.Frobenius in ‖A‖)
    · exact optFrobSet_le_norm_sub A ⟨hBL, hB⟩
    · have hlt : (open scoped Matrix.Norms.Frobenius in ‖A‖) <
          (open scoped Matrix.Norms.Frobenius in ‖B‖) -
            (open scoped Matrix.Norms.Frobenius in ‖A‖) := by linarith only [not_le.mp hB]
      have htri : (open scoped Matrix.Norms.Frobenius in ‖B‖) -
          (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖A - B‖) := by
        have h0 := frobenius_norm_sub_le B A 0
        rw [sub_zero, sub_zero] at h0
        rw [(neg_sub B A).symm]
        open scoped Matrix.Norms.Frobenius in rw [norm_neg]; linarith only [h0]
      have h0_mem : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ S_ball :=
        ⟨h0L, by open scoped Matrix.Norms.Frobenius in simp⟩
      have hA0 := optFrobSet_le_norm_sub A h0_mem
      open scoped Matrix.Norms.Frobenius in
      rw [sub_zero] at hA0
      linarith only [hA0, hlt, htri]
  · let _ : Nonempty S_ball := hS_ne.to_subtype
    rw [optFrobSet_eq_ciInf A hS_ne]
    exact le_ciInf fun ⟨B, hBL, _⟩ ↦ optFrobSet_le_norm_sub A hBL

private lemma linearApprox_good_bound {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {R₀ : ℝ}
    (hR_lo : (1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤ R₀ / 4)
    (hR_hi : R₀ / 4 ≤ (3 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖))
    (hR_pos : 0 < R₀) {B_unit : Matrix (Fin n) (Fin n) ℝ}
    (hB_mem : B_unit ∈ linearUnitNet hL hα)
    (hB_acc : (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • A - B_unit‖) ≤
      (3 + ε) * optFrob (R₀⁻¹ • A) (linearUnitNet hL hα)) :
    R₀ • B_unit ∈ L ∧
      (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • B_unit‖) ≤
        (3 + ε) * optFrobSet A L + α * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  rcases hL with ⟨S, hLS, hS_rank⟩
  have hL' : IsLinearMatrixFamily L q := ⟨S, hLS, hS_rank⟩
  have h0L : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ L := hLS ▸ S.zero_mem
  have hsmulL : ∀ c : ℝ, ∀ X ∈ L, c • X ∈ L := by
    intro c X hX
    rw [hLS] at hX ⊢
    exact S.smul_mem c hX
  have hBuL : B_unit ∈ L := (linearUnitNet_mem hL' hα hB_mem).1
  refine ⟨hsmulL R₀ B_unit hBuL, ?_⟩
  let S_ball := {B ∈ L | (open scoped Matrix.Norms.Frobenius in ‖B‖) ≤
    2 * (open scoped Matrix.Norms.Frobenius in ‖A‖)}
  have hS_ne : S_ball.Nonempty := ⟨0, h0L, by open scoped Matrix.Norms.Frobenius in simp⟩
  have hopt_ball : optFrobSet A S_ball = optFrobSet A L := optFrobSet_inter_ball_eq A h0L
  have hR_scale : R₀ * optFrob (R₀⁻¹ • A) (linearUnitNet hL' hα) ≤
      optFrobSet A L + R₀ * (α / 24) := by
    let _ : Nonempty S_ball := hS_ne.to_subtype
    rw [← hopt_ball, optFrobSet_eq_ciInf A hS_ne, ← sub_le_iff_le_add]
    refine le_ciInf fun ⟨B, hBL, hB_ball⟩ ↦ sub_le_iff_le_add.mpr ?_
    have hB_unit : (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • B‖) ≤ 1 := by
      rw [frobenius_norm_smul, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_le_iff₀ hR_pos, mul_one]
      linarith only [hB_ball, hR_lo]
    obtain ⟨Y, hYN, hBY⟩ := linearUnitNet_cover hL' hα (hsmulL R₀⁻¹ B hBL) hB_unit
    have hsub_eq : B - R₀ • Y = R₀ • (R₀⁻¹ • B - Y) := by
      rw [smul_sub, smul_inv_smul₀ hR_pos.ne']
    have hRY_norm : (open scoped Matrix.Norms.Frobenius in ‖B - R₀ • Y‖) ≤ R₀ * (α / 24) := by
      rw [hsub_eq, frobenius_norm_smul, abs_of_pos hR_pos]
      exact mul_le_mul_of_nonneg_left hBY hR_pos.le
    have hA_RY : R₀ * optFrob (R₀⁻¹ • A) (linearUnitNet hL' hα) ≤
        (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • Y‖) := by
      calc R₀ * optFrob (R₀⁻¹ • A) (linearUnitNet hL' hα)
          ≤ R₀ * (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • A - Y‖) :=
            mul_le_mul_of_nonneg_left (optFrob_le_norm_sub _ hYN) hR_pos.le
        _ = (open scoped Matrix.Norms.Frobenius in ‖R₀ • (R₀⁻¹ • A - Y)‖) := by
            rw [frobenius_norm_smul, abs_of_pos hR_pos]
        _ = (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • Y‖) := by
            rw [smul_sub, smul_inv_smul₀ hR_pos.ne']
    have htri := frobenius_norm_sub_le A B (R₀ • Y)
    linarith only [hA_RY, htri, hRY_norm]
  have hmain : (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • B_unit‖) ≤
      (3 + ε) * optFrobSet A L + (3 + ε) * R₀ * (α / 24) := by
    have heq : (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • B_unit‖) =
        R₀ * (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • A - B_unit‖) := by
      calc (open scoped Matrix.Norms.Frobenius in ‖A - R₀ • B_unit‖)
          = (open scoped Matrix.Norms.Frobenius in ‖R₀ • (R₀⁻¹ • A - B_unit)‖) := by
            rw [smul_sub, smul_inv_smul₀ hR_pos.ne']
        _ = R₀ * (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • A - B_unit‖) := by
            rw [frobenius_norm_smul, abs_of_pos hR_pos]
    rw [heq]
    calc R₀ * (open scoped Matrix.Norms.Frobenius in ‖R₀⁻¹ • A - B_unit‖)
        ≤ R₀ * ((3 + ε) * optFrob (R₀⁻¹ • A) (linearUnitNet hL' hα)) :=
          mul_le_mul_of_nonneg_left hB_acc hR_pos.le
      _ = (3 + ε) * (R₀ * optFrob (R₀⁻¹ • A) (linearUnitNet hL' hα)) := by ring
      _ ≤ (3 + ε) * (optFrobSet A L + R₀ * (α / 24)) :=
          mul_le_mul_of_nonneg_left hR_scale (by linarith only [hε0])
      _ = (3 + ε) * optFrobSet A L + (3 + ε) * R₀ * (α / 24) := by ring
  have hrem : (3 + ε) * R₀ * (α / 24) ≤
      α * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
    have hR6 : R₀ ≤ 6 * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by linarith only [hR_hi]
    have h3ε : 3 + ε ≤ 4 := by linarith only [hε1]
    have hprod : (3 + ε) * R₀ ≤ 4 * (6 * (open scoped Matrix.Norms.Frobenius in ‖A‖)) :=
      mul_le_mul h3ε hR6 hR_pos.le (by norm_num)
    calc (3 + ε) * R₀ * (α / 24) ≤
          (4 * (6 * (open scoped Matrix.Norms.Frobenius in ‖A‖))) * (α / 24) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = α * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by ring
  linarith only [hmain, hrem]

private lemma linear_badStage1_lt {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε δ : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearApproxMeasure hL hα ε δ).real
      {ω | let sk₀ := scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)
        ¬ ((1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ≤
            (3 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖))} < δ / 2 := by
  let ℓ₀ := linearStage1Cols δ
  let Bad₁ : Set (Fin ℓ₀ × Fin n → ℝ) :=
    {ω₁ | let sk₀ := scaledRademacherSketch n ℓ₀ fun c r ↦ ω₁ (c, r)
      ¬ ((1 - (1 / 2 : ℝ)) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ∧
        (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ≤
          (1 + (1 / 2 : ℝ)) * (open scoped Matrix.Norms.Frobenius in ‖A‖))}
  have hlt := fact_hutch_standard_fail_lt (iIndepFun_rademacherSketchMeasure n ℓ₀)
    (hasLaw_rademacherSketchMeasure n ℓ₀) A (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (half_pos hδ0) (by linarith only [hδ1])
    (linearStage1Cols_ge_spec δ)
  have hsk_meas (a : Fin n) (b : Fin ℓ₀) :
      Measurable fun ω₁ : Fin ℓ₀ × Fin n → ℝ ↦
        scaledRademacherSketch n ℓ₀ (fun c r ↦ ω₁ (c, r)) a b := by
    simp only [scaledRademacherSketch_apply]
    exact (measurable_pi_apply (b, a)).div_const _
  have hnorm_meas : Measurable fun ω₁ : Fin ℓ₀ × Fin n → ℝ ↦
      open scoped Matrix.Norms.Frobenius in
        ‖A * scaledRademacherSketch n ℓ₀ fun c r ↦ ω₁ (c, r)‖ := by
    refine measurable_frobeniusNorm _ fun r c ↦ ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hsk_meas l c)
  have hBad₁_meas : MeasurableSet Bad₁ :=
    ((measurableSet_le measurable_const hnorm_meas).inter
      (measurableSet_le hnorm_meas measurable_const)).compl
  have hmp : MeasurePreserving (Prod.fst : LinearApproxSpace hL hα ε δ → _)
      (linearApproxMeasure hL hα ε δ) (rademacherSketchMeasure n ℓ₀) :=
    measurePreserving_fst
  have hpre_eq : {ω : LinearApproxSpace hL hα ε δ |
      let sk₀ := scaledRademacherSketch n ℓ₀ fun c r ↦ ω.1 (c, r)
      ¬ ((1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
          (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ∧
        (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ≤
          (3 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖))} =
      Prod.fst ⁻¹' Bad₁ := by
    ext ω
    simp only [Bad₁, Set.mem_preimage]
    norm_num
  rw [hpre_eq, measureReal_def, hmp.measure_preimage hBad₁_meas.nullMeasurableSet,
    ← measureReal_def]
  exact hlt

private lemma linear_badStage2_le {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε δ : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearApproxMeasure hL hα ε δ).real
      {ω | let sk₀ := scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)
        let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖)
        0 < R₀ ∧ ¬ ((binSearchAlg (linearUnitNet hL hα) (linearUnitNet_nonempty hL hα) ε
            (δ / 2)).run ω.2 (R₀⁻¹ • A) ∈ linearUnitNet hL hα ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖R₀⁻¹ • A - (binSearchAlg (linearUnitNet hL hα) (linearUnitNet_nonempty hL hα) ε
              (δ / 2)).run ω.2 (R₀⁻¹ • A)‖) ≤
            (3 + ε) * optFrob (R₀⁻¹ • A) (linearUnitNet hL hα))} ≤ δ / 2 := by
  let ℓ₀ := linearStage1Cols δ
  let N := linearUnitNet hL hα
  let hN := linearUnitNet_nonempty hL hα
  let P₁ := rademacherSketchMeasure n ℓ₀
  let P₂ := binSearchMeasure N ε (δ / 2)
  let R_fn (ω₁ : Fin ℓ₀ × Fin n → ℝ) : ℝ :=
    4 * (open scoped Matrix.Norms.Frobenius in
      ‖A * scaledRademacherSketch n ℓ₀ fun c r ↦ ω₁ (c, r)‖)
  have hR_meas : Measurable R_fn := by
    refine Measurable.const_mul (measurable_frobeniusNorm _ fun r c ↦ ?_) 4
    simp only [Matrix.mul_apply, scaledRademacherSketch_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (((measurable_pi_apply (c, l))).div_const _)
  have hscaledA_meas : Measurable fun ω₁ : Fin ℓ₀ × Fin n → ℝ ↦ (R_fn ω₁)⁻¹ • A :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦
      (hR_meas.inv).mul measurable_const
  let halg2 := isMeasurable_binSearchAlg N hN ε (δ / 2)
  have hout_meas : Measurable fun ω : LinearApproxSpace hL hα ε δ ↦
      (binSearchAlg N hN ε (δ / 2)).run ω.2 ((R_fn ω.1)⁻¹ • A) :=
    halg2.measurable_run.comp (measurable_snd.prodMk (hscaledA_meas.comp measurable_fst))
  have hnorm_diff_meas : Measurable fun ω : LinearApproxSpace hL hα ε δ ↦
      open scoped Matrix.Norms.Frobenius in
        ‖(R_fn ω.1)⁻¹ • A -
          (binSearchAlg N hN ε (δ / 2)).run ω.2 ((R_fn ω.1)⁻¹ • A)‖ :=
    measurable_frobeniusNorm _ fun r c ↦
      (((hR_meas.comp measurable_fst).inv).mul measurable_const).sub
        ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp hout_meas))
  have hopt_meas : Measurable fun ω₁ : Fin ℓ₀ × Fin n → ℝ ↦ optFrob ((R_fn ω₁)⁻¹ • A) N := by
    refine measurable_of_Iio fun t ↦ ?_
    have heq : (fun ω₁ : Fin ℓ₀ × Fin n → ℝ ↦ optFrob ((R_fn ω₁)⁻¹ • A) N) ⁻¹' Set.Iio t =
        ⋃ b : N, {ω₁ : Fin ℓ₀ × Fin n → ℝ |
          (open scoped Matrix.Norms.Frobenius in ‖(R_fn ω₁)⁻¹ • A - b.1‖) < t} := by
      ext ω₁
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨B, hBN, hB⟩ := exists_mem_frobenius_norm_eq_optFrob ((R_fn ω₁)⁻¹ • A) hN
        exact ⟨⟨B, hBN⟩, by dsimp; rw [hB]; exact hlt⟩
      · rintro ⟨⟨B, hBN⟩, hB⟩
        exact (optFrob_le_norm_sub _ hBN).trans_lt hB
    rw [heq]
    refine MeasurableSet.iUnion fun b ↦ measurableSet_lt (measurable_frobeniusNorm _ fun r c ↦
      ((hR_meas.inv).mul measurable_const).sub measurable_const) measurable_const
  let Bad₂ : Set (LinearApproxSpace hL hα ε δ) :=
    {ω | 0 < R_fn ω.1 ∧
      ¬ ((binSearchAlg N hN ε (δ / 2)).run ω.2 ((R_fn ω.1)⁻¹ • A) ∈ N ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖(R_fn ω.1)⁻¹ • A -
            (binSearchAlg N hN ε (δ / 2)).run ω.2 ((R_fn ω.1)⁻¹ • A)‖) ≤
          (3 + ε) * optFrob ((R_fn ω.1)⁻¹ • A) N)}
  have hBad₂_meas : MeasurableSet Bad₂ :=
    (measurableSet_lt measurable_const (hR_meas.comp measurable_fst)).inter
      (((hout_meas (Finset.measurableSet N)).inter
        (measurableSet_le hnorm_diff_meas
          (measurable_const.mul (hopt_meas.comp measurable_fst)))).compl)
  have hprod : linearApproxMeasure hL hα ε δ Bad₂ =
      ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' Bad₂) ∂P₁ := by
    rw [linearApproxMeasure_def]
    exact Measure.prod_apply hBad₂_meas
  have hfiber (ω₁ : Fin ℓ₀ × Fin n → ℝ) :
      P₂ (Prod.mk ω₁ ⁻¹' Bad₂) ≤ ENNReal.ofReal (δ / 2) := by
    by_cases hR : 0 < R_fn ω₁
    · let Sω : Set (BinarySearchSpace N ε (δ / 2)) :=
        {ω₂ | (binSearchAlg N hN ε (δ / 2)).run ω₂ ((R_fn ω₁)⁻¹ • A) ∈ N ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖(R_fn ω₁)⁻¹ • A -
              (binSearchAlg N hN ε (δ / 2)).run ω₂ ((R_fn ω₁)⁻¹ • A)‖) ≤
            (3 + ε) * optFrob ((R_fn ω₁)⁻¹ • A) N}
      have hrun_m : Measurable fun ω₂ : BinarySearchSpace N ε (δ / 2) ↦
          (binSearchAlg N hN ε (δ / 2)).run ω₂ ((R_fn ω₁)⁻¹ • A) :=
        halg2.measurable_run.comp (measurable_id.prodMk measurable_const)
      have hSω_meas : MeasurableSet Sω :=
        (hrun_m (Finset.measurableSet N)).inter
          (measurableSet_le (measurable_frobeniusNorm _ fun r c ↦
            measurable_const.sub ((measurable_pi_apply c).comp
              ((measurable_pi_apply r).comp hrun_m))) measurable_const)
      have hpre_eq : Prod.mk ω₁ ⁻¹' Bad₂ = Sωᶜ := by
        ext ω₂
        simp only [Set.mem_preimage, Bad₂, Sω, Set.mem_compl_iff]
        exact and_iff_right hR
      have hrob := thm_robust hN hε0 hε1 (half_pos hδ0) (by linarith only [hδ1]) ((R_fn ω₁)⁻¹ • A)
      have hSω_le : P₂.real Sωᶜ ≤ δ / 2 := by
        rw [measureReal_compl hSω_meas, probReal_univ]
        linarith only [hrob]
      rw [hpre_eq]
      rw [measureReal_def] at hSω_le
      exact (ENNReal.ofReal_toReal (measure_ne_top P₂ Sωᶜ)).symm.trans_le
        (ENNReal.ofReal_le_ofReal hSω_le)
    · have hempty : Prod.mk ω₁ ⁻¹' Bad₂ = ∅ := by
        ext ω₂
        simp only [Set.mem_preimage, Bad₂, Set.mem_empty_iff_false, iff_false]
        intro ⟨h, _⟩
        exact hR h
      rw [hempty, measure_empty]
      exact zero_le
  have hP_le : linearApproxMeasure hL hα ε δ Bad₂ ≤ ENNReal.ofReal (δ / 2) := by
    rw [hprod]
    calc ∫⁻ ω₁, P₂ (Prod.mk ω₁ ⁻¹' Bad₂) ∂P₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal (δ / 2) ∂P₁ := lintegral_mono hfiber
      _ = ENNReal.ofReal (δ / 2) * P₁ Set.univ := lintegral_const _
      _ = ENNReal.ofReal (δ / 2) := by simp [measure_univ]
  change (linearApproxMeasure hL hα ε δ).real Bad₂ ≤ δ / 2
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le).trans_eq
    (ENNReal.toReal_ofReal (half_pos hδ0).le)

/-- **Linear Matrix Family Approximation (`\label{cor:linear}`, `main.tex` L262–268, L813–846)**:
for any `q`-dimensional linear matrix family `L ⊆ ℝ^{n × n}`, `α > 0`, and `ε, δ ∈ (0, 1)`,
`linearApproxAlg` returns `B̃ ∈ L` satisfying
`‖A - B̃‖_F ≤ (3 + ε) * optFrobSet A L + α * ‖A‖_F` with probability strictly greater than
`1 - δ`. -/
theorem cor_linear {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε δ : ℝ} (hα0 : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    1 - δ < (linearApproxMeasure hL hα0 ε δ).real
      {ω | (linearApproxAlg hL hα0 ε δ).run ω A ∈ L ∧
        (open scoped Matrix.Norms.Frobenius in
          ‖A - (linearApproxAlg hL hα0 ε δ).run ω A‖) ≤
            (3 + ε) * optFrobSet A L + α * (open scoped Matrix.Norms.Frobenius in ‖A‖)} := by
  have _ : IsProbabilityMeasure (linearApproxMeasure hL hα0 ε δ) :=
    instIsProbabilityMeasure_linearApproxMeasure hL hα0 ε δ
  by_cases hq : q = 0
  · subst hq
    obtain ⟨S, hLS, hS_rank⟩ := id hL
    have huniv :
        {ω : LinearApproxSpace hL hα0 ε δ |
          (linearApproxAlg hL hα0 ε δ).run ω A ∈ L ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (linearApproxAlg hL hα0 ε δ).run ω A‖) ≤
              (3 + ε) * optFrobSet A L +
                α * (open scoped Matrix.Norms.Frobenius in ‖A‖)} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true, linearApproxAlg_run_zero]
      have hsub : Subsingleton S := Module.finrank_zero_iff.mp hS_rank
      have hL_eq : L = {0} := by
        rw [hLS]
        ext B
        simp only [SetLike.mem_coe, Set.mem_singleton_iff]
        exact ⟨fun hB ↦ congrArg Subtype.val (Subsingleton.elim ⟨B, hB⟩ 0),
          fun hB ↦ hB ▸ S.zero_mem⟩
      have hopt_eq : optFrobSet A L = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
        open scoped Matrix.Norms.Frobenius in
        rw [hL_eq, optFrobSet_def, Metric.infDist_singleton, dist_zero_right]
      have h0L : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ L := hLS ▸ S.zero_mem
      open scoped Matrix.Norms.Frobenius in
      refine ⟨h0L, ?_⟩
      rw [sub_zero, hopt_eq]
      nlinarith only [norm_nonneg A, hε0, hα0]
    rw [huniv, probReal_univ]; linarith only [hδ0]
  · let P := linearApproxMeasure hL hα0 ε δ
    let Bad₁ : Set (LinearApproxSpace hL hα0 ε δ) :=
      {ω | let sk₀ := scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)
        ¬ ((1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
            (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ∧
          (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖) ≤
            (3 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖))}
    let Bad₂ : Set (LinearApproxSpace hL hα0 ε δ) :=
      {ω | let sk₀ := scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)
        let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in ‖A * sk₀‖)
        0 < R₀ ∧ ¬ ((binSearchAlg (linearUnitNet hL hα0) (linearUnitNet_nonempty hL hα0) ε
            (δ / 2)).run ω.2 (R₀⁻¹ • A) ∈ linearUnitNet hL hα0 ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖R₀⁻¹ • A - (binSearchAlg (linearUnitNet hL hα0) (linearUnitNet_nonempty hL hα0) ε
              (δ / 2)).run ω.2 (R₀⁻¹ • A)‖) ≤
            (3 + ε) * optFrob (R₀⁻¹ • A) (linearUnitNet hL hα0))}
    have hBad₁_lt := linear_badStage1_lt (ε := ε) hL hα0 hδ0 hδ1 A
    have hBad₂_le := linear_badStage2_le hL hα0 hε0 hε1 hδ0 hδ1 A
    have hBad_lt : P.real (Bad₁ ∪ Bad₂) < δ :=
      (measureReal_union_le Bad₁ Bad₂).trans_lt (by linarith only [hBad₁_lt, hBad₂_le])
    have hgood_sub : (Bad₁ ∪ Bad₂)ᶜ ⊆
        {ω | (linearApproxAlg hL hα0 ε δ).run ω A ∈ L ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A - (linearApproxAlg hL hα0 ε δ).run ω A‖) ≤
              (3 + ε) * optFrobSet A L +
                α * (open scoped Matrix.Norms.Frobenius in ‖A‖)} := by
      intro ω hω
      have h1 : (1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) ≤
          (open scoped Matrix.Norms.Frobenius in
            ‖A * scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)‖) ∧
          (open scoped Matrix.Norms.Frobenius in
            ‖A * scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)‖) ≤
          (3 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
        by_contra hbad
        exact hω (Or.inl hbad)
      let R₀ := 4 * (open scoped Matrix.Norms.Frobenius in
        ‖A * scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)‖)
      have hrun := linearApproxAlg_run_pos hq hL hα0 ε δ ω A
      by_cases hR0 : R₀ = 0
      · have hA_norm0 : (open scoped Matrix.Norms.Frobenius in ‖A‖) = 0 := by
          open scoped Matrix.Norms.Frobenius in
          have h0 : 4 * ‖A * scaledRademacherSketch n (linearStage1Cols δ) fun c r ↦ ω.1 (c, r)‖ =
              0 := hR0
          linarith only [h1.1, h0, norm_nonneg A]
        have hA0 : A = 0 := by
          have hsum : ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 = 0 := by
            rw [← frobenius_norm_sq_eq_sum_sq', hA_norm0]
            ring
          ext i j
          have hi : ∑ j : Fin n, A i j ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
              Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
          have hj : A i j ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp hj
        have h0L : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ L := by
          rcases hL with ⟨S, rfl, _⟩; exact S.zero_mem
        change (linearApproxAlg hL hα0 ε δ).run ω A ∈ L ∧ _
        rw [hrun]
        simp only [R₀] at hR0
        simp only [hR0, ↓reduceIte]
        open scoped Matrix.Norms.Frobenius in
        refine ⟨h0L, ?_⟩
        rw [hA0, sub_zero, norm_zero]
        have hopt0 : 0 ≤ optFrobSet (0 : Matrix (Fin n) (Fin n) ℝ) L := optFrobSet_nonneg 0 L
        nlinarith only [hopt0, hε0]
      · have hR_pos : 0 < R₀ := lt_of_le_of_ne (by
          open scoped Matrix.Norms.Frobenius in positivity) (Ne.symm hR0)
        have h2 : (binSearchAlg (linearUnitNet hL hα0) (linearUnitNet_nonempty hL hα0) ε
            (δ / 2)).run ω.2 (R₀⁻¹ • A) ∈ linearUnitNet hL hα0 ∧
            (open scoped Matrix.Norms.Frobenius in
              ‖R₀⁻¹ • A - (binSearchAlg (linearUnitNet hL hα0) (linearUnitNet_nonempty hL hα0) ε
                (δ / 2)).run ω.2 (R₀⁻¹ • A)‖) ≤
              (3 + ε) * optFrob (R₀⁻¹ • A) (linearUnitNet hL hα0) := by
          by_contra hbad
          exact hω (Or.inr ⟨hR_pos, hbad⟩)
        have hgb := linearApprox_good_bound hL hα0 hε0 hε1
          (R₀ := R₀) (by dsimp [R₀]; linarith only [h1.1])
          (by dsimp [R₀]; linarith only [h1.2]) hR_pos h2.1 h2.2
        change (linearApproxAlg hL hα0 ε δ).run ω A ∈ L ∧ _
        rw [hrun]
        simp only [R₀] at hR0
        simp only [hR0, ↓reduceIte]
        exact hgb
    have h1 : (1 : ℝ) ≤ P.real (Bad₁ ∪ Bad₂)ᶜ + P.real (Bad₁ ∪ Bad₂) := by
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ = P.real ((Bad₁ ∪ Bad₂)ᶜ ∪ (Bad₁ ∪ Bad₂)) := by rw [Set.compl_union_self]
        _ ≤ P.real (Bad₁ ∪ Bad₂)ᶜ + P.real (Bad₁ ∪ Bad₂) := measureReal_union_le _ _
    have hmono := measureReal_mono hgood_sub (measure_ne_top P _)
    linarith only [hBad_lt, h1, hmono]

/-- Existential formulation of `\label{cor:linear}` (`main.tex` L262–268, L813–819). -/
theorem exists_linear_family_alg {n q : ℕ} {L : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hL : IsLinearMatrixFamily L q) {α ε δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ)),
      IsProbabilityMeasure P ∧ alg.IsMeasurable ∧
      (m : ℝ) ≤ 10 ^ 16 * Real.sqrt ((q : ℝ) * Real.log (max 2 (1 / α))) *
        Real.log (max 2 ((q : ℝ) * Real.log (max 2 (1 / α))) / (δ * ε)) *
        Real.log (max 2 ((q : ℝ) * Real.log (max 2 (1 / α))) / ε) / ε ^ 2 ∧
      (α ≤ 1 / 2 → 16 ≤ q ∨ ε ≤ 1 / 4 →
        (m : ℝ) ≤ 10 ^ 16 * Real.sqrt ((q : ℝ) * Real.log (1 / α)) *
          Real.log ((q : ℝ) * Real.log (1 / α) / (δ * ε)) *
          Real.log ((q : ℝ) * Real.log (1 / α) / ε) / ε ^ 2) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        1 - δ < P.real {ω | alg.run ω A ∈ L ∧
          (open scoped Matrix.Norms.Frobenius in ‖A - alg.run ω A‖) ≤
            (3 + ε) * optFrobSet A L + α * (open scoped Matrix.Norms.Frobenius in ‖A‖)} :=
  ⟨linearApproxQueries hL hα0 ε δ, LinearApproxSpace hL hα0 ε δ, inferInstance,
    linearApproxMeasure hL hα0 ε δ, linearApproxAlg hL hα0 ε δ, inferInstance,
    isMeasurable_linearApproxAlg hL hα0 ε δ,
    (linearApproxQueries_le hL hα0 hα1 hε0 hε1 hδ0 hδ1).1,
    (linearApproxQueries_le hL hα0 hα1 hε0 hε1 hδ0 hδ1).2,
    fun A ↦ cor_linear hL hα0 hε0 hε1 hδ0 hδ1 A⟩

end LinearApproxAlg

end Papers.arxiv_2507_19290

end
