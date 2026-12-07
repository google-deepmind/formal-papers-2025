module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.ConditionalExpectation

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tail-Averaging Convergence (`lemma:tail`) and Intended-Domain Witness

This module formalizes the tail-averaging mean-square convergence bound of Appendix A
(`lemma:tail`) from Goldshlager, Hu, and Lin (`arXiv:2502.00882v3`) for both general i.i.d.
random-block linear systems (`randBlockIterate`) and the finitely supported generalized block
solver (`genIterate`), together with a non-vacuity check on a concrete `3 × 2` system.

## Main declarations

* `Papers.arxiv_2502_00882.tailAverage_randBlockIterate_norm_sq_expect_le`: mean-square
  convergence bound for tail-averaged `randBlockIterate`.
* `Papers.arxiv_2502_00882.integrable_sq_genIterate_sub`: square-integrability of `alg:gen`
  iterates under finitely supported block laws.
* `Papers.arxiv_2502_00882.tailAverage_norm_sq_expect_le`: mean-square convergence bound for
  tail-averaged `alg:gen` iterates (`lemma:tail`).
* `Papers.arxiv_2502_00882.generalizedFramework_witness_three_two`: intended-domain
  non-vacuity check on a `3 × 2` matrix with block size `k = 2`.

## Source correspondence

* `reblock_article.tex`: Appendix A,
  `arXiv:2502.00882v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators MatrixOrder NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2502_00882

/-! ### 1. Tail-averaging mean-square convergence (`lemma:tail`) -/

section TailAveraging

private lemma integrable_inner_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {y₁ y₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hy₁_meas : AEStronglyMeasurable y₁ μ) (hy₂_meas : AEStronglyMeasurable y₂ μ)
    (hy₁_sq : Integrable (fun ω ↦ ‖y₁ ω‖ ^ 2) μ)
    (hy₂_sq : Integrable (fun ω ↦ ‖y₂ ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪y₁ ω, y₂ ω⟫_ℝ) μ := by
  refine Integrable.mono ((hy₁_sq.add hy₂_sq).const_mul (1 / 2 : ℝ))
    (AEStronglyMeasurable.inner (𝕜 := ℝ) hy₁_meas hy₂_meas) (Eventually.of_forall fun ω ↦ ?_)
  have hcs : |⟪y₁ ω, y₂ ω⟫_ℝ| ≤ ‖y₁ ω‖ * ‖y₂ ω‖ := abs_real_inner_le_norm (y₁ ω) (y₂ ω)
  have hsq : 2 * (‖y₁ ω‖ * ‖y₂ ω‖) ≤ ‖y₁ ω‖ ^ 2 + ‖y₂ ω‖ ^ 2 := by
    have := two_mul_le_add_sq ‖y₁ ω‖ ‖y₂ ω‖
    linarith
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (‖y₁ ω‖ ^ 2 + ‖y₂ ω‖ ^ 2) := by positivity
  change ‖⟪y₁ ω, y₂ ω⟫_ℝ‖ ≤ ‖(1 / 2 : ℝ) * (‖y₁ ω‖ ^ 2 + ‖y₂ ω‖ ^ 2)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

private lemma integral_inner_randBlockIterate_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun Z_seq μ) (hZ_meas : ∀ t, Measurable (Z_seq t))
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP_int : ∀ t i j,
      Integrable (fun ω ↦ ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1 * (Z_seq t ω).1) i j) μ)
    (hP_eq : ∀ t i j, ∫ ω, ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1 * (Z_seq t ω).1) i j ∂μ = Pbar i j)
    (hg_int : ∀ t, Integrable (fun ω ↦ ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1).toEuclideanLin
      ((Z_seq t ω).2 - (Z_seq t ω).1.toEuclideanLin xStar)) μ)
    (hg_zero : ∀ t, ∫ ω, ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1).toEuclideanLin
      ((Z_seq t ω).2 - (Z_seq t ω).1.toEuclideanLin xStar) ∂μ = 0)
    (hP_psd : Pbar.PosSemidef) (hP_le : Pbar ≤ 1)
    (hx_rng : ∀ t, ∀ᵐ ω ∂μ,
      randBlockIterate M Z_seq x₀ t ω - xStar ∈ LinearMap.range Pbar.toEuclideanLin)
    (hsq_int : ∀ t, Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2) μ)
    {r s : ℕ} (hrs : r ≤ s) :
    ∫ ω, ⟪randBlockIterate M Z_seq x₀ r ω - xStar,
        randBlockIterate M Z_seq x₀ s ω - xStar⟫_ℝ ∂μ ≤
      (1 - Pbar.minPosSingularValue) ^ (s - r) *
        ∫ ω, ‖randBlockIterate M Z_seq x₀ r ω - xStar‖ ^ 2 ∂μ := by
  let yr := fun ω ↦ randBlockIterate M Z_seq x₀ r ω - xStar
  let ys := fun ω ↦ randBlockIterate M Z_seq x₀ s ω - xStar
  have hmr_le : sampleFiltration Z_seq r ≤ mΩ := sampleFiltration_le hZ_meas r
  have hyr_sm : StronglyMeasurable[sampleFiltration Z_seq r] yr :=
    (randBlockIterate_stronglyMeasurable M hM_meas Z_seq x₀ r).sub stronglyMeasurable_const
  obtain ⟨hint, hfilt⟩ := randBlockIterate_integrable_and_condExp hM_meas hind hZ_meas
    hP_int hP_eq hg_int hg_zero
  have hyr_ae : AEStronglyMeasurable yr μ := (hyr_sm.mono hmr_le).aestronglyMeasurable
  have hys_ae : AEStronglyMeasurable ys μ :=
    ((randBlockIterate_stronglyMeasurable M hM_meas Z_seq x₀ s).sub
      stronglyMeasurable_const |>.mono (sampleFiltration_le hZ_meas s)).aestronglyMeasurable
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((1 - Pbar) ^ (s - r)).toEuclideanLin.toContinuousLinearMap
  have hL_ae : AEStronglyMeasurable (L ∘ yr) μ := L.continuous.measurable.comp_aemeasurable
    hyr_ae.aemeasurable |>.aestronglyMeasurable
  have hL_sq : Integrable (fun ω ↦ ‖L (yr ω)‖ ^ 2) μ := by
    refine ((hsq_int r).const_mul (‖L‖ ^ 2)).mono (hL_ae.norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    have hnorm : ‖L (yr ω)‖ ≤ ‖L‖ * ‖yr ω‖ := L.le_opNorm (yr ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcoord_eq (i : Fin n) :
      ∫ ω, yr ω i * ys ω i ∂μ = ∫ ω, yr ω i * L (yr ω) i ∂μ := by
    have hprod_int : Integrable (fun ω ↦ yr ω i * ys ω i) μ :=
      integrable_coord_mul_of_sq hyr_ae hys_ae (hsq_int r) (hsq_int s) i i
    have hprod_comm : Integrable ((fun ω ↦ ys ω i) * (fun ω ↦ yr ω i)) μ :=
      hprod_int.congr (Eventually.of_forall fun ω ↦ mul_comm _ _)
    have hysi_int : Integrable (fun ω ↦ ys ω i) μ := by
      simpa only [coordCLM_apply] using (coordCLM n i).integrable_comp (hint s)
    have hyri_sm : StronglyMeasurable[sampleFiltration Z_seq r] (fun ω ↦ yr ω i) := by
      have hm := hyr_sm.measurable
      exact ((@measurable_euclideanSpace_iff Ω (sampleFiltration Z_seq r) n _).mp hm i
        ).stronglyMeasurable (mα := sampleFiltration Z_seq r)
    have hp := condExp_mul_of_stronglyMeasurable_right hyri_sm hprod_comm hysi_int
    have hcomm := (coordCLM n i).comp_condExp_comm (hint s) (m := sampleFiltration Z_seq r)
    have hcomm' : μ[fun ω' ↦ ys ω' i | sampleFiltration Z_seq r] =ᵐ[μ]
        fun ω' ↦ (μ[ys | sampleFiltration Z_seq r] ω') i := by
      filter_upwards [hcomm] with ω' hω'
      simpa only [Function.comp_def, coordCLM_apply] using hω'.symm
    have hce_ae : μ[fun ω ↦ yr ω i * ys ω i | sampleFiltration Z_seq r] =ᵐ[μ]
        fun ω ↦ yr ω i * L (yr ω) i := by
      filter_upwards [hp, hcomm', hfilt r s hrs] with ω hωp hωc hωf
      have hswap : μ[fun ω' ↦ yr ω' i * ys ω' i | sampleFiltration Z_seq r] ω =
          μ[(fun ω' ↦ ys ω' i) * (fun ω' ↦ yr ω' i) | sampleFiltration Z_seq r] ω := by
        congr 1; funext ω'; exact mul_comm _ _
      rw [hswap, hωp]
      dsimp only [Pi.mul_apply]
      rw [hωc, hωf, mul_comm]
      rfl
    have hce_int := (integral_condExp (μ := μ) hmr_le (f := fun ω ↦ yr ω i * ys ω i)).symm
    rw [hce_int, integral_congr_ae hce_ae]
  have hinner_eq :
      ∫ ω, ⟪yr ω, ys ω⟫_ℝ ∂μ = ∫ ω, ⟪yr ω, L (yr ω)⟫_ℝ ∂μ := by
    have hsum1 : (fun ω ↦ ⟪yr ω, ys ω⟫_ℝ) = fun ω ↦ ∑ i : Fin n, yr ω i * ys ω i := by
      funext ω; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hsum2 : (fun ω ↦ ⟪yr ω, L (yr ω)⟫_ℝ) = fun ω ↦ ∑ i : Fin n, yr ω i * L (yr ω) i := by
      funext ω; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hL_ae' : AEStronglyMeasurable (fun ω ↦ L (yr ω)) μ := hL_ae
    rw [hsum1, hsum2, integral_finsetSum Finset.univ fun i _ ↦
        integrable_coord_mul_of_sq hyr_ae hys_ae (hsq_int r) (hsq_int s) i i,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_coord_mul_of_sq hyr_ae hL_ae' (hsq_int r) hL_sq i i]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord_eq i
  have hae_le : (fun ω ↦ ⟪yr ω, L (yr ω)⟫_ℝ) ≤ᵐ[μ]
      fun ω ↦ (1 - Pbar.minPosSingularValue) ^ (s - r) * ‖yr ω‖ ^ 2 := by
    filter_upwards [hx_rng r] with ω hω
    exact inner_one_sub_pow_le_of_mem_range hP_psd hP_le hω (s - r)
  have hL_int : Integrable (fun ω ↦ ⟪yr ω, L (yr ω)⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hyr_ae hL_ae (hsq_int r) hL_sq
  rw [hinner_eq]
  refine (integral_mono_ae hL_int ((hsq_int r).const_mul _) hae_le).trans_eq ?_
  rw [integral_const_mul]

private lemma sum_geom_sub_le {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (N : ℕ) :
    ∑ d ∈ Finset.range N, (1 - α) ^ d ≤ 1 / α := by
  have h0 : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hmul : α * ∑ d ∈ Finset.range N, (1 - α) ^ d = 1 - (1 - α) ^ N := by
    have hg := geom_sum_mul (1 - α) N
    have hsub : 1 - α - 1 = -α := by ring
    rw [hsub] at hg
    linarith
  have hle1 : 1 - (1 - α) ^ N ≤ 1 := sub_le_self 1 (pow_nonneg h0 N)
  rw [le_div_iff₀' hα_pos]
  linarith

private lemma tailAverage_double_geom_sum_le {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {Tb T : ℕ} :
    ∑ r ∈ Finset.Ioc Tb T, ∑ s ∈ Finset.Ioc Tb T, (1 - α) ^ (max r s - min r s) ≤
      ((T - Tb : ℕ) : ℝ) * (2 / α) := by
  have h0 : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hrow (r : ℕ) (_hr : r ∈ Finset.Ioc Tb T) :
      ∑ s ∈ Finset.Ioc Tb T, (1 - α) ^ (max r s - min r s) ≤ 2 / α := by
    let S := Finset.Ioc Tb T
    have hsplit : ∑ s ∈ S, (1 - α) ^ (max r s - min r s) =
        ∑ s ∈ S.filter (fun s ↦ r ≤ s), (1 - α) ^ (max r s - min r s) +
          ∑ s ∈ S.filter (fun s ↦ ¬ r ≤ s), (1 - α) ^ (max r s - min r s) :=
      (Finset.sum_filter_add_sum_filter_not S (fun s ↦ r ≤ s)
        (fun s ↦ (1 - α) ^ (max r s - min r s))).symm
    have hge : ∑ s ∈ S.filter (fun s ↦ r ≤ s), (1 - α) ^ (max r s - min r s) ≤ 1 / α := by
      have hinj : Set.InjOn (fun s ↦ s - r) (S.filter (fun s ↦ r ≤ s)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        dsimp only at heq
        omega
      have hsub_img :
          (S.filter (fun s ↦ r ≤ s)).image (fun s ↦ s - r) ⊆ Finset.range (T - r + 1) := by
        intro d hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_filter, Finset.mem_Ioc, S] at hs
        rw [Finset.mem_range]
        omega
      have hrew : ∑ s ∈ S.filter (fun s ↦ r ≤ s), (1 - α) ^ (max r s - min r s) =
          ∑ d ∈ (S.filter (fun s ↦ r ≤ s)).image (fun s ↦ s - r), (1 - α) ^ d := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter] at hs
        rw [max_eq_right hs.2, min_eq_left hs.2]
      have hsub : ∑ s ∈ S.filter (fun s ↦ r ≤ s), (1 - α) ^ (max r s - min r s) ≤
          ∑ d ∈ Finset.range (T - r + 1), (1 - α) ^ d :=
        hrew ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ pow_nonneg h0 _
      exact hsub.trans (sum_geom_sub_le hα_pos hα_le _)
    have hlt : ∑ s ∈ S.filter (fun s ↦ ¬ r ≤ s), (1 - α) ^ (max r s - min r s) ≤ 1 / α := by
      have hinj : Set.InjOn (fun s ↦ r - s) (S.filter (fun s ↦ ¬ r ≤ s)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
        dsimp only at heq
        omega
      have hsub_img :
          (S.filter (fun s ↦ ¬ r ≤ s)).image (fun s ↦ r - s) ⊆ Finset.range (r - Tb + 1) := by
        intro d hd
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
        simp only [Finset.mem_filter, Finset.mem_Ioc, not_le, S] at hs
        rw [Finset.mem_range]
        omega
      have hrew : ∑ s ∈ S.filter (fun s ↦ ¬ r ≤ s), (1 - α) ^ (max r s - min r s) =
          ∑ d ∈ (S.filter (fun s ↦ ¬ r ≤ s)).image (fun s ↦ r - s), (1 - α) ^ d := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, not_le] at hs
        rw [max_eq_left hs.2.le, min_eq_right hs.2.le]
      have hsub : ∑ s ∈ S.filter (fun s ↦ ¬ r ≤ s), (1 - α) ^ (max r s - min r s) ≤
          ∑ d ∈ Finset.range (r - Tb + 1), (1 - α) ^ d :=
        hrew ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ pow_nonneg h0 _
      exact hsub.trans (sum_geom_sub_le hα_pos hα_le _)
    exact (hsplit ▸ add_le_add hge hlt).trans_eq (by ring)
  have hsum : ∑ r ∈ Finset.Ioc Tb T, ∑ s ∈ Finset.Ioc Tb T, (1 - α) ^ (max r s - min r s) ≤
      ∑ _r ∈ Finset.Ioc Tb T, (2 / α) := Finset.sum_le_sum hrow
  simpa [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] using hsum

/-- Mean-square tail-averaging convergence for general `randBlockIterate` (`lemma:tail`). -/
theorem tailAverage_randBlockIterate_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun Z_seq μ) (hZ_meas : ∀ t, Measurable (Z_seq t))
    {x₀ xStar : EuclideanSpace ℝ (Fin n)} {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP_int : ∀ t i j,
      Integrable (fun ω ↦ ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1 * (Z_seq t ω).1) i j) μ)
    (hP_eq : ∀ t i j, ∫ ω, ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1 * (Z_seq t ω).1) i j ∂μ = Pbar i j)
    (hg_int : ∀ t, Integrable (fun ω ↦ ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1).toEuclideanLin
      ((Z_seq t ω).2 - (Z_seq t ω).1.toEuclideanLin xStar)) μ)
    (hg_zero : ∀ t, ∫ ω, ((Z_seq t ω).1ᵀ * M (Z_seq t ω).1).toEuclideanLin
      ((Z_seq t ω).2 - (Z_seq t ω).1.toEuclideanLin xStar) ∂μ = 0)
    (hP_psd : Pbar.PosSemidef) (hP_le : Pbar ≤ 1) (hP_pos : 0 < Pbar.minPosSingularValue)
    (hx_rng : ∀ t, ∀ᵐ ω ∂μ,
      randBlockIterate M Z_seq x₀ t ω - xStar ∈ LinearMap.range Pbar.toEuclideanLin)
    (hsq_int : ∀ t, Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2) μ)
    {B Vtilde : ℝ} (hB_nn : 0 ≤ B) (hV_nn : 0 ≤ Vtilde)
    (hbound : ∀ t, ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2 ∂μ ≤
      (1 - Pbar.minPosSingularValue) ^ t * B + Vtilde)
    {Tb T : ℕ} (hTb : Tb < T) :
    Integrable (fun ω ↦ ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2) μ ∧
    ∫ ω, ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
      (1 - Pbar.minPosSingularValue) ^ (Tb + 1) * B +
        2 / (Pbar.minPosSingularValue * ((T - Tb : ℕ) : ℝ)) * Vtilde := by
  let α := Pbar.minPosSingularValue
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hP_psd hP_le
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have h1α_le : 1 - α ≤ 1 := sub_le_self 1 hP_pos.le
  have hK_pos : (0 : ℝ) < (T - Tb : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hTb)
  let y := fun t ω ↦ randBlockIterate M Z_seq x₀ t ω - xStar
  let S := Finset.Ioc Tb T
  have hS_card : (S.card : ℝ) = ((T - Tb : ℕ) : ℝ) := by simp [S, Nat.card_Ioc]
  have hy_meas (t : ℕ) : AEStronglyMeasurable (y t) μ :=
    ((randBlockIterate_stronglyMeasurable M hM_meas Z_seq x₀ t).sub
      stronglyMeasurable_const |>.mono (sampleFiltration_le hZ_meas t)).aestronglyMeasurable
  have hdiff_eq (ω : Ω) :
      tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar =
        ((T - Tb : ℕ) : ℝ)⁻¹ • ∑ t ∈ S, y t ω := by
    rw [tailAverage_def]
    have hsum : ∑ t ∈ S, y t ω = (∑ t ∈ S, randBlockIterate M Z_seq x₀ t ω) -
        (S.card : ℝ) • xStar := by
      simp [y, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_sub, hS_card, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
  have hnorm_eq : (fun ω ↦ ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2) =
      fun ω ↦ ((T - Tb : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ r ∈ S, ∑ s ∈ S, ⟪y r ω, y s ω⟫_ℝ := by
    funext ω
    rw [hdiff_eq ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  have hpair_int (r s : ℕ) : Integrable (fun ω ↦ ⟪y r ω, y s ω⟫_ℝ) μ :=
    integrable_inner_of_memLp_two (hy_meas r) (hy_meas s) (hsq_int r) (hsq_int s)
  have hsum_int : Integrable (fun ω ↦ ∑ r ∈ S, ∑ s ∈ S, ⟪y r ω, y s ω⟫_ℝ) μ :=
    (integrable_finsetSum' S fun r _ ↦ integrable_finsetSum' S fun s _ ↦ hpair_int r s).congr
      (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])
  have hint_tail : Integrable
      (fun ω ↦ ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2) μ := by
    rw [hnorm_eq]
    exact hsum_int.const_mul _
  refine ⟨hint_tail, ?_⟩
  rw [hnorm_eq, integral_const_mul, integral_finsetSum S fun r _ ↦
    (integrable_finsetSum' S fun s _ ↦ hpair_int r s).congr
      (Eventually.of_forall fun ω ↦ by simp [Finset.sum_apply])]
  have hterm_le (r s : ℕ) (hr : r ∈ S) (hs : s ∈ S) :
      ∫ ω, ⟪y r ω, y s ω⟫_ℝ ∂μ ≤
        (1 - α) ^ (Tb + 1) * B + (1 - α) ^ (max r s - min r s) * Vtilde := by
    have haux {u v : ℕ} (huv : u ≤ v) (hv : Tb + 1 ≤ v) :
        ∫ ω, ⟪y u ω, y v ω⟫_ℝ ∂μ ≤
          (1 - α) ^ (Tb + 1) * B + (1 - α) ^ (v - u) * Vtilde := by
      have h1 := integral_inner_randBlockIterate_le hM_meas hind hZ_meas hP_int hP_eq hg_int hg_zero
        hP_psd hP_le hx_rng hsq_int huv
      have h2 : (1 - α) ^ (v - u) * ∫ ω, ‖y u ω‖ ^ 2 ∂μ ≤
          (1 - α) ^ (v - u) * ((1 - α) ^ u * B + Vtilde) :=
        mul_le_mul_of_nonneg_left (hbound u) (pow_nonneg h1α_nn _)
      have hexp : (1 - α) ^ (v - u) * ((1 - α) ^ u * B + Vtilde) =
          (1 - α) ^ v * B + (1 - α) ^ (v - u) * Vtilde := by
        rw [mul_add, ← mul_assoc, ← pow_add, Nat.sub_add_cancel huv]
      have hpow_le : (1 - α) ^ v * B ≤ (1 - α) ^ (Tb + 1) * B :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h1α_nn h1α_le hv) hB_nn
      exact h1.trans (h2.trans (hexp ▸ add_le_add_left hpow_le _))
    rcases le_total r s with hrs | hsr
    · rw [max_eq_right hrs, min_eq_left hrs]
      exact haux hrs (Finset.mem_Ioc.mp hs).1
    · rw [max_eq_left hsr, min_eq_right hsr]
      have hswap : ∫ ω, ⟪y r ω, y s ω⟫_ℝ ∂μ = ∫ ω, ⟪y s ω, y r ω⟫_ℝ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ real_inner_comm _ _)
      rw [hswap]
      exact haux hsr (Finset.mem_Ioc.mp hr).1
  have hsum_le : ∑ r ∈ S, ∫ ω, ∑ s ∈ S, ⟪y r ω, y s ω⟫_ℝ ∂μ ≤
      ∑ r ∈ S, ∑ s ∈ S, ((1 - α) ^ (Tb + 1) * B + (1 - α) ^ (max r s - min r s) * Vtilde) := by
    refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [integral_finsetSum S fun s _ ↦ hpair_int r s]
    exact Finset.sum_le_sum fun s hs ↦ hterm_le r s hr hs
  have hsplit_sum :
      ∑ r ∈ S, ∑ s ∈ S, ((1 - α) ^ (Tb + 1) * B + (1 - α) ^ (max r s - min r s) * Vtilde) =
        ((T - Tb : ℕ) : ℝ) ^ 2 * ((1 - α) ^ (Tb + 1) * B) +
          (∑ r ∈ S, ∑ s ∈ S, (1 - α) ^ (max r s - min r s)) * Vtilde := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS_card, ← Finset.sum_mul]
    ring
  have hgeom : (∑ r ∈ S, ∑ s ∈ S, (1 - α) ^ (max r s - min r s)) * Vtilde ≤
      ((T - Tb : ℕ) : ℝ) * (2 / α) * Vtilde :=
    mul_le_mul_of_nonneg_right (tailAverage_double_geom_sum_le hP_pos hα_le) hV_nn
  calc ((T - Tb : ℕ) : ℝ)⁻¹ ^ 2 * ∑ r ∈ S, ∫ ω, ∑ s ∈ S, ⟪y r ω, y s ω⟫_ℝ ∂μ
      ≤ ((T - Tb : ℕ) : ℝ)⁻¹ ^ 2 *
          (((T - Tb : ℕ) : ℝ) ^ 2 * ((1 - α) ^ (Tb + 1) * B) +
            ((T - Tb : ℕ) : ℝ) * (2 / α) * Vtilde) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans (hsplit_sum ▸ add_le_add_right hgeom _))
          (sq_nonneg _)
    _ = (1 - α) ^ (Tb + 1) * B + 2 / (α * ((T - Tb : ℕ) : ℝ)) * Vtilde := by
        field_simp [hK_pos.ne', hP_pos.ne']

/-- Square-integrability of `genIterate M A b x₀ S_seq t - xStar` for finitely supported `ρ`. -/
theorem integrable_sq_genIterate_sub {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hS_meas : ∀ t, Measurable (S_seq t)) (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ)
    (t : ℕ) :
    Integrable (fun ω ↦ ‖genIterate M A b x₀ S_seq t ω - xStar‖ ^ 2) μ := by
  let Z_seq := fun s ω ↦ genPairMap A b (S_seq s ω)
  have hZ_meas (s : ℕ) : Measurable (Z_seq s) := (measurable_genPairMap A b).comp (hS_meas s)
  have h_ae_supp (s : ℕ) : ∀ᵐ ω ∂μ, S_seq s ω ∈ ρ.support := by
    have hset : MeasurableSet (ρ.supportᶜ : Set (Matrix (Fin m) (Fin k) ℝ)) :=
      hfin.measurableSet.compl
    have hm : μ (S_seq s ⁻¹' ρ.supportᶜ) = 0 := by
      rw [← Measure.map_apply (hS_meas s) hset, (hS_law s).map_eq,
        PMF.toMeasure_apply_eq_zero_iff (hs := hset)]
      exact (disjoint_compl_right : Disjoint ρ.support ρ.supportᶜ)
    exact (ae_iff (p := fun ω : Ω ↦ S_seq s ω ∈ ρ.support)).mpr hm
  have h_ae_all : ∀ᵐ ω ∂μ, ∀ s, S_seq s ω ∈ ρ.support := ae_all_iff.mpr h_ae_supp
  have hex_bd (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ω, (∀ j < s, S_seq j ω ∈ ρ.support) →
        ‖genIterate M A b x₀ S_seq s ω‖ ≤ C := by
    induction s with
    | zero => exact ⟨‖x₀‖, norm_nonneg _, fun _ _ ↦ by rw [genIterate_zero]⟩
    | succ s ih =>
      obtain ⟨Cs, hCs_nn, hCs⟩ := ih
      let stepVec (S : Matrix (Fin m) (Fin k) ℝ) : EuclideanSpace ℝ (Fin n) :=
        ((Sᵀ * A)ᵀ * M (Sᵀ * A)).toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ b.ofLp))
      let stepOp (S : Matrix (Fin m) (Fin k) ℝ) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ((Sᵀ * A)ᵀ * M (Sᵀ * A) * (Sᵀ * A)).toEuclideanLin.toContinuousLinearMap
      have hne : hfin.toFinset.Nonempty := by simp
      let D₁ := hfin.toFinset.sup' hne fun S ↦ ‖stepVec S‖
      let D₂ := hfin.toFinset.sup' hne fun S ↦ ‖stepOp S‖
      refine ⟨Cs + D₁ + D₂ * Cs, by
        obtain ⟨S₀, hS₀⟩ := ρ.support_nonempty
        have hS₀' : S₀ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hS₀
        have h1 : 0 ≤ D₁ :=
          (norm_nonneg _).trans (Finset.le_sup' (fun S ↦ ‖stepVec S‖) hS₀')
        have h2 : 0 ≤ D₂ :=
          (norm_nonneg _).trans (Finset.le_sup' (fun S ↦ ‖stepOp S‖) hS₀')
        positivity, fun ω hω ↦ ?_⟩
      have hx_s : ‖genIterate M A b x₀ S_seq s ω‖ ≤ Cs :=
        hCs ω fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)
      have hS_mem : S_seq s ω ∈ hfin.toFinset := hfin.mem_toFinset.mpr (hω s (Nat.lt_succ_self s))
      have hsplit : genIterate M A b x₀ S_seq (s + 1) ω =
          genIterate M A b x₀ S_seq s ω + stepVec (S_seq s ω) -
            stepOp (S_seq s ω) (genIterate M A b x₀ S_seq s ω) := by
        rw [genIterate_succ]
        apply WithLp.ofLp_injective 2
        simp [stepVec, stepOp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_sub,
          Matrix.mulVec_mulVec]
        abel
      have h1 : ‖stepVec (S_seq s ω)‖ ≤ D₁ :=
        Finset.le_sup' (fun S ↦ ‖stepVec S‖) hS_mem
      have h2 : ‖stepOp (S_seq s ω) (genIterate M A b x₀ S_seq s ω)‖ ≤ D₂ * Cs :=
        ((stepOp (S_seq s ω)).le_opNorm _).trans
          (mul_le_mul (Finset.le_sup' (fun S ↦ ‖stepOp S‖) hS_mem) hx_s (norm_nonneg _)
            ((norm_nonneg _).trans (Finset.le_sup' (fun S ↦ ‖stepOp S‖) hS_mem)))
      rw [hsplit]
      calc ‖genIterate M A b x₀ S_seq s ω + stepVec (S_seq s ω) -
              stepOp (S_seq s ω) (genIterate M A b x₀ S_seq s ω)‖
          ≤ ‖genIterate M A b x₀ S_seq s ω + stepVec (S_seq s ω)‖ +
              ‖stepOp (S_seq s ω) (genIterate M A b x₀ S_seq s ω)‖ := norm_sub_le _ _
        _ ≤ ‖genIterate M A b x₀ S_seq s ω‖ + ‖stepVec (S_seq s ω)‖ + D₂ * Cs :=
            add_le_add (norm_add_le _ _) h2
        _ ≤ Cs + D₁ + D₂ * Cs := add_le_add_left (add_le_add hx_s h1) (D₂ * Cs)
  obtain ⟨Ct, hCt_nn, hCt⟩ := hex_bd t
  have hgen_eq : genIterate M A b x₀ S_seq = randBlockIterate M Z_seq x₀ := by
    simp only [genIterate_def, Z_seq, genPairMap_apply]
  let f : Ω → ℝ := fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2
  have hmeas : AEStronglyMeasurable f μ := by
    have hxt := (randBlockIterate_stronglyMeasurable M hM_meas Z_seq x₀ t).mono
      (sampleFiltration_le hZ_meas t)
    exact ((hxt.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable
  have hdom : Integrable (fun _ : Ω ↦ (Ct + ‖xStar‖) ^ 2) μ := integrable_const _
  have hbd : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖(Ct + ‖xStar‖) ^ 2‖ := by
    filter_upwards [h_ae_all] with ω hω
    have hnorm : ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ≤ Ct + ‖xStar‖ := by
      have h' : ‖genIterate M A b x₀ S_seq t ω - xStar‖ ≤ Ct + ‖xStar‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (hCt ω fun j _ ↦ hω j) ‖xStar‖)
      rwa [hgen_eq] at h'
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hgen_eq]
  exact Integrable.mono hdom hmeas hbd

/-- Tail-averaging convergence for `alg:gen` (`lemma:tail`). -/
theorem tailAverage_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {m n k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)} (hfin : ρ.support.Finite)
    (hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hrange : LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin)
    (hPle : expectedProjMatrix M A ρ ≤ 1)
    {S_seq : ℕ → Ω → Matrix (Fin m) (Fin k) ℝ}
    (hind : iIndepFun S_seq μ) (hS_meas : ∀ t, Measurable (S_seq t))
    (hS_law : ∀ t, HasLaw (S_seq t) ρ.toMeasure μ)
    {B Vtilde : ℝ} (hB_nn : 0 ≤ B) (hV_nn : 0 ≤ Vtilde)
    (hbound : ∀ t, ∫ ω, ‖genIterate M A b x₀ S_seq t ω -
        weightedLSSol A b (expectedWeightMatrix M A ρ)‖ ^ 2 ∂μ ≤
      (1 - (expectedProjMatrix M A ρ).minPosSingularValue) ^ t * B + Vtilde)
    {Tb T : ℕ} (hTb : Tb < T) :
    ∫ ω, ‖tailAverage (genIterate M A b x₀ S_seq) Tb T ω -
        weightedLSSol A b (expectedWeightMatrix M A ρ)‖ ^ 2 ∂μ ≤
      (1 - (expectedProjMatrix M A ρ).minPosSingularValue) ^ (Tb + 1) * B +
        2 / ((expectedProjMatrix M A ρ).minPosSingularValue * ((T - Tb : ℕ) : ℝ)) * Vtilde := by
  let Pbar := expectedProjMatrix M A ρ
  let Wbar := expectedWeightMatrix M A ρ
  let xRho := weightedLSSol A b Wbar
  by_cases hP_zero : Pbar = 0
  · dsimp only [Pbar, Wbar, xRho] at hP_zero ⊢
    have hA_bot : LinearMap.range Aᵀ.toEuclideanLin = ⊥ := by
      rw [← hrange, hP_zero]
      ext x; simp
    have hxRho0 : weightedLSSol A b (expectedWeightMatrix M A ρ) = 0 := by
      simpa [hA_bot] using weightedLSSol_mem_range_transpose A b (expectedWeightMatrix M A ρ)
    have hxt0 (t : ℕ) (ω : Ω) : genIterate M A b x₀ S_seq t ω = 0 := by
      simpa [hA_bot] using genIterate_mem_range_transpose M A b hx₀ S_seq t ω
    have htail0 (ω : Ω) :
        tailAverage (genIterate M A b x₀ S_seq) Tb T ω -
          weightedLSSol A b (expectedWeightMatrix M A ρ) = 0 := by
      simp [tailAverage_def, hxt0, hxRho0]
    simp [htail0, hP_zero, hB_nn]
  · have hP_pos : 0 < Pbar.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hP_zero
    have hP_psd : Pbar.PosSemidef := posSemidef_expectedProjMatrix hfin hM_psd
    let Z_seq := fun s ω ↦ genPairMap A b (S_seq s ω)
    have hgen_eq : genIterate M A b x₀ S_seq = randBlockIterate M Z_seq x₀ := by
      simp only [genIterate_def, Z_seq, genPairMap_apply]
    have hindZ : iIndepFun Z_seq μ :=
      hind.comp (fun _ ↦ genPairMap A b) (fun _ ↦ measurable_genPairMap A b)
    have hZ_meas (t : ℕ) : Measurable (Z_seq t) :=
      (measurable_genPairMap A b).comp (hS_meas t)
    obtain ⟨hP_int, hP_eq, hg_int, hg_zero⟩ :=
      genIterate_moments_of_support_finite hM_meas A b hfin hM_psd hS_meas hS_law
    have hx_rng (t : ℕ) : ∀ᵐ ω ∂μ,
        randBlockIterate M Z_seq x₀ t ω - xRho ∈ LinearMap.range Pbar.toEuclideanLin :=
      Eventually.of_forall fun ω ↦ by
        rw [hrange, ← hgen_eq]
        exact Submodule.sub_mem _ (genIterate_mem_range_transpose M A b hx₀ S_seq t ω)
          (weightedLSSol_mem_range_transpose A b Wbar)
    have hsq_int (t : ℕ) : Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xRho‖ ^ 2) μ := by
      rw [← hgen_eq]
      exact integrable_sq_genIterate_sub hM_meas A b hfin x₀ xRho hS_meas hS_law t
    have hbound' (t : ℕ) : ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xRho‖ ^ 2 ∂μ ≤
        (1 - Pbar.minPosSingularValue) ^ t * B + Vtilde := by
      rw [← hgen_eq]
      exact hbound t
    rw [hgen_eq]
    exact (tailAverage_randBlockIterate_norm_sq_expect_le hM_meas hindZ hZ_meas hP_int hP_eq
      hg_int hg_zero hP_psd hPle hP_pos hx_rng hsq_int hB_nn hV_nn hbound' hTb).2

end TailAveraging

/-! ### 2. Intended-domain `3 × 2` non-vacuity check -/

section Witness

/-- Concrete `3 × 2` overdetermined full-column-rank matrix for the non-vacuity witness. -/
def witnessMatThreeTwo : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1
    | 1, 0 => 1 | 1, 1 => 1
    | 2, 0 => 1 | 2, 1 => -1

private lemma isUnit_rowSubmatrix_witnessMatThreeTwo (s : Finset (Fin 3)) (hs : s.card = 2) :
    IsUnit (witnessMatThreeTwo.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding) := by
  let ι := s.orderEmbOfFin hs
  have h01 : ι 0 < ι 1 := ι.strictMono (by decide : (0 : Fin 2) < 1)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [Matrix.rowSubmatrix_apply, RelEmbedding.coe_toEmbedding, witnessMatThreeTwo,
    Matrix.of_apply]
  have h3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp
  rcases h3 (ι 0) with h0 | h0 | h0 <;> rcases h3 (ι 1) with h1 | h1 | h1
  all_goals
    rw [h0, h1] at h01
    first
    | exact absurd h01 (by decide)
    | (rw [h0, h1]; norm_num)

private lemma posDef_mul_transpose_of_isUnit {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ}
    (hX : IsUnit X) : (X * Xᵀ).PosDef := by
  have hXt : IsUnit Xᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hX)
  have hsymm : (X * Xᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose X).isHermitian
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v hv ↦ ?_⟩
  have hXtv : Xᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have hmul : Xᵀ⁻¹ *ᵥ (Xᵀ *ᵥ v) = Xᵀ⁻¹ *ᵥ 0 := congrArg (Xᵀ⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hXt),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  have hdot : star v ⬝ᵥ ((X * Xᵀ) *ᵥ v) = (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v X (Xᵀ *ᵥ v),
      ← Matrix.mulVec_transpose]
  rw [hdot]
  exact Matrix.dotProduct_self_star_pos_iff.mpr hXtv

/-- Concrete `3 × 2` intended-domain non-vacuity witness for the generalized framework
(`k = 2`, `M(X) = (X * Xᵀ).pinv`, uniform subset sampling `U(3, 2)`): `W̄ ≻ 0`, `P̄ ≤ 1`,
`range(P̄) = range(Aᵀ)`, `0 < σ_min⁺(P̄)`, and `x^{(ρ)} ∈ range(Aᵀ)`. -/
theorem generalizedFramework_witness_three_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ := witnessMatThreeTwo
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
      match i with | 0 => 0 | 1 => 2 | 2 => 0
    let M : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun X ↦ (X * Xᵀ).pinv
    let ρ : PMF (Matrix (Fin 3) (Fin 2) ℝ) := Matrix.uniformSubsetSketchPMF 3 2 (by decide)
    (expectedWeightMatrix M A ρ).PosDef ∧
      expectedProjMatrix M A ρ ≤ 1 ∧
      LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin =
        LinearMap.range Aᵀ.toEuclideanLin ∧
      0 < (expectedProjMatrix M A ρ).minPosSingularValue ∧
      weightedLSSol A b (expectedWeightMatrix M A ρ) ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  intro A b M ρ
  have hfin : ρ.support.Finite := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
  have hsupp_props (S : Matrix (Fin 3) (Fin 2) ℝ) (hS : S ∈ ρ.support) :
      IsUnit (Sᵀ * A) ∧ (M (Sᵀ * A)).PosDef ∧ genProjMatrix M A S = 1 := by
    obtain ⟨s, hs, rfl⟩ := (Matrix.mem_support_uniformSubsetSketchPMF_iff (by decide) S).mp hS
    dsimp only [A]
    let S₀ := Matrix.colSelectMatrix (Fin 3) (s.orderEmbOfFin hs).toEmbedding
    have hSA : S₀ᵀ * witnessMatThreeTwo =
        witnessMatThreeTwo.rowSubmatrix (s.orderEmbOfFin hs).toEmbedding :=
      Matrix.transpose_colSelectMatrix_mul witnessMatThreeTwo _
    have hX : IsUnit (S₀ᵀ * witnessMatThreeTwo) := by
      rw [hSA]; exact isUnit_rowSubmatrix_witnessMatThreeTwo s hs
    have hXXt_pd : ((S₀ᵀ * witnessMatThreeTwo) * (S₀ᵀ * witnessMatThreeTwo)ᵀ).PosDef :=
      posDef_mul_transpose_of_isUnit hX
    have hM_eq : M (S₀ᵀ * witnessMatThreeTwo) =
        ((S₀ᵀ * witnessMatThreeTwo) * (S₀ᵀ * witnessMatThreeTwo)ᵀ)⁻¹ :=
      hXXt_pd.isUnit.pinv_eq_inv
    have hM_pd : (M (S₀ᵀ * witnessMatThreeTwo)).PosDef := hM_eq ▸ hXXt_pd.inv
    have hXt : IsUnit (S₀ᵀ * witnessMatThreeTwo)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hX)
    have hP : genProjMatrix M witnessMatThreeTwo S₀ = 1 := by
      rw [genProjMatrix_def, hM_eq, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc ((S₀ᵀ * witnessMatThreeTwo)ᵀ),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXt), Matrix.one_mul,
        Matrix.mul_assoc ((S₀ᵀ * witnessMatThreeTwo)⁻¹),
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)]
    exact ⟨hX, hM_pd, hP⟩
  have hsum_one : ∑ S ∈ hfin.toFinset, (ρ S).toReal = 1 := by
    have h1 := PMF.integral_toMeasure_eq_sum_of_support_finite hfin (fun _ ↦ (1 : ℝ))
    simpa using h1.symm
  have hPbar : expectedProjMatrix M A ρ = 1 := by
    rw [expectedProjMatrix_eq_sum M A hfin]
    have hcongr : ∑ S ∈ hfin.toFinset, (ρ S).toReal • genProjMatrix M A S =
        ∑ S ∈ hfin.toFinset, (ρ S).toReal • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [(hsupp_props S (hfin.mem_toFinset.mp hS)).2.2]
    rw [hcongr, ← Finset.sum_smul, hsum_one, one_smul]
  have hWbar : (expectedWeightMatrix M A ρ).PosDef := by
    have hne : hfin.toFinset.attach.Nonempty := by
      rcases ρ.support_nonempty with ⟨S₀, hS₀⟩
      exact ⟨⟨S₀, hfin.mem_toFinset.mpr hS₀⟩, Finset.mem_attach _ _⟩
    let c : ℝ := hfin.toFinset.attach.inf' hne fun S ↦
      (hsupp_props S.1 (hfin.mem_toFinset.mp S.2)).2.1.isHermitian.isSymm.minEigenvalue
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro S _
      exact (hsupp_props S.1 (hfin.mem_toFinset.mp S.2)).2.1.isSymm_minEigenvalue_pos
    have hlo : (c * ((2 : ℝ) / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
        expectedWeightMatrix M A ρ := by
      have hsc : (c * ((2 : ℝ) / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
          c • (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [smul_smul]; norm_num
      rw [hsc, ← Matrix.weighted_sum_uniformSubsetSketchPMF 3 2 (by decide) (by decide),
        expectedWeightMatrix_eq_sum M A hfin, Finset.smul_sum]
      refine Finset.sum_le_sum fun S hS ↦ ?_
      rw [smul_comm]
      refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hcS :
          c ≤ (hsupp_props S (hfin.mem_toFinset.mp hS)).2.1.isHermitian.isSymm.minEigenvalue :=
        Finset.inf'_le _ (Finset.mem_attach _ ⟨S, hS⟩)
      have hMle : c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M (Sᵀ * A) :=
        (smul_le_smul_of_nonneg_right hcS Matrix.PosSemidef.one.nonneg).trans
          ((le_minEigenvalue_iff_smul_one_le
            (hsupp_props S (hfin.mem_toFinset.mp hS)).2.1.isHermitian.isSymm).mp le_rfl)
      have hS_eq : S * (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Sᵀ = c • (S * Sᵀ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [genWeightMatrix_def, ← hS_eq]
      have hMle' := Matrix.le_iff.mp hMle
      rw [Matrix.le_iff]
      simpa only [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hMle'.mul_mul_conjTranspose_same S
    have hdiag_pd : ((c * ((2 : ℝ) / 3)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by positivity)
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨(posSemidef_expectedWeightMatrix hfin fun S hS ↦
          (hsupp_props S hS).2.1.posSemidef).isHermitian,
       fun v hv ↦ lt_of_lt_of_le
         ((Matrix.posDef_iff_dotProduct_mulVec.mp hdiag_pd).2 hv) ?_⟩
    have hnn := (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg v
    simpa [star_trivial, Matrix.sub_mulVec, dotProduct_sub] using hnn
  refine ⟨hWbar, by simp [hPbar], ?_, ?_, weightedLSSol_mem_range_transpose A b _⟩
  · rw [hPbar]
    have hmem (y : EuclideanSpace ℝ (Fin 2)) : y ∈ LinearMap.range Aᵀ.toEuclideanLin := by
      obtain ⟨S₀, hS₀⟩ := ρ.support_nonempty
      obtain ⟨hX₀, _, _⟩ := hsupp_props S₀ hS₀
      have hXt₀ : IsUnit (S₀ᵀ * A)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hX₀)
      refine ⟨(S₀ * (S₀ᵀ * A)ᵀ⁻¹).toEuclideanLin y, ?_⟩
      have hmul : Aᵀ * (S₀ * (S₀ᵀ * A)ᵀ⁻¹) = 1 := by
        have htr : Aᵀ * S₀ = (S₀ᵀ * A)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [← Matrix.mul_assoc Aᵀ S₀, htr,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXt₀)]
      calc Aᵀ.toEuclideanLin ((S₀ * (S₀ᵀ * A)ᵀ⁻¹).toEuclideanLin y)
          = (Aᵀ * (S₀ * (S₀ᵀ * A)ᵀ⁻¹)).toEuclideanLin y := by
              simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        _ = y := by rw [hmul]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    refine le_antisymm ?_ ?_
    · intro y _
      exact hmem y
    · rintro _ ⟨y, rfl⟩
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  · rw [hPbar]
    exact Matrix.minPosSingularValue_pos_iff.mpr one_ne_zero

end Witness

end Papers.arxiv_2502_00882
