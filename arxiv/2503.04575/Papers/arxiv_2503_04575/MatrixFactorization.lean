module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "On Approximate
   Representation of Fractional Brownian Motion", arXiv:2503.04575,
   https://arxiv.org/abs/2503.04575, DOI: https://doi.org/10.1007/s11009-025-10219-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04575.SpectralMatrices

import PaperLib.Analysis.RadonTransform.AbelFunkInversion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Infinite Spectral Matrix Product Factorizations

Formalization under standard Lean axioms of the zero-order Kronecker-delta reductions and the
convergent infinite four-matrix product factorizations of `K^H` from Konstantin A. Rybakov,
*On Approximate Representation of Fractional Brownian Motion* (`arXiv:2503.04575v3`,
`Rybakov_arXiv_v3.tex`).

## Main declarations

- **Zero-order Kronecker-delta identities**: `mulPowerMatrix_zero_alpha`, `rlFracMatrix_zero_beta`.
- **Inner-product representations & infinite matrix factorization of `K^H`**:
  `memLp_mulPower_hatLegendrePoly`, `mulPowerBasisLp`, `coeFn_mulPowerBasisLp`,
  `inner_hatLegendreHilbertBasis_mulPowerBasisLp`, `hasSum_mulPowerMatrix_mul_inner`,
  `summable_mulPowerMatrix_mul_inner`, `tsum_mulPowerMatrix_mul_inner`,
  `memLp_rlFracIntegral_hatLegendrePoly`, `rlFracBasisLp`, `coeFn_rlFracBasisLp`,
  `inner_hatLegendreHilbertBasis_rlFracBasisLp`, `hasSum_rlFracMatrix_mul_inner`,
  `summable_rlFracMatrix_mul_inner`, `tsum_rlFracMatrix_mul_inner`,
  `summable_rlFracMatrix_mul_mulPowerMatrix`, `summable_tsum_prod_lt_half_mid`,
  `summable_tsum_prod_lt_half_outer`, `summable_tsum_prod_gt_half_mid`,
  `summable_tsum_prod_gt_half_outer`, `fbmKernelMatrix_eq_tsum_prod_lt_half`,
  `fbmKernelMatrix_eq_tsum_prod_gt_half`.

## Source correspondence

Read against `Rybakov_arXiv_v3.tex` (`arXiv:2503.04575v3`):
Section 3 (Eq. (10), lines 182–190); Section 5 (Kronecker-delta reductions
`A^0 = I` and `P^0 = I`, line 564).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_04575

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Nat NNReal Topology

/-! ### 1. Zero-Order Kronecker-Delta Identities -/

section ZeroOrderIdentities

/-- Zero-order power multiplication matrix `A_{ij}^0 = δ_{ij}` (Section 5, line 564). -/
theorem mulPowerMatrix_zero_alpha {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    mulPowerMatrix 0 T i j = if i = j then 1 else 0 :=
  mulPowerMatrix_zero hT i j

/-- Zero-order Riemann–Liouville matrix `P_{ij}^0 = δ_{ij}` (Section 5, line 564). -/
theorem rlFracMatrix_zero_beta {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    rlFracMatrix 0 T i j = if i = j then 1 else 0 :=
  rlFracMatrix_zero hT i j

end ZeroOrderIdentities

/-! ### 2. Inner-Product Representations and Infinite Matrix Factorization of `K^H` -/

section InfiniteMatrixFactorization

private lemma gamma_nat_add_one (k : ℕ) : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := by
  induction k with
  | zero => simp [Real.Gamma_one]
  | succ k ih =>
    rw [Nat.cast_add_one, Real.Gamma_add_one (by positivity), ih]
    push_cast [Nat.factorial_succ]; ring

private lemma rlFracIntegral_hatLegendrePoly_nonneg {β T t : ℝ} (hβ : 0 < β) (ht : 0 ≤ t)
    (j : ℕ) :
    rlFracIntegral β (hatLegendrePoly T j) t =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma (β + (k : ℝ) + 1))) *
          t ^ (β + (k : ℝ)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def, Set.Ioo_self,
      Measure.restrict_empty, integral_zero_measure]
    have hsum : ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k * (k ! : ℝ) / (T ^ k * Real.Gamma (β + (k : ℝ) + 1))) *
          (0 : ℝ) ^ (β + (k : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), mul_zero]
    rw [hsum, mul_zero]
  · rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    have hcongr : (∫ τ in Set.Ioo 0 t, ((t - τ) ^ (β - 1) / Real.Gamma β) • hatLegendrePoly T j τ) =
        Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ τ in Set.Ioo 0 t,
          ∑ k ∈ Finset.range (j + 1), (hatLegendreCoeff j k / T ^ k) *
            (((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [hatLegendrePoly_def]; simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : ∀ k ∈ Finset.range (j + 1),
        IntegrableOn (fun τ : ℝ ↦ (hatLegendreCoeff j k / T ^ k) *
          (((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k))) (Set.Ioo 0 t) := fun k _ ↦
      ((continuous_pow k).continuousOn.riemannLiouvilleIntegrable hβ).const_mul _
    rw [hcongr, integral_finsetSum _ hint]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hfun : (fun τ : ℝ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ k)) =
        fun τ : ℝ ↦ ((t - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ (k : ℝ)) := by
      ext τ; rw [Real.rpow_natCast]
    rw [hfun, ← MeasureTheory.riemannLiouvilleIntegral_def, ← rlFracIntegral_def,
      rlFracIntegral_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ ht_pos,
      gamma_nat_add_one k, show (k : ℝ) + β + 1 = β + (k : ℝ) + 1 by ring,
      show (k : ℝ) + β = β + (k : ℝ) by ring]
    ring

private lemma continuous_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    have hadd : Continuous (fun t : ℝ ↦ (∑ k ∈ Finset.range n, f k t) + f n t) := ih.add (hf n)
    simpa only [Finset.sum_range_succ] using hadd

private lemma continuousOn_rlFracIntegral_hatLegendrePoly {β : ℝ} (hβ : 0 < β) (T : ℝ) (j : ℕ) :
    ContinuousOn (rlFracIntegral β (hatLegendrePoly T j)) (Set.Ici 0) :=
  (continuous_const.mul (continuous_sum_range fun k ↦ continuous_const.mul
    (Real.continuous_rpow_const (by linarith [Nat.cast_nonneg (α := ℝ) k])))).continuousOn.congr
    fun t ht ↦ rlFracIntegral_hatLegendrePoly_nonneg hβ ht j

private lemma memLp_of_continuousOn_Icc {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    MemLp f 2 (volume.restrict (Set.Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht)

/-- For `-1 / 2 < α` and `0 ≤ T`, `t ↦ t ^ α * hatLegendrePoly T i t` belongs to `L²([0, T])`. -/
theorem memLp_mulPower_hatLegendrePoly {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 ≤ T) (i : ℕ) :
    MemLp (fun t : ℝ ↦ t ^ α * hatLegendrePoly T i t) 2 (volume.restrict (Set.Icc 0 T)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α * hatLegendrePoly T i t)
      (volume.restrict (Set.Icc 0 T)) :=
    ((measurable_id.pow_const α).mul (measurable_hatLegendrePoly T i)).aestronglyMeasurable
  refine ((memLp_rpow_Icc hα hT).const_mul (max C 0)).mono hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
  have hi : |hatLegendrePoly T i t| ≤ max C 0 :=
    (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- The `L²([0, T])` class of `t ↦ t ^ α * hatLegendrePoly T i t` for `-1 / 2 < α` and `0 < T`. -/
@[expose] def mulPowerBasisLp (α T : ℝ) (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_mulPower_hatLegendrePoly hα hT.le i).toLp (fun t : ℝ ↦ t ^ α * hatLegendrePoly T i t)

/-- Definitional formula for `mulPowerBasisLp`. -/
theorem mulPowerBasisLp_def (α T : ℝ) (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ) :
    mulPowerBasisLp α T hα hT i =
      (memLp_mulPower_hatLegendrePoly hα hT.le i).toLp
        (fun t : ℝ ↦ t ^ α * hatLegendrePoly T i t) := rfl

/-- Almost-everywhere representative of `mulPowerBasisLp`. -/
theorem coeFn_mulPowerBasisLp (α T : ℝ) (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ) :
    ⇑(mulPowerBasisLp α T hα hT i) =ᵐ[volume.restrict (Set.Icc 0 T)]
      fun t : ℝ ↦ t ^ α * hatLegendrePoly T i t :=
  (memLp_mulPower_hatLegendrePoly hα hT.le i).coeFn_toLp

/-- Inner-product representation `⟪P̂_i, t^α P̂_j⟫ = A_{ij}^α` on `hatLegendreHilbertBasis T hT`. -/
theorem inner_hatLegendreHilbertBasis_mulPowerBasisLp {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T)
    (i j : ℕ) :
    inner ℝ (hatLegendreHilbertBasis T hT i) (mulPowerBasisLp α T hα hT j) =
      mulPowerMatrix α T i j := by
  rw [← HilbertBasis.repr_apply_apply, hatLegendreHilbertBasis_repr_eq_integral hT,
    mulPowerMatrix_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulPowerBasisLp α T hα hT j] with t ht
  rw [ht, mul_comm]

/-- Parseval series identity for `mulPowerMatrix α T`:
`∑' k, A_{ik}^α ⟪P̂_k, g⟫ = ∫_0^T P̂(i, t) t^α g(t) dt`. -/
theorem hasSum_mulPowerMatrix_mul_inner {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    HasSum (fun k : ℕ ↦ mulPowerMatrix α T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g)
      (∫ t in Set.Icc 0 T, hatLegendrePoly T i t * (t ^ α * g t)) := by
  have hsum := (hatLegendreHilbertBasis T hT).hasSum_inner_mul_inner
    (mulPowerBasisLp α T hα hT i) g
  have hterm : (fun k : ℕ ↦
      inner ℝ (mulPowerBasisLp α T hα hT i) (hatLegendreHilbertBasis T hT k) *
        inner ℝ (hatLegendreHilbertBasis T hT k) g) =
      fun k : ℕ ↦ mulPowerMatrix α T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g := by
    ext k
    rw [real_inner_comm, inner_hatLegendreHilbertBasis_mulPowerBasisLp hα hT k i,
      mulPowerMatrix_symm α T k i]
  have hval : inner ℝ (mulPowerBasisLp α T hα hT i) g =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * (t ^ α * g t) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulPowerBasisLp α T hα hT i] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht]; ring
  rwa [hterm, hval] at hsum

/-- Summability of `k ↦ A_{ik}^α ⟪P̂_k, g⟫` for `-1 / 2 < α` and `0 < T`. -/
theorem summable_mulPowerMatrix_mul_inner {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    Summable (fun k : ℕ ↦ mulPowerMatrix α T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g) :=
  (hasSum_mulPowerMatrix_mul_inner hα hT i g).summable

/-- `tsum` form of `hasSum_mulPowerMatrix_mul_inner`. -/
theorem tsum_mulPowerMatrix_mul_inner {α T : ℝ} (hα : -1 / 2 < α) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    ∑' k : ℕ, mulPowerMatrix α T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * (t ^ α * g t) :=
  (hasSum_mulPowerMatrix_mul_inner hα hT i g).tsum_eq

/-- For `0 < β` and `0 < T`, `rlFracIntegral β (hatLegendrePoly T j)` belongs to `L²([0, T])`. -/
theorem memLp_rlFracIntegral_hatLegendrePoly {β T : ℝ} (hβ : 0 < β) (_hT : 0 < T) (j : ℕ) :
    MemLp (rlFracIntegral β (hatLegendrePoly T j)) 2 (volume.restrict (Set.Icc 0 T)) :=
  memLp_of_continuousOn_Icc
    ((continuousOn_rlFracIntegral_hatLegendrePoly hβ T j).mono Set.Icc_subset_Ici_self)

/-- The `L²([0, T])` class of `rlFracIntegral β (hatLegendrePoly T j)` for `0 < β` and `0 < T`. -/
@[expose] def rlFracBasisLp (β T : ℝ) (hβ : 0 < β) (hT : 0 < T) (j : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Icc 0 T)) :=
  (memLp_rlFracIntegral_hatLegendrePoly hβ hT j).toLp (rlFracIntegral β (hatLegendrePoly T j))

/-- Definitional formula for `rlFracBasisLp`. -/
theorem rlFracBasisLp_def (β T : ℝ) (hβ : 0 < β) (hT : 0 < T) (j : ℕ) :
    rlFracBasisLp β T hβ hT j =
      (memLp_rlFracIntegral_hatLegendrePoly hβ hT j).toLp
        (rlFracIntegral β (hatLegendrePoly T j)) := rfl

/-- Almost-everywhere representative of `rlFracBasisLp`. -/
theorem coeFn_rlFracBasisLp (β T : ℝ) (hβ : 0 < β) (hT : 0 < T) (j : ℕ) :
    ⇑(rlFracBasisLp β T hβ hT j) =ᵐ[volume.restrict (Set.Icc 0 T)]
      rlFracIntegral β (hatLegendrePoly T j) :=
  (memLp_rlFracIntegral_hatLegendrePoly hβ hT j).coeFn_toLp

/-- Inner-product representation `⟪P̂_i, 𝒥_{0+}^β P̂_j⟫ = P_{ij}^{-β}` on
`hatLegendreHilbertBasis T hT`. -/
theorem inner_hatLegendreHilbertBasis_rlFracBasisLp {β T : ℝ} (hβ : 0 < β) (hT : 0 < T)
    (i j : ℕ) :
    inner ℝ (hatLegendreHilbertBasis T hT i) (rlFracBasisLp β T hβ hT j) =
      rlFracMatrix β T i j := by
  rw [← HilbertBasis.repr_apply_apply, hatLegendreHilbertBasis_repr_eq_integral hT,
    rlFracMatrix_eq_integral_rlFracIntegral hβ]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rlFracBasisLp β T hβ hT j] with t ht
  rw [ht, mul_comm]

private lemma integral_Ioo_comp_sub_left' {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    ∫ x in Set.Ioo 0 T, f (T - x) = ∫ y in Set.Ioo 0 T, f y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_comp_sub_left f T, sub_zero, sub_self,
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]

private lemma integrable_rlKernel_refl_prod {β T : ℝ} (hβ : 0 < β) (_hT : 0 < T) (i : ℕ)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioo 0 T)) :
    Integrable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then
        (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) * hatLegendrePoly T i p.2 * h p.1 else 0)
      ((volume.restrict (Set.Ioo 0 T)).prod (volume.restrict (Set.Ioo 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨Mi, hMi⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (continuous_hatLegendrePoly T i).continuousOn
  let M : ℝ := (Real.Gamma β)⁻¹ * max Mi 0
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hM_nn : 0 ≤ M := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then
    (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) * hatLegendrePoly T i p.2 * h p.1 else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    (((measurable_const.mul ((measurable_fst.sub measurable_snd).pow_const (β - 1))).mul
      ((continuous_hatLegendrePoly T i).measurable.comp measurable_snd)).aestronglyMeasurable.mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hsub_int (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (β - 1)) (Set.Ioo 0 t) := by
    have h0 : IntervalIntegrable (fun v : ℝ ↦ v ^ (β - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp
      (by simpa [sub_self] using (h0.comp_sub_left t).symm)
  have hpt_le {t τ : ℝ} (ht : t ∈ Set.Ioo 0 T) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hτt : τ < t) :
      ‖(Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * hatLegendrePoly T i τ * h t‖ ≤
        M * |h t| * (t - τ) ^ (β - 1) := by
    have hpow : 0 ≤ (t - τ) ^ (β - 1) := Real.rpow_nonneg (sub_nonneg.mpr hτt.le) _
    have h2 : |hatLegendrePoly T i τ| ≤ max Mi 0 :=
      (Real.norm_eq_abs _ ▸ hMi τ ⟨hτ0, hτT⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hG),
      abs_of_nonneg hpow]
    calc (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * |hatLegendrePoly T i τ| * |h t|
        ≤ (Real.Gamma β)⁻¹ * (t - τ) ^ (β - 1) * max Mi 0 * |h t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _)
      _ = M * |h t| * (t - τ) ^ (β - 1) := by dsimp [M]; ring
  have hslice_meas (t : ℝ) : AEStronglyMeasurable (fun τ : ℝ ↦ F (t, τ)) μ := by
    dsimp only [F]
    exact (Measurable.ite measurableSet_Iio
      (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const (β - 1))).mul
        (continuous_hatLegendrePoly T i).measurable).mul measurable_const)
      measurable_const).aestronglyMeasurable
  rw [integrable_prod_iff hF_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdom : IntegrableOn (fun τ : ℝ ↦ if τ < t then
        M * |h t| * (t - τ) ^ (β - 1) else 0) (Set.Ioo 0 T) :=
      (IntegrableOn.integrable_indicator ((hsub_int t ht).const_mul (M * |h t|))
        measurableSet_Ioo).integrableOn.congr_fun
        (fun τ hτ ↦ by
          by_cases hτt : τ < t
          · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]; simp [hτt]
          · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]; simp [hτt])
        measurableSet_Ioo
    refine hdom.mono' (hslice_meas t) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    dsimp only [F]; split_ifs with hτt
    · exact hpt_le ht hτ.1.le hτ.2.le hτt
    · simp
  · have houter : IntegrableOn (fun t : ℝ ↦ M * (T ^ β / β) * |h t|) (Set.Ioo 0 T) := by
      simpa [IntegrableOn, Real.norm_eq_abs, mul_assoc] using hh.norm.const_mul (M * (T ^ β / β))
    refine houter.mono' hF_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub : Set.Ioo 0 t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right ht.2.le
    have hdom_t : IntegrableOn (fun τ : ℝ ↦ M * |h t| * (t - τ) ^ (β - 1)) (Set.Ioo 0 t) :=
      (hsub_int t ht).const_mul (M * |h t|)
    have hind : (∫ τ in Set.Ioo 0 T, ‖F (t, τ)‖) =
        ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator (fun τ ↦ ‖F (t, τ)‖) τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp only [F]; split_ifs with hτt
      · rw [Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩]; simp [hτt]
      · rw [Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2), norm_zero]
    have hint_sub : (∫ τ : ℝ, ‖F (t, τ)‖ ∂μ) ≤
        M * |h t| * ∫ τ in Set.Ioo 0 t, (t - τ) ^ (β - 1) := by
      dsimp only [μ]
      rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
        ← integral_const_mul]
      refine setIntegral_mono_on
        (hdom_t.mono' ((hslice_meas t).norm.mono_measure (Measure.restrict_mono hsub le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
              dsimp only [F]; simp only [hτ.2, ↓reduceIte, norm_norm]
              exact hpt_le ht hτ.1.le (hτ.2.trans ht.2).le hτ.2))
        hdom_t measurableSet_Ioo fun τ hτ ↦ ?_
      dsimp only [F]; simp only [hτ.2, ↓reduceIte]
      exact hpt_le ht hτ.1.le (hτ.2.trans ht.2).le hτ.2
    have hval_t : ∫ τ in Set.Ioo 0 t, (t - τ) ^ (β - 1) = t ^ β / β := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (β - 1)) t, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
    rw [hval_t] at hint_sub
    calc (∫ τ : ℝ, ‖F (t, τ)‖ ∂μ) ≤ M * |h t| * (t ^ β / β) := hint_sub
      _ ≤ M * |h t| * (T ^ β / β) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le hβ.le) hβ.le)
            (mul_nonneg hM_nn (abs_nonneg _))
      _ = M * (T ^ β / β) * |h t| := by ring

/-- Parseval series identity for `rlFracMatrix β T`:
`∑' k, P_{ik}^{-β} ⟪P̂_k, g⟫ = ∫_0^T P̂(i, t) (𝒥_{0+}^β g)(t) dt`. -/
theorem hasSum_rlFracMatrix_mul_inner {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    HasSum (fun k : ℕ ↦ rlFracMatrix β T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g)
      (∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracIntegral β (fun τ ↦ g τ) t) := by
  let μ_Icc : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let μ_Ioo : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hμ_fin : IsFiniteMeasure μ_Icc := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hμ_eq : μ_Icc = μ_Ioo :=
    (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm).trans
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm)
  have hu_mem : MemLp (fun s : ℝ ↦ (-1 : ℝ) ^ i * rlFracIntegral β (hatLegendrePoly T i) (T - s))
      2 μ_Icc :=
    memLp_of_continuousOn_Icc (continuousOn_const.mul
      ((continuousOn_rlFracIntegral_hatLegendrePoly hβ T i).comp
        (continuous_const.sub continuous_id).continuousOn fun _ hs ↦ sub_nonneg.mpr hs.2))
  let u : Lp ℝ 2 μ_Icc := hu_mem.toLp _
  have hu_ae : ⇑u =ᵐ[μ_Ioo]
      fun s : ℝ ↦ (-1 : ℝ) ^ i * rlFracIntegral β (hatLegendrePoly T i) (T - s) := by
    rw [← hμ_eq]; exact hu_mem.coeFn_toLp
  have hbk_ae (k : ℕ) : ⇑(hatLegendreHilbertBasis T hT k) =ᵐ[μ_Ioo] hatLegendrePoly T k := by
    rw [← hμ_eq]; exact coeFn_hatLegendreHilbertBasis T hT k
  have hsum := (hatLegendreHilbertBasis T hT).hasSum_inner_mul_inner u g
  have hterm : (fun k : ℕ ↦
      inner ℝ u (hatLegendreHilbertBasis T hT k) *
        inner ℝ (hatLegendreHilbertBasis T hT k) g) =
      fun k : ℕ ↦ rlFracMatrix β T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g := by
    ext k; congr 1
    rw [MeasureTheory.L2.inner_def]
    have h1 : (∫ s in Set.Icc 0 T, inner ℝ (u s) (hatLegendreHilbertBasis T hT k s)) =
        (-1 : ℝ) ^ i * ∫ s in Set.Ioo 0 T,
          rlFracIntegral β (hatLegendrePoly T i) (T - s) * hatLegendrePoly T k s := by
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict hu_ae,
        ae_imp_of_ae_restrict (hbk_ae k)] with s hs1 hs2 hm
      rw [RCLike.inner_apply, conj_trivial, hs1 hm, hs2 hm]; ring
    rw [h1, ← integral_Ioo_comp_sub_left' hT]
    have h2 : (∫ x in Set.Ioo 0 T,
        rlFracIntegral β (hatLegendrePoly T i) (T - (T - x)) *
          hatLegendrePoly T k (T - x)) =
        (-1 : ℝ) ^ k * rlFracMatrix β T k i := by
      rw [rlFracMatrix_eq_integral_rlFracIntegral hβ, integral_Icc_eq_integral_Ioc,
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [sub_sub_cancel, hatLegendrePoly_sub hT k x]; ring
    rw [h2, ← mul_assoc, ← pow_add, rlFracMatrix_skew_symm (by linarith) hT i k]
  have hval : inner ℝ u g =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracIntegral β (fun τ ↦ g τ) t := by
    have hg_int : IntegrableOn (fun s : ℝ ↦ g s) (Set.Ioo 0 T) := by
      have hL1 : Integrable (fun s : ℝ ↦ g s) μ_Icc := (Lp.memLp g).integrable one_le_two
      rwa [hμ_eq] at hL1
    have hsub_mp : MeasurePreserving (fun t : ℝ ↦ T - t) μ_Ioo μ_Ioo := by
      have hvol : MeasurePreserving (fun t : ℝ ↦ T - t) volume volume := by
        refine ⟨measurable_const.sub measurable_id, ?_⟩
        have hcomp : (fun t : ℝ ↦ T - t) = (fun y : ℝ ↦ y + T) ∘ (fun t : ℝ ↦ -t) := by
          ext t; simp [sub_eq_neg_add]
        rw [hcomp, ← Measure.map_map (measurable_add_const T) measurable_neg,
          Measure.map_neg_eq_self volume, (measurePreserving_add_right volume T).map_eq]
      have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Set.Ioo 0 T = Set.Ioo 0 T := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp := hvol.restrict_preimage (s := Set.Ioo 0 T) measurableSet_Ioo
      rwa [hpre] at hmp
    let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then
      (Real.Gamma β)⁻¹ * (p.1 - p.2) ^ (β - 1) * hatLegendrePoly T i p.2 * g (T - p.1) else 0
    have hF_int : Integrable F (μ_Ioo.prod μ_Ioo) :=
      integrable_rlKernel_refl_prod hβ hT i (hsub_mp.integrable_comp_of_integrable hg_int)
    have hinner1 : inner ℝ u g =
        (-1 : ℝ) ^ i * ∫ t in Set.Ioo 0 T,
          rlFracIntegral β (hatLegendrePoly T i) t * g (T - t) := by
      rw [MeasureTheory.L2.inner_def, integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      have hcongr : (∫ s in Set.Ioo 0 T, inner ℝ (u s) (g s)) =
          (-1 : ℝ) ^ i * ∫ s in Set.Ioo 0 T,
            rlFracIntegral β (hatLegendrePoly T i) (T - s) * g s := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [ae_imp_of_ae_restrict hu_ae] with s hs hm
        rw [RCLike.inner_apply, conj_trivial, hs hm]; ring
      rw [hcongr, integral_const_mul]
      congr 1; rw [← integral_Ioo_comp_sub_left' hT]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [sub_sub_cancel]
    have hF_left : (∫ t in Set.Ioo 0 T, rlFracIntegral β (hatLegendrePoly T i) t * g (T - t)) =
        ∫ t in Set.Ioo 0 T, ∫ τ in Set.Ioo 0 T, F (t, τ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def, ← integral_mul_const]
      have hind : (∫ τ in Set.Ioo 0 T, F (t, τ)) =
          ∫ τ in Set.Ioo 0 T, (Set.Ioo 0 t).indicator
            (fun τ ↦ (((t - τ) ^ (β - 1) / Real.Gamma β) • hatLegendrePoly T i τ) *
              g (T - t)) τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        dsimp only [F]; by_cases hτt : τ < t
        · simp only [hτt, ↓reduceIte, Set.indicator_of_mem (s := Set.Ioo 0 t) ⟨hτ.1, hτt⟩,
            smul_eq_mul]; ring
        · simp only [hτt, ↓reduceIte,
            Set.indicator_of_notMem (s := Set.Ioo 0 t) (fun hm ↦ hτt hm.2)]
      rw [hind, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right ht.2.le)]
    have hF_right : (∫ τ in Set.Ioo 0 T, ∫ t in Set.Ioo 0 T, F (t, τ)) =
        ∫ τ in Set.Ioo 0 T,
          hatLegendrePoly T i τ * rlFracIntegral β (fun x ↦ g x) (T - τ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hind : (∫ t in Set.Ioo 0 T, F (t, τ)) =
          ∫ t in Set.Ioo 0 T, (Set.Ioo τ T).indicator
            (fun t ↦ hatLegendrePoly T i τ *
              (((t - τ) ^ (β - 1) / Real.Gamma β) • g (T - t))) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [F]; by_cases hτt : τ < t
        · simp only [hτt, ↓reduceIte, Set.indicator_of_mem (s := Set.Ioo τ T) ⟨hτt, ht.2⟩,
            smul_eq_mul]; ring
        · simp only [hτt, ↓reduceIte,
            Set.indicator_of_notMem (s := Set.Ioo τ T) (fun hm ↦ hτt hm.1)]
      have hchg : (∫ t in Set.Ioo τ T, ((t - τ) ^ (β - 1) / Real.Gamma β) • g (T - t)) =
          ∫ v in Set.Ioo 0 (T - τ), ((T - τ - v) ^ (β - 1) / Real.Gamma β) • g v := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun v : ℝ ↦ (((T - τ - v) ^ (β - 1) / Real.Gamma β) • g v)) T (a := τ) (b := T)
        rw [sub_self] at hcomp
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hτ.2.le,
          ← intervalIntegral.integral_of_le (sub_nonneg.mpr hτ.2.le), ← hcomp]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show T - τ - (T - t) = t - τ by ring]
      rw [hind, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left hτ.1.le), integral_const_mul, hchg]
    rw [hinner1, hF_left, MeasureTheory.integral_integral_swap (f := fun t τ ↦ F (t, τ)) hF_int,
      hF_right, ← integral_Ioo_comp_sub_left' hT, integral_Icc_eq_integral_Ioc,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [sub_sub_cancel, hatLegendrePoly_sub hT i s]
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * hatLegendrePoly T i s *
          rlFracIntegral β (fun x ↦ g x) s)
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
            (hatLegendrePoly T i s * rlFracIntegral β (fun x ↦ g x) s) := by ring
      _ = _ := by rw [hsign, one_mul]
  rwa [hterm, hval] at hsum

/-- Summability of `k ↦ P_{ik}^{-β} ⟪P̂_k, g⟫` for `0 < β` and `0 < T`. -/
theorem summable_rlFracMatrix_mul_inner {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    Summable (fun k : ℕ ↦ rlFracMatrix β T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g) :=
  (hasSum_rlFracMatrix_mul_inner hβ hT i g).summable

/-- `tsum` form of `hasSum_rlFracMatrix_mul_inner`. -/
theorem tsum_rlFracMatrix_mul_inner {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) (i : ℕ)
    (g : Lp ℝ 2 (volume.restrict (Set.Icc 0 T))) :
    ∑' k : ℕ, rlFracMatrix β T i k * inner ℝ (hatLegendreHilbertBasis T hT k) g =
      ∫ t in Set.Icc 0 T, hatLegendrePoly T i t * rlFracIntegral β (fun τ ↦ g τ) t :=
  (hasSum_rlFracMatrix_mul_inner hβ hT i g).tsum_eq

/-- Summability of the inner matrix product `∑' n, P_{mn}^{-β} A_{nj}^α`. -/
theorem summable_rlFracMatrix_mul_mulPowerMatrix {β α T : ℝ} (hβ : 0 < β) (hα : -1 / 2 < α)
    (hT : 0 < T) (m j : ℕ) :
    Summable (fun n : ℕ ↦ rlFracMatrix β T m n * mulPowerMatrix α T n j) :=
  (summable_rlFracMatrix_mul_inner hβ hT m (mulPowerBasisLp α T hα hT j)).congr fun n ↦ by
    rw [inner_hatLegendreHilbertBasis_mulPowerBasisLp hα hT n j]

private lemma tsum_rlFracMatrix_mul_mulPowerMatrix_eq_inner {β α T : ℝ} (hβ : 0 < β)
    (hα : -1 / 2 < α) (hT : 0 < T) (m j : ℕ) :
    ∑' n : ℕ, rlFracMatrix β T m n * mulPowerMatrix α T n j =
      ∫ s in Set.Icc 0 T, hatLegendrePoly T m s *
        rlFracIntegral β (mulPowerOp α (hatLegendrePoly T j)) s := by
  have h1 : (fun n : ℕ ↦ rlFracMatrix β T m n * mulPowerMatrix α T n j) =
      fun n : ℕ ↦ rlFracMatrix β T m n *
        inner ℝ (hatLegendreHilbertBasis T hT n) (mulPowerBasisLp α T hα hT j) := by
    ext n; rw [inner_hatLegendreHilbertBasis_mulPowerBasisLp hα hT n j]
  rw [h1, tsum_rlFracMatrix_mul_inner hβ hT m (mulPowerBasisLp α T hα hT j),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  congr 1
  rw [rlFracIntegral_def, rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
    MeasureTheory.riemannLiouvilleIntegral_def]
  have hsub : Set.Ioo 0 s ⊆ Set.Icc 0 T :=
    Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [ae_imp_of_ae_restrict ((coeFn_mulPowerBasisLp α T hα hT j).filter_mono
    ((Measure.ae_le_iff_absolutelyContinuous
        (μ := volume.restrict (Set.Ioo 0 s)) (ν := volume.restrict (Set.Icc 0 T))).mpr
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (μ := volume) hsub le_rfl))))] with
    τ hτ hm
  rw [hτ hm, mulPowerOp_def]

private lemma rlFracIntegral_mulPower_sum {β α p s : ℝ} (hβ : 0 < β) (hpα : -1 < p + α)
    (hs : 0 < s) (n : ℕ) (c : ℕ → ℝ) :
    rlFracIntegral β
        (mulPowerOp α (fun τ : ℝ ↦ ∑ k ∈ Finset.range n, c k * τ ^ (p + (k : ℝ)))) s =
      ∑ k ∈ Finset.range n, c k *
        (Real.Gamma (p + α + (k : ℝ) + 1) / Real.Gamma (p + α + (k : ℝ) + β + 1)) *
          s ^ (p + α + (k : ℝ) + β) := by
  rw [rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
  have hcongr : (∫ τ in Set.Ioo 0 s,
        ((s - τ) ^ (β - 1) / Real.Gamma β) •
          mulPowerOp α (fun τ : ℝ ↦ ∑ k ∈ Finset.range n, c k * τ ^ (p + (k : ℝ))) τ) =
      ∫ τ in Set.Ioo 0 s, ∑ k ∈ Finset.range n, c k *
        (((s - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ (p + α + (k : ℝ)))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [mulPowerOp_def]; simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc ((s - τ) ^ (β - 1) / Real.Gamma β) * (τ ^ α * (c k * τ ^ (p + (k : ℝ))))
        = c k * (((s - τ) ^ (β - 1) / Real.Gamma β) * (τ ^ α * τ ^ (p + (k : ℝ)))) := by ring
      _ = _ := by rw [← Real.rpow_add hτ.1, show α + (p + (k : ℝ)) = p + α + (k : ℝ) by ring]
  have hint : ∀ k ∈ Finset.range n,
      IntegrableOn (fun τ : ℝ ↦ c k *
        (((s - τ) ^ (β - 1) / Real.Gamma β) • (τ ^ (p + α + (k : ℝ))))) (Set.Ioo 0 s) := by
    intro k _
    have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hb : IntegrableOn (fun τ : ℝ ↦ (s - τ) ^ (β - 1) * τ ^ (p + α + (k : ℝ))) (Set.Ioo 0 s) :=
      (MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow hβ
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < p + α + (k : ℝ) + 1) hs).congr_fun
        (fun _ _ ↦ by dsimp only; rw [sub_zero, add_sub_cancel_right]) measurableSet_Ioo
    refine (hb.const_mul (c k * (Real.Gamma β)⁻¹)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  rw [hcongr, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← MeasureTheory.riemannLiouvilleIntegral_def, ← rlFracIntegral_def,
    rlFracIntegral_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hβ hs]
  ring

private lemma rlFracIntegral_mulPower_hatLegendrePoly_eq {β α T s : ℝ} (hβ : 0 < β)
    (hα : -1 / 2 < α) (hs : 0 < s) (j : ℕ) :
    rlFracIntegral β (mulPowerOp α (hatLegendrePoly T j)) s =
      ∑ k ∈ Finset.range (j + 1),
        (Real.sqrt ((2 * (j : ℝ) + 1) / T) * (hatLegendreCoeff j k / T ^ k) *
          (Real.Gamma (α + (k : ℝ) + 1) / Real.Gamma (α + (k : ℝ) + β + 1))) *
            s ^ (α + (k : ℝ) + β) := by
  have hfun : hatLegendrePoly T j = fun τ : ℝ ↦
      ∑ k ∈ Finset.range (j + 1),
        (Real.sqrt ((2 * (j : ℝ) + 1) / T) * (hatLegendreCoeff j k / T ^ k)) *
          τ ^ ((0 : ℝ) + (k : ℝ)) := by
    ext τ; rw [hatLegendrePoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add, Real.rpow_natCast]; ring
  rw [hfun, rlFracIntegral_mulPower_sum hβ (by linarith) hs]
  simp only [zero_add]

private lemma memLp_rpow_sum {p T : ℝ} (hp : 0 ≤ p) (n : ℕ) (c : ℕ → ℝ) :
    MemLp (fun s : ℝ ↦ ∑ k ∈ Finset.range n, c k * s ^ (p + (k : ℝ))) 2
      (volume.restrict (Set.Icc 0 T)) :=
  memLp_of_continuousOn_Icc (continuous_sum_range fun k ↦
    continuous_const.mul (Real.continuous_rpow_const
      (by linarith [Nat.cast_nonneg (α := ℝ) k]))).continuousOn

private lemma fbmKernelOp_hatLegendrePoly_eq_sum {H T t : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ht : 0 < t) (j : ℕ) :
    fbmKernelOp H (hatLegendrePoly T j) t =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∑ k ∈ Finset.range (j + 1),
        (hatLegendreCoeff j k / T ^ k) * fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t := by
  rw [fbmKernelOp_def]
  have hcongr : (∫ τ in Set.Ioo 0 t, fbmKernel H t τ * hatLegendrePoly T j τ) =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) * ∫ τ in Set.Ioo 0 t,
        ∑ k ∈ Finset.range (j + 1),
          fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [hatLegendrePoly_def]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ Finset.range (j + 1),
      IntegrableOn (fun τ : ℝ ↦ fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k))
        (Set.Ioo 0 t) := by
    intro k _
    obtain ⟨C, hC_pos, hC⟩ := abs_fbmKernel_le hH0 hH1 ht
    let a : ℝ := 1 - max (1 / 2 - H) 0
    let b : ℝ := 1 - |H - 1 / 2|
    have ha : 0 < a := by
      dsimp [a]; rcases le_or_gt H (1 / 2) with h | h
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    have hb : 0 < b := by
      dsimp [b]; rcases le_or_gt H (1 / 2) with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    let M : ℝ := C * |hatLegendreCoeff j k / T ^ k| * t ^ k
    have hdom : IntegrableOn (fun τ : ℝ ↦ M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)))
        (Set.Ioo 0 t) :=
      ((MeasureTheory.integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hb ht).congr_fun
        (fun _ _ ↦ by rw [sub_zero]) measurableSet_Ioo).const_mul M
    have hmeas : AEStronglyMeasurable
        (fun τ : ℝ ↦ fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k))
        (volume.restrict (Set.Ioo 0 t)) :=
      (((measurable_fbmKernel hH0).comp (measurable_const.prodMk measurable_id)).mul
        (measurable_const.mul (measurable_id.pow_const k))).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hk := hC t τ le_rfl
    simp only [hτ.1, hτ.2, and_self, ↓reduceIte, mul_one] at hk
    have hτk : |τ ^ k| ≤ t ^ k := by
      rw [abs_of_nonneg (pow_nonneg hτ.1.le k)]
      exact pow_le_pow_left₀ hτ.1.le hτ.2.le k
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |fbmKernel H t τ| * (|hatLegendreCoeff j k / T ^ k| * |τ ^ k|)
        ≤ (C * τ ^ (-|H - 1 / 2|) * (t - τ) ^ (-max (1 / 2 - H) 0)) *
            (|hatLegendreCoeff j k / T ^ k| * t ^ k) :=
          mul_le_mul hk (mul_le_mul_of_nonneg_left hτk (abs_nonneg _))
            (by positivity) (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg hτ.1.le _))
              (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _))
      _ = M * ((t - τ) ^ (a - 1) * τ ^ (b - 1)) := by
          rw [show a - 1 = -max (1 / 2 - H) 0 by dsimp [a]; ring,
            show b - 1 = -|H - 1 / 2| by dsimp [b]; ring]; dsimp [M]; ring
  rw [hcongr, integral_finsetSum _ hint]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : (∫ τ in Set.Ioo 0 t, fbmKernel H t τ * ((hatLegendreCoeff j k / T ^ k) * τ ^ k)) =
      (hatLegendreCoeff j k / T ^ k) * ∫ τ in Set.Ioo 0 t, fbmKernel H t τ * τ ^ k := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [hlin, ← fbmKernelOp_def,
    fbmKernelOp_eq_fbmFactoredOp hH0 hH1 ht (continuous_pow k).continuousOn]

private lemma fbmKernelOp_hatLegendrePoly_factor {β₂ γ β₁ α H T t : ℝ} (hβ₂ : 0 < β₂)
    (hγ : -1 / 2 < γ) (hβ₁ : 0 < β₁) (hα : -1 / 2 < α) (hH0 : 0 < H) (hH1 : H < 1) (ht : 0 < t)
    (j : ℕ)
    (hk : ∀ k : ℕ, fbmFactoredOp H (fun τ : ℝ ↦ τ ^ k) t =
      fbmKernelConst H *
        rlFracIntegral β₂ (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (fun τ : ℝ ↦ τ ^ k)))) t) :
    fbmKernelConst H *
        rlFracIntegral β₂
          (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) t =
      fbmKernelOp H (hatLegendrePoly T j) t := by
  let c : ℕ → ℝ := fun k ↦ Real.sqrt ((2 * (j : ℝ) + 1) / T) * (hatLegendreCoeff j k / T ^ k) *
    (Real.Gamma (α + (k : ℝ) + 1) / Real.Gamma (α + (k : ℝ) + β₁ + 1))
  have hinner :
      rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)) =ᶠ[ae (volume.restrict (Set.Ioo 0 t))]
      fun s : ℝ ↦ ∑ k ∈ Finset.range (j + 1), c k * s ^ ((α + β₁) + (k : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [rlFracIntegral_mulPower_hatLegendrePoly_eq hβ₁ hα hs.1 j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]; rw [show α + (k : ℝ) + β₁ = (α + β₁) + (k : ℝ) by ring]
  have houter_congr :
      rlFracIntegral β₂ (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) t =
      rlFracIntegral β₂
        (mulPowerOp γ (fun s : ℝ ↦
          ∑ k ∈ Finset.range (j + 1), c k * s ^ ((α + β₁) + (k : ℝ)))) t := by
    rw [rlFracIntegral_def, rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_imp_of_ae_restrict hinner] with s hs hm
    rw [mulPowerOp_def, mulPowerOp_def, hs hm]
  rw [houter_congr,
    rlFracIntegral_mulPower_sum (α := γ) (p := α + β₁) hβ₂ (by linarith) ht (j + 1) c,
    fbmKernelOp_hatLegendrePoly_eq_sum hH0 hH1 ht j,
    Finset.mul_sum (s := Finset.range (j + 1)), Finset.mul_sum (s := Finset.range (j + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_eval :
      rlFracIntegral β₂ (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (fun τ : ℝ ↦ τ ^ k)))) t =
      (Real.Gamma (α + (k : ℝ) + 1) / Real.Gamma (α + (k : ℝ) + β₁ + 1)) *
        (Real.Gamma ((α + β₁) + γ + (k : ℝ) + 1) /
          Real.Gamma ((α + β₁) + γ + (k : ℝ) + β₂ + 1)) *
          t ^ ((α + β₁) + γ + (k : ℝ) + β₂) := by
    have hpowk : (fun τ : ℝ ↦ τ ^ k) =
        fun τ : ℝ ↦ ∑ m ∈ Finset.range 1, (1 : ℝ) * τ ^ ((k : ℝ) + (m : ℝ)) := by
      ext τ; simp [Real.rpow_natCast]
    have hcongr1 :
        rlFracIntegral β₂ (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (fun τ : ℝ ↦ τ ^ k)))) t =
        rlFracIntegral β₂ (mulPowerOp γ (fun s : ℝ ↦ ∑ m ∈ Finset.range 1,
          (Real.Gamma ((k : ℝ) + α + 1) / Real.Gamma ((k : ℝ) + α + β₁ + 1)) *
            s ^ (((k : ℝ) + α + β₁) + (m : ℝ)))) t := by
      rw [rlFracIntegral_def, rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
        MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [mulPowerOp_def, mulPowerOp_def, hpowk,
        rlFracIntegral_mulPower_sum (α := α) (p := (k : ℝ)) hβ₁
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) hs.1 1 (fun _ ↦ 1)]
      simp
    rw [hcongr1,
      rlFracIntegral_mulPower_sum (α := γ) (p := (k : ℝ) + α + β₁) hβ₂
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) ht 1
        (fun _ ↦ Real.Gamma ((k : ℝ) + α + 1) / Real.Gamma ((k : ℝ) + α + β₁ + 1))]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero]
    rw [show (k : ℝ) + α = α + (k : ℝ) by ring,
      show α + (k : ℝ) + β₁ + γ = (α + β₁) + γ + (k : ℝ) by ring]
  rw [hk k, hk_eval]; dsimp only [c]; ring

private lemma fbmKernelMatrix_eq_tsum_prod_core {β₂ γ β₁ α T H : ℝ}
    (hβ₂ : 0 < β₂) (hγ : -1 / 2 < γ) (hβ₁ : 0 < β₁) (hα : -1 / 2 < α) (hαβ₁ : 0 ≤ α + β₁)
    (hT : 0 < T) (k i j : ℕ)
    (hop : ∀ t : ℝ, 0 < t →
      fbmKernelConst H *
        rlFracIntegral β₂
          (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) t =
      fbmKernelOp H (hatLegendrePoly T j) t) :
    Summable (fun m : ℕ ↦ mulPowerMatrix γ T k m *
        ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) ∧
      Summable (fun k : ℕ ↦ rlFracMatrix β₂ T i k *
        ∑' m : ℕ, mulPowerMatrix γ T k m *
          ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) ∧
      fbmKernelMatrix H T i j =
        fbmKernelConst H * ∑' k : ℕ, rlFracMatrix β₂ T i k *
          ∑' m : ℕ, mulPowerMatrix γ T k m *
            ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  let c : ℕ → ℝ := fun n ↦ Real.sqrt ((2 * (j : ℝ) + 1) / T) * (hatLegendreCoeff j n / T ^ n) *
    (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) + β₁ + 1))
  have h1_mem : MemLp (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j))) 2 μ := by
    refine (memLp_rpow_sum (p := α + β₁) hαβ₁ (j + 1) c).ae_eq ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [rlFracIntegral_mulPower_hatLegendrePoly_eq hβ₁ hα hs.1 j]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [c]; rw [show α + (n : ℝ) + β₁ = (α + β₁) + (n : ℝ) by ring]
  let g₁ : Lp ℝ 2 μ := h1_mem.toLp _
  have hg₁_ae : ⇑g₁ =ᵐ[μ] rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)) :=
    h1_mem.coeFn_toLp
  have hinner_eq (m : ℕ) :
      (∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) =
        inner ℝ (hatLegendreHilbertBasis T hT m) g₁ := by
    rw [tsum_rlFracMatrix_mul_mulPowerMatrix_eq_inner hβ₁ hα hT m j,
      ← HilbertBasis.repr_apply_apply, hatLegendreHilbertBasis_repr_eq_integral hT]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_ae] with s hs; rw [hs, mul_comm]
  have hmid_fun (r : ℕ) :
      (fun m : ℕ ↦ mulPowerMatrix γ T r m *
          ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) =
        fun m : ℕ ↦ mulPowerMatrix γ T r m * inner ℝ (hatLegendreHilbertBasis T hT m) g₁ := by
    ext m; rw [hinner_eq m]
  have h2_mem :
      MemLp (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) 2 μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      (f := fun s : ℝ ↦ ∑ n ∈ Finset.range (j + 1), c n * s ^ ((α + β₁) + (n : ℝ)))
      (continuous_sum_range (n := j + 1) fun n ↦
        continuous_const.mul (Real.continuous_rpow_const
          (by linarith [Nat.cast_nonneg (α := ℝ) n]))).continuousOn
    have hfun : mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j))) =
        fun s : ℝ ↦ s ^ γ * rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)) s := by
      ext s; exact mulPowerOp_def _ _ _
    have hmeas : AEStronglyMeasurable
        (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) μ := by
      rw [hfun]
      exact (measurable_id.pow_const γ).aestronglyMeasurable.mul h1_mem.aestronglyMeasurable
    refine ((memLp_rpow_Icc hγ hT.le).const_mul (max C 0)).mono hmeas ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [mulPowerOp_def, rlFracIntegral_mulPower_hatLegendrePoly_eq hβ₁ hα hs.1 j,
      Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
    have hb : |∑ n ∈ Finset.range (j + 1), c n * s ^ ((α + β₁) + (n : ℝ))| ≤ max C 0 :=
      (Real.norm_eq_abs _ ▸ hC s ⟨hs.1.le, hs.2.le⟩).trans (le_max_left _ _)
    have heq : (∑ n ∈ Finset.range (j + 1),
        (Real.sqrt ((2 * (j : ℝ) + 1) / T) * (hatLegendreCoeff j n / T ^ n) *
          (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) + β₁ + 1))) *
            s ^ (α + (n : ℝ) + β₁)) =
        ∑ n ∈ Finset.range (j + 1), c n * s ^ ((α + β₁) + (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ ↦ by
        dsimp only [c]; rw [show α + (n : ℝ) + β₁ = (α + β₁) + (n : ℝ) by ring]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _)
  let g₂ : Lp ℝ 2 μ := h2_mem.toLp _
  have hg₂_ae : ⇑g₂ =ᵐ[μ]
      mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j))) := h2_mem.coeFn_toLp
  have hmid_eq (r : ℕ) :
      (∑' m : ℕ, mulPowerMatrix γ T r m *
          ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) =
        inner ℝ (hatLegendreHilbertBasis T hT r) g₂ := by
    rw [hmid_fun r, tsum_mulPowerMatrix_mul_inner hγ hT r g₁,
      ← HilbertBasis.repr_apply_apply, hatLegendreHilbertBasis_repr_eq_integral hT]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_ae, hg₂_ae] with s hs1 hs2
    rw [hs1, hs2, mulPowerOp_def]; ring
  have houter_fun :
      (fun r : ℕ ↦ rlFracMatrix β₂ T i r *
          ∑' m : ℕ, mulPowerMatrix γ T r m *
            ∑' n : ℕ, rlFracMatrix β₁ T m n * mulPowerMatrix α T n j) =
        fun r : ℕ ↦ rlFracMatrix β₂ T i r * inner ℝ (hatLegendreHilbertBasis T hT r) g₂ := by
    ext r; rw [hmid_eq r]
  refine ⟨hmid_fun k ▸ summable_mulPowerMatrix_mul_inner hγ hT k g₁,
    houter_fun ▸ summable_rlFracMatrix_mul_inner hβ₂ hT i g₂, ?_⟩
  rw [houter_fun, tsum_rlFracMatrix_mul_inner hβ₂ hT i g₂, fbmKernelMatrix_def,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have hrl_eq : rlFracIntegral β₂ (fun τ : ℝ ↦ g₂ τ) t =
      rlFracIntegral β₂
        (mulPowerOp γ (rlFracIntegral β₁ (mulPowerOp α (hatLegendrePoly T j)))) t := by
    rw [rlFracIntegral_def, rlFracIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
      MeasureTheory.riemannLiouvilleIntegral_def]
    have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 T :=
      Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hle : volume.restrict (Set.Ioo 0 t) ≤ μ := Measure.restrict_mono (μ := volume) hsub le_rfl
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_imp_of_ae_restrict (hg₂_ae.filter_mono
      ((Measure.ae_le_iff_absolutelyContinuous
          (μ := volume.restrict (Set.Ioo 0 t)) (ν := μ)).mpr
        (Measure.absolutelyContinuous_of_le hle)))] with
      τ hτ hm
    rw [hτ hm]
  rw [hrl_eq, ← hop t ht.1]; ring

private lemma fbmKernelMatrix_eq_tsum_prod_lt_half_core {H T : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2)
    (hT : 0 < T) (k i j : ℕ) :
    Summable (fun m : ℕ ↦ mulPowerMatrix (1 / 2 - H) T k m *
        ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j) ∧
      Summable (fun k : ℕ ↦ rlFracMatrix (2 * H) T i k *
        ∑' m : ℕ, mulPowerMatrix (1 / 2 - H) T k m *
          ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j) ∧
      fbmKernelMatrix H T i j =
        fbmKernelConst H * ∑' k : ℕ, rlFracMatrix (2 * H) T i k *
          ∑' m : ℕ, mulPowerMatrix (1 / 2 - H) T k m *
            ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j :=
  fbmKernelMatrix_eq_tsum_prod_core (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hT k i j fun t ht ↦ fbmKernelOp_hatLegendrePoly_factor (by linarith) (by linarith)
      (by linarith) (by linarith) hH0 (by linarith) ht j fun n ↦ by
        have h := fbmFactoredOp_unified_left hH0 (by linarith) ht n
        have hinner_op : rlFracOp (1 / 2 - H) = rlFracIntegral (1 / 2 - H) := by
          funext g x; exact rlFracOp_of_pos (by linarith : 0 < 1 / 2 - H) g x
        rw [rlFracOp_of_pos (by linarith : 0 < 2 * H), hinner_op] at h
        exact h.symm

private lemma fbmKernelMatrix_eq_tsum_prod_gt_half_core {H T : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1)
    (hT : 0 < T) (k i j : ℕ) :
    Summable (fun m : ℕ ↦ mulPowerMatrix (H - 1 / 2) T k m *
        ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j) ∧
      Summable (fun k : ℕ ↦ rlFracMatrix 1 T i k *
        ∑' m : ℕ, mulPowerMatrix (H - 1 / 2) T k m *
          ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j) ∧
      fbmKernelMatrix H T i j =
        fbmKernelConst H * ∑' k : ℕ, rlFracMatrix 1 T i k *
          ∑' m : ℕ, mulPowerMatrix (H - 1 / 2) T k m *
            ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j :=
  fbmKernelMatrix_eq_tsum_prod_core zero_lt_one (by linarith) (by linarith) (by linarith)
    (by linarith) hT k i j fun t ht ↦ fbmKernelOp_hatLegendrePoly_factor zero_lt_one (by linarith)
      (by linarith) (by linarith) (by linarith) hH1 ht j fun n ↦ by
        have h := fbmFactoredOp_unified_right (by linarith) hH1 ht n
        have hinner_op : rlFracOp (H - 1 / 2) = rlFracIntegral (H - 1 / 2) := by
          funext g x; exact rlFracOp_of_pos (by linarith : 0 < H - 1 / 2) g x
        rw [rlFracOp_of_pos zero_lt_one, hinner_op] at h
        exact h.symm

/-- Middle-sum summability in the infinite matrix factorization for `0 < H < 1 / 2`. -/
theorem summable_tsum_prod_lt_half_mid {H T : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hT : 0 < T)
    (k j : ℕ) :
    Summable (fun m : ℕ ↦ mulPowerMatrix (1 / 2 - H) T k m *
      ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j) :=
  (fbmKernelMatrix_eq_tsum_prod_lt_half_core hH0 hH hT k 0 j).1

/-- Outer-sum summability in the infinite matrix factorization for `0 < H < 1 / 2`. -/
theorem summable_tsum_prod_lt_half_outer {H T : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hT : 0 < T)
    (i j : ℕ) :
    Summable (fun k : ℕ ↦ rlFracMatrix (2 * H) T i k *
      ∑' m : ℕ, mulPowerMatrix (1 / 2 - H) T k m *
        ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j) :=
  (fbmKernelMatrix_eq_tsum_prod_lt_half_core hH0 hH hT 0 i j).2.1

/-- **Infinite matrix product factorization of `K^H` for `0 < H < 1 / 2`**
(Eq. (10), lines 182–188):
`K_{ij}^H = a_H (P^{-2H} A^{1/2 - H} P^{-(1/2 - H)} A^{H - 1/2})_{ij}`. -/
theorem fbmKernelMatrix_eq_tsum_prod_lt_half {H T : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hT : 0 < T)
    (i j : ℕ) :
    fbmKernelMatrix H T i j =
      fbmKernelConst H * ∑' k : ℕ, rlFracMatrix (2 * H) T i k *
        ∑' m : ℕ, mulPowerMatrix (1 / 2 - H) T k m *
          ∑' n : ℕ, rlFracMatrix (1 / 2 - H) T m n * mulPowerMatrix (H - 1 / 2) T n j :=
  (fbmKernelMatrix_eq_tsum_prod_lt_half_core hH0 hH hT 0 i j).2.2

/-- Middle-sum summability in the infinite matrix factorization for `1 / 2 < H < 1`. -/
theorem summable_tsum_prod_gt_half_mid {H T : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1) (hT : 0 < T)
    (k j : ℕ) :
    Summable (fun m : ℕ ↦ mulPowerMatrix (H - 1 / 2) T k m *
      ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j) :=
  (fbmKernelMatrix_eq_tsum_prod_gt_half_core hH hH1 hT k 0 j).1

/-- Outer-sum summability in the infinite matrix factorization for `1 / 2 < H < 1`. -/
theorem summable_tsum_prod_gt_half_outer {H T : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1) (hT : 0 < T)
    (i j : ℕ) :
    Summable (fun k : ℕ ↦ rlFracMatrix 1 T i k *
      ∑' m : ℕ, mulPowerMatrix (H - 1 / 2) T k m *
        ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j) :=
  (fbmKernelMatrix_eq_tsum_prod_gt_half_core hH hH1 hT 0 i j).2.1

/-- **Infinite matrix product factorization of `K^H` for `1 / 2 < H < 1`**
(Eq. (10), lines 182–188):
`K_{ij}^H = a_H (P^{-1} A^{H - 1/2} P^{-(H - 1/2)} A^{1/2 - H})_{ij}`. -/
theorem fbmKernelMatrix_eq_tsum_prod_gt_half {H T : ℝ} (hH : 1 / 2 < H) (hH1 : H < 1) (hT : 0 < T)
    (i j : ℕ) :
    fbmKernelMatrix H T i j =
      fbmKernelConst H * ∑' k : ℕ, rlFracMatrix 1 T i k *
        ∑' m : ℕ, mulPowerMatrix (H - 1 / 2) T k m *
          ∑' n : ℕ, rlFracMatrix (H - 1 / 2) T m n * mulPowerMatrix (1 / 2 - H) T n j :=
  (fbmKernelMatrix_eq_tsum_prod_gt_half_core hH hH1 hT 0 i j).2.2

end InfiniteMatrixFactorization

end Papers.arxiv_2503_04575
