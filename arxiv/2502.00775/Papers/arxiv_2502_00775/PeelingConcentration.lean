module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, El Mehdi Saad, Peter
   Richtárik, Francesco Orabona, "ATA: Adaptive Task Allocation for Efficient Resource
   Management in Distributed Machine Learning", arXiv:2502.00775 (v2),
   https://arxiv.org/abs/2502.00775. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00775.OrliczConcentration
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Moments.OrliczCondExp

/-!
# Sub-Gamma `ψ_1` Bridge and Stopped-Sum Peeling Concentration

Formalization of the sharp two-sided sub-gamma MGF bridge (`(v, c) = ((4/5) α², α)`) for
centered `ψ_1` random variables and the adapted stopped-sum peeling inequality (`peeling`) used in
the anytime regret analyses of `ATA` and `ATA-Empirical` (`arXiv:2502.00775v2`).

## Main declarations

* `Papers.arxiv_2502_00775.hasTwoSidedSubGammaMGF_of_memOrliczPsi_one`: centered `ψ_1`
  variables satisfy `HasTwoSidedSubGammaMGF Y (toNNReal (4 / 5 * α ^ 2)) (toNNReal α) μ`.
* `Papers.arxiv_2502_00775.peeling_concentration_sum_le`: stopped-sum martingale peeling bound
  for adapted allocations over independent round blocks satisfying the `RAS` dichotomy
  `K = 0 ∨ B ≤ K`.

## Source correspondence

* `Sections/appendix_Mehdi.tex`: stopped-sample peeling step in `\label{proof:thm:main}` and
  `\label{proof:thm:main2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2502_00775

/-! ### Sharp `(4/5 α², α)` sub-gamma MGF bridge for centered `ψ_1` random variables -/

section SubGammaPsiOneBridge

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sq_div_two_le_two_fifths_mul_exp_sub_one {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / 2 ≤ 2 / 5 * (Real.exp y - 1) := by
  let g : ℝ → ℝ := fun t ↦ 2 / 5 * (Real.exp t - 1) - t ^ 2 / 2
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (2 / 5 * Real.exp t - t) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_id' t).exp.sub (hasDerivAt_const t 1)).const_mul (2 / 5)).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)
    refine h1.congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ ?_)
    have hexp_1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_sub : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have hexp_eq : Real.exp t = Real.exp 1 * Real.exp (t - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_ge : (5 / 2 : ℝ) * t ≤ Real.exp t := by
      rw [hexp_eq]
      nlinarith [Real.exp_pos (t - 1)]
    linarith
  have hle := hmono (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hy) hy
  simp only [g, Real.exp_zero, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

private lemma pow_div_factorial_le_two_fifths_mul_exp_sub_one {y : ℝ} (hy : 0 ≤ y) {m : ℕ}
    (hm : 3 ≤ m) :
    y ^ m / (m ! : ℝ) ≤ 2 / 5 * (Real.exp y - 1) := by
  have hsum := Real.sum_le_exp_of_nonneg hy (m + 2)
  let T : Finset ℕ := insert 0 (insert (m - 1) (insert m ({m + 1} : Finset ℕ)))
  have hsub : T ⊆ Finset.range (m + 2) := by
    intro k hk
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hT_le : ∑ k ∈ T, y ^ k / (k ! : ℝ) ≤ ∑ k ∈ Finset.range (m + 2), y ^ k / (k ! : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
  have h0n : (0 : ℕ) ∉ insert (m - 1) (insert m ({m + 1} : Finset ℕ)) := by simp; omega
  have h1n : m - 1 ∉ insert m ({m + 1} : Finset ℕ) := by simp; omega
  have h2n : m ∉ ({m + 1} : Finset ℕ) := by simp
  have hT_eval : ∑ k ∈ T, y ^ k / (k ! : ℝ) =
      1 + (y ^ (m - 1) / ((m - 1)! : ℝ) + y ^ m / (m ! : ℝ) + y ^ (m + 1) / ((m + 1)! : ℝ)) := by
    dsimp only [T]
    rw [Finset.sum_insert h0n, Finset.sum_insert h1n, Finset.sum_insert h2n, Finset.sum_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have htri : y ^ (m - 1) / ((m - 1)! : ℝ) + y ^ m / (m ! : ℝ) + y ^ (m + 1) / ((m + 1)! : ℝ) ≤
      Real.exp y - 1 := by
    linarith [hT_le.trans hsum]
  have hm_fac : (m ! : ℝ) = (m : ℝ) * ((m - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
  have hm1_fac : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac_pos : (0 : ℝ) < ((m - 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hquad : 3 * ((m : ℝ) + 1) * y ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) + 2 * y ^ 2 := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg (4 * y - 3 * ((m : ℝ) + 1))]
  have hpow_y : y ^ m = y ^ (m - 1) * y := by
    rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hpow_y2 : y ^ (m + 1) = y ^ (m - 1) * y ^ 2 := by
    rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
  have hnum_le : 3 / 2 * (y ^ m / (m ! : ℝ)) ≤
      y ^ (m - 1) / ((m - 1)! : ℝ) + y ^ (m + 1) / ((m + 1)! : ℝ) := by
    rw [hm1_fac, hm_fac, hpow_y, hpow_y2]
    rw [← sub_nonneg]
    have hden : 0 < 2 * ((m : ℝ) * ((m - 1)! : ℝ)) * ((m : ℝ) + 1) := by positivity
    have hid : y ^ (m - 1) / ((m - 1)! : ℝ) +
          y ^ (m - 1) * y ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) * ((m - 1)! : ℝ))) -
          3 / 2 * (y ^ (m - 1) * y / ((m : ℝ) * ((m - 1)! : ℝ))) =
        y ^ (m - 1) * (2 * (m : ℝ) * ((m : ℝ) + 1) + 2 * y ^ 2 - 3 * ((m : ℝ) + 1) * y) /
          (2 * ((m : ℝ) * ((m - 1)! : ℝ)) * ((m : ℝ) + 1)) := by
      field_simp [hfac_pos.ne', hm_pos.ne', hm1_pos.ne']
    rw [hid]
    exact div_nonneg (mul_nonneg (pow_nonneg hy _) (by linarith)) hden.le
  linarith

private lemma pow_add_two_div_factorial_le_two_fifths {y : ℝ} (hy : 0 ≤ y) (m : ℕ) :
    y ^ (m + 2) / (((m + 2)! : ℕ) : ℝ) ≤ 2 / 5 * (Real.exp y - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simpa [Nat.factorial_two] using sq_div_two_le_two_fifths_mul_exp_sub_one hy
  · exact pow_div_factorial_le_two_fifths_mul_exp_sub_one hy (by omega)

private lemma hasSum_real_exp_div' (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSubGammaMGF_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) :
    HasSubGammaMGF Y (Real.toNNReal (4 / 5 * α ^ 2)) (Real.toNNReal α) μ := by
  have hα_nn : 0 ≤ α := (psiOrliczNorm_nonneg 1 Y μ).trans hα
  rw [hasSubGammaMGF_iff]
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · have hnorm0 : psiOrliczNorm 1 Y μ = 0 := le_antisymm hα (psiOrliczNorm_nonneg 1 Y μ)
    have hY0 := ae_eq_zero_of_psiOrliczNorm_one_eq_zero hY hmem hnorm0
    have hcongr : ∀ t : ℝ, (fun ω ↦ Real.exp (t * Y ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := fun t ↦
      hY0.mono fun ω hω ↦ by simp [hω]
    refine ⟨fun t _ _ ↦ (integrable_const (1 : ℝ)).congr (hcongr t).symm, fun t _ _ ↦ ?_⟩
    rw [mgf, integral_congr_ae (hcongr t), integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp
  · have hint_Y : Integrable Y μ := hmem.integrable zero_lt_one hY
    have hcoe_v : (Real.toNNReal (4 / 5 * α ^ 2) : ℝ) = 4 / 5 * α ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    have hcoe_c : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal _ hα_pos.le
    refine ⟨fun t ht hct ↦ ?_, fun t ht hct ↦ ?_⟩
    · rw [hcoe_c] at hct
      exact (mgf_le_of_memOrliczPsi_one hY hmem hα (by rwa [abs_of_nonneg ht, mul_comm])).1
    · rw [hcoe_c] at hct
      rw [hcoe_v, hcoe_c]
      have htα : t * α < 1 := by linarith
      have hint_exp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
        (mgf_le_of_memOrliczPsi_one hY hmem hα
          (by rw [abs_of_nonneg ht]; exact htα)).1
      let f : ℕ → Ω → ℝ := fun m ω ↦ (t * Y ω) ^ (m + 2) / (((m + 2)! : ℕ) : ℝ)
      have hf_int : ∀ m : ℕ, Integrable (f m) μ := fun m ↦ by
        have hpow := (integrable_abs_pow_and_integral_le_of_memOrliczPsi_one hY hmem hα (m + 2)).1
        refine hpow.const_mul (t ^ (m + 2) / (((m + 2)! : ℕ) : ℝ)) |>.mono'
          ((((hY.const_mul t).aemeasurable.pow_const (m + 2)).div_const _).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        simp only [f, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg ht,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((m + 2)!))]
        ring_nf
        exact le_rfl
      have hexp_abs_int := integrable_exp_abs_div hY hmem hα_pos hα
      have hexp_abs_le := integral_exp_abs_div_le_two hY hmem hα_pos hα
      have hf_norm_le : ∀ m : ℕ, ∫ ω, ‖f m ω‖ ∂μ ≤ 2 / 5 * (t * α) ^ (m + 2) := fun m ↦ by
        have hpt : ∀ ω, ‖f m ω‖ ≤
            2 / 5 * (t * α) ^ (m + 2) * (Real.exp (|Y ω| / α) - 1) := fun ω ↦ by
          have h1 := pow_add_two_div_factorial_le_two_fifths
            (div_nonneg (abs_nonneg (Y ω)) hα_pos.le) m
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (t * α) ^ (m + 2))
          refine le_trans (le_of_eq ?_) (h2.trans_eq (by ring))
          simp only [f, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg ht,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((m + 2)!))]
          rw [div_pow, div_div, mul_pow]
          field_simp [hα_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))).ne']
          ring
        have hint_rhs : Integrable (fun ω ↦
            2 / 5 * (t * α) ^ (m + 2) * (Real.exp (|Y ω| / α) - 1)) μ :=
          (hexp_abs_int.sub (integrable_const 1)).const_mul _
        have hmono := integral_mono (hf_int m).norm hint_rhs hpt
        rw [integral_const_mul, integral_sub hexp_abs_int (integrable_const 1), integral_const,
          probReal_univ, smul_eq_mul, one_mul] at hmono
        refine hmono.trans ?_
        have hexp_sub1 : ∫ ω, Real.exp (|Y ω| / α) ∂μ - 1 ≤ 1 := by linarith
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hexp_sub1 (by positivity : 0 ≤ 2 / 5 * (t * α) ^ (m + 2))
      have hf_sum_norm : Summable (fun m ↦ ∫ ω, ‖f m ω‖ ∂μ) :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hf_norm_le
          (((summable_nat_add_iff 2).mpr
            (summable_geometric_of_lt_one (mul_nonneg ht hα_pos.le) htα)).mul_left (2 / 5))
      have htsum_eq : ∫ ω, (∑' m : ℕ, f m ω) ∂μ = ∑' m : ℕ, ∫ ω, f m ω ∂μ :=
        (integral_tsum_of_summable_integral_norm hf_int hf_sum_norm).symm
      have htsum_int : Integrable (fun ω ↦ ∑' m : ℕ, f m ω) μ := by
        have heq_sub : (fun ω ↦ ∑' m : ℕ, f m ω) = fun ω ↦ Real.exp (t * Y ω) - 1 - t * Y ω := by
          ext ω
          have hsum := hasSum_real_exp_div' (t * Y ω)
          have h1 := hsum.summable.tsum_eq_zero_add
          have h2 := ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add
          rw [hsum.tsum_eq] at h1
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
            pow_one, Nat.factorial_one] at h1 h2
          linarith
        rw [heq_sub]
        exact (hint_exp.sub (integrable_const 1)).sub (hint_Y.const_mul t)
      have hmgf_decomp : mgf Y μ t = 1 + ∫ ω, (∑' m : ℕ, f m ω) ∂μ := by
        have heq_add : (fun ω ↦ Real.exp (t * Y ω)) =
            fun ω ↦ (1 + t * Y ω) + ∑' m : ℕ, f m ω := by
          ext ω
          have hsum := hasSum_real_exp_div' (t * Y ω)
          have h1 := hsum.summable.tsum_eq_zero_add
          have h2 := ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add
          rw [hsum.tsum_eq] at h1
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
            pow_one, Nat.factorial_one] at h1 h2
          linarith
        have hint_lin : Integrable (fun ω ↦ 1 + t * Y ω) μ :=
          (integrable_const 1).add (hint_Y.const_mul t)
        rw [mgf, heq_add, integral_add hint_lin htsum_int,
          integral_add (integrable_const 1) (hint_Y.const_mul t), integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_const_mul, hmean, mul_zero, add_zero]
      have hf_sum_int_le : ∑' m : ℕ, ∫ ω, f m ω ∂μ ≤
          (4 / 5 * α ^ 2) * t ^ 2 / (2 * (1 - α * t)) := by
        have hf_int_le : ∀ m : ℕ, ∫ ω, f m ω ∂μ ≤ 2 / 5 * (t * α) ^ (m + 2) := fun m ↦
          (le_abs_self _).trans
            ((abs_integral_le_integral_abs).trans
              (by simpa only [Real.norm_eq_abs] using hf_norm_le m))
        have hsum_f : Summable (fun m : ℕ ↦ ∫ ω, f m ω ∂μ) :=
          Summable.of_norm_bounded hf_sum_norm fun m ↦ by
            simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs
        have hsum_geom : Summable (fun m : ℕ ↦ 2 / 5 * (t * α) ^ (m + 2)) :=
          ((summable_nat_add_iff 2).mpr
            (summable_geometric_of_lt_one (mul_nonneg ht hα_pos.le) htα)).mul_left (2 / 5)
        have hgeom_val :
            ∑' m : ℕ, 2 / 5 * (t * α) ^ (m + 2) = (4 / 5 * α ^ 2) * t ^ 2 / (2 * (1 - α * t)) := by
          have hpow_eq : ∀ m : ℕ, 2 / 5 * (t * α) ^ (m + 2) =
              (2 / 5 * (t * α) ^ 2) * (t * α) ^ m := fun m ↦ by ring
          rw [tsum_congr hpow_eq, tsum_mul_left,
            tsum_geometric_of_lt_one (mul_nonneg ht hα_pos.le) htα]
          have hden : 1 - α * t ≠ 0 := by linarith
          field_simp [hden]
          ring
        exact (hsum_f.tsum_le_tsum hf_int_le hsum_geom).trans_eq hgeom_val
      rw [hmgf_decomp, htsum_eq]
      linarith [hf_sum_int_le, Real.add_one_le_exp ((4 / 5 * α ^ 2) * t ^ 2 / (2 * (1 - α * t)))]

/-- **Sub-gamma MGF bridge for centered `ψ_1` random variables**: if `Y` is `L^{ψ_1}(μ)` with
`∫ Y ∂μ = 0` and `‖Y‖_{ψ_1} ≤ α`, then `Y` satisfies `HasTwoSidedSubGammaMGF` with variance factor
`(4 / 5) α²` and scale parameter `α`. -/
theorem hasTwoSidedSubGammaMGF_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) :
    HasTwoSidedSubGammaMGF Y (Real.toNNReal (4 / 5 * α ^ 2)) (Real.toNNReal α) μ :=
  hasTwoSidedSubGammaMGF_iff.mpr
    ⟨hasSubGammaMGF_of_memOrliczPsi_one hY hmem hmean hα,
      hasSubGammaMGF_of_memOrliczPsi_one hY.neg hmem.neg (by simp [integral_neg, hmean])
        (by simpa only [psiOrliczNorm_neg] using hα)⟩

end SubGammaPsiOneBridge

/-! ### Stopped-sum martingale peeling over independent round blocks -/

section PeelingConcentration

variable {Ω κ : Type*} [MeasurableSpace Ω]

private lemma card_filter_lt_eq_min (B b : ℕ) :
    (Finset.univ.filter fun u : Fin B ↦ (u : ℕ) < b).card = min b B := by
  have hbij : (Finset.univ.filter fun u : Fin B ↦ (u : ℕ) < b).card =
      (Finset.range (min b B)).card := by
    refine Finset.card_bij (fun u _ ↦ (u : ℕ)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, lt_min_iff] at hu ⊢
      exact ⟨hu, u.isLt⟩
    · intro u₁ _ u₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range, lt_min_iff] at hk
      refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk.1
  rw [hbij, Finset.card_range]

private lemma sum_ite_lt_const {B b : ℕ} (hb : b ≤ B) (c : ℝ) :
    (∑ u : Fin B, if (u : ℕ) < b then c else 0) = (b : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_eq_min, Nat.min_eq_left hb,
    nsmul_eq_mul]

private def peelLo (B : ℕ) : ℕ → ℕ
  | 0 => B
  | j + 1 => (if peelLo B j < 4 then peelLo B j else 5 * peelLo B j / 4) + 1

private def peelHi (B j : ℕ) : ℕ :=
  if peelLo B j < 4 then peelLo B j else 5 * peelLo B j / 4

private lemma peelLo_succ (B j : ℕ) : peelLo B (j + 1) = peelHi B j + 1 := rfl

private lemma peelLo_le_peelHi (B j : ℕ) : peelLo B j ≤ peelHi B j := by
  dsimp only [peelHi]
  split_ifs <;> omega

private lemma peelLo_mono (B : ℕ) : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → peelLo B j₁ ≤ peelLo B j₂ := by
  intro j₁ j₂ h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((peelLo_le_peelHi B _).trans (Nat.le_succ _))

private lemma le_peelLo (B j : ℕ) : B ≤ peelLo B j :=
  peelLo_mono B (Nat.zero_le j)

private lemma four_mul_peelHi_le (B j : ℕ) : 4 * peelHi B j ≤ 5 * peelLo B j := by
  dsimp only [peelHi]
  split_ifs <;> omega

private lemma four_le_peelLo_three {B : ℕ} (hB : 0 < B) : 4 ≤ peelLo B 3 := by
  by_cases h1 : B = 1
  · subst h1; decide
  by_cases h2 : B = 2
  · subst h2; decide
  by_cases h3 : B = 3
  · subst h3; decide
  exact (by omega : 4 ≤ B).trans (le_peelLo B 3)

private lemma five_fourths_mul_le_peelLo_succ {B j : ℕ} (h4 : 4 ≤ peelLo B j) :
    (5 / 4 : ℝ) * (peelLo B j : ℝ) ≤ (peelLo B (j + 1) : ℝ) := by
  have heq : peelLo B (j + 1) = 5 * peelLo B j / 4 + 1 := by
    rw [peelLo_succ, peelHi, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [heq]
  have hnat : 5 * peelLo B j ≤ 4 * (5 * peelLo B j / 4 + 1) := by omega
  have hreal : (5 : ℝ) * (peelLo B j : ℝ) ≤ 4 * ((5 * peelLo B j / 4 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

private lemma pow_five_fourths_mul_le_peelLo {B : ℕ} (hB : 0 < B) (k : ℕ) :
    (5 / 4 : ℝ) ^ k * (B : ℝ) ≤ (peelLo B (3 + k) : ℝ) := by
  have h3 : (5 / 4 : ℝ) ^ k * (peelLo B 3 : ℝ) ≤ (peelLo B (3 + k) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have h4 : 4 ≤ peelLo B (3 + k) :=
          (four_le_peelLo_three hB).trans (peelLo_mono B (by omega))
        calc (5 / 4 : ℝ) ^ (k + 1) * (peelLo B 3 : ℝ)
            = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ k * (peelLo B 3 : ℝ)) := by ring
          _ ≤ (5 / 4 : ℝ) * (peelLo B (3 + k) : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ (peelLo B (3 + k + 1) : ℝ) := five_fourths_mul_le_peelLo_succ h4
  have hB3 : (B : ℝ) ≤ (peelLo B 3 : ℝ) := by exact_mod_cast le_peelLo B 3
  exact (mul_le_mul_of_nonneg_left hB3 (by positivity)).trans h3

private lemma mul_lt_peelLo {B : ℕ} (hB : 0 < B) (r : ℕ) : B * r < peelLo B (3 + 4 * r) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 4) (4 * r)
  have h14 : (1 + (1 / 4 : ℝ)) = 5 / 4 := by norm_num
  rw [h14] at hbern
  have hlt_real : ((B * r : ℕ) : ℝ) < (peelLo B (3 + 4 * r) : ℝ) := by
    calc ((B * r : ℕ) : ℝ) = (r : ℝ) * (B : ℝ) := by push_cast; ring
      _ < (1 + ((4 * r : ℕ) : ℝ) * (1 / 4)) * (B : ℝ) := by
          refine mul_lt_mul_of_pos_right ?_ hB_pos
          push_cast; linarith
      _ ≤ (5 / 4 : ℝ) ^ (4 * r) * (B : ℝ) := mul_le_mul_of_nonneg_right hbern hB_pos.le
      _ ≤ (peelLo B (3 + 4 * r) : ℝ) := pow_five_fourths_mul_le_peelLo hB (4 * r)
  exact_mod_cast hlt_real

private lemma exists_peel_interval {B : ℕ} :
    ∀ (J k : ℕ), B ≤ k → k < peelLo B J → ∃ j < J, peelLo B j ≤ k ∧ k ≤ peelHi B j
  | 0, k, hkB, hklt => absurd hklt (by simp [peelLo]; omega)
  | J + 1, k, hkB, hklt => by
      rw [peelLo_succ] at hklt
      by_cases hle : peelLo B J ≤ k
      · exact ⟨J, Nat.lt_succ_self J, hle, Nat.lt_succ_iff.mp hklt⟩
      · obtain ⟨j, hjJ, hlo, hhi⟩ :=
          exists_peel_interval J k hkB (lt_of_not_ge hle)
        exact ⟨j, hjJ.trans (Nat.lt_succ_self J), hlo, hhi⟩

omit [MeasurableSpace Ω] in
private lemma capped_sum_eq {m₂ : ℕ} (a : ℕ → Ω → ℕ) :
    ∀ (q : ℕ) (ω : Ω),
      (∑ p ∈ Finset.range q,
        let K_p := ∑ s ∈ Finset.range p, a s ω
        min (a p ω) (m₂ - min K_p m₂)) =
      min (∑ p ∈ Finset.range q, a p ω) m₂
  | 0, ω => by simp
  | q + 1, ω => by
      have ih := capped_sum_eq (m₂ := m₂) a q ω
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only
      rw [ih]
      omega

omit [MeasurableSpace Ω] in
private lemma capped_step_eq_of_sum_le {m₂ r : ℕ} (a : ℕ → Ω → ℕ) {ω : Ω}
    (hle : ∑ p ∈ Finset.range r, a p ω ≤ m₂) {q : ℕ} (hq : q < r) :
    min (a q ω) (m₂ - min (∑ p ∈ Finset.range q, a p ω) m₂) = a q ω := by
  have hsub : ∑ p ∈ Finset.range (q + 1), a p ω ≤ ∑ p ∈ Finset.range r, a p ω :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ] at hsub
  omega

private lemma supermartingale_capped_integral_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : κ → Ω → ℝ} (hZ_meas : ∀ x, Measurable (Z x)) (hZ_indep : iIndepFun Z μ)
    {Past : ℕ → Set κ} (hPast_mono : ∀ ⦃q₁ q₂ : ℕ⦄, q₁ ≤ q₂ → Past q₁ ⊆ Past q₂)
    {B : ℕ} {roundIdx : ℕ → Fin B → κ} (hRound_inj : ∀ q, Function.Injective (roundIdx q))
    (hRound_sub : ∀ q, Set.range (roundIdx q) ⊆ Past (q + 1))
    (hDisj : ∀ q, Disjoint (Past q) (Set.range (roundIdx q)))
    {mean : ℝ} {v₁ c₁ : ℝ≥0} {r : ℕ}
    (hSubG : ∀ q < r, ∀ u : Fin B,
      HasTwoSidedSubGammaMGF (fun ω ↦ Z (roundIdx q u) ω - mean) v₁ c₁ μ)
    {a : ℕ → Ω → ℕ} (ha_meas : ∀ q < r, Measurable[TauCeti.Probability.blockSigma Z (Past q)] (a q))
    (ha_le : ∀ q < r, ∀ ω, a q ω ≤ B)
    (m₂ : ℕ) {ψ : ℝ} (hψ : (c₁ : ℝ) * |ψ| < 1) :
    let a' : ℕ → Ω → ℕ := fun p ω ↦ min (a p ω) (m₂ - min (∑ s ∈ Finset.range p, a s ω) m₂)
    let K' : ℕ → Ω → ℕ := fun p ω ↦ ∑ s ∈ Finset.range p, a' s ω
    let S' : ℕ → Ω → ℝ := fun p ω ↦
      ∑ s ∈ Finset.range p, ∑ u : Fin B,
        if (u : ℕ) < a' s ω then Z (roundIdx s u) ω - mean else 0
    let θ : ℝ := (v₁ : ℝ) * ψ ^ 2 / (2 * (1 - (c₁ : ℝ) * |ψ|))
    let E : ℕ → Ω → ℝ := fun p ω ↦ Real.exp (ψ * S' p ω - (K' p ω : ℝ) * θ)
    ∀ q ≤ r, Integrable (E q) μ ∧ ∫ ω, E q ω ∂μ ≤ 1 := by
  intro a' K' S' θ E
  have ha'_le : ∀ p < r, ∀ ω, a' p ω ≤ B := fun p hp ω ↦ (min_le_left _ _).trans (ha_le p hp ω)
  have ha'_meas : ∀ p < r, Measurable[TauCeti.Probability.blockSigma Z (Past p)] (a' p) := by
    intro p hp
    have hKp : Measurable[TauCeti.Probability.blockSigma Z (Past p)]
        (fun ω ↦ ∑ s ∈ Finset.range p, a s ω) := by
      refine Finset.measurable_sum _ fun s hs ↦ ?_
      have hsp : s < p := Finset.mem_range.mp hs
      exact (ha_meas s (hsp.trans hp)).mono
        (TauCeti.Probability.blockSigma_mono (hPast_mono hsp.le)) le_rfl
    exact (ha_meas p hp).min (measurable_const.sub (hKp.min measurable_const))
  have hK'_meas : ∀ p ≤ r, Measurable[TauCeti.Probability.blockSigma Z (Past p)] (K' p) := by
    intro p hp
    refine Finset.measurable_sum _ fun s hs ↦ ?_
    have hsp : s < p := Finset.mem_range.mp hs
    exact (ha'_meas s (hsp.trans_le hp)).mono
      (TauCeti.Probability.blockSigma_mono (hPast_mono hsp.le)) le_rfl
  have hS'_meas : ∀ p ≤ r, Measurable[TauCeti.Probability.blockSigma Z (Past p)] (S' p) := by
    intro p hp
    refine Finset.measurable_sum _ fun s hs ↦ ?_
    have hsp : s < p := Finset.mem_range.mp hs
    have ha'_p : Measurable[TauCeti.Probability.blockSigma Z (Past p)] (a' s) :=
      (ha'_meas s (hsp.trans_le hp)).mono
        (TauCeti.Probability.blockSigma_mono (hPast_mono hsp.le)) le_rfl
    refine Finset.measurable_sum _ fun u _ ↦ ?_
    have hZ_p : Measurable[TauCeti.Probability.blockSigma Z (Past p)]
        (fun ω ↦ Z (roundIdx s u) ω - mean) := by
      have hZ_su : Measurable[TauCeti.Probability.blockSigma Z (Past p)] (Z (roundIdx s u)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem
          (hPast_mono (by omega : s + 1 ≤ p) (hRound_sub s ⟨u, rfl⟩))
      exact hZ_su.sub_const mean
    exact Measurable.ite (measurableSet_lt measurable_const ha'_p) hZ_p measurable_const
  have hE_meas : ∀ p ≤ r, Measurable[TauCeti.Probability.blockSigma Z (Past p)] (E p) := fun p hp ↦
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hS'_meas p hp)).sub
        ((measurable_from_top.comp (hK'_meas p hp)).mul measurable_const))
  intro q hq
  induction q with
  | zero =>
      have hE0 : E 0 = fun _ ↦ (1 : ℝ) := by
        ext ω; simp [E, S', K']
      rw [hE0]
      exact ⟨integrable_const 1, by simp⟩
  | succ q ih =>
      obtain ⟨hEq_int, hEq_le⟩ := ih (by omega : q ≤ r)
      have hqr : q < r := by omega
      let V : ℕ → Ω → ℝ := fun b ω ↦
        Real.exp (ψ * (∑ u : Fin B, if (u : ℕ) < b then Z (roundIdx q u) ω - mean else 0) -
          (b : ℝ) * θ)
      let U : ℕ → Ω → ℝ := fun b ω ↦ E q ω * (if a' q ω = b then 1 else 0)
      have hdecomp : E (q + 1) = fun ω ↦ ∑ b ∈ Finset.range (B + 1), U b ω * V b ω := by
        ext ω
        have ha'_mem : a' q ω ∈ Finset.range (B + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (ha'_le q hqr ω))
        calc E (q + 1) ω
            = E q ω * V (a' q ω) ω := by
              simp only [E, V, S', K', Finset.sum_range_succ, Nat.cast_add]
              rw [← Real.exp_add]
              congr 1
              ring
          _ = ∑ b ∈ Finset.range (B + 1), if a' q ω = b then E q ω * V b ω else 0 := by
              rw [Finset.sum_ite_eq_of_mem _ _ _ ha'_mem]
          _ = ∑ b ∈ Finset.range (B + 1), U b ω * V b ω := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hb : a' q ω = b
              · simp [U, hb]
              · simp [U, hb]
      have hU_meas : ∀ b : ℕ, Measurable[TauCeti.Probability.blockSigma Z (Past q)] (U b) :=
        fun b ↦ (hE_meas q (by omega)).mul
          (Measurable.ite (measurableSet_eq_fun (ha'_meas q hqr) measurable_const)
            measurable_const measurable_const)
      have hU_int : ∀ b : ℕ, Integrable (U b) μ := fun b ↦ by
        have hUm : AEStronglyMeasurable (U b) μ :=
          ((hU_meas b).mono (TauCeti.Probability.blockSigma_le _ fun x _ ↦ hZ_meas x)
            le_rfl).aestronglyMeasurable
        refine hEq_int.mono' hUm (ae_of_all _ fun ω ↦ ?_)
        dsimp only [U]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
          Real.norm_of_nonneg (by split_ifs <;> norm_num)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (by split_ifs <;> norm_num)
      have hV_meas : ∀ b : ℕ,
          Measurable[TauCeti.Probability.blockSigma Z (Set.range (roundIdx q))] (V b) := by
        intro b
        refine Real.continuous_exp.measurable.comp ?_
        refine ((measurable_const.mul (Finset.measurable_sum _ fun u _ ↦ ?_)).sub measurable_const)
        by_cases hu : (u : ℕ) < b
        · simp only [hu, ↓reduceIte]
          have hZ_qu : Measurable[TauCeti.Probability.blockSigma Z (Set.range (roundIdx q))]
              (Z (roundIdx q u)) :=
            TauCeti.Probability.measurable_blockSigma_of_mem ⟨u, rfl⟩
          exact hZ_qu.sub_const mean
        · simp only [hu, ↓reduceIte]
          exact measurable_const
      have hV_int_and_le : ∀ b ∈ Finset.range (B + 1), Integrable (V b) μ ∧ ∫ ω, V b ω ∂μ ≤ 1 := by
        intro b hb
        have hbB : b ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        let s_b : Finset (Fin B) := Finset.univ.filter fun u : Fin B ↦ (u : ℕ) < b
        let Y_q : Fin B → Ω → ℝ := fun u ω ↦ Z (roundIdx q u) ω - mean
        have hYq_indep : iIndepFun Y_q μ :=
          (hZ_indep.precomp (hRound_inj q)).comp (fun _ x ↦ x - mean)
            (fun _ ↦ measurable_id.sub_const _)
        have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ u ∈ s_b, Y_q u ω) (b • v₁) c₁ μ := by
          have hs := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hYq_indep (s := s_b)
            fun u _ ↦ hSubG q hqr u
          have hcard_b : ∑ _u ∈ s_b, v₁ = b • v₁ := by
            rw [Finset.sum_const, card_filter_lt_eq_min, Nat.min_eq_left hbB]
          have hsup_c : s_b.sup (fun _ ↦ c₁) ≤ c₁ := Finset.sup_le fun _ _ ↦ le_rfl
          rw [hcard_b] at hs
          exact hs.mono le_rfl hsup_c
        have hV_eq : V b = fun ω ↦ Real.exp (-((b : ℝ) * θ)) *
            Real.exp (ψ * ∑ u ∈ s_b, Y_q u ω) := by
          ext ω
          dsimp only [V, Y_q, s_b]
          rw [← Finset.sum_filter, ← Real.exp_add]
          congr 1; ring
        have hct' : ((c₁ : ℝ≥0) : ℝ) * |ψ| < 1 := hψ
        have hexp_int := hsum_sg.integrable_exp_mul hct'
        have hmgf_le := hsum_sg.mgf_le hct'
        rw [hV_eq]
        refine ⟨hexp_int.const_mul _, ?_⟩
        rw [integral_const_mul]
        change Real.exp (-((b : ℝ) * θ)) * mgf (fun ω ↦ ∑ u ∈ s_b, Y_q u ω) μ ψ ≤ 1
        have hprod : Real.exp (-((b : ℝ) * θ)) * mgf (fun ω ↦ ∑ u ∈ s_b, Y_q u ω) μ ψ ≤
            Real.exp (-((b : ℝ) * θ)) *
              Real.exp (((b • v₁ : ℝ≥0) : ℝ) * ψ ^ 2 / (2 * (1 - (c₁ : ℝ) * |ψ|))) :=
          mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)
        refine hprod.trans_eq ?_
        rw [← Real.exp_add, show -((b : ℝ) * θ) +
            ((b • v₁ : ℝ≥0) : ℝ) * ψ ^ 2 / (2 * (1 - (c₁ : ℝ) * |ψ|)) = 0 by
          dsimp [θ]
          rw [nsmul_eq_mul]
          ring, Real.exp_zero]
      have hUV_indep : ∀ b : ℕ, IndepFun (U b) (V b) μ := fun b ↦ by
        have hZ_sub : iIndepFun (fun i : ↥(Past q ∪ Set.range (roundIdx q)) ↦ Z i) μ :=
          hZ_indep.precomp Subtype.val_injective
        exact TauCeti.Probability.indepFun_of_measurable_blockSigma hZ_sub
          (fun x _ ↦ hZ_meas x) (hDisj q) (hU_meas b) (hV_meas b)
      have hUV_int : ∀ b ∈ Finset.range (B + 1), Integrable (fun ω ↦ U b ω * V b ω) μ :=
        fun b hb ↦ (hUV_indep b).integrable_mul (hU_int b) (hV_int_and_le b hb).1
      rw [hdecomp]
      refine ⟨integrable_finsetSum _ hUV_int, ?_⟩
      rw [integral_finsetSum _ hUV_int]
      have hterm_le : ∀ b ∈ Finset.range (B + 1),
          ∫ ω, U b ω * V b ω ∂μ ≤ ∫ ω, U b ω ∂μ := fun b hb ↦ by
        rw [(hUV_indep b).integral_fun_mul_eq_mul_integral
          (hU_int b).aestronglyMeasurable (hV_int_and_le b hb).1.aestronglyMeasurable]
        have hU_nn : 0 ≤ ∫ ω, U b ω ∂μ := integral_nonneg fun ω ↦ by
          dsimp [U]; split_ifs <;> positivity [Real.exp_nonneg]
        exact mul_le_of_le_one_right hU_nn (hV_int_and_le b hb).2
      calc ∑ b ∈ Finset.range (B + 1), ∫ ω, U b ω * V b ω ∂μ
          ≤ ∑ b ∈ Finset.range (B + 1), ∫ ω, U b ω ∂μ := Finset.sum_le_sum hterm_le
        _ = ∫ ω, (∑ b ∈ Finset.range (B + 1), U b ω) ∂μ :=
            (integral_finsetSum _ fun b _ ↦ hU_int b).symm
        _ = ∫ ω, E q ω ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            have ha'_mem : a' q ω ∈ Finset.range (B + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (ha'_le q hqr ω))
            dsimp only [U]
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_ite_eq_of_mem _ _ _ ha'_mem, mul_one]
        _ ≤ 1 := hEq_le

private lemma peeling_block_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : κ → Ω → ℝ} (hZ_meas : ∀ x, Measurable (Z x)) (hZ_indep : iIndepFun Z μ)
    {Past : ℕ → Set κ} (hPast_mono : ∀ ⦃q₁ q₂ : ℕ⦄, q₁ ≤ q₂ → Past q₁ ⊆ Past q₂)
    {B : ℕ} {roundIdx : ℕ → Fin B → κ} (hRound_inj : ∀ q, Function.Injective (roundIdx q))
    (hRound_sub : ∀ q, Set.range (roundIdx q) ⊆ Past (q + 1))
    (hDisj : ∀ q, Disjoint (Past q) (Set.range (roundIdx q)))
    {mean α : ℝ} (hα_pos : 0 < α) {r : ℕ}
    (hZ_mem : ∀ q < r, ∀ u : Fin B, MemOrliczPsi 1 (Z (roundIdx q u)) μ)
    (hZ_mean : ∀ q < r, ∀ u : Fin B, ∫ ω, Z (roundIdx q u) ω ∂μ = mean)
    (hZ_α : ∀ q < r, ∀ u : Fin B, psiOrliczNorm 1 (fun ω ↦ Z (roundIdx q u) ω - mean) μ ≤ α)
    {a : ℕ → Ω → ℕ} (ha_meas : ∀ q < r, Measurable[TauCeti.Probability.blockSigma Z (Past q)] (a q))
    (ha_le : ∀ q < r, ∀ ω, a q ω ≤ B)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm_ratio : 4 * m₂ ≤ 5 * m₁)
    {L : ℝ} (hL : 0 ≤ L) :
    let K : Ω → ℕ := fun ω ↦ ∑ q ∈ Finset.range r, a q ω
    let S : Ω → ℝ := fun ω ↦
      ∑ q ∈ Finset.range r, ∑ u : Fin B,
        if (u : ℕ) < a q ω then Z (roundIdx q u) ω - mean else 0
    μ.real {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ≤
      2 * Real.exp (-2 * L) := by
  intro K S
  let v₁ : ℝ≥0 := Real.toNNReal (4 / 5 * α ^ 2)
  let c₁ : ℝ≥0 := Real.toNNReal α
  have hv₁ : (v₁ : ℝ) = 4 / 5 * α ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hc₁ : (c₁ : ℝ) = α := Real.coe_toNNReal _ hα_pos.le
  have hSubG : ∀ q < r, ∀ u : Fin B,
      HasTwoSidedSubGammaMGF (fun ω ↦ Z (roundIdx q u) ω - mean) v₁ c₁ μ := fun q hqr u ↦ by
    have hZm := (hZ_meas (roundIdx q u)).sub_const mean
    have hmem_c : MemOrliczPsi 1 (fun ω ↦ Z (roundIdx q u) ω - mean) μ := by
      rw [← hZ_mean q hqr u]
      exact (psiOrliczNorm_sub_integral_le_two_mul le_rfl (hZ_meas _).aestronglyMeasurable
        (hZ_mem q hqr u)).1
    have hmean0 : ∫ ω, (Z (roundIdx q u) ω - mean) ∂μ = 0 := by
      rw [integral_sub ((hZ_mem q hqr u).integrable zero_lt_one (hZ_meas _).aestronglyMeasurable)
        (integrable_const mean), integral_const, probReal_univ, smul_eq_mul, one_mul,
        hZ_mean q hqr u, sub_self]
    exact hasTwoSidedSubGammaMGF_of_memOrliczPsi_one hZm.aestronglyMeasurable hmem_c hmean0
      (hZ_α q hqr u)
  let V : ℝ≥0 := m₂ • v₁
  have hm₂_pos : 0 < m₂ := by omega
  have hV_pos : 0 < V := by
    rw [← NNReal.coe_pos]
    simp only [V, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hv₁]
    positivity
  have hc₁_pos : 0 < c₁ := by
    rw [← NNReal.coe_pos, hc₁]
    exact hα_pos
  let thresh : ℝ := 2 * α * (√((m₁ : ℝ) * L) + L)
  have hthresh_nn : 0 ≤ thresh := by positivity
  let lam : ℝ := subGammaOptTilt V c₁ thresh
  have hlam_nn : 0 ≤ lam := subGammaOptTilt_nonneg hV_pos hc₁_pos hthresh_nn
  have hclam : (c₁ : ℝ) * lam < 1 := mul_subGammaOptTilt_lt_one hV_pos hc₁_pos hthresh_nn
  have hden_pos : 0 < 1 - (c₁ : ℝ) * lam := sub_pos.mpr hclam
  have h_rate_ge : 2 * L ≤ ((V : ℝ) / (c₁ : ℝ) ^ 2) *
      subGammaRate ((c₁ : ℝ) * thresh / (V : ℝ)) := by
    let q_s : ℝ := √(2 * (V : ℝ) * (2 * L)) + (c₁ : ℝ) * (2 * L)
    have hq_le : q_s ≤ thresh := by
      have hm_r : (4 : ℝ) * (m₂ : ℝ) ≤ 5 * (m₁ : ℝ) := by exact_mod_cast hm_ratio
      have hrad : 2 * (V : ℝ) * (2 * L) ≤ 4 * α ^ 2 * ((m₁ : ℝ) * L) := by
        simp only [V, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, hv₁]
        nlinarith [mul_nonneg hL (sq_nonneg α)]
      have hsqrt : √(2 * (V : ℝ) * (2 * L)) ≤ 2 * α * √((m₁ : ℝ) * L) := by
        calc √(2 * (V : ℝ) * (2 * L)) ≤ √((2 * α) ^ 2 * ((m₁ : ℝ) * L)) :=
              Real.sqrt_le_sqrt (by linarith)
          _ = 2 * α * √((m₁ : ℝ) * L) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      dsimp only [q_s, thresh]
      rw [hc₁]
      linarith
    have h2L_eq : 2 * L = ((V : ℝ) / (c₁ : ℝ) ^ 2) * subGammaRate ((c₁ : ℝ) * q_s / (V : ℝ)) :=
      (mul_subGammaRate_quantile_eq hV_pos hc₁_pos (by linarith : 0 ≤ 2 * L)).symm
    rw [h2L_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact strictMonoOn_subGammaRate.monotoneOn
      (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le (by positivity)) (by positivity))
  have hlegendre := subGammaOptTilt_legendre_eq hV_pos hc₁_pos hthresh_nn
  have hside : ∀ (sign : ℝ), |sign| = 1 →
      μ.real {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ thresh < sign * S ω} ≤ Real.exp (-2 * L) := by
    intro sign hsign
    have hψ_lt : (c₁ : ℝ) * |sign * lam| < 1 := by
      rwa [abs_mul, hsign, one_mul, abs_of_nonneg hlam_nn]
    obtain ⟨hE_int, hE_le⟩ := supermartingale_capped_integral_le hZ_meas hZ_indep hPast_mono
      hRound_inj hRound_sub hDisj hSubG ha_meas ha_le m₂ hψ_lt r le_rfl
    dsimp only at hE_int hE_le
    set a' : ℕ → Ω → ℕ := fun p ω ↦ min (a p ω) (m₂ - min (∑ s ∈ Finset.range p, a s ω) m₂)
    set K' : Ω → ℕ := fun ω ↦ ∑ s ∈ Finset.range r, a' s ω
    set S' : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range r, ∑ u : Fin B,
      if (u : ℕ) < a' s ω then Z (roundIdx s u) ω - mean else 0
    set θ : ℝ := (v₁ : ℝ) * (sign * lam) ^ 2 / (2 * (1 - (c₁ : ℝ) * |sign * lam|))
    set E_r : Ω → ℝ := fun ω ↦ Real.exp ((sign * lam) * S' ω - (K' ω : ℝ) * θ)
    have hθ_eq : θ = (v₁ : ℝ) * lam ^ 2 / (2 * (1 - (c₁ : ℝ) * lam)) := by
      dsimp only [θ]
      rw [abs_mul, hsign, one_mul, abs_of_nonneg hlam_nn, mul_pow,
        show sign ^ 2 = 1 from by rw [← sq_abs, hsign, one_pow], one_mul]
    have hθ_nn : 0 ≤ θ := by rw [hθ_eq]; exact div_nonneg (by positivity) (by linarith)
    have hsub_ev : {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ thresh < sign * S ω} ⊆
        {ω | Real.exp (2 * L) ≤ E_r ω} := by
      intro ω ⟨_, hKm₂, hS⟩
      simp only [Set.mem_ofPred_eq] at hKm₂ hS ⊢
      have hK'_le : K' ω ≤ m₂ := by
        change ∑ p ∈ Finset.range r, a' p ω ≤ m₂
        rw [capped_sum_eq]
        exact min_le_right _ _
      have hS'_eq : S' ω = S ω := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        have hpr : p < r := Finset.mem_range.mp hp
        rw [show a' p ω = a p ω from capped_step_eq_of_sum_le a hKm₂ hpr]
      have hK'_θ : (K' ω : ℝ) * θ ≤
          (V : ℝ) * lam ^ 2 / (2 * (1 - (c₁ : ℝ) * lam)) := by
        calc (K' ω : ℝ) * θ
            ≤ (m₂ : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK'_le) hθ_nn
          _ = (V : ℝ) * lam ^ 2 / (2 * (1 - (c₁ : ℝ) * lam)) := by
              rw [hθ_eq]
              simp only [V, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
              ring
      have hmul_S : lam * thresh ≤ (sign * lam) * S' ω := by
        rw [hS'_eq, show (sign * lam) * S ω = lam * (sign * S ω) by ring]
        exact mul_le_mul_of_nonneg_left hS.le hlam_nn
      refine Real.exp_le_exp.mpr ?_
      have hcomb : lam * thresh - (V : ℝ) * lam ^ 2 / (2 * (1 - (c₁ : ℝ) * lam)) ≤
          (sign * lam) * S' ω - (K' ω : ℝ) * θ := by linarith
      dsimp only [lam] at hcomb hlegendre
      linarith [h_rate_ge, hlegendre]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.exp_nonneg _) hE_int (Real.exp (2 * L))
    have hprob_le : μ.real {ω | Real.exp (2 * L) ≤ E_r ω} ≤ Real.exp (-2 * L) := by
      have h1 := (le_div_iff₀' (Real.exp_pos (2 * L))).mpr (hmarkov.trans hE_le)
      refine h1.trans_eq ?_
      rw [one_div, ← Real.exp_neg]
      ring_nf
    exact (measureReal_mono hsub_ev (measure_ne_top μ _)).trans hprob_le
  have hsub_tot :
      {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ⊆
      {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ thresh < 1 * S ω} ∪
      {ω | m₁ ≤ K ω ∧ K ω ≤ m₂ ∧ thresh < (-1) * S ω} := by
    intro ω ⟨h1, h2, hgt⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union] at h1 h2 hgt ⊢
    have hsqrt_le : √((m₁ : ℝ) * L) ≤ √((K ω : ℝ) * L) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hL)
    have hth_le : thresh ≤ 2 * α * (√((K ω : ℝ) * L) + L) :=
      mul_le_mul_of_nonneg_left (add_le_add hsqrt_le le_rfl) (by positivity)
    rcases lt_abs.mp (hth_le.trans_lt hgt) with hp | hn
    · exact Or.inl ⟨h1, h2, by simpa⟩
    · exact Or.inr ⟨h1, h2, by linarith⟩
  have hp_side := hside 1 (by norm_num)
  have hn_side := hside (-1) (by norm_num)
  exact (measureReal_mono hsub_tot (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hp_side hn_side).trans_eq (by ring)))

/-- **Stopped-sum peeling concentration inequality**: for an independent family `Z : κ → Ω → ℝ`,
an increasing sequence of coordinate blocks `Past q`, disjoint round blocks `roundIdx q : Fin B → κ`
with `range (roundIdx q) ⊆ Past (q + 1)`, and `blockSigma Z (Past q)`-measurable batch sizes
`a q ≤ B` whose cumulative count `K r = ∑ q < r, a q` satisfies `K r = 0 ∨ B ≤ K r`, the
empirical deviation exceeds `2 α (√(K r * L) + L)` (with `L = log (2 * (r + 1)^2)`) on
`{0 < K r}` with probability at most `1 / (r + 1)^2`. -/
theorem peeling_concentration_sum_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : κ → Ω → ℝ} (hZ_meas : ∀ x, Measurable (Z x)) (hZ_indep : iIndepFun Z μ)
    {Past : ℕ → Set κ} (hPast_mono : ∀ ⦃q₁ q₂ : ℕ⦄, q₁ ≤ q₂ → Past q₁ ⊆ Past q₂)
    {B : ℕ} {roundIdx : ℕ → Fin B → κ} (hRound_inj : ∀ q, Function.Injective (roundIdx q))
    (hRound_sub : ∀ q, Set.range (roundIdx q) ⊆ Past (q + 1))
    (hDisj : ∀ q, Disjoint (Past q) (Set.range (roundIdx q)))
    {mean α : ℝ} {r : ℕ}
    (hZ_mem : ∀ q < r, ∀ u : Fin B, MemOrliczPsi 1 (Z (roundIdx q u)) μ)
    (hZ_mean : ∀ q < r, ∀ u : Fin B, ∫ ω, Z (roundIdx q u) ω ∂μ = mean)
    (hZ_α : ∀ q < r, ∀ u : Fin B, psiOrliczNorm 1 (fun ω ↦ Z (roundIdx q u) ω - mean) μ ≤ α)
    {a : ℕ → Ω → ℕ} (ha_meas : ∀ q < r, Measurable[TauCeti.Probability.blockSigma Z (Past q)] (a q))
    (ha_le : ∀ q < r, ∀ ω, a q ω ≤ B)
    (hK_dich : ∀ ω, ∑ q ∈ Finset.range r, a q ω = 0 ∨ B ≤ ∑ q ∈ Finset.range r, a q ω) :
    let K : Ω → ℕ := fun ω ↦ ∑ q ∈ Finset.range r, a q ω
    let S : Ω → ℝ := fun ω ↦
      ∑ q ∈ Finset.range r, ∑ u : Fin B,
        if (u : ℕ) < a q ω then Z (roundIdx q u) ω - mean else 0
    let L : ℝ := Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2)
    μ.real {ω | 0 < K ω ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ≤
      1 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
  intro K S L
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  by_cases hr0 : r = 0
  · subst hr0
    have hempty : {ω | 0 < K ω ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} = ∅ := by
      ext ω; simp [K]
    rw [hempty, measureReal_empty]
    positivity
  by_cases hB0 : B = 0
  · subst hB0
    have hempty : {ω | 0 < K ω ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} = ∅ := by
      ext ω
      have hK0 : K ω = 0 := Finset.sum_eq_zero fun q hq ↦
        Nat.eq_zero_of_le_zero (ha_le q (Finset.mem_range.mp hq) ω)
      simp [hK0]
    rw [hempty, measureReal_empty]
    positivity
  have hB : 0 < B := Nat.pos_of_ne_zero hB0
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  rcases eq_or_lt_of_le (show 0 ≤ α from by
    let u0 : Fin B := ⟨0, hB⟩
    exact (psiOrliczNorm_nonneg 1 _ μ).trans (hZ_α 0 (by omega) u0)) with hα0 | hα_pos
  · have hzero : ∀ p ∈ (Finset.range r ×ˢ (Finset.univ : Finset (Fin B))),
        (fun ω ↦ Z (roundIdx p.1 p.2) ω - mean) =ᵐ[μ] 0 := by
      rintro ⟨q, u⟩ hqu
      have hqr : q < r := Finset.mem_range.mp (Finset.mem_product.mp hqu).1
      have hYm : AEStronglyMeasurable (fun ω ↦ Z (roundIdx q u) ω - mean) μ :=
        (hZ_meas _).sub_const mean |>.aestronglyMeasurable
      have hYmem : MemOrliczPsi 1 (fun ω ↦ Z (roundIdx q u) ω - mean) μ := by
        rw [← hZ_mean q hqr u]
        exact (psiOrliczNorm_sub_integral_le_two_mul le_rfl (hZ_meas _).aestronglyMeasurable
          (hZ_mem q hqr u)).1
      exact ae_eq_zero_of_psiOrliczNorm_one_eq_zero hYm hYmem
        (le_antisymm (hZ_α q hqr u |>.trans hα0.symm.le) (psiOrliczNorm_nonneg 1 _ μ))
    have hall := (eventually_all_finset (Finset.range r ×ˢ (Finset.univ : Finset (Fin B)))).mpr
      hzero
    have hS0 : S =ᵐ[μ] 0 := by
      filter_upwards [hall] with ω hω
      dsimp only [S, Pi.zero_apply]
      refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs
      · exact hω (q, u) (Finset.mem_product.mpr ⟨hq, Finset.mem_univ u⟩)
      · rfl
    have hnull : μ {ω | 0 < K ω ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hS0)
      intro heq
      dsimp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω heq
      have hgt0 : 0 < |S ω| := by
        have hz : 2 * α * (√((K ω : ℝ) * L) + L) = 0 := by rw [← hα0]; simp
        linarith [hω.2]
      rw [heq, abs_zero] at hgt0
      exact lt_irrefl 0 hgt0
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · have hL_pos : 0 < L := by
      dsimp only [L]
      have h1r : (1 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        push_cast
        nlinarith
      exact Real.log_pos h1r
    let J : ℕ := 3 + 4 * r
    have hcov : {ω | 0 < K ω ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ⊆
        ⋃ j ∈ Finset.range J,
          {ω | peelLo B j ≤ K ω ∧ K ω ≤ peelHi B j ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} := by
      intro ω ⟨hKpos, hS⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop] at hKpos hS ⊢
      have hKB : B ≤ K ω := (hK_dich ω).resolve_left hKpos.ne'
      have hK_le_Br : K ω ≤ B * r := by
        calc K ω = ∑ q ∈ Finset.range r, a q ω := rfl
          _ ≤ ∑ _q ∈ Finset.range r, B :=
              Finset.sum_le_sum fun q hq ↦ ha_le q (Finset.mem_range.mp hq) ω
          _ = B * r := by simp [Finset.sum_const, mul_comm]
      have hK_lt : K ω < peelLo B J := hK_le_Br.trans_lt (mul_lt_peelLo hB r)
      obtain ⟨j, hjJ, hlo, hhi⟩ := exists_peel_interval J (K ω) hKB hK_lt
      exact ⟨j, hjJ, hlo, hhi, hS⟩
    have hblock_le : ∀ j ∈ Finset.range J,
        μ.real {ω | peelLo B j ≤ K ω ∧ K ω ≤ peelHi B j ∧
            2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ≤
          2 * Real.exp (-2 * L) := fun j _ ↦
      peeling_block_tail hZ_meas hZ_indep hPast_mono hRound_inj hRound_sub hDisj hα_pos
        hZ_mem hZ_mean hZ_α ha_meas ha_le (hB.trans_le (le_peelLo B j))
        (peelLo_le_peelHi B j) (four_mul_peelHi_le B j) hL_pos.le
    have hunion := (measureReal_mono hcov (measure_ne_top μ _)).trans
      (measureReal_biUnion_finset_le (Finset.range J) fun j ↦
        {ω | peelLo B j ≤ K ω ∧ K ω ≤ peelHi B j ∧ 2 * α * (√((K ω : ℝ) * L) + L) < |S ω|})
    have hsum_le : ∑ j ∈ Finset.range J,
        μ.real {ω | peelLo B j ≤ K ω ∧ K ω ≤ peelHi B j ∧
            2 * α * (√((K ω : ℝ) * L) + L) < |S ω|} ≤
        (J : ℝ) * (2 * Real.exp (-2 * L)) := by
      calc ∑ j ∈ Finset.range J, _ ≤ ∑ _j ∈ Finset.range J, (2 * Real.exp (-2 * L)) :=
            Finset.sum_le_sum hblock_le
        _ = (J : ℝ) * (2 * Real.exp (-2 * L)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hexp_eq : 2 * Real.exp (-2 * L) = 1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 4) := by
      have h2r_pos : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
      dsimp only [L]
      rw [show -2 * Real.log (2 * ((r + 1 : ℕ) : ℝ) ^ 2) =
          Real.log ((2 * ((r + 1 : ℕ) : ℝ) ^ 2) ^ (-2 : ℝ)) by
        rw [Real.log_rpow h2r_pos], Real.exp_log (Real.rpow_pos_of_pos h2r_pos _)]
      norm_num
      have hz : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
      field_simp [hz]
    have hJ_le : (J : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
      have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      dsimp only [J]
      push_cast
      nlinarith
    refine hunion.trans (hsum_le.trans ?_)
    rw [hexp_eq]
    calc (J : ℝ) * (1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 4))
        ≤ (2 * ((r + 1 : ℕ) : ℝ) ^ 2) * (1 / (2 * ((r + 1 : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 1 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
          have hz : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
          field_simp [hz]

end PeelingConcentration

end Papers.arxiv_2502_00775

end
