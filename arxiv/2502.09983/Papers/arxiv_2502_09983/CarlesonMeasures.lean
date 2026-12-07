module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sui Huang, Xin Hu, "Toeplitz Operators on
   Fock Space $F_{\alpha}^{\infty}$", arXiv:2502.09983v1, https://arxiv.org/abs/2502.09983.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09983.PQFockCarleson

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# $(\infty, q)$ Fock-Carleson Measures

This module formalizes Section 2 (Theorems 2.5–2.8) of Sui Huang and Xin Hu,
*Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`), together with
constructive counterexamples to the non-uniform single-exponent formulations of Theorems 2.5
and 2.8.

## Main declarations

- `Papers.arxiv_2502_09983.isInftyQFockCarleson_iff_uniform_isPQFockCarleson` (Theorem 2.5)
- `Papers.arxiv_2502_09983.isInftyQFockCarleson_tfae` (Theorem 2.6)
- `Papers.arxiv_2502_09983.memLp_top_berezinMeasure_of_isInftyQFockCarleson` (Theorem 2.7)
- `Papers.arxiv_2502_09983.isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson`,
  `Papers.arxiv_2502_09983.isInftyQVanishingFockCarleson_iff_uniform_isPQVanishing` (Theorem 2.8)
- `Papers.arxiv_2502_09983.counterexample_theorem2_5`,
  `Papers.arxiv_2502_09983.counterexample_theorem2_8`

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Theorem 2.5 (`main.tex:229-250`): `isInftyQFockCarleson_iff_uniform_isPQFockCarleson`,
  `counterexample_theorem2_5`.
- Theorem 2.6 (`main.tex:257-313`): `isInftyQFockCarleson_tfae`.
- Theorem 2.7 (`main.tex:314-332`): `memLp_top_berezinMeasure_of_isInftyQFockCarleson`.
- Theorem 2.8 (`main.tex:333-350`): `isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson`,
  `isInftyQVanishingFockCarleson_iff_uniform_isPQVanishing`, `counterexample_theorem2_8`.

## Formalization Notes

- Theorems 2.5 (`main.tex:229-232`) and 2.8 (`main.tex:333-336`) omit the uniformity requirements
  across `p ≥ 1` (a uniform embedding constant `C > 0` in Theorem 2.5, and uniform convergence in
  Theorem 2.8). For `dμ(z) = (1 + ‖z‖ ^ 2)⁻¹ dA(z)`, `μ` has infinite total mass yet is a
  `(p, q)` vanishing Fock-Carleson measure and a `(p, q)` Fock-Carleson measure for every
  `p ≥ 1` and `q > 0`, while failing to be an `(∞, q)` Fock-Carleson or `(∞, q)` vanishing
  Fock-Carleson measure (`counterexample_theorem2_5`, `counterexample_theorem2_8`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2502_09983

/-! ### 1. $(\infty, q)$ Fock-Carleson and Vanishing Measures (Theorems 2.5–2.8) -/

private lemma memLp_count_one_iff_summable {u : ℕ → ℝ} (hu : ∀ k : ℕ, 0 ≤ u k) :
    Memℓp u 1 ↔ Summable u := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h1]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  have habs : (fun i : ℕ ↦ |u i|) = u := funext fun i ↦ abs_of_nonneg (hu i)
  rw [habs]

private lemma eLpNorm_eq_lintegral_rpow_enorm_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) μ = (∫⁻ x : α, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) := by
  have htr := eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf
  rwa [ENNReal.toReal_ofReal hq.le] at htr

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) = fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun x : α ↦ ∑ i ∈ insert a s, f i x) = fun x : α ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Theorem 2.6 (`main.tex:257-313`): for `α > 0`, `q > 0`, `t > 0`, and any planar `r`-lattice
`a`, `μ` being an `(∞, q)` Fock-Carleson measure is equivalent to `̃μ_t ∈ L¹(ℂ, dA)`,
`z ↦ μ(B(z, r)) ∈ L¹(ℂ, dA)`, and `{μ(B(a_k, r))} ∈ ℓ¹`. -/
theorem isInftyQFockCarleson_tfae {α q t r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (hq : 0 < q)
    (ht : 0 < t) (ha : IsRLattice r a) (μ : Measure ℂ) :
    List.TFAE
      [IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q),
       Complex.HasFiniteBerezinMeasure α t μ ∧ MemLp (Complex.berezinMeasure α t μ) 1 volume,
       IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z r)).toReal) 1 volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) 1] := by
  have h13 : List.TFAE
      [Complex.HasFiniteBerezinMeasure α t μ ∧ MemLp (Complex.berezinMeasure α t μ) 1 volume,
       IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z r)).toReal) 1 volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) 1] :=
    berezin_memLp_tfae hα ht ha.pos ha le_rfl μ
  have h4_to_1 : ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
      Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) 1) →
      IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q) := by
    rintro ⟨hball_fin, hℓ1⟩
    have : IsFiniteMeasure μ := Complex.isFiniteMeasure_of_memℓp_one ha hball_fin hℓ1
    let M : ℝ := (μ univ).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    let C : ℝ := (M + 1) ^ (1 / q)
    rw [isInftyQFockCarlesonMeasure_iff]
    refine ⟨C, by positivity, fun {f} hf ↦ ?_⟩
    have hm : AEStronglyMeasurable (Complex.fockWeightedAlpha α f) μ := by
      have hfc := hf.1.continuous
      have hc : Continuous (Complex.fockWeightedAlpha α f) := by
        change Continuous fun z : ℂ ↦ f z * (Complex.fockWeightAlpha α z : ℂ)
        fun_prop
      exact hc.aestronglyMeasurable
    rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_aux hm hq]
    have hfn_lt : Complex.fockAlphaENorm α ∞ f < ∞ := hf.fockAlphaENorm_lt_top
    have hpt : ∀ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ≤
        Complex.fockAlphaENorm α ∞ f ^ q := fun z ↦ by
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_apply, ← ENNReal.ofReal_toReal hfn_lt.ne]
      exact ENNReal.ofReal_le_ofReal (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf z)
    have hint_le : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ∂μ) ≤
        Complex.fockAlphaENorm α ∞ f ^ q * μ univ := by
      calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ∂μ)
          ≤ ∫⁻ _ : ℂ, Complex.fockAlphaENorm α ∞ f ^ q ∂μ := lintegral_mono hpt
        _ = Complex.fockAlphaENorm α ∞ f ^ q * μ univ := lintegral_const _
    have hμ_le : (μ univ) ^ (1 / q) ≤ ENNReal.ofReal C := by
      have hμ_eq : μ univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
      rw [hμ_eq, ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hM (by linarith) (by positivity))
    calc ((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ∂μ) ^ (1 / q))
        ≤ ((Complex.fockAlphaENorm α ∞ f ^ q * μ univ) ^ (1 / q)) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = (Complex.fockAlphaENorm α ∞ f ^ q) ^ (1 / q) * (μ univ) ^ (1 / q) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = Complex.fockAlphaENorm α ∞ f * (μ univ) ^ (1 / q) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
      _ ≤ Complex.fockAlphaENorm α ∞ f * ENNReal.ofReal C := mul_le_mul_right hμ_le _
      _ = ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f := mul_comm _ _
  have h1_to_4 : IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q) →
      ((∀ k : ℕ, μ (ball (a k) r) < ∞) ∧
        Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) 1) := by
    intro hcar
    rw [isInftyQFockCarlesonMeasure_iff] at hcar
    rcases hcar with ⟨C, hC, hbound⟩
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have hqtop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    have hball_fin : ∀ k : ℕ, μ (ball (a k) r) < ∞ := fun k ↦ by
      have hk_mem := Complex.memFockLp_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) (a k)
      have hk_norm := Complex.fockAlphaNorm_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) (a k)
      have hb := hbound _ hk_mem
      have hm_k : AEStronglyMeasurable
          (Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α (a k))) μ := by
        have hfc := hk_mem.1.continuous
        have hc : Continuous
            (Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α (a k))) := by
          change Continuous fun z : ℂ ↦
            Complex.fockNormKernelFun α (a k) z * (Complex.fockWeightAlpha α z : ℂ)
          fun_prop
        exact hc.aestronglyMeasurable
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        eLpNorm_eq_lintegral_rpow_enorm_aux hm_k hq] at hb
      have hk_enorm1 : Complex.fockAlphaENorm α ∞ (Complex.fockNormKernelFun α (a k)) = 1 := by
        have hlt := hk_mem.fockAlphaENorm_lt_top
        rw [← ENNReal.ofReal_toReal hlt.ne]
        change ENNReal.ofReal (Complex.fockAlphaNorm α ∞ (Complex.fockNormKernelFun α (a k))) = 1
        rw [hk_norm, ENNReal.ofReal_one]
      rw [hk_enorm1, mul_one] at hb
      have hpow_le : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
          (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ) ≤ ENNReal.ofReal (C ^ q) := by
        calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ)
            = (((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q) := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          _ ≤ ENNReal.ofReal C ^ q := ENNReal.rpow_le_rpow hb hq.le
          _ = ENNReal.ofReal (C ^ q) := ENNReal.ofReal_rpow_of_nonneg hC.le hq.le
      let c₀ : ℝ := Real.exp (-(α * q * r ^ 2 / 2))
      have hc₀ : 0 < c₀ := Real.exp_pos _
      have hlow : ENNReal.ofReal c₀ * μ (ball (a k) r) ≤
          ∫⁻ z : ℂ,
            ‖Complex.fockWeightedAlpha α (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ := by
        calc ENNReal.ofReal c₀ * μ (ball (a k) r)
            = ∫⁻ _ in ball (a k) r, ENNReal.ofReal c₀ ∂μ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ z in ball (a k) r, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ := by
                refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
                rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_fockNormKernelFun,
                  ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq.le, ← Real.exp_mul]
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                have hdist : ‖z - a k‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
                have hsq : ‖z - a k‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - a k)]
                nlinarith [mul_pos hα hq]
          _ ≤ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α
                (Complex.fockNormKernelFun α (a k)) z‖ₑ ^ q ∂μ :=
                setLIntegral_le_lintegral _ _
      by_contra hinf
      rw [not_lt, top_le_iff] at hinf
      have htop_le : ∞ ≤ ENNReal.ofReal (C ^ q) := by
        simpa [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀).ne'] using hlow.trans hpow_le
      exact ENNReal.coe_ne_top (top_le_iff.mp htop_le)
    refine ⟨hball_fin, ?_⟩
    rw [memLp_count_one_iff_summable (fun _ ↦ ENNReal.toReal_nonneg)]
    obtain ⟨κ, hκ, hrad⟩ := rademacher_lattice_lower_bound hα hq ha
    obtain ⟨M_lat, hM_lat, htsum⟩ := Complex.exists_tsum_exp_le_of_isPlanarLattice ha (half_pos hα)
    refine summable_of_sum_range_le (c := κ⁻¹ * (C * M_lat) ^ q)
      (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ ?_
    let F : Finset ℕ := Finset.range N
    let g : (F → Bool) → ℂ → ℂ := fun ε ↦
      ∑ k : F, (PolydiscHardy.radSign ℂ (ε k)) • Complex.fockNormKernelFun α (a k)
    have hg_bound : ∀ (ε : F → Bool) (z : ℂ),
        ‖g ε z‖ * Complex.fockWeightAlpha α z ≤ M_lat := fun ε z ↦ by
      have htri : ‖g ε z‖ ≤ ∑ k : F, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) *
          (Complex.fockWeightAlpha α z)⁻¹ := by
        simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        calc ‖∑ k : F, PolydiscHardy.radSign ℂ (ε k) * Complex.fockNormKernelFun α (a k) z‖
            ≤ ∑ k : F, ‖PolydiscHardy.radSign ℂ (ε k) * Complex.fockNormKernelFun α (a k) z‖ :=
                norm_sum_le _ _
          _ = ∑ k : F, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) * (Complex.fockWeightAlpha α z)⁻¹ := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [norm_mul, PolydiscHardy.norm_radSign, one_mul]
                have hw0 : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
                have hker := Complex.norm_fockWeightedAlpha_fockNormKernelFun α (a k) z
                rw [Complex.norm_fockWeightedAlpha_apply] at hker
                calc ‖Complex.fockNormKernelFun α (a k) z‖
                    = (‖Complex.fockNormKernelFun α (a k) z‖ * Complex.fockWeightAlpha α z) *
                        (Complex.fockWeightAlpha α z)⁻¹ := by field_simp [hw0.ne']
                  _ = Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) * (Complex.fockWeightAlpha α z)⁻¹ := by
                        rw [hker]
      have hw0 : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
      calc ‖g ε z‖ * Complex.fockWeightAlpha α z
          ≤ (∑ k : F, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) * (Complex.fockWeightAlpha α z)⁻¹) *
              Complex.fockWeightAlpha α z := mul_le_mul_of_nonneg_right htri hw0.le
        _ = ∑ k : F, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              field_simp [hw0.ne']
        _ = ∑ k ∈ F, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) :=
              Finset.sum_coe_sort F (fun k ↦ Real.exp (-(α / 2) * ‖z - a k‖ ^ 2))
        _ ≤ ∑' k : ℕ, Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) :=
              (htsum z).1.sum_le_tsum F (fun _ _ ↦ (Real.exp_pos _).le)
        _ ≤ M_lat := (htsum z).2
    have hg_mem : ∀ ε : F → Bool, Complex.MemFockLp α ∞ (g ε) := fun ε ↦ by
      have hg_diff : Differentiable ℂ (g ε) := Differentiable.sum fun k _ ↦
        (Complex.memFockLp_fockNormKernelFun hα (le_top : (1 : ℝ≥0∞) ≤ ∞) (a k)).1.const_smul _
      have hg_cont : Continuous (Complex.fockWeightedAlpha α (g ε)) := by
        have hfc := hg_diff.continuous
        change Continuous fun z : ℂ ↦ g ε z * (Complex.fockWeightAlpha α z : ℂ)
        fun_prop
      exact ⟨hg_diff, memLp_top_of_bound hg_cont.aestronglyMeasurable M_lat (.of_forall fun z ↦ by
        rw [Complex.norm_fockWeightedAlpha_apply]; exact hg_bound ε z)⟩
    have hg_norm : ∀ ε : F → Bool, Complex.fockAlphaNorm α ∞ (g ε) ≤ M_lat := fun ε ↦ by
      have henorm : Complex.fockAlphaENorm α ∞ (g ε) ≤ ENNReal.ofReal M_lat := by
        rw [Complex.fockAlphaENorm_top_eq_iSup α (hg_mem ε).1.continuous]
        refine iSup_le fun z ↦ ?_
        rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_apply]
        exact ENNReal.ofReal_le_ofReal (hg_bound ε z)
      calc Complex.fockAlphaNorm α ∞ (g ε)
          = (Complex.fockAlphaENorm α ∞ (g ε)).toReal := rfl
        _ ≤ (ENNReal.ofReal M_lat).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm
        _ = M_lat := ENNReal.toReal_ofReal hM_lat.le
    have hg_int : ∀ ε : F → Bool,
        Integrable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ ∧
        (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) ≤ (C * M_lat) ^ q := fun ε ↦ by
      have hb := hbound _ (hg_mem ε)
      have hm : AEStronglyMeasurable (Complex.fockWeightedAlpha α (g ε)) μ := by
        have hfc := (hg_mem ε).1.continuous
        have hc : Continuous (Complex.fockWeightedAlpha α (g ε)) := by
          change Continuous fun z : ℂ ↦ g ε z * (Complex.fockWeightAlpha α z : ℂ)
          fun_prop
        exact hc.aestronglyMeasurable
      have hlt_top : eLpNorm (Complex.fockWeightedAlpha α (g ε)) (ENNReal.ofReal q) μ < ∞ := by
        rw [← Complex.weightedFockLpENorm_def, ← weightedFockENorm_apply]
        exact hb.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg_mem ε).fockAlphaENorm_lt_top)
      have hint_q : Integrable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ := by
        have h1 := (integrable_norm_rpow_iff hm hq0 hqtop).mpr hlt_top
        rwa [ENNReal.toReal_ofReal hq.le] at h1
      refine ⟨hint_q, ?_⟩
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        eLpNorm_eq_lintegral_rpow_enorm_aux hm hq] at hb
      have hl_eq : ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) =
          ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ₑ ^ q ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_q
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun z ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
      have hpow : ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ) ≤
          ENNReal.ofReal ((C * M_lat) ^ q) := by
        calc ENNReal.ofReal (∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ)
            = (((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q) := by
                rw [hl_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ (g ε)) ^ q :=
                ENNReal.rpow_le_rpow hb hq.le
          _ ≤ (ENNReal.ofReal C * ENNReal.ofReal M_lat) ^ q := by
                refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) hq.le
                have hlt := (hg_mem ε).fockAlphaENorm_lt_top
                rw [← ENNReal.ofReal_toReal hlt.ne]
                exact ENNReal.ofReal_le_ofReal (hg_norm ε)
          _ = ENNReal.ofReal ((C * M_lat) ^ q) := by
                rw [← ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow
    have hrad_int : κ * ∑ k ∈ F, (μ (ball (a k) r)).toReal ≤ (C * M_lat) ^ q := by
      have hind_int : ∀ k ∈ F, Integrable ((ball (a k) r).indicator (fun _ ↦ (1 : ℝ))) μ :=
        fun k _ ↦ (integrableOn_const (hs := (hball_fin k).ne)).integrable_indicator
          measurableSet_ball
      have hsum_int : Integrable (fun z : ℂ ↦
          κ * ∑ k ∈ F, |(1 : ℝ)| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z) μ :=
        (integrable_finset_sum_aux F fun k hk ↦ (hind_int k hk).const_mul _).const_mul κ
      have hrhs_int : Integrable (fun z : ℂ ↦ ((2 : ℝ) ^ F.card)⁻¹ *
          ∑ ε : F → Bool, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q) μ :=
        (integrable_finset_sum_aux Finset.univ fun ε _ ↦ (hg_int ε).1).const_mul _
      have hint_mono := integral_mono hsum_int hrhs_int fun z ↦ by
        simpa [g, Complex.fockWeightedAlpha_apply] using hrad F (fun _ ↦ (1 : ℝ)) z
      rw [integral_const_mul,
        integral_finset_sum_aux F (fun k hk ↦ (hind_int k hk).const_mul _)] at hint_mono
      have hlhs_eq : (∑ k ∈ F, ∫ z : ℂ,
          |(1 : ℝ)| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z ∂μ) =
          ∑ k ∈ F, (μ (ball (a k) r)).toReal := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [integral_indicator measurableSet_ball, Measure.real]
      rw [hlhs_eq, integral_const_mul,
        integral_finset_sum_aux Finset.univ (fun ε _ ↦ (hg_int ε).1)] at hint_mono
      have hrhs_le : ((2 : ℝ) ^ F.card)⁻¹ *
          ∑ ε : F → Bool, ∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ ≤
          (C * M_lat) ^ q := by
        calc ((2 : ℝ) ^ F.card)⁻¹ *
                ∑ ε : F → Bool, ∫ z : ℂ, ‖Complex.fockWeightedAlpha α (g ε) z‖ ^ q ∂μ
            ≤ ((2 : ℝ) ^ F.card)⁻¹ * ∑ _ : F → Bool, (C * M_lat) ^ q :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun ε _ ↦ (hg_int ε).2) (by positivity)
          _ = (C * M_lat) ^ q := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
                field_simp [pow_ne_zero F.card (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact hint_mono.trans hrhs_le
    calc ∑ k ∈ Finset.range N, (μ (ball (a k) r)).toReal
        = κ⁻¹ * (κ * ∑ k ∈ F, (μ (ball (a k) r)).toReal) := by
            dsimp only [F]; field_simp [hκ.ne']
      _ ≤ κ⁻¹ * (C * M_lat) ^ q := mul_le_mul_of_nonneg_left hrad_int (by positivity)
  tfae_have 4 → 1 := h4_to_1
  tfae_have 1 → 4 := h1_to_4
  tfae_have 2 ↔ 3 := h13.out 1 2
  tfae_have 3 ↔ 4 := h13.out 2 3
  tfae_finish

/-- Theorem 2.7 (`main.tex:314-332`): if `μ` is an `(∞, q)` Fock-Carleson measure (`0 < α`,
`0 < q`), then `μ` is finite and `\tilde{μ}_t ∈ L^∞(ℂ, dA)` for every `t > 0`. -/
theorem memLp_top_berezinMeasure_of_isInftyQFockCarleson {α q t : ℝ} (hα : 0 < α)
    (hq : 0 < q) (ht : 0 < t) {μ : Measure ℂ}
    (hcar : IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q)) :
    IsFiniteMeasure μ ∧ Complex.HasFiniteBerezinMeasure α t μ ∧
      MemLp (Complex.berezinMeasure α t μ) ∞ volume := by
  obtain ⟨hfin_ber, hmem_l1⟩ :=
    ((isInftyQFockCarleson_tfae hα hq ht
      (Complex.isPlanarLattice_planarGridLattice zero_lt_one) μ).out 1 2).mp hcar
  have : IsFiniteMeasure μ :=
    Complex.isFiniteMeasure_of_memLp_one_berezinMeasure hα ht hfin_ber hmem_l1
  refine ⟨this, hfin_ber, ?_⟩
  refine memLp_top_of_bound
    (hfin_ber.continuous_berezinMeasure (by positivity)).aestronglyMeasurable
    ((α / π) * (μ univ).toReal) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Complex.berezinMeasure_nonneg hα.le t μ z),
    Complex.berezinMeasure_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (∫ w : ℂ, Real.exp (-(α * t / 2) * ‖z - w‖ ^ 2) ∂μ)
      ≤ ∫ _ : ℂ, (1 : ℝ) ∂μ :=
          integral_mono ((Complex.hasFiniteBerezinMeasure_iff α t μ).mp hfin_ber z)
            (integrable_const 1) fun w ↦ by
            rw [Real.exp_le_one_iff]; nlinarith [mul_pos hα ht, sq_nonneg ‖z - w‖]
    _ = (μ univ).toReal := by simp [Measure.real]

/-- Theorem 2.5 (`main.tex:229-250`): `μ` is an `(∞, q)` Fock-Carleson measure if and only if
`μ` is a `(p, q)` Fock-Carleson measure with a uniform constant `C > 0` across all `p ≥ 1`. -/
theorem isInftyQFockCarleson_iff_uniform_isPQFockCarleson {α q : ℝ} (hα : 0 < α)
    (hq : 0 < q) (μ : Measure ℂ) :
    IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q) ↔
      ∃ C > 0, ∀ (p : ℝ), 1 ≤ p → ∀ {f : ℂ → ℂ}, Complex.MemFockLp α (ENNReal.ofReal p) f →
        weightedFockENorm α μ (ENNReal.ofReal q) f ≤
          ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C, hC, fun p hp {f} hf ↦ ?_⟩
    have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    have hf_top : Complex.MemFockLp α ∞ f := hf.mono hα hp1 le_top
    have hnorm_le :
        Complex.fockAlphaENorm α ∞ f ≤ Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
      have h1 := Complex.fockAlphaNorm_top_le hα hp1 hf
      rw [← ENNReal.ofReal_toReal hf_top.fockAlphaENorm_lt_top.ne,
        ← ENNReal.ofReal_toReal hf.fockAlphaENorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal h1
    exact (hbound _ hf_top).trans (mul_le_mul_right hnorm_le _)
  · rintro ⟨C, hC, hunif⟩
    refine ⟨C, hC, fun {f} hf ↦ ?_⟩
    let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
    have hr0 : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
      dsimp only [r]
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hr1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
      dsimp only [r]; linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity]
    let fn : ℕ → ℂ → ℂ := fun n ↦ Complex.fockRadialDilate (r n) f
    have hm_fn : ∀ n : ℕ, AEStronglyMeasurable (Complex.fockWeightedAlpha α (fn n)) μ := fun n ↦ by
      have hfc := ((Complex.memFockLp_one_fockRadialDilate hα (hr0 n) (hr1 n) hf).1).continuous
      have hc : Continuous (Complex.fockWeightedAlpha α (fn n)) := by
        change Continuous fun z : ℂ ↦ fn n z * (Complex.fockWeightAlpha α z : ℂ)
        fun_prop
      exact hc.aestronglyMeasurable
    have hfn_bound : ∀ n : ℕ,
        weightedFockENorm α μ (ENNReal.ofReal q) (fn n) ≤
          ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f := fun n ↦ by
      have hf1 : Complex.MemFockLp α 1 (fn n) :=
        Complex.memFockLp_one_fockRadialDilate hα (hr0 n) (hr1 n) hf
      have hlim_norm : Tendsto
          (fun m : ℕ ↦ Complex.fockAlphaENorm α (ENNReal.ofReal ((m : ℝ) + 1)) (fn n))
          atTop (𝓝 (Complex.fockAlphaENorm α ∞ (fn n))) := by
        have hidx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
        have hreal :=
          (tendsto_fockNorm_atTop_of_memFockLp hα le_rfl ENNReal.one_ne_top hf1).comp hidx
        have hf_top_n : Complex.MemFockLp α ∞ (fn n) := hf1.mono hα le_rfl le_top
        have hconv : Tendsto
            (fun m : ℕ ↦
              ENNReal.ofReal (Complex.fockAlphaNorm α (ENNReal.ofReal ((m : ℝ) + 1)) (fn n)))
            atTop (𝓝 (Complex.fockAlphaENorm α ∞ (fn n))) := by
          rw [← ENNReal.ofReal_toReal hf_top_n.fockAlphaENorm_lt_top.ne]
          exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
        refine hconv.congr' ?_
        filter_upwards with m
        have hpm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((m : ℝ) + 1) := by simp
        exact ENNReal.ofReal_toReal (hf1.mono hα le_rfl hpm1).fockAlphaENorm_lt_top.ne
      have hstep : ∀ m : ℕ, weightedFockENorm α μ (ENNReal.ofReal q) (fn n) ≤
          ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal ((m : ℝ) + 1)) (fn n) :=
        fun m ↦ by
          have hpm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
          have hpm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((m : ℝ) + 1) := by simp
          exact hunif ((m : ℝ) + 1) hpm (hf1.mono hα le_rfl hpm1)
      have hf_top_n : Complex.MemFockLp α ∞ (fn n) := hf1.mono hα le_rfl le_top
      have hmul_lim : Tendsto
          (fun m : ℕ ↦
            ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal ((m : ℝ) + 1)) (fn n))
          atTop (𝓝 (ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ (fn n))) :=
        ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hf_top_n.fockAlphaENorm_lt_top.ne)
          hlim_norm (Or.inr ENNReal.ofReal_ne_top)
      have hfn_le_top : weightedFockENorm α μ (ENNReal.ofReal q) (fn n) ≤
          ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ (fn n) :=
        ge_of_tendsto' hmul_lim hstep
      have hrad_le : Complex.fockAlphaENorm α ∞ (fn n) ≤ Complex.fockAlphaENorm α ∞ f := by
        have h1 := Complex.fockAlphaNorm_top_fockRadialDilate_le hα (hr0 n) (hr1 n).le hf
        rw [← ENNReal.ofReal_toReal hf_top_n.fockAlphaENorm_lt_top.ne,
          ← ENNReal.ofReal_toReal hf.fockAlphaENorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal h1
      exact hfn_le_top.trans (mul_le_mul_right hrad_le _)
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
    have hpt_lim : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q)
        atTop (𝓝 (‖Complex.fockWeightedAlpha α f z‖ₑ ^ q)) := fun z ↦ by
      have hfn_z : Tendsto (fun n : ℕ ↦ fn n z) atTop (𝓝 (f z)) := by
        have hmul : Tendsto (fun n : ℕ ↦ (r n : ℂ) * z) atTop (𝓝 ((1 : ℂ) * z)) :=
          ((Complex.continuous_ofReal.tendsto 1).comp hr_lim).mul tendsto_const_nhds
        rw [one_mul] at hmul
        exact (hf.1.continuous.tendsto z).comp hmul
      have hw_z : Tendsto (fun n : ℕ ↦ Complex.fockWeightedAlpha α (fn n) z) atTop
          (𝓝 (Complex.fockWeightedAlpha α f z)) := by
        simp only [Complex.fockWeightedAlpha_apply]
        exact hfn_z.mul tendsto_const_nhds
      exact (ENNReal.continuous_rpow_const.tendsto _).comp
        (continuous_eNorm.tendsto _ |>.comp hw_z)
    have hfatou : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ∂μ) ≤
        liminf (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q ∂μ) atTop := by
      have hliminf_eq : (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q) =
          fun z : ℂ ↦ liminf (fun n : ℕ ↦ ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q) atTop := by
        ext z; exact (hpt_lim z).liminf_eq.symm
      rw [hliminf_eq]
      refine lintegral_liminf_le' fun n ↦ ((hm_fn n).eNorm).pow_const q
    have hliminf_le :
        liminf (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q ∂μ) atTop ≤
          (ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f) ^ q := by
      refine liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_)
      have hn := hfn_bound n
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
        eLpNorm_eq_lintegral_rpow_enorm_aux (hm_fn n) hq] at hn
      calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q ∂μ)
          = (((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (fn n) z‖ₑ ^ q ∂μ) ^ (1 / q)) ^ q) := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f) ^ q := ENNReal.rpow_le_rpow hn hq.le
    have hm_f : AEStronglyMeasurable (Complex.fockWeightedAlpha α f) μ := by
      have hfc := hf.1.continuous
      have hc : Continuous (Complex.fockWeightedAlpha α f) := by
        change Continuous fun z : ℂ ↦ f z * (Complex.fockWeightAlpha α z : ℂ)
        fun_prop
      exact hc.aestronglyMeasurable
    rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_aux hm_f hq]
    calc ((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α f z‖ₑ ^ q ∂μ) ^ (1 / q))
        ≤ (((ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f) ^ q) ^ (1 / q)) :=
            ENNReal.rpow_le_rpow (hfatou.trans hliminf_le) (by positivity)
      _ = ENNReal.ofReal C * Complex.fockAlphaENorm α ∞ f := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Theorem 2.8, part 1 (`main.tex:333-350`): `μ` is an `(∞, q)` vanishing Fock-Carleson measure
if and only if `μ` is an `(∞, q)` Fock-Carleson measure (`0 < α`, `0 < q`). -/
theorem isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson {α q : ℝ} (hα : 0 < α)
    (hq : 0 < q) (μ : Measure ℂ) :
    IsInftyQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal q) ↔
      IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q) := by
  constructor
  · exact isFockCarlesonMeasure_of_isPQVanishing hα ENNReal.top_ne_zero
  · intro hcar
    obtain ⟨hfin, _, _⟩ := memLp_top_berezinMeasure_of_isInftyQFockCarleson hα hq one_pos hcar
    have : IsFiniteMeasure μ := hfin
    rw [isInftyQVanishingFockCarlesonMeasure_iff]
    intro f hf
    rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
    let M₁ : ℝ := max M 0
    have hM₁ : 0 ≤ M₁ := le_max_right M 0
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    let ε₁ : ℝ := if ε = ∞ then 1 else min 1 (ε.toReal / 2)
    have hε₁_pos : 0 < ε₁ := by
      dsimp only [ε₁]; split_ifs with hinf
      · exact zero_lt_one
      · have : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf
        positivity
    have hε₁_lt : ENNReal.ofReal ε₁ < ε := by
      dsimp only [ε₁]; split_ifs with hinf
      · rw [hinf]; exact ENNReal.ofReal_lt_top
      · have hpos_tr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hinf
        calc ENNReal.ofReal (min 1 (ε.toReal / 2))
            ≤ ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ < ENNReal.ofReal ε.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos_tr).mpr (by linarith)
          _ = ε := ENNReal.ofReal_toReal hinf
    let ε₀ : ℝ≥0∞ := ENNReal.ofReal (ε₁ ^ q)
    have hε₀_pos : 0 < ε₀ := ENNReal.ofReal_pos.mpr (by positivity)
    have hε₀_fin : ε₀ ≠ ∞ := ENNReal.ofReal_ne_top
    have hε₀_lt : ε₀ < ε ^ q := by
      dsimp only [ε₀]
      rw [← ENNReal.ofReal_rpow_of_nonneg hε₁_pos.le hq.le]
      exact ENNReal.rpow_lt_rpow hε₁_lt hq
    let δ_out : ℝ≥0∞ := ε₀ / (2 * ENNReal.ofReal ((M₁ + 1) ^ q))
    have hδ_out_pos : 0 < δ_out :=
      ENNReal.div_pos hε₀_pos.ne'
        (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞) ENNReal.ofReal_ne_top)
    have huniv_eq : (⋃ m : ℕ, ball (0 : ℂ) ((m : ℝ) + 1)) = univ := by
      ext z; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      exact ⟨⌈‖z‖⌉₊, by linarith [Nat.le_ceil ‖z‖]⟩
    have hmon : Monotone (fun m : ℕ ↦ ball (0 : ℂ) ((m : ℝ) + 1)) := fun i j hij ↦
      ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hlim_ball : Tendsto (fun m : ℕ ↦ μ (ball (0 : ℂ) ((m : ℝ) + 1))) atTop (𝓝 (μ univ)) := by
      rw [← huniv_eq]; exact tendsto_measure_iUnion_atTop hmon
    have hlim_compl : Tendsto (fun m : ℕ ↦ μ (ball (0 : ℂ) ((m : ℝ) + 1))ᶜ) atTop (𝓝 0) := by
      have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hlim_ball (Or.inl (measure_ne_top μ univ))
      rw [tsub_self] at hsub
      refine hsub.congr fun m ↦ ?_
      rw [measure_compl measurableSet_ball (measure_ne_top μ _)]
    obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.mp hlim_compl δ_out hδ_out_pos).exists
    let B : Set ℂ := closedBall (0 : ℂ) ((R : ℝ) + 1)
    have hB_cpt : IsCompact B := isCompact_closedBall 0 ((R : ℝ) + 1)
    have hunif_B := (tendstoLocallyUniformly_iff_forall_isCompact.mp hf_loc) B hB_cpt
    rw [Metric.tendstoUniformlyOn_iff] at hunif_B
    let η : ℝ := ((ε₀.toReal / (2 * ((μ univ).toReal + 1))) ^ (1 / q))
    have hη_pos : 0 < η := by
      have hpos1 : 0 < ε₀.toReal := ENNReal.toReal_pos hε₀_pos.ne' hε₀_fin
      positivity
    filter_upwards [hunif_B η hη_pos] with n hn
    have hm_n : AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) μ := by
      have hfc := (hf_mem n).1.continuous
      have hc : Continuous (Complex.fockWeightedAlpha α (f n)) := by
        change Continuous fun z : ℂ ↦ f n z * (Complex.fockWeightAlpha α z : ℂ)
        fun_prop
      exact hc.aestronglyMeasurable
    rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_aux hm_n hq]
    have hsplit : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) =
        (∫⁻ z in ball (0 : ℂ) ((R : ℝ) + 1), ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) +
        (∫⁻ z in (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ,
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) :=
      (lintegral_add_compl _ measurableSet_ball).symm
    have hin_le : (∫⁻ z in ball (0 : ℂ) ((R : ℝ) + 1),
        ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ≤ ε₀ / 2 := by
      have hpt_in : ∀ z ∈ ball (0 : ℂ) ((R : ℝ) + 1),
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤ ENNReal.ofReal (η ^ q) := fun z hz ↦ by
        have hzB : z ∈ B := ball_subset_closedBall hz
        have hfz_lt : ‖f n z‖ < η := by simpa [dist_zero_left] using hn z hzB
        have hw_nn : 0 ≤ ‖f n z‖ * Complex.fockWeightAlpha α z :=
          mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α z)
        rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_apply,
          ENNReal.ofReal_rpow_of_nonneg hw_nn hq.le]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hw_nn ?_ hq.le)
        calc ‖f n z‖ * Complex.fockWeightAlpha α z
            ≤ ‖f n z‖ * 1 :=
                mul_le_mul_of_nonneg_left (Complex.fockWeightAlpha_le_one hα.le z) (norm_nonneg _)
          _ ≤ η := by linarith
      calc (∫⁻ z in ball (0 : ℂ) ((R : ℝ) + 1), ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ)
          ≤ ∫⁻ _ in ball (0 : ℂ) ((R : ℝ) + 1), ENNReal.ofReal (η ^ q) ∂μ :=
              setLIntegral_mono' measurableSet_ball hpt_in
        _ = ENNReal.ofReal (η ^ q) * μ (ball (0 : ℂ) ((R : ℝ) + 1)) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (η ^ q) * μ univ :=
              mul_le_mul_right (measure_mono (subset_univ _)) _
        _ ≤ ε₀ / 2 := by
              have hηq : η ^ q = ε₀.toReal / (2 * ((μ univ).toReal + 1)) := by
                dsimp only [η]
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
              rw [hηq, ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hε₀_fin,
                ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos zero_lt_two]
              refine ENNReal.ofReal_le_ofReal ?_
              simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
              have hpos1 : 0 ≤ ε₀.toReal := ENNReal.toReal_nonneg
              nlinarith [ENNReal.toReal_nonneg (a := μ univ)]
    have hout_le : (∫⁻ z in (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ,
        ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ≤ ε₀ / 2 := by
      have hpt_out : ∀ z ∈ (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ,
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤
          ENNReal.ofReal ((M₁ + 1) ^ q) := fun z _ ↦ by
        have hw_nn : 0 ≤ ‖f n z‖ * Complex.fockWeightAlpha α z :=
          mul_nonneg (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α z)
        rw [← ofReal_norm, Complex.norm_fockWeightedAlpha_apply,
          ENNReal.ofReal_rpow_of_nonneg hw_nn hq.le]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hw_nn ?_ hq.le)
        have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) z).trans
          ((hM n).trans (le_max_left M 0))
        linarith
      calc (∫⁻ z in (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ,
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ)
          ≤ ∫⁻ _ in (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ, ENNReal.ofReal ((M₁ + 1) ^ q) ∂μ :=
              setLIntegral_mono' measurableSet_ball.compl hpt_out
        _ = ENNReal.ofReal ((M₁ + 1) ^ q) * μ (ball (0 : ℂ) ((R : ℝ) + 1))ᶜ :=
              setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((M₁ + 1) ^ q) * δ_out := mul_le_mul_right hR _
        _ = ε₀ / 2 := by
              dsimp only [δ_out]
              have ha0 : ENNReal.ofReal ((M₁ + 1) ^ q) ≠ 0 :=
                (ENNReal.ofReal_pos.mpr (by positivity)).ne'
              have hatop : ENNReal.ofReal ((M₁ + 1) ^ q) ≠ ∞ := ENNReal.ofReal_ne_top
              rw [ENNReal.div_eq_inv_mul,
                ENNReal.mul_inv (Or.inl (by simp)) (Or.inr ha0),
                mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ← mul_assoc,
                ENNReal.mul_inv_cancel ha0 hatop, one_mul, mul_comm, ← div_eq_mul_inv]
    have htot_lt : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) < ε ^ q := by
      rw [hsplit]
      exact (add_le_add hin_le hout_le).trans_lt (by rw [ENNReal.add_halves]; exact hε₀_lt)
    calc ((∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ^ (1 / q))
        ≤ (ε ^ q) ^ (1 / q) := (ENNReal.rpow_lt_rpow htot_lt (by positivity)).le
      _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Theorem 2.8, part 2 (`main.tex:333-350`): `μ` is an `(∞, q)` vanishing Fock-Carleson measure
if and only if `μ` satisfies uniform `(p, q)` vanishing across all `1 ≤ p < ∞`. -/
theorem isInftyQVanishingFockCarleson_iff_uniform_isPQVanishing {α q : ℝ} (hα : 0 < α)
    (hq : 0 < q) (μ : Measure ℂ) :
    IsInftyQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal q) ↔
      ∀ ε > 0, ∀ M > 0, ∃ δ > 0, ∃ R > 0, ∀ (p : ℝ), 1 ≤ p → ∀ {f : ℂ → ℂ},
        Complex.MemFockLp α (ENNReal.ofReal p) f →
        Complex.fockAlphaNorm α (ENNReal.ofReal p) f ≤ M →
        (∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ δ) →
        weightedFockENorm α μ (ENNReal.ofReal q) f ≤ ENNReal.ofReal ε := by
  constructor
  · intro hvan ε hε M hM
    by_contra hnot
    push Not at hnot
    have hex : ∀ n : ℕ, ∃ p : ℝ, 1 ≤ p ∧ ∃ f : ℂ → ℂ,
        Complex.MemFockLp α (ENNReal.ofReal p) f ∧
        Complex.fockAlphaNorm α (ENNReal.ofReal p) f ≤ M ∧
        (∀ z ∈ closedBall (0 : ℂ) ((n : ℝ) + 1), ‖f z‖ ≤ ((n : ℝ) + 1)⁻¹) ∧
        ENNReal.ofReal ε < weightedFockENorm α μ (ENNReal.ofReal q) f := fun n ↦
      hnot (((n : ℝ) + 1)⁻¹) (by positivity) ((n : ℝ) + 1) (by positivity)
    choose p hp f hf_mem hf_norm hf_ball hf_gt using hex
    have hf_bln : BoundedLocallyNull α ∞ f := by
      refine ⟨fun n ↦ (hf_mem n).mono hα
        (by simpa using ENNReal.ofReal_le_ofReal (hp n)) le_top,
        ⟨M, fun n ↦ ?_⟩, ?_⟩
      · have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p n) := by
          simpa using ENNReal.ofReal_le_ofReal (hp n)
        exact (Complex.fockAlphaNorm_top_le hα hp1 (hf_mem n)).trans (hf_norm n)
      · rw [tendstoLocallyUniformly_iff_forall_isCompact]
        intro K hK
        obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
        filter_upwards [(tendsto_order.mp hinv_lim).2 η hη,
          eventually_ge_atTop ⌈max R₀ 0⌉₊] with n hn_lt hn_R z hz
        rw [Pi.zero_apply, dist_zero_left]
        have hz_ball : z ∈ closedBall (0 : ℂ) ((n : ℝ) + 1) := by
          rw [mem_closedBall, dist_zero_right]
          have hzR : ‖z‖ ≤ max R₀ 0 :=
            (mem_closedBall_zero_iff.mp (hKR₀ hz)).trans (le_max_left R₀ 0)
          have hnR' : max R₀ 0 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_R)
          linarith
        exact (hf_ball n z hz_ball).trans_lt hn_lt
    have hlim0 := (isInftyQVanishingFockCarlesonMeasure_iff α μ (ENNReal.ofReal q)).mp hvan f hf_bln
    have hnot_le := ge_of_tendsto' hlim0 fun n ↦ (hf_gt n).le
    exact not_lt.mpr hnot_le (ENNReal.ofReal_pos.mpr hε)
  · intro hunif
    rw [isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson hα hq μ,
      isInftyQFockCarleson_iff_uniform_isPQFockCarleson hα hq μ]
    obtain ⟨δ, hδ, R, hR, hbound⟩ := hunif 1 zero_lt_one 1 zero_lt_one
    let C : ℝ := max (Real.exp ((α / 2) * R ^ 2) / δ) 1
    refine ⟨C, by positivity, fun p hp {f} hf ↦ ?_⟩
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    by_cases hf0 : Complex.fockAlphaNorm α (ENNReal.ofReal p) f = 0
    · have hf_zero : f = 0 := by
        ext z
        have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm hα hp1 hf z
        rw [hf0] at hpt
        have hw0 : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
        have hprod : ‖f z‖ * Complex.fockWeightAlpha α z = 0 :=
          le_antisymm hpt (mul_nonneg (norm_nonneg _) hw0.le)
        rcases mul_eq_zero.mp hprod with hfz | hw
        · exact norm_eq_zero.mp hfz
        · exact absurd hw hw0.ne'
      have hw0 : Complex.fockWeightedAlpha α 0 = 0 := by ext z; simp
      rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def, hf_zero, hw0, eLpNorm_zero]
      positivity
    · have hfn_pos : 0 < Complex.fockAlphaNorm α (ENNReal.ofReal p) f :=
        lt_of_le_of_ne (Complex.fockAlphaNorm_nonneg _ _ _) (Ne.symm hf0)
      let c : ℝ := (C * Complex.fockAlphaNorm α (ENNReal.ofReal p) f)⁻¹
      have hc_pos : 0 < c := by positivity
      let g : ℂ → ℂ := fun z ↦ (c : ℂ) * f z
      have hg_mem : Complex.MemFockLp α (ENNReal.ofReal p) g := by
        refine ⟨hf.1.const_mul _, ?_⟩
        have heq : Complex.fockWeightedAlpha α g =
            (c : ℂ) • Complex.fockWeightedAlpha α f := by
          ext z; simp only [g, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact hf.2.const_smul (c : ℂ)
      have hg_norm : Complex.fockAlphaNorm α (ENNReal.ofReal p) g ≤ 1 := by
        have heq : Complex.fockWeightedAlpha α g =
            (c : ℂ) • Complex.fockWeightedAlpha α f := by
          ext z; simp only [g, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
        have h1 : Complex.fockAlphaENorm α (ENNReal.ofReal p) g =
            ENNReal.ofReal c * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
          rw [Complex.fockAlphaENorm_of_ne_top α ENNReal.ofReal_ne_top,
            Complex.fockAlphaENorm_of_ne_top α ENNReal.ofReal_ne_top, heq,
            eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
            Real.nnNorm_of_nonneg hc_pos.le]
          simp only [ENNReal.ofReal, Real.toNNReal_of_nonneg hc_pos.le]
          ring
        change (Complex.fockAlphaENorm α (ENNReal.ofReal p) g).toReal ≤ 1
        rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
        change c * Complex.fockAlphaNorm α (ENNReal.ofReal p) f ≤ 1
        dsimp only [c]
        have hC1 : 1 ≤ C := le_max_right _ _
        calc (C * Complex.fockAlphaNorm α (ENNReal.ofReal p) f)⁻¹ *
                Complex.fockAlphaNorm α (ENNReal.ofReal p) f
            = C⁻¹ := by field_simp [hfn_pos.ne']
          _ ≤ 1 := inv_le_one_of_one_le₀ hC1
      have hg_ball : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ δ := fun z hz ↦ by
        have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
        have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm hα hp1 hf z
        have hw0 : 0 < Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_pos α z
        have hfz_le : ‖f z‖ ≤ Complex.fockAlphaNorm α (ENNReal.ofReal p) f *
            Real.exp ((α / 2) * R ^ 2) := by
          calc ‖f z‖
              = (‖f z‖ * Complex.fockWeightAlpha α z) * (Complex.fockWeightAlpha α z)⁻¹ := by
                  field_simp [hw0.ne']
            _ ≤ Complex.fockAlphaNorm α (ENNReal.ofReal p) f * Real.exp ((α / 2) * R ^ 2) := by
                  refine mul_le_mul hpt ?_ (by positivity)
                    (Complex.fockAlphaNorm_nonneg _ _ _)
                  rw [Complex.fockWeightAlpha_apply, ← Real.exp_neg, Real.exp_le_exp]
                  have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
                  nlinarith
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        have hC_ge : Real.exp ((α / 2) * R ^ 2) / δ ≤ C := le_max_left _ _
        calc c * ‖f z‖
            ≤ c * (Complex.fockAlphaNorm α (ENNReal.ofReal p) f * Real.exp ((α / 2) * R ^ 2)) :=
                mul_le_mul_of_nonneg_left hfz_le hc_pos.le
          _ = C⁻¹ * Real.exp ((α / 2) * R ^ 2) := by dsimp only [c]; field_simp [hfn_pos.ne']
          _ ≤ (Real.exp ((α / 2) * R ^ 2) / δ)⁻¹ * Real.exp ((α / 2) * R ^ 2) := by
                gcongr
          _ = δ := by field_simp [hδ.ne']
      have hg_car := hbound p hp hg_mem hg_norm hg_ball
      rw [ENNReal.ofReal_one] at hg_car
      have heq_w : weightedFockENorm α μ (ENNReal.ofReal q) g =
          ENNReal.ofReal c * weightedFockENorm α μ (ENNReal.ofReal q) f := by
        have hw : Complex.fockWeightedAlpha α g =
            (c : ℂ) • Complex.fockWeightedAlpha α f := by
          ext z; simp only [g, Complex.fockWeightedAlpha_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [weightedFockENorm_apply, weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
          Complex.weightedFockLpENorm_def, hw, eLpNorm_const_smul, eNorm_eq_nnNorm,
          Complex.nnNorm_real, Real.nnNorm_of_nonneg hc_pos.le]
        simp [ENNReal.ofReal, Real.toNNReal_of_nonneg hc_pos.le]
      rw [heq_w] at hg_car
      have hscale : ENNReal.ofReal (C * Complex.fockAlphaNorm α (ENNReal.ofReal p) f) *
          ENNReal.ofReal c = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        dsimp only [c]
        rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
      have hfn_eq : ENNReal.ofReal (Complex.fockAlphaNorm α (ENNReal.ofReal p) f) =
          Complex.fockAlphaENorm α (ENNReal.ofReal p) f :=
        ENNReal.ofReal_toReal hf.fockAlphaENorm_lt_top.ne
      calc weightedFockENorm α μ (ENNReal.ofReal q) f
          = 1 * weightedFockENorm α μ (ENNReal.ofReal q) f := (one_mul _).symm
        _ = ENNReal.ofReal (C * Complex.fockAlphaNorm α (ENNReal.ofReal p) f) *
              (ENNReal.ofReal c * weightedFockENorm α μ (ENNReal.ofReal q) f) := by
              rw [← mul_assoc, hscale]
        _ ≤ ENNReal.ofReal (C * Complex.fockAlphaNorm α (ENNReal.ofReal p) f) * 1 :=
              mul_le_mul_right hg_car _
        _ = ENNReal.ofReal C * Complex.fockAlphaENorm α (ENNReal.ofReal p) f := by
              rw [mul_one, ENNReal.ofReal_mul (by positivity), hfn_eq]

/-! ### 2. Counterexamples to Non-Uniform Formulations of Theorems 2.5 and 2.8 -/

private lemma volume_ball_complex_aux (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (ball c ρ) = ENNReal.ofReal (π * ρ ^ 2) := by
  rw [Complex.volume_ball c ρ, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow hρ, ENNReal.ofReal_mul Real.pi_nonneg, mul_comm]

private lemma isLocallyFiniteMeasure_inv_one_add_sq :
    IsLocallyFiniteMeasure
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹)) := by
  refine ⟨fun z ↦ ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩⟩
  rw [withDensity_apply _ measurableSet_ball]
  calc (∫⁻ w in ball z 1, ENNReal.ofReal ((1 + ‖w‖ ^ 2)⁻¹) ∂volume)
      ≤ ∫⁻ _ in ball z 1, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_ball fun w _ ↦
            ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖w‖]))
    _ = volume (ball z 1) := setLIntegral_one (ball z 1)
    _ < ∞ := measure_ball_lt_top

private lemma not_isFiniteMeasure_inv_one_add_sq :
    ¬ IsFiniteMeasure (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹)) := by
  intro hfin
  let μ : Measure ℂ := volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹)
  let A : ℕ → Set ℂ := fun k ↦ ball (0 : ℂ) ((2 : ℝ) ^ (k + 1)) \ ball (0 : ℂ) ((2 : ℝ) ^ k)
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (fun i j : ℕ ↦ Disjoint (A i) (A j)) := by
    have hlt : ∀ {a b : ℕ}, a < b → Disjoint (A a) (A b) := fun {a b} hab ↦ by
      rw [Set.disjoint_left]
      intro z hza hzb
      rw [Set.mem_sdiff, mem_ball, dist_zero_right] at hza hzb
      have hpow : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ one_le_two hab
      exact hzb.2 (by rw [mem_ball, dist_zero_right]; linarith [hza.1])
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hA_vol : ∀ k : ℕ, volume (A k) = ENNReal.ofReal (3 * π * (4 : ℝ) ^ k) := fun k ↦ by
    have hsub : ball (0 : ℂ) ((2 : ℝ) ^ k) ⊆ ball (0 : ℂ) ((2 : ℝ) ^ (k + 1)) :=
      ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet (measure_ball_lt_top).ne,
      volume_ball_complex_aux _ (by positivity), volume_ball_complex_aux _ (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have h4' : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
      rw [pow_succ (2 : ℝ) k, mul_pow, h4]; ring
    rw [h4, h4']; ring
  have hA_mass : ∀ k : ℕ, ENNReal.ofReal (3 * π / 5) ≤ μ (A k) := fun k ↦ by
    rw [show μ (A k) = ∫⁻ z in A k, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) ∂volume from
      withDensity_apply _ (hA_meas k)]
    calc ENNReal.ofReal (3 * π / 5)
        = ENNReal.ofReal ((5 * (4 : ℝ) ^ k)⁻¹ * (3 * π * (4 : ℝ) ^ k)) := by
            congr 1; field_simp [pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
      _ = ENNReal.ofReal ((5 * (4 : ℝ) ^ k)⁻¹) * volume (A k) := by
            rw [hA_vol k, ← ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in A k, ENNReal.ofReal ((5 * (4 : ℝ) ^ k)⁻¹) ∂volume :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in A k, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) ∂volume := by
            refine setLIntegral_mono' (hA_meas k) fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
            have hzn : ‖z‖ < (2 : ℝ) ^ (k + 1) := by
              simpa [mem_ball, dist_zero_right] using hz.1
            have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
              rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
            have h4' : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
              rw [pow_succ (2 : ℝ) k, mul_pow, h4]; ring
            have h1_le : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            have hsq : 1 + ‖z‖ ^ 2 ≤ 5 * (4 : ℝ) ^ k := by
              nlinarith [norm_nonneg z]
            exact (inv_anti₀ (by positivity) hsq)
  have h_le_univ : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (3 * π / 5) ≤ μ univ := fun N ↦ by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (3 * π / 5)
        = ∑ _ ∈ Finset.range N, ENNReal.ofReal (3 * π / 5) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, μ (A k) := Finset.sum_le_sum fun k _ ↦ hA_mass k
      _ = μ (⋃ k ∈ Finset.range N, A k) := by
            rw [measure_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hA_meas k)]
      _ ≤ μ univ := measure_mono (subset_univ _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal / (3 * π / 5))
  have htr := ENNReal.toReal_mono (measure_ne_top μ univ) (h_le_univ N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at htr
  rw [div_lt_iff₀ (by positivity)] at hN
  linarith

private lemma isPQVanishing_inv_one_add_sq_of_le {α p q : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hq : 0 < q) (hpq : p ≤ q) :
    IsPQVanishingFockCarlesonMeasure α
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹))
      (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  let μ : Measure ℂ := volume.withDensity fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹)
  have hd_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹)) := by fun_prop
  have hp_pos : 0 < p := by linarith
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [isPQVanishingFockCarlesonMeasure_iff]
  intro f hf
  rcases hf with ⟨hf_mem, ⟨M₀, hM₀⟩, hf_loc⟩
  let M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hM_pos : 0 < M := by linarith
  have hM_bound : ∀ n : ℕ, Complex.fockAlphaNorm α (ENNReal.ofReal p) (f n) ≤ M := fun n ↦
    (hM₀ n).trans (le_max_left M₀ 1)
  have hm_fn : ∀ n : ℕ, AEStronglyMeasurable (Complex.fockWeightedAlpha α (f n)) μ := fun n ↦ by
    have hfc := (hf_mem n).1.continuous
    have hc : Continuous (Complex.fockWeightedAlpha α (f n)) := by
      change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
    exact hc.aestronglyMeasurable
  have h_int_lim : Tendsto
      (fun n : ℕ ↦ ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let δ₁ : ℝ := if δ = ∞ then 1 else min 1 (δ.toReal / 2)
    have hδ₁_pos : 0 < δ₁ := by
      dsimp only [δ₁]; split_ifs with hinf
      · exact zero_lt_one
      · have : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hinf; positivity
    have hδ₁_lt : ENNReal.ofReal δ₁ < δ := by
      dsimp only [δ₁]; split_ifs with hinf
      · rw [hinf]; exact ENNReal.ofReal_lt_top
      · have hpos_tr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hinf
        calc ENNReal.ofReal (min 1 (δ.toReal / 2))
            ≤ ENNReal.ofReal (δ.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ < ENNReal.ofReal δ.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos_tr).mpr (by linarith)
          _ = δ := ENNReal.ofReal_toReal hinf
    let C_vol : ℝ := M ^ (q - p) * ((2 * π / (p * α)) * M ^ p)
    have hCvol_pos : 0 < C_vol := by positivity
    let R : ℝ := Real.sqrt (2 * C_vol / δ₁) + 1
    have hR_pos : 0 < R := by positivity
    have hR_tail : (1 + R ^ 2)⁻¹ * C_vol ≤ δ₁ / 2 := by
      have hsq : 2 * C_vol / δ₁ < R ^ 2 := by
        have h1 : Real.sqrt (2 * C_vol / δ₁) ^ 2 < R ^ 2 := by
          dsimp only [R]; nlinarith [Real.sqrt_nonneg (2 * C_vol / δ₁)]
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hlt : 2 * C_vol / δ₁ < 1 + R ^ 2 := by linarith
      rw [inv_mul_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ₁_pos] at hlt
      linarith
    let η : ℝ := (δ₁ / (2 * (π * R ^ 2))) ^ (1 / q)
    have hη_pos : 0 < η := by positivity
    have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hf_loc)
      (closedBall (0 : ℂ) R) (isCompact_closedBall 0 R)
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif η hη_pos] with n hn
    have hg_meas : Measurable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q) := by
      have hfc := (hf_mem n).1.continuous
      have hc : Continuous (Complex.fockWeightedAlpha α (f n)) := by
        change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
      exact (continuous_eNorm.comp hc).measurable.pow_const q
    have hμ_rew : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) =
        ∫⁻ z : ℂ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume :=
      lintegral_withDensity_eq_lintegral_mul₀' hd_meas.aemeasurable hg_meas.aemeasurable
    have hsplit : (∫⁻ z : ℂ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) =
        (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) +
        (∫⁻ z in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
          ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) :=
      (lintegral_add_compl _ measurableSet_ball).symm
    have hin_le : (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
        ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (δ₁ / 2) := by
      have hpt_in : ∀ z ∈ ball (0 : ℂ) R,
          ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤
            ENNReal.ofReal (η ^ q) := fun z hz ↦ by
        have hd1 : ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖z‖]))
        have hfz_lt : ‖f n z‖ < η := by
          simpa [dist_zero_left] using hn z (ball_subset_closedBall hz)
        have hw_le : ‖Complex.fockWeightedAlpha α (f n) z‖ ≤ η := by
          rw [Complex.norm_fockWeightedAlpha_apply]
          calc ‖f n z‖ * Complex.fockWeightAlpha α z
              ≤ ‖f n z‖ * 1 :=
                  mul_le_mul_of_nonneg_left (Complex.fockWeightAlpha_le_one hα.le z) (norm_nonneg _)
            _ ≤ η := by linarith
        have hpow : ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤ ENNReal.ofReal (η ^ q) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hw_le hq.le)
        calc ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q
            ≤ 1 * ENNReal.ofReal (η ^ q) := mul_le_mul' hd1 hpow
          _ = ENNReal.ofReal (η ^ q) := one_mul _
      calc (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume)
          ≤ ∫⁻ _ in ball (0 : ℂ) R, ENNReal.ofReal (η ^ q) ∂volume :=
              setLIntegral_mono' measurableSet_ball hpt_in
        _ = ENNReal.ofReal (η ^ q) * volume (ball (0 : ℂ) R) := setLIntegral_const _ _
        _ = ENNReal.ofReal (η ^ q * (π * R ^ 2)) := by
              rw [volume_ball_complex_aux 0 hR_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (δ₁ / 2) := by
              dsimp only [η]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]
              congr 1; field_simp [Real.pi_pos.ne', hR_pos.ne']
    have hp_vol_le :
        (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume) ≤
          ENNReal.ofReal ((2 * π / (p * α)) * M ^ p) := by
      have hfc := (hf_mem n).1.continuous
      have hc : Continuous (Complex.fockWeightedAlpha α (f n)) := by
        change Continuous fun w : ℂ ↦ f n w * (Complex.fockWeightAlpha α w : ℂ); fun_prop
      have he_le : Complex.fockAlphaENorm α (ENNReal.ofReal p) (f n) ≤ ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_toReal (hf_mem n).fockAlphaENorm_lt_top.ne]
        exact ENNReal.ofReal_le_ofReal (hM_bound n)
      rw [Complex.fockAlphaENorm_of_ne_top α hp_top,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hc.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp_pos.le] at he_le
      have hpow := ENNReal.rpow_le_rpow he_le hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
        ← Real.rpow_mul (by positivity), ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne',
        Real.rpow_one, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hM_pos.le hp_pos.le] at hpow
      calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume)
          = ENNReal.ofReal (2 * π / (p * α)) *
              (ENNReal.ofReal (p * α / (2 * π)) *
                ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              have h1 : (2 * π / (p * α)) * (p * α / (2 * π)) = 1 := by
                field_simp [hp_pos.ne', hα.ne', Real.pi_pos.ne']
              rw [h1, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (2 * π / (p * α)) * ENNReal.ofReal (M ^ p) :=
              mul_le_mul_of_nonneg_left hpow bot_le
        _ = ENNReal.ofReal ((2 * π / (p * α)) * M ^ p) :=
              (ENNReal.ofReal_mul (by positivity)).symm
    have hout_le : (∫⁻ z in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
        ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) ≤ ENNReal.ofReal (δ₁ / 2) := by
      have hpt_out : ∀ z ∈ (ball (0 : ℂ) R)ᶜ,
          ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤
            ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p := fun z hz ↦ by
        have hRz : R ≤ ‖z‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hz
        have hd_le : ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) ≤ ENNReal.ofReal ((1 + R ^ 2)⁻¹) :=
          ENNReal.ofReal_le_ofReal
            (inv_anti₀ (by positivity) (by nlinarith [norm_nonneg z]))
        have hpt_M : ‖Complex.fockWeightedAlpha α (f n) z‖ ≤ M := by
          rw [Complex.norm_fockWeightedAlpha_apply]
          exact (Complex.norm_apply_mul_exp_le_fockAlphaNorm hα hp1_enn (hf_mem n) z).trans
            (hM_bound n)
        have hq_split : ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ≤
            ENNReal.ofReal (M ^ (q - p)) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          conv_lhs =>
            rw [show q = (q - p) + p by ring,
              Real.rpow_add' (norm_nonneg _) (by linarith : q - p + p ≠ 0)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) hpt_M (sub_nonneg.mpr hpq))
            (Real.rpow_nonneg (norm_nonneg _) _)
        calc ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q
            ≤ ENNReal.ofReal ((1 + R ^ 2)⁻¹) *
                (ENNReal.ofReal (M ^ (q - p)) * ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p) :=
                mul_le_mul' hd_le hq_split
          _ = ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
                ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p := by
                rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      calc (∫⁻ z in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
              ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume)
          ≤ ∫⁻ z in (ball (0 : ℂ) R)ᶜ,
              ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
                ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume :=
              setLIntegral_mono' measurableSet_ball.compl hpt_out
        _ ≤ ∫⁻ z : ℂ,
              ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
                ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume :=
              setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
              ∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ p ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal ((1 + R ^ 2)⁻¹ * M ^ (q - p)) *
              ENNReal.ofReal ((2 * π / (p * α)) * M ^ p) :=
              mul_le_mul_of_nonneg_left hp_vol_le bot_le
        _ = ENNReal.ofReal ((1 + R ^ 2)⁻¹ * C_vol) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; dsimp only [C_vol]; ring_nf
        _ ≤ ENNReal.ofReal (δ₁ / 2) := ENNReal.ofReal_le_ofReal hR_tail
    have h_lt : (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) < δ :=
      calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ)
          = (∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
                ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) +
            (∫⁻ z in (ball (0 : ℂ) R)ᶜ, ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹) *
                ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂volume) := by
              rw [hμ_rew, hsplit]
        _ ≤ ENNReal.ofReal (δ₁ / 2) + ENNReal.ofReal (δ₁ / 2) := add_le_add hin_le hout_le
        _ = ENNReal.ofReal δ₁ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
        _ < δ := hδ₁_lt
    exact h_lt.le
  have hrpow_lim : Tendsto
      (fun n : ℕ ↦ (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ^ (1 / q))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero] at h_int_lim ⊢
    intro ε hε
    by_cases hε_top : ε = ∞
    · subst hε_top; exact .of_forall fun _ ↦ le_top
    have hδ : 0 < ε ^ q := ENNReal.rpow_pos hε hε_top
    filter_upwards [h_int_lim (ε ^ q) hδ] with n hn
    calc (∫⁻ z : ℂ, ‖Complex.fockWeightedAlpha α (f n) z‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ (ε ^ q) ^ (1 / q) := ENNReal.rpow_le_rpow hn (by positivity)
      _ = ε := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  refine hrpow_lim.congr fun n ↦ ?_
  rw [weightedFockENorm_apply, Complex.weightedFockLpENorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_aux (hm_fn n) hq]

private lemma memLp_measure_ball_inv_one_add_sq_of_gt {s' : ℝ} (hs' : 1 < s') :
    MemLp (fun z : ℂ ↦
      ((volume.withDensity fun w : ℂ ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2)⁻¹)) (ball z 1)).toReal)
      (ENNReal.ofReal s') volume := by
  let μ : Measure ℂ := volume.withDensity fun w : ℂ ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2)⁻¹)
  let g : ℂ → ℝ := fun z ↦ (μ (ball z 1)).toReal
  have hs'_pos : 0 < s' := by linarith
  have hg_eq : ∀ z : ℂ, g z = ∫ u in ball (0 : ℂ) 1, (1 + ‖z + u‖ ^ 2)⁻¹ := fun z ↦ by
    have h_int : IntegrableOn (fun w : ℂ ↦ (1 + ‖w‖ ^ 2)⁻¹) (ball z 1) volume := by
      refine (integrableOn_const (C := (1 : ℝ))
        (hs := (measure_ball_lt_top (x := z) (r := 1)).ne)).mono'
        (by fun_prop : Measurable (fun w : ℂ ↦ (1 + ‖w‖ ^ 2)⁻¹)).aestronglyMeasurable
        (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖w‖])
    have hμ_val : μ (ball z 1) = ENNReal.ofReal (∫ w in ball z 1, (1 + ‖w‖ ^ 2)⁻¹) := by
      change (volume.withDensity fun w : ℂ ↦ ENNReal.ofReal ((1 + ‖w‖ ^ 2)⁻¹)) (ball z 1) = _
      rw [withDensity_apply _ measurableSet_ball,
        ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun _ ↦ by positivity)]
    have h_to : g z = ∫ w in ball z 1, (1 + ‖w‖ ^ 2)⁻¹ := by
      dsimp only [g]; rw [hμ_val, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ by positivity)]
    have hpre : (fun u : ℂ ↦ z + u) ⁻¹' ball z 1 = ball (0 : ℂ) 1 := by
      ext u; simp [mem_ball, dist_eq_norm]
    rw [h_to, ← hpre]
    exact ((measurePreserving_add_left volume z).setIntegral_preimage_emb
      (measurableEmbedding_addLeft z) (fun w : ℂ ↦ (1 + ‖w‖ ^ 2)⁻¹) (ball z 1)).symm
  have hg_cont : Continuous g := by
    have hrew : g = fun z : ℂ ↦ ∫ u : ℂ,
        (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ (1 + ‖z + w‖ ^ 2)⁻¹) u := by
      ext z; rw [hg_eq z, integral_indicator measurableSet_ball]
    rw [hrew]
    refine continuous_of_dominated
      (bound := (ball (0 : ℂ) 1).indicator (fun _ : ℂ ↦ (1 : ℝ))) ?_ ?_ ?_ ?_
    · intro z
      have hc : Continuous (fun w : ℂ ↦ (1 + ‖z + w‖ ^ 2)⁻¹) :=
        (continuous_const.add ((continuous_const.add continuous_id).norm.pow 2)).inv₀
          fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
      exact (hc.measurable.indicator measurableSet_ball).aestronglyMeasurable
    · intro z; refine .of_forall fun u ↦ ?_
      by_cases hu : u ∈ ball (0 : ℂ) 1
      · simp only [Set.indicator_of_mem hu, Real.norm_of_nonneg (by positivity :
          0 ≤ (1 + ‖z + u‖ ^ 2)⁻¹)]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖z + u‖])
      · simp [Set.indicator_of_notMem hu]
    · exact (integrableOn_const (C := (1 : ℝ)) (hs := (measure_ball_lt_top (x := (0 : ℂ))
        (r := 1)).ne)).integrable_indicator measurableSet_ball
    · refine .of_forall fun u ↦ ?_
      by_cases hu : u ∈ ball (0 : ℂ) 1
      · simp only [Set.indicator_of_mem hu]
        exact (continuous_const.add ((continuous_id.add continuous_const).norm.pow 2)).inv₀
          fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
      · simp only [Set.indicator_of_notMem hu]; exact continuous_const
  have hg_nn : ∀ z : ℂ, 0 ≤ g z := fun _ ↦ ENNReal.toReal_nonneg
  have hg_le : ∀ z : ℂ, g z ≤ 5 * π / (1 + ‖z‖ ^ 2) := fun z ↦ by
    have hball_vol : (volume (ball (0 : ℂ) 1)).toReal = π := by
      rw [volume_ball_complex_aux 0 zero_le_one, one_pow, mul_one,
        ENNReal.toReal_ofReal Real.pi_nonneg]
    have hc_inv : Continuous (fun u : ℂ ↦ (1 + ‖z + u‖ ^ 2)⁻¹) :=
      (continuous_const.add ((continuous_const.add continuous_id).norm.pow 2)).inv₀
        fun _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))
    rw [hg_eq z]
    rcases le_or_gt ‖z‖ 2 with hz2 | hz2
    · calc (∫ u in ball (0 : ℂ) 1, (1 + ‖z + u‖ ^ 2)⁻¹)
          ≤ ∫ _ in ball (0 : ℂ) 1, (1 : ℝ) := by
              refine setIntegral_mono_on
                (hc_inv.continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall)
                (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne))
                measurableSet_ball
                fun u _ ↦ inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖z + u‖])
        _ = π := by rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one, hball_vol]
        _ ≤ 5 * π / (1 + ‖z‖ ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              have hsq : ‖z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
              nlinarith [Real.pi_pos]
    · calc (∫ u in ball (0 : ℂ) 1, (1 + ‖z + u‖ ^ 2)⁻¹)
          ≤ ∫ _ in ball (0 : ℂ) 1, (4 / (1 + ‖z‖ ^ 2) : ℝ) := by
              refine setIntegral_mono_on
                (hc_inv.continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall)
                (integrableOn_const (C := (4 / (1 + ‖z‖ ^ 2) : ℝ)) (hs := measure_ball_lt_top.ne))
                measurableSet_ball fun u hu ↦ ?_
              have hu1 : ‖u‖ < 1 := by simpa [mem_ball, dist_zero_right] using hu
              have htri : ‖z‖ - 1 ≤ ‖z + u‖ := by
                have h1 := norm_sub_le (z + u) u
                rw [add_sub_cancel_right] at h1
                linarith
              have hhalf : ‖z‖ / 2 ≤ ‖z + u‖ := by linarith
              have hsq : ‖z‖ ^ 2 / 4 ≤ ‖z + u‖ ^ 2 := by nlinarith [norm_nonneg z]
              have hden : (1 + ‖z‖ ^ 2) / 4 ≤ 1 + ‖z + u‖ ^ 2 := by linarith
              rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
        _ = 4 * π / (1 + ‖z‖ ^ 2) := by
              rw [setIntegral_const, Measure.real, smul_eq_mul, hball_vol]; ring
        _ ≤ 5 * π / (1 + ‖z‖ ^ 2) := by
              gcongr; norm_num
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs'_pos).ne'
    ENNReal.ofReal_ne_top hg_cont.aestronglyMeasurable, ENNReal.toReal_ofReal hs'_pos.le,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hs'_pos)]
  let A : ℕ → Set ℂ := fun k ↦ ball (0 : ℂ) ((2 : ℝ) ^ (k + 1)) \ ball (0 : ℂ) ((2 : ℝ) ^ k)
  have hcov : (univ : Set ℂ) ⊆ ball (0 : ℂ) 1 ∪ ⋃ k : ℕ, A k := fun z _ ↦ by
    by_cases hz1 : ‖z‖ < 1
    · exact Or.inl (by simpa [mem_ball, dist_zero_right] using hz1)
    · right
      rw [not_lt] at hz1
      let n : ℕ := ⌊‖z‖⌋₊
      have hn_pos : 0 < n := Nat.floor_pos.mpr hz1
      let k : ℕ := Nat.log 2 n
      refine mem_iUnion.mpr ⟨k, ?_⟩
      have hk1 : (2 : ℝ) ^ k ≤ ‖z‖ := by
        have h1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
        exact (by exact_mod_cast h1 : (2 : ℝ) ^ k ≤ n).trans (Nat.floor_le (norm_nonneg z))
      have hk2 : ‖z‖ < (2 : ℝ) ^ (k + 1) := by
        have h1 : n + 1 ≤ 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
        calc ‖z‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
          _ ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
      exact ⟨by simpa [mem_ball, dist_zero_right] using hk2,
        by simpa [mem_ball, dist_zero_right, not_lt] using hk1⟩
  have hB0 : (∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ s' ∂volume) ≤
      ENNReal.ofReal ((5 * π) ^ s' * π) := by
    calc (∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ s' ∂volume)
        ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal ((5 * π) ^ s') ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun z _ ↦ ?_
            rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn z),
              ENNReal.ofReal_rpow_of_nonneg (hg_nn z) hs'_pos.le]
            refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hg_nn z) ?_ hs'_pos.le)
            exact (hg_le z).trans (div_le_self (by positivity) (by linarith [sq_nonneg ‖z‖]))
      _ = ENNReal.ofReal ((5 * π) ^ s') * volume (ball (0 : ℂ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal ((5 * π) ^ s' * π) := by
            rw [volume_ball_complex_aux 0 zero_le_one, one_pow, mul_one,
              ← ENNReal.ofReal_mul (by positivity)]
  have hAk : ∀ k : ℕ, (∫⁻ z in A k, ‖g z‖ₑ ^ s' ∂volume) ≤
      ENNReal.ofReal ((5 * π) ^ s' * (4 * π) * ((4 : ℝ) ^ (1 - s')) ^ k) := fun k ↦ by
    have hvol_le : volume (A k) ≤ ENNReal.ofReal (4 * π * (4 : ℝ) ^ k) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [volume_ball_complex_aux _ (by positivity)]
      congr 1
      have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have h4' : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
        rw [pow_succ (2 : ℝ) k, mul_pow, h4]; ring
      rw [h4']; ring
    have hpt_Ak : ∀ z ∈ A k, ‖g z‖ₑ ^ s' ≤
        ENNReal.ofReal ((5 * π) ^ s' * ((4 : ℝ) ^ (-s')) ^ k) := fun z hz ↦ by
      have hzk : (2 : ℝ) ^ k ≤ ‖z‖ := by
        simpa [mem_ball, dist_zero_right, not_lt] using hz.2
      have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hsq : (4 : ℝ) ^ k ≤ ‖z‖ ^ 2 := h4 ▸ pow_le_pow_left₀ (by positivity) hzk 2
      have h4k : (4 : ℝ) ^ k ≤ 1 + ‖z‖ ^ 2 := by linarith
      have hgz_le : g z ≤ 5 * π * ((4 : ℝ) ^ k)⁻¹ := by
        calc g z ≤ 5 * π / (1 + ‖z‖ ^ 2) := hg_le z
          _ = 5 * π * (1 + ‖z‖ ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ 5 * π * ((4 : ℝ) ^ k)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h4k) (by positivity)
      rw [← ofReal_norm, Real.norm_of_nonneg (hg_nn z),
        ENNReal.ofReal_rpow_of_nonneg (hg_nn z) hs'_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc g z ^ s' ≤ (5 * π * ((4 : ℝ) ^ k)⁻¹) ^ s' :=
            Real.rpow_le_rpow (hg_nn z) hgz_le hs'_pos.le
        _ = (5 * π) ^ s' * (((4 : ℝ) ^ k)⁻¹) ^ s' :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (5 * π) ^ s' * ((4 : ℝ) ^ (-s')) ^ k := by
            congr 1
            rw [← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_neg (by positivity),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((4 : ℝ) ^ (-s')) k,
              ← Real.rpow_mul (by positivity)]
            congr 1; ring
    calc (∫⁻ z in A k, ‖g z‖ₑ ^ s' ∂volume)
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((5 * π) ^ s' * ((4 : ℝ) ^ (-s')) ^ k) ∂volume :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt_Ak
      _ = ENNReal.ofReal ((5 * π) ^ s' * ((4 : ℝ) ^ (-s')) ^ k) * volume (A k) :=
            setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((5 * π) ^ s' * ((4 : ℝ) ^ (-s')) ^ k) *
            ENNReal.ofReal (4 * π * (4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hvol_le bot_le
      _ = ENNReal.ofReal ((5 * π) ^ s' * (4 * π) * ((4 : ℝ) ^ (1 - s')) ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have h4_eq : (4 : ℝ) ^ (1 - s') = (4 : ℝ) ^ (-s') * 4 := by
              rw [sub_eq_neg_add, Real.rpow_add (by norm_num), Real.rpow_one]
            rw [h4_eq, mul_pow]; ring
  have hr_lt : (4 : ℝ) ^ (1 - s') < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs')
  have hsumm_geom : Summable (fun k : ℕ ↦
      (5 * π) ^ s' * (4 * π) * ((4 : ℝ) ^ (1 - s')) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have htsum_lt : (∑' k : ℕ, ∫⁻ z in A k, ‖g z‖ₑ ^ s' ∂volume) < ∞ := by
    calc (∑' k : ℕ, ∫⁻ z in A k, ‖g z‖ₑ ^ s' ∂volume)
        ≤ ∑' k : ℕ, ENNReal.ofReal ((5 * π) ^ s' * (4 * π) * ((4 : ℝ) ^ (1 - s')) ^ k) :=
            tsum_le_tsum hAk
      _ = ENNReal.ofReal (∑' k : ℕ, (5 * π) ^ s' * (4 * π) * ((4 : ℝ) ^ (1 - s')) ^ k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_geom).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  calc (∫⁻ z : ℂ, ‖g z‖ₑ ^ s' ∂volume)
      = ∫⁻ z in (univ : Set ℂ), ‖g z‖ₑ ^ s' ∂volume := Measure.restrict_univ.symm ▸ rfl
    _ ≤ ∫⁻ z in (ball (0 : ℂ) 1 ∪ ⋃ k : ℕ, A k), ‖g z‖ₑ ^ s' ∂volume := lintegral_mono_set hcov
    _ ≤ (∫⁻ z in ball (0 : ℂ) 1, ‖g z‖ₑ ^ s' ∂volume) +
          (∫⁻ z in (⋃ k : ℕ, A k), ‖g z‖ₑ ^ s' ∂volume) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal ((5 * π) ^ s' * π) +
          ∑' k : ℕ, ∫⁻ z in A k, ‖g z‖ₑ ^ s' ∂volume :=
          add_le_add hB0 (lintegral_iUnion_le _ _)
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, htsum_lt⟩

/-- Counterexample to the non-uniform formulation of Theorem 2.8 (`main.tex:333-336`): for
every `α > 0` and `q > 0`, the measure `dμ(z) = (1 + ‖z‖^2)⁻¹ dA(z)` has infinite total mass,
is a `(p, q)` vanishing Fock-Carleson measure for every `p ≥ 1`, and fails to be an `(∞, q)`
vanishing Fock-Carleson measure. -/
theorem counterexample_theorem2_8 {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    let μ : Measure ℂ := volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹))
    ¬ IsFiniteMeasure μ ∧
      (∀ p : ℝ, 1 ≤ p →
        IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q)) ∧
      ¬ IsInftyQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal q) := by
  intro μ
  have hnot_fin : ¬ IsFiniteMeasure μ := not_isFiniteMeasure_inv_one_add_sq
  have hvan_all : ∀ p : ℝ, 1 ≤ p →
      IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) := by
    intro p hp
    rcases le_or_gt p q with hpq | hqp
    · exact isPQVanishing_inv_one_add_sq_of_le hα hp hq hpq
    · have htfae := isPQFockCarleson_tfae hα hq hqp one_pos one_pos
        (Complex.isPlanarLattice_planarGridLattice zero_lt_one) μ
      have hs'_gt : 1 < p / (p - q) := by
        rw [one_lt_div (sub_pos.mpr hqp)]; linarith
      have h42 : (IsLocallyFiniteMeasure μ ∧
          MemLp (fun z : ℂ ↦ (μ (ball z 1)).toReal) (ENNReal.ofReal (p / (p - q))) volume) ↔
          IsPQVanishingFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q) :=
        htfae.out 4 2
      exact h42.mp
        ⟨isLocallyFiniteMeasure_inv_one_add_sq, memLp_measure_ball_inv_one_add_sq_of_gt hs'_gt⟩
  refine ⟨hnot_fin, hvan_all, fun hvan_inf ↦ ?_⟩
  rw [isInftyQVanishingFockCarleson_iff_isInftyQFockCarleson hα hq μ] at hvan_inf
  exact hnot_fin (memLp_top_berezinMeasure_of_isInftyQFockCarleson hα hq one_pos hvan_inf).1

/-- Counterexample to the non-uniform formulation of Theorem 2.5 (`main.tex:229-232`): for
every `α > 0` and `q > 0`, the measure `dμ(z) = (1 + ‖z‖^2)⁻¹ dA(z)` has infinite total mass,
is a `(p, q)` Fock-Carleson measure for every `p ≥ 1`, and fails to be an `(∞, q)`
Fock-Carleson measure. -/
theorem counterexample_theorem2_5 {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    let μ : Measure ℂ := volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal ((1 + ‖z‖ ^ 2)⁻¹))
    ¬ IsFiniteMeasure μ ∧
      (∀ p : ℝ, 1 ≤ p →
        IsFockCarlesonMeasure α μ (ENNReal.ofReal p) (ENNReal.ofReal q)) ∧
      ¬ IsInftyQFockCarlesonMeasure α μ (ENNReal.ofReal q) := by
  intro μ
  obtain ⟨hnot_fin, hvan_all, _⟩ := counterexample_theorem2_8 hα hq
  refine ⟨hnot_fin, fun p hp ↦ ?_, fun hcar_inf ↦ ?_⟩
  · have hp_pos : 0 < p := by linarith
    exact isFockCarlesonMeasure_of_isPQVanishing hα (ENNReal.ofReal_pos.mpr hp_pos).ne'
      (hvan_all p hp)
  · exact hnot_fin (memLp_top_berezinMeasure_of_isInftyQFockCarleson hα hq one_pos hcar_inf).1

end Papers.arxiv_2502_09983
