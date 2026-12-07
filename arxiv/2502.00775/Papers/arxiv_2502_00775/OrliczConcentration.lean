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

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Algebra.Exponential
import PaperLib.Probability.Moments.OrliczCondExp
import TauCeti.Probability.Moments.Basic

/-!
# Sub-Exponential Concentration and Expected Maximum

Formalization of the Orlicz-norm exponential MGF bound (`lem:mgf`), sub-exponential Bernstein
inequality (`prop:bernstein`), centered and empirical multiplicative concentration inequalities
(`prop:concentration`, `lem:0`, `lem:conc2`), expected maximum bound (`lem:exp_max`), and the
nonnegative `ψ_1` mean bound from *ATA: Adaptive Task Allocation for Efficient Resource Management
in Distributed Machine Learning* (`arXiv:2502.00775v2`).

## Main declarations

* `Papers.arxiv_2502_00775.integral_exp_abs_div_le_two`: characterization of
  `psiOrliczNorm 1 Y μ ≤ s` via `∫ exp (|Y| / s) ∂μ ≤ 2`.
* `Papers.arxiv_2502_00775.mgf_le_of_memOrliczPsi_one`: moment-generating function bound
  `mgf Y μ lam ≤ 1 / (1 - |lam| * α)` and factorial moment bounds (`lem:mgf`).
* `Papers.arxiv_2502_00775.hasSubGammaMGF_sum_of_pos_pow_bounds`, `prop_bernstein`:
  Boucheron–Lugosi–Massart positive-moment Bernstein inequality (`prop:bernstein`).
* `Papers.arxiv_2502_00775.prop_concentration`: two-sided concentration for averages of
  independent centered sub-exponential random variables (`prop:concentration`).
* `Papers.arxiv_2502_00775.lem_conc2`: empirical multiplicative confidence bounds (`lem:0`,
  `lem:conc2`).
* `Papers.arxiv_2502_00775.integral_sup'_le_of_memOrliczPsi_one`: `E[max_{i ∈ s} X_i]` bound
  (`lem:exp_max`).
* `Papers.arxiv_2502_00775.integral_le_log_two_mul_psiOrliczNorm`: `E[X] ≤ (log 2) α`.

## Source correspondence

* `Sections/setup.tex`: `\label{eq:def_se}`.
* `Sections/theoretical.tex`: `\label{lem:0}`.
* `Sections/appendix_Mehdi.tex`: `\label{prop:concentration}`, `\label{lem:mgf}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2502_00775

/-! ### Orlicz `ψ_1` exponential-integral bridge and `lem:mgf` -/

section OrliczBridgeAndMGF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nullity characterization for `psiOrliczNorm 1`. -/
lemma ae_eq_zero_of_psiOrliczNorm_one_eq_zero {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    (h0 : psiOrliczNorm 1 Y μ = 0) : Y =ᵐ[μ] 0 := by
  refine (eOrliczPsiNorm_eq_zero_iff zero_lt_one hY).mp ?_
  exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hmem

/-- Extended modular bound `∫⁻ exp (|Y| / s) ∂μ ≤ 2` when `psiOrliczNorm 1 Y μ ≤ s` (`0 < s`). -/
lemma lintegral_exp_abs_div_le_two {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ) {s : ℝ} (hs : 0 < s)
    (hle : psiOrliczNorm 1 Y μ ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / s)) ∂μ ≤ 2 := by
  set sNN : ℝ≥0 := ⟨s, hs.le⟩
  have he : eOrliczPsiNorm 1 Y μ ≤ (sNN : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem]
    exact ENNReal.ofReal_le_ofReal hle
  have h1 := (eOrliczPsiNorm_le_coe_iff zero_lt_one hY (c := sNN) (NNReal.coe_pos.mp hs)).mp he
  simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (|Y ω| / s)) =
      ENNReal.ofReal (psiOrlicz 1 (|Y ω| / s)) + 1 from fun ω ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOrlicz_nonneg 1 (by positivity))
      zero_le_one, psiOrlicz_def, Real.rpow_one, sub_add_cancel]]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact (add_le_add_left h1 1).trans_eq one_add_one_eq_two

/-- Integrability of `exp (|Y| / s)` when `psiOrliczNorm 1 Y μ ≤ s` (`0 < s`). -/
lemma integrable_exp_abs_div {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ) {s : ℝ} (hs : 0 < s)
    (hle : psiOrliczNorm 1 Y μ ≤ s) :
    Integrable (fun ω ↦ Real.exp (|Y ω| / s)) μ := by
  refine ⟨((hY.aemeasurable.norm.div_const s).exp).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact (lintegral_exp_abs_div_le_two hY hmem hs hle).trans_lt ENNReal.ofNat_lt_top

/-- Bochner bound `∫ exp (|Y| / s) ∂μ ≤ 2` when `psiOrliczNorm 1 Y μ ≤ s` (`0 < s`). -/
lemma integral_exp_abs_div_le_two {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ) {s : ℝ} (hs : 0 < s)
    (hle : psiOrliczNorm 1 Y μ ≤ s) :
    ∫ ω, Real.exp (|Y ω| / s) ∂μ ≤ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    (integrable_exp_abs_div hY hmem hs hle).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two
    (by simpa using lintegral_exp_abs_div_le_two hY hmem hs hle)

/-- Converse of `\label{eq:def_se}`: `∫ exp (|Y| / s) ∂μ ≤ 2` implies `psiOrliczNorm 1 Y μ ≤ s`. -/
lemma psiOrliczNorm_one_le_of_integral_exp_le_two {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) {s : ℝ} (hs : 0 < s)
    (hint : Integrable (fun ω ↦ Real.exp (|Y ω| / s)) μ)
    (hle : ∫ ω, Real.exp (|Y ω| / s) ∂μ ≤ 2) :
    MemOrliczPsi 1 Y μ ∧ psiOrliczNorm 1 Y μ ≤ s := by
  set sNN : ℝ≥0 := ⟨s, hs.le⟩
  have hsub_int : Integrable (fun ω ↦ psiOrlicz 1 (|Y ω| / s)) μ := by
    convert hint.sub (integrable_const (1 : ℝ)) using 1
    ext ω; simp [psiOrlicz_def]
  have hsub_le : ∫ ω, psiOrlicz 1 (|Y ω| / s) ∂μ ≤ 1 := by
    have h1' : (fun ω ↦ psiOrlicz 1 (|Y ω| / s)) = fun ω ↦ Real.exp (|Y ω| / s) - 1 := by
      ext ω; simp [psiOrlicz_def]
    rw [h1', integral_sub hint (integrable_const 1), integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    linarith
  have h1 : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|Y ω| / (sNN : ℝ))) ∂μ ≤ 1 := by
    change ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|Y ω| / s)) ∂μ ≤ 1
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (ae_of_all _ fun _ ↦ psiOrlicz_nonneg 1 (by positivity))]
    simpa using ENNReal.ofReal_le_ofReal hsub_le
  have he : eOrliczPsiNorm 1 Y μ ≤ (sNN : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_one hY (NNReal.coe_pos.mpr hs)).mpr h1
  have he' : eOrliczPsiNorm 1 Y μ ≤ ENNReal.ofReal s := by
    rwa [← ENNReal.ofReal_coe_nnreal] at he
  exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he, ENNReal.toReal_le_of_le_ofReal hs.le he'⟩

private lemma abs_pow_div_factorial_le_exp_sub_one {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    z ^ k / (k ! : ℝ) ≤ Real.exp z - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hz (k + 1)
  have h0k : (0 : ℕ) ≠ k := by omega
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hm ⊢
    rcases hm with rfl | rfl <;> omega
  have hpair : ∑ m ∈ ({0, k} : Finset ℕ), z ^ m / (m ! : ℝ) ≤
      ∑ m ∈ Finset.range (k + 1), z ^ m / (m ! : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
  rw [Finset.sum_pair h0k] at hpair
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hpair
  linarith

/-- Moment bounds `\mathbb{E}[|Y|^k] ≤ k! \alpha^k` for `Y \in L^{\psi_1}(\mu)`. -/
lemma integrable_abs_pow_and_integral_le_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) (k : ℕ) :
    Integrable (fun ω ↦ |Y ω| ^ k) μ ∧ ∫ ω, |Y ω| ^ k ∂μ ≤ (k ! : ℝ) * α ^ k := by
  have hα_nonneg : 0 ≤ α := (psiOrliczNorm_nonneg 1 Y μ).trans hα
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨by simp, by simp⟩
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rcases le_or_gt α 0 with hα0 | hα_pos
  · have hnorm0 : psiOrliczNorm 1 Y μ = 0 :=
      le_antisymm (hα.trans hα0) (psiOrliczNorm_nonneg 1 Y μ)
    have hY0 := ae_eq_zero_of_psiOrliczNorm_one_eq_zero hY hmem hnorm0
    have hpow0 : (fun ω ↦ |Y ω| ^ k) =ᵐ[μ] (0 : Ω → ℝ) :=
      hY0.mono fun ω hω ↦ by simp [hω, hk0]
    refine ⟨(integrable_zero Ω ℝ μ).congr hpow0.symm, ?_⟩
    rw [integral_congr_ae hpow0]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · have hint_exp := integrable_exp_abs_div hY hmem hα_pos hα
    have hint_sub : Integrable (fun ω ↦ ((k ! : ℝ) * α ^ k) * (Real.exp (|Y ω| / α) - 1)) μ := by
      have h1 : Integrable (fun ω ↦ Real.exp (|Y ω| / α) - 1) μ := by
        convert hint_exp.sub (integrable_const (1 : ℝ)) using 1
      exact h1.const_mul _
    have hpt : ∀ ω, |Y ω| ^ k ≤ ((k ! : ℝ) * α ^ k) * (Real.exp (|Y ω| / α) - 1) := fun ω ↦ by
      have h1 := abs_pow_div_factorial_le_exp_sub_one (div_nonneg (abs_nonneg (Y ω)) hα_pos.le) hk
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k ! : ℝ) * α ^ k)
      refine le_trans (le_of_eq ?_) h2
      rw [div_pow, div_div, mul_comm (k ! : ℝ) (α ^ k)]
      field_simp [hα_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
    have hint_pow : Integrable (fun ω ↦ |Y ω| ^ k) μ :=
      hint_sub.mono' ((hY.norm.aemeasurable.pow_const k).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
          exact hpt ω)
    have hle := integral_mono hint_pow hint_sub hpt
    rw [integral_const_mul, integral_sub hint_exp (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul, mul_one] at hle
    have hexp_le : ∫ ω, Real.exp (|Y ω| / α) ∂μ - 1 ≤ 1 := by
      linarith [integral_exp_abs_div_le_two hY hmem hα_pos hα]
    refine ⟨hint_pow, hle.trans ?_⟩
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (k ! : ℝ) * α ^ k)

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- **Orlicz MGF bound (`lem:mgf`)**: for `Y \in L^{\psi_1}(\mu)` with `\|Y\|_{\psi_1} ≤ α` and
`|lam| * α < 1`, `exp (lam * Y)` is integrable and `mgf Y μ lam ≤ 1 / (1 - |lam| * α)`. -/
theorem mgf_le_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) {lam : ℝ} (hlam : |lam| * α < 1) :
    Integrable (fun ω ↦ Real.exp (lam * Y ω)) μ ∧
      mgf Y μ lam ≤ 1 / (1 - |lam| * α) := by
  have hα0 : 0 ≤ α := (psiOrliczNorm_nonneg 1 Y μ).trans hα
  have h1la : 0 < 1 - |lam| * α := sub_pos.mpr hlam
  let F : ℕ → Ω → ℝ := fun m ω ↦ (lam * Y ω) ^ m / (m ! : ℝ)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ by
    have hpow := (integrable_abs_pow_and_integral_le_of_memOrliczPsi_one hY hmem hα m).1
    refine hpow.const_mul (|lam| ^ m / (m ! : ℝ)) |>.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (((hY.const_mul lam).aemeasurable.pow_const m).div_const _).aestronglyMeasurable
    · simp only [F, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, mul_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m !))]
      ring_nf; exact le_rfl
  have hnorm_le : ∀ m : ℕ, ∫ ω, ‖F m ω‖ ∂μ ≤ (|lam| * α) ^ m := fun m ↦ by
    have hpow := (integrable_abs_pow_and_integral_le_of_memOrliczPsi_one hY hmem hα m).2
    have hcongr : (fun ω ↦ ‖F m ω‖) = fun ω ↦ (|lam| ^ m / (m ! : ℝ)) * |Y ω| ^ m := by
      ext ω
      simp only [F, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, mul_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m !))]
      ring
    rw [hcongr, integral_const_mul]
    calc (|lam| ^ m / (m ! : ℝ)) * ∫ ω, |Y ω| ^ m ∂μ
        ≤ (|lam| ^ m / (m ! : ℝ)) * ((m ! : ℝ) * α ^ m) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (|lam| * α) ^ m := by
          rw [mul_pow]; field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
  have hsum_norm : Summable (fun m ↦ ∫ ω, ‖F m ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      (summable_geometric_of_lt_one (by positivity) hlam)
  have hlin_bound : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y ω)) ∂μ ≤
      ENNReal.ofReal (1 / (1 - |lam| * α)) := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (lam * Y ω)) ≤
        ∑' m : ℕ, ENNReal.ofReal ‖F m ω‖ := fun ω ↦ by
      have hne (m : ℕ) : |lam * Y ω| ^ m / (m ! : ℝ) = ‖F m ω‖ := by
        simp [F, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        ((hasSum_real_exp_div |lam * Y ω|).summable.congr hne),
        ← tsum_congr hne, (hasSum_real_exp_div |lam * Y ω|).tsum_eq]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_abs_self _))
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_tsum fun m ↦ (hF_int m).norm.aemeasurable.ennreal_ofReal]
    have hcongr_int : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal ‖F m ω‖ ∂μ =
        ENNReal.ofReal (∫ ω, ‖F m ω‖ ∂μ) := fun m ↦
      (ofReal_integral_eq_lintegral_ofReal (hF_int m).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    simp_rw [hcongr_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑' m : ℕ, ∫ ω, ‖F m ω‖ ∂μ ≤ ∑' m : ℕ, (|lam| * α) ^ m :=
          hsum_norm.tsum_le_tsum hnorm_le (summable_geometric_of_lt_one (by positivity) hlam)
      _ = 1 / (1 - |lam| * α) := by
          rw [one_div, tsum_geometric_of_lt_one (by positivity) hlam]
  have hint_exp : Integrable (fun ω ↦ Real.exp (lam * Y ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp_aemeasurable
      (hY.aemeasurable.const_mul lam)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact hlin_bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_exp, ?_⟩
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint_exp.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin_bound

/-- Second moment bound `\mathbb{E}[Y^2] ≤ 2 \alpha^2` (`lem:mgf`). -/
lemma integral_sq_le_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) :
    ∫ ω, Y ω ^ 2 ∂μ ≤ 2 * α ^ 2 := by
  have h := (integrable_abs_pow_and_integral_le_of_memOrliczPsi_one hY hmem hα 2).2
  simpa [Nat.factorial] using h

/-- Positive-part higher moment bound `\mathbb{E}[Y_+^q] ≤ (q!/2) (2 \alpha^2) \alpha^{q-2}`
for `q ≥ 3` (`lem:mgf`). -/
lemma integral_pos_pow_le_of_memOrliczPsi_one {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) (hmem : MemOrliczPsi 1 Y μ)
    {α : ℝ} (hα : psiOrliczNorm 1 Y μ ≤ α) {q : ℕ} (hq : 3 ≤ q) :
    ∫ ω, (max (Y ω) 0) ^ q ∂μ ≤ (q ! : ℝ) / 2 * (2 * α ^ 2) * α ^ (q - 2) := by
  have hα0 : 0 ≤ α := (psiOrliczNorm_nonneg 1 Y μ).trans hα
  obtain ⟨hint_abs, hle_abs⟩ := integrable_abs_pow_and_integral_le_of_memOrliczPsi_one hY hmem hα q
  have hmeas : AEStronglyMeasurable (fun ω ↦ (max (Y ω) 0) ^ q) μ :=
    ((hY.aemeasurable.max aemeasurable_const).pow_const q).aestronglyMeasurable
  have hint_pos : Integrable (fun ω ↦ (max (Y ω) 0) ^ q) μ :=
    hint_abs.mono' hmeas (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) q)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) q)
  have hmono := integral_mono hint_pos hint_abs fun ω ↦
    pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) q
  refine hmono.trans (hle_abs.trans_eq ?_)
  have hpow : α ^ q = α ^ 2 * α ^ (q - 2) := by
    rw [← pow_add, show 2 + (q - 2) = q by omega]
  rw [hpow]
  ring

end OrliczBridgeAndMGF

/-! ### Positive-moment Bernstein inequality (`prop:bernstein`) and `prop:concentration` -/

section BernsteinAndConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exp_sub_sub_one_le_sq_div_two_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - u - 1 ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) + t - 1 - t ^ 2 / 2
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (1 - Real.exp (-t) - t) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_neg t).exp).add (hasDerivAt_id' t) |>.sub (hasDerivAt_const t 1)
      |>.sub (((hasDerivAt_id' t).pow 2).div_const 2)
    refine h1.congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    linarith
  have hle := hanti (mem_Ici.mpr (le_refl (0 : ℝ)))
    (mem_Ici.mpr (neg_nonneg.mpr hu)) (neg_nonneg.mpr hu)
  simp only [g, neg_zero, Real.exp_zero, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, neg_neg, neg_sq] at hle
  linarith

private lemma exp_sub_sub_one_le_sq_div_two_add_tsum (u : ℝ) :
    Real.exp u - u - 1 ≤
      u ^ 2 / 2 + ∑' q : ℕ, (max u 0) ^ (q + 3) / ((q + 3)! : ℝ) := by
  have hsum : HasSum (fun m : ℕ ↦ (max u 0) ^ m / (m ! : ℝ)) (Real.exp (max u 0)) :=
    hasSum_real_exp_div (max u 0)
  have htsum_eq : ∑' q : ℕ, (max u 0) ^ (q + 3) / ((q + 3)! : ℝ) =
      Real.exp (max u 0) - 1 - max u 0 - (max u 0) ^ 2 / 2 := by
    have h1 := hsum.summable.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).mpr hsum.summable).tsum_eq_zero_add
    have h3 := ((summable_nat_add_iff 2).mpr hsum.summable).tsum_eq_zero_add
    rw [hsum.tsum_eq] at h1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
      pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1 h2 h3
    linarith
  rw [htsum_eq]
  rcases le_or_gt u 0 with hu | hu
  · rw [max_eq_right hu]
    simpa using exp_sub_sub_one_le_sq_div_two_of_nonpos hu
  · rw [max_eq_left hu.le]
    linarith

/-- **Bernstein sub-gamma MGF bound (`prop:bernstein`)**: for independent random variables
`X_i` (`i ∈ s`) with `∑ E[X_i^2] ≤ v` and `∑ E[(X_i)_+^q] ≤ (q!/2) v c^{q-2}` (`q ≥ 3`),
the centered sum `∑ (X_i - E X_i)` has right-tail `HasSubGammaMGF` with parameters `(v, c)`. -/
theorem hasSubGammaMGF_sum_of_pos_pow_bounds {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hX_sq : ∀ i ∈ s, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (hX_pos : ∀ i ∈ s, ∀ q ≥ 3, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    {v c : ℝ} (hv0 : 0 < v) (hc0 : 0 < c)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v)
    (hc : ∀ q ≥ 3, ∑ i ∈ s, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (q ! : ℝ) / 2 * v * c ^ (q - 2)) :
    HasSubGammaMGF (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ))
      (Real.toNNReal v) (Real.toNNReal c) μ := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hX_int : ∀ i ∈ s, Integrable (X i) μ := fun i hi ↦ by
    refine ((integrable_const (1 : ℝ)).add (hX_sq i hi)).mono' (hX_meas i hi).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|X i ω| - 1), sq_abs (X i ω)]
  let μi : ι → ℝ := fun i ↦ ∫ ω', X i ω' ∂μ
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - μi i
  have hY_meas : ∀ i ∈ s, AEMeasurable (Y i) μ :=
    fun i hi ↦ (hX_meas i hi).sub_const (μi i)
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - μi i) (fun _ ↦ measurable_id.sub_const _)
  have hstep : ∀ t : ℝ, 0 ≤ t → (Real.toNNReal c : ℝ) * t < 1 →
      (∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * Y i ω)) μ) ∧
      mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ t ≤
        Real.exp (((Real.toNNReal v : ℝ) * t ^ 2) / (2 * (1 - (Real.toNNReal c : ℝ) * t))) := by
    intro t ht hct
    rw [Real.coe_toNNReal v hv0.le]
    rw [Real.coe_toNNReal c hc0.le] at hct ⊢
    let g : ι → ℕ → Ω → ℝ := fun i q ω ↦
      (t ^ (q + 3) / ((q + 3)! : ℝ)) * (max (X i ω) 0) ^ (q + 3)
    have hg_nonneg : ∀ i q ω, 0 ≤ g i q ω := fun i q ω ↦ by
      dsimp only [g]
      exact mul_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
        (pow_nonneg (le_max_right _ _) _)
    have hg_int : ∀ i ∈ s, ∀ q : ℕ, Integrable (g i q) μ := fun i hi q ↦
      (hX_pos i hi (q + 3) (by omega)).const_mul _
    have hg_int_le : ∀ i ∈ s, ∀ q : ℕ,
        ∫ ω, g i q ω ∂μ ≤ (v * t ^ 2 / 2) * (c * t) ^ (q + 1) := by
      intro i hi q
      have hnonneg_sum : ∀ j ∈ s, 0 ≤ ∫ ω, (max (X j ω) 0) ^ (q + 3) ∂μ := fun j _ ↦
        integral_nonneg fun ω ↦ pow_nonneg (le_max_right _ _) _
      have hsingle : ∫ ω, (max (X i ω) 0) ^ (q + 3) ∂μ ≤
          ∑ j ∈ s, ∫ ω, (max (X j ω) 0) ^ (q + 3) ∂μ :=
        Finset.single_le_sum hnonneg_sum hi
      have hq3 := hsingle.trans (hc (q + 3) (by omega))
      dsimp only [g]
      rw [integral_const_mul]
      calc (t ^ (q + 3) / ((q + 3)! : ℝ)) * ∫ ω, (max (X i ω) 0) ^ (q + 3) ∂μ
          ≤ (t ^ (q + 3) / ((q + 3)! : ℝ)) *
              (((q + 3)! : ℝ) / 2 * v * c ^ (q + 3 - 2)) :=
            mul_le_mul_of_nonneg_left hq3 (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
        _ = (v * t ^ 2 / 2) * (c * t) ^ (q + 1) := by
            rw [show q + 3 - 2 = q + 1 by omega]
            field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (q + 3))).ne']
            ring
    have hg_sum_norm : ∀ i ∈ s, Summable (fun q ↦ ∫ ω, ‖g i q ω‖ ∂μ) := fun i hi ↦ by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun q ↦ ?_) ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (mul_nonneg hc0.le ht) hct) |>.mul_left (v * t ^ 2 / 2))
      simpa only [Real.norm_of_nonneg (hg_nonneg i q _)] using hg_int_le i hi q
    have hg_tsum_int : ∀ i ∈ s, Integrable (fun ω ↦ ∑' q, g i q ω) μ := fun i hi ↦ by
      have hmeas_tsum : AEStronglyMeasurable (fun ω ↦ ∑' q, g i q ω) μ :=
        (AEMeasurable.tsum fun q ↦ (hg_int i hi q).1.aemeasurable).aestronglyMeasurable
      refine ⟨hmeas_tsum, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ tsum_nonneg (hg_nonneg i · ω))]
      have hpt : ∀ ω, ENNReal.ofReal (∑' q, g i q ω) ≤ ∑' q, ENNReal.ofReal (g i q ω) := by
        intro ω
        by_cases hsum : Summable (fun q ↦ g i q ω)
        · rw [ENNReal.ofReal_tsum_of_nonneg (hg_nonneg i · ω) hsum]
        · rw [tsum_eq_zero_of_not_summable hsum, ENNReal.ofReal_zero]
          exact bot_le
      refine (lintegral_mono hpt).trans_lt ?_
      rw [lintegral_tsum fun q ↦ (hg_int i hi q).1.aemeasurable.ennreal_ofReal]
      have hlin_q : ∀ q, ∫⁻ ω, ENNReal.ofReal (g i q ω) ∂μ =
          ENNReal.ofReal (∫ ω, g i q ω ∂μ) := fun q ↦
        (ofReal_integral_eq_lintegral_ofReal (hg_int i hi q) (ae_of_all _ (hg_nonneg i q))).symm
      simp_rw [hlin_q]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ integral_nonneg (hg_nonneg i q))
        (by simpa only [Real.norm_of_nonneg (hg_nonneg i _ _)] using hg_sum_norm i hi)]
      exact ENNReal.ofReal_lt_top
    have hX_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * X i ω)) μ := fun i hi ↦ by
      have hf1 : Integrable (fun ω ↦ 1 + t * X i ω) μ :=
        (integrable_const 1).add ((hX_int i hi).const_mul t)
      have hf2 : Integrable (fun ω ↦ 1 + t * X i ω + t ^ 2 / 2 * X i ω ^ 2) μ :=
        hf1.add ((hX_sq i hi).const_mul (t ^ 2 / 2))
      have hbound_int : Integrable (fun ω ↦
          1 + t * X i ω + t ^ 2 / 2 * X i ω ^ 2 + ∑' q, g i q ω) μ :=
        hf2.add (hg_tsum_int i hi)
      refine hbound_int.mono'
        ((Real.continuous_exp.measurable.comp_aemeasurable
          ((hX_meas i hi).const_mul t)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hmain := exp_sub_sub_one_le_sq_div_two_add_tsum (t * X i ω)
      have hmax_eq : ∀ q, (max (t * X i ω) 0) ^ (q + 3) / ((q + 3)! : ℝ) = g i q ω := by
        intro q
        have hmax : max (t * X i ω) 0 = t * max (X i ω) 0 := by
          rw [mul_max_of_nonneg (X i ω) 0 ht, mul_zero]
        dsimp only [g]
        rw [hmax, mul_pow, mul_div_right_comm]
      simp_rw [hmax_eq] at hmain
      linarith [show (t * X i ω) ^ 2 / 2 = t ^ 2 / 2 * X i ω ^ 2 by ring]
    have hY_exp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (t * Y i ω)) μ := fun i hi ↦ by
      have heq : (fun ω ↦ Real.exp (t * Y i ω)) =
          fun ω ↦ Real.exp (-t * μi i) * Real.exp (t * X i ω) := by
        ext ω; simp only [Y, mul_sub, ← Real.exp_add]; ring_nf
      rw [heq]
      exact (hX_exp_int i hi).const_mul _
    let psi : ι → ℝ := fun i ↦ t ^ 2 / 2 * ∫ ω, X i ω ^ 2 ∂μ + ∑' q, ∫ ω, g i q ω ∂μ
    have hY_mgf : ∀ i ∈ s, mgf (Y i) μ t ≤ Real.exp (psi i) := fun i hi ↦ by
      have htsum_eq : ∫ ω, (∑' q, g i q ω) ∂μ = ∑' q, ∫ ω, g i q ω ∂μ :=
        (integral_tsum_of_summable_integral_norm (hg_int i hi) (hg_sum_norm i hi)).symm
      have hpt : ∀ ω, Real.exp (t * X i ω) ≤
          1 + t * X i ω + t ^ 2 / 2 * X i ω ^ 2 + ∑' q, g i q ω := fun ω ↦ by
        have hmain := exp_sub_sub_one_le_sq_div_two_add_tsum (t * X i ω)
        have hmax_eq : ∀ q, (max (t * X i ω) 0) ^ (q + 3) / ((q + 3)! : ℝ) = g i q ω := fun q ↦ by
          have hmax : max (t * X i ω) 0 = t * max (X i ω) 0 := by
            rw [mul_max_of_nonneg (X i ω) 0 ht, mul_zero]
          dsimp only [g]
          rw [hmax, mul_pow, mul_div_right_comm]
        simp_rw [hmax_eq] at hmain
        linarith [show (t * X i ω) ^ 2 / 2 = t ^ 2 / 2 * X i ω ^ 2 by ring]
      have hf1 : Integrable (fun ω ↦ 1 + t * X i ω) μ :=
        (integrable_const 1).add ((hX_int i hi).const_mul t)
      have hf2 : Integrable (fun ω ↦ 1 + t * X i ω + t ^ 2 / 2 * X i ω ^ 2) μ :=
        hf1.add ((hX_sq i hi).const_mul (t ^ 2 / 2))
      have hf3 : Integrable (fun ω ↦ 1 + t * X i ω + t ^ 2 / 2 * X i ω ^ 2 + ∑' q, g i q ω) μ :=
        hf2.add (hg_tsum_int i hi)
      have hint_mono := integral_mono (hX_exp_int i hi) hf3 hpt
      rw [integral_add hf2 (hg_tsum_int i hi), integral_add hf1 ((hX_sq i hi).const_mul _),
        integral_add (integrable_const 1) ((hX_int i hi).const_mul t),
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul, integral_const_mul, htsum_eq] at hint_mono
      have hexp_le : ∫ ω, Real.exp (t * X i ω) ∂μ ≤ Real.exp (t * μi i + psi i) :=
        hint_mono.trans
          (Real.add_one_le_exp (t * μi i + psi i) |>.trans_eq' (by dsimp [psi, μi]; ring))
      rw [mgf]
      have heq_y : (fun ω ↦ Real.exp (t * Y i ω)) =
          fun ω ↦ Real.exp (-t * μi i) * Real.exp (t * X i ω) := by
        ext ω; simp only [Y, mul_sub, ← Real.exp_add]; ring_nf
      rw [heq_y, integral_const_mul]
      calc Real.exp (-t * μi i) * ∫ ω, Real.exp (t * X i ω) ∂μ
          ≤ Real.exp (-t * μi i) * Real.exp (t * μi i + psi i) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
        _ = Real.exp (psi i) := by rw [← Real.exp_add]; ring_nf
    have hsum_psi : ∑ i ∈ s, psi i ≤ v * t ^ 2 / (2 * (1 - c * t)) := by
      have hg_sum_pos : ∀ i ∈ s, Summable (fun q ↦ ∫ ω, g i q ω ∂μ) := fun i hi ↦ by
        simpa only [Real.norm_of_nonneg (hg_nonneg i _ _)] using hg_sum_norm i hi
      have htsum_swap :
          ∑ i ∈ s, ∑' q, ∫ ω, g i q ω ∂μ = ∑' q, ∑ i ∈ s, ∫ ω, g i q ω ∂μ :=
        (Summable.tsum_finsetSum hg_sum_pos).symm
      have hq_sum_le : ∀ q : ℕ,
          ∑ i ∈ s, ∫ ω, g i q ω ∂μ ≤ (v * t ^ 2 / 2) * (c * t) ^ (q + 1) := fun q ↦ by
        dsimp only [g]
        simp_rw [integral_const_mul, ← Finset.mul_sum]
        calc (t ^ (q + 3) / ((q + 3)! : ℝ)) * ∑ i ∈ s, ∫ ω, (max (X i ω) 0) ^ (q + 3) ∂μ
            ≤ (t ^ (q + 3) / ((q + 3)! : ℝ)) *
                (((q + 3)! : ℝ) / 2 * v * c ^ (q + 3 - 2)) :=
              mul_le_mul_of_nonneg_left (hc (q + 3) (by omega))
                (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
          _ = (v * t ^ 2 / 2) * (c * t) ^ (q + 1) := by
              rw [show q + 3 - 2 = q + 1 by omega]
              field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (q + 3))).ne']
              ring
      have hsum_q_series : Summable (fun q ↦ (v * t ^ 2 / 2) * (c * t) ^ (q + 1)) :=
        ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (mul_nonneg hc0.le ht) hct)).mul_left (v * t ^ 2 / 2)
      have hsum_q_eval :
          ∑' q : ℕ, (v * t ^ 2 / 2) * (c * t) ^ (q + 1) =
            (v * t ^ 2 / 2) * ((c * t) / (1 - c * t)) := by
        rw [tsum_mul_left]
        have hgeom : ∑' q : ℕ, (c * t) ^ (q + 1) = (c * t) / (1 - c * t) := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hc0.le ht) hct,
            ← div_eq_mul_inv]
        rw [hgeom]
      have htsum_bound : ∑' q : ℕ, ∑ i ∈ s, ∫ ω, g i q ω ∂μ ≤
          (v * t ^ 2 / 2) * ((c * t) / (1 - c * t)) := by
        calc ∑' q, ∑ i ∈ s, ∫ ω, g i q ω ∂μ
            ≤ ∑' q, (v * t ^ 2 / 2) * (c * t) ^ (q + 1) :=
              (summable_sum hg_sum_pos).tsum_le_tsum hq_sum_le hsum_q_series
          _ = (v * t ^ 2 / 2) * ((c * t) / (1 - c * t)) := hsum_q_eval
      dsimp only [psi]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htsum_swap]
      have hsq_bound : t ^ 2 / 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v * t ^ 2 / 2 := by
        calc t ^ 2 / 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
            ≤ t ^ 2 / 2 * v := mul_le_mul_of_nonneg_left hv (by positivity)
          _ = v * t ^ 2 / 2 := by ring
      have h1ct : 1 - c * t ≠ 0 := (sub_pos.mpr hct).ne'
      have h1tc : 1 - t * c ≠ 0 := by linarith [sub_pos.mpr hct]
      calc t ^ 2 / 2 * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ + ∑' q, ∑ i ∈ s, ∫ ω, g i q ω ∂μ
          ≤ v * t ^ 2 / 2 + (v * t ^ 2 / 2) * ((c * t) / (1 - c * t)) :=
            add_le_add hsq_bound htsum_bound
        _ = v * t ^ 2 / (2 * (1 - c * t)) := by field_simp [h1ct, h1tc]; ring
    refine ⟨hY_exp_int, ?_⟩
    rw [hY_indep.mgf_sum_of_aemeasurable hY_meas]
    calc ∏ i ∈ s, mgf (Y i) μ t
        ≤ ∏ i ∈ s, Real.exp (psi i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) hY_mgf
      _ = Real.exp (∑ i ∈ s, psi i) := (Real.exp_sum s psi).symm
      _ ≤ Real.exp (v * t ^ 2 / (2 * (1 - c * t))) := Real.exp_le_exp.mpr hsum_psi
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t ht hct ↦ hY_indep.integrable_exp_mul_sum_of_aemeasurable hY_meas
      (hstep t ht hct).1,
    fun t ht hct ↦ (hstep t ht hct).2⟩

/-- **Bernstein concentration inequality (`prop:bernstein`)**: for independent variables `X_i`
(`i ∈ s`) satisfying `∑ E[X_i^2] ≤ v` and `∑ E[(X_i)_+^q] ≤ (q!/2) v c^{q-2}` (`q ≥ 3`),
the centered sum exceeds `√(2 v t) + c t` with probability at most `exp (-t)` for any `t ≥ 0`. -/
theorem prop_bernstein {ι : Type*} {μ : Measure Ω} (s : Finset ι) {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hX_sq : ∀ i ∈ s, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (hX_pos : ∀ i ∈ s, ∀ q ≥ 3, Integrable (fun ω ↦ (max (X i ω) 0) ^ q) μ)
    {v c : ℝ} (hv0 : 0 < v) (hc0 : 0 < c)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v)
    (hc : ∀ q ≥ 3, ∑ i ∈ s, ∫ ω, (max (X i ω) 0) ^ q ∂μ ≤ (q ! : ℝ) / 2 * v * c ^ (q - 2))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | √(2 * v * t) + c * t ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} ≤ Real.exp (-t) := by
  have hsg := hasSubGammaMGF_sum_of_pos_pow_bounds s h_indep hX_meas hX_sq hX_pos hv0 hc0 hv hc
  have hqt := hsg.measureReal_ge_quantile_le (Or.inr (Real.toNNReal_pos.mpr hc0)) ht
  simpa only [Real.coe_toNNReal v hv0.le, Real.coe_toNNReal c hc0.le] using hqt

private lemma sum_ae_eq_zero_of_ae_zero {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {Y : ι → Ω → ℝ} (h0 : ∀ i ∈ s, Y i =ᵐ[μ] 0) :
    (fun ω ↦ (∑ i ∈ s, Y i ω) / (s.card : ℝ)) =ᵐ[μ] 0 := by
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, Y i ω = 0 := (eventually_all_finset s).mpr h0
  filter_upwards [hall] with ω hω
  simp [Finset.sum_eq_zero hω]

/-- **Two-sided centered sub-exponential concentration (`prop:concentration`)**: for independent
centered variables `Y_i` (`i ∈ s`) with `‖Y_i‖_{ψ_1} ≤ α` and `δ ∈ (0, 1)`, the empirical
average deviates by more than `2 α (√(log(2/δ)/|s|) + log(2/δ)/(2|s|))` with probability at
most `δ`. -/
theorem prop_concentration {ι : Type*} {μ : Measure Ω} (s : Finset ι) {Y : ι → Ω → ℝ}
    (h_indep : iIndepFun Y μ) (hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ)
    (hY_mem : ∀ i ∈ s, MemOrliczPsi 1 (Y i) μ)
    (hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    {α : ℝ} (hα : ∀ i ∈ s, psiOrliczNorm 1 (Y i) μ ≤ α)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | 2 * α * (√(Real.log (2 / δ) / s.card) + Real.log (2 / δ) / (2 * s.card)) <
        |(∑ i ∈ s, Y i ω) / s.card|} ≤ δ := by
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp [hδ0.le]
  obtain ⟨i₀, hi₀⟩ := hs_ne
  have hs_ne' : s.Nonempty := ⟨i₀, hi₀⟩
  have hα_nn : 0 ≤ α := (psiOrliczNorm_nonneg 1 (Y i₀) μ).trans (hα i₀ hi₀)
  rcases hα_nn.eq_or_lt with rfl | hα_pos
  · have hzero : ∀ i ∈ s, Y i =ᵐ[μ] 0 := fun i hi ↦
      ae_eq_zero_of_psiOrliczNorm_one_eq_zero (hY_meas i hi) (hY_mem i hi)
        (le_antisymm (hα i hi) (psiOrliczNorm_nonneg 1 (Y i) μ))
    have havg0 := sum_ae_eq_zero_of_ae_zero s hzero
    have hnull : μ {ω | (0 : ℝ) < |(∑ i ∈ s, Y i ω) / s.card|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp havg0)
      intro heq
      dsimp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω heq
      rw [heq, abs_zero] at hω
      exact lt_irrefl 0 hω
    have hzero_set : {ω | 2 * (0 : ℝ) * (√(Real.log (2 / δ) / s.card) +
        Real.log (2 / δ) / (2 * s.card)) < |(∑ i ∈ s, Y i ω) / s.card|} =
        {ω | (0 : ℝ) < |(∑ i ∈ s, Y i ω) / s.card|} := by
      ext ω; simp
    rw [hzero_set, measureReal_def, hnull, ENNReal.toReal_zero]
    exact hδ0.le
  · set m : ℝ := (s.card : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne')
    have h2d : 2 < 2 / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
    set t : ℝ := Real.log (2 / δ)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    set v : ℝ := 2 * m * α ^ 2
    have hv0 : 0 < v := by positivity
    have htail_side : ∀ {Z : ι → Ω → ℝ}, iIndepFun Z μ →
        (∀ i ∈ s, AEStronglyMeasurable (Z i) μ) → (∀ i ∈ s, MemOrliczPsi 1 (Z i) μ) →
        (∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0) → (∀ i ∈ s, psiOrliczNorm 1 (Z i) μ ≤ α) →
        μ.real {ω | √(2 * v * t) + α * t ≤ ∑ i ∈ s, Z i ω} ≤ δ / 2 := by
      intro Z hZ_ind hZ_meas hZ_mem hZ_mean hZ_α
      have hZ_sq : ∀ i ∈ s, Integrable (fun ω ↦ Z i ω ^ 2) μ := fun i hi ↦ by
        simpa only [sq_abs] using
          (integrable_abs_pow_and_integral_le_of_memOrliczPsi_one (hZ_meas i hi) (hZ_mem i hi)
            (hZ_α i hi) 2).1
      have hZ_pos : ∀ i ∈ s, ∀ q ≥ 3, Integrable (fun ω ↦ (max (Z i ω) 0) ^ q) μ :=
        fun i hi q _ ↦
        ((integrable_abs_pow_and_integral_le_of_memOrliczPsi_one (hZ_meas i hi) (hZ_mem i hi)
          (hZ_α i hi) q).1).mono'
          (((hZ_meas i hi).aemeasurable.max aemeasurable_const).pow_const q).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (le_max_right _ _) q)]
            exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) q)
      have hv : ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ ≤ v := by
        calc ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂μ ≤ ∑ _i ∈ s, 2 * α ^ 2 :=
              Finset.sum_le_sum fun i hi ↦
                integral_sq_le_of_memOrliczPsi_one (hZ_meas i hi) (hZ_mem i hi) (hZ_α i hi)
          _ = v := by simp [v, m]; ring
      have hc : ∀ q ≥ 3, ∑ i ∈ s, ∫ ω, (max (Z i ω) 0) ^ q ∂μ ≤
          (q ! : ℝ) / 2 * v * α ^ (q - 2) := fun q hq ↦ by
        calc ∑ i ∈ s, ∫ ω, (max (Z i ω) 0) ^ q ∂μ
            ≤ ∑ _i ∈ s, (q ! : ℝ) / 2 * (2 * α ^ 2) * α ^ (q - 2) :=
              Finset.sum_le_sum fun i hi ↦
                integral_pos_pow_le_of_memOrliczPsi_one (hZ_meas i hi) (hZ_mem i hi)
                  (hZ_α i hi) hq
          _ = (q ! : ℝ) / 2 * v * α ^ (q - 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul, v, m]; ring
      have hbern := prop_bernstein s hZ_ind (fun i hi ↦ (hZ_meas i hi).aemeasurable) hZ_sq hZ_pos
        hv0 hα_pos hv hc ht_pos.le
      have hsum_eq (ω : Ω) :
          ∑ i ∈ s, (Z i ω - ∫ ω', Z i ω' ∂μ) = ∑ i ∈ s, Z i ω :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hZ_mean i hi, sub_zero]
      simp_rw [hsum_eq] at hbern
      refine hbern.trans_eq ?_
      rw [show -t = Real.log (δ / 2) by
        dsimp [t]; rw [← Real.log_inv, inv_div], Real.exp_log (by positivity)]
    have hpos_side := htail_side h_indep hY_meas hY_mem hY_mean hα
    have hneg_side := htail_side (Z := fun i ω ↦ -Y i ω)
      (h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
      (fun i hi ↦ (hY_meas i hi).neg)
      (fun i hi ↦ by change MemOrliczPsi 1 (-Y i) μ; exact (hY_mem i hi).neg)
      (fun i hi ↦ by simp [integral_neg, hY_mean i hi])
      (fun i hi ↦ by rw [show (fun ω ↦ -Y i ω) = -Y i from rfl, psiOrliczNorm_neg]; exact hα i hi)
    have hthresh : m * (2 * α * (√(t / m) + t / (2 * m))) = √(2 * v * t) + α * t := by
      have hsqrt : m * √(t / m) = √(m * t) := by
        rw [show m * √(t / m) = √(m ^ 2 * (t / m)) by
          rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]]
        congr 1; field_simp [hm_pos.ne']
      have h2vt : √(2 * v * t) = 2 * α * √(m * t) := by
        rw [show 2 * v * t = (2 * α) ^ 2 * (m * t) by dsimp [v]; ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc m * (2 * α * (√(t / m) + t / (2 * m)))
          = 2 * α * (m * √(t / m)) + α * (m * (t / m)) := by ring
        _ = 2 * α * √(m * t) + α * t := by rw [hsqrt, mul_div_cancel₀ _ hm_pos.ne']
        _ = √(2 * v * t) + α * t := by rw [h2vt]
    have hsub : {ω | 2 * α * (√(t / m) + t / (2 * m)) < |(∑ i ∈ s, Y i ω) / m|} ⊆
        {ω | √(2 * v * t) + α * t ≤ ∑ i ∈ s, Y i ω} ∪
        {ω | √(2 * v * t) + α * t ≤ ∑ i ∈ s, -Y i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      have hmul := mul_lt_mul_of_pos_left hω hm_pos
      rw [hthresh] at hmul
      have hmul' : √(2 * v * t) + α * t < |∑ i ∈ s, Y i ω| := by
        refine hmul.trans_eq ?_
        rw [show m * |(∑ i ∈ s, Y i ω) / m| = |m * ((∑ i ∈ s, Y i ω) / m)| by
          rw [abs_mul, abs_of_pos hm_pos], mul_div_cancel₀ _ hm_pos.ne']
      rcases lt_abs.mp hmul' with h1 | h2
      · exact Or.inl h1.le
      · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h2.le)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add hpos_side hneg_side).trans_eq (add_halves δ)))

end BernsteinAndConcentration

/-! ### Empirical multiplicative confidence bounds (`lem:0`, `lem:conc2`) -/

section EmpiricalConc

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Empirical confidence radius `C_{m, δ} = 2 √(log(2/δ)/m) + 2 log(2/δ)/m`. -/
def empConcRad (m : ℕ) (δ : ℝ) : ℝ :=
  2 * √(Real.log (2 / δ) / (m : ℝ)) + 2 * (Real.log (2 / δ) / (m : ℝ))

/-- Definitional expansion of `empConcRad`. -/
lemma empConcRad_def (m : ℕ) (δ : ℝ) :
    empConcRad m δ = 2 * √(Real.log (2 / δ) / (m : ℝ)) + 2 * (Real.log (2 / δ) / (m : ℝ)) := by rfl

/-- Nonnegativity of `empConcRad m δ` for `0 < δ ≤ 2`. -/
lemma empConcRad_nonneg (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    0 ≤ empConcRad m δ := by
  have h1 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr hδ2
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h1
  rw [empConcRad_def]
  positivity

/-- Deterministic algebraic implication in `lem:0` / `lem:conc2`. -/
lemma lem_conc2_pointwise {xhat mu alpha eta C : ℝ} (hxhat : 0 ≤ xhat) (hmu : 0 < mu)
    (halpha : alpha ≤ eta * mu) (hC : 0 ≤ C) (hdev : |xhat - mu| ≤ alpha * C) :
    max (0 : ℝ) (1 - eta * C) * xhat ≤ mu ∧
      (eta * C ≤ 1 / 4 → mu ≤ (1 + 4 / 3 * eta * C) * xhat) := by
  have hdev' : |xhat - mu| ≤ eta * mu * C := hdev.trans (mul_le_mul_of_nonneg_right halpha hC)
  have hlow : max (0 : ℝ) (1 - eta * C) * xhat ≤ mu := by
    by_cases h1 : 1 - eta * C ≤ 0
    · rw [max_eq_left h1, zero_mul]
      exact hmu.le
    · push Not at h1
      rw [max_eq_right h1.le]
      have hx_le : xhat ≤ mu * (1 + eta * C) := by
        have := (abs_le.mp hdev').2
        linarith
      have hmul : (1 - eta * C) * xhat ≤ (1 - eta * C) * (mu * (1 + eta * C)) :=
        mul_le_mul_of_nonneg_left hx_le h1.le
      refine hmul.trans ?_
      have hsq : (1 - eta * C) * (1 + eta * C) ≤ 1 := by nlinarith [sq_nonneg (eta * C)]
      nlinarith [mul_le_mul_of_nonneg_left hsq hmu.le]
  refine ⟨hlow, fun hqtr ↦ ?_⟩
  have hmu_low : mu * (1 - eta * C) ≤ xhat := by
    have := (abs_le.mp hdev').1
    linarith
  have h0 : 0 ≤ eta * C := by
    by_contra hneg; push Not at hneg
    have := (abs_nonneg (xhat - mu)).trans hdev'
    nlinarith
  have hfrac : (1 - eta * C) * (1 + 4 / 3 * eta * C) ≥ 1 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hqtr)]
  have hpos1 : 0 < 1 - eta * C := by linarith
  have h1 : mu ≤ xhat / (1 - eta * C) := (le_div_iff₀ hpos1).mpr hmu_low
  have h2 : xhat / (1 - eta * C) ≤ (1 + 4 / 3 * eta * C) * xhat := by
    rw [div_le_iff₀ hpos1]
    nlinarith
  exact h1.trans h2

/-- **Empirical multiplicative confidence bounds (`lem:0` / `lem:conc2`)**: for independent
nonnegative variables `X_i` (`i ∈ s`, `s.Nonempty`) with common mean `μ_mean > 0` and
`‖X_i - μ_mean‖_{ψ_1} ≤ α`, let `η = α / μ_mean` and `C = empConcRad s.card δ`. Then with
probability at least `1 - δ`, `max 0 (1 - η C) * \hat{X}_s ≤ μ_mean`, and if `η C ≤ 1/4`, also
`μ_mean ≤ (1 + 4/3 η C) \hat{X}_s`. -/
theorem lem_conc2 {ι : Type*} {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty)
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_mem : ∀ i ∈ s, MemOrliczPsi 1 (X i) μ)
    (hX_nonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] X i)
    {mu_mean alpha : ℝ} (hmu : 0 < mu_mean)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = mu_mean)
    (hα : ∀ i ∈ s, psiOrliczNorm 1 (fun ω ↦ X i ω - mu_mean) μ ≤ alpha)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let eta : ℝ := alpha / mu_mean
    let C : ℝ := empConcRad s.card δ
    1 - δ ≤ μ.real {ω | max (0 : ℝ) (1 - eta * C) * ((∑ i ∈ s, X i ω) / s.card) ≤ mu_mean} ∧
      (eta * C ≤ 1 / 4 →
        1 - δ ≤ μ.real {ω |
          max (0 : ℝ) (1 - eta * C) * ((∑ i ∈ s, X i ω) / s.card) ≤ mu_mean ∧
          mu_mean ≤ (1 + 4 / 3 * eta * C) * ((∑ i ∈ s, X i ω) / s.card)}) := by
  intro eta C
  have hprob : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - mu_mean
  have hY_ind : iIndepFun Y μ :=
    h_indep.comp (fun _ x ↦ x - mu_mean) (fun _ ↦ measurable_id.sub_const _)
  have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ :=
    fun i hi ↦ (hX_meas i hi).sub aestronglyMeasurable_const
  have hY_mem : ∀ i ∈ s, MemOrliczPsi 1 (Y i) μ := fun i hi ↦ by
    have hconst : MemOrliczPsi 1 (fun _ : Ω ↦ mu_mean) μ := by
      rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]
      exact ENNReal.ofReal_ne_top
    exact (hX_mem i hi).sub_of_one_le le_rfl (hX_meas i hi) aestronglyMeasurable_const hconst
  have hY_mean : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0 := fun i hi ↦ by
    have hint := (hX_mem i hi).integrable zero_lt_one (hX_meas i hi)
    rw [show Y i = fun ω ↦ X i ω - mu_mean from rfl,
      integral_sub hint (integrable_const mu_mean), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hX_mean i hi, sub_self]
  have hconc := prop_concentration s hY_ind hY_meas hY_mem hY_mean hα hδ0 hδ1
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have havg_eq : ∀ ω, (∑ i ∈ s, Y i ω) / s.card = (∑ i ∈ s, X i ω) / s.card - mu_mean :=
    fun ω ↦ by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hm_pos.ne']
  have hα_nn : 0 ≤ alpha := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (psiOrliczNorm_nonneg 1 (Y i₀) μ).trans (hα i₀ hi₀)
  have hC_nn : 0 ≤ C := empConcRad_nonneg s.card hδ0 (by linarith)
  have hrad_le : 2 * alpha * (√(Real.log (2 / δ) / s.card) +
      Real.log (2 / δ) / (2 * s.card)) ≤ alpha * C := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) / s.card :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))) (by positivity)
    dsimp only [C]; rw [empConcRad_def]
    have h1 : 2 * alpha * (√(Real.log (2 / δ) / s.card) + Real.log (2 / δ) / (2 * s.card)) =
        alpha * (2 * √(Real.log (2 / δ) / s.card) + Real.log (2 / δ) / s.card) := by ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hα_nn
    linarith [hlog_nn]
  have hall_nn : ∀ᵐ ω ∂μ, 0 ≤ (∑ i ∈ s, X i ω) / s.card := by
    have hae := (eventually_all_finset s).mpr hX_nonneg
    filter_upwards [hae] with ω hω
    exact div_nonneg (Finset.sum_nonneg fun i hi ↦ hω i hi) (Nat.cast_nonneg _)
  have hbad_le : μ.real {ω | alpha * C < |(∑ i ∈ s, X i ω) / s.card - mu_mean|} ≤ δ := by
    refine (measureReal_mono ?_).trans hconc
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [havg_eq ω]
    exact hrad_le.trans_lt hω
  have hgood_meas : 1 - δ ≤
      μ.real {ω | 0 ≤ (∑ i ∈ s, X i ω) / s.card ∧
        |(∑ i ∈ s, X i ω) / s.card - mu_mean| ≤ alpha * C} := by
    set B := {ω | 0 ≤ (∑ i ∈ s, X i ω) / s.card ∧
      |(∑ i ∈ s, X i ω) / s.card - mu_mean| ≤ alpha * C}
    have hcov : {ω | 0 ≤ (∑ i ∈ s, X i ω) / s.card} ⊆
        B ∪ {ω | alpha * C < |(∑ i ∈ s, X i ω) / s.card - mu_mean|} := by
      intro ω hω
      by_cases hle : |(∑ i ∈ s, X i ω) / s.card - mu_mean| ≤ alpha * C
      · exact Or.inl ⟨hω, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    have huniv : μ.real {ω | 0 ≤ (∑ i ∈ s, X i ω) / s.card} = 1 := by
      rw [measureReal_def, show {ω | 0 ≤ (∑ i ∈ s, X i ω) / s.card} =
        {ω | ¬ (0 ≤ (∑ i ∈ s, X i ω) / s.card)}ᶜ from by ext ω; simp]
      have hnull : μ {ω | ¬ (0 ≤ (∑ i ∈ s, X i ω) / s.card)} = 0 := ae_iff.mp hall_nn
      rw [measure_compl₀ (NullMeasurableSet.of_null hnull) (measure_ne_top μ _),
        hnull, measure_univ, tsub_zero, ENNReal.toReal_one]
    have hsplit := (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    rw [huniv] at hsplit
    linarith
  have heta_eq : alpha = eta * mu_mean := by dsimp [eta]; field_simp [hmu.ne']
  constructor
  · refine hgood_meas.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
    exact (lem_conc2_pointwise hω.1 hmu heta_eq.le hC_nn hω.2).1
  · intro hqtr
    refine hgood_meas.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
    have hpt := lem_conc2_pointwise hω.1 hmu heta_eq.le hC_nn hω.2
    exact ⟨hpt.1, hpt.2 hqtr⟩

end EmpiricalConc

/-! ### Expected maximum of `ψ_1` variables (`lem:exp_max`) and nonnegative mean bound -/

section ExpectedMaxAndMean

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma aestronglyMeasurable_sup'_of_integrable {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    (hs : s.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with hse | hs'
      · subst hse
        simpa using (hX a (Finset.mem_insert_self a ∅)).1
      · have ha_int := hX a (Finset.mem_insert_self a s)
        have ih' := ih hs' (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))
        have hfun : (fun ω ↦ (insert a s).sup' hs (fun i ↦ X i ω)) =
            fun ω ↦ max (X a ω) (s.sup' hs' (fun i ↦ X i ω)) := by
          ext ω; exact Finset.sup'_insert hs' (fun i ↦ X i ω)
        rw [hfun]
        exact (ha_int.1.aemeasurable.max ih'.aemeasurable).aestronglyMeasurable

private lemma integrable_sup'_of_integrable {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    (hs : s.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ := by
  have hmeas := aestronglyMeasurable_sup'_of_integrable s hs hX
  have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, |X i ω|) μ :=
    integrable_finsetSum s fun i hi ↦ (hX i hi).abs
  refine hsum_int.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  let i₀ := hs.choose
  have hi₀ : i₀ ∈ s := hs.choose_spec
  refine ⟨?_, Finset.sup'_le hs _ fun i hi ↦
    (le_abs_self (X i ω)).trans (Finset.single_le_sum (f := fun j ↦ |X j ω|)
      (fun _ _ ↦ abs_nonneg _) hi)⟩
  calc -(∑ i ∈ s, |X i ω|) ≤ -|X i₀ ω| :=
        neg_le_neg (Finset.single_le_sum (f := fun j ↦ |X j ω|) (fun _ _ ↦ abs_nonneg _) hi₀)
    _ ≤ X i₀ ω := neg_abs_le _
    _ ≤ s.sup' hs (fun i ↦ X i ω) := Finset.le_sup' (fun i ↦ X i ω) hi₀

/-- **Expected maximum of sub-exponential variables (`lem:exp_max`)**: for any nonempty finite
family `(X_i)_{i ∈ s}` in `L^{\psi_1}(μ)` with `‖X_i - E[X_i]‖_{ψ_1} ≤ α`,
`E[\max_{i ∈ s} X_i] ≤ \max_{i ∈ s} E[X_i] + 4 α \log |s|`. -/
theorem integral_sup'_le_of_memOrliczPsi_one {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Finset ι) (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX_meas : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    (hX_mem : ∀ i ∈ s, MemOrliczPsi 1 (X i) μ)
    {α : ℝ} (hα : ∀ i ∈ s, psiOrliczNorm 1 (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ ≤ α) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ ∧
      ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ ≤
        s.sup' hs (fun i ↦ ∫ ω', X i ω' ∂μ) + 4 * α * Real.log (s.card : ℝ) := by
  have hX_int : ∀ i ∈ s, Integrable (X i) μ :=
    fun i hi ↦ (hX_mem i hi).integrable zero_lt_one (hX_meas i hi)
  have hsupX_int : Integrable (fun ω ↦ s.sup' hs (fun i ↦ X i ω)) μ :=
    integrable_sup'_of_integrable s hs hX_int
  refine ⟨hsupX_int, ?_⟩
  let mu_vec : ι → ℝ := fun i ↦ ∫ ω', X i ω' ∂μ
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - mu_vec i
  have hY_meas : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ :=
    fun i hi ↦ (hX_meas i hi).sub aestronglyMeasurable_const
  have hY_mem : ∀ i ∈ s, MemOrliczPsi 1 (Y i) μ := fun i hi ↦
    (psiOrliczNorm_sub_integral_le_two_mul le_rfl (hX_meas i hi) (hX_mem i hi)).1
  have hY_int : ∀ i ∈ s, Integrable (Y i) μ :=
    fun i hi ↦ (hX_int i hi).sub (integrable_const _)
  have hsupY_int : Integrable (fun ω ↦ s.sup' hs (fun i ↦ Y i ω)) μ :=
    integrable_sup'_of_integrable s hs hY_int
  have hpt_sup : ∀ ω, s.sup' hs (fun i ↦ X i ω) ≤
      s.sup' hs mu_vec + s.sup' hs (fun i ↦ Y i ω) := fun ω ↦ by
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    calc X i ω = mu_vec i + Y i ω := by dsimp [Y]; ring
      _ ≤ s.sup' hs mu_vec + s.sup' hs (fun i ↦ Y i ω) :=
          add_le_add (Finset.le_sup' mu_vec hi) (Finset.le_sup' (fun j ↦ Y j ω) hi)
  have hint_sup : ∫ ω, s.sup' hs (fun i ↦ X i ω) ∂μ ≤
      s.sup' hs mu_vec + ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ := by
    have hmono := integral_mono hsupX_int ((integrable_const (s.sup' hs mu_vec)).add hsupY_int)
      hpt_sup
    simpa only [Pi.add_apply, integral_add (integrable_const (s.sup' hs mu_vec)) hsupY_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul] using hmono
  have hY_sup_le : ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ ≤ 4 * α * Real.log (s.card : ℝ) := by
    let i₀ := hs.choose
    have hi₀ : i₀ ∈ s := hs.choose_spec
    have hα_nn : 0 ≤ α := (psiOrliczNorm_nonneg 1 (Y i₀) μ).trans (hα i₀ hi₀)
    by_cases hcard : s.card ≤ 1
    · have hcard1 : s.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hs)
      obtain ⟨u, hsu⟩ := Finset.card_eq_one.mp hcard1
      have hsu_mem : u ∈ s := hsu ▸ Finset.mem_singleton_self u
      have hsup_eq : (fun ω ↦ s.sup' hs (fun i ↦ Y i ω)) = Y u := by
        ext ω
        refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ ?_)
          (Finset.le_sup' (fun i ↦ Y i ω) hsu_mem)
        rw [hsu, Finset.mem_singleton] at hi
        rw [hi]
      rw [hsup_eq, hsu, Finset.card_singleton, Nat.cast_one, Real.log_one, mul_zero]
      have hu_mean : ∫ ω, Y u ω ∂μ = 0 := by
        rw [show Y u = fun ω ↦ X u ω - mu_vec u from rfl,
          integral_sub (hX_int u hsu_mem) (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      exact hu_mean.le
    · push Not at hcard
      have hs2 : (2 : ℕ) ≤ s.card := hcard
      have hm_gt1 : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast (by omega : 1 < s.card)
      have hlog_nn : 0 ≤ Real.log (s.card : ℝ) := Real.log_nonneg hm_gt1.le
      rcases hα_nn.eq_or_lt with hα0 | hα_pos
      · have hall0 : ∀ i ∈ s, Y i =ᵐ[μ] 0 := fun i hi ↦
          ae_eq_zero_of_psiOrliczNorm_one_eq_zero (hY_meas i hi) (hY_mem i hi)
            (le_antisymm (hα i hi |>.trans hα0.symm.le) (psiOrliczNorm_nonneg 1 (Y i) μ))
        have hsup0 : (fun ω ↦ s.sup' hs (fun i ↦ Y i ω)) =ᵐ[μ] 0 := by
          filter_upwards [(eventually_all_finset s).mpr hall0] with ω hω
          exact le_antisymm (Finset.sup'_le hs _ fun i hi ↦ (hω i hi).le)
            ((hω i₀ hi₀).symm.le.trans (Finset.le_sup' (fun i ↦ Y i ω) hi₀))
        rw [integral_congr_ae hsup0, ← hα0]
        simp
      · set m : ℝ := (s.card : ℝ)
        set lam : ℝ := (1 - 1 / m) / α
        have hm_pos : 0 < m := by positivity
        have h1m_pos : 0 < 1 - 1 / m := sub_pos.mpr ((div_lt_one hm_pos).mpr hm_gt1)
        have hlam_pos : 0 < lam := div_pos h1m_pos hα_pos
        have hlam_α : |lam| * α < 1 := by
          rw [abs_of_pos hlam_pos]
          dsimp [lam]
          rw [div_mul_cancel₀ _ hα_pos.ne']
          linarith [one_div_pos.mpr hm_pos]
        have hexp_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (lam * Y i ω)) μ := fun i hi ↦
          (mgf_le_of_memOrliczPsi_one (hY_meas i hi) (hY_mem i hi) (hα i hi) hlam_α).1
        have hexp_mgf : ∀ i ∈ s, ∫ ω, Real.exp (lam * Y i ω) ∂μ ≤ m := fun i hi ↦ by
          have hm1 := (mgf_le_of_memOrliczPsi_one (hY_meas i hi) (hY_mem i hi)
            (hα i hi) hlam_α).2
          rw [mgf] at hm1
          refine hm1.trans_eq ?_
          rw [abs_of_pos hlam_pos]
          dsimp [lam]
          rw [div_mul_cancel₀ _ hα_pos.ne', show 1 - (1 - 1 / m) = 1 / m by ring, one_div_one_div]
        have hsum_exp_int : Integrable (fun ω ↦ ∑ i ∈ s, Real.exp (lam * Y i ω)) μ :=
          integrable_finsetSum s hexp_int
        have hsup_exp_int : Integrable (fun ω ↦ Real.exp (lam * s.sup' hs (fun i ↦ Y i ω))) μ := by
          refine hsum_exp_int.mono'
            ((Real.continuous_exp.measurable.comp_aemeasurable
              (hsupY_int.1.aemeasurable.const_mul lam)).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
          rw [hj_eq]
          exact Finset.single_le_sum (f := fun i ↦ Real.exp (lam * Y i ω))
            (fun _ _ ↦ Real.exp_nonneg _) hj
        have hpt_exp : ∀ ω, Real.exp (lam * s.sup' hs (fun i ↦ Y i ω)) ≤
            ∑ i ∈ s, Real.exp (lam * Y i ω) := fun ω ↦ by
          obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ Y i ω)
          rw [hj_eq]
          exact Finset.single_le_sum (f := fun i ↦ Real.exp (lam * Y i ω))
            (fun _ _ ↦ Real.exp_nonneg _) hj
        have hjensen : Real.exp (lam * ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ) ≤ m ^ 2 := by
          calc Real.exp (lam * ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ)
              = Real.exp (∫ ω, lam * s.sup' hs (fun i ↦ Y i ω) ∂μ) := by
                  rw [integral_const_mul]
            _ ≤ ∫ ω, Real.exp (lam * s.sup' hs (fun i ↦ Y i ω)) ∂μ :=
                  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
                    (by simp) (hsupY_int.const_mul lam) hsup_exp_int
            _ ≤ ∫ ω, ∑ i ∈ s, Real.exp (lam * Y i ω) ∂μ :=
                  integral_mono hsup_exp_int hsum_exp_int hpt_exp
            _ = ∑ i ∈ s, ∫ ω, Real.exp (lam * Y i ω) ∂μ := integral_finsetSum s hexp_int
            _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hexp_mgf
            _ = m ^ 2 := by simp [m, sq]
        have hlog_le : lam * ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ ≤ 2 * Real.log m := by
          have h1 := (Real.le_log_iff_exp_le (by positivity : 0 < m ^ 2)).mpr hjensen
          simpa [Real.log_pow] using h1
        have hdiv_le : ∫ ω, s.sup' hs (fun i ↦ Y i ω) ∂μ ≤ 2 * Real.log m / lam :=
          (le_div_iff₀' hlam_pos).mpr hlog_le
        refine hdiv_le.trans ?_
        have hm2_le : 2 ≤ m := by dsimp [m]; exact_mod_cast hs2
        have hfrac_le : m / (m - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        have hlog_m : 2 * Real.log m / lam = 2 * α * (m / (m - 1)) * Real.log m := by
          dsimp [lam]; field_simp [hα_pos.ne', hm_pos.ne', show m - 1 ≠ 0 by linarith]
        rw [hlog_m]
        nlinarith [mul_nonneg hα_pos.le hlog_nn]
  exact hint_sup.trans (add_le_add le_rfl hY_sup_le)

/-- For any `ψ_1` random variable `X` with `‖X‖_{ψ_1} ≤ α`, Jensen's inequality gives
`∫ X dμ ≤ (log 2) α ≤ α`. -/
lemma integral_le_log_two_mul_psiOrliczNorm {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    {α : ℝ} (hα : psiOrliczNorm 1 X μ ≤ α) :
    ∫ ω, X ω ∂μ ≤ Real.log 2 * α ∧ ∫ ω, X ω ∂μ ≤ α := by
  have hα_nn : 0 ≤ α := (psiOrliczNorm_nonneg 1 X μ).trans hα
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
  have h1 : ∫ ω, X ω ∂μ ≤ Real.log 2 * α := by
    rcases hα_nn.eq_or_lt with rfl | hα_pos
    · have hnorm0 : psiOrliczNorm 1 X μ = 0 :=
        le_antisymm hα (psiOrliczNorm_nonneg 1 X μ)
      have hX0 := ae_eq_zero_of_psiOrliczNorm_one_eq_zero hX hmem hnorm0
      rw [integral_congr_ae hX0]
      simp
    · have hint_X : Integrable X μ := hmem.integrable zero_lt_one hX
      have hint_abs := integrable_exp_abs_div hX hmem hα_pos hα
      have hint_div : Integrable (fun ω ↦ X ω / α) μ := hint_X.div_const α
      have hint_exp : Integrable (fun ω ↦ Real.exp (X ω / α)) μ := by
        refine hint_abs.mono'
          ((Real.continuous_exp.measurable.comp_aemeasurable
            (hX.aemeasurable.div_const α)).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_abs_self _) hα_pos.le)
      have hjensen : Real.exp (∫ ω, X ω / α ∂μ) ≤ 2 := by
        calc Real.exp (∫ ω, X ω / α ∂μ)
            ≤ ∫ ω, Real.exp (X ω / α) ∂μ :=
              convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
                (by simp) hint_div hint_exp
          _ ≤ ∫ ω, Real.exp (|X ω| / α) ∂μ :=
              integral_mono hint_exp hint_abs fun ω ↦
                Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_abs_self _) hα_pos.le)
          _ ≤ 2 := integral_exp_abs_div_le_two hX hmem hα_pos hα
      rw [integral_div] at hjensen
      have hlog := (Real.le_log_iff_exp_le zero_lt_two).mpr hjensen
      exact (div_le_iff₀ hα_pos).mp hlog
  exact ⟨h1, h1.trans (mul_le_of_le_one_left hα_nn hlog2)⟩

end ExpectedMaxAndMean

end Papers.arxiv_2502_00775

end
