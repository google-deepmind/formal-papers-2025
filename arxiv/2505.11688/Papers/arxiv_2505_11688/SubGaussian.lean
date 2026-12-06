module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Yuchen Fang, Javad Lavaei, "On
   the Sharp Input-Output Analysis of Nonlinear Systems under Adversarial Attacks",
   arXiv:2505.11688v3, https://arxiv.org/abs/2505.11688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczCondExp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar Sub-Gaussian Orlicz Characterizations, Moments, MGF, and Independent Sums

Scalar $\psi_2$ Orlicz norm characterizations on probability spaces, squared $\psi_1$ norm
equivalence, finite-sum and Euclidean-combination triangle bounds, polynomial moment growth,
zero-mean moment-generating function bounds, one-sided Hoeffding tail inequalities, and sums of
independent centered sub-Gaussian random variables (`arXiv:2505.11688v3`).

## Main declarations

* `psiOrliczNorm_two_le_iff_integral_exp_sq_le_two`,
  `memOrliczPsi_two_iff_exists_integral_exp_sq_le_two`, `psiOrliczNorm_two_eq_sInf`:
  probability-space exponential-moment characterization and infimum formula for `psiOrliczNorm 2`.
* `eOrliczPsiNorm_two_sq_eq_eOrliczPsiNorm_one_sq`, `memOrliczPsi_two_iff_memOrliczPsi_one_sq`,
  `psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq`, `psiOrliczNorm_one_sq_eq_sInf`: identity
  `‖w‖_{ψ_2}^2 = ‖w^2‖_{ψ_1}` and $\psi_1$ infimum formula for $w^2$.
* `memOrliczPsi_two_finset_sum_le`, `psiOrliczNorm_two_sqrt_sum_sq_le`: finite-sum triangle
  inequality for `psiOrliczNorm 2` and $\psi_2$ norm bound for $\sqrt{\sum_i X_i^2}$.
* `integral_abs_le_psiOrliczNorm_two`, `integral_sq_le_psiOrliczNorm_two_sq`,
  `integral_abs_cube_le_six_mul_psiOrliczNorm_two_cube`,
  `integral_abs_pow_le_of_memOrliczPsi_two`, `exists_integral_abs_pow_le_of_memOrliczPsi_two`:
  low-order and general $L^k$ moment bounds under `MemOrliczPsi 2`.
* `hasSubgaussianMGF_of_memOrliczPsi_two_of_integral_eq_zero`,
  `measureReal_ge_le_of_memOrliczPsi_two_of_integral_eq_zero`,
  `measureReal_le_neg_le_of_memOrliczPsi_two_of_integral_eq_zero`: zero-mean sub-Gaussian MGF with
  parameter `12 * s ^ 2` and one-sided Hoeffding tail bounds.
* `psiOrliczNorm_two_sum_le_of_iIndepFun`, `exists_psiOrliczNorm_two_sum_le_of_iIndepFun`:
  $\psi_2$ Orlicz norm bounds for sums of independent mean-zero sub-Gaussian random variables.

## Source correspondence

In `example_paper.tex` (`arXiv:2505.11688v3`, `Appendix B`):
* `Definition B.1`, `Eq. (23)`, `Eq. (24)` —
  `psiOrliczNorm_two_le_iff_integral_exp_sq_le_two`,
  `memOrliczPsi_two_iff_exists_integral_exp_sq_le_two`, `psiOrliczNorm_two_eq_sInf`.
* `Eq. (25a)`, `Eq. (25b)`, `Eq. (25c)`, `Eq. (26a)`, `Eq. (26b)` —
  `integral_abs_le_psiOrliczNorm_two`, `integral_sq_le_psiOrliczNorm_two_sq`,
  `integral_abs_cube_le_six_mul_psiOrliczNorm_two_cube`,
  `integral_abs_pow_le_of_memOrliczPsi_two`, `exists_integral_abs_pow_le_of_memOrliczPsi_two`,
  `hasSubgaussianMGF_of_memOrliczPsi_two_of_integral_eq_zero`,
  `measureReal_ge_le_of_memOrliczPsi_two_of_integral_eq_zero`,
  `measureReal_le_neg_le_of_memOrliczPsi_two_of_integral_eq_zero` (together with
  `ProbabilityTheory.measureReal_abs_ge_le_of_memOrliczPsi` and
  `ProbabilityTheory.psiOrliczNorm_sub_integral_le_two_mul` for `Lemma B.2`).
* `Lemma B.3` — `psiOrliczNorm_two_sum_le_of_iIndepFun`,
  `exists_psiOrliczNorm_two_sum_le_of_iIndepFun`.
* `Lemma B.5`, `Lemma D.2` —
  `eOrliczPsiNorm_two_sq_eq_eOrliczPsiNorm_one_sq`, `memOrliczPsi_two_iff_memOrliczPsi_one_sq`,
  `psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq`, `psiOrliczNorm_one_sq_eq_sInf`,
  `memOrliczPsi_two_finset_sum_le`, `psiOrliczNorm_two_sqrt_sum_sq_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_11688

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

/-! ### Scalar $\psi_2$ probability-space characterization and squared $\psi_1$ equivalence -/

section ScalarCharacterization

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma psiOrlicz_two_div_eq (u c : ℝ) :
    psiOrlicz 2 (|u| / c) = Real.exp (u ^ 2 / c ^ 2) - 1 := by
  rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]

private lemma psiOrlicz_one_sq_div_eq (u c : ℝ) :
    psiOrlicz 1 (|u ^ 2| / c) = Real.exp (u ^ 2 / c) - 1 := by
  rw [psiOrlicz_def, Real.rpow_one, abs_of_nonneg (sq_nonneg u)]

/-- On a probability space, an a.e.-strongly-measurable scalar random variable $w$ belongs to
$L^{\psi_2}(\mu)$ with $\|w\|_{\psi_2} \le c$ ($c > 0$) if and only if $\exp(w^2 / c^2)$ is
integrable and $\int \exp(w^2 / c^2)\,d\mu \le 2$. -/
theorem psiOrliczNorm_two_le_iff_integral_exp_sq_le_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ) {c : ℝ} (hc : 0 < c) :
    MemOrliczPsi 2 w μ ∧ psiOrliczNorm 2 w μ ≤ c ↔
      Integrable (fun ω ↦ Real.exp ((w ω) ^ 2 / c ^ 2)) μ ∧
        ∫ ω, Real.exp ((w ω) ^ 2 / c ^ 2) ∂μ ≤ 2 := by
  set cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hcNN : 0 < cNN := NNReal.coe_pos.mp hc
  have he_iff : MemOrliczPsi 2 w μ ∧ psiOrliczNorm 2 w μ ≤ c ↔
      eOrliczPsiNorm 2 w μ ≤ (cNN : ℝ≥0∞) := by
    refine ⟨fun ⟨hmem, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
    · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem, ← psiOrliczNorm_def]
      exact ENNReal.ofReal_le_ofReal hle
    · refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hle, ?_⟩
      rw [← ENNReal.ofReal_coe_nnreal] at hle
      rw [psiOrliczNorm_def]
      exact ENNReal.toReal_le_of_le_ofReal hc.le hle
  rw [he_iff, eOrliczPsiNorm_le_coe_iff zero_lt_two hw hcNN]
  refine ⟨fun hmod ↦ ?_, fun ⟨hint, hle⟩ ↦ ?_⟩
  · have hf_meas : AEStronglyMeasurable (fun ω ↦ Real.exp ((w ω) ^ 2 / c ^ 2)) μ :=
      (Real.continuous_exp.comp ((continuous_pow 2).div_const (c ^ 2))).comp_aestronglyMeasurable
        hw
    have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp ((w ω) ^ 2 / c ^ 2)) ∂μ ≤ 2 := by
      simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp ((w ω) ^ 2 / c ^ 2)) =
          ENNReal.ofReal (psiOrlicz 2 (|w ω| / (cNN : ℝ))) + 1 from fun ω ↦ by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (psiOrlicz_nonneg 2 (by positivity))
          zero_le_one, show (cNN : ℝ) = c from rfl, psiOrlicz_two_div_eq, sub_add_cancel]]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      exact (add_le_add_left hmod 1).trans_eq one_add_one_eq_two
    have hint : Integrable (fun ω ↦ Real.exp ((w ω) ^ 2 / c ^ 2)) μ :=
      ⟨hf_meas, (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr (hlint.trans_lt ENNReal.ofNat_lt_top)⟩
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_two,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact hlint.trans_eq (by norm_num)
  · have hg_int : Integrable (fun ω ↦ psiOrlicz 2 (|w ω| / (cNN : ℝ))) μ := by
      simp_rw [show (cNN : ℝ) = c from rfl, psiOrlicz_two_div_eq]
      exact hint.sub (integrable_const 1)
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun _ ↦ psiOrlicz_nonneg 2 (by positivity)), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [show (cNN : ℝ) = c from rfl, psiOrlicz_two_div_eq]
    rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]
    linarith

/-- On a probability space, an a.e.-strongly-measurable scalar random variable $w$ belongs to
$L^{\psi_2}(\mu)$ if and only if there exists $c > 0$ such that $\exp(w^2 / c^2)$ is integrable
and $\int \exp(w^2 / c^2)\,d\mu \le 2$. -/
theorem memOrliczPsi_two_iff_exists_integral_exp_sq_le_two {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ) :
    MemOrliczPsi 2 w μ ↔
      ∃ c > 0, Integrable (fun ω ↦ Real.exp ((w ω) ^ 2 / c ^ 2)) μ ∧
        ∫ ω, Real.exp ((w ω) ^ 2 / c ^ 2) ∂μ ≤ 2 := by
  refine ⟨fun hmem ↦ ?_, fun ⟨c, hc, hint, hle⟩ ↦
    ((psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hc).mpr ⟨hint, hle⟩).1⟩
  refine ⟨psiOrliczNorm 2 w μ + 1, by linarith [psiOrliczNorm_nonneg 2 w μ], ?_⟩
  exact (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw
    (by linarith [psiOrliczNorm_nonneg 2 w μ])).mp ⟨hmem, by linarith⟩

private lemma eq_sInf_of_mem_iff {S : Set ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hiff : ∀ c : ℝ, c ∈ S ↔ 0 < c ∧ a ≤ c) : a = sInf S := by
  have hbdd : BddBelow S := ⟨a, fun c hc ↦ ((hiff c).mp hc).2⟩
  have hne : S.Nonempty := ⟨a + 1, (hiff (a + 1)).mpr ⟨by linarith, by linarith⟩⟩
  refine le_antisymm (le_csInf hne fun c hc ↦ ((hiff c).mp hc).2) ?_
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  linarith [csInf_le hbdd ((hiff (a + ε / 2)).mpr ⟨by linarith, by linarith⟩)]

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$,
`psiOrliczNorm 2 w μ` equals the infimum of all $c > 0$ with $\int \exp(w^2 / c^2)\,d\mu \le 2$. -/
theorem psiOrliczNorm_two_eq_sInf {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw : AEStronglyMeasurable w μ) (hmem : MemOrliczPsi 2 w μ) :
    psiOrliczNorm 2 w μ =
      sInf {c : ℝ | 0 < c ∧ Integrable (fun ω ↦ Real.exp ((w ω) ^ 2 / c ^ 2)) μ ∧
        ∫ ω, Real.exp ((w ω) ^ 2 / c ^ 2) ∂μ ≤ 2} := by
  exact eq_sInf_of_mem_iff (psiOrliczNorm_nonneg 2 w μ) fun _ ↦
    ⟨fun ⟨hc, hint, hle⟩ ↦ ⟨hc,
      ((psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hc).mpr ⟨hint, hle⟩).2⟩,
    fun ⟨hc, hsc⟩ ↦ ⟨hc,
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hc).mp ⟨hmem, hsc⟩⟩⟩

/-- The squared extended $\psi_2$ norm of $w$ equals the extended $\psi_1$ norm of $w^2$. -/
theorem eOrliczPsiNorm_two_sq_eq_eOrliczPsiNorm_one_sq (w : Ω → ℝ) (μ : Measure Ω) :
    (eOrliczPsiNorm 2 w μ) ^ 2 = eOrliczPsiNorm 1 (fun ω ↦ (w ω) ^ 2) μ := by
  rw [← ENNReal.rpow_two]
  refine le_antisymm ?_ ?_
  · rw [eOrliczPsiNorm_def (1 : ℝ)]
    refine le_iInf₂ fun d hd ↦ le_iInf fun hint ↦ ?_
    have hc_pos : 0 < d.sqrt := NNReal.sqrt_pos.mpr hd
    have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|w ω| / (d.sqrt : ℝ))) ∂μ ≤ 1 :=
      (lintegral_congr fun ω ↦ by
        rw [psiOrlicz_two_div_eq, psiOrlicz_one_sq_div_eq, ← NNReal.coe_pow, NNReal.sq_sqrt]
      ).trans_le hint
    calc (eOrliczPsiNorm 2 w μ) ^ (2 : ℝ)
        ≤ ((d.sqrt : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ zero_le_two
          rw [eOrliczPsiNorm_def]
          exact iInf₂_le_of_le d.sqrt hc_pos (iInf_le _ hmod)
      _ = (d : ℝ≥0∞) := by rw [ENNReal.rpow_two, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  · rw [← ENNReal.rpow_inv_le_iff zero_lt_two, eOrliczPsiNorm_def 2]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    rw [ENNReal.rpow_inv_le_iff zero_lt_two]
    have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|(w ω) ^ 2| / ((c ^ 2 : ℝ≥0) : ℝ))) ∂μ ≤ 1 :=
      (lintegral_congr fun ω ↦ by
        rw [psiOrlicz_one_sq_div_eq, psiOrlicz_two_div_eq, NNReal.coe_pow]).trans_le hint
    calc eOrliczPsiNorm 1 (fun ω ↦ (w ω) ^ 2) μ
        ≤ ((c ^ 2 : ℝ≥0) : ℝ≥0∞) := by
          rw [eOrliczPsiNorm_def]
          exact iInf₂_le_of_le (c ^ 2) (pow_pos hc 2) (iInf_le _ hmod)
      _ = (c : ℝ≥0∞) ^ (2 : ℝ) := by rw [ENNReal.rpow_two, ENNReal.coe_pow]

/-- A scalar random variable $w$ belongs to $L^{\psi_2}(\mu)$ if and only if $w^2$ belongs to
$L^{\psi_1}(\mu)$. -/
theorem memOrliczPsi_two_iff_memOrliczPsi_one_sq {w : Ω → ℝ} {μ : Measure Ω} :
    MemOrliczPsi 2 w μ ↔ MemOrliczPsi 1 (fun ω ↦ (w ω) ^ 2) μ := by
  simp [memOrliczPsi_iff, ← eOrliczPsiNorm_two_sq_eq_eOrliczPsiNorm_one_sq]

/-- The squared real $\psi_2$ Orlicz norm of $w$ equals the real $\psi_1$ Orlicz norm of $w^2$. -/
theorem psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq (w : Ω → ℝ) (μ : Measure Ω) :
    (psiOrliczNorm 2 w μ) ^ 2 = psiOrliczNorm 1 (fun ω ↦ (w ω) ^ 2) μ := by
  rw [psiOrliczNorm_def, psiOrliczNorm_def, ← eOrliczPsiNorm_two_sq_eq_eOrliczPsiNorm_one_sq,
    ENNReal.toReal_pow]

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$, the
$\psi_1$ Orlicz norm of $w^2$ equals the infimum of all $c > 0$ such that $\exp(w^2 / c)$ is
integrable and $\int \exp(w^2 / c)\,d\mu \le 2$. -/
theorem psiOrliczNorm_one_sq_eq_sInf {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw : AEStronglyMeasurable w μ) (hmem : MemOrliczPsi 2 w μ) :
    psiOrliczNorm 1 (fun ω ↦ (w ω) ^ 2) μ =
      sInf {c : ℝ | 0 < c ∧ Integrable (fun ω ↦ Real.exp ((w ω) ^ 2 / c)) μ ∧
        ∫ ω, Real.exp ((w ω) ^ 2 / c) ∂μ ≤ 2} := by
  rw [← psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq]
  have hs_nn : 0 ≤ psiOrliczNorm 2 w μ := psiOrliczNorm_nonneg 2 w μ
  refine eq_sInf_of_mem_iff (sq_nonneg _) fun c ↦ ⟨fun ⟨hc, hint, hle⟩ ↦ ⟨hc, ?_⟩,
    fun ⟨hc, hsc⟩ ↦ ⟨hc, ?_⟩⟩
  · rw [← Real.sq_sqrt hc.le] at hint hle ⊢
    exact pow_le_pow_left₀ hs_nn ((psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw
      (Real.sqrt_pos.mpr hc)).mpr ⟨hint, hle⟩).2 2
  · have hs_le : psiOrliczNorm 2 w μ ≤ Real.sqrt c := by
      simpa only [Real.sqrt_sq hs_nn] using Real.sqrt_le_sqrt hsc
    rw [← Real.sq_sqrt hc.le]
    exact (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw
      (Real.sqrt_pos.mpr hc)).mp ⟨hmem, hs_le⟩

private lemma memOrliczPsi_finset_sum_le_of_one_le {ι : Type*} {α : ℝ} (hα : 1 ≤ α)
    {μ : Measure Ω} (s : Finset ι) {Y : ι → Ω → ℝ}
    (hY : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ) (hmem : ∀ i ∈ s, MemOrliczPsi α (Y i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) μ ∧
      MemOrliczPsi α (fun ω ↦ ∑ i ∈ s, Y i ω) μ ∧
      psiOrliczNorm α (fun ω ↦ ∑ i ∈ s, Y i ω) μ ≤ ∑ i ∈ s, psiOrliczNorm α (Y i) μ := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨aestronglyMeasurable_zero, memOrliczPsi_iff.mpr
      ((eOrliczPsiNorm_zero hα0 μ).trans_ne ENNReal.zero_ne_top),
      (psiOrliczNorm_zero hα0 μ).le⟩
  | insert i₀ s hi₀ ih =>
    obtain ⟨hm_s, hmem_s, hle_s⟩ := ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hmem i (Finset.mem_insert_of_mem hi))
    have hm_0 : AEStronglyMeasurable (Y i₀) μ := hY i₀ (Finset.mem_insert_self i₀ s)
    have hmem_0 : MemOrliczPsi α (Y i₀) μ := hmem i₀ (Finset.mem_insert_self i₀ s)
    have hfun : (fun ω ↦ ∑ i ∈ insert i₀ s, Y i ω) = Y i₀ + (fun ω ↦ ∑ i ∈ s, Y i ω) := by
      ext ω; simp [Finset.sum_insert hi₀]
    rw [hfun, Finset.sum_insert hi₀]
    exact ⟨hm_0.add hm_s, hmem_0.add_of_one_le hα hm_0 hm_s hmem_s,
      (psiOrliczNorm_add_le_of_one_le hα hm_0 hm_s hmem_0 hmem_s).trans
        (add_le_add le_rfl hle_s)⟩

/-- Finite-sum triangle inequality for `MemOrliczPsi 2` and `psiOrliczNorm 2` over any finite
index set `s : Finset ι`. -/
theorem memOrliczPsi_two_finset_sum_le {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    {Y : ι → Ω → ℝ} (hY : ∀ i ∈ s, AEStronglyMeasurable (Y i) μ)
    (hmem : ∀ i ∈ s, MemOrliczPsi 2 (Y i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) μ ∧
      MemOrliczPsi 2 (fun ω ↦ ∑ i ∈ s, Y i ω) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ∑ i ∈ s, Y i ω) μ ≤ ∑ i ∈ s, psiOrliczNorm 2 (Y i) μ := by
  exact memOrliczPsi_finset_sum_le_of_one_le one_le_two s hY hmem

/-- For any finite family $X : \iota \to \Omega \to \mathbb{R}$ of a.e.-strongly-measurable
variables in $L^{\psi_2}(\mu)$, the Euclidean combination
$\omega \mapsto \sqrt{\sum_i X_i(\omega)^2}$ belongs to $L^{\psi_2}(\mu)$ and satisfies
`psiOrliczNorm 2 (fun ω ↦ √(∑ i, (X i ω) ^ 2)) μ ≤ √(∑ i, (psiOrliczNorm 2 (X i) μ) ^ 2)`. -/
theorem psiOrliczNorm_two_sqrt_sum_sq_le {ι : Type*} [Fintype ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hmem : ∀ i, MemOrliczPsi 2 (X i) μ) :
    MemOrliczPsi 2 (fun ω ↦ Real.sqrt (∑ i, (X i ω) ^ 2)) μ ∧
      psiOrliczNorm 2 (fun ω ↦ Real.sqrt (∑ i, (X i ω) ^ 2)) μ ≤
        Real.sqrt (∑ i, (psiOrliczNorm 2 (X i) μ) ^ 2) := by
  obtain ⟨_, hmem_sum, hle_sum⟩ := memOrliczPsi_finset_sum_le_of_one_le le_rfl Finset.univ
    (Y := fun i ω ↦ (X i ω) ^ 2)
    (fun i _ ↦ (continuous_pow 2).comp_aestronglyMeasurable (hX i))
    (fun i _ ↦ memOrliczPsi_two_iff_memOrliczPsi_one_sq.mp (hmem i))
  have hsq : (fun ω ↦ (Real.sqrt (∑ i, (X i ω) ^ 2)) ^ 2) = fun ω ↦ ∑ i, (X i ω) ^ 2 := by
    ext ω; exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (X i ω))
  refine ⟨memOrliczPsi_two_iff_memOrliczPsi_one_sq.mpr (hsq.symm ▸ hmem_sum), ?_⟩
  rw [← Real.sqrt_sq (psiOrliczNorm_nonneg 2 (fun ω ↦ Real.sqrt (∑ i, (X i ω) ^ 2)) μ)]
  refine Real.sqrt_le_sqrt ?_
  rw [psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq, hsq]
  exact hle_sum.trans_eq
    (Finset.sum_congr rfl fun i _ ↦ (psiOrliczNorm_two_sq_eq_psiOrliczNorm_one_sq (X i) μ).symm)

end ScalarCharacterization

/-! ### Moment bounds, zero-mean MGF, Hoeffding tails, and sums of independent sub-Gaussians -/

section MomentsAndMGF

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_zero_of_psiOrliczNorm_two_eq_zero {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hzero : psiOrliczNorm 2 X μ = 0) : X =ᵐ[μ] 0 :=
  (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp
    ((ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hmem)

private lemma integral_pow_abs_eq_zero_of_psiOrliczNorm_eq_zero {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 2 X μ)
    (hzero : psiOrliczNorm 2 X μ = 0) {k : ℕ} (hk : k ≠ 0) :
    ∫ ω, |X ω| ^ k ∂μ = 0 := by
  have hae : (fun ω ↦ |X ω| ^ k) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    (ae_zero_of_psiOrliczNorm_two_eq_zero hX hmem hzero).mono fun _ hω ↦ by
      simp [hω, zero_pow hk]
  rw [integral_congr_ae hae, integral_zero]

private lemma abs_le_half_mul_exp_sq_div {y σ : ℝ} (hσ : 0 < σ) :
    |y| ≤ (σ / 2) * Real.exp (y ^ 2 / σ ^ 2) := by
  have h1 : 2 * (|y| / σ) ≤ 1 + (|y| / σ) ^ 2 := by nlinarith [sq_nonneg (|y| / σ - 1)]
  have h2 : 1 + (|y| / σ) ^ 2 ≤ Real.exp ((|y| / σ) ^ 2) := by
    linarith [Real.add_one_le_exp ((|y| / σ) ^ 2)]
  rw [div_pow, sq_abs] at h1 h2
  have h3 : |y| / σ ≤ Real.exp (y ^ 2 / σ ^ 2) / 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hσ.le
  rwa [mul_div_cancel₀ _ hσ.ne', show σ * (Real.exp (y ^ 2 / σ ^ 2) / 2) =
    (σ / 2) * Real.exp (y ^ 2 / σ ^ 2) by ring] at h4

private lemma exp_le_add_exp_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  by_cases hx : |x| ≤ 1
  · have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith [Real.add_one_le_exp (x ^ 2)]
  · push Not at hx
    rcases lt_abs.mp hx with hx1 | hx1
    · have hx2 : x ≤ x ^ 2 := by nlinarith
      linarith [Real.exp_le_exp.mpr hx2]
    · have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hx2 : 1 - x ≤ 1 + x ^ 2 := by nlinarith
      linarith [Real.add_one_le_exp (x ^ 2)]

private lemma exp_mul_le_const_mul_exp_sq_div (t y s : ℝ) (hs : 0 < s) :
    Real.exp (t * y) ≤ Real.exp ((t * s) ^ 2 / 4) * Real.exp (y ^ 2 / s ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (y / s - t * s / 2) ^ 2 := sq_nonneg _
  have hid : t * y = (t * s) ^ 2 / 4 + y ^ 2 / s ^ 2 - (y / s - t * s / 2) ^ 2 := by
    field_simp [hs.ne']; ring
  linarith

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$,
$\int |w|\,d\mu \le \|w\|_{\psi_2}$. -/
theorem integral_abs_le_psiOrliczNorm_two {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw : AEStronglyMeasurable w μ) (hmem : MemOrliczPsi 2 w μ) :
    ∫ ω, |w ω| ∂μ ≤ psiOrliczNorm 2 w μ := by
  set s : ℝ := psiOrliczNorm 2 w μ
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 w μ) with hzero | hpos
  · have h0 := integral_pow_abs_eq_zero_of_psiOrliczNorm_eq_zero hw hmem hzero.symm one_ne_zero
    simp only [pow_one] at h0
    linarith
  · obtain ⟨hint, hle⟩ :=
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hpos).mp ⟨hmem, le_rfl⟩
    calc ∫ ω, |w ω| ∂μ
        ≤ ∫ ω, (s / 2) * Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ :=
          integral_mono (hmem.integrable zero_lt_two hw).norm (hint.const_mul (s / 2))
            fun ω ↦ abs_le_half_mul_exp_sq_div hpos
      _ = (s / 2) * ∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ := integral_const_mul _ _
      _ ≤ (s / 2) * 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = s := by ring

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$,
$\int w^2\,d\mu \le \|w\|_{\psi_2}^2$. -/
theorem integral_sq_le_psiOrliczNorm_two_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw : AEStronglyMeasurable w μ) (hmem : MemOrliczPsi 2 w μ) :
    ∫ ω, (w ω) ^ 2 ∂μ ≤ (psiOrliczNorm 2 w μ) ^ 2 := by
  set s : ℝ := psiOrliczNorm 2 w μ
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 w μ) with hzero | hpos
  · have h0 := integral_pow_abs_eq_zero_of_psiOrliczNorm_eq_zero hw hmem hzero.symm two_ne_zero
    simp only [sq_abs] at h0
    nlinarith
  · obtain ⟨hint, hle⟩ :=
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hpos).mp ⟨hmem, le_rfl⟩
    have hpt : ∀ ω, (w ω) ^ 2 ≤ s ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1) := fun ω ↦ by
      have h1 : (w ω) ^ 2 / s ^ 2 ≤ Real.exp ((w ω) ^ 2 / s ^ 2) - 1 := by
        linarith [Real.add_one_le_exp ((w ω) ^ 2 / s ^ 2)]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      rwa [mul_div_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at h2
    have hdom : Integrable (fun ω ↦ s ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1)) μ :=
      (hint.sub (integrable_const 1)).const_mul (s ^ 2)
    have hsq_int : Integrable (fun ω ↦ (w ω) ^ 2) μ :=
      hdom.mono' ((continuous_pow 2).comp_aestronglyMeasurable hw) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
    calc ∫ ω, (w ω) ^ 2 ∂μ
        ≤ ∫ ω, s ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1) ∂μ := integral_mono hsq_int hdom hpt
      _ = s ^ 2 * (∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ - 1) := by
          rw [integral_const_mul, integral_sub hint (integrable_const 1), integral_const,
            probReal_univ, one_smul]
      _ ≤ s ^ 2 * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
      _ = s ^ 2 := by ring

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$,
$\int |w|^3\,d\mu \le 6\,\|w\|_{\psi_2}^3$. -/
theorem integral_abs_cube_le_six_mul_psiOrliczNorm_two_cube {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hmem : MemOrliczPsi 2 w μ) :
    ∫ ω, |w ω| ^ 3 ∂μ ≤ 6 * (psiOrliczNorm 2 w μ) ^ 3 := by
  set s : ℝ := psiOrliczNorm 2 w μ
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 w μ) with hzero | hpos
  · have hs0 : s = 0 := hzero.symm
    have h0 := integral_pow_abs_eq_zero_of_psiOrliczNorm_eq_zero hw hmem hs0
      (by norm_num : (3 : ℕ) ≠ 0)
    rw [h0, hs0]; norm_num
  · obtain ⟨hint, hle⟩ :=
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hpos).mp ⟨hmem, le_rfl⟩
    have hpt : ∀ ω, |w ω| ^ 3 ≤ 3 * s ^ 3 * Real.exp ((w ω) ^ 2 / s ^ 2) := fun ω ↦ by
      set u : ℝ := |w ω| / s
      have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg u) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have hu3 : u ^ 3 ≤ 3 * Real.exp (u ^ 2) := by
        have hquad : u ^ 3 ≤ 1 + u ^ 2 + u ^ 4 / 2 := by nlinarith [sq_nonneg (u * (u - 1))]
        linarith [Real.exp_nonneg (u ^ 2)]
      have hmul := mul_le_mul_of_nonneg_left hu3 (pow_nonneg hpos.le 3)
      have hlhs : s ^ 3 * u ^ 3 = |w ω| ^ 3 := by rw [← mul_pow, mul_div_cancel₀ _ hpos.ne']
      have hu2 : u ^ 2 = (w ω) ^ 2 / s ^ 2 := by dsimp [u]; rw [div_pow, sq_abs]
      rw [hlhs, hu2] at hmul
      linarith
    have hdom : Integrable (fun ω ↦ 3 * s ^ 3 * Real.exp ((w ω) ^ 2 / s ^ 2)) μ :=
      hint.const_mul (3 * s ^ 3)
    have hcube_int : Integrable (fun ω ↦ |w ω| ^ 3) μ :=
      hdom.mono' ((continuous_pow 3).comp_aestronglyMeasurable hw.norm) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpt ω)
    calc ∫ ω, |w ω| ^ 3 ∂μ
        ≤ ∫ ω, 3 * s ^ 3 * Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ := integral_mono hcube_int hdom hpt
      _ = 3 * s ^ 3 * ∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ := integral_const_mul _ _
      _ ≤ 3 * s ^ 3 * 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 6 * s ^ 3 := by ring

/-- On a probability space, for any a.e.-strongly-measurable $w \in L^{\psi_2}(\mu)$ and integer
$k \ge 1$, $\int |w|^k\,d\mu \le (2\,\|w\|_{\psi_2}\,\sqrt{k})^k$. -/
theorem integral_abs_pow_le_of_memOrliczPsi_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ) (hmem : MemOrliczPsi 2 w μ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ ω, |w ω| ^ k ∂μ ≤ (2 * psiOrliczNorm 2 w μ * Real.sqrt k) ^ k := by
  set s : ℝ := psiOrliczNorm 2 w μ
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 w μ) with hzero | hpos
  · have hs0 : s = 0 := hzero.symm
    rw [integral_pow_abs_eq_zero_of_psiOrliczNorm_eq_zero hw hmem hs0 hk_ne, hs0,
      mul_zero, zero_mul, zero_pow hk_ne]
  · obtain ⟨hint, hle⟩ :=
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hpos).mp ⟨hmem, le_rfl⟩
    set B : ℝ := (2 * s * Real.sqrt k) ^ k / 2
    have hpt : ∀ ω, |w ω| ^ k ≤ B * Real.exp ((w ω) ^ 2 / s ^ 2) := fun ω ↦ by
      set u : ℝ := |w ω| / s
      have hexp1 : 2 * u ^ 2 / (k : ℝ) ≤ Real.exp (2 * u ^ 2 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * u ^ 2 / (k : ℝ))]
      have hpow1 : (2 * u ^ 2 / (k : ℝ)) ^ k ≤ (Real.exp (2 * u ^ 2 / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hexp1 k
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk_pos.ne',
        show 2 * u ^ 2 = (2 : ℕ) * u ^ 2 by norm_num, Real.exp_nat_mul, div_pow] at hpow1
      have hlhs : 2 ^ k * (u ^ k) ^ 2 ≤ (k : ℝ) ^ k * (Real.exp (u ^ 2)) ^ 2 := by
        have hdiv := (div_le_iff₀ (pow_pos hk_pos k)).mp hpow1
        rwa [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, mul_comm _ ((k : ℝ) ^ k)] at hdiv
      have hrhs : ((2 * Real.sqrt k) ^ k / 2 * Real.exp (u ^ 2)) ^ 2 =
          4 ^ (k - 1) * ((k : ℝ) ^ k * (Real.exp (u ^ 2)) ^ 2) := by
        have hk_sq : (Real.sqrt k ^ k) ^ 2 = (k : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hk_pos.le]
        rw [mul_pow, div_pow, mul_pow, mul_pow, hk_sq]
        cases k with
        | zero => omega
        | succ m =>
          rw [Nat.add_sub_cancel, ← pow_mul, mul_comm (m + 1) 2, pow_mul,
            show (2 : ℝ) ^ 2 = 4 by norm_num]
          ring
      have hpow2 : (u ^ k) ^ 2 ≤ ((2 * Real.sqrt k) ^ k / 2 * Real.exp (u ^ 2)) ^ 2 := by
        rw [hrhs]
        exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))).trans
          (hlhs.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
      have hu_le : u ^ k ≤ (2 * Real.sqrt k) ^ k / 2 * Real.exp (u ^ 2) :=
        le_of_sq_le_sq hpow2 (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hu_le (pow_nonneg hpos.le k)
      have hlhs_s : s ^ k * u ^ k = |w ω| ^ k := by rw [← mul_pow, mul_div_cancel₀ _ hpos.ne']
      have hu2 : u ^ 2 = (w ω) ^ 2 / s ^ 2 := by dsimp [u]; rw [div_pow, sq_abs]
      rw [hlhs_s, hu2] at hmul
      refine hmul.trans_eq ?_
      dsimp [B]; rw [show 2 * s * Real.sqrt k = s * (2 * Real.sqrt k) by ring, mul_pow]; ring
    have hdom : Integrable (fun ω ↦ B * Real.exp ((w ω) ^ 2 / s ^ 2)) μ := hint.const_mul B
    have hpow_int : Integrable (fun ω ↦ |w ω| ^ k) μ :=
      hdom.mono' ((continuous_pow k).comp_aestronglyMeasurable hw.norm) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]; exact hpt ω)
    calc ∫ ω, |w ω| ^ k ∂μ
        ≤ ∫ ω, B * Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ := integral_mono hpow_int hdom hpt
      _ = B * ∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ := integral_const_mul _ _
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * s * Real.sqrt k) ^ k := by dsimp [B]; ring

/-- Uniform polynomial moment growth of scalar $\psi_2$ sub-Gaussian random variables: there
exists $C_1 > 0$ such that $\int |w|^k\,d\mu \le (C_1 \|w\|_{\psi_2} \sqrt{k})^k$ for $k \ge 1$. -/
theorem exists_integral_abs_pow_le_of_memOrliczPsi_two :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {w : Ω → ℝ},
      AEStronglyMeasurable w μ → MemOrliczPsi 2 w μ → ∀ k : ℕ, 1 ≤ k →
        ∫ ω, |w ω| ^ k ∂μ ≤ (C₁ * psiOrliczNorm 2 w μ * Real.sqrt k) ^ k := by
  exact ⟨2, two_pos, fun hw hmem _ hk ↦ integral_abs_pow_le_of_memOrliczPsi_two hw hmem hk⟩

/-- On a probability space, if $w \in L^{\psi_2}(\mu)$ is a.e.-strongly-measurable with
$\int w\,d\mu = 0$ and $\|w\|_{\psi_2} \le s$ ($0 \le s$), then $w$ has a sub-Gaussian
moment-generating function with variance proxy $12 s^2$. -/
theorem hasSubgaussianMGF_of_memOrliczPsi_two_of_integral_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hmem : MemOrliczPsi 2 w μ) (hmean : ∫ ω, w ω ∂μ = 0) {s : ℝ} (hs : 0 ≤ s)
    (hle : psiOrliczNorm 2 w μ ≤ s) :
    HasSubgaussianMGF w ⟨12 * s ^ 2, by positivity⟩ μ := by
  set cParam : ℝ≥0 := ⟨12 * s ^ 2, by positivity⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hzero : psiOrliczNorm 2 w μ = 0 := le_antisymm hle (psiOrliczNorm_nonneg 2 w μ)
    have hae : (0 : Ω → ℝ) =ᵐ[μ] w :=
      (ae_zero_of_psiOrliczNorm_two_eq_zero hw hmem hzero).symm
    have hc0 : cParam = 0 := Subtype.ext (by change 12 * (0 : ℝ) ^ 2 = 0; ring)
    exact hc0 ▸ HasSubgaussianMGF.zero.congr hae
  · obtain ⟨hint, h2⟩ :=
      (psiOrliczNorm_two_le_iff_integral_exp_sq_le_two hw hs_pos).mp ⟨hmem, hle⟩
    have hw_int : Integrable w μ := hmem.integrable zero_lt_two hw
    have hexp_int : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * w ω)) μ := fun t ↦
      (hint.const_mul (Real.exp ((t * s) ^ 2 / 4))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable (hw.const_mul t))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact exp_mul_le_const_mul_exp_sq_div t (w ω) s hs_pos)
    refine ⟨hexp_int, fun t ↦ ?_⟩
    have hc_coe : (cParam : ℝ) = 12 * s ^ 2 := rfl
    rw [mgf, hc_coe, show 12 * s ^ 2 * t ^ 2 / 2 = 6 * (t * s) ^ 2 by ring]
    set lam : ℝ := t * s
    by_cases hlam : |lam| ≤ 1
    · have hlam2 : lam ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg lam) hlam 2
      have hpt : ∀ ω, Real.exp (t * w ω) ≤
          t * w ω + 1 + lam ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1) := fun ω ↦ by
        have htw : t * w ω = lam * (w ω / s) := by dsimp [lam]; field_simp [hs_pos.ne']
        have hstep1 : Real.exp (t * w ω) ≤ t * w ω + Real.exp (lam ^ 2 * ((w ω) ^ 2 / s ^ 2)) := by
          have h := exp_le_add_exp_sq (lam * (w ω / s))
          rw [mul_pow, div_pow, ← htw] at h; exact h
        have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ ((w ω) ^ 2 / s ^ 2))
          (sub_nonneg.mpr hlam2) (sq_nonneg lam) (sub_add_cancel 1 (lam ^ 2))
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
        linarith
      have hi1 : Integrable (fun ω ↦ t * w ω + 1) μ := (hw_int.const_mul t).add (integrable_const 1)
      have hi2 : Integrable (fun ω ↦ lam ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1)) μ :=
        (hint.sub (integrable_const 1)).const_mul (lam ^ 2)
      calc ∫ ω, Real.exp (t * w ω) ∂μ
          ≤ ∫ ω, (t * w ω + 1 + lam ^ 2 * (Real.exp ((w ω) ^ 2 / s ^ 2) - 1)) ∂μ :=
            integral_mono (hexp_int t) (hi1.add hi2) hpt
        _ = t * (∫ ω, w ω ∂μ) + 1 + lam ^ 2 * ((∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ) - 1) := by
            rw [integral_add hi1 hi2, integral_add (hw_int.const_mul t) (integrable_const 1),
              integral_const_mul, integral_const_mul, integral_sub hint (integrable_const 1),
              integral_const, probReal_univ, one_smul]
        _ ≤ 1 + lam ^ 2 := by rw [hmean, mul_zero, zero_add]; nlinarith [sq_nonneg lam]
        _ ≤ Real.exp (lam ^ 2) := by linarith [Real.add_one_le_exp (lam ^ 2)]
        _ ≤ Real.exp (6 * lam ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
    · push Not at hlam
      have hlam2 : 1 ≤ lam ^ 2 := by
        simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hlam.le 2
      calc ∫ ω, Real.exp (t * w ω) ∂μ
          ≤ ∫ ω, Real.exp (lam ^ 2 / 4) * Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ :=
            integral_mono (hexp_int t) (hint.const_mul _)
              fun ω ↦ exp_mul_le_const_mul_exp_sq_div t (w ω) s hs_pos
        _ = Real.exp (lam ^ 2 / 4) * ∫ ω, Real.exp ((w ω) ^ 2 / s ^ 2) ∂μ :=
            integral_const_mul _ _
        _ ≤ Real.exp (lam ^ 2 / 4) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
        _ ≤ Real.exp (lam ^ 2 / 4) * Real.exp (lam ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hlam2)) (Real.exp_nonneg _)
        _ = Real.exp (lam ^ 2 / 4 + lam ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (6 * lam ^ 2) := Real.exp_le_exp.mpr (by linarith)

/-- Upper one-sided Hoeffding tail bound for a mean-zero scalar variable $w \in L^{\psi_2}(\mu)$
with $\|w\|_{\psi_2} \le s$ ($0 \le s$): for all $t \ge 0$,
$\mu_{\mathbb{R}}(\{w \ge t\}) \le \exp(-t^2 / (24 s^2))$. -/
theorem measureReal_ge_le_of_memOrliczPsi_two_of_integral_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hmem : MemOrliczPsi 2 w μ) (hmean : ∫ ω, w ω ∂μ = 0) {s : ℝ} (hs : 0 ≤ s)
    (hle : psiOrliczNorm 2 w μ ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ w ω} ≤ Real.exp (-t ^ 2 / (24 * s ^ 2)) := by
  refine ((hasSubgaussianMGF_of_memOrliczPsi_two_of_integral_eq_zero hw hmem hmean hs
    hle).measure_ge_le ht).trans_eq ?_
  congr 1; change -t ^ 2 / (2 * (12 * s ^ 2)) = -t ^ 2 / (24 * s ^ 2); ring

/-- Lower one-sided Hoeffding tail bound for a mean-zero scalar variable $w \in L^{\psi_2}(\mu)$
with $\|w\|_{\psi_2} \le s$ ($0 \le s$): for all $t \ge 0$,
$\mu_{\mathbb{R}}(\{w \le -t\}) \le \exp(-t^2 / (24 s^2))$. -/
theorem measureReal_le_neg_le_of_memOrliczPsi_two_of_integral_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hmem : MemOrliczPsi 2 w μ) (hmean : ∫ ω, w ω ∂μ = 0) {s : ℝ} (hs : 0 ≤ s)
    (hle : psiOrliczNorm 2 w μ ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | w ω ≤ -t} ≤ Real.exp (-t ^ 2 / (24 * s ^ 2)) := by
  have h := measureReal_ge_le_of_memOrliczPsi_two_of_integral_eq_zero hw.neg hmem.neg
    (by simp [integral_neg, hmean]) hs ((psiOrliczNorm_neg 2 w μ).trans_le hle) ht
  refine (le_of_eq ?_).trans h
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro hω <;> linarith

/-- Explicit $\psi_2$ Orlicz norm bound for a finite sum of independent, mean-zero sub-Gaussian
random variables: $\sum_i w_i \in L^{\psi_2}(\mu)$ and
`psiOrliczNorm 2 (fun ω ↦ ∑ i, w i ω) μ ≤ 24 * √(∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2)`. -/
theorem psiOrliczNorm_two_sum_le_of_iIndepFun {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : ι → Ω → ℝ} (hindep : iIndepFun w μ)
    (hw : ∀ i, AEStronglyMeasurable (w i) μ) (hmem : ∀ i, MemOrliczPsi 2 (w i) μ)
    (hmean : ∀ i, ∫ ω, w i ω ∂μ = 0) :
    MemOrliczPsi 2 (fun ω ↦ ∑ i, w i ω) μ ∧
      psiOrliczNorm 2 (fun ω ↦ ∑ i, w i ω) μ ≤
        24 * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2) := by
  let c : ι → ℝ≥0 := fun i ↦ ⟨12 * (psiOrliczNorm 2 (w i) μ) ^ 2, by positivity⟩
  have hsum_sg : HasSubgaussianMGF (fun ω ↦ ∑ i, w i ω) (∑ i, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.univ) fun i _ ↦
      hasSubgaussianMGF_of_memOrliczPsi_two_of_integral_eq_zero (hw i) (hmem i) (hmean i)
        (psiOrliczNorm_nonneg 2 (w i) μ) le_rfl
  set cSum : ℝ≥0 := ∑ i, c i
  rcases eq_zero_or_pos cSum with hc0 | hc_pos
  · have hzero : (fun ω ↦ ∑ i, w i ω) =ᵐ[μ] 0 :=
      (hc0 ▸ hsum_sg : HasSubgaussianMGF _ 0 μ).ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hzero, eOrliczPsiNorm_zero zero_lt_two,
      psiOrliczNorm_congr_ae hzero, psiOrliczNorm_zero zero_lt_two]
    exact ⟨ENNReal.zero_ne_top, by positivity⟩
  · have h2c : 0 < 2 * (cSum : ℝ) := mul_pos two_pos (NNReal.coe_pos.mpr hc_pos)
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ.real {ω | 0 + t ≤ |∑ i, w i ω|} ≤
          2 * Real.exp (-((t / Real.sqrt (2 * (cSum : ℝ))) ^ (2 : ℝ))) := fun t ht ↦ by
      have hsub : {ω | 0 + t ≤ |∑ i, w i ω|} ⊆
          {ω | t ≤ ∑ i, w i ω} ∪ {ω | t ≤ -(∑ i, w i ω)} := fun ω hω ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, zero_add] at hω ⊢; exact le_abs.mp hω
      refine ((measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans
        ((add_le_add (hsum_sg.measure_ge_le ht) (hsum_sg.neg.measure_ge_le ht)).trans_eq ?_)
      rw [Real.rpow_two, div_pow, Real.sq_sqrt h2c.le, neg_div]; ring
    have hmem_S := memOrliczPsi_of_subWeibull_tail zero_lt_two zero_le_two le_rfl
      (Real.sqrt_pos.mpr h2c) hsum_sg.aestronglyMeasurable htail
    have hle_S := psiOrliczNorm_le_of_subWeibull_tail zero_lt_two zero_le_two le_rfl
      (Real.sqrt_pos.mpr h2c) hsum_sg.aestronglyMeasurable htail
    refine ⟨hmem_S, hle_S.trans ?_⟩
    have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / 3 : ℝ))
        (Real.exp_nonneg (1 / 3 : ℝ))
      rw [← Real.exp_add, show (-1 / 3 : ℝ) + 1 / 3 = 0 by ring, Real.exp_zero] at hmul
      linarith
    have hmax_le : max ((Real.log (3 / 2)) ^ (-(1 / (2 : ℝ))))
        ((2 * (2 : ℝ) + 2) ^ (1 / (2 : ℝ))) ≤ Real.sqrt 6 := by
      rw [show (2 * (2 : ℝ) + 2) = 6 by norm_num, ← Real.sqrt_eq_rpow]
      refine max_le ?_ le_rfl
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, inv_le_comm₀
        (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by norm_num))]
      have hsqrt16 : Real.sqrt (1 / 6) ≤ Real.sqrt (Real.log (3 / 2)) :=
        Real.sqrt_le_sqrt ((by norm_num : (1 / 6 : ℝ) ≤ 1 / 3).trans hlog32)
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div] at hsqrt16
    have hcSum_eq : 2 * (cSum : ℝ) = 24 * ∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2 := by
      have hc_coe : ∀ i, (c i : ℝ) = 12 * (psiOrliczNorm 2 (w i) μ) ^ 2 := fun _ ↦ rfl
      rw [show (cSum : ℝ) = ∑ i, (c i : ℝ) from NNReal.coe_sum Finset.univ c]
      simp_rw [hc_coe, ← Finset.mul_sum]; ring
    rw [zero_add, hcSum_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)]
    calc 2 * max ((Real.log (3 / 2)) ^ (-(1 / (2 : ℝ))))
            ((2 * (2 : ℝ) + 2) ^ (1 / (2 : ℝ))) *
            (Real.sqrt 24 * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2))
        ≤ 2 * Real.sqrt 6 * (Real.sqrt 24 * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2)) := by
          gcongr
      _ = 24 * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2) := by
          have h144 : Real.sqrt 6 * Real.sqrt 24 = 12 := by
            rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ) * 24 = 12 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          linear_combination 2 * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2) * h144

/-- Uniform $\psi_2$ Orlicz norm bound for sums of independent, mean-zero sub-Gaussian random
variables: there exists an absolute constant $K > 0$ such that
`psiOrliczNorm 2 (fun ω ↦ ∑ i, w i ω) μ ≤ K * √(∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2)`. -/
theorem exists_psiOrliczNorm_two_sum_le_of_iIndepFun :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {w : ι → Ω → ℝ},
      iIndepFun w μ → (∀ i, AEStronglyMeasurable (w i) μ) →
      (∀ i, MemOrliczPsi 2 (w i) μ) → (∀ i, ∫ ω, w i ω ∂μ = 0) →
      MemOrliczPsi 2 (fun ω ↦ ∑ i, w i ω) μ ∧
        psiOrliczNorm 2 (fun ω ↦ ∑ i, w i ω) μ ≤
          K * Real.sqrt (∑ i, (psiOrliczNorm 2 (w i) μ) ^ 2) := by
  exact ⟨24, by norm_num, fun hindep hw hmem hmean ↦
    psiOrliczNorm_two_sum_le_of_iIndepFun hindep hw hmem hmean⟩

end MomentsAndMGF

end Papers.arxiv_2505_11688

end
