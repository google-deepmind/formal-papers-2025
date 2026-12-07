module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Sequential Change Detection for Learning in Piecewise Stationary Bandit Environments",
   arXiv:2501.10974 (v3), https://arxiv.org/abs/2501.10974v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10974.MixtureMartingale

import Mathlib.Analysis.PSeries

/-!
# Series and Sub-Gaussian Block Concentration Inequalities

Building on `Papers.arxiv_2501_10974.MixtureMartingale`, this module establishes the convergent
series and finite-block sub-Gaussian concentration bounds used in the false-alarm and latency
proofs of `arXiv:2501.10974v3` under standard Lean axioms:

- The convergent p-series bound `∑_{k=1}^∞ k^{-3/2} ≤ 3` via telescoping square-root differences.
- Two-sided single-block sub-Gaussian empirical-mean concentration
  (`subgaussian_empMean_abs_ge_le`) and Lemma 5 (`\label{lem:sub_Gaussian_diff}`, Besson et al.
  2022, Lemma 10) for two-sample empirical mean differences for arbitrary thresholds `u : ℝ`, in
  standalone two-sequence form (`besson_two_sample_subgaussian_diff_le`,
  `besson_two_sample_subgaussian_diff_gt_le`) and change-point sequence form
  (`subgaussian_two_sample_diff_le`, `subgaussian_two_sample_diff_gt_le`).

## Main declarations

- `Papers.arxiv_2501_10974.summable_nat_add_one_rpow_neg_three_halves`,
  `Papers.arxiv_2501_10974.tsum_nat_add_one_rpow_neg_three_halves_le_three`: summability and
  upper bound `3` for `∑_{k=1}^∞ k^{-3/2}`.
- `Papers.arxiv_2501_10974.subgaussian_empMean_abs_ge_le`: two-sided Hoeffding bound on block
  empirical means.
- `Papers.arxiv_2501_10974.besson_two_sample_subgaussian_diff_le`,
  `Papers.arxiv_2501_10974.besson_two_sample_subgaussian_diff_gt_le`: standalone two-sample
  Lemma 5 for arbitrary `u : ℝ`.
- `Papers.arxiv_2501_10974.subgaussian_two_sample_diff_le`,
  `Papers.arxiv_2501_10974.subgaussian_two_sample_diff_gt_le`: change-point specialization of
  Lemma 5.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`):

- Appendix A: `\eqref{eq:FA_GLR_post_unknown}` and
  `\eqref{eq:proof_Latency_GLR_post_unknown_2}`.
- Appendix B: Lemma 5.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### Convergent series bound `∑_{k=1}^∞ k^{-3/2} ≤ 3` -/

section SeriesBound

/-- Summability of `k ↦ (k + 1 : ℝ) ^ (-(3 / 2 : ℝ))`. -/
lemma summable_nat_add_one_rpow_neg_three_halves :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ))) := by
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have h2 : Summable (fun k : ℕ ↦ ((k : ℝ)) ^ (-(3 / 2 : ℝ))) :=
    h1.congr fun k ↦ (Real.rpow_neg (Nat.cast_nonneg k) (3 / 2)).symm
  have h3 := (summable_nat_add_iff 1).mpr h2
  have hfun : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
      fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) := by ext k; push_cast; rfl
  rwa [hfun] at h3

/-- Elementary telescoping inequality `(m + 1)^(-3/2) ≤ 2 / √m - 2 / √(m + 1)` for `1 ≤ m`. -/
private lemma rpow_neg_three_halves_le_two_sub {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt m - 2 / Real.sqrt (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  set a : ℝ := Real.sqrt m
  set b : ℝ := Real.sqrt (m + 1)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hm_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm1_pos
  have ha_sq : a ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hb_sq : b ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt hm1_pos.le
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hrpow : ((m + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) = 1 / b ^ 3 := by
    have hpow3 : ((m : ℝ) + 1) ^ (3 / 2 : ℝ) = b ^ 3 := by
      calc ((m : ℝ) + 1) ^ (3 / 2 : ℝ)
          = (((m : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm1_pos.le]; norm_num
        _ = b ^ 3 := by rw [← Real.sqrt_eq_rpow]
    rw [Real.rpow_neg hm1_pos.le, one_div, hpow3]
  rw [hrpow]
  have hba_pos : 0 < b + a := by linarith
  have hdiff_sq : (b + a) * (b - a) = 1 := by nlinarith [ha_sq, hb_sq]
  have hkey : a * (b + a) ≤ 2 * b ^ 2 * (b - a) * (b + a) := by
    calc a * (b + a) = a * b + a ^ 2 := by ring
      _ ≤ b * b + b ^ 2 := by nlinarith
      _ = 2 * b ^ 2 * 1 := by ring
      _ = 2 * b ^ 2 * ((b + a) * (b - a)) := by rw [hdiff_sq]
      _ = 2 * b ^ 2 * (b - a) * (b + a) := by ring
  have hcore : a ≤ 2 * b ^ 2 * (b - a) := le_of_mul_le_mul_right hkey hba_pos
  rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (a * b) = a * b := by ring
    _ ≤ (2 * b ^ 2 * (b - a)) * b := mul_le_mul_of_nonneg_right hcore hb_pos.le
    _ = (2 * b - a * 2) * b ^ 3 := by ring

/-- Partial-sum bound `∑_{k < N + 1} (k + 1)^(-3/2) ≤ 3 - 2 / √(N + 1)`. -/
private lemma sum_range_succ_rpow_neg_three_halves_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
      3 - 2 / Real.sqrt (N + 1) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Real.one_rpow,
      Real.sqrt_one, div_one]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep := rpow_neg_three_halves_le_two_sub (m := N + 1) (by omega)
    push_cast at hstep ⊢
    linarith

/-- Upper bound `∑_{k=1}^∞ k^{-3/2} ≤ 3`. -/
theorem tsum_nat_add_one_rpow_neg_three_halves_le_three :
    ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  refine summable_nat_add_one_rpow_neg_three_halves.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  have hsum_le : ∑ k ∈ s, ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) ≤
      ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ)) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (hN.trans (Finset.range_mono (Nat.le_succ N)))
      (fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)
  have hrem : 0 ≤ 2 / Real.sqrt (N + 1) := by positivity
  linarith [sum_range_succ_rpow_neg_three_halves_le N]

end SeriesBound

/-! ### Single-block Hoeffding bound and two-sample sub-Gaussian difference concentration -/

section SubGaussianBlockBounds

/-- Two-sided Hoeffding bound for the empirical mean of `d ≥ 1` independent `σ ^ 2`-sub-Gaussian
observations with mean `μ`. -/
theorem subgaussian_empMean_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {μ σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i ∈ Finset.Icc k (k + d - 1),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ) (gaussianVariance σ) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |empMean X k (k + d - 1) ω - μ|} ≤
      2 * Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_card : ((k + d - 1 - k + 1 : ℕ) : ℝ) = (d : ℝ) := by congr 1; omega
  have hsum_card : ((Finset.Icc k (k + d - 1)).card : ℝ) = (d : ℝ) := by
    rw [Nat.card_Icc]; congr 1; omega
  have hindep_c : iIndepFun (fun i ω ↦ X i ω - μ) P :=
    hindep.comp (fun _ z ↦ z - μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hindep_c hsubG
  have hcard_sum : (∑ _i ∈ Finset.Icc k (k + d - 1), gaussianVariance σ : ℝ≥0) =
      (⟨(d : ℝ) * σ ^ 2, by positivity⟩ : ℝ≥0) := by
    rw [Finset.sum_const, nsmul_eq_mul]; apply Subtype.ext
    rw [NNReal.val_eq_coe]; push_cast; rw [hsum_card, coe_gaussianVariance]
  rw [hcard_sum] at hsum_subG
  have hmean_eq : (fun ω ↦ empMean X k (k + d - 1) ω - μ) =
      fun ω ↦ (1 / (d : ℝ)) * ∑ i ∈ Finset.Icc k (k + d - 1), (X i ω - μ) := by
    ext ω
    rw [empMean_def, hd_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_card]
    field_simp [hd_pos.ne']
  have hmean_subG : HasSubgaussianMGF (fun ω ↦ empMean X k (k + d - 1) ω - μ)
      (⟨σ ^ 2 / (d : ℝ), by positivity⟩ : ℝ≥0) P := by
    rw [hmean_eq]
    have hmul_eq : (⟨(1 / (d : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) *
        (⟨(d : ℝ) * σ ^ 2, by positivity⟩ : ℝ≥0) =
        (⟨σ ^ 2 / (d : ℝ), by positivity⟩ : ℝ≥0) := by
      apply Subtype.ext
      change (1 / (d : ℝ)) ^ 2 * ((d : ℝ) * σ ^ 2) = σ ^ 2 / (d : ℝ)
      field_simp [hd_pos.ne']
    rw [← hmul_eq]
    exact hsum_subG.const_mul (1 / (d : ℝ))
  have hpos_tail := hmean_subG.measure_ge_le hε
  have hneg_tail := hmean_subG.neg.measure_ge_le hε
  change P.real {ω | ε ≤ empMean X k (k + d - 1) ω - μ} ≤
      Real.exp (-ε ^ 2 / (2 * (σ ^ 2 / (d : ℝ)))) at hpos_tail
  change P.real {ω | ε ≤ -(empMean X k (k + d - 1) ω - μ)} ≤
      Real.exp (-ε ^ 2 / (2 * (σ ^ 2 / (d : ℝ)))) at hneg_tail
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * (σ ^ 2 / (d : ℝ)))) =
      Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by
    congr 1; field_simp [hd_pos.ne', hσ.ne']
  rw [hexp_eq] at hpos_tail hneg_tail
  have hunion : {ω | ε ≤ |empMean X k (k + d - 1) ω - μ|} ⊆
      {ω | ε ≤ empMean X k (k + d - 1) ω - μ} ∪
        {ω | ε ≤ -(empMean X k (k + d - 1) ω - μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact le_abs.mp hω
  calc P.real {ω | ε ≤ |empMean X k (k + d - 1) ω - μ|}
      ≤ P.real ({ω | ε ≤ empMean X k (k + d - 1) ω - μ} ∪
          {ω | ε ≤ -(empMean X k (k + d - 1) ω - μ)}) :=
        measureReal_mono hunion (measure_ne_top P _)
    _ ≤ P.real {ω | ε ≤ empMean X k (k + d - 1) ω - μ} +
          P.real {ω | ε ≤ -(empMean X k (k + d - 1) ω - μ)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) +
          Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(d : ℝ) * ε ^ 2 / (2 * σ ^ 2)) := by ring

private lemma empMean_one_sub_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) {s : ℕ} (hs : 1 ≤ s) {μ σ : ℝ} (hσ : 0 < σ)
    (hsubG : ∀ i ∈ Finset.Icc 1 s, HasSubgaussianMGF (fun ω ↦ X i ω - μ) (gaussianVariance σ) P) :
    HasSubgaussianMGF (fun ω ↦ empMean X 1 s ω - μ) ⟨σ ^ 2 / (s : ℝ), by positivity⟩ P := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_card : ((s - 1 + 1 : ℕ) : ℝ) = (s : ℝ) := by congr 1; omega
  have hcard1 : ((Finset.Icc 1 s).card : ℝ) = (s : ℝ) := by
    have : (Finset.Icc 1 s).card = s := by rw [Nat.card_Icc]; omega
    exact congrArg Nat.cast this
  have hindep0 : iIndepFun (fun i ω ↦ X i ω - μ) P :=
    hindep.comp (fun _ z ↦ z - μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hsum0 := HasSubgaussianMGF.sum_of_iIndepFun hindep0 (s := Finset.Icc 1 s) hsubG
  have hcard0_eq : (∑ _i ∈ Finset.Icc 1 s, gaussianVariance σ : ℝ≥0) =
      (⟨(s : ℝ) * σ ^ 2, by positivity⟩ : ℝ≥0) := by
    rw [Finset.sum_const, nsmul_eq_mul]; apply Subtype.ext
    rw [NNReal.val_eq_coe]; push_cast; rw [hcard1, coe_gaussianVariance]
  rw [hcard0_eq] at hsum0
  have hmean0_eq : (fun ω ↦ empMean X 1 s ω - μ) =
      fun ω ↦ (1 / (s : ℝ)) * ∑ i ∈ Finset.Icc 1 s, (X i ω - μ) := by
    ext ω
    rw [empMean_def, hs_card, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard1]
    field_simp [hs_pos.ne']
  rw [hmean0_eq]
  have hmul_eq : (⟨(1 / (s : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) *
      (⟨(s : ℝ) * σ ^ 2, by positivity⟩ : ℝ≥0) =
      (⟨σ ^ 2 / (s : ℝ), by positivity⟩ : ℝ≥0) := by
    apply Subtype.ext
    change (1 / (s : ℝ)) ^ 2 * ((s : ℝ) * σ ^ 2) = σ ^ 2 / (s : ℝ)
    field_simp [hs_pos.ne']
  rw [← hmul_eq]
  exact hsum0.const_mul (1 / (s : ℝ))

/-- Two-sample sub-Gaussian empirical-mean difference concentration (non-strict threshold): for
two independent blocks of `s ≥ 1` and `r ≥ 1` independent `σ ^ 2`-sub-Gaussian samples with means
`μ₀` and `μ₁` and any `u : ℝ`, the tail probability of
`u ≤ (s * r / (s + r)) * ((μ̂_{0,1:s} - μ̂_{1,1:r}) - (μ₀ - μ₁)) ^ 2` is at most
`2 * exp (-u / (2 * σ ^ 2))`. -/
theorem besson_two_sample_subgaussian_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ : ℕ → Ω → ℝ} {s r : ℕ} {μ₀ μ₁ σ u : ℝ}
    (hσ : 0 < σ) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hindep0 : iIndepFun X₀ P) (hindep1 : iIndepFun X₁ P)
    (hindep01 : IndepFun (fun ω (i : Finset.Icc 1 s) ↦ X₀ i ω)
      (fun ω (j : Finset.Icc 1 r) ↦ X₁ j ω) P)
    (hsubG0 : ∀ i ∈ Finset.Icc 1 s,
      HasSubgaussianMGF (fun ω ↦ X₀ i ω - μ₀) (gaussianVariance σ) P)
    (hsubG1 : ∀ j ∈ Finset.Icc 1 r,
      HasSubgaussianMGF (fun ω ↦ X₁ j ω - μ₁) (gaussianVariance σ) P) :
    P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  by_cases hu : 0 ≤ u
  · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsr_pos : (0 : ℝ) < (s : ℝ) + (r : ℝ) := by linarith
    have hmean0_subG := empMean_one_sub_hasSubgaussianMGF hindep0 hs hσ hsubG0
    have hmean1_subG := empMean_one_sub_hasSubgaussianMGF hindep1 hr hσ hsubG1
    have hind_blocks : IndepFun
        (fun ω ↦ empMean X₀ 1 s ω - μ₀) (fun ω ↦ empMean X₁ 1 r ω - μ₁) P := by
      have hφ : Measurable (fun f : Finset.Icc 1 s → ℝ ↦
          (∑ i, f i) / ((s - 1 + 1 : ℕ) : ℝ) - μ₀) := by fun_prop
      have hψ : Measurable (fun f : Finset.Icc 1 r → ℝ ↦
          (∑ j, f j) / ((r - 1 + 1 : ℕ) : ℝ) - μ₁) := by fun_prop
      have hcomp := hindep01.comp hφ hψ
      have hleft : (fun f : Finset.Icc 1 s → ℝ ↦ (∑ i, f i) / ((s - 1 + 1 : ℕ) : ℝ) - μ₀) ∘
          (fun ω (i : Finset.Icc 1 s) ↦ X₀ i ω) = fun ω ↦ empMean X₀ 1 s ω - μ₀ := by
        ext ω; simp only [Function.comp_apply, empMean_def, Finset.univ_eq_attach,
          Finset.sum_attach (Finset.Icc 1 s) (fun i ↦ X₀ i ω)]
      have hright : (fun f : Finset.Icc 1 r → ℝ ↦ (∑ j, f j) / ((r - 1 + 1 : ℕ) : ℝ) - μ₁) ∘
          (fun ω (j : Finset.Icc 1 r) ↦ X₁ j ω) = fun ω ↦ empMean X₁ 1 r ω - μ₁ := by
        ext ω; simp only [Function.comp_apply, empMean_def, Finset.univ_eq_attach,
          Finset.sum_attach (Finset.Icc 1 r) (fun j ↦ X₁ j ω)]
      rwa [hleft, hright] at hcomp
    set c_tot : ℝ≥0 := ⟨σ ^ 2 * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ)), by positivity⟩
    have hdiff_subG : HasSubgaussianMGF
        (fun ω ↦ (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) c_tot P := by
      have heq : (fun ω ↦ (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) =
          fun ω ↦ (empMean X₀ 1 s ω - μ₀) - (empMean X₁ 1 r ω - μ₁) := by ext ω; ring
      rw [heq]
      have hadd_eq : (⟨σ ^ 2 / (s : ℝ), by positivity⟩ : ℝ≥0) +
          (⟨σ ^ 2 / (r : ℝ), by positivity⟩ : ℝ≥0) = c_tot := by
        apply Subtype.ext
        change σ ^ 2 / (s : ℝ) + σ ^ 2 / (r : ℝ) =
          σ ^ 2 * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))
        field_simp [hs_pos.ne', hr_pos.ne']; ring
      rw [← hadd_eq]
      exact hmean0_subG.sub_of_indepFun hmean1_subG hind_blocks
    set ε : ℝ := Real.sqrt (u * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ)))
    have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
    have hpos_tail := hdiff_subG.measure_ge_le hε_nn
    have hneg_tail := hdiff_subG.neg.measure_ge_le hε_nn
    have hexp_eq : Real.exp (-ε ^ 2 / (2 * (c_tot : ℝ))) = Real.exp (-u / (2 * σ ^ 2)) := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ u * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ)))]
      change Real.exp (-(u * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))) /
          (2 * (σ ^ 2 * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))))) =
        Real.exp (-u / (2 * σ ^ 2))
      congr 1; field_simp [hs_pos.ne', hr_pos.ne', hsr_pos.ne', hσ.ne']
    rw [hexp_eq] at hpos_tail hneg_tail
    have hsub : {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
          ((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) ^ 2} ⊆
        {ω | ε ≤ (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)} ∪
          {ω | ε ≤ -((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      set Z := (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)
      have hsq : u * ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ)) ≤ Z ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := (le_div_iff₀ hsr_pos).mp (by simpa [div_mul_eq_mul_div] using hω)
        linarith
      exact le_abs.mp ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq_eq_abs Z))
    calc P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
          ((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) ^ 2}
        ≤ P.real ({ω | ε ≤ (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)} ∪
            {ω | ε ≤ -((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁))}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real {ω | ε ≤ (empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)} +
            P.real {ω | ε ≤ -((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁))} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-u / (2 * σ ^ 2)) + Real.exp (-u / (2 * σ ^ 2)) :=
          add_le_add hpos_tail hneg_tail
      _ = 2 * Real.exp (-u / (2 * σ ^ 2)) := by ring
  · push Not at hu
    have hexp : 1 ≤ Real.exp (-u / (2 * σ ^ 2)) :=
      Real.one_le_exp (div_nonneg (by linarith) (by positivity))
    exact measureReal_le_one.trans (by linarith)

/-- Two-sample sub-Gaussian empirical-mean difference concentration (strict threshold): for two
independent blocks of `s ≥ 1` and `r ≥ 1` independent `σ ^ 2`-sub-Gaussian samples with means
`μ₀` and `μ₁` and any `u : ℝ`, the tail probability of
`u < (s * r / (s + r)) * ((μ̂_{0,1:s} - μ̂_{1,1:r}) - (μ₀ - μ₁)) ^ 2` is at most
`2 * exp (-u / (2 * σ ^ 2))`. -/
theorem besson_two_sample_subgaussian_diff_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ X₁ : ℕ → Ω → ℝ} {s r : ℕ} {μ₀ μ₁ σ u : ℝ}
    (hσ : 0 < σ) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hindep0 : iIndepFun X₀ P) (hindep1 : iIndepFun X₁ P)
    (hindep01 : IndepFun (fun ω (i : Finset.Icc 1 s) ↦ X₀ i ω)
      (fun ω (j : Finset.Icc 1 r) ↦ X₁ j ω) P)
    (hsubG0 : ∀ i ∈ Finset.Icc 1 s,
      HasSubgaussianMGF (fun ω ↦ X₀ i ω - μ₀) (gaussianVariance σ) P)
    (hsubG1 : ∀ j ∈ Finset.Icc 1 r,
      HasSubgaussianMGF (fun ω ↦ X₁ j ω - μ₁) (gaussianVariance σ) P) :
    P.real {ω | u < ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empMean X₀ 1 s ω - empMean X₁ 1 r ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (besson_two_sample_subgaussian_diff_le hσ hs hr hindep0 hindep1 hindep01 hsubG0 hsubG1)
  intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; exact le_of_lt hω

private lemma changePoint_shifted_post_empMean_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {ν r : ℕ}
    (hr : 1 ≤ r) (ω : Ω) :
    empMean X ν (ν + r - 1) ω = empMean (fun j ω' ↦ X (ν + j - 1) ω') 1 r ω := by
  have hsum : ∑ i ∈ Finset.Icc ν (ν + r - 1), X i ω =
      ∑ j ∈ Finset.Icc 1 r, X (ν + j - 1) ω := by
    refine Finset.sum_bij (fun i _ ↦ i + 1 - ν) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨ν + j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega
  have hden : ((ν + r - 1 - ν + 1 : ℕ) : ℝ) = ((r - 1 + 1 : ℕ) : ℝ) := by congr 1; omega
  rw [empMean_def, empMean_def, hsum, hden]

private lemma changePoint_pre_post_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν s r : ℕ} (hsν : s < ν) (hX_meas : ∀ n, Measurable (X n))
    (hindep : iIndepFun X P) :
    IndepFun (fun ω (i : Finset.Icc 1 s) ↦ X i ω)
      (fun ω (j : Finset.Icc 1 r) ↦ X (ν + j - 1) ω) P := by
  have hdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc ν (ν + r - 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
  have h_raw := hindep.indepFun_finset (Finset.Icc 1 s) (Finset.Icc ν (ν + r - 1)) hdisj hX_meas
  let ψ : (Finset.Icc ν (ν + r - 1) → ℝ) → (Finset.Icc 1 r → ℝ) := fun f j ↦
    f ⟨ν + j.1 - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).1; omega,
      by have := (Finset.mem_Icc.mp j.2).2; omega⟩⟩
  have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact h_raw.comp measurable_id hψ

/-- Two-sample sub-Gaussian empirical-mean difference concentration (non-strict threshold): for
independent pre-change sample mean `μ̂_{1:s}` (`1 ≤ s < ν`) and post-change sample mean
`μ̂_{ν:ν+r-1}` (`1 ≤ r`) and any `u : ℝ`, the tail probability of
`u ≤ (s * r / (s + r)) * ((μ̂_{1:s} - μ̂_{ν:ν+r-1}) - (μ₀ - μ₁)) ^ 2` is at most
`2 * exp (-u / (2 * σ ^ 2))`. -/
theorem subgaussian_two_sample_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν s r : ℕ} {μ₀ μ₁ σ u : ℝ}
    (hseq : IsChangePointSeq P X ν μ₀ μ₁ σ) (hs : 1 ≤ s) (hsν : s < ν) (hr : 1 ≤ r) :
    P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empMean X 1 s ω - empMean X ν (ν + r - 1) ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  rcases isChangePointSeq_iff.mp hseq with ⟨hP, hσ, hν1, hX_meas, hindep, hsubG0, hsubG1⟩
  have hind1 : iIndepFun (fun j ω ↦ X (ν + j - 1) ω) P :=
    hindep.precomp fun a b (h : ν + a - 1 = ν + b - 1) ↦ by omega
  simpa only [changePoint_shifted_post_empMean_eq X hr] using
    besson_two_sample_subgaussian_diff_le hσ hs hr hindep hind1
      (changePoint_pre_post_indepFun hsν hX_meas hindep)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact hsubG0 i hi.1 (by omega))
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact hsubG1 (ν + j - 1) (by omega))

/-- Two-sample sub-Gaussian empirical-mean difference concentration (strict threshold): for
independent pre-change sample mean `μ̂_{1:s}` (`1 ≤ s < ν`) and post-change sample mean
`μ̂_{ν:ν+r-1}` (`1 ≤ r`) and any `u : ℝ`, the tail probability of
`u < (s * r / (s + r)) * ((μ̂_{1:s} - μ̂_{ν:ν+r-1}) - (μ₀ - μ₁)) ^ 2` is at most
`2 * exp (-u / (2 * σ ^ 2))`. -/
theorem subgaussian_two_sample_diff_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {ν s r : ℕ} {μ₀ μ₁ σ u : ℝ}
    (hseq : IsChangePointSeq P X ν μ₀ μ₁ σ) (hs : 1 ≤ s) (hsν : s < ν) (hr : 1 ≤ r) :
    P.real {ω | u < ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empMean X 1 s ω - empMean X ν (ν + r - 1) ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  rcases isChangePointSeq_iff.mp hseq with ⟨hP, hσ, hν1, hX_meas, hindep, hsubG0, hsubG1⟩
  have hind1 : iIndepFun (fun j ω ↦ X (ν + j - 1) ω) P :=
    hindep.precomp fun a b (h : ν + a - 1 = ν + b - 1) ↦ by omega
  simpa only [changePoint_shifted_post_empMean_eq X hr] using
    besson_two_sample_subgaussian_diff_gt_le hσ hs hr hindep hind1
      (changePoint_pre_post_indepFun hsν hX_meas hindep)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; exact hsubG0 i hi.1 (by omega))
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact hsubG1 (ν + j - 1) (by omega))

end SubGaussianBlockBounds

end Papers.arxiv_2501_10974
