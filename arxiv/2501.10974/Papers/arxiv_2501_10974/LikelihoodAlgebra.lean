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

public import Papers.arxiv_2501_10974.Defs
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gaussian Likelihood-Ratio Algebra and Stopping-Time Measurability

This module establishes closed-form representations for the CuSum and Shiryaev–Roberts recursions
and Kullback–Leibler identities for the GLR and GSR statistics (Section 3 and Lemmas 1 and 4 of
`arXiv:2501.10974v3`), together with quadratic projection and two-sample reduction identities,
dominance between GLR and GSR alarm times, and `IsStoppingTime` measurability with respect to the
natural filtration.

## Main declarations

- `Papers.arxiv_2501_10974.cusumStat_eq_sup'`,
  `Papers.arxiv_2501_10974.srStat_eq_sum_prod`: closed-form representations of the recursive
  CuSum and Shiryaev–Roberts statistics.
- `Papers.arxiv_2501_10974.sSup_prod_gaussianPDFReal_eq`: explicit attainment of the Gaussian
  maximum likelihood over `μ ∈ ℝ` at the block empirical mean `empMean X k n ω`.
- `Papers.arxiv_2501_10974.log_blockGaussianLRUnknownPost_eq`,
  `Papers.arxiv_2501_10974.glrUnknownPostStat_eq`: Lemma 1.
- `Papers.arxiv_2501_10974.log_blockGaussianLRUnknownPrePost_eq`,
  `Papers.arxiv_2501_10974.glrUnknownPrePostStat_eq`: Lemma 4.
- `Papers.arxiv_2501_10974.weighted_gaussianKL_le_of_split`,
  `Papers.arxiv_2501_10974.weighted_gaussianKL_eq_two_sample`: quadratic projection onto `μ₀`
  and two-sample mean-difference representation used in Theorem 2.
- `Papers.arxiv_2501_10974.glrUnknownPostStoppingTime_le_gsr`,
  `Papers.arxiv_2501_10974.glrUnknownPrePostStoppingTime_le_gsr`: deterministic stopping-time
  dominance between GLR and GSR tests.
- `Papers.arxiv_2501_10974.isStoppingTime_glrUnknownPost`,
  `Papers.arxiv_2501_10974.isStoppingTime_gsrUnknownPost`,
  `Papers.arxiv_2501_10974.isStoppingTime_glrUnknownPrePost`,
  `Papers.arxiv_2501_10974.isStoppingTime_gsrUnknownPrePost`: stopping-time measurability
  along the natural filtration of `X`.

## Source correspondence

From `arxiv.tex` (`arXiv:2501.10974v3`):

- Section 3: `\eqref{eq:CuSum_statistic}` (`cusumStat_eq_sup'`),
  `\eqref{eq:SR_statistic}` (`srStat_eq_sum_prod`).
- Appendix A: Lemma 1 (`\label{lem:GLR-kl-unknown-post}`,
  `\eqref{eq:GLR-kl}`), `\eqref{eq:proof_FA_GSR_post_unknown}` step `(a)`,
  `\eqref{eq:proof_Latency_GSR_post_unknown}` step `(b)`.
- Appendix B: Lemma 4 (`\label{lem:GLR-kl-unknown-pre-post}`,
  `\eqref{eq:lr-kl}`), `\eqref{eq:Prop_2_proof}` step `(b)`, `\eqref{eq:glr-ld-1}`,
  `\eqref{eq:gsr-fa-1}`, `\eqref{eq:gsr-ld-1}`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_10974

/-! ### Closed-form representations of CuSum and Shiryaev–Roberts statistics -/

section CuSumSRClosedForms

/-- Closed-form maximum-of-partial-sums representation of `cusumStat` for `1 ≤ n`. -/
theorem cusumStat_eq_sup' {Ω : Type*} (llr : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    cusumStat llr n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        fun k ↦ ∑ i ∈ Finset.Icc k n, llr i ω := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn1 : 1 ≤ n
    · have hne_n : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩⟩
      have hne_succ : (Finset.Icc 1 (n + 1)).Nonempty :=
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      rw [cusumStat_succ, ih hn1, ← max_add_add_right, zero_add]
      refine le_antisymm (max_le ?_ ?_) ?_
      · rw [← le_sub_iff_add_le]
        refine Finset.sup'_le hne_n _ fun k hk ↦ ?_
        have hk_succ : k ∈ Finset.Icc 1 (n + 1) := by
          rw [Finset.mem_Icc] at hk ⊢
          exact ⟨hk.1, hk.2.trans (Nat.le_succ n)⟩
        have hle := Finset.le_sup' (f := fun j ↦ ∑ i ∈ Finset.Icc j (n + 1), llr i ω) hk_succ
        rw [Finset.sum_Icc_succ_top (by rw [Finset.mem_Icc] at hk; omega)] at hle
        linarith
      · have hmem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
        have hle := Finset.le_sup' (f := fun j ↦ ∑ i ∈ Finset.Icc j (n + 1), llr i ω) hmem
        rw [Finset.Icc_self, Finset.sum_singleton] at hle
        exact hle
      · refine Finset.sup'_le hne_succ _ fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        by_cases hkn : k ≤ n
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have hk_n : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk.1, hkn⟩
          have hle := Finset.le_sup' (s := Finset.Icc 1 n)
            (f := fun j ↦ ∑ i ∈ Finset.Icc j n, llr i ω) hk_n
          exact le_trans (by linarith) (le_max_left _ _)
        · have hkeq : k = n + 1 := by omega
          subst hkeq
          rw [Finset.Icc_self, Finset.sum_singleton]
          exact le_max_right _ _
    · have hn0 : n = 0 := by omega
      subst hn0
      simp

/-- Closed-form sum-of-products representation of `srStat`. -/
theorem srStat_eq_sum_prod {Ω : Type*} (lr : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    srStat lr n ω = ∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc k n, lr i ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [srStat_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.Icc_self,
      Finset.prod_singleton]
    have hcongr : ∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc k (n + 1), lr i ω =
        (∑ k ∈ Finset.Icc 1 n, ∏ i ∈ Finset.Icc k n, lr i ω) * lr (n + 1) ω := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact Finset.prod_Icc_succ_top (hk.2.trans (Nat.le_succ n)) (fun i ↦ lr i ω)
    rw [hcongr]
    ring

end CuSumSRClosedForms

/-! ### Gaussian product formulas and maximum-likelihood identities -/

section GaussianProduct

/-- Product of `gaussianPDFReal` over a finite index set `s`. -/
lemma prod_gaussianPDFReal_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ : ℝ) (s : Finset ℕ) (ω : Ω) :
    ∏ i ∈ s, gaussianPDFReal μ (gaussianVariance σ) (X i ω) =
      (√(2 * π * σ ^ 2))⁻¹ ^ s.card *
        Real.exp (-(∑ i ∈ s, (X i ω - μ) ^ 2) / (2 * σ ^ 2)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      pow_succ' _ s.card, gaussianPDFReal_def, coe_gaussianVariance]
    dsimp only
    rw [neg_add, add_div, Real.exp_add, neg_div]
    ring

/-- Sum of squared deviations from `μ` decomposes around the block empirical mean `empMean`. -/
lemma sum_Icc_sq_sub_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {k n : ℕ} (hkn : k ≤ n) (μ : ℝ) (ω : Ω) :
    ∑ i ∈ Finset.Icc k n, (X i ω - μ) ^ 2 =
      ∑ i ∈ Finset.Icc k n, (X i ω - empMean X k n ω) ^ 2 +
        ((n - k + 1 : ℕ) : ℝ) * (empMean X k n ω - μ) ^ 2 := by
  set m := empMean X k n ω
  have hcard : ((Finset.Icc k n).card : ℝ) = ((n - k + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
    congr 1
    omega
  have hcard_ne : ((n - k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_zero : ∑ i ∈ Finset.Icc k n, (X i ω - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [m]
    rw [empMean_def, mul_div_cancel₀ _ hcard_ne]
    ring
  have hpoint : ∀ i ∈ Finset.Icc k n,
      (X i ω - μ) ^ 2 =
        (X i ω - m) ^ 2 + 2 * (m - μ) * (X i ω - m) + (m - μ) ^ 2 := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsum_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]

/-- Supremum over `μ ∈ ℝ` of the block Gaussian likelihood equals its value at `empMean X k n ω`. -/
lemma sSup_prod_gaussianPDFReal_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    (sSup (Set.range fun μ : ℝ ↦
        ∏ i ∈ Finset.Icc k n, gaussianPDFReal μ (gaussianVariance σ) (X i ω))) =
      ∏ i ∈ Finset.Icc k n, gaussianPDFReal (empMean X k n ω) (gaussianVariance σ) (X i ω) := by
  let f : ℝ → ℝ := fun μ ↦ ∏ i ∈ Finset.Icc k n, gaussianPDFReal μ (gaussianVariance σ) (X i ω)
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨(√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card, ?_⟩
    rintro _ ⟨μ, rfl⟩
    dsimp only [f]
    rw [prod_gaussianPDFReal_eq]
    have hnonneg : 0 ≤ (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card := by positivity
    have hexp_le : Real.exp (-(∑ i ∈ Finset.Icc k n, (X i ω - μ) ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc k n, (X i ω - μ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hden : 0 < 2 * σ ^ 2 := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum_nn) hden.le
    calc (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card *
          Real.exp (-(∑ i ∈ Finset.Icc k n, (X i ω - μ) ^ 2) / (2 * σ ^ 2))
        ≤ (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card * 1 :=
          mul_le_mul_of_nonneg_left hexp_le hnonneg
      _ = (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card := mul_one _
  refine le_antisymm ?_ (le_csSup hbdd ⟨empMean X k n ω, rfl⟩)
  refine csSup_le (Set.range_nonempty f) ?_
  rintro _ ⟨μ, rfl⟩
  dsimp only [f]
  rw [prod_gaussianPDFReal_eq, prod_gaussianPDFReal_eq]
  have hnonneg : 0 ≤ (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hnonneg
  rw [Real.exp_le_exp]
  have hden : 0 < 2 * σ ^ 2 := by positivity
  refine div_le_div_of_nonneg_right ?_ hden.le
  rw [neg_le_neg_iff, sum_Icc_sq_sub_eq X hkn μ ω]
  have hrest : 0 ≤ ((n - k + 1 : ℕ) : ℝ) * (empMean X k n ω - μ) ^ 2 := by positivity
  linarith

/-- Positivity of the block Gaussian likelihood product for `0 < σ`. -/
lemma prod_gaussianPDFReal_pos {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (s : Finset ℕ) (ω : Ω) :
    0 < ∏ i ∈ s, gaussianPDFReal μ (gaussianVariance σ) (X i ω) :=
  Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos μ (gaussianVariance σ) (X i ω)
    (gaussianVariance_ne_zero hσ)

end GaussianProduct

/-! ### Lemma 1 and Lemma 4: Exact KL representations of GLR and GSR statistics -/

section KLIdentities

/-- For `0 < σ`, `k ≤ n`, and any `μ ∈ ℝ`,
`log (sup_{μ'} ∏_{i=k}^n f_{μ'}(X_i) / ∏_{i=k}^n f_μ(X_i)) = (n - k + 1) * kl(μ̂_{k:n}; μ)`. -/
theorem log_blockGaussianLRUnknownPost_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    Real.log (blockGaussianLRUnknownPost X μ σ k n ω) =
      ((n - k + 1 : ℕ) : ℝ) * gaussianKL σ (empMean X k n ω) μ := by
  rw [blockGaussianLRUnknownPost_def, sSup_prod_gaussianPDFReal_eq X hσ hkn ω,
    prod_gaussianPDFReal_eq, prod_gaussianPDFReal_eq]
  have hc_pos : 0 < (√(2 * π * σ ^ 2))⁻¹ ^ (Finset.Icc k n).card := by positivity
  rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, Real.log_exp,
    sum_Icc_sq_sub_eq X hkn μ ω, gaussianKL_def]
  have hden : 2 * σ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Positivity of `blockGaussianLRUnknownPost` for `0 < σ` and `k ≤ n`. -/
lemma blockGaussianLRUnknownPost_pos {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    0 < blockGaussianLRUnknownPost X μ σ k n ω := by
  rw [blockGaussianLRUnknownPost_def, sSup_prod_gaussianPDFReal_eq X hσ hkn ω]
  exact div_pos (prod_gaussianPDFReal_pos X _ hσ _ ω) (prod_gaussianPDFReal_pos X _ hσ _ ω)

/-- Explicit supremum-of-KL form of `glrUnknownPostStat` for `0 < σ` and `1 ≤ n`. -/
theorem glrUnknownPostStat_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    glrUnknownPostStat X μ₀ σ n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        fun k ↦ ((n - k + 1 : ℕ) : ℝ) * gaussianKL σ (empMean X k n ω) μ₀ := by
  rw [glrUnknownPostStat_of_one_le X μ₀ σ hn ω]
  refine Finset.sup'_congr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact log_blockGaussianLRUnknownPost_eq X μ₀ hσ hk.2 ω

/-- Exponential KL sum form of `gsrUnknownPostStat` for `0 < σ`. -/
theorem gsrUnknownPostStat_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (ω : Ω) :
    gsrUnknownPostStat X μ₀ σ n ω =
      ∑ k ∈ Finset.Icc 1 n,
        Real.exp (((n - k + 1 : ℕ) : ℝ) * gaussianKL σ (empMean X k n ω) μ₀) := by
  rw [gsrUnknownPostStat_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← log_blockGaussianLRUnknownPost_eq X μ₀ hσ hk.2 ω,
    Real.exp_log (blockGaussianLRUnknownPost_pos X μ₀ hσ hk.2 ω)]

/-- For `0 < σ`, `1 ≤ k`, and `k ≤ n`, `log (blockGaussianLRUnknownPrePost X σ k n ω)` equals
`k * kl(μ̂_{1:k}; μ̂_{1:n}) + (n - k) * kl(μ̂_{k+1:n}; μ̂_{1:n})`. -/
theorem log_blockGaussianLRUnknownPrePost_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    Real.log (blockGaussianLRUnknownPrePost X σ k n ω) =
      (k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 n ω) +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) (empMean X 1 n ω) := by
  by_cases hkeq : k = n
  · subst hkeq
    have hsup1 : (sSup (Set.range fun μ₁' : ℝ ↦
        ∏ i ∈ Finset.Icc (k + 1) k, gaussianPDFReal μ₁' (gaussianVariance σ) (X i ω))) = 1 := by
      simp
    have hnum_den : blockGaussianLRUnknownPrePost X σ k k ω = 1 := by
      rw [blockGaussianLRUnknownPrePost_def, hsup1, mul_one]
      exact div_self (by
        rw [sSup_prod_gaussianPDFReal_eq X hσ hk ω]
        exact (prod_gaussianPDFReal_pos X _ hσ _ ω).ne')
    simp [hnum_den]
  · have hklt : k < n := Nat.lt_of_le_of_ne hkn hkeq
    have hk1 : k + 1 ≤ n := hklt
    rw [blockGaussianLRUnknownPrePost_def,
      sSup_prod_gaussianPDFReal_eq X hσ hk ω,
      sSup_prod_gaussianPDFReal_eq X hσ hk1 ω,
      sSup_prod_gaussianPDFReal_eq X hσ (hk.trans hkn) ω,
      prod_gaussianPDFReal_eq, prod_gaussianPDFReal_eq, prod_gaussianPDFReal_eq]
    have hcard1 : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
    have hcard2 : (Finset.Icc (k + 1) n).card = n - k := by rw [Nat.card_Icc]; omega
    have hcard3 : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    rw [hcard1, hcard2, hcard3]
    have hc_pos : 0 < (√(2 * π * σ ^ 2))⁻¹ := by positivity
    have hpow_eq : (√(2 * π * σ ^ 2))⁻¹ ^ k * (√(2 * π * σ ^ 2))⁻¹ ^ (n - k) =
        (√(2 * π * σ ^ 2))⁻¹ ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hnum_eq : ((√(2 * π * σ ^ 2))⁻¹ ^ k *
          Real.exp (-(∑ i ∈ Finset.Icc 1 k, (X i ω - empMean X 1 k ω) ^ 2) / (2 * σ ^ 2))) *
        ((√(2 * π * σ ^ 2))⁻¹ ^ (n - k) *
          Real.exp (-(∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empMean X (k + 1) n ω) ^ 2) /
            (2 * σ ^ 2))) =
        (√(2 * π * σ ^ 2))⁻¹ ^ n *
          Real.exp (-((∑ i ∈ Finset.Icc 1 k, (X i ω - empMean X 1 k ω) ^ 2) +
            (∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empMean X (k + 1) n ω) ^ 2)) /
            (2 * σ ^ 2)) := by
      calc _ = ((√(2 * π * σ ^ 2))⁻¹ ^ k * (√(2 * π * σ ^ 2))⁻¹ ^ (n - k)) *
            (Real.exp (-(∑ i ∈ Finset.Icc 1 k, (X i ω - empMean X 1 k ω) ^ 2) / (2 * σ ^ 2)) *
              Real.exp (-(∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empMean X (k + 1) n ω) ^ 2) /
                (2 * σ ^ 2))) := by ring
        _ = (√(2 * π * σ ^ 2))⁻¹ ^ n *
            Real.exp (-((∑ i ∈ Finset.Icc 1 k, (X i ω - empMean X 1 k ω) ^ 2) +
              (∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empMean X (k + 1) n ω) ^ 2)) /
              (2 * σ ^ 2)) := by
          rw [hpow_eq, ← Real.exp_add]
          congr 2
          ring
    rw [hnum_eq, mul_div_mul_left _ _ (pow_pos hc_pos n).ne', ← Real.exp_sub, Real.log_exp]
    have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2
      omega
    have hsplit_sum : ∑ i ∈ Finset.Icc 1 n, (X i ω - empMean X 1 n ω) ^ 2 =
        ∑ i ∈ Finset.Icc 1 k, (X i ω - empMean X 1 n ω) ^ 2 +
          ∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empMean X 1 n ω) ^ 2 := by
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit_sum, sum_Icc_sq_sub_eq X hk (empMean X 1 n ω) ω,
      sum_Icc_sq_sub_eq X hk1 (empMean X 1 n ω) ω, gaussianKL_def, gaussianKL_def]
    have h1 : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by congr 1; omega
    have h2 : ((n - (k + 1) + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) := by congr 1; omega
    rw [h1, h2]
    have hden : 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Positivity of `blockGaussianLRUnknownPrePost` for `0 < σ`, `1 ≤ k`, `k ≤ n`. -/
lemma blockGaussianLRUnknownPrePost_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    0 < blockGaussianLRUnknownPrePost X σ k n ω := by
  by_cases hkeq : k = n
  · subst hkeq
    have hsup1 : (sSup (Set.range fun μ₁' : ℝ ↦
        ∏ i ∈ Finset.Icc (k + 1) k, gaussianPDFReal μ₁' (gaussianVariance σ) (X i ω))) = 1 := by
      simp
    rw [blockGaussianLRUnknownPrePost_def, hsup1, mul_one,
      div_self (by
        rw [sSup_prod_gaussianPDFReal_eq X hσ hk ω]
        exact (prod_gaussianPDFReal_pos X _ hσ _ ω).ne')]
    exact zero_lt_one
  · have hk1 : k + 1 ≤ n := Nat.lt_of_le_of_ne hkn hkeq
    rw [blockGaussianLRUnknownPrePost_def,
      sSup_prod_gaussianPDFReal_eq X hσ hk ω,
      sSup_prod_gaussianPDFReal_eq X hσ hk1 ω,
      sSup_prod_gaussianPDFReal_eq X hσ (hk.trans hkn) ω]
    exact div_pos
      (mul_pos (prod_gaussianPDFReal_pos X _ hσ _ ω) (prod_gaussianPDFReal_pos X _ hσ _ ω))
      (prod_gaussianPDFReal_pos X _ hσ _ ω)

/-- Explicit supremum-of-KL form of `glrUnknownPrePostStat` for `0 < σ` and `1 ≤ n`. -/
theorem glrUnknownPrePostStat_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    glrUnknownPrePostStat X σ n ω =
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        fun k ↦
          (k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 n ω) +
            ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) (empMean X 1 n ω) := by
  rw [glrUnknownPrePostStat_of_one_le X σ hn ω]
  refine Finset.sup'_congr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩ rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact log_blockGaussianLRUnknownPrePost_eq X hσ hk.1 hk.2 ω

/-- Exponential KL sum form of `gsrUnknownPrePostStat` for `0 < σ`. -/
theorem gsrUnknownPrePostStat_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (ω : Ω) :
    gsrUnknownPrePostStat X σ n ω =
      ∑ k ∈ Finset.Icc 1 n,
        Real.exp
          ((k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 n ω) +
            ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) (empMean X 1 n ω)) := by
  rw [gsrUnknownPrePostStat_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← log_blockGaussianLRUnknownPrePost_eq X hσ hk.1 hk.2 ω,
    Real.exp_log (blockGaussianLRUnknownPrePost_pos X hσ hk.1 hk.2 ω)]

end KLIdentities

/-! ### Quadratic projection and two-sample reduction identities -/

section QuadraticIdentities

/-- Quadratic projection inequality: for `0 < σ` and `1 ≤ k ≤ n`, replacing the pooled sample
mean `empMean X 1 n ω` by any `μ₀ : ℝ` can only increase the weighted KL sum. -/
theorem weighted_gaussianKL_le_of_split {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (μ₀ : ℝ) (ω : Ω) :
    (k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 n ω) +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) (empMean X 1 n ω) ≤
      (k : ℝ) * gaussianKL σ (empMean X 1 k ω) μ₀ +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) μ₀ := by
  rw [gaussianKL_def, gaussianKL_def, gaussianKL_def, gaussianKL_def]
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have hmean := mul_empMean_add_mul_empMean X hk hkn ω
  have hn_sum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hkn]
    ring
  have hdiff :
      ((k : ℝ) * (empMean X 1 k ω - μ₀) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - μ₀) ^ 2) -
        ((k : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) ^ 2) =
        (n : ℝ) * (empMean X 1 n ω - μ₀) ^ 2 := by
    linear_combination 2 * (empMean X 1 n ω - μ₀) * hmean +
      (μ₀ ^ 2 - (empMean X 1 n ω) ^ 2) * hn_sum
  have hsq_nn : 0 ≤ (n : ℝ) * (empMean X 1 n ω - μ₀) ^ 2 := by positivity
  have hnum_le :
      (k : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) ^ 2 ≤
        (k : ℝ) * (empMean X 1 k ω - μ₀) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - μ₀) ^ 2 := by
    linarith
  calc _ = ((k : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) ^ 2 +
            ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) ^ 2) / (2 * σ ^ 2) := by
          ring
    _ ≤ ((k : ℝ) * (empMean X 1 k ω - μ₀) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - μ₀) ^ 2) / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right hnum_le hden.le
    _ = _ := by ring

/-- Two-sample quadratic identity: for `0 < σ` and `1 ≤ k < n`,
`k * kl(μ̂_{1:k}; μ̂_{1:n}) + (n - k) * kl(μ̂_{k+1:n}; μ̂_{1:n})` equals
`k * (n - k) / (2 * σ^2 * n) * (μ̂_{1:k} - μ̂_{k+1:n})^2`. -/
theorem weighted_gaussianKL_eq_two_sample {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) (ω : Ω) :
    (k : ℝ) * gaussianKL σ (empMean X 1 k ω) (empMean X 1 n ω) +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empMean X (k + 1) n ω) (empMean X 1 n ω) =
      ((k : ℝ) * ((n - k : ℕ) : ℝ) / (2 * σ ^ 2 * (n : ℝ))) *
        (empMean X 1 k ω - empMean X (k + 1) n ω) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hmean := mul_empMean_add_mul_empMean X hk hkn.le ω
  have hn_sum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]
    ring
  rw [gaussianKL_def, gaussianKL_def]
  have hnum :
      (n : ℝ) ^ 2 * ((k : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) ^ 2 +
        ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) ^ 2) =
      (n : ℝ) * ((k : ℝ) * ((n - k : ℕ) : ℝ) *
        (empMean X 1 k ω - empMean X (k + 1) n ω) ^ 2) := by
    have h1 : (n : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) =
        ((n - k : ℕ) : ℝ) * (empMean X 1 k ω - empMean X (k + 1) n ω) := by
      linear_combination -empMean X 1 k ω * hn_sum + hmean
    have h2 : (n : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) =
        -(k : ℝ) * (empMean X 1 k ω - empMean X (k + 1) n ω) := by
      linear_combination -empMean X (k + 1) n ω * hn_sum + hmean
    calc (n : ℝ) ^ 2 * ((k : ℝ) * (empMean X 1 k ω - empMean X 1 n ω) ^ 2 +
            ((n - k : ℕ) : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω) ^ 2)
        = (k : ℝ) * ((n : ℝ) * (empMean X 1 k ω - empMean X 1 n ω)) ^ 2 +
            ((n - k : ℕ) : ℝ) * ((n : ℝ) * (empMean X (k + 1) n ω - empMean X 1 n ω)) ^ 2 := by
          ring
      _ = (k : ℝ) * (((n - k : ℕ) : ℝ) * (empMean X 1 k ω - empMean X (k + 1) n ω)) ^ 2 +
            ((n - k : ℕ) : ℝ) * (-(k : ℝ) * (empMean X 1 k ω - empMean X (k + 1) n ω)) ^ 2 := by
          rw [h1, h2]
      _ = ((k : ℝ) + ((n - k : ℕ) : ℝ)) * ((k : ℝ) * ((n - k : ℕ) : ℝ) *
            (empMean X 1 k ω - empMean X (k + 1) n ω) ^ 2) := by
          ring
      _ = (n : ℝ) * ((k : ℝ) * ((n - k : ℕ) : ℝ) *
            (empMean X 1 k ω - empMean X (k + 1) n ω) ^ 2) := by
          rw [hn_sum]
  field_simp
  nlinarith [hn_pos]

end QuadraticIdentities

/-! ### Dominance between GLR and GSR statistics and stopping times -/

section GSRDominance

/-- For `0 < σ` and `1 ≤ n`, `G_n ≤ log W_n ≤ G_n + log n`. -/
theorem glrUnknownPostStat_le_log_gsrUnknownPostStat_and_le_add_log {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 < gsrUnknownPostStat X μ₀ σ n ω ∧
      glrUnknownPostStat X μ₀ σ n ω ≤ Real.log (gsrUnknownPostStat X μ₀ σ n ω) ∧
      Real.log (gsrUnknownPostStat X μ₀ σ n ω) ≤ glrUnknownPostStat X μ₀ σ n ω + Real.log n := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hpos_term : ∀ k ∈ Finset.Icc 1 n, 0 < blockGaussianLRUnknownPost X μ₀ σ k n ω := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact blockGaussianLRUnknownPost_pos X μ₀ hσ hk.2 ω
  have hW_pos : 0 < gsrUnknownPostStat X μ₀ σ n ω := by
    rw [gsrUnknownPostStat_def]
    exact Finset.sum_pos hpos_term hne
  refine ⟨hW_pos, ?_, ?_⟩
  · rw [glrUnknownPostStat_of_one_le X μ₀ σ hn ω]
    refine Finset.sup'_le hne _ fun k hk ↦ ?_
    refine Real.log_le_log (hpos_term k hk) ?_
    rw [gsrUnknownPostStat_def]
    exact Finset.single_le_sum (fun j hj ↦ (hpos_term j hj).le) hk
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_exp (glrUnknownPostStat X μ₀ σ n ω), ← Real.log_mul
      (Real.exp_pos _).ne' hn_pos.ne']
    refine Real.log_le_log hW_pos ?_
    rw [gsrUnknownPostStat_def]
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc]
      congr 1
    calc ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPost X μ₀ σ k n ω
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.exp (glrUnknownPostStat X μ₀ σ n ω) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [← Real.exp_log (hpos_term k hk)]
          refine Real.exp_le_exp.mpr ?_
          rw [glrUnknownPostStat_of_one_le X μ₀ σ hn ω]
          exact Finset.le_sup'
            (fun j ↦ Real.log (blockGaussianLRUnknownPost X μ₀ σ j n ω)) hk
      _ = Real.exp (glrUnknownPostStat X μ₀ σ n ω) * (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- For `0 < σ`, `glrUnknownPostStoppingTime ≤ gsrUnknownPostStoppingTime`. -/
theorem glrUnknownPostStoppingTime_le_gsr {Ω : Type*} (X : ℕ → Ω → ℝ) (μ₀ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (δF : ℝ) (ω : Ω) :
    glrUnknownPostStoppingTime X μ₀ σ δF ω ≤ gsrUnknownPostStoppingTime X μ₀ σ δF ω := by
  rw [glrUnknownPostStoppingTime_def, gsrUnknownPostStoppingTime_def,
    thresholdStoppingTime_def, thresholdStoppingTime_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn1, hnβ⟩, rfl⟩
  have hbound := (glrUnknownPostStat_le_log_gsrUnknownPostStat_and_le_add_log X μ₀ hσ hn1 ω).2.2
  rw [betaGSRUnknownPost_def] at hnβ
  exact sInf_le ⟨n, ⟨hn1, by linarith⟩, rfl⟩

/-- For `0 < σ` and `1 ≤ n`, `G̃_n ≤ log W̃_n ≤ G̃_n + log n`. -/
theorem glrUnknownPrePostStat_le_log_gsrUnknownPrePostStat_and_le_add_log {Ω : Type*}
    (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    0 < gsrUnknownPrePostStat X σ n ω ∧
      glrUnknownPrePostStat X σ n ω ≤ Real.log (gsrUnknownPrePostStat X σ n ω) ∧
      Real.log (gsrUnknownPrePostStat X σ n ω) ≤ glrUnknownPrePostStat X σ n ω + Real.log n := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hpos_term : ∀ k ∈ Finset.Icc 1 n, 0 < blockGaussianLRUnknownPrePost X σ k n ω := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact blockGaussianLRUnknownPrePost_pos X hσ hk.1 hk.2 ω
  have hW_pos : 0 < gsrUnknownPrePostStat X σ n ω := by
    rw [gsrUnknownPrePostStat_def]
    exact Finset.sum_pos hpos_term hne
  refine ⟨hW_pos, ?_, ?_⟩
  · rw [glrUnknownPrePostStat_of_one_le X σ hn ω]
    refine Finset.sup'_le hne _ fun k hk ↦ ?_
    refine Real.log_le_log (hpos_term k hk) ?_
    rw [gsrUnknownPrePostStat_def]
    exact Finset.single_le_sum (fun j hj ↦ (hpos_term j hj).le) hk
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_exp (glrUnknownPrePostStat X σ n ω), ← Real.log_mul
      (Real.exp_pos _).ne' hn_pos.ne']
    refine Real.log_le_log hW_pos ?_
    rw [gsrUnknownPrePostStat_def]
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc]
      congr 1
    calc ∑ k ∈ Finset.Icc 1 n, blockGaussianLRUnknownPrePost X σ k n ω
        ≤ ∑ _k ∈ Finset.Icc 1 n, Real.exp (glrUnknownPrePostStat X σ n ω) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [← Real.exp_log (hpos_term k hk)]
          refine Real.exp_le_exp.mpr ?_
          rw [glrUnknownPrePostStat_of_one_le X σ hn ω]
          exact Finset.le_sup'
            (fun j ↦ Real.log (blockGaussianLRUnknownPrePost X σ j n ω)) hk
      _ = Real.exp (glrUnknownPrePostStat X σ n ω) * (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

/-- For `0 < σ`, `glrUnknownPrePostStoppingTime ≤ gsrUnknownPrePostStoppingTime`. -/
theorem glrUnknownPrePostStoppingTime_le_gsr {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (δF : ℝ) (ω : Ω) :
    glrUnknownPrePostStoppingTime X σ δF ω ≤ gsrUnknownPrePostStoppingTime X σ δF ω := by
  rw [glrUnknownPrePostStoppingTime_def, gsrUnknownPrePostStoppingTime_def,
    thresholdStoppingTime_def, thresholdStoppingTime_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn1, hnβ⟩, rfl⟩
  have hbound :=
    (glrUnknownPrePostStat_le_log_gsrUnknownPrePostStat_and_le_add_log X hσ hn1 ω).2.2
  rw [betaGSRUnknownPrePost_def] at hnβ
  exact sInf_le ⟨n, ⟨hn1, by linarith⟩, rfl⟩

end GSRDominance

/-! ### Measurability and stopping-time properties along the natural filtration -/

section StoppingTimeProperties

/-- `empMean X k m` is measurable with respect to `Filtration.natural X hX n` whenever `m ≤ n`. -/
lemma measurable_empMean_filtration {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) {k m n : ℕ} (hmn : m ≤ n) :
    Measurable[Filtration.natural X hX n] (empMean X k m) := by
  have h_eq : empMean X k m =
      fun ω ↦ (∑ i ∈ Finset.Icc k m, X i ω) / ((m - k + 1 : ℕ) : ℝ) := by
    ext ω
    exact empMean_def X k m ω
  rw [h_eq]
  refine Measurable.div_const ?_ _
  refine Finset.measurable_sum (Finset.Icc k m) fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact ((Filtration.stronglyAdapted_natural hX i).mono
    ((Filtration.natural X hX).mono (hi.2.trans hmn))).measurable

/-- Pointwise `Finset.sup'` over `Finset.Icc 1 n` preserves measurability. -/
private lemma measurable_sup'_Icc {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → Ω → ℝ) (hf : ∀ k ∈ Finset.Icc 1 n, Measurable[m] (f k)) :
    Measurable[m] fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k ↦ f k ω) := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  change Measurable[m] fun ω ↦ (Finset.Icc 1 n).sup' hne (fun k ↦ f k ω)
  generalize Finset.Icc 1 n = s at hne hf ⊢
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have h_eq : (fun ω ↦ (insert a s).sup' hne (fun k ↦ f k ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun k ↦ f k ω)) := by
        ext ω
        exact Finset.sup'_insert hs (fun k ↦ f k ω)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      have h_eq : (fun ω ↦ (insert a (∅ : Finset ℕ)).sup' hne (fun k ↦ f k ω)) = f a := by
        ext ω
        simp
      rw [h_eq]
      exact hf a (Finset.mem_insert_self a ∅)

/-- `glrUnknownPostStat X μ₀ σ n` is `Filtration.natural X hX n`-measurable for `0 < σ`. -/
lemma measurable_glrUnknownPostStat {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Measurable[Filtration.natural X hX n] (glrUnknownPostStat X μ₀ σ n) := by
  by_cases hn : 1 ≤ n
  · rw [funext fun ω ↦ glrUnknownPostStat_eq X μ₀ hσ hn ω]
    refine measurable_sup'_Icc hn _ fun k _ ↦ ?_
    refine Measurable.const_mul ?_ _
    simp only [gaussianKL_def]
    exact ((measurable_empMean_filtration hX le_rfl).sub_const μ₀).pow_const 2 |>.div_const _
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [show glrUnknownPostStat X μ₀ σ 0 = 0 from funext (glrUnknownPostStat_zero X μ₀ σ)]
    exact measurable_const

/-- `fun ω ↦ Real.log (gsrUnknownPostStat X μ₀ σ n ω)` is `Filtration.natural X hX n`-measurable
for `0 < σ`. -/
lemma measurable_log_gsrUnknownPostStat {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Measurable[Filtration.natural X hX n] (fun ω ↦ Real.log (gsrUnknownPostStat X μ₀ σ n ω)) := by
  simp only [gsrUnknownPostStat_eq X μ₀ hσ n, gaussianKL_def]
  refine Measurable.log (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact Measurable.exp (Measurable.const_mul
    (((measurable_empMean_filtration hX le_rfl).sub_const μ₀).pow_const 2 |>.div_const _) _)

/-- `glrUnknownPrePostStat X σ n` is `Filtration.natural X hX n`-measurable for `0 < σ`. -/
lemma measurable_glrUnknownPrePostStat {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Measurable[Filtration.natural X hX n] (glrUnknownPrePostStat X σ n) := by
  by_cases hn : 1 ≤ n
  · rw [funext fun ω ↦ glrUnknownPrePostStat_eq X hσ hn ω]
    refine measurable_sup'_Icc hn _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    simp only [gaussianKL_def]
    have hm1 := @measurable_empMean_filtration Ω _ X hX 1 k n hk.2
    have hm2 := @measurable_empMean_filtration Ω _ X hX 1 n n le_rfl
    have hm3 := @measurable_empMean_filtration Ω _ X hX (k + 1) n n le_rfl
    exact (((hm1.sub hm2).pow_const 2 |>.div_const _).const_mul _).add
      (((hm3.sub hm2).pow_const 2 |>.div_const _).const_mul _)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [show glrUnknownPrePostStat X σ 0 = 0 from funext (glrUnknownPrePostStat_zero X σ)]
    exact measurable_const

/-- `fun ω ↦ Real.log (gsrUnknownPrePostStat X σ n ω)` is `Filtration.natural X hX n`-measurable
for `0 < σ`. -/
lemma measurable_log_gsrUnknownPrePostStat {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable (X i)) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Measurable[Filtration.natural X hX n] (fun ω ↦ Real.log (gsrUnknownPrePostStat X σ n ω)) := by
  simp only [gsrUnknownPrePostStat_eq X hσ n, gaussianKL_def]
  refine Measurable.log (Finset.measurable_sum _ fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  have hm1 := @measurable_empMean_filtration Ω _ X hX 1 k n hk.2
  have hm2 := @measurable_empMean_filtration Ω _ X hX 1 n n le_rfl
  have hm3 := @measurable_empMean_filtration Ω _ X hX (k + 1) n n le_rfl
  exact Measurable.exp ((((hm1.sub hm2).pow_const 2 |>.div_const _).const_mul _).add
    (((hm3.sub hm2).pow_const 2 |>.div_const _).const_mul _))

/-- `thresholdStoppingTime S β` is a stopping time whenever each `S k` is `ℱ k`-measurable. -/
lemma isStoppingTime_thresholdStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : ∀ k, Measurable[ℱ k] (S k)) (β : ℕ → ℝ) :
    IsStoppingTime ℱ (thresholdStoppingTime S β) := by
  intro n
  change MeasurableSet[ℱ n] {ω | thresholdStoppingTime S β ω ≤ (n : WithTop ℕ)}
  have hset : {ω | thresholdStoppingTime S β ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 n, {ω | β k ≤ S k ω} := by
    ext ω
    simp [thresholdStoppingTime_le_nat_iff]
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact ℱ.mono hk.2 _ (measurableSet_le measurable_const (hS k))

/-- `glrUnknownPostStoppingTime` is a stopping time with respect to `Filtration.natural X`. -/
theorem isStoppingTime_glrUnknownPost {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (δF : ℝ) :
    IsStoppingTime (Filtration.natural X fun i ↦ (hX i).stronglyMeasurable)
      (glrUnknownPostStoppingTime X μ₀ σ δF) := by
  rw [funext (glrUnknownPostStoppingTime_def X μ₀ σ δF)]
  exact isStoppingTime_thresholdStoppingTime
    (measurable_glrUnknownPostStat (fun i ↦ (hX i).stronglyMeasurable) μ₀ hσ) _

/-- `gsrUnknownPostStoppingTime` is a stopping time with respect to `Filtration.natural X`. -/
theorem isStoppingTime_gsrUnknownPost {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) (δF : ℝ) :
    IsStoppingTime (Filtration.natural X fun i ↦ (hX i).stronglyMeasurable)
      (gsrUnknownPostStoppingTime X μ₀ σ δF) := by
  rw [funext (gsrUnknownPostStoppingTime_def X μ₀ σ δF)]
  exact isStoppingTime_thresholdStoppingTime
    (measurable_log_gsrUnknownPostStat (fun i ↦ (hX i).stronglyMeasurable) μ₀ hσ) _

/-- `glrUnknownPrePostStoppingTime` is a stopping time with respect to `Filtration.natural X`. -/
theorem isStoppingTime_glrUnknownPrePost {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {σ : ℝ} (hσ : 0 < σ) (δF : ℝ) :
    IsStoppingTime (Filtration.natural X fun i ↦ (hX i).stronglyMeasurable)
      (glrUnknownPrePostStoppingTime X σ δF) := by
  rw [funext (glrUnknownPrePostStoppingTime_def X σ δF)]
  exact isStoppingTime_thresholdStoppingTime
    (measurable_glrUnknownPrePostStat (fun i ↦ (hX i).stronglyMeasurable) hσ) _

/-- `gsrUnknownPrePostStoppingTime` is a stopping time with respect to `Filtration.natural X`. -/
theorem isStoppingTime_gsrUnknownPrePost {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {σ : ℝ} (hσ : 0 < σ) (δF : ℝ) :
    IsStoppingTime (Filtration.natural X fun i ↦ (hX i).stronglyMeasurable)
      (gsrUnknownPrePostStoppingTime X σ δF) := by
  rw [funext (gsrUnknownPrePostStoppingTime_def X σ δF)]
  exact isStoppingTime_thresholdStoppingTime
    (measurable_log_gsrUnknownPrePostStat (fun i ↦ (hX i).stronglyMeasurable) hσ) _

end StoppingTimeProperties

end Papers.arxiv_2501_10974
