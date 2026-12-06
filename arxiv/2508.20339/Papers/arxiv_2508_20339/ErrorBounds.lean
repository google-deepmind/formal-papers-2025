module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20339.HighModeError
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Monte Carlo OLS Bounds, Asymptotic Error Analysis, and Sharpness

Formalizes the stochastic Gaussian Monte Carlo noise identities, root-mean-square mode and
full-vector ordinary-least-squares error bounds, and sharpness counterexamples for Section 4
(`\label{sec: error decomp}`, lines 552–575 of
`sub1.tex`) and Supplementary Material Section SM3 (`Lemma SM3.1`,
equations `(SM3.1)–(SM3.4)` and the unnumbered Gaussian trace derivation on p. SM8 after `(SM3.12)`
of `supplementary_material.pdf`) of Kreider, Thomas, and Li
(`arXiv:2508.20339v1`) under standard Lean axioms:

1. **Stochastic Gaussian Monte Carlo noise and trace identities**:
   `hasLaw_gaussianReal_zero_one_moments`, `expected_linear_map_iid_eq_zero`,
   `expected_sq_entry_linear_map_iid`, `expected_sq_norm_linear_map_iid`,
   `expected_mc_ols_error_eq_trace`, and `mc_ols_mode_rms_bound`.
2. **Asymptotic root-mean-square error bounds, sharpness witnesses, and intended-domain model**:
   `lemma_one_first_mode_rms_bound`, `lemma_one_full_vector_rms_bound`,
   `erratum_lemma_one_unbounded_pointwise`, `erratum_lemma_one_multi_mode_exponent`, and
   `lemma_one_intended_domain_witness`.

## Source correspondence

Anchored to `sub1.tex` and
`supplementary_material.pdf` (`arXiv:2508.20339v1`):

- Section 4 Gaussian Monte Carlo OLS error and Supplementary Material Section SM3 trace identity
  (lines 552–563 of `sub1.tex`; unnumbered Gaussian trace derivation on p. SM8 after `(SM3.12)` of
  `supplementary_material.pdf`):
  `hasLaw_gaussianReal_zero_one_moments`, `expected_linear_map_iid_eq_zero`,
  `expected_sq_entry_linear_map_iid`, `expected_sq_norm_linear_map_iid`,
  `expected_mc_ols_error_eq_trace`, and `mc_ols_mode_rms_bound`.
- Section 4 asymptotic OLS error bound (`\label{lemma}`, lines 564–575 of `sub1.tex`; `Lemma SM3.1`
  and equations `(SM3.1)–(SM3.4)` of `supplementary_material.pdf`):
  `lemma_one_first_mode_rms_bound`, `lemma_one_full_vector_rms_bound`,
  `erratum_lemma_one_unbounded_pointwise`, `erratum_lemma_one_multi_mode_exponent`, and
  `lemma_one_intended_domain_witness`.

## Formalization Notes

Two statement discrepancies in `\label{lemma}` (`sub1.tex`,
lines 564–571, and `Lemma SM3.1` of `supplementary_material.pdf`,
`arXiv:2508.20339v1`):

1. **Expectation / root-mean-square norm vs. deterministic realizationwise bound**: Equation (569)
   writes $\|\beta - \beta_0\| \le \mathcal{O}(|\mu_1 + \hat\mu|^{-1} e^{(\hat\mu - \mu_1) T_s}) +
   \mathcal{O}(N^{-1/2} e^{-\mu_1 T_s})$ without an expectation operator, whereas the proof on
   p. SM8 after `(SM3.12)` bounds the expected squared norm $\mathbb{E}[\|\beta_m\|^2]$ via a
   trace identity. Because standard normal variables have unbounded support on $\mathbb{R}$, for
   every deterministic threshold $B \in \mathbb{R}$ the event $\|\beta - \beta_0\| > B$ has
   strictly positive probability (`erratum_lemma_one_unbounded_pointwise`). Both
   `lemma_one_first_mode_rms_bound` and `lemma_one_full_vector_rms_bound` state the faithful
   root-mean-square ($L^2(\mathbb{P})$) bound matching `Lemma SM3.1` and p. SM8.
2. **Leading-mode exponent $e^{-\mu_1 T_s}$ vs. full-vector exponent $e^{-\mu_M T_s}$ for
   $M \ge 2$**: Under $0 > \mu_1 > \cdots > \mu_M$ and $T_s \ge 0$, mode $k$ scales as
   $e^{-\mu_k T_s}$ (`multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul`), which grows fastest at
   $k = M$ since $-\mu_M > -\mu_1 > 0$. Consequently, the $e^{-\mu_1 T_s}$ rate of `\label{lemma}`
   holds for the leading eigenmode $(\beta - \beta_0)_1$ (`lemma_one_first_mode_rms_bound`, matching
   Section 4 line 574 on solving for the first eigenfunction), whereas for $M = 2$ the full
   $2M$-vector RMS error grows at least as $N^{-1/2} e^{-\mu_2 T_s}$ and its ratio to
   $N^{-1/2} e^{-\mu_1 T_s}$ diverges to $+\infty$ as $T_s \to +\infty$
   (`erratum_lemma_one_multi_mode_exponent`). The sharp full-vector bound with exponent
   $-\mu_M T_s$ is proved in `lemma_one_full_vector_rms_bound`.
-/

public section

namespace Papers.arxiv_2508_20339

open Filter Topology MeasureTheory
open scoped Matrix

/-! ### Stochastic Gaussian Monte Carlo Noise, Trace Identity, and RMS Bounds -/

section StochasticNoiseAndTrace

/-- Standard normal random variable `HasLaw X (gaussianReal 0 1) P` implies `MemLp X 2 P`, zero
expectation, and unit second moment. -/
theorem hasLaw_gaussianReal_zero_one_moments {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {X : Ω_prob → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P) :
    MemLp X 2 P ∧ (∫ ω, X ω ∂P = 0) ∧ (∫ ω, X ω ^ 2 ∂P = 1) := by
  have hmem : MemLp X 2 P := by simpa using hX.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hmean : ∫ ω, X ω ∂P = 0 := by
    rw [hX.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  have hvar : ∫ ω, X ω ^ 2 ∂P = 1 := by
    have hv := hX.variance_eq
    rw [ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_one,
      ProbabilityTheory.variance_eq_integral hX.aemeasurable, hmean] at hv
    simpa only [sub_zero] using hv
  exact ⟨hmem, hmean, hvar⟩

/-- Zero expectation of any linear map `Z *ᵥ ε` applied to standard normal variables `ε`. -/
theorem expected_linear_map_iid_eq_zero {Ω_prob κ : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} [IsProbabilityMeasure P] {N : ℕ} (Z : Matrix κ (Fin N) ℝ)
    (ε : Fin N → Ω_prob → ℝ)
    (hε_law : ∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P)
    (p : κ) :
    ∫ ω, (Z *ᵥ fun j ↦ ε j ω) p ∂P = 0 := by
  have hint : ∀ j : Fin N, Integrable (ε j) P := fun j ↦
    ((hasLaw_gaussianReal_zero_one_moments (hε_law j)).1).integrable one_le_two
  simp only [Matrix.mulVec, dotProduct]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint j).const_mul (Z p j)]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, (hasLaw_gaussianReal_zero_one_moments (hε_law j)).2.1, mul_zero]

/-- Entrywise second moment identity `∫ ω, (Z *ᵥ ε ω) p ^ 2 ∂P = ∑ j, Z p j ^ 2` for independent
standard normal variables `ε`. -/
theorem expected_sq_entry_linear_map_iid {Ω_prob κ : Type*} [MeasurableSpace Ω_prob]
    {P : Measure Ω_prob} {N : ℕ} (Z : Matrix κ (Fin N) ℝ)
    (ε : Fin N → Ω_prob → ℝ)
    (hε_law : ∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P)
    (hε_indep : ProbabilityTheory.iIndepFun ε P) (p : κ) :
    ∫ ω, (Z *ᵥ fun j ↦ ε j ω) p ^ 2 ∂P = ∑ j : Fin N, Z p j ^ 2 := by
  have hmem : ∀ j, MemLp (ε j) 2 P := fun j ↦ (hasLaw_gaussianReal_zero_one_moments (hε_law j)).1
  have hint_prod : ∀ j₁ j₂ : Fin N, Integrable (fun ω ↦ ε j₁ ω * ε j₂ ω) P :=
    fun j₁ j₂ ↦ (hmem j₁).integrable_mul (hmem j₂)
  have hexpand : (fun ω ↦ (Z *ᵥ fun j ↦ ε j ω) p ^ 2) =
      fun ω ↦ ∑ j₁ : Fin N, ∑ j₂ : Fin N, (Z p j₁ * Z p j₂) * (ε j₁ ω * ε j₂ ω) := by
    ext ω; simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  rw [hexpand, MeasureTheory.integral_finsetSum _ fun j₁ _ ↦
    MeasureTheory.integrable_finsetSum _ fun j₂ _ ↦ (hint_prod j₁ j₂).const_mul _]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j₂ _ ↦ (hint_prod j₁ j₂).const_mul _,
    Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ ?_) (by simp)]
  · rw [integral_const_mul, show (fun ω ↦ ε j₁ ω * ε j₁ ω) = fun ω ↦ ε j₁ ω ^ 2 from
      funext fun _ ↦ (sq _).symm, (hasLaw_gaussianReal_zero_one_moments (hε_law j₁)).2.2,
      mul_one, sq]
  · rw [integral_const_mul]
    have hind := (hε_indep.indepFun hne.symm).integral_mul_eq_mul_integral
      (hε_law j₁).aemeasurable.aestronglyMeasurable (hε_law j₂).aemeasurable.aestronglyMeasurable
    change (Z p j₁ * Z p j₂) * ∫ ω, (ε j₁ * ε j₂) ω ∂P = 0
    rw [hind, (hasLaw_gaussianReal_zero_one_moments (hε_law j₁)).2.1, zero_mul, mul_zero]

/-- **Trace Identity for Independent Standard Normal Linear Maps**: for any matrix
`Z : Matrix κ (Fin N) ℝ`, `∫ ω, ∑ p, (Z *ᵥ ε ω) p ^ 2 ∂P = (Z * Zᵀ).trace`. -/
theorem expected_sq_norm_linear_map_iid {Ω_prob κ : Type*} [MeasurableSpace Ω_prob] [Fintype κ]
    {P : Measure Ω_prob} {N : ℕ} (Z : Matrix κ (Fin N) ℝ)
    (ε : Fin N → Ω_prob → ℝ)
    (hε_law : ∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P)
    (hε_indep : ProbabilityTheory.iIndepFun ε P) :
    ∫ ω, ∑ p : κ, (Z *ᵥ fun j ↦ ε j ω) p ^ 2 ∂P = (Z * Zᵀ).trace := by
  have hmem : ∀ j, MemLp (ε j) 2 P := fun j ↦ (hasLaw_gaussianReal_zero_one_moments (hε_law j)).1
  have hint_sq : ∀ p : κ, Integrable (fun ω ↦ (Z *ᵥ fun j ↦ ε j ω) p ^ 2) P := fun p ↦ by
    have hm : MemLp (fun ω ↦ ∑ j : Fin N, Z p j * ε j ω) 2 P :=
      MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦ (hmem j).const_mul (Z p j)
    simpa only [Matrix.mulVec, dotProduct] using hm.integrable_sq
  rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ hint_sq p]
  simp_rw [expected_sq_entry_linear_map_iid Z ε hε_law hε_indep, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Exact covariance/trace identity for `multipleOlsEstimate` under Gaussian Monte Carlo noise
`mcNoiseVec d ε`: for constant amplitude `d = fun _ ↦ σ`, the expected squared norm equals
`σ ^ 2 * ((gramMatrix X)⁻¹).trace`, while for general bounded `|d j| ≤ d_max` each coordinate
variance is bounded by `d_max ^ 2 * ((gramMatrix X)⁻¹ p p)`. -/
theorem expected_mc_ols_error_eq_trace {Ω_prob κ : Type*} [MeasurableSpace Ω_prob]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω_prob} {N : ℕ}
    (X : Matrix (Fin N) κ ℝ) (hX : IsUnit (ProbabilityTheory.gramMatrix X).det)
    (ε : Fin N → Ω_prob → ℝ)
    (hε_law : ∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P)
    (hε_indep : ProbabilityTheory.iIndepFun ε P) :
    (∀ σ : ℝ, ∫ ω, ∑ p : κ,
        (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec (fun _ ↦ σ) fun j ↦ ε j ω) p) ^ 2
          ∂P = σ ^ 2 * ((ProbabilityTheory.gramMatrix X)⁻¹).trace) ∧
      (∀ (σ : ℝ) (p : κ), ∫ ω,
        (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec (fun _ ↦ σ) fun j ↦ ε j ω) p) ^ 2
          ∂P = σ ^ 2 * ((ProbabilityTheory.gramMatrix X)⁻¹ p p)) ∧
      (∀ (d : Fin N → ℝ) (d_max : ℝ), (∀ j, |d j| ≤ d_max) → ∀ p : κ,
        ∫ ω, (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d fun j ↦ ε j ω) p) ^ 2 ∂P ≤
          d_max ^ 2 * ((ProbabilityTheory.gramMatrix X)⁻¹ p p)) := by
  let A : Matrix κ (Fin N) ℝ := (ProbabilityTheory.gramMatrix X)⁻¹ * Xᵀ
  have hinv_symm : ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
    have h1 : ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ * ProbabilityTheory.gramMatrix X = 1 := by
      conv_lhs => rhs; rw [← ProbabilityTheory.gramMatrix_transpose X]
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hX, Matrix.transpose_one]
    calc ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ
        = ((ProbabilityTheory.gramMatrix X)⁻¹)ᵀ *
            (ProbabilityTheory.gramMatrix X * (ProbabilityTheory.gramMatrix X)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hX, Matrix.mul_one]
      _ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hAAT : A * Aᵀ = (ProbabilityTheory.gramMatrix X)⁻¹ := by
    dsimp [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Xᵀ, ← ProbabilityTheory.gramMatrix_def, hinv_symm,
      Matrix.nonsing_inv_mul _ hX, Matrix.one_mul]
  have hols_eq : ∀ (d : Fin N → ℝ) (ω : Ω_prob),
      ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d fun j ↦ ε j ω) =
        (A * Matrix.diagonal d) *ᵥ fun j ↦ ε j ω := fun d ω ↦ by
    rw [ProbabilityTheory.multipleOlsEstimate_def, mcNoiseVec_eq_diagonal_mulVec]
    dsimp [A]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hentry_d : ∀ (d : Fin N → ℝ) (p : κ),
      ∫ ω, (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d fun j ↦ ε j ω) p) ^ 2 ∂P =
        ∑ j : Fin N, A p j ^ 2 * d j ^ 2 := fun d p ↦ by
    simp_rw [hols_eq d]
    rw [expected_sq_entry_linear_map_iid (A * Matrix.diagonal d) ε hε_law hε_indep p]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, mul_pow]
  have hconst_entry : ∀ (σ : ℝ) (p : κ),
      ∫ ω, (ProbabilityTheory.multipleOlsEstimate X
        (mcNoiseVec (fun _ ↦ σ) fun j ↦ ε j ω) p) ^ 2 ∂P =
        σ ^ 2 * ((ProbabilityTheory.gramMatrix X)⁻¹ p p) := fun σ p ↦ by
    rw [hentry_d (fun _ ↦ σ) p, ← Finset.sum_mul, mul_comm, ← hAAT, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, sq]
  refine ⟨fun σ ↦ ?_, hconst_entry, fun d d_max hd p ↦ ?_⟩
  · simp_rw [hols_eq (fun _ ↦ σ)]
    rw [expected_sq_norm_linear_map_iid (A * Matrix.diagonal fun _ ↦ σ) ε hε_law hε_indep]
    have hdiag_const : A * Matrix.diagonal (fun _ : Fin N ↦ σ) = σ • A := by
      ext p j; simp [Matrix.mul_diagonal, mul_comm]
    rw [hdiag_const, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      hAAT, Matrix.trace_smul, smul_eq_mul]
  · rw [hentry_d d p]
    calc ∑ j : Fin N, A p j ^ 2 * d j ^ 2
        ≤ ∑ j : Fin N, A p j ^ 2 * d_max ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
      _ = d_max ^ 2 * ((ProbabilityTheory.gramMatrix X)⁻¹ p p) := by
          rw [← Finset.sum_mul, mul_comm, ← hAAT, Matrix.mul_apply]
          simp_rw [Matrix.transpose_apply, sq]

private theorem inv_gramMatrix_normDesignMat_eq {M N : ℕ} (hN : 0 < N) (μ ω : Fin M → ℝ)
    (T_s : ℝ) (ts : Fin N → ℝ)
    (hdet_Xn : IsUnit (ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)).det)
    (hdet_G : IsUnit (normGramMat μ ω T_s ts).det) :
    (ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts))⁻¹ =
      (N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hgram_eq : ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts) =
      (N : ℝ) • normGramMat μ ω T_s ts := by
    rw [normGramMat_def, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  let A := ProbabilityTheory.gramMatrix (normDesignMat μ ω T_s ts)
  have hmul : A * ((N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹) = 1 := by
    dsimp [A]
    rw [hgram_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hN_ne, one_smul,
      Matrix.mul_nonsing_inv _ hdet_G]
  calc A⁻¹ = A⁻¹ * (A * ((N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹)) := by rw [hmul, Matrix.mul_one]
    _ = (N : ℝ)⁻¹ • (normGramMat μ ω T_s ts)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_Xn, Matrix.one_mul]

/-- **Mode-Wise Monte Carlo OLS Root-Mean-Square Bound**: under uniform Gram conditioning, each
mode `k : Fin M` of the Gaussian Monte Carlo OLS error satisfies
$(\mathbb{E}[(\beta_\varepsilon(k, 0))^2 + (\beta_\varepsilon(k, 1))^2])^{1/2} \le
C_{\mathrm{mc}} d_{\max} N^{-1/2} e^{-\mu_k T_s}$. -/
theorem mc_ols_mode_rms_bound {M : ℕ} (μ ω : Fin M → ℝ) {L : ℝ} (hL : 0 < L)
    (hω : ∀ k, ω k ≠ 0) (hpair : ∀ k₁ k₂, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|)) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C_mc : ℝ, 0 < C_mc ∧
      ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ (T_s : ℝ) {Ω_prob : Type*} [MeasurableSpace Ω_prob]
        (P : Measure Ω_prob)
        (d : Fin N → ℝ) {d_max : ℝ}, (∀ j, |d j| ≤ d_max) →
        ∀ (ε : Fin N → Ω_prob → ℝ),
          (∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P) →
          ProbabilityTheory.iIndepFun ε P → ∀ (k : Fin M),
            let ts := equipartitionTime N T_s L
            let β_ε := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
              (mcNoiseVec d fun j ↦ ε j ω_p)
            (∫ ω_p, (β_ε ω_p (k, 0) ^ 2 + β_ε ω_p (k, 1) ^ 2) ∂P).sqrt ≤
              C_mc * d_max * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k * T_s) := by
  obtain ⟨c, hc_pos, N₀, hN₀_ge, hgram_bd⟩ :=
    exists_uniform_normGramMat_lower_bound μ ω hL hω hpair
  refine ⟨N₀, hN₀_ge, Real.sqrt (2 * c⁻¹), Real.sqrt_pos.mpr (by positivity),
    fun N hN T_s Ω_prob _ P d d_max hd ε hε_law hε_indep k ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) (le_trans hN₀_ge hN)
  have hd_nn : 0 ≤ d_max := (abs_nonneg (d ⟨0, hN_pos⟩)).trans (hd ⟨0, hN_pos⟩)
  obtain ⟨hlb, hdet_X⟩ := hgram_bd N hN T_s
  let ts := equipartitionTime N T_s L
  have hdet_Xn := (isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat μ ω T_s ts).mp hdet_X
  have hdet_G := isUnit_det_normGramMat_of_lower_bound hN_pos μ ω T_s ts hc_pos hlb
  have hG_symm : (normGramMat μ ω T_s ts)ᵀ = normGramMat μ ω T_s ts := by
    rw [normGramMat_def, Matrix.transpose_smul, ProbabilityTheory.gramMatrix_transpose]
  have hinv_eq := inv_gramMatrix_normDesignMat_eq hN_pos μ ω T_s ts hdet_Xn hdet_G
  have hcoord : ∀ s : Fin 2,
      Integrable (fun ω_p ↦ (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec d fun j ↦ ε j ω_p) (k, s)) ^ 2) P ∧
      ∫ ω_p, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec d fun j ↦ ε j ω_p) (k, s)) ^ 2 ∂P ≤
        d_max ^ 2 * c⁻¹ * (N : ℝ)⁻¹ * Real.exp (-μ k * T_s) ^ 2 := fun s ↦ by
    have hmem : ∀ j, MemLp (ε j) 2 P := fun j ↦ (hasLaw_gaussianReal_zero_one_moments (hε_law j)).1
    have hint_s :
        Integrable (fun ω_p ↦ (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec d fun j ↦ ε j ω_p) (k, s)) ^ 2) P := by
      let B := (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts))⁻¹ * (lsqDesignMat μ ω ts)ᵀ *
        Matrix.diagonal d
      have heq : ∀ ω_p, ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec d fun j ↦ ε j ω_p) (k, s) = ∑ j : Fin N, B (k, s) j * ε j ω_p := fun ω_p ↦ by
        rw [ProbabilityTheory.multipleOlsEstimate_def, mcNoiseVec_eq_diagonal_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [B, Matrix.mul_assoc, Matrix.mulVec, dotProduct]
      simp_rw [heq]
      exact (MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
        (hmem j).const_mul (B (k, s) j)).integrable_sq
    refine ⟨hint_s, ?_⟩
    have hscale : (fun ω_p ↦ (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec d fun j ↦ ε j ω_p) (k, s)) ^ 2) = fun ω_p ↦ Real.exp (-μ k * T_s) ^ 2 *
          (ProbabilityTheory.multipleOlsEstimate (normDesignMat μ ω T_s ts)
            (mcNoiseVec d fun j ↦ ε j ω_p) (k, s)) ^ 2 := by
      ext ω_p
      rw [multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul μ ω T_s ts hdet_X _ (k, s), mul_pow]
    rw [hscale, integral_const_mul]
    have htr := (expected_mc_ols_error_eq_trace (normDesignMat μ ω T_s ts) hdet_Xn ε
      hε_law hε_indep).2.2 d d_max hd (k, s)
    have hdiag_le := (inv_diag_bounds_of_symm_lower_bound hG_symm hdet_G hc_pos hlb (k, s)).2.1
    rw [hinv_eq, Matrix.smul_apply, smul_eq_mul] at htr
    have h1 : d_max ^ 2 * ((N : ℝ)⁻¹ * (normGramMat μ ω T_s ts)⁻¹ (k, s) (k, s)) ≤
        d_max ^ 2 * ((N : ℝ)⁻¹ * c⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdiag_le (inv_pos.mpr (Nat.cast_pos.mpr hN_pos)).le)
        (sq_nonneg _)
    calc Real.exp (-μ k * T_s) ^ 2 * _
        ≤ Real.exp (-μ k * T_s) ^ 2 * (d_max ^ 2 * ((N : ℝ)⁻¹ * c⁻¹)) :=
          mul_le_mul_of_nonneg_left (htr.trans h1) (sq_nonneg _)
      _ = d_max ^ 2 * c⁻¹ * (N : ℝ)⁻¹ * Real.exp (-μ k * T_s) ^ 2 := by ring
  intro ts' β_ε
  change (∫ ω_p, ((ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec d fun j ↦ ε j ω_p) (k, 0)) ^ 2 +
      (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec d fun j ↦ ε j ω_p) (k, 1)) ^ 2) ∂P).sqrt ≤ _
  rw [integral_add (hcoord 0).1 (hcoord 1).1]
  have hsum_le := (add_le_add (hcoord 0).2 (hcoord 1).2).trans_eq (show
      d_max ^ 2 * c⁻¹ * (N : ℝ)⁻¹ * Real.exp (-μ k * T_s) ^ 2 +
        d_max ^ 2 * c⁻¹ * (N : ℝ)⁻¹ * Real.exp (-μ k * T_s) ^ 2 =
      (Real.sqrt (2 * c⁻¹) * d_max * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k * T_s)) ^ 2 by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
    ring)
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq (by positivity))

end StochasticNoiseAndTrace

/-! ### Combined Asymptotic Error Bounds, Sharpness Counterexamples, and Intended-Domain Witness -/

section LemmaOneAndSharpness

private theorem expected_ols_entry_error_sq_eq {M N : ℕ} (μ ω : Fin M → ℝ) (ts : Fin N → ℝ)
    (hX : IsUnit (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts)).det)
    (β₀ : Fin M × Fin 2 → ℝ) (C₁ μ_hat ω_hat φ : ℝ)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob) [IsProbabilityMeasure P]
    (d : Fin N → ℝ) (ε : Fin N → Ω_prob → ℝ)
    (hε_law : ∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P)
    (p : Fin M × Fin 2) :
    let Y := fun ω_p ↦ lsqDesignMat μ ω ts *ᵥ β₀ + mcNoiseVec d (fun j ↦ ε j ω_p) +
      highModeVec C₁ μ_hat ω_hat φ ts
    let β := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
    let β_ε := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (mcNoiseVec d fun j ↦ ε j ω_p)
    let β_h := ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (highModeVec C₁ μ_hat ω_hat φ ts)
    Integrable (fun ω_p ↦ (β ω_p p - β₀ p) ^ 2) P ∧
      Integrable (fun ω_p ↦ β_ε ω_p p ^ 2) P ∧
      ∫ ω_p, (β ω_p p - β₀ p) ^ 2 ∂P = (∫ ω_p, β_ε ω_p p ^ 2 ∂P) + β_h p ^ 2 := by
  intro Y β β_ε β_h
  let Z := (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts))⁻¹ * (lsqDesignMat μ ω ts)ᵀ *
    Matrix.diagonal d
  have hβ_ε_lin : ∀ ω_p, β_ε ω_p p = (Z *ᵥ fun j ↦ ε j ω_p) p := fun ω_p ↦ by
    dsimp only [β_ε, Z]
    rw [ProbabilityTheory.multipleOlsEstimate_def, mcNoiseVec_eq_diagonal_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hmem_lin : MemLp (fun ω_p ↦ β_ε ω_p p) 2 P := by
    simp_rw [hβ_ε_lin, Matrix.mulVec, dotProduct]
    exact MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
      ((hasLaw_gaussianReal_zero_one_moments (hε_law j)).1).const_mul (Z p j)
  have hint_sq : Integrable (fun ω_p ↦ β_ε ω_p p ^ 2) P := hmem_lin.integrable_sq
  have hint_lin : Integrable (fun ω_p ↦ β_ε ω_p p) P := hmem_lin.integrable one_le_two
  have hmean0 : ∫ ω_p, β_ε ω_p p ∂P = 0 := by
    simp_rw [hβ_ε_lin]
    exact expected_linear_map_iid_eq_zero Z ε hε_law p
  have hdecomp : ∀ ω_p, β ω_p p - β₀ p = β_ε ω_p p + β_h p := fun ω_p ↦ by
    have := congrFun (lsq_error_decomposition μ ω ts hX β₀ d (fun j ↦ ε j ω_p) C₁ μ_hat ω_hat φ
      (Y := Y ω_p) rfl) p
    simpa only [Pi.sub_apply, Pi.add_apply] using this
  have hexp_sq : (fun ω_p ↦ (β ω_p p - β₀ p) ^ 2) =
      fun ω_p ↦ (β_ε ω_p p ^ 2 + (2 * β_h p) * β_ε ω_p p) + β_h p ^ 2 := by
    ext ω_p; rw [hdecomp ω_p]; ring
  have hint_mid : Integrable (fun ω_p ↦ β_ε ω_p p ^ 2 + (2 * β_h p) * β_ε ω_p p) P :=
    hint_sq.add (hint_lin.const_mul (2 * β_h p))
  have hint_tot : Integrable (fun ω_p ↦ (β ω_p p - β₀ p) ^ 2) P := by
    rw [hexp_sq]
    exact hint_mid.add (integrable_const _)
  refine ⟨hint_tot, hint_sq, ?_⟩
  rw [hexp_sq, integral_add hint_mid (integrable_const _),
    integral_add hint_sq (hint_lin.const_mul _), integral_const_mul, hmean0, mul_zero, add_zero,
    integral_const, probReal_univ, one_smul]

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : (Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  exact (le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)))

private theorem inv_natCast_le_inv_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ)⁻¹ ≤ (N : ℝ).sqrt⁻¹ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_pos : 0 < (N : ℝ).sqrt := Real.sqrt_pos.mpr (by linarith)
  have h1 : (1 : ℝ) ≤ (N : ℝ).sqrt := by simpa using Real.sqrt_le_sqrt hN1
  have hsqrt_le : (N : ℝ).sqrt ≤ (N : ℝ) := calc
    (N : ℝ).sqrt = 1 * (N : ℝ).sqrt := (one_mul _).symm
    _ ≤ (N : ℝ).sqrt * (N : ℝ).sqrt := mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    _ = (N : ℝ) := Real.mul_self_sqrt (by linarith)
  exact inv_anti₀ hsqrt_pos hsqrt_le

/-- **Leading-Mode Root-Mean-Square Error Bound**: under strictly ordered negative eigenvalues
`0 > μ₀ > ⋯ > μ_{M-1}`, nonzero frequencies `ω k ≠ 0`, a faster-decaying high-order mode
(`μ_hat < 0`, `|μ k| < |μ_hat|`, `|ω k| < |ω_hat|`), equipartition sampling on `[T_s, T_s + L]`
(`0 < L`, `0 ≤ T_s`), and independent standard normal Monte Carlo errors `ε`, the root-mean-square
estimation error of the leading eigenmode `(⟨0, hM⟩, 0), (⟨0, hM⟩, 1)` satisfies
$(\mathbb{E}[\|(\beta - \beta_0)_1\|^2])^{1/2} \le C_1 |\mu_1 + \hat\mu|^{-1}
e^{(\hat\mu - \mu_1) T_s} + C_2 N^{-1/2} e^{-\mu_1 T_s}$, with `C₁_bound` independent of
`μ_hat, ω_hat, N, T_s` and `C₂_bound` independent of `N, T_s`. -/
theorem lemma_one_first_mode_rms_bound {M : ℕ} (hM : 0 < M) {μ ω : Fin M → ℝ}
    (hμ_anti : StrictAnti μ) (hμ_neg0 : μ ⟨0, hM⟩ < 0) (hω : ∀ k, ω k ≠ 0)
    {L : ℝ} (hL : 0 < L) (C₁ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C₁_bound : ℝ, 0 < C₁_bound ∧
      ∀ {μ_hat ω_hat : ℝ}, μ_hat < 0 → (∀ k, |μ k| < |μ_hat|) → (∀ k, |ω k| < |ω_hat|) →
      ∀ (d_max : ℝ), ∃ C₂_bound : ℝ, 0 < C₂_bound ∧
        ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃T_s : ℝ⦄, 0 ≤ T_s →
        ∀ (φ : ℝ) (β₀ : Fin M × Fin 2 → ℝ) {Ω_prob : Type*} [MeasurableSpace Ω_prob]
          (P : Measure Ω_prob) [IsProbabilityMeasure P] (d : Fin N → ℝ),
          (∀ j, |d j| ≤ d_max) → ∀ (ε : Fin N → Ω_prob → ℝ),
            (∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P) →
            ProbabilityTheory.iIndepFun ε P →
            let ts := equipartitionTime N T_s L
            let Y := fun ω_p ↦ lsqDesignMat μ ω ts *ᵥ β₀ + mcNoiseVec d (fun j ↦ ε j ω_p) +
              highModeVec C₁ μ_hat ω_hat φ ts
            let β := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
            (∫ ω_p, ((β ω_p (⟨0, hM⟩, 0) - β₀ (⟨0, hM⟩, 0)) ^ 2 +
                (β ω_p (⟨0, hM⟩, 1) - β₀ (⟨0, hM⟩, 1)) ^ 2) ∂P).sqrt ≤
              C₁_bound * |μ ⟨0, hM⟩ + μ_hat|⁻¹ * Real.exp ((μ_hat - μ ⟨0, hM⟩) * T_s) +
                C₂_bound * (N : ℝ).sqrt⁻¹ * Real.exp (-μ ⟨0, hM⟩ * T_s) := by
  have hμ_le : ∀ k : Fin M, μ k ≤ μ ⟨0, hM⟩ := fun k ↦
    hμ_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have hμ_neg : ∀ k : Fin M, μ k < 0 := fun k ↦ (hμ_le k).trans_lt hμ_neg0
  have hpair : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|) :=
    fun k₁ k₂ hne heq ↦ hne (hμ_anti.injective (congrArg Prod.fst heq))
  obtain ⟨N₁, hN₁, C_int, C_disc, hC_int_pos, hC_disc_pos, hhigh⟩ :=
    highMode_ols_bound hM μ ω hL hμ_neg hμ_le hω hpair C₁
  obtain ⟨N₂, hN₂, C_mc, hC_mc_pos, hmc⟩ := mc_ols_mode_rms_bound μ ω hL hω hpair
  obtain ⟨c_u, _, N₃, hN₃, hgram_u⟩ := exists_uniform_normGramMat_lower_bound μ ω hL hω hpair
  refine ⟨max (max N₁ N₂) N₃, le_trans hN₃ (le_max_right _ _), C_int, hC_int_pos,
    fun {μ_hat ω_hat} hμ_hat_neg hμ_hat_gt hω_hat_gt d_max ↦ ?_⟩
  let C₂_bound := C_disc * (|μ_hat| + |ω_hat| + 1) + C_mc * (|d_max| + 1)
  have hC₂_pos : 0 < C₂_bound := by dsimp [C₂_bound]; positivity
  refine ⟨C₂_bound, hC₂_pos, fun N hN T_s hTs φ β₀ Ω_prob _ P _ d hd ε hε_law hε_indep ↦ ?_⟩
  have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hN
  have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hN
  have hN_3 : N₃ ≤ N := le_trans (le_max_right _ N₃) hN
  have hN_ge2 : 2 ≤ N := le_trans hN₃ hN_3
  let ts := equipartitionTime N T_s L
  have hdet_X := (hgram_u N hN_3 T_s).2
  have hd_abs : ∀ j, |d j| ≤ |d_max| + 1 := fun j ↦
    (hd j).trans ((le_abs_self d_max).trans (by linarith))
  have he0 := expected_ols_entry_error_sq_eq μ ω ts hdet_X β₀ C₁ μ_hat ω_hat φ P d ε hε_law
    (⟨0, hM⟩, 0)
  have he1 := expected_ols_entry_error_sq_eq μ ω ts hdet_X β₀ C₁ μ_hat ω_hat φ P d ε hε_law
    (⟨0, hM⟩, 1)
  intro ts' Y β
  let β_ε := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
    (mcNoiseVec d fun j ↦ ε j ω_p)
  let β_h := ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
    (highModeVec C₁ μ_hat ω_hat φ ts)
  have hpyth : ∫ ω_p, ((β ω_p (⟨0, hM⟩, 0) - β₀ (⟨0, hM⟩, 0)) ^ 2 +
      (β ω_p (⟨0, hM⟩, 1) - β₀ (⟨0, hM⟩, 1)) ^ 2) ∂P =
      (∫ ω_p, (β_ε ω_p (⟨0, hM⟩, 0) ^ 2 + β_ε ω_p (⟨0, hM⟩, 1) ^ 2) ∂P) +
        (β_h (⟨0, hM⟩, 0) ^ 2 + β_h (⟨0, hM⟩, 1) ^ 2) := by
    change ∫ ω_p, ((ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
          (⟨0, hM⟩, 0) - β₀ (⟨0, hM⟩, 0)) ^ 2 +
        (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
          (⟨0, hM⟩, 1) - β₀ (⟨0, hM⟩, 1)) ^ 2) ∂P = _
    rw [integral_add he0.1 he1.1, he0.2.2, he1.2.2, integral_add he0.2.1 he1.2.1]
    dsimp only [β_ε, β_h]; ring
  rw [hpyth]
  have hmc_nn : 0 ≤ ∫ ω_p, (β_ε ω_p (⟨0, hM⟩, 0) ^ 2 + β_ε ω_p (⟨0, hM⟩, 1) ^ 2) ∂P :=
    integral_nonneg fun _ ↦ by positivity
  have hh_nn : 0 ≤ β_h (⟨0, hM⟩, 0) ^ 2 + β_h (⟨0, hM⟩, 1) ^ 2 := by positivity
  have htri := sqrt_add_le_sqrt_add_sqrt hmc_nn hh_nn
  have hmc_bd := hmc hN_2 T_s P d hd_abs ε hε_law hε_indep ⟨0, hM⟩
  have hh_bd := hhigh hμ_hat_neg hμ_hat_gt hω_hat_gt φ hN_1 T_s ⟨0, hM⟩
  have hinv_N_le : (N : ℝ)⁻¹ ≤ (N : ℝ).sqrt⁻¹ := inv_natCast_le_inv_sqrt (by omega)
  have hexp_hat_le : Real.exp ((μ_hat - μ ⟨0, hM⟩) * T_s) ≤ Real.exp (-μ ⟨0, hM⟩ * T_s) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hμ_hat_neg.le]
  have hdisc_absorb : C_disc * (|μ_hat| + |ω_hat| + 1) / (N : ℝ) *
      Real.exp ((μ_hat - μ ⟨0, hM⟩) * T_s) ≤
      C_disc * (|μ_hat| + |ω_hat| + 1) * (N : ℝ).sqrt⁻¹ * Real.exp (-μ ⟨0, hM⟩ * T_s) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_N_le (by positivity)) hexp_hat_le
      (Real.exp_pos _).le (by positivity)
  calc _ ≤ (∫ ω_p, (β_ε ω_p (⟨0, hM⟩, 0) ^ 2 + β_ε ω_p (⟨0, hM⟩, 1) ^ 2) ∂P).sqrt +
          Real.sqrt (β_h (⟨0, hM⟩, 0) ^ 2 + β_h (⟨0, hM⟩, 1) ^ 2) := htri
    _ ≤ C_mc * (|d_max| + 1) * (N : ℝ).sqrt⁻¹ * Real.exp (-μ ⟨0, hM⟩ * T_s) +
          (C_int / |μ ⟨0, hM⟩ + μ_hat| + C_disc * (|μ_hat| + |ω_hat| + 1) / (N : ℝ)) *
            Real.exp ((μ_hat - μ ⟨0, hM⟩) * T_s) := add_le_add hmc_bd hh_bd
    _ ≤ C_int * |μ ⟨0, hM⟩ + μ_hat|⁻¹ * Real.exp ((μ_hat - μ ⟨0, hM⟩) * T_s) +
          C₂_bound * (N : ℝ).sqrt⁻¹ * Real.exp (-μ ⟨0, hM⟩ * T_s) := by
        dsimp [C₂_bound]; rw [div_eq_mul_inv]; linarith [hdisc_absorb]

/-- **Full `2M`-Vector Sharp Root-Mean-Square Error Bound**: for `0 ≤ T_s` and `0 < M`, the full
coefficient vector `β - β₀ : Fin M × Fin 2 → ℝ` satisfies the sharp multi-mode RMS bound governed
by the fastest-decaying included eigenvalue `μ ⟨M - 1, _⟩` (which coincides with `μ ⟨0, hM⟩` when
`M = 1`). -/
theorem lemma_one_full_vector_rms_bound {M : ℕ} (hM : 0 < M) {μ ω : Fin M → ℝ}
    (hμ_anti : StrictAnti μ) (hμ_neg0 : μ ⟨0, hM⟩ < 0) (hω : ∀ k, ω k ≠ 0)
    {L : ℝ} (hL : 0 < L) (C₁ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C₁_bound : ℝ, 0 < C₁_bound ∧
      ∀ {μ_hat ω_hat : ℝ}, μ_hat < 0 → (∀ k, |μ k| < |μ_hat|) → (∀ k, |ω k| < |ω_hat|) →
      ∀ (d_max : ℝ), ∃ C₂_bound : ℝ, 0 < C₂_bound ∧
        ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃T_s : ℝ⦄, 0 ≤ T_s →
        ∀ (φ : ℝ) (β₀ : Fin M × Fin 2 → ℝ) {Ω_prob : Type*} [MeasurableSpace Ω_prob]
          (P : Measure Ω_prob) [IsProbabilityMeasure P] (d : Fin N → ℝ),
          (∀ j, |d j| ≤ d_max) → ∀ (ε : Fin N → Ω_prob → ℝ),
            (∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P) →
            ProbabilityTheory.iIndepFun ε P →
            let ts := equipartitionTime N T_s L
            let Y := fun ω_p ↦ lsqDesignMat μ ω ts *ᵥ β₀ + mcNoiseVec d (fun j ↦ ε j ω_p) +
              highModeVec C₁ μ_hat ω_hat φ ts
            let β := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
            (∫ ω_p, ∑ p : Fin M × Fin 2, (β ω_p p - β₀ p) ^ 2 ∂P).sqrt ≤
              C₁_bound * |μ ⟨0, hM⟩ + μ_hat|⁻¹ *
                  Real.exp ((μ_hat - μ ⟨M - 1, by omega⟩) * T_s) +
                C₂_bound * (N : ℝ).sqrt⁻¹ * Real.exp (-μ ⟨M - 1, by omega⟩ * T_s) := by
  have hμ_le : ∀ k : Fin M, μ k ≤ μ ⟨0, hM⟩ := fun k ↦
    hμ_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  have hμ_neg : ∀ k : Fin M, μ k < 0 := fun k ↦ (hμ_le k).trans_lt hμ_neg0
  have hpair : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|) :=
    fun k₁ k₂ hne heq ↦ hne (hμ_anti.injective (congrArg Prod.fst heq))
  obtain ⟨N₁, hN₁, C_int, C_disc, hC_int_pos, hC_disc_pos, hhigh⟩ :=
    highMode_ols_bound hM μ ω hL hμ_neg hμ_le hω hpair C₁
  obtain ⟨N₂, hN₂, C_mc, hC_mc_pos, hmc⟩ := mc_ols_mode_rms_bound μ ω hL hω hpair
  obtain ⟨c_u, _, N₃, hN₃, hgram_u⟩ := exists_uniform_normGramMat_lower_bound μ ω hL hω hpair
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  refine ⟨max (max N₁ N₂) N₃, le_trans hN₃ (le_max_right _ _),
    Real.sqrt (M : ℝ) * C_int, mul_pos hsqrtM_pos hC_int_pos,
    fun {μ_hat ω_hat} hμ_hat_neg hμ_hat_gt hω_hat_gt d_max ↦ ?_⟩
  let C₂_mode := C_disc * (|μ_hat| + |ω_hat| + 1) + C_mc * (|d_max| + 1)
  refine ⟨Real.sqrt (M : ℝ) * C₂_mode, mul_pos hsqrtM_pos (by dsimp [C₂_mode]; positivity),
    fun N hN T_s hTs φ β₀ Ω_prob _ P _ d hd ε hε_law hε_indep ↦ ?_⟩
  have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hN
  have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hN
  have hN_3 : N₃ ≤ N := le_trans (le_max_right _ N₃) hN
  have hN_ge2 : 2 ≤ N := le_trans hN₃ hN_3
  let ts := equipartitionTime N T_s L
  have hdet_X := (hgram_u N hN_3 T_s).2
  have hd_abs : ∀ j, |d j| ≤ |d_max| + 1 := fun j ↦
    (hd j).trans ((le_abs_self d_max).trans (by linarith))
  have he_all : ∀ p : Fin M × Fin 2, _ := fun p ↦
    expected_ols_entry_error_sq_eq μ ω ts hdet_X β₀ C₁ μ_hat ω_hat φ P d ε hε_law p
  intro ts' Y β
  let k_last : Fin M := ⟨M - 1, by omega⟩
  let B_full : ℝ := C_int * |μ ⟨0, hM⟩ + μ_hat|⁻¹ * Real.exp ((μ_hat - μ k_last) * T_s) +
    C₂_mode * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k_last * T_s)
  have hB_full_nn : 0 ≤ B_full := by dsimp [B_full, C₂_mode]; positivity
  have hinv_N_le : (N : ℝ)⁻¹ ≤ (N : ℝ).sqrt⁻¹ := inv_natCast_le_inv_sqrt (by omega)
  have hmode_sq_le : ∀ k : Fin M,
      (∫ ω_p, (β ω_p (k, 0) - β₀ (k, 0)) ^ 2 ∂P) +
        (∫ ω_p, (β ω_p (k, 1) - β₀ (k, 1)) ^ 2 ∂P) ≤ B_full ^ 2 := fun k ↦ by
    have hk_le_last : k ≤ k_last := Fin.mk_le_mk.mpr (by omega)
    have hμ_last_le : μ k_last ≤ μ k := hμ_anti.antitone hk_le_last
    have hexp_mc : Real.exp (-μ k * T_s) ≤ Real.exp (-μ k_last * T_s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_h : Real.exp ((μ_hat - μ k) * T_s) ≤ Real.exp ((μ_hat - μ k_last) * T_s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_hat : Real.exp ((μ_hat - μ k_last) * T_s) ≤ Real.exp (-μ k_last * T_s) :=
      Real.exp_le_exp.mpr (by nlinarith [hμ_hat_neg.le])
    let β_ε := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (mcNoiseVec d fun j ↦ ε j ω_p)
    let β_h := ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
      (highModeVec C₁ μ_hat ω_hat φ ts)
    have hpyth_k : (∫ ω_p, (β ω_p (k, 0) - β₀ (k, 0)) ^ 2 ∂P) +
        (∫ ω_p, (β ω_p (k, 1) - β₀ (k, 1)) ^ 2 ∂P) =
        (∫ ω_p, (β_ε ω_p (k, 0) ^ 2 + β_ε ω_p (k, 1) ^ 2) ∂P) +
          (β_h (k, 0) ^ 2 + β_h (k, 1) ^ 2) := by
      change (∫ ω_p, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p) (k, 0) -
            β₀ (k, 0)) ^ 2 ∂P) +
          (∫ ω_p, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p) (k, 1) -
            β₀ (k, 1)) ^ 2 ∂P) = _
      rw [(he_all (k, 0)).2.2, (he_all (k, 1)).2.2,
        integral_add (he_all (k, 0)).2.1 (he_all (k, 1)).2.1]
      dsimp only [β_ε, β_h]; ring
    have hmc_nn : 0 ≤ ∫ ω_p, (β_ε ω_p (k, 0) ^ 2 + β_ε ω_p (k, 1) ^ 2) ∂P :=
      integral_nonneg fun _ ↦ by positivity
    have hh_nn : 0 ≤ β_h (k, 0) ^ 2 + β_h (k, 1) ^ 2 := by positivity
    have hsqrt_k : Real.sqrt ((∫ ω_p, (β ω_p (k, 0) - β₀ (k, 0)) ^ 2 ∂P) +
        (∫ ω_p, (β ω_p (k, 1) - β₀ (k, 1)) ^ 2 ∂P)) ≤ B_full := by
      rw [hpyth_k]
      have htri := sqrt_add_le_sqrt_add_sqrt hmc_nn hh_nn
      have hmc_k := (hmc hN_2 T_s P d hd_abs ε hε_law hε_indep k).trans
        (mul_le_mul_of_nonneg_left hexp_mc (by positivity))
      have hh_k := (hhigh hμ_hat_neg hμ_hat_gt hω_hat_gt φ hN_1 T_s k).trans
        (mul_le_mul_of_nonneg_left hexp_h (by positivity))
      have hdisc_k : C_disc * (|μ_hat| + |ω_hat| + 1) / (N : ℝ) *
          Real.exp ((μ_hat - μ k_last) * T_s) ≤
          C_disc * (|μ_hat| + |ω_hat| + 1) * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k_last * T_s) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_N_le (by positivity)) hexp_hat
          (Real.exp_pos _).le (by positivity)
      calc _ ≤ (∫ ω_p, (β_ε ω_p (k, 0) ^ 2 + β_ε ω_p (k, 1) ^ 2) ∂P).sqrt +
              Real.sqrt (β_h (k, 0) ^ 2 + β_h (k, 1) ^ 2) := htri
        _ ≤ C_mc * (|d_max| + 1) * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k_last * T_s) +
              (C_int / |μ ⟨0, hM⟩ + μ_hat| + C_disc * (|μ_hat| + |ω_hat| + 1) / (N : ℝ)) *
                Real.exp ((μ_hat - μ k_last) * T_s) := add_le_add hmc_k hh_k
        _ ≤ B_full := by dsimp [B_full, C₂_mode]; rw [div_eq_mul_inv]; linarith [hdisc_k]
    have hsum_nn : 0 ≤ (∫ ω_p, (β ω_p (k, 0) - β₀ (k, 0)) ^ 2 ∂P) +
        (∫ ω_p, (β ω_p (k, 1) - β₀ (k, 1)) ^ 2 ∂P) :=
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    calc _ = (Real.sqrt ((∫ ω_p, (β ω_p (k, 0) - β₀ (k, 0)) ^ 2 ∂P) +
              (∫ ω_p, (β ω_p (k, 1) - β₀ (k, 1)) ^ 2 ∂P))) ^ 2 := (Real.sq_sqrt hsum_nn).symm
      _ ≤ B_full ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_k 2
  have htot_le : (∫ ω_p, ∑ p : Fin M × Fin 2, (β ω_p p - β₀ p) ^ 2 ∂P) ≤
      (Real.sqrt (M : ℝ) * B_full) ^ 2 := by
    change (∫ ω_p, ∑ p : Fin M × Fin 2,
        (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p) p - β₀ p) ^ 2 ∂P) ≤ _
    rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ (he_all p).1, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    calc ∑ k : Fin M, ((∫ ω_p, _ ∂P) + (∫ ω_p, _ ∂P))
        ≤ ∑ _ : Fin M, B_full ^ 2 := Finset.sum_le_sum fun k _ ↦ hmode_sq_le k
      _ = (M : ℝ) * B_full ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (M : ℝ) * B_full) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc (∫ ω_p, ∑ p : Fin M × Fin 2, (β ω_p p - β₀ p) ^ 2 ∂P).sqrt
      ≤ Real.sqrt (M : ℝ) * B_full :=
        (Real.sqrt_le_sqrt htot_le).trans_eq (Real.sqrt_sq (by positivity))
    _ = (Real.sqrt (M : ℝ) * C_int) * |μ ⟨0, hM⟩ + μ_hat|⁻¹ *
          Real.exp ((μ_hat - μ k_last) * T_s) +
        (Real.sqrt (M : ℝ) * C₂_mode) * (N : ℝ).sqrt⁻¹ * Real.exp (-μ k_last * T_s) := by
        dsimp [B_full]; ring

/-- **Gaussian Unbounded Tail Witness**: on the canonical product space `Ω_prob = Fin 2 → ℝ` with
measure `Measure.pi (fun _ ↦ gaussianReal 0 1)` at `M = 1, N = 2, μ = ![-1], ω = ![1], T_s = 0,
L = 1`, for every threshold `B : ℝ` the event where the Monte Carlo OLS error norm exceeds `B` has
strictly positive probability (both in sup norm and in Euclidean `L²` norm). -/
theorem erratum_lemma_one_unbounded_pointwise (B : ℝ) :
    let μ : Fin 1 → ℝ := ![-1]
    let ω : Fin 1 → ℝ := ![1]
    let X := lsqDesignMat μ ω (equipartitionTime 2 0 1)
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
    0 < P {ω_p | B < ‖ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d ω_p)‖} ∧
      0 < P {ω_p | B <
        ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d ω_p))‖} := by
  intro μ ω X d P
  have hunit : IsUnit (ProbabilityTheory.gramMatrix X).det := lsqDesignMat_fin_one_two_witness.1
  let R : ℝ := max B 0 + 1
  let v : Fin 1 × Fin 2 → ℝ := Pi.single (0, 0) R
  let y₀ : Fin 2 → ℝ := X *ᵥ v
  have hmc_id : ∀ ω_p : Fin 2 → ℝ, mcNoiseVec d ω_p = ω_p := fun ω_p ↦ by ext j; simp [d]
  let f : (Fin 2 → ℝ) → ℝ := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate X ω_p (0, 0)
  have hf_cont : Continuous f := by
    simp only [f, ProbabilityTheory.multipleOlsEstimate_apply, Matrix.mulVec, dotProduct]
    fun_prop
  have hfy₀ : max B 0 < f y₀ := by
    dsimp only [f, y₀]
    rw [ProbabilityTheory.multipleOlsEstimate_mulVec hunit v]
    simp [v, R]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hf_cont) y₀ hfy₀
  let box : Set (Fin 2 → ℝ) := Set.univ.pi fun j ↦ Set.Ioo (y₀ j - δ / 2) (y₀ j + δ / 2)
  have hbox_sub_ball : box ⊆ Metric.ball y₀ δ := fun ω_p hω ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro j
    have hj := hω j (Set.mem_univ j)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hbox_pos : 0 < P box := by
    dsimp [P, box]
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro j _ h0
    have hvol_pos : 0 < MeasureTheory.volume (Set.Ioo (y₀ j - δ / 2) (y₀ j + δ / 2)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol_pos.ne' (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero h0)
  have hsub1 : box ⊆ {ω_p | B < ‖ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d ω_p)‖} :=
    fun ω_p hω ↦ by
      have hf_gt : max B 0 < f ω_p := hball (hbox_sub_ball hω)
      have hB_lt : B < |f ω_p| :=
        (le_max_left B 0).trans_lt (hf_gt.trans_le (le_abs_self (f ω_p)))
      rw [Set.mem_ofPred_eq, hmc_id]
      exact hB_lt.trans_le (norm_le_pi_norm (ProbabilityTheory.multipleOlsEstimate X ω_p) (0, 0))
  have hsub2 : box ⊆ {ω_p | B <
      ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X (mcNoiseVec d ω_p))‖} :=
    fun ω_p hω ↦ by
      have hf_gt : max B 0 < f ω_p := hball (hbox_sub_ball hω)
      have hB_lt : B < |f ω_p| :=
        (le_max_left B 0).trans_lt (hf_gt.trans_le (le_abs_self (f ω_p)))
      rw [Set.mem_ofPred_eq, hmc_id]
      have hle_l2 : |f ω_p| ≤ ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X ω_p)‖ := by
        have hsq :
            f ω_p ^ 2 ≤ ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate X ω_p)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [f, Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
            (f := fun p : Fin 1 × Fin 2 ↦ (ProbabilityTheory.multipleOlsEstimate X ω_p p) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ((0 : Fin 1), (0 : Fin 2)))
        simpa [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt hsq).trans_eq
          (Real.sqrt_sq (norm_nonneg _))
      exact hB_lt.trans_le hle_l2
  exact ⟨hbox_pos.trans_le (measure_mono hsub1), hbox_pos.trans_le (measure_mono hsub2)⟩

/-- **Multi-Mode Exponential Growth Witness (`M = 2`)**: for `μ = ![-1, -2]` and `ω = ![1, 2]` on
`L = 1` with unit noise `d = 1` and independent standard normal `ε`, the full-vector expected
squared Monte Carlo OLS error is bounded below by `N⁻¹ * e^{-2 μ₁ T_s} = N⁻¹ * e^{4 T_s}`, so its
RMS ratio against `N^{-1/2} * e^{-μ₀ T_s} = N^{-1/2} * e^{T_s}` diverges to `+∞` as `T_s → +∞`. -/
theorem erratum_lemma_one_multi_mode_exponent :
    let μ : Fin 2 → ℝ := ![-1, -2]
    let ω : Fin 2 → ℝ := ![1, 2]
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      ∀ {Ω_prob : Type*} [MeasurableSpace Ω_prob] (P : Measure Ω_prob)
        (ε : Fin N → Ω_prob → ℝ),
        (∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P) →
        ProbabilityTheory.iIndepFun ε P →
        (∀ T_s : ℝ,
          (N : ℝ)⁻¹ * Real.exp (-2 * μ 1 * T_s) ≤
            ∫ ω_p, ∑ p : Fin 2 × Fin 2,
              (ProbabilityTheory.multipleOlsEstimate
                (lsqDesignMat μ ω (equipartitionTime N T_s 1))
                (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P) ∧
        Tendsto (fun T_s : ℝ ↦
          (∫ ω_p, ∑ p : Fin 2 × Fin 2,
            (ProbabilityTheory.multipleOlsEstimate
              (lsqDesignMat μ ω (equipartitionTime N T_s 1))
              (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P).sqrt /
            ((N : ℝ).sqrt⁻¹ * Real.exp (-μ 0 * T_s))) atTop atTop := by
  intro μ ω
  have hω : ∀ k : Fin 2, ω k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hpair : ∀ k₁ k₂ : Fin 2, k₁ ≠ k₂ → (μ k₁, |ω k₁|) ≠ (μ k₂, |ω k₂|) := fun k₁ k₂ hne h ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> simp [μ, ω] at hne h
  obtain ⟨c, hc_pos, N₀, hN₀_ge, hgram_bd⟩ :=
    exists_uniform_normGramMat_lower_bound μ ω one_pos hω hpair
  refine ⟨N₀, hN₀_ge, fun N hN Ω_prob _ P ε hε_law hε_indep ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (by omega) (le_trans hN₀_ge hN)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hlb_var : ∀ T_s : ℝ,
      (N : ℝ)⁻¹ * Real.exp (-2 * μ 1 * T_s) ≤
        ∫ ω_p, ∑ p : Fin 2 × Fin 2,
          (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω (equipartitionTime N T_s 1))
            (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P := fun T_s ↦ by
    let ts := equipartitionTime N T_s 1
    obtain ⟨hlb, hdet_X⟩ := hgram_bd N hN T_s
    have hdet_Xn := (isUnit_det_gramMatrix_lsqDesignMat_iff_normDesignMat μ ω T_s ts).mp hdet_X
    have hdet_G := isUnit_det_normGramMat_of_lower_bound hN_pos μ ω T_s ts hc_pos hlb
    have hG_symm : (normGramMat μ ω T_s ts)ᵀ = normGramMat μ ω T_s ts := by
      rw [normGramMat_def, Matrix.transpose_smul, ProbabilityTheory.gramMatrix_transpose]
    have hinv_eq := inv_gramMatrix_normDesignMat_eq hN_pos μ ω T_s ts hdet_Xn hdet_G
    have hG_diag_le : normGramMat μ ω T_s ts (1, 0) (1, 0) ≤ 1 := by
      rw [normGramMat_apply]
      have hterm_le : ∀ j : Fin N,
          normDesignMat μ ω T_s ts j (1, 0) * normDesignMat μ ω T_s ts j (1, 0) ≤ 1 := fun j ↦ by
        rw [normDesignMat_apply_zero, ← sq, ← sq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hu_nn : 0 ≤ ts j - T_s := by
          dsimp [ts]; rw [equipartitionTime_apply, add_sub_cancel_left]; positivity
        have hexp_le : Real.exp (μ 1 * (ts j - T_s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num [μ]) hu_nn)
        have hprod_le : Real.exp (μ 1 * (ts j - T_s)) * |Real.cos (ω 1 * ts j)| ≤ 1 :=
          (mul_le_mul hexp_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by simp)
        simpa using pow_le_pow_left₀ (by positivity) hprod_le 2
      calc (N : ℝ)⁻¹ * ∑ j : Fin N, _
          ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (1 : ℝ) := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ ↦ hterm_le j) (by positivity)
        _ = 1 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hN_ne]
    have hinv_diag_ge : 1 ≤ (normGramMat μ ω T_s ts)⁻¹ (1, 0) (1, 0) := by
      obtain ⟨hpos, _, hschur⟩ := inv_diag_bounds_of_symm_lower_bound hG_symm hdet_G hc_pos hlb
        (1, 0)
      nlinarith
    have hmem : ∀ j, MemLp (ε j) 2 P := fun j ↦ (hasLaw_gaussianReal_zero_one_moments (hε_law j)).1
    have hint_p : ∀ p : Fin 2 × Fin 2, Integrable (fun ω_p ↦
        (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2) P := fun p ↦ by
      let B := (ProbabilityTheory.gramMatrix (lsqDesignMat μ ω ts))⁻¹ * (lsqDesignMat μ ω ts)ᵀ *
        Matrix.diagonal fun _ : Fin N ↦ (1 : ℝ)
      have heq : ∀ ω_p, ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p = ∑ j : Fin N, B p j * ε j ω_p := fun ω_p ↦ by
        rw [ProbabilityTheory.multipleOlsEstimate_def, mcNoiseVec_eq_diagonal_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [B, Matrix.mul_assoc, Matrix.mulVec, dotProduct]
      simp_rw [heq]
      exact (MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦
        (hmem j).const_mul (B p j)).integrable_sq
    have hsingle : ∫ ω_p, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) (1, 0)) ^ 2 ∂P ≤
        ∫ ω_p, ∑ p : Fin 2 × Fin 2, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P := by
      rw [MeasureTheory.integral_finsetSum _ fun p _ ↦ hint_p p]
      exact Finset.single_le_sum
        (f := fun p : Fin 2 × Fin 2 ↦ ∫ ω_p,
          (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
            (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2)))
    have h10_eq : ∫ ω_p, (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
        (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) (1, 0)) ^ 2 ∂P =
        Real.exp (-2 * μ 1 * T_s) * ((N : ℝ)⁻¹ * (normGramMat μ ω T_s ts)⁻¹ (1, 0) (1, 0)) := by
      have hscale : (fun ω_p ↦ (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts)
          (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) (1, 0)) ^ 2) =
          fun ω_p ↦ Real.exp (-2 * μ 1 * T_s) *
            (ProbabilityTheory.multipleOlsEstimate (normDesignMat μ ω T_s ts)
              (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) (1, 0)) ^ 2 := by
        ext ω_p
        rw [multipleOlsEstimate_lsqDesignMat_eq_exp_neg_mul μ ω T_s ts hdet_X _ (1, 0), mul_pow,
          ← Real.exp_nat_mul]
        congr 2; ring
      rw [hscale, integral_const_mul,
        (expected_mc_ols_error_eq_trace (normDesignMat μ ω T_s ts) hdet_Xn ε hε_law hε_indep).2.1
          1 (1, 0), one_pow, one_mul, hinv_eq, Matrix.smul_apply, smul_eq_mul]
    refine le_trans ?_ hsingle
    rw [h10_eq]
    nlinarith [mul_nonneg (inv_pos.mpr (Nat.cast_pos.mpr hN_pos)).le
      (Real.exp_pos (-2 * μ 1 * T_s)).le]
  refine ⟨hlb_var, ?_⟩
  refine Filter.tendsto_atTop_mono (fun T_s ↦ ?_) Real.tendsto_exp_atTop
  have hsqrt_pos : 0 < (N : ℝ).sqrt := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hden_pos : 0 < (N : ℝ).sqrt⁻¹ * Real.exp (-μ 0 * T_s) := by positivity
  have hnum_ge : (N : ℝ).sqrt⁻¹ * Real.exp (-μ 1 * T_s) ≤
      (∫ ω_p, ∑ p : Fin 2 × Fin 2,
        (ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω (equipartitionTime N T_s 1))
          (mcNoiseVec (fun _ ↦ 1) fun j ↦ ε j ω_p) p) ^ 2 ∂P).sqrt := by
    have hsq_eq : (N : ℝ)⁻¹ * Real.exp (-2 * μ 1 * T_s) =
        ((N : ℝ).sqrt⁻¹ * Real.exp (-μ 1 * T_s)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Real.exp_nat_mul]
      congr 2; ring
    exact
      (Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ).sqrt⁻¹ * Real.exp (-μ 1 * T_s))).symm.trans_le
        (Real.sqrt_le_sqrt (hsq_eq ▸ hlb_var T_s))
  calc Real.exp T_s
      = ((N : ℝ).sqrt⁻¹ * Real.exp (-μ 1 * T_s)) /
          ((N : ℝ).sqrt⁻¹ * Real.exp (-μ 0 * T_s)) := by
        rw [mul_div_mul_left _ _ (inv_ne_zero hsqrt_pos.ne'), ← Real.exp_sub]
        congr 1; simp [μ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-- **Intended-Domain Joint Satisfiability Witness (`M = 2`)**: exhibits concrete multi-mode
eigenvalues `μ = ![-1, -2]`, `ω = ![2, 4]`, high-order mode `μ_hat = -4, ω_hat = 6`, horizon
`L = 1`, and canonical product Gaussian space `Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)`
jointly satisfying every hypothesis of `lemma_one_first_mode_rms_bound`. -/
theorem lemma_one_intended_domain_witness :
    let μ : Fin 2 → ℝ := ![-1, -2]
    let ω : Fin 2 → ℝ := ![2, 4]
    let μ_hat : ℝ := -4
    let ω_hat : ℝ := 6
    StrictAnti μ ∧ μ 0 < 0 ∧ (∀ k, ω k ≠ 0) ∧ μ_hat < 0 ∧
      (∀ k, |μ k| < |μ_hat|) ∧ (∀ k, |ω k| < |ω_hat|) ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∃ C₁_bound C₂_bound : ℝ, 0 < C₁_bound ∧ 0 < C₂_bound ∧
        ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃T_s : ℝ⦄, 0 ≤ T_s →
          let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
          let ε : Fin N → (Fin N → ℝ) → ℝ := fun j ω_p ↦ ω_p j
          let ts := equipartitionTime N T_s 1
          let Y := fun ω_p ↦ lsqDesignMat μ ω ts *ᵥ (fun _ ↦ 1) +
            mcNoiseVec (fun _ ↦ 1) (fun j ↦ ε j ω_p) + highModeVec 1 μ_hat ω_hat 0 ts
          let β := fun ω_p ↦ ProbabilityTheory.multipleOlsEstimate (lsqDesignMat μ ω ts) (Y ω_p)
          (∀ j, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P) ∧
            ProbabilityTheory.iIndepFun ε P ∧
            (∫ ω_p, ((β ω_p (0, 0) - 1) ^ 2 + (β ω_p (0, 1) - 1) ^ 2) ∂P).sqrt ≤
              C₁_bound * |μ 0 + μ_hat|⁻¹ * Real.exp ((μ_hat - μ 0) * T_s) +
                C₂_bound * (N : ℝ).sqrt⁻¹ * Real.exp (-μ 0 * T_s) := by
  intro μ ω μ_hat ω_hat
  have hanti : StrictAnti μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have hneg0 : μ 0 < 0 := by norm_num [μ]
  have hω : ∀ k, ω k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hμ_hat_neg : μ_hat < 0 := by norm_num [μ_hat]
  have hμ_gt : ∀ k, |μ k| < |μ_hat| := fun k ↦ by fin_cases k <;> norm_num [μ, μ_hat]
  have hω_gt : ∀ k, |ω k| < |ω_hat| := fun k ↦ by fin_cases k <;> norm_num [ω, ω_hat]
  obtain ⟨N₀, hN₀, C₁_bound, hC₁, hrest⟩ :=
    lemma_one_first_mode_rms_bound (by omega : 0 < 2) hanti hneg0 hω one_pos 1
  obtain ⟨C₂_bound, hC₂, hbd⟩ := hrest hμ_hat_neg hμ_gt hω_gt 1
  refine ⟨hanti, hneg0, hω, hμ_hat_neg, hμ_gt, hω_gt, N₀, hN₀, C₁_bound, C₂_bound, hC₁, hC₂,
    fun N hN T_s hTs ↦ ?_⟩
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ ProbabilityTheory.gaussianReal 0 1
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let ε : Fin N → (Fin N → ℝ) → ℝ := fun j ω_p ↦ ω_p j
  have hlaw : ∀ j : Fin N, ProbabilityTheory.HasLaw (ε j) (ProbabilityTheory.gaussianReal 0 1) P :=
    fun j ↦ (MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ ProbabilityTheory.gaussianReal 0 1) j).hasLaw
  have hindep : ProbabilityTheory.iIndepFun ε P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin N ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  refine ⟨hlaw, hindep, ?_⟩
  exact hbd hN hTs 0 (fun _ ↦ 1) P (fun _ ↦ 1) (fun _ ↦ by norm_num) ε hlaw hindep

end LemmaOneAndSharpness

end Papers.arxiv_2508_20339
