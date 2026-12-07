module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Chenghong Bian, Haotian Wu, Deniz
   Gündüz, "Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent
   Surfaces", arXiv:2505.01170 (v2), https://arxiv.org/abs/2505.01170. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.TikhonovBall
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.TorusQuadraticMM
public import Papers.arxiv_2505_01170.ChannelModel
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Problem Formulation, Stochastic Noise Expectation, and Block Reductions

Formalization in Lean under standard Lean axioms of the over-the-air received signal model, complex
additive white Gaussian noise (AWGN) expectation identity, imitation error minimization problem
`(P1)`, and exact algebraic reductions to the three alternating optimization subproblems:

1. **Received signal and complex AWGN law**:
   - `airFCReceivedSignal`, `airFCReceivedSignal_def`, `airFCReceivedSignal_eq_agg`.
   - `complexAWGNMeasure`, `complexAWGNMeasure_def`, `isProbabilityMeasure_complexAWGNMeasure`.
   - `integral_mulVec_norm_sq_complexAWGN`, `airFC_mean_receivedSignal`,
     `airFC_expected_signal_error`.
2. **Imitation error minimization problem `(P1)`**:
   - `airFCObj`, `airFCObj_def`, `airFCObj_nonneg`, `airFCObj_eq_stochastic`.
   - `AirFCFeasible`, `airFCFeasible_def`, `airFCFeasible_iff`.
3. **Subproblem objective reductions**:
   - `precoderUpsilon`, `precoderUpsilon_def`, `airFCObj_eq_precoderObj`.
   - `combinerUpsilonBar`, `combinerUpsilonBar_def`, `airFCObj_eq_combinerObj`.
   - `risQuadMatrix`, `risQuadMatrix_def`, `risQuadMatrix_posSemidef`,
     `risLinearVec`, `risLinearVec_def`, `airFCObj_eq_risQuadObj`.

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section II.C, Eq. (6): `airFCReceivedSignal`, `airFCReceivedSignal_eq_agg`,
    `complexAWGNMeasure`, `integral_mulVec_norm_sq_complexAWGN`, `airFC_mean_receivedSignal`,
    `airFC_expected_signal_error`.
  - Section II.C, Eq. (7a)–(7c): `airFCObj`, `airFCObj_eq_stochastic`,
    `AirFCFeasible`.
  - Section III, Eq. (8)–(9), (17)–(24): `precoderUpsilon`, `airFCObj_eq_precoderObj`,
    `combinerUpsilonBar`, `airFCObj_eq_combinerObj`, `risQuadMatrix`, `risQuadMatrix_posSemidef`,
    `risLinearVec`, `airFCObj_eq_risQuadObj`.

## Formalization Notes

- Section III.3, Eq. (20) prints `H_1^H` and `H_2^H` in place of `\bar{H}^H` and `\hat{H}^H`,
  which is corrected in the immediately following Eq. (21)–(22) of the source paper and in
  `airFCObj_eq_risQuadObj`.
-/

public section

open Matrix MeasureTheory PaperLib ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_01170

section ReceivedSignalAndNoise

/-! ### 1. Received signal model and complex AWGN expectation -/

/-- Received signal $y = F_2(H(\theta) F_1 x + n) + b$ at the receiver for multi-RIS channel
`sys`, RIS phase configuration `θ`, precoder `F₁`, combiner `F₂`, bias `b`, input `x`, and
noise realization `n`. -/
@[expose] def airFCReceivedSignal {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (b x n : Fin N → ℂ) :
    Fin N → ℂ :=
  F₂ *ᵥ (sys.effectiveChannel θ *ᵥ (F₁ *ᵥ x) + n) + b

/-- Definitional equation for `airFCReceivedSignal`. -/
theorem airFCReceivedSignal_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (b x n : Fin N → ℂ) :
    airFCReceivedSignal sys θ F₁ F₂ b x n =
      F₂ *ᵥ (sys.effectiveChannel θ *ᵥ (F₁ *ᵥ x) + n) + b :=
  rfl

/-- Block-concatenated form of `airFCReceivedSignal`:
$y = F_2(\hat{H}\,\mathrm{diag}(\Theta)\,\bar{H} F_1 x + n) + b$. -/
theorem airFCReceivedSignal_eq_agg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (b x n : Fin N → ℂ) :
    airFCReceivedSignal sys θ F₁ F₂ b x n =
      F₂ *ᵥ ((sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel) *ᵥ (F₁ *ᵥ x) + n) + b := by
  rw [airFCReceivedSignal_def, effectiveChannel_eq_agg_mul]

/-- Entrywise expansion of `airFCReceivedSignal` separating the noiseless effective channel
output from the filtered noise `F₂ *ᵥ n`. -/
theorem airFCReceivedSignal_eq_add {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (b x n : Fin N → ℂ) :
    airFCReceivedSignal sys θ F₁ F₂ b x n =
      ((F₂ * sys.effectiveChannel θ * F₁) *ᵥ x + b) + F₂ *ᵥ n := by
  rw [airFCReceivedSignal_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    add_assoc, add_comm (F₂ *ᵥ n) b, ← add_assoc]

/-- Circularly symmetric complex additive white Gaussian noise distribution
$\mathcal{CN}(0, \sigma^2 I_N)$ on $\mathbb{C}^N$ with variance parameter `σSq = σ²`. -/
@[expose] noncomputable def complexAWGNMeasure (N : ℕ) (σSq : ℝ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure (0 : Fin N → ℂ) ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))

/-- Definitional equation for `complexAWGNMeasure`. -/
theorem complexAWGNMeasure_def (N : ℕ) (σSq : ℝ) :
    complexAWGNMeasure N σSq =
      properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
  rfl

/-- `complexAWGNMeasure N σSq` is a probability measure. -/
theorem isProbabilityMeasure_complexAWGNMeasure (N : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (complexAWGNMeasure N σSq) :=
  isProbabilityMeasure_properComplexGaussianMeasure _ _

private lemma posSemidef_awgn_cov (N : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by exact_mod_cast hσ)

private lemma posSemidef_mul_conjTranspose_self' {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℂ) : (A * Aᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private lemma map_mulVec_complexAWGNMeasure (N : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) :
    (complexAWGNMeasure N σSq).map (fun n : Fin N → ℂ => F₂ *ᵥ n) =
      properComplexGaussianMeasure 0 ((σSq : ℂ) • (F₂ * F₂ᴴ)) := by
  have hcov : F₂ * ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * F₂ᴴ =
      (σSq : ℂ) • (F₂ * F₂ᴴ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hmap := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ)
    (posSemidef_awgn_cov N hσ) F₂ 0
  rw [complexAWGNMeasure_def]
  simpa only [Matrix.mulVec_zero, add_zero, hcov] using hmap

private lemma continuous_mulVec_matrix {m n : Type*} [Fintype n] (A : Matrix m n ℂ) :
    Continuous (fun v : n → ℂ => A *ᵥ v) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun v : n → ℂ => ∑ j : n, A i j * v j)
  fun_prop

private lemma integrable_mulVec_coord {N : ℕ} (σSq : ℝ) (F₂ : Matrix (Fin N) (Fin N) ℂ)
    (i : Fin N) :
    Integrable (fun n : Fin N → ℂ => (F₂ *ᵥ n) i) (complexAWGNMeasure N σSq) := by
  have h1 : ∀ k : Fin N, Integrable (fun n : Fin N → ℂ => n k) (complexAWGNMeasure N σSq) :=
    fun k => (memLp_apply_properComplexGaussianMeasure 0 _ k 2 (by simp)).integrable (by norm_num)
  have heq : (fun n : Fin N → ℂ => (F₂ *ᵥ n) i) = fun n => ∑ j : Fin N, F₂ i j * n j := by
    ext n; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact integrable_finsetSum _ fun j _ => (h1 j).const_mul (F₂ i j)

private lemma integrable_mulVec_norm_sq_coord {N : ℕ} (σSq : ℝ)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    Integrable (fun n : Fin N → ℂ => ‖(F₂ *ᵥ n) i‖ ^ 2) (complexAWGNMeasure N σSq) := by
  have h1 : ∀ k : Fin N, MemLp (fun n : Fin N → ℂ => n k) 2 (complexAWGNMeasure N σSq) :=
    fun k => memLp_apply_properComplexGaussianMeasure 0 _ k 2 (by simp)
  have hlin : MemLp (fun n : Fin N → ℂ => (F₂ *ᵥ n) i) 2 (complexAWGNMeasure N σSq) := by
    have heq : (fun n : Fin N → ℂ => (F₂ *ᵥ n) i) =
        fun n => ∑ j : Fin N, F₂ i j • n j := by
      ext n; simp [Matrix.mulVec, dotProduct, smul_eq_mul]
    rw [heq]
    exact memLp_finsetSum _ fun j _ => (h1 j).const_smul (F₂ i j)
  have hprod := hlin.integrable_mul hlin.star
  have hnorm : (fun n : Fin N → ℂ => ‖(F₂ *ᵥ n) i‖ ^ 2) =
      fun n => RCLike.re ((F₂ *ᵥ n) i * star ((F₂ *ᵥ n) i)) := by
    ext n
    rw [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hnorm]
  exact hprod.re

private lemma integral_mulVec_coord_eq_zero {N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    (∫ n, (F₂ *ᵥ n) i ∂(complexAWGNMeasure N σSq)) = 0 := by
  have hcont : Continuous (fun n : Fin N → ℂ => F₂ *ᵥ n) := continuous_mulVec_matrix F₂
  have hint_map : AEStronglyMeasurable (fun z : Fin N → ℂ => z i)
      ((complexAWGNMeasure N σSq).map (fun n : Fin N → ℂ => F₂ *ᵥ n)) :=
    (continuous_apply i).measurable.aestronglyMeasurable
  have hpull := integral_map hcont.measurable.aemeasurable hint_map
  rw [map_mulVec_complexAWGNMeasure N hσ F₂] at hpull
  have hmean := integral_id_properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((σSq : ℂ) • (F₂ * F₂ᴴ))
  have hid : Integrable id (properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((σSq : ℂ) • (F₂ * F₂ᴴ))) :=
    (IsGaussian.memLp_id _ 1 (by simp)).integrable le_rfl
  have hproj := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℝ] ℂ) hid
  change (∫ z, z i ∂properComplexGaussianMeasure (0 : Fin N → ℂ)
      ((σSq : ℂ) • (F₂ * F₂ᴴ))) =
    (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℝ] ℂ)
      (∫ z, z ∂properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (F₂ * F₂ᴴ))) at hproj
  rw [hmean, map_zero] at hproj
  exact hpull.symm.trans hproj

/-- Second moment of a filtered circularly symmetric complex Gaussian vector:
$\mathbb{E}_{n \sim \mathcal{CN}(0, \sigma^2 I_N)}[\|F_2 n\|_2^2] = \sigma^2 \mathrm{tr}(F_2 F_2^H)
= \sigma^2 \|F_2\|_F^2$. -/
theorem integral_mulVec_norm_sq_complexAWGN {N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) :
    (∫ n, ∑ i : Fin N, ‖(F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq)) = σSq * ‖F₂‖ ^ 2 := by
  have hcont : Continuous (fun n : Fin N → ℂ => F₂ *ᵥ n) := continuous_mulVec_matrix F₂
  have hcoord : ∀ i : Fin N,
      (∫ n, ‖(F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq)) =
        σSq * RCLike.re ((F₂ * F₂ᴴ) i i) := by
    intro i
    have hmap := map_mulVec_complexAWGNMeasure N hσ F₂
    have hcov_psd : ((σSq : ℂ) • (F₂ * F₂ᴴ)).PosSemidef :=
      (posSemidef_mul_conjTranspose_self' F₂).smul (by exact_mod_cast hσ)
    have hint_map : AEStronglyMeasurable (fun z : Fin N → ℂ => ‖z i‖ ^ 2)
        ((complexAWGNMeasure N σSq).map (fun n : Fin N → ℂ => F₂ *ᵥ n)) :=
      ((continuous_apply i).norm.pow 2).measurable.aestronglyMeasurable
    have hpull := integral_map hcont.measurable.aemeasurable hint_map
    rw [hmap] at hpull
    have hmom := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin N → ℂ) hcov_psd i
    simp only [sub_zero, Pi.zero_apply] at hmom
    rw [← hpull, hmom]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, RCLike.re_to_complex]
  rw [integral_finsetSum _ fun i _ => integrable_mulVec_norm_sq_coord σSq F₂ i]
  simp_rw [hcoord, ← Finset.mul_sum]
  have htr : (∑ i : Fin N, RCLike.re ((F₂ * F₂ᴴ) i i)) = ‖F₂‖ ^ 2 := by
    have hfro : ((‖F₂‖ ^ 2 : ℝ) : ℂ) = (F₂ᴴ * F₂).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [Matrix.trace_mul_comm] at hfro
    have hre := congrArg RCLike.re hfro
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Matrix.trace, Matrix.diag,
      map_sum] at hre
    exact hre.symm
  rw [htr]

/-- Noise expectation of the Frobenius trace form:
$\mathbb{E}_n[\|F_2 n\|_2^2] = \sigma^2\,\mathrm{Re}(\mathrm{tr}(F_2 F_2^H))$. -/
theorem integral_mulVec_norm_sq_complexAWGN_eq_trace {N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) :
    (∫ n, ∑ i : Fin N, ‖(F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq)) =
      σSq * RCLike.re (F₂ * F₂ᴴ).trace := by
  rw [integral_mulVec_norm_sq_complexAWGN hσ F₂]
  have hfro : ((‖F₂‖ ^ 2 : ℝ) : ℂ) = (F₂ * F₂ᴴ).trace := by
    rw [← Matrix.trace_mul_comm F₂ᴴ F₂, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hre := congrArg RCLike.re hfro
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
  rw [hre, RCLike.re_to_complex]

/-- Expected coordinatewise output of `airFCReceivedSignal` equals the noiseless linear map
`(F₂ * H(θ) * F₁) *ᵥ x + b`. -/
theorem airFC_mean_receivedSignal {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) (b x : Fin N → ℂ)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (i : Fin N) :
    (∫ n, airFCReceivedSignal sys θ F₁ F₂ b x n i ∂(complexAWGNMeasure N σSq)) =
      ((F₂ * sys.effectiveChannel θ * F₁) *ᵥ x + b) i := by
  have hprob : IsProbabilityMeasure (complexAWGNMeasure N σSq) :=
    isProbabilityMeasure_complexAWGNMeasure N σSq
  have hfn : (fun n : Fin N → ℂ => airFCReceivedSignal sys θ F₁ F₂ b x n i) =
      fun n => ((F₂ * sys.effectiveChannel θ * F₁) *ᵥ x + b) i + (F₂ *ᵥ n) i := by
    ext n; rw [airFCReceivedSignal_eq_add]; rfl
  rw [hfn, integral_add (integrable_const _) (integrable_mulVec_coord σSq F₂ i),
    integral_const, probReal_univ, one_smul, integral_mulVec_coord_eq_zero hσ F₂ i, add_zero]

/-- Expected squared imitation error between the over-the-air output `airFCReceivedSignal` and
the digital FC layer `digitalFCLayer`:
$\mathbb{E}_n[\|y - (Wx + b)\|_2^2] = \|(F_2 H(\theta) F_1 - W) x\|_2^2 + \sigma^2 \|F_2\|_F^2$. -/
theorem airFC_expected_signal_error {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) (F₁ F₂ W : Matrix (Fin N) (Fin N) ℂ) (b x : Fin N → ℂ)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (∫ n, ∑ i : Fin N, ‖airFCReceivedSignal sys θ F₁ F₂ b x n i - digitalFCLayer W b x i‖ ^ 2
        ∂(complexAWGNMeasure N σSq)) =
      (∑ i : Fin N, ‖((F₂ * sys.effectiveChannel θ * F₁ - W) *ᵥ x) i‖ ^ 2) +
        σSq * ‖F₂‖ ^ 2 := by
  have hprob : IsProbabilityMeasure (complexAWGNMeasure N σSq) :=
    isProbabilityMeasure_complexAWGNMeasure N σSq
  let u : Fin N → ℂ := (F₂ * sys.effectiveChannel θ * F₁ - W) *ᵥ x
  have hdiff : ∀ n : Fin N → ℂ, ∀ i : Fin N,
      airFCReceivedSignal sys θ F₁ F₂ b x n i - digitalFCLayer W b x i =
        u i + (F₂ *ᵥ n) i := by
    intro n i
    rw [airFCReceivedSignal_eq_add, digitalFCLayer_def]
    simp only [u, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply]
    ring
  have hcoord_zero : ∀ i : Fin N,
      (∫ n, RCLike.re (star (u i) * (F₂ *ᵥ n) i) ∂(complexAWGNMeasure N σSq)) = 0 := by
    intro i
    have hprod_int : Integrable (fun n : Fin N → ℂ => star (u i) * (F₂ *ᵥ n) i)
        (complexAWGNMeasure N σSq) := (integrable_mulVec_coord σSq F₂ i).const_mul _
    rw [integral_re hprod_int, integral_const_mul, integral_mulVec_coord_eq_zero hσ F₂ i,
      mul_zero, map_zero]
  have hsq : ∀ i : Fin N,
      (fun n : Fin N → ℂ => ‖u i + (F₂ *ᵥ n) i‖ ^ 2) =
        fun n => ‖u i‖ ^ 2 + 2 * RCLike.re (star (u i) * (F₂ *ᵥ n) i) + ‖(F₂ *ᵥ n) i‖ ^ 2 := by
    intro i; ext n
    rw [norm_add_sq (𝕜 := ℂ), RCLike.inner_apply', RCLike.star_def]
  have hint_cross : ∀ i : Fin N,
      Integrable (fun n : Fin N → ℂ => 2 * RCLike.re (star (u i) * (F₂ *ᵥ n) i))
        (complexAWGNMeasure N σSq) :=
    fun i => ((integrable_mulVec_coord σSq F₂ i).const_mul _).re.const_mul 2
  have hint_const_add : ∀ i : Fin N,
      Integrable (fun n : Fin N → ℂ => ‖u i‖ ^ 2 + 2 * RCLike.re (star (u i) * (F₂ *ᵥ n) i))
        (complexAWGNMeasure N σSq) :=
    fun i => (integrable_const _).add (hint_cross i)
  have hint_sum : ∀ i : Fin N,
      Integrable (fun n : Fin N → ℂ => ‖u i + (F₂ *ᵥ n) i‖ ^ 2)
        (complexAWGNMeasure N σSq) := fun i => by
    rw [hsq i]
    exact (hint_const_add i).add (integrable_mulVec_norm_sq_coord σSq F₂ i)
  have hrewrite : (fun n : Fin N → ℂ =>
      ∑ i : Fin N, ‖airFCReceivedSignal sys θ F₁ F₂ b x n i - digitalFCLayer W b x i‖ ^ 2) =
      fun n => ∑ i : Fin N, ‖u i + (F₂ *ᵥ n) i‖ ^ 2 := by
    ext n; refine Finset.sum_congr rfl fun i _ => ?_; rw [hdiff n i]
  rw [hrewrite, integral_finsetSum _ fun i _ => hint_sum i]
  have hterm : ∀ i : Fin N,
      (∫ n, ‖u i + (F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq)) =
        ‖u i‖ ^ 2 + ∫ n, ‖(F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq) := by
    intro i; rw [hsq i]
    rw [integral_add (hint_const_add i) (integrable_mulVec_norm_sq_coord σSq F₂ i),
      integral_add (integrable_const (‖u i‖ ^ 2)) (hint_cross i),
      integral_const, probReal_univ, one_smul, integral_const_mul, hcoord_zero i,
      mul_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← integral_finsetSum _ fun i _ => integrable_mulVec_norm_sq_coord σSq F₂ i,
    integral_mulVec_norm_sq_complexAWGN hσ F₂]

end ReceivedSignalAndNoise

section ProblemP1

/-! ### 2. Imitation error minimization problem `(P1)` -/

/-- Objective function of problem `(P1)`:
$\|F_2 \hat{H} \Theta \bar{H} F_1 - W\|_F^2 + \sigma^2 \|F_2\|_F^2$. -/
@[expose] noncomputable def airFCObj {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : ℝ :=
  ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 + σSq * ‖F₂‖ ^ 2

/-- Definitional equation for `airFCObj`. -/
theorem airFCObj_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ =
      ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 + σSq * ‖F₂‖ ^ 2 :=
  rfl

/-- Nonnegativity of `airFCObj` when `0 ≤ σSq`. -/
theorem airFCObj_nonneg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    0 ≤ airFCObj sys W σSq F₁ F₂ θ := by
  rw [airFCObj_def]
  positivity

/-- Equivalence between `airFCObj` and the stochastic formulation with AWGN expectation
$\|F_2 \hat{H}\Theta\bar{H} F_1 - W\|_F^2 + \mathbb{E}_n[\|F_2 n\|_2^2]$. -/
theorem airFCObj_eq_stochastic {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) {σSq : ℝ} (hσ : 0 ≤ σSq) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ =
      ‖F₂ * sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel * F₁ - W‖ ^ 2 +
        ∫ n, ∑ i : Fin N, ‖(F₂ *ᵥ n) i‖ ^ 2 ∂(complexAWGNMeasure N σSq) := by
  rw [airFCObj_def, effectiveChannel_eq_agg_mul, integral_mulVec_norm_sq_complexAWGN hσ F₂]
  simp only [Matrix.mul_assoc]

/-- Feasibility predicate for problem `(P1)`: transmit power constraint $\|F_1\|_F^2 \le P_{\max}$
and unit-modulus RIS phase shifts $\|\theta_{i,k}\| = 1$. -/
@[expose] def AirFCFeasible {N L : ℕ} {m : Fin L → ℕ} (Pmax : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) : Prop :=
  ‖F₁‖ ^ 2 ≤ Pmax ∧ IsUnitModulusRIS θ

/-- Definitional equation for `AirFCFeasible`. -/
theorem airFCFeasible_def {N L : ℕ} {m : Fin L → ℕ} (Pmax : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    AirFCFeasible Pmax F₁ θ = (‖F₁‖ ^ 2 ≤ Pmax ∧ IsUnitModulusRIS θ) :=
  rfl

/-- Characterization of `AirFCFeasible`. -/
@[simp, grind =]
theorem airFCFeasible_iff {N L : ℕ} {m : Fin L → ℕ} (Pmax : ℝ) (F₁ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    AirFCFeasible Pmax F₁ θ ↔ ‖F₁‖ ^ 2 ≤ Pmax ∧ IsUnitModulusRIS θ :=
  Iff.rfl

end ProblemP1

section SubproblemReductions

/-! ### 3. Algebraic reductions to the three alternating subproblems -/

/-- Effective left channel matrix $\Upsilon = F_2 \hat{H} \Theta \bar{H}$ for the transmit
precoder subproblem. -/
@[expose] def precoderUpsilon {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  F₂ * sys.effectiveChannel θ

/-- Definitional equation for `precoderUpsilon`. -/
theorem precoderUpsilon_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderUpsilon sys F₂ θ = F₂ * sys.effectiveChannel θ :=
  rfl

/-- Block-concatenated form of `precoderUpsilon`. -/
theorem precoderUpsilon_eq_agg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₂ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    precoderUpsilon sys F₂ θ = F₂ * sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel := by
  rw [precoderUpsilon_def, effectiveChannel_eq_agg_mul]
  simp only [Matrix.mul_assoc]

/-- Reduction of `airFCObj` to the transmit precoder Frobenius least-squares objective plus the
$F_1$-independent noise term $\sigma^2 \|F_2\|_F^2$. -/
theorem airFCObj_eq_precoderObj {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ = ‖precoderUpsilon sys F₂ θ * F₁ - W‖ ^ 2 + σSq * ‖F₂‖ ^ 2 :=
  rfl

/-- Effective right channel matrix $\bar{\Upsilon} = \hat{H} \Theta \bar{H} F_1$ for the receive
combiner subproblem. -/
@[expose] def combinerUpsilonBar {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sys.effectiveChannel θ * F₁

/-- Definitional equation for `combinerUpsilonBar`. -/
theorem combinerUpsilonBar_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerUpsilonBar sys F₁ θ = sys.effectiveChannel θ * F₁ :=
  rfl

/-- Block-concatenated form of `combinerUpsilonBar`. -/
theorem combinerUpsilonBar_eq_agg {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ : Matrix (Fin N) (Fin N) ℂ) (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    combinerUpsilonBar sys F₁ θ =
      sys.aggRxChannel * risDiagMatrix θ * sys.aggTxChannel * F₁ := by
  rw [combinerUpsilonBar_def, effectiveChannel_eq_agg_mul]

/-- Reduction of `airFCObj` to `Optimization.frobeniusTikhonovRightObj` in the combiner $F_2$. -/
theorem airFCObj_eq_combinerObj {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ =
      Optimization.frobeniusTikhonovRightObj (combinerUpsilonBar sys F₁ θ) W σSq F₂ := by
  rw [airFCObj_def, Optimization.frobeniusTikhonovRightObj_def, combinerUpsilonBar_def,
    Matrix.mul_assoc]

/-- Quadratic Hadamard matrix $\Omega = (A^H A) \odot (B B^H)^T$ for the RIS phase-shift
subproblem, where $A = F_2 \hat{H}$ and $B = \bar{H} F_1$. -/
@[expose] def risQuadMatrix {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix ((i : Fin L) × Fin (m i)) ((i : Fin L) × Fin (m i)) ℂ :=
  ((F₂ * sys.aggRxChannel)ᴴ * (F₂ * sys.aggRxChannel)) ⊙
    ((sys.aggTxChannel * F₁) * (sys.aggTxChannel * F₁)ᴴ)ᵀ

/-- Definitional equation for `risQuadMatrix`. -/
theorem risQuadMatrix_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risQuadMatrix sys F₁ F₂ =
      ((F₂ * sys.aggRxChannel)ᴴ * (F₂ * sys.aggRxChannel)) ⊙
        ((sys.aggTxChannel * F₁) * (sys.aggTxChannel * F₁)ᴴ)ᵀ :=
  rfl

/-- `risQuadMatrix sys F₁ F₂` matches the expanded expression
$(F_2^H \hat{H}^H F_2 \hat{H}) \odot (\bar{H} F_1 F_1^H \bar{H}^H)^T$. -/
theorem risQuadMatrix_eq_expanded {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risQuadMatrix sys F₁ F₂ =
      (sys.aggRxChannelᴴ * F₂ᴴ * F₂ * sys.aggRxChannel) ⊙
        (sys.aggTxChannel * F₁ * F₁ᴴ * sys.aggTxChannelᴴ)ᵀ := by
  rw [risQuadMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `risQuadMatrix sys F₁ F₂` is Hermitian positive semidefinite. -/
theorem risQuadMatrix_posSemidef {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    (risQuadMatrix sys F₁ F₂).PosSemidef :=
  Optimization.posSemidef_hadamard_transpose
    (Matrix.posSemidef_conjTranspose_mul_self (F₂ * sys.aggRxChannel))
    (posSemidef_mul_conjTranspose_self' (sys.aggTxChannel * F₁))

/-- Linear coefficient vector $\varphi = \mathrm{diag}(\bar{H} F_1 W^H F_2 \hat{H})$ for the RIS
phase-shift subproblem. -/
@[expose] def risLinearVec {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) : ((i : Fin L) × Fin (m i)) → ℂ :=
  (sys.aggTxChannel * F₁ * Wᴴ * F₂ * sys.aggRxChannel).diag

/-- Definitional equation for `risLinearVec`. -/
theorem risLinearVec_def {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W F₁ F₂ : Matrix (Fin N) (Fin N) ℂ) :
    risLinearVec sys W F₁ F₂ =
      (sys.aggTxChannel * F₁ * Wᴴ * F₂ * sys.aggRxChannel).diag :=
  rfl

/-- Exact trace–Hadamard compression of `airFCObj` into `Optimization.unitTorusQuadObj` over the
flattened phase vector `flatPhase θ`. -/
theorem airFCObj_eq_risQuadObj {N L : ℕ} {m : Fin L → ℕ} (sys : MultiRISSystem N L m)
    (W : Matrix (Fin N) (Fin N) ℂ) (σSq : ℝ) (F₁ F₂ : Matrix (Fin N) (Fin N) ℂ)
    (θ : ∀ i : Fin L, Fin (m i) → ℂ) :
    airFCObj sys W σSq F₁ F₂ θ =
      Optimization.unitTorusQuadObj (risQuadMatrix sys F₁ F₂) (risLinearVec sys W F₁ F₂)
          (flatPhase θ) +
        ‖W‖ ^ 2 + σSq * ‖F₂‖ ^ 2 := by
  have hfro (M : Matrix (Fin N) (Fin N) ℂ) :
      ‖M‖ ^ 2 = RCLike.re ((Mᴴ * M).trace) := by
    have h : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
      rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have hre := congrArg RCLike.re h
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  have hcomp := Optimization.trace_frobenius_diagonal_compression
    (F₂ * sys.aggRxChannel) (sys.aggTxChannel * F₁) W (flatPhase θ)
  have hmat : (F₂ * sys.aggRxChannel) * Matrix.diagonal (flatPhase θ) *
      (sys.aggTxChannel * F₁) = F₂ * sys.effectiveChannel θ * F₁ := by
    rw [effectiveChannel_eq_agg_mul, ← risDiagMatrix_eq_diagonal_flatPhase]
    simp only [Matrix.mul_assoc]
  have hlin : (sys.aggTxChannel * F₁ * Wᴴ * (F₂ * sys.aggRxChannel)).diag =
      risLinearVec sys W F₁ F₂ := by
    rw [risLinearVec_def]; simp only [Matrix.mul_assoc]
  rw [airFCObj_def, hfro (F₂ * sys.effectiveChannel θ * F₁ - W), ← hmat, hcomp, hlin, ← hfro W,
    risQuadMatrix_def]

end SubproblemReductions

end Papers.arxiv_2505_01170
