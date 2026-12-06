module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05334.AsianOptionThreshold
public import Papers.arxiv_2503_05334.MedianQMC

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asian Option Weighted Sobolev Membership, $L^2$ Remark, and Median QMC Bounds

Parts 6--7 of Section 4.2 of Ye, Dick, and Wang (arXiv:2503.05334): `InOptionDerivRing` partial
derivative bounds, `WeightedSobolevSpace` membership of `preIntegratedOptionCDF` and
`preIntegratedOptionPut`, the `L^2([0, 1]^d)` remark, benchmark instantiations (`K, x ∈ {90, 110}`),
benchmark prime verification (`asianBenchmarkPrimes`), and `MedianQMC` bounds (`k = 11`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace Papers.arxiv_2503_05334

/-! ### Part 6: Global Derivative Bounds via `InOptionDerivRing` and Sobolev Membership -/

section SobolevMembership

private lemma contDiff_poly_eval (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ P.eval t) := by
  simp_rw [Polynomial.eval_eq_sum]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

private lemma iteratedDeriv_stdGaussianPDF_eq_poly :
    ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ t : ℝ,
      iteratedDeriv n (gaussianPDFReal 0 1) t = P.eval t * Real.exp (-t ^ 2 / 2)
  | 0 => ⟨Polynomial.C ((√(2 * Real.pi))⁻¹), fun t ↦ by
      rw [iteratedDeriv_zero, TauCeti.Probability.gaussianPDFReal_zero_one]; simp [neg_div]⟩
  | n + 1 => by
    obtain ⟨P, hP⟩ := iteratedDeriv_stdGaussianPDF_eq_poly n
    refine ⟨P.derivative - Polynomial.X * P, fun t ↦ ?_⟩
    rw [iteratedDeriv_succ, funext hP]
    have hin : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t := by
      simpa using (((hasDerivAt_id t).pow 2).neg.div_const 2).congr_deriv (by simp; ring)
    rw [((P.hasDerivAt t).fun_mul (by simpa [mul_comm] using hin.exp)).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]; ring

private lemma contDiff_iteratedDeriv_stdGaussianPDF (n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n (gaussianPDFReal 0 1)) := by
  obtain ⟨P, hP⟩ := iteratedDeriv_stdGaussianPDF_eq_poly n; rw [funext hP]
  exact (contDiff_poly_eval P).mul (by fun_prop)

private lemma abs_pow_mul_exp_neg_sq_half_le (k : ℕ) (t : ℝ) :
    |t| ^ k * Real.exp (-t ^ 2 / 2) ≤ max 1 (2 ^ k * (Nat.factorial k : ℝ)) := by
  by_cases ht : |t| ≤ 1
  · exact ((mul_le_mul (pow_le_one₀ (abs_nonneg t) ht)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
      (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)).trans (le_max_left _ _)
  · have hpow : |t| ^ k ≤ (t ^ 2) ^ k := by
      rw [← sq_abs t, ← pow_mul]; exact pow_le_pow_right₀ (not_le.mp ht).le (by omega)
    have hexp := Real.pow_div_factorial_le_exp (t ^ 2 / 2) (div_nonneg (sq_nonneg t) zero_le_two) k
    have h1 : (t ^ 2) ^ k ≤ 2 ^ k * (Nat.factorial k : ℝ) * Real.exp (t ^ 2 / 2) := by
      rw [div_pow] at hexp; have hpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hpos.le) h2k.le
      field_simp [h2k.ne', hpos.ne'] at h3 ⊢; linarith
    refine ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans ?_).trans
      (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring,
        Real.exp_zero, mul_one])

private lemma iteratedDeriv_stdGaussianPDF_bounded (n : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv n (gaussianPDFReal 0 1) t| ≤ M := by
  obtain ⟨P, hP⟩ := iteratedDeriv_stdGaussianPDF_eq_poly n
  refine ⟨∑ k ∈ P.support, |P.coeff k| * max 1 (2 ^ k * (Nat.factorial k : ℝ)), fun t ↦ ?_⟩
  rw [hP t, abs_mul, abs_of_pos (Real.exp_pos _), Polynomial.eval_eq_sum]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul, abs_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_half_le k t) (abs_nonneg _)

private lemma iteratedDeriv_auxPsi_succ {c : ℝ} (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) (auxPsi c) t =
      -c * iteratedDeriv n (auxPsi c) t + iteratedDeriv n (gaussianPDFReal 0 1) t := by
  rw [iteratedDeriv_succ', show deriv (auxPsi c) =
      fun s ↦ (-c) * auxPsi c s + gaussianPDFReal 0 1 s from
    funext fun s ↦ (hasDerivAt_auxPsi c s).deriv]
  change iteratedDeriv n ((fun s ↦ -c * auxPsi c s) + gaussianPDFReal 0 1) t = _
  rw [iteratedDeriv_add (((contDiff_const.mul (contDiff_auxPsi c)).of_le le_top).contDiffAt)
      ((contDiff_stdGaussianPDF.of_le le_top).contDiffAt),
    iteratedDeriv_const_mul_field (-c) (auxPsi c)]

private lemma contDiff_iteratedDeriv_auxPsi (c : ℝ) :
    ∀ n : ℕ, ContDiff ℝ ⊤ (iteratedDeriv n (auxPsi c))
  | 0 => by simpa only [iteratedDeriv_zero] using contDiff_auxPsi c
  | n + 1 => by
    rw [funext (iteratedDeriv_auxPsi_succ n)]
    exact (contDiff_const.mul (contDiff_iteratedDeriv_auxPsi c n)).add
      (contDiff_iteratedDeriv_stdGaussianPDF n)

private lemma iteratedDeriv_auxPsi_bounded {c : ℝ} (hc : 0 ≤ c) :
    ∀ n : ℕ, ∃ M : ℝ, ∀ t : ℝ, |iteratedDeriv n (auxPsi c) t| ≤ M
  | 0 => ⟨1, fun t ↦ by
      rw [iteratedDeriv_zero, abs_of_nonneg (auxPsi_nonneg c t)]; exact auxPsi_le_one hc t⟩
  | n + 1 => by
    obtain ⟨M₁, hM₁⟩ := iteratedDeriv_auxPsi_bounded hc n; obtain ⟨M₂, hM₂⟩ :=
      iteratedDeriv_stdGaussianPDF_bounded n
    refine ⟨|c| * M₁ + M₂, fun t ↦ ?_⟩
    rw [iteratedDeriv_auxPsi_succ n t, ← abs_neg c]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ t) (abs_nonneg _)) (hM₂ t))

private def dDeriv {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  fderiv ℝ f y (Pi.single j 1 : Fin d → ℝ)

private inductive InOptionDerivRing {d : ℕ} (S₀ R σ T K : ℝ) : ((Fin d → ℝ) → ℝ) → Prop where
  | const (r : ℝ) : InOptionDerivRing S₀ R σ T K (fun _ ↦ r)
  | weight (m : Fin (d + 1)) : InOptionDerivRing S₀ R σ T K (optionWeight S₀ R σ T K m)
  | invDenom : InOptionDerivRing S₀ R σ T K (fun y ↦ (∑ m : Fin (d + 1),
      optionStepCoeff d σ T m * optionWeight S₀ R σ T K m y)⁻¹)
  | cdfThreshold : InOptionDerivRing S₀ R σ T K
      (fun y ↦ cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T K y))
  | pdfDerivThreshold (n : ℕ) : InOptionDerivRing S₀ R σ T K
      (fun y ↦ iteratedDeriv n (gaussianPDFReal 0 1) (asianOptionThreshold S₀ R σ T K y))
  | auxPsiDerivThreshold (m : Fin (d + 1)) (n : ℕ) : InOptionDerivRing S₀ R σ T K
      (fun y ↦ iteratedDeriv n (auxPsi (optionStepCoeff d σ T m))
        (asianOptionThreshold S₀ R σ T K y))
  | add {f g : (Fin d → ℝ) → ℝ} : InOptionDerivRing S₀ R σ T K f →
      InOptionDerivRing S₀ R σ T K g → InOptionDerivRing S₀ R σ T K (fun y ↦ f y + g y)
  | mul {f g : (Fin d → ℝ) → ℝ} : InOptionDerivRing S₀ R σ T K f →
      InOptionDerivRing S₀ R σ T K g → InOptionDerivRing S₀ R σ T K (fun y ↦ f y * g y)

private lemma inOptionDerivRing_neg {d : ℕ} {S₀ R σ T K : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : InOptionDerivRing S₀ R σ T K f) : InOptionDerivRing S₀ R σ T K (fun y ↦ -f y) := by
  rw [show (fun y ↦ -f y) = fun y ↦ (-1 : ℝ) * f y from funext fun _ ↦ by ring]
  exact .mul (.const (-1)) hf

private lemma inOptionDerivRing_sub {d : ℕ} {S₀ R σ T K : ℝ} {f g : (Fin d → ℝ) → ℝ}
    (hf : InOptionDerivRing S₀ R σ T K f) (hg : InOptionDerivRing S₀ R σ T K g) :
    InOptionDerivRing S₀ R σ T K (fun y ↦ f y - g y) := by
  rw [show (fun y ↦ f y - g y) = fun y ↦ f y + (-g y) from funext fun _ ↦ by ring]
  exact .add hf (inOptionDerivRing_neg hg)

private lemma inOptionDerivRing_sum {d : ℕ} {S₀ R σ T K : ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (Fin d → ℝ) → ℝ} (hF : ∀ i ∈ s, InOptionDerivRing S₀ R σ T K (F i)) :
    InOptionDerivRing S₀ R σ T K (fun y ↦ ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using .const 0
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      .add (hF a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma optionDenom_pos {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) (y : Fin d → ℝ) :
    let cMin := Finset.univ.inf' Finset.univ_nonempty (optionStepCoeff d σ T)
    0 < cMin ∧
      cMin ≤ ∑ m : Fin (d + 1), optionStepCoeff d σ T m * optionWeight S₀ R σ T K m y := by
  let cMin := Finset.univ.inf' Finset.univ_nonempty (optionStepCoeff d σ T)
  refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ optionStepCoeff_pos hσ hT m, ?_⟩
  calc cMin = ∑ m : Fin (d + 1), cMin * optionWeight S₀ R σ T K m y := by
        rw [← Finset.mul_sum, sum_optionWeight_eq_one hS₀ hσ hT hK y, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ m)) (optionWeight_pos hS₀ hK m y).le

private lemma contDiff_inOptionDerivRing {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    {f : (Fin d → ℝ) → ℝ} (hf : InOptionDerivRing S₀ R σ T K f) : ContDiff ℝ ⊤ f := by
  have hξ := contDiff_asianOptionThreshold (d := d) (R := R) hS₀ hσ hT hK
  induction hf with
  | const _ => exact contDiff_const
  | weight m => exact contDiff_optionWeight hS₀ hσ hT hK m
  | invDenom =>
    refine (ContDiff.sum fun m _ ↦ contDiff_const.mul
      (contDiff_optionWeight hS₀ hσ hT hK m)).inv fun y ↦ ?_
    obtain ⟨hp, hl⟩ := optionDenom_pos (R := R) hS₀ hσ hT hK y; exact (hp.trans_le hl).ne'
  | cdfThreshold => exact contDiff_cdf_stdGaussian.comp hξ
  | pdfDerivThreshold n => exact (contDiff_iteratedDeriv_stdGaussianPDF n).comp hξ
  | auxPsiDerivThreshold m n => exact (contDiff_iteratedDeriv_auxPsi _ n).comp hξ
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

private lemma bounded_inOptionDerivRing {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    {f : (Fin d → ℝ) → ℝ} (hf : InOptionDerivRing S₀ R σ T K f) :
    ∃ M : ℝ, ∀ y : Fin d → ℝ, |f y| ≤ M := by
  induction hf with
  | const r => exact ⟨|r|, fun _ ↦ le_rfl⟩
  | weight m => exact ⟨1, fun y ↦
      (abs_of_pos (optionWeight_pos hS₀ hK m y)).trans_le (optionWeight_le_one hS₀ hσ hT hK m y)⟩
  | invDenom =>
    refine ⟨(Finset.univ.inf' Finset.univ_nonempty (optionStepCoeff d σ T))⁻¹, fun y ↦ ?_⟩
    obtain ⟨hp, hl⟩ := optionDenom_pos (R := R) hS₀ hσ hT hK y
    rw [abs_of_pos (inv_pos.mpr (hp.trans_le hl))]; exact inv_anti₀ hp hl
  | cdfThreshold => exact ⟨1, fun y ↦ (abs_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)⟩
  | pdfDerivThreshold n =>
    obtain ⟨M, hM⟩ := iteratedDeriv_stdGaussianPDF_bounded n; exact ⟨M, fun _ ↦ hM _⟩
  | auxPsiDerivThreshold m n =>
    obtain ⟨M, hM⟩ := iteratedDeriv_auxPsi_bounded (optionStepCoeff_pos hσ hT m).le n
    exact ⟨M, fun _ ↦ hM _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁; obtain ⟨M₂, hM₂⟩ := ih₂
    exact ⟨M₁ + M₂, fun y ↦ (abs_add_le _ _).trans (add_le_add (hM₁ y) (hM₂ y))⟩
  | @mul f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨M₁, hM₁⟩ := ih₁; obtain ⟨M₂, hM₂⟩ := ih₂
    exact ⟨M₁ * M₂, fun y ↦ by
      rw [abs_mul]; exact mul_le_mul (hM₁ y) (hM₂ y) (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0))⟩

private lemma sum_pcaMatrix_add_single {d : ℕ} (T : ℝ) (m : Fin (d + 1)) (j : Fin d)
    (y : Fin d → ℝ) (t : ℝ) :
    (∑ i : Fin d, pcaMatrix d T m i.succ * (y + t • (Pi.single j 1 : Fin d → ℝ)) i) =
      (∑ i : Fin d, pcaMatrix d T m i.succ * y i) + t * pcaMatrix d T m j.succ := by
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1; simp [Pi.single_apply, mul_comm]

private lemma hasDerivAt_single_cd {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (j : Fin d) (y : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (y + t • (Pi.single j 1 : Fin d → ℝ))) (dDeriv j f y) (0 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (Pi.single j 1 : Fin d → ℝ))
      (Pi.single j 1 : Fin d → ℝ) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)).const_add y
  have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • (Pi.single j 1 : Fin d → ℝ)) := by
    simpa only [zero_smul, add_zero] using (hf.differentiable (by simp) y).hasFDerivAt
  exact hfd.comp_hasDerivAt (0 : ℝ) hline

private lemma dDeriv_eq_deriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f)
    (j : Fin d) (y : Fin d → ℝ) :
    dDeriv j f y = deriv (fun t : ℝ ↦ f (y + t • (Pi.single j 1 : Fin d → ℝ))) (0 : ℝ) :=
  (hasDerivAt_single_cd hf j y).deriv.symm

private lemma hasDerivAt_stepPrice_single {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    (m : Fin (d + 1)) (j : Fin d) (y : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ ↦ asianOptionStepPrice S₀ R σ T m
        (asianOptionThreshold S₀ R σ T K (y + t • (Pi.single j 1 : Fin d → ℝ)))
        (y + t • (Pi.single j 1 : Fin d → ℝ)))
      ((optionStepCoeff d σ T m * dDeriv j (asianOptionThreshold S₀ R σ T K) y +
        σ * pcaMatrix d T m j.succ) *
        asianOptionStepPrice S₀ R σ T m (asianOptionThreshold S₀ R σ T K y) y) (0 : ℝ) := by
  have hξ := contDiff_asianOptionThreshold (d := d) (R := R) hS₀ hσ hT hK
  have hexp_arg : HasDerivAt (fun t : ℝ ↦
      (R - σ ^ 2 / 2) * ((m : ℝ) + 1) * T / ((d : ℝ) + 1) +
        σ * (pcaMatrix d T m 0 *
            asianOptionThreshold S₀ R σ T K (y + t • (Pi.single j 1 : Fin d → ℝ)) +
          ∑ i : Fin d, pcaMatrix d T m i.succ * (y + t • (Pi.single j 1 : Fin d → ℝ)) i))
      (optionStepCoeff d σ T m * dDeriv j (asianOptionThreshold S₀ R σ T K) y +
        σ * pcaMatrix d T m j.succ) (0 : ℝ) := by
    simp_rw [sum_pcaMatrix_add_single]
    have h1 := (hasDerivAt_single_cd hξ j y).const_mul (pcaMatrix d T m 0)
    have h2 : HasDerivAt (fun t : ℝ ↦
        (∑ i : Fin d, pcaMatrix d T m i.succ * y i) + t * pcaMatrix d T m j.succ)
        (pcaMatrix d T m j.succ) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (pcaMatrix d T m j.succ)).const_add
        (∑ i : Fin d, pcaMatrix d T m i.succ * y i)
    exact (((h1.add h2).const_mul σ).const_add _).congr_deriv (by rw [optionStepCoeff_def]; ring)
  simp_rw [asianOptionStepPrice_def]
  exact (hexp_arg.exp.const_mul S₀).congr_deriv (by simp only [zero_smul, add_zero]; ring)

private lemma dDeriv_comp_threshold {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    {g g' : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (hg' : ∀ t, HasDerivAt g (g' t) t) (j : Fin d) :
    dDeriv j (fun z ↦ g (asianOptionThreshold S₀ R σ T K z)) = fun y ↦
      g' (asianOptionThreshold S₀ R σ T K y) * dDeriv j (asianOptionThreshold S₀ R σ T K) y := by
  ext y
  have hξ := contDiff_asianOptionThreshold (d := d) (R := R) hS₀ hσ hT hK
  rw [dDeriv_eq_deriv (f := fun z ↦ g (asianOptionThreshold S₀ R σ T K z)) (hg.comp hξ) j y]
  change deriv (g ∘ fun t : ℝ ↦
      asianOptionThreshold S₀ R σ T K (y + t • (Pi.single j 1 : Fin d → ℝ))) (0 : ℝ) = _
  simpa using ((hg' _).comp (0 : ℝ) (hasDerivAt_single_cd hξ j y)).deriv

private lemma dDeriv_threshold {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) (j : Fin d) :
    dDeriv j (asianOptionThreshold S₀ R σ T K) = fun y ↦
      -((∑ m : Fin (d + 1), optionStepCoeff d σ T m * optionWeight S₀ R σ T K m y)⁻¹) *
        ∑ m : Fin (d + 1), (σ * pcaMatrix d T m j.succ) * optionWeight S₀ R σ T K m y := by
  ext y
  let ξ := asianOptionThreshold (d := d) S₀ R σ T K
  let c := optionStepCoeff d σ T
  let b (m : Fin (d + 1)) := σ * pcaMatrix d T m j.succ
  let ξ' := dDeriv j ξ y
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    hasDerivAt_stepPrice_single (R := R) hS₀ hσ hT hK m j y
  have havg : HasDerivAt (fun t : ℝ ↦ asianOptionAvgPrice S₀ R σ T
        (ξ (y + t • Pi.single j 1)) (y + t • Pi.single j 1))
      (((d : ℝ) + 1)⁻¹ * ∑ m : Fin (d + 1),
        (c m * ξ' + b m) * asianOptionStepPrice S₀ R σ T m (ξ y) y) (0 : ℝ) := by
    simpa [asianOptionAvgPrice_eq_mean_stepPrice, Finset.mul_sum] using
      hsum.const_mul (((d : ℝ) + 1)⁻¹)
  rw [show (fun t : ℝ ↦ asianOptionAvgPrice S₀ R σ T
      (ξ (y + t • Pi.single j 1)) (y + t • Pi.single j 1)) = fun _ ↦ K from
    funext fun _ ↦ asianOptionAvgPrice_threshold hS₀ hσ hT hK _] at havg
  have hzero := congrArg (· / K) (havg.unique (hasDerivAt_const (0 : ℝ) K))
  rw [zero_div, Finset.mul_sum, Finset.sum_div] at hzero
  have hsum_zero : ∑ m : Fin (d + 1), (c m * ξ' + b m) * optionWeight S₀ R σ T K m y = 0 := by
    rw [← hzero]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [optionWeight_def, ξ]; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1, hK.ne']
  have hsplit : (∑ m : Fin (d + 1), c m * optionWeight S₀ R σ T K m y) * ξ' +
      ∑ m : Fin (d + 1), b m * optionWeight S₀ R σ T K m y = 0 := by
    rw [← hsum_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  obtain ⟨hp, hl⟩ := optionDenom_pos (R := R) hS₀ hσ hT hK y
  change ξ' = _; rw [← inv_mul_cancel_left₀ (hp.trans_le hl).ne' ξ',
    eq_neg_of_add_eq_zero_left hsplit]; ring

private lemma inOptionDerivRing_dDeriv {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    {f : (Fin d → ℝ) → ℝ} (hf : InOptionDerivRing S₀ R σ T K f) (j : Fin d) :
    InOptionDerivRing S₀ R σ T K (dDeriv j f) := by
  have hξ'_mem : InOptionDerivRing S₀ R σ T K (dDeriv j (asianOptionThreshold S₀ R σ T K)) := by
    rw [dDeriv_threshold hS₀ hσ hT hK j]
    exact .mul (inOptionDerivRing_neg .invDenom)
      (inOptionDerivRing_sum _ fun m _ ↦ .mul (.const _) (.weight m))
  have hw_deriv (m : Fin (d + 1)) : dDeriv j (optionWeight S₀ R σ T K m) = fun y ↦
      optionWeight S₀ R σ T K m y * (optionStepCoeff d σ T m *
        dDeriv j (asianOptionThreshold S₀ R σ T K) y + σ * pcaMatrix d T m j.succ) := by
    ext y; rw [dDeriv_eq_deriv (contDiff_optionWeight hS₀ hσ hT hK m) j y]
    simp_rw [optionWeight_def]
    exact ((hasDerivAt_stepPrice_single (R := R) hS₀ hσ hT hK m j y).div_const
      (((d : ℝ) + 1) * K) |>.congr_deriv (by ring)).deriv
  induction hf with
  | const r =>
    rw [show dDeriv j (fun _ : Fin d → ℝ ↦ r) = fun _ ↦ 0 from funext fun _ ↦ by simp [dDeriv]]
    exact .const 0
  | weight m => rw [hw_deriv m]; exact .mul (.weight m) (.add (.mul (.const _) hξ'_mem) (.const _))
  | invDenom =>
    let D : (Fin d → ℝ) → ℝ := fun y ↦
      ∑ m : Fin (d + 1), optionStepCoeff d σ T m * optionWeight S₀ R σ T K m y
    have hD_cd : ContDiff ℝ ⊤ D :=
      ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_optionWeight hS₀ hσ hT hK m)
    have hD_ne (y : Fin d → ℝ) : D y ≠ 0 := by
      obtain ⟨hp, hl⟩ := optionDenom_pos (R := R) hS₀ hσ hT hK y; exact (hp.trans_le hl).ne'
    have heq : dDeriv j (fun z ↦ (D z)⁻¹) = fun y ↦ -((D y)⁻¹ * (D y)⁻¹) *
        ∑ m : Fin (d + 1), optionStepCoeff d σ T m * dDeriv j (optionWeight S₀ R σ T K m) y := by
      ext y; rw [dDeriv_eq_deriv (f := fun z ↦ (D z)⁻¹) (hD_cd.inv hD_ne) j y]
      have hsum_deriv : HasDerivAt (fun t : ℝ ↦ D (y + t • (Pi.single j 1 : Fin d → ℝ)))
          (∑ m : Fin (d + 1), optionStepCoeff d σ T m *
            dDeriv j (optionWeight S₀ R σ T K m) y) (0 : ℝ) :=
        HasDerivAt.fun_sum fun m _ ↦
          (hasDerivAt_single_cd (contDiff_optionWeight hS₀ hσ hT hK m) j y).const_mul _
      rw [(hsum_deriv.fun_inv (by simpa only [zero_smul, add_zero] using hD_ne y)).deriv]
      simp only [zero_smul, add_zero, neg_div]; ring
    rw [heq]; refine .mul (inOptionDerivRing_neg (.mul .invDenom .invDenom))
      (inOptionDerivRing_sum _ fun m _ ↦ .mul (.const _) ?_)
    rw [hw_deriv m]; exact .mul (.weight m) (.add (.mul (.const _) hξ'_mem) (.const _))
  | cdfThreshold =>
    rw [dDeriv_comp_threshold hS₀ hσ hT hK contDiff_cdf_stdGaussian
      (fun t ↦ by simpa [iteratedDeriv_zero] using
        TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t) j]
    exact .mul (.pdfDerivThreshold 0) hξ'_mem
  | pdfDerivThreshold n =>
    rw [dDeriv_comp_threshold hS₀ hσ hT hK (contDiff_iteratedDeriv_stdGaussianPDF n)
      (g' := iteratedDeriv (n + 1) (gaussianPDFReal 0 1)) (fun t ↦ by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_stdGaussianPDF n).differentiable (by simp) t).hasDerivAt) j]
    exact .mul (.pdfDerivThreshold (n + 1)) hξ'_mem
  | auxPsiDerivThreshold m n =>
    rw [dDeriv_comp_threshold hS₀ hσ hT hK (contDiff_iteratedDeriv_auxPsi _ n)
      (g' := iteratedDeriv (n + 1) (auxPsi (optionStepCoeff d σ T m))) (fun t ↦ by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_auxPsi _ n).differentiable (by simp) t).hasDerivAt) j]
    exact .mul (.auxPsiDerivThreshold m (n + 1)) hξ'_mem
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hc₁ := contDiff_inOptionDerivRing hS₀ hσ hT hK hf₁
    have hc₂ := contDiff_inOptionDerivRing hS₀ hσ hT hK hf₂
    rw [show dDeriv j (fun z ↦ f₁ z + f₂ z) = fun y ↦ dDeriv j f₁ y + dDeriv j f₂ y from
      funext fun y ↦ by rw [dDeriv_eq_deriv (hc₁.add hc₂) j y]; exact
        ((hasDerivAt_single_cd hc₁ j y).fun_add (hasDerivAt_single_cd hc₂ j y)).deriv]
    exact .add ih₁ ih₂
  | @mul f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have hc₁ := contDiff_inOptionDerivRing hS₀ hσ hT hK hf₁
    have hc₂ := contDiff_inOptionDerivRing hS₀ hσ hT hK hf₂
    rw [show dDeriv j (fun z ↦ f₁ z * f₂ z) = fun y ↦ dDeriv j f₁ y * f₂ y + f₁ y * dDeriv j f₂ y
      from funext fun y ↦ by rw [dDeriv_eq_deriv (hc₁.mul hc₂) j y]; simpa using
        ((hasDerivAt_single_cd hc₁ j y).fun_mul (hasDerivAt_single_cd hc₂ j y)).deriv]
    exact .add (.mul ih₁ hf₂) (.mul hf₁ ih₂)

private def applyCoordDerivs {d : ℕ} :
    ∀ {s : ℕ}, Finset (Fin s) → (Fin s → Fin d) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, _, _, g => g
  | s + 1, u, ι, g =>
    let u' := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let g' := applyCoordDerivs u' (fun i ↦ ι i.succ) g
    if (0 : Fin (s + 1)) ∈ u then dDeriv (ι 0) g' else g'

private lemma applyCoordDerivs_mem {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    ∀ {s : ℕ} (u : Finset (Fin s)) (ι : Fin s → Fin d) {g : (Fin d → ℝ) → ℝ},
      InOptionDerivRing S₀ R σ T K g → InOptionDerivRing S₀ R σ T K (applyCoordDerivs u ι g)
  | 0, _, _, _, hg => hg
  | s + 1, u, ι, _, hg => by
    dsimp only [applyCoordDerivs]
    have hg' := applyCoordDerivs_mem hS₀ hσ hT hK
      (u.preimage Fin.succ (Fin.succ_injective s).injOn) (fun i ↦ ι i.succ) hg
    split_ifs; exacts [inOptionDerivRing_dDeriv hS₀ hσ hT hK hg' (ι 0), hg']

private lemma mixedPartialDeriv_comp_sum_single {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    ∀ {s : ℕ} (u : Finset (Fin s)) (ι : Fin s → Fin d) {g : (Fin d → ℝ) → ℝ},
      InOptionDerivRing S₀ R σ T K g → ∀ (x₀ : Fin d → ℝ) (z : Fin s → ℝ),
        QMC.mixedPartialDeriv (mixedSubsetIndicator u)
            (fun w : Fin s → ℝ ↦ g (x₀ + ∑ i : Fin s, w i • (Pi.single (ι i) 1 : Fin d → ℝ))) z =
          applyCoordDerivs u ι g (x₀ + ∑ i : Fin s, z i • (Pi.single (ι i) 1 : Fin d → ℝ))
  | 0, _, _, _, _, x₀, z => by simp [QMC.mixedPartialDeriv, applyCoordDerivs]
  | s + 1, u, ι, g, hg, x₀, z => by
    let u' := u.preimage Fin.succ (Fin.succ_injective s).injOn
    let g' := applyCoordDerivs u' (fun i ↦ ι i.succ) g
    let v0 : Fin d → ℝ := Pi.single (ι 0) 1
    let vs (i : Fin s) : Fin d → ℝ := Pi.single (ι i.succ) 1
    have hg'_cd := contDiff_inOptionDerivRing hS₀ hσ hT hK
      (applyCoordDerivs_mem hS₀ hσ hT hK u' (fun i ↦ ι i.succ) hg)
    have htail : Fin.tail (mixedSubsetIndicator u) = mixedSubsetIndicator u' := by
      ext j; simp [Fin.tail, u']
    have hinner : (fun t : ℝ ↦ QMC.mixedPartialDeriv (Fin.tail (mixedSubsetIndicator u))
        (fun z' ↦ g (x₀ + ∑ i : Fin (s + 1), (Fin.cons t z' : Fin (s + 1) → ℝ) i •
          (Pi.single (ι i) 1 : Fin d → ℝ))) (Fin.tail z)) =
        fun t : ℝ ↦ g' ((x₀ + ∑ i : Fin s, (Fin.tail z) i • vs i) + t • v0) := by
      ext t; rw [htail]
      rw [show (fun z' : Fin s → ℝ ↦ g (x₀ + ∑ i : Fin (s + 1),
          (Fin.cons t z' : Fin (s + 1) → ℝ) i • (Pi.single (ι i) 1 : Fin d → ℝ))) =
          fun z' : Fin s → ℝ ↦ g ((x₀ + t • v0) + ∑ i : Fin s, z' i • vs i) from
        funext fun z' ↦ congrArg g (by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; abel)]
      rw [mixedPartialDeriv_comp_sum_single hS₀ hσ hT hK u' (fun i ↦ ι i.succ) hg]; congr 1; abel
    rw [QMC.mixedPartialDeriv_succ, hinner]
    have hcomb : (x₀ + ∑ i : Fin s, (Fin.tail z) i • vs i) + (z 0) • v0 =
        x₀ + ∑ i : Fin (s + 1), z i • (Pi.single (ι i) 1 : Fin d → ℝ) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.tail]; abel
    dsimp only [applyCoordDerivs]
    by_cases h0 : (0 : Fin (s + 1)) ∈ u
    · rw [show mixedSubsetIndicator u 0 = 1 by simp [h0], iteratedDeriv_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      have hline : HasDerivAt (fun t : ℝ ↦
          (x₀ + ∑ i : Fin s, (Fin.tail z) i • vs i) + t • v0) v0 (z 0) := by
        simpa using ((hasDerivAt_id (z 0)).smul_const v0).const_add
          (x₀ + ∑ i : Fin s, (Fin.tail z) i • vs i)
      have hcomp := (hg'_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (z 0) hline
      change deriv (g' ∘ fun t : ℝ ↦
        (x₀ + ∑ i : Fin s, (Fin.tail z) i • vs i) + t • v0) (z 0) = _
      rw [hcomp.deriv, hcomb]; rfl
    · rw [show mixedSubsetIndicator u 0 = 0 by simp [h0], iteratedDeriv_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hcomb]

private lemma exists_asianSobolev_of_inOptionDerivRing {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) {f : (Fin d → ℝ) → ℝ}
    (hf : InOptionDerivRing S₀ R σ T K f) (hf_cd : ContDiff ℝ ⊤ f) :
    let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
    let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
    let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := d) σ T)
        (asianOptionGamma σ T), (∀ y, F y = f y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity
        (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T) f := by
  have hbd (u : Finset (Fin d)) : ∃ M : ℝ, ∀ y : Fin d → ℝ,
      |QMC.mixedPartialDeriv (mixedSubsetIndicator u) f y| ≤ M := by
    obtain ⟨M, hM⟩ := bounded_inOptionDerivRing hS₀ hσ hT hK
      (applyCoordDerivs_mem hS₀ hσ hT hK u id hf)
    refine ⟨M, fun y ↦ ?_⟩
    have hsum_id (w : Fin d → ℝ) :
        (0 : Fin d → ℝ) + ∑ i : Fin d, w i • (Pi.single i 1 : Fin d → ℝ) = w := by
      rw [zero_add]; ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hderiv := mixedPartialDeriv_comp_sum_single hS₀ hσ hT hK u id hf 0 y
    simp only [id_eq] at hderiv
    rw [show (fun w : Fin d → ℝ ↦ f ((0 : Fin d → ℝ) + ∑ i : Fin d,
        w i • (Pi.single i 1 : Fin d → ℝ))) = f from funext fun w ↦ congrArg f (hsum_id w),
      hsum_id] at hderiv
    rw [hderiv]; exact hM y
  choose B hB using hbd
  let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
  exact exists_weightedSobolevSpace_of_bounded_mixedDeriv
    (c := fun _ ↦ √(asianOptionLambda₀ d σ T)) (α := fun _ ↦ asianOptionLambda₀ d σ T)
    (fun _ ↦ Real.sqrt_pos.mpr (asianOptionLambda₀_pos hσ hT))
    (fun _ ↦ asianOptionLambda₀_pos hσ hT) (asianOptionGamma σ T)
    (ContDiff.isMixedSmoothReal hf_cd) B hB

/-- Membership of the pre-integrated average-price CDF `P₀ g = Φ(ξ(x, ỹ))` in the Gilbert--Kuo--
Sloan--Srikumar weighted unanchored Sobolev space. -/
theorem preIntegratedOptionCDF_mem_weightedSobolevSpace {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) :
    let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
    let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
    let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := d) σ T)
        (asianOptionGamma σ T), (∀ y, F y = preIntegratedOptionCDF S₀ R σ T x y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity
        (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T)
        (preIntegratedOptionCDF (d := d) S₀ R σ T x) :=
  exists_asianSobolev_of_inOptionDerivRing hS₀ hσ hT hx (by
    rw [funext (preIntegratedOptionCDF_apply (d := d) S₀ R σ T x)]; exact .cdfThreshold)
    (contDiff_preIntegratedOptionCDF hS₀ hσ hT hx)

/-- Membership of the pre-integrated arithmetic Asian put option integrand in the Gilbert--Kuo--
Sloan--Srikumar weighted unanchored Sobolev space. -/
theorem preIntegratedOptionPut_mem_weightedSobolevSpace {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
    let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
    let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := d) σ T)
        (asianOptionGamma σ T), (∀ y, F y = preIntegratedOptionPut S₀ R σ T K y) ∧
      ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity
        (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T)
        (preIntegratedOptionPut (d := d) S₀ R σ T K) :=
  exists_asianSobolev_of_inOptionDerivRing hS₀ hσ hT hK (by
    rw [show preIntegratedOptionPut (d := d) S₀ R σ T K = fun y ↦ Real.exp (-R * T) * K *
        (cdf (gaussianReal 0 1) (asianOptionThreshold S₀ R σ T K y) -
          ∑ m : Fin (d + 1), optionWeight S₀ R σ T K m y *
            iteratedDeriv 0 (auxPsi (optionStepCoeff d σ T m))
              (asianOptionThreshold S₀ R σ T K y)) from funext fun y ↦ by
      simpa only [iteratedDeriv_zero] using preIntegratedOptionPut_eq_closedForm hK y]
    exact .mul (.const _) (inOptionDerivRing_sub .cdfThreshold
      (inOptionDerivRing_sum _ fun m _ ↦ .mul (.weight m) (.auxPsiDerivThreshold m 0))))
    (contDiff_preIntegratedOptionPut hS₀ hσ hT hK)

end SobolevMembership

/-! ### Part 7: $L^2([0, 1]^d)$ Transport, Benchmarks, and `MedianQMC` Convergence (`k = 11`) -/

section BenchmarkInstantiation

private lemma memLp_two_comp_invTransform_of_mem {d : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {g : (Fin d → ℝ) → ℝ}
    (hmem : let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
      let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
      let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
      ∃ F : WeightedSobolevSpace stdGaussianDensity
          (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T),
        (∀ ytilde : Fin d → ℝ, F ytilde = g ytilde) ∧
        ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity
          (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T) g) :
    MemLp (fun x ↦ g (invTransform stdGaussianDensity x))
      2 ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) := by
  let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
  let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
  let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
  obtain ⟨F, hF_eq, _⟩ := hmem
  rw [show (fun x ↦ g (invTransform stdGaussianDensity x)) =
      fun x ↦ F (invTransform stdGaussianDensity x) from funext fun x ↦ (hF_eq _).symm]
  exact (memLp_two_weightedSobolevSpace F).comp_measurePreserving
    (measurePreserving_invTransform d stdGaussianDensity)

/-- Section 4.2 remark: `P₀ g ∘ Φ⁻¹ ∈ L^2([0, 1]^d)` for `preIntegratedOptionPut`. -/
theorem preIntegratedOptionPut_comp_invTransform_memLp_two {d : ℕ} {S₀ R σ T K : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K) :
    MemLp (fun x ↦ preIntegratedOptionPut (d := d) S₀ R σ T K (invTransform stdGaussianDensity x))
      2 ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) :=
  memLp_two_comp_invTransform_of_mem hσ hT
    (preIntegratedOptionPut_mem_weightedSobolevSpace hS₀ hσ hT hK)

/-- Section 4.2 remark: `P₀ g ∘ Φ⁻¹ ∈ L^2([0, 1]^d)` for `preIntegratedOptionCDF`. -/
theorem preIntegratedOptionCDF_comp_invTransform_memLp_two {d : ℕ} {S₀ R σ T x : ℝ}
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x) :
    MemLp (fun u ↦ preIntegratedOptionCDF (d := d) S₀ R σ T x (invTransform stdGaussianDensity u))
      2 ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) :=
  memLp_two_comp_invTransform_of_mem hσ hT
    (preIntegratedOptionCDF_mem_weightedSobolevSpace hS₀ hσ hT hx)

/-- Parameterized benchmark membership and payoff expectation identity for
`preIntegratedOptionPut` (`d = 15, S₀ = 100, R = 0.1, σ = 0.2, T = 1`, any `K > 0`). -/
theorem asianPut_benchmark_of_strike {K : ℝ} (hK : 0 < K) :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionPut 100 0.1 0.2 1 K y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) = Real.exp (-0.1 * 1) *
        ∫ y : Fin 16 → ℝ, max (K - asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y)) 0
          ∂(prodDensityMeasure 16 stdGaussianDensity) := by
  obtain ⟨F, hF_eq, _⟩ := preIntegratedOptionPut_mem_weightedSobolevSpace (d := 15) (S₀ := 100)
    (R := 0.1) (σ := 0.2) (T := 1) (K := K) (by norm_num) (by norm_num) (by norm_num) hK
  exact ⟨F, hF_eq, by rw [integral_congr_ae (ae_of_all _ hF_eq)]; exact
    (integral_asianPutPayoff_eq_preIntegrated (d := 15) (S₀ := 100) (R := 0.1) (σ := 0.2)
      (T := 1) (K := K) (by norm_num) (by norm_num) (by norm_num) hK).symm⟩

/-- Benchmark membership of `preIntegratedOptionPut` at `K = 110`. -/
theorem asianPut_benchmark_mem_weightedSobolevSpace :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionPut 100 0.1 0.2 1 110 y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) = Real.exp (-0.1 * 1) *
        ∫ y : Fin 16 → ℝ, max (110 - asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y)) 0
          ∂(prodDensityMeasure 16 stdGaussianDensity) :=
  asianPut_benchmark_of_strike (K := 110) (by norm_num)

/-- Benchmark membership of `preIntegratedOptionPut` at `K = 90`. -/
theorem asianPut_benchmark_K90_mem_weightedSobolevSpace :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionPut 100 0.1 0.2 1 90 y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) = Real.exp (-0.1 * 1) *
        ∫ y : Fin 16 → ℝ, max (90 - asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y)) 0
          ∂(prodDensityMeasure 16 stdGaussianDensity) :=
  asianPut_benchmark_of_strike (K := 90) (by norm_num)

/-- Parameterized benchmark membership and probability identity for `preIntegratedOptionCDF`
(`d = 15, S₀ = 100, R = 0.1, σ = 0.2, T = 1`, any `x > 0`). -/
theorem asianCDF_benchmark_of_thresh {x : ℝ} (hx : 0 < x) :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionCDF 100 0.1 0.2 1 x y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) =
        (prodDensityMeasure 16 stdGaussianDensity).real {y : Fin 16 → ℝ |
          asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y) ≤ x} := by
  obtain ⟨F, hF_eq, _⟩ := preIntegratedOptionCDF_mem_weightedSobolevSpace (d := 15) (S₀ := 100)
    (R := 0.1) (σ := 0.2) (T := 1) (x := x) (by norm_num) (by norm_num) (by norm_num) hx
  exact ⟨F, hF_eq, by rw [integral_congr_ae (ae_of_all _ hF_eq)]; exact
    (prob_asianAvgPrice_le_eq_preIntegrated (d := 15) (S₀ := 100) (R := 0.1) (σ := 0.2)
      (T := 1) (x := x) (by norm_num) (by norm_num) (by norm_num) hx).symm⟩

/-- Benchmark membership of `preIntegratedOptionCDF` at `x = 110`. -/
theorem asianCDF_benchmark_mem_weightedSobolevSpace :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionCDF 100 0.1 0.2 1 110 y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) =
        (prodDensityMeasure 16 stdGaussianDensity).real {y : Fin 16 → ℝ |
          asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y) ≤ 110} :=
  asianCDF_benchmark_of_thresh (x := 110) (by norm_num)

/-- Benchmark membership of `preIntegratedOptionCDF` at `x = 90`. -/
theorem asianCDF_benchmark_x90_mem_weightedSobolevSpace :
    let _ := @isPositiveWeight_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @isPositiveWeights_asianOptionGamma 15 0.2 1 (by norm_num) (by norm_num)
    let _ := @strongerCondition_asianOptionWeight 15 0.2 1 (by norm_num) (by norm_num)
    ∃ F : WeightedSobolevSpace stdGaussianDensity (asianOptionWeight (d := 15) 0.2 1)
        (asianOptionGamma 0.2 1), (∀ y, F y = preIntegratedOptionCDF 100 0.1 0.2 1 90 y) ∧
      ∫ y : Fin 15 → ℝ, F y ∂(prodDensityMeasure 15 stdGaussianDensity) =
        (prodDensityMeasure 16 stdGaussianDensity).real {y : Fin 16 → ℝ |
          asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y) ≤ 90} :=
  asianCDF_benchmark_of_thresh (x := 90) (by norm_num)

/-- The 12 benchmark prime sample sizes `N` from Section 4.2 of Ye, Dick, and Wang. -/
@[nolint defsWithUnderscore]
def asianBenchmarkPrimes : List ℕ :=
  [17, 31, 67, 127, 257, 521, 1021, 2053, 4099, 8191, 16381, 32771]

/-- Definitional equation for `asianBenchmarkPrimes`. -/
lemma asianBenchmarkPrimes_def : asianBenchmarkPrimes =
    [17, 31, 67, 127, 257, 521, 1021, 2053, 4099, 8191, 16381, 32771] := by rfl

/-- Every benchmark sample size `N ∈ asianBenchmarkPrimes` is prime. -/
theorem prime_of_mem_asianBenchmarkPrimes : ∀ N ∈ asianBenchmarkPrimes, Nat.Prime N := by
  intro N hN
  simp only [asianBenchmarkPrimes_def, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma gaussianExpFourierConst_asian_pos {d : ℕ} {σ T η : ℝ}
    (hσ : 0 < σ) (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    0 < gaussianExpFourierConst (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) η := by
  rw [gaussianExpFourierConst_def]
  have hΛ : 0 < asianOptionLambda₀ d σ T := asianOptionLambda₀_pos hσ hT
  have hpi : 0 < Real.pi ^ (2 - 2 * η) := Real.rpow_pos_of_pos Real.pi_pos _
  have h1η : 0 < 1 - η := by linarith
  positivity

private lemma prob_abs_medianQMC_asian_aux {d N k : ℕ} (hk : Odd k) [NeZero N]
    {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin d → ℕ} {Δ : Fin k → Ω → Fin d → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure d N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) (g : (Fin d → ℝ) → ℝ) (val : ℝ)
    (hmem : let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
      let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
      let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
      ∃ F : WeightedSobolevSpace stdGaussianDensity
          (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T),
        (∀ ytilde : Fin d → ℝ, F ytilde = g ytilde) ∧
        ‖F‖ ^ 2 = sobolevDerivNormSq stdGaussianDensity
          (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T) g)
    (hint : ∫ ytilde : Fin d → ℝ, g ytilde ∂(prodDensityMeasure d stdGaussianDensity) = val) :
    let C : Fin d → ℝ := fun _ ↦
      gaussianExpFourierConst (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) η
    let normG := √(sobolevDerivNormSq stdGaussianDensity
      (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T) g)
    P.real {ω | cor1Eps d N (asianOptionGamma (d := d) σ T) C (fun _ ↦ 1 - η) δ₂ lam * normG /
          Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω) g - val|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) := by
  let _ := isPositiveWeight_asianOptionWeight (d := d) hσ hT
  let _ := isPositiveWeights_asianOptionGamma (d := d) hσ hT
  let _ := strongerCondition_asianOptionWeight (d := d) hσ hT
  obtain ⟨F, hF_eq, hF_norm⟩ := hmem
  have hbound := prob_abs_medianQMC_sub_gt_le hk (r := 1 - η) (by linarith [hη.2])
    (fun _ ↦ gaussianExpFourierConst_asian_pos hσ hT hη.1 hη.2) (fun _ ↦ le_rfl)
    (fun j {_h} hh ↦ thetaFourierCoeff_asianOptionWeight_le hσ hT hη.1 hη.2 hh j)
    hlam hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach F
  have hint_eq : sobolevIntegralCLM stdGaussianDensity (asianOptionWeight (d := d) σ T)
      (asianOptionGamma (d := d) σ T) F = val := by
    rw [sobolevIntegralCLM_apply, integral_congr_ae (ae_of_all _ hF_eq), hint]
  simpa only [← hF_norm, Real.sqrt_sq (norm_nonneg F), funext hF_eq, hint_eq] using hbound

/-- Median QMC probabilistic error bound for the pre-integrated arithmetic Asian put option value
for odd `k` replications, `0 < S₀, σ, T, K`, `η ∈ (0, 1/2)`, and `λ ∈ (1/(2(1 - η)), 1]`. -/
theorem prob_abs_medianQMC_asianPut_gt_le {d N k : ℕ} (hk : Odd k) [NeZero N]
    {S₀ R σ T K : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hK : 0 < K)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin d → ℕ} {Δ : Fin k → Ω → Fin d → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure d N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let C : Fin d → ℝ := fun _ ↦
      gaussianExpFourierConst (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) η
    let normPut := √(sobolevDerivNormSq stdGaussianDensity
      (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T)
      (preIntegratedOptionPut (d := d) S₀ R σ T K))
    let optVal := Real.exp (-R * T) * ∫ y : Fin (d + 1) → ℝ,
      max (K - asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y)) 0
      ∂(prodDensityMeasure (d + 1) stdGaussianDensity)
    P.real {ω | cor1Eps d N (asianOptionGamma (d := d) σ T) C (fun _ ↦ 1 - η) δ₂ lam * normPut /
          Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω)
          (preIntegratedOptionPut (d := d) S₀ R σ T K) - optVal|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) :=
  prob_abs_medianQMC_asian_aux hk hσ hT hη hlam hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach _ _
    (preIntegratedOptionPut_mem_weightedSobolevSpace (d := d) hS₀ hσ hT hK)
    (integral_asianPutPayoff_eq_preIntegrated (d := d) hS₀ hσ hT hK).symm

/-- Median QMC probabilistic error bound for the pre-integrated average-price CDF
for odd `k` replications, `0 < S₀, σ, T, x`, `η ∈ (0, 1/2)`, and `λ ∈ (1/(2(1 - η)), 1]`. -/
theorem prob_abs_medianQMC_asianCDF_gt_le {d N k : ℕ} (hk : Odd k) [NeZero N]
    {S₀ R σ T x : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hx : 0 < x)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin d → ℕ} {Δ : Fin k → Ω → Fin d → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure d N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let C : Fin d → ℝ := fun _ ↦
      gaussianExpFourierConst (√(asianOptionLambda₀ d σ T)) (asianOptionLambda₀ d σ T) η
    let normCDF := √(sobolevDerivNormSq stdGaussianDensity
      (asianOptionWeight (d := d) σ T) (asianOptionGamma (d := d) σ T)
      (preIntegratedOptionCDF (d := d) S₀ R σ T x))
    let cdfVal := (prodDensityMeasure (d + 1) stdGaussianDensity).real
      {y : Fin (d + 1) → ℝ | asianOptionAvgPrice S₀ R σ T (y 0) (Fin.tail y) ≤ x}
    P.real {ω | cor1Eps d N (asianOptionGamma (d := d) σ T) C (fun _ ↦ 1 - η) δ₂ lam * normCDF /
          Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω)
          (preIntegratedOptionCDF (d := d) S₀ R σ T x) - cdfVal|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) :=
  prob_abs_medianQMC_asian_aux hk hσ hT hη hlam hδ₁ hδ₂ hZ hΔ hIndPairs hIndEach _ _
    (preIntegratedOptionCDF_mem_weightedSobolevSpace (d := d) hS₀ hσ hT hx)
    (prob_asianAvgPrice_le_eq_preIntegrated (d := d) hS₀ hσ hT hx).symm

/-- Section 4.2 benchmark `MedianQMC` bound (`k = 11`, `N ∈ asianBenchmarkPrimes`, `K ∈ {90, 110}`)
for pricing the arithmetic Asian put option (`d = 15, S₀ = 100, R = 0.1, σ = 0.2, T = 1`). -/
theorem asianPut_benchmark_medianQMC_bound {N : ℕ} (hN : N ∈ asianBenchmarkPrimes)
    {K : ℝ} (hK : K = 90 ∨ K = 110)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 15 → ℕ} {Δ : Fin 11 → Ω → Fin 15 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 15 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 15 → ℝ)).restrict (QMC.unitCube 15)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let C : Fin 15 → ℝ := fun _ ↦
      gaussianExpFourierConst (√(asianOptionLambda₀ 15 0.2 1)) (asianOptionLambda₀ 15 0.2 1) η
    let normPut := √(sobolevDerivNormSq stdGaussianDensity
      (asianOptionWeight (d := 15) 0.2 1) (asianOptionGamma (d := 15) 0.2 1)
      (preIntegratedOptionPut (d := 15) 100 0.1 0.2 1 K))
    let optVal := Real.exp (-0.1 * 1) * ∫ y : Fin 16 → ℝ,
      max (K - asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y)) 0
      ∂(prodDensityMeasure 16 stdGaussianDensity)
    P.real {ω | cor1Eps 15 N (asianOptionGamma (d := 15) 0.2 1) C (fun _ ↦ 1 - η) δ₂ lam *
          normPut / Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω)
          (preIntegratedOptionPut (d := 15) 100 0.1 0.2 1 K) - optVal|} ≤
      1024 * (δ₁ + δ₂) ^ 6 := by
  have _ : NeZero N := ⟨(prime_of_mem_asianBenchmarkPrimes N hN).ne_zero⟩
  exact (prob_abs_medianQMC_asianPut_gt_le (d := 15) (N := N) (k := 11) (by decide)
    (S₀ := 100) (R := 0.1) (σ := 0.2) (T := 1) (K := K) (by norm_num) (by norm_num) (by norm_num)
    (by rcases hK with rfl | rfl <;> norm_num) hη hlam hδ₁ hδ₂ hZ hΔ hIndPairs
    hIndEach).trans_eq (by norm_num)

/-- Section 4.2 benchmark `MedianQMC` bound (`k = 11`, `N ∈ asianBenchmarkPrimes`, `x ∈ {90, 110}`)
for the average-price CDF (`d = 15, S₀ = 100, R = 0.1, σ = 0.2, T = 1`). -/
theorem asianCDF_benchmark_medianQMC_bound {N : ℕ} (hN : N ∈ asianBenchmarkPrimes)
    {x : ℝ} (hx : x = 90 ∨ x = 110)
    {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * (1 - η))) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin 11 → Ω → Fin 15 → ℕ} {Δ : Fin 11 → Ω → Fin 15 → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure 15 N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin 15 → ℝ)).restrict (QMC.unitCube 15)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) :
    let C : Fin 15 → ℝ := fun _ ↦
      gaussianExpFourierConst (√(asianOptionLambda₀ 15 0.2 1)) (asianOptionLambda₀ 15 0.2 1) η
    let normCDF := √(sobolevDerivNormSq stdGaussianDensity
      (asianOptionWeight (d := 15) 0.2 1) (asianOptionGamma (d := 15) 0.2 1)
      (preIntegratedOptionCDF (d := 15) 100 0.1 0.2 1 x))
    let cdfVal := (prodDensityMeasure 16 stdGaussianDensity).real
      {y : Fin 16 → ℝ | asianOptionAvgPrice 100 0.1 0.2 1 (y 0) (Fin.tail y) ≤ x}
    P.real {ω | cor1Eps 15 N (asianOptionGamma (d := 15) 0.2 1) C (fun _ ↦ 1 - η) δ₂ lam *
          normCDF / Real.sqrt δ₁ <
        |medianQMC N stdGaussianDensity (fun l ↦ Z l ω) (fun l ↦ Δ l ω)
          (preIntegratedOptionCDF (d := 15) 100 0.1 0.2 1 x) - cdfVal|} ≤
      1024 * (δ₁ + δ₂) ^ 6 := by
  have _ : NeZero N := ⟨(prime_of_mem_asianBenchmarkPrimes N hN).ne_zero⟩
  exact (prob_abs_medianQMC_asianCDF_gt_le (d := 15) (N := N) (k := 11) (by decide)
    (S₀ := 100) (R := 0.1) (σ := 0.2) (T := 1) (x := x) (by norm_num) (by norm_num) (by norm_num)
    (by rcases hx with rfl | rfl <;> norm_num) hη hlam hδ₁ hδ₂ hZ hΔ hIndPairs
    hIndEach).trans_eq (by norm_num)

end BenchmarkInstantiation

end Papers.arxiv_2503_05334
