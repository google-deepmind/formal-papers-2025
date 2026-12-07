module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2502_06711.Defs
public import Papers.arxiv_2502_06711.RightOnesTruncation

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2502_06711.ProductSplitting
import Papers.arxiv_2502_06711.RightOnesCGF

/-!
# Moderate Deviations for Maximum Weighted Row Sums of Random Matrices

This module establishes the sharp moderate-deviation law of large numbers in probability for the
maximum over $1 \le i \le m$ of absolute weighted row sums
$\left|\sum_{j=1}^n B_{ij} a_{j,n}\right|$ of an i.i.d. centered unit-variance random array with
finite fourth moment along balanced regimes $m \asymp n \to \infty$, for both deterministic and
independent random weight vectors.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `exists_eta_max_abs_weighted_rowSum_prob_le`: uniform finite-sample bound for deterministic
  weight vectors `a : Fin n → ℝ` satisfying $\sum_j a_j^2 = n$, $|a_j| \le n^{1/20}$, and
  $((\log n)^2 n)^{-1} \sum_j a_j^4 \le \eta$.
* `tendstoInProbBalanced_max_abs_weighted_rowSum`,
  `tendstoInProbBalanced_sup'_abs_weighted_rowSum`: balanced convergence in probability of
  $(2 n \log m)^{-1/2} \max_{1 \le i \le m} \left|\sum_{j=1}^n B_{ij} a_{j,n}\right|$ to `1` for
  deterministic weights.
* `exists_eta_max_abs_random_weighted_rowSum_prob_le`: conditional finite-sample bound for random
  weight vectors `a : Fin n → Ω → ℝ` independent of the $m \times n$ submatrix of `B`.
* `tendstoInProbBalanced_max_abs_random_weighted_rowSum`: strengthening to random weights
  independent of `B`.

## Source correspondence

Formalizes `\label{p.A1}` and `\label{r.random.coefs}` in `\label{s.P1}` of Jean-Christophe
Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random matrices*
(`arXiv:2502.06711`), `matrix_norms.tex` lines 1470--1665:

* `\label{p.A1}`, `\label{e.A1.ass.a}`, `\label{e.A1.ass.b}`, `\label{e.A1}` (lines 1470--1649):
  `exists_eta_max_abs_weighted_rowSum_prob_le`,
  `tendstoInProbBalanced_max_abs_weighted_rowSum`,
  `tendstoInProbBalanced_sup'_abs_weighted_rowSum`.
* `\label{r.random.coefs}` (lines 1651--1665):
  `exists_eta_max_abs_random_weighted_rowSum_prob_le`,
  `tendstoInProbBalanced_max_abs_random_weighted_rowSum`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06711

/-! ### 1. Analytic and Stepwise Moderate-Deviation Helpers -/

section Helpers

private lemma sqrt_div_mul_sqrt_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    √(2 * Real.log (m : ℝ) / (n : ℝ)) * √(2 * (n : ℝ) * Real.log (m : ℝ)) =
      2 * Real.log (m : ℝ) := by
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := (Real.log_pos hm_gt1).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc √(2 * Real.log (m : ℝ) / (n : ℝ)) * √(2 * (n : ℝ) * Real.log (m : ℝ))
      = √((2 * Real.log (m : ℝ) / (n : ℝ)) * (2 * (n : ℝ) * Real.log (m : ℝ))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = √((2 * Real.log (m : ℝ)) ^ 2) := by
        congr 1; field_simp [hn_pos.ne']
    _ = 2 * Real.log (m : ℝ) := Real.sqrt_sq (by positivity)

private lemma nat_mul_rpow_neg_one_sub {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (m : ℝ) * (m : ℝ) ^ (-(1 - s)) = (m : ℝ) ^ s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc (m : ℝ) * (m : ℝ) ^ (-(1 - s))
      = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 - s)) := by rw [Real.rpow_one]
    _ = (m : ℝ) ^ (1 + -(1 - s)) := (Real.rpow_add hm_pos _ _).symm
    _ = (m : ℝ) ^ s := by ring_nf

private lemma exp_mul_log_nat {m : ℕ} (hm : 1 ≤ m) (α : ℝ) :
    Real.exp (α * Real.log (m : ℝ)) = (m : ℝ) ^ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Real.rpow_def_of_pos hm_pos, mul_comm]

private lemma step1_truncation_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmom4 : MemLp (B 0 0) 4 μ)
    {C ε₁ η : ℝ} (hC : 0 < C) (hε₁ : 0 < ε₁) (hη : 0 ≤ η)
    {m n : ℕ} (hm3 : 3 ≤ m) (hn3 : 3 ≤ n) (hCm : C ≤ (m : ℝ))
    (hmCn : (m : ℝ) ≤ C * (n : ℝ)) (hnCm : (n : ℝ) ≤ C * (m : ℝ))
    {a : Fin n → ℝ} (ha_sq : ∑ j : Fin n, (a j) ^ 2 = (n : ℝ))
    (ha_fourth : (∑ j : Fin n, (a j) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η) :
    let M₄ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
    let r := √(2 * (n : ℝ) * Real.log (m : ℝ))
    μ.real {ω | ε₁ * r ≤ rowSupNorm (fun i : Fin m ↦
      ∑ j : Fin n, a j * centTailB μ B n i.1 j.1 ω)} ≤
      (C * (16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4) * η := by
  intro M₄ r
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hεr_pos : 0 < ε₁ * r := mul_pos hε₁ hr_pos
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  let S_tl : Fin m → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, a j * centTailB μ B n i.1 j.1 ω
  have hsub : {ω | ε₁ * r ≤ rowSupNorm (fun i : Fin m ↦ S_tl i ω)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), {ω | ε₁ * r ≤ |S_tl i ω|} := by
    intro ω hω
    obtain ⟨i, hi⟩ := exists_abs_eq_rowSupNorm hm1 (fun i : Fin m ↦ S_tl i ω)
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
    simpa only [Set.mem_ofPred_eq, hi] using hω
  have hr4 : (ε₁ * r) ^ 4 = 4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by
    have hr2 : r ^ 2 = 2 * (n : ℝ) * Real.log (m : ℝ) := Real.sq_sqrt (by positivity)
    calc (ε₁ * r) ^ 4 = ε₁ ^ 4 * (r ^ 2) ^ 2 := by ring
      _ = ε₁ ^ 4 * (2 * (n : ℝ) * Real.log (m : ℝ)) ^ 2 := by rw [hr2]
      _ = 4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by ring
  have hden_pos : 0 < 4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by positivity
  have hrow_prob : ∀ i : Fin m, μ.real {ω | ε₁ * r ≤ |S_tl i ω|} ≤
      ((16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4) /
        (4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := by
    intro i
    obtain ⟨h4_int, h4_le⟩ := centTailB_row_fourth_moment_le hindep hiid hmom4 hn1 i.1 ha_sq
    have hset_eq : {ω | ε₁ * r ≤ |S_tl i ω|} = {ω | (ε₁ * r) ^ 4 ≤ (S_tl i ω) ^ 4} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have habs4 : |S_tl i ω| ^ 4 = (S_tl i ω) ^ 4 := by
        calc |S_tl i ω| ^ 4 = (|S_tl i ω| ^ 2) ^ 2 := by ring
          _ = ((S_tl i ω) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (S_tl i ω) ^ 4 := by ring
      rw [← habs4, pow_le_pow_iff_left₀ hεr_pos.le (abs_nonneg _) (by decide : 4 ≠ 0)]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ by positivity) h4_int ((ε₁ * r) ^ 4)
    rw [hset_eq, le_div_iff₀' hden_pos, ← hr4]
    exact hmarkov.trans h4_le
  have hn_le_m2 : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
    calc (n : ℝ) ≤ C * (m : ℝ) := hnCm
      _ ≤ (m : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hCm hm_pos.le
      _ = (m : ℝ) ^ 2 := by ring
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    calc Real.log (n : ℝ) ≤ Real.log ((m : ℝ) ^ 2) := Real.log_le_log hn_pos hn_le_m2
      _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogn_sq_le : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (Real.log (m : ℝ)) ^ 2 := by
    calc (Real.log (n : ℝ)) ^ 2 ≤ (2 * Real.log (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogn_pos.le hlogn_le 2
      _ = 4 * (Real.log (m : ℝ)) ^ 2 := by ring
  have ha4_le : ∑ j : Fin n, (a j) ^ 4 ≤ η * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) :=
    (div_le_iff₀ (by positivity)).mp ha_fourth
  have hnum_le : (m : ℝ) * ((16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4) ≤
      (C * (16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4 * η) *
        (4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := by
    have h1 : (m : ℝ) * ((16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4) ≤
        (C * (n : ℝ)) * ((16 * M₄ + 6 * M₄ ^ 2) * (η * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)))) :=
      mul_le_mul hmCn
        (mul_le_mul_of_nonneg_left ha4_le (by positivity))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        (mul_nonneg hC.le hn_pos.le)
    have h2 : (C * (n : ℝ)) * ((16 * M₄ + 6 * M₄ ^ 2) * (η * ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)))) =
        C * (16 * M₄ + 6 * M₄ ^ 2) * η * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by ring
    have h3 : C * (16 * M₄ + 6 * M₄ ^ 2) * η * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 ≤
        C * (16 * M₄ + 6 * M₄ ^ 2) * η * (n : ℝ) ^ 2 * (4 * (Real.log (m : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hlogn_sq_le (by positivity)
    have h4 : C * (16 * M₄ + 6 * M₄ ^ 2) * η * (n : ℝ) ^ 2 * (4 * (Real.log (m : ℝ)) ^ 2) =
        (C * (16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4 * η) *
          (4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := by
      have hε4 : ε₁ ^ 4 ≠ 0 := (pow_pos hε₁ 4).ne'
      field_simp [hε4]
    linarith
  calc μ.real {ω | ε₁ * r ≤ rowSupNorm (fun i : Fin m ↦ S_tl i ω)}
      ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), {ω | ε₁ * r ≤ |S_tl i ω|}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i : Fin m, μ.real {ω | ε₁ * r ≤ |S_tl i ω|} :=
        measureReal_biUnion_finset_le μ Finset.univ _
    _ ≤ (Finset.univ : Finset (Fin m)).card •
          (((16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4) /
            (4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2)) :=
        Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ hrow_prob i
    _ = ((m : ℝ) * ((16 * M₄ + 6 * M₄ ^ 2) * ∑ j : Fin n, (a j) ^ 4)) /
          (4 * ε₁ ^ 4 * (n : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2) := by
        simp [nsmul_eq_mul, mul_div_assoc]
    _ ≤ (C * (16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4) * η := (div_le_iff₀ hden_pos).mpr hnum_le

private lemma step3_row_sign_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    {m n : ℕ} (hm3 : 3 ≤ m) (hn3 : 3 ≤ n)
    {a : Fin n → ℝ}
    {ε₁ τ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 4) (hτ_eq : τ = ε₁ ^ 2 / 8)
    (happrox : ∀ (i : ℕ) (l : ℝ), |l| ≤ 2 * √(2 * Real.log (m : ℝ) / (n : ℝ)) →
      Integrable (fun ω ↦ Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω)) μ ∧
        ∫ ω, Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω) ∂μ =
          Real.exp (∑ j : Fin n, psiB μ B n (a j * l)) ∧
        |∑ j : Fin n, psiB μ B n (a j * l) - (n : ℝ) * l ^ 2 / 2| ≤ τ * Real.log (m : ℝ))
    (i : Fin m) {σ : ℝ} (hσ : |σ| = 1) :
    let r := √(2 * (n : ℝ) * Real.log (m : ℝ))
    μ.real {ω | (1 + ε₁) * r ≤ σ * ∑ j : Fin n, a j * barB μ B n i.1 j.1 ω} ≤
      (m : ℝ) ^ (-(1 + 2 * ε₁)) := by
  intro r
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  set l₀ : ℝ := (1 + ε₁) * √(2 * Real.log (m : ℝ) / (n : ℝ))
  set l : ℝ := σ * l₀
  have hl₀_nn : 0 ≤ l₀ := by positivity
  have hl_le : |l| ≤ 2 * √(2 * Real.log (m : ℝ) / (n : ℝ)) := by
    dsimp only [l, l₀]
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨hint, hmgf, hcgf⟩ := happrox i.1 l hl_le
  have hl_sq : (n : ℝ) * l ^ 2 / 2 = (1 + ε₁) ^ 2 * Real.log (m : ℝ) := by
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hsq : (√(2 * Real.log (m : ℝ) / (n : ℝ))) ^ 2 = 2 * Real.log (m : ℝ) / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    calc (n : ℝ) * (σ * ((1 + ε₁) * √(2 * Real.log (m : ℝ) / (n : ℝ)))) ^ 2 / 2
        = (n : ℝ) * (σ ^ 2 * ((1 + ε₁) ^ 2 * (√(2 * Real.log (m : ℝ) / (n : ℝ))) ^ 2)) / 2 := by
          ring
      _ = (n : ℝ) * (1 * ((1 + ε₁) ^ 2 * (2 * Real.log (m : ℝ) / (n : ℝ)))) / 2 := by
          rw [hσ2, hsq]
      _ = (1 + ε₁) ^ 2 * Real.log (m : ℝ) := by field_simp [hn_pos.ne']
  have hl₀r : l₀ * ((1 + ε₁) * r) = 2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ) := by
    calc ((1 + ε₁) * √(2 * Real.log (m : ℝ) / (n : ℝ))) * ((1 + ε₁) * r)
        = (1 + ε₁) ^ 2 * (√(2 * Real.log (m : ℝ) / (n : ℝ)) * r) := by ring
      _ = (1 + ε₁) ^ 2 * (2 * Real.log (m : ℝ)) := by
          rw [sqrt_div_mul_sqrt_mul hm2 hn1]
      _ = 2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ) := by ring
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, a j * barB μ B n i.1 j.1 ω
  have hsub : {ω | (1 + ε₁) * r ≤ σ * S ω} ⊆
      {ω | Real.exp (2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ)) ≤ Real.exp (l * S ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.exp_le_exp, ← hl₀r, show l * S ω = l₀ * (σ * S ω) by dsimp only [l]; ring]
    exact mul_le_mul_of_nonneg_left hω hl₀_nn
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint
    (Real.exp (2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ)))
  have hcgf_up : ∑ j : Fin n, psiB μ B n (a j * l) ≤
      ((1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ) := by
    have h1 := (abs_le.mp hcgf).2
    linarith
  have hmgf_le : ∫ ω, Real.exp (l * S ω) ∂μ ≤
      Real.exp (((1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ)) :=
    hmgf.le.trans (Real.exp_le_exp.mpr hcgf_up)
  have hexp_pos : 0 < Real.exp (2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ)) := Real.exp_pos _
  have hprob_le : μ.real {ω | (1 + ε₁) * r ≤ σ * S ω} ≤
      Real.exp ((-(1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ)) := by
    have h1 : μ.real {ω | Real.exp (2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ)) ≤ Real.exp (l * S ω)} ≤
        Real.exp (((1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ)) /
          Real.exp (2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ)) :=
      (le_div_iff₀' hexp_pos).mpr (hmarkov.trans hmgf_le)
    rw [← Real.exp_sub] at h1
    have h2 : ((1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ) - 2 * (1 + ε₁) ^ 2 * Real.log (m : ℝ) =
        (-(1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ) := by ring
    rw [h2] at h1
    exact (measureReal_mono hsub).trans h1
  have hexp_cmp : (-(1 + ε₁) ^ 2 + τ) * Real.log (m : ℝ) ≤ -(1 + 2 * ε₁) * Real.log (m : ℝ) := by
    have hcoef : -(1 + ε₁) ^ 2 + τ ≤ -(1 + 2 * ε₁) := by
      rw [hτ_eq]; nlinarith [sq_nonneg ε₁]
    exact mul_le_mul_of_nonneg_right hcoef hlogm_pos.le
  exact hprob_le.trans ((Real.exp_le_exp.mpr hexp_cmp).trans_eq (exp_mul_log_nat hm1 _))

private lemma step4_row_good_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ} (hB_ae : ∀ i j, AEMeasurable (B i j) μ)
    {m n : ℕ} (hm3 : 3 ≤ m) (hn3 : 3 ≤ n)
    {a : Fin n → ℝ}
    {ε₁ τ : ℝ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 4) (hτ_eq : τ = ε₁ ^ 2 / 8)
    (hm_N4 : 2 * (m : ℝ) ^ (-((3 : ℝ) / 4 * ε₁ ^ 2)) ≤ 1 / 2)
    (happrox : ∀ (i : ℕ) (l : ℝ), |l| ≤ 2 * √(2 * Real.log (m : ℝ) / (n : ℝ)) →
      Integrable (fun ω ↦ Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω)) μ ∧
        ∫ ω, Real.exp (l * ∑ j : Fin n, a j * barB μ B n i j.1 ω) ∂μ =
          Real.exp (∑ j : Fin n, psiB μ B n (a j * l)) ∧
        |∑ j : Fin n, psiB μ B n (a j * l) - (n : ℝ) * l ^ 2 / 2| ≤ τ * Real.log (m : ℝ))
    (i : Fin m) :
    let r := √(2 * (n : ℝ) * Real.log (m : ℝ))
    let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, a j * barB μ B n i.1 j.1 ω
    (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)) ≤
      μ.real (S ⁻¹' Set.Ioo ((1 - 2 * ε₁) * r) r) := by
  intro r S
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hS_ae : AEMeasurable S μ := by
    let c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
    let μ₀ : ℝ := ∫ ω', truncB B n 0 0 ω' ∂μ
    let g : ℝ → ℝ := fun x ↦ truncFn c x - μ₀
    have hg_meas : Measurable g := (measurable_truncFn c).sub measurable_const
    refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have heq : (fun ω ↦ a j * barB μ B n i.1 j.1 ω) = fun ω ↦ a j * g (B i.1 j.1 ω) := by
      ext ω; dsimp only [g]; rw [barB_def, truncB_def]
    rw [heq]
    exact (measurable_const.mul hg_meas).comp_aemeasurable (hB_ae i.1 j.1)
  let E_pos : Set Ω := S ⁻¹' Set.Ici r
  let E_neg : Set Ω := S ⁻¹' Set.Iic ((1 - 2 * ε₁) * r)
  let E : Set Ω := S ⁻¹' Set.Ioo ((1 - 2 * ε₁) * r) r
  have hE_eq_compl : E = (E_pos ∪ E_neg)ᶜ := by
    ext ω
    simp only [E, E_pos, E_neg, Set.mem_preimage, Set.mem_Ioo, Set.mem_compl_iff, Set.mem_union,
      Set.mem_Ici, Set.mem_Iic, not_or, not_le]
    tauto
  have hdisj : AEDisjoint μ E_pos E_neg := by
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_)
    simp only [E_pos, E_neg, Set.mem_preimage, Set.mem_Ici, Set.mem_Iic] at h1 h2
    nlinarith
  have hE_pos_null : NullMeasurableSet E_pos μ := hS_ae.nullMeasurable measurableSet_Ici
  have hE_neg_null : NullMeasurableSet E_neg μ := hS_ae.nullMeasurable measurableSet_Iic
  have hE_union_null : NullMeasurableSet (E_pos ∪ E_neg) μ := hE_pos_null.union hE_neg_null
  have hE_null : NullMeasurableSet E μ := hS_ae.nullMeasurable measurableSet_Ioo
  set q : ℝ := √(2 * Real.log (m : ℝ) / (n : ℝ))
  set lam_m : ℝ := (1 - ε₁) * q
  set mu_m : ℝ := ε₁ * q
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hlam_nn : 0 ≤ lam_m := mul_nonneg (by linarith) hq_nn
  have hmu_nn : 0 ≤ mu_m := mul_nonneg hε₁_pos.le hq_nn
  have hqr : q * r = 2 * Real.log (m : ℝ) := sqrt_div_mul_sqrt_mul hm2 hn1
  have hnq2 : (n : ℝ) * q ^ 2 / 2 = Real.log (m : ℝ) := by
    have hsq : q ^ 2 = 2 * Real.log (m : ℝ) / (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [hsq]; field_simp [hn_pos.ne']
  have hlam_le : |lam_m| ≤ 2 * q := by
    dsimp only [lam_m]; rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hq_nn]
    exact mul_le_mul_of_nonneg_right (by linarith) hq_nn
  have hlam_p_le : |lam_m + mu_m| ≤ 2 * q := by
    have heq : lam_m + mu_m = q := by dsimp only [lam_m, mu_m]; ring
    rw [heq, abs_of_nonneg hq_nn]; linarith
  have hlam_m_le : |lam_m - mu_m| ≤ 2 * q := by
    have heq : lam_m - mu_m = (1 - 2 * ε₁) * q := by dsimp only [lam_m, mu_m]; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hq_nn]
    exact mul_le_mul_of_nonneg_right (by linarith) hq_nn
  obtain ⟨hf_int, hmgf_lam, hcgf_lam⟩ := happrox i.1 lam_m hlam_le
  obtain ⟨hf_p_int, hmgf_p, hcgf_p⟩ := happrox i.1 (lam_m + mu_m) hlam_p_le
  obtain ⟨hf_m_int, hmgf_m, hcgf_m⟩ := happrox i.1 (lam_m - mu_m) hlam_m_le
  have hlow_full : Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) ≤
      ∫ ω, Real.exp (lam_m * S ω) ∂μ := by
    have hquad : (n : ℝ) * lam_m ^ 2 / 2 = (1 - ε₁) ^ 2 * Real.log (m : ℝ) := by
      calc (n : ℝ) * ((1 - ε₁) * q) ^ 2 / 2 = (1 - ε₁) ^ 2 * ((n : ℝ) * q ^ 2 / 2) := by ring
        _ = (1 - ε₁) ^ 2 * Real.log (m : ℝ) := by rw [hnq2]
    have h1 := (abs_le.mp hcgf_lam).1
    rw [hquad] at h1
    rw [hmgf_lam, Real.exp_le_exp]
    linarith
  have hup_plus : ∫ ω in E_pos, Real.exp (lam_m * S ω) ∂μ ≤
      Real.exp ((1 - 2 * ε₁ + τ) * Real.log (m : ℝ)) := by
    have hquad : (n : ℝ) * (lam_m + mu_m) ^ 2 / 2 = Real.log (m : ℝ) := by
      have heq : lam_m + mu_m = q := by dsimp only [lam_m, mu_m]; ring
      rw [heq, hnq2]
    have hmgf_le : ∫ ω, Real.exp ((lam_m + mu_m) * S ω) ∂μ ≤
        Real.exp ((1 + τ) * Real.log (m : ℝ)) := by
      have h1 := (abs_le.mp hcgf_p).2
      rw [hquad] at h1
      rw [hmgf_p, Real.exp_le_exp]
      linarith
    have hdom_int : Integrable
        (fun ω ↦ Real.exp (-(mu_m * r)) * Real.exp ((lam_m + mu_m) * S ω)) μ :=
      hf_p_int.const_mul _
    have hmono : ∫ ω in E_pos, Real.exp (lam_m * S ω) ∂μ ≤
        ∫ ω in E_pos, Real.exp (-(mu_m * r)) * Real.exp ((lam_m + mu_m) * S ω) ∂μ := by
      refine setIntegral_mono_on₀ hf_int.integrableOn hdom_int.integrableOn hE_pos_null
        fun ω hω ↦ ?_
      simp only [E_pos, Set.mem_preimage, Set.mem_Ici] at hω
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have hfull : ∫ ω in E_pos, Real.exp (-(mu_m * r)) * Real.exp ((lam_m + mu_m) * S ω) ∂μ ≤
        Real.exp (-(mu_m * r)) * ∫ ω, Real.exp ((lam_m + mu_m) * S ω) ∂μ :=
      (setIntegral_le_integral hdom_int
        (Eventually.of_forall fun ω ↦ by positivity) (s := E_pos)).trans_eq
        (integral_const_mul _ _)
    have hmur : mu_m * r = 2 * ε₁ * Real.log (m : ℝ) := by
      dsimp only [mu_m]; rw [mul_assoc, hqr]; ring
    calc ∫ ω in E_pos, Real.exp (lam_m * S ω) ∂μ
        ≤ Real.exp (-(mu_m * r)) * ∫ ω, Real.exp ((lam_m + mu_m) * S ω) ∂μ := hmono.trans hfull
      _ ≤ Real.exp (-(2 * ε₁ * Real.log (m : ℝ))) * Real.exp ((1 + τ) * Real.log (m : ℝ)) := by
          rw [hmur]; exact mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      _ = Real.exp ((1 - 2 * ε₁ + τ) * Real.log (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hup_minus : ∫ ω in E_neg, Real.exp (lam_m * S ω) ∂μ ≤
      Real.exp ((1 - 2 * ε₁ + τ) * Real.log (m : ℝ)) := by
    have hquad : (n : ℝ) * (lam_m - mu_m) ^ 2 / 2 = (1 - 2 * ε₁) ^ 2 * Real.log (m : ℝ) := by
      have heq : lam_m - mu_m = (1 - 2 * ε₁) * q := by dsimp only [lam_m, mu_m]; ring
      rw [heq]
      calc (n : ℝ) * ((1 - 2 * ε₁) * q) ^ 2 / 2
          = (1 - 2 * ε₁) ^ 2 * ((n : ℝ) * q ^ 2 / 2) := by ring
        _ = (1 - 2 * ε₁) ^ 2 * Real.log (m : ℝ) := by rw [hnq2]
    have hmgf_le : ∫ ω, Real.exp ((lam_m - mu_m) * S ω) ∂μ ≤
        Real.exp (((1 - 2 * ε₁) ^ 2 + τ) * Real.log (m : ℝ)) := by
      have h1 := (abs_le.mp hcgf_m).2
      rw [hquad] at h1
      rw [hmgf_m, Real.exp_le_exp]
      linarith
    have hdom_int : Integrable (fun ω ↦
        Real.exp (mu_m * ((1 - 2 * ε₁) * r)) * Real.exp ((lam_m - mu_m) * S ω)) μ :=
      hf_m_int.const_mul _
    have hmono : ∫ ω in E_neg, Real.exp (lam_m * S ω) ∂μ ≤
        ∫ ω in E_neg, Real.exp (mu_m * ((1 - 2 * ε₁) * r)) *
          Real.exp ((lam_m - mu_m) * S ω) ∂μ := by
      refine setIntegral_mono_on₀ hf_int.integrableOn hdom_int.integrableOn hE_neg_null
        fun ω hω ↦ ?_
      simp only [E_neg, Set.mem_preimage, Set.mem_Iic] at hω
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have hfull : ∫ ω in E_neg,
        Real.exp (mu_m * ((1 - 2 * ε₁) * r)) * Real.exp ((lam_m - mu_m) * S ω) ∂μ ≤
        Real.exp (mu_m * ((1 - 2 * ε₁) * r)) * ∫ ω, Real.exp ((lam_m - mu_m) * S ω) ∂μ :=
      (setIntegral_le_integral hdom_int
        (Eventually.of_forall fun ω ↦ by positivity) (s := E_neg)).trans_eq
        (integral_const_mul _ _)
    have hmur : mu_m * ((1 - 2 * ε₁) * r) = 2 * ε₁ * (1 - 2 * ε₁) * Real.log (m : ℝ) := by
      dsimp only [mu_m]
      calc ε₁ * q * ((1 - 2 * ε₁) * r) = ε₁ * (1 - 2 * ε₁) * (q * r) := by ring
        _ = ε₁ * (1 - 2 * ε₁) * (2 * Real.log (m : ℝ)) := by rw [hqr]
        _ = 2 * ε₁ * (1 - 2 * ε₁) * Real.log (m : ℝ) := by ring
    calc ∫ ω in E_neg, Real.exp (lam_m * S ω) ∂μ
        ≤ Real.exp (mu_m * ((1 - 2 * ε₁) * r)) * ∫ ω, Real.exp ((lam_m - mu_m) * S ω) ∂μ :=
          hmono.trans hfull
      _ ≤ Real.exp (2 * ε₁ * (1 - 2 * ε₁) * Real.log (m : ℝ)) *
            Real.exp (((1 - 2 * ε₁) ^ 2 + τ) * Real.log (m : ℝ)) := by
          rw [hmur]; exact mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      _ = Real.exp ((1 - 2 * ε₁ + τ) * Real.log (m : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hsplit := integral_add_compl₀ hE_union_null hf_int
  have hunion := setIntegral_union₀ hdisj hE_neg_null hf_int.integrableOn hf_int.integrableOn
  rw [← hE_eq_compl, hunion] at hsplit
  have hrem_le : ∫ ω in E_pos, Real.exp (lam_m * S ω) ∂μ +
      ∫ ω in E_neg, Real.exp (lam_m * S ω) ∂μ ≤
      (1 / 2 : ℝ) * Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) := by
    have hgap : (1 - 2 * ε₁ + τ) * Real.log (m : ℝ) =
        (-((3 : ℝ) / 4 * ε₁ ^ 2)) * Real.log (m : ℝ) + ((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ) := by
      rw [hτ_eq]; ring
    calc ∫ ω in E_pos, Real.exp (lam_m * S ω) ∂μ + ∫ ω in E_neg, Real.exp (lam_m * S ω) ∂μ
        ≤ 2 * Real.exp ((1 - 2 * ε₁ + τ) * Real.log (m : ℝ)) := by linarith
      _ = (2 * (m : ℝ) ^ (-((3 : ℝ) / 4 * ε₁ ^ 2))) *
            Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) := by
          rw [hgap, Real.exp_add, exp_mul_log_nat hm1]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_N4 (Real.exp_pos _).le
  have hE_low : (1 / 2 : ℝ) * Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) ≤
      ∫ ω in E, Real.exp (lam_m * S ω) ∂μ := by linarith
  have hE_up : ∫ ω in E, Real.exp (lam_m * S ω) ∂μ ≤ μ.real E * Real.exp (lam_m * r) := by
    have h1 : ∫ ω in E, Real.exp (lam_m * S ω) ∂μ ≤ ∫ ω in E, Real.exp (lam_m * r) ∂μ := by
      refine setIntegral_mono_on₀ hf_int.integrableOn (integrable_const _).integrableOn
        hE_null fun ω hω ↦ ?_
      simp only [E, Set.mem_preimage, Set.mem_Ioo] at hω
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.2.le hlam_nn)
    rwa [setIntegral_const, smul_eq_mul] at h1
  have hlamr : lam_m * r = 2 * (1 - ε₁) * Real.log (m : ℝ) := by
    dsimp only [lam_m]; rw [mul_assoc, hqr]; ring
  have hexp_E : (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) - lam_m * r =
      (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)) * Real.log (m : ℝ) := by
    rw [hlamr, hτ_eq]; ring
  calc (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2))
      = (1 / 2 : ℝ) * Real.exp ((((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ)) - lam_m * r) := by
        rw [hexp_E, exp_mul_log_nat hm1]
    _ = ((1 / 2 : ℝ) * Real.exp (((1 - ε₁) ^ 2 - τ) * Real.log (m : ℝ))) /
          Real.exp (lam_m * r) := by
        rw [Real.exp_sub, mul_div_assoc]
    _ ≤ μ.real E := (div_le_iff₀ (Real.exp_pos _)).mpr (hE_low.trans hE_up)

end Helpers

/-! ### 2. Deterministic and Random Moderate-Deviation Propositions -/

section ModerateDeviation

/-- Finite-sample uniform moderate-deviation bound for maximum absolute weighted row sums
of an i.i.d. centered unit-variance random array with finite fourth moment (Steps 1, 3, and 4
of `\label{p.A1}`). -/
theorem exists_eta_max_abs_weighted_rowSum_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4 : MemLp (B 0 0) 4 μ)
    {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∃ N : ℕ, 3 ≤ N ∧
      ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → (m : ℝ) ≤ C * (n : ℝ) → (n : ℝ) ≤ C * (m : ℝ) →
        ∀ (a : Fin n → ℝ), ∑ j : Fin n, (a j) ^ 2 = (n : ℝ) →
          (∀ j : Fin n, |a j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) →
          (∑ j : Fin n, (a j) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η →
          μ.real {ω | ε ≤ |((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) *
            rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, a j * B i.1 j.1 ω) - 1|} ≤ δ := by
  set M₄ : ℝ := ∫ ω, (B 0 0 ω) ^ 4 ∂μ
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  set ε₁ : ℝ := min (1 / 4) (ε / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  have hε₁_le : ε₁ ≤ 1 / 4 := min_le_left _ _
  have hε₁_le_eps : ε₁ ≤ ε / 4 := min_le_right _ _
  set τ : ℝ := ε₁ ^ 2 / 8
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨N_cgf, hN_cgf_ge3, hN_cgf⟩ :=
    exists_N_row_mgf_cgf_approx hindep hiid hmean hvar hmom4 hC hτ_pos
  let K₁ : ℝ := C * (1 + 16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4
  have hK₁_pos : 0 < K₁ := by positivity
  let η : ℝ := (δ / 3) / K₁
  have hη_pos : 0 < η := by positivity
  have ht3 : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) ^ (-(2 * ε₁))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 2 * ε₁)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
  have ht4 : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) ^ (-((3 : ℝ) / 4 * ε₁ ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by positivity : 0 < (3 : ℝ) / 4 * ε₁ ^ 2)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
  have ht5 : Tendsto (fun m : ℕ ↦
      Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8 * ε₁ ^ 2)))) atTop (𝓝 0) := by
    have ht_pow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8 * ε₁ ^ 2))
        atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        ((tendsto_rpow_atTop (by positivity : 0 < (7 : ℝ) / 8 * ε₁ ^ 2)).comp
          tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_pow)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_order.mp ht3).2 (δ / 3) (by positivity))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp ((tendsto_order.mp ht4).2 (1 / 2) (by norm_num))
  obtain ⟨N₅, hN₅⟩ := eventually_atTop.mp ((tendsto_order.mp ht5).2 (δ / 3) (by positivity))
  let N : ℕ := max (max N_cgf (Nat.ceil C)) (max N₃ (max N₄ N₅))
  have hN_ge3 : 3 ≤ N := hN_cgf_ge3.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨η, hη_pos, N, hN_ge3, fun m n hm hn hmCn hnCm a ha_sq ha_bdd ha_fourth ↦ ?_⟩
  have hm_Ncgf : N_cgf ≤ m := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hn_Ncgf : N_cgf ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hm_Cm : C ≤ (m : ℝ) :=
    (Nat.le_ceil C).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hm)
  have hm_N3 : N₃ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_N4 : N₄ ≤ m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hm)
  have hm_N5 : N₅ ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hm)
  have hm3 : 3 ≤ m := hN_ge3.trans hm
  have hn3 : 3 ≤ n := hN_ge3.trans hn
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
  set r : ℝ := √(2 * (n : ℝ) * Real.log (m : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hscale_eq : ((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_neg (by positivity) _
  let S_B : Fin m → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, a j * B i.1 j.1 ω
  let S_bar : Fin m → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, a j * barB μ B n i.1 j.1 ω
  let S_tl : Fin m → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, a j * centTailB μ B n i.1 j.1 ω
  let Bad₁ : Set Ω := {ω | ε₁ * r ≤ rowSupNorm (fun i : Fin m ↦ S_tl i ω)}
  let Bad₃ : Set Ω := {ω | (1 + ε₁) * r ≤ rowSupNorm (fun i : Fin m ↦ S_bar i ω)}
  let Bad₄ : Set Ω := {ω | rowSupNorm (fun i : Fin m ↦ S_bar i ω) ≤ (1 - 2 * ε₁) * r}
  -- Step 1 bound
  have hBad₁_le : μ.real Bad₁ ≤ δ / 3 := by
    have h1 := step1_truncation_prob_le hindep hiid hmom4 hC hε₁_pos hη_pos.le hm3 hn3
      hm_Cm hmCn hnCm ha_sq ha_fourth
    have hK_le : C * (16 * M₄ + 6 * M₄ ^ 2) / ε₁ ^ 4 ≤ K₁ := by
      dsimp only [K₁]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC.le) (by positivity)
    have hKη : K₁ * η = δ / 3 := by
      dsimp only [η]; exact mul_div_cancel₀ _ hK₁_pos.ne'
    exact h1.trans ((mul_le_mul_of_nonneg_right hK_le hη_pos.le).trans_eq hKη)
  -- Step 3 bound
  have happrox := hN_cgf hm_Ncgf hn_Ncgf hmCn a ha_sq ha_bdd
  have hBad₃_le : μ.real Bad₃ ≤ δ / 3 := by
    have hsub3 : Bad₃ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)),
        ({ω | (1 + ε₁) * r ≤ (1 : ℝ) * S_bar i ω} ∪
          {ω | (1 + ε₁) * r ≤ (-1 : ℝ) * S_bar i ω}) := by
      intro ω hω
      obtain ⟨i, hi⟩ := exists_abs_eq_rowSupNorm hm1 (fun i : Fin m ↦ S_bar i ω)
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, one_mul, neg_one_mul]
      dsimp only [Bad₃, Set.mem_ofPred_eq] at hω
      rw [← hi] at hω
      exact le_abs.mp hω
    have hpos_i : ∀ i : Fin m, μ.real {ω | (1 + ε₁) * r ≤ (1 : ℝ) * S_bar i ω} ≤
        (m : ℝ) ^ (-(1 + 2 * ε₁)) := fun i ↦
      step3_row_sign_prob_le hm3 hn3 hε₁_pos hε₁_le rfl happrox i (by norm_num)
    have hneg_i : ∀ i : Fin m, μ.real {ω | (1 + ε₁) * r ≤ (-1 : ℝ) * S_bar i ω} ≤
        (m : ℝ) ^ (-(1 + 2 * ε₁)) := fun i ↦
      step3_row_sign_prob_le hm3 hn3 hε₁_pos hε₁_le rfl happrox i (by norm_num)
    have hm_pow : (m : ℝ) * (2 * (m : ℝ) ^ (-(1 + 2 * ε₁))) = 2 * (m : ℝ) ^ (-(2 * ε₁)) := by
      have heq : -(1 + 2 * ε₁) = -(1 - (-(2 * ε₁))) := by ring
      rw [mul_left_comm, heq, nat_mul_rpow_neg_one_sub hm1]
    calc μ.real Bad₃
        ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)),
            ({ω | (1 + ε₁) * r ≤ (1 : ℝ) * S_bar i ω} ∪
              {ω | (1 + ε₁) * r ≤ (-1 : ℝ) * S_bar i ω})) :=
          measureReal_mono hsub3 (measure_ne_top μ _)
      _ ≤ ∑ i : Fin m, μ.real ({ω | (1 + ε₁) * r ≤ (1 : ℝ) * S_bar i ω} ∪
            {ω | (1 + ε₁) * r ≤ (-1 : ℝ) * S_bar i ω}) :=
          measureReal_biUnion_finset_le μ Finset.univ _
      _ ≤ ∑ i : Fin m, (μ.real {ω | (1 + ε₁) * r ≤ (1 : ℝ) * S_bar i ω} +
            μ.real {ω | (1 + ε₁) * r ≤ (-1 : ℝ) * S_bar i ω}) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card • (2 * (m : ℝ) ^ (-(1 + 2 * ε₁))) :=
          Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ by linarith [hpos_i i, hneg_i i]
      _ = 2 * (m : ℝ) ^ (-(2 * ε₁)) := by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_pow]
      _ ≤ δ / 3 := (hN₃ m hm_N3).le
  -- Step 4 bound
  have hBad₄_le : μ.real Bad₄ ≤ δ / 3 := by
    let E : Fin m → Set Ω := fun i ↦ S_bar i ⁻¹' Set.Ioo ((1 - 2 * ε₁) * r) r
    have hsub4 : Bad₄ ⊆ ⋂ i : Fin m, (E i)ᶜ := by
      intro ω hω
      rw [Set.mem_iInter]
      intro i
      simp only [E, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ioo, not_and, not_lt]
      intro hlt
      have hle : S_bar i ω ≤ (1 - 2 * ε₁) * r :=
        (le_abs_self (S_bar i ω)).trans ((le_rowSupNorm (fun k : Fin m ↦ S_bar k ω) i).trans hω)
      linarith
    have hB_ae : ∀ i j, AEMeasurable (B i j) μ := fun i j ↦ (hiid i j).aemeasurable_fst
    have hrow_indep : iIndepFun (fun i : Fin m ↦ S_bar i) μ := by
      let B_flip : Fin n → Fin m → Ω → ℝ := fun j i ω ↦ B i.1 j.1 ω
      have hflip_ind : iIndepFun (Function.uncurry B_flip) μ :=
        hindep.precomp (g := fun p : Fin n × Fin m ↦ (p.2.1, p.1.1)) fun p₁ p₂ h ↦ by
          rcases p₁ with ⟨j₁, i₁⟩; rcases p₂ with ⟨j₂, i₂⟩
          simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢
          exact ⟨h.2, h.1⟩
      have hcol_ind := iIndepFun_col_of_uncurry hflip_ind fun j i ↦ hB_ae i.1 j.1
      let c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
      let μ₀ : ℝ := ∫ ω', truncB B n 0 0 ω' ∂μ
      let Φ : Fin m → (Fin n → ℝ) → ℝ := fun _ v ↦ ∑ j : Fin n, a j * (truncFn c (v j) - μ₀)
      have hΦ_meas : ∀ i : Fin m, Measurable (Φ i) := fun _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (((measurable_truncFn c).comp (measurable_pi_apply j)).sub
            measurable_const)
      have hcomp : iIndepFun (fun (i : Fin m) ω ↦ Φ i (fun j : Fin n ↦ B_flip j i ω)) μ :=
        hcol_ind.comp Φ hΦ_meas
      have heq : (fun (i : Fin m) ω ↦ Φ i (fun j : Fin n ↦ B_flip j i ω)) = S_bar := by
        ext i ω
        dsimp only [Φ, B_flip, S_bar]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [barB_def, truncB_def]
      rwa [heq] at hcomp
    have hE_compl_meas : ∀ i : Fin m, NullMeasurableSet (E i) μ := by
      intro i
      let c : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
      let μ₀ : ℝ := ∫ ω', truncB B n 0 0 ω' ∂μ
      have hS_ae : AEMeasurable (S_bar i) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ by
          have heq : (fun ω ↦ a j * barB μ B n i.1 j.1 ω) =
              fun ω ↦ a j * (truncFn c (B i.1 j.1 ω) - μ₀) := by
            ext ω; rw [barB_def, truncB_def]
          rw [heq]
          have hm_fn : Measurable (fun x : ℝ ↦ a j * (truncFn c x - μ₀)) :=
            measurable_const.mul ((measurable_truncFn c).sub measurable_const)
          exact hm_fn.comp_aemeasurable (hB_ae i.1 j.1)
      exact hS_ae.nullMeasurable measurableSet_Ioo
    have hprod_eq : μ.real (⋂ i : Fin m, (E i)ᶜ) = ∏ i : Fin m, μ.real (E i)ᶜ := by
      have hinter_eq : (⋂ i : Fin m, (E i)ᶜ) = ⋂ i ∈ (Finset.univ : Finset (Fin m)), (E i)ᶜ := by
        ext ω; simp
      have hmeas_prod := hrow_indep.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun _ ↦ (Set.Ioo ((1 - 2 * ε₁) * r) r)ᶜ)
        (fun _ _ ↦ measurableSet_Ioo.compl)
      have heq_set : ∀ i : Fin m, S_bar i ⁻¹' (Set.Ioo ((1 - 2 * ε₁) * r) r)ᶜ = (E i)ᶜ :=
        fun i ↦ rfl
      simp_rw [heq_set] at hmeas_prod
      rw [hinter_eq, measureReal_def, hmeas_prod, ENNReal.toReal_prod]
      rfl
    have hN4_le : 2 * (m : ℝ) ^ (-((3 : ℝ) / 4 * ε₁ ^ 2)) ≤ 1 / 2 := (hN₄ m hm_N4).le
    have hfactor_le : ∀ i : Fin m, μ.real (E i)ᶜ ≤
        Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)))) := fun i ↦ by
      have hlow := step4_row_good_prob_ge hB_ae hm3 hn3 hε₁_pos hε₁_le rfl hN4_le happrox i
      rw [measureReal_compl₀ (hE_compl_meas i), probReal_univ]
      have h1 : 1 - μ.real (E i) ≤ 1 - (1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)) :=
        by linarith
      exact h1.trans (by
        have ha1 := Real.add_one_le_exp (-((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2))))
        linarith)
    have hprod_le : (∏ _i : Fin m,
          Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2))))) =
        Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8 * ε₁ ^ 2))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nsmul, nsmul_eq_mul]
      congr 1
      calc (m : ℝ) * -((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)))
          = -((1 / 2 : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)))) := by ring
        _ = -((1 / 2 : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8 * ε₁ ^ 2)) := by
            rw [nat_mul_rpow_neg_one_sub hm1]
    calc μ.real Bad₄
        ≤ μ.real (⋂ i : Fin m, (E i)ᶜ) := measureReal_mono hsub4
      _ = ∏ i : Fin m, μ.real (E i)ᶜ := hprod_eq
      _ ≤ ∏ _i : Fin m, Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ (-(1 - (7 : ℝ) / 8 * ε₁ ^ 2)))) :=
          Finset.prod_le_prod₀ (fun i _ ↦ measureReal_nonneg) fun i _ ↦ hfactor_le i
      _ = Real.exp (-((1 / 2 : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8 * ε₁ ^ 2))) := hprod_le
      _ ≤ δ / 3 := (hN₅ m hm_N5).le
  -- Combine Steps 1, 3, and 4
  have hB0_int : Integrable (B 0 0) μ := (hmom4.mono_exponent (by norm_num)).integrable le_rfl
  have hsub_all : {ω | ε ≤ |((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) *
      rowSupNorm (fun i : Fin m ↦ S_B i ω) - 1|} ⊆ Bad₁ ∪ Bad₃ ∪ Bad₄ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Bad₁, Bad₃, Bad₄, Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨⟨h1, h3⟩, h4⟩ := hnot
    have hdiff : (fun i : Fin m ↦ S_B i ω - S_bar i ω) = fun i : Fin m ↦ S_tl i ω := by
      ext i
      dsimp only [S_B, S_bar, S_tl]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, sub_barB_eq_centTailB hB0_int hmean n i.1 j.1 ω]
    have htri1 : r⁻¹ * |rowSupNorm (fun i : Fin m ↦ S_B i ω) -
        rowSupNorm (fun i : Fin m ↦ S_bar i ω)| < ε₁ := by
      have hle := abs_rowSupNorm_sub_le (fun i : Fin m ↦ S_B i ω) (fun i : Fin m ↦ S_bar i ω)
      rw [hdiff] at hle
      have hr_inv_pos : 0 < r⁻¹ := inv_pos.mpr hr_pos
      calc r⁻¹ * |rowSupNorm (fun i : Fin m ↦ S_B i ω) - rowSupNorm (fun i : Fin m ↦ S_bar i ω)|
          ≤ r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_tl i ω) :=
            mul_le_mul_of_nonneg_left hle hr_inv_pos.le
        _ < r⁻¹ * (ε₁ * r) := mul_lt_mul_of_pos_left h1 hr_inv_pos
        _ = ε₁ := by field_simp [hr_pos.ne']
    have hbar_bounds : |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) - 1| < 2 * ε₁ := by
      have hlow : 1 - 2 * ε₁ < r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) := by
        calc 1 - 2 * ε₁ = r⁻¹ * ((1 - 2 * ε₁) * r) := by field_simp [hr_pos.ne']
          _ < r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) :=
              mul_lt_mul_of_pos_left h4 (inv_pos.mpr hr_pos)
      have hup : r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) < 1 + ε₁ := by
        calc r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω)
            < r⁻¹ * ((1 + ε₁) * r) := mul_lt_mul_of_pos_left h3 (inv_pos.mpr hr_pos)
          _ = 1 + ε₁ := by field_simp [hr_pos.ne']
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have htri2 : |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_B i ω) - 1| < 3 * ε₁ := by
      calc |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_B i ω) - 1|
          = |(r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_B i ω) -
              r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω)) +
              (r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) - 1)| := by ring_nf
        _ ≤ |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_B i ω) -
              r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω)| +
              |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) - 1| := abs_add_le _ _
        _ = r⁻¹ * |rowSupNorm (fun i : Fin m ↦ S_B i ω) -
              rowSupNorm (fun i : Fin m ↦ S_bar i ω)| +
              |r⁻¹ * rowSupNorm (fun i : Fin m ↦ S_bar i ω) - 1| := by
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        _ < ε₁ + 2 * ε₁ := add_lt_add htri1 hbar_bounds
        _ = 3 * ε₁ := by ring
    simp only [Set.mem_ofPred_eq] at hω
    rw [hscale_eq] at hω
    linarith
  calc μ.real {ω | ε ≤ |((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) *
        rowSupNorm (fun i : Fin m ↦ S_B i ω) - 1|}
      ≤ μ.real (Bad₁ ∪ Bad₃ ∪ Bad₄) := measureReal_mono hsub_all
    _ ≤ μ.real (Bad₁ ∪ Bad₃) + μ.real Bad₄ := measureReal_union_le _ _
    _ ≤ (μ.real Bad₁ + μ.real Bad₃) + μ.real Bad₄ := add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (δ / 3 + δ / 3) + δ / 3 := add_le_add (add_le_add hBad₁_le hBad₃_le) hBad₄_le
    _ = δ := by ring

/-- **Proposition `p.A1` (Deterministic Weights, `rowSupNorm` form)**:
for i.i.d. centered unit-variance random variables `B i j` with finite fourth moment and
deterministic weights `a n j` satisfying `∑ j, (a n j)^2 = n`, `|a n j| ≤ n^(1/20)`, and
`(∑ j, (a n j)^4) / ((log n)^2 * n) → 0`, the normalized maximum absolute weighted row sum
converges in probability to `1` along balanced regimes `m ≍ n → ∞`. -/
theorem tendstoInProbBalanced_max_abs_weighted_rowSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4 : MemLp (B 0 0) 4 μ)
    (a : ℕ → ℕ → ℝ)
    (ha_sq : ∀ n : ℕ, ∑ j : Fin n, (a n j.1) ^ 2 = (n : ℝ))
    (ha_bdd : ∀ (n : ℕ) (j : Fin n), |a n j.1| ≤ (n : ℝ) ^ ((1 : ℝ) / 20))
    (ha_fourth : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j : Fin n, (a n j.1) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)))
      Filter.atTop (nhds 0)) :
    TendstoInProbBalanced μ
      (fun (dims : Fin 2 → ℕ) ω ↦
        ((2 : ℝ) * (dims 1 : ℝ) * Real.log (dims 0 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          rowSupNorm (fun i : Fin (dims 0) ↦ ∑ j : Fin (dims 1), a (dims 1) j.1 * B i.1 j.1 ω))
      (fun _ ↦ 1) := by
  rw [tendstoInProbBalanced_iff]
  intro C ε hε δ hδ
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨η, hη_pos, N₀, _, hN₀⟩ :=
    exists_eta_max_abs_weighted_rowSum_prob_le hindep hiid hmean hvar hmom4 hC'_pos hε hδ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ha_fourth).2 η hη_pos)
  refine ⟨max N₀ N₁, fun dims hdims hbal ↦ ?_⟩
  have hm_N0 : N₀ ≤ dims 0 := (le_max_left N₀ N₁).trans (hdims 0)
  have hn_N0 : N₀ ≤ dims 1 := (le_max_left N₀ N₁).trans (hdims 1)
  have hn_N1 : N₁ ≤ dims 1 := (le_max_right N₀ N₁).trans (hdims 1)
  have hmCn : (dims 0 : ℝ) ≤ C' * (dims 1 : ℝ) :=
    (hbal 0 1).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))
  have hnCm : (dims 1 : ℝ) ≤ C' * (dims 0 : ℝ) :=
    (hbal 1 0).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))
  exact hN₀ hm_N0 hn_N0 hmCn hnCm (fun j ↦ a (dims 1) j.1) (ha_sq (dims 1))
    (ha_bdd (dims 1)) (hN₁ (dims 1) hn_N1).le

/-- **Proposition `p.A1` (Deterministic Weights, `Finset.univ.sup'` form)**:
equivalent `Finset.univ.sup'` formulation of `tendstoInProbBalanced_max_abs_weighted_rowSum`. -/
theorem tendstoInProbBalanced_sup'_abs_weighted_rowSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4 : MemLp (B 0 0) 4 μ)
    (a : ℕ → ℕ → ℝ)
    (ha_sq : ∀ n : ℕ, ∑ j : Fin n, (a n j.1) ^ 2 = (n : ℝ))
    (ha_bdd : ∀ (n : ℕ) (j : Fin n), |a n j.1| ≤ (n : ℝ) ^ ((1 : ℝ) / 20))
    (ha_fourth : Filter.Tendsto
      (fun n : ℕ ↦ (∑ j : Fin n, (a n j.1) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)))
      Filter.atTop (nhds 0)) :
    TendstoInProbBalanced μ
      (fun (dims : Fin 2 → ℕ) ω ↦
        if hm : 1 ≤ dims 0 then
          ((2 : ℝ) * (dims 1 : ℝ) * Real.log (dims 0 : ℝ)) ^ (-(1 / 2 : ℝ)) *
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
              (fun i : Fin (dims 0) ↦ |∑ j : Fin (dims 1), a (dims 1) j.1 * B i.1 j.1 ω|)
        else 0)
      (fun _ ↦ 1) := by
  refine (tendstoInProbBalanced_max_abs_weighted_rowSum hindep hiid hmean hvar hmom4 a ha_sq
    ha_bdd ha_fourth).congr_of_le (N₀ := 1) fun dims hdims ↦ ?_
  ext ω
  have hm : 1 ≤ dims 0 := hdims 0
  simp only [hm, ↓reduceDIte, rowSupNorm_eq_sup' hm]

/-- Conditional finite-sample moderate-deviation bound for random weight vectors `a : Fin n → Ω → ℝ`
independent of the `m × n` top-left submatrix of `B` (used for `\label{r.random.coefs}` and
`\label{t.P1}`). -/
theorem exists_eta_max_abs_random_weighted_rowSum_prob_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4 : MemLp (B 0 0) 4 μ)
    {C ε δ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∃ N : ℕ, 3 ≤ N ∧
      ∀ ⦃m n : ℕ⦄, N ≤ m → N ≤ n → (m : ℝ) ≤ C * (n : ℝ) → (n : ℝ) ≤ C * (m : ℝ) →
        ∀ (a : Fin n → Ω → ℝ),
          (∀ j : Fin n, AEMeasurable (a j) μ) →
          IndepFun (fun ω (ij : Fin m × Fin n) ↦ B ij.1.1 ij.2.1 ω)
            (fun ω (j : Fin n) ↦ a j ω) μ →
          μ.real {ω | ε ≤ |((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ)) *
            rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, a j ω * B i.1 j.1 ω) - 1|} ≤
            δ + μ.real {ω | ¬ (∑ j : Fin n, (a j ω) ^ 2 = (n : ℝ) ∧
              (∀ j : Fin n, |a j ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
              (∑ j : Fin n, (a j ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η)} := by
  obtain ⟨η, hη_pos, N, hN_ge3, hdet⟩ :=
    exists_eta_max_abs_weighted_rowSum_prob_le hindep hiid hmean hvar hmom4 hC hε hδ
  refine ⟨η, hη_pos, N, hN_ge3, fun m n hm hn hmCn hnCm a ha_ae hind ↦ ?_⟩
  let X : Ω → (Fin m × Fin n → ℝ) := fun ω ij ↦ B ij.1.1 ij.2.1 ω
  let Y : Ω → (Fin n → ℝ) := fun ω j ↦ a j ω
  have hX_ae : AEMeasurable X μ :=
    aemeasurable_pi_iff.mpr fun ij ↦ (hiid ij.1.1 ij.2.1).aemeasurable_fst
  have hY_ae : AEMeasurable Y μ := aemeasurable_pi_iff.mpr ha_ae
  let s : ℝ := ((2 : ℝ) * (n : ℝ) * Real.log (m : ℝ)) ^ (-(1 / 2 : ℝ))
  let F : (Fin m × Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z ↦
    |s * rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, z.2 j * z.1 (i, j)) - 1|
  have hF_cont : Continuous F := by
    refine Continuous.abs ((continuous_const.mul ((continuous_rowSupNorm m).comp ?_)).sub
      continuous_const)
    fun_prop
  let E : Set ((Fin m × Fin n → ℝ) × (Fin n → ℝ)) := F ⁻¹' Set.Ici ε
  have hE_meas : MeasurableSet E := (isClosed_Ici.preimage hF_cont).measurableSet
  let G : Set (Fin n → ℝ) := {w | ∑ j : Fin n, (w j) ^ 2 = (n : ℝ) ∧
    (∀ j : Fin n, |w j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
    (∑ j : Fin n, (w j) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η}
  have hG_meas : MeasurableSet G := by
    have hc1 : Continuous (fun w : Fin n → ℝ ↦ ∑ j : Fin n, (w j) ^ 2) := by fun_prop
    have h1 : MeasurableSet {w : Fin n → ℝ | ∑ j : Fin n, (w j) ^ 2 = (n : ℝ)} :=
      (isClosed_eq hc1 continuous_const).measurableSet
    have h2 : MeasurableSet {w : Fin n → ℝ | ∀ j : Fin n, |w j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)} := by
      have heq : {w : Fin n → ℝ | ∀ j : Fin n, |w j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)} =
          ⋂ j : Fin n, {w : Fin n → ℝ | |w j| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)} := by
        ext w; simp
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ ?_
      exact (isClosed_Iic.preimage (continuous_abs.comp (continuous_apply j))).measurableSet
    have hc3 : Continuous (fun w : Fin n → ℝ ↦
        (∑ j : Fin n, (w j) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ))) := by fun_prop
    have h3 : MeasurableSet {w : Fin n → ℝ |
        (∑ j : Fin n, (w j) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η} :=
      (isClosed_Iic.preimage hc3).measurableSet
    exact h1.inter (h2.inter h3)
  let EG : Set ((Fin m × Fin n → ℝ) × (Fin n → ℝ)) := E ∩ (Set.univ ×ˢ G)
  have hEG_meas : MeasurableSet EG := hE_meas.inter (MeasurableSet.univ.prod hG_meas)
  have hsub : {ω | ε ≤ |s * rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, a j ω * B i.1 j.1 ω) - 1|} ⊆
      ((fun ω ↦ (X ω, Y ω)) ⁻¹' EG) ∪ (Y ⁻¹' Gᶜ) := by
    intro ω hω
    by_cases hY : Y ω ∈ G
    · left
      exact ⟨hω, ⟨Set.mem_univ _, hY⟩⟩
    · exact Or.inr hY
  let νX : Measure (Fin m × Fin n → ℝ) := μ.map X
  let νY : Measure (Fin n → ℝ) := μ.map Y
  have hνX_prob : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff hX_ae).mpr ‹_›
  have hνY_prob : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hY_ae).mpr ‹_›
  have hprod_eq : μ.map (fun ω ↦ (X ω, Y ω)) = νX.prod νY :=
    hind.map_prod_eq_prod_map_map hX_ae hY_ae
  have hslice_le : ∀ w : Fin n → ℝ, νX ((fun x ↦ (x, w)) ⁻¹' EG) ≤ ENNReal.ofReal δ := by
    intro w
    by_cases hw : w ∈ G
    · have hpre : (fun x ↦ (x, w)) ⁻¹' EG = (fun x ↦ (x, w)) ⁻¹' E := by
        ext x; simp [EG, hw]
      have hx_meas : MeasurableSet ((fun x ↦ (x, w)) ⁻¹' E) :=
        (measurable_id.prodMk measurable_const) hE_meas
      rw [hpre, Measure.map_apply_of_aemeasurable hX_ae hx_meas]
      have hdet_w := hdet hm hn hmCn hnCm w hw.1 hw.2.1 hw.2.2
      have hpre_eq : X ⁻¹' ((fun x ↦ (x, w)) ⁻¹' E) =
          {ω | ε ≤ |s * rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, w j * B i.1 j.1 ω) - 1|} := rfl
      rw [hpre_eq]
      rw [measureReal_def] at hdet_w
      calc μ {ω | ε ≤ |s * rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, w j * B i.1 j.1 ω) - 1|}
          = ENNReal.ofReal (μ {ω | ε ≤ |s * rowSupNorm (fun i : Fin m ↦
              ∑ j : Fin n, w j * B i.1 j.1 ω) - 1|}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdet_w
    · have hpre : (fun x ↦ (x, w)) ⁻¹' EG = ∅ := by
        ext x; simp [EG, hw]
      rw [hpre, measure_empty]
      exact bot_le
  have hEG_prob : μ.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' EG) ≤ δ := by
    have hmeas_EG : μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' EG) ≤ ENNReal.ofReal δ := by
      rw [← Measure.map_apply_of_aemeasurable (hX_ae.prodMk hY_ae) hEG_meas, hprod_eq,
        Measure.prod_apply_symm hEG_meas]
      calc ∫⁻ w, νX ((fun x ↦ (x, w)) ⁻¹' EG) ∂νY
          ≤ ∫⁻ _, ENNReal.ofReal δ ∂νY := lintegral_mono hslice_le
        _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_EG).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hYc_eq : Y ⁻¹' Gᶜ = {ω | ¬ (∑ j : Fin n, (a j ω) ^ 2 = (n : ℝ) ∧
      (∀ j : Fin n, |a j ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
      (∑ j : Fin n, (a j ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η)} := rfl
  calc μ.real {ω | ε ≤ |s * rowSupNorm (fun i : Fin m ↦ ∑ j : Fin n, a j ω * B i.1 j.1 ω) - 1|}
      ≤ μ.real (((fun ω ↦ (X ω, Y ω)) ⁻¹' EG) ∪ (Y ⁻¹' Gᶜ)) := measureReal_mono hsub
    _ ≤ μ.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' EG) + μ.real (Y ⁻¹' Gᶜ) := measureReal_union_le _ _
    _ ≤ δ + μ.real (Y ⁻¹' Gᶜ) := add_le_add hEG_prob le_rfl
    _ = δ + μ.real {ω | ¬ (∑ j : Fin n, (a j ω) ^ 2 = (n : ℝ) ∧
          (∀ j : Fin n, |a j ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
          (∑ j : Fin n, (a j ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η)} := by
        rw [hYc_eq]

/-- **Remark `r.random.coefs` (Random Weights Independent of `B`)**:
if random weights `a n j` are independent of `B` and satisfy `∑ j, (a n j ω)^2 = n` a.s.,
`P [2 * n^(-1/20) * max_{j} |a n j| ≤ 1] → 1`, and
`(∑ j, (a n j)^4) / ((log n)^2 * n) → 0` in probability, then the normalized maximum absolute
weighted row sum converges in probability to `1` along balanced regimes `m ≍ n → ∞`. -/
theorem tendstoInProbBalanced_max_abs_random_weighted_rowSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hiid : ∀ i j, IdentDistrib (B i j) (B 0 0) μ μ)
    (hmean : ∫ ω, B 0 0 ω ∂μ = 0)
    (hvar : ∫ ω, (B 0 0 ω) ^ 2 ∂μ = 1)
    (hmom4 : MemLp (B 0 0) 4 μ)
    (a : ℕ → ℕ → Ω → ℝ)
    (ha_meas : ∀ n j, AEMeasurable (a n j) μ)
    (ha_indep : IndepFun (fun ω (ij : ℕ × ℕ) ↦ B ij.1 ij.2 ω)
      (fun ω (nj : ℕ × ℕ) ↦ a nj.1 nj.2 ω) μ)
    (ha_sq : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∑ j : Fin n, (a n j.1 ω) ^ 2 = (n : ℝ))
    (ha_bdd : Filter.Tendsto
      (fun n : ℕ ↦ μ.real {ω | ¬ (∀ j : Fin n,
        2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * |a n j.1 ω| ≤ 1)})
      Filter.atTop (nhds 0))
    (ha_fourth : ∀ ε' > 0, Filter.Tendsto
      (fun n : ℕ ↦ μ.real {ω |
        ε' ≤ (∑ j : Fin n, (a n j.1 ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ))})
      Filter.atTop (nhds 0)) :
    TendstoInProbBalanced μ
      (fun (dims : Fin 2 → ℕ) ω ↦
        ((2 : ℝ) * (dims 1 : ℝ) * Real.log (dims 0 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          rowSupNorm (fun i : Fin (dims 0) ↦
            ∑ j : Fin (dims 1), a (dims 1) j.1 ω * B i.1 j.1 ω))
      (fun _ ↦ 1) := by
  rw [tendstoInProbBalanced_iff]
  intro C ε hε δ hδ
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨η, hη_pos, N₀, hN₀_ge3, hN₀⟩ :=
    exists_eta_max_abs_random_weighted_rowSum_prob_le hindep hiid hmean hvar hmom4
      hC'_pos hε (half_pos hδ)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp ha_bdd).2 (δ / 4) (by positivity))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((tendsto_order.mp (ha_fourth η hη_pos)).2 (δ / 4) (by positivity))
  refine ⟨max N₀ (max N₁ N₂), fun dims hdims hbal ↦ ?_⟩
  let m : ℕ := dims 0
  let n : ℕ := dims 1
  have hm_N0 : N₀ ≤ m := (le_max_left N₀ _).trans (hdims 0)
  have hn_N0 : N₀ ≤ n := (le_max_left N₀ _).trans (hdims 1)
  have hn_N1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right N₀ _)).trans (hdims 1)
  have hn_N2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right N₀ _)).trans (hdims 1)
  have hn1 : 1 ≤ n := by omega
  have hmCn : (m : ℝ) ≤ C' * (n : ℝ) :=
    (hbal 0 1).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))
  have hnCm : (n : ℝ) ≤ C' * (m : ℝ) :=
    (hbal 1 0).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg _))
  have hind_mn : IndepFun (fun ω (ij : Fin m × Fin n) ↦ B ij.1.1 ij.2.1 ω)
      (fun ω (j : Fin n) ↦ a n j.1 ω) μ := by
    let φ : (ℕ × ℕ → ℝ) → (Fin m × Fin n → ℝ) := fun f ij ↦ f (ij.1.1, ij.2.1)
    let ψ : (ℕ × ℕ → ℝ) → (Fin n → ℝ) := fun g j ↦ g (n, j.1)
    have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact ha_indep.comp hφ hψ
  have hrand := hN₀ hm_N0 hn_N0 hmCn hnCm (fun j : Fin n ↦ a n j.1)
    (fun j ↦ ha_meas n j.1) hind_mn
  let E_sq : Set Ω := {ω | ∑ j : Fin n, (a n j.1 ω) ^ 2 ≠ (n : ℝ)}
  let E_bdd : Set Ω := {ω | ¬ (∀ j : Fin n, 2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * |a n j.1 ω| ≤ 1)}
  let E_4 : Set Ω := {ω | η ≤ (∑ j : Fin n, (a n j.1 ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ))}
  have hsub_bad : {ω | ¬ (∑ j : Fin n, (a n j.1 ω) ^ 2 = (n : ℝ) ∧
      (∀ j : Fin n, |a n j.1 ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
      (∑ j : Fin n, (a n j.1 ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η)} ⊆
      E_sq ∪ E_bdd ∪ E_4 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, E_sq, E_bdd, E_4, Set.mem_ofPred_eq, not_not,
      not_le, ne_eq] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    have h2' : ∀ j : Fin n, |a n j.1 ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := fun j ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hp_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hn_pos _
      have hj := h2 j
      have hmul : 2 * |a n j.1 ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
        calc 2 * |a n j.1 ω|
            = 2 * ((n : ℝ) ^ (-(1 / 20 : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 20)) * |a n j.1 ω| := by
              rw [← Real.rpow_add hn_pos]; norm_num
          _ = (2 * (n : ℝ) ^ (-(1 / 20 : ℝ)) * |a n j.1 ω|) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
              ring
          _ ≤ 1 * (n : ℝ) ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right hj hp_pos.le
          _ = (n : ℝ) ^ ((1 : ℝ) / 20) := one_mul _
      linarith [abs_nonneg (a n j.1 ω)]
    exact hω ⟨h1, h2', h3.le⟩
  have hE_sq_zero : μ.real E_sq = 0 := by
    rw [measureReal_def, ae_iff.mp (ha_sq n), ENNReal.toReal_zero]
  have hE_bdd_le : μ.real E_bdd ≤ δ / 4 := (hN₁ n hn_N1).le
  have hE_4_le : μ.real E_4 ≤ δ / 4 := (hN₂ n hn_N2).le
  have hbad_le : μ.real {ω | ¬ (∑ j : Fin n, (a n j.1 ω) ^ 2 = (n : ℝ) ∧
      (∀ j : Fin n, |a n j.1 ω| ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) ∧
      (∑ j : Fin n, (a n j.1 ω) ^ 4) / ((Real.log (n : ℝ)) ^ 2 * (n : ℝ)) ≤ η)} ≤ δ / 2 := by
    calc μ.real _ ≤ μ.real (E_sq ∪ E_bdd ∪ E_4) := measureReal_mono hsub_bad
      _ ≤ μ.real (E_sq ∪ E_bdd) + μ.real E_4 := measureReal_union_le _ _
      _ ≤ (μ.real E_sq + μ.real E_bdd) + μ.real E_4 := add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (0 + δ / 4) + δ / 4 := by linarith
      _ = δ / 2 := by ring
  exact hrand.trans (by linarith)

end ModerateDeviation

end Papers.arxiv_2502_06711
