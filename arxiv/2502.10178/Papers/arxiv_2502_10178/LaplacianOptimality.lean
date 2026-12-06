module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2502_10178.LaplacianBridge

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Bayesian Cross-Entropy Optimality of Add-`β` Laplacian Smoothing

Proves the product Dirichlet–Beta marginal formula for `seqMarginalWeight`, derives the Bayesian
posterior `posteriorNextOneProb` and identifies it with `laplacianProb` for any kernel-independent
initial distribution `ν` (and `PMF.uniformFintype`), establishes the KL excess-loss decomposition,
and proves optimality of Laplacian smoothing on interior `(0, 1)` predictors and in `ℝ≥0∞`.

## Main declarations

- `seqMarginalWeight_eq_prod_beta`, `seqMarginalWeight_pos_of_le`, `seqMarginalWeight_pos_of_pos`,
  `seqMarginalWeight_uniform_pos`.
- `posteriorNextOneProb`, `posteriorNextOneProb_mem_Icc`, `posteriorNextOneProb_eq_laplacianProb`,
  `posteriorNextOneProb_uniform_eq_laplacianProb`, `posteriorNextOneProb_uniform_lt_eq_half`,
  `posteriorNextPMF`.
- `bayesianStepCrossEntropy`, `bayesianCrossEntropyLoss`,
  `bayesianStepCrossEntropy_eq_integral_orderKChainLaw`,
  `bayesianCrossEntropyLoss_eq_entropy_add_kl`, `excess_cross_entropy_eq_expected_kl`.
- `add_beta_minimizes_cross_entropy`, `uniformLaplacianPredictor`,
  `add_beta_minimizes_cross_entropy_uniform`, `add_beta_minimizes_cross_entropy_order_one`.
- `bayesianStepCrossEntropyENN`, `bayesianCrossEntropyLossENN`,
  `bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy`,
  `bayesianCrossEntropyLossENN_eq_ofReal_bayesianCrossEntropyLoss`,
  `add_beta_minimizes_cross_entropy_enn`, `add_beta_minimizes_cross_entropy_enn_Icc`,
  `exists_nonvacuous_laplacian_optimality`.

## Source correspondence

From `arXiv:2502.10178`:
- `background.tex`:
  Bayesian next-token cross-entropy loss and optimal add-`β` estimator.
- `theory.tex` (`Section 4.2` Remark): KL divergence as excess cross-entropy penalty.
- `appendix.tex`: proof of Laplacian smoothing optimality and its
  extension to arbitrary kernel-independent initial distributions.

## Formalization notes

None in this module; see `Papers/arxiv_2502_10178/README.md` (`## Formalization Notes`) for
notes on `theory.tex` and `appendix.tex`.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Dirichlet–Beta marginal factorization and positivity -/

private lemma ae_row_Icc_dirichletKernelPrior (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ P ∂dirichletKernelPrior k β, ∀ u : Fin k → Bool, P u 1 ∈ Set.Icc (0 : ℝ) 1 := by
  let μrow := TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)
  have : IsProbabilityMeasure μrow :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  rw [dirichletKernelPrior_def, ae_all_iff]
  intro u
  have hrow : ∀ᵐ v ∂μrow, v 1 ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure,
      TauCeti.Probability.ae_sum_eq_one_dirichletMeasure] with v hpos hsum
    rw [Fin.sum_univ_two] at hsum
    exact ⟨(hpos 1).le, by linarith [hpos 0]⟩
  exact (measurePreserving_eval (fun _ : Fin k → Bool ↦ μrow) u).quasiMeasurePreserving.ae hrow

private lemma integral_dirichletRow_pow (β : ℝ) (hβ : 0 < β) (n₁ n₀ : ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin 2), (v 1) ^ n₁ * (1 - v 1) ^ n₀
      ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β) =
      ProbabilityTheory.beta (β + n₁) (β + n₀) / ProbabilityTheory.beta β β := by
  let eval1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 1
  have hmap : (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)).map eval1 =
      betaMeasure β β := by
    have h := TauCeti.Probability.map_eval_dirichletMeasure (ι := Fin 2)
      (a := fun _ : Fin 2 ↦ β) (fun _ ↦ hβ) 1
    rwa [show (∑ j : Fin 2 with j ≠ (1 : Fin 2), β) = β by
      rw [show (Finset.univ.filter fun j : Fin 2 ↦ j ≠ 1) = {0} by decide,
        Finset.sum_singleton]] at h
  have hmeas : AEMeasurable eval1 (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.aemeasurable
  have hcont : Continuous (fun q : ℝ ↦ q ^ n₁ * (1 - q) ^ n₀) :=
    (continuous_id.pow n₁).mul ((continuous_const.sub continuous_id).pow n₀)
  have hint :
      ∫ v : EuclideanSpace ℝ (Fin 2), (v 1) ^ n₁ * (1 - v 1) ^ n₀
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β) =
      ∫ q : ℝ, q ^ (n₁ : ℝ) * (1 - q) ^ (n₀ : ℝ) ∂betaMeasure β β := by
    rw [← hmap, (integral_map hmeas hcont.aestronglyMeasurable).symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [Real.rpow_natCast, Real.rpow_natCast])
  rw [hint]
  exact TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hβ hβ
    (by positivity) (by positivity)

/-- Product Beta-function formula for `seqMarginalWeight` when `k ≤ t` and `0 < β`. -/
theorem seqMarginalWeight_eq_prod_beta {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) :
    seqMarginalWeight k ν β t x =
      (ν (firstContext k t hkt x)).toReal *
        ∏ u : Fin k → Bool,
          ProbabilityTheory.beta (β + transitionCount k t x u true)
            (β + transitionCount k t x u false) / ProbabilityTheory.beta β β := by
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure (fun _ : Fin 2 ↦ β)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ hβ
  have hae : ∀ᵐ P ∂dirichletKernelPrior k β, markovSeqWeight k ν P t x =
      (ν (firstContext k t hkt x)).toReal * ∏ u : Fin k → Bool,
        (P u 1) ^ transitionCount k t x u true * (1 - P u 1) ^ transitionCount k t x u false := by
    filter_upwards [ae_row_Icc_dirichletKernelPrior k hβ] with P hP
    exact markovSeqWeight_eq_prod_counts hkt ν hP x
  rw [seqMarginalWeight_def, integral_congr_ae hae, integral_const_mul, dirichletKernelPrior_def]
  congr 1
  rw [integral_fintype_prod_eq_prod (fun u (v : EuclideanSpace ℝ (Fin 2)) ↦
    (v 1) ^ transitionCount k t x u true * (1 - v 1) ^ transitionCount k t x u false)]
  exact Finset.prod_congr rfl fun u _ ↦
    integral_dirichletRow_pow β hβ (transitionCount k t x u true) (transitionCount k t x u false)

/-- Strict positivity of `seqMarginalWeight` for `k ≤ t` when `ν` gives `firstContext` positive
mass. -/
lemma seqMarginalWeight_pos_of_le {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) (hν : 0 < (ν (firstContext k t hkt x)).toReal) :
    0 < seqMarginalWeight k ν β t x := by
  rw [seqMarginalWeight_eq_prod_beta hkt ν hβ x]
  exact mul_pos hν (Finset.prod_pos fun u _ ↦
    div_pos (ProbabilityTheory.beta_pos (by positivity) (by positivity))
      (ProbabilityTheory.beta_pos hβ hβ))

/-- Strict positivity of `seqMarginalWeight` for every length `t` when `ν` has full support. -/
lemma seqMarginalWeight_pos_of_pos (k : ℕ) (ν : PMF (Fin k → Bool))
    (hν : ∀ u : Fin k → Bool, 0 < (ν u).toReal) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Bool) :
    0 < seqMarginalWeight k ν β t x := by
  by_cases hkt : k ≤ t
  · exact seqMarginalWeight_pos_of_le hkt ν hβ x (hν _)
  · have : IsProbabilityMeasure (dirichletKernelPrior k β) :=
      isProbabilityMeasure_dirichletKernelPrior k hβ
    rw [seqMarginalWeight_def]
    simp_rw [fun P ↦ markovSeqWeight_lt (lt_of_not_ge hkt) ν P x, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    let u₀ : Fin k → Bool := fun j ↦ if hj : j.1 < t then x ⟨j.1, hj⟩ else false
    have hu₀ : ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i := fun i ↦ by
      dsimp only [u₀]; split_ifs with hj <;> [rfl; exact absurd i.2 hj]
    calc
      0 < (ν u₀).toReal := hν u₀
      _ = if ∀ i : Fin t, u₀ ⟨i.1, by omega⟩ = x i then (ν u₀).toReal else 0 :=
        (ite_eq_left_iff.mpr fun h ↦ absurd hu₀ h).symm
      _ ≤ ∑ u : Fin k → Bool,
          if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0 :=
        Finset.single_le_sum (f := fun u : Fin k → Bool ↦
          if ∀ i : Fin t, u ⟨i.1, by omega⟩ = x i then (ν u).toReal else 0)
          (fun u _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ u₀)

/-- Strict positivity of `seqMarginalWeight` under the uniform initial distribution. -/
lemma seqMarginalWeight_uniform_pos (k : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℕ) (x : Fin t → Bool) :
    0 < seqMarginalWeight k (PMF.uniformFintype (Fin k → Bool)) β t x := by
  refine seqMarginalWeight_pos_of_pos k _ (fun u ↦ ?_) hβ t x
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; positivity

/-! ### Bayesian posterior prediction and identification with Laplacian smoothing -/

/-- Bayesian posterior predictive probability `ℙ(x_{t+1} = 1 | x_1^t)` under `Dir(β · 1)`. -/
noncomputable def posteriorNextOneProb (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) : ℝ :=
  seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) / seqMarginalWeight k ν β t x

lemma posteriorNextOneProb_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) :
    posteriorNextOneProb k ν β t x =
      seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) / seqMarginalWeight k ν β t x := by rfl

/-- The posterior predictive probability always lies in `[0, 1]`. -/
lemma posteriorNextOneProb_mem_Icc (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) :
    posteriorNextOneProb k ν β t x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [posteriorNextOneProb_def]
  have hden := seqMarginalWeight_nonneg k ν β t x
  refine ⟨div_nonneg (seqMarginalWeight_nonneg k ν β (t + 1) (Fin.snoc x true)) hden, ?_⟩
  rcases eq_or_lt_of_le hden with hd0 | hdpos
  · rw [← hd0, div_zero]; norm_num
  · rw [div_le_one hdpos]
    linarith [seqMarginalWeight_snoc_sum k ν hβ t x,
      seqMarginalWeight_nonneg k ν β (t + 1) (Fin.snoc x false)]

/-- Complement identity `1 - posteriorNextOneProb` when `seqMarginalWeight k ν β t x > 0`. -/
lemma one_sub_posteriorNextOneProb (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) (hx : 0 < seqMarginalWeight k ν β t x) :
    1 - posteriorNextOneProb k ν β t x =
      seqMarginalWeight k ν β (t + 1) (Fin.snoc x false) / seqMarginalWeight k ν β t x := by
  rw [posteriorNextOneProb_def, one_sub_div hx.ne', ← seqMarginalWeight_snoc_sum k ν hβ t x]; ring

/-- Equality between the Bayesian posterior predictive probability and `laplacianProb` for any
initial distribution `ν` independent of `P` placing positive mass on `firstContext`
(`appendix.tex:41-56`). -/
theorem posteriorNextOneProb_eq_laplacianProb {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) (hν : 0 < (ν (firstContext k t hkt x)).toReal) :
    posteriorNextOneProb k ν β t x = laplacianProb k t hkt β x true := by
  rw [posteriorNextOneProb_def,
    seqMarginalWeight_eq_prod_beta (Nat.le_succ_of_le hkt) ν hβ (Fin.snoc x true),
    seqMarginalWeight_eq_prod_beta hkt ν hβ x, firstContext_snoc hkt x true,
    mul_div_mul_left _ _ hν.ne', ← Finset.prod_div_distrib]
  have hprod_ne : ∀ u : Fin k → Bool,
      ProbabilityTheory.beta (β + transitionCount k t x u true)
        (β + transitionCount k t x u false) / ProbabilityTheory.beta β β ≠ 0 := fun u ↦
    div_ne_zero (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne'
      (ProbabilityTheory.beta_pos hβ hβ).ne'
  have hterm : ∀ u : Fin k → Bool,
      (ProbabilityTheory.beta (β + transitionCount k (t + 1) (Fin.snoc x true) u true)
          (β + transitionCount k (t + 1) (Fin.snoc x true) u false) /
        ProbabilityTheory.beta β β) /
      (ProbabilityTheory.beta (β + transitionCount k t x u true)
          (β + transitionCount k t x u false) /
        ProbabilityTheory.beta β β) =
      if u = lastContext k t hkt x then laplacianProb k t hkt β x true else 1 := fun u ↦ by
    rw [transitionCount_snoc_eq hkt x true u true, transitionCount_snoc_eq hkt x true u false]
    by_cases hu : u = lastContext k t hkt x
    · subst hu
      simp only [and_true, ↓reduceIte, Bool.false_eq_true, and_false, Nat.cast_add, Nat.cast_one]
      rw [div_div_div_cancel_right₀ (ProbabilityTheory.beta_pos hβ hβ).ne',
        show β + ((transitionCount k t x (lastContext k t hkt x) true : ℝ) + 1) =
          (β + (transitionCount k t x (lastContext k t hkt x) true : ℝ)) + 1 by ring,
        ProbabilityTheory.beta_add_one_left (by positivity) (by positivity), mul_div_assoc,
        div_self (ProbabilityTheory.beta_pos (by positivity) (by positivity)).ne', mul_one,
        laplacianProb_def, contextCount_def]
      push_cast; ring_nf
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hu),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hu), div_self (hprod_ne u),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
  simp_rw [hterm, Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Under `PMF.uniformFintype (Fin k → Bool)`, the Bayesian posterior equals `laplacianProb` for
all `k ≤ t`. -/
theorem posteriorNextOneProb_uniform_eq_laplacianProb {k t : ℕ} (hkt : k ≤ t) {β : ℝ}
    (hβ : 0 < β) (x : Fin t → Bool) :
    posteriorNextOneProb k (PMF.uniformFintype (Fin k → Bool)) β t x =
      laplacianProb k t hkt β x true := by
  refine posteriorNextOneProb_eq_laplacianProb hkt _ hβ x ?_
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]; positivity

/-- Under `PMF.uniformFintype`, for prefixes shorter than `k` (`t < k`) the Bayesian posterior
predictive probability equals `1 / 2`. -/
theorem posteriorNextOneProb_uniform_lt_eq_half {k t : ℕ} (hlt : t < k) {β : ℝ} (hβ : 0 < β)
    (x : Fin t → Bool) :
    posteriorNextOneProb k (PMF.uniformFintype (Fin k → Bool)) β t x = 2⁻¹ := by
  let ν := PMF.uniformFintype (Fin k → Bool)
  have heq_wt : seqMarginalWeight k ν β (t + 1) (Fin.snoc x false) =
      seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) := by
    by_cases htk : t + 1 = k
    · have hconst : ∀ b P, markovSeqWeight k ν P (t + 1) (Fin.snoc x b) =
          (Fintype.card (Fin k → Bool) : ℝ)⁻¹ := fun b P ↦ by
        rw [markovSeqWeight_ge (by omega : k ≤ t + 1),
          Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by omega)), mul_one,
          PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [seqMarginalWeight_def, hconst]
    · let τ : (Fin k → Bool) ≃ (Fin k → Bool) :=
        { toFun := fun u j ↦ if j.1 = t then !u j else u j
          invFun := fun u j ↦ if j.1 = t then !u j else u j
          left_inv := fun u ↦ funext fun j ↦ by dsimp only; split_ifs <;> simp
          right_inv := fun u ↦ funext fun j ↦ by dsimp only; split_ifs <;> simp }
      have hsum_eq : ∀ P, markovSeqWeight k ν P (t + 1) (Fin.snoc x false) =
          markovSeqWeight k ν P (t + 1) (Fin.snoc x true) := fun P ↦ by
        rw [markovSeqWeight_lt (by omega : t + 1 < k), markovSeqWeight_lt (by omega : t + 1 < k),
          ← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hiff : (∀ i : Fin (t + 1),
            τ u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Bool) x false i) ↔
            (∀ i : Fin (t + 1),
            u ⟨i.1, by omega⟩ = Fin.snoc (α := fun _ ↦ Bool) x true i) :=
          forall_congr' fun i ↦ by
            refine Fin.lastCases (by
              simp only [τ, Equiv.coe_fn_mk, Fin.snoc_last (α := fun _ ↦ Bool), Fin.val_last,
                ↓reduceIte]
              cases u ⟨t, by omega⟩ <;> decide) (fun j ↦ by
              simp only [τ, Equiv.coe_fn_mk, Fin.snoc_castSucc (α := fun _ ↦ Bool) (p := x),
                Fin.val_castSucc, ne_of_lt j.2, ↓reduceIte]) i
        simp only [hiff, ν, PMF.uniformFintype_apply]
      simp_rw [seqMarginalWeight_def, hsum_eq]
  have h2 : seqMarginalWeight k ν β t x =
      seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) * 2 := by
    linarith [seqMarginalWeight_snoc_sum k ν hβ t x]
  have hpos : 0 < seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) := by
    linarith [seqMarginalWeight_uniform_pos k hβ t x]
  change seqMarginalWeight k ν β (t + 1) (Fin.snoc x true) / seqMarginalWeight k ν β t x = 2⁻¹
  rw [h2, div_mul_cancel_left₀ hpos.ne']

/-- Bayesian posterior predictive `PMF Bool` given prefix `x : Fin t → Bool`. -/
noncomputable def posteriorNextPMF (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (x : Fin t → Bool) : PMF Bool :=
  InformationTheory.bernoulliPMF (posteriorNextOneProb k ν β t x)

@[simp]
lemma posteriorNextPMF_apply (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin t → Bool) (b : Bool) :
    posteriorNextPMF k ν β t x b =
      ENNReal.ofReal (if b then posteriorNextOneProb k ν β t x
        else 1 - posteriorNextOneProb k ν β t x) := by
  have hm := posteriorNextOneProb_mem_Icc k ν hβ t x
  cases b
  · simpa [posteriorNextPMF] using InformationTheory.bernoulliPMF_apply_false hm.1 hm.2
  · simpa [posteriorNextPMF] using InformationTheory.bernoulliPMF_apply_true hm.1 hm.2

lemma posteriorNextPMF_eq_laplacian {k t : ℕ} (hkt : k ≤ t) (ν : PMF (Fin k → Bool))
    {β : ℝ} (hβ : 0 < β) (x : Fin t → Bool) (hν : 0 < (ν (firstContext k t hkt x)).toReal) :
    posteriorNextPMF k ν β t x =
      InformationTheory.bernoulliPMF (laplacianProb k t hkt β x true) := by
  rw [posteriorNextPMF, posteriorNextOneProb_eq_laplacianProb hkt ν hβ x hν]

/-! ### Bayesian cross-entropy loss, path-law bridge, and KL excess-loss decomposition -/

/-- Step-`t` Bayesian expected cross-entropy loss (`eq:loss`, `background.tex:109`) for predictor
`g : (Fin (t + 1) → Bool) → ℝ`. -/
noncomputable def bayesianStepCrossEntropy (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (g : (Fin (t + 1) → Bool) → ℝ) : ℝ :=
  ∫ P, ∑ y : Fin (t + 2) → Bool,
    markovSeqWeight k ν P (t + 2) y *
      (if y (Fin.last (t + 1)) then -Real.log (g (Fin.init y))
        else -Real.log (1 - g (Fin.init y)))
    ∂dirichletKernelPrior k β

lemma bayesianStepCrossEntropy_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (g : (Fin (t + 1) → Bool) → ℝ) :
    bayesianStepCrossEntropy k ν β t g =
      ∫ P, ∑ y : Fin (t + 2) → Bool,
        markovSeqWeight k ν P (t + 2) y *
          (if y (Fin.last (t + 1)) then -Real.log (g (Fin.init y))
            else -Real.log (1 - g (Fin.init y)))
        ∂dirichletKernelPrior k β := by rfl

/-- Horizon-`T` average Bayesian cross-entropy loss (`eq:loss`, `background.tex:109`,
`appendix.tex:19`). -/
noncomputable def bayesianCrossEntropyLoss (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bayesianStepCrossEntropy k ν β t (f t)

lemma bayesianCrossEntropyLoss_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ)
    (f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ) :
    bayesianCrossEntropyLoss k ν β T f =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bayesianStepCrossEntropy k ν β t (f t) := by rfl

/-- Path-law bridge expressing `bayesianStepCrossEntropy` as a double expectation over
`dirichletKernelPrior` and `orderKChainLaw` (`eq:loss`, `background.tex:109`). -/
theorem bayesianStepCrossEntropy_eq_integral_orderKChainLaw {k : ℕ} (hk : 0 < k)
    (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ) (g : (Fin (t + 1) → Bool) → ℝ) :
    bayesianStepCrossEntropy k ν β t g =
      ∫ P, ∫ z, (let y := extractPrefix k hk (t + 2) z
        if y (Fin.last (t + 1)) then -Real.log (g (Fin.init y))
        else -Real.log (1 - g (Fin.init y)))
        ∂orderKChainLaw k ν.toMeasure P ∂dirichletKernelPrior k β := by
  let φ : (Fin (t + 2) → Bool) → ℝ := fun y ↦
    if y (Fin.last (t + 1)) then -Real.log (g (Fin.init y)) else -Real.log (1 - g (Fin.init y))
  have hmeas : Measurable (extractPrefix k hk (t + 2)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [extractPrefix_apply]
    split_ifs with hi
    · exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin k)).comp (measurable_pi_apply (0 : ℕ))
    · exact (measurable_pi_apply (⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin k)).comp
        (measurable_pi_apply (i.1 - k + 1))
  rw [bayesianStepCrossEntropy_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  change ∑ y, markovSeqWeight k ν P (t + 2) y * φ y =
    ∫ z, φ (extractPrefix k hk (t + 2) z) ∂orderKChainLaw k ν.toMeasure P
  rw [← integral_map hmeas.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    orderKChainLaw_map_extractPrefix hk ν P (t + 2), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    markovSeqPMF_apply, ENNReal.toReal_ofReal (markovSeqWeight_nonneg k ν P (t + 2) y), smul_eq_mul]

private def snoc_pair_equiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun y := (Fin.init y, y (Fin.last n))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ ↦ Bool) p.2 p.1)
    (Fin.snoc_last (α := fun _ ↦ Bool) p.2 p.1)
  right_inv y := Fin.snoc_init_self y

/-- Conditioning rewrite of `bayesianStepCrossEntropy` over `Fin (t + 1) → Bool`. -/
lemma bayesianStepCrossEntropy_eq_sum_marginal (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (t : ℕ) (g : (Fin (t + 1) → Bool) → ℝ) :
    bayesianStepCrossEntropy k ν β t g =
      ∑ x : Fin (t + 1) → Bool, seqMarginalWeight k ν β (t + 1) x *
        (posteriorNextOneProb k ν β (t + 1) x * (-Real.log (g x)) +
          (1 - posteriorNextOneProb k ν β (t + 1) x) * (-Real.log (1 - g x))) := by
  let φ : (Fin (t + 2) → Bool) → ℝ := fun y ↦
    if y (Fin.last (t + 1)) then -Real.log (g (Fin.init y)) else -Real.log (1 - g (Fin.init y))
  rw [bayesianStepCrossEntropy_def]
  change ∫ P, ∑ y : Fin (t + 2) → Bool, markovSeqWeight k ν P (t + 2) y * φ y
    ∂dirichletKernelPrior k β = _
  rw [integral_finsetSum Finset.univ fun y _ ↦
    (integrable_markovSeqWeight k ν hβ (t + 2) y).mul_const (φ y)]
  have hterm : ∀ y : Fin (t + 2) → Bool,
      (∫ P, markovSeqWeight k ν P (t + 2) y * φ y ∂dirichletKernelPrior k β) =
        seqMarginalWeight k ν β (t + 2) y * φ y := fun y ↦ by
    rw [integral_mul_const, seqMarginalWeight_def]
  simp_rw [hterm, ← Equiv.sum_comp (snoc_pair_equiv (t + 1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  dsimp only [snoc_pair_equiv, Equiv.coe_fn_mk, φ]
  simp_rw [Fin.init_snoc (α := fun _ ↦ Bool), Fin.snoc_last (α := fun _ ↦ Bool)]
  simp only [↓reduceIte, Bool.false_eq_true]
  rcases eq_or_lt_of_le (seqMarginalWeight_nonneg k ν β (t + 1) x) with hx0 | hxpos
  · have hsum := seqMarginalWeight_snoc_sum k ν hβ (t + 1) x
    have hf0 : seqMarginalWeight k ν β (t + 2) (Fin.snoc x false) = 0 := by
      linarith [seqMarginalWeight_nonneg k ν β (t + 2) (Fin.snoc x false),
        seqMarginalWeight_nonneg k ν β (t + 2) (Fin.snoc x true)]
    have ht0 : seqMarginalWeight k ν β (t + 2) (Fin.snoc x true) = 0 := by linarith
    rw [← hx0, hf0, ht0, zero_mul, zero_mul, zero_mul, add_zero]
  · have hw1 : seqMarginalWeight k ν β (t + 2) (Fin.snoc x true) =
        seqMarginalWeight k ν β (t + 1) x * posteriorNextOneProb k ν β (t + 1) x := by
      rw [posteriorNextOneProb_def, mul_div_cancel₀ _ hxpos.ne']
    have hw0 : seqMarginalWeight k ν β (t + 2) (Fin.snoc x false) =
        seqMarginalWeight k ν β (t + 1) x * (1 - posteriorNextOneProb k ν β (t + 1) x) := by
      rw [one_sub_posteriorNextOneProb k ν hβ (t + 1) x hxpos, mul_div_cancel₀ _ hxpos.ne']
    rw [hw0, hw1]; ring

private lemma binary_crossEntropy_eq_binEntropy_add_kl {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    p * (-Real.log q) + (1 - p) * (-Real.log (1 - q)) =
      Real.binEntropy p + InformationTheory.binaryKLDiv p q := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
    InformationTheory.binaryKLDiv_def]
  dsimp only
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp [Real.log_one]
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · simp [Real.log_one]
    · rw [Real.log_div hp0.ne' hq.1.ne',
        Real.log_div (sub_pos.mpr hp1).ne' (sub_pos.mpr hq.2).ne']
      ring

private lemma binary_self_crossEntropy_eq_binEntropy (p : ℝ) :
    p * (-Real.log p) + (1 - p) * (-Real.log (1 - p)) = Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring

/-- Single-step KL excess-loss decomposition (`theory.tex:47` Remark, `appendix.tex:36-40`). -/
theorem bayesianStepCrossEntropy_eq_entropy_add_kl (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (t : ℕ) {g : (Fin (t + 1) → Bool) → ℝ}
    (hg : ∀ x : Fin (t + 1) → Bool, g x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianStepCrossEntropy k ν β t g =
      bayesianStepCrossEntropy k ν β t (fun x ↦ posteriorNextOneProb k ν β (t + 1) x) +
        ∑ x : Fin (t + 1) → Bool,
          seqMarginalWeight k ν β (t + 1) x *
            InformationTheory.binaryKLDiv (posteriorNextOneProb k ν β (t + 1) x) (g x) := by
  rw [bayesianStepCrossEntropy_eq_sum_marginal k ν hβ t g,
    bayesianStepCrossEntropy_eq_sum_marginal k ν hβ t
      (fun x ↦ posteriorNextOneProb k ν β (t + 1) x),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [binary_crossEntropy_eq_binEntropy_add_kl
      (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x) (hg x),
    binary_self_crossEntropy_eq_binEntropy]
  ring

/-- Horizon-`T` KL decomposition of `bayesianCrossEntropyLoss` (`appendix.tex:36-40`). -/
theorem bayesianCrossEntropyLoss_eq_entropy_add_kl (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (T : ℕ) {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLoss k ν β T f =
      bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x) +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
          seqMarginalWeight k ν β (t + 1) x *
            InformationTheory.binaryKLDiv (posteriorNextOneProb k ν β (t + 1) x) (f t x) := by
  rw [bayesianCrossEntropyLoss_def, bayesianCrossEntropyLoss_def, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t ht ↦
    bayesianStepCrossEntropy_eq_entropy_add_kl k ν hβ t (hf t ht)

/-- Excess cross-entropy loss equals the expected KL divergence (`theory.tex:47` Remark). -/
theorem excess_cross_entropy_eq_expected_kl (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (T : ℕ) {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLoss k ν β T f -
        bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
        seqMarginalWeight k ν β (t + 1) x *
          InformationTheory.binaryKLDiv (posteriorNextOneProb k ν β (t + 1) x) (f t x) := by
  rw [bayesianCrossEntropyLoss_eq_entropy_add_kl k ν hβ T hf]; ring

/-! ### Optimality on interior `(0, 1)` predictors -/

/-- Optimality of the Bayesian posterior (matching `laplacianProb` whenever `k ≤ t + 1` and
`0 < (ν (firstContext ... x)).toReal`) among interior `(0, 1)` predictors (`appendix.tex:16-57`). -/
theorem add_beta_minimizes_cross_entropy (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (T : ℕ) {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x) ≤
      bayesianCrossEntropyLoss k ν β T f ∧
    (0 < T →
      (bayesianCrossEntropyLoss k ν β T f =
        bayesianCrossEntropyLoss k ν β T (fun t x ↦ posteriorNextOneProb k ν β (t + 1) x) ↔
      ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool,
        0 < seqMarginalWeight k ν β (t + 1) x →
          f t x = posteriorNextOneProb k ν β (t + 1) x)) := by
  have hdiff := excess_cross_entropy_eq_expected_kl k ν hβ T hf
  have hterm_nn : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool,
      0 ≤ seqMarginalWeight k ν β (t + 1) x *
        InformationTheory.binaryKLDiv (posteriorNextOneProb k ν β (t + 1) x) (f t x) :=
    fun t ht x ↦ mul_nonneg (seqMarginalWeight_nonneg k ν β (t + 1) x)
      (InformationTheory.binaryKLDiv_nonneg
        (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x) (hf t ht x))
  have hsum_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ x : Fin (t + 1) → Bool,
      seqMarginalWeight k ν β (t + 1) x *
        InformationTheory.binaryKLDiv (posteriorNextOneProb k ν β (t + 1) x) (f t x) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
      (Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn t ht x)
  refine ⟨by linarith, fun hT ↦ ?_⟩
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right (inv_pos.mpr (Nat.cast_pos.mpr hT)).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun t ht ↦ Finset.sum_nonneg fun x _ ↦ hterm_nn t ht x)]
  refine ⟨fun h t ht x hx ↦ ?_, fun h t ht ↦ Finset.sum_eq_zero fun x _ ↦ ?_⟩
  · have htx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm_nn t ht y).mp (h t ht) x
      (Finset.mem_univ x)
    rcases mul_eq_zero.mp htx with hx0 | hkl
    · exact absurd hx0 hx.ne'
    · exact ((InformationTheory.binaryKLDiv_eq_zero_iff
        (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x) (hf t ht x)).mp hkl).symm
  · rcases eq_or_lt_of_le (seqMarginalWeight_nonneg k ν β (t + 1) x) with hx0 | hxpos
    · rw [← hx0, zero_mul]
    · rw [h t ht x hxpos, InformationTheory.binaryKLDiv_self, mul_zero]

/-- Explicit optimal add-`β` predictor under the uniform initial distribution: `laplacianProb`
for `k ≤ t + 1` and `1 / 2` for `t + 1 < k`. -/
noncomputable def uniformLaplacianPredictor (k : ℕ) (β : ℝ) (t : ℕ)
    (x : Fin (t + 1) → Bool) : ℝ :=
  if hkt : k ≤ t + 1 then laplacianProb k (t + 1) hkt β x true else 2⁻¹

lemma uniformLaplacianPredictor_def (k : ℕ) (β : ℝ) (t : ℕ) (x : Fin (t + 1) → Bool) :
    uniformLaplacianPredictor k β t x =
      if hkt : k ≤ t + 1 then laplacianProb k (t + 1) hkt β x true else 2⁻¹ := by rfl

lemma uniformLaplacianPredictor_mem_Ioo (k : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin (t + 1) → Bool) :
    uniformLaplacianPredictor k β t x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformLaplacianPredictor_def]
  split_ifs with hkt
  · exact ⟨laplacianProb_pos hkt hβ x true, laplacianProb_lt_one hkt hβ x true⟩
  · norm_num

lemma posteriorNextOneProb_uniform_eq (k : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℕ)
    (x : Fin (t + 1) → Bool) :
    posteriorNextOneProb k (PMF.uniformFintype (Fin k → Bool)) β (t + 1) x =
      uniformLaplacianPredictor k β t x := by
  rw [uniformLaplacianPredictor_def]
  split_ifs with hkt
  · exact posteriorNextOneProb_uniform_eq_laplacianProb hkt hβ x
  · exact posteriorNextOneProb_uniform_lt_eq_half (lt_of_not_ge hkt) hβ x

/-- Explicit optimality of `uniformLaplacianPredictor` (matching `laplacianProb` at every step
`t + 1 ≥ k`) under the uniform initial distribution (`appendix.tex:16-57`). -/
theorem add_beta_minimizes_cross_entropy_uniform (k : ℕ) {β : ℝ} (hβ : 0 < β) (T : ℕ)
    {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLoss k (PMF.uniformFintype (Fin k → Bool)) β T
        (uniformLaplacianPredictor k β) ≤
      bayesianCrossEntropyLoss k (PMF.uniformFintype (Fin k → Bool)) β T f ∧
    (0 < T →
      (bayesianCrossEntropyLoss k (PMF.uniformFintype (Fin k → Bool)) β T f =
        bayesianCrossEntropyLoss k (PMF.uniformFintype (Fin k → Bool)) β T
          (uniformLaplacianPredictor k β) ↔
      ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool,
        f t x = uniformLaplacianPredictor k β t x)) := by
  have hmain := add_beta_minimizes_cross_entropy k (PMF.uniformFintype (Fin k → Bool)) hβ T hf
  simp_rw [posteriorNextOneProb_uniform_eq k hβ] at hmain
  refine ⟨hmain.1, fun hT ↦ ?_⟩
  rw [hmain.2 hT]
  exact ⟨fun h t ht x ↦ h t ht x (seqMarginalWeight_uniform_pos k hβ (t + 1) x),
    fun h t ht x _ ↦ h t ht x⟩

/-- Order-1 specialization (`k = 1`): for any full-support initial distribution `ν`, `laplacianProb`
minimizes cross-entropy loss at all `t` (`appendix.tex:16-57`). -/
theorem add_beta_minimizes_cross_entropy_order_one (ν : PMF (Fin 1 → Bool))
    (hν : ∀ u : Fin 1 → Bool, 0 < (ν u).toReal) {β : ℝ} (hβ : 0 < β) (T : ℕ)
    {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLoss 1 ν β T
        (fun t x ↦ laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true) ≤
      bayesianCrossEntropyLoss 1 ν β T f ∧
    (0 < T →
      (bayesianCrossEntropyLoss 1 ν β T f =
        bayesianCrossEntropyLoss 1 ν β T
          (fun t x ↦ laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true) ↔
      ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool,
        f t x = laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true)) := by
  have hmain := add_beta_minimizes_cross_entropy 1 ν hβ T hf
  have hpost : ∀ t (x : Fin (t + 1) → Bool), posteriorNextOneProb 1 ν β (t + 1) x =
      laplacianProb 1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t)) β x true := fun t x ↦
    posteriorNextOneProb_eq_laplacianProb (Nat.succ_le_succ (Nat.zero_le t)) ν hβ x (hν _)
  simp_rw [hpost] at hmain
  refine ⟨hmain.1, fun hT ↦ ?_⟩
  rw [hmain.2 hT]
  exact ⟨fun h t ht x ↦ h t ht x (seqMarginalWeight_pos_of_pos 1 ν hν hβ (t + 1) x),
    fun h t ht x _ ↦ h t ht x⟩

/-! ### `ℝ≥0∞` cross-entropy loss and optimality over all `[0, 1]` and `PMF Bool` predictors -/

/-- Step-`t` Bayesian cross-entropy loss in `ℝ≥0∞`, valid for boundary `0`/`1` predictions. -/
noncomputable def bayesianStepCrossEntropyENN (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (q : (Fin (t + 1) → Bool) → PMF Bool) : ℝ≥0∞ :=
  ∫⁻ P, ∑ y : Fin (t + 2) → Bool,
    markovSeqPMF k ν P (t + 2) y * (-ENNReal.log (q (Fin.init y) (y (Fin.last (t + 1))))).toENNReal
    ∂dirichletKernelPrior k β

lemma bayesianStepCrossEntropyENN_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (t : ℕ)
    (q : (Fin (t + 1) → Bool) → PMF Bool) :
    bayesianStepCrossEntropyENN k ν β t q =
      ∫⁻ P, ∑ y : Fin (t + 2) → Bool,
        markovSeqPMF k ν P (t + 2) y *
          (-ENNReal.log (q (Fin.init y) (y (Fin.last (t + 1))))).toENNReal
        ∂dirichletKernelPrior k β := by rfl

/-- Horizon-`T` average Bayesian cross-entropy loss in `ℝ≥0∞`. -/
noncomputable def bayesianCrossEntropyLossENN (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ)
    (q : ∀ t : ℕ, (Fin (t + 1) → Bool) → PMF Bool) : ℝ≥0∞ :=
  (T : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range T, bayesianStepCrossEntropyENN k ν β t (q t)

lemma bayesianCrossEntropyLossENN_def (k : ℕ) (ν : PMF (Fin k → Bool)) (β : ℝ) (T : ℕ)
    (q : ∀ t : ℕ, (Fin (t + 1) → Bool) → PMF Bool) :
    bayesianCrossEntropyLossENN k ν β T q =
      (T : ℝ≥0∞)⁻¹ * ∑ t ∈ Finset.range T, bayesianStepCrossEntropyENN k ν β t (q t) := by rfl

private lemma seqMarginalPMF_snoc_eq (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) (x : Fin t → Bool) (b : Bool) :
    seqMarginalPMF k ν hβ (t + 1) (Fin.snoc x b) =
      seqMarginalPMF k ν hβ t x * posteriorNextPMF k ν β t x b := by
  rw [seqMarginalPMF_apply, seqMarginalPMF_apply, posteriorNextPMF_apply k ν hβ t x b]
  rcases eq_or_lt_of_le (seqMarginalWeight_nonneg k ν β t x) with hx0 | hxpos
  · have hsum := seqMarginalWeight_snoc_sum k ν hβ t x
    have hb0 : seqMarginalWeight k ν β (t + 1) (Fin.snoc x b) = 0 := by
      cases b <;> linarith [seqMarginalWeight_nonneg k ν β (t + 1) (Fin.snoc x false),
        seqMarginalWeight_nonneg k ν β (t + 1) (Fin.snoc x true)]
    rw [← hx0, hb0, ENNReal.ofReal_zero, zero_mul]
  · rw [← ENNReal.ofReal_mul hxpos.le]
    congr 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, one_sub_posteriorNextOneProb k ν hβ t x hxpos,
        mul_div_cancel₀ _ hxpos.ne']
    · simp only [↓reduceIte, posteriorNextOneProb_def, mul_div_cancel₀ _ hxpos.ne']

/-- Decomposition of `bayesianStepCrossEntropyENN` in terms of `InformationTheory.pmfCrossEntropy`.
-/
theorem bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy (k : ℕ) (ν : PMF (Fin k → Bool))
    {β : ℝ} (hβ : 0 < β) (t : ℕ) (q : (Fin (t + 1) → Bool) → PMF Bool) :
    bayesianStepCrossEntropyENN k ν β t q =
      ∑ x : Fin (t + 1) → Bool,
        seqMarginalPMF k ν hβ (t + 1) x *
          InformationTheory.pmfCrossEntropy (posteriorNextPMF k ν β (t + 1) x) (q x) := by
  have hmeas_pmf : ∀ y : Fin (t + 2) → Bool,
      Measurable (fun P ↦ markovSeqPMF k ν P (t + 2) y) := fun y ↦ by
    simp_rw [markovSeqPMF_apply]; exact (measurable_markovSeqWeight k ν _ y).ennreal_ofReal
  rw [bayesianStepCrossEntropyENN_def, lintegral_finsetSum Finset.univ
    (fun y _ ↦ (hmeas_pmf y).mul_const _)]
  have hterm : ∀ y : Fin (t + 2) → Bool,
      (∫⁻ P, markovSeqPMF k ν P (t + 2) y *
          (-ENNReal.log (q (Fin.init y) (y (Fin.last (t + 1))))).toENNReal
        ∂dirichletKernelPrior k β) =
        seqMarginalPMF k ν hβ (t + 2) y *
          (-ENNReal.log (q (Fin.init y) (y (Fin.last (t + 1))))).toENNReal := fun y ↦ by
    rw [lintegral_mul_const _ (hmeas_pmf y)]
    simp_rw [markovSeqPMF_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_markovSeqWeight k ν hβ (t + 2) y)
      (Filter.Eventually.of_forall fun P ↦ markovSeqWeight_nonneg k ν P (t + 2) y),
      ← seqMarginalWeight_def, seqMarginalPMF_apply]
  simp_rw [hterm, ← Equiv.sum_comp (snoc_pair_equiv (t + 1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [snoc_pair_equiv, Equiv.coe_fn_mk]
  simp_rw [Fin.init_snoc (α := fun _ ↦ Bool), Fin.snoc_last (α := fun _ ↦ Bool),
    seqMarginalPMF_snoc_eq, mul_assoc, ← Finset.mul_sum,
    InformationTheory.pmfCrossEntropy_def, tsum_fintype]

private lemma stepCrossEntropy_term_nonneg (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β)
    (t : ℕ) {g : (Fin (t + 1) → Bool) → ℝ} (hg : ∀ x, g x ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin (t + 1) → Bool) :
    0 ≤ seqMarginalWeight k ν β (t + 1) x *
      (posteriorNextOneProb k ν β (t + 1) x * (-Real.log (g x)) +
        (1 - posteriorNextOneProb k ν β (t + 1) x) * (-Real.log (1 - g x))) :=
  mul_nonneg (seqMarginalWeight_nonneg k ν β (t + 1) x)
    (add_nonneg
      (mul_nonneg (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x).1
        (neg_nonneg.mpr (Real.log_nonpos (hg x).1.le (hg x).2.le)))
      (mul_nonneg (sub_nonneg.mpr (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x).2)
        (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (hg x).2.le)
          (by linarith [(hg x).1])))))

/-- Agreement of `bayesianCrossEntropyLossENN` with `ENNReal.ofReal bayesianCrossEntropyLoss` for
interior `(0, 1)` predictors. -/
theorem bayesianCrossEntropyLossENN_eq_ofReal_bayesianCrossEntropyLoss (k : ℕ)
    (ν : PMF (Fin k → Bool)) {β : ℝ} (hβ : 0 < β) (T : ℕ)
    {f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ}
    (hf : ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) :
    bayesianCrossEntropyLossENN k ν β T (fun t x ↦ InformationTheory.bernoulliPMF (f t x)) =
      ENNReal.ofReal (bayesianCrossEntropyLoss k ν β T f) := by
  rw [bayesianCrossEntropyLossENN_def, bayesianCrossEntropyLoss_def]
  have hstep : ∀ t ∈ Finset.range T,
      bayesianStepCrossEntropyENN k ν β t (fun x ↦ InformationTheory.bernoulliPMF (f t x)) =
        ENNReal.ofReal (bayesianStepCrossEntropy k ν β t (f t)) := fun t ht ↦ by
    rw [bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t,
      bayesianStepCrossEntropy_eq_sum_marginal k ν hβ t (f t),
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ stepCrossEntropy_term_nonneg k ν hβ t (hf t ht) x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsub : (posteriorNextPMF k ν β (t + 1) x).support ⊆
        (InformationTheory.bernoulliPMF (f t x)).support := by
      rw [InformationTheory.support_bernoulliPMF (hf t ht x).1 (hf t ht x).2]
      exact Set.subset_univ _
    rw [InformationTheory.pmfCrossEntropy_fintype hsub, seqMarginalPMF_apply,
      ← ENNReal.ofReal_mul (seqMarginalWeight_nonneg k ν β (t + 1) x)]
    congr 2
    rw [Fintype.sum_bool]
    have hft0 : 0 ≤ f t x := (hf t ht x).1.le
    have hft1 : f t x ≤ 1 := (hf t ht x).2.le
    simp only [posteriorNextPMF_apply k ν hβ (t + 1) x,
      InformationTheory.bernoulliPMF_apply_false hft0 hft1,
      InformationTheory.bernoulliPMF_apply_true hft0 hft1, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_ofReal (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x).1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (posteriorNextOneProb_mem_Icc k ν hβ (t + 1) x).2),
      ENNReal.toReal_ofReal hft0, ENNReal.toReal_ofReal (sub_nonneg.mpr hft1)]
    ring
  rw [Finset.sum_congr rfl hstep]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun t ht ↦ by
        rw [bayesianStepCrossEntropy_eq_sum_marginal k ν hβ t (f t)]
        exact Finset.sum_nonneg fun x _ ↦ stepCrossEntropy_term_nonneg k ν hβ t (hf t ht) x),
      ← ENNReal.ofReal_natCast T, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hT),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg T))]

private lemma ennreal_sum_eq_of_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ≥0∞}
    (hle : ∀ i ∈ s, a i ≤ b i) (hfin : ∀ i ∈ s, a i ≠ ∞)
    (heq : ∑ i ∈ s, a i = ∑ i ∈ s, b i) : ∀ i ∈ s, a i = b i := by
  classical
  intro i hi
  by_contra hne
  have hsum_er_ne : ∑ j ∈ s.erase i, a j ≠ ∞ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun j hj ↦ lt_top_iff_ne_top.mpr
      (hfin j (Finset.mem_of_mem_erase hj)))
  have hlt_sum : ∑ j ∈ s, a j < ∑ j ∈ s, b j := by
    rw [← Finset.add_sum_erase s a hi, ← Finset.add_sum_erase s b hi]
    exact lt_of_lt_of_le
      (ENNReal.add_lt_add_right hsum_er_ne (lt_of_le_of_ne (hle i hi) hne))
      (add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)))
  exact hlt_sum.ne heq

/-- General `ℝ≥0∞` optimality over all `PMF Bool`-valued predictors (including boundary `0`/`1`
predictions). -/
theorem add_beta_minimizes_cross_entropy_enn (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (T : ℕ) (q : ∀ t : ℕ, (Fin (t + 1) → Bool) → PMF Bool) :
    bayesianCrossEntropyLossENN k ν β T (fun t x ↦ posteriorNextPMF k ν β (t + 1) x) ≤
      bayesianCrossEntropyLossENN k ν β T q ∧
    (0 < T →
      (bayesianCrossEntropyLossENN k ν β T q =
        bayesianCrossEntropyLossENN k ν β T (fun t x ↦ posteriorNextPMF k ν β (t + 1) x) ↔
      ∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool,
        0 < seqMarginalWeight k ν β (t + 1) x →
          q t x = posteriorNextPMF k ν β (t + 1) x)) := by
  have hle_step : ∀ t,
      bayesianStepCrossEntropyENN k ν β t (fun x ↦ posteriorNextPMF k ν β (t + 1) x) ≤
        bayesianStepCrossEntropyENN k ν β t (q t) := fun t ↦ by
    rw [bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t,
      bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t]
    refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_right ?_ _
    rw [InformationTheory.pmfCrossEntropy_self]
    exact InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy _ _
  refine ⟨by
    rw [bayesianCrossEntropyLossENN_def, bayesianCrossEntropyLossENN_def]
    exact mul_le_mul_right (Finset.sum_le_sum fun t _ ↦ hle_step t) _, fun hT ↦ ?_⟩
  have hfin_post : ∀ t : ℕ, ∀ x : Fin (t + 1) → Bool,
      seqMarginalPMF k ν hβ (t + 1) x *
        InformationTheory.pmfCrossEntropy (posteriorNextPMF k ν β (t + 1) x)
          (posteriorNextPMF k ν β (t + 1) x) ≠ ∞ := fun t x ↦ by
    rw [InformationTheory.pmfCrossEntropy_self,
      InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, seqMarginalPMF_apply]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfin_step : ∀ t : ℕ,
      bayesianStepCrossEntropyENN k ν β t (fun x ↦ posteriorNextPMF k ν β (t + 1) x) ≠ ∞ :=
    fun t ↦ by
      rw [bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t]
      exact ne_of_lt (ENNReal.sum_lt_top.mpr fun x _ ↦ lt_top_iff_ne_top.mpr (hfin_post t x))
  constructor
  · intro heq t ht x hx
    rw [bayesianCrossEntropyLossENN_def, bayesianCrossEntropyLossENN_def] at heq
    have hsum_eq := (ENNReal.mul_right_inj (by simp)
      (by simp [ENNReal.inv_eq_top, Nat.cast_eq_zero, hT.ne'])).mp heq.symm
    have hstep_eq := ennreal_sum_eq_of_le (Finset.range T) (fun s _ ↦ hle_step s)
      (fun s _ ↦ hfin_step s) hsum_eq t ht
    rw [bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t,
      bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t] at hstep_eq
    have hx_eq := ennreal_sum_eq_of_le Finset.univ
      (fun y _ ↦ mul_le_mul_right (by
        rw [InformationTheory.pmfCrossEntropy_self]
        exact InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy _ _) _)
      (fun y _ ↦ hfin_post t y) hstep_eq x (Finset.mem_univ x)
    have hce_eq := ((ENNReal.mul_right_inj
      (by rw [seqMarginalPMF_apply, ne_eq, ENNReal.ofReal_eq_zero]; linarith)
      (by rw [seqMarginalPMF_apply]; exact ENNReal.ofReal_ne_top)).mp hx_eq).symm
    rw [InformationTheory.pmfCrossEntropy_self] at hce_eq
    exact ((InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff (by
      rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
      exact ENNReal.ofReal_ne_top)).mp hce_eq).symm
  · intro hq
    rw [bayesianCrossEntropyLossENN_def, bayesianCrossEntropyLossENN_def]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t,
      bayesianStepCrossEntropyENN_eq_sum_pmfCrossEntropy k ν hβ t]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_lt_of_le (seqMarginalWeight_nonneg k ν β (t + 1) x) with hx0 | hxpos
    · rw [seqMarginalPMF_apply, ← hx0, ENNReal.ofReal_zero, zero_mul, zero_mul]
    · rw [hq t ht x hxpos]

/-- Optimality in `ℝ≥0∞` over all real predictors `f` (clamped to `[0, 1]` via
`InformationTheory.bernoulliPMF`). -/
theorem add_beta_minimizes_cross_entropy_enn_Icc (k : ℕ) (ν : PMF (Fin k → Bool)) {β : ℝ}
    (hβ : 0 < β) (T : ℕ) (f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ) :
    bayesianCrossEntropyLossENN k ν β T (fun t x ↦ posteriorNextPMF k ν β (t + 1) x) ≤
      bayesianCrossEntropyLossENN k ν β T (fun t x ↦ InformationTheory.bernoulliPMF (f t x)) :=
  (add_beta_minimizes_cross_entropy_enn k ν hβ T
    (fun t x ↦ InformationTheory.bernoulliPMF (f t x))).1

/-- Non-vacuity witness: for `k = 1`, `β = 1`, `T = 2`, and `ν = PMF.uniformFintype`, the optimal
add-`1` Laplacian predictor achieves strictly smaller cross-entropy loss than `1 / 3`. -/
theorem exists_nonvacuous_laplacian_optimality :
    ∃ (k T : ℕ) (β : ℝ) (ν : PMF (Fin k → Bool))
      (f : ∀ t : ℕ, (Fin (t + 1) → Bool) → ℝ), 0 < β ∧
      (∀ t ∈ Finset.range T, ∀ x : Fin (t + 1) → Bool, f t x ∈ Set.Ioo (0 : ℝ) 1) ∧
      bayesianCrossEntropyLoss k ν β T (uniformLaplacianPredictor k β) <
        bayesianCrossEntropyLoss k ν β T f := by
  refine ⟨1, 2, 1, PMF.uniformFintype (Fin 1 → Bool), fun _ _ ↦ (3 : ℝ)⁻¹, one_pos,
    fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have hopt := add_beta_minimizes_cross_entropy_uniform 1 one_pos 2
    (f := fun _ _ ↦ (3 : ℝ)⁻¹) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
  refine lt_of_le_of_ne hopt.1 fun heq ↦ ?_
  have hiff := (hopt.2 (by norm_num)).mp heq.symm 0 (Finset.mem_range.mpr (by norm_num))
    (fun _ ↦ false)
  have hval : uniformLaplacianPredictor 1 1 0 (fun _ ↦ false) = 2⁻¹ := by
    rw [uniformLaplacianPredictor_def, dite_eq_left_of_eq_true (eq_true (by omega : 1 ≤ 0 + 1)),
      laplacianProb_def]
    have htc0 : transitionCount 1 1 (fun _ : Fin 1 ↦ false)
        (lastContext 1 1 (by omega) (fun _ ↦ false)) true = 0 := by
      rw [transitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rintro ⟨hi, _⟩; exact absurd hi (Nat.not_le_of_lt i.2)
    have htc1 : contextCount 1 1 (fun _ : Fin 1 ↦ false)
        (lastContext 1 1 (by omega) (fun _ ↦ false)) = 0 := by
      rw [contextCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rintro ⟨hi, _⟩; exact absurd hi (Nat.not_le_of_lt i.2)
    rw [htc0, htc1]; norm_num
  rw [hval] at hiff
  norm_num at hiff

end Papers.arxiv_2502_10178
