module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime

/-!
# Pure-Growth and Hopf-Square Markov Chains

Formalizes the one-dimensional pure-growth Markov chain $X_n^\alpha$ on $\mathbb{N}$ (stay
probability $\alpha(i) \in [0, 1]$, advance probability $1 - \alpha(i)$) and the Hopf-square
Markov chain $X_n$ from $U_q(\mathfrak{sl}_2)$ with $\alpha(i) = q^i / (q^i + 1)$
(Eq. (1)). For any probability space $(\Omega, \mu)$ and realization
$X : \mathbb{N} \to \Omega \to \mathbb{N}$ with canonical law, we prove sample-path laws,
conditional expectation for arbitrary $f : \mathbb{N} \to \mathbb{R}$, finite-time distribution
formulas, $q = 1$ mean $n/2$, stopping-time expectations for $\tau_N$, and $(I_N - Q_N)^{-1} = W_N$.

## Main declarations

* Transitions & laws: `growthTransition`, `hopfAlpha`, `hopfTransition`,
  `isStochasticMatrix_growthTransition`, `isStochasticMatrix_hopfTransition`, `growthKernel`,
  `isMarkovKernel_growthKernel`, `hopfKernel`, `isMarkovKernel_hopfKernel`, `growthChainLaw`,
  `hopfChainLaw`.
* Paths & Markov property: `growthChain_ae_zero`, `growthChain_ae_step`,
  `growthChain_ae_monotone`, `growthChain_ae_le`, `isMarkovChain_growthChain`,
  `condExp_growthChain`.
* Distributions: `failureConfigs`, `growthChain_dist`, `hopfChain_dist`, `hopfChain_q_one_dist`,
  `hopfChain_q_one_expectation`, `line353_typo_counterexample`.
* Hitting times & matrices: `hittingTime`, `isStoppingTime_hittingTime`,
  `growth_hittingTime_ne_top`, `growth_ae_hittingTime_lt_top`, `growth_hittingTime_expectation`,
  `hopf_hittingTime_ne_top`, `hopf_ae_hittingTime_lt_top`, `hopf_hittingTime_expectation_sum`,
  `hopf_hittingTime_expectation`, `growthSubmatrix`, `growthFundamentalMatrix`, `hopfSubmatrix`,
  `hopfFundamentalMatrix`, `one_sub_growthSubmatrix_mul`, `one_sub_growthSubmatrix_inv`,
  `growthFundamentalMatrix_mulVec_one`, `one_sub_hopfSubmatrix_mul`, `one_sub_hopfSubmatrix_inv`,
  `hopfFundamentalMatrix_mulVec_one`, `hopf_hittingTime_expectation_eq_fundamentalMatrix`.

## Source correspondence (`Hopf-Square.tex`)

* Eq. (1) (lines 155–157): `hopfAlpha`, `hopfTransition`, `isStochasticMatrix_hopfTransition`,
  `hopfKernel`, `hopfChainLaw`.
* Theorem 4 & `q = 1` (lines 313–319, 333–337): `hopfChain_dist`, `hopfChain_q_one_dist`,
  `hopfChain_q_one_expectation`.
* Generalized chain $X_n^\alpha$ (lines 350–355): `growthTransition`, `growthKernel`,
  `growthChainLaw`, `growthChain_dist`, `growth_hittingTime_expectation`.
* Theorem 5 (lines 324–329, 519–569): `hittingTime`, `isStoppingTime_hittingTime`,
  `hopf_hittingTime_expectation_sum`, `hopf_hittingTime_expectation`, `hopfSubmatrix`,
  `hopfFundamentalMatrix`, `one_sub_hopfSubmatrix_mul`, `one_sub_hopfSubmatrix_inv`,
  `hopfFundamentalMatrix_mulVec_one`, `hopf_hittingTime_expectation_eq_fundamentalMatrix`.

## Formalization notes

* Line 353 displays `(1 - \alpha(i))^{y_i}` instead of `(1 - \alpha(i))` in the leading product
  over `i < k`. At `n = 1, k = 1, \alpha(i) = 1/2`, the typo evaluates to `1` vs `1/2`
  (`line353_typo_counterexample`), repaired in `growthChain_dist`.
-/

public section
namespace Papers.arxiv_2510_05298

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology

namespace HopfSquare

/-! ### 1. Transition matrices, kernels, and canonical path laws -/

section Transitions

/-- Transition matrix of the pure-growth Markov chain `X_n^α` on `ℕ`. -/
@[expose] def growthTransition (α : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = i then α i else if j = i + 1 then 1 - α i else 0
theorem growthTransition_def (α : ℕ → ℝ) (i j : ℕ) :
    growthTransition α i j = if j = i then α i else if j = i + 1 then 1 - α i else 0 := rfl
@[simp, grind =] theorem growthTransition_self (α : ℕ → ℝ) (i : ℕ) :
    growthTransition α i i = α i := by simp [growthTransition_def]
@[simp, grind =] theorem growthTransition_succ (α : ℕ → ℝ) (i : ℕ) :
    growthTransition α i (i + 1) = 1 - α i := by simp [growthTransition_def]
@[simp, grind =] theorem growthTransition_of_ne (α : ℕ → ℝ) {i j : ℕ} (h0 : j ≠ i)
    (h1 : j ≠ i + 1) : growthTransition α i j = 0 := by simp [growthTransition_def, h0, h1]

/-- Every row of `growthTransition α` is finitely supported in `{i, i + 1}`. -/
theorem isRowFiniteMatrix_growthTransition (α : ℕ → ℝ) :
    ProbabilityTheory.Kernel.IsRowFiniteMatrix (growthTransition α) := fun i ↦
  (Set.Finite.insert i (Set.finite_singleton (i + 1))).subset fun _ hj ↦ by
    rw [Set.mem_ofPred_eq] at hj; by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    exact hj (growthTransition_of_ne α hnot.1 hnot.2)

/-- For `∀ i, α i ∈ [0, 1]`, `growthTransition α` is a row-stochastic matrix. -/
theorem isStochasticMatrix_growthTransition {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (growthTransition α) := by
  refine ⟨fun i _ ↦ ?_, fun i ↦ ?_⟩
  · rcases hα i with ⟨h0, h1⟩; rw [growthTransition_def]; split_ifs <;> linarith
  · have hsupp : ∀ j ∉ ({i, i + 1} : Finset ℕ), growthTransition α i j = 0 := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact growthTransition_of_ne α hj.1 hj.2
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    rw [tsum_eq_sum hsupp, Finset.sum_pair (Nat.succ_ne_self i).symm,
      growthTransition_self, growthTransition_succ]; ring

/-- Failure probability `α(i) = q^i / (q^i + 1)` of the Hopf-square Markov chain on `ℕ`. -/
@[expose] noncomputable def hopfAlpha (q : ℝ) (i : ℕ) : ℝ := q ^ i / (q ^ i + 1)
theorem hopfAlpha_def (q : ℝ) (i : ℕ) : hopfAlpha q i = q ^ i / (q ^ i + 1) := rfl
/-- For `0 ≤ q`, `hopfAlpha q i ∈ [0, 1]`. -/
theorem hopfAlpha_mem_Icc {q : ℝ} (hq : 0 ≤ q) (i : ℕ) : hopfAlpha q i ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (pow_nonneg hq i) (by linarith [pow_nonneg hq i]),
    (div_le_one (by linarith [pow_nonneg hq i])).mpr (by linarith)⟩
/-- For `0 ≤ q`, `hopfAlpha q i < 1`. -/
theorem hopfAlpha_lt_one {q : ℝ} (hq : 0 ≤ q) (i : ℕ) : hopfAlpha q i < 1 :=
  (div_lt_one (by linarith [pow_nonneg hq i])).mpr (by linarith [pow_nonneg hq i])
/-- For `0 < q`, `0 < hopfAlpha q i`. -/
theorem hopfAlpha_pos {q : ℝ} (hq : 0 < q) (i : ℕ) : 0 < hopfAlpha q i :=
  div_pos (pow_pos hq i) (by linarith [pow_nonneg hq.le i])
/-- For `0 ≤ q`, `1 - hopfAlpha q i = (q ^ i + 1)⁻¹`. -/
theorem one_sub_hopfAlpha {q : ℝ} (hq : 0 ≤ q) (i : ℕ) : 1 - hopfAlpha q i = (q ^ i + 1)⁻¹ := by
  have hden : q ^ i + 1 ≠ 0 := by linarith [pow_nonneg hq i]
  rw [hopfAlpha_def]; field_simp [hden]; ring
@[simp, grind =] theorem hopfAlpha_one (i : ℕ) : hopfAlpha 1 i = 1 / 2 := by
  norm_num [hopfAlpha_def]

/-- Transition matrix of the Hopf-square Markov chain `X_n` on `ℕ`. -/
@[expose] noncomputable def hopfTransition (q : ℝ) : ℕ → ℕ → ℝ := growthTransition (hopfAlpha q)
theorem hopfTransition_def (q : ℝ) : hopfTransition q = growthTransition (hopfAlpha q) := rfl
@[simp, grind =] theorem hopfTransition_self (q : ℝ) (i : ℕ) :
    hopfTransition q i i = q ^ i / (q ^ i + 1) := by
  rw [hopfTransition_def, growthTransition_self, hopfAlpha_def]
theorem hopfTransition_succ {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    hopfTransition q i (i + 1) = (q ^ i + 1)⁻¹ := by
  rw [hopfTransition_def, growthTransition_succ, one_sub_hopfAlpha hq]
@[simp, grind =] theorem hopfTransition_of_ne (q : ℝ) {i j : ℕ} (h0 : j ≠ i) (h1 : j ≠ i + 1) :
    hopfTransition q i j = 0 := by rw [hopfTransition_def, growthTransition_of_ne _ h0 h1]
/-- For `0 ≤ q` (in particular `0 < q`), `hopfTransition q` is a row-stochastic matrix. -/
theorem isStochasticMatrix_hopfTransition {q : ℝ} (hq : 0 ≤ q) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (hopfTransition q) :=
  isStochasticMatrix_growthTransition (hopfAlpha_mem_Icc hq)

end Transitions

section KernelsAndLaws

/-- Transition kernel on `ℕ` associated to `growthTransition α`. -/
@[expose] noncomputable def growthKernel (α : ℕ → ℝ) : Kernel ℕ ℕ :=
  ProbabilityTheory.Kernel.transitionKernelOfMatrix (growthTransition α)
theorem growthKernel_def (α : ℕ → ℝ) :
    growthKernel α = ProbabilityTheory.Kernel.transitionKernelOfMatrix (growthTransition α) := rfl
/-- When `α i ∈ [0, 1]` for all `i`, `growthKernel α` is a Markov kernel. -/
theorem isMarkovKernel_growthKernel {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    IsMarkovKernel (growthKernel α) :=
  ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix
    (isStochasticMatrix_growthTransition hα)
@[simp, grind =] theorem growthKernel_apply_singleton (α : ℕ → ℝ) (i j : ℕ) :
    growthKernel α i {j} = ENNReal.ofReal (growthTransition α i j) :=
  ProbabilityTheory.Kernel.transitionKernelOfMatrix_apply_singleton _ i j

/-- Explicit atomic decomposition of `growthKernel α i`. -/
theorem growthKernel_apply_eq_add (α : ℕ → ℝ) (i : ℕ) :
    growthKernel α i = ENNReal.ofReal (α i) • Measure.dirac i +
        ENNReal.ofReal (1 - α i) • Measure.dirac (i + 1) := by
  refine Measure.ext_of_singleton fun j ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, growthKernel_apply_singleton]
  by_cases hj0 : j = i
  · subst hj0; simp
  · by_cases hj1 : j = i + 1 <;> [subst hj1; skip] <;> simp [*]

/-- Integration against `growthKernel α i` for arbitrary `f : ℕ → ℝ`. -/
theorem integral_growthKernel {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (f : ℕ → ℝ) (i : ℕ) :
    ∫ y, f y ∂(growthKernel α i) = α i * f i + (1 - α i) * f (i + 1) := by
  have hf1 : Integrable f (ENNReal.ofReal (α i) • Measure.dirac i) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hf2 : Integrable f (ENNReal.ofReal (1 - α i) • Measure.dirac (i + 1)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [growthKernel_apply_eq_add, integral_add_measure hf1 hf2, integral_smul_measure,
    integral_smul_measure, integral_dirac' f i (measurable_of_countable f).stronglyMeasurable,
    integral_dirac' f (i + 1) (measurable_of_countable f).stronglyMeasurable]
  rcases hα i with ⟨h0, h1⟩
  rw [ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- Transition kernel on `ℕ` associated to `hopfTransition q`. -/
@[expose] noncomputable def hopfKernel (q : ℝ) : Kernel ℕ ℕ := growthKernel (hopfAlpha q)
theorem hopfKernel_def (q : ℝ) : hopfKernel q = growthKernel (hopfAlpha q) := rfl
/-- For `0 ≤ q`, `hopfKernel q` is a Markov kernel. -/
theorem isMarkovKernel_hopfKernel {q : ℝ} (hq : 0 ≤ q) : IsMarkovKernel (hopfKernel q) :=
  isMarkovKernel_growthKernel (hopfAlpha_mem_Icc hq)

/-- Canonical path-space law on `ℕ → ℕ` of the pure-growth chain `X_n^α` started at `0`. -/
@[expose] noncomputable def growthChainLaw (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    Measure (ℕ → ℕ) :=
  have _ : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  TauCeti.Probability.markovChainLaw (Measure.dirac 0) (growthKernel α)
theorem growthChainLaw_def (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    growthChainLaw α hα =
      let inst := isMarkovKernel_growthKernel hα
      @TauCeti.Probability.markovChainLaw ℕ _ (Measure.dirac 0) (growthKernel α) inst := rfl
/-- `growthChainLaw α hα` agrees with `ProbabilityTheory.Kernel.pathLaw (growthTransition α) 0`.
-/
theorem growthChainLaw_eq_pathLaw {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    growthChainLaw α hα = ProbabilityTheory.Kernel.pathLaw (growthTransition α) 0 := by
  have inst : IsMarkovKernel
      (ProbabilityTheory.Kernel.transitionKernelOfMatrix (growthTransition α)) :=
    isMarkovKernel_growthKernel hα
  exact (ProbabilityTheory.Kernel.pathLaw_eq_markovChainLaw
    (isStochasticMatrix_growthTransition hα) 0).symm
instance isProbabilityMeasure_growthChainLaw (α : ℕ → ℝ) (hα : ∀ i, α i ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (growthChainLaw α hα) := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  rw [growthChainLaw_def]; infer_instance

/-- Canonical path-space law on `ℕ → ℕ` of the Hopf-square chain `X_n` started at `0`. -/
@[expose] noncomputable def hopfChainLaw (q : ℝ) (hq : 0 ≤ q) : Measure (ℕ → ℕ) :=
  growthChainLaw (hopfAlpha q) (hopfAlpha_mem_Icc hq)
theorem hopfChainLaw_def (q : ℝ) (hq : 0 ≤ q) :
    hopfChainLaw q hq = growthChainLaw (hopfAlpha q) (hopfAlpha_mem_Icc hq) := rfl
/-- `hopfChainLaw q hq` is the Markov-chain path law of `hopfKernel q` started at `0`. -/
theorem hopfChainLaw_eq_markovChainLaw (q : ℝ) (hq : 0 ≤ q) :
    hopfChainLaw q hq =
      let inst := isMarkovKernel_hopfKernel hq
      @TauCeti.Probability.markovChainLaw ℕ _ (Measure.dirac 0) (hopfKernel q) inst := rfl
instance isProbabilityMeasure_hopfChainLaw (q : ℝ) (hq : 0 ≤ q) :
    IsProbabilityMeasure (hopfChainLaw q hq) :=
  isProbabilityMeasure_growthChainLaw (hopfAlpha q) (hopfAlpha_mem_Icc hq)

end KernelsAndLaws

/-! ### 2. Sample-path properties and one-step conditional expectation -/

section PathProperties

private lemma measurableSet_coord_step (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | ω (n + 1) = ω n ∨ ω (n + 1) = ω n + 1} :=
  (measurableSet_eq_fun (measurable_pi_apply (n + 1)) (measurable_pi_apply n)).union
    (measurableSet_eq_fun (measurable_pi_apply (n + 1)) ((measurable_pi_apply n).add_const 1))

private lemma growthChainLaw_ae_step_at {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) (n : ℕ) :
    ∀ᵐ ω ∂(growthChainLaw α hα), ω (n + 1) = ω n ∨ ω (n + 1) = ω n + 1 := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  rw [ae_iff, growthChainLaw_def]
  set S : Set (ℕ × ℕ) := {p : ℕ × ℕ | ¬ (p.2 = p.1 ∨ p.2 = p.1 + 1)}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [show {ω : ℕ → ℕ | ¬ (ω (n + 1) = ω n ∨ ω (n + 1) = ω n + 1)} =
      (fun ω : ℕ → ℕ ↦ (ω n, ω (n + 1))) ⁻¹' S from rfl,
    ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hS,
    markovChainLaw_map_pair_succ, Measure.compProd_apply hS]
  refine (lintegral_eq_zero_iff' (Measurable.of_discrete).aemeasurable).mpr
    (Eventually.of_forall fun i ↦ ?_)
  dsimp only; rw [growthKernel_apply_eq_add]; simp only [add_apply, smul_apply, smul_eq_mul]
  have hi0 : i ∉ Prod.mk i ⁻¹' S := by simp [S]
  have hi1 : i + 1 ∉ Prod.mk i ⁻¹' S := by simp [S]
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete), hi0, hi1]

section Realization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}

/-- Any realization `X` with path law `growthChainLaw α hα` starts at `0` almost surely. -/
theorem growthChain_ae_zero (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    X 0 =ᵐ[μ] 0 := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  have h0 : ∀ᵐ ω : ℕ → ℕ ∂(growthChainLaw α hα), ω 0 = 0 := by
    rw [growthChainLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (growthKernel α) 0
  exact (ae_map_iff hX.aemeasurable
    ((measurableSet_singleton 0).preimage (measurable_pi_apply 0))).mp (hX.map_eq.symm ▸ h0)

/-- Almost every path of `X` advances by either `0` or `+1` at every time step. -/
theorem growthChain_ae_step (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, X (n + 1) ω = X n ω ∨ X (n + 1) ω = X n ω + 1 := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ | ∀ n : ℕ, ω (n + 1) = ω n ∨ ω (n + 1) = ω n + 1} := by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun n ↦ measurableSet_coord_step n
  rw [← ae_map_iff hX.aemeasurable hmeas, hX.map_eq]
  exact ae_all_iff.mpr fun n ↦ growthChainLaw_ae_step_at hα n

/-- Almost every path of `X` is monotone nondecreasing in time. -/
theorem growthChain_ae_monotone (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ∀ᵐ ω ∂μ, Monotone (fun n ↦ X n ω) :=
  (growthChain_ae_step hX).mono fun _ hω ↦
    monotone_nat_of_le_succ fun n ↦ by rcases hω n with h | h <;> omega

/-- Almost every path of `X` satisfies `X n ω ≤ n` for all `n : ℕ`. -/
theorem growthChain_ae_le (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, X n ω ≤ n := by
  filter_upwards [growthChain_ae_zero hX, growthChain_ae_step hX] with ω h0 hstep n
  induction n with | zero => exact h0.le | succ n ih => rcases hstep n with h | h <;> omega

section RealizationProb
variable [IsProbabilityMeasure μ]

/-- Every composition `ω ↦ f (X n ω)` with `f : ℕ → ℝ` is integrable under `growthChainLaw`. -/
theorem integrable_comp_growthChain (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    (f : ℕ → ℝ) (n : ℕ) : Integrable (fun ω ↦ f (X n ω)) μ :=
  Integrable.of_bound ((measurable_of_countable f).comp_aemeasurable
    ((measurable_pi_apply n).aemeasurable.comp_aemeasurable hX.aemeasurable)).aestronglyMeasurable
    (∑ k ∈ Finset.range (n + 1), ‖f k‖) <| (growthChain_ae_le hX).mono fun _ hω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hω n)))

end RealizationProb

/-- Any strongly measurable realization `X` with path law `growthChainLaw α hα` is a Markov chain
with respect to its natural filtration and `growthKernel α`. -/
theorem isMarkovChain_growthChain (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    @TauCeti.Probability.IsMarkovChain Ω ℕ _ _ (Filtration.natural X hX_m) X (growthKernel α)
      (isMarkovKernel_growthKernel hα) μ := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  rw [growthChainLaw_def] at hX
  exact ((TauCeti.Probability.hasLaw_markovChainLaw_iff_isMarkovChain_natural
    (Measure.dirac 0) hX_m).mp hX).2

/-- One-step conditional expectation formula for an arbitrary observable `f : ℕ → ℝ` of `X`. -/
theorem condExp_growthChain (hX_m : ∀ n, StronglyMeasurable (X n))
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (f : ℕ → ℝ) (n : ℕ) :
    μ[fun ω ↦ f (X (n + 1) ω) | Filtration.natural X hX_m n] =ᵐ[μ]
      fun ω ↦ α (X n ω) * f (X n ω) + (1 - α (X n ω)) * f (X n ω + 1) := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  let g : ℕ → ℝ := fun k ↦ if k ≤ n + 1 then f k else 0
  have hg_bdd : ∃ C : ℝ, ∀ k, ‖g k‖ ≤ C := ⟨∑ j ∈ Finset.range (n + 2), ‖f j‖, fun k ↦ by
    dsimp only [g]; split_ifs with hk
    · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · simpa only [norm_zero] using Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
  have hfg : (fun ω ↦ f (X (n + 1) ω)) =ᵐ[μ] fun ω ↦ g (X (n + 1) ω) :=
    (growthChain_ae_le hX).mono fun _ hω ↦
      (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hω (n + 1)))).symm
  have hint : (fun ω ↦ ∫ y, g y ∂growthKernel α (X n ω)) =ᵐ[μ]
      fun ω ↦ α (X n ω) * f (X n ω) + (1 - α (X n ω)) * f (X n ω + 1) := by
    filter_upwards [growthChain_ae_le hX] with ω hω
    rw [integral_growthKernel hα g (X n ω)]; have hn : X n ω ≤ n := hω n; dsimp only [g]
    rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (by omega))),
      ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot (by omega)))]
  exact (condExp_congr_ae hfg).trans (((isMarkovChain_growthChain hX_m hX).condExp_eq
    n g (measurable_of_countable g) hg_bdd).trans hint)

end Realization
end PathProperties

/-! ### 3. Distribution formulas (Theorem 4, `q = 1`, and line 353 erratum) -/

section Distributions

section Recurrence
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {α : ℕ → ℝ} {hα : ∀ i, α i ∈ Set.Icc 0 1} {X : ℕ → Ω → ℕ}

private lemma growthChain_measure_coord
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n k : ℕ) :
    μ {ω | X n ω = k} = μ.map (X n) {k} := by
  have hXn : AEMeasurable (X n) μ :=
    (measurable_pi_apply n).aemeasurable.comp_aemeasurable hX.aemeasurable
  rw [Measure.map_apply_of_aemeasurable hXn (measurableSet_singleton k)]; rfl

private lemma isFiniteMeasure_of_hasLaw
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) : IsFiniteMeasure μ := ⟨by
  have hmap := Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ
  rw [hX.map_eq, Set.preimage_univ] at hmap; rw [← hmap]; exact measure_lt_top _ _⟩

private lemma growthChain_map_succ_apply_singleton
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n k : ℕ) :
    μ {ω | X (n + 1) ω = k} =
      ∑' i : ℕ, μ {ω | X n ω = i} * ENNReal.ofReal (growthTransition α i k) := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  rw [growthChain_measure_coord hX (n + 1) k]; have hX' := hX; rw [growthChainLaw_def] at hX'
  have h1' : μ.map (X (n + 1)) = (growthKernel α) ∘ₘ (μ.map (X n)) := by
    have h1 := (HasLaw.eval_markovChainLaw (Measure.dirac 0) (growthKernel α) hX' (n + 1)).map_eq
    have h0 := (HasLaw.eval_markovChainLaw (Measure.dirac 0) (growthKernel α) hX' n).map_eq
    rw [h1, h0, Measure.comp_assoc, Nat.add_comm n 1, Kernel.pow_add, pow_one]
  rw [h1', Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _),
    lintegral_countable']
  exact tsum_congr fun i ↦ by
    rw [growthKernel_apply_singleton, growthChain_measure_coord hX n i, mul_comm]

/-- Time-zero state probabilities of `X`. -/
theorem growthChain_measureReal_zero (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    (k : ℕ) : μ.real {ω | X 0 ω = k} = if k = 0 then 1 else 0 := by
  have inst : IsMarkovKernel (growthKernel α) := isMarkovKernel_growthKernel hα
  rw [Measure.real, growthChain_measure_coord hX 0 k]; rw [growthChainLaw_def] at hX
  have h0 := (HasLaw.eval_markovChainLaw (Measure.dirac 0) (growthKernel α) hX 0).map_eq
  rw [pow_zero, Kernel.one_def, Measure.id_comp] at h0
  rw [h0, Measure.dirac_apply' _ (measurableSet_singleton k)]
  by_cases hk : k = 0 <;> simp [hk, Ne.symm]

/-- One-step recurrence at state `0`: `ℙ(X_{n+1} = 0) = α 0 * ℙ(X_n = 0)`. -/
theorem growthChain_measureReal_succ_zero (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    (n : ℕ) : μ.real {ω | X (n + 1) ω = 0} = α 0 * μ.real {ω | X n ω = 0} := by
  rw [Measure.real, growthChain_map_succ_apply_singleton hX n 0, tsum_eq_single 0]
  · simp only [growthTransition_self]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα 0).1, mul_comm, Measure.real]
  · intro i hi; simp [growthTransition_of_ne α (Ne.symm hi) (by omega)]

/-- One-step recurrence at state `k + 1`. -/
theorem growthChain_measureReal_succ_succ (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ)
    (n k : ℕ) : μ.real {ω | X (n + 1) ω = k + 1} =
      (1 - α k) * μ.real {ω | X n ω = k} + α (k + 1) * μ.real {ω | X n ω = k + 1} := by
  have _ : IsFiniteMeasure μ := isFiniteMeasure_of_hasLaw hX
  rw [Measure.real, growthChain_map_succ_apply_singleton hX n (k + 1)]
  have hsupp : ∀ i ∉ ({k, k + 1} : Finset ℕ),
      μ {ω | X n ω = i} * ENNReal.ofReal (growthTransition α i (k + 1)) = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [growthTransition_of_ne α (Ne.symm hi.2) (by omega)]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (Nat.succ_ne_self k).symm, growthTransition_succ,
    growthTransition_self, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
      ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [(hα k).2]),
    ENNReal.toReal_ofReal (hα (k + 1)).1]; simp only [Measure.real]; ring

end Recurrence

/-- Finite set of `(y_0, …, y_k) : Fin (k + 1) → ℕ` with `(∑ i, y i) + k = n`. -/
def failureConfigs (n k : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (n + 1)).filter fun y ↦ (∑ i, y i) + k = n

@[simp, grind =] theorem mem_failureConfigs_iff {n k : ℕ} {y : Fin (k + 1) → ℕ} :
    y ∈ failureConfigs n k ↔ (∑ i, y i) + k = n := by
  simp only [failureConfigs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hy i
  have hle : y i ≤ ∑ j, y j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private def failureWeight (α : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ y ∈ failureConfigs n k, ∏ i : Fin (k + 1), (α i.1) ^ (y i)

private lemma failureConfigs_zero_right (n : ℕ) : failureConfigs n 0 = {fun _ ↦ n} := by
  ext y; simp only [mem_failureConfigs_iff, Finset.mem_singleton]
  refine ⟨fun hy ↦ funext fun i ↦ ?_, fun hy ↦ by
    rw [hy]; change (∑ _ : Fin 1, n) + 0 = n; rw [Fin.sum_univ_one]; simp⟩
  rw [Fin.fin_one_eq_zero i]
  change (∑ j : Fin 1, y j) + 0 = n at hy; rw [Fin.sum_univ_one] at hy; omega

private lemma failureWeight_zero_zero (α : ℕ → ℝ) : failureWeight α 0 0 = 1 := by
  simp [failureWeight, failureConfigs_zero_right 0]
private lemma failureWeight_zero_succ (α : ℕ → ℝ) (k : ℕ) : failureWeight α 0 (k + 1) = 0 := by
  have hset : failureConfigs 0 (k + 1) = ∅ := by
    ext y; simp only [mem_failureConfigs_iff, Finset.notMem_empty, iff_false]; omega
  simp [failureWeight, hset]
private lemma failureWeight_succ_zero (α : ℕ → ℝ) (n : ℕ) :
    failureWeight α (n + 1) 0 = α 0 * failureWeight α n 0 := by
  simp [failureWeight, failureConfigs_zero_right, pow_succ']

private lemma failureWeight_sum_last_zero (α : ℕ → ℝ) (n k : ℕ) :
    ∑ y ∈ (failureConfigs (n + 1) (k + 1)).filter (fun y ↦ y (Fin.last (k + 1)) = 0),
        ∏ i : Fin (k + 2), (α i.1) ^ (y i) = failureWeight α n k :=
  Finset.sum_bij (fun y _ ↦ Fin.init y)
    (fun y hy ↦ by
      simp only [Finset.mem_filter, mem_failureConfigs_iff] at hy ⊢
      have htot := hy.1; rw [Fin.sum_univ_castSucc, hy.2, add_zero] at htot
      change (∑ i : Fin (k + 1), y i.castSucc) + k = n; omega)
    (fun _ hy1 _ hy2 heq ↦ by
      simp only [Finset.mem_filter] at hy1 hy2
      exact funext <| Fin.lastCases (hy1.2.trans hy2.2.symm) (congrFun heq))
    (fun y' hy' ↦ ⟨Fin.snoc y' 0, by
      simp only [Finset.mem_filter, mem_failureConfigs_iff] at hy' ⊢; refine ⟨?_, by simp⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]; omega,
      by simp⟩)
    (fun y hy ↦ by
      simp only [Finset.mem_filter] at hy
      rw [Fin.prod_univ_castSucc, hy.2, pow_zero, mul_one]; rfl)

private lemma failureWeight_sum_last_pos (α : ℕ → ℝ) (n k : ℕ) :
    ∑ y ∈ (failureConfigs (n + 1) (k + 1)).filter (fun y ↦ y (Fin.last (k + 1)) ≠ 0),
        ∏ i : Fin (k + 2), (α i.1) ^ (y i) = α (k + 1) * failureWeight α n (k + 1) := by
  rw [failureWeight, Finset.mul_sum]
  refine Finset.sum_bij (fun y _ ↦ Fin.snoc (Fin.init y) (y (Fin.last (k + 1)) - 1)) ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_filter, mem_failureConfigs_iff] at hy ⊢
    have hpos : 1 ≤ y (Fin.last (k + 1)) := Nat.one_le_iff_ne_zero.mpr hy.2
    have hsum : (∑ i : Fin (k + 1), y i.castSucc) + y (Fin.last (k + 1)) + (k + 1) = n + 1 := by
      simpa [Fin.sum_univ_castSucc, add_assoc] using hy.1
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hinit : ∑ i : Fin (k + 1), Fin.init y i = ∑ i : Fin (k + 1), y i.castSucc := rfl
    rw [hinit]; omega
  · intro y1 hy1 y2 hy2 heq; simp only [Finset.mem_filter] at hy1 hy2
    have hinit : Fin.init y1 = Fin.init y2 := by simpa using congrArg Fin.init heq
    have hlast := congrArg (fun f ↦ f (Fin.last (k + 1))) heq; simp only [Fin.snoc_last] at hlast
    have h1 : 1 ≤ y1 (Fin.last (k + 1)) := Nat.one_le_iff_ne_zero.mpr hy1.2
    have h2 : 1 ≤ y2 (Fin.last (k + 1)) := Nat.one_le_iff_ne_zero.mpr hy2.2
    exact funext <| Fin.lastCases (by omega) (fun j ↦ congrFun hinit j)
  · intro y' hy'
    refine ⟨Fin.snoc (Fin.init y') (y' (Fin.last (k + 1)) + 1), ?_,
      funext <| Fin.lastCases (by simp) (fun _ ↦ by simp; rfl)⟩
    simp only [Finset.mem_filter, mem_failureConfigs_iff] at hy' ⊢; refine ⟨?_, by simp⟩
    have hsum : (∑ i : Fin (k + 1), y' i.castSucc) + y' (Fin.last (k + 1)) + (k + 1) = n := by
      simpa [Fin.sum_univ_castSucc, add_assoc] using hy'
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hinit : ∑ i : Fin (k + 1), Fin.init y' i = ∑ i : Fin (k + 1), y' i.castSucc := rfl
    rw [hinit]; omega
  · intro y hy; simp only [Finset.mem_filter] at hy
    rw [Fin.prod_univ_castSucc]; symm; rw [Fin.prod_univ_castSucc]; symm
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
    have hinit : ∏ i : Fin (k + 1), (α (i.castSucc : Fin (k + 2)).1) ^ Fin.init y i =
        ∏ i : Fin (k + 1), (α (i.castSucc : Fin (k + 2)).1) ^ y i.castSucc := rfl
    have hsub : y (Fin.last (k + 1)) = (y (Fin.last (k + 1)) - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hy.2)).symm
    rw [hinit]; conv_lhs => rw [hsub, pow_succ']
    ring

private lemma failureWeight_succ_succ (α : ℕ → ℝ) (n k : ℕ) :
    failureWeight α (n + 1) (k + 1) =
      failureWeight α n k + α (k + 1) * failureWeight α n (k + 1) := by
  classical
  let s0 := (failureConfigs (n + 1) (k + 1)).filter fun y ↦ y (Fin.last (k + 1)) = 0
  let s1 := (failureConfigs (n + 1) (k + 1)).filter fun y ↦ y (Fin.last (k + 1)) ≠ 0
  have hpart : failureConfigs (n + 1) (k + 1) = s0 ∪ s1 := by
    ext y; simp only [s0, s1, Finset.mem_union, Finset.mem_filter]; tauto
  rw [failureWeight, hpart, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0),
    failureWeight_sum_last_zero, failureWeight_sum_last_pos]

section Formula

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Generalized distribution formula** for the pure-growth Markov chain `X_n^α`. -/
theorem growthChain_dist {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (n k : ℕ) :
    μ.real {ω | X n ω = k} = (∏ i ∈ Finset.range k, (1 - α i)) *
        ∑ y ∈ failureConfigs n k, ∏ i : Fin (k + 1), (α i.1) ^ (y i) := by
  change μ.real {ω | X n ω = k} = (∏ i ∈ Finset.range k, (1 - α i)) * failureWeight α n k
  induction n generalizing k with
  | zero =>
    rw [growthChain_measureReal_zero hX]
    cases k <;> simp [failureWeight_zero_zero, failureWeight_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [growthChain_measureReal_succ_zero hX, ih 0, failureWeight_succ_zero]; simp
    | succ k =>
      rw [growthChain_measureReal_succ_succ hX, ih k, ih (k + 1),
        failureWeight_succ_succ, Finset.prod_range_succ]; ring

/-- **Distribution of the Hopf-square Markov chain (Theorem 4)**:
for `0 ≤ q` (in particular `0 < q`) and all `n, k : ℕ`,
`ℙ(X_n = k) = ((-1; q)_k)⁻¹ * ∑_{y ∈ failureConfigs n k} ∏_{i=0}^k (q^i / (q^i + 1))^{y_i}`. -/
theorem hopfChain_dist {q : ℝ} (hq : 0 ≤ q) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) (n k : ℕ) :
    μ.real {ω | X n ω = k} = (TauCeti.qPochhammer (-1) q k)⁻¹ *
        ∑ y ∈ failureConfigs n k, ∏ i : Fin (k + 1), (q ^ i.1 / (q ^ i.1 + 1)) ^ (y i) := by
  have hpoch : (∏ i ∈ Finset.range k, (1 - hopfAlpha q i)) = (TauCeti.qPochhammer (-1) q k)⁻¹ := by
    rw [TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [one_sub_hopfAlpha hq, neg_one_mul, sub_neg_eq_add, add_comm 1 (q ^ i)]
  rw [growthChain_dist (hopfAlpha_mem_Icc hq) hX n k, hpoch]; rfl

/-- At `q = 1`, `ℙ(X_n = k) = C(n, k) * (1 / 2)^n`. -/
theorem hopfChain_q_one_dist {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 1 zero_le_one) μ) (n k : ℕ) :
    μ.real {ω | X n ω = k} = (n.choose k : ℝ) * (1 / 2 : ℝ) ^ n := by
  induction n generalizing k with
  | zero => rw [growthChain_measureReal_zero hX]; cases k <;> simp
  | succ n ih => cases k with
    | zero => rw [growthChain_measureReal_succ_zero hX, ih 0, hopfAlpha_one]; simp [pow_succ']
    | succ k => rw [growthChain_measureReal_succ_succ hX, ih k, ih (k + 1),
        hopfAlpha_one, hopfAlpha_one, Nat.choose_succ_succ]; push_cast; rw [pow_succ']; ring

private lemma hopfChain_q_one_expectation_canon (n : ℕ) :
    ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂(hopfChainLaw 1 zero_le_one) = (n : ℝ) / 2 := by
  let μ := hopfChainLaw 1 zero_le_one; let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  have hX : HasLaw (fun ω k ↦ X k ω) (growthChainLaw (hopfAlpha 1)
      (hopfAlpha_mem_Icc zero_le_one)) μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ k, StronglyMeasurable (X k) := fun k ↦ (measurable_pi_apply k).stronglyMeasurable
  induction n with
  | zero =>
    have hae0 : (fun ω : ℕ → ℕ ↦ (ω 0 : ℝ)) =ᵐ[μ] fun _ ↦ 0 :=
      (growthChain_ae_zero hX).mono fun ω h ↦ by have h0 : ω 0 = 0 := h; simp [h0]
    rw [integral_congr_ae hae0]; simp
  | succ n ih =>
    have hstep : (fun ω ↦ hopfAlpha 1 (X n ω) * (X n ω : ℝ) +
        (1 - hopfAlpha 1 (X n ω)) * ((X n ω + 1 : ℕ) : ℝ)) = fun ω ↦ (X n ω : ℝ) + 1 / 2 :=
      funext fun ω ↦ by simp only [hopfAlpha_one, Nat.cast_add, Nat.cast_one]; ring
    rw [← integral_condExp (Filtration.natural X hX_m |>.le n) (f := fun ω ↦ (X (n + 1) ω : ℝ)),
      integral_congr_ae (condExp_growthChain hX_m hX (fun k : ℕ ↦ (k : ℝ)) n), hstep,
      integral_add (integrable_comp_growthChain hX (fun k ↦ (k : ℝ)) n) (integrable_const (1 / 2)),
      integral_const, probReal_univ, one_smul]
    change ∫ ω : ℕ → ℕ, (ω n : ℝ) ∂μ + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2; rw [ih]; push_cast; ring

/-- At `q = 1`, the expected position at time `n` is `𝔼[X_n] = n / 2`. -/
theorem hopfChain_q_one_expectation {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw 1 zero_le_one) μ) (n : ℕ) :
    ∫ ω, (X n ω : ℝ) ∂μ = (n : ℝ) / 2 := by
  have hmap : ∫ ω, (X n ω : ℝ) ∂μ = ∫ x : ℕ → ℕ, (x n : ℝ) ∂(hopfChainLaw 1 zero_le_one) := by
    rw [← hX.map_eq]
    exact (integral_map hX.aemeasurable ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_pi_apply n)).aestronglyMeasurable).symm
  exact hmap.trans (hopfChain_q_one_expectation_canon n)

end Formula

/-- Counterexample showing that the displayed formula on line 353 of the source fails when the
extraneous exponent `y_i` is placed on `(1 - α(i))`. -/
theorem line353_typo_counterexample :
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    have hα : ∀ i, α i ∈ Set.Icc 0 1 := fun _ ↦ by norm_num
    (growthChainLaw α hα).real {ω : ℕ → ℕ | ω 1 = 1} = 1 / 2 ∧
      (∑ y ∈ failureConfigs 1 1,
        (∏ i : Fin 1, (1 - α i.1) ^ (y i.castSucc)) * ∏ i : Fin 2, (α i.1) ^ (y i)) = 1 ∧
      (growthChainLaw α hα).real {ω : ℕ → ℕ | ω 1 = 1} ≠
        ∑ y ∈ failureConfigs 1 1,
          (∏ i : Fin 1, (1 - α i.1) ^ (y i.castSucc)) * ∏ i : Fin 2, (α i.1) ^ (y i) := by
  intro α hα
  have hfilt : failureConfigs 1 1 = {0} := by
    ext y; simp only [mem_failureConfigs_iff, Finset.mem_singleton, Nat.add_eq_right]
    refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
    change ∑ i : Fin 2, y i = 0 at hy; rw [Fin.sum_univ_two] at hy
    ext i; fin_cases i <;> simp <;> omega
  have hreal : (growthChainLaw α hα).real {ω : ℕ → ℕ | ω 1 = 1} = 1 / 2 := by
    have hlaw : HasLaw (fun (ω : ℕ → ℕ) n ↦ ω n) (growthChainLaw α hα) (growthChainLaw α hα) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    rw [growthChain_dist hα hlaw 1 1, hfilt, Finset.sum_singleton]; norm_num [α]
  have htypo : (∑ y ∈ failureConfigs 1 1,
      (∏ i : Fin 1, (1 - α i.1) ^ (y i.castSucc)) * ∏ i : Fin 2, (α i.1) ^ (y i)) = 1 := by
    rw [hfilt, Finset.sum_singleton]; norm_num
  refine ⟨hreal, htypo, ?_⟩; rw [hreal, htypo]; norm_num

end Distributions

/-! ### 4. Hitting times (Theorem 5) and absorbing fundamental matrix inverse -/

section HittingTimes

/-- First hitting time `τ_N = inf {n ≥ 0 | X_n = N}` of state `N : ℕ` for a process `X`. -/
@[expose] noncomputable def hittingTime {Ω : Type*} (X : ℕ → Ω → ℕ) (N : ℕ) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n ω ↦ X n ω) {N} 0
theorem hittingTime_def {Ω : Type*} (X : ℕ → Ω → ℕ) (N : ℕ) :
    hittingTime X N = MeasureTheory.hittingAfter (fun n ω ↦ X n ω) {N} 0 := rfl

/-- `hittingTime X N` is a stopping time for the natural filtration of `X`. -/
theorem isStoppingTime_hittingTime {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℕ}
    (hX : ∀ n, StronglyMeasurable (X n)) (N : ℕ) :
    IsStoppingTime (Filtration.natural X hX) (hittingTime X N) :=
  (Filtration.stronglyAdapted_natural hX).adapted.isStoppingTime_hittingAfter
    (measurableSet_singleton N)
/-- The coordinate hitting time on `ℕ → ℕ` is a stopping time for `Filtration.piLE`. -/
theorem isStoppingTime_hittingTime_piLE (N : ℕ) : IsStoppingTime
    (Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (hittingTime (fun n (ω : ℕ → ℕ) ↦ ω n) N) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton N)

section HittingExpectation

private lemma lt_of_step_ne {x : ℕ → ℕ} {N n : ℕ} (hx0 : x 0 = 0)
    (hstep : ∀ j, x (j + 1) = x j ∨ x (j + 1) = x j + 1) (hN : 0 < N)
    (hne : ∀ j ≤ n, x j ≠ N) : x n < N := by
  induction n with | zero => rw [hx0]; exact hN | succ n ih =>
    have := ih fun j hj ↦ hne j (Nat.le_succ_of_le hj)
    have := hne (n + 1) le_rfl; rcases hstep n with h | h <;> omega

private noncomputable def hittingPot (α : ℕ → ℝ) (N x : ℕ) : ℝ := ∑ i ∈ Finset.Ico x N, (1 - α i)⁻¹
private lemma hittingPot_nonneg {α : ℕ → ℝ} {N : ℕ} (hα_lt : ∀ i < N, α i < 1) (x : ℕ) :
    0 ≤ hittingPot α N x := Finset.sum_nonneg fun i hi ↦
  inv_nonneg.mpr (sub_nonneg.mpr (hα_lt i (Finset.mem_Ico.mp hi).2).le)
private lemma hittingPot_le {α : ℕ → ℝ} {N : ℕ} (hα_lt : ∀ i < N, α i < 1) (x : ℕ) :
    hittingPot α N x ≤ hittingPot α N 0 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.zero_le x))
    fun i hi _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hα_lt i (Finset.mem_Ico.mp hi).2).le)

private lemma growth_stoppedPotential_martingale {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {N : ℕ} (hN : 0 < N) (hα_lt : ∀ i < N, α i < 1) :
    let μ := growthChainLaw α hα; let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
    let ℱ := Filtration.natural X (fun n ↦ (measurable_pi_apply n).stronglyMeasurable)
    let τ : (ℕ → ℕ) → ℕ∞ := hittingTime X N
    Martingale (fun n ω ↦ hittingPot α N (X (minStoppingTime τ n ω) ω) +
      (minStoppingTime τ n ω : ℝ)) ℱ μ := by
  intro μ X ℱ τ; let V := hittingPot α N
  let M : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦ V (X (minStoppingTime τ n ω) ω) + (minStoppingTime τ n ω : ℝ)
  have hX_law : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ n, StronglyMeasurable (X n) := fun n ↦ (measurable_pi_apply n).stronglyMeasurable
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_hittingTime hX_m N
  have hV_step : ∀ {x}, x < N → α x * V x + (1 - α x) * V (x + 1) - V x + 1 = 0 := fun {x} hx ↦ by
    have hd : V x = (1 - α x)⁻¹ + V (x + 1) := by
      dsimp only [V, hittingPot]; rw [Finset.sum_eq_sum_Ico_succ_bot hx]
    rw [hd]; field_simp [sub_ne_zero.mpr (hα_lt x hx).ne']; ring
  have hM_adp : StronglyAdapted ℱ M := fun n ↦ by
    rw [show M n = ∑ k ∈ Finset.range (n + 1),
        {ω | minStoppingTime τ n ω = k}.indicator (fun ω ↦ V (X k ω) + (k : ℝ)) from
      funext fun ω ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single (minStoppingTime τ n ω)]
        · simp [M]
        · intro k _ hk; simp [Set.indicator_of_notMem, hk.symm]
        · intro h; exact False.elim
            (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (minStoppingTime_le τ n ω))))]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hs : MeasurableSet[ℱ n] {ω | minStoppingTime τ n ω = k} := by
      rw [show {ω | minStoppingTime τ n ω = k} = {ω | (minStoppingTime τ n ω : ℕ∞) = k}
        from Set.ext fun _ ↦ ENat.natCast_inj.symm]
      exact ℱ.mono hk_le _ ((isStoppingTime_minStoppingTime hτ n).measurableSet_eq_of_countable k)
    exact ((((measurable_of_countable V).comp
      ((Filtration.stronglyAdapted_natural hX_m k).measurable)).add_const _).mono
        (ℱ.mono hk_le) le_rfl |>.stronglyMeasurable).indicator hs
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ Integrable.of_bound
    ((hM_adp n).mono (ℱ.le n)).aestronglyMeasurable (V 0 + n) <| Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (hittingPot_nonneg hα_lt _) (Nat.cast_nonneg _))]
      exact add_le_add (hittingPot_le hα_lt _) (Nat.cast_le.mpr (minStoppingTime_le τ n ω))
  refine martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int fun n ↦ ?_
  let D : (ℕ → ℕ) → ℝ := fun ω ↦ V (X (n + 1) ω) - V (X n ω) + 1
  have hD_int : Integrable D μ := Integrable.of_bound
    ((((measurable_of_countable V).comp (hX_m (n + 1)).measurable).sub
      ((measurable_of_countable V).comp (hX_m n).measurable)).add_const 1).aestronglyMeasurable
    (V 0 + 1) (Eventually.of_forall fun ω ↦ by
      have h1 : |V (X (n + 1) ω) - V (X n ω)| ≤ V 0 := abs_le.mpr
        ⟨by linarith [hittingPot_nonneg hα_lt (X (n + 1) ω), hittingPot_le hα_lt (X n ω)],
          by linarith [hittingPot_nonneg hα_lt (X n ω), hittingPot_le hα_lt (X (n + 1) ω)]⟩
      linarith [abs_add_le (V (X (n + 1) ω) - V (X n ω)) 1,
        show |1| = (1 : ℝ) by norm_num, Real.norm_eq_abs (V (X (n + 1) ω) - V (X n ω) + 1)])
  rw [show M (n + 1) - M n = ({ω | (n : ℕ∞) < τ ω}).indicator D from funext fun ω ↦ by
    dsimp only [Pi.sub_apply, M, D]; by_cases hω : (n : ℕ∞) < τ ω
    · have hn1 : ((n + 1 : ℕ) : ℕ∞) ≤ τ ω := by
        cases hτ_val : τ ω with
        | top => simp
        | coe k => exact mod_cast (by simpa [hτ_val] using hω : n + 1 ≤ k)
      rw [Set.indicator_of_mem hω, minStoppingTime_of_ge hn1, minStoppingTime_of_ge hω.le]
      push_cast; ring
    · have hτ_le : τ ω ≤ (n : ℕ∞) := not_lt.mp hω
      rw [Set.indicator_of_notMem hω, minStoppingTime_of_le (hτ_le.trans
        (ENat.natCast_le_natCast.mpr n.le_succ)), minStoppingTime_of_le hτ_le]; ring]
  refine (condExp_indicator hD_int (hτ.measurableSet_gt n)).trans ?_
  have hVn_m : StronglyMeasurable[ℱ n] (fun ω ↦ V (X n ω)) := ((measurable_of_countable V).comp
    (Filtration.stronglyAdapted_natural hX_m n).measurable).stronglyMeasurable
  have hVn_int := integrable_comp_growthChain hX_law V n
  have hV1_int := integrable_comp_growthChain hX_law V (n + 1)
  have hce_D : μ[D | ℱ n] =ᵐ[μ] fun ω ↦
      α (X n ω) * V (X n ω) + (1 - α (X n ω)) * V (X n ω + 1) - V (X n ω) + 1 := by
    change μ[(fun ω ↦ V (X (n + 1) ω)) - (fun ω ↦ V (X n ω)) + fun _ ↦ (1 : ℝ) | ℱ n] =ᵐ[μ] _
    refine (condExp_add (hV1_int.sub hVn_int) (integrable_const 1) _).trans ?_
    filter_upwards [condExp_sub hV1_int hVn_int (ℱ n), condExp_growthChain hX_m hX_law V n,
      (condExp_of_stronglyMeasurable (ℱ.le n) hVn_m hVn_int).eventuallyEq,
      show μ[fun _ : ℕ → ℕ ↦ (1 : ℝ) | ℱ n] =ᵐ[μ] fun _ ↦ (1 : ℝ) from by
        rw [condExp_const (ℱ.le n)]] with ω hcsub hc1 hc2 hc3
    simp only [Pi.add_apply, Pi.sub_apply] at hcsub hc1 hc2 hc3 ⊢; rw [hcsub, hc1, hc2, hc3]
  filter_upwards [hce_D, growthChain_ae_zero hX_law, growthChain_ae_step hX_law] with ω hce h0 hstep
  by_cases hω : (n : ℕ∞) < τ ω
  · rw [Set.indicator_of_mem hω, hce]
    exact hV_step (lt_of_step_ne h0 hstep hN fun j hj heq ↦
      notMem_of_lt_hittingAfter (k := j) (lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hj) hω)
        (Nat.zero_le j) heq)
  · rw [Set.indicator_of_notMem hω]; rfl

private lemma growth_hittingTime_canon {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {N : ℕ} (hα_lt : ∀ i < N, α i < 1) :
    let μ := growthChainLaw α hα; let X : ℕ → (ℕ → ℕ) → ℕ := fun n ω ↦ ω n
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ) ≠ ⊤ ∧ (∀ᵐ ω ∂μ, hittingTime X N ω < ⊤) ∧
      (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ).toReal = ∑ i ∈ Finset.range N, (1 - α i)⁻¹ := by
  intro μ X
  have hX_law : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hX_m : ∀ n, StronglyMeasurable (X n) := fun n ↦ (measurable_pi_apply n).stronglyMeasurable
  let ℱ := Filtration.natural X hX_m; let τ : (ℕ → ℕ) → ℕ∞ := hittingTime X N
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_hittingTime hX_m N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hτ0 : ∀ᵐ ω ∂μ, τ ω = 0 := (growthChain_ae_zero hX_law).mono fun ω hω ↦
      le_antisymm (hittingAfter_le_of_mem (Nat.zero_le 0) hω) (le_hittingAfter ω)
    have hint0 : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = 0 := (lintegral_eq_zero_iff'
      (measurable_toENNReal_stoppingTime hτ).aemeasurable).mpr (hτ0.mono fun _ hω ↦ by simp [hω])
    have hae_lt : ∀ᵐ ω ∂μ, τ ω < ⊤ := hτ0.mono fun _ hω ↦ by simp [hω]
    change (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ) ≠ ⊤ ∧ (∀ᵐ ω ∂μ, τ ω < ⊤) ∧
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal = ∑ i ∈ Finset.range 0, (1 - α i)⁻¹
    simp [hint0, hae_lt]
  · let V := hittingPot α N; let M : ℕ → (ℕ → ℕ) → ℝ := fun n ω ↦
      V (X (minStoppingTime τ n ω) ω) + (minStoppingTime τ n ω : ℝ)
    have hM_mart := growth_stoppedPotential_martingale hα hN hα_lt
    have hM0 : ∫ ω, M 0 ω ∂μ = V 0 := by
      have hae0 : M 0 =ᵐ[μ] fun _ ↦ V 0 := (growthChain_ae_zero hX_law).mono fun ω h0 ↦ by
        have h0' : X 0 ω = 0 := h0
        simp only [M]; rw [minStoppingTime_zero, h0', Nat.cast_zero, add_zero]
      rw [integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
    have hV_meas : ∀ n, Measurable (fun ω ↦ V (X (minStoppingTime τ n ω) ω)) := fun n ↦ by
      rw [show (fun ω ↦ V (X (minStoppingTime τ n ω) ω)) =
        fun ω ↦ M n ω - (minStoppingTime τ n ω : ℝ) from funext fun _ ↦ by simp [M]]
      exact ((hM_mart.stronglyAdapted n).mono (ℱ.le n)).measurable.sub
        ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_minStoppingTime hτ n))
    have hint_eq : ∀ n, ∫ ω, V (X (minStoppingTime τ n ω) ω) ∂μ +
        ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ = V 0 := fun n ↦ by
      have hV_int : Integrable (fun ω ↦ V (X (minStoppingTime τ n ω) ω)) μ := Integrable.of_bound
        (hV_meas n).aestronglyMeasurable (V 0) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hittingPot_nonneg hα_lt _)]; exact hittingPot_le hα_lt _)
      have hset := hM_mart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
      simp only [Measure.restrict_univ] at hset
      have hset' : ∫ ω, M 0 ω ∂μ =
          ∫ ω, (V (X (minStoppingTime τ n ω) ω) + (minStoppingTime τ n ω : ℝ)) ∂μ := hset
      rw [← integral_add hV_int (integrable_minStoppingTime hτ n), ← hset', hM0]
    have hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ⊤ := by
      have hsup : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≤ ENNReal.ofReal (V 0) := by
        rw [lintegral_stoppingTime_eq_iSup hτ]; refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
        have hV_nn_int : 0 ≤ ∫ ω, V (X (minStoppingTime τ n ω) ω) ∂μ :=
          integral_nonneg fun _ ↦ hittingPot_nonneg hα_lt _
        linarith [hint_eq n]
      exact (hsup.trans_lt ENNReal.ofReal_lt_top).ne
    have hae_lt : ∀ᵐ ω ∂μ, τ ω < ⊤ :=
      (ae_lt_top (measurable_toENNReal_stoppingTime hτ) hfin).mono fun _ ↦ ENat.toENNReal_lt_top.mp
    have htend_T : Tendsto (fun n ↦ ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) atTop
        (𝓝 (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal) := by
      rw [lintegral_stoppingTime_eq_iSup hτ]
      refine ((ENNReal.continuousAt_toReal (by rw [← lintegral_stoppingTime_eq_iSup hτ]; exact hfin
        )).tendsto.comp (tendsto_atTop_iSup fun _ _ hmn ↦ ENNReal.ofReal_le_ofReal (integral_mono
          (integrable_minStoppingTime hτ _) (integrable_minStoppingTime hτ _)
          fun ω ↦ Nat.cast_le.mpr (minStoppingTime_mono τ ω hmn)))).congr fun _ ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    have htend_V : Tendsto (fun n ↦ ∫ ω, V (X (minStoppingTime τ n ω) ω) ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero (ℕ → ℕ) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ V 0)
        (fun n ↦ (hV_meas n).aestronglyMeasurable) (integrable_const (V 0))
        (fun _ ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hittingPot_nonneg hα_lt _)]; exact hittingPot_le hα_lt _) ?_
      filter_upwards [hae_lt] with ω hω; lift τ ω to ℕ using hω.ne with k hk
      have hmem : X k ω = N := by
        have hk_wt : hittingAfter (fun n ω ↦ X n ω) {N} 0 ω = (k : WithTop ℕ) := hk.symm
        obtain ⟨j, hj, hXj⟩ := hittingAfter_le_iff (i := k).mp hk_wt.le
        have hjk : j = k := by by_contra hne; exact notMem_of_lt_hittingAfter (by
          rw [hk_wt]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hj.2 hne)) (Nat.zero_le j) hXj
        exact hjk ▸ hXj
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
      have hle : τ ω ≤ (n : ℕ∞) := by rw [← hk]; exact mod_cast hn
      rw [minStoppingTime_of_le hle, ← hk, ENat.toNat_natCast, hmem]; simp [V, hittingPot]
    have htend_T' : Tendsto (fun n ↦ ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) atTop (𝓝 (V 0)) := by
      rw [show (fun n ↦ ∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) =
        fun n ↦ V 0 - ∫ ω, V (X (minStoppingTime τ n ω) ω) ∂μ from funext fun n ↦ by
          linarith [hint_eq n]]
      simpa using tendsto_const_nhds.sub htend_V
    exact ⟨hfin, hae_lt, (tendsto_nhds_unique htend_T htend_T').trans
      (by dsimp only [V, hittingPot]; rw [Nat.Ico_zero_eq_range])⟩

section Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma lintegral_hittingTime_eq_canon {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1)
    {X : ℕ → Ω → ℕ} (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) (N : ℕ) :
    ∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ =
      ∫⁻ x, ENat.toENNReal (hittingTime (fun n (x : ℕ → ℕ) ↦ x n) N x) ∂(growthChainLaw α hα) := by
  have hm := measurable_toENNReal_stoppingTime (isStoppingTime_hittingTime_piLE N)
  change ∫⁻ ω, (fun x : ℕ → ℕ ↦ ENat.toENNReal (hittingTime (fun n x ↦ x n) N x))
      ((fun ω n ↦ X n ω) ω) ∂μ = _
  rw [← lintegral_map' hm.aemeasurable hX.aemeasurable, hX.map_eq]

/-- If `α i < 1` for all `i < N`, then `𝔼[τ_N] < ∞` (`≠ ⊤`). -/
theorem growth_hittingTime_ne_top {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {N : ℕ}
    (hα_lt : ∀ i < N, α i < 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ) ≠ ⊤ := by
  rw [lintegral_hittingTime_eq_canon hα hX N]; exact (growth_hittingTime_canon hα hα_lt).1

/-- If `α i < 1` for all `i < N`, then `X` hits `N` in finite time almost surely. -/
theorem growth_ae_hittingTime_lt_top {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {N : ℕ}
    (hα_lt : ∀ i < N, α i < 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    ∀ᵐ ω ∂μ, hittingTime X N ω < ⊤ := by
  have hm : MeasurableSet {x : ℕ → ℕ | hittingTime (fun n x ↦ x n) N x < ⊤} := by
    rw [show {x : ℕ → ℕ | hittingTime (fun n x ↦ x n) N x < ⊤} =
      (hittingTime (fun n (x : ℕ → ℕ) ↦ x n) N) ⁻¹' {⊤}ᶜ by ext x; simp [lt_top_iff_ne_top]]
    exact (measurableSet_singleton ⊤).compl.preimage (isStoppingTime_hittingTime_piLE N).measurable'
  exact (ae_map_iff hX.aemeasurable hm).mp
    (hX.map_eq.symm ▸ (growth_hittingTime_canon hα hα_lt).2.1)

/-- **Generalized hitting-time expectation**: `𝔼[τ_N] = ∑_{i=0}^{N-1} (1 - α(i))⁻¹`. -/
theorem growth_hittingTime_expectation {α : ℕ → ℝ} (hα : ∀ i, α i ∈ Set.Icc 0 1) {N : ℕ}
    (hα_lt : ∀ i < N, α i < 1) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (growthChainLaw α hα) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ).toReal = ∑ i ∈ Finset.range N, (1 - α i)⁻¹ := by
  rw [lintegral_hittingTime_eq_canon hα hX N]; exact (growth_hittingTime_canon hα hα_lt).2.2

/-- For `0 ≤ q`, the Hopf-square chain has finite expected hitting time to `N`. -/
theorem hopf_hittingTime_ne_top {q : ℝ} (hq : 0 ≤ q) (N : ℕ) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ) ≠ ⊤ :=
  growth_hittingTime_ne_top (hopfAlpha_mem_Icc hq) (fun i _ ↦ hopfAlpha_lt_one hq i) hX

/-- For `0 ≤ q`, the Hopf-square chain hits `N` in finite time almost surely. -/
theorem hopf_ae_hittingTime_lt_top {q : ℝ} (hq : 0 ≤ q) (N : ℕ) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) : ∀ᵐ ω ∂μ, hittingTime X N ω < ⊤ :=
  growth_ae_hittingTime_lt_top (hopfAlpha_mem_Icc hq) (fun i _ ↦ hopfAlpha_lt_one hq i) hX

/-- **Hitting time of the Hopf-square chain in sum form**: `𝔼[τ_N] = ∑_{i=0}^{N-1} (1 + q^i)`. -/
theorem hopf_hittingTime_expectation_sum {q : ℝ} (hq : 0 ≤ q) (N : ℕ) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ).toReal = ∑ i ∈ Finset.range N, (1 + q ^ i) := by
  rw [growth_hittingTime_expectation (hopfAlpha_mem_Icc hq) (fun i _ ↦ hopfAlpha_lt_one hq i) hX]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [one_sub_hopfAlpha hq, inv_inv, add_comm]

/-- **Hitting time of the Hopf-square chain (Theorem 5)**:
`𝔼[τ_N] = N + (q^N - 1) / (q - 1)` for `0 ≤ q, q ≠ 1`. -/
theorem hopf_hittingTime_expectation {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≠ 1) (N : ℕ) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ).toReal = (N : ℝ) + (q ^ N - 1) / (q - 1) := by
  rw [hopf_hittingTime_expectation_sum hq N hX, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, geom_sum_eq hq1]

end Transfer
end HittingExpectation

section AbsorbingMatrix

/-- Transient `N × N` submatrix `Q_N` of `growthTransition α` on `{0, …, N - 1}`. -/
@[expose] def growthSubmatrix (α : ℕ → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ growthTransition α i.1 j.1
theorem growthSubmatrix_apply (α : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    growthSubmatrix α N i j = growthTransition α i.1 j.1 := rfl
/-- Explicit `N × N` fundamental matrix `W_N` for the pure-growth chain on `{0, …, N - 1}`. -/
@[expose] noncomputable def growthFundamentalMatrix (α : ℕ → ℝ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then (1 - α j.1)⁻¹ else 0
theorem growthFundamentalMatrix_apply (α : ℕ → ℝ) (N : ℕ) (i j : Fin N) :
    growthFundamentalMatrix α N i j = if i ≤ j then (1 - α j.1)⁻¹ else 0 := rfl
/-- Transient `N × N` submatrix `Q_N` of the absorbing Hopf-square chain on `{0, …, N - 1}`. -/
@[expose] noncomputable def hopfSubmatrix (q : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  growthSubmatrix (hopfAlpha q) N
theorem hopfSubmatrix_def (q : ℝ) (N : ℕ) :
    hopfSubmatrix q N = growthSubmatrix (hopfAlpha q) N := rfl
/-- Explicit fundamental matrix `W_N` from the proof of Theorem 5. -/
@[expose] noncomputable def hopfFundamentalMatrix (q : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 + q ^ j.1 else 0
theorem hopfFundamentalMatrix_apply (q : ℝ) (N : ℕ) (i j : Fin N) :
    hopfFundamentalMatrix q N i j = if i ≤ j then 1 + q ^ j.1 else 0 := rfl
/-- When `0 ≤ q`, `hopfFundamentalMatrix q N = growthFundamentalMatrix (hopfAlpha q) N`. -/
theorem hopfFundamentalMatrix_eq_growthFundamentalMatrix {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    hopfFundamentalMatrix q N = growthFundamentalMatrix (hopfAlpha q) N := by
  ext i j; rw [hopfFundamentalMatrix_apply, growthFundamentalMatrix_apply]
  split_ifs <;> [rw [one_sub_hopfAlpha hq, inv_inv, add_comm]; rfl]

/-- Fundamental matrix identity `(I_N - Q_N) W_N = I_N` for the general pure-growth submatrix. -/
theorem one_sub_growthSubmatrix_mul {α : ℕ → ℝ} {N : ℕ} (hα : ∀ i < N, α i ≠ 1) :
    (1 - growthSubmatrix α N) * growthFundamentalMatrix α N = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext i k; rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [growthSubmatrix_apply, growthFundamentalMatrix_apply]
  have hne : 1 - α i.1 ≠ 0 := sub_ne_zero.mpr (hα i.1 i.isLt).symm
  by_cases hi1 : i.1 + 1 < N
  · let i1 : Fin N := ⟨i.1 + 1, hi1⟩
    have hne_idx : i ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp only [i1] at hv; omega
    have hqw : ∑ j : Fin N, growthTransition α i.1 j.1 * (if j ≤ k then (1 - α k.1)⁻¹ else 0) =
        α i.1 * (if i ≤ k then (1 - α k.1)⁻¹ else 0) +
          (1 - α i.1) * (if i1 ≤ k then (1 - α k.1)⁻¹ else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({i, i1} : Finset (Fin N)))]
      · rw [Finset.sum_pair hne_idx, growthTransition_self,
          show growthTransition α i.1 i1.1 = 1 - α i.1 from growthTransition_succ α i.1]
      · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [growthTransition_of_ne α (fun h ↦ hj.1 (Fin.ext h)) (fun h ↦ hj.2 (Fin.ext h))]
    rw [hqw]; by_cases hik : i = k
    · subst hik; have hnot : ¬ (i1 ≤ i) := fun h ↦ by change i.1 + 1 ≤ i.1 at h; omega
      simp [hnot]; field_simp [hne]
    · by_cases hlt : i ≤ k
      · have hi1_le : i1 ≤ k := by
          change i.1 + 1 ≤ k.1; have : i.1 ≤ k.1 := hlt
          have : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h); omega
        simp [hik, hlt, hi1_le]; ring
      · have hnot : ¬ (i1 ≤ k) := fun h ↦ hlt (le_trans (by change i.1 ≤ i.1 + 1; omega) h)
        simp [hik, hlt, hnot]
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        simp [growthTransition_of_ne α (fun h ↦ hji (Fin.ext h)) (fun h ↦ hi1 (h ▸ j.isLt))])
        (fun h ↦ False.elim (h (Finset.mem_univ i))), growthTransition_self]
    by_cases hik : i = k
    · subst hik; simp; field_simp [hne]
    · have hnot : ¬ (i ≤ k) := fun h ↦ hik (Fin.ext (by have : i.1 ≤ k.1 := h; omega))
      simp [hik, hnot]

/-- Left inverse identity `W_N (I_N - Q_N) = I_N` for the pure-growth fundamental matrix. -/
theorem growthFundamentalMatrix_mul_one_sub {α : ℕ → ℝ} {N : ℕ} (hα : ∀ i < N, α i ≠ 1) :
    growthFundamentalMatrix α N * (1 - growthSubmatrix α N) = 1 :=
  mul_eq_one_comm.mpr (one_sub_growthSubmatrix_mul hα)
/-- Matrix inverse formula `(I_N - Q_N)⁻¹ = W_N` for the pure-growth submatrix. -/
theorem one_sub_growthSubmatrix_inv {α : ℕ → ℝ} {N : ℕ} (hα : ∀ i < N, α i ≠ 1) :
    (1 - growthSubmatrix α N)⁻¹ = growthFundamentalMatrix α N :=
  Matrix.inv_eq_right_inv (one_sub_growthSubmatrix_mul hα)

private lemma upperTriangular_mulVec_one (f : ℕ → ℝ) (N : ℕ) :
    (Matrix.of fun i j : Fin N ↦ if i ≤ j then f j.1 else 0).mulVec (fun _ ↦ 1) =
      fun i ↦ ∑ j ∈ Finset.Ico i.1 N, f j := by
  ext i; simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.of_apply]; rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Row-sum formula `(W_N · 1)_i = ∑_{j=i}^{N-1} (1 - α(j))⁻¹`. -/
theorem growthFundamentalMatrix_mulVec_one (α : ℕ → ℝ) (N : ℕ) :
    (growthFundamentalMatrix α N).mulVec (fun _ ↦ 1) =
      fun i ↦ ∑ j ∈ Finset.Ico i.1 N, (1 - α j)⁻¹ :=
  upperTriangular_mulVec_one (fun j ↦ (1 - α j)⁻¹) N
/-- Fundamental matrix identity `(I_N - Q_N) W_N = I_N` for the Hopf-square submatrix (`0 ≤ q`). -/
theorem one_sub_hopfSubmatrix_mul {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (1 - hopfSubmatrix q N) * hopfFundamentalMatrix q N = 1 := by
  rw [hopfSubmatrix_def, hopfFundamentalMatrix_eq_growthFundamentalMatrix hq]
  exact one_sub_growthSubmatrix_mul fun i _ ↦ (hopfAlpha_lt_one hq i).ne
/-- Left inverse identity `W_N (I_N - Q_N) = I_N` for the Hopf-square submatrix (`0 ≤ q`). -/
theorem hopfFundamentalMatrix_mul_one_sub {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    hopfFundamentalMatrix q N * (1 - hopfSubmatrix q N) = 1 :=
  mul_eq_one_comm.mpr (one_sub_hopfSubmatrix_mul hq N)
/-- Matrix inverse formula `(I_N - Q_N)⁻¹ = W_N` for the Hopf-square submatrix (`0 ≤ q`). -/
theorem one_sub_hopfSubmatrix_inv {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (1 - hopfSubmatrix q N)⁻¹ = hopfFundamentalMatrix q N :=
  Matrix.inv_eq_right_inv (one_sub_hopfSubmatrix_mul hq N)
/-- Row-sum formula `(W_N · 1)_i = ∑_{j=i}^{N-1} (1 + q^j)`. -/
theorem hopfFundamentalMatrix_mulVec_one (q : ℝ) (N : ℕ) :
    (hopfFundamentalMatrix q N).mulVec (fun _ ↦ 1) =
      fun i ↦ ∑ j ∈ Finset.Ico i.1 N, (1 + q ^ j) :=
  upperTriangular_mulVec_one (fun j ↦ 1 + q ^ j) N
/-- For `0 < N` and `0 ≤ q`, `𝔼[τ_N]` equals entry `0` of `(I_N - Q_N)⁻¹ · 1 = W_N · 1`. -/
theorem hopf_hittingTime_expectation_eq_fundamentalMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : ℝ} (hq : 0 ≤ q) {N : ℕ} (hN : 0 < N) {X : ℕ → Ω → ℕ}
    (hX : HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq) μ) :
    (∫⁻ ω, ENat.toENNReal (hittingTime X N ω) ∂μ).toReal =
      ((1 - hopfSubmatrix q N)⁻¹.mulVec (fun _ ↦ 1)) ⟨0, hN⟩ := by
  rw [one_sub_hopfSubmatrix_inv hq N, hopfFundamentalMatrix_mulVec_one q N,
    hopf_hittingTime_expectation_sum hq N hX]; dsimp only; rw [Nat.Ico_zero_eq_range]

end AbsorbingMatrix
end HittingTimes
end HopfSquare
end Papers.arxiv_2510_05298
