module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Jha, Valentin Leplat, and Anh Huy
   Phan, "Market-Driven Subset Selection for Budgeted Training", arXiv:2510.02456 (v2),
   https://arxiv.org/abs/2510.02456v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2510_02456.MarketFramework

import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Theoretical Analysis of LMSR Market-Driven Subset Selection

This module formalizes Sections 4.1 and 4.4 of `\label{sec:theory}` of Ashish Jha, Valentin
Leplat, and Anh Huy Phan, *"Market-Driven Subset Selection for Budgeted Training"*
(`arXiv:2510.02456v2`); Section 4.2 lives in
`Papers/arxiv_2510_02456/UtilityRecovery.lean` and Section 4.3 lives in
`Papers/arxiv_2510_02456/CoverageDiversity.lean`:

1. **Maximum-entropy characterization** (`\label{prop:maxent}`,
   Figure 3): Shannon entropy `Papers.arxiv_2510_02456.shannonEntropy`, expected signal moments
   `Papers.arxiv_2510_02456.expectedSignal`, exponential-family distribution
   `Papers.arxiv_2510_02456.expFamilyDist`, the exact Kullback–Leibler entropy gap identity for
   moment-matched simplex distributions, unique maximization of Shannon entropy under linear signal
   moment constraints, Slater Lagrange-multiplier existence from strictly positive interior
   feasibility, a 2-point boundary counterexample showing necessity of strict positivity, LMSR
   price recovery under $\lambda_m = w_m / \beta$, monotonicity of Shannon entropy of
   `Papers.arxiv_2510_02456.lmsrPrice` in the liquidity $\beta > 0$, and a 3-example
   non-vacuity witness with two linearly independent signals.
2. **Robustness to signal corruption**: single-signal convex
   corruption `Papers.arxiv_2510_02456.corruptSignal`, share perturbation bounds under
   $[-\tau, \tau]$ clipping, the sharp $\ell_\infty \to \ell_1$ Lipschitz bound
   $\|p(q') - p(q)\|_1 \le \|q' - q\|_\infty / \beta$ for LMSR prices via the mean value theorem,
   the general corruption sensitivity bound
   $\|p' - p\|_1 \le 2 \tau \varepsilon w_{m^\star} / \beta$ for all $\beta > 0$, the literal paper
   bound $\|p' - p\|_1 \le 2 \beta \tau \varepsilon w_{m^\star}$ for $\beta \ge 1$, a compiling
   counterexample at $\beta = 1 / 2$ for the unguarded $\beta$-linear bound, and a non-vacuity
   witness at the paper's default $\beta = 2$, $\tau = 2$, $\varepsilon = 1/2$, $w = 1/2$.

## Main declarations

- `Papers.arxiv_2510_02456.shannonEntropy`, `Papers.arxiv_2510_02456.expectedSignal`,
  `Papers.arxiv_2510_02456.expFamilyDist`, `Papers.arxiv_2510_02456.shannonEntropy_nonneg`,
  `Papers.arxiv_2510_02456.shannonEntropy_le_log_card`,
  `Papers.arxiv_2510_02456.isSimplexWeightOn_expFamilyDist`,
  `Papers.arxiv_2510_02456.shannonEntropy_expFamilyDist_sub_eq_sum_klFun`,
  `Papers.arxiv_2510_02456.shannonEntropy_le_expFamilyDist`,
  `Papers.arxiv_2510_02456.shannonEntropy_eq_expFamilyDist_iff`,
  `Papers.arxiv_2510_02456.isGreatest_shannonEntropy_momentConstrained`,
  `Papers.arxiv_2510_02456.expFamilyDist_div_eq_lmsrPrice`,
  `Papers.arxiv_2510_02456.exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible`,
  `Papers.arxiv_2510_02456.isGreatest_shannonEntropy_of_strictlyPositiveFeasible`,
  `Papers.arxiv_2510_02456.exists_boundaryFeasible_not_expFamilyDist`,
  `Papers.arxiv_2510_02456.monotoneOn_shannonEntropy_lmsrPrice`,
  `Papers.arxiv_2510_02456.nonvacuity_maxEnt`: maximum-entropy characterization of LMSR prices
  and liquidity entropy monotonicity (Proposition 4.1 and Figure 3).
- `Papers.arxiv_2510_02456.corruptSignal`,
  `Papers.arxiv_2510_02456.aggregateShare_corruptSignal_sub`,
  `Papers.arxiv_2510_02456.abs_aggregateShare_corruptSignal_sub_le`,
  `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_sub_le`,
  `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta`,
  `Papers.arxiv_2510_02456.sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta`,
  `Papers.arxiv_2510_02456.exists_corruptSignal_l1_gt_mul_beta_of_beta_half`,
  `Papers.arxiv_2510_02456.nonvacuity_bounded_influence`: $\ell_\infty \to \ell_1$
  softmax/LMSR Lipschitz continuity and bounded influence under single-signal corruption
  (Lemma 4.4).

## Source correspondence

- Section: theoretical analysis overview (Sections 4.1 and 4.4).
- Proposition, Equation, and Figure
  (`\label{fig:lmsr-aggregation}`, panel 3):
  `shannonEntropy`, `shannonEntropy_def`, `expectedSignal`, `expectedSignal_def`, `expFamilyDist`,
  `expFamilyDist_def`, `expFamilyDist_apply`, `shannonEntropy_empty`, `shannonEntropy_nonneg`,
  `shannonEntropy_le_log_card`, `isSimplexWeightOn_expFamilyDist`,
  `sum_mul_aggregateShare_eq_of_expectedSignal_eq`,
  `shannonEntropy_expFamilyDist_sub_eq_sum_klFun`, `shannonEntropy_le_expFamilyDist`,
  `shannonEntropy_eq_expFamilyDist_iff`, `isGreatest_shannonEntropy_momentConstrained`,
  `expFamilyDist_div_eq_lmsrPrice`,
  `exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible`,
  `isGreatest_shannonEntropy_of_strictlyPositiveFeasible`,
  `exists_boundaryFeasible_not_expFamilyDist`, `monotoneOn_shannonEntropy_lmsrPrice`,
  `nonvacuity_maxEnt`.
- Lemma:
  `corruptSignal`, `corruptSignal_def`, `corruptSignal_apply`, `corruptSignal_self`,
  `corruptSignal_of_ne`, `aggregateShare_corruptSignal_sub`,
  `abs_aggregateShare_corruptSignal_sub_le`, `sum_abs_lmsrPrice_sub_le`,
  `sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta`,
  `sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta`,
  `exists_corruptSignal_l1_gt_mul_beta_of_beta_half`, `nonvacuity_bounded_influence`.

## Formalization notes

- **Proposition 4.1**: Exact Lagrange-multiplier existence
  (`exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible`) holds under Slater's
  strict-positivity condition (`∃ p₀, s.IsSimplexWeightOn p₀ ∧ (∀ i ∈ s, 0 < p₀ i) ∧ ...`),
  yielding the full `IsGreatest` and uniqueness characterization
  (`isGreatest_shannonEntropy_of_strictlyPositiveFeasible`). Without strict positivity, boundary
  moments on the simplex need not be realized by any finite-multiplier exponential family
  (`exists_boundaryFeasible_not_expFamilyDist`).
- **Lemma 4.4**: Because LMSR prices are defined by
  $p(q) = \mathrm{softmax}(q / \beta)$, the Jacobian $\nabla_q p(q) =
  \beta^{-1}(\mathrm{diag}(p) - p p^\top)$ scales as $\beta^{-1}$ rather than $\beta$. The sharp
  $\ell_\infty \to \ell_1$ Lipschitz constant of $q \mapsto \mathrm{softmax}(q / \beta)$ is
  $1 / \beta$ (`sum_abs_lmsrPrice_sub_le`), yielding
  $\|p' - p\|_1 \le 2 \tau \varepsilon w_{m^\star} / \beta$ for all $\beta > 0$
  (`sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta`). For $\beta \ge 1$ (including the paper's
  default $\beta = 2$), $\beta^{-1} \le \beta$ implies the stated bound
  $2 \beta \tau \varepsilon w_{m^\star}$ (`sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta`),
  whereas at $\beta = 1 / 2$ a two-example market violates $2 \beta \tau \varepsilon w_{m^\star}$
  (`exists_corruptSignal_l1_gt_mul_beta_of_beta_half`).
-/

public section

open Finset Filter Real Set
open scoped Topology

namespace Papers.arxiv_2510_02456

/-! ### Section 4.1: Maximum-Entropy Characterization -/

section MaxEnt

variable {κ ι : Type*}

/-- The Shannon entropy $H(p) = -\sum_{i \in s} p_i \log p_i$ of a weight vector `p : ι → ℝ` over a
finite example pool `s : Finset ι` (with the standard convention $0 \log 0 = 0$ inherited from
`Real.log 0 = 0`). -/
@[expose] noncomputable def shannonEntropy (s : Finset ι) (p : ι → ℝ) : ℝ :=
  -∑ i ∈ s, p i * Real.log (p i)

/-- The expected value $\mathbb{E}_p[s] = \sum_{i \in s} p_i s_i$ of a signal `sig : ι → ℝ` under
distribution `p : ι → ℝ` on `s : Finset ι`. -/
@[expose] def expectedSignal (s : Finset ι) (p : ι → ℝ) (sig : ι → ℝ) : ℝ :=
  ∑ i ∈ s, p i * sig i

/-- The exponential-family probability distribution
$p^\star_i \propto \exp(\sum_{m \in \text{signals}} \lambda_m s^{(m)}_i)$ on `s : Finset ι` with
Lagrange multipliers `lam : κ → ℝ` and signals `sig : κ → ι → ℝ`. -/
@[expose] noncomputable def expFamilyDist (s : Finset ι) (signals : Finset κ) (lam : κ → ℝ)
    (sig : κ → ι → ℝ) (i : ι) : ℝ :=
  s.softmax (aggregateShare signals lam sig) i

/-- Definitional expansion of `shannonEntropy`. -/
lemma shannonEntropy_def (s : Finset ι) (p : ι → ℝ) :
    shannonEntropy s p = -∑ i ∈ s, p i * Real.log (p i) :=
  rfl

/-- Definitional expansion of `expectedSignal`. -/
lemma expectedSignal_def (s : Finset ι) (p : ι → ℝ) (sig : ι → ℝ) :
    expectedSignal s p sig = ∑ i ∈ s, p i * sig i :=
  rfl

/-- Function-level definitional expansion of `expFamilyDist`. -/
lemma expFamilyDist_def (s : Finset ι) (signals : Finset κ) (lam : κ → ℝ) (sig : κ → ι → ℝ) :
    expFamilyDist s signals lam sig = s.softmax (aggregateShare signals lam sig) :=
  rfl

/-- Pointwise evaluation formula for `expFamilyDist`. -/
lemma expFamilyDist_apply (s : Finset ι) (signals : Finset κ) (lam : κ → ℝ) (sig : κ → ι → ℝ)
    (i : ι) :
    expFamilyDist s signals lam sig i = s.softmax (aggregateShare signals lam sig) i :=
  rfl

/-- On the empty pool `∅`, `shannonEntropy` evaluates to `0`. -/
@[simp, grind =]
lemma shannonEntropy_empty (p : ι → ℝ) :
    shannonEntropy (∅ : Finset ι) p = 0 := by
  simp [shannonEntropy_def]

/-- For any probability simplex weight `p` on `s` (`hp : s.IsSimplexWeightOn p`), the Shannon
entropy `shannonEntropy s p` is nonnegative. -/
theorem shannonEntropy_nonneg {s : Finset ι} {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) :
    0 ≤ shannonEntropy s p := by
  rw [shannonEntropy_def, neg_nonneg]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hpi_le : p i ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun j hj ↦ hp.1 j hj) hi
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i hi) (Real.log_nonpos (hp.1 i hi) hpi_le)

/-- For any probability simplex weight `p` on `s` (`hp : s.IsSimplexWeightOn p`), the Shannon
entropy `shannonEntropy s p` is at most `Real.log s.card`. -/
theorem shannonEntropy_le_log_card {s : Finset ι} {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) :
    shannonEntropy s p ≤ Real.log s.card := by
  have hbound := s.sum_mul_sub_sum_mul_log_le_logSumExp hp (fun _ ↦ (0 : ℝ))
  rw [s.logSumExp_const hp.nonempty 0, zero_add] at hbound
  simp only [mul_zero, Finset.sum_const_zero, zero_sub, ← shannonEntropy_def] at hbound
  exact hbound

/-- On any nonempty pool `s`, `expFamilyDist` belongs to the probability simplex
(`s.IsSimplexWeightOn`). -/
theorem isSimplexWeightOn_expFamilyDist {s : Finset ι} (hs : s.Nonempty) (signals : Finset κ)
    (lam : κ → ℝ) (sig : κ → ι → ℝ) :
    s.IsSimplexWeightOn (expFamilyDist s signals lam sig) :=
  s.isSimplexWeightOn_softmax hs (aggregateShare signals lam sig)

/-- Any distribution `p` matching all signal moments of `q` on `signals` has the same expected
linearly aggregated share $\sum_{i \in s} p_i q_i = \sum_{i \in s} q'_i q_i$. -/
theorem sum_mul_aggregateShare_eq_of_expectedSignal_eq {s : Finset ι} {signals : Finset κ}
    {p q : ι → ℝ} (lam : κ → ℝ) (sig : κ → ι → ℝ)
    (hmom : ∀ m ∈ signals, expectedSignal s p (sig m) = expectedSignal s q (sig m)) :
    ∑ i ∈ s, p i * aggregateShare signals lam sig i =
      ∑ i ∈ s, q i * aggregateShare signals lam sig i := by
  have hswap (r : ι → ℝ) :
      ∑ i ∈ s, r i * aggregateShare signals lam sig i =
        ∑ m ∈ signals, lam m * expectedSignal s r (sig m) := by
    simp only [aggregateShare_apply, expectedSignal_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap p, hswap q]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hmom m hm]

/-- Exact Kullback–Leibler entropy gap for the moment-constrained maximum-entropy problem: for
any simplex distribution `p` on `s` matching
the signal moments of `expFamilyDist s signals lam sig`, the entropy gap
$H(p^\star) - H(p)$ equals the Kullback–Leibler divergence
$\sum_{i \in s} p^\star_i\,\mathrm{klFun}(p_i / p^\star_i)$. -/
theorem shannonEntropy_expFamilyDist_sub_eq_sum_klFun {s : Finset ι} {signals : Finset κ}
    {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) (lam : κ → ℝ) (sig : κ → ι → ℝ)
    (hmom : ∀ m ∈ signals,
      expectedSignal s p (sig m) =
        expectedSignal s (expFamilyDist s signals lam sig) (sig m)) :
    shannonEntropy s (expFamilyDist s signals lam sig) - shannonEntropy s p =
      ∑ i ∈ s, expFamilyDist s signals lam sig i *
        InformationTheory.klFun (p i / expFamilyDist s signals lam sig i) := by
  have hs : s.Nonempty := hp.nonempty
  set f := aggregateShare signals lam sig
  have hpStar : s.IsSimplexWeightOn (s.softmax f) := s.isSimplexWeightOn_softmax hs f
  have hEqStar :
      ∑ i ∈ s, s.softmax f i * f i - ∑ i ∈ s, s.softmax f i * Real.log (s.softmax f i) =
        s.logSumExp f :=
    (s.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hpStar f).mpr fun _ _ ↦ rfl
  have hkl := s.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp f
  have hmom_sum : ∑ i ∈ s, p i * f i = ∑ i ∈ s, s.softmax f i * f i :=
    sum_mul_aggregateShare_eq_of_expectedSignal_eq lam sig hmom
  rw [expFamilyDist_def, shannonEntropy_def, shannonEntropy_def, ← hkl, ← hEqStar, hmom_sum]
  ring

/-- **Maximum-Entropy Aggregation Inequality (Proposition 4.1)**: among all
probability distributions `p` on `s` satisfying the linear moment constraints
$\mathbb{E}_p[s^{(m)}] = \mathbb{E}_{p^\star}[s^{(m)}]$ for all $m \in \text{signals}$, the
exponential-family distribution `expFamilyDist s signals lam sig` maximizes Shannon entropy. -/
theorem shannonEntropy_le_expFamilyDist {s : Finset ι} {signals : Finset κ}
    {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) (lam : κ → ℝ) (sig : κ → ι → ℝ)
    (hmom : ∀ m ∈ signals,
      expectedSignal s p (sig m) =
        expectedSignal s (expFamilyDist s signals lam sig) (sig m)) :
    shannonEntropy s p ≤ shannonEntropy s (expFamilyDist s signals lam sig) := by
  refine sub_nonneg.mp ?_
  rw [shannonEntropy_expFamilyDist_sub_eq_sum_klFun hp lam sig hmom]
  exact Finset.sum_nonneg fun i hi ↦
    mul_nonneg (s.softmax_nonneg _ i)
      (InformationTheory.klFun_nonneg (div_nonneg (hp.1 i hi) (s.softmax_nonneg _ i)))

/-- **Strict Uniqueness of the Maximum-Entropy Distribution (Proposition 4.1)**: a
moment-matched simplex distribution `p` on `s` attains the maximum
Shannon entropy `shannonEntropy s (expFamilyDist s signals lam sig)` if and only if `p` agrees
with `expFamilyDist s signals lam sig` on `s`. -/
theorem shannonEntropy_eq_expFamilyDist_iff {s : Finset ι} {signals : Finset κ}
    {p : ι → ℝ} (hp : s.IsSimplexWeightOn p) (lam : κ → ℝ) (sig : κ → ι → ℝ)
    (hmom : ∀ m ∈ signals,
      expectedSignal s p (sig m) =
        expectedSignal s (expFamilyDist s signals lam sig) (sig m)) :
    shannonEntropy s p = shannonEntropy s (expFamilyDist s signals lam sig) ↔
      ∀ i ∈ s, p i = expFamilyDist s signals lam sig i := by
  have hs : s.Nonempty := hp.nonempty
  set f := aggregateShare signals lam sig
  have hpStar : s.IsSimplexWeightOn (s.softmax f) := s.isSimplexWeightOn_softmax hs f
  have hEqStar :
      ∑ i ∈ s, s.softmax f i * f i - ∑ i ∈ s, s.softmax f i * Real.log (s.softmax f i) =
        s.logSumExp f :=
    (s.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hpStar f).mpr fun _ _ ↦ rfl
  have hmom_sum : ∑ i ∈ s, p i * f i = ∑ i ∈ s, s.softmax f i * f i :=
    sum_mul_aggregateShare_eq_of_expectedSignal_eq lam sig hmom
  have hiff :
      shannonEntropy s p = shannonEntropy s (expFamilyDist s signals lam sig) ↔
        ∑ i ∈ s, p i * f i - ∑ i ∈ s, p i * Real.log (p i) = s.logSumExp f := by
    rw [expFamilyDist_def, shannonEntropy_def, shannonEntropy_def, ← hEqStar, hmom_sum]
    constructor <;> intro h <;> linarith
  rw [hiff, s.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hp f]
  rfl

/-- `IsGreatest` formulation of Proposition 4.1:
on a nonempty pool `s`, `shannonEntropy s (expFamilyDist s signals lam sig)` is the greatest
Shannon entropy over the moment-constrained simplex. -/
theorem isGreatest_shannonEntropy_momentConstrained {s : Finset ι} (hs : s.Nonempty)
    (signals : Finset κ) (lam : κ → ℝ) (sig : κ → ι → ℝ) :
    IsGreatest
      (shannonEntropy s ''
        {p | s.IsSimplexWeightOn p ∧
          ∀ m ∈ signals,
            expectedSignal s p (sig m) =
              expectedSignal s (expFamilyDist s signals lam sig) (sig m)})
      (shannonEntropy s (expFamilyDist s signals lam sig)) := by
  refine ⟨⟨expFamilyDist s signals lam sig,
    ⟨isSimplexWeightOn_expFamilyDist hs signals lam sig, fun _ _ ↦ rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨p, ⟨hp, hmom⟩, rfl⟩
  exact shannonEntropy_le_expFamilyDist hp lam sig hmom

/-- Setting the Lagrange multipliers to $\lambda_m = w_m / \beta$ in `expFamilyDist` recovers the
LMSR price distribution `lmsrPrice s β (aggregateShare signals w sig)`. -/
theorem expFamilyDist_div_eq_lmsrPrice (s : Finset ι) (signals : Finset κ) (w : κ → ℝ) (β : ℝ)
    (sig : κ → ι → ℝ) :
    expFamilyDist s signals (fun m ↦ w m / β) sig =
      lmsrPrice s β (aggregateShare signals w sig) := by
  ext i
  rw [expFamilyDist_apply, lmsrPrice_apply]
  congr 1
  ext j
  simp only [aggregateShare_apply, Finset.sum_div, div_mul_eq_mul_div]

private noncomputable def evalSub [DecidableEq ι] (s : Finset ι)
    (u : EuclideanSpace ℝ s) (i : ι) : ℝ :=
  if hi : i ∈ s then u ⟨i, hi⟩ else 0

private lemma evalSub_add [DecidableEq ι] (s : Finset ι)
    (u v : EuclideanSpace ℝ s) (i : ι) :
    evalSub s (u + v) i = evalSub s u i + evalSub s v i := by
  dsimp only [evalSub]
  split_ifs <;> simp

private lemma evalSub_smul [DecidableEq ι] (s : Finset ι) (c : ℝ)
    (u : EuclideanSpace ℝ s) (i : ι) :
    evalSub s (c • u) i = c * evalSub s u i := by
  dsimp only [evalSub]
  split_ifs <;> simp

private lemma evalSub_zero [DecidableEq ι] (s : Finset ι) (i : ι) :
    evalSub s 0 i = 0 := by
  dsimp only [evalSub]
  split_ifs <;> simp

private lemma continuous_evalSub [DecidableEq ι] (s : Finset ι) (i : ι) :
    Continuous (fun u : EuclideanSpace ℝ s ↦ evalSub s u i) := by
  by_cases hi : i ∈ s
  · simpa only [evalSub, dite_eq_left hi] using
      PiLp.continuous_apply 2 (fun _ : s ↦ ℝ) ⟨i, hi⟩
  · have hfn : (fun u : EuclideanSpace ℝ s ↦ evalSub s u i) = fun _ ↦ 0 :=
      funext fun u ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim
    rw [hfn]
    exact continuous_const

private lemma continuous_finset_sum {E : Type*} [TopologicalSpace E]
    (t : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup' {E : Type*} [TopologicalSpace E]
    (t : Finset ι) (ht : t.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ t.sup' ht (fun i ↦ f i x)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun :
        (fun x ↦ (t.cons a ha).sup' _ (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_inf' {E : Type*} [TopologicalSpace E]
    (t : Finset ι) (ht : t.Nonempty) (f : ι → E → ℝ) (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x ↦ t.inf' ht (fun i ↦ f i x)) := by
  classical
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun :
        (fun x ↦ (t.cons a ha).inf' _ (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) :=
      funext fun x ↦ Finset.inf'_cons ht (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma sup'_smul_evalSub [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ s) :
    s.sup' hs (evalSub s (c • u)) = c * s.sup' hs (evalSub s u) := by
  refine le_antisymm ?_ ?_
  · refine s.sup'_le hs _ fun i hi ↦ ?_
    rw [evalSub_smul]
    exact mul_le_mul_of_nonneg_left (s.le_sup' (evalSub s u) hi) hc
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨i₀, hi₀⟩ := hs
      rw [zero_mul]
      exact (by rw [zero_smul, evalSub_zero] : (0 : ℝ) ≤ evalSub s ((0 : ℝ) • u) i₀).trans
        (s.le_sup' (evalSub s ((0 : ℝ) • u)) hi₀)
    · rw [← le_div_iff₀' hc_pos]
      refine s.sup'_le hs _ fun i hi ↦ ?_
      rw [le_div_iff₀' hc_pos, ← evalSub_smul]
      exact s.le_sup' (evalSub s (c • u)) hi

private lemma inf'_smul_evalSub [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ s) :
    s.inf' hs (evalSub s (c • u)) = c * s.inf' hs (evalSub s u) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨i₀, hi₀⟩ := hs
      rw [zero_mul]
      exact (s.inf'_le (evalSub s ((0 : ℝ) • u)) hi₀).trans
        (by rw [zero_smul, evalSub_zero])
    · rw [← div_le_iff₀' hc_pos]
      refine s.le_inf' hs _ fun i hi ↦ ?_
      rw [div_le_iff₀' hc_pos, ← evalSub_smul]
      exact s.inf'_le (evalSub s (c • u)) hi
  · refine s.le_inf' hs _ fun i hi ↦ ?_
    rw [evalSub_smul]
    exact mul_le_mul_of_nonneg_left (s.inf'_le (evalSub s u) hi) hc

/-- **Slater Lagrange-Multiplier Existence (Proposition 4.1)**: if there exists a strictly
positive probability distribution `p₀` on `s`
matching all target signal moments `expectedSignal s p₀ (sig m) = target m` (`m ∈ signals`), then
there exists a multiplier vector `lam : κ → ℝ` such that `expFamilyDist s signals lam sig`
matches all target moments. -/
theorem exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible
    {s : Finset ι} (hs : s.Nonempty) (signals : Finset κ) (sig : κ → ι → ℝ)
    (target : κ → ℝ)
    (hfeas : ∃ p₀ : ι → ℝ, s.IsSimplexWeightOn p₀ ∧ (∀ i ∈ s, 0 < p₀ i) ∧
      ∀ m ∈ signals, expectedSignal s p₀ (sig m) = target m) :
    ∃ lam : κ → ℝ, ∀ m ∈ signals,
      expectedSignal s (expFamilyDist s signals lam sig) (sig m) = target m := by
  classical
  obtain ⟨p₀, hp₀, hp₀_pos, hp₀_mom⟩ := hfeas
  let E := EuclideanSpace ℝ s
  let A : (signals → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ WithLp.toLp 2 (fun i : s ↦ ∑ m ∈ signals.attach, c m * sig m.1 i.1)
      map_add' := fun c₁ c₂ ↦ by
        ext i
        rw [PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i
        rw [PiLp.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, smul_eq_mul, RingHom.id_apply]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] }
  let W : Submodule ℝ E := LinearMap.range A
  let C : Submodule ℝ E :=
    { carrier := {u : E | ∃ c : ℝ, ∀ i : s, u i = c}
      add_mem' := by
        rintro u v ⟨cu, hu⟩ ⟨cv, hv⟩
        exact ⟨cu + cv, fun i ↦ by rw [PiLp.add_apply, hu i, hv i]⟩
      zero_mem' := ⟨0, fun _ ↦ rfl⟩
      smul_mem' := by
        rintro r u ⟨c, hu⟩
        exact ⟨r * c, fun i ↦ by rw [PiLp.smul_apply, smul_eq_mul, hu i]⟩ }
  let K_in_W : Submodule ℝ W := (W ⊓ C).comap W.subtype
  obtain ⟨W₀_in_W, hcompl⟩ := Submodule.exists_isCompl K_in_W
  let W₀ : Submodule ℝ E := W₀_in_W.map W.subtype
  have hW₀_le_W : W₀ ≤ W := Submodule.map_subtype_le W W₀_in_W
  have hW_decomp : ∀ u ∈ W, ∃ u₀ ∈ W₀, ∃ k ∈ C, u = u₀ + k := by
    intro u hu
    have hmem : (⟨u, hu⟩ : W) ∈ K_in_W ⊔ W₀_in_W := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨k, hk, w₀, hw₀, hsum⟩ := Submodule.mem_sup.mp hmem
    refine ⟨(w₀ : E), Submodule.mem_map_of_mem hw₀, (k : E), hk.2, ?_⟩
    have hcoe := congrArg Subtype.val hsum
    simpa only [Submodule.coe_add, add_comm] using hcoe.symm
  have hW₀_inter_C : ∀ u ∈ W₀, u ∈ C → u = 0 := by
    rintro u ⟨w₀, hw₀, rfl⟩ huC
    have hk : w₀ ∈ K_in_W := ⟨w₀.2, huC⟩
    have hbot : w₀ ∈ K_in_W ⊓ W₀_in_W := ⟨hk, hw₀⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
    simp [hbot]
  let Ψ : E → ℝ := fun u ↦ s.logSumExp (evalSub s u) - ∑ i ∈ s, p₀ i * evalSub s u i
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.sub ?_
      (continuous_finset_sum s (fun i u ↦ p₀ i * evalSub s u i) fun i _ ↦
        continuous_const.mul (continuous_evalSub s i))
    have hsum_cont : Continuous (fun u : E ↦ ∑ i ∈ s, Real.exp (evalSub s u i)) :=
      continuous_finset_sum s (fun i u ↦ Real.exp (evalSub s u i)) fun i _ ↦
        Real.continuous_exp.comp (continuous_evalSub s i)
    have hsum_ne : ∀ u : E, ∑ i ∈ s, Real.exp (evalSub s u i) ≠ 0 :=
      fun u ↦ (s.sum_exp_pos hs (evalSub s u)).ne'
    simpa only [Finset.logSumExp_def] using hsum_cont.log hsum_ne
  have hΨ_shift : ∀ (u : E) {k : E}, k ∈ C → Ψ (u + k) = Ψ u := by
    rintro u k ⟨c, hk⟩
    have hev : ∀ i ∈ s, evalSub s (u + k) i = evalSub s u i + c := by
      intro i hi
      rw [evalSub_add]
      congr 1
      dsimp only [evalSub]
      rw [dite_eq_left hi]
      exact hk ⟨i, hi⟩
    have hlse : s.logSumExp (evalSub s (u + k)) = s.logSumExp (evalSub s u) + c := by
      have hcongr :
          s.logSumExp (evalSub s (u + k)) = s.logSumExp (fun i ↦ evalSub s u i + c) := by
        simp only [Finset.logSumExp_def]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hev i hi]
      rw [hcongr, s.logSumExp_add_const hs]
    have hlin : ∑ i ∈ s, p₀ i * evalSub s (u + k) i = (∑ i ∈ s, p₀ i * evalSub s u i) + c := by
      calc
        ∑ i ∈ s, p₀ i * evalSub s (u + k) i
          = ∑ i ∈ s, p₀ i * (evalSub s u i + c) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hev i hi]
        _ = (∑ i ∈ s, p₀ i * evalSub s u i) + (∑ i ∈ s, p₀ i) * c := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ i ∈ s, p₀ i * evalSub s u i) + c := by rw [hp₀.2, one_mul]
    simp only [Ψ, hlse, hlin]
    ring
  let osc : E → ℝ := fun u ↦ s.sup' hs (evalSub s u) - s.inf' hs (evalSub s u)
  have hosc_cont : Continuous osc :=
    (continuous_finset_sup' s hs _ fun i _ ↦ continuous_evalSub s i).sub
      (continuous_finset_inf' s hs _ fun i _ ↦ continuous_evalSub s i)
  have hosc_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ u : E, osc (c • u) = c * osc u := by
    intro c hc u
    simp only [osc, sup'_smul_evalSub hs hc, inf'_smul_evalSub hs hc, mul_sub]
  let pMin : ℝ := s.inf' hs p₀
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hs).mpr hp₀_pos
  have hΨ_ge : ∀ u : E, pMin * osc u ≤ Ψ u := by
    intro u
    obtain ⟨iMin, hiMin, hiMin_eq⟩ := s.exists_mem_eq_inf' hs (evalSub s u)
    set M := s.sup' hs (evalSub s u)
    have hM_le : M ≤ s.logSumExp (evalSub s u) := s.sup'_le_logSumExp hs (evalSub s u)
    have hosc_nonneg : 0 ≤ osc u := by
      have : evalSub s u iMin ≤ M := s.le_sup' (evalSub s u) hiMin
      dsimp only [osc]
      linarith
    have hterm_nonneg : ∀ i ∈ s, 0 ≤ p₀ i * (M - evalSub s u i) := fun i hi ↦
      mul_nonneg (hp₀.1 i hi) (sub_nonneg.mpr (s.le_sup' (evalSub s u) hi))
    have hsingle : p₀ iMin * (M - evalSub s u iMin) ≤ ∑ i ∈ s, p₀ i * (M - evalSub s u i) :=
      Finset.single_le_sum hterm_nonneg hiMin
    have hsum_eq :
        ∑ i ∈ s, p₀ i * (M - evalSub s u i) = M - ∑ i ∈ s, p₀ i * evalSub s u i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp₀.2, one_mul]
    have hpMin_le : pMin ≤ p₀ iMin := s.inf'_le p₀ hiMin
    have hmul_le : pMin * osc u ≤ p₀ iMin * (M - evalSub s u iMin) := by
      rw [← hiMin_eq]
      exact mul_le_mul_of_nonneg_right hpMin_le hosc_nonneg
    dsimp only [Ψ]
    linarith [hM_le, hsingle, hsum_eq, hmul_le]
  have hexists_min_W₀ : ∃ uStar ∈ W₀, ∀ u ∈ W₀, Ψ uStar ≤ Ψ u := by
    let S : Set E := (W₀ : Set E) ∩ Metric.sphere (0 : E) 1
    by_cases hS : S.Nonempty
    · have hS_compact : IsCompact S :=
        (isCompact_closedBall (0 : E) 1).of_isClosed_subset
          (W₀.isClosed_of_finiteDimensional.inter Metric.isClosed_sphere)
          (Set.inter_subset_right.trans Metric.sphere_subset_closedBall)
      obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
        hS_compact.exists_isMinOn hS hosc_cont.continuousOn
      let δ : ℝ := osc vStar
      have hδ_pos : 0 < δ := by
        have hv_ne : vStar ≠ 0 := by
          intro hzero
          have hnorm : ‖vStar‖ = 1 := mem_sphere_zero_iff_norm.mp hvStar_mem.2
          simp [hzero] at hnorm
        have hosc_nonneg : 0 ≤ osc vStar := by
          obtain ⟨i₀, hi₀⟩ := hs
          have h1 := s.inf'_le (evalSub s vStar) hi₀
          have h2 := s.le_sup' (evalSub s vStar) hi₀
          dsimp only [osc]
          linarith
        rcases eq_or_lt_of_le hosc_nonneg with h0 | hpos
        · exfalso
          apply hv_ne
          refine hW₀_inter_C vStar hvStar_mem.1 ⟨s.inf' hs (evalSub s vStar), fun i ↦ ?_⟩
          have h1 : s.inf' hs (evalSub s vStar) ≤ evalSub s vStar i.1 :=
            s.inf'_le (evalSub s vStar) i.2
          have h2 : evalSub s vStar i.1 ≤ s.sup' hs (evalSub s vStar) :=
            s.le_sup' (evalSub s vStar) i.2
          have heq_sup : s.sup' hs (evalSub s vStar) = s.inf' hs (evalSub s vStar) := by
            dsimp only [osc] at h0
            linarith
          have hpt_eq : evalSub s vStar i.1 = s.inf' hs (evalSub s vStar) := by linarith
          dsimp only [evalSub] at hpt_eq
          rwa [dite_eq_left i.2] at hpt_eq
        · exact hpos
      have hosc_coercive : ∀ u ∈ W₀, δ * ‖u‖ ≤ osc u := by
        intro u hu
        by_cases hu0 : u = 0
        · simp [hu0, osc, evalSub_zero]
        · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          have hu_unit : (‖u‖⁻¹ • u) ∈ S := by
            refine ⟨W₀.smul_mem ‖u‖⁻¹ hu, ?_⟩
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
          have hle : osc vStar ≤ osc (‖u‖⁻¹ • u) := hvStar_min hu_unit
          rw [hosc_smul (inv_nonneg.mpr hnorm_pos.le) u] at hle
          have hmul := mul_le_mul_of_nonneg_right hle hnorm_pos.le
          have hrhs : ‖u‖⁻¹ * osc u * ‖u‖ = osc u := by
            rw [mul_assoc, mul_comm (osc u), ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
          dsimp only [δ]
          linarith
      let R : ℝ := (Ψ 0 + 1) / (pMin * δ)
      have hΨ0_nonneg : 0 ≤ Ψ 0 := by
        have hle := hΨ_ge 0
        have hosc0 : osc 0 = 0 := by simp [osc, evalSub_zero]
        rwa [hosc0, mul_zero] at hle
      have hpδ_pos : 0 < pMin * δ := mul_pos hpMin_pos hδ_pos
      have hR_nonneg : 0 ≤ R := div_nonneg (by linarith) hpδ_pos.le
      let B : Set E := (W₀ : Set E) ∩ Metric.closedBall (0 : E) R
      have hB_ne : B.Nonempty := ⟨0, W₀.zero_mem, Metric.mem_closedBall_self hR_nonneg⟩
      have hB_compact : IsCompact B :=
        (isCompact_closedBall (0 : E) R).of_isClosed_subset
          (W₀.isClosed_of_finiteDimensional.inter Metric.isClosed_closedBall)
          Set.inter_subset_right
      obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
        hB_compact.exists_isMinOn hB_ne hΨ_cont.continuousOn
      refine ⟨uStar, huStar_mem.1, fun u hu ↦ ?_⟩
      by_cases hu_le : ‖u‖ ≤ R
      · exact huStar_min ⟨hu, mem_closedBall_zero_iff.mpr hu_le⟩
      · have hu_gt : R < ‖u‖ := lt_of_not_ge hu_le
        have h0_mem : (0 : E) ∈ B := ⟨W₀.zero_mem, Metric.mem_closedBall_self hR_nonneg⟩
        have hΨ_uStar_le_0 : Ψ uStar ≤ Ψ 0 := huStar_min h0_mem
        have hΨ_big : Ψ 0 + 1 < Ψ u := by
          calc
            Ψ 0 + 1 = (pMin * δ) * R := by
              dsimp only [R]
              field_simp [hpδ_pos.ne']
            _ < (pMin * δ) * ‖u‖ := mul_lt_mul_of_pos_left hu_gt hpδ_pos
            _ = pMin * (δ * ‖u‖) := by ring
            _ ≤ pMin * osc u := mul_le_mul_of_nonneg_left (hosc_coercive u hu) hpMin_pos.le
            _ ≤ Ψ u := hΨ_ge u
        linarith
    · have hW₀_bot : ∀ u ∈ W₀, u = 0 := by
        intro u hu
        by_contra hu_ne
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        refine hS ⟨‖u‖⁻¹ • u, W₀.smul_mem ‖u‖⁻¹ hu, ?_⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      refine ⟨0, W₀.zero_mem, fun u hu ↦ ?_⟩
      rw [hW₀_bot u hu]
  obtain ⟨uStar, huStar_W₀, huStar_min_W₀⟩ := hexists_min_W₀
  have huStar_W : uStar ∈ W := hW₀_le_W huStar_W₀
  have huStar_min_W : ∀ u ∈ W, Ψ uStar ≤ Ψ u := by
    intro u hu
    obtain ⟨u₀, hu₀, k, hk, rfl⟩ := hW_decomp u hu
    rw [hΨ_shift u₀ hk]
    exact huStar_min_W₀ u₀ hu₀
  obtain ⟨lamStar, hlamStar⟩ := huStar_W
  let lam : κ → ℝ := fun m ↦ if hm : m ∈ signals then lamStar ⟨m, hm⟩ else 0
  have heval_uStar : ∀ i ∈ s, evalSub s uStar i = aggregateShare signals lam sig i := by
    intro i hi
    rw [← hlamStar]
    dsimp only [evalSub, A, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_left hi, aggregateShare_apply,
      ← Finset.sum_attach signals (fun m ↦ lam m * sig m i)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [lam, m.2]
  refine ⟨lam, fun m hm ↦ ?_⟩
  rw [← hp₀_mom m hm]
  let e_m : signals → ℝ := Pi.single ⟨m, hm⟩ 1
  let d_m : E := A e_m
  have hd_m : ∀ i ∈ s, evalSub s d_m i = sig m i := by
    intro i hi
    dsimp only [evalSub, d_m, A, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_left hi, Finset.sum_eq_single_of_mem ⟨m, hm⟩
      (Finset.mem_attach signals ⟨m, hm⟩)]
    · simp [e_m]
    · intro b _ hb
      simp [e_m, Pi.single_eq_of_ne hb]
  let g : ℝ → ℝ := fun t ↦ Ψ (uStar + t • d_m)
  have hg_min : IsLocalMin g 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only [g]
    rw [zero_smul, add_zero]
    refine huStar_min_W (uStar + t • d_m) ?_
    refine ⟨lamStar + t • e_m, ?_⟩
    rw [map_add, map_smul, hlamStar]
  have hg_deriv :
      HasDerivAt g
        (expectedSignal s (expFamilyDist s signals lam sig) (sig m) -
          expectedSignal s p₀ (sig m)) 0 := by
    have hpt :
        ∀ i ∈ s,
          HasDerivAt (fun t : ℝ ↦ evalSub s (uStar + t • d_m) i) (sig m i) 0 := by
      intro i hi
      have hfn :
          (fun t : ℝ ↦ evalSub s (uStar + t • d_m) i) =
            fun t : ℝ ↦ aggregateShare signals lam sig i + t * sig m i := by
        ext t
        rw [evalSub_add, evalSub_smul, heval_uStar i hi, hd_m i hi]
      rw [hfn]
      simpa only [one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const (sig m i)).const_add
          (aggregateShare signals lam sig i)
    have hlse := ProbabilityTheory.hasDerivAt_logSumExp_comp hs hpt
    have hlse_val :
        (∑ i ∈ s, s.softmax (fun j ↦ evalSub s (uStar + (0 : ℝ) • d_m) j) i * sig m i) =
          expectedSignal s (expFamilyDist s signals lam sig) (sig m) := by
      rw [expectedSignal_def]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      rw [expFamilyDist_apply, Finset.softmax_apply, Finset.softmax_apply]
      simp only [zero_smul, add_zero, heval_uStar i hi]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [heval_uStar j hj]
    have hlin :
        HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, p₀ i * evalSub s (uStar + t • d_m) i)
          (expectedSignal s p₀ (sig m)) 0 := by
      rw [expectedSignal_def]
      exact HasDerivAt.fun_sum fun i hi ↦ (hpt i hi).const_mul (p₀ i)
    simpa only [g, Ψ, hlse_val] using hlse.fun_sub hlin
  have hzero := hg_min.hasDerivAt_eq_zero hg_deriv
  linarith

/-- **Full Slater Characterization of Maximum-Entropy Aggregation (Proposition 4.1)**: under
Slater's strict-positivity interior
feasibility condition `hfeas`, there exists a multiplier vector `lam : κ → ℝ` such that
`p★ = expFamilyDist s signals lam sig` is a moment-matched simplex distribution achieving the
strictly unique maximum Shannon entropy over all feasible simplex distributions. -/
theorem isGreatest_shannonEntropy_of_strictlyPositiveFeasible
    {s : Finset ι} (hs : s.Nonempty) (signals : Finset κ) (sig : κ → ι → ℝ)
    (target : κ → ℝ)
    (hfeas : ∃ p₀ : ι → ℝ, s.IsSimplexWeightOn p₀ ∧ (∀ i ∈ s, 0 < p₀ i) ∧
      ∀ m ∈ signals, expectedSignal s p₀ (sig m) = target m) :
    ∃ lam : κ → ℝ,
      s.IsSimplexWeightOn (expFamilyDist s signals lam sig) ∧
      (∀ m ∈ signals,
        expectedSignal s (expFamilyDist s signals lam sig) (sig m) = target m) ∧
      IsGreatest
        (shannonEntropy s ''
          {p | s.IsSimplexWeightOn p ∧
            ∀ m ∈ signals, expectedSignal s p (sig m) = target m})
        (shannonEntropy s (expFamilyDist s signals lam sig)) ∧
      ∀ p : ι → ℝ, s.IsSimplexWeightOn p →
        (∀ m ∈ signals, expectedSignal s p (sig m) = target m) →
        shannonEntropy s p = shannonEntropy s (expFamilyDist s signals lam sig) →
        ∀ i ∈ s, p i = expFamilyDist s signals lam sig i := by
  obtain ⟨lam, hmom⟩ :=
    exists_expFamilyDist_expectedSignal_eq_of_strictlyPositiveFeasible hs signals sig target hfeas
  refine ⟨lam, isSimplexWeightOn_expFamilyDist hs signals lam sig, hmom, ?_, ?_⟩
  · refine ⟨⟨expFamilyDist s signals lam sig,
      ⟨isSimplexWeightOn_expFamilyDist hs signals lam sig, hmom⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hp, hpm⟩, rfl⟩
    exact shannonEntropy_le_expFamilyDist hp lam sig fun m hm ↦ (hpm m hm).trans (hmom m hm).symm
  · intro p hp hpm hH
    exact (shannonEntropy_eq_expFamilyDist_iff hp lam sig
      fun m hm ↦ (hpm m hm).trans (hmom m hm).symm).mp hH

/-- **Boundary Sharpness Counterexample for Proposition 4.1**: on the 2-point simplex `Fin 2`
with indicator signal `sig () = ![0, 1]`, the boundary distribution `p₀ = ![0, 1]` achieves the
moment `expectedSignal univ p₀ (sig ()) = 1`, yet no finite Lagrange multiplier `lam : Unit → ℝ`
can realize `expectedSignal univ (expFamilyDist univ {()} lam sig) (sig ()) = 1`, demonstrating
the necessity of Slater's strict-positivity interior feasibility hypothesis. -/
theorem exists_boundaryFeasible_not_expFamilyDist :
    ∃ (p₀ : Fin 2 → ℝ) (sig : Unit → Fin 2 → ℝ),
      (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn p₀ ∧
      expectedSignal (Finset.univ : Finset (Fin 2)) p₀ (sig ()) = 1 ∧
      ∀ lam : Unit → ℝ,
        expectedSignal (Finset.univ : Finset (Fin 2))
          (expFamilyDist Finset.univ {()} lam sig) (sig ()) ≠ 1 := by
  let p₀ : Fin 2 → ℝ := ![0, 1]
  let sig : Unit → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  refine ⟨p₀, sig, ⟨fun i _ ↦ by fin_cases i <;> norm_num [p₀], by
    simp [Fin.sum_univ_two, p₀]⟩, by simp [expectedSignal_def, Fin.sum_univ_two, p₀, sig], ?_⟩
  intro lam
  have hsum :
      expFamilyDist (Finset.univ : Finset (Fin 2)) {()} lam sig 0 +
        expFamilyDist (Finset.univ : Finset (Fin 2)) {()} lam sig 1 = 1 := by
    simpa only [Fin.sum_univ_two] using
      (isSimplexWeightOn_expFamilyDist Finset.univ_nonempty {()} lam sig).2
  have hpos0 : 0 < expFamilyDist (Finset.univ : Finset (Fin 2)) {()} lam sig 0 :=
    (Finset.univ : Finset (Fin 2)).softmax_pos Finset.univ_nonempty _ 0
  have hexp :
      expectedSignal (Finset.univ : Finset (Fin 2))
          (expFamilyDist Finset.univ {()} lam sig) (sig ()) =
        expFamilyDist (Finset.univ : Finset (Fin 2)) {()} lam sig 1 := by
    simp [expectedSignal_def, Fin.sum_univ_two, sig]
  linarith

/-- **Entropy Monotonicity in Liquidity (Figure 3, panel 3)**: on any nonempty pool `s`, the
Shannon entropy
`β ↦ shannonEntropy s (lmsrPrice s β q)` of LMSR equilibrium prices is monotone increasing on
`Set.Ioi (0 : ℝ)`. -/
theorem monotoneOn_shannonEntropy_lmsrPrice {s : Finset ι} (hs : s.Nonempty) (q : ι → ℝ) :
    MonotoneOn (fun β ↦ shannonEntropy s (lmsrPrice s β q)) (Set.Ioi 0) := by
  let H : ℝ → ℝ := fun β ↦ shannonEntropy s (lmsrPrice s β q)
  have hderiv : ∀ x : ℝ, 0 < x →
      ∃ H' : ℝ, HasDerivAt H H' x ∧ 0 ≤ H' := by
    intro x hx
    let p : ι → ℝ := lmsrPrice s x q
    let meanQ : ℝ := ∑ j ∈ s, p j * q j
    let dp : ι → ℝ := fun i ↦ x⁻¹ ^ 2 * p i * (meanQ - q i)
    have hp_deriv : ∀ i ∈ s, HasDerivAt (fun r : ℝ ↦ lmsrPrice s r q i) (dp i) x := by
      intro i hi
      have hq_deriv : ∀ j ∈ s, HasDerivAt (fun r : ℝ ↦ q j / r) (-(q j / x ^ 2)) x := by
        intro j _
        simpa only [zero_mul, sub_zero, zero_sub, mul_one, neg_div] using
          (hasDerivAt_const x (q j)).fun_div (hasDerivAt_id' x) hx.ne'
      have hcomp := hasDerivAt_lmsrPrice_comp hi one_ne_zero hq_deriv
      have hfun : (fun r : ℝ ↦ lmsrPrice s 1 (fun j ↦ q j / r) i) =
          fun r : ℝ ↦ lmsrPrice s r q i := by
        ext r
        simp only [lmsrPrice_apply, div_one]
      have hp_eq : lmsrPrice s 1 (fun k ↦ q k / x) i = p i := by
        simp only [lmsrPrice_apply, div_one, p]
      have hsum_eq :
          ∑ j ∈ s, lmsrPrice s 1 (fun k ↦ q k / x) j * (-(q j / x ^ 2)) =
            -(meanQ / x ^ 2) := by
        simp only [lmsrPrice_apply, div_one, mul_neg, Finset.sum_neg_distrib, meanQ, p]
        rw [Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc' _ _ _
      have hd_eq :
          (1 : ℝ)⁻¹ * lmsrPrice s 1 (fun k ↦ q k / x) i *
              (-(q i / x ^ 2) - ∑ j ∈ s, lmsrPrice s 1 (fun k ↦ q k / x) j * (-(q j / x ^ 2))) =
            dp i := by
        rw [hp_eq, hsum_eq]
        dsimp only [dp]
        ring
      rwa [hfun, hd_eq] at hcomp
    have hlog_deriv : ∀ i ∈ s,
        HasDerivAt (fun r : ℝ ↦ lmsrPrice s r q i * Real.log (lmsrPrice s r q i))
          (dp i * Real.log (p i) + dp i) x := by
      intro i hi
      have hp_pos : 0 < p i := lmsrPrice_pos hs x q i
      have hlog := (Real.hasDerivAt_log hp_pos.ne').comp x (hp_deriv i hi)
      have hmul := (hp_deriv i hi).fun_mul hlog
      have hsimp :
          dp i * Real.log (p i) + p i * ((p i)⁻¹ * dp i) = dp i * Real.log (p i) + dp i := by
        rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      simpa only [Function.comp_apply, hsimp, p] using hmul
    have hH_deriv :
        HasDerivAt H (-∑ i ∈ s, (dp i * Real.log (p i) + dp i)) x :=
      (HasDerivAt.fun_sum hlog_deriv).neg
    have hsum_dp : ∑ i ∈ s, dp i = 0 := by
      have hp_sum : ∑ i ∈ s, p i = 1 := sum_lmsrPrice hs x q
      calc
        ∑ i ∈ s, dp i
          = x⁻¹ ^ 2 * (meanQ * ∑ i ∈ s, p i - ∑ i ∈ s, p i * q i) := by
            simp only [dp, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              mul_assoc]
            ring
        _ = 0 := by rw [hp_sum, mul_one]; dsimp only [meanQ]; ring
    let V : ℝ := ∑ i ∈ s, q i ^ 2 * p i - (∑ i ∈ s, q i * p i) ^ 2
    have hV_nonneg : 0 ≤ V := by
      dsimp only [V, p]
      simpa only [lmsrPrice_apply] using
        ProbabilityTheory.softmax_variance_nonneg hs (fun j ↦ q j / x) q
    have hderiv_eq : -∑ i ∈ s, (dp i * Real.log (p i) + dp i) = x⁻¹ ^ 3 * V := by
      rw [Finset.sum_add_distrib, hsum_dp, add_zero]
      have hlog_pt : ∀ i ∈ s, dp i * Real.log (p i) =
          x⁻¹ ^ 3 * (p i * (meanQ - q i) * (q i - lmsrCost s x q)) := by
        intro i _
        dsimp only [dp, p]
        rw [log_lmsrPrice hs hx.ne' q i]
        ring
      rw [Finset.sum_congr rfl hlog_pt, ← Finset.mul_sum]
      have hp_sum : ∑ i ∈ s, p i = 1 := sum_lmsrPrice hs x q
      have hmean_comm : ∑ i ∈ s, q i * p i = meanQ := by
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hexpand :
          -∑ i ∈ s, p i * (meanQ - q i) * (q i - lmsrCost s x q) = V := by
        have hpt : ∀ i ∈ s,
            p i * (meanQ - q i) * (q i - lmsrCost s x q) =
              meanQ * (p i * q i) - q i ^ 2 * p i -
                lmsrCost s x q * meanQ * p i + lmsrCost s x q * (p i * q i) := by
          intro i _; ring
        rw [Finset.sum_congr rfl hpt]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum,
          mul_one]
        dsimp only [V]
        rw [hmean_comm]
        ring
      rw [← mul_neg, hexpand]
    refine ⟨x⁻¹ ^ 3 * V, hderiv_eq ▸ hH_deriv, ?_⟩
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) 3) hV_nonneg
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  · have hcont : ContinuousOn H (Set.Icc a b) := fun x hx ↦
      let ⟨_, hdx, _⟩ := hderiv x (lt_of_lt_of_le ha hx.1)
      hdx.continuousAt.continuousWithinAt
    let D : ℝ → ℝ := fun x ↦ if hx : 0 < x then (hderiv x hx).choose else 0
    have hmvt : ∀ x ∈ Set.Ioo a b, HasDerivAt H (D x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      simpa only [D, dite_eq_left hx_pos] using (hderiv x hx_pos).choose_spec.1
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope H D hab_lt hcont hmvt
    have hc_pos : 0 < c := lt_trans ha hc.1
    have hDc_nonneg : 0 ≤ D c := by
      simpa only [D, dite_eq_left hc_pos] using (hderiv c hc_pos).choose_spec.2
    have hdiv : 0 ≤ (H b - H a) / (b - a) := hc_eq ▸ hDc_nonneg
    have hmul : 0 ≤ (H b - H a) / (b - a) * (b - a) := mul_nonneg hdiv (sub_pos.mpr hab_lt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab_lt).ne', sub_nonneg] at hmul
    exact hmul

/-- **Joint-Hypothesis Non-Vacuity Witness for Proposition 4.1**: on the 3-example pool `Fin 3`,
there exist two non-constant linearly independent signals `sig : Fin 2 → Fin 3 → ℝ`, a strictly
positive interior simplex distribution `p₀ = ![1/2, 1/3, 1/6]`, and Lagrange multipliers
`lam : Fin 2 → ℝ` realizing the target moments with strictly non-degenerate entropy
`0 < shannonEntropy univ p★ < Real.log 3` and exact LMSR price recovery. -/
theorem nonvacuity_maxEnt :
    ∃ (sig : Fin 2 → Fin 3 → ℝ) (p₀ : Fin 3 → ℝ) (target : Fin 2 → ℝ),
      LinearIndependent ℝ sig ∧
      (∀ m : Fin 2, ∃ i j : Fin 3, sig m i ≠ sig m j) ∧
      (Finset.univ : Finset (Fin 3)).IsSimplexWeightOn p₀ ∧
      (∀ i : Fin 3, 0 < p₀ i) ∧
      (∀ m : Fin 2, expectedSignal Finset.univ p₀ (sig m) = target m) ∧
      ∃ lam : Fin 2 → ℝ,
        (∀ m : Fin 2,
          expectedSignal Finset.univ
            (expFamilyDist Finset.univ Finset.univ lam sig) (sig m) = target m) ∧
        0 < shannonEntropy Finset.univ (expFamilyDist Finset.univ Finset.univ lam sig) ∧
        shannonEntropy Finset.univ (expFamilyDist Finset.univ Finset.univ lam sig) <
          Real.log ((Finset.univ : Finset (Fin 3)).card : ℝ) ∧
        ∀ β > 0,
          expFamilyDist Finset.univ Finset.univ lam sig =
            lmsrPrice Finset.univ β (aggregateShare Finset.univ (fun m ↦ β * lam m) sig) := by
  let sig : Fin 2 → Fin 3 → ℝ := ![ ![1, 0, 0], ![0, 1, 0] ]
  let p₀ : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
  let target : Fin 2 → ℝ := ![1 / 2, 1 / 3]
  let lam : Fin 2 → ℝ := ![Real.log 3, Real.log 2]
  have hli : LinearIndependent ℝ sig := by
    rw [Fintype.linearIndependent_iff]
    intro g hg m
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Pi.zero_apply, sig, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases m <;> assumption
  have hnonconst : ∀ m : Fin 2, ∃ i j : Fin 3, sig m i ≠ sig m j := by
    intro m
    fin_cases m
    · exact ⟨0, 1, by simp [sig]⟩
    · exact ⟨1, 0, by simp [sig]⟩
  have hp₀_simp : (Finset.univ : Finset (Fin 3)).IsSimplexWeightOn p₀ :=
    ⟨fun i _ ↦ by fin_cases i <;> norm_num [p₀], by simp [Fin.sum_univ_three, p₀]; norm_num⟩
  have hp₀_pos : ∀ i : Fin 3, 0 < p₀ i := fun i ↦ by fin_cases i <;> norm_num [p₀]
  have hmom0 : ∀ m : Fin 2, expectedSignal Finset.univ p₀ (sig m) = target m := fun m ↦ by
    fin_cases m <;> simp [expectedSignal_def, Fin.sum_univ_three, p₀, sig, target]
  have hpStar_eq : expFamilyDist Finset.univ Finset.univ lam sig = p₀ := by
    ext i
    rw [expFamilyDist_apply, Finset.softmax_apply]
    have hagg0 : aggregateShare Finset.univ lam sig 0 = Real.log 3 := by
      simp [aggregateShare_apply, Fin.sum_univ_two, lam, sig]
    have hagg1 : aggregateShare Finset.univ lam sig 1 = Real.log 2 := by
      simp [aggregateShare_apply, Fin.sum_univ_two, lam, sig]
    have hagg2 : aggregateShare Finset.univ lam sig 2 = 0 := by
      simp [aggregateShare_apply, Fin.sum_univ_two, lam, sig]
    have hden :
        ∑ j : Fin 3, Real.exp (aggregateShare Finset.univ lam sig j) = 6 := by
      rw [Fin.sum_univ_three, hagg0, hagg1, hagg2, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num), Real.exp_zero]
      norm_num
    rw [hden]
    fin_cases i <;> dsimp
    · rw [hagg0, Real.exp_log (by norm_num)]; norm_num [p₀]
    · rw [hagg1, Real.exp_log (by norm_num)]; norm_num [p₀]
    · rw [hagg2, Real.exp_zero]; norm_num [p₀]
  have hH_pos : 0 < shannonEntropy Finset.univ p₀ := by
    rw [shannonEntropy_def, neg_pos, Fin.sum_univ_three]
    have h0 : p₀ 0 * Real.log (p₀ 0) < 0 :=
      mul_neg_of_pos_of_neg (hp₀_pos 0) (Real.log_neg (hp₀_pos 0) (by norm_num [p₀]))
    have h1 : p₀ 1 * Real.log (p₀ 1) < 0 :=
      mul_neg_of_pos_of_neg (hp₀_pos 1) (Real.log_neg (hp₀_pos 1) (by norm_num [p₀]))
    have h2 : p₀ 2 * Real.log (p₀ 2) < 0 :=
      mul_neg_of_pos_of_neg (hp₀_pos 2) (Real.log_neg (hp₀_pos 2) (by norm_num [p₀]))
    linarith
  have hH_lt :
      shannonEntropy Finset.univ p₀ < Real.log ((Finset.univ : Finset (Fin 3)).card : ℝ) := by
    have hle := shannonEntropy_le_log_card hp₀_simp
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hunif_eq :
        shannonEntropy (Finset.univ : Finset (Fin 3))
            (expFamilyDist Finset.univ (∅ : Finset (Fin 2)) 0 sig) =
          Real.log ((Finset.univ : Finset (Fin 3)).card : ℝ) := by
      have hexp_unif :
          ∀ i : Fin 3, expFamilyDist Finset.univ (∅ : Finset (Fin 2)) 0 sig i = (3 : ℝ)⁻¹ := by
        intro i
        rw [expFamilyDist_apply]
        have hagg : aggregateShare (∅ : Finset (Fin 2)) 0 sig = fun _ ↦ 0 := by
          ext j; simp
        rw [hagg, Finset.softmax_const Finset.univ_nonempty]
        simp
      rw [shannonEntropy_def, Fin.sum_univ_three]
      simp only [hexp_unif, Real.log_inv, mul_neg, ← neg_mul]
      norm_num [Finset.card_univ]
      ring
    have heq' :
        shannonEntropy Finset.univ p₀ =
          shannonEntropy Finset.univ
            (expFamilyDist Finset.univ (∅ : Finset (Fin 2)) 0 sig) :=
      heq.trans hunif_eq.symm
    have hp0_eq :=
      (shannonEntropy_eq_expFamilyDist_iff hp₀_simp (0 : Fin 2 → ℝ) sig (signals := ∅)
        fun _ hm ↦ (Finset.notMem_empty _ hm).elim).mp heq' 0 (Finset.mem_univ 0)
    have hagg0 : aggregateShare (∅ : Finset (Fin 2)) 0 sig = fun _ ↦ 0 := by ext j; simp
    rw [expFamilyDist_apply, hagg0, Finset.softmax_const Finset.univ_nonempty] at hp0_eq
    norm_num [p₀] at hp0_eq
  refine ⟨sig, p₀, target, hli, hnonconst, hp₀_simp, hp₀_pos, hmom0, lam,
    fun m ↦ by rw [hpStar_eq]; exact hmom0 m, hpStar_eq ▸ hH_pos, hpStar_eq ▸ hH_lt,
    fun β hβ ↦ ?_⟩
  have hdiv : (fun m ↦ (β * lam m) / β) = lam := by
    ext m
    exact mul_div_cancel_left₀ _ hβ.ne'
  rw [← expFamilyDist_div_eq_lmsrPrice, hdiv]

end MaxEnt

/-! ### Section 4.4: Robustness to Signal Corruption -/

section SignalCorruption

variable {κ ι : Type*}

/-- Convex corruption of a single signal `mStar : κ` at level `ε : ℝ` by adversarial/corrupted
values `η : ι → ℝ`: replaces $z_{m^\star, i}$ with $(1 - \varepsilon) z_{m^\star, i} +
\varepsilon \eta_i$ and leaves all other signals $m \ne m^\star$ unchanged. -/
@[expose] def corruptSignal [DecidableEq κ] (z : κ → ι → ℝ) (mStar : κ) (ε : ℝ) (η : ι → ℝ)
    (m : κ) (i : ι) : ℝ :=
  if m = mStar then (1 - ε) * z mStar i + ε * η i else z m i

/-- Function-level definitional expansion of `corruptSignal`. -/
lemma corruptSignal_def [DecidableEq κ] (z : κ → ι → ℝ) (mStar : κ) (ε : ℝ) (η : ι → ℝ) :
    corruptSignal z mStar ε η =
      fun m i ↦ if m = mStar then (1 - ε) * z mStar i + ε * η i else z m i :=
  rfl

/-- Pointwise evaluation formula for `corruptSignal`. -/
lemma corruptSignal_apply [DecidableEq κ] (z : κ → ι → ℝ) (mStar : κ) (ε : ℝ) (η : ι → ℝ)
    (m : κ) (i : ι) :
    corruptSignal z mStar ε η m i =
      if m = mStar then (1 - ε) * z mStar i + ε * η i else z m i :=
  rfl

/-- Evaluation of `corruptSignal` at the corrupted signal `mStar`. -/
@[simp, grind =]
lemma corruptSignal_self [DecidableEq κ] (z : κ → ι → ℝ) (mStar : κ) (ε : ℝ) (η : ι → ℝ)
    (i : ι) :
    corruptSignal z mStar ε η mStar i = (1 - ε) * z mStar i + ε * η i := by
  simp [corruptSignal_apply]

/-- Evaluation of `corruptSignal` at an uncorrupted signal `m ≠ mStar`. -/
lemma corruptSignal_of_ne [DecidableEq κ] (z : κ → ι → ℝ) (mStar : κ) (ε : ℝ) (η : ι → ℝ)
    {m : κ} (hm : m ≠ mStar) (i : ι) :
    corruptSignal z mStar ε η m i = z m i := by
  simp [corruptSignal_apply, hm]

/-- Exact share perturbation caused by corrupting signal `mStar ∈ signals`:
$q'_i - q_i = w_{m^\star} \varepsilon (\eta_i - z_{m^\star, i})$. -/
theorem aggregateShare_corruptSignal_sub [DecidableEq κ] {signals : Finset κ} {mStar : κ}
    (hm : mStar ∈ signals) (w : κ → ℝ) (z : κ → ι → ℝ) (ε : ℝ) (η : ι → ℝ) (i : ι) :
    aggregateShare signals w (corruptSignal z mStar ε η) i - aggregateShare signals w z i =
      w mStar * ε * (η i - z mStar i) := by
  simp only [aggregateShare_apply, ← Finset.sum_sub_distrib, corruptSignal_apply]
  have hterm (m : κ) :
      w m * (if m = mStar then (1 - ε) * z mStar i + ε * η i else z m i) - w m * z m i =
        if m = mStar then w mStar * ε * (η i - z mStar i) else 0 := by
    split_ifs with h
    · subst h
      ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq' signals mStar, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]

/-- Uniform share perturbation bound under $[-\tau, \tau]$ signal clipping: if $|z_{m^\star, i}|
\le \tau$ and $|\eta_i| \le \tau$ with
$w_{m^\star} \ge 0$ and $\varepsilon \ge 0$, then
$|q'_i - q_i| \le 2 \tau \varepsilon w_{m^\star}$. -/
theorem abs_aggregateShare_corruptSignal_sub_le [DecidableEq κ] {signals : Finset κ} {mStar : κ}
    (hm : mStar ∈ signals) {w : κ → ℝ} (hw : 0 ≤ w mStar) {z : κ → ι → ℝ} {ε τ : ℝ}
    (hε : 0 ≤ ε) {η : ι → ℝ} {i : ι} (hz : |z mStar i| ≤ τ) (hη : |η i| ≤ τ) :
    |aggregateShare signals w (corruptSignal z mStar ε η) i - aggregateShare signals w z i| ≤
      2 * τ * ε * w mStar := by
  rw [aggregateShare_corruptSignal_sub hm, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hε]
  have hdiff : |η i - z mStar i| ≤ 2 * τ := by
    calc
      |η i - z mStar i| ≤ |η i| + |z mStar i| := abs_sub _ _
      _ ≤ τ + τ := add_le_add hη hz
      _ = 2 * τ := by ring
  calc
    w mStar * ε * |η i - z mStar i|
      ≤ w mStar * ε * (2 * τ) := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hw hε)
    _ = 2 * τ * ε * w mStar := by ring

/-- **Sharp $\ell_\infty \to \ell_1$ Lipschitz Continuity of LMSR Prices**: for any finite
example pool `s : Finset ι`, positive liquidity
`0 < β`, and share vectors `q, q' : ι → ℝ` satisfying `∀ i ∈ s, |q' i - q i| ≤ M` (`0 ≤ M`),
the $\ell_1$ price change is bounded by
$\sum_{i \in s} |p_i(q') - p_i(q)| \le M / \beta$. -/
theorem sum_abs_lmsrPrice_sub_le (s : Finset ι) {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M)
    {q q' : ι → ℝ} (hq : ∀ i ∈ s, |q' i - q i| ≤ M) :
    ∑ i ∈ s, |lmsrPrice s β q' i - lmsrPrice s β q i| ≤ M / β := by
  classical
  by_cases hs : s.Nonempty
  · let A : Finset ι := s.filter (fun i ↦ lmsrPrice s β q i ≤ lmsrPrice s β q' i)
    let B : Finset ι := s.filter (fun i ↦ ¬ lmsrPrice s β q i ≤ lmsrPrice s β q' i)
    have hsum_zero : ∑ i ∈ s, (lmsrPrice s β q' i - lmsrPrice s β q i) = 0 := by
      rw [Finset.sum_sub_distrib, sum_lmsrPrice hs, sum_lmsrPrice hs, sub_self]
    have hsplit_zero :
        ∑ i ∈ A, (lmsrPrice s β q' i - lmsrPrice s β q i) +
          ∑ i ∈ B, (lmsrPrice s β q' i - lmsrPrice s β q i) = 0 := by
      simpa only [A, B, hsum_zero] using
        Finset.sum_filter_add_sum_filter_not s (fun i ↦ lmsrPrice s β q i ≤ lmsrPrice s β q' i)
          (fun i ↦ lmsrPrice s β q' i - lmsrPrice s β q i)
    have hsplit_abs :
        ∑ i ∈ s, |lmsrPrice s β q' i - lmsrPrice s β q i| =
          2 * ∑ i ∈ A, (lmsrPrice s β q' i - lmsrPrice s β q i) := by
      have habs_ab :
          ∑ i ∈ A, |lmsrPrice s β q' i - lmsrPrice s β q i| +
            ∑ i ∈ B, |lmsrPrice s β q' i - lmsrPrice s β q i| =
            ∑ i ∈ s, |lmsrPrice s β q' i - lmsrPrice s β q i| :=
        Finset.sum_filter_add_sum_filter_not s (fun i ↦ lmsrPrice s β q i ≤ lmsrPrice s β q' i)
          (fun i ↦ |lmsrPrice s β q' i - lmsrPrice s β q i|)
      have hA_abs :
          ∑ i ∈ A, |lmsrPrice s β q' i - lmsrPrice s β q i| =
            ∑ i ∈ A, (lmsrPrice s β q' i - lmsrPrice s β q i) :=
        Finset.sum_congr rfl fun i hi ↦
          abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
      have hB_abs :
          ∑ i ∈ B, |lmsrPrice s β q' i - lmsrPrice s β q i| =
            -∑ i ∈ B, (lmsrPrice s β q' i - lmsrPrice s β q i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦
          abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hi).2))
      linarith [habs_ab, hA_abs, hB_abs, hsplit_zero]
    let Δ : ι → ℝ := fun j ↦ q' j - q j
    let qPath : ℝ → ι → ℝ := fun t j ↦ q j + t * Δ j
    let F : ℝ → ℝ := fun t ↦ ∑ i ∈ A, lmsrPrice s β (qPath t) i
    let F' : ℝ → ℝ := fun t ↦
      ∑ i ∈ A, β⁻¹ * lmsrPrice s β (qPath t) i *
        (Δ i - ∑ j ∈ s, lmsrPrice s β (qPath t) j * Δ j)
    have hF_deriv (t : ℝ) : HasDerivAt F (F' t) t := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      refine hasDerivAt_lmsrPrice_comp (Finset.mem_filter.mp hi).1 hβ.ne' fun j _ ↦ ?_
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (Δ j)).const_add (q j)
    have hF_cont : ContinuousOn F (Set.Icc 0 1) :=
      fun t _ ↦ (hF_deriv t).continuousAt.continuousWithinAt
    have hF_mvt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t _ ↦ hF_deriv t
    obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hF_cont hF_mvt
    have hF0 : qPath 0 = q := by ext j; simp [qPath]
    have hF1 : qPath 1 = q' := by ext j; simp [qPath, Δ]
    have hF_diff :
        ∑ i ∈ A, (lmsrPrice s β q' i - lmsrPrice s β q i) = F' c := by
      have h1 : F 1 - F 0 = ∑ i ∈ A, (lmsrPrice s β q' i - lmsrPrice s β q i) := by
        simp only [F, hF0, hF1, ← Finset.sum_sub_distrib]
      linarith [hc_eq, show (F 1 - F 0) / (1 - 0) = F 1 - F 0 by ring]
    set p : ι → ℝ := lmsrPrice s β (qPath c)
    set PA : ℝ := ∑ i ∈ A, p i
    set PB : ℝ := ∑ j ∈ B, p j
    have hPA_nonneg : 0 ≤ PA := Finset.sum_nonneg fun i _ ↦ lmsrPrice_nonneg s β _ i
    have hPB_nonneg : 0 ≤ PB := Finset.sum_nonneg fun j _ ↦ lmsrPrice_nonneg s β _ j
    have hPAB_one : PA + PB = 1 := by
      have h :=
        Finset.sum_filter_add_sum_filter_not s (fun i ↦ lmsrPrice s β q i ≤ lmsrPrice s β q' i) p
      rwa [sum_lmsrPrice hs β (qPath c)] at h
    have hA_bound : ∑ i ∈ A, p i * Δ i ≤ PA * M := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (hq i (Finset.mem_filter.mp hi).1)) (lmsrPrice_nonneg s β _ i)
    have hB_bound : -(∑ j ∈ B, p j * Δ j) ≤ PB * M := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hneg : -(p j * Δ j) = p j * (-Δ j) := by ring
      rw [hneg]
      exact mul_le_mul_of_nonneg_left
        ((neg_le_abs _).trans (hq j (Finset.mem_filter.mp hj).1)) (lmsrPrice_nonneg s β _ j)
    have hsum_s_split :
        ∑ j ∈ s, p j * Δ j = (∑ i ∈ A, p i * Δ i) + (∑ j ∈ B, p j * Δ j) :=
      (Finset.sum_filter_add_sum_filter_not s
        (fun i ↦ lmsrPrice s β q i ≤ lmsrPrice s β q' i) (fun j ↦ p j * Δ j)).symm
    have hcov_id :
        ∑ i ∈ A, p i * (Δ i - ∑ j ∈ s, p j * Δ j) =
          PB * (∑ i ∈ A, p i * Δ i) + PA * (-(∑ j ∈ B, p j * Δ j)) := by
      have h1 :
          ∑ i ∈ A, p i * (Δ i - ∑ j ∈ s, p j * Δ j) =
            (∑ i ∈ A, p i * Δ i) - PA * (∑ j ∈ s, p j * Δ j) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PA]
      have hPB_eq : PB = 1 - PA := by linarith [hPAB_one]
      rw [h1, hsum_s_split, hPB_eq]
      ring
    have hPA_PB_le : 2 * PA * PB ≤ 1 / 2 := by
      have hsq : 0 ≤ (2 * PA - 1) ^ 2 := sq_nonneg (2 * PA - 1)
      have hPB_eq : PB = 1 - PA := by linarith [hPAB_one]
      rw [hPB_eq]
      linarith
    have hcov_le : ∑ i ∈ A, p i * (Δ i - ∑ j ∈ s, p j * Δ j) ≤ M / 2 := by
      rw [hcov_id]
      calc
        PB * (∑ i ∈ A, p i * Δ i) + PA * (-(∑ j ∈ B, p j * Δ j))
          ≤ PB * (PA * M) + PA * (PB * M) :=
            add_le_add (mul_le_mul_of_nonneg_left hA_bound hPB_nonneg)
              (mul_le_mul_of_nonneg_left hB_bound hPA_nonneg)
        _ = (2 * PA * PB) * M := by ring
        _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hPA_PB_le hM
        _ = M / 2 := by ring
    have hF'_eq : F' c = β⁻¹ * ∑ i ∈ A, p i * (Δ i - ∑ j ∈ s, p j * Δ j) := by
      dsimp only [F', p]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hF'_le : F' c ≤ β⁻¹ * (M / 2) := by
      rw [hF'_eq]
      exact mul_le_mul_of_nonneg_left hcov_le (inv_nonneg.mpr hβ.le)
    rw [hsplit_abs, hF_diff]
    calc
      2 * F' c ≤ 2 * (β⁻¹ * (M / 2)) := mul_le_mul_of_nonneg_left hF'_le zero_le_two
      _ = M / β := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    exact div_nonneg hM hβ.le

/-- **Bounded Influence Under Signal Corruption for All $\beta > 0$ (Repaired Lemma 4.4)**: if
signal `mStar ∈ signals` is clipped to $[-\tau, \tau]$ and
corrupted at level $\varepsilon \in [0, 1]$ by $\eta_i \in [-\tau, \tau]$, then the $\ell_1$
change in LMSR prices is at most $2 \tau \varepsilon w_{m^\star} / \beta$. -/
theorem sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta [DecidableEq κ] (s : Finset ι)
    {signals : Finset κ} {mStar : κ} (hm : mStar ∈ signals)
    {β τ ε : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hε : ε ∈ Set.Icc 0 1)
    {w : κ → ℝ} (hw : 0 ≤ w mStar) {z : κ → ι → ℝ} {η : ι → ℝ}
    (hclip : ∀ i ∈ s, |z mStar i| ≤ τ ∧ |η i| ≤ τ) :
    ∑ i ∈ s,
        |lmsrPrice s β (aggregateShare signals w (corruptSignal z mStar ε η)) i -
          lmsrPrice s β (aggregateShare signals w z) i| ≤
      2 * τ * ε * w mStar / β := by
  have hM : 0 ≤ 2 * τ * ε * w mStar := by
    have hε0 : 0 ≤ ε := hε.1
    positivity
  exact sum_abs_lmsrPrice_sub_le s hβ hM fun i hi ↦
    abs_aggregateShare_corruptSignal_sub_le hm hw hε.1 (hclip i hi).1 (hclip i hi).2

/-- **Bounded Influence Under Signal Corruption for $\beta \ge 1$ (Literal Lemma 4.4)**: when
the liquidity parameter satisfies $\beta \ge 1$ (including
the paper's default $\beta = 2$), single-signal corruption changes LMSR prices in $\ell_1$ norm by
at most $2 \beta \tau \varepsilon w_{m^\star}$. -/
theorem sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta [DecidableEq κ] (s : Finset ι)
    {signals : Finset κ} {mStar : κ} (hm : mStar ∈ signals)
    {β τ ε : ℝ} (hβ : 1 ≤ β) (hτ : 0 ≤ τ) (hε : ε ∈ Set.Icc 0 1)
    {w : κ → ℝ} (hw : 0 ≤ w mStar) {z : κ → ι → ℝ} {η : ι → ℝ}
    (hclip : ∀ i ∈ s, |z mStar i| ≤ τ ∧ |η i| ≤ τ) :
    ∑ i ∈ s,
        |lmsrPrice s β (aggregateShare signals w (corruptSignal z mStar ε η)) i -
          lmsrPrice s β (aggregateShare signals w z) i| ≤
      2 * β * τ * ε * w mStar := by
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ
  have hdiv := sum_abs_lmsrPrice_corruptSignal_sub_le_div_beta s hm hβ_pos hτ hε hw hclip
  have hM : 0 ≤ 2 * τ * ε * w mStar := by
    have hε0 : 0 ≤ ε := hε.1
    positivity
  have hle1 : 2 * τ * ε * w mStar / β ≤ 2 * τ * ε * w mStar :=
    div_le_self hM hβ
  have hle2 : 2 * τ * ε * w mStar * 1 ≤ 2 * τ * ε * w mStar * β :=
    mul_le_mul_of_nonneg_left hβ hM
  linarith

/-- **Counterexample to unguarded Lemma 4.4 for $0 < \beta < 1$**: at liquidity $\beta = 1 / 2$
(within the paper's tested grid $\beta \in [0.5, 5.0]$) on a 2-example market `Fin 2` with clipping
radius $\tau = 1$, corruption level $\varepsilon = 1$, and unit weight $w_0 = 1$, all hypotheses of
Lemma 4.4 hold, yet $\|p' - p\|_1 > 2 \beta \tau \varepsilon w_0 = 1$. -/
theorem exists_corruptSignal_l1_gt_mul_beta_of_beta_half :
    ∃ (z : Fin 1 → Fin 2 → ℝ) (η : Fin 2 → ℝ),
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), |z 0 i| ≤ 1 ∧ |η i| ≤ 1) ∧
      2 * (1 / 2 : ℝ) * 1 * 1 * 1 <
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          |lmsrPrice Finset.univ (1 / 2)
              (aggregateShare {0} (fun _ ↦ 1) (corruptSignal z 0 1 η)) i -
            lmsrPrice Finset.univ (1 / 2)
              (aggregateShare {0} (fun _ ↦ 1) z) i| := by
  let z : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -1
  let η : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let q : Fin 2 → ℝ := aggregateShare {0} (fun _ ↦ 1) z
  let q' : Fin 2 → ℝ := aggregateShare {0} (fun _ ↦ 1) (corruptSignal z 0 1 η)
  have hq0 : q 0 = 1 := by simp [q, z]
  have hq1 : q 1 = -1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [q, z, h10]
  have hq'0 : q' 0 = -1 := by simp [q', z, η]
  have hq'1 : q' 1 = 1 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [q', z, η, h10]
  refine ⟨z, η, fun i _ ↦ ?_, ?_⟩
  · fin_cases i <;> simp [z, η]
  · change 2 * (1 / 2 : ℝ) * 1 * 1 * 1 <
      ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        |lmsrPrice Finset.univ (1 / 2) q' i - lmsrPrice Finset.univ (1 / 2) q i|
    rw [Fin.sum_univ_two]
    simp only [lmsrPrice_eq_exp_div_sum_exp, Fin.sum_univ_two, hq0, hq1, hq'0, hq'1]
    have hpos : 0 < Real.exp 2 + Real.exp (-2) :=
      add_pos (Real.exp_pos 2) (Real.exp_pos (-2))
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      have h := Real.add_one_le_exp 4
      norm_num at h
      exact h
    have hexp_prod : Real.exp 2 * Real.exp (-2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_sq : Real.exp 2 * Real.exp 2 = Real.exp 4 := by
      rw [← Real.exp_add]
      norm_num
    have h3 : 3 * Real.exp (-2) < Real.exp 2 := by
      have hmul : 3 * (Real.exp 2 * Real.exp (-2)) < Real.exp 2 * Real.exp 2 := by
        rw [hexp_prod, hexp_sq]
        linarith
      exact lt_of_mul_lt_mul_left (by linarith) (Real.exp_pos 2).le
    have hd1 : (-1 : ℝ) / (1 / 2) = -2 := by norm_num
    have hd2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    rw [hd1, hd2, add_comm (Real.exp (-2)) (Real.exp 2)]
    have habs1 :
        |Real.exp (-2) / (Real.exp 2 + Real.exp (-2)) -
          Real.exp 2 / (Real.exp 2 + Real.exp (-2))| =
          (Real.exp 2 - Real.exp (-2)) / (Real.exp 2 + Real.exp (-2)) := by
      rw [← sub_div, abs_div, abs_of_pos hpos, abs_of_neg (by linarith [Real.exp_pos (-2)]),
        neg_sub]
    have habs2 :
        |Real.exp 2 / (Real.exp 2 + Real.exp (-2)) -
          Real.exp (-2) / (Real.exp 2 + Real.exp (-2))| =
          (Real.exp 2 - Real.exp (-2)) / (Real.exp 2 + Real.exp (-2)) := by
      rw [← sub_div, abs_div, abs_of_pos hpos, abs_of_pos (by linarith [Real.exp_pos (-2)])]
    rw [habs1, habs2, ← add_div, lt_div_iff₀ hpos]
    linarith

/-- **Non-Vacuity Witness for Lemma 4.4**: at the paper's default parameters $\beta = 2$,
$\tau = 2$, $\varepsilon = 1 / 2$, and $w_0 = 1 / 2$ on a 2-example market `Fin 2`, there exist
clipped signals $z, \eta$ with strictly positive price perturbation $0 < \|p' - p\|_1 \le
2 \beta \tau \varepsilon w_0$. -/
theorem nonvacuity_bounded_influence :
    ∃ (z : Fin 1 → Fin 2 → ℝ) (η : Fin 2 → ℝ),
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), |z 0 i| ≤ 2 ∧ |η i| ≤ 2) ∧
      0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        |lmsrPrice Finset.univ 2
            (aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) (corruptSignal z 0 (1 / 2) η)) i -
          lmsrPrice Finset.univ 2 (aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) z) i| ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        |lmsrPrice Finset.univ 2
            (aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) (corruptSignal z 0 (1 / 2) η)) i -
          lmsrPrice Finset.univ 2 (aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) z) i| ≤
        2 * 2 * 2 * (1 / 2) * (1 / 2) := by
  let z : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 2 else -2
  let η : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2
  have hclip : ∀ i ∈ (Finset.univ : Finset (Fin 2)), |z 0 i| ≤ 2 ∧ |η i| ≤ 2 := by
    intro i _
    fin_cases i <;> simp [z, η]
  refine ⟨z, η, hclip, ?_, ?_⟩
  · let q : Fin 2 → ℝ := aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) z
    let q' : Fin 2 → ℝ := aggregateShare {0} (fun _ ↦ (1 / 2 : ℝ)) (corruptSignal z 0 (1 / 2) η)
    have hq' : ∀ i : Fin 2, q' i = 0 := by
      intro i
      fin_cases i <;> simp [q', z, η] <;> norm_num
    have hp'0 : lmsrPrice Finset.univ 2 q' 0 = 1 / 2 := by
      have hfn : q' = fun _ ↦ 0 := funext hq'
      rw [hfn, lmsrPrice_const Finset.univ_nonempty]
      norm_num
    have hq_lt : q 1 < q 0 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [q, z, h10]
    have hp_lt : lmsrPrice Finset.univ 2 q 1 < lmsrPrice Finset.univ 2 q 0 :=
      (lmsrPrice_lt_lmsrPrice_iff Finset.univ_nonempty (by norm_num) q 1 0).mpr hq_lt
    have hp_sum : lmsrPrice Finset.univ 2 q 0 + lmsrPrice Finset.univ 2 q 1 = 1 := by
      simpa only [Fin.sum_univ_two] using sum_lmsrPrice Finset.univ_nonempty 2 q
    have h0_pos :
        0 < |lmsrPrice Finset.univ 2 q' 0 - lmsrPrice Finset.univ 2 q 0| :=
      abs_pos.mpr (by
        change lmsrPrice Finset.univ 2 q' 0 - lmsrPrice Finset.univ 2 q 0 ≠ 0
        linarith)
    change 0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      |lmsrPrice Finset.univ 2 q' i - lmsrPrice Finset.univ 2 q i|
    rw [Fin.sum_univ_two]
    linarith [abs_nonneg (lmsrPrice Finset.univ 2 q' 1 - lmsrPrice Finset.univ 2 q 1)]
  · exact sum_abs_lmsrPrice_corruptSignal_sub_le_mul_beta Finset.univ (Finset.mem_singleton_self 0)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) hclip

end SignalCorruption

end Papers.arxiv_2510_02456
