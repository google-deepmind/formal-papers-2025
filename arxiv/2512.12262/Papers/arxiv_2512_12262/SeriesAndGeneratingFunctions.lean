module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Series Identities, Exponential Generating Functions, and Moment Equivalency

This module formalizes in Lean with standard axioms the analytic and combinatorial machinery from
Appendices A and B of *On a Roll Again: Analysis of a Dice Removal Game* (`arXiv:2512.12262v3`),
together with the closed-form moment definitions, uniqueness of the Markovian recurrences, and
algebraic moment and variance lower bounds used across the game analysis.

Specifically, we establish:
1. First- and second-order arithmetico-geometric series identities for $|x| < 1$ and their
   real-power specializations $\sum_{i=1}^\infty i a^{b i}$ and $\sum_{i=1}^\infty i^2 a^{b i}$
   for $a \ge 0$ with $|a^b| < 1$.
2. Exponential generating functions $\sum_{n=0}^\infty a_n z^n / n!$ and the binomial convolution
   product formula under absolute convergence.
3. A complete characterization of global uniform convergence of real power series on $\mathbb{R}$
   (which holds only for polynomials), concrete counterexamples to global uniform convergence on
   $\mathbb{R}$ under $\lim_{n \to \infty} |a_n|^{1/n} = 0$, and the sharp compact-interval
   uniform convergence and global continuity theorems on $\mathbb{R}$.
4. The closed-form expected value, second moment, and variance functions for the maximum of $n$
   independent geometric random variables, their Markovian binomial recurrences and uniqueness,
   their exponential generating function representations, and the sharp baseline lower bounds
   $1/p \le \mathbb{E}[Y_n^s]$ and $(1 - p)/p^2 \le \mathrm{Var}(Y_n^s)$.

## Main declarations

* `Papers.arxiv_2512_12262.tsum_succ_mul_rpow_of_abs_rpow_lt_one` and
  `Papers.arxiv_2512_12262.tsum_succ_sq_mul_rpow_of_abs_rpow_lt_one`: arithmetico-geometric
  series identities in $a^{b i}$ form.
* `Papers.arxiv_2512_12262.egfTerm`, `Papers.arxiv_2512_12262.egf`,
  `Papers.arxiv_2512_12262.binomConv`, and `Papers.arxiv_2512_12262.egf_mul_eq`: exponential
  generating functions and their binomial convolution identity.
* `Papers.arxiv_2512_12262.eventually_eq_zero_of_tendstoUniformly_powerSeries`,
  `Papers.arxiv_2512_12262.not_tendstoUniformly_inv_factorial`,
  `Papers.arxiv_2512_12262.not_tendstoUniformly_paperDominatingSeries`,
  `Papers.arxiv_2512_12262.tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero`, and
  `Papers.arxiv_2512_12262.continuous_tsum_powerSeries_of_root_tendsto_zero`: characterization,
  counterexamples, and compact-interval repair for entire real power series.
* `Papers.arxiv_2512_12262.nonRecExpectedValueFormula`,
  `Papers.arxiv_2512_12262.nonRecSecondMomentFormula`, and
  `Papers.arxiv_2512_12262.nonRecVarianceFormula`: alternating binomial formulas for the first
  moment, second moment, and variance.
* `Papers.arxiv_2512_12262.nonRecExpectedValueFormula_recurrence_range`,
  `Papers.arxiv_2512_12262.nonRecExpectedValueFormula_recurrence_Icc`,
  `Papers.arxiv_2512_12262.eq_nonRecExpectedValueFormula_of_recurrence`, and
  `Papers.arxiv_2512_12262.egf_nonRecExpectedValueFormula`: recurrence, uniqueness, and
  exponential generating function for the expected value.
* `Papers.arxiv_2512_12262.nonRecSecondMomentFormula_recurrence_range`,
  `Papers.arxiv_2512_12262.nonRecSecondMomentFormula_recurrence_Icc`,
  `Papers.arxiv_2512_12262.eq_nonRecSecondMomentFormula_of_recurrence`, and
  `Papers.arxiv_2512_12262.egf_nonRecSecondMomentFormula`: recurrence, uniqueness, and
  exponential generating function for the second moment.
* `Papers.arxiv_2512_12262.inv_le_nonRecExpectedValueFormula` and
  `Papers.arxiv_2512_12262.one_sub_div_sq_le_nonRecVarianceFormula`: algebraic lower bounds on
  the expected value and variance for $p \in (0, 1]$ and $n \ge 1$.

## Source correspondence

* Appendix A, Lemma A.1: `summable_mul_pow_of_abs_lt_one`,
  `hasSum_mul_pow_of_abs_lt_one`, `tsum_mul_pow_of_abs_lt_one`, `tsum_succ_mul_pow_of_abs_lt_one`,
  `summable_sq_mul_pow_of_abs_lt_one`, `hasSum_sq_mul_pow_of_abs_lt_one`,
  `tsum_sq_mul_pow_of_abs_lt_one`, `tsum_succ_sq_mul_pow_of_abs_lt_one`,
  `tsum_succ_mul_rpow_of_abs_rpow_lt_one`, `tsum_succ_sq_mul_rpow_of_abs_rpow_lt_one`.
* Appendix B, Lemma B.1: `egfTerm`, `egf`, `binomConv`,
  `summable_norm_egfTerm_binomConv`, `egf_mul_eq`.
* Appendix B, Lemma B.2: `eventually_eq_zero_of_tendstoUniformly_powerSeries`,
  `root_tendsto_zero_inv_factorial`, `not_tendstoUniformly_inv_factorial`,
  `root_tendsto_zero_paperDominatingSeries`, `not_tendstoUniformly_paperDominatingSeries`,
  `summable_norm_powerSeries_of_root_tendsto_zero`,
  `tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero`,
  `continuous_tsum_powerSeries_of_root_tendsto_zero`.
* Appendix B, Theorem B.3: `nonRecExpectedValueFormula_recurrence_range`,
  `nonRecExpectedValueFormula_recurrence_Icc`, `nonRecExpectedValueFormula_inv_recurrence_Icc`,
  `eq_nonRecExpectedValueFormula_of_recurrence`, `egf_nonRecExpectedValueFormula`.
* Appendix B, Theorem B.4: `nonRecSecondMomentFormula_recurrence_range`,
  `nonRecSecondMomentFormula_recurrence_Icc`, `nonRecSecondMomentFormula_inv_recurrence_Icc`,
  `eq_nonRecSecondMomentFormula_of_recurrence`, `egf_nonRecSecondMomentFormula`.

## Formalization Notes

* In Appendix B, Lemma B.2 (`\label{lemma:CH}`, `arXiv:2512.12262v3`), the statement asserts that
  if $\lim_{n \to \infty} \sqrt[n]{|a_n|} = 0$, then the power series $\sum_{n=0}^\infty a_n z^n$
  converges uniformly for all $z \in \mathbb{R}$ (i.e. globally on $\mathbb{R}$). On the whole real
  line $\mathbb{R}$, uniform convergence of the partial sums $\sum_{n < N} a_n z^n$ holds only when
  $a_n = 0$ for all sufficiently large $n$ (`eventually_eq_zero_of_tendstoUniformly_powerSeries`),
  so non-polynomial entire series such as $a_n = 1/n!$ (`not_tendstoUniformly_inv_factorial`) and
  the dominating series $a_n = n / (p \cdot n!)$ with $p = 1/s$ invoked in the proof of Theorem B.3
  (`not_tendstoUniformly_paperDominatingSeries`) do not converge uniformly on all of $\mathbb{R}$.
  By the Cauchy-Hadamard theorem, $\lim_{n \to \infty} |a_n|^{1/n} = 0$ implies absolute
  convergence at every $z \in \mathbb{R}$ (`summable_norm_powerSeries_of_root_tendsto_zero`) and
  uniform convergence on every compact interval $[-R, R] \subset \mathbb{R}$
  (`tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero`), which suffices to conclude that the
  limiting sum is continuous on $\mathbb{R}$ (`continuous_tsum_powerSeries_of_root_tendsto_zero`),
  as used in the proofs of Theorems B.3 and B.4.
* In the proof of Lemma A.1 (`\label{lemma:series}`, line 806), there is a minor typographical
  exponent $(1 - x)^2$ in an intermediate display before the final substitution
  (`lemma_series_display_typo_counterexample`), whereas the stated identity in Equation (A.1)
  correctly has $(1 - a^b)^3$ in the denominator.
-/

public section

namespace Papers.arxiv_2512_12262

private theorem finset_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-! ### Arithmetico-Geometric Series Identities -/

/-- For $|x| < 1$, the arithmetico-geometric series $\sum_{i=0}^\infty i x^i$ is summable. -/
theorem summable_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Summable (fun i : ℕ ↦ (i : ℝ) * x ^ i) :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)).summable

/-- For $|x| < 1$, the series $\sum_{i=0}^\infty i x^i$ has sum $x / (1 - x)^2$. -/
theorem hasSum_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ (i : ℝ) * x ^ i) (x / (1 - x) ^ 2) :=
  hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)

/-- For $|x| < 1$, $\sum_{i=0}^\infty i x^i = x / (1 - x)^2$. -/
theorem tsum_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (∑' i : ℕ, (i : ℝ) * x ^ i) = x / (1 - x) ^ 2 :=
  (hasSum_mul_pow_of_abs_lt_one hx).tsum_eq

/-- For $|x| < 1$, $\sum_{i=0}^\infty (i + 1) x^{i + 1} = x / (1 - x)^2$. -/
theorem tsum_succ_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * x ^ (i + 1)) = x / (1 - x) ^ 2 := by
  have hsum := (summable_mul_pow_of_abs_lt_one hx).tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_add] at hsum
  rw [← hsum, tsum_mul_pow_of_abs_lt_one hx]

/-- For $|x| < 1$, the quadratic arithmetico-geometric series $\sum_{i=0}^\infty i^2 x^i$ is
summable. -/
theorem summable_sq_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    Summable (fun i : ℕ ↦ (i : ℝ) ^ 2 * x ^ i) :=
  (hasSum_sq_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)).summable

/-- For $|x| < 1$, the series $\sum_{i=0}^\infty i^2 x^i$ has sum $x (1 + x) / (1 - x)^3$. -/
theorem hasSum_sq_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun i : ℕ ↦ (i : ℝ) ^ 2 * x ^ i) (x * (1 + x) / (1 - x) ^ 3) :=
  hasSum_sq_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using hx)

/-- For $|x| < 1$, $\sum_{i=0}^\infty i^2 x^i = x (1 + x) / (1 - x)^3$. -/
theorem tsum_sq_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (∑' i : ℕ, (i : ℝ) ^ 2 * x ^ i) = x * (1 + x) / (1 - x) ^ 3 :=
  (hasSum_sq_mul_pow_of_abs_lt_one hx).tsum_eq

/-- For $|x| < 1$, $\sum_{i=0}^\infty (i + 1)^2 x^{i + 1} = x (1 + x) / (1 - x)^3$. -/
theorem tsum_succ_sq_mul_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 2 * x ^ (i + 1)) = x * (1 + x) / (1 - x) ^ 3 := by
  have hsum := (summable_sq_mul_pow_of_abs_lt_one hx).tsum_eq_zero_add
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_add] at hsum
  rw [← hsum, tsum_sq_mul_pow_of_abs_lt_one hx]

/-- For $a \ge 0$ and $|a^b| < 1$, $\sum_{i=1}^\infty i a^{b i} = a^b / (1 - a^b)^2$. -/
theorem tsum_succ_mul_rpow_of_abs_rpow_lt_one {a b : ℝ} (ha : 0 ≤ a) (hab : |a ^ b| < 1) :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) * a ^ (b * ((i + 1 : ℕ) : ℝ))) = a ^ b / (1 - a ^ b) ^ 2 := by
  have hpow : ∀ i : ℕ, a ^ (b * ((i + 1 : ℕ) : ℝ)) = (a ^ b) ^ (i + 1) := fun i ↦ by
    rw [Real.rpow_mul ha, Real.rpow_natCast]
  simp_rw [hpow]
  exact tsum_succ_mul_pow_of_abs_lt_one hab

/-- For $a \ge 0$ and $|a^b| < 1$,
$\sum_{i=1}^\infty i^2 a^{b i} = a^b (1 + a^b) / (1 - a^b)^3$. -/
theorem tsum_succ_sq_mul_rpow_of_abs_rpow_lt_one {a b : ℝ} (ha : 0 ≤ a) (hab : |a ^ b| < 1) :
    (∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ 2 * a ^ (b * ((i + 1 : ℕ) : ℝ))) =
      a ^ b * (1 + a ^ b) / (1 - a ^ b) ^ 3 := by
  have hpow : ∀ i : ℕ, a ^ (b * ((i + 1 : ℕ) : ℝ)) = (a ^ b) ^ (i + 1) := fun i ↦ by
    rw [Real.rpow_mul ha, Real.rpow_natCast]
  simp_rw [hpow]
  exact tsum_succ_sq_mul_pow_of_abs_lt_one hab

/-- Concrete counterexample at $x = 1 / 2$ to the intermediate typographical display
$\sum_{i=0}^\infty i^2 x^i = x (1 + x) / (1 - x)^2$ in Appendix A, proof of Lemma A.1
(line 806 of `onARollAgain-LongVersion.tex`, `arXiv:2512.12262v3`): $|1/2| < 1$ and the true
series sum is $6$, whereas the printed denominator $(1 - x)^2$ evaluates to $3$. -/
theorem lemma_series_display_typo_counterexample :
    |(1 / 2 : ℝ)| < 1 ∧
      (∑' i : ℕ, (i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) = 6 ∧
      (1 / 2 : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) ^ 2 = 3 ∧
      (∑' i : ℕ, (i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) ≠
        (1 / 2 : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) ^ 2 := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hsum : (∑' i : ℕ, (i : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) = 6 := by
    rw [tsum_sq_mul_pow_of_abs_lt_one hx]
    norm_num
  have hrhs : (1 / 2 : ℝ) * (1 + 1 / 2) / (1 - 1 / 2) ^ 2 = 3 := by norm_num
  refine ⟨hx, hsum, hrhs, ?_⟩
  rw [hsum, hrhs]
  norm_num

/-! ### Exponential Generating Functions and Binomial Convolution -/

/-- The $n$-th term $a_n z^n / n!$ of the exponential generating function of a sequence $a$. -/
noncomputable def egfTerm (a : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  a n * z ^ n / (n.factorial : ℝ)

/-- Unfolding lemma for `egfTerm`. -/
theorem egfTerm_def (a : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    egfTerm a z n = a n * z ^ n / (n.factorial : ℝ) := by
  rfl

/-- At index $n = 0$, the exponential generating function term equals $a_0$. -/
@[simp, grind =]
theorem egfTerm_zero (a : ℕ → ℝ) (z : ℝ) : egfTerm a z 0 = a 0 := by
  simp [egfTerm]

/-- At argument $z = 0$ and positive index $n + 1$, `egfTerm` vanishes. -/
@[simp, grind =]
theorem egfTerm_zero_succ (a : ℕ → ℝ) (n : ℕ) : egfTerm a 0 (n + 1) = 0 := by
  simp [egfTerm]

/-- The exponential generating function $\sum_{n=0}^\infty a_n z^n / n!$ of a real sequence $a$. -/
noncomputable def egf (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, egfTerm a z n

/-- Unfolding lemma for `egf`. -/
theorem egf_def (a : ℕ → ℝ) (z : ℝ) : egf a z = ∑' n : ℕ, egfTerm a z n := by
  rfl

/-- Evaluating an exponential generating function at $z = 0$ recovers $a_0$. -/
@[simp, grind =]
theorem egf_zero_right (a : ℕ → ℝ) : egf a 0 = a 0 := by
  rw [egf_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- For any constant $c \in \mathbb{R}$, the exponential generating function of $n \mapsto c^n$
is $e^{c z}$. -/
theorem egf_pow_eq_exp (c z : ℝ) : egf (fun n ↦ c ^ n) z = Real.exp (c * z) := by
  rw [egf_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact tsum_congr fun n ↦ by rw [egfTerm_def, mul_pow]

/-- The exponential generating function of the constant sequence $1$ is $e^z$. -/
theorem egf_const_one_eq_exp (z : ℝ) : egf (fun _ ↦ 1) z = Real.exp z := by
  simpa using egf_pow_eq_exp 1 z

/-- The binomial convolution $(a \star b)_n = \sum_{j=0}^n \binom{n}{j} a_j b_{n - j}$ of two
real sequences $a$ and $b$. -/
def binomConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j * b (n - j)

/-- Unfolding lemma for `binomConv`. -/
theorem binomConv_def (a b : ℕ → ℝ) (n : ℕ) :
    binomConv a b n = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * a j * b (n - j) := by
  rfl

/-- At $n = 0$, the binomial convolution equals $a_0 b_0$. -/
@[simp, grind =]
theorem binomConv_zero (a b : ℕ → ℝ) : binomConv a b 0 = a 0 * b 0 := by
  simp [binomConv]

/-- The $n$-th exponential generating function term of `binomConv a b` is the Cauchy product of the
terms of `a` and `b`. -/
theorem egfTerm_binomConv (a b : ℕ → ℝ) (z : ℝ) (n : ℕ) :
    egfTerm (binomConv a b) z n =
      ∑ j ∈ Finset.range (n + 1), egfTerm a z j * egfTerm b z (n - j) := by
  rw [egfTerm_def, binomConv_def, Finset.sum_mul, finset_sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfact : (n.factorial : ℝ) =
      (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hpow : z ^ n = z ^ j * z ^ (n - j) := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [egfTerm_def, egfTerm_def, hfact, hpow]
  have hchoose : (n.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  field_simp [hchoose, hjf, hnjf]

/-- If the exponential generating functions of $a$ and $b$ converge absolutely at $z$, then so does
the exponential generating function of their binomial convolution. -/
theorem summable_norm_egfTerm_binomConv {a b : ℕ → ℝ} {z : ℝ}
    (ha : Summable (fun n ↦ ‖egfTerm a z n‖)) (hb : Summable (fun n ↦ ‖egfTerm b z n‖)) :
    Summable (fun n ↦ ‖egfTerm (binomConv a b) z n‖) := by
  simp_rw [egfTerm_binomConv]
  exact summable_norm_sum_mul_range_of_summable_norm ha hb

/-- Binomial convolution identity for exponential generating functions: if the exponential
generating functions of $a$ and $b$ converge absolutely at $z$, their product equals the
exponential generating function of `binomConv a b` at $z$. -/
theorem egf_mul_eq {a b : ℕ → ℝ} {z : ℝ}
    (ha : Summable (fun n ↦ ‖egfTerm a z n‖)) (hb : Summable (fun n ↦ ‖egfTerm b z n‖)) :
    egf a z * egf b z = egf (binomConv a b) z := by
  rw [egf_def, egf_def, egf_def, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb]
  simp_rw [egfTerm_binomConv]

/-! ### Global vs. Compact-Interval Uniform Convergence of Entire Power Series -/

/-- If the partial sums $\sum_{n < N} a_n z^n$ of a real power series converge uniformly on all of
$\mathbb{R}$, then $a_n = 0$ for all sufficiently large $n$ (so the series is a polynomial). -/
theorem eventually_eq_zero_of_tendstoUniformly_powerSeries {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hu : TendstoUniformly (fun N (z : ℝ) ↦ ∑ n ∈ Finset.range N, a n * z ^ n) f Filter.atTop) :
    ∀ᶠ n in Filter.atTop, a n = 0 := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp hu) (1 / 2) (by norm_num))
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  by_contra han
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hpos : 0 < |a n| := abs_pos.mpr han
  let z : ℝ := |a n|⁻¹ + 1
  have hz1 : 1 ≤ z := by have := inv_nonneg.mpr hpos.le; linarith
  have hz0 : 0 ≤ z := le_trans zero_le_one hz1
  have hstep1 := hN₀ n hnN₀ z
  have hstep2 := hN₀ (n + 1) (Nat.le_succ_of_le hnN₀) z
  rw [Real.dist_eq] at hstep1 hstep2
  have hdiff : |a n * z ^ n| < 1 := by
    have hsum : a n * z ^ n =
        (∑ k ∈ Finset.range (n + 1), a k * z ^ k) - ∑ k ∈ Finset.range n, a k * z ^ k := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have htri : |a n * z ^ n| ≤
        |f z - ∑ k ∈ Finset.range n, a k * z ^ k| +
          |f z - ∑ k ∈ Finset.range (n + 1), a k * z ^ k| := by
      rw [hsum]
      calc
        |(∑ k ∈ Finset.range (n + 1), a k * z ^ k) - ∑ k ∈ Finset.range n, a k * z ^ k| =
            |(f z - ∑ k ∈ Finset.range n, a k * z ^ k) -
              (f z - ∑ k ∈ Finset.range (n + 1), a k * z ^ k)| := by congr 1; ring
        _ ≤ |f z - ∑ k ∈ Finset.range n, a k * z ^ k| +
              |f z - ∑ k ∈ Finset.range (n + 1), a k * z ^ k| := abs_sub _ _
    linarith
  have hpow : z ≤ z ^ n := le_self_pow₀ hz1 (Nat.one_le_iff_ne_zero.mp hn1)
  have hge : 1 < |a n * z ^ n| := by
    rw [abs_mul, abs_pow, abs_of_nonneg hz0]
    calc
      1 < 1 + |a n| := by linarith
      _ = |a n| * z := by dsimp [z]; rw [mul_add, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ |a n| * z ^ n := mul_le_mul_of_nonneg_left hpow hpos.le
  linarith

private theorem root_tendsto_zero_of_le_mul_pow_div_factorial {a : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hle : ∀ᶠ n in Filter.atTop, |a n| ≤ C * ((2 : ℝ) ^ n / (n.factorial : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ |a n| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := 4 / ε
  have hK : 0 < K := div_pos (by norm_num) hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    (Real.summable_pow_div_factorial K).tendsto_atTop_zero) (1 / C) (one_div_pos.mpr hC)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hle
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hn
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ 1) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn_pos)
  have hKn_pos : 0 < K ^ n := pow_pos hK n
  have hfn_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsmall := hN₁ n hn1
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hKn_pos hfn_pos)] at hsmall
  have hK_le : C / (n.factorial : ℝ) ≤ 1 / K ^ n := by
    have := (div_lt_div_iff₀ hfn_pos hC).mp hsmall
    rw [div_le_div_iff₀ hfn_pos hKn_pos]
    linarith
  have han_bound : |a n| ≤ (ε / 2) ^ n := by
    calc
      |a n| ≤ C * ((2 : ℝ) ^ n / (n.factorial : ℝ)) := hN₂ n hn2
      _ = (2 : ℝ) ^ n * (C / (n.factorial : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ n * (1 / K ^ n) := by gcongr
      _ = (2 / K) ^ n := by rw [mul_one_div, ← div_pow 2 K n]
      _ = (ε / 2) ^ n := by congr 1; dsimp [K]; rw [div_div_eq_mul_div]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    |a n| ^ ((n : ℝ)⁻¹) ≤ ((ε / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (abs_nonneg _) han_bound (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ε / 2 := by
      rw [← Real.rpow_natCast (ε / 2) n, ← Real.rpow_mul (by positivity),
        mul_inv_cancel₀ hn_ne, Real.rpow_one]
    _ < ε := half_lt_self hε

/-- The exponential coefficients $a_n = (n!)^{-1}$ satisfy the root condition
$\lim_{n \to \infty} |a_n|^{1/n} = 0$. -/
theorem root_tendsto_zero_inv_factorial :
    Filter.Tendsto (fun n : ℕ ↦ |(n.factorial : ℝ)⁻¹| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
  refine root_tendsto_zero_of_le_mul_pow_div_factorial zero_lt_one
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hfn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [abs_of_pos (inv_pos.mpr hfn), one_mul, ← one_div]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hfn.le

/-- Although $\lim_{n \to \infty} |(n!)^{-1}|^{1/n} = 0$, the exponential power series
$\sum_{n=0}^\infty (n!)^{-1} z^n$ does not converge uniformly on all of $\mathbb{R}$. -/
theorem not_tendstoUniformly_inv_factorial :
    ¬ TendstoUniformly (fun N (z : ℝ) ↦ ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * z ^ n)
        (fun z ↦ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * z ^ n) Filter.atTop := by
  intro hu
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_eq_zero_of_tendstoUniformly_powerSeries hu)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) (hN N le_rfl)

/-- For any positive number of faces $s > 0$ and $p = s^{-1}$, the dominating series coefficients
$a_n = n / (p \cdot n!)$ satisfy $\lim_{n \to \infty} |a_n|^{1/n} = 0$. -/
theorem root_tendsto_zero_paperDominatingSeries {s : ℕ} (hs : 0 < s) :
    Filter.Tendsto (fun n : ℕ ↦ |(n : ℝ) / ((s : ℝ)⁻¹ * (n.factorial : ℝ))| ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine root_tendsto_zero_of_le_mul_pow_div_factorial hsR
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hfn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [abs_of_nonneg (by positivity)]
  have heq : (n : ℝ) / ((s : ℝ)⁻¹ * (n.factorial : ℝ)) =
      (s : ℝ) * ((n : ℝ) / (n.factorial : ℝ)) := by field_simp [hsR.ne', hfn.ne']
  rw [heq]
  gcongr

/-- For any $s > 0$ and $p = s^{-1}$, the dominating power series
$\sum_{n=0}^\infty \frac{n}{p \cdot n!} z^n$ does not converge uniformly on all of $\mathbb{R}$,
even though its coefficients satisfy $\lim_{n \to \infty} |a_n|^{1/n} = 0$. -/
theorem not_tendstoUniformly_paperDominatingSeries {s : ℕ} (hs : 0 < s) :
    ¬ TendstoUniformly
        (fun N (z : ℝ) ↦
          ∑ n ∈ Finset.range N, ((n : ℝ) / ((s : ℝ)⁻¹ * (n.factorial : ℝ))) * z ^ n)
        (fun z ↦ ∑' n : ℕ, ((n : ℝ) / ((s : ℝ)⁻¹ * (n.factorial : ℝ))) * z ^ n)
        Filter.atTop := by
  intro hu
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_eq_zero_of_tendstoUniformly_powerSeries hu)
  let m : ℕ := max N 1
  have hm1 : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfm : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpos : 0 < (m : ℝ) / ((s : ℝ)⁻¹ * (m.factorial : ℝ)) := by positivity
  exact hpos.ne' (hN m (le_max_left N 1))

private theorem eventually_norm_powerSeries_le_half_pow {a : ℕ → ℝ}
    (hroot : Filter.Tendsto (fun n : ℕ ↦ |a n| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0)) (R : ℝ) :
    ∀ᶠ n in Filter.atTop, ∀ z ∈ Set.Icc (-R) R, ‖a n * z ^ n‖ ≤ (1 / 2 : ℝ) ^ n := by
  let M : ℝ := max R 1
  have hM1 : 1 ≤ M := le_max_right R 1
  have hMR : R ≤ M := le_max_left R 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hroot) (2 * M)⁻¹ (inv_pos.mpr (by positivity))
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn z hz ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  have hstep := hN₀ n hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hstep
  have han : |a n| ≤ ((2 * M)⁻¹) ^ n := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hstep.le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hn_ne, Real.rpow_one,
      Real.rpow_natCast] at hr
  have hzM : |z| ≤ M := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    |a n| * |z| ^ n ≤ ((2 * M)⁻¹) ^ n * M ^ n :=
      mul_le_mul han (pow_le_pow_left₀ (abs_nonneg z) hzM n) (pow_nonneg (abs_nonneg z) n)
        (by positivity)
    _ = ((2 * M)⁻¹ * M) ^ n := (mul_pow _ _ _).symm
    _ = (1 / 2 : ℝ) ^ n := by congr 1; field_simp [hMpos.ne']

/-- If $\lim_{n \to \infty} |a_n|^{1/n} = 0$, then the power series $\sum_{n=0}^\infty a_n z^n$
converges absolutely at every $z \in \mathbb{R}$. -/
theorem summable_norm_powerSeries_of_root_tendsto_zero {a : ℕ → ℝ}
    (hroot : Filter.Tendsto (fun n : ℕ ↦ |a n| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0)) (z : ℝ) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    summable_geometric_two ?_
  filter_upwards [eventually_norm_powerSeries_le_half_pow hroot |z|] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hn z ⟨neg_abs_le z, le_abs_self z⟩

/-- Repaired Cauchy-Hadamard uniform convergence: if $\lim_{n \to \infty} |a_n|^{1/n} = 0$, then
the partial sums $\sum_{n < N} a_n z^n$ converge uniformly to $\sum_{n=0}^\infty a_n z^n$ on every
compact interval $[-R, R] \subset \mathbb{R}$. -/
theorem tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero {a : ℕ → ℝ}
    (hroot : Filter.Tendsto (fun n : ℕ ↦ |a n| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0)) (R : ℝ) :
    TendstoUniformlyOn (fun N (z : ℝ) ↦ ∑ n ∈ Finset.range N, a n * z ^ n)
      (fun z ↦ ∑' n : ℕ, a n * z ^ n) Filter.atTop (Set.Icc (-R) R) :=
  tendstoUniformlyOn_tsum_nat_eventually summable_geometric_two
    (eventually_norm_powerSeries_le_half_pow hroot R)

/-- If $\lim_{n \to \infty} |a_n|^{1/n} = 0$, then the sum $z \mapsto \sum_{n=0}^\infty a_n z^n$
is continuous on all of $\mathbb{R}$. -/
theorem continuous_tsum_powerSeries_of_root_tendsto_zero {a : ℕ → ℝ}
    (hroot : Filter.Tendsto (fun n : ℕ ↦ |a n| ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0)) :
    Continuous (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := |z₀| + 1
  have hcont : ContinuousOn (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n) (Set.Icc (-R) R) :=
    (tendstoUniformlyOn_powerSeries_Icc_of_root_tendsto_zero hroot R).continuousOn
      (Filter.Frequently.of_forall fun N ↦
        (by fun_prop : Continuous fun z : ℝ ↦ ∑ n ∈ Finset.range N, a n * z ^ n).continuousOn)
  exact hcont.continuousAt (Icc_mem_nhds
    (by dsimp [R]; linarith [neg_abs_le z₀])
    (by dsimp [R]; linarith [le_abs_self z₀]))

/-! ### Closed-Form Moment Formulas and Base Values -/

/-- Closed-form alternating binomial sum for the expected value
$\sum_{k=1}^n \binom{n}{k} (-1)^{k+1} \frac{1}{1 - (1 - p)^k}$ of the maximum of $n$ independent
geometric random variables with parameter $p$. -/
noncomputable def nonRecExpectedValueFormula (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - p) ^ k))

/-- Unfolding lemma for `nonRecExpectedValueFormula`. -/
theorem nonRecExpectedValueFormula_def (n : ℕ) (p : ℝ) :
    nonRecExpectedValueFormula n p =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - p) ^ k)) := by
  rfl

/-- Closed-form alternating binomial sum for the second moment
$\sum_{k=1}^n \binom{n}{k} (-1)^{k+1} \frac{1 + (1 - p)^k}{(1 - (1 - p)^k)^2}$ of the maximum of
$n$ independent geometric random variables with parameter $p$. -/
noncomputable def nonRecSecondMomentFormula (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2)

/-- Unfolding lemma for `nonRecSecondMomentFormula`. -/
theorem nonRecSecondMomentFormula_def (n : ℕ) (p : ℝ) :
    nonRecSecondMomentFormula n p =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2) := by
  rfl

/-- Closed-form variance formula $\mathbb{E}[Y^2] - (\mathbb{E}[Y])^2$ associated with
`nonRecSecondMomentFormula` and `nonRecExpectedValueFormula`. -/
noncomputable def nonRecVarianceFormula (n : ℕ) (p : ℝ) : ℝ :=
  nonRecSecondMomentFormula n p - (nonRecExpectedValueFormula n p) ^ 2

/-- Unfolding lemma for `nonRecVarianceFormula`. -/
theorem nonRecVarianceFormula_def (n : ℕ) (p : ℝ) :
    nonRecVarianceFormula n p =
      nonRecSecondMomentFormula n p - (nonRecExpectedValueFormula n p) ^ 2 := by
  rfl

/-- At $n = 0$ dice, `nonRecExpectedValueFormula` vanishes. -/
@[simp, grind =]
theorem nonRecExpectedValueFormula_zero (p : ℝ) : nonRecExpectedValueFormula 0 p = 0 := by
  simp [nonRecExpectedValueFormula]

/-- At $n = 0$ dice, `nonRecSecondMomentFormula` vanishes. -/
@[simp, grind =]
theorem nonRecSecondMomentFormula_zero (p : ℝ) : nonRecSecondMomentFormula 0 p = 0 := by
  simp [nonRecSecondMomentFormula]

/-- At $n = 0$ dice, `nonRecVarianceFormula` vanishes. -/
@[simp, grind =]
theorem nonRecVarianceFormula_zero (p : ℝ) : nonRecVarianceFormula 0 p = 0 := by
  simp [nonRecVarianceFormula]

/-- For $n = 1$ and $p > 0$, `nonRecExpectedValueFormula 1 p = 1 / p`. -/
@[simp]
theorem nonRecExpectedValueFormula_one {p : ℝ} (hp : 0 < p) :
    nonRecExpectedValueFormula 1 p = 1 / p := by
  rw [nonRecExpectedValueFormula_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one]
  have hsub : 1 - (1 - p) ^ 1 = p := by ring
  rw [hsub, eq_div_iff hp.ne']
  field_simp [hp.ne']
  ring

/-- For $n = 1$ and $p > 0$, `nonRecSecondMomentFormula 1 p = (2 - p) / p ^ 2`. -/
@[simp]
theorem nonRecSecondMomentFormula_one {p : ℝ} (hp : 0 < p) :
    nonRecSecondMomentFormula 1 p = (2 - p) / p ^ 2 := by
  rw [nonRecSecondMomentFormula_def, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one]
  have hsub : 1 - (1 - p) ^ 1 = p := by ring
  rw [hsub, eq_div_iff (pow_ne_zero 2 hp.ne')]
  field_simp [hp.ne']
  ring

/-- For $n = 1$ and $p > 0$, `nonRecVarianceFormula 1 p = (1 - p) / p ^ 2`. -/
@[simp]
theorem nonRecVarianceFormula_one {p : ℝ} (hp : 0 < p) :
    nonRecVarianceFormula 1 p = (1 - p) / p ^ 2 := by
  rw [nonRecVarianceFormula_def, nonRecSecondMomentFormula_one hp,
    nonRecExpectedValueFormula_one hp]
  field_simp [hp.ne']
  ring

/-- For $n = 2$ and $0 < p \le 1$,
`nonRecExpectedValueFormula 2 p = (3 - 2 * p) / (p * (2 - p))`. -/
theorem nonRecExpectedValueFormula_two {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    nonRecExpectedValueFormula 2 p = (3 - 2 * p) / (p * (2 - p)) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [nonRecExpectedValueFormula_def, hIcc, Finset.sum_pair (by decide)]
  have hp_ne : p ≠ 0 := hp0.ne'
  have h2p_ne : 2 - p ≠ 0 := by linarith
  have h1sq : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  norm_num [Nat.choose, h1sq]
  field_simp [hp_ne, h2p_ne]
  ring

/-- For $n = 2$ dice and $s \ge 1$ faces ($p = 1/s$), the expected value formula simplifies to
$(3 s^2 - 2 s) / (2 s - 1)$. -/
theorem nonRecExpectedValueFormula_two_inv {s : ℝ} (hs : 1 ≤ s) :
    nonRecExpectedValueFormula 2 (1 / s) = (3 * s ^ 2 - 2 * s) / (2 * s - 1) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rw [nonRecExpectedValueFormula_two (one_div_pos.mpr hs0) (div_le_one_of_le₀ hs hs0.le)]
  have h2s1 : 2 * s - 1 ≠ 0 := by linarith
  field_simp [hs0.ne', h2s1]

private theorem sum_Icc_choose_alt_eq_one {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) = 1 := by
  have h0 : ((-1 : ℝ) + 1) ^ n = 0 := by
    rw [neg_add_cancel, zero_pow (Nat.pos_iff_ne_zero.mp hn)]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [add_pow, hrange, Finset.sum_insert (by simp)] at h0
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at h0
  have hsum : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) =
      -(∑ x ∈ Finset.Icc 1 n, (-1 : ℝ) ^ x * (n.choose x : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  linarith

/-- At $p = 1$ and $n > 0$, `nonRecExpectedValueFormula n 1 = 1`. -/
@[simp]
theorem nonRecExpectedValueFormula_at_one {n : ℕ} (hn : 0 < n) :
    nonRecExpectedValueFormula n 1 = 1 := by
  rw [nonRecExpectedValueFormula_def, Finset.sum_congr rfl fun k hk ↦ ?_]
  · exact sum_Icc_choose_alt_eq_one hn
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [zero_pow hk0]

/-- At $p = 1$ and $n > 0$, `nonRecSecondMomentFormula n 1 = 1`. -/
@[simp]
theorem nonRecSecondMomentFormula_at_one {n : ℕ} (hn : 0 < n) :
    nonRecSecondMomentFormula n 1 = 1 := by
  rw [nonRecSecondMomentFormula_def, Finset.sum_congr rfl fun k hk ↦ ?_]
  · exact sum_Icc_choose_alt_eq_one hn
  · have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [zero_pow hk0]

/-- At $p = 1$, `nonRecVarianceFormula n 1 = 0` for all $n$. -/
@[simp]
theorem nonRecVarianceFormula_at_one (n : ℕ) : nonRecVarianceFormula n 1 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [nonRecVarianceFormula_def, nonRecSecondMomentFormula_at_one (Nat.pos_of_ne_zero hn),
      nonRecExpectedValueFormula_at_one (Nat.pos_of_ne_zero hn)]
    ring

/-! ### Moment Recurrences and Uniqueness -/

private theorem one_sub_one_sub_pow_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {k : ℕ}
    (hk : 0 < k) : 0 < 1 - (1 - p) ^ k := by
  have hpow : (1 - p) ^ k ≤ 1 - p :=
    pow_le_of_le_one (by linarith) (by linarith) (Nat.pos_iff_ne_zero.mp hk)
  linarith

private theorem sum_Icc_choose_mul_pow (p : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * (j.choose k : ℝ) * p ^ (n - j) * (1 - p) ^ j) =
      (n.choose k : ℝ) * (1 - p) ^ k := by
  have hbij :
      (∑ m ∈ Finset.range (n - k + 1),
          (n.choose (k + m) : ℝ) * ((k + m).choose k : ℝ) *
            p ^ (n - (k + m)) * (1 - p) ^ (k + m)) =
        ∑ j ∈ Finset.Icc k n,
          (n.choose j : ℝ) * (j.choose k : ℝ) * p ^ (n - j) * (1 - p) ^ j := by
    refine Finset.sum_nbij' (fun m ↦ k + m) (fun j ↦ j - k) ?_ ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro m _; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro m _; rfl
  rw [← hbij]
  have hcongr : ∀ m ∈ Finset.range (n - k + 1),
      (n.choose (k + m) : ℝ) * ((k + m).choose k : ℝ) *
          p ^ (n - (k + m)) * (1 - p) ^ (k + m) =
        (n.choose k : ℝ) * (1 - p) ^ k *
          ((1 - p) ^ m * p ^ (n - k - m) * ((n - k).choose m : ℝ)) := by
    intro m _
    have hcm : (n.choose (k + m) : ℝ) * ((k + m).choose k : ℝ) =
        (n.choose k : ℝ) * ((n - k).choose m : ℝ) := by
      have h := Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hsub : n - (k + m) = n - k - m := by omega
    rw [mul_assoc ((n.choose (k + m) : ℝ)), ← mul_assoc ((n.choose (k + m) : ℝ)), hcm,
      hsub, pow_add (1 - p) k m]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ← add_pow (1 - p) p (n - k)]
  have h1 : (1 - p) + p = 1 := by ring
  rw [h1, one_pow, mul_one]

private theorem sum_triangular_Icc {n : ℕ} (F : ℕ → ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, F j k) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc k n, F j k := by
  have hL : ∀ j ∈ Finset.Icc 1 n, (∑ k ∈ Finset.Icc 1 j, F j k) =
      ∑ k ∈ Finset.Icc 1 n, if k ≤ j then F j k else 0 := fun j hj ↦ by
    rw [← Finset.sum_filter]; congr 1; ext k
    simp only [Finset.mem_Icc, Finset.mem_filter] at hj ⊢; omega
  have hR : ∀ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.Icc k n, F j k) =
      ∑ j ∈ Finset.Icc 1 n, if k ≤ j then F j k else 0 := fun k hk ↦ by
    rw [← Finset.sum_filter]; congr 1; ext j
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢; omega
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

private theorem sum_binom_weighted_alt (p : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j *
          ∑ k ∈ Finset.Icc 1 j, (j.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * c k) =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * ((1 - p) ^ k * c k) := by
  have hexpand : ∀ j ∈ Finset.Icc 1 n,
      (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j *
          (∑ k ∈ Finset.Icc 1 j, (j.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * c k) =
        ∑ k ∈ Finset.Icc 1 j,
          ((n.choose j : ℝ) * (j.choose k : ℝ) * p ^ (n - j) * (1 - p) ^ j) *
            ((-1 : ℝ) ^ (k + 1) * c k) := fun j _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexpand, sum_triangular_Icc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.sum_mul, sum_Icc_choose_mul_pow p (Finset.mem_Icc.mp hk).2]
  ring

private theorem sum_range_succ_eq_zero_add_Icc (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), f j) = f 0 + ∑ j ∈ Finset.Icc 1 n, f j := by
  have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

private theorem sum_range_eq_sum_Icc_sub {p : ℝ} {f : ℕ → ℝ} (hf0 : f 0 = 0) {n : ℕ}
    (hn : 1 < n) :
    (∑ k ∈ Finset.range n, (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * f k) =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * f (n - i) := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), hf0, mul_zero, zero_add]
  refine Finset.sum_nbij' (fun k ↦ n - k) (fun i ↦ n - i) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hch : (n.choose k : ℝ) = (n.choose (n - k) : ℝ) := by
      exact_mod_cast (Nat.choose_symm (by omega : k ≤ n)).symm
    rw [hch, show n - (n - k) = k by omega]

/-- For $0 < p \le 1$ and $n > 0$, `nonRecExpectedValueFormula` satisfies the full-step binomial
identity $x_n = 1 + \sum_{j=0}^n \binom{n}{j} p^{n-j} (1 - p)^j x_j$. -/
theorem nonRecExpectedValueFormula_eq_one_add_sum_range_succ {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    nonRecExpectedValueFormula n p =
      1 + ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j * nonRecExpectedValueFormula j p := by
  rw [sum_range_succ_eq_zero_add_Icc, nonRecExpectedValueFormula_zero, mul_zero, zero_add]
  simp_rw [nonRecExpectedValueFormula_def]
  rw [sum_binom_weighted_alt]
  suffices hdiff :
      (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - p) ^ k))) -
        (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
            ((1 - p) ^ k * (1 / (1 - (1 - p) ^ k)))) = 1 by linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k hk ↦ ?_]
  · exact sum_Icc_choose_alt_eq_one hn
  · have hden : 1 - (1 - p) ^ k ≠ 0 :=
      (one_sub_one_sub_pow_pos hp0 hp1 (Finset.mem_Icc.mp hk).1).ne'
    field_simp [hden]

/-- For $0 < p \le 1$ and $n > 0$, the closed-form expected value formula satisfies the Markovian
recurrence indexed over $0 \le k < n$. -/
theorem nonRecExpectedValueFormula_recurrence_range {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    nonRecExpectedValueFormula n p =
      (1 + ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * nonRecExpectedValueFormula k p) /
        (1 - (1 - p) ^ n) := by
  have hden : 1 - (1 - p) ^ n ≠ 0 := (one_sub_one_sub_pow_pos hp0 hp1 hn).ne'
  have hstep := nonRecExpectedValueFormula_eq_one_add_sum_range_succ hp0 hp1 hn
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
    one_mul] at hstep
  rw [eq_div_iff hden]; linarith

/-- For $0 < p \le 1$ and $n > 1$, the closed-form expected value formula satisfies the recurrence
indexed over $1 \le i \le n - 1$. -/
theorem nonRecExpectedValueFormula_recurrence_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 < n) :
    nonRecExpectedValueFormula n p =
      (1 + ∑ i ∈ Finset.Icc 1 (n - 1),
        (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * nonRecExpectedValueFormula (n - i) p) /
        (1 - (1 - p) ^ n) := by
  rw [nonRecExpectedValueFormula_recurrence_range hp0 hp1 (lt_trans zero_lt_one hn),
    sum_range_eq_sum_Icc_sub (nonRecExpectedValueFormula_zero p) hn]

/-- Specialization of the expected value recurrence to $p = 1 / s$ with $1 < n \le s$. -/
theorem nonRecExpectedValueFormula_inv_recurrence_Icc {s : ℝ} {n : ℕ} (hn : 1 < n)
    (hns : (n : ℝ) ≤ s) :
    nonRecExpectedValueFormula n (1 / s) =
      (1 + ∑ i ∈ Finset.Icc 1 (n - 1),
        (n.choose i : ℝ) * (1 / s) ^ i * (1 - 1 / s) ^ (n - i) *
          nonRecExpectedValueFormula (n - i) (1 / s)) /
        (1 - (1 - 1 / s) ^ n) := by
  have hs1 : 1 ≤ s := le_trans (by exact_mod_cast hn.le) hns
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  exact nonRecExpectedValueFormula_recurrence_Icc (one_div_pos.mpr hs0)
    (div_le_one_of_le₀ hs1 hs0.le) hn

/-- Specialization of the `Finset.range n` expected value recurrence to $p = 1 / s$ with
$0 < n \le s$. -/
theorem nonRecExpectedValueFormula_inv_recurrence_range {s : ℝ} {n : ℕ} (hn : 0 < n)
    (hns : (n : ℝ) ≤ s) :
    nonRecExpectedValueFormula n (1 / s) =
      (1 + ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * (1 / s) ^ (n - k) * (1 - 1 / s) ^ k *
          nonRecExpectedValueFormula k (1 / s)) /
        (1 - (1 - 1 / s) ^ n) := by
  have hs1 : 1 ≤ s := le_trans (by exact_mod_cast hn) hns
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  exact nonRecExpectedValueFormula_recurrence_range (one_div_pos.mpr hs0)
    (div_le_one_of_le₀ hs1 hs0.le) hn

/-- Any sequence $x : \mathbb{N} \to \mathbb{R}$ with $x_0 = 0$ satisfying the Markovian expected
value recurrence for $0 < p \le 1$ is uniquely equal to `nonRecExpectedValueFormula · p`. -/
theorem eq_nonRecExpectedValueFormula_of_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {x : ℕ → ℝ} (hx0 : x 0 = 0)
    (hrec : ∀ m, 0 < m → x m =
      (1 + ∑ k ∈ Finset.range m, (m.choose k : ℝ) * p ^ (m - k) * (1 - p) ^ k * x k) /
        (1 - (1 - p) ^ m))
    (n : ℕ) : x n = nonRecExpectedValueFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hx0]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [hrec n hnpos, nonRecExpectedValueFormula_recurrence_range hp0 hp1 hnpos]
      congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]

/-- Uniqueness of the expected value recurrence in $1 \le i \le m - 1$ form with initial condition
$x_1 = 1 / p$. -/
theorem eq_nonRecExpectedValueFormula_of_recurrence_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {x : ℕ → ℝ} (hx1 : x 1 = 1 / p)
    (hrec : ∀ m, 1 < m → x m =
      (1 + ∑ i ∈ Finset.Icc 1 (m - 1),
        (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) * x (m - i)) /
        (1 - (1 - p) ^ m))
    {n : ℕ} (hn : 0 < n) : x n = nonRecExpectedValueFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with hlt | rfl | hgt
    · omega
    · rw [hx1, nonRecExpectedValueFormula_one hp0]
    · rw [hrec n hgt, nonRecExpectedValueFormula_recurrence_Icc hp0 hp1 hgt]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [ih (n - i) (by omega) (by omega)]

/-- For $0 < p \le 1$ and $n > 0$, `nonRecSecondMomentFormula` satisfies the full-step binomial
identity $y_n = 2 x_n - 1 + \sum_{j=0}^n \binom{n}{j} p^{n-j} (1 - p)^j y_j$. -/
theorem nonRecSecondMomentFormula_eq_two_mul_sub_one_add_sum_range_succ {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    nonRecSecondMomentFormula n p =
      2 * nonRecExpectedValueFormula n p - 1 +
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * p ^ (n - j) * (1 - p) ^ j * nonRecSecondMomentFormula j p := by
  rw [sum_range_succ_eq_zero_add_Icc, nonRecSecondMomentFormula_zero, mul_zero, zero_add]
  simp_rw [nonRecSecondMomentFormula_def]
  rw [sum_binom_weighted_alt]
  suffices hdiff :
      (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
            ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2)) -
        (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
            ((1 - p) ^ k * ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2))) =
        2 * nonRecExpectedValueFormula n p - 1 by linarith
  rw [← Finset.sum_sub_distrib]
  have hcongr : ∀ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
            ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2) -
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
            ((1 - p) ^ k * ((1 + (1 - p) ^ k) / (1 - (1 - p) ^ k) ^ 2)) =
        2 * ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - p) ^ k))) -
          (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) := by
    intro k hk
    have hden : 1 - (1 - p) ^ k ≠ 0 :=
      (one_sub_one_sub_pow_pos hp0 hp1 (Finset.mem_Icc.mp hk).1).ne'
    field_simp [hden]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← nonRecExpectedValueFormula_def, sum_Icc_choose_alt_eq_one hn]

/-- For $0 < p \le 1$ and $n > 0$, the closed-form second moment formula satisfies the Markovian
recurrence indexed over $0 \le k < n$. -/
theorem nonRecSecondMomentFormula_recurrence_range {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    nonRecSecondMomentFormula n p =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * nonRecSecondMomentFormula k p) -
        1 + 2 * nonRecExpectedValueFormula n p) /
        (1 - (1 - p) ^ n) := by
  have hden : 1 - (1 - p) ^ n ≠ 0 := (one_sub_one_sub_pow_pos hp0 hp1 hn).ne'
  have hstep := nonRecSecondMomentFormula_eq_two_mul_sub_one_add_sum_range_succ hp0 hp1 hn
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
    one_mul] at hstep
  rw [eq_div_iff hden]; linarith

/-- For $0 < p \le 1$ and $n > 1$, the closed-form second moment formula satisfies the recurrence
indexed over $1 \le i \le n - 1$. -/
theorem nonRecSecondMomentFormula_recurrence_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 < n) :
    nonRecSecondMomentFormula n p =
      ((∑ i ∈ Finset.Icc 1 (n - 1),
          (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * nonRecSecondMomentFormula (n - i) p) -
        1 + 2 * nonRecExpectedValueFormula n p) /
        (1 - (1 - p) ^ n) := by
  rw [nonRecSecondMomentFormula_recurrence_range hp0 hp1 (lt_trans zero_lt_one hn),
    sum_range_eq_sum_Icc_sub (nonRecSecondMomentFormula_zero p) hn]

/-- Specialization of the second moment recurrence to $p = 1 / s$ with $1 < n \le s$. -/
theorem nonRecSecondMomentFormula_inv_recurrence_Icc {s : ℝ} {n : ℕ} (hn : 1 < n)
    (hns : (n : ℝ) ≤ s) :
    nonRecSecondMomentFormula n (1 / s) =
      ((∑ i ∈ Finset.Icc 1 (n - 1),
          (n.choose i : ℝ) * (1 / s) ^ i * (1 - 1 / s) ^ (n - i) *
            nonRecSecondMomentFormula (n - i) (1 / s)) -
        1 + 2 * nonRecExpectedValueFormula n (1 / s)) /
        (1 - (1 - 1 / s) ^ n) := by
  have hs1 : 1 ≤ s := le_trans (by exact_mod_cast hn.le) hns
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  exact nonRecSecondMomentFormula_recurrence_Icc (one_div_pos.mpr hs0)
    (div_le_one_of_le₀ hs1 hs0.le) hn

/-- Specialization of the `Finset.range n` second moment recurrence to $p = 1 / s$ with
$0 < n \le s$. -/
theorem nonRecSecondMomentFormula_inv_recurrence_range {s : ℝ} {n : ℕ} (hn : 0 < n)
    (hns : (n : ℝ) ≤ s) :
    nonRecSecondMomentFormula n (1 / s) =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * (1 / s) ^ (n - k) * (1 - 1 / s) ^ k *
            nonRecSecondMomentFormula k (1 / s)) -
        1 + 2 * nonRecExpectedValueFormula n (1 / s)) /
        (1 - (1 - 1 / s) ^ n) := by
  have hs1 : 1 ≤ s := le_trans (by exact_mod_cast hn) hns
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  exact nonRecSecondMomentFormula_recurrence_range (one_div_pos.mpr hs0)
    (div_le_one_of_le₀ hs1 hs0.le) hn

/-- Any sequence $y : \mathbb{N} \to \mathbb{R}$ with $y_0 = 0$ satisfying the Markovian second
moment recurrence for $0 < p \le 1$ is uniquely equal to `nonRecSecondMomentFormula · p`. -/
theorem eq_nonRecSecondMomentFormula_of_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {y : ℕ → ℝ} (hy0 : y 0 = 0)
    (hrec : ∀ m, 0 < m → y m =
      ((∑ k ∈ Finset.range m, (m.choose k : ℝ) * p ^ (m - k) * (1 - p) ^ k * y k) -
        1 + 2 * nonRecExpectedValueFormula m p) /
        (1 - (1 - p) ^ m))
    (n : ℕ) : y n = nonRecSecondMomentFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hy0]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [hrec n hnpos, nonRecSecondMomentFormula_recurrence_range hp0 hp1 hnpos]
      have hsum :
          (∑ k ∈ Finset.range n, (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * y k) =
            ∑ k ∈ Finset.range n,
              (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k *
                nonRecSecondMomentFormula k p :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hsum]

/-- Uniqueness of the second moment recurrence in $1 \le i \le m - 1$ form with initial condition
$y_1 = (2 - p) / p^2$. -/
theorem eq_nonRecSecondMomentFormula_of_recurrence_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {y : ℕ → ℝ} (hy1 : y 1 = (2 - p) / p ^ 2)
    (hrec : ∀ m, 1 < m → y m =
      ((∑ i ∈ Finset.Icc 1 (m - 1),
          (m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i) * y (m - i)) -
        1 + 2 * nonRecExpectedValueFormula m p) /
        (1 - (1 - p) ^ m))
    {n : ℕ} (hn : 0 < n) : y n = nonRecSecondMomentFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with hlt | rfl | hgt
    · omega
    · rw [hy1, nonRecSecondMomentFormula_one hp0]
    · rw [hrec n hgt, nonRecSecondMomentFormula_recurrence_Icc hp0 hp1 hgt]
      have hsum :
          (∑ i ∈ Finset.Icc 1 (n - 1),
              (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) * y (n - i)) =
            ∑ i ∈ Finset.Icc 1 (n - 1),
              (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) *
                nonRecSecondMomentFormula (n - i) p := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rw [ih (n - i) (by omega) (by omega)]
      rw [hsum]

/-! ### Tail-Sum and Exponential Generating Function Representations -/

private theorem one_sub_pow_eq_sum_Icc_alt (r : ℝ) (n : ℕ) :
    1 - (1 - r) ^ n = ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * r ^ j := by
  have hexp : (1 - r) ^ n = ((-r) + 1) ^ n := by ring
  rw [hexp, add_pow, sum_range_succ_eq_zero_add_Icc]
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  suffices hsum :
      (∑ j ∈ Finset.Icc 1 n, (-r) ^ j * (n.choose j : ℝ)) =
        -(∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * r ^ j) by linarith
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-r) ^ j = (-1 : ℝ) ^ j * r ^ j := by rw [← mul_pow, neg_one_mul]
  rw [hneg, pow_succ (-1 : ℝ) j]; ring

private theorem one_sub_pow_nonneg_and_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ n : ℕ, 0 ≤ 1 - u ^ n ∧ 1 - u ^ n ≤ (n : ℝ) * (1 - u)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h1, h2⟩ := one_sub_pow_nonneg_and_le hu0 hu1 n
    refine ⟨by have := pow_le_one₀ hu0 hu1 (n := n + 1); linarith, ?_⟩
    rw [pow_succ', Nat.cast_add, Nat.cast_one]
    have hdecomp : 1 - u * u ^ n = (1 - u) + u * (1 - u ^ n) := by ring
    have hmul : u * (1 - u ^ n) ≤ 1 * ((n : ℝ) * (1 - u)) := mul_le_mul hu1 h2 h1 zero_le_one
    linarith

private theorem egf_tsum_one_sub_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {c : ℕ → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hc_sum : Summable (fun k ↦ c k * q ^ k)) (z : ℝ) :
    egf (fun n ↦ ∑' k : ℕ, c k * (1 - (1 - q ^ k) ^ n)) z =
      ∑' k : ℕ, c k * (Real.exp z - Real.exp ((1 - q ^ k) * z)) := by
  let f : ℕ → ℕ → ℝ := fun n k ↦ c k * (1 - (1 - q ^ k) ^ n) * z ^ n / (n.factorial : ℝ)
  have hf_sum : Summable (Function.uncurry f) := by
    have hg : Summable (fun n : ℕ ↦ (n : ℝ) * |z| ^ n / (n.factorial : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
        (Real.summable_pow_div_factorial (2 * |z|))
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      rw [mul_pow]; gcongr
    have hprod := Summable.mul_of_nonneg hg hc_sum (fun n ↦ by positivity)
      (fun k ↦ mul_nonneg (hc_nonneg k) (pow_nonneg hq0.le k))
    refine Summable.of_norm_bounded (g := fun nk : ℕ × ℕ ↦
      ((nk.1 : ℝ) * |z| ^ nk.1 / (nk.1.factorial : ℝ)) * (c nk.2 * q ^ nk.2)) hprod ?_
    intro ⟨n, k⟩
    dsimp [Function.uncurry, f]
    have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0.le k
    have hqk1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    obtain ⟨hnonneg, hle⟩ :=
      one_sub_pow_nonneg_and_le (u := 1 - q ^ k) (by linarith) (by linarith) n
    rw [show 1 - (1 - q ^ k) = q ^ k by ring] at hle
    have hfn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hck : 0 ≤ c k := hc_nonneg k
    simp only [abs_div, abs_mul, abs_pow, abs_of_nonneg hck,
      abs_of_nonneg hnonneg, abs_of_pos hfn]
    calc
      c k * (1 - (1 - q ^ k) ^ n) * |z| ^ n / (n.factorial : ℝ) ≤
          c k * ((n : ℝ) * q ^ k) * |z| ^ n / (n.factorial : ℝ) := by gcongr
      _ = ((n : ℝ) * |z| ^ n / (n.factorial : ℝ)) * (c k * q ^ k) := by ring
  rw [egf_def]
  have hterm : ∀ n : ℕ,
      egfTerm (fun m ↦ ∑' k : ℕ, c k * (1 - (1 - q ^ k) ^ m)) z n = ∑' k : ℕ, f n k := by
    intro n
    rw [egfTerm_def, mul_div_assoc, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by dsimp [f]; ring
  simp_rw [hterm]
  rw [← hf_sum.tsum_comm]
  refine tsum_congr fun k ↦ ?_
  have hf_k : ∀ n : ℕ, f n k =
      c k * (egfTerm (fun _ ↦ 1) z n - egfTerm (fun m ↦ (1 - q ^ k) ^ m) z n) := fun n ↦ by
    dsimp [f, egfTerm]; ring
  simp_rw [hf_k, tsum_mul_left]
  congr 1
  have hs1 : Summable (fun n : ℕ ↦ egfTerm (fun _ ↦ 1) z n) := by
    simpa [egfTerm] using Real.summable_pow_div_factorial z
  have hs2 : Summable (fun n : ℕ ↦ egfTerm (fun m ↦ (1 - q ^ k) ^ m) z n) := by
    have : (fun n : ℕ ↦ egfTerm (fun m ↦ (1 - q ^ k) ^ m) z n) =
        fun n : ℕ ↦ ((1 - q ^ k) * z) ^ n / (n.factorial : ℝ) := by ext n; simp [egfTerm, mul_pow]
    rw [this]; exact Real.summable_pow_div_factorial _
  rw [Summable.tsum_sub hs1 hs2, ← egf_def, ← egf_def, egf_const_one_eq_exp, egf_pow_eq_exp]

/-- Tail-sum representation of the expected value formula for $0 < p < 1$:
`nonRecExpectedValueFormula n p = ∑' k : ℕ, (1 - (1 - (1 - p) ^ k) ^ n)`. -/
theorem nonRecExpectedValueFormula_eq_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    nonRecExpectedValueFormula n p = ∑' k : ℕ, (1 - (1 - (1 - p) ^ k) ^ n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hexp : ∀ k : ℕ, 1 - (1 - (1 - p) ^ k) ^ n =
      ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * ((1 - p) ^ j) ^ k := fun k ↦ by
    rw [one_sub_pow_eq_sum_Icc_alt ((1 - p) ^ k) n]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm k j, pow_mul]
  simp_rw [hexp]
  rw [Summable.tsum_finsetSum]
  · rw [nonRecExpectedValueFormula_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hqj0 : 0 ≤ (1 - p) ^ j := pow_nonneg hq0.le j
    have hqj1 : (1 - p) ^ j < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hj1)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hqj0 hqj1, one_div]
  · intro j hj
    have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
    exact (summable_geometric_of_lt_one (pow_nonneg hq0.le j)
      (pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hj1))).mul_left _

/-- Exponential generating function identity for `nonRecExpectedValueFormula` when $0 < p < 1$:
$F(z) = e^z \sum_{k=0}^\infty (1 - e^{-(1 - p)^k z})$. -/
theorem egf_nonRecExpectedValueFormula {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    egf (fun n ↦ nonRecExpectedValueFormula n p) z =
      Real.exp z * ∑' k : ℕ, (1 - Real.exp (-(1 - p) ^ k * z)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hfn : (fun n ↦ nonRecExpectedValueFormula n p) =
      fun n ↦ ∑' k : ℕ, (1 : ℝ) * (1 - (1 - (1 - p) ^ k) ^ n) := by
    ext n; simp [nonRecExpectedValueFormula_eq_tsum hp0 hp1 n]
  rw [hfn, egf_tsum_one_sub_pow hq0 hq1 (fun _ ↦ zero_le_one)
    (by simpa using summable_geometric_of_lt_one hq0.le hq1) z, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [one_mul, mul_sub, mul_one, ← Real.exp_add]
  congr 2; ring

/-- Tail-sum representation of the second moment formula for $0 < p < 1$:
`nonRecSecondMomentFormula n p = ∑' t : ℕ, (2 * t + 1) * (1 - (1 - (1 - p) ^ t) ^ n)`. -/
theorem nonRecSecondMomentFormula_eq_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    nonRecSecondMomentFormula n p =
      ∑' t : ℕ, (2 * (t : ℝ) + 1) * (1 - (1 - (1 - p) ^ t) ^ n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hexp : ∀ t : ℕ, (2 * (t : ℝ) + 1) * (1 - (1 - (1 - p) ^ t) ^ n) =
      ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) * ((2 * (t : ℝ) + 1) * ((1 - p) ^ j) ^ t) := by
    intro t
    rw [one_sub_pow_eq_sum_Icc_alt ((1 - p) ^ t) n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm t j, pow_mul]; ring
  simp_rw [hexp]
  have hsum_inner : ∀ j ∈ Finset.Icc 1 n,
      Summable (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * ((1 - p) ^ j) ^ t) := by
    intro j hj
    have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hqj0 : 0 ≤ (1 - p) ^ j := pow_nonneg hq0.le j
    have hqj1 : (1 - p) ^ j < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hj1)
    have hqj_abs : |(1 - p) ^ j| < 1 := by rwa [abs_of_nonneg hqj0]
    exact (((summable_mul_pow_of_abs_lt_one hqj_abs).mul_left 2).add
      (summable_geometric_of_lt_one hqj0 hqj1)).congr fun t ↦ by ring
  rw [Summable.tsum_finsetSum]
  · rw [nonRecSecondMomentFormula_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hqj0 : 0 ≤ (1 - p) ^ j := pow_nonneg hq0.le j
    have hqj1 : (1 - p) ^ j < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hj1)
    have hqj_abs : |(1 - p) ^ j| < 1 := by rwa [abs_of_nonneg hqj0]
    rw [tsum_mul_left]
    congr 1
    have hsplit : (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * ((1 - p) ^ j) ^ t) =
        fun t : ℕ ↦ 2 * ((t : ℝ) * ((1 - p) ^ j) ^ t) + ((1 - p) ^ j) ^ t := by ext t; ring
    rw [hsplit, Summable.tsum_add ((summable_mul_pow_of_abs_lt_one hqj_abs).mul_left 2)
      (summable_geometric_of_lt_one hqj0 hqj1), tsum_mul_left,
      tsum_mul_pow_of_abs_lt_one hqj_abs, tsum_geometric_of_lt_one hqj0 hqj1]
    have hden : 1 - (1 - p) ^ j ≠ 0 := by linarith
    field_simp [hden]
    ring
  · exact fun j hj ↦ (hsum_inner j hj).mul_left _

/-- Exponential generating function identity for `nonRecSecondMomentFormula` when $0 < p < 1$:
$G(z) = \sum_{t=0}^\infty (2 t + 1) (e^z - e^{(1 - (1 - p)^t) z})$. -/
theorem egf_nonRecSecondMomentFormula {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : ℝ) :
    egf (fun n ↦ nonRecSecondMomentFormula n p) z =
      ∑' t : ℕ, (2 * (t : ℝ) + 1) * (Real.exp z - Real.exp ((1 - (1 - p) ^ t) * z)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hq_abs : |1 - p| < 1 := by rwa [abs_of_pos hq0]
  have hh : Summable (fun t : ℕ ↦ (2 * (t : ℝ) + 1) * (1 - p) ^ t) :=
    (((summable_mul_pow_of_abs_lt_one hq_abs).mul_left 2).add
      (summable_geometric_of_lt_one hq0.le hq1)).congr fun t ↦ by ring
  have hfn : (fun n ↦ nonRecSecondMomentFormula n p) =
      fun n ↦ ∑' t : ℕ, (2 * (t : ℝ) + 1) * (1 - (1 - (1 - p) ^ t) ^ n) := by
    ext n; exact nonRecSecondMomentFormula_eq_tsum hp0 hp1 n
  rw [hfn]
  exact egf_tsum_one_sub_pow hq0 hq1 (fun t ↦ by positivity) hh z

/-! ### Algebraic Lower Bounds on Moments and Variance -/

private theorem sum_range_binom_probs_eq (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) =
      1 - (1 - p) ^ n := by
  have h1 : ((1 - p) + p) ^ n = 1 := by rw [show (1 - p) + p = 1 by ring, one_pow]
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
    mul_one, mul_one] at h1
  rw [Finset.sum_congr rfl fun k _ ↦ (by ring :
    (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k = (1 - p) ^ k * p ^ (n - k) * (n.choose k : ℝ))]
  linarith

private theorem sum_Ico_binom_probs_eq (p : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) =
      1 - p ^ n - (1 - p) ^ n := by
  have hset : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hfull := sum_range_binom_probs_eq p n
  rw [hset, Finset.sum_insert (by simp)] at hfull
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, pow_zero, mul_one] at hfull
  linarith

/-- For $0 < p \le 1$ and $n > 0$, the expected value formula satisfies the sharp baseline lower
bound $1 / p \le \mathrm{nonRecExpectedValueFormula}(n, p)$. -/
theorem inv_le_nonRecExpectedValueFormula {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ}
    (hn : 0 < n) : 1 / p ≤ nonRecExpectedValueFormula n p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hden : 0 < 1 - (1 - p) ^ n := one_sub_one_sub_pow_pos hp0 hp1 hn
    rw [nonRecExpectedValueFormula_recurrence_range hp0 hp1 hn, le_div_iff₀ hden]
    have hset : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp), nonRecExpectedValueFormula_zero, mul_zero, zero_add]
    have hq0 : 0 ≤ 1 - p := by linarith
    have hle_sum :
        (1 / p) * (∑ k ∈ Finset.Ico 1 n, (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) ≤
          ∑ k ∈ Finset.Ico 1 n,
            (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * nonRecExpectedValueFormula k p := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hw : 0 ≤ (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k := by positivity
      calc
        1 / p * ((n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k) =
            (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * (1 / p) := by ring
        _ ≤ (n.choose k : ℝ) * p ^ (n - k) * (1 - p) ^ k * nonRecExpectedValueFormula k p :=
          mul_le_mul_of_nonneg_left (ih k hk.2 hk.1) hw
    rw [sum_Ico_binom_probs_eq p hn] at hle_sum
    have hp_div : p ^ n / p ≤ 1 :=
      (div_le_one hp0).mpr (pow_le_of_le_one hp0.le hp1 (Nat.pos_iff_ne_zero.mp hn))
    have hident : 1 / p * (1 - p ^ n - (1 - p) ^ n) =
        1 / p * (1 - (1 - p) ^ n) - p ^ n / p := by ring
    linarith

/-- For $0 < p \le 1$ and $n > 0$, the variance formula satisfies the sharp baseline lower bound
$(1 - p) / p^2 \le \mathrm{nonRecVarianceFormula}(n, p)$. -/
theorem one_sub_div_sq_le_nonRecVarianceFormula {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ}
    (hn : 0 < n) : (1 - p) / p ^ 2 ≤ nonRecVarianceFormula n p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · simp
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_trichotomy n 1 with hlt | rfl | hn2
      · omega
      · rw [nonRecVarianceFormula_one hp0]
      · let q : ℝ := 1 - p
        have hq0 : 0 < q := by dsimp [q]; linarith
        have hq1 : q < 1 := by dsimp [q]; linarith
        let D : ℝ := 1 - q ^ n
        have hD : 0 < D := one_sub_one_sub_pow_pos hp0 hp1 hn
        let w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * p ^ (n - k) * q ^ k / D
        have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
        have hw_sum_range : (∑ k ∈ Finset.range n, w k) = 1 := by
          dsimp [w]
          rw [← finset_sum_div, sum_range_binom_probs_eq p n]
          exact div_self hD.ne'
        let I : Finset ℕ := Finset.Ico 1 n
        have hset : Finset.range n = insert 0 I := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico, I]; omega
        have hw_sum_I : (∑ k ∈ I, w k) = 1 - w 0 := by
          rw [hset, Finset.sum_insert (by simp [I])] at hw_sum_range; linarith
        let M₁ : ℝ := ∑ k ∈ Finset.range n, w k * nonRecExpectedValueFormula k p
        let V₁ : ℝ := ∑ k ∈ Finset.range n, w k * nonRecVarianceFormula k p
        let S₂ : ℝ := ∑ k ∈ Finset.range n, w k * (nonRecExpectedValueFormula k p) ^ 2
        have hxn : nonRecExpectedValueFormula n p = 1 / D + M₁ := by
          rw [nonRecExpectedValueFormula_recurrence_range hp0 hp1 hn]
          dsimp [M₁, w, D, q]
          rw [add_div, finset_sum_div]
          congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hyn : nonRecSecondMomentFormula n p =
            V₁ + S₂ + (-1 + 2 * nonRecExpectedValueFormula n p) / D := by
          rw [nonRecSecondMomentFormula_recurrence_range hp0 hp1 hn]
          have hVS : V₁ + S₂ =
              (∑ k ∈ Finset.range n,
                (n.choose k : ℝ) * p ^ (n - k) * q ^ k * nonRecSecondMomentFormula k p) / D := by
            dsimp [V₁, S₂, w, nonRecVarianceFormula]
            rw [← Finset.sum_add_distrib, finset_sum_div]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          dsimp [D, q] at hVS ⊢
          rw [hVS]; ring
        have hvar_decomp : nonRecVarianceFormula n p = q ^ n / D ^ 2 + V₁ + (S₂ - M₁ ^ 2) := by
          rw [nonRecVarianceFormula_def, hyn, hxn]
          have h1D : 1 - D = q ^ n := by dsimp [D]; ring
          field_simp [hD.ne']
          linarith
        have hM₁_I : M₁ = ∑ k ∈ I, w k * nonRecExpectedValueFormula k p := by
          dsimp [M₁]
          rw [hset, Finset.sum_insert (by simp [I]), nonRecExpectedValueFormula_zero, mul_zero,
            zero_add]
        have hS₂_I : S₂ = ∑ k ∈ I, w k * (nonRecExpectedValueFormula k p) ^ 2 := by
          dsimp [S₂]
          rw [hset, Finset.sum_insert (by simp [I]), nonRecExpectedValueFormula_zero]; ring
        have hV₁_I : V₁ = ∑ k ∈ I, w k * nonRecVarianceFormula k p := by
          dsimp [V₁]
          rw [hset, Finset.sum_insert (by simp [I]), nonRecVarianceFormula_zero, mul_zero,
            zero_add]
        have hcs : M₁ ^ 2 ≤ (1 - w 0) * S₂ := by
          have hstep := Finset.sum_mul_sq_le_sq_mul_sq I (fun k ↦ Real.sqrt (w k))
            (fun k ↦ Real.sqrt (w k) * nonRecExpectedValueFormula k p)
          have hLHS :
              (∑ k ∈ I, Real.sqrt (w k) * (Real.sqrt (w k) * nonRecExpectedValueFormula k p)) =
                M₁ := by
            rw [hM₁_I]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg k)]
          have hRHS1 : (∑ k ∈ I, Real.sqrt (w k) ^ 2) = 1 - w 0 := by
            rw [← hw_sum_I]; exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hw_nonneg k)
          have hRHS2 :
              (∑ k ∈ I, (Real.sqrt (w k) * nonRecExpectedValueFormula k p) ^ 2) = S₂ := by
            rw [hS₂_I]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nonneg k)]
          rwa [hLHS, hRHS1, hRHS2] at hstep
        have hS₂_ge : (1 - w 0) / p ^ 2 ≤ S₂ := by
          rw [hS₂_I, ← hw_sum_I, finset_sum_div]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hsq : (1 / p) ^ 2 ≤ (nonRecExpectedValueFormula k p) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (inv_le_nonRecExpectedValueFormula hp0 hp1 hk.1) 2
          calc
            w k / p ^ 2 = w k * (1 / p) ^ 2 := by ring
            _ ≤ w k * (nonRecExpectedValueFormula k p) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (hw_nonneg k)
        have hdiff_ge : w 0 * (1 - w 0) / p ^ 2 ≤ S₂ - M₁ ^ 2 := by
          have h1 : w 0 * S₂ ≤ S₂ - M₁ ^ 2 := by linarith
          have h2 : w 0 * ((1 - w 0) / p ^ 2) ≤ w 0 * S₂ :=
            mul_le_mul_of_nonneg_left hS₂_ge (hw_nonneg 0)
          have h3 : w 0 * ((1 - w 0) / p ^ 2) = w 0 * (1 - w 0) / p ^ 2 := by ring
          linarith
        have hV₁_ge : (1 - w 0) * q / p ^ 2 ≤ V₁ := by
          rw [hV₁_I, ← hw_sum_I, Finset.sum_mul, finset_sum_div]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          calc
            w k * q / p ^ 2 = w k * (q / p ^ 2) := by ring
            _ ≤ w k * nonRecVarianceFormula k p :=
              mul_le_mul_of_nonneg_left (ih k hk.2 hk.1) (hw_nonneg k)
        have hw0_le_p : w 0 ≤ p := by
          have hw0_eq : w 0 = p ^ n / D := by dsimp [w]; simp
          rw [hw0_eq, div_le_iff₀ hD]
          have hp_n2 : p ^ n ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 hn2
          have hq_n2 : q ^ n ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1.le hn2
          have hD2 : 1 - q ^ 2 ≤ D := by dsimp [D]; linarith
          have hp2_le : p ^ 2 ≤ p * (1 - q ^ 2) := by
            have : p * (1 - q ^ 2) - p ^ 2 = p ^ 2 * q := by dsimp [q]; ring
            have : 0 ≤ p ^ 2 * q := by positivity
            linarith
          have hpD : p * (1 - q ^ 2) ≤ p * D := mul_le_mul_of_nonneg_left hD2 hp0.le
          linarith
        have hqn_nonneg : 0 ≤ q ^ n / D ^ 2 := by positivity
        have hcomb : (1 - p) / p ^ 2 + w 0 * (p - w 0) / p ^ 2 =
            (1 - w 0) * q / p ^ 2 + w 0 * (1 - w 0) / p ^ 2 := by dsimp [q]; ring
        have hrem_nonneg : 0 ≤ w 0 * (p - w 0) / p ^ 2 := by
          have hp_sub : 0 ≤ p - w 0 := by linarith
          positivity
        linarith

/-- For $0 < p \le 1$ and $n > 0$, the second moment formula satisfies the sharp baseline lower
bound $(2 - p) / p^2 \le \mathrm{nonRecSecondMomentFormula}(n, p)$. -/
theorem two_sub_div_sq_le_nonRecSecondMomentFormula {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 0 < n) : (2 - p) / p ^ 2 ≤ nonRecSecondMomentFormula n p := by
  have hvar := one_sub_div_sq_le_nonRecVarianceFormula hp0 hp1 hn
  have hev_sq : (1 / p) ^ 2 ≤ (nonRecExpectedValueFormula n p) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_le_nonRecExpectedValueFormula hp0 hp1 hn) 2
  rw [nonRecVarianceFormula_def] at hvar
  have hsum : (2 - p) / p ^ 2 = (1 - p) / p ^ 2 + (1 / p) ^ 2 := by
    field_simp [hp0.ne']
    ring
  linarith

end Papers.arxiv_2512_12262
