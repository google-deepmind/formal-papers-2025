module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maroussia Slavtchova-Bojkova, Penka
   Mayster, "Transformation of the discrete stable process via branching reproduction
   environment", arXiv:2503.23180, https://arxiv.org/abs/2503.23180. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Measurability

/-!
# Components of the Discrete-Stable Immigration and Infinite-Variance Branching Model

This module formalizes under standard Lean axioms the probabilistic and analytic building blocks
of Maroussia Slavtchova-Bojkova and Penka Mayster, *"Transformation of the discrete stable process
via branching reproduction environment"*, `arXiv:2503.23180v1`:

1. **Parameters and auxiliary functions**: branching scale $A = \frac{1 + \beta}{K \beta}$
   (`branchingScale`), auxiliary function $B(t, s) = 1 + \frac{t (1 - s)^\beta}{A}$
   (`branchingAux`), and rate ratio $\delta = \frac{\gamma}{\beta}$ (`rateRatio`).
2. **Decreasing and increasing factorials**: Pochhammer evaluations $[a]_{k\downarrow}$
   (`descFactorial`) and $[a]_{k\uparrow}$ (`ascFactorial`), generalized binomial/multichoose
   quotients, and $[1 - \delta]_{j\downarrow} = (1 - \delta)[-\delta]_{(j-1)\downarrow} =
   -(\delta - 1)(-1)^{j-1}[\delta]_{(j-1)\uparrow}$.
3. **Sibuya distribution $\Pi(\gamma)$ and PGF $g(s)$**: `sibuyaMass`, `sibuyaPMF`, `sibuyaLaw`,
   and `sibuyaPGF` for $0 < \gamma \le 1$, proving $G_{\Pi(\gamma)}(s) = 1 - (1 - s)^\gamma$ on
   $[-1, 1]$, series expansions, $\gamma = 1$ Dirac collapse, and infinite mean for
   $0 < \gamma < 1$.
4. **Discrete-stable compound Poisson immigration $S(t)$ and $G(t, s)$**: `immInfGen`,
   `discreteStablePGF`, `discreteStableLaw`, exact $s$-derivative
   $\partial_s G(t, s) = e^{-\theta t(1-s)^\gamma}\frac{\theta \gamma t}{(1-s)^{1-\gamma}}$,
   missing-$\gamma$-factor counterexample, $s \to 1^-$ blowup, and infinite first moment.
5. **Infinite-variance critical MBP and integral representation $\Phi(t, s)$**: `offspringPGF`,
   `offspringMass`, `offspringPMF`, `offspringLaw` (critical with infinite second moment for
   $0 < \beta < 1$), `branchingInfGen`, explicit solution `mbpPGF` with backward/forward Kolmogorov
   equations and second-derivative blowup, genuine single-ancestor law `mbpPMF`/`mbpLaw` with
   parameter measurability and Chapman–Kolmogorov semigroup law, and `transformedPGF`.

## Main declarations

- `Papers.«arxiv-2503.23180».branchingScale`, `Papers.«arxiv-2503.23180».branchingAux`,
  `Papers.«arxiv-2503.23180».rateRatio`, `Papers.«arxiv-2503.23180».descFactorial`,
  `Papers.«arxiv-2503.23180».ascFactorial`,
  `Papers.«arxiv-2503.23180».descFactorial_one_sub_eq_mul`,
  `Papers.«arxiv-2503.23180».descFactorial_one_sub_eq_ascFactorial`
- `Papers.«arxiv-2503.23180».sibuyaMass`, `Papers.«arxiv-2503.23180».sibuyaPMF`,
  `Papers.«arxiv-2503.23180».sibuyaLaw`, `Papers.«arxiv-2503.23180».sibuyaPGF`,
  `Papers.«arxiv-2503.23180».pgf_sibuyaLaw`,
  `Papers.«arxiv-2503.23180».not_integrable_natCast_sibuyaLaw`
- `Papers.«arxiv-2503.23180».immInfGen`, `Papers.«arxiv-2503.23180».discreteStablePGF`,
  `Papers.«arxiv-2503.23180».discreteStableLaw`, `Papers.«arxiv-2503.23180».pgf_discreteStableLaw`,
  `Papers.«arxiv-2503.23180».hasDerivAt_discreteStablePGF`,
  `Papers.«arxiv-2503.23180».deriv_discreteStablePGF_ne_unscaled`,
  `Papers.«arxiv-2503.23180».deriv_discreteStablePGF_counterexample`
- `Papers.«arxiv-2503.23180».offspringPGF`, `Papers.«arxiv-2503.23180».offspringMass`,
  `Papers.«arxiv-2503.23180».offspringPMF`, `Papers.«arxiv-2503.23180».offspringLaw`,
  `Papers.«arxiv-2503.23180».isCriticalOffspring_offspringLaw`,
  `Papers.«arxiv-2503.23180».not_integrable_sq_offspringLaw`,
  `Papers.«arxiv-2503.23180».branchingInfGen`, `Papers.«arxiv-2503.23180».mbpPGF`,
  `Papers.«arxiv-2503.23180».mbpPMF`, `Papers.«arxiv-2503.23180».mbpLaw`,
  `Papers.«arxiv-2503.23180».pgf_mbpLaw`, `Papers.«arxiv-2503.23180».mbpLaw_add_time`,
  `Papers.«arxiv-2503.23180».transformedPGF`

## Source correspondence

- `main.tex`, Section 1.1–1.2 (lines 75–137) and Section 2
  (lines 158–174): Eq. (1)–(5) and Eq. (8).

## Formalization notes

- In `arXiv:2503.23180v1`, Section 1.2, p. 3 (line 119), $G'_s(t, s)$ omits the chain-rule factor
  $\gamma$; see `hasDerivAt_discreteStablePGF` and `deriv_discreteStablePGF_counterexample`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped ENNReal NNReal Topology intervalIntegral

namespace Papers.arxiv_2503_23180

/-! ### 1. Model parameters and auxiliary functions -/

section Parameters

/-- The branching time-scale parameter $A = \frac{1 + \beta}{K \beta}$. -/
def branchingScale (β K : ℝ) : ℝ := (1 + β) / (K * β)

/-- Definitional unfolding of `branchingScale`. -/
theorem branchingScale_def (β K : ℝ) : branchingScale β K = (1 + β) / (K * β) := (rfl)

/-- Positivity of `branchingScale` when $\beta > 0$ and $K > 0$. -/
theorem branchingScale_pos {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) : 0 < branchingScale β K := by
  rw [branchingScale_def]; positivity

/-- Non-vanishing of `branchingScale` when $\beta > 0$ and $K > 0$. -/
theorem branchingScale_ne_zero {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) : branchingScale β K ≠ 0 :=
  (branchingScale_pos hβ hK).ne'

/-- Product identity $A \beta = \frac{1 + \beta}{K}$ for $K \ne 0$ and $\beta \ne 0$. -/
theorem branchingScale_mul_beta {β K : ℝ} (hK : K ≠ 0) (hβ : β ≠ 0) :
    branchingScale β K * β = (1 + β) / K := by
  rw [branchingScale_def]; field_simp [hK, hβ]

/-- Reciprocal identity $\frac{1}{A \beta} = \frac{K}{1 + \beta}$ when $1 + \beta \ne 0$,
$K \ne 0$, and $\beta \ne 0$. -/
theorem inv_branchingScale_mul_beta {β K : ℝ} (h1β : 1 + β ≠ 0) (hK : K ≠ 0) (hβ : β ≠ 0) :
    1 / (branchingScale β K * β) = K / (1 + β) := by
  rw [branchingScale_mul_beta hK hβ]; field_simp [h1β, hK]

/-- The branching auxiliary function $B(t, s) = 1 + \frac{t (1 - s)^\beta}{A}$. -/
def branchingAux (β K t s : ℝ) : ℝ := 1 + t * (1 - s) ^ β / branchingScale β K

/-- Definitional unfolding of `branchingAux`. -/
theorem branchingAux_def (β K t s : ℝ) :
    branchingAux β K t s = 1 + t * (1 - s) ^ β / branchingScale β K := (rfl)

/-- At $t = 0$, the auxiliary function $B(0, s)$ equals $1$. -/
@[simp, grind =]
theorem branchingAux_zero_time (β K s : ℝ) : branchingAux β K 0 s = 1 := by simp [branchingAux_def]

/-- At $s = 0$, $B(t, 0) = 1 + \frac{t}{A}$. -/
@[simp, grind =]
theorem branchingAux_zero_right (β K t : ℝ) :
    branchingAux β K t 0 = 1 + t / branchingScale β K := by simp [branchingAux_def]

/-- At $s = 1$, $B(t, 1) = 1$ whenever $\beta > 0$. -/
@[simp, grind =]
theorem branchingAux_one_right {β K t : ℝ} (hβ : 0 < β) : branchingAux β K t 1 = 1 := by
  simp [branchingAux_def, Real.zero_rpow hβ.ne']

/-- Lower bound $1 \le B(t, s)$ for $\beta > 0$, $K > 0$, $t \ge 0$, and $s \le 1$. -/
theorem one_le_branchingAux {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1) :
    1 ≤ branchingAux β K t s := by
  rw [branchingAux_def]
  have hterm : 0 ≤ t * (1 - s) ^ β / branchingScale β K :=
    div_nonneg (mul_nonneg ht (Real.rpow_nonneg (sub_nonneg.mpr hs) β))
      (branchingScale_pos hβ hK).le
  linarith

/-- Strict lower bound $1 < B(t, s)$ for $\beta > 0$, $K > 0$, $t > 0$, and $s < 1$. -/
theorem one_lt_branchingAux {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 < t) (hs : s < 1) :
    1 < branchingAux β K t s := by
  rw [branchingAux_def]
  have hterm : 0 < t * (1 - s) ^ β / branchingScale β K :=
    div_pos (mul_pos ht (Real.rpow_pos_of_pos (sub_pos.mpr hs) β)) (branchingScale_pos hβ hK)
  linarith

/-- Strict positivity $0 < B(t, s)$ for $\beta > 0$, $K > 0$, $t \ge 0$, and $s \le 1$. -/
theorem branchingAux_pos {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1) :
    0 < branchingAux β K t s := lt_of_lt_of_le zero_lt_one (one_le_branchingAux hβ hK ht hs)

/-- Time derivative of $u \mapsto B(u, s)$: $\partial_t B(t, s) = \frac{(1 - s)^\beta}{A}$. -/
theorem hasDerivAt_time_branchingAux (β K t s : ℝ) :
    HasDerivAt (fun u ↦ branchingAux β K u s) ((1 - s) ^ β / branchingScale β K) t := by
  have hlin : (fun u ↦ branchingAux β K u s) =
      fun u ↦ 1 + u * ((1 - s) ^ β / branchingScale β K) := funext fun u ↦ by
    rw [branchingAux_def, mul_div_assoc]
  rw [hlin]
  simpa using ((hasDerivAt_id t).mul_const ((1 - s) ^ β / branchingScale β K)).const_add 1

/-- Space derivative of $x \mapsto B(t, x)$ for $s < 1$:
$\partial_s B(t, s) = -\frac{t \beta (1 - s)^{\beta - 1}}{A}$. -/
theorem hasDerivAt_space_branchingAux {β K t s : ℝ} (hs : s < 1) :
    HasDerivAt (branchingAux β K t) (-t * β * (1 - s) ^ (β - 1) / branchingScale β K) s := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have hrpow := hsub.rpow_const (p := β) (Or.inl (sub_pos.mpr hs).ne')
  exact (((hrpow.const_mul t).div_const (branchingScale β K)).const_add (1 : ℝ)).congr_deriv
    (by ring)

/-- The immigration-to-branching exponent ratio $\delta = \frac{\gamma}{\beta}$. -/
def rateRatio (γ β : ℝ) : ℝ := γ / β

/-- Definitional unfolding of `rateRatio`. -/
theorem rateRatio_def (γ β : ℝ) : rateRatio γ β = γ / β := (rfl)

/-- Positivity of `rateRatio` when $\gamma > 0$ and $\beta > 0$. -/
theorem rateRatio_pos {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) : 0 < rateRatio γ β := div_pos hγ hβ

/-- Product identity $\delta \beta = \gamma$ for $\beta \ne 0$. -/
theorem rateRatio_mul_beta {γ β : ℝ} (hβ : β ≠ 0) : rateRatio γ β * β = γ := div_mul_cancel₀ γ hβ

/-- For $\beta > 0$, $\delta = 1$ if and only if $\gamma = \beta$. -/
theorem rateRatio_eq_one_iff {γ β : ℝ} (hβ : 0 < β) : rateRatio γ β = 1 ↔ γ = β :=
  div_eq_one_iff_eq hβ.ne'

/-- For $\beta > 0$, $\delta < 1$ if and only if $\gamma < \beta$. -/
theorem rateRatio_lt_one_iff {γ β : ℝ} (hβ : 0 < β) : rateRatio γ β < 1 ↔ γ < β := div_lt_one hβ

/-- For $\beta > 0$, $1 < \delta$ if and only if $\beta < \gamma$. -/
theorem one_lt_rateRatio_iff {γ β : ℝ} (hβ : 0 < β) : 1 < rateRatio γ β ↔ β < γ := one_lt_div hβ

/-- When $\beta > 0$ and $\beta \ne \gamma$, $1 - \delta \ne 0$. -/
theorem one_sub_rateRatio_ne_zero {γ β : ℝ} (hβ : 0 < β) (hne : β ≠ γ) :
    1 - rateRatio γ β ≠ 0 := by
  rw [sub_ne_zero, ne_comm, Ne, rateRatio_eq_one_iff hβ]; exact hne.symm

end Parameters

/-! ### 2. Decreasing and increasing factorials -/

section Factorials

/-- The real decreasing (falling) factorial $[a]_{k\downarrow} = a (a - 1) \cdots (a - k + 1)$. -/
def descFactorial (a : ℝ) (k : ℕ) : ℝ := (descPochhammer ℝ k).eval a

/-- The real increasing (rising) factorial $[a]_{k\uparrow} = a (a + 1) \cdots (a + k - 1)$. -/
def ascFactorial (a : ℝ) (k : ℕ) : ℝ := (ascPochhammer ℝ k).eval a

/-- Definitional unfolding of `descFactorial`. -/
theorem descFactorial_def (a : ℝ) (k : ℕ) : descFactorial a k = (descPochhammer ℝ k).eval a := (rfl)

/-- Definitional unfolding of `ascFactorial`. -/
theorem ascFactorial_def (a : ℝ) (k : ℕ) : ascFactorial a k = (ascPochhammer ℝ k).eval a := (rfl)

/-- Zeroth decreasing factorial $[a]_{0\downarrow} = 1$. -/
@[simp, grind =]
theorem descFactorial_zero (a : ℝ) : descFactorial a 0 = 1 := by simp [descFactorial_def]

/-- First decreasing factorial $[a]_{1\downarrow} = a$. -/
@[grind =]
theorem descFactorial_one (a : ℝ) : descFactorial a 1 = a := by simp [descFactorial_def]

/-- Right step recursion $[a]_{(k+1)\downarrow} = [a]_{k\downarrow} (a - k)$. -/
@[simp, grind =]
theorem descFactorial_succ (a : ℝ) (k : ℕ) :
    descFactorial a (k + 1) = descFactorial a k * (a - k) := descPochhammer_succ_eval k a

/-- Left step recursion $[a]_{(k+1)\downarrow} = a [a - 1]_{k\downarrow}$. -/
theorem descFactorial_succ_left (a : ℝ) (k : ℕ) :
    descFactorial a (k + 1) = a * descFactorial (a - 1) k := by
  rw [descFactorial_def, descFactorial_def, descPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one]

/-- Zeroth increasing factorial $[a]_{0\uparrow} = 1$. -/
@[simp, grind =]
theorem ascFactorial_zero (a : ℝ) : ascFactorial a 0 = 1 := by simp [ascFactorial_def]

/-- First increasing factorial $[a]_{1\uparrow} = a$. -/
@[grind =]
theorem ascFactorial_one (a : ℝ) : ascFactorial a 1 = a := by simp [ascFactorial_def]

/-- Right step recursion $[a]_{(k+1)\uparrow} = [a]_{k\uparrow} (a + k)$. -/
@[simp, grind =]
theorem ascFactorial_succ (a : ℝ) (k : ℕ) :
    ascFactorial a (k + 1) = ascFactorial a k * (a + k) := ascPochhammer_succ_eval k a

/-- Left step recursion $[a]_{(k+1)\uparrow} = a [a + 1]_{k\uparrow}$. -/
theorem ascFactorial_succ_left (a : ℝ) (k : ℕ) :
    ascFactorial a (k + 1) = a * ascFactorial (a + 1) k := by
  rw [ascFactorial_def, ascFactorial_def, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]

/-- Product representation $[a]_{k\downarrow} = \prod_{j=0}^{k-1} (a - j)$. -/
theorem descFactorial_eq_prod_range (a : ℝ) (k : ℕ) :
    descFactorial a k = ∏ j ∈ Finset.range k, (a - j) :=
  descPochhammer_eval_eq_prod_range k a

/-- Product representation $[a]_{k\uparrow} = \prod_{j=0}^{k-1} (a + j)$. -/
theorem ascFactorial_eq_prod_range (a : ℝ) (k : ℕ) :
    ascFactorial a k = ∏ j ∈ Finset.range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascFactorial_succ, ih, Finset.prod_range_succ]

/-- Positivity of the increasing factorial $[a]_{k\uparrow} > 0$ for $a > 0$. -/
theorem ascFactorial_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < ascFactorial a k :=
  ascPochhammer_pos k a ha

/-- Nonnegativity of the increasing factorial $[a]_{k\uparrow} \ge 0$ for $a \ge 0$. -/
theorem ascFactorial_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ ascFactorial a k := by
  rw [ascFactorial_eq_prod_range]
  exact Finset.prod_nonneg fun j _ ↦ add_nonneg ha (Nat.cast_nonneg j)

/-- Generalized binomial quotient identity $\frac{[a]_{k\downarrow}}{k!} = \binom{a}{k}$. -/
theorem descFactorial_div_factorial_eq_choose (a : ℝ) (k : ℕ) :
    descFactorial a k / (k.factorial : ℝ) = Ring.choose a k := by
  have h : descFactorial a k = (k.factorial : ℝ) * Ring.choose a k := by
    rw [descFactorial_def, descPochhammer_eval_eq_ascPochhammer,
      ← Polynomial.ascPochhammer_smeval_eq_eval,
      ← Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  rw [h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- Generalized multichoose quotient identity
$\frac{[a]_{k\uparrow}}{k!} = \mathrm{multichoose}(a, k)$. -/
theorem ascFactorial_div_factorial_eq_multichoose (a : ℝ) (k : ℕ) :
    ascFactorial a k / (k.factorial : ℝ) = Ring.multichoose a k := by
  have h : ascFactorial a k = (k.factorial : ℝ) * Ring.multichoose a k := by
    rw [ascFactorial_def, ← Polynomial.ascPochhammer_smeval_eq_eval,
      ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]
  rw [h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- Sign-reflection identity $[-a]_{k\downarrow} = (-1)^k [a]_{k\uparrow}$. -/
theorem descFactorial_neg_eq (a : ℝ) (k : ℕ) :
    descFactorial (-a) k = (-1) ^ k * ascFactorial a k := by
  have h := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-a) k
  rw [neg_neg, ← ascFactorial_def, ← descFactorial_def] at h
  calc
    descFactorial (-a) k = (-1) ^ k * ((-1) ^ k * descFactorial (-a) k) := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    _ = (-1) ^ k * ascFactorial a k := by rw [h]

/-- Alternating decreasing factorial identity
$(-1)^k [a]_{(k+1)\downarrow} = a [1 - a]_{k\uparrow}$. -/
theorem neg_one_pow_mul_descFactorial_succ (a : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * descFactorial a (k + 1) = a * ascFactorial (1 - a) k := by
  rw [descFactorial_succ_left, show a - 1 = -(1 - a) by ring, descFactorial_neg_eq]
  calc
    (-1 : ℝ) ^ k * (a * ((-1) ^ k * ascFactorial (1 - a) k)) =
        ((-1 : ℝ) ^ k * (-1) ^ k) * (a * ascFactorial (1 - a) k) := by ring
    _ = a * ascFactorial (1 - a) k := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Shifted decreasing factorial identity for $j \ge 1$:
$[1 - \delta]_{j\downarrow} = (1 - \delta) [-\delta]_{(j-1)\downarrow}$. -/
theorem descFactorial_one_sub_eq_mul {δ : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    descFactorial (1 - δ) j = (1 - δ) * descFactorial (-δ) (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel, descFactorial_succ_left, show 1 - δ - 1 = -δ by ring]

/-- Relation between decreasing and increasing factorials for $j \ge 1$:
$[1 - \delta]_{j\downarrow} = -(\delta - 1) (-1)^{j-1} [\delta]_{(j-1)\uparrow}$. -/
theorem descFactorial_one_sub_eq_ascFactorial {δ : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    descFactorial (1 - δ) j = -(δ - 1) * (-1) ^ (j - 1) * ascFactorial δ (j - 1) := by
  rw [descFactorial_one_sub_eq_mul hj, descFactorial_neg_eq]; ring

end Factorials

section PrivateHelpers

private theorem hasSum_neg_one_pow_mul_choose_mul_pow (a : ℝ) {s : ℝ} (hs : |s| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose a k * s ^ k) ((1 - s) ^ a) := by
  have hmem : -s ∈ Metric.eball (0 : ℝ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
      Real.norm_eq_abs, abs_neg]
  have hraw := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  rw [zero_add, ← sub_eq_add_neg] at hraw
  refine hraw.congr_fun fun k ↦ ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, neg_eq_neg_one_mul,
    mul_pow]; ring

private theorem hasSum_one_and_Icc_of_hasSum_Ioo {p : ℕ → ℝ} {g : ℝ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∀ s, |s| < 1 → HasSum (fun k ↦ p k * s ^ k) (g s))
    (hcont : ContinuousOn g (Icc (-1) 1)) (hg1 : g 1 = 1) :
    HasSum p 1 ∧ ∀ s ∈ Icc (-1) 1, HasSum (fun k ↦ p k * s ^ k) (g s) := by
  let seq : ℕ → ℝ := fun m ↦ 1 - 1 / (((m + 1 : ℕ) : ℝ) + 1)
  have hseq_pos : ∀ m, 0 < seq m := fun m ↦ by
    dsimp [seq]
    have hlt : 1 / (((m + 1 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    linarith
  have hseq_lt : ∀ m, seq m < 1 := fun m ↦ by
    dsimp [seq]; have : 0 < 1 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [seq] using tendsto_const_nhds.sub hinv
  have hseq_tendsto_g : Tendsto (fun m ↦ g (seq m)) atTop (𝓝 1) := by
    rw [← hg1]
    exact (hcont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
        (Eventually.of_forall fun m ↦ ⟨by linarith [hseq_pos m], (hseq_lt m).le⟩))
  have htend_finset : ∀ n : ℕ, Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range n, p k * (seq m) ^ k)
      atTop (𝓝 (∑ k ∈ Finset.range n, p k)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]; simpa using ih.add ((hseq_tendsto.pow n).const_mul (p n))
  have hpartial_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, p k ≤ 1 := fun n ↦
    le_of_tendsto_of_tendsto (htend_finset n) hseq_tendsto_g (Eventually.of_forall fun m ↦
      sum_le_hasSum (Finset.range n)
        (fun k _ ↦ mul_nonneg (hp k) (pow_nonneg (hseq_pos m).le k))
        (hsum (seq m) (abs_lt.mpr ⟨by linarith [hseq_pos m], hseq_lt m⟩)))
  have hsummable : Summable p := summable_of_sum_range_le hp hpartial_le
  have hbd : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, ‖p k * s ^ k‖ ≤ p k := fun k s hs ↦ by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp k), norm_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (hp k) (pow_le_one₀ (abs_nonneg s) (abs_le.mpr hs))
  have hcont_tsum : ContinuousOn (fun s : ℝ ↦ ∑' k : ℕ, p k * s ^ k) (Icc (-1) 1) :=
    continuousOn_tsum (fun _ ↦ by fun_prop) hsummable hbd
  have heq_Icc : EqOn (fun s : ℝ ↦ ∑' k : ℕ, p k * s ^ k) g (Icc (-1) 1) :=
    (EqOn.of_subset_closure (fun s hs ↦ (hsum s (abs_lt.mpr hs)).tsum_eq) hcont_tsum hcont
      Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]))
  have hon_Icc : ∀ s ∈ Icc (-1 : ℝ) 1, HasSum (fun k ↦ p k * s ^ k) (g s) := fun s hs ↦ by
    rw [← heq_Icc hs]; exact (Summable.of_norm_bounded hsummable fun k ↦ hbd k s hs).hasSum
  exact ⟨by simpa [hg1] using hon_Icc 1 ⟨by norm_num, le_rfl⟩, hon_Icc⟩

private def pmfOfRealMass (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (p k), by
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hp hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]⟩

private theorem integrable_of_summable_measureReal_mul_norm {μ : Measure ℕ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ μ.real {k} * ‖f k‖)) : Integrable f μ := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hterm : (fun k : ℕ ↦ ‖f k‖ₑ * μ {k}) =
      fun k : ℕ ↦ ENNReal.ofReal (μ.real {k} * ‖f k‖) := funext fun k ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ {k}), mul_comm]
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private theorem tendsto_one_sub_rpow_nhdsLT_one {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ (1 - s) ^ a) (𝓝[<] 1) (𝓝 0) := by
  have hcont : Continuous (fun s : ℝ ↦ (1 - s) ^ a) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr ha.le
  have hlim := hcont.tendsto 1; rw [sub_self, Real.zero_rpow ha.ne'] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private theorem tendsto_const_div_one_sub_rpow_nhdsLT_one {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ c / (1 - s) ^ a) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    simpa using (continuous_sub_left (1 : ℝ)).continuousWithinAt.tendsto_nhdsWithin
      (s := Iio 1) (t := Ioi 0) (x := 1) fun x hx ↦ sub_pos.mpr hx
  have htop : Tendsto (fun x : ℝ ↦ 1 / (1 - x) ^ a) (𝓝[<] 1) atTop := by
    refine ((tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr ha)).comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp [Real.rpow_neg (sub_nonneg.mpr hx.le)]
  simpa [div_eq_mul_inv] using htop.const_mul_atTop hc

end PrivateHelpers

/-! ### 3. Sibuya distribution $\Pi(\gamma)$ and generating function $g(s)$ -/

section Sibuya

/-- The Sibuya probability mass sequence $\Pi_\gamma(k)$ on $\mathbb{N}$: $\Pi_\gamma(0) = 0$ and
$\Pi_\gamma(k) = (-1)^{k-1} \frac{[\gamma]_{k\downarrow}}{k!}$ for $k \ge 1$. -/
def sibuyaMass (γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (-1 : ℝ) ^ k * descFactorial γ (k + 1) / ((k + 1).factorial : ℝ)

/-- At $k = 0$, the Sibuya mass vanishes. -/
@[simp, grind =]
theorem sibuyaMass_zero (γ : ℝ) : sibuyaMass γ 0 = 0 := (rfl)

/-- Successor formula for `sibuyaMass`. -/
@[simp, grind =]
theorem sibuyaMass_succ (γ : ℝ) (k : ℕ) :
    sibuyaMass γ (k + 1) =
      (-1 : ℝ) ^ k * descFactorial γ (k + 1) / ((k + 1).factorial : ℝ) := (rfl)

/-- Formula for `sibuyaMass` at positive counts $k > 0$. -/
theorem sibuyaMass_of_pos {γ : ℝ} {k : ℕ} (hk : 0 < k) :
    sibuyaMass γ k = (-1 : ℝ) ^ (k - 1) * descFactorial γ k / (k.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl

/-- Rising-factorial representation $\Pi_\gamma(k + 1) = \frac{\gamma [1 - \gamma]_{k\uparrow}}
{(k + 1)!}$. -/
theorem sibuyaMass_succ_eq_ascFactorial (γ : ℝ) (k : ℕ) :
    sibuyaMass γ (k + 1) = γ * ascFactorial (1 - γ) k / ((k + 1).factorial : ℝ) := by
  rw [sibuyaMass_succ, neg_one_pow_mul_descFactorial_succ]

/-- Nonnegativity of `sibuyaMass` for $0 < \gamma \le 1$. -/
theorem sibuyaMass_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    0 ≤ sibuyaMass γ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sibuyaMass_succ_eq_ascFactorial]
    exact div_nonneg (mul_nonneg hγ0.le (ascFactorial_nonneg (sub_nonneg.mpr hγ1) k))
      (Nat.cast_nonneg _)

/-- Strict positivity of `sibuyaMass` at $k \ge 1$ for $0 < \gamma < 1$. -/
theorem sibuyaMass_pos {γ : ℝ} {k : ℕ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hk : 1 ≤ k) :
    0 < sibuyaMass γ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [sibuyaMass_succ_eq_ascFactorial]
  exact div_pos (mul_pos hγ0 (ascFactorial_pos (sub_pos.mpr hγ1) m))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- The Sibuya generating function $g(s) = 1 - (1 - s)^\gamma$. -/
def sibuyaPGF (γ s : ℝ) : ℝ := 1 - (1 - s) ^ γ

/-- Definitional unfolding of `sibuyaPGF`. -/
theorem sibuyaPGF_def (γ s : ℝ) : sibuyaPGF γ s = 1 - (1 - s) ^ γ := (rfl)

/-- At $s = 0$, $g(0) = 0$. -/
@[simp, grind =]
theorem sibuyaPGF_zero (γ : ℝ) : sibuyaPGF γ 0 = 0 := by simp [sibuyaPGF_def]

/-- At $s = 1$, $g(1) = 1$ whenever $\gamma > 0$. -/
@[simp, grind =]
theorem sibuyaPGF_one {γ : ℝ} (hγ : 0 < γ) : sibuyaPGF γ 1 = 1 := by
  simp [sibuyaPGF_def, Real.zero_rpow hγ.ne']

private theorem hasSum_sibuyaMass_and_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    HasSum (sibuyaMass γ) 1 ∧
      ∀ s ∈ Icc (-1) 1, HasSum (fun k ↦ sibuyaMass γ k * s ^ k) (sibuyaPGF γ s) := by
  refine hasSum_one_and_Icc_of_hasSum_Ioo (sibuyaMass_nonneg hγ0 hγ1) (fun s hs ↦ ?_) ?_
    (sibuyaPGF_one hγ0)
  · rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, sibuyaMass_zero, zero_mul, sub_zero]
    have hbin := (hasSum_nat_add_iff' 1).mpr (hasSum_neg_one_pow_mul_choose_mul_pow γ hs)
    simp only [Finset.sum_range_one, pow_zero, Ring.choose_zero_right, mul_one] at hbin
    have hneg := hbin.neg
    rw [neg_sub, ← sibuyaPGF_def] at hneg
    refine hneg.congr_fun fun k ↦ ?_
    rw [sibuyaMass_succ, ← descFactorial_div_factorial_eq_choose, pow_succ (-1 : ℝ)]; ring
  · exact (continuous_const.sub
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hγ0.le)).continuousOn

/-- Normalization identity $\sum_{k=0}^\infty \Pi_\gamma(k) = 1$ for $0 < \gamma \le 1$. -/
theorem hasSum_sibuyaMass {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : HasSum (sibuyaMass γ) 1 :=
  (hasSum_sibuyaMass_and_Icc hγ0 hγ1).1

/-- The Sibuya probability mass function on $\mathbb{N}$ for $0 < \gamma \le 1$. -/
def sibuyaPMF (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : PMF ℕ :=
  pmfOfRealMass (sibuyaMass γ) (sibuyaMass_nonneg hγ0 hγ1) (hasSum_sibuyaMass hγ0 hγ1)

/-- Evaluation of `sibuyaPMF` at $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem sibuyaPMF_apply (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    sibuyaPMF γ hγ0 hγ1 k = ENNReal.ofReal (sibuyaMass γ k) := (rfl)

/-- The Sibuya probability measure $\Pi(\gamma)$ on $\mathbb{N}$ for $0 < \gamma \le 1$. -/
def sibuyaLaw (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : Measure ℕ :=
  (sibuyaPMF γ hγ0 hγ1).toMeasure

/-- Definitional unfolding of `sibuyaLaw`. -/
theorem sibuyaLaw_def (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    sibuyaLaw γ hγ0 hγ1 = (sibuyaPMF γ hγ0 hγ1).toMeasure := (rfl)

/-- `sibuyaLaw` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureSibuyaLaw (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IsProbabilityMeasure (sibuyaLaw γ hγ0 hγ1) := by
  rw [sibuyaLaw_def]; infer_instance

/-- Singleton measure evaluation of `sibuyaLaw`. -/
@[simp, grind =]
theorem sibuyaLaw_singleton (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    sibuyaLaw γ hγ0 hγ1 {k} = ENNReal.ofReal (sibuyaMass γ k) := by
  rw [sibuyaLaw_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), sibuyaPMF_apply]

/-- Real singleton mass of `sibuyaLaw`. -/
@[simp, grind =]
theorem sibuyaLaw_real_singleton (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    (sibuyaLaw γ hγ0 hγ1).real {k} = sibuyaMass γ k := by
  rw [measureReal_def, sibuyaLaw_singleton, ENNReal.toReal_ofReal (sibuyaMass_nonneg hγ0 hγ1 k)]

/-- Probability generating function of `sibuyaLaw` on $[-1, 1]$:
$G_{\Pi(\gamma)}(s) = 1 - (1 - s)^\gamma$. -/
theorem pgf_sibuyaLaw {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf id (sibuyaLaw γ hγ0 hγ1) s = sibuyaPGF γ s := by
  rw [TauCeti.Probability.pgf_eq_tsum _ (abs_le.mpr hs)]
  simp_rw [sibuyaLaw_real_singleton]
  exact ((hasSum_sibuyaMass_and_Icc hγ0 hγ1).2 s hs).tsum_eq

/-- Positive-index series representation of `sibuyaPGF` on $|s| \le 1$:
$g(s) = \sum_{k=1}^\infty \frac{s^k (-1)^{k-1} [\gamma]_{k\downarrow}}{k!}$. -/
theorem sibuyaPGF_eq_tsum_succ {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hs : |s| ≤ 1) :
    sibuyaPGF γ s =
      ∑' k : ℕ, s ^ (k + 1) * (-1 : ℝ) ^ k * descFactorial γ (k + 1) /
        ((k + 1).factorial : ℝ) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((hasSum_sibuyaMass_and_Icc hγ0 hγ1).2 s (abs_le.mp hs))
  simp only [Finset.sum_range_one, sibuyaMass_zero, zero_mul, sub_zero] at hshift
  refine hshift.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  rw [sibuyaMass_succ]; ring

/-- Full binomial-series subtraction representation of `sibuyaPGF` on $|s| \le 1$:
$g(s) = 1 - \sum_{k=0}^\infty \frac{s^k (-1)^k [\gamma]_{k\downarrow}}{k!}$. -/
theorem sibuyaPGF_eq_one_sub_tsum {γ s : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hs : |s| ≤ 1) :
    sibuyaPGF γ s =
      1 - ∑' k : ℕ, s ^ k * (-1 : ℝ) ^ k * descFactorial γ k / (k.factorial : ℝ) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr
    ((hasSum_sibuyaMass_and_Icc hγ0 hγ1).2 s (abs_le.mp hs))
  simp only [Finset.sum_range_one, sibuyaMass_zero, zero_mul, sub_zero] at hshift
  have hneg : HasSum
      (fun k : ℕ ↦ s ^ (k + 1) * (-1 : ℝ) ^ (k + 1) * descFactorial γ (k + 1) /
        ((k + 1).factorial : ℝ)) (-sibuyaPGF γ s) :=
    hshift.neg.congr_fun fun k ↦ by rw [sibuyaMass_succ, pow_succ (-1 : ℝ)]; ring
  have hfull : HasSum (fun k : ℕ ↦ s ^ k * (-1 : ℝ) ^ k * descFactorial γ k / (k.factorial : ℝ))
      (1 - sibuyaPGF γ s) := by
    rw [← hasSum_nat_add_iff' 1]; simpa [sub_eq_neg_add] using hneg
  rw [hfull.tsum_eq]; ring

/-- At the boundary $\gamma = 1$, the Sibuya law collapses to the unit point mass $\delta_1$. -/
theorem sibuyaLaw_one_eq_dirac : sibuyaLaw 1 zero_lt_one le_rfl = Measure.dirac 1 := by
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  rw [pgf_sibuyaLaw zero_lt_one le_rfl ⟨hs.1.le, hs.2.le⟩, sibuyaPGF_def, Real.rpow_one,
    TauCeti.Probability.pgf_def]
  simp

/-- For $0 < \gamma < 1$, the Sibuya distribution has infinite first moment. -/
theorem not_integrable_natCast_sibuyaLaw {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ)) (sibuyaLaw γ hγ0 hγ1.le) := by
  intro hint
  have hshift : Summable (fun k : ℕ ↦
      (sibuyaLaw γ hγ0 hγ1.le).real {k + 1} * ‖((k + 1 : ℕ) : ℝ)‖) :=
    (summable_nat_add_iff 1).mpr (summable_measureReal_mul_norm_of_integrable hint)
  have hmc : Summable (fun k : ℕ ↦ γ * Ring.multichoose (1 - γ) k) := by
    refine hshift.congr fun k ↦ ?_
    rw [sibuyaLaw_real_singleton, sibuyaMass_succ_eq_ascFactorial,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.factorial_succ, Nat.cast_mul,
      ← ascFactorial_div_factorial_eq_multichoose]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk1, hfac]
  have hmc' : Summable (fun k : ℕ ↦ Ring.multichoose (1 - γ) k * (1 : ℝ) ^ k) := by
    simpa using (hmc.mul_left γ⁻¹).congr fun k ↦ by field_simp [hγ0.ne']
  have hlt := (TauCeti.summable_multichoose_mul_geometric_iff_norm_lt_one (𝕂 := ℝ) (q := (1 : ℝ))
    (sub_pos.mpr hγ1)).mp hmc'
  norm_num at hlt

end Sibuya

/-! ### 4. Discrete-stable compound Poisson immigration $S(t)$ and $G(t, s)$ -/

section DiscreteStable

/-- The immigration infinitesimal generating function $\varphi(s) = \theta (1 - g(s))$. -/
def immInfGen (θ γ s : ℝ) : ℝ := θ * (1 - sibuyaPGF γ s)

/-- Definitional unfolding of `immInfGen`. -/
theorem immInfGen_def (θ γ s : ℝ) : immInfGen θ γ s = θ * (1 - sibuyaPGF γ s) := (rfl)

/-- Explicit power formula $\varphi(s) = \theta (1 - s)^\gamma$. -/
@[simp, grind =]
theorem immInfGen_eq (θ γ s : ℝ) : immInfGen θ γ s = θ * (1 - s) ^ γ := by
  rw [immInfGen_def, sibuyaPGF_def]; ring

/-- The discrete-stable immigration PGF $G(t, s) = \exp(-\theta t (1 - s)^\gamma)$. -/
def discreteStablePGF (θ γ t s : ℝ) : ℝ := Real.exp (-θ * t * (1 - s) ^ γ)

/-- Definitional unfolding of `discreteStablePGF`. -/
theorem discreteStablePGF_def (θ γ t s : ℝ) :
    discreteStablePGF θ γ t s = Real.exp (-θ * t * (1 - s) ^ γ) := (rfl)

/-- Generator representation $G(t, s) = \exp(-t \varphi(s))$. -/
theorem discreteStablePGF_eq_exp_neg_mul_immInfGen (θ γ t s : ℝ) :
    discreteStablePGF θ γ t s = Real.exp (-t * immInfGen θ γ s) := by
  rw [discreteStablePGF_def, immInfGen_eq]; ring_nf

/-- At $t = 0$, $G(0, s) = 1$. -/
@[simp, grind =]
theorem discreteStablePGF_zero_time (θ γ s : ℝ) : discreteStablePGF θ γ 0 s = 1 := by
  simp [discreteStablePGF_def]

/-- At $s = 1$, $G(t, 1) = 1$ whenever $\gamma > 0$. -/
@[simp, grind =]
theorem discreteStablePGF_one_right {θ γ t : ℝ} (hγ : 0 < γ) : discreteStablePGF θ γ t 1 = 1 := by
  simp [discreteStablePGF_def, Real.zero_rpow hγ.ne']

/-- Strict positivity $G(t, s) > 0$. -/
theorem discreteStablePGF_pos (θ γ t s : ℝ) : 0 < discreteStablePGF θ γ t s := Real.exp_pos _

/-- The marginal compound Poisson probability law of $S(t)$ at time $t$. -/
def discreteStableLaw (θ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (θ * t)) (sibuyaLaw γ hγ0 hγ1)

/-- Definitional unfolding of `discreteStableLaw`. -/
theorem discreteStableLaw_def (θ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (t : ℝ) :
    discreteStableLaw θ γ hγ0 hγ1 t =
      TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (θ * t))
        (sibuyaLaw γ hγ0 hγ1) := (rfl)

/-- `discreteStableLaw` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureDiscreteStableLaw (θ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (t : ℝ) : IsProbabilityMeasure (discreteStableLaw θ γ hγ0 hγ1 t) := by
  rw [discreteStableLaw_def]; infer_instance

/-- At $t = 0$, `discreteStableLaw` is $\delta_0$. -/
@[simp, grind =]
theorem discreteStableLaw_zero_time (θ γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    discreteStableLaw θ γ hγ0 hγ1 0 = Measure.dirac 0 := by simp [discreteStableLaw_def]

/-- Probability generating function of `discreteStableLaw` on $|s| \le 1$:
for $\theta \ge 0$, $0 < \gamma \le 1$, $t \ge 0$, and $|s| \le 1$,
$G_{S(t)}(s) = \exp(-\theta t (1 - s)^\gamma)$. -/
theorem pgf_discreteStableLaw {θ γ t s : ℝ} (hθ : 0 ≤ θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (discreteStableLaw θ γ hγ0 hγ1 t) s =
      discreteStablePGF θ γ t s := by
  have hcomp : discreteStableLaw θ γ hγ0 hγ1 t =
      ProbabilityTheory.compoundRandomSumMeasure
        (ProbabilityTheory.poissonMeasure (Real.toNNReal (θ * t))) (sibuyaLaw γ hγ0 hγ1) := by
    rw [discreteStableLaw_def, TauCeti.Probability.compoundPoissonMeasure_def,
      ProbabilityTheory.compoundRandomSumMeasure_def]
  rw [hcomp, ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ (abs_le.mp hs),
    TauCeti.Probability.pgf_poissonMeasure, pgf_sibuyaLaw hγ0 hγ1 (abs_le.mp hs),
    Real.coe_toNNReal _ (mul_nonneg hθ ht), sibuyaPGF_def, discreteStablePGF_def]
  congr 1; ring

/-- Exact first $s$-derivative of `discreteStablePGF` for $s < 1$:
$\partial_s G(t, s) = \exp(-\theta t (1 - s)^\gamma) \frac{\theta \gamma t}{(1 - s)^{1 - \gamma}}$.
-/
theorem hasDerivAt_discreteStablePGF {θ γ t s : ℝ} (hs : s < 1) :
    HasDerivAt (discreteStablePGF θ γ t)
      (Real.exp (-θ * t * (1 - s) ^ γ) * (θ * γ * t / (1 - s) ^ (1 - γ))) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ γ) (-1 * γ * (1 - s) ^ (γ - 1)) s :=
    hsub.rpow_const (Or.inl h1s.ne')
  have hexp_arg : HasDerivAt (fun x : ℝ ↦ -θ * t * (1 - x) ^ γ)
      ((-θ * t) * (-1 * γ * (1 - s) ^ (γ - 1))) s := hrpow.const_mul (-θ * t)
  have hpow_eq : (1 - s) ^ (γ - 1) = ((1 - s) ^ (1 - γ))⁻¹ := by
    rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg h1s.le]
  exact hexp_arg.exp.congr_deriv (by rw [hpow_eq]; ring)

/-- Pointwise `deriv` formula for `discreteStablePGF` at $s < 1$. -/
theorem deriv_discreteStablePGF {θ γ t s : ℝ} (hs : s < 1) :
    deriv (discreteStablePGF θ γ t) s =
      Real.exp (-θ * t * (1 - s) ^ γ) * (θ * γ * t / (1 - s) ^ (1 - γ)) :=
  (hasDerivAt_discreteStablePGF hs).deriv

/-- Asymptotic equivalence $\partial_s G(t, s) \sim \frac{\theta \gamma t}{(1 - s)^{1 - \gamma}}$
as $s \to 1^-$ when $\gamma > 0$. -/
theorem isEquivalent_deriv_discreteStablePGF_nhdsLT_one {θ γ t : ℝ} (hγ : 0 < γ) :
    deriv (discreteStablePGF θ γ t) ~[𝓝[<] 1]
      fun s ↦ θ * γ * t / (1 - s) ^ (1 - γ) := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun s ↦ Real.exp (-θ * t * (1 - s) ^ γ), ?_, ?_⟩
  · have harg : Tendsto (fun s : ℝ ↦ -θ * t * (1 - s) ^ γ) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_one_sub_rpow_nhdsLT_one hγ).const_mul (-θ * t)
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    exact deriv_discreteStablePGF hs

/-- Divergence $\partial_s G(t, s) \to +\infty$ as $s \to 1^-$ for $\theta > 0$, $t > 0$, and
$0 < \gamma < 1$. -/
theorem tendsto_deriv_discreteStablePGF_nhdsLT_one {θ γ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (deriv (discreteStablePGF θ γ t)) (𝓝[<] 1) atTop := by
  rw [(isEquivalent_deriv_discreteStablePGF_nhdsLT_one hγ0).tendsto_atTop_iff]
  exact tendsto_const_div_one_sub_rpow_nhdsLT_one (by positivity) (sub_pos.mpr hγ1)

/-- For $\theta > 0$, $t > 0$, and $0 < \gamma < 1$, `discreteStableLaw` has infinite first moment.
-/
theorem not_integrable_natCast_discreteStableLaw {θ γ t : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ)) (discreteStableLaw θ γ hγ0 hγ1.le t) := by
  intro hint
  let r : ℝ≥0 := Real.toNNReal (θ * t)
  have hr : (0 : ℝ) < r := by rw [Real.coe_toNNReal _ (mul_pos hθ ht).le]; exact mul_pos hθ ht
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) hr)).ne'
  have hle : c • sibuyaLaw γ hγ0 hγ1.le ≤ discreteStableLaw θ γ hγ0 hγ1.le t := by
    rw [discreteStableLaw_def, TauCeti.Probability.compoundPoissonMeasure_eq_sum]
    simpa only [Measure.convolutionPower_one, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one] using Measure.le_sum
        (fun n ↦ ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) •
          (sibuyaLaw γ hγ0 hγ1.le).convolutionPower n) 1
  have hsib : Integrable (fun k : ℕ ↦ (k : ℝ)) (sibuyaLaw γ hγ0 hγ1.le) := by
    have hsmul := (hint.mono_measure hle).smul_measure (ENNReal.inv_ne_top.mpr hc)
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul] using hsmul
  exact not_integrable_natCast_sibuyaLaw hγ0 hγ1 hsib

/-- General inequality showing that the unscaled formula without the factor $\gamma$ is strictly
unequal to $\partial_s G(t, s)$ whenever $\theta > 0$, $t > 0$, $\gamma < 1$, and $s < 1$. -/
theorem deriv_discreteStablePGF_ne_unscaled {θ γ t s : ℝ} (hθ : 0 < θ) (ht : 0 < t)
    (hγ1 : γ < 1) (hs : s < 1) :
    deriv (discreteStablePGF θ γ t) s ≠
      Real.exp (-θ * t * (1 - s) ^ γ) * (θ * t / (1 - s) ^ (1 - γ)) := by
  rw [deriv_discreteStablePGF hs]
  intro heq
  have hden : 0 < (1 - s) ^ (1 - γ) := Real.rpow_pos_of_pos (sub_pos.mpr hs) (1 - γ)
  have hdiv := mul_left_cancel₀ (Real.exp_pos _).ne' heq
  rw [div_eq_div_iff hden.ne' hden.ne'] at hdiv
  have hnum : θ * γ * t = θ * t := mul_right_cancel₀ hden.ne' hdiv
  exact hγ1.ne (mul_left_cancel₀ (mul_pos hθ ht).ne' (by linarith))

/-- Concrete closed-parameter counterexample at $\theta = 1$, $\gamma = 1/2$, $t = 1$, $s = 0$
refuting the unscaled first-derivative expression. -/
theorem deriv_discreteStablePGF_counterexample :
    deriv (discreteStablePGF 1 (1 / 2) 1) 0 ≠
      Real.exp (-1 * 1 * (1 - (0 : ℝ)) ^ (1 / 2 : ℝ)) *
        (1 * 1 / (1 - (0 : ℝ)) ^ (1 - (1 / 2 : ℝ))) :=
  deriv_discreteStablePGF_ne_unscaled zero_lt_one zero_lt_one (by norm_num) zero_lt_one

end DiscreteStable

/-! ### 5. Critical infinite-variance offspring law, single-ancestor MBP, and integral PGF -/

section BranchingAndMBP

/-- The newly-born offspring PGF $h(s) = s + \frac{(1 - s)^{1 + \beta}}{1 + \beta}$. -/
def offspringPGF (β s : ℝ) : ℝ := s + (1 - s) ^ (1 + β) / (1 + β)

/-- Definitional unfolding of `offspringPGF`. -/
theorem offspringPGF_def (β s : ℝ) : offspringPGF β s = s + (1 - s) ^ (1 + β) / (1 + β) := (rfl)

/-- At $s = 0$, $h(0) = \frac{1}{1 + \beta}$. -/
@[simp, grind =]
theorem offspringPGF_zero (β : ℝ) : offspringPGF β 0 = 1 / (1 + β) := by simp [offspringPGF_def]

/-- Strict bound $h(0) < 1$ when $\beta > 0$. -/
theorem offspringPGF_zero_lt_one {β : ℝ} (hβ : 0 < β) : offspringPGF β 0 < 1 := by
  rw [offspringPGF_zero, div_lt_one (by linarith)]; linarith

/-- At $s = 1$, $h(1) = 1$ whenever $1 + \beta > 0$. -/
@[simp, grind =]
theorem offspringPGF_one {β : ℝ} (hβ : 0 < 1 + β) : offspringPGF β 1 = 1 := by
  simp [offspringPGF_def, Real.zero_rpow hβ.ne']

/-- The offspring probability mass sequence associated with $h(s)$:
$p_0 = \frac{1}{1 + \beta}$, $p_1 = 0$, and
$p_{k+2} = \frac{(-1)^{k+2} [\beta]_{(k+1)\downarrow}}{(k + 2)!}$. -/
def offspringMass (β : ℝ) : ℕ → ℝ
  | 0 => 1 / (1 + β)
  | 1 => 0
  | k + 2 => (-1 : ℝ) ^ (k + 2) * descFactorial β (k + 1) / ((k + 2).factorial : ℝ)

/-- Value of `offspringMass` at $0$. -/
@[simp, grind =]
theorem offspringMass_zero (β : ℝ) : offspringMass β 0 = 1 / (1 + β) := (rfl)

/-- Value of `offspringMass` at $1$ ($p_1 = 0$). -/
@[simp, grind =]
theorem offspringMass_one (β : ℝ) : offspringMass β 1 = 0 := (rfl)

/-- Value of `offspringMass` at $k + 2$. -/
@[simp, grind =]
theorem offspringMass_add_two (β : ℝ) (k : ℕ) :
    offspringMass β (k + 2) =
      (-1 : ℝ) ^ (k + 2) * descFactorial β (k + 1) / ((k + 2).factorial : ℝ) := (rfl)

/-- Rising-factorial representation $p_{k+2} = \frac{\beta [1 - \beta]_{k\uparrow}}{(k + 2)!}$. -/
theorem offspringMass_add_two_eq_ascFactorial (β : ℝ) (k : ℕ) :
    offspringMass β (k + 2) = β * ascFactorial (1 - β) k / ((k + 2).factorial : ℝ) := by
  rw [offspringMass_add_two, pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one,
    neg_one_pow_mul_descFactorial_succ]

/-- Size-biased relation $(k + 2) p_{k+2} = \Pi_\beta(k + 1)$ linking `offspringMass` to
`sibuyaMass`. -/
theorem offspringMass_add_two_mul_eq_sibuyaMass (β : ℝ) (k : ℕ) :
    offspringMass β (k + 2) * ((k + 2 : ℕ) : ℝ) = sibuyaMass β (k + 1) := by
  rw [offspringMass_add_two, sibuyaMass_succ, pow_add (-1 : ℝ) k 2, neg_one_sq, mul_one,
    Nat.factorial_succ (k + 1), Nat.cast_mul]
  have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk2, hfac]

/-- Nonnegativity of `offspringMass` for $0 < \beta \le 1$. -/
theorem offspringMass_nonneg {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    0 ≤ offspringMass β k := by
  match k with
  | 0 => rw [offspringMass_zero]; positivity
  | 1 => simp
  | k + 2 =>
    rw [offspringMass_add_two_eq_ascFactorial]
    exact div_nonneg (mul_nonneg hβ0.le (ascFactorial_nonneg (sub_nonneg.mpr hβ1) k))
      (Nat.cast_nonneg _)

private theorem hasSum_offspringMass_and_Icc {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HasSum (offspringMass β) 1 ∧
      ∀ s ∈ Icc (-1) 1, HasSum (fun k ↦ offspringMass β k * s ^ k) (offspringPGF β s) := by
  have h1β : 0 < 1 + β := by linarith
  refine hasSum_one_and_Icc_of_hasSum_Ioo (offspringMass_nonneg hβ0 hβ1) (fun s hs ↦ ?_) ?_
    (offspringPGF_one h1β)
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      offspringMass_zero, pow_zero, mul_one, offspringMass_one, zero_mul, add_zero]
    have hbin := (hasSum_nat_add_iff' 2).mpr (hasSum_neg_one_pow_mul_choose_mul_pow (1 + β) hs)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Ring.choose_zero_right, mul_one, pow_one, Ring.choose_one_right] at hbin
    have hdiv := hbin.div_const (1 + β)
    have hrhs : ((1 - s) ^ (1 + β) - (1 + (-1 * (1 + β) * s))) / (1 + β) =
        offspringPGF β s - 1 / (1 + β) := by
      rw [offspringPGF_def]; field_simp [h1β.ne']; ring
    rw [hrhs] at hdiv
    refine hdiv.congr_fun fun k ↦ ?_
    rw [offspringMass_add_two, ← descFactorial_div_factorial_eq_choose,
      descFactorial_succ_left (1 + β) (k + 1), add_sub_cancel_left]
    have hfac : (((k + 2).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1β.ne', hfac]
  · exact (continuous_id.add (((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr h1β.le).div_const (1 + β))).continuousOn

/-- Normalization identity $\sum_{k=0}^\infty p_k = 1$ for $0 < \beta \le 1$. -/
theorem hasSum_offspringMass {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) : HasSum (offspringMass β) 1 :=
  (hasSum_offspringMass_and_Icc hβ0 hβ1).1

/-- The critical infinite-variance offspring `PMF ℕ` for $0 < \beta \le 1$. -/
def offspringPMF (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) : PMF ℕ :=
  pmfOfRealMass (offspringMass β) (offspringMass_nonneg hβ0 hβ1) (hasSum_offspringMass hβ0 hβ1)

/-- Evaluation of `offspringPMF` at $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem offspringPMF_apply (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    offspringPMF β hβ0 hβ1 k = ENNReal.ofReal (offspringMass β k) := (rfl)

/-- The critical offspring probability measure on $\mathbb{N}$ for $0 < \beta \le 1$. -/
def offspringLaw (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) : Measure ℕ :=
  (offspringPMF β hβ0 hβ1).toMeasure

/-- Definitional unfolding of `offspringLaw`. -/
theorem offspringLaw_def (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    offspringLaw β hβ0 hβ1 = (offspringPMF β hβ0 hβ1).toMeasure := (rfl)

/-- `offspringLaw` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureOffspringLaw (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    IsProbabilityMeasure (offspringLaw β hβ0 hβ1) := by
  rw [offspringLaw_def]; infer_instance

/-- Singleton measure evaluation of `offspringLaw`. -/
@[simp, grind =]
theorem offspringLaw_singleton (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    offspringLaw β hβ0 hβ1 {k} = ENNReal.ofReal (offspringMass β k) := by
  rw [offspringLaw_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    offspringPMF_apply]

/-- Real singleton mass of `offspringLaw`. -/
@[simp, grind =]
theorem offspringLaw_real_singleton (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (k : ℕ) :
    (offspringLaw β hβ0 hβ1).real {k} = offspringMass β k := by
  rw [measureReal_def, offspringLaw_singleton,
    ENNReal.toReal_ofReal (offspringMass_nonneg hβ0 hβ1 k)]

/-- Probability generating function of `offspringLaw` on $|s| \le 1$. -/
theorem pgf_offspringLaw {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (offspringLaw β hβ0 hβ1) s = offspringPGF β s := by
  rw [TauCeti.Probability.pgf_eq_tsum _ hs]; simp_rw [offspringLaw_real_singleton]
  exact ((hasSum_offspringMass_and_Icc hβ0 hβ1).2 s (abs_le.mp hs)).tsum_eq

/-- `offspringLaw` is a critical finite-mean offspring distribution ($m(\mu) = 1$). -/
theorem isCriticalOffspring_offspringLaw (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ProbabilityTheory.IsCriticalOffspring (offspringLaw β hβ0 hβ1) := by
  have hsum : HasSum (fun k : ℕ ↦ offspringMass β k * (k : ℝ)) 1 := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
      mul_zero, offspringMass_one, zero_mul, sub_zero]
    have hsib := (hasSum_nat_add_iff' 1).mpr (hasSum_sibuyaMass hβ0 hβ1)
    simp only [Finset.sum_range_one, sibuyaMass_zero, sub_zero] at hsib
    exact hsib.congr_fun fun k ↦ offspringMass_add_two_mul_eq_sibuyaMass β k
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (offspringLaw β hβ0 hβ1) :=
    integrable_of_summable_measureReal_mul_norm (hsum.summable.congr fun k ↦ by
      rw [offspringLaw_real_singleton, Real.norm_of_nonneg (Nat.cast_nonneg k)])
  refine ⟨⟨inferInstance, hint⟩, ?_⟩
  rw [ProbabilityTheory.offspringMean_def, integral_countable hint]
  simp_rw [offspringLaw_real_singleton, smul_eq_mul]; exact hsum.tsum_eq

/-- Registered `ProbabilityTheory.IsCriticalOffspring` instance for `offspringLaw`. -/
instance instIsCriticalOffspringOffspringLaw (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ProbabilityTheory.IsCriticalOffspring (offspringLaw β hβ0 hβ1) :=
  isCriticalOffspring_offspringLaw β hβ0 hβ1

/-- Infinite second moment of `offspringLaw` for $0 < \beta < 1$. -/
theorem not_integrable_sq_offspringLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (offspringLaw β hβ0 hβ1.le) := by
  intro hint
  have hshift : Summable
      (fun k : ℕ ↦ (offspringLaw β hβ0 hβ1.le).real {k + 2} * ‖((k + 2 : ℕ) : ℝ) ^ 2‖) :=
    (summable_nat_add_iff 2).mpr (summable_measureReal_mul_norm_of_integrable hint)
  have hsib : Summable (fun k : ℕ ↦ sibuyaMass β (k + 1) * ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sibuyaMass_nonneg hβ0 hβ1.le _) (Nat.cast_nonneg _)) (fun k ↦ ?_) hshift
    rw [offspringLaw_real_singleton, Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc,
      offspringMass_add_two_mul_eq_sibuyaMass]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (sibuyaMass_nonneg hβ0 hβ1.le (k + 1))
  have hsib_full : Summable (fun k : ℕ ↦ (sibuyaLaw β hβ0 hβ1.le).real {k} * ‖(k : ℝ)‖) := by
    rw [← summable_nat_add_iff 1]
    exact hsib.congr fun k ↦ by
      rw [sibuyaLaw_real_singleton, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact not_integrable_natCast_sibuyaLaw hβ0 hβ1
    (integrable_of_summable_measureReal_mul_norm hsib_full)

/-- The branching infinitesimal generating function $f(s) = K (h(s) - s)$. -/
def branchingInfGen (β K s : ℝ) : ℝ := K * (offspringPGF β s - s)

/-- Definitional unfolding of `branchingInfGen`. -/
theorem branchingInfGen_def (β K s : ℝ) :
    branchingInfGen β K s = K * (offspringPGF β s - s) := (rfl)

/-- Explicit power form $f(s) = \frac{K (1 - s)^{1 + \beta}}{1 + \beta}$. -/
@[simp, grind =]
theorem branchingInfGen_eq (β K s : ℝ) :
    branchingInfGen β K s = K * (1 - s) ^ (1 + β) / (1 + β) := by
  rw [branchingInfGen_def, offspringPGF_def]; ring

/-- Scale representation $f(s) = \frac{(1 - s)^{1 + \beta}}{A \beta}$ for $\beta > 0$ and
$K > 0$. -/
theorem branchingInfGen_eq_div_branchingScale {β K s : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    branchingInfGen β K s = (1 - s) ^ (1 + β) / (branchingScale β K * β) := by
  rw [branchingInfGen_eq, branchingScale_mul_beta hK.ne' hβ.ne']
  field_simp [hK.ne', (by linarith : 1 + β ≠ 0)]

/-- The explicit single-ancestor Markov branching process PGF
$F(t, s) = 1 - (1 - s) B(t, s)^{-1/\beta}$. -/
def mbpPGF (β K t s : ℝ) : ℝ := 1 - (1 - s) * (branchingAux β K t s) ^ (-1 / β)

/-- Definitional unfolding of `mbpPGF`. -/
theorem mbpPGF_def (β K t s : ℝ) :
    mbpPGF β K t s = 1 - (1 - s) * (branchingAux β K t s) ^ (-1 / β) := (rfl)

/-- Explicit survival complement
$1 - F(t, s) = (1 - s) \left(1 + \frac{K \beta (1 - s)^\beta t}{1 + \beta}\right)^{-1/\beta}$. -/
theorem one_sub_mbpPGF (β K t s : ℝ) :
    1 - mbpPGF β K t s =
      (1 - s) * (1 + K * β * (1 - s) ^ β * t / (1 + β)) ^ (-1 / β) := by
  rw [mbpPGF_def, branchingAux_def, branchingScale_def, div_div_eq_mul_div]; ring_nf

/-- Initial condition $F(0, s) = s$. -/
@[simp, grind =]
theorem mbpPGF_zero_time (β K s : ℝ) : mbpPGF β K 0 s = s := by simp [mbpPGF_def]

/-- Boundary condition $F(t, 1) = 1$. -/
@[simp, grind =]
theorem mbpPGF_one_right (β K t : ℝ) : mbpPGF β K t 1 = 1 := by simp [mbpPGF_def]

/-- Extinction probability formula $F(t, 0) = 1 - (1 + t / A)^{-1/\beta}$. -/
theorem mbpPGF_zero_right (β K t : ℝ) :
    mbpPGF β K t 0 = 1 - (1 + t / branchingScale β K) ^ (-1 / β) := by simp [mbpPGF_def]

/-- Nonnegativity of $1 - F(t, s)$ for $\beta > 0$, $K > 0$, $t \ge 0$, and $s \le 1$. -/
theorem one_sub_mbpPGF_nonneg {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ≤ 1) : 0 ≤ 1 - mbpPGF β K t s := by
  rw [mbpPGF_def, sub_sub_cancel]
  exact mul_nonneg (sub_nonneg.mpr hs)
    (Real.rpow_nonneg (branchingAux_pos hβ hK ht hs).le (-1 / β))

/-- Interval invariance $F(t, s) \in [-1, 1]$ for $\beta > 0$, $K > 0$, $t \ge 0$, $s \in [-1, 1]$.
-/
theorem mbpPGF_mem_Icc {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-1) 1) : mbpPGF β K t s ∈ Icc (-1) 1 := by
  have hB : 1 ≤ branchingAux β K t s := one_le_branchingAux hβ hK ht hs.2
  have hpow_nonneg : 0 ≤ (branchingAux β K t s) ^ (-1 / β) :=
    Real.rpow_nonneg (zero_le_one.trans hB) _
  have hpow_le : (branchingAux β K t s) ^ (-1 / β) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hB (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ.le)
  have hprod_nonneg := mul_nonneg (sub_nonneg.mpr hs.2) hpow_nonneg
  have hprod_le : (1 - s) * (branchingAux β K t s) ^ (-1 / β) ≤ (1 - s) * 1 :=
    mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hs.2)
  rw [mbpPGF_def]; exact ⟨by linarith [hs.1], by linarith⟩

/-- Absolute-value bound $|F(t, s)| \le 1$ on $s \in [-1, 1]$. -/
theorem abs_mbpPGF_le_one {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-1) 1) : |mbpPGF β K t s| ≤ 1 := abs_le.mpr (mbpPGF_mem_Icc hβ hK ht hs)

/-- Semigroup composition property $F(t_1 + t_2, s) = F(t_1, F(t_2, s))$ for $\beta > 0$,
$K > 0$, $t_1, t_2 \ge 0$, and $s \le 1$. -/
theorem mbpPGF_add_time {β K t₁ t₂ s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) (hs : s ≤ 1) :
    mbpPGF β K (t₁ + t₂) s = mbpPGF β K t₁ (mbpPGF β K t₂ s) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs
  have hB₂ : 0 < branchingAux β K t₂ s := branchingAux_pos hβ hK ht₂ hs
  have hB₁₂ : 0 < branchingAux β K (t₁ + t₂) s :=
    branchingAux_pos hβ hK (add_nonneg ht₁ ht₂) hs
  have hrpow_B₂ : ((branchingAux β K t₂ s) ^ (-1 / β)) ^ β = (branchingAux β K t₂ s)⁻¹ := by
    rw [← Real.rpow_mul hB₂.le, show (-1 / β) * β = -1 by field_simp [hβ.ne'], Real.rpow_neg_one]
  have h1F₂_pow : (1 - mbpPGF β K t₂ s) ^ β = (1 - s) ^ β / branchingAux β K t₂ s := by
    rw [mbpPGF_def, sub_sub_cancel, Real.mul_rpow h1s (Real.rpow_nonneg hB₂.le _),
      hrpow_B₂, div_eq_mul_inv]
  have haux_comp : branchingAux β K t₁ (mbpPGF β K t₂ s) =
      branchingAux β K (t₁ + t₂) s / branchingAux β K t₂ s := by
    have hA : 0 < branchingScale β K := branchingScale_pos hβ hK
    have hden : branchingScale β K + t₂ * (1 - s) ^ β ≠ 0 := by
      have : 0 ≤ t₂ * (1 - s) ^ β := mul_nonneg ht₂ (Real.rpow_nonneg h1s β)
      linarith
    rw [branchingAux_def β K t₁, h1F₂_pow, branchingAux_def β K (t₁ + t₂),
      branchingAux_def β K t₂]
    field_simp [hA.ne', hden]; ring
  have hcomp_one_sub : 1 - mbpPGF β K t₁ (mbpPGF β K t₂ s) = 1 - mbpPGF β K (t₁ + t₂) s := by
    rw [mbpPGF_def β K t₁, sub_sub_cancel, haux_comp, mbpPGF_def β K t₂, sub_sub_cancel,
      Real.div_rpow hB₁₂.le hB₂.le, mbpPGF_def, sub_sub_cancel]
    have hB₂_pow : (branchingAux β K t₂ s) ^ (-1 / β) ≠ 0 := (Real.rpow_pos_of_pos hB₂ _).ne'
    field_simp [hB₂_pow]
  linarith

/-- Backward Kolmogorov ODE for `mbpPGF`:
$\partial_t F(t, s) = \frac{K}{1 + \beta} (1 - F(t, s))^{1 + \beta}$. -/
theorem hasDerivAt_time_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ≤ 1) :
    HasDerivAt (fun u ↦ mbpPGF β K u s) (K / (1 + β) * (1 - mbpPGF β K t s) ^ (1 + β)) t := by
  have hB : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs
  have hrpow : HasDerivAt (fun u ↦ (branchingAux β K u s) ^ (-1 / β))
      (((1 - s) ^ β / branchingScale β K) * (-1 / β) *
        (branchingAux β K t s) ^ (-1 / β - 1)) t :=
    (hasDerivAt_time_branchingAux β K t s).rpow_const (Or.inl hB.ne')
  refine ((hasDerivAt_const t (1 : ℝ)).sub (hrpow.const_mul (1 - s))).congr_deriv ?_
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs
  have h1s_split : (1 - s) ^ (1 + β) = (1 - s) * (1 - s) ^ β := by
    rcases h1s.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
    · rw [Real.rpow_add hpos, Real.rpow_one]
  rw [mbpPGF_def, sub_sub_cancel, Real.mul_rpow h1s (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hB.le, show (-1 / β) * (1 + β) = -1 / β - 1 by field_simp [hβ.ne']; ring,
    h1s_split, ← inv_branchingScale_mul_beta (by linarith) hK.ne' hβ.ne']
  have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
  field_simp [hβ.ne', hA]; ring

/-- Pointwise time derivative of `mbpPGF`. -/
theorem deriv_time_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1) :
    deriv (fun u ↦ mbpPGF β K u s) t = K / (1 + β) * (1 - mbpPGF β K t s) ^ (1 + β) :=
  (hasDerivAt_time_mbpPGF hβ hK ht hs).deriv

/-- Space derivative of `mbpPGF` for $s < 1$: $\partial_s F(t, s) = B(t, s)^{-(1 + 1/\beta)}$. -/
theorem hasDerivAt_space_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s < 1) :
    HasDerivAt (mbpPGF β K t) ((branchingAux β K t s) ^ (-(1 + 1 / β))) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hB : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
  have hrpow : HasDerivAt (fun x ↦ (branchingAux β K t x) ^ (-1 / β))
      ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) * (-1 / β) *
        (branchingAux β K t s) ^ (-1 / β - 1)) s :=
    (hasDerivAt_space_branchingAux hs).rpow_const (Or.inl hB.ne')
  refine ((hasDerivAt_const s (1 : ℝ)).sub (hsub.mul hrpow)).congr_deriv ?_
  have hpow_s : (1 - s) * (1 - s) ^ (β - 1) = (1 - s) ^ β := by
    rw [← Real.rpow_one_add' h1s.le (by linarith), add_sub_cancel]
  have hpow_B : (branchingAux β K t s) ^ (-1 / β) =
      branchingAux β K t s * (branchingAux β K t s) ^ (-(1 + 1 / β)) := by
    rw [show (-1 / β : ℝ) = 1 + -(1 + 1 / β) by ring, Real.rpow_add hB, Real.rpow_one]
  rw [show -1 / β - 1 = -(1 + 1 / β) by ring, hpow_B]
  have hterm : (1 - s) * ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) * (-1 / β) *
      (branchingAux β K t s) ^ (-(1 + 1 / β))) =
      (t * (1 - s) ^ β / branchingScale β K) * (branchingAux β K t s) ^ (-(1 + 1 / β)) := by
    calc
      (1 - s) * ((-t * β * (1 - s) ^ (β - 1) / branchingScale β K) * (-1 / β) *
          (branchingAux β K t s) ^ (-(1 + 1 / β))) =
          ((1 - s) * (1 - s) ^ (β - 1)) * ((-t * β) * (-1 / β) / branchingScale β K) *
            (branchingAux β K t s) ^ (-(1 + 1 / β)) := by ring
      _ = (t * (1 - s) ^ β / branchingScale β K) *
          (branchingAux β K t s) ^ (-(1 + 1 / β)) := by rw [hpow_s]; field_simp [hβ.ne']
  rw [hterm, branchingAux_def]; ring

/-- Pointwise space derivative of `mbpPGF` at $s < 1$. -/
theorem deriv_space_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) (hs : s < 1) :
    deriv (mbpPGF β K t) s = (branchingAux β K t s) ^ (-(1 + 1 / β)) :=
  (hasDerivAt_space_mbpPGF hβ hK ht hs).deriv

/-- Forward Kolmogorov PDE $\partial_t F(t, s) = f(s) \partial_s F(t, s)$ for $s < 1$. -/
theorem deriv_time_mbpPGF_eq_branchingInfGen_mul_deriv_space {β K t s : ℝ} (hβ : 0 < β)
    (hK : 0 < K) (ht : 0 ≤ t) (hs : s < 1) :
    deriv (fun u ↦ mbpPGF β K u s) t = branchingInfGen β K s * deriv (mbpPGF β K t) s := by
  have hB : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
  rw [deriv_time_mbpPGF hβ hK ht hs.le, deriv_space_mbpPGF hβ hK ht hs, branchingInfGen_eq,
    mbpPGF_def, sub_sub_cancel, Real.mul_rpow (sub_nonneg.mpr hs.le) (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hB.le, show (-1 / β) * (1 + β) = -(1 + 1 / β) by field_simp [hβ.ne']; ring]
  ring

/-- Second $s$-derivative of `mbpPGF` for $s < 1$:
$\partial_{ss}^2 F(t, s) = \frac{K \beta t B(t, s)^{-(2 + 1/\beta)}}{(1 - s)^{1 - \beta}}$. -/
theorem hasDerivAt_deriv_space_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s < 1) :
    HasDerivAt (deriv (mbpPGF β K t))
      (K * β * t * (branchingAux β K t s) ^ (-(2 + 1 / β)) / (1 - s) ^ (1 - β)) s := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs
  have hB : 0 < branchingAux β K t s := branchingAux_pos hβ hK ht hs.le
  have hrpow := (hasDerivAt_space_branchingAux (β := β) (K := K) (t := t) hs).rpow_const
    (p := -(1 + 1 / β)) (Or.inl hB.ne')
  have heq : deriv (mbpPGF β K t) =ᶠ[𝓝 s] fun x ↦ (branchingAux β K t x) ^ (-(1 + 1 / β)) := by
    filter_upwards [Iio_mem_nhds hs] with x hx; exact deriv_space_mbpPGF hβ hK ht hx
  refine (hrpow.congr_of_eventuallyEq heq).congr_deriv ?_
  have hpow_s : (1 - s) ^ (β - 1) = ((1 - s) ^ (1 - β))⁻¹ := by
    rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg h1s.le]
  rw [show -(1 + 1 / β) - 1 = -(2 + 1 / β) by ring, hpow_s, branchingScale_def]
  have h1β : 1 + β ≠ 0 := by linarith
  field_simp [hβ.ne', hK.ne', h1β]; ring

/-- Second iterated $s$-derivative formula for `mbpPGF` at $s < 1$. -/
theorem iteratedDeriv_two_mbpPGF {β K t s : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s < 1) :
    iteratedDeriv 2 (mbpPGF β K t) s =
      K * β * t * (branchingAux β K t s) ^ (-(2 + 1 / β)) / (1 - s) ^ (1 - β) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_space_mbpPGF hβ hK ht hs).deriv

/-- Asymptotic equivalence $\partial_{ss}^2 F(t, s) \sim \frac{K \beta t}{(1 - s)^{1 - \beta}}$
as $s \to 1^-$. -/
theorem isEquivalent_iteratedDeriv_two_mbpPGF_nhdsLT_one {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (ht : 0 ≤ t) :
    iteratedDeriv 2 (mbpPGF β K t) ~[𝓝[<] 1] fun s ↦ K * β * t / (1 - s) ^ (1 - β) := by
  rw [isEquivalent_iff_exists_eq_mul]
  refine ⟨fun s ↦ (branchingAux β K t s) ^ (-(2 + 1 / β)), ?_, ?_⟩
  · have hB : Tendsto (branchingAux β K t) (𝓝[<] 1) (𝓝 1) := by
      have hr : Tendsto (fun s : ℝ ↦ t * (1 - s) ^ β / branchingScale β K) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((tendsto_one_sub_rpow_nhdsLT_one hβ).const_mul t).div_const
          (branchingScale β K)
      change Tendsto (fun s : ℝ ↦ 1 + t * (1 - s) ^ β / branchingScale β K) (𝓝[<] 1) (𝓝 1)
      simpa using tendsto_const_nhds.add hr
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 (-(2 + 1 / β)) (Or.inl one_ne_zero)).tendsto.comp hB
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
    simp only [Pi.mul_apply, iteratedDeriv_two_mbpPGF hβ hK ht hs]; ring

/-- Divergence $\partial_{ss}^2 F(t, s) \to +\infty$ as $s \to 1^-$ for $0 < \beta < 1$, $K > 0$,
and $t > 0$. -/
theorem tendsto_iteratedDeriv_two_mbpPGF_nhdsLT_one {β K t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hK : 0 < K) (ht : 0 < t) :
    Tendsto (iteratedDeriv 2 (mbpPGF β K t)) (𝓝[<] 1) atTop := by
  rw [(isEquivalent_iteratedDeriv_two_mbpPGF_nhdsLT_one hβ0 hK ht.le).tendsto_atTop_iff]
  exact tendsto_const_div_one_sub_rpow_nhdsLT_one (by positivity) (sub_pos.mpr hβ1)

private def mbpSuccessProb (β K t : ℝ) : ℝ := (1 + t / branchingScale β K)⁻¹

private theorem mbpSuccessProb_pos {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) :
    0 < mbpSuccessProb β K t := by
  rw [mbpSuccessProb]; have := branchingScale_pos hβ hK; positivity

private theorem mbpSuccessProb_le_one {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) :
    mbpSuccessProb β K t ≤ 1 := by
  rw [mbpSuccessProb]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg ht (branchingScale_pos hβ hK).le))

private def mbpDerivLaw (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) : Measure ℕ :=
  ProbabilityTheory.compoundRandomSumMeasure
    (TauCeti.Probability.negativeBinomialMeasure (1 + 1 / β) (mbpSuccessProb β K t))
    (sibuyaLaw β hβ0 hβ1)

private theorem pgf_mbpDerivLaw {β K t u : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (ht : 0 ≤ t) (hu : |u| < 1) :
    TauCeti.Probability.pgf id (mbpDerivLaw β K hβ0 hβ1 t) u =
      (branchingAux β K t u) ^ (-(1 + 1 / β)) := by
  let c := mbpSuccessProb β K t
  have hc0 : 0 < c := mbpSuccessProb_pos hβ0 hK ht
  have hc1 : c ≤ 1 := mbpSuccessProb_le_one hβ0 hK ht
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (1 + 1 / β) c) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity) hc0 hc1
  have hu_Icc : u ∈ Icc (-1) 1 := abs_le.mp hu.le
  have hdom : |(1 - c) * TauCeti.Probability.pgf id (sibuyaLaw β hβ0 hβ1) u| < 1 := by
    rcases hc1.eq_or_lt with hceq | hclt
    · simp [hceq]
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (ProbabilityTheory.abs_pgf_le_one _ hu.le) (sub_nonneg.mpr hc1)) (by linarith)
  rw [mbpDerivLaw, ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ hu_Icc,
    TauCeti.Probability.pgf_negativeBinomialMeasure (by positivity) hc0 hc1 hdom,
    Real.rpow_eq_pow, pgf_sibuyaLaw hβ0 hβ1 hu_Icc]
  have hA : 0 < branchingScale β K := branchingScale_pos hβ0 hK
  have hB : 0 < branchingAux β K t u := branchingAux_pos hβ0 hK ht hu_Icc.2
  have hbase : c / (1 - (1 - c) * sibuyaPGF β u) = (branchingAux β K t u)⁻¹ := by
    rw [sibuyaPGF_def, branchingAux_def]; dsimp [c, mbpSuccessProb]
    have hden1 : 1 + t / branchingScale β K ≠ 0 := by positivity
    field_simp [hA.ne', hden1, hB.ne']; ring
  rw [hbase, Real.rpow_neg hB.le, Real.inv_rpow hB.le]

/-- Singleton probability mass sequence of the single-ancestor MBP $X(t)$ at time $t \ge 0$. -/
def mbpMass (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) : ℕ → ℝ
  | 0 => mbpPGF β K t 0
  | m + 1 => (mbpDerivLaw β K hβ0 hβ1 t).real {m} / ((m : ℝ) + 1)

/-- Value of `mbpMass` at $0$, equal to the extinction probability $F(t, 0)$. -/
@[simp, grind =]
theorem mbpMass_zero (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (t : ℝ) :
    mbpMass β K hβ0 hβ1 t 0 = mbpPGF β K t 0 := (rfl)

/-- Nonnegativity of `mbpMass` for $0 < \beta \le 1$, $K > 0$, and $t \ge 0$. -/
theorem mbpMass_nonneg {β K : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ mbpMass β K hβ0 hβ1 t k := by
  cases k with
  | zero =>
    rw [mbpMass_zero]
    have hB : 1 ≤ branchingAux β K t 0 := one_le_branchingAux hβ0 hK ht zero_le_one
    have hle : (branchingAux β K t 0) ^ (-1 / β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hB (div_nonpos_of_nonpos_of_nonneg (by norm_num) hβ0.le)
    rw [mbpPGF_def]; linarith
  | succ m => dsimp [mbpMass]; exact div_nonneg measureReal_nonneg (by positivity)

private theorem hasSum_mbpMass_and_Icc {β K t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (ht : 0 ≤ t) :
    HasSum (mbpMass β K hβ0 hβ1 t) 1 ∧
      ∀ s ∈ Icc (-1) 1, HasSum (fun k ↦ mbpMass β K hβ0 hβ1 t k * s ^ k) (mbpPGF β K t s) := by
  have hB_cont : Continuous (branchingAux β K t) :=
    continuous_const.add (((continuous_const.mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hβ0.le))).div_const _)
  refine hasSum_one_and_Icc_of_hasSum_Ioo (mbpMass_nonneg hβ0 hβ1 hK ht) (fun s hs ↦ ?_)
    (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul
      (hB_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (branchingAux_pos hβ0 hK ht hs.2).ne')))
    (mbpPGF_one_right β K t)
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.negativeBinomialMeasure (1 + 1 / β) (mbpSuccessProb β K t)) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (by positivity)
      (mbpSuccessProb_pos hβ0 hK ht) (mbpSuccessProb_le_one hβ0 hK ht)
  let ν := mbpDerivLaw β K hβ0 hβ1 t
  let _ : IsProbabilityMeasure ν := by dsimp [ν, mbpDerivLaw]; infer_instance
  have hν_sum : Summable (fun m : ℕ ↦ ν.real {m}) := by
    simpa using (TauCeti.Probability.hasSum_pgf ν (t := (1 : ℝ)) (by norm_num)).summable
  have hu_lt_one : ∀ u ∈ uIcc (0 : ℝ) s, |u| < 1 := fun u hu ↦ by
    rcases abs_lt.mp hs with ⟨hs1, hs2⟩
    rcases mem_uIcc.mp hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hint_sum : HasSum (fun m : ℕ ↦ ∫ u in (0 : ℝ)..s, ν.real {m} * u ^ m)
      (∫ u in (0 : ℝ)..s, (branchingAux β K t u) ^ (-(1 + 1 / β))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ ν.real {m}) (fun m ↦ by fun_prop)
      (fun m ↦ Eventually.of_forall fun u hu ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hν_sum) intervalIntegrable_const
      (Eventually.of_forall fun u hu ↦ ?_)
    · have hu_abs : |u| ≤ 1 := (hu_lt_one u (uIoc_subset_uIcc hu)).le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, norm_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg u) hu_abs)
    · have hu_abs : |u| < 1 := hu_lt_one u (uIoc_subset_uIcc hu)
      rw [← pgf_mbpDerivLaw hβ0 hβ1 hK ht hu_abs]
      exact TauCeti.Probability.hasSum_pgf ν hu_abs.le
  have hcont_deriv : ContinuousOn (fun u ↦ (branchingAux β K t u) ^ (-(1 + 1 / β))) (uIcc 0 s) :=
    hB_cont.continuousOn.rpow_const fun u hu ↦
      Or.inl (branchingAux_pos hβ0 hK ht (abs_lt.mp (hu_lt_one u hu)).2.le).ne'
  have hftc : (∫ u in (0 : ℝ)..s, (branchingAux β K t u) ^ (-(1 + 1 / β))) =
      mbpPGF β K t s - mbpPGF β K t 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hasDerivAt_space_mbpPGF hβ0 hK ht (abs_lt.mp (hu_lt_one u hu)).2)
      hcont_deriv.intervalIntegrable
  rw [hftc] at hint_sum
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, mbpMass_zero, pow_zero, mul_one]
  refine hint_sum.congr_fun fun m ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
  dsimp [mbpMass, ν]; ring

/-- Normalization identity $\sum_{k=0}^\infty \mathbb{P}(X(t) = k) = 1$ for $0 < \beta \le 1$,
$K > 0$, and $t \ge 0$. -/
theorem hasSum_mbpMass {β K t : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (ht : 0 ≤ t) :
    HasSum (mbpMass β K hβ0 hβ1 t) 1 :=
  (hasSum_mbpMass_and_Icc hβ0 hβ1 hK ht).1

/-- The single-ancestor Markov branching process `PMF ℕ` at time $t \ge 0$ for $0 < \beta \le 1$
and $K > 0$. -/
def mbpPMF (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t) : PMF ℕ :=
  pmfOfRealMass (mbpMass β K hβ0 hβ1 t) (mbpMass_nonneg hβ0 hβ1 hK ht)
    (hasSum_mbpMass hβ0 hβ1 hK ht)

/-- Evaluation of `mbpPMF` at $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mbpPMF_apply (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) : mbpPMF β K hβ0 hβ1 hK t ht k = ENNReal.ofReal (mbpMass β K hβ0 hβ1 t k) := (rfl)

/-- The single-ancestor Markov branching process probability measure on $\mathbb{N}$ at time
$t \ge 0$ for $0 < \beta \le 1$ and $K > 0$. -/
def mbpLaw (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t) :
    Measure ℕ :=
  (mbpPMF β K hβ0 hβ1 hK t ht).toMeasure

/-- Definitional unfolding of `mbpLaw`. -/
theorem mbpLaw_def (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t) :
    mbpLaw β K hβ0 hβ1 hK t ht = (mbpPMF β K hβ0 hβ1 hK t ht).toMeasure := (rfl)

/-- `mbpLaw` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureMbpLaw (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (mbpLaw β K hβ0 hβ1 hK t ht) := by
  rw [mbpLaw_def]; infer_instance

/-- Singleton measure evaluation of `mbpLaw`. -/
@[simp, grind =]
theorem mbpLaw_singleton (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) : mbpLaw β K hβ0 hβ1 hK t ht {k} = ENNReal.ofReal (mbpMass β K hβ0 hβ1 t k) := by
  rw [mbpLaw_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k), mbpPMF_apply]

/-- Real singleton mass of `mbpLaw`. -/
@[simp, grind =]
theorem mbpLaw_real_singleton (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ)
    (ht : 0 ≤ t) (k : ℕ) : (mbpLaw β K hβ0 hβ1 hK t ht).real {k} = mbpMass β K hβ0 hβ1 t k := by
  rw [measureReal_def, mbpLaw_singleton, ENNReal.toReal_ofReal (mbpMass_nonneg hβ0 hβ1 hK ht k)]

/-- Probability generating function of `mbpLaw` on $s \in [-1, 1]$: $G_{X(t)}(s) = F(t, s)$. -/
theorem pgf_mbpLaw {β K t s : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (ht : 0 ≤ t)
    (hs : s ∈ Icc (-1) 1) :
    TauCeti.Probability.pgf id (mbpLaw β K hβ0 hβ1 hK t ht) s = mbpPGF β K t s := by
  rw [TauCeti.Probability.pgf_eq_tsum _ (abs_le.mpr hs)]; simp_rw [mbpLaw_real_singleton]
  exact ((hasSum_mbpMass_and_Icc hβ0 hβ1 hK ht).2 s hs).tsum_eq

/-- Parameter measurability in $t \in \mathbb{R}_{\ge 0}$ of the real singleton mass `mbpMass`. -/
theorem measurable_mbpMass (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (n : ℕ) :
    Measurable fun t : ℝ≥0 ↦ mbpMass β K hβ0 hβ1 (t : ℝ) n := by
  cases n with
  | zero => simp only [mbpMass_zero, mbpPGF_zero_right]; fun_prop
  | succ m =>
    have hprob : Measurable fun t : ℝ≥0 ↦ mbpSuccessProb β K (t : ℝ) := by
      unfold mbpSuccessProb; fun_prop
    have hnb : Measurable fun t : ℝ≥0 ↦
        TauCeti.Probability.negativeBinomialMeasure (1 + 1 / β) (mbpSuccessProb β K (t : ℝ)) :=
      TauCeti.Probability.measurable_negativeBinomialMeasure.comp (measurable_const.prodMk hprob)
    have hderiv_singleton : Measurable fun t : ℝ≥0 ↦ mbpDerivLaw β K hβ0 hβ1 (t : ℝ) {m} := by
      simp_rw [mbpDerivLaw, ProbabilityTheory.compoundRandomSumMeasure_apply]
      exact Measurable.tsum fun k ↦
        ((Measure.measurable_coe (measurableSet_singleton k)).comp hnb).mul measurable_const
    dsimp only [mbpMass, measureReal_def]
    exact hderiv_singleton.ennreal_toReal.div_const ((m : ℝ) + 1)

/-- Parameter measurability in $t \in \mathbb{R}_{\ge 0}$ of the `ENNReal`-valued singleton mass of
`mbpPMF`. -/
theorem measurable_mbpPMF_apply (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (n : ℕ) :
    Measurable fun t : ℝ≥0 ↦ (mbpPMF β K hβ0 hβ1 hK (t : ℝ) t.coe_nonneg n : ℝ≥0∞) := by
  simp_rw [mbpPMF_apply]; exact (measurable_mbpMass β K hβ0 hβ1 n).ennreal_ofReal

/-- Parameter measurability in $t \in \mathbb{R}_{\ge 0}$ of the `.toReal` singleton mass of
`mbpPMF`. -/
theorem measurable_mbpPMF_toReal (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (n : ℕ) :
    Measurable fun t : ℝ≥0 ↦ (mbpPMF β K hβ0 hβ1 hK (t : ℝ) t.coe_nonneg n).toReal :=
  (measurable_mbpPMF_apply β K hβ0 hβ1 hK n).ennreal_toReal

/-- At time $t = 0$, the single-ancestor MBP law is the unit point mass $\delta_1$. -/
@[simp, grind =]
theorem mbpLaw_zero_time (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) :
    mbpLaw β K hβ0 hβ1 hK 0 le_rfl = Measure.dirac 1 := by
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  rw [pgf_mbpLaw hβ0 hβ1 hK le_rfl ⟨hs.1.le, hs.2.le⟩, mbpPGF_zero_time,
    TauCeti.Probability.pgf_def]; simp

/-- Continuous-time Chapman–Kolmogorov branching semigroup identity for `mbpLaw`:
$\mathcal{L}(X(t_1 + t_2)) = \mathcal{C}(\mathcal{L}(X(t_1)), \mathcal{L}(X(t_2)))$. -/
theorem mbpLaw_add_time (β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₁₂ : 0 ≤ t₁ + t₂ := add_nonneg ht₁ ht₂) :
    mbpLaw β K hβ0 hβ1 hK (t₁ + t₂) ht₁₂ =
      ProbabilityTheory.compoundRandomSumMeasure
        (mbpLaw β K hβ0 hβ1 hK t₁ ht₁) (mbpLaw β K hβ0 hβ1 hK t₂ ht₂) := by
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun s hs ↦ ?_
  have hs_Icc : s ∈ Icc (-1) 1 := ⟨hs.1.le, hs.2.le⟩
  rw [pgf_mbpLaw hβ0 hβ1 hK ht₁₂ hs_Icc, ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ hs_Icc,
    pgf_mbpLaw hβ0 hβ1 hK ht₂ hs_Icc, pgf_mbpLaw hβ0 hβ1 hK ht₁ (mbpPGF_mem_Icc hβ0 hK ht₂ hs_Icc),
    mbpPGF_add_time hβ0 hK ht₁ ht₂ hs_Icc.2]

/-- The transformed immigration PGF integral representation
$\Phi(t, s) = \exp\left(-\theta \int_0^t (1 - F(u, s))^\gamma\,\mathrm{d}u\right)$. -/
def transformedPGF (θ γ β K t s : ℝ) : ℝ :=
  Real.exp (-θ * ∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ γ)

/-- Definitional unfolding of `transformedPGF`. -/
theorem transformedPGF_def (θ γ β K t s : ℝ) :
    transformedPGF θ γ β K t s =
      Real.exp (-θ * ∫ u in (0 : ℝ)..t, (1 - mbpPGF β K u s) ^ γ) := (rfl)

/-- Initial condition $\Phi(0, s) = 1$. -/
@[simp, grind =]
theorem transformedPGF_zero_time (θ γ β K s : ℝ) : transformedPGF θ γ β K 0 s = 1 := by
  simp [transformedPGF_def]

/-- Boundary condition $\Phi(t, 1) = 1$ whenever $\gamma > 0$. -/
@[simp, grind =]
theorem transformedPGF_one_right {θ γ β K t : ℝ} (hγ : 0 < γ) :
    transformedPGF θ γ β K t 1 = 1 := by simp [transformedPGF_def, Real.zero_rpow hγ.ne']

/-- Strict positivity $\Phi(t, s) > 0$. -/
theorem transformedPGF_pos (θ γ β K t s : ℝ) : 0 < transformedPGF θ γ β K t s := Real.exp_pos _

/-- Continuity on $[0, \infty)$ of the integrand $u \mapsto (1 - F(u, s))^\gamma$ for $\gamma > 0$,
$\beta > 0$, $K > 0$, and $s \le 1$. -/
theorem continuousOn_one_sub_mbpPGF_rpow {γ β K s : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K)
    (hs : s ≤ 1) : ContinuousOn (fun u ↦ (1 - mbpPGF β K u s) ^ γ) (Ici 0) := by
  have hB : Continuous (fun u : ℝ ↦ branchingAux β K u s) := by unfold branchingAux; fun_prop
  have h1F : ContinuousOn (fun u : ℝ ↦ 1 - mbpPGF β K u s) (Ici 0) := by
    simp_rw [mbpPGF_def, sub_sub_cancel]
    exact continuousOn_const.mul
      (hB.continuousOn.rpow_const fun u (hu : 0 ≤ u) ↦ Or.inl (branchingAux_pos hβ hK hu hs).ne')
  exact h1F.rpow_const fun _ _ ↦ Or.inr hγ.le

/-- Interval integrability of $u \mapsto (1 - F(u, s))^\gamma$ on $[0, t]$ for $\gamma > 0$,
$\beta > 0$, $K > 0$, $t \ge 0$, and $s \le 1$. -/
theorem intervalIntegrable_one_sub_mbpPGF_rpow {γ β K t s : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hK : 0 < K) (ht : 0 ≤ t) (hs : s ≤ 1) :
    IntervalIntegrable (fun u ↦ (1 - mbpPGF β K u s) ^ γ) volume 0 t :=
  ((continuousOn_one_sub_mbpPGF_rpow hγ hβ hK hs).mono
    (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).intervalIntegrable_of_Icc ht

end BranchingAndMBP

attribute [nolint defsWithUnderscore] branchingScale branchingAux rateRatio descFactorial
attribute [nolint defsWithUnderscore] ascFactorial sibuyaMass sibuyaPGF sibuyaPMF sibuyaLaw
attribute [nolint defsWithUnderscore] immInfGen discreteStablePGF discreteStableLaw offspringPGF
attribute [nolint defsWithUnderscore] offspringMass offspringPMF offspringLaw branchingInfGen
attribute [nolint defsWithUnderscore] mbpPGF mbpMass mbpPMF mbpLaw transformedPGF

end Papers.arxiv_2503_23180
