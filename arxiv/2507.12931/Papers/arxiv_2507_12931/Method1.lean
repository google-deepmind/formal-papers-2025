module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongze Tan, Yuchen Li, "Improving DAPO from
   a Mixed-Policy Perspective", arXiv:2507.12931 (v3), https://arxiv.org/abs/2507.12931v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Method 1: Mixed Policy with Off-Policy Guidance (Definitions and Equations 1–5)

This module formalizes Section 3.1 ("Method 1: Mixed Policy with Off-policy Guidance"),
Equations (1)–(5), of Hongze Tan and Yuchen Li, *"Improving DAPO from a Mixed-Policy
Perspective"* (`arXiv:2507.12931v3`, `main.tex`, lines 87–118), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_12931.batchMean`, `Papers.arxiv_2507_12931.batchVariance`,
  `Papers.arxiv_2507_12931.batchStd`: empirical mean, variance, and standard deviation of a
  finite sample batch of sequence rewards, abbreviating `ProbabilityTheory.sampleMean`,
  `ProbabilityTheory.sampleVariance`, and `ProbabilityTheory.sampleStdDev`.
* `Papers.arxiv_2507_12931.normalizedAdvantage`, `Papers.arxiv_2507_12931.tokenAdvantage`:
  batch-normalized sequence and token advantages $\hat{A}_{i,t} = \hat{A}_i$ and
  $\hat{B}_{j,t} = \hat{B}_j$, together with zero-mean, unit-variance, and positive affine
  invariance theorems.
* `Papers.arxiv_2507_12931.ppoClipInterval`, `Papers.arxiv_2507_12931.ppoClipSurrogate`:
  the PPO/DAPO clipped surrogate objective $\mathrm{CLIP}(r, A, \epsilon)$ and its pessimistic
  lower-bound, sign-split, and local differentiability properties.
* `Papers.arxiv_2507_12931.shapingFun`, `Papers.arxiv_2507_12931.shapingDeriv`:
  the off-policy shaping function $f(x) = \frac{x}{x + \gamma}$, its derivative
  $f'(x) = \frac{\gamma}{(x + \gamma)^2} > 0$, monotonicity, and range bounds on $[0, \infty)$.
* `Papers.arxiv_2507_12931.totalTokenCount`, `Papers.arxiv_2507_12931.tokenImportanceRatio`,
  `Papers.arxiv_2507_12931.onPolicyObjective`, `Papers.arxiv_2507_12931.offPolicyObjective`,
  `Papers.arxiv_2507_12931.mixedObjective1`: the token-normalized on-policy objective
  $J_{\mathrm{on}}(\theta)$, off-policy guided objective $J_{\mathrm{off}}(\theta)$, and
  Method 1 mixed objective $J_{\mathrm{Mix\_1}}(\theta) = \frac{1}{2} J_{\mathrm{on}}(\theta) +
  \frac{1}{2} J_{\mathrm{off}}(\theta)$.

## Source correspondence

* Section 3.1, Eqs. (1)–(2) (`main.tex` lines 96–102): `batchMean`, `batchVariance`, `batchStd`,
  `normalizedAdvantage`, `tokenAdvantage`, and their zero-sum, unit-variance, and affine
  invariance identities.
* Section 3.1, Eqs. (3)–(5) (`main.tex` lines 104–117): `ppoClipInterval`, `ppoClipSurrogate`,
  `shapingFun`, `shapingDeriv`, `totalTokenCount`, `tokenImportanceRatio`, `onPolicyObjective`,
  `offPolicyObjective`, and `mixedObjective1`.
-/

@[expose] public section

namespace Papers.arxiv_2507_12931

open scoped BigOperators ProbabilityTheory

/-! ### Section 3.1, Equations (1)–(2): Empirical Batch Statistics and Normalized Advantages -/

/-- The empirical mean
$\mathrm{mean}(\{R_k\}_{k \in \iota}) = \frac{1}{|\iota|} \sum_{k \in \iota} R_k$
of a finite batch of sequence rewards $R : \iota \to \mathbb{R}$, defined as
`ProbabilityTheory.sampleMean R`. -/
noncomputable abbrev batchMean {ι : Type*} [Fintype ι] (R : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean R

/-- Unfolding lemma for `batchMean`. -/
theorem batchMean_def {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    batchMean R = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, R k := by
  simp only [ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]

/-- The empirical variance
$\frac{1}{|\iota|} \sum_{k \in \iota} (R_k - \mathrm{mean}(R))^2$
of a finite batch of sequence rewards $R : \iota \to \mathbb{R}$, defined as
`ProbabilityTheory.sampleVariance R`. -/
noncomputable abbrev batchVariance {ι : Type*} [Fintype ι] (R : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleVariance R

/-- Unfolding lemma for `batchVariance`. -/
theorem batchVariance_def {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    batchVariance R = (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, (R k - batchMean R) ^ 2 := by
  simp only [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    div_eq_inv_mul]

/-- The empirical standard deviation $\mathrm{std}(\{R_k\}_{k \in \iota})$ of a finite batch of
sequence rewards $R : \iota \to \mathbb{R}$, defined as `ProbabilityTheory.sampleStdDev R`. -/
noncomputable abbrev batchStd {ι : Type*} [Fintype ι] (R : ι → ℝ) : ℝ :=
  ProbabilityTheory.sampleStdDev R

/-- Unfolding lemma for `batchStd`. -/
theorem batchStd_def {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    batchStd R = Real.sqrt (batchVariance R) :=
  ProbabilityTheory.sampleStdDev_def R

/-- The batch-normalized sequence advantage
$\hat{A}_i = \frac{R_i - \mathrm{mean}(R)}{\mathrm{std}(R)}$
for sample $i \in \iota$ in a finite batch with reward function $R : \iota \to \mathbb{R}$. -/
noncomputable def normalizedAdvantage {ι : Type*} [Fintype ι] (R : ι → ℝ) (i : ι) : ℝ :=
  (R i - batchMean R) / batchStd R

/-- Unfolding lemma for `normalizedAdvantage`. -/
theorem normalizedAdvantage_def {ι : Type*} [Fintype ι] (R : ι → ℝ) (i : ι) :
    normalizedAdvantage R i = (R i - batchMean R) / batchStd R :=
  rfl

/-- The token-level normalized advantage $\hat{A}_{i,t} = \hat{A}_i$ assigning the sequence-level
normalized advantage of sample $i$ to every token position $t$. -/
noncomputable def tokenAdvantage {ι : Type*} [Fintype ι] (R : ι → ℝ) (i : ι) (_t : ℕ) : ℝ :=
  normalizedAdvantage R i

/-- The token-level advantage at any token index $t$ equals the sequence-level normalized
advantage. -/
@[simp, grind =]
theorem tokenAdvantage_def {ι : Type*} [Fintype ι] (R : ι → ℝ) (i : ι) (t : ℕ) :
    tokenAdvantage R i t = normalizedAdvantage R i :=
  rfl

/-- The empirical batch variance is always non-negative. -/
theorem batchVariance_nonneg {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    0 ≤ batchVariance R :=
  ProbabilityTheory.sampleVariance_nonneg R

/-- The empirical batch standard deviation is always non-negative. -/
theorem batchStd_nonneg {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    0 ≤ batchStd R :=
  ProbabilityTheory.sampleStdDev_nonneg R

/-- The square of `batchStd R` equals `batchVariance R`. -/
@[grind =]
theorem sq_batchStd {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    batchStd R ^ 2 = batchVariance R :=
  ProbabilityTheory.sampleStdDev_sq R

/-- For a finite batch, the sum of centered rewards
$\sum_{k \in \iota} (R_k - \mathrm{mean}(R))$ vanishes. -/
theorem sum_sub_batchMean_eq_zero {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    ∑ k : ι, (R k - batchMean R) = 0 := by
  simpa only [ProbabilityTheory.centerVec_apply] using ProbabilityTheory.sum_centerVec R

/-- For a finite batch, the sum of batch-normalized advantages vanishes:
$\sum_{i \in \iota} \hat{A}_i = 0$. -/
theorem sum_normalizedAdvantage_eq_zero {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    ∑ i : ι, normalizedAdvantage R i = 0 := by
  simp only [normalizedAdvantage, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_sub_batchMean_eq_zero, zero_mul]

/-- For a finite batch, the empirical mean of the batch-normalized advantages vanishes. -/
@[grind =]
theorem batchMean_normalizedAdvantage_eq_zero {ι : Type*} [Fintype ι] (R : ι → ℝ) :
    batchMean (normalizedAdvantage R) = 0 := by
  rw [batchMean_def, sum_normalizedAdvantage_eq_zero, mul_zero]

/-- When the batch standard deviation is strictly positive, the sum of squares of the normalized
advantages equals the batch cardinality $|\iota|$. -/
theorem sum_sq_normalizedAdvantage_eq_card {ι : Type*} [Fintype ι] (R : ι → ℝ)
    (hstd : 0 < batchStd R) :
    ∑ i : ι, normalizedAdvantage R i ^ 2 = Fintype.card ι := by
  have hvar : batchVariance R ≠ 0 := by
    rw [← sq_batchStd]
    exact pow_ne_zero 2 hstd.ne'
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    intro hc
    apply hvar
    simp [batchVariance_def, hc]
  calc
    ∑ i : ι, normalizedAdvantage R i ^ 2
      = (∑ i : ι, (R i - batchMean R) ^ 2) / batchStd R ^ 2 := by
        simp only [normalizedAdvantage, div_pow, Finset.sum_div]
    _ = ((Fintype.card ι : ℝ) * batchVariance R) / batchVariance R := by
        rw [sq_batchStd, batchVariance_def, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
    _ = Fintype.card ι := mul_div_cancel_right₀ (Fintype.card ι : ℝ) hvar

/-- When the batch standard deviation is strictly positive on a nonempty batch, the empirical
variance of the normalized advantages equals $1$. -/
theorem batchVariance_normalizedAdvantage_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → ℝ)
    (hstd : 0 < batchStd R) :
    batchVariance (normalizedAdvantage R) = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [batchVariance_def, batchMean_normalizedAdvantage_eq_zero]
  simp only [sub_zero]
  rw [sum_sq_normalizedAdvantage_eq_card R hstd, inv_mul_cancel₀ hcard]

/-- When the batch standard deviation is strictly positive on a nonempty batch, the empirical
standard deviation of the normalized advantages equals $1$. -/
theorem batchStd_normalizedAdvantage_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → ℝ)
    (hstd : 0 < batchStd R) :
    batchStd (normalizedAdvantage R) = 1 := by
  rw [batchStd_def, batchVariance_normalizedAdvantage_eq_one R hstd, Real.sqrt_one]

/-- Shifting all rewards in a nonempty batch by a constant $c$ shifts `batchMean` by $c$. -/
theorem batchMean_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → ℝ) (c : ℝ) :
    batchMean (fun k ↦ R k + c) = batchMean R + c :=
  ProbabilityTheory.sampleMean_add_const R c

/-- Shifting all rewards in a batch by a constant leaves `batchVariance` invariant. -/
theorem batchVariance_add_const {ι : Type*} [Fintype ι] (R : ι → ℝ) (c : ℝ) :
    batchVariance (fun k ↦ R k + c) = batchVariance R :=
  ProbabilityTheory.sampleVariance_add_const R c

/-- Shifting all rewards in a batch by a constant leaves `batchStd` invariant. -/
theorem batchStd_add_const {ι : Type*} [Fintype ι] (R : ι → ℝ) (c : ℝ) :
    batchStd (fun k ↦ R k + c) = batchStd R :=
  ProbabilityTheory.sampleStdDev_add_const R c

/-- Shifting all rewards in a nonempty batch by a constant leaves `normalizedAdvantage`
invariant. -/
theorem normalizedAdvantage_add_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℝ) (c : ℝ) (i : ι) :
    normalizedAdvantage (fun k ↦ R k + c) i = normalizedAdvantage R i := by
  rw [normalizedAdvantage, batchMean_add_const, batchStd_add_const, add_sub_add_right_eq_sub,
    normalizedAdvantage]

/-- Scaling all rewards in a batch by $c$ scales `batchMean` by $c$. -/
theorem batchMean_const_mul {ι : Type*} [Fintype ι] (R : ι → ℝ) (c : ℝ) :
    batchMean (fun k ↦ c * R k) = c * batchMean R :=
  ProbabilityTheory.sampleMean_const_mul c R

/-- Scaling all rewards in a batch by $c$ scales `batchVariance` by $c^2$. -/
theorem batchVariance_const_mul {ι : Type*} [Fintype ι] (R : ι → ℝ) (c : ℝ) :
    batchVariance (fun k ↦ c * R k) = c ^ 2 * batchVariance R :=
  ProbabilityTheory.sampleVariance_const_mul c R

/-- Scaling all rewards in a batch by a non-negative constant $c \ge 0$ scales `batchStd` by $c$. -/
theorem batchStd_const_mul {ι : Type*} [Fintype ι] (R : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    batchStd (fun k ↦ c * R k) = c * batchStd R := by
  simp only [ProbabilityTheory.sampleStdDev_const_mul, abs_of_nonneg hc]

/-- Scaling all rewards in a batch by a strictly positive constant $c > 0$ leaves
`normalizedAdvantage` invariant. -/
theorem normalizedAdvantage_const_mul {ι : Type*} [Fintype ι] (R : ι → ℝ) {c : ℝ}
    (hc : 0 < c) (i : ι) :
    normalizedAdvantage (fun k ↦ c * R k) i = normalizedAdvantage R i := by
  rw [normalizedAdvantage, batchMean_const_mul, batchStd_const_mul R hc.le, ← mul_sub,
    mul_div_mul_left _ _ hc.ne', normalizedAdvantage]

/-! ### Section 3.1, Equations (3)–(4): PPO Clipping and Off-Policy Shaping Function -/

/-- Projection of an importance sampling ratio $r$ onto the clipping interval
$[1 - \epsilon, 1 + \epsilon]$, defined as $\max(1 - \epsilon, \min(1 + \epsilon, r))$. -/
def ppoClipInterval (ε r : ℝ) : ℝ :=
  max (1 - ε) (min (1 + ε) r)

/-- Unfolding lemma for `ppoClipInterval`. -/
theorem ppoClipInterval_def (ε r : ℝ) :
    ppoClipInterval ε r = max (1 - ε) (min (1 + ε) r) :=
  rfl

/-- The PPO/DAPO clipped surrogate function
$\mathrm{CLIP}(r, A, \epsilon) = \min(r A, \mathrm{clip}(r, 1 - \epsilon, 1 + \epsilon) A)$. -/
def ppoClipSurrogate (r A ε : ℝ) : ℝ :=
  min (r * A) (ppoClipInterval ε r * A)

/-- Unfolding lemma for `ppoClipSurrogate`. -/
theorem ppoClipSurrogate_def (r A ε : ℝ) :
    ppoClipSurrogate r A ε = min (r * A) (ppoClipInterval ε r * A) :=
  rfl

/-- For $\epsilon \ge 0$, `ppoClipInterval ε r` lies in $[1 - \epsilon, 1 + \epsilon]$. -/
theorem ppoClipInterval_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (r : ℝ) :
    ppoClipInterval ε r ∈ Set.Icc (1 - ε) (1 + ε) := by
  unfold ppoClipInterval
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith

/-- If $r \in [1 - \epsilon, 1 + \epsilon]$, then `ppoClipInterval ε r = r`. -/
theorem ppoClipInterval_eq_self {ε r : ℝ} (hr : r ∈ Set.Icc (1 - ε) (1 + ε)) :
    ppoClipInterval ε r = r := by
  unfold ppoClipInterval
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Inside the trust region $r \in [1 - \epsilon, 1 + \epsilon]$, the clipped surrogate equals the
unclipped product $r A$. -/
theorem ppoClipSurrogate_eq_mul_of_mem_Icc {ε r : ℝ}
    (hr : r ∈ Set.Icc (1 - ε) (1 + ε)) (A : ℝ) :
    ppoClipSurrogate r A ε = r * A := by
  rw [ppoClipSurrogate, ppoClipInterval_eq_self hr, min_self]

/-- The clipped surrogate is always a pessimistic lower bound on the unclipped objective $r A$. -/
theorem ppoClipSurrogate_le_mul (r A ε : ℝ) :
    ppoClipSurrogate r A ε ≤ r * A :=
  min_le_left _ _

/-- For non-negative advantage $A \ge 0$ and $\epsilon \ge 0$, the clipped surrogate simplifies to
$\min(r, 1 + \epsilon) A$. -/
theorem ppoClipSurrogate_of_nonneg {r A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) :
    ppoClipSurrogate r A ε = min r (1 + ε) * A := by
  unfold ppoClipSurrogate ppoClipInterval
  rcases le_total r (1 + ε) with hr₁ | hr₁
  · rw [min_eq_right hr₁, min_eq_left hr₁, min_eq_left]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA
  · have h1 : 1 - ε ≤ 1 + ε := by linarith
    rw [min_eq_left hr₁, max_eq_right h1, min_eq_right hr₁, min_eq_right]
    exact mul_le_mul_of_nonneg_right hr₁ hA

/-- For non-positive advantage $A \le 0$ and $\epsilon \ge 0$, the clipped surrogate simplifies to
$\max(r, 1 - \epsilon) A$. -/
theorem ppoClipSurrogate_of_nonpos {r A ε : ℝ} (hA : A ≤ 0) (hε : 0 ≤ ε) :
    ppoClipSurrogate r A ε = max r (1 - ε) * A := by
  unfold ppoClipSurrogate ppoClipInterval
  rcases le_total (1 - ε) r with hr₀ | hr₀
  · rw [max_eq_left hr₀]
    have hmin : 1 - ε ≤ min (1 + ε) r := le_min (by linarith) hr₀
    rw [max_eq_right hmin, min_eq_left]
    exact mul_le_mul_of_nonpos_right (min_le_right _ _) hA
  · rw [max_eq_right hr₀]
    have hmin : min (1 + ε) r = r := min_eq_right (by linarith)
    rw [hmin, max_eq_left hr₀, min_eq_right]
    exact mul_le_mul_of_nonpos_right hr₀ hA

/-- If an importance ratio function $r : \mathbb{R} \to \mathbb{R}$ is differentiable at $\theta$
with derivative $r'$ and lies strictly inside the clipping interval $(1 - \epsilon, 1 + \epsilon)$
at $\theta$, then $\theta \mapsto \mathrm{CLIP}(r(\theta), A, \epsilon)$ has derivative $r' A$ at
$\theta$. -/
theorem hasDerivAt_ppoClipSurrogate_comp {r : ℝ → ℝ} {r' θ A ε : ℝ}
    (hr_deriv : HasDerivAt r r' θ) (hr_mem : r θ ∈ Set.Ioo (1 - ε) (1 + ε)) :
    HasDerivAt (fun x ↦ ppoClipSurrogate (r x) A ε) (r' * A) θ := by
  have h_ev : (fun x ↦ ppoClipSurrogate (r x) A ε) =ᶠ[nhds θ] (fun x ↦ r x * A) := by
    have h_open : IsOpen (Set.Ioo (1 - ε) (1 + ε)) := isOpen_Ioo
    have h_pre : ∀ᶠ x in nhds θ, r x ∈ Set.Ioo (1 - ε) (1 + ε) :=
      hr_deriv.continuousAt.eventually (h_open.mem_nhds hr_mem)
    filter_upwards [h_pre] with x hx
    exact ppoClipSurrogate_eq_mul_of_mem_Icc ⟨hx.1.le, hx.2.le⟩ A
  exact (hr_deriv.mul_const A).congr_of_eventuallyEq h_ev

/-- The off-policy importance-ratio shaping function
$f_\gamma(x) = \frac{x}{x + \gamma}$. -/
noncomputable def shapingFun (γ x : ℝ) : ℝ :=
  x / (x + γ)

/-- Unfolding lemma for `shapingFun`. -/
theorem shapingFun_def (γ x : ℝ) :
    shapingFun γ x = x / (x + γ) :=
  rfl

/-- The derivative $f'_\gamma(x) = \frac{\gamma}{(x + \gamma)^2}$ of the off-policy shaping
function $f_\gamma(x) = \frac{x}{x + \gamma}$. -/
noncomputable def shapingDeriv (γ x : ℝ) : ℝ :=
  γ / (x + γ) ^ 2

/-- Unfolding lemma for `shapingDeriv`. -/
theorem shapingDeriv_def (γ x : ℝ) :
    shapingDeriv γ x = γ / (x + γ) ^ 2 :=
  rfl

/-- At $x = 0$, the off-policy shaping function vanishes. -/
@[simp, grind =]
theorem shapingFun_zero (γ : ℝ) :
    shapingFun γ 0 = 0 := by
  simp [shapingFun]

/-- For $x + \gamma \ne 0$, the shaping function $f_\gamma(x) = \frac{x}{x + \gamma}$ has
derivative $f'_\gamma(x) = \frac{\gamma}{(x + \gamma)^2}$ at $x$. -/
theorem hasDerivAt_shapingFun {γ x : ℝ} (h : x + γ ≠ 0) :
    HasDerivAt (shapingFun γ) (shapingDeriv γ x) x := by
  unfold shapingFun shapingDeriv
  have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y : ℝ ↦ y + γ) 1 x := by
    simpa using (hasDerivAt_id x).add_const γ
  convert h1.div h2 h using 1
  ring

/-- For $x + \gamma \ne 0$, `deriv (shapingFun γ) x = shapingDeriv γ x`. -/
theorem deriv_shapingFun {γ x : ℝ} (h : x + γ ≠ 0) :
    deriv (shapingFun γ) x = shapingDeriv γ x :=
  (hasDerivAt_shapingFun h).deriv

/-- For $\gamma > 0$ and $x + \gamma \ne 0$, the derivative
$f'_\gamma(x) = \frac{\gamma}{(x + \gamma)^2}$ is strictly positive. -/
theorem shapingDeriv_pos {γ x : ℝ} (hγ : 0 < γ) (h : x + γ ≠ 0) :
    0 < shapingDeriv γ x :=
  div_pos hγ (sq_pos_of_ne_zero h)

/-- For $\gamma > 0$, the shaping function $f_\gamma(x) = \frac{x}{x + \gamma}$ is strictly
increasing on $[0, \infty)$. -/
theorem shapingFun_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (shapingFun γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hxγ : 0 < x + γ := by linarith
  have hyγ : 0 < y + γ := by linarith
  unfold shapingFun
  rw [div_lt_div_iff₀ hxγ hyγ]
  nlinarith

/-- For $\gamma > 0$ and $x \ge 0$, the shaping function satisfies $0 \le f_\gamma(x)$. -/
theorem shapingFun_nonneg {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    0 ≤ shapingFun γ x :=
  div_nonneg hx (by linarith)

/-- For $\gamma > 0$ and $x \ge 0$, the shaping function satisfies $f_\gamma(x) < 1$. -/
theorem shapingFun_lt_one {γ x : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) :
    shapingFun γ x < 1 := by
  unfold shapingFun
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-! ### Section 3.1, Equations (3)–(5): Method 1 Objectives -/

/-- The total token count $\sum_{i \in \iota} |u_i|$ across a finite batch of sequences with length
function $\mathrm{len} : \iota \to \mathbb{N}$. -/
def totalTokenCount {ι : Type*} [Fintype ι] (len : ι → ℕ) : ℕ :=
  ∑ i : ι, len i

/-- Unfolding lemma for `totalTokenCount`. -/
theorem totalTokenCount_def {ι : Type*} [Fintype ι] (len : ι → ℕ) :
    totalTokenCount len = ∑ i : ι, len i :=
  rfl

/-- The token-level importance sampling ratio
$\frac{\pi_{\mathrm{new}}(\theta, i, t)}{\pi_{\mathrm{ref}}(\theta_{\mathrm{ref}}, i, t)}$
for sample $i$ at token position $t$. -/
noncomputable def tokenImportanceRatio {Θ ι : Type*}
    (π_new π_ref : Θ → ι → ℕ → ℝ) (θ θ_ref : Θ) (i : ι) (t : ℕ) : ℝ :=
  π_new θ i t / π_ref θ_ref i t

/-- Unfolding lemma for `tokenImportanceRatio`. -/
theorem tokenImportanceRatio_def {Θ ι : Type*}
    (π_new π_ref : Θ → ι → ℕ → ℝ) (θ θ_ref : Θ) (i : ι) (t : ℕ) :
    tokenImportanceRatio π_new π_ref θ θ_ref i t = π_new θ i t / π_ref θ_ref i t :=
  rfl

/-- The token-normalized on-policy DAPO clipped objective
$J_{\mathrm{on}}(\theta) = \frac{1}{\sum_{i} |u_i|} \sum_{i} \sum_{t < |u_i|}
\mathrm{CLIP}(r^{(1)}_{i,t}(\theta), \hat{A}_i, \epsilon)$. -/
noncomputable def onPolicyObjective {Θ ι : Type*} [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_old : Θ → ι → ℕ → ℝ) (θ_old : Θ) (ε : ℝ) (θ : Θ) : ℝ :=
  (totalTokenCount len : ℝ)⁻¹ *
    ∑ i : ι, ∑ t ∈ Finset.range (len i),
      ppoClipSurrogate (tokenImportanceRatio π_on π_old θ θ_old i t)
        (normalizedAdvantage R i) ε

/-- Unfolding lemma for `onPolicyObjective`. -/
theorem onPolicyObjective_def {Θ ι : Type*} [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_old : Θ → ι → ℕ → ℝ) (θ_old : Θ) (ε : ℝ) (θ : Θ) :
    onPolicyObjective len R π_on π_old θ_old ε θ =
      (totalTokenCount len : ℝ)⁻¹ *
        ∑ i : ι, ∑ t ∈ Finset.range (len i),
          ppoClipSurrogate (tokenImportanceRatio π_on π_old θ θ_old i t)
            (normalizedAdvantage R i) ε :=
  rfl

/-- The token-normalized off-policy guided objective
$J_{\mathrm{off}}(\theta) = \frac{1}{\sum_{j} |v_j|} \sum_{j} \sum_{t < |v_j|}
f_\gamma(\hat{r}_{j,t}(\theta, \phi)) \cdot \hat{B}_j$. -/
noncomputable def offPolicyObjective {Θ ι : Type*} [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_guide : Θ → ι → ℕ → ℝ) (φ : Θ) (γ : ℝ) (θ : Θ) : ℝ :=
  (totalTokenCount len : ℝ)⁻¹ *
    ∑ j : ι, ∑ t ∈ Finset.range (len j),
      shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
        normalizedAdvantage R j

/-- Unfolding lemma for `offPolicyObjective`. -/
theorem offPolicyObjective_def {Θ ι : Type*} [Fintype ι]
    (len : ι → ℕ) (R : ι → ℝ) (π_on π_guide : Θ → ι → ℕ → ℝ) (φ : Θ) (γ : ℝ) (θ : Θ) :
    offPolicyObjective len R π_on π_guide φ γ θ =
      (totalTokenCount len : ℝ)⁻¹ *
        ∑ j : ι, ∑ t ∈ Finset.range (len j),
          shapingFun γ (tokenImportanceRatio π_on π_guide θ φ j t) *
            normalizedAdvantage R j :=
  rfl

/-- The Method 1 mixed-policy objective
$J_{\mathrm{Mix\_1}}(\theta) = \frac{1}{2} J_{\mathrm{on}}(\theta) +
\frac{1}{2} J_{\mathrm{off}}(\theta)$ combining the on-policy clipped objective and the
off-policy guided objective with equal weights. -/
noncomputable def mixedObjective1 {Θ ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : Θ → ι_on → ℕ → ℝ) (θ_old : Θ) (ε : ℝ)
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (π_on_off π_guide : Θ → ι_off → ℕ → ℝ) (φ : Θ)
    (γ : ℝ) (θ : Θ) : ℝ :=
  (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
    (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ θ

/-- Unfolding lemma for `mixedObjective1`. -/
theorem mixedObjective1_def {Θ ι_on ι_off : Type*} [Fintype ι_on] [Fintype ι_off]
    (len_on : ι_on → ℕ) (R_on : ι_on → ℝ) (π_on π_old : Θ → ι_on → ℕ → ℝ) (θ_old : Θ) (ε : ℝ)
    (len_off : ι_off → ℕ) (R_off : ι_off → ℝ) (π_on_off π_guide : Θ → ι_off → ℕ → ℝ) (φ : Θ)
    (γ : ℝ) (θ : Θ) :
    mixedObjective1 len_on R_on π_on π_old θ_old ε len_off R_off π_on_off π_guide φ γ θ =
      (1 / 2 : ℝ) * onPolicyObjective len_on R_on π_on π_old θ_old ε θ +
        (1 / 2 : ℝ) * offPolicyObjective len_off R_off π_on_off π_guide φ γ θ :=
  rfl

end Papers.arxiv_2507_12931
