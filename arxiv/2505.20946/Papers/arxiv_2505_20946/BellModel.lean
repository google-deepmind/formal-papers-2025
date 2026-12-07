module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caner Tanış, Yasin Asar, "Almost Unbiased
   Liu Type Estimator in Bell Regression Model: Theory, Simulation and Application",
   arXiv:2505.20946, https://arxiv.org/abs/2505.20946v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Bell Distribution and Bell Generalized Linear Model

Formalizes Section 2 (`\ref{sec:bell}`) of Tanış and Asar (`arXiv:2505.20946`):

- **Bell distribution**: Dobinski's series representation for the Bell numbers `Nat.bell`, the
  one-parameter Bell probability mass function $P(Y = y \mid \tau)$ with mean $\tau e^\tau$ and
  variance $\tau(1+\tau)e^\tau$, its Lambert-$W_0$ mean reparameterization $\tau = W_0(\mu)$
  (`Real.lambertW`), and strict overdispersion $\mathrm{Var}(Y) = \mu(1 + W_0(\mu)) > \mu$ for
  $\mu > 0$.
- **Bell regression model and IRLS maximum likelihood**: Link function relation
  $g(\mu_i) = \eta_i = x_i^\top \beta$, log-likelihood, score vector, Fisher information matrix
  $K(\beta) = X^\top W X$, Fisher scoring / IRLS update step, and final-iteration IRLS MLE formula.
- **Canonical orthogonal parameterization**: Spectral decomposition
  $Q^\top X^\top \widehat{W} X Q = \Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_p)$ with
  $\lambda_j > 0$ and orthogonal $Q$, canonical parameter $\alpha = Q^\top \beta$, and the
  scalar MSE formula $\mathrm{MSE}(\hat{\beta}_{\mathrm{MLE}}) = \mathrm{tr}(V^{-1}) =
  \sum_j \lambda_j^{-1}$.

## Main declarations

- `Papers.arxiv_2505_20946.dobinskiTerm`, `Papers.arxiv_2505_20946.dobinski_bell_eq`:
  Dobinski's series $B_y = e^{-1} \sum_{k=0}^\infty k^y / k!$ for `Nat.bell y`.
- `Papers.arxiv_2505_20946.bellPmfVal`, `Papers.arxiv_2505_20946.hasSum_bellPmfVal`,
  `Papers.arxiv_2505_20946.bellPMF`: Bell probability mass function on `ℕ` for $\tau \ge 0$.
- `Papers.arxiv_2505_20946.bellMean`, `Papers.arxiv_2505_20946.bellVariance`,
  `Papers.arxiv_2505_20946.bellMeanPmfVal`, `Papers.arxiv_2505_20946.bellMeanOfMu`,
  `Papers.arxiv_2505_20946.bellVarianceOfMu`,
  `Papers.arxiv_2505_20946.bellMeanOfMu_lt_bellVarianceOfMu`: mean, variance, Lambert-$W_0$
  reparameterization, and strict overdispersion for $\mu > 0$.
- `Papers.arxiv_2505_20946.bellLogLik`, `Papers.arxiv_2505_20946.bellVarianceWeight`,
  `Papers.arxiv_2505_20946.bellScore`, `Papers.arxiv_2505_20946.bellFisherInfo`,
  `Papers.arxiv_2505_20946.irlsModifiedResponse`, `Papers.arxiv_2505_20946.fisherScoringStep`,
  `Papers.arxiv_2505_20946.bellMleEstimate`: Bell GLM log-likelihood, score, Fisher information,
  and IRLS MLE equations.
- `Papers.arxiv_2505_20946.BellSpectralSetup`, `Papers.arxiv_2505_20946.mseMle`,
  `Papers.arxiv_2505_20946.mseMle_eq_sum`: canonical orthogonal spectral setup and scalar MSE of
  the MLE.

## Source correspondence

From `main.tex` (`arXiv:2505.20946`):

- Section 2 (`\label{sec:bell}`, Eqs. (1)–(3)): `dobinski_bell_eq`, `bellPmfVal`,
  `hasSum_bellPmfVal`, `bellPMF`, `bellMean`, `bellVariance`.
- Section 2 (`\label{bell:pmf}`, Eqs. (4)–(6)): `bellMeanPmfVal`, `bellMeanOfMu`,
  `bellVarianceOfMu`, `bellMean_lambertW`, `bellVariance_lambertW`,
  `bellMeanOfMu_lt_bellVarianceOfMu`.
- Section 2: `bellLogLik`,
  `bellVarianceWeight`, `bellScore`, `bellFisherInfo`, `irlsModifiedResponse`,
  `fisherScoringStep`, `bellMleEstimate`, `BellSpectralSetup`, `mseMle`, `mseMle_eq_sum`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 statement discrepancies).
-/

@[expose] public section

open scoped Matrix BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_20946

/-! ### Dobinski's Formula and the Bell Distribution -/

/-- The $k$-th term $k^y / k!$ in Dobinski's series for the $y$-th Bell number. -/
noncomputable def dobinskiTerm (y k : ℕ) : ℝ :=
  (k : ℝ) ^ y / (k.factorial : ℝ)

lemma dobinskiTerm_def (y k : ℕ) :
    dobinskiTerm y k = (k : ℝ) ^ y / (k.factorial : ℝ) := rfl

lemma dobinskiTerm_nonneg (y k : ℕ) : 0 ≤ dobinskiTerm y k := by
  unfold dobinskiTerm
  positivity

private lemma summable_dobinskiTerm (y : ℕ) : Summable (dobinskiTerm y) := by
  have hdom : Summable (fun k : ℕ ↦ (y.factorial : ℝ) * ((Real.exp 1) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (Real.exp 1)).mul_left (y.factorial : ℝ)
  refine hdom.of_nonneg_of_le (dobinskiTerm_nonneg y) fun k ↦ ?_
  have hpow : (k : ℝ) ^ y / (y.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) y
  have hpow' : (k : ℝ) ^ y ≤ (y.factorial : ℝ) * (Real.exp 1) ^ k := by
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr y.factorial_pos)).mp hpow
    have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, mul_comm] at hmul
    exact hmul
  rw [dobinskiTerm_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hpow' (Nat.cast_nonneg _)

private lemma dobinski_sum_zero :
    Real.exp (-1) * ∑' k : ℕ, dobinskiTerm 0 k = 1 := by
  have hexp : ∑' k : ℕ, dobinskiTerm 0 k = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun k ↦ ?_
    simp [dobinskiTerm]
  rw [hexp, ← Real.exp_add]
  simp

private lemma dobinski_sum_succ (y : ℕ) :
    Real.exp (-1) * ∑' k : ℕ, dobinskiTerm (y + 1) k =
      ∑ i ∈ Finset.Iic y,
        (Nat.choose y i : ℝ) * (Real.exp (-1) * ∑' k : ℕ, dobinskiTerm (y - i) k) := by
  have hshift : ∑' k : ℕ, dobinskiTerm (y + 1) k = ∑' m : ℕ, dobinskiTerm (y + 1) (m + 1) := by
    rw [(summable_dobinskiTerm (y + 1)).tsum_eq_zero_add]
    simp [dobinskiTerm]
  have hterm : ∀ m : ℕ, dobinskiTerm (y + 1) (m + 1) =
      ∑ i ∈ Finset.Iic y, (Nat.choose y i : ℝ) * dobinskiTerm (y - i) m := by
    intro m
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.succ_ne_zero
    rw [dobinskiTerm_def, pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m + 1 : ℕ) : ℝ),
      mul_div_mul_right (((m + 1 : ℕ) : ℝ) ^ y) (m.factorial : ℝ) hm_ne]
    have hbin : ((m + 1 : ℕ) : ℝ) ^ y =
        ∑ i ∈ Finset.Iic y, (Nat.choose y i : ℝ) * (m : ℝ) ^ (y - i) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, add_pow, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_comm]
    rw [hbin, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dobinskiTerm_def, div_eq_mul_inv, mul_assoc]
  rw [hshift]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun i _ ↦ (summable_dobinskiTerm (y - i)).mul_left _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_mul_left]
  ring

/-- **Dobinski's formula** (Section 2, Eq. following (1)):
$B_y = e^{-1} \sum_{k=0}^\infty \frac{k^y}{k!}$ for every $y \in \mathbb{N}$. -/
theorem dobinski_bell_eq (y : ℕ) :
    (Nat.bell y : ℝ) = Real.exp (-1) * ∑' k : ℕ, (k : ℝ) ^ y / (k.factorial : ℝ) := by
  change (Nat.bell y : ℝ) = Real.exp (-1) * ∑' k : ℕ, dobinskiTerm y k
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    cases y with
    | zero =>
      simp [dobinski_sum_zero]
    | succ n =>
      rw [Nat.bell_succ, Nat.cast_sum, dobinski_sum_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i)
      rw [Nat.cast_mul, ih (n - i) hlt]

/-- Probability mass function formula for the Bell distribution with parameter $\tau \in \mathbb{R}$
at $y \in \mathbb{N}$ (Section 2, Eq. (1)):
$$P(Y = y \mid \tau) = \frac{\tau^y \exp(-\exp(\tau) + 1) B_y}{y!}.$$ -/
noncomputable def bellPmfVal (τ : ℝ) (y : ℕ) : ℝ :=
  τ ^ y * Real.exp (-Real.exp τ + 1) * (Nat.bell y : ℝ) / (y.factorial : ℝ)

lemma bellPmfVal_def (τ : ℝ) (y : ℕ) :
    bellPmfVal τ y =
      τ ^ y * Real.exp (-Real.exp τ + 1) * (Nat.bell y : ℝ) / (y.factorial : ℝ) := rfl

lemma bellPmfVal_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (y : ℕ) : 0 ≤ bellPmfVal τ y := by
  unfold bellPmfVal
  positivity

private noncomputable def bellInnerTerm (τ : ℝ) (y k : ℕ) : ℝ :=
  Real.exp (-Real.exp τ) * ((τ * (k : ℝ)) ^ y / (y.factorial : ℝ) / (k.factorial : ℝ))

private lemma bellInnerTerm_eq_dobinski (τ : ℝ) (y k : ℕ) :
    bellInnerTerm τ y k =
      (Real.exp (-Real.exp τ) * τ ^ y / (y.factorial : ℝ)) * dobinskiTerm y k := by
  simp only [bellInnerTerm, dobinskiTerm_def, mul_pow]
  ring

private lemma bellInnerTerm_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (y k : ℕ) :
    0 ≤ bellInnerTerm τ y k := by
  unfold bellInnerTerm
  positivity

private lemma summable_bellInnerRow {τ : ℝ} (y : ℕ) :
    Summable (fun k : ℕ ↦ bellInnerTerm τ y k) := by
  simpa [bellInnerTerm_eq_dobinski] using (summable_dobinskiTerm y).mul_left _

private lemma summable_bellInnerCol {τ : ℝ} (k : ℕ) :
    Summable (fun y : ℕ ↦ bellInnerTerm τ y k) := by
  have h1 : Summable (fun y : ℕ ↦
      (Real.exp (-Real.exp τ) / (k.factorial : ℝ)) *
        ((τ * (k : ℝ)) ^ y / (y.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (τ * (k : ℝ))).mul_left _
  refine h1.congr fun y ↦ ?_
  simp only [bellInnerTerm]
  ring

private lemma tsum_bellInnerCol (τ : ℝ) (k : ℕ) :
    (∑' y : ℕ, bellInnerTerm τ y k) =
      Real.exp (-Real.exp τ) * ((Real.exp τ) ^ k / (k.factorial : ℝ)) := by
  have hfn : (fun y : ℕ ↦ bellInnerTerm τ y k) =
      fun y : ℕ ↦ (Real.exp (-Real.exp τ) / (k.factorial : ℝ)) *
        ((τ * (k : ℝ)) ^ y / (y.factorial : ℝ)) := by
    ext y; simp only [bellInnerTerm]; ring
  have hexp : ∑' y : ℕ, (τ * (k : ℝ)) ^ y / (y.factorial : ℝ) = Real.exp (τ * (k : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hfn, tsum_mul_left, hexp, mul_comm τ (k : ℝ), Real.exp_nat_mul]
  ring

/-- The Bell probability mass function values sum to $1$ over $y \in \mathbb{N}$ for every
$\tau \ge 0$ (Section 2, Eq. (1)). -/
theorem hasSum_bellPmfVal {τ : ℝ} (hτ : 0 ≤ τ) : HasSum (bellPmfVal τ) 1 := by
  have hrow_sum : ∀ y : ℕ, (∑' k : ℕ, bellInnerTerm τ y k) = bellPmfVal τ y := by
    intro y
    simp_rw [bellInnerTerm_eq_dobinski, tsum_mul_left]
    have hd := dobinski_bell_eq y
    change (Nat.bell y : ℝ) = Real.exp (-1) * ∑' k : ℕ, dobinskiTerm y k at hd
    have hbell : ∑' k : ℕ, dobinskiTerm y k = Real.exp 1 * (Nat.bell y : ℝ) := by
      calc
        ∑' k : ℕ, dobinskiTerm y k
          = (Real.exp 1 * Real.exp (-1)) * ∑' k : ℕ, dobinskiTerm y k := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp 1 * (Real.exp (-1) * ∑' k : ℕ, dobinskiTerm y k) := by ring
        _ = Real.exp 1 * (Nat.bell y : ℝ) := by rw [← hd]
    rw [hbell, bellPmfVal_def, Real.exp_add]
    ring
  have hcol_sum : (∑' k : ℕ, ∑' y : ℕ, bellInnerTerm τ y k) = 1 := by
    simp_rw [tsum_bellInnerCol, tsum_mul_left]
    have hexp2 : ∑' k : ℕ, (Real.exp τ) ^ k / (k.factorial : ℝ) = Real.exp (Real.exp τ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp2, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have henn : ∑' y : ℕ, ENNReal.ofReal (bellPmfVal τ y) = 1 := by
    have h1 : ∀ y : ℕ, ENNReal.ofReal (bellPmfVal τ y) =
        ∑' k : ℕ, ENNReal.ofReal (bellInnerTerm τ y k) := by
      intro y
      rw [← hrow_sum y,
        ENNReal.ofReal_tsum_of_nonneg (bellInnerTerm_nonneg hτ y) (summable_bellInnerRow y)]
    have h2 : ∀ k : ℕ, (∑' y : ℕ, ENNReal.ofReal (bellInnerTerm τ y k)) =
        ENNReal.ofReal (∑' y : ℕ, bellInnerTerm τ y k) := by
      intro k
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ bellInnerTerm_nonneg hτ y k)
        (summable_bellInnerCol k)]
    have hcol_nonneg : ∀ k : ℕ, 0 ≤ ∑' y : ℕ, bellInnerTerm τ y k := fun k ↦
      tsum_nonneg (fun y ↦ bellInnerTerm_nonneg hτ y k)
    have hcol_summ : Summable (fun k : ℕ ↦ ∑' y : ℕ, bellInnerTerm τ y k) := by
      simp_rw [tsum_bellInnerCol]
      exact (Real.summable_pow_div_factorial (Real.exp τ)).mul_left _
    simp_rw [h1]
    rw [tsum_comm]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hcol_nonneg hcol_summ, hcol_sum, ENNReal.ofReal_one]
  have hsumm : Summable (bellPmfVal τ) := by
    have hne : (∑' y : ℕ, ENNReal.ofNNReal ⟨bellPmfVal τ y, bellPmfVal_nonneg hτ y⟩) ≠ ⊤ := by
      have heq : (fun y : ℕ ↦ ENNReal.ofNNReal ⟨bellPmfVal τ y, bellPmfVal_nonneg hτ y⟩) =
          fun y : ℕ ↦ ENNReal.ofReal (bellPmfVal τ y) := by
        ext y; exact (ENNReal.ofReal_eq_coe_nnreal (bellPmfVal_nonneg hτ y)).symm
      rw [heq, henn]
      exact ENNReal.one_ne_top
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)
  have htsum : ∑' y : ℕ, bellPmfVal τ y = 1 := by
    rw [← ENNReal.ofReal_eq_one, ENNReal.ofReal_tsum_of_nonneg (bellPmfVal_nonneg hτ) hsumm, henn]
  rw [← htsum]
  exact hsumm.hasSum

/-- The Bell distribution as a canonical `PMF ℕ` for any $\tau \ge 0$ (Section 2, Eq. (1)). -/
noncomputable def bellPMF (τ : ℝ) (hτ : 0 ≤ τ) : PMF ℕ :=
  ⟨fun y ↦ ENNReal.ofReal (bellPmfVal τ y), by
    have htsum : ∑' y : ℕ, ENNReal.ofReal (bellPmfVal τ y) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (bellPmfVal_nonneg hτ) (hasSum_bellPmfVal hτ).summable,
        (hasSum_bellPmfVal hτ).tsum_eq, ENNReal.ofReal_one]
    rw [← htsum]
    exact CompleteLattice.summable.hasSum⟩

@[simp]
lemma bellPMF_apply (τ : ℝ) (hτ : 0 ≤ τ) (y : ℕ) :
    bellPMF τ hτ y = ENNReal.ofReal (bellPmfVal τ y) := rfl

/-- Mean of the Bell distribution parameterized by $\tau$ (Section 2, Eq. (2)):
$E(Y) = \tau e^\tau$. -/
noncomputable def bellMean (τ : ℝ) : ℝ :=
  τ * Real.exp τ

lemma bellMean_def (τ : ℝ) : bellMean τ = τ * Real.exp τ := rfl

/-- Variance of the Bell distribution parameterized by $\tau$ (Section 2, Eq. (3)):
$\mathrm{Var}(Y) = \tau(1 + \tau) e^\tau$. -/
noncomputable def bellVariance (τ : ℝ) : ℝ :=
  τ * (1 + τ) * Real.exp τ

lemma bellVariance_def (τ : ℝ) : bellVariance τ = τ * (1 + τ) * Real.exp τ := rfl

/-- Mean-parameterized Bell PMF via the principal Lambert $W_0$ function (`Real.lambertW`,
Section 2, Eq. (`\ref{bell:pmf}`)):
$$P(Y = y \mid \mu) = \frac{W_0(\mu)^y \exp(1 - \exp(W_0(\mu))) B_y}{y!}.$$ -/
noncomputable def bellMeanPmfVal (μ : ℝ) (y : ℕ) : ℝ :=
  bellPmfVal (Real.lambertW μ) y

lemma bellMeanPmfVal_def (μ : ℝ) (y : ℕ) :
    bellMeanPmfVal μ y =
      Real.lambertW μ ^ y * Real.exp (1 - Real.exp (Real.lambertW μ)) *
        (Nat.bell y : ℝ) / (y.factorial : ℝ) := by
  simp [bellMeanPmfVal, bellPmfVal, sub_eq_neg_add]

/-- Mean of the mean-parameterized Bell distribution (Section 2, Eq. (5)): $E(Y) = \mu$. -/
def bellMeanOfMu (μ : ℝ) : ℝ := μ

/-- Variance of the mean-parameterized Bell distribution (Section 2, Eq. (6)):
$\mathrm{Var}(Y) = \mu (1 + W_0(\mu))$. -/
noncomputable def bellVarianceOfMu (μ : ℝ) : ℝ :=
  μ * (1 + Real.lambertW μ)

lemma bellVarianceOfMu_def (μ : ℝ) :
    bellVarianceOfMu μ = μ * (1 + Real.lambertW μ) := rfl

/-- Under $\tau = W_0(\mu)$ for $\mu \ge -e^{-1}$, $\tau e^\tau = \mu$ (Section 2, Eq. (5)). -/
theorem bellMean_lambertW {μ : ℝ} (hμ : -Real.exp (-1) ≤ μ) :
    bellMean (Real.lambertW μ) = bellMeanOfMu μ :=
  Real.lambertW_mul_exp hμ

/-- Under $\tau = W_0(\mu)$ for $\mu \ge -e^{-1}$, $\tau(1+\tau)e^\tau = \mu(1 + W_0(\mu))$
(Section 2, Eq. (6)). -/
theorem bellVariance_lambertW {μ : ℝ} (hμ : -Real.exp (-1) ≤ μ) :
    bellVariance (Real.lambertW μ) = bellVarianceOfMu μ := by
  rw [bellVariance_def, bellVarianceOfMu_def]
  calc
    Real.lambertW μ * (1 + Real.lambertW μ) * Real.exp (Real.lambertW μ)
      = (Real.lambertW μ * Real.exp (Real.lambertW μ)) * (1 + Real.lambertW μ) := by ring
    _ = μ * (1 + Real.lambertW μ) := by rw [Real.lambertW_mul_exp hμ]

/-- **Strict overdispersion of the Bell distribution** (Section 2, line 302):
for every $\mu > 0$, $W_0(\mu) > 0$ and hence $\mathrm{Var}(Y) = \mu(1 + W_0(\mu)) > \mu = E(Y)$. -/
theorem bellMeanOfMu_lt_bellVarianceOfMu {μ : ℝ} (hμ : 0 < μ) :
    bellMeanOfMu μ < bellVarianceOfMu μ := by
  rw [bellMeanOfMu, bellVarianceOfMu_def]
  have hW : 0 < Real.lambertW μ := Real.lambertW_pos hμ
  nlinarith

/-! ### Bell Regression Model, Log-Likelihood, Fisher Information, and IRLS MLE -/

/-- Bell regression log-likelihood excluding constant terms (Section 2, line 318):
$$\ell(\beta) = \sum_{i=1}^n \left[ Y_i \log(W_0(\mu_i)) - \exp(W_0(\mu_i)) \right].$$ -/
noncomputable def bellLogLik {n : ℕ} (Y μ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (Y i * Real.log (Real.lambertW (μ i)) - Real.exp (Real.lambertW (μ i)))

lemma bellLogLik_def {n : ℕ} (Y μ : Fin n → ℝ) :
    bellLogLik Y μ =
      ∑ i : Fin n, (Y i * Real.log (Real.lambertW (μ i)) - Real.exp (Real.lambertW (μ i))) := rfl

/-- GLM iterative weight $w_i = (d\mu_i / d\eta_i)^2 / V_i$ where
$V_i = \mu_i (1 + W_0(\mu_i))$ (Section 2, line 332). -/
noncomputable def bellVarianceWeight (dμ_dη μ : ℝ) : ℝ :=
  dμ_dη ^ 2 / bellVarianceOfMu μ

lemma bellVarianceWeight_def (dμ_dη μ : ℝ) :
    bellVarianceWeight dμ_dη μ = dμ_dη ^ 2 / (μ * (1 + Real.lambertW μ)) := rfl

/-- Score vector $U(\beta) = X^\top W^{1/2} V^{-1/2} (Y - \mu)$ (Section 2, line 324). -/
def bellScore {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W_half V_neg_half : Matrix (Fin n) (Fin n) ℝ) (Y μ : Fin n → ℝ) : Fin p → ℝ :=
  Xᵀ *ᵥ (W_half *ᵥ (V_neg_half *ᵥ (Y - μ)))

lemma bellScore_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W_half V_neg_half : Matrix (Fin n) (Fin n) ℝ) (Y μ : Fin n → ℝ) :
    bellScore X W_half V_neg_half Y μ = Xᵀ *ᵥ (W_half *ᵥ (V_neg_half *ᵥ (Y - μ))) := rfl

/-- Fisher information matrix $K(\beta) = X^\top W X$ (Section 2, line 336). -/
def bellFisherInfo {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * W * X

lemma bellFisherInfo_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) :
    bellFisherInfo X W = Xᵀ * W * X := rfl

/-- IRLS modified response vector $z = \eta + W^{-1/2} V^{-1/2} (Y - \mu)$
(Section 2, line 342). -/
def irlsModifiedResponse {n : ℕ} (η : Fin n → ℝ)
    (W_neg_half V_neg_half : Matrix (Fin n) (Fin n) ℝ) (Y μ : Fin n → ℝ) : Fin n → ℝ :=
  η + W_neg_half *ᵥ (V_neg_half *ᵥ (Y - μ))

lemma irlsModifiedResponse_def {n : ℕ} (η : Fin n → ℝ)
    (W_neg_half V_neg_half : Matrix (Fin n) (Fin n) ℝ) (Y μ : Fin n → ℝ) :
    irlsModifiedResponse η W_neg_half V_neg_half Y μ =
      η + W_neg_half *ᵥ (V_neg_half *ᵥ (Y - μ)) := rfl

/-- One Fisher scoring / IRLS iteration step (Section 2, Eq. (`\ref{eq7}`)):
$$\beta^{(m+1)} = (X^\top W^{(m)} X)^{-1} X^\top W^{(m)} z^{(m)}.$$ -/
noncomputable def fisherScoringStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : Fin p → ℝ :=
  (bellFisherInfo X W)⁻¹ *ᵥ (Xᵀ *ᵥ (W *ᵥ z))

lemma fisherScoringStep_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    fisherScoringStep X W z = (Xᵀ * W * X)⁻¹ *ᵥ (Xᵀ *ᵥ (W *ᵥ z)) := rfl

/-- Final-iteration IRLS maximum likelihood estimator (Section 2, Eq. (`\ref{mle}`)):
$$\hat{\beta}_{\mathrm{MLE}} = (X^\top \widehat{W} X)^{-1} X^\top \widehat{W} \hat{z}.$$ -/
noncomputable def bellMleEstimate {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W_hat : Matrix (Fin n) (Fin n) ℝ) (z_hat : Fin n → ℝ) : Fin p → ℝ :=
  fisherScoringStep X W_hat z_hat

lemma bellMleEstimate_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W_hat : Matrix (Fin n) (Fin n) ℝ) (z_hat : Fin n → ℝ) :
    bellMleEstimate X W_hat z_hat = (Xᵀ * W_hat * X)⁻¹ *ᵥ (Xᵀ *ᵥ (W_hat *ᵥ z_hat)) := rfl

/-! ### Spectral Decomposition and Scalar MSE of the Bell MLE -/

/-- Canonical orthogonal eigendecomposition of the weighted Fisher information matrix
$V = X^\top \widehat{W} X \in \mathbb{R}^{p \times p}$ in the Bell regression model
(Section 2, line 350): $Q^\top V Q = \Lambda = \mathrm{diag}(\lambda_1, \dots, \lambda_p)$ with
$\lambda_j > 0$ for all $j$ and orthogonal $Q$ ($Q^\top Q = I_p$, $Q Q^\top = I_p$), together with
the true regression parameter vector $\beta \in \mathbb{R}^p$. -/
@[ext]
structure BellSpectralSetup (p : ℕ) where
  /-- Weighted cross-product / Fisher information matrix $V = X^\top \widehat{W} X$. -/
  V : Matrix (Fin p) (Fin p) ℝ
  /-- Orthogonal matrix $Q$ whose columns are normalized eigenvectors of $V$. -/
  Q : Matrix (Fin p) (Fin p) ℝ
  /-- Positive eigenvalues $\lambda_1, \dots, \lambda_p > 0$ of $V$. -/
  lam : Fin p → ℝ
  /-- True parameter vector $\beta \in \mathbb{R}^p$. -/
  beta : Fin p → ℝ
  /-- Left orthogonality $Q^\top Q = I_p$. -/
  orthogonal_left : Qᵀ * Q = 1
  /-- Right orthogonality $Q Q^\top = I_p$. -/
  orthogonal_right : Q * Qᵀ = 1
  /-- Spectral diagonalization $Q^\top V Q = \mathrm{diag}(\lambda_1, \dots, \lambda_p)$. -/
  spectral_diag : Qᵀ * V * Q = Matrix.diagonal lam
  /-- Strict positivity of every eigenvalue $\lambda_j > 0$. -/
  lam_pos : ∀ j : Fin p, 0 < lam j

namespace BellSpectralSetup

/-- Canonical regression parameter vector $\alpha = Q^\top \beta$ (Section 2, line 350). -/
def alpha {p : ℕ} (S : BellSpectralSetup p) : Fin p → ℝ :=
  S.Qᵀ *ᵥ S.beta

lemma alpha_def {p : ℕ} (S : BellSpectralSetup p) : S.alpha = S.Qᵀ *ᵥ S.beta := rfl

/-- Canonical MLE vector $\hat{\alpha}_{\mathrm{MLE}} = Q^\top \hat{\beta}_{\mathrm{MLE}}$
(Section 2, line 350). -/
def alphaMle {p : ℕ} (S : BellSpectralSetup p) (betaMle : Fin p → ℝ) : Fin p → ℝ :=
  S.Qᵀ *ᵥ betaMle

lemma alphaMle_def {p : ℕ} (S : BellSpectralSetup p) (betaMle : Fin p → ℝ) :
    S.alphaMle betaMle = S.Qᵀ *ᵥ betaMle := rfl

/-- Recovering $\beta = Q \alpha$ from canonical coordinates. -/
@[simp]
theorem Q_mulVec_alpha {p : ℕ} (S : BellSpectralSetup p) : S.Q *ᵥ S.alpha = S.beta := by
  rw [alpha_def, Matrix.mulVec_mulVec, S.orthogonal_right, Matrix.one_mulVec]

/-- Vanishing of $\alpha = Q^\top \beta$ is equivalent to vanishing of $\beta$. -/
@[simp]
theorem alpha_eq_zero_iff {p : ℕ} (S : BellSpectralSetup p) : S.alpha = 0 ↔ S.beta = 0 := by
  constructor
  · intro h
    rw [← S.Q_mulVec_alpha, h, Matrix.mulVec_zero]
  · intro h
    rw [alpha_def, h, Matrix.mulVec_zero]

/-- Reconstructed spectral factorization $V = Q \Lambda Q^\top$. -/
theorem V_eq_Q_diagonal_QT {p : ℕ} (S : BellSpectralSetup p) :
    S.V = S.Q * Matrix.diagonal S.lam * S.Qᵀ := by
  calc
    S.V = (S.Q * S.Qᵀ) * S.V * (S.Q * S.Qᵀ) := by
      rw [S.orthogonal_right, Matrix.one_mul, Matrix.mul_one]
    _ = S.Q * (S.Qᵀ * S.V * S.Q) * S.Qᵀ := by
      simp only [Matrix.mul_assoc]
    _ = S.Q * Matrix.diagonal S.lam * S.Qᵀ := by
      rw [S.spectral_diag]

/-- Matrix inverse factorization $V^{-1} = Q \Lambda^{-1} Q^\top$
(Section 2, Eq. (`\ref{mse:mle}`)). -/
theorem V_inv_eq_Q_diagonal_inv_QT {p : ℕ} (S : BellSpectralSetup p) :
    S.V⁻¹ = S.Q * Matrix.diagonal (fun j ↦ (S.lam j)⁻¹) * S.Qᵀ := by
  have hlam_ne : ∀ j : Fin p, S.lam j ≠ 0 := fun j ↦ (S.lam_pos j).ne'
  have hmul : S.V * (S.Q * Matrix.diagonal (fun j ↦ (S.lam j)⁻¹) * S.Qᵀ) = 1 := by
    rw [S.V_eq_Q_diagonal_QT]
    calc
      (S.Q * Matrix.diagonal S.lam * S.Qᵀ) *
          (S.Q * Matrix.diagonal (fun j ↦ (S.lam j)⁻¹) * S.Qᵀ)
        = S.Q * (Matrix.diagonal S.lam * (S.Qᵀ * S.Q) *
            Matrix.diagonal (fun j ↦ (S.lam j)⁻¹)) * S.Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = S.Q * (Matrix.diagonal S.lam * Matrix.diagonal (fun j ↦ (S.lam j)⁻¹)) * S.Qᵀ := by
          rw [S.orthogonal_left, Matrix.mul_one]
      _ = S.Q * Matrix.diagonal (fun j ↦ S.lam j * (S.lam j)⁻¹) * S.Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
      _ = S.Q * 1 * S.Qᵀ := by
          have h1 : (fun j ↦ S.lam j * (S.lam j)⁻¹) = fun _ ↦ (1 : ℝ) := by
            ext j; exact mul_inv_cancel₀ (hlam_ne j)
          rw [h1, Matrix.diagonal_one]
      _ = 1 := by
          rw [Matrix.mul_one, S.orthogonal_right]
  exact Matrix.inv_eq_right_inv hmul

/-- Positive definiteness of $V = Q \Lambda Q^\top$. -/
theorem V_posDef {p : ℕ} (S : BellSpectralSetup p) : S.V.PosDef := by
  rw [S.V_eq_Q_diagonal_QT]
  have hunit : IsUnit S.Q := ⟨⟨S.Q, S.Qᵀ, S.orthogonal_right, S.orthogonal_left⟩, rfl⟩
  have hdiag : (Matrix.diagonal S.lam).PosDef := Matrix.posDef_diagonal_iff.mpr S.lam_pos
  have hconj := Matrix.IsUnit.posDef_star_right_conjugate_iff hunit |>.mpr hdiag
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

/-- Scalar mean squared error of $\hat{\beta}_{\mathrm{MLE}}$ (Section 2, Eq. (`\ref{mse:mle}`)):
$$\mathrm{MSE}(\hat{\beta}_{\mathrm{MLE}}) = \mathrm{tr}(V^{-1}).$$ -/
noncomputable def mseMle {p : ℕ} (S : BellSpectralSetup p) : ℝ :=
  S.V⁻¹.trace

lemma mseMle_def {p : ℕ} (S : BellSpectralSetup p) : S.mseMle = S.V⁻¹.trace := rfl

/-- Spectral evaluation of the scalar MLE mean squared error (Section 2, Eq. (`\ref{mse:mle}`)):
$$\mathrm{MSE}(\hat{\beta}_{\mathrm{MLE}}) = \mathrm{tr}(Q \Lambda^{-1} Q^\top) =
\sum_{j=1}^p \frac{1}{\lambda_j}.$$ -/
theorem mseMle_eq_sum {p : ℕ} (S : BellSpectralSetup p) :
    S.mseMle = ∑ j : Fin p, (S.lam j)⁻¹ := by
  rw [mseMle_def, S.V_inv_eq_Q_diagonal_inv_QT, Matrix.trace_mul_cycle, S.orthogonal_left,
    Matrix.one_mul, Matrix.trace_diagonal]

end BellSpectralSetup

end Papers.arxiv_2505_20946
