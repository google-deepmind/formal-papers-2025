module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18617.NonChaoticAttractors
public import Papers.arxiv_2507_18617.DecayRegimes
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Linear Regression Estimator, Exact $1/N$ Scaling, and Discrepancy Repairs

This module formalizes Appendix E (`\label{app_numerics}`, `main.tex:935`) on the linear-regression
slope estimator $\bar{O}(x; N)$, the sharp $1/N$ lower bound and $\gamma \to -1$ limit of
Appendix B.1 (`main.tex:655–659`) at both trajectory and ensemble levels, and formal discrepancy
analyses (counterexamples and sharp repairs) at `main.tex:652` and `main.tex:738`:

1. **Appendix E linear-regression slope estimator**: `sum_regressionWeight_zero`,
   `sum_regressionWeight_mul_succ`, `linearRegressionSlope_eq_timeAvg_add_drift`,
   `linearRegressionSlope_sub_timeAvg_le`, and
   `tendsto_linearRegressionSlope_of_tendsto_birkhoffAverage`.
2. **Appendix B.1 exact $1/N$ scaling and $\gamma \to -1$**:
   `tendsto_succ_mul_observableDriftVar_exp`, `observableDriftVar_fixedPt_lower_bound`,
   `observableDriftVar_eq_zero_of_eventually_const`, and
   `meanDriftVar_exp_lower_bound_and_exponent`.
3. **Discrepancy counterexamples and repairs**: `finiteSeqMean_sq_drift_sub_asymptotic_repair` and
   `eq652_counterexample` (`main.tex:652`); `lagPairCount_neg_repair` and
   `lagCount_neg_counterexample` (`main.tex:738`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex`, Appendix B.1 (`main.tex:652–659`), Appendix C
  (`main.tex:738`), and Appendix E (`\label{app_numerics}`, `main.tex:920–945`).

## Formalization Notes

- `main.tex:652`: writes $C \lambda^2$ instead of $C^2 \lambda^2$; repaired in
  `finiteSeqMean_sq_drift_sub_asymptotic_repair` and refuted in `eq652_counterexample`.
- `main.tex:738`: writes $\min(N_1 + 1, N_2 - |r|)$ instead of $\min(N_1 + 1, N_2 + 1 - |r|)$
  for $r < 0$; repaired in `lagPairCount_neg_repair` and refuted in `lagCount_neg_counterexample`.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2507_18617

public section

/-! ### Appendix E: Linear Regression Slope Estimator -/

private lemma sum_range_succ_natCast (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) = (N : ℝ) * ((N + 1 : ℕ) : ℝ) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_add_one_natCast (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_mul_succ_natCast (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ((n + 1 : ℕ) : ℝ) =
      (N : ℝ) * ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) / 3 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The linear-regression weights $\frac{n}{N} - \frac{1}{2}$ sum to zero over
$\{0, \dots, N\}$ for $N \ge 1$. -/
theorem sum_regressionWeight_zero (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_range_succ_natCast, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp; ring

/-- Weighted moment identity $\sum_{n=0}^N \left(\frac{n}{N} - \frac{1}{2}\right)(n + 1) =
\frac{(N + 1)(N + 2)}{12}$ for $N \ge 1$. -/
theorem sum_regressionWeight_mul_succ (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) * ((n + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ) / 12 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm :
      (fun n : ℕ ↦ ((n : ℝ) / (N : ℝ) - 1 / 2) * ((n + 1 : ℕ) : ℝ)) = fun n : ℕ ↦
        (N : ℝ)⁻¹ * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) - (1 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    ext n; ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_succ_mul_succ_natCast, sum_range_succ_add_one_natCast]
  field_simp; ring

/-- Exact decomposition of the linear-regression slope estimator $\bar{O}(x; N)$ into the true
long-time average $\bar{O}(x)$ and a weighted sum of cumulative drifts $\Delta_n(x)$ for
$N \ge 1$. -/
theorem linearRegressionSlope_eq_timeAvg_add_drift {M : Type*} (f : M → M) (O : M → ℝ)
    (N : ℕ) (hN : 1 ≤ N) (x : M) :
    linearRegressionSlope f O N x =
      observableTimeAvg f O x +
        12 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x := by
  have hden : (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [linearRegressionSlope_def]
  have hcongr :
      ∑ n ∈ Finset.range (N + 1),
          ((n : ℝ) / (N : ℝ) - 1 / 2) * ∑ m ∈ Finset.range (n + 1), O (f^[m] x) =
        ∑ n ∈ Finset.range (N + 1),
          (((n : ℝ) / (N : ℝ) - 1 / 2) * ((n + 1 : ℕ) : ℝ) * observableTimeAvg f O x +
            ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [partialSum_eq_drift f O n x]; ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, sum_regressionWeight_mul_succ N hN, mul_add]
  congr 1; field_simp

private lemma abs_regressionWeight_le_half {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N) :
    |(n : ℝ) / (N : ℝ) - 1 / 2| ≤ 1 / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : 0 ≤ (n : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg n) hNpos.le
  have h1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hn)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform error bound $|\bar{O}(x; N) - \bar{O}(x)| \le \frac{6 B}{N + 2}$ whenever the
cumulative drift satisfies $|\Delta_n(x)| \le B$ for all $n \ge 0$. -/
theorem linearRegressionSlope_sub_timeAvg_le {M : Type*} (f : M → M) (O : M → ℝ) (x : M)
    {B : ℝ} (hB : ∀ n : ℕ, |observableDrift f O n x| ≤ B) (N : ℕ) (hN : 1 ≤ N) :
    |linearRegressionSlope f O N x - observableTimeAvg f O x| ≤
      6 * B / ((N + 2 : ℕ) : ℝ) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [linearRegressionSlope_eq_timeAvg_add_drift f O N hN x, add_sub_cancel_left, abs_mul,
    abs_of_pos (by positivity)]
  have hsum :
      |∑ n ∈ Finset.range (N + 1),
          ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x| ≤
        ((N + 1 : ℕ) : ℝ) * (B / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ n ∈ Finset.range (N + 1), |((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x|
        ≤ ∑ _n ∈ Finset.range (N + 1), (B / 2) := Finset.sum_le_sum fun n hn ↦ by
          rw [abs_mul]
          have hwn := abs_regressionWeight_le_half hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
          exact (mul_le_mul hwn (hB n) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      _ = ((N + 1 : ℕ) : ℝ) * (B / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    12 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
        |∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x|
      ≤ 12 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) * (((N + 1 : ℕ) : ℝ) * (B / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 6 * B / ((N + 2 : ℕ) : ℝ) := by field_simp; ring

/-- Consistency of the linear-regression slope estimator: if the Birkhoff averages of $O$ along
the orbit of $x$ converge to $L$, then $\bar{O}(x; N) \to L$ as $N \to \infty$. -/
theorem tendsto_linearRegressionSlope_of_tendsto_birkhoffAverage {M : Type*} (f : M → M)
    (O : M → ℝ) (x : M) {L : ℝ}
    (havg : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) x) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ linearRegressionSlope f O N x) atTop (𝓝 L) := by
  have htau : observableTimeAvg f O x = L := observableTimeAvg_eq_of_tendsto havg
  let eps : ℕ → ℝ := fun n ↦ |birkhoffAverage ℝ f O (n + 1) x - L|
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    simpa [eps, Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp havg
  have hdrift_eq : ∀ n : ℕ,
      observableDrift f O n x = ((n + 1 : ℕ) : ℝ) * (birkhoffAverage ℝ f O (n + 1) x - L) := by
    intro n
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [observableDrift_def, htau]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hcesaro :
      Tendsto (fun N : ℕ ↦ 6 * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), eps n))
        atTop (𝓝 0) := by
    simpa using (heps_lim.cesaro.comp (tendsto_add_atTop_nat 1)).const_mul 6
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcesaro
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, linearRegressionSlope_eq_timeAvg_add_drift f O N hN x, htau,
    add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hsum :
      |∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x| ≤
        (1 / 2) * ((N + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.range (N + 1), eps n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ n ∈ Finset.range (N + 1), |((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x|
        ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2) * ((N + 1 : ℕ) : ℝ) * eps n := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          have hwn := abs_regressionWeight_le_half hN hnle
          have hmn : ((n + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ hnle
          rw [abs_mul, hdrift_eq n, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ↑(n + 1))]
          exact (mul_le_mul hwn (mul_le_mul_of_nonneg_right hmn (abs_nonneg _))
            (by positivity) (by norm_num)).trans_eq (by ring)
      _ = (1 / 2) * ((N + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.range (N + 1), eps n := by
          rw [← Finset.mul_sum]
  calc
    12 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
        |∑ n ∈ Finset.range (N + 1), ((n : ℝ) / (N : ℝ) - 1 / 2) * observableDrift f O n x|
      ≤ 12 / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
          ((1 / 2) * ((N + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.range (N + 1), eps n) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (6 / ((N + 2 : ℕ) : ℝ)) * ∑ n ∈ Finset.range (N + 1), eps n := by field_simp; ring
    _ ≤ (6 * ((N + 1 : ℕ) : ℝ)⁻¹) * ∑ n ∈ Finset.range (N + 1), eps n := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have hle : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (N + 1)
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hN1pos hle) (by norm_num)
    _ = 6 * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), eps n) := by ring

/-! ### Appendix B.1: Exact $1/N$ Scaling, Lower Bounds, and Sharpness -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), r ^ n ≤ (1 - r)⁻¹ :=
  (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range (N + 1))
    (fun n _ ↦ pow_nonneg hr0 n) |>.trans_eq (tsum_geometric_of_lt_one hr0 hr1)

private lemma observableDrift_exp_general {M : Type*} {f : M → M} {O : M → ℝ}
    {x : M} {L C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ n : ℕ, |O (f^[n] x) - L| ≤ C * lam ^ n) :
    observableTimeAvg f O x = L ∧ Summable (fun n : ℕ ↦ O (f^[n] x) - L) ∧
      ∀ N : ℕ,
        |observableDrift f O N x - asymptoticDrift f O x| ≤ C * lam ^ (N + 1) / (1 - lam) := by
  have hgeom : Summable (fun n : ℕ ↦ C * lam ^ n) :=
    (summable_geometric_of_lt_one hlam0.le hlam1).mul_left C
  have hsum : Summable (fun n : ℕ ↦ O (f^[n] x) - L) :=
    Summable.of_norm_bounded hgeom (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
  have havg : observableTimeAvg f O x = L := by
    apply observableTimeAvg_eq_of_tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [zero_mul] using ht.mul_const (C * (1 - lam)⁻¹))
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff : birkhoffAverage ℝ f O (N + 1) x - L =
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - L) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hpos]
    rw [hdiff, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ ((N + 1 : ℕ) : ℝ)⁻¹)
    calc
      |∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - L)|
          ≤ ∑ n ∈ Finset.range (N + 1), C * lam ^ n :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ hbound n)
      _ = C * ∑ n ∈ Finset.range (N + 1), lam ^ n := by rw [← Finset.mul_sum]
      _ ≤ C * (1 - lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0.le hlam1 N) hC.le
  refine ⟨havg, hsum, fun N ↦ ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have htail_eq : observableDrift f O N x - asymptoticDrift f O x =
      -(∑' k : ℕ, (O (f^[k + (N + 1)] x) - L)) := by
    rw [observableDrift_def, asymptoticDrift_def, havg]; linarith
  rw [htail_eq, abs_neg]
  have hsh : Summable (fun k : ℕ ↦ ‖O (f^[k + (N + 1)] x) - L‖) :=
    hsum.norm.comp_injective (add_left_injective (N + 1))
  have hsh_g : Summable (fun k : ℕ ↦ C * lam ^ (k + (N + 1))) :=
    hgeom.comp_injective (add_left_injective (N + 1))
  calc
    |∑' k : ℕ, (O (f^[k + (N + 1)] x) - L)|
        ≤ ∑' k : ℕ, ‖O (f^[k + (N + 1)] x) - L‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsh
    _ ≤ ∑' k : ℕ, C * lam ^ (k + (N + 1)) :=
      hsh.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hbound (k + (N + 1))) hsh_g
    _ = (C * lam ^ (N + 1)) * ∑' k : ℕ, lam ^ k := by
      rw [← tsum_mul_left]; congr 1; ext k; rw [pow_add]; ring
    _ = C * lam ^ (N + 1) / (1 - lam) := by
      rw [tsum_geometric_of_lt_one hlam0.le hlam1, div_eq_mul_inv]

/-- Under exponential convergence $|O(f^n(x)) - L| \le C \lambda^n$ ($C > 0$,
$\lambda \in (0, 1)$), the shifted drifts $\Delta_n(x) - \Delta_\infty(x)$ are square-summable
and $(N + 1)\sigma_N^2(x) \to \sum_{n=0}^\infty (\Delta_n(x) - \Delta_\infty(x))^2$. -/
theorem tendsto_succ_mul_observableDriftVar_exp {M : Type*} {f : M → M} {O : M → ℝ}
    {x : M} {L C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ n : ℕ, |O (f^[n] x) - L| ≤ C * lam ^ n) :
    let Δ_inf := asymptoticDrift f O x
    Summable (fun n : ℕ ↦ (observableDrift f O n x - Δ_inf) ^ 2) ∧
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * observableDriftVar f O N x) atTop
        (𝓝 (∑' n : ℕ, (observableDrift f O n x - Δ_inf) ^ 2)) := by
  intro Δ_inf
  obtain ⟨_, _, htail⟩ := observableDrift_exp_general hC hlam0 hlam1 hbound
  let d : ℕ → ℝ := fun n ↦ observableDrift f O n x - Δ_inf
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr2_0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hr2_1 : lam ^ 2 < 1 := by nlinarith
  have hd_dom : Summable (fun n : ℕ ↦ (C * lam / (1 - lam)) * lam ^ n) :=
    (summable_geometric_of_lt_one hlam0.le hlam1).mul_left (C * lam / (1 - lam))
  have hd_le : ∀ n : ℕ, |d n| ≤ (C * lam / (1 - lam)) * lam ^ n := fun n ↦
    (htail n).trans_eq (by rw [pow_succ']; ring)
  have hd_sum : Summable d :=
    Summable.of_norm_bounded hd_dom fun n ↦ by simpa [Real.norm_eq_abs] using hd_le n
  have hd2_dom : Summable (fun n : ℕ ↦ (C * lam / (1 - lam)) ^ 2 * (lam ^ 2) ^ n) :=
    (summable_geometric_of_lt_one hr2_0 hr2_1).mul_left ((C * lam / (1 - lam)) ^ 2)
  have hd2_sum : Summable (fun n : ℕ ↦ (d n) ^ 2) := by
    refine Summable.of_norm_bounded hd2_dom fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (d n)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hd_le n) 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  refine ⟨hd2_sum, ?_⟩
  have heq : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * observableDriftVar f O N x =
      (∑ n ∈ Finset.range (N + 1), (d n) ^ 2) -
        ((N + 1 : ℕ) : ℝ)⁻¹ * (∑ n ∈ Finset.range (N + 1), d n) ^ 2 := fun N ↦ by
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [observableDriftVar_def, ← finiteSeqVar_sub_const _ Δ_inf N, finiteSeqVar_def,
      finiteSeqMean_def, finiteSeqMean_def]
    dsimp [d]; field_simp
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), (d n) ^ 2) atTop
      (𝓝 (∑' n : ℕ, (d n) ^ 2)) := hd2_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim2_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), d n) atTop
      (𝓝 (∑' n : ℕ, d n)) := hd_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim2_inv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim2 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (∑ n ∈ Finset.range (N + 1), d n) ^ 2)
      atTop (𝓝 0) := by simpa only [zero_mul] using hlim2_inv.mul (hlim2_sum.pow 2)
  have hmain : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), (d n) ^ 2) -
      ((N + 1 : ℕ) : ℝ)⁻¹ * (∑ n ∈ Finset.range (N + 1), d n) ^ 2)
      atTop (𝓝 (∑' n : ℕ, (d n) ^ 2)) := by simpa only [sub_zero] using hlim1.sub hlim2
  exact hmain.congr fun N ↦ (heq N).symm

/-- Exact $1/N$ lower bound and dissipative scaling $\ln \sigma_N^2(x) / \ln N \to -1$ near an
attracting fixed point $x^*$ with $|f'(x^*)| < 1$ under the nontriviality condition
$\exists n, \Delta_n(x) \ne \Delta_\infty(x)$. -/
theorem observableDriftVar_fixedPt_lower_bound {f O : ℝ → ℝ} {xStar f' O' x : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar)
    (hf_contract : |f'| < 1) (hO_deriv : HasDerivAt O O' xStar)
    (hconv : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xStar))
    (hnontriv : ∃ n : ℕ, observableDrift f O n x ≠ asymptoticDrift f O x) :
    (∃ c > 0, ∀ᶠ N : ℕ in atTop, c / ((N + 1 : ℕ) : ℝ) ≤ observableDriftVar f O N x) ∧
      Tendsto (fun N : ℕ ↦ Real.log (observableDriftVar f O N x) / Real.log (N : ℝ))
        atTop (𝓝 (-1)) := by
  obtain ⟨C, hC, lam, hlam0, hlam1, hexp⟩ :=
    tendsto_observable_exp_of_fixedPt hf_fix hf_deriv hf_contract hO_deriv hconv
  obtain ⟨hsum_sq, hlim⟩ :=
    tendsto_succ_mul_observableDriftVar_exp hC hlam0 hlam1 (fun n ↦ (hexp n).le)
  obtain ⟨n₀, hn₀⟩ := hnontriv
  set S : ℝ := ∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hn₀))
    (by simpa using hsum_sq.sum_le_tsum {n₀} (fun _ _ ↦ sq_nonneg _))
  set c : ℝ := S / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hlo : ∀ᶠ N : ℕ in atTop, c / ((N + 1 : ℕ) : ℝ) ≤ observableDriftVar f O N x := by
    have hgt := (tendsto_order.mp hlim).1 c (by dsimp [c]; linarith)
    filter_upwards [hgt] with N hN
    exact (div_le_iff₀' (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr hN.le
  obtain ⟨K, _, hKbound⟩ :=
    observableDriftVar_fixedPt_bound hf_fix hf_deriv hf_contract hO_deriv hconv
  refine ⟨⟨c, hc_pos, hlo⟩, ?_⟩
  let K' : ℝ := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hbounds : ∀ᶠ N : ℕ in atTop,
      c / ((N + 1 : ℕ) : ℝ) ≤ meanDriftVar (Measure.dirac x) f O N ∧
        meanDriftVar (Measure.dirac x) f O N ≤ K' / ((N + 1 : ℕ) : ℝ) := by
    filter_upwards [hlo] with N hNlo
    rw [meanDriftVar_def, integral_dirac]
    exact ⟨hNlo,
      le_trans (hKbound N) (div_le_div_of_nonneg_right (le_max_left K 1) (by positivity))⟩
  simpa [diffusionExponent_def, meanDriftVar_def, integral_dirac] using
    tendsto_diffusionExponent_neg_one_of_bounds (Measure.dirac x) f O hc_pos hK' hbounds

/-- Sharpness of the nontriviality assumption: if $O(f^n(x)) = L$ for all $n \ge 1$, then
$\bar{O}(x) = L$, $\Delta_n(x) = O(x) - L$ is constant in $n$, and $\sigma_N^2(x) = 0$ for all
$N \ge 0$. -/
theorem observableDriftVar_eq_zero_of_eventually_const {M : Type*} (f : M → M) (O : M → ℝ)
    (x : M) {L : ℝ} (hconst : ∀ n : ℕ, 1 ≤ n → O (f^[n] x) = L) :
    observableTimeAvg f O x = L ∧
      (∀ n : ℕ, observableDrift f O n x = O x - L) ∧
      (∀ N : ℕ, observableDriftVar f O N x = 0) := by
  have havg_tendsto : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) x) atTop (𝓝 L) := by
    have heq : ∀ N : ℕ,
        birkhoffAverage ℝ f O (N + 1) x = L + (O x - L) * ((N + 1 : ℕ) : ℝ)⁻¹ := fun N ↦ by
      have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsum : ∑ n ∈ Finset.range (N + 1), O (f^[n] x) = O x + (N : ℝ) * L := by
        rw [Finset.sum_range_succ' _ N, Function.iterate_zero_apply,
          Finset.sum_congr rfl fun k _ ↦ hconst (k + 1) (Nat.succ_pos k), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      rw [hsum]; push_cast; field_simp; ring
    have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim : Tendsto (fun N : ℕ ↦ L + (O x - L) * ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 L) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul (O x - L))
    exact hlim.congr fun N ↦ (heq N).symm
  have htau : observableTimeAvg f O x = L := observableTimeAvg_eq_of_tendsto havg_tendsto
  have hdrift : ∀ n : ℕ, observableDrift f O n x = O x - L := fun n ↦ by
    rw [observableDrift_def, htau, Finset.sum_range_succ' _ n, Function.iterate_zero_apply,
      Finset.sum_congr rfl fun k _ ↦ by rw [hconst (k + 1) (Nat.succ_pos k), sub_self],
      Finset.sum_const_zero, zero_add]
  have hvar : ∀ N : ℕ, observableDriftVar f O N x = 0 := fun N ↦ by
    have hfun : (fun n : ℕ ↦ observableDrift f O n x) = fun _ ↦ O x - L := funext hdrift
    rw [observableDriftVar_def, hfun, ← finiteSeqVar_sub_const _ (O x - L) N, finiteSeqVar_def,
      finiteSeqMean_def, finiteSeqMean_def]
    simp
  exact ⟨htau, hdrift, hvar⟩

/-- Sharp quadratic-constant upper bound on the mean squared shifted drift under exponential
convergence: if $|O(f^n(x)) - L| \le C \lambda^n$ ($C > 0$, $\lambda \in (0, 1)$), then
$\frac{1}{N+1}\sum_{n=0}^N (\Delta_n(x) - \Delta_\infty(x))^2 \le
\frac{C^2 \lambda^2}{(1 - \lambda)^2 (1 - \lambda^2)(N + 1)}$. -/
theorem finiteSeqMean_sq_drift_sub_asymptotic_repair {M : Type*} {f : M → M} {O : M → ℝ}
    {x : M} {L C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ n : ℕ, |O (f^[n] x) - L| ≤ C * lam ^ n) (N : ℕ) :
    ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x - asymptoticDrift f O x) ^ 2 ≤
      C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2) * ((N + 1 : ℕ) : ℝ)) := by
  obtain ⟨_, _, htail⟩ := observableDrift_exp_general hC hlam0 hlam1 hbound
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr2_0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hr2_1 : lam ^ 2 < 1 := by nlinarith
  have h1lam2 : 0 < 1 - lam ^ 2 := sub_pos.mpr hr2_1
  have hsum_sq :
      ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x - asymptoticDrift f O x) ^ 2 ≤
        C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2)) := by
    calc
      ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x - asymptoticDrift f O x) ^ 2
        ≤ ∑ n ∈ Finset.range (N + 1), (C * lam ^ (n + 1) / (1 - lam)) ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [← sq_abs (observableDrift f O n x - asymptoticDrift f O x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (htail n) 2
      _ = (C ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * ∑ n ∈ Finset.range (N + 1), (lam ^ 2) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hpow : (lam ^ (n + 1)) ^ 2 = lam ^ 2 * (lam ^ 2) ^ n := by
            rw [← pow_mul, show (n + 1) * 2 = 2 + 2 * n by ring, pow_add, pow_mul]
          rw [div_pow, mul_pow, hpow]; ring
      _ ≤ (C ^ 2 * lam ^ 2 / (1 - lam) ^ 2) * (1 - lam ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr2_0 hr2_1 N) (by positivity)
      _ = C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2)) := by
          field_simp [h1lam.ne', h1lam2.ne']
  calc
    ((N + 1 : ℕ) : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x - asymptoticDrift f O x) ^ 2
      ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2) * ((N + 1 : ℕ) : ℝ)) := by
        rw [mul_comm, ← div_eq_mul_inv, div_div]

/-- Ensemble dissipative scaling and exponent $\gamma(N) \to -1$: if every trajectory satisfies
$|O(f^n(x)) - L| \le C \lambda^n$ ($C > 0$, $\lambda \in (0, 1)$) with measurable $f, O$ on a
probability space $(M, \rho_0)$ and positive limiting second moment
$\int \sum_{n=0}^\infty (\Delta_n(x) - \Delta_\infty(x))^2 \, d\rho_0(x) > 0$, then
$\langle \sigma_N^2 \rangle \asymp 1 / (N + 1)$ and $\gamma(N) \to -1$. -/
theorem meanDriftVar_exp_lower_bound_and_exponent {M : Type*} [MeasurableSpace M]
    (ρ₀ : Measure M) [IsProbabilityMeasure ρ₀] {f : M → M} {O : M → ℝ}
    (hf_meas : Measurable f) (hO_meas : Measurable O)
    {L C lam : ℝ} (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ x : M, ∀ n : ℕ, |O (f^[n] x) - L| ≤ C * lam ^ n)
    (hpos : 0 < ∫ x, (∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2) ∂ρ₀) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * meanDriftVar ρ₀ f O N) atTop
        (𝓝 (∫ x, (∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2) ∂ρ₀)) ∧
      (∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ N : ℕ in atTop,
        c / ((N + 1 : ℕ) : ℝ) ≤ meanDriftVar ρ₀ f O N ∧
          meanDriftVar ρ₀ f O N ≤ K / ((N + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ diffusionExponent ρ₀ f O N) atTop (𝓝 (-1)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hr2_1 : lam ^ 2 < 1 := by nlinarith
  have h1lam2 : 0 < 1 - lam ^ 2 := sub_pos.mpr hr2_1
  set K : ℝ := C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2))
  have hK : 0 < K := by dsimp [K]; positivity
  have htau : ∀ x : M, observableTimeAvg f O x = L := fun x ↦
    (observableDrift_exp_general hC hlam0 hlam1 (hbound x)).1
  have hmeas_drift : ∀ n : ℕ, Measurable (fun x : M ↦ observableDrift f O n x) := fun n ↦ by
    have heq : (fun x : M ↦ observableDrift f O n x) =
        fun x ↦ ∑ m ∈ Finset.range (n + 1), (O (f^[m] x) - L) := by
      ext x; rw [observableDrift_def, htau x]
    rw [heq]
    exact Finset.measurable_sum _ fun m _ ↦ (hO_meas.comp (hf_meas.iterate m)).sub_const L
  have hmeas_var : ∀ N : ℕ, Measurable (fun x : M ↦ observableDriftVar f O N x) := fun N ↦ by
    have heq : (fun x : M ↦ observableDriftVar f O N x) = fun x ↦
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x) ^ 2 -
          (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), observableDrift f O n x) ^ 2 := by
      ext x; rw [observableDriftVar_def, finiteSeqVar_def, finiteSeqMean_def, finiteSeqMean_def]
    rw [heq]
    exact ((Finset.measurable_sum _ fun n _ ↦ (hmeas_drift n).pow_const 2).const_mul _).sub
      (((Finset.measurable_sum _ fun n _ ↦ hmeas_drift n).const_mul _).pow_const 2)
  have hvar_le : ∀ N : ℕ, ∀ x : M, observableDriftVar f O N x ≤ K / ((N + 1 : ℕ) : ℝ) := by
    intro N x
    rw [observableDriftVar_def, ← finiteSeqVar_sub_const _ (asymptoticDrift f O x) N]
    refine le_trans (finiteSeqVar_le_mean_sq _ N) ?_
    rw [finiteSeqMean_def]
    exact (finiteSeqMean_sq_drift_sub_asymptotic_repair hC hlam0 hlam1 (hbound x) N).trans_eq
      (by dsimp [K]; rw [div_div])
  have hlim_int :
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * meanDriftVar ρ₀ f O N) atTop
        (𝓝 (∫ x, (∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2) ∂ρ₀)) := by
    let F : ℕ → M → ℝ := fun N x ↦ ((N + 1 : ℕ) : ℝ) * observableDriftVar f O N x
    have hF_bound : ∀ N : ℕ, ∀ᵐ x ∂ρ₀, ‖F N x‖ ≤ K := fun N ↦ by
      filter_upwards with x
      have hpos_N : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos_N.le (observableDriftVar_nonneg ..))]
      exact (mul_le_mul_of_nonneg_left (hvar_le N x) hpos_N.le).trans_eq
        (by field_simp [hpos_N.ne'])
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : M ↦ K)
      (fun N ↦ ((hmeas_var N).const_mul _).aestronglyMeasurable) (integrable_const K) hF_bound
      (Eventually.of_forall fun x ↦
        (tendsto_succ_mul_observableDriftVar_exp hC hlam0 hlam1 (hbound x)).2)
    exact hdom.congr fun N ↦ by rw [integral_const_mul, meanDriftVar_def]
  set I : ℝ := ∫ x, (∑' n : ℕ, (observableDrift f O n x - asymptoticDrift f O x) ^ 2) ∂ρ₀
  set c : ℝ := I / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hbounds : ∀ᶠ N : ℕ in atTop,
      c / ((N + 1 : ℕ) : ℝ) ≤ meanDriftVar ρ₀ f O N ∧
        meanDriftVar ρ₀ f O N ≤ K / ((N + 1 : ℕ) : ℝ) := by
    filter_upwards [(tendsto_order.mp hlim_int).1 c (by dsimp [c]; linarith)] with N hN
    have hpos_N : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hint_var : Integrable (fun x : M ↦ observableDriftVar f O N x) ρ₀ :=
      Integrable.of_bound (hmeas_var N).aestronglyMeasurable (K / ((N + 1 : ℕ) : ℝ))
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (observableDriftVar_nonneg ..)]; exact hvar_le N x)
    refine ⟨(div_le_iff₀' hpos_N).mpr hN.le, ?_⟩
    rw [meanDriftVar_def]
    exact (integral_mono hint_var (integrable_const _) (fun x ↦ hvar_le N x)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  exact ⟨hlim_int, ⟨c, K, hc, hK, hbounds⟩,
    tendsto_diffusionExponent_neg_one_of_bounds ρ₀ f O hc hK hbounds⟩

/-! ### Discrepancy Counterexamples and Repairs -/

/-- Counterexample showing the linear-in-$C$ upper bound on the mean squared shifted drift fails:
for $f(y) = y / 2$, $O(y) = 10 y$, $x^* = 0$, $x = 1$, $C = 11$, $\lambda = 1/2$, and $N = 0$,
$|O(f^n(x)) - O(x^*)| < C \lambda^n$ holds for all $n$, yet
$\frac{C \lambda^2}{(1 - \lambda)^2 (1 - \lambda^2)(N + 1)} = \frac{44}{3} < 100$. -/
theorem eq652_counterexample :
    let f : ℝ → ℝ := fun x ↦ x / 2
    let O : ℝ → ℝ := fun x ↦ 10 * x
    let xStar : ℝ := 0
    let x : ℝ := 1
    let C : ℝ := 11
    let lam : ℝ := 1 / 2
    let N : ℕ := 0
    (0 < C ∧ 0 < lam ∧ lam < 1 ∧
      ∀ n : ℕ, |O (f^[n] x) - O xStar| < C * lam ^ n) ∧
      C * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2) * ((N + 1 : ℕ) : ℝ)) <
        ((N + 1 : ℕ) : ℝ)⁻¹ *
          ∑ n ∈ Finset.range (N + 1), (observableDrift f O n x - asymptoticDrift f O x) ^ 2 := by
  intro f O xStar x C lam N
  have hiter : ∀ n : ℕ, f^[n] x = (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => simp [x]
    | succ n ih => rw [Function.iterate_succ_apply', ih]; dsimp [f]; rw [pow_succ']; ring
  have hbound : ∀ n : ℕ, |O (f^[n] x) - O xStar| < C * lam ^ n := fun n ↦ by
    dsimp [O, xStar, C, lam]; rw [hiter n, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  have havg_eval : observableTimeAvg f O x = 0 := by
    simpa [O, xStar] using (observableDrift_exp_general (L := O xStar) (by norm_num : 0 < C)
      (by norm_num : 0 < lam) (by norm_num : lam < 1) (fun n ↦ (hbound n).le)).1
  have hasymp_eval : asymptoticDrift f O x = 20 := by
    rw [asymptoticDrift_def, havg_eval]
    have hterm : (fun n : ℕ ↦ O (f^[n] x) - 0) = fun n : ℕ ↦ (10 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; dsimp [O]; rw [hiter n, sub_zero]
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hdrift0 : observableDrift f O 0 x = 10 := by
    rw [observableDrift_zero, havg_eval]; dsimp [O, x]; norm_num
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hbound⟩, ?_⟩
  simp only [N, zero_add, Finset.range_one, Finset.sum_singleton, hdrift0, hasymp_eval]
  dsimp [C, lam]; norm_num

/-- Exact negative-lag pair count: for $N_1, N_2 \in \mathbb{N}$ and $r \in \mathbb{Z}$ with
$r < 0$, the number of pairs $(n_1, n_2) \in \{0, \dots, N_1\} \times \{0, \dots, N_2\}$ with
$n_1 - n_2 = r$ equals $\min(N_1 + 1, N_2 + 1 - |r|)$. -/
theorem lagPairCount_neg_repair (N₁ N₂ : ℕ) {r : ℤ} (hr : r < 0) :
    ((Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = r)).card = min (N₁ + 1) (N₂ + 1 - r.natAbs) := by
  rw [← Finset.card_range (min (N₁ + 1) (N₂ + 1 - r.natAbs))]; symm
  refine Finset.card_bij (fun n _ ↦ (n, n + r.natAbs)) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) (fun p hp ↦ ?_)
  · simp only [Finset.mem_range, lt_min_iff] at hn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hn.1, by omega⟩, by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨p.1, Finset.mem_range.mpr (lt_min_iff.mpr (by omega)), Prod.ext rfl (by omega)⟩

/-- Counterexample showing $\min(N_1 + 1, N_2 - |r|)$ undercounts negative-lag pairs: at
$N_1 = 1$, $N_2 = 1$, $r = -1$, the true count is $1$ whereas $\min(N_1 + 1, N_2 - |r|) = 0$. -/
theorem lagCount_neg_counterexample :
    let N₁ : ℕ := 1; let N₂ : ℕ := 1; let r : ℤ := -1
    ((Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)).filter
      (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = r)).card = 1 ∧
      min (N₁ + 1) (N₂ - r.natAbs) = 0 ∧
      ((Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)).filter
        (fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = r)).card ≠ min (N₁ + 1) (N₂ - r.natAbs) := by
  decide

end

end Papers.arxiv_2507_18617
