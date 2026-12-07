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

public import Papers.arxiv_2507_18617.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Chaotic Attractors: Fixed Points and Period-2 Limit Cycles

This module formalizes Appendix B (`\label{app_attractors}`) of Karve, Rose, and Campbell,
analyzing the asymptotic behavior of the cumulative observable drift $\Delta_N(x)$ and trajectory
drift variance $\sigma_N^2(x)$ along trajectories converging to attracting fixed points and
period-$2$ limit cycles in one-dimensional maps:

1. **Exponential convergence near an attracting fixed point**:
   - `Papers.arxiv_2507_18617.tendsto_observable_exp_of_fixedPt` (Appendix B.1, Lemma 1):
     if $\{f^n(x)\}$ converges to a fixed point $x^*$ with $|f'(x^*)| < 1$ and $O$ is
     differentiable at $x^*$, then $|O(f^n(x)) - O(x^*)| < C \lambda^n$ for some $C > 0$ and
     $\lambda \in (0, 1)$.
   - `Papers.arxiv_2507_18617.asymptoticDrift`,
     `Papers.arxiv_2507_18617.tendsto_observableDrift_exp` (Appendix B.1, Lemma 2), and
     `Papers.arxiv_2507_18617.observableDrift_sub_asymptoticDrift_le`:
     exponential convergence of $\Delta_N(x)$ to the finite limit
     $\Delta_\infty(x) = \sum_{n=0}^\infty (O(f^n(x)) - \bar{O}(x))$.
2. **Fixed-point attractor drift variance**:
   - `Papers.arxiv_2507_18617.observableDriftVar_fixedPt_bound`,
     `Papers.arxiv_2507_18617.observableDriftVar_fixedPt_tendsto_zero`, and
     `Papers.arxiv_2507_18617.observableDriftVar_fixedPt_isBigO` (Appendix B.1, Proposition 2):
     $\sigma_N^2(x) \le K / (N + 1)$, $\sigma_N^2(x) \to 0$ as $N \to \infty$, and
     $\sigma_N^2(x) = \mathcal{O}(1/N)$.
3. **Period-2 limit-cycle attractor drift variance**:
   - `Papers.arxiv_2507_18617.observableTimeAvg_periodTwo`,
     `Papers.arxiv_2507_18617.observableDriftVar_periodTwo_bound`,
     `Papers.arxiv_2507_18617.observableDriftVar_periodTwo_tendsto`, and
     `Papers.arxiv_2507_18617.observableDriftVar_periodTwo_isBigO` (Appendix B.2, Proposition 3):
     for an orbit converging to an attracting period-$2$ cycle $\{x_0^*, x_1^*\}$, the long-time
     average is $\frac{1}{2}(O(x_0^*) + O(x_1^*))$,
     $|\sigma_N^2(x) - \delta^2 / 4| \le K / (N + 1)$ with
     $\delta = |O(x_1^*) - O(x_0^*)| / 2$, $\sigma_N^2(x) \to \delta^2 / 4$, and
     $\sigma_N^2(x) - \delta^2 / 4 = \mathcal{O}(1/N)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex`, Appendix B (`\label{app_attractors}`,
  `\label{app_FixedPtAttractor}`, `\label{app_limitCycle}`, Lemmas `\label{lemma_expConv}` and
  `\label{lemma_driftExpConv}`, Propositions 2 and 3, and `\label{eq_driftVarLimitCycle}`).
-/

open Asymptotics Filter Metric Topology

namespace Papers.arxiv_2507_18617

public section

/-- The asymptotic cumulative observable drift
$\Delta_\infty(x) = \sum_{n=0}^\infty (O(f^n(x)) - \bar{O}(x))$. -/
noncomputable def asymptoticDrift {M : Type*} (f : M → M) (O : M → ℝ) (x : M) : ℝ :=
  ∑' n : ℕ, (O (f^[n] x) - observableTimeAvg f O x)

/-- Definitional unfolding of `asymptoticDrift`. -/
theorem asymptoticDrift_def {M : Type*} (f : M → M) (O : M → ℝ) (x : M) :
    asymptoticDrift f O x = ∑' n : ℕ, (O (f^[n] x) - observableTimeAvg f O x) := by
  rfl

/-- Local Lipschitz contraction around a fixed point $x^*$ with $|f'(x^*)| < \lambda$. -/
private lemma exists_nhds_contraction_of_hasDerivAt {f : ℝ → ℝ} {xStar f' lam : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar) (hlam : |f'| < lam) :
    ∃ δ > 0, ∀ y : ℝ, |y - xStar| < δ → |f y - xStar| ≤ lam * |y - xStar| := by
  have hdiff : 0 < lam - |f'| := sub_pos.mpr hlam
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf_deriv.isLittleO.def hdiff)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have h1 : |f y - xStar - (y - xStar) * f'| ≤ (lam - |f'|) * |y - xStar| := by
    have hb := hball (by simpa [Real.dist_eq] using hy)
    simpa [hf_fix, Real.norm_eq_abs, smul_eq_mul] using hb
  calc
    |f y - xStar| = |(f y - xStar - (y - xStar) * f') + (y - xStar) * f'| := by ring_nf
    _ ≤ |f y - xStar - (y - xStar) * f'| + |(y - xStar) * f'| := abs_add_le _ _
    _ ≤ (lam - |f'|) * |y - xStar| + |y - xStar| * |f'| := by
      rw [abs_mul]
      exact add_le_add h1 le_rfl
    _ = lam * |y - xStar| := by ring

/-- Local linear growth bound around $x^*$ for a differentiable observable $O$. -/
private lemma exists_nhds_bound_of_hasDerivAt {O : ℝ → ℝ} {xStar O' : ℝ}
    (hO_deriv : HasDerivAt O O' xStar) :
    ∃ δ > 0, ∀ y : ℝ, |y - xStar| < δ → |O y - O xStar| ≤ (|O'| + 1) * |y - xStar| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hO_deriv.isLittleO.def zero_lt_one)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have h1 : |O y - O xStar - (y - xStar) * O'| ≤ 1 * |y - xStar| := by
    have hb := hball (by simpa [Real.dist_eq] using hy)
    simpa [Real.norm_eq_abs, smul_eq_mul] using hb
  calc
    |O y - O xStar| = |(O y - O xStar - (y - xStar) * O') + (y - xStar) * O'| := by ring_nf
    _ ≤ |O y - O xStar - (y - xStar) * O'| + |(y - xStar) * O'| := abs_add_le _ _
    _ ≤ 1 * |y - xStar| + |y - xStar| * |O'| := by
      rw [abs_mul]
      exact add_le_add h1 le_rfl
    _ = (|O'| + 1) * |y - xStar| := by ring

/-- Exponential convergence of observable values along a trajectory converging to a hyperbolic
attracting fixed point $x^*$ with $|f'(x^*)| < 1$: there exist $C > 0$ and $\lambda \in (0, 1)$
such that $|O(f^n(x)) - O(x^*)| < C \lambda^n$ for all $n \ge 0$. -/
theorem tendsto_observable_exp_of_fixedPt {f O : ℝ → ℝ} {xStar f' O' x : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar)
    (hf_contract : |f'| < 1) (hO_deriv : HasDerivAt O O' xStar)
    (hconv : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xStar)) :
    ∃ C > 0, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ n : ℕ, |O (f^[n] x) - O xStar| < C * lam ^ n := by
  set lam : ℝ := (|f'| + 1) / 2
  have hlam0 : 0 < lam := by dsimp [lam]; linarith [abs_nonneg f']
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have hflam : |f'| < lam := by dsimp [lam]; linarith
  obtain ⟨δ₁, hδ₁, hcontract⟩ := exists_nhds_contraction_of_hasDerivAt hf_fix hf_deriv hflam
  obtain ⟨δ₂, hδ₂, hObound⟩ := exists_nhds_bound_of_hasDerivAt hO_deriv
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hconv (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hM_δ₁ : ∀ n ≥ M, |f^[n] x - xStar| < δ₁ := fun n hn ↦
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hM n hn) (min_le_left _ _)
  have hM_δ₂ : ∀ n ≥ M, |f^[n] x - xStar| < δ₂ := fun n hn ↦
    lt_of_lt_of_le (by simpa [Real.dist_eq] using hM n hn) (min_le_right _ _)
  have hstep : ∀ k : ℕ, |f^[M + k] x - xStar| ≤ lam ^ k * |f^[M] x - xStar| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      calc
        |f (f^[M + k] x) - xStar| ≤ lam * |f^[M + k] x - xStar| :=
          hcontract _ (hM_δ₁ (M + k) (Nat.le_add_right M k))
        _ ≤ lam * (lam ^ k * |f^[M] x - xStar|) :=
          mul_le_mul_of_nonneg_left ih hlam0.le
        _ = lam ^ (k + 1) * |f^[M] x - xStar| := by rw [pow_succ']; ring
  let sM := Finset.range (M + 1)
  have h0sM : 0 ∈ sM := Finset.mem_range.mpr (Nat.zero_lt_succ M)
  have hsM : sM.Nonempty := ⟨0, h0sM⟩
  set D : ℝ := 1 + sM.sup' hsM (fun k ↦ |f^[k] x - xStar| / lam ^ k)
  have hD_sup_nonneg : 0 ≤ sM.sup' hsM (fun k ↦ |f^[k] x - xStar| / lam ^ k) :=
    le_trans (div_nonneg (abs_nonneg _) (pow_nonneg hlam0.le 0))
      (Finset.le_sup' (fun k ↦ |f^[k] x - xStar| / lam ^ k) h0sM)
  have hD_pos : 0 < D := by linarith
  have hD_bound : ∀ n : ℕ, |f^[n] x - xStar| < D * lam ^ n := by
    intro n
    by_cases hn : n ≤ M
    · have hmem : n ∈ sM := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hle : |f^[n] x - xStar| / lam ^ n < D := by
        have := Finset.le_sup' (fun k ↦ |f^[k] x - xStar| / lam ^ k) hmem
        linarith
      exact (div_lt_iff₀ (pow_pos hlam0 n)).mp hle
    · push Not at hn
      have hMmem : M ∈ sM := Finset.mem_range.mpr (Nat.lt_succ_self M)
      have hMle : |f^[M] x - xStar| / lam ^ M < D := by
        have := Finset.le_sup' (fun k ↦ |f^[k] x - xStar| / lam ^ k) hMmem
        linarith
      have hsub : M + (n - M) = n := Nat.add_sub_of_le hn.le
      have h1 : |f^[n] x - xStar| ≤ lam ^ (n - M) * |f^[M] x - xStar| := by
        simpa [hsub] using hstep (n - M)
      have hpow : lam ^ (n - M) * lam ^ M = lam ^ n := by rw [← pow_add, Nat.sub_add_cancel hn.le]
      have h2 : lam ^ (n - M) * |f^[M] x - xStar| = (|f^[M] x - xStar| / lam ^ M) * lam ^ n := by
        have hMpow : lam ^ M ≠ 0 := pow_ne_zero M hlam0.ne'
        calc
          lam ^ (n - M) * |f^[M] x - xStar|
              = (|f^[M] x - xStar| / lam ^ M) * (lam ^ (n - M) * lam ^ M) := by
                field_simp [hMpow]
          _ = (|f^[M] x - xStar| / lam ^ M) * lam ^ n := by rw [hpow]
      calc
        |f^[n] x - xStar| ≤ (|f^[M] x - xStar| / lam ^ M) * lam ^ n := by linarith
        _ < D * lam ^ n := mul_lt_mul_of_pos_right hMle (pow_pos hlam0 n)
  set C : ℝ := (|O'| + 1) * D + 1 + sM.sup' hsM (fun k ↦ |O (f^[k] x) - O xStar| / lam ^ k)
  have hC_sup_nonneg : 0 ≤ sM.sup' hsM (fun k ↦ |O (f^[k] x) - O xStar| / lam ^ k) :=
    le_trans (div_nonneg (abs_nonneg _) (pow_nonneg hlam0.le 0))
      (Finset.le_sup' (fun k ↦ |O (f^[k] x) - O xStar| / lam ^ k) h0sM)
  have hC_pos : 0 < C := by
    have : 0 < (|O'| + 1) * D := mul_pos (by linarith [abs_nonneg O']) hD_pos
    linarith
  refine ⟨C, hC_pos, lam, hlam0, hlam1, fun n ↦ ?_⟩
  by_cases hn : n ≤ M
  · have hmem : n ∈ sM := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : |O (f^[n] x) - O xStar| / lam ^ n < C := by
      have := Finset.le_sup' (fun k ↦ |O (f^[k] x) - O xStar| / lam ^ k) hmem
      have : 0 < (|O'| + 1) * D := mul_pos (by linarith [abs_nonneg O']) hD_pos
      linarith
    exact (div_lt_iff₀ (pow_pos hlam0 n)).mp hle
  · push Not at hn
    have h1 : |O (f^[n] x) - O xStar| ≤ (|O'| + 1) * |f^[n] x - xStar| :=
      hObound _ (hM_δ₂ n hn.le)
    have h2 : (|O'| + 1) * |f^[n] x - xStar| ≤ (|O'| + 1) * (D * lam ^ n) :=
      mul_le_mul_of_nonneg_left (hD_bound n).le (by linarith [abs_nonneg O'])
    have h3 : (|O'| + 1) * D < C := by linarith
    calc
      |O (f^[n] x) - O xStar| ≤ ((|O'| + 1) * D) * lam ^ n := by linarith
      _ < C * lam ^ n := mul_lt_mul_of_pos_right h3 (pow_pos hlam0 n)

/-- Partial geometric sum bound $\sum_{n=0}^{N} r^n \le (1 - r)^{-1}$ for $0 \le r < 1$. -/
private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), r ^ n ≤ (1 - r)⁻¹ := by
  calc
    ∑ n ∈ Finset.range (N + 1), r ^ n ≤ ∑' n : ℕ, r ^ n :=
      (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range (N + 1))
        (fun n _ ↦ pow_nonneg hr0 n)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1

/-- Exponential convergence of cumulative observable drift along a trajectory whose observable
values converge exponentially to $O(x^*)$: the long-time average equals $O(x^*)$, the drift
series is summable, and $|\Delta_N(x) - \Delta_\infty(x)| \le C \lambda^{N+1} / (1 - \lambda)$
for all $N \ge 0$. -/
theorem tendsto_observableDrift_exp {f O : ℝ → ℝ} {x xStar C lam : ℝ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ n : ℕ, |O (f^[n] x) - O xStar| ≤ C * lam ^ n) :
    observableTimeAvg f O x = O xStar ∧
      Summable (fun n : ℕ ↦ O (f^[n] x) - O xStar) ∧
      ∀ N : ℕ,
        |observableDrift f O N x - ∑' n : ℕ, (O (f^[n] x) - O xStar)| ≤
          C * lam ^ (N + 1) / (1 - lam) := by
  have hgeom_sum : Summable (fun n : ℕ ↦ C * lam ^ n) :=
    (summable_geometric_of_lt_one hlam0.le hlam1).mul_left C
  have hsum : Summable (fun n : ℕ ↦ O (f^[n] x) - O xStar) :=
    Summable.of_norm_bounded hgeom_sum (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n)
  have havg : observableTimeAvg f O x = O xStar := by
    apply observableTimeAvg_eq_of_tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (C * (1 - lam)⁻¹)) atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using ht.mul_const (C * (1 - lam)⁻¹)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hupper
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiff :
        birkhoffAverage ℝ f O (N + 1) x - O xStar =
          ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - O xStar) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hpos]
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - O xStar)|
          ≤ ∑ n ∈ Finset.range (N + 1), |O (f^[n] x) - O xStar| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (N + 1), C * lam ^ n := Finset.sum_le_sum (fun n _ ↦ hbound n)
      _ = C * ∑ n ∈ Finset.range (N + 1), lam ^ n := by rw [← Finset.mul_sum]
      _ ≤ C * (1 - lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0.le hlam1 N) hC.le
  refine ⟨havg, hsum, fun N ↦ ?_⟩
  have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
  have hdrift : observableDrift f O N x = ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - O xStar) := by
    rw [observableDrift_def, havg]
  have htail_eq :
      observableDrift f O N x - ∑' n : ℕ, (O (f^[n] x) - O xStar) =
        -(∑' k : ℕ, (O (f^[k + (N + 1)] x) - O xStar)) := by
    linarith
  rw [htail_eq, abs_neg]
  have hshift_sum : Summable (fun k : ℕ ↦ ‖O (f^[k + (N + 1)] x) - O xStar‖) :=
    hsum.norm.comp_injective (add_left_injective (N + 1))
  have hshift_geom : Summable (fun k : ℕ ↦ C * lam ^ (k + (N + 1))) :=
    hgeom_sum.comp_injective (add_left_injective (N + 1))
  calc
    |∑' k : ℕ, (O (f^[k + (N + 1)] x) - O xStar)|
        = ‖∑' k : ℕ, (O (f^[k + (N + 1)] x) - O xStar)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖O (f^[k + (N + 1)] x) - O xStar‖ := norm_tsum_le_tsum_norm hshift_sum
    _ ≤ ∑' k : ℕ, C * lam ^ (k + (N + 1)) :=
      hshift_sum.tsum_le_tsum (fun k ↦ by simpa [Real.norm_eq_abs] using hbound (k + (N + 1)))
        hshift_geom
    _ = (C * lam ^ (N + 1)) * ∑' k : ℕ, lam ^ k := by
      have hterm :
          (fun k : ℕ ↦ C * lam ^ (k + (N + 1))) = fun k : ℕ ↦ (C * lam ^ (N + 1)) * lam ^ k := by
        ext k
        rw [pow_add]
        ring
      rw [hterm, tsum_mul_left]
    _ = C * lam ^ (N + 1) / (1 - lam) := by
      rw [tsum_geometric_of_lt_one hlam0.le hlam1, div_eq_mul_inv]

/-- Tail bound for cumulative observable drift expressed directly via `asymptoticDrift`. -/
theorem observableDrift_sub_asymptoticDrift_le {f O : ℝ → ℝ} {x xStar C lam : ℝ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hbound : ∀ n : ℕ, |O (f^[n] x) - O xStar| ≤ C * lam ^ n) (N : ℕ) :
    |observableDrift f O N x - asymptoticDrift f O x| ≤ C * lam ^ (N + 1) / (1 - lam) := by
  obtain ⟨havg, _, htail⟩ := tendsto_observableDrift_exp hC hlam0 hlam1 hbound
  simpa [asymptoticDrift, havg] using htail N

/-- Mean-square bound for a sequence decaying geometrically: if $|u_n| \le A r^{n+1}$ with
$0 \le r < 1$, then $\frac{1}{N+1}\sum_{n=0}^N u_n^2 \le \frac{A^2 r^2}{(1 - r^2)(N + 1)}$. -/
private lemma finiteSeqMean_sq_le_of_exp_bound {u : ℕ → ℝ} {A r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ∀ n : ℕ, |u n| ≤ A * r ^ (n + 1)) (N : ℕ) :
    finiteSeqMean (fun n ↦ (u n) ^ 2) N ≤ (A ^ 2 * r ^ 2 / (1 - r ^ 2)) / ((N + 1 : ℕ) : ℝ) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_1
  rw [finiteSeqMean_def, div_eq_mul_inv, mul_comm _ (((N + 1 : ℕ) : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ n ∈ Finset.range (N + 1), (u n) ^ 2
        ≤ ∑ n ∈ Finset.range (N + 1), (A * r ^ (n + 1)) ^ 2 := by
          refine Finset.sum_le_sum (fun n _ ↦ ?_)
          rw [← sq_abs (u n)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu n) 2
    _ = (A ^ 2 * r ^ 2) * ∑ n ∈ Finset.range (N + 1), (r ^ 2) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      rw [pow_succ']
      ring
    _ ≤ (A ^ 2 * r ^ 2) * (1 - r ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr2_0 hr2_1 N) (by positivity)
    _ = A ^ 2 * r ^ 2 / (1 - r ^ 2) := by rw [div_eq_mul_inv]

/-- Explicit $O(1/N)$ upper bound on the trajectory drift variance for an orbit converging to
an attracting fixed point $x^*$ with $|f'(x^*)| < 1$. -/
theorem observableDriftVar_fixedPt_bound {f O : ℝ → ℝ} {xStar f' O' x : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar)
    (hf_contract : |f'| < 1) (hO_deriv : HasDerivAt O O' xStar)
    (hconv : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xStar)) :
    ∃ K ≥ 0, ∀ N : ℕ, observableDriftVar f O N x ≤ K / ((N + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, lam, hlam0, hlam1, hexp⟩ :=
    tendsto_observable_exp_of_fixedPt hf_fix hf_deriv hf_contract hO_deriv hconv
  obtain ⟨_, _, htail⟩ :=
    tendsto_observableDrift_exp hC hlam0 hlam1 (fun n ↦ (hexp n).le)
  set Δ_inf : ℝ := ∑' n : ℕ, (O (f^[n] x) - O xStar)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam2 : 0 < 1 - lam ^ 2 := by nlinarith
  set K : ℝ := C ^ 2 * lam ^ 2 / ((1 - lam) ^ 2 * (1 - lam ^ 2))
  refine ⟨K, by positivity, fun N ↦ ?_⟩
  rw [observableDriftVar_def, ← finiteSeqVar_sub_const _ Δ_inf N]
  refine le_trans (finiteSeqVar_le_mean_sq _ N) ?_
  have htail' : ∀ n : ℕ, |observableDrift f O n x - Δ_inf| ≤ (C / (1 - lam)) * lam ^ (n + 1) := by
    intro n
    convert htail n using 1
    ring
  have hsq := finiteSeqMean_sq_le_of_exp_bound hlam0.le hlam1 htail' N
  have hKeq : (C / (1 - lam)) ^ 2 * lam ^ 2 / (1 - lam ^ 2) = K := by
    dsimp [K]
    field_simp [h1lam.ne', h1lam2.ne']
  simpa [hKeq] using hsq

/-- Big-$O$ bound on `atTop` from a `K / (N + 1)` decay estimate on `ℕ`. -/
private lemma isBigO_inv_of_bound_div_succ {g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ N : ℕ, |g N| ≤ K / ((N + 1 : ℕ) : ℝ)) :
    g =O[atTop] (fun N : ℕ ↦ ((N : ℝ))⁻¹) := by
  refine IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_succ : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
  calc
    |g N| ≤ K * ((N + 1 : ℕ) : ℝ)⁻¹ := by simpa [div_eq_mul_inv] using hbound N
    _ ≤ K * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hNpos hle_succ) hK

/-- For an orbit converging to an attracting fixed point $x^*$ with $|f'(x^*)| < 1$, the
trajectory observable drift variance $\sigma_N^2(x)$ converges to $0$ as $N \to \infty$. -/
theorem observableDriftVar_fixedPt_tendsto_zero {f O : ℝ → ℝ} {xStar f' O' x : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar)
    (hf_contract : |f'| < 1) (hO_deriv : HasDerivAt O O' xStar)
    (hconv : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xStar)) :
    Tendsto (fun N : ℕ ↦ observableDriftVar f O N x) atTop (𝓝 0) := by
  obtain ⟨K, _, hKbound⟩ :=
    observableDriftVar_fixedPt_bound hf_fix hf_deriv hf_contract hO_deriv hconv
  have hupper : Tendsto (fun N : ℕ ↦ K / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using ht.const_mul K
  exact squeeze_zero (fun N ↦ observableDriftVar_nonneg f O N x) hKbound hupper

/-- Asymptotic $O(1/N)$ scaling of the trajectory observable drift variance along an orbit
converging to an attracting fixed point $x^*$ with $|f'(x^*)| < 1$. -/
theorem observableDriftVar_fixedPt_isBigO {f O : ℝ → ℝ} {xStar f' O' x : ℝ}
    (hf_fix : f xStar = xStar) (hf_deriv : HasDerivAt f f' xStar)
    (hf_contract : |f'| < 1) (hO_deriv : HasDerivAt O O' xStar)
    (hconv : Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 xStar)) :
    (fun N : ℕ ↦ observableDriftVar f O N x) =O[atTop] (fun N : ℕ ↦ ((N : ℝ))⁻¹) := by
  obtain ⟨K, hK, hKbound⟩ :=
    observableDriftVar_fixedPt_bound hf_fix hf_deriv hf_contract hO_deriv hconv
  refine isBigO_inv_of_bound_div_succ hK (fun N ↦ ?_)
  rw [abs_of_nonneg (observableDriftVar_nonneg f O N x)]
  exact hKbound N

/-- Joint exponential decay of even and odd iterates along an orbit converging to an attracting
period-$2$ cycle $\{x_0^*, x_1^*\}$. -/
private lemma exists_periodTwo_exp_bounds {f O : ℝ → ℝ} {x₀ x₁ g₀' g₁' O₀' O₁' x : ℝ}
    (hx₀ : f x₀ = x₁) (hx₁ : f x₁ = x₀)
    (hg₀ : HasDerivAt (f^[2]) g₀' x₀) (hg₁ : HasDerivAt (f^[2]) g₁' x₁)
    (hg₀_lt : |g₀'| < 1) (hg₁_lt : |g₁'| < 1)
    (hO₀ : HasDerivAt O O₀' x₀) (hO₁ : HasDerivAt O O₁' x₁)
    (hconv_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x) atTop (𝓝 x₀))
    (hconv_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x) atTop (𝓝 x₁)) :
    ∃ C > 0, ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (∀ m : ℕ, |O (f^[2 * m] x) - O x₀| ≤ C * lam ^ (2 * m)) ∧
      (∀ m : ℕ, |O (f^[2 * m + 1] x) - O x₁| ≤ C * lam ^ (2 * m + 1)) := by
  have hg₀_fix : (f^[2]) x₀ = x₀ := by simp [Function.iterate_succ_apply', hx₀, hx₁]
  have hg₁_fix : (f^[2]) x₁ = x₁ := by simp [Function.iterate_succ_apply', hx₀, hx₁]
  have hconv₀ : Tendsto (fun m : ℕ ↦ (f^[2])^[m] x) atTop (𝓝 x₀) := by
    have hfun : (fun m : ℕ ↦ (f^[2])^[m] x) = (fun m : ℕ ↦ f^[2 * m] x) := by
      ext m; rw [← Function.iterate_mul]
    rwa [hfun]
  have hconv₁ : Tendsto (fun m : ℕ ↦ (f^[2])^[m] (f x)) atTop (𝓝 x₁) := by
    have hfun : (fun m : ℕ ↦ (f^[2])^[m] (f x)) = (fun m : ℕ ↦ f^[2 * m + 1] x) := by
      ext m; rw [← Function.iterate_mul, ← Function.iterate_succ_apply]
    rwa [hfun]
  obtain ⟨C₀, hC₀, lam₀, hlam₀0, hlam₀1, hexp₀⟩ :=
    tendsto_observable_exp_of_fixedPt hg₀_fix hg₀ hg₀_lt hO₀ hconv₀
  obtain ⟨C₁, hC₁, lam₁, hlam₁0, hlam₁1, hexp₁⟩ :=
    tendsto_observable_exp_of_fixedPt hg₁_fix hg₁ hg₁_lt hO₁ hconv₁
  set r : ℝ := max lam₀ lam₁
  have hr0 : 0 < r := lt_of_lt_of_le hlam₀0 (le_max_left _ _)
  have hr1 : r < 1 := max_lt hlam₀1 hlam₁1
  set lam : ℝ := Real.sqrt r
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hr0
  have hlam1 : lam < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hr1)
  have hlam_sq : lam ^ 2 = r := Real.sq_sqrt hr0.le
  set C : ℝ := max C₀ (C₁ / lam)
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC, lam, hlam0, hlam1, fun m ↦ ?_, fun m ↦ ?_⟩
  · have h0 := hexp₀ m
    rw [← Function.iterate_mul] at h0
    have hpow : lam₀ ^ m ≤ lam ^ (2 * m) := by
      rw [pow_mul, hlam_sq]
      exact pow_le_pow_left₀ hlam₀0.le (le_max_left _ _) m
    calc
      |O (f^[2 * m] x) - O x₀| ≤ C₀ * lam₀ ^ m := h0.le
      _ ≤ C * lam ^ (2 * m) :=
        mul_le_mul (le_max_left _ _) hpow (pow_nonneg hlam₀0.le m) hC.le
  · have h1 := hexp₁ m
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply] at h1
    have hpow : lam₁ ^ m ≤ lam ^ (2 * m) := by
      rw [pow_mul, hlam_sq]
      exact pow_le_pow_left₀ hlam₁0.le (le_max_right _ _) m
    calc
      |O (f^[2 * m + 1] x) - O x₁| ≤ C₁ * lam₁ ^ m := h1.le
      _ = (C₁ / lam) * (lam * lam₁ ^ m) := by field_simp [hlam0.ne']
      _ ≤ C * (lam * lam ^ (2 * m)) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left hpow hlam0.le)
          (by positivity) hC.le
      _ = C * lam ^ (2 * m + 1) := by rw [pow_succ']

/-- Splitting a finite sum $\sum_{n=0}^N u_n$ into even and odd index sums. -/
private lemma sum_range_succ_even_odd (u : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), u n =
      (∑ m ∈ Finset.range (N / 2 + 1), u (2 * m)) +
        (∑ m ∈ Finset.range ((N + 1) / 2), u (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (k + k) / 2 = k := by omega
      have hidx : k + k + 1 = 2 * k + 1 := by ring
      rw [h1, h2, h3, hidx, Finset.sum_range_succ (fun m ↦ u (2 * m + 1)) k]
      ring
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (fun m ↦ u (2 * m)) (k + 1)]
      have hidx : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [hidx]
      ring

/-- Parity count identity:
$\lfloor N/2 \rfloor + 1 - \lfloor (N+1)/2 \rfloor = \frac{1 + (-1)^N}{2}$. -/
private lemma nat_half_diff_eq (N : ℕ) :
    ((N / 2 + 1 : ℕ) : ℝ) - (((N + 1) / 2 : ℕ) : ℝ) = (1 + (-1 : ℝ) ^ N) / 2 := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2, ← two_mul, pow_mul]
    push_cast
    norm_num
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2, pow_succ, pow_mul]
    push_cast
    norm_num

/-- Alternating partial sum $\sum_{n=0}^N (-1)^n = \frac{1 + (-1)^N}{2}$. -/
private lemma sum_neg_one_pow_range_succ (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n = (1 + (-1 : ℝ) ^ N) / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Upper bound $|(1 + (-1)^N) / 2| \le 1$ for all $N \in \mathbb{N}$. -/
private lemma abs_one_add_neg_one_pow_div_two_le_one (N : ℕ) :
    |(1 + (-1 : ℝ) ^ N) / 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |1 + (-1 : ℝ) ^ N| / 2 ≤ (|1| + |(-1 : ℝ) ^ N|) / 2 := by
      gcongr
      exact abs_add_le _ _
    _ = 1 := by
      rw [abs_one, abs_pow, abs_neg, abs_one, one_pow]
      norm_num

/-- Along a trajectory converging to an attracting period-$2$ limit cycle $\{x_0^*, x_1^*\}$,
the long-time observable average equals $\frac{1}{2}(O(x_0^*) + O(x_1^*))$. -/
theorem observableTimeAvg_periodTwo {f O : ℝ → ℝ} {x₀ x₁ g₀' g₁' O₀' O₁' x : ℝ}
    (hx₀ : f x₀ = x₁) (hx₁ : f x₁ = x₀)
    (hg₀ : HasDerivAt (f^[2]) g₀' x₀) (hg₁ : HasDerivAt (f^[2]) g₁' x₁)
    (hg₀_lt : |g₀'| < 1) (hg₁_lt : |g₁'| < 1)
    (hO₀ : HasDerivAt O O₀' x₀) (hO₁ : HasDerivAt O O₁' x₁)
    (hconv_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x) atTop (𝓝 x₀))
    (hconv_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x) atTop (𝓝 x₁)) :
    observableTimeAvg f O x = (O x₀ + O x₁) / 2 := by
  obtain ⟨C, hC, lam, hlam0, hlam1, heven, hodd⟩ :=
    exists_periodTwo_exp_bounds hx₀ hx₁ hg₀ hg₁ hg₀_lt hg₁_lt hO₀ hO₁ hconv_even hconv_odd
  set μ : ℝ := (O x₀ + O x₁) / 2
  set δ₀ : ℝ := (O x₁ - O x₀) / 2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  apply observableTimeAvg_eq_of_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set B : ℝ := 2 * C * (1 - lam)⁻¹ + |δ₀|
  have hupper : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * B) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ht.mul_const B
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hupper
  have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiff :
      birkhoffAverage ℝ f O (N + 1) x - μ =
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - μ) := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hpos]
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsplit := sum_range_succ_even_odd (fun n ↦ O (f^[n] x) - μ) N
  have heven_eq :
      ∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - μ) =
        (∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)) -
          ((N / 2 + 1 : ℕ) : ℝ) * δ₀ := by
    have hterm :
        (fun m : ℕ ↦ O (f^[2 * m] x) - μ) = fun m : ℕ ↦ (O (f^[2 * m] x) - O x₀) - δ₀ := by
      ext m; dsimp [μ, δ₀]; ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hodd_eq :
      ∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - μ) =
        (∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)) +
          (((N + 1) / 2 : ℕ) : ℝ) * δ₀ := by
    have hterm :
        (fun m : ℕ ↦ O (f^[2 * m + 1] x) - μ) = fun m : ℕ ↦ (O (f^[2 * m + 1] x) - O x₁) + δ₀ := by
      ext m; dsimp [μ, δ₀]; ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_id :
      ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - μ) =
        (∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)) +
          (∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)) -
          ((1 + (-1 : ℝ) ^ N) / 2) * δ₀ := by
    rw [hsplit, heven_eq, hodd_eq, ← nat_half_diff_eq N]
    ring
  rw [hsum_id]
  have hb1 :
      |∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)| ≤ C * (1 - lam)⁻¹ := by
    calc
      |∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)|
          ≤ ∑ m ∈ Finset.range (N / 2 + 1), |O (f^[2 * m] x) - O x₀| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (N / 2 + 1), C * lam ^ (2 * m) :=
        Finset.sum_le_sum (fun m _ ↦ heven m)
      _ ≤ ∑ m ∈ Finset.range (N / 2 + 1), C * lam ^ m := by
        refine Finset.sum_le_sum (fun m _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hlam0.le hlam1.le (by omega)) hC.le
      _ = C * ∑ m ∈ Finset.range (N / 2 + 1), lam ^ m := by rw [← Finset.mul_sum]
      _ ≤ C * (1 - lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0.le hlam1 (N / 2)) hC.le
  have hb2 :
      |∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)| ≤ C * (1 - lam)⁻¹ := by
    calc
      |∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)|
          ≤ ∑ m ∈ Finset.range ((N + 1) / 2), |O (f^[2 * m + 1] x) - O x₁| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range ((N + 1) / 2), C * lam ^ (2 * m + 1) :=
        Finset.sum_le_sum (fun m _ ↦ hodd m)
      _ ≤ ∑ m ∈ Finset.range ((N + 1) / 2), C * lam ^ m := by
        refine Finset.sum_le_sum (fun m _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hlam0.le hlam1.le (by omega)) hC.le
      _ = C * ∑ m ∈ Finset.range ((N + 1) / 2), lam ^ m := by rw [← Finset.mul_sum]
      _ ≤ C * ∑ m ∈ Finset.range ((N + 1) / 2 + 1), lam ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
          (fun _ _ _ ↦ pow_nonneg hlam0.le _)
      _ ≤ C * (1 - lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0.le hlam1 ((N + 1) / 2)) hC.le
  have hb3 : |((1 + (-1 : ℝ) ^ N) / 2) * δ₀| ≤ |δ₀| := by
    rw [abs_mul]
    calc
      |(1 + (-1 : ℝ) ^ N) / 2| * |δ₀| ≤ 1 * |δ₀| :=
        mul_le_mul_of_nonneg_right (abs_one_add_neg_one_pow_div_two_le_one N) (abs_nonneg _)
      _ = |δ₀| := one_mul _
  calc
    |(∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)) +
        (∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)) -
        ((1 + (-1 : ℝ) ^ N) / 2) * δ₀|
        ≤ |(∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)) +
            (∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁))| +
            |((1 + (-1 : ℝ) ^ N) / 2) * δ₀| := abs_sub _ _
    _ ≤ (|∑ m ∈ Finset.range (N / 2 + 1), (O (f^[2 * m] x) - O x₀)| +
          |∑ m ∈ Finset.range ((N + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)|) +
          |((1 + (-1 : ℝ) ^ N) / 2) * δ₀| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C * (1 - lam)⁻¹ + C * (1 - lam)⁻¹ + |δ₀| := by linarith
    _ = B := by dsimp [B]; ring

/-- Exponential convergence of the combined even-odd partial drift sum
$\zeta_N(x) = \sum_{m=0}^{\lfloor N/2 \rfloor}(O(f^{2m}(x)) - O(x_0^*)) +
\sum_{m=0}^{\lfloor (N-1)/2 \rfloor}(O(f^{2m+1}(x)) - O(x_1^*))$. -/
private lemma exists_periodTwo_zeta_exp {f O : ℝ → ℝ} {x x₀ x₁ C lam : ℝ}
    (hC : 0 < C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heven : ∀ m : ℕ, |O (f^[2 * m] x) - O x₀| ≤ C * lam ^ (2 * m))
    (hodd : ∀ m : ℕ, |O (f^[2 * m + 1] x) - O x₁| ≤ C * lam ^ (2 * m + 1)) :
    ∃ ζ_inf : ℝ, ∀ n : ℕ,
      |((∑ m ∈ Finset.range (n / 2 + 1), (O (f^[2 * m] x) - O x₀)) +
        (∑ m ∈ Finset.range ((n + 1) / 2), (O (f^[2 * m + 1] x) - O x₁))) - ζ_inf| ≤
        (2 * C / (1 - lam ^ 2)) * lam ^ (n + 1) := by
  have hr0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hr1 : lam ^ 2 < 1 := by nlinarith
  have h1r : 0 < 1 - lam ^ 2 := sub_pos.mpr hr1
  let ae : ℕ → ℝ := fun m ↦ O (f^[2 * m] x) - O x₀
  let ao : ℕ → ℝ := fun m ↦ O (f^[2 * m + 1] x) - O x₁
  have hsume_dom : Summable (fun m : ℕ ↦ C * (lam ^ 2) ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hsumo_dom : Summable (fun m : ℕ ↦ (C * lam) * (lam ^ 2) ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (C * lam)
  have hsume : Summable ae := Summable.of_norm_bounded hsume_dom (fun m ↦ by
    simpa [ae, Real.norm_eq_abs, pow_mul] using heven m)
  have hsumo : Summable ao := Summable.of_norm_bounded hsumo_dom (fun m ↦ by
    have hpow : lam ^ (2 * m + 1) = lam * (lam ^ 2) ^ m := by rw [pow_succ', pow_mul]
    simpa [ao, Real.norm_eq_abs, hpow, mul_assoc] using hodd m)
  refine ⟨(∑' m : ℕ, ae m) + (∑' m : ℕ, ao m), fun n ↦ ?_⟩
  have hte :
      |(∑ m ∈ Finset.range (n / 2 + 1), ae m) - ∑' m : ℕ, ae m| ≤
        (C / (1 - lam ^ 2)) * lam ^ (n + 1) := by
    have hsp := hsume.sum_add_tsum_nat_add (n / 2 + 1)
    have hrew : (∑ m ∈ Finset.range (n / 2 + 1), ae m) - ∑' m : ℕ, ae m =
        -(∑' k : ℕ, ae (k + (n / 2 + 1))) := by linarith
    rw [hrew, abs_neg]
    have hsh : Summable (fun k : ℕ ↦ ‖ae (k + (n / 2 + 1))‖) :=
      hsume.norm.comp_injective (add_left_injective (n / 2 + 1))
    have hshd : Summable (fun k : ℕ ↦ C * (lam ^ 2) ^ (k + (n / 2 + 1))) :=
      hsume_dom.comp_injective (add_left_injective (n / 2 + 1))
    calc
      |∑' k : ℕ, ae (k + (n / 2 + 1))|
          = ‖∑' k : ℕ, ae (k + (n / 2 + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖ae (k + (n / 2 + 1))‖ := norm_tsum_le_tsum_norm hsh
      _ ≤ ∑' k : ℕ, C * (lam ^ 2) ^ (k + (n / 2 + 1)) :=
        hsh.tsum_le_tsum (fun k ↦ by
          simpa [ae, Real.norm_eq_abs, pow_mul] using heven (k + (n / 2 + 1))) hshd
      _ = (C * (lam ^ 2) ^ (n / 2 + 1)) * ∑' k : ℕ, (lam ^ 2) ^ k := by
        have ht : (fun k : ℕ ↦ C * (lam ^ 2) ^ (k + (n / 2 + 1))) =
            fun k : ℕ ↦ (C * (lam ^ 2) ^ (n / 2 + 1)) * (lam ^ 2) ^ k := by
          ext k; rw [pow_add]; ring
        rw [ht, tsum_mul_left]
      _ = (C / (1 - lam ^ 2)) * lam ^ (2 * (n / 2 + 1)) := by
        rw [tsum_geometric_of_lt_one hr0 hr1, ← pow_mul]
        ring
      _ ≤ (C / (1 - lam ^ 2)) * lam ^ (n + 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hlam0.le hlam1.le (by omega)) (by positivity)
  have hto :
      |(∑ m ∈ Finset.range ((n + 1) / 2), ao m) - ∑' m : ℕ, ao m| ≤
        (C / (1 - lam ^ 2)) * lam ^ (n + 1) := by
    have hsp := hsumo.sum_add_tsum_nat_add ((n + 1) / 2)
    have hrew : (∑ m ∈ Finset.range ((n + 1) / 2), ao m) - ∑' m : ℕ, ao m =
        -(∑' k : ℕ, ao (k + (n + 1) / 2)) := by linarith
    rw [hrew, abs_neg]
    have hsh : Summable (fun k : ℕ ↦ ‖ao (k + (n + 1) / 2)‖) :=
      hsumo.norm.comp_injective (add_left_injective ((n + 1) / 2))
    have hshd : Summable (fun k : ℕ ↦ (C * lam) * (lam ^ 2) ^ (k + (n + 1) / 2)) :=
      hsumo_dom.comp_injective (add_left_injective ((n + 1) / 2))
    calc
      |∑' k : ℕ, ao (k + (n + 1) / 2)|
          = ‖∑' k : ℕ, ao (k + (n + 1) / 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖ao (k + (n + 1) / 2)‖ := norm_tsum_le_tsum_norm hsh
      _ ≤ ∑' k : ℕ, (C * lam) * (lam ^ 2) ^ (k + (n + 1) / 2) :=
        hsh.tsum_le_tsum (fun k ↦ by
          have hpow : lam ^ (2 * (k + (n + 1) / 2) + 1) = lam * (lam ^ 2) ^ (k + (n + 1) / 2) := by
            rw [pow_succ', pow_mul]
          simpa [ao, Real.norm_eq_abs, hpow, mul_assoc] using hodd (k + (n + 1) / 2)) hshd
      _ = ((C * lam) * (lam ^ 2) ^ ((n + 1) / 2)) * ∑' k : ℕ, (lam ^ 2) ^ k := by
        have ht : (fun k : ℕ ↦ (C * lam) * (lam ^ 2) ^ (k + (n + 1) / 2)) =
            fun k : ℕ ↦ ((C * lam) * (lam ^ 2) ^ ((n + 1) / 2)) * (lam ^ 2) ^ k := by
          ext k; rw [pow_add]; ring
        rw [ht, tsum_mul_left]
      _ = (C / (1 - lam ^ 2)) * lam ^ (2 * ((n + 1) / 2) + 1) := by
        rw [tsum_geometric_of_lt_one hr0 hr1, ← pow_mul, pow_succ']
        ring
      _ ≤ (C / (1 - lam ^ 2)) * lam ^ (n + 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hlam0.le hlam1.le (by omega)) (by positivity)
  have hcomb :
      ((∑ m ∈ Finset.range (n / 2 + 1), ae m) + (∑ m ∈ Finset.range ((n + 1) / 2), ao m)) -
        ((∑' m : ℕ, ae m) + (∑' m : ℕ, ao m)) =
      ((∑ m ∈ Finset.range (n / 2 + 1), ae m) - ∑' m : ℕ, ae m) +
        ((∑ m ∈ Finset.range ((n + 1) / 2), ao m) - ∑' m : ℕ, ao m) := by ring
  rw [hcomb]
  calc
    |((∑ m ∈ Finset.range (n / 2 + 1), ae m) - ∑' m : ℕ, ae m) +
        ((∑ m ∈ Finset.range ((n + 1) / 2), ao m) - ∑' m : ℕ, ao m)|
        ≤ |(∑ m ∈ Finset.range (n / 2 + 1), ae m) - ∑' m : ℕ, ae m| +
            |(∑ m ∈ Finset.range ((n + 1) / 2), ao m) - ∑' m : ℕ, ao m| := abs_add_le _ _
    _ ≤ (C / (1 - lam ^ 2)) * lam ^ (n + 1) + (C / (1 - lam ^ 2)) * lam ^ (n + 1) :=
      add_le_add hte hto
    _ = (2 * C / (1 - lam ^ 2)) * lam ^ (n + 1) := by ring

/-- Variance bound for a sequence $e_n - \frac{\delta_0}{2}(-1)^n$ where
$|e_n| \le C' \lambda^{n+1}$. -/
private lemma finiteSeqVar_sub_alt_bound {e : ℕ → ℝ} {δ₀ C' lam : ℝ}
    (hC' : 0 ≤ C') (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (he : ∀ n : ℕ, |e n| ≤ C' * lam ^ (n + 1)) (N : ℕ) :
    let s : ℕ → ℝ := fun n ↦ (δ₀ / 2) * (-1 : ℝ) ^ n
    |finiteSeqVar (fun n ↦ e n - s n) N - (|δ₀| / 2) ^ 2| ≤
      (C' ^ 2 * lam ^ 2 / (1 - lam ^ 2) + C' * |δ₀| * lam / (1 - lam) +
        (C' * lam / (1 - lam) + |δ₀| / 2) ^ 2) / ((N + 1 : ℕ) : ℝ) := by
  intro s
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam2 : 0 < 1 - lam ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hpos_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
  have hs_sq : ∀ n : ℕ, (s n) ^ 2 = (|δ₀| / 2) ^ 2 := by
    intro n
    dsimp [s]
    have hneg1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      ((δ₀ / 2) * (-1 : ℝ) ^ n) ^ 2 = (δ₀ / 2) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 := by ring
      _ = (δ₀ / 2) ^ 2 := by rw [hneg1, mul_one]
      _ = (|δ₀| / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have hmean_s_sq : finiteSeqMean (fun n ↦ (s n) ^ 2) N = (|δ₀| / 2) ^ 2 := by
    simp only [finiteSeqMean_def, hs_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hpos_ne]
  have hmean_es_sq :
      finiteSeqMean (fun n ↦ (e n - s n) ^ 2) N - (|δ₀| / 2) ^ 2 =
        finiteSeqMean (fun n ↦ (e n) ^ 2) N - 2 * finiteSeqMean (fun n ↦ e n * s n) N := by
    rw [← hmean_s_sq]
    simp only [finiteSeqMean_def, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hmean_lin : finiteSeqMean (fun n ↦ e n - s n) N = finiteSeqMean e N - finiteSeqMean s N := by
    simp only [finiteSeqMean_def, Finset.sum_sub_distrib]
    ring
  have hvar_eq :
      finiteSeqVar (fun n ↦ e n - s n) N - (|δ₀| / 2) ^ 2 =
        finiteSeqMean (fun n ↦ (e n) ^ 2) N - 2 * finiteSeqMean (fun n ↦ e n * s n) N -
          (finiteSeqMean e N - finiteSeqMean s N) ^ 2 := by
    rw [finiteSeqVar_def, hmean_lin]
    linarith [hmean_es_sq]
  have hbA :
      |finiteSeqMean (fun n ↦ (e n) ^ 2) N| ≤
        (C' ^ 2 * lam ^ 2 / (1 - lam ^ 2)) / ((N + 1 : ℕ) : ℝ) := by
    rw [abs_of_nonneg (by
      rw [finiteSeqMean_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))]
    exact finiteSeqMean_sq_le_of_exp_bound hlam0 hlam1 he N
  have hsum_lam : ∑ n ∈ Finset.range (N + 1), lam ^ (n + 1) ≤ lam / (1 - lam) := by
    calc
      ∑ n ∈ Finset.range (N + 1), lam ^ (n + 1) = lam * ∑ n ∈ Finset.range (N + 1), lam ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ ↦ by rw [pow_succ'])
      _ ≤ lam * (1 - lam)⁻¹ :=
        mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hlam0 hlam1 N) hlam0
      _ = lam / (1 - lam) := by rw [div_eq_mul_inv]
  have hbB :
      |2 * finiteSeqMean (fun n ↦ e n * s n) N| ≤
        (C' * |δ₀| * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ) := by
    rw [finiteSeqMean_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_pos (inv_pos.mpr hpos)]
    calc
      2 * (((N + 1 : ℕ) : ℝ)⁻¹ * |∑ n ∈ Finset.range (N + 1), e n * s n|)
          ≤ 2 * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), |e n * s n|) := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 2 * (((N + 1 : ℕ) : ℝ)⁻¹ *
            ∑ n ∈ Finset.range (N + 1), (C' * lam ^ (n + 1)) * (|δ₀| / 2)) := by
            gcongr with n _
            rw [abs_mul]
            have hsn : |s n| = |δ₀| / 2 := by
              dsimp [s]
              rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_neg,
                abs_one, one_pow, mul_one]
            rw [hsn]
            exact mul_le_mul_of_nonneg_right (he n) (by positivity)
      _ = ((N + 1 : ℕ) : ℝ)⁻¹ * (C' * |δ₀| * ∑ n ∈ Finset.range (N + 1), lam ^ (n + 1)) := by
        have hsum_eq :
            ∑ n ∈ Finset.range (N + 1), (C' * lam ^ (n + 1)) * (|δ₀| / 2) =
              (C' * (|δ₀| / 2)) * ∑ n ∈ Finset.range (N + 1), lam ^ (n + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ ↦ by ring)
        rw [hsum_eq]
        ring
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (C' * |δ₀| * (lam / (1 - lam))) := by
        gcongr
      _ = (C' * |δ₀| * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ) := by ring
  have hb_e : |finiteSeqMean e N| ≤ (C' * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ) := by
    rw [finiteSeqMean_def, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc
      ((N + 1 : ℕ) : ℝ)⁻¹ * |∑ n ∈ Finset.range (N + 1), e n|
          ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), |e n| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), C' * lam ^ (n + 1) := by
            gcongr with n _
            exact he n
      _ = ((N + 1 : ℕ) : ℝ)⁻¹ * (C' * ∑ n ∈ Finset.range (N + 1), lam ^ (n + 1)) := by
        rw [← Finset.mul_sum]
      _ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (C' * (lam / (1 - lam))) := by gcongr
      _ = (C' * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ) := by ring
  have hb_s : |finiteSeqMean s N| ≤ (|δ₀| / 2) / ((N + 1 : ℕ) : ℝ) := by
    rw [finiteSeqMean_def, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hsum_s :
        ∑ n ∈ Finset.range (N + 1), s n = (δ₀ / 2) * ((1 + (-1 : ℝ) ^ N) / 2) := by
      dsimp [s]
      rw [← Finset.mul_sum, sum_neg_one_pow_range_succ]
    rw [hsum_s, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      ((N + 1 : ℕ) : ℝ)⁻¹ * (|δ₀| / 2 * |(1 + (-1 : ℝ) ^ N) / 2|)
          ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (|δ₀| / 2 * 1) := by
            gcongr
            exact abs_one_add_neg_one_pow_div_two_le_one N
      _ = (|δ₀| / 2) / ((N + 1 : ℕ) : ℝ) := by ring
  set B : ℝ := C' * lam / (1 - lam) + |δ₀| / 2
  have hB : 0 ≤ B := by positivity
  have hbC : |(finiteSeqMean e N - finiteSeqMean s N) ^ 2| ≤ B ^ 2 / ((N + 1 : ℕ) : ℝ) := by
    have hdiff_le : |finiteSeqMean e N - finiteSeqMean s N| ≤ B / ((N + 1 : ℕ) : ℝ) := by
      calc
        |finiteSeqMean e N - finiteSeqMean s N|
            ≤ |finiteSeqMean e N| + |finiteSeqMean s N| := abs_sub _ _
        _ ≤ (C' * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ) + (|δ₀| / 2) / ((N + 1 : ℕ) : ℝ) :=
          add_le_add hb_e hb_s
        _ = B / ((N + 1 : ℕ) : ℝ) := by dsimp [B]; ring
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq_le : (finiteSeqMean e N - finiteSeqMean s N) ^ 2 ≤ (B / ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← sq_abs (finiteSeqMean e N - finiteSeqMean s N)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    have hge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hdiv_le : (B / ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ B ^ 2 / ((N + 1 : ℕ) : ℝ) := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
      rw [sq, mul_inv]
      calc
        ((N + 1 : ℕ) : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)⁻¹
            ≤ 1 * ((N + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (by positivity)
        _ = ((N + 1 : ℕ) : ℝ)⁻¹ := one_mul _
    exact le_trans hsq_le hdiv_le
  rw [hvar_eq]
  calc
    |finiteSeqMean (fun n ↦ (e n) ^ 2) N - 2 * finiteSeqMean (fun n ↦ e n * s n) N -
        (finiteSeqMean e N - finiteSeqMean s N) ^ 2|
        ≤ |finiteSeqMean (fun n ↦ (e n) ^ 2) N - 2 * finiteSeqMean (fun n ↦ e n * s n) N| +
            |(finiteSeqMean e N - finiteSeqMean s N) ^ 2| := abs_sub _ _
    _ ≤ (|finiteSeqMean (fun n ↦ (e n) ^ 2) N| + |2 * finiteSeqMean (fun n ↦ e n * s n) N|) +
          |(finiteSeqMean e N - finiteSeqMean s N) ^ 2| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((C' ^ 2 * lam ^ 2 / (1 - lam ^ 2)) / ((N + 1 : ℕ) : ℝ) +
          (C' * |δ₀| * lam / (1 - lam)) / ((N + 1 : ℕ) : ℝ)) +
          B ^ 2 / ((N + 1 : ℕ) : ℝ) := add_le_add (add_le_add hbA hbB) hbC
    _ = (C' ^ 2 * lam ^ 2 / (1 - lam ^ 2) + C' * |δ₀| * lam / (1 - lam) + B ^ 2) /
          ((N + 1 : ℕ) : ℝ) := by ring

/-- Explicit $O(1/N)$ convergence bound for the trajectory drift variance along an orbit
converging to an attracting period-$2$ limit cycle $\{x_0^*, x_1^*\}$:
$|\sigma_N^2(x) - \delta^2 / 4| \le K / (N + 1)$ where $\delta = |O(x_1^*) - O(x_0^*)| / 2$. -/
theorem observableDriftVar_periodTwo_bound {f O : ℝ → ℝ} {x₀ x₁ g₀' g₁' O₀' O₁' x : ℝ}
    (hx₀ : f x₀ = x₁) (hx₁ : f x₁ = x₀)
    (hg₀ : HasDerivAt (f^[2]) g₀' x₀) (hg₁ : HasDerivAt (f^[2]) g₁' x₁)
    (hg₀_lt : |g₀'| < 1) (hg₁_lt : |g₁'| < 1)
    (hO₀ : HasDerivAt O O₀' x₀) (hO₁ : HasDerivAt O O₁' x₁)
    (hconv_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x) atTop (𝓝 x₀))
    (hconv_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x) atTop (𝓝 x₁)) :
    let delta := |O x₁ - O x₀| / 2
    ∃ K ≥ 0, ∀ N : ℕ,
      |observableDriftVar f O N x - delta ^ 2 / 4| ≤ K / ((N + 1 : ℕ) : ℝ) := by
  intro delta
  have havg :=
    observableTimeAvg_periodTwo hx₀ hx₁ hg₀ hg₁ hg₀_lt hg₁_lt hO₀ hO₁ hconv_even hconv_odd
  obtain ⟨C, hC, lam, hlam0, hlam1, heven, hodd⟩ :=
    exists_periodTwo_exp_bounds hx₀ hx₁ hg₀ hg₁ hg₀_lt hg₁_lt hO₀ hO₁ hconv_even hconv_odd
  obtain ⟨ζ_inf, hζ⟩ := exists_periodTwo_zeta_exp hC hlam0 hlam1 heven hodd
  set δ₀ : ℝ := (O x₁ - O x₀) / 2
  set C' : ℝ := 2 * C / (1 - lam ^ 2)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam2 : 0 < 1 - lam ^ 2 := by nlinarith
  have hC' : 0 ≤ C' := by positivity
  let ζ : ℕ → ℝ := fun n ↦
    (∑ m ∈ Finset.range (n / 2 + 1), (O (f^[2 * m] x) - O x₀)) +
      (∑ m ∈ Finset.range ((n + 1) / 2), (O (f^[2 * m + 1] x) - O x₁))
  have hdrift_eq : ∀ n : ℕ,
      observableDrift f O n x = (ζ_inf - δ₀ / 2) + ((ζ n - ζ_inf) - (δ₀ / 2) * (-1 : ℝ) ^ n) := by
    intro n
    have h1 : observableDrift f O n x =
        ∑ k ∈ Finset.range (n + 1), (O (f^[k] x) - (O x₀ + O x₁) / 2) := by
      rw [observableDrift_def, havg]
    have hsplit := sum_range_succ_even_odd (fun k ↦ O (f^[k] x) - (O x₀ + O x₁) / 2) n
    have heven_eq :
        ∑ m ∈ Finset.range (n / 2 + 1), (O (f^[2 * m] x) - (O x₀ + O x₁) / 2) =
          (∑ m ∈ Finset.range (n / 2 + 1), (O (f^[2 * m] x) - O x₀)) -
            ((n / 2 + 1 : ℕ) : ℝ) * δ₀ := by
      have hterm : (fun m : ℕ ↦ O (f^[2 * m] x) - (O x₀ + O x₁) / 2) =
          fun m : ℕ ↦ (O (f^[2 * m] x) - O x₀) - δ₀ := by
        ext m; dsimp [δ₀]; ring
      rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hodd_eq :
        ∑ m ∈ Finset.range ((n + 1) / 2), (O (f^[2 * m + 1] x) - (O x₀ + O x₁) / 2) =
          (∑ m ∈ Finset.range ((n + 1) / 2), (O (f^[2 * m + 1] x) - O x₁)) +
            (((n + 1) / 2 : ℕ) : ℝ) * δ₀ := by
      have hterm : (fun m : ℕ ↦ O (f^[2 * m + 1] x) - (O x₀ + O x₁) / 2) =
          fun m : ℕ ↦ (O (f^[2 * m + 1] x) - O x₁) + δ₀ := by
        ext m; dsimp [δ₀]; ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, hsplit, heven_eq, hodd_eq]
    have hpar := nat_half_diff_eq n
    dsimp [ζ]
    linear_combination -δ₀ * hpar
  set K : ℝ :=
    C' ^ 2 * lam ^ 2 / (1 - lam ^ 2) + C' * |δ₀| * lam / (1 - lam) +
      (C' * lam / (1 - lam) + |δ₀| / 2) ^ 2
  refine ⟨K, by positivity, fun N ↦ ?_⟩
  have hvar_shift :
      observableDriftVar f O N x =
        finiteSeqVar (fun n ↦ (ζ n - ζ_inf) - (δ₀ / 2) * (-1 : ℝ) ^ n) N := by
    rw [observableDriftVar_def, ← finiteSeqVar_sub_const _ (ζ_inf - δ₀ / 2) N]
    congr 1
    ext n
    rw [hdrift_eq n]
    ring
  have hdelta_eq : delta ^ 2 / 4 = (|δ₀| / 2) ^ 2 := by
    dsimp [delta, δ₀]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hvar_shift, hdelta_eq]
  exact finiteSeqVar_sub_alt_bound hC' hlam0.le hlam1 (fun n ↦ hζ n) N

/-- For a trajectory converging to an attracting period-$2$ limit cycle $\{x_0^*, x_1^*\}$,
the trajectory drift variance $\sigma_N^2(x)$ converges to $\delta^2 / 4$, where
$\delta = |O(x_1^*) - O(x_0^*)| / 2$. -/
theorem observableDriftVar_periodTwo_tendsto {f O : ℝ → ℝ} {x₀ x₁ g₀' g₁' O₀' O₁' x : ℝ}
    (hx₀ : f x₀ = x₁) (hx₁ : f x₁ = x₀)
    (hg₀ : HasDerivAt (f^[2]) g₀' x₀) (hg₁ : HasDerivAt (f^[2]) g₁' x₁)
    (hg₀_lt : |g₀'| < 1) (hg₁_lt : |g₁'| < 1)
    (hO₀ : HasDerivAt O O₀' x₀) (hO₁ : HasDerivAt O O₁' x₁)
    (hconv_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x) atTop (𝓝 x₀))
    (hconv_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x) atTop (𝓝 x₁)) :
    let delta := |O x₁ - O x₀| / 2
    Tendsto (fun N : ℕ ↦ observableDriftVar f O N x) atTop (𝓝 (delta ^ 2 / 4)) := by
  intro delta
  obtain ⟨K, _, hKbound⟩ :=
    observableDriftVar_periodTwo_bound hx₀ hx₁ hg₀ hg₁ hg₀_lt hg₁_lt hO₀ hO₁ hconv_even hconv_odd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun N : ℕ ↦ K / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv] using ht.const_mul K
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ by simpa [Real.norm_eq_abs] using hKbound N) hupper

/-- Asymptotic $O(1/N)$ rate of convergence of the trajectory drift variance $\sigma_N^2(x)$ to
$\delta^2 / 4$ along a trajectory converging to an attracting period-$2$ limit cycle
$\{x_0^*, x_1^*\}$. -/
theorem observableDriftVar_periodTwo_isBigO {f O : ℝ → ℝ} {x₀ x₁ g₀' g₁' O₀' O₁' x : ℝ}
    (hx₀ : f x₀ = x₁) (hx₁ : f x₁ = x₀)
    (hg₀ : HasDerivAt (f^[2]) g₀' x₀) (hg₁ : HasDerivAt (f^[2]) g₁' x₁)
    (hg₀_lt : |g₀'| < 1) (hg₁_lt : |g₁'| < 1)
    (hO₀ : HasDerivAt O O₀' x₀) (hO₁ : HasDerivAt O O₁' x₁)
    (hconv_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x) atTop (𝓝 x₀))
    (hconv_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x) atTop (𝓝 x₁)) :
    let delta := |O x₁ - O x₀| / 2
    (fun N : ℕ ↦ observableDriftVar f O N x - delta ^ 2 / 4) =O[atTop]
      (fun N : ℕ ↦ ((N : ℝ))⁻¹) := by
  intro delta
  obtain ⟨K, hK, hKbound⟩ :=
    observableDriftVar_periodTwo_bound hx₀ hx₁ hg₀ hg₁ hg₀_lt hg₁_lt hO₀ hO₁ hconv_even hconv_odd
  exact isBigO_inv_of_bound_div_succ hK hKbound

end

end Papers.arxiv_2507_18617
