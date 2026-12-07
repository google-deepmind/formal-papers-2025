module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Degree Moments, Truncated Pareto Asymptotics, and Directed Consensus Prefactors

This module formalizes the degree-moment functionals, binary voter entropy factor, truncated Pareto
moment asymptotics, and directed configuration model prefactor bounds from Sections I and III of
Avena, Capannoli, Garlaschelli, and Hazra, *Voter model on heterogeneous directed networks*
(`arXiv:2506.12169v3`), under standard Lean axioms.

## Main declarations

* `voterEntropy`: binary Bernoulli initial-opinion entropy factor
  $H(u) = -(1 - u) \log(1 - u) - u \log u$, with symmetry, positivity on $(0, 1)$, upper bound
  $\log 2$, and continuity on $[0, 1]$.
* `empDegMoment` and `soodRednerScale`: empirical $k$-th degree moments $m_k$ and undirected
  Sood--Redner consensus scale $H(u)\,n\,m_1^2 / m_2$, with Cauchy--Schwarz bound and
  degree-regularity equality characterization.
* `truncParetoMoment`, `consensusLogExp`, `consensusSizeExp`, and `truncConsensusPred`: truncated
  Pareto real-power moments on $[x_{\min}, M]$, closed-form evaluations for $p \neq \alpha$,
  $p = \alpha$, and $p \in \{1, 2, -1\}$, and exact `Filter.Tendsto` and `Asymptotics.IsTheta`
  theorems across all five tail regimes along Fréchet cutoffs $M_n = Y n^{1/\alpha}$.
* `empOutMoment`, `empInMoment`, `empOutInvMoment`, `totalEdges`, `dcmDelta`, `dcmBeta`, `dcmRho`,
  `dcmGamma`, and `dcmTheta`: directed degree functionals $(\delta, \beta, \rho, \gamma)$ and
  explicit consensus prefactor $\vartheta$, with exact identities, degree-floor bounds,
  small-$\rho$ limit, deterministic sandwich and $\Theta((m_1^-)^2 / m_2^-)$ scaling, $d$-regular
  value $\sqrt{d / (d - 1)}$, and five-regime scaling for $(\delta_n, \beta_n, \vartheta_n)$.
* `not_isTheta_truncConsensusPred_inline_exp`, `not_isTheta_truncBeta_alpha_one_linear`, and
  `not_isTheta_truncBeta_alpha_half_rawSecondMoment`: formal counterexamples witnessing the two
  typographical exponent discrepancies in the compiled source text.

## Source correspondence

* Section I, Equations `(1.1)`--`(1.4)`: `soodRednerScale`, `empDegMoment`, and `voterEntropy`.
* Section III.A, Equations `(3.2)`--`(3.3)` and Table I: `truncParetoMoment`, `consensusLogExp`,
  `consensusSizeExp`, `truncConsensusPred`, and the five-regime limit theorems.
* Section III.B, Equations `(3.4)`--`(3.6)`, `(3.11)`--`(3.14)`, and Table II: `empOutMoment`,
  `empInMoment`, `dcmDelta`, `dcmBeta`, `dcmRho`, `dcmGamma`, `dcmTheta`, `truncDelta`,
  `truncBeta`, and `truncThetaOrder`.

## Formalization Notes

* Section I (line 690 of `main.tex`): inline prose writes $n^{2 - \alpha / \alpha}$ ($= n$) for
  $1 < \alpha < 2$ instead of $n^{2(\alpha - 1) / \alpha}$ (Table I); refuted at $\alpha = 3 / 2$
  by `not_isTheta_truncConsensusPred_inline_exp`.
* Section III.B, Table II (line 1248 of `main.tex`): the $\beta = m_2^- / m_1^-$ row lists raw
  second-moment orders $n$ ($\alpha = 1$) and $n^{(2 - \alpha) / \alpha}$ ($0 < \alpha < 1$)
  instead of $\Theta(n / \log n)$ and $\Theta(n^{1 / \alpha})$; refuted by
  `not_isTheta_truncBeta_alpha_one_linear` and `not_isTheta_truncBeta_alpha_half_rawSecondMoment`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics Topology Interval

namespace Papers.arxiv_2506_12169

/-! ### Section 1: Binary Voter Entropy Factor -/

/-- Binary voter entropy factor $H(u) = -(1 - u) \log(1 - u) - u \log u$. -/
def voterEntropy (u : ℝ) : ℝ := -(1 - u) * Real.log (1 - u) - u * Real.log u
theorem voterEntropy_def (u : ℝ) :
    voterEntropy u = -(1 - u) * Real.log (1 - u) - u * Real.log u := rfl

/-- `voterEntropy` expressed as the sum of `Real.negMulLog` at `1 - u` and `u`. -/
theorem voterEntropy_eq_add_negMulLog (u : ℝ) :
    voterEntropy u = Real.negMulLog (1 - u) + Real.negMulLog u := by
  simp only [voterEntropy, Real.negMulLog]; ring

@[simp, grind =]
theorem voterEntropy_zero : voterEntropy 0 = 0 := by simp [voterEntropy_eq_add_negMulLog]

@[simp, grind =]
theorem voterEntropy_one : voterEntropy 1 = 0 := by simp [voterEntropy_eq_add_negMulLog]

/-- Symmetry of the binary voter entropy under opinion-label reversal $u \mapsto 1 - u$. -/
theorem voterEntropy_one_sub (u : ℝ) : voterEntropy (1 - u) = voterEntropy u := by
  rw [voterEntropy_eq_add_negMulLog, voterEntropy_eq_add_negMulLog, sub_sub_cancel, add_comm]

/-- At symmetric initial density $u = 1/2$, the binary voter entropy equals $\log 2$. -/
theorem voterEntropy_half : voterEntropy (1 / 2) = Real.log 2 := by
  rw [voterEntropy, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
    Real.log_inv]
  ring

/-- The binary voter entropy is nonnegative on $[0, 1]$. -/
theorem voterEntropy_nonneg {u : ℝ} (hu : u ∈ Set.Icc 0 1) : 0 ≤ voterEntropy u := by
  rw [voterEntropy_eq_add_negMulLog]
  exact add_nonneg (Real.negMulLog_nonneg (by linarith [hu.2]) (by linarith [hu.1]))
    (Real.negMulLog_nonneg hu.1 hu.2)

/-- The binary voter entropy is strictly positive on $(0, 1)$. -/
theorem voterEntropy_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 1) : 0 < voterEntropy u := by
  have h1 := Real.mul_log_neg (by linarith [hu.2] : 0 < 1 - u) (by linarith [hu.1] : 1 - u < 1)
  have h2 := Real.mul_log_neg hu.1 hu.2
  unfold voterEntropy; linarith

/-- Concavity upper bound: $H(u) \le \log 2$ for all $u \in [0, 1]$. -/
theorem voterEntropy_le_log_two {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    voterEntropy u ≤ Real.log 2 := by
  have h1 := Real.negMulLog_le_one_sub_self (by linarith [hu.1] : 0 ≤ 2 * u)
  have h2 := Real.negMulLog_le_one_sub_self (by linarith [hu.2] : 0 ≤ 2 * (1 - u))
  rw [Real.negMulLog_mul, Real.negMulLog] at h1 h2
  rw [voterEntropy_eq_add_negMulLog]; linarith

/-- Continuity of `voterEntropy` on all of `ℝ`. -/
@[fun_prop]
theorem continuous_voterEntropy : Continuous voterEntropy := by
  rw [funext voterEntropy_eq_add_negMulLog]
  exact (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id')).add
    Real.continuous_negMulLog

/-- Continuity of `voterEntropy` on $[0, 1]$. -/
theorem continuousOn_voterEntropy : ContinuousOn voterEntropy (Set.Icc 0 1) :=
  continuous_voterEntropy.continuousOn

/-! ### Section 2: Undirected Empirical Moments and Sood--Redner Scaling -/

/-- Empirical $k$-th moment $m_k = \frac{1}{|V|} \sum_{x \in V} d_x^k$ of `d : V → ℕ`. -/
def empDegMoment {V : Type*} [Fintype V] (d : V → ℕ) (k : ℕ) : ℝ :=
  (∑ x : V, (d x : ℝ) ^ k) / (Fintype.card V : ℝ)
theorem empDegMoment_def {V : Type*} [Fintype V] (d : V → ℕ) (k : ℕ) :
    empDegMoment d k = (∑ x : V, (d x : ℝ) ^ k) / (Fintype.card V : ℝ) := rfl

/-- Undirected Sood--Redner consensus time scale $H(u)\,|V|\,m_1^2 / m_2$. -/
def soodRednerScale {V : Type*} [Fintype V] (u : ℝ) (d : V → ℕ) : ℝ :=
  voterEntropy u * (Fintype.card V : ℝ) * (empDegMoment d 1) ^ 2 / empDegMoment d 2
theorem soodRednerScale_def {V : Type*} [Fintype V] (u : ℝ) (d : V → ℕ) :
    soodRednerScale u d =
      voterEntropy u * (Fintype.card V : ℝ) * (empDegMoment d 1) ^ 2 / empDegMoment d 2 := rfl

@[simp, grind =]
theorem empDegMoment_zero {V : Type*} [Fintype V] [Nonempty V] (d : V → ℕ) :
    empDegMoment d 0 = 1 := by
  simp [empDegMoment, (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0)]

theorem empDegMoment_nonneg {V : Type*} [Fintype V] (d : V → ℕ) (k : ℕ) :
    0 ≤ empDegMoment d k := by unfold empDegMoment; positivity

theorem empDegMoment_pos_of_exists_pos {V : Type*} [Fintype V] {d : V → ℕ}
    (hd : ∃ x : V, 0 < d x) (k : ℕ) : 0 < empDegMoment d k := by
  rcases hd with ⟨x₀, hx₀⟩
  have : Nonempty V := ⟨x₀⟩
  exact div_pos (Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨x₀, Finset.mem_univ x₀, pow_pos (Nat.cast_pos.mpr hx₀) k⟩) (Nat.cast_pos.mpr Fintype.card_pos)

@[simp]
theorem empDegMoment_const {V : Type*} [Fintype V] [Nonempty V] (c k : ℕ) :
    empDegMoment (fun _ : V ↦ c) k = (c : ℝ) ^ k := by
  simp [empDegMoment, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0)]

/-- Exact empirical variance identity $m_2 - m_1^2 = \frac{1}{|V|} \sum_{x \in V} (d_x - m_1)^2$. -/
theorem empDegMoment_two_sub_sq_one {V : Type*} [Fintype V] [Nonempty V] (d : V → ℕ) :
    empDegMoment d 2 - (empDegMoment d 1) ^ 2 =
      (∑ x : V, ((d x : ℝ) - empDegMoment d 1) ^ 2) / (Fintype.card V : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum1 : ∑ x : V, (d x : ℝ) = (Fintype.card V : ℝ) * empDegMoment d 1 := by
    simp [empDegMoment, mul_div_cancel₀ _ hcard]
  have expand : ∀ x : V, ((d x : ℝ) - empDegMoment d 1) ^ 2 =
      (d x : ℝ) ^ 2 - 2 * empDegMoment d 1 * (d x : ℝ) + (empDegMoment d 1) ^ 2 := fun _ ↦ by ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [empDegMoment]; field_simp [hcard]; ring

/-- Cauchy--Schwarz inequality for empirical degree moments: $m_1^2 \le m_2$. -/
theorem sq_empDegMoment_one_le_two {V : Type*} [Fintype V] [Nonempty V] (d : V → ℕ) :
    (empDegMoment d 1) ^ 2 ≤ empDegMoment d 2 := by
  have h := empDegMoment_two_sub_sq_one d
  have hnn : 0 ≤ (∑ x : V, ((d x : ℝ) - empDegMoment d 1) ^ 2) / (Fintype.card V : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- Equality $m_1^2 = m_2$ holds if and only if `d` is constant (regular). -/
theorem sq_empDegMoment_one_eq_two_iff {V : Type*} [Fintype V] [Nonempty V] (d : V → ℕ) :
    (empDegMoment d 1) ^ 2 = empDegMoment d 2 ↔ ∀ x y : V, d x = d y := by
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hvar := empDegMoment_two_sub_sq_one d
  constructor
  · intro heq
    have hzero : (∑ x : V, ((d x : ℝ) - empDegMoment d 1) ^ 2) / (Fintype.card V : ℝ) = 0 := by
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      ((div_eq_zero_iff.mp hzero).resolve_right hcard.ne')
    intro x y
    have hx := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall x (Finset.mem_univ x)))
    have hy := sub_eq_zero.mp (sq_eq_zero_iff.mp (hall y (Finset.mem_univ y)))
    exact Nat.cast_injective (hx.trans hy.symm)
  · intro hconst
    obtain ⟨x₀⟩ := ‹Nonempty V›
    rw [show d = fun _ ↦ d x₀ from funext fun x ↦ hconst x x₀, empDegMoment_const,
      empDegMoment_const]
    ring

/-- Degree heterogeneity never increases `soodRednerScale` beyond $H(u)\,|V|$. -/
theorem soodRednerScale_le {V : Type*} [Fintype V] [Nonempty V] {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (d : V → ℕ) : soodRednerScale u d ≤ voterEntropy u * (Fintype.card V : ℝ) := by
  have hHN : 0 ≤ voterEntropy u * (Fintype.card V : ℝ) :=
    mul_nonneg (voterEntropy_nonneg hu) (Nat.cast_nonneg _)
  by_cases hm2 : empDegMoment d 2 = 0
  · simp only [soodRednerScale, hm2, div_zero]; exact hHN
  · rw [soodRednerScale, div_le_iff₀ (lt_of_le_of_ne (empDegMoment_nonneg d 2) (Ne.symm hm2))]
    nlinarith [sq_empDegMoment_one_le_two d]

/-- For a positive $c$-regular degree sequence, `soodRednerScale` equals $H(u)\,|V|$. -/
theorem soodRednerScale_const {V : Type*} [Fintype V] [Nonempty V] (u : ℝ) {c : ℕ} (hc : 0 < c) :
    soodRednerScale u (fun _ : V ↦ c) = voterEntropy u * (Fintype.card V : ℝ) := by
  rw [soodRednerScale, empDegMoment_const, empDegMoment_const, pow_one,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hc.ne'))]

/-- For $u \in (0, 1)$ and `d` not identically zero, `soodRednerScale` attains $H(u)\,|V|$ iff
`d` is constant. -/
theorem soodRednerScale_eq_iff {V : Type*} [Fintype V] [Nonempty V] {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) {d : V → ℕ} (hd : ∃ x : V, 0 < d x) :
    soodRednerScale u d = voterEntropy u * (Fintype.card V : ℝ) ↔ ∀ x y : V, d x = d y := by
  have hHN : 0 < voterEntropy u * (Fintype.card V : ℝ) :=
    mul_pos (voterEntropy_pos hu) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← sq_empDegMoment_one_eq_two_iff d, soodRednerScale,
    div_eq_iff (empDegMoment_pos_of_exists_pos hd 2).ne']
  exact ⟨mul_left_cancel₀ hHN.ne', fun h ↦ by rw [h]⟩

/-! ### Section 3: Truncated Pareto Moments and Five-Regime Consensus Asymptotics -/

/-- Truncated $p$-th real-power moment $\int_{x_{\min}}^M x^p f_{D_\alpha}(x)\,dx$. -/
def truncParetoMoment (xMin M α p : ℝ) : ℝ :=
  ∫ x in Set.Icc xMin M, x ^ p * ProbabilityTheory.paretoPDFReal xMin α x
theorem truncParetoMoment_def (xMin M α p : ℝ) :
    truncParetoMoment xMin M α p =
      ∫ x in Set.Icc xMin M, x ^ p * ProbabilityTheory.paretoPDFReal xMin α x := rfl

private theorem truncParetoMoment_eq_intervalIntegral {xMin M : ℝ} (hxMin : 0 < xMin)
    (hM : xMin ≤ M) (α p : ℝ) :
    truncParetoMoment xMin M α p = (α * xMin ^ α) * ∫ x in xMin..M, x ^ (p - α - 1) := by
  rw [truncParetoMoment, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hM, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hM] at hx
  rw [ProbabilityTheory.paretoPDFReal, ite_eq_left hx.1]
  calc x ^ p * (α * xMin ^ α * x ^ (-(α + 1)))
      = α * xMin ^ α * (x ^ p * x ^ (-(α + 1))) := by ring
    _ = α * xMin ^ α * x ^ (p - α - 1) := by
        rw [← Real.rpow_add (hxMin.trans_le hx.1), show p + -(α + 1) = p - α - 1 by ring]

/-- Closed-form truncated Pareto $p$-th moment for $p \neq \alpha$. -/
theorem truncParetoMoment_of_ne {xMin M α p : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hpα : p ≠ α) : truncParetoMoment xMin M α p =
      α * xMin ^ α / (α - p) * (xMin ^ (p - α) - M ^ (p - α)) := by
  rw [truncParetoMoment_eq_intervalIntegral hxMin hM α p]
  have h0 : (0 : ℝ) ∉ [[xMin, M]] := by
    rw [Set.uIcc_of_le hM]; exact fun h ↦ (hxMin.trans_le h.1).ne' rfl
  rw [integral_rpow (Or.inr ⟨fun h ↦ hpα (by linarith), h0⟩), show p - α - 1 + 1 = p - α by ring]
  field_simp [sub_ne_zero.mpr hpα.symm, sub_ne_zero.mpr hpα]; ring

/-- Equivalent closed form for $p \neq \alpha$ with $M^{p - \alpha} - x_{\min}^{p - \alpha}$. -/
theorem truncParetoMoment_of_ne' {xMin M α p : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hpα : p ≠ α) : truncParetoMoment xMin M α p =
      α / (p - α) * xMin ^ α * (M ^ (p - α) - xMin ^ (p - α)) := by
  rw [truncParetoMoment_of_ne hxMin hM hpα]
  field_simp [sub_ne_zero.mpr hpα.symm, sub_ne_zero.mpr hpα]; ring

/-- Closed-form truncated Pareto critical moment at $p = \alpha$. -/
theorem truncParetoMoment_self {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M) :
    truncParetoMoment xMin M α α = α * xMin ^ α * Real.log (M / xMin) := by
  rw [truncParetoMoment_eq_intervalIntegral hxMin hM α α,
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show α - α - 1 = -1 by ring, Real.rpow_neg_one],
    integral_inv_of_pos hxMin (hxMin.trans_le hM)]

/-- Strict positivity of `truncParetoMoment` whenever $0 < x_{\min} < M$ and $0 < \alpha$. -/
theorem truncParetoMoment_pos {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin < M) (hα : 0 < α)
    (p : ℝ) : 0 < truncParetoMoment xMin M α p := by
  have hxMinα : 0 < xMin ^ α := Real.rpow_pos_of_pos hxMin α
  rcases lt_trichotomy p α with hplt | rfl | hpgt
  · rw [truncParetoMoment_of_ne hxMin hM.le hplt.ne]
    have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos hxMin (α - p))
      (Real.rpow_lt_rpow hxMin.le hM (by linarith))
    refine mul_pos (div_pos (mul_pos hα hxMinα) (by linarith)) ?_
    rw [show p - α = -(α - p) by ring, Real.rpow_neg hxMin.le, Real.rpow_neg (hxMin.trans hM).le]
    linarith
  · rw [truncParetoMoment_self hxMin hM.le]
    exact mul_pos (mul_pos hα hxMinα) (Real.log_pos ((one_lt_div hxMin).mpr hM))
  · rw [truncParetoMoment_of_ne' hxMin hM.le hpgt.ne']
    exact mul_pos (mul_pos (div_pos hα (by linarith)) hxMinα)
      (sub_pos.mpr (Real.rpow_lt_rpow hxMin.le hM (by linarith)))

/-- Truncated first moment ($p = 1$) for $\alpha > 1$. -/
theorem truncParetoMoment_one_of_one_lt {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hα : 1 < α) : truncParetoMoment xMin M α 1 =
      α * xMin ^ α / (α - 1) * (xMin ^ (1 - α) - M ^ (1 - α)) :=
  truncParetoMoment_of_ne hxMin hM hα.ne

/-- Truncated first moment ($p = 1$) at $\alpha = 1$. -/
theorem truncParetoMoment_one_of_eq_one {xMin M : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M) :
    truncParetoMoment xMin M 1 1 = xMin * Real.log (M / xMin) := by
  simpa using truncParetoMoment_self (α := 1) hxMin hM

/-- Truncated first moment ($p = 1$) for $\alpha < 1$. -/
theorem truncParetoMoment_one_of_lt_one {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hα1 : α < 1) : truncParetoMoment xMin M α 1 =
      α / (1 - α) * xMin ^ α * (M ^ (1 - α) - xMin ^ (1 - α)) :=
  truncParetoMoment_of_ne' hxMin hM hα1.ne'

/-- Truncated second moment ($p = 2$) for $\alpha > 2$. -/
theorem truncParetoMoment_two_of_two_lt {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hα : 2 < α) : truncParetoMoment xMin M α 2 =
      α * xMin ^ α / (α - 2) * (xMin ^ (2 - α) - M ^ (2 - α)) :=
  truncParetoMoment_of_ne hxMin hM hα.ne

/-- Truncated second moment ($p = 2$) at $\alpha = 2$. -/
theorem truncParetoMoment_two_of_eq_two {xMin M : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M) :
    truncParetoMoment xMin M 2 2 = 2 * xMin ^ (2 : ℝ) * Real.log (M / xMin) := by
  simpa using truncParetoMoment_self (α := 2) hxMin hM

/-- Truncated second moment ($p = 2$) for $\alpha < 2$. -/
theorem truncParetoMoment_two_of_lt_two {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hα2 : α < 2) : truncParetoMoment xMin M α 2 =
      α / (2 - α) * xMin ^ α * (M ^ (2 - α) - xMin ^ (2 - α)) :=
  truncParetoMoment_of_ne' hxMin hM hα2.ne'

/-- Closed form for the truncated inverse moment ($p = -1$) across all $\alpha > 0$. -/
theorem truncParetoMoment_neg_one {xMin M α : ℝ} (hxMin : 0 < xMin) (hM : xMin ≤ M)
    (hα : 0 < α) : truncParetoMoment xMin M α (-1) =
      α / (α + 1) * xMin⁻¹ * (1 - (xMin / M) ^ (α + 1)) := by
  have hM0 : 0 < M := hxMin.trans_le hM
  rw [truncParetoMoment_of_ne hxMin hM (by linarith : (-1 : ℝ) ≠ α),
    show (-1 : ℝ) - α = -(α + 1) by ring, show α - (-1 : ℝ) = α + 1 by ring]
  have hxpow : xMin ^ α * xMin ^ (-(α + 1)) = xMin⁻¹ := by
    rw [← Real.rpow_add hxMin, show α + -(α + 1) = -1 by ring, Real.rpow_neg_one]
  have hMpow : xMin ^ α * M ^ (-(α + 1)) = xMin⁻¹ * (xMin / M) ^ (α + 1) := by
    have hxα1 : xMin ^ α = xMin⁻¹ * xMin ^ (α + 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxMin, show -1 + (α + 1) = α by ring]
    rw [hxα1, mul_assoc, Real.rpow_neg hM0.le, ← div_eq_mul_inv, Real.div_rpow hxMin.le hM0.le]
  calc α * xMin ^ α / (α + 1) * (xMin ^ (-(α + 1)) - M ^ (-(α + 1)))
      = α / (α + 1) * (xMin ^ α * xMin ^ (-(α + 1)) - xMin ^ α * M ^ (-(α + 1))) := by ring
    _ = α / (α + 1) * xMin⁻¹ * (1 - (xMin / M) ^ (α + 1)) := by rw [hxpow, hMpow]; ring

/-- Logarithmic exponent $a(\alpha)$ in the consensus scaling $(\log n)^a n^b$. -/
def consensusLogExp (α : ℝ) : ℝ := if α = 2 then -1 else if α = 1 then 2 else 0
theorem consensusLogExp_def (α : ℝ) :
    consensusLogExp α = if α = 2 then -1 else if α = 1 then 2 else 0 := rfl

theorem consensusLogExp_of_two_lt {α : ℝ} (hα : 2 < α) : consensusLogExp α = 0 := by
  simp [consensusLogExp, (by linarith : α ≠ 2), (by linarith : α ≠ 1)]

@[simp, grind =]
theorem consensusLogExp_two : consensusLogExp 2 = -1 := by simp [consensusLogExp]

theorem consensusLogExp_of_one_lt_of_lt_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    consensusLogExp α = 0 := by simp [consensusLogExp, hα2.ne, hα1.ne']

@[simp, grind =]
theorem consensusLogExp_one : consensusLogExp 1 = 2 := by norm_num [consensusLogExp]

theorem consensusLogExp_of_lt_one {α : ℝ} (hα1 : α < 1) : consensusLogExp α = 0 := by
  simp [consensusLogExp, (by linarith : α ≠ 2), hα1.ne]

/-- Polynomial size exponent $b(\alpha)$ in the consensus scaling $(\log n)^a n^b$. -/
def consensusSizeExp (α : ℝ) : ℝ := if 2 ≤ α then 1 else if 1 < α then 2 * (α - 1) / α else 0
theorem consensusSizeExp_def (α : ℝ) :
    consensusSizeExp α = if 2 ≤ α then 1 else if 1 < α then 2 * (α - 1) / α else 0 := rfl

theorem consensusSizeExp_of_two_le {α : ℝ} (hα : 2 ≤ α) : consensusSizeExp α = 1 := by
  simp [consensusSizeExp, hα]

@[simp, grind =]
theorem consensusSizeExp_two : consensusSizeExp 2 = 1 := by simp [consensusSizeExp]

theorem consensusSizeExp_of_one_lt_of_lt_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    consensusSizeExp α = 2 * (α - 1) / α := by simp [consensusSizeExp, not_le.mpr hα2, hα1]

@[simp, grind =]
theorem consensusSizeExp_one : consensusSizeExp 1 = 0 := by norm_num [consensusSizeExp]

theorem consensusSizeExp_of_le_one {α : ℝ} (hα1 : α ≤ 1) : consensusSizeExp α = 0 := by
  simp [consensusSizeExp, (by linarith : ¬ 2 ≤ α), not_lt.mpr hα1]

/-- Predicted expected consensus time functional $H(u)\,n\,m_1(n)^2 / m_2(n)$ along Fréchet
cutoffs $M_n = Y n^{1/\alpha}$. -/
def truncConsensusPred (xMin Y α u : ℝ) (n : ℕ) : ℝ :=
  voterEntropy u * (n : ℝ) * (truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1) ^ 2 /
    truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 2
theorem truncConsensusPred_def (xMin Y α u : ℝ) (n : ℕ) :
    truncConsensusPred xMin Y α u n =
      voterEntropy u * (n : ℝ) * (truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1) ^ 2 /
        truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 2 := rfl

private theorem tendsto_frechetCutoff {Y α : ℝ} (hY : 0 < Y) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Y * (n : ℝ) ^ (1 / α)) atTop atTop :=
  Tendsto.const_mul_atTop hY
    ((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp tendsto_natCast_atTop_atTop)

private theorem eventually_cutoff_and_pos (xMin : ℝ) {Y α : ℝ} (hY : 0 < Y) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, xMin < Y * (n : ℝ) ^ (1 / α) ∧ 0 < (n : ℝ) := by
  filter_upwards [(tendsto_frechetCutoff hY hα).eventually (eventually_gt_atTop xMin),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  exact ⟨hn, by exact_mod_cast hn1⟩

private theorem isTheta_of_tendsto_pos {f g : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ f n / g n) atTop (𝓝 c)) (hc : 0 < c) : f =Θ[atTop] g :=
  (Asymptotics.isTheta_of_div_tendsto_nhds_ne_zero h hc.ne').symm

private theorem isTheta_one_of_tendsto_pos {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto f atTop (𝓝 c)) (hc : 0 < c) : f =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  isTheta_of_tendsto_pos (by simpa using h) hc

/-- Subcritical truncated Pareto moment limit ($p < \alpha$). -/
theorem tendsto_truncParetoMoment_of_lt {xMin Y α p : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 0 < α) (hpα : p < α) :
    Tendsto (fun n : ℕ ↦ truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α p)
      atTop (𝓝 (α / (α - p) * xMin ^ p)) := by
  have hcut := (tendsto_frechetCutoff hY hα).eventually (eventually_gt_atTop xMin)
  have hlim0 : Tendsto (fun n : ℕ ↦ (Y * (n : ℝ) ^ (1 / α)) ^ (p - α)) atTop (𝓝 0) := by
    rw [show p - α = -(α - p) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hpα)).comp (tendsto_frechetCutoff hY hα)
  have hlim := tendsto_const_nhds (x := α * xMin ^ α / (α - p)).mul
    (tendsto_const_nhds (x := xMin ^ (p - α)).sub hlim0)
  have hval : α * xMin ^ α / (α - p) * (xMin ^ (p - α) - 0) = α / (α - p) * xMin ^ p := by
    calc α * xMin ^ α / (α - p) * (xMin ^ (p - α) - 0)
        = α / (α - p) * (xMin ^ α * xMin ^ (p - α)) := by ring
      _ = α / (α - p) * xMin ^ p := by rw [← Real.rpow_add hxMin, show α + (p - α) = p by ring]
  rw [hval] at hlim
  exact hlim.congr' (hcut.mono fun n hn ↦ (truncParetoMoment_of_ne hxMin hn.le hpα.ne).symm)

/-- Critical truncated Pareto moment limit ($p = \alpha$):
$m_\alpha(n) / \log n \to x_{\min}^\alpha$. -/
theorem tendsto_truncParetoMoment_self_div_log {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α α / Real.log (n : ℝ))
      atTop (𝓝 (xMin ^ α)) := by
  have hcut := (tendsto_frechetCutoff hY hα).eventually (eventually_gt_atTop xMin)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlin := tendsto_const_nhds (x := xMin ^ α).add
    (tendsto_const_nhds (x := α * xMin ^ α * Real.log (Y / xMin)).mul hinv_zero)
  simp only [mul_zero, add_zero] at hlin
  refine hlin.congr' ?_
  filter_upwards [hcut, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn2)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn2))).ne'
  rw [truncParetoMoment_self hxMin hn.le,
    show Y * (n : ℝ) ^ (1 / α) / xMin = (Y / xMin) * (n : ℝ) ^ (1 / α) by ring,
    Real.log_mul (div_pos hY hxMin).ne' (Real.rpow_pos_of_pos hn_pos _).ne', Real.log_rpow hn_pos]
  field_simp [hlog_ne, hα.ne']; ring

/-- Supercritical truncated Pareto moment limit ($\alpha < p$). -/
theorem tendsto_truncParetoMoment_of_gt_div_rpow {xMin Y α p : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 0 < α) (hαp : α < p) :
    Tendsto (fun n : ℕ ↦
        truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α p / (n : ℝ) ^ ((p - α) / α))
      atTop (𝓝 (α / (p - α) * xMin ^ α * Y ^ (p - α))) := by
  have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((p - α) / α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos (sub_pos.mpr hαp) hα)).comp tendsto_natCast_atTop_atTop
  have hlim := tendsto_const_nhds (x := α / (p - α) * xMin ^ α).mul
    (tendsto_const_nhds (x := Y ^ (p - α)).sub (tendsto_const_nhds (x := xMin ^ (p - α)).mul hneg))
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ((eventually_cutoff_and_pos xMin hY hα).mono fun n ⟨hn, hn_pos⟩ ↦ ?_)
  dsimp only
  have hMpow : (Y * (n : ℝ) ^ (1 / α)) ^ (p - α) = Y ^ (p - α) * (n : ℝ) ^ ((p - α) / α) := by
    rw [Real.mul_rpow hY.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
      show 1 / α * (p - α) = (p - α) / α by ring]
  rw [truncParetoMoment_of_ne' hxMin hn.le hαp.ne', hMpow, Real.rpow_neg hn_pos.le]
  field_simp [(Real.rpow_pos_of_pos hn_pos ((p - α) / α)).ne']

/-- Finite-variance regime ($\alpha > 2$): `truncConsensusPred / n` converges to
$H(u) \frac{\alpha(\alpha - 2)}{(\alpha - 1)^2} > 0$. -/
theorem tendsto_truncConsensusPred_of_two_lt {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 2 < α) (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ truncConsensusPred xMin Y α u n / (n : ℝ))
      atTop (𝓝 (voterEntropy u * (α * (α - 2) / (α - 1) ^ 2))) ∧
    0 < voterEntropy u * (α * (α - 2) / (α - 1) ^ 2) := by
  have hα0 : 0 < α := by linarith
  have hH : 0 < voterEntropy u := voterEntropy_pos hu
  have h2 : 0 < α - 2 := by linarith
  have h1 : 0 < α - 1 := by linarith
  refine ⟨?_, by positivity⟩
  have hm1 := tendsto_truncParetoMoment_of_lt (p := 1) hxMin hY hα0 (by linarith)
  have hm2 := tendsto_truncParetoMoment_of_lt (p := 2) hxMin hY hα0 hα
  have hm2_ne : α / (α - 2) * xMin ^ (2 : ℝ) ≠ 0 := by
    have := Real.rpow_pos_of_pos hxMin 2; positivity
  have hquot := (tendsto_const_nhds (x := voterEntropy u).mul (hm1.pow 2)).div hm2 hm2_ne
  have hval :
      voterEntropy u * (α / (α - 1) * xMin ^ (1 : ℝ)) ^ 2 / (α / (α - 2) * xMin ^ (2 : ℝ)) =
        voterEntropy u * (α * (α - 2) / (α - 1) ^ 2) := by
    rw [Real.rpow_one, Real.rpow_two]; field_simp [h1.ne', h2.ne', hxMin.ne']
  rw [hval] at hquot
  refine hquot.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply, truncConsensusPred]; field_simp [hn_ne]

/-- Finite-variance `IsTheta` scaling ($\alpha > 2$): `truncConsensusPred =Θ[atTop] n`. -/
theorem isTheta_truncConsensusPred_of_two_lt {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 2 < α) (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y α u =Θ[atTop] fun n : ℕ ↦ (n : ℝ) :=
  let ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_two_lt hxMin hY hα hu
  isTheta_of_tendsto_pos hlim hpos

/-- Critical variance regime ($\alpha = 2$): `truncConsensusPred / ((log n)⁻¹ * n)` converges to
$4 H(u) > 0$. -/
theorem tendsto_truncConsensusPred_two {xMin Y u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ truncConsensusPred xMin Y 2 u n / ((Real.log (n : ℝ))⁻¹ * (n : ℝ)))
      atTop (𝓝 (4 * voterEntropy u)) ∧
    0 < 4 * voterEntropy u := by
  have hH : 0 < voterEntropy u := voterEntropy_pos hu
  refine ⟨?_, by positivity⟩
  have hm1 := tendsto_truncParetoMoment_of_lt (α := 2) (p := 1) hxMin hY two_pos one_lt_two
  have hm2 := tendsto_truncParetoMoment_self_div_log (α := 2) hxMin hY two_pos
  have hquot := (tendsto_const_nhds (x := voterEntropy u).mul (hm1.pow 2)).div hm2
    (Real.rpow_pos_of_pos hxMin 2).ne'
  have hval : voterEntropy u * ((2 : ℝ) / (2 - 1) * xMin ^ (1 : ℝ)) ^ 2 / xMin ^ (2 : ℝ) =
      4 * voterEntropy u := by rw [Real.rpow_one, Real.rpow_two]; field_simp [hxMin.ne']; ring
  rw [hval] at hquot
  refine hquot.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn2))).ne'
  simp only [Pi.div_apply, truncConsensusPred]; field_simp [hn_ne, hlog_ne]

/-- Critical variance `IsTheta` scaling ($\alpha = 2$). -/
theorem isTheta_truncConsensusPred_two {xMin Y u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y 2 u =Θ[atTop] fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹ * (n : ℝ) :=
  let ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_two hxMin hY hu
  isTheta_of_tendsto_pos hlim hpos

/-- Infinite-variance, finite-mean regime ($1 < \alpha < 2$). -/
theorem tendsto_truncConsensusPred_of_one_lt_of_lt_two {xMin Y α u : ℝ} (hxMin : 0 < xMin)
    (hY : 0 < Y) (hα1 : 1 < α) (hα2 : α < 2) (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ truncConsensusPred xMin Y α u n / (n : ℝ) ^ (2 * (α - 1) / α))
      atTop (𝓝 (voterEntropy u * (α * (2 - α) / (α - 1) ^ 2) * (xMin / Y) ^ (2 - α))) ∧
    0 < voterEntropy u * (α * (2 - α) / (α - 1) ^ 2) * (xMin / Y) ^ (2 - α) := by
  have hα0 : 0 < α := by linarith
  have hH : 0 < voterEntropy u := voterEntropy_pos hu
  have h1 : 0 < α - 1 := by linarith
  have h2 : 0 < 2 - α := by linarith
  have hc_pos : 0 < voterEntropy u * (α * (2 - α) / (α - 1) ^ 2) * (xMin / Y) ^ (2 - α) := by
    have := Real.rpow_pos_of_pos (div_pos hxMin hY) (2 - α); positivity
  refine ⟨?_, hc_pos⟩
  have hm1 := tendsto_truncParetoMoment_of_lt (p := 1) hxMin hY hα0 hα1
  have hm2 := tendsto_truncParetoMoment_of_gt_div_rpow (p := 2) hxMin hY hα0 hα2
  have hm2_ne : α / (2 - α) * xMin ^ α * Y ^ (2 - α) ≠ 0 := by
    have := Real.rpow_pos_of_pos hxMin α; have := Real.rpow_pos_of_pos hY (2 - α); positivity
  have hquot := (tendsto_const_nhds (x := voterEntropy u).mul (hm1.pow 2)).div hm2 hm2_ne
  have hval :
      voterEntropy u * (α / (α - 1) * xMin ^ (1 : ℝ)) ^ 2 /
          (α / (2 - α) * xMin ^ α * Y ^ (2 - α)) =
        voterEntropy u * (α * (2 - α) / (α - 1) ^ 2) * (xMin / Y) ^ (2 - α) := by
    have hxpow : xMin ^ 2 = xMin ^ α * xMin ^ (2 - α) := by
      rw [← Real.rpow_add hxMin, show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
    rw [Real.rpow_one, Real.div_rpow hxMin.le hY.le, mul_pow, hxpow]
    field_simp [h1.ne', h2.ne', (Real.rpow_pos_of_pos hxMin α).ne',
      (Real.rpow_pos_of_pos hY (2 - α)).ne']
  rw [hval] at hquot
  refine hquot.congr' ((eventually_cutoff_and_pos xMin hY hα0).mono fun n ⟨hn, hn_pos⟩ ↦ ?_)
  have hexp1 : 2 * (α - 1) / α + (2 - α) / α = 1 := by field_simp [hα0.ne']; ring
  have hn_rpow : (n : ℝ) ^ (2 * (α - 1) / α) * (n : ℝ) ^ ((2 - α) / α) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, hexp1, Real.rpow_one]
  simp only [Pi.div_apply, truncConsensusPred]
  field_simp [(Real.rpow_pos_of_pos hn_pos (2 * (α - 1) / α)).ne',
    (Real.rpow_pos_of_pos hn_pos ((2 - α) / α)).ne', (truncParetoMoment_pos hxMin hn hα0 2).ne']
  rw [mul_assoc, mul_comm ((n : ℝ) ^ ((2 - α) / α)), hn_rpow]

/-- Infinite-variance, finite-mean `IsTheta` scaling ($1 < \alpha < 2$). -/
theorem isTheta_truncConsensusPred_of_one_lt_of_lt_two {xMin Y α u : ℝ} (hxMin : 0 < xMin)
    (hY : 0 < Y) (hα1 : 1 < α) (hα2 : α < 2) (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y α u =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 * (α - 1) / α) :=
  let ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_one_lt_of_lt_two hxMin hY hα1 hα2 hu
  isTheta_of_tendsto_pos hlim hpos

/-- Critical Cauchy-tail regime ($\alpha = 1$): `truncConsensusPred / (log n) ^ 2` converges to
$H(u) (x_{\min} / Y) > 0$. -/
theorem tendsto_truncConsensusPred_one {xMin Y u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ truncConsensusPred xMin Y 1 u n / (Real.log (n : ℝ)) ^ 2)
      atTop (𝓝 (voterEntropy u * (xMin / Y))) ∧
    0 < voterEntropy u * (xMin / Y) := by
  refine ⟨?_, mul_pos (voterEntropy_pos hu) (div_pos hxMin hY)⟩
  have hm1 := tendsto_truncParetoMoment_self_div_log (α := 1) hxMin hY one_pos
  have hm2 := tendsto_truncParetoMoment_of_gt_div_rpow (α := 1) (p := 2) hxMin hY one_pos one_lt_two
  have hm2_ne : (1 : ℝ) / (2 - 1) * xMin ^ (1 : ℝ) * Y ^ (2 - (1 : ℝ)) ≠ 0 := by
    rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_one]; positivity
  have hquot := (tendsto_const_nhds (x := voterEntropy u).mul (hm1.pow 2)).div hm2 hm2_ne
  have hval : voterEntropy u * (xMin ^ (1 : ℝ)) ^ 2 /
        ((1 : ℝ) / (2 - 1) * xMin ^ (1 : ℝ) * Y ^ (2 - (1 : ℝ))) =
      voterEntropy u * (xMin / Y) := by
    rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_one]; field_simp [hxMin.ne', hY.ne']
  rw [hval] at hquot
  refine hquot.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ ?_)
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn2)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn2))).ne'
  simp only [Pi.div_apply, truncConsensusPred]
  rw [show ((2 : ℝ) - 1) / 1 = 1 by ring, Real.rpow_one]
  field_simp [hn_pos.ne', hlog_ne]

/-- Critical Cauchy-tail `IsTheta` scaling ($\alpha = 1$). -/
theorem isTheta_truncConsensusPred_one {xMin Y u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y 1 u =Θ[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 :=
  let ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_one hxMin hY hu
  isTheta_of_tendsto_pos hlim hpos

/-- Infinite-mean regime ($0 < \alpha < 1$): `truncConsensusPred` converges to
$H(u) \frac{\alpha(2 - \alpha)}{(1 - \alpha)^2} (x_{\min} / Y)^\alpha > 0$. -/
theorem tendsto_truncConsensusPred_of_lt_one {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) (hu : u ∈ Set.Ioo 0 1) :
    Tendsto (truncConsensusPred xMin Y α u) atTop
      (𝓝 (voterEntropy u * (α * (2 - α) / (1 - α) ^ 2) * (xMin / Y) ^ α)) ∧
    0 < voterEntropy u * (α * (2 - α) / (1 - α) ^ 2) * (xMin / Y) ^ α := by
  have hH : 0 < voterEntropy u := voterEntropy_pos hu
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 2 - α := by linarith
  have hc_pos : 0 < voterEntropy u * (α * (2 - α) / (1 - α) ^ 2) * (xMin / Y) ^ α := by
    have := Real.rpow_pos_of_pos (div_pos hxMin hY) α; positivity
  refine ⟨?_, hc_pos⟩
  have hm1 := tendsto_truncParetoMoment_of_gt_div_rpow (p := 1) hxMin hY hα0 hα1
  have hm2 := tendsto_truncParetoMoment_of_gt_div_rpow (p := 2) hxMin hY hα0 (by linarith)
  have hm2_ne : α / (2 - α) * xMin ^ α * Y ^ (2 - α) ≠ 0 := by
    have := Real.rpow_pos_of_pos hxMin α; have := Real.rpow_pos_of_pos hY (2 - α); positivity
  have hquot := (tendsto_const_nhds (x := voterEntropy u).mul (hm1.pow 2)).div hm2 hm2_ne
  have hval :
      voterEntropy u * (α / (1 - α) * xMin ^ α * Y ^ (1 - α)) ^ 2 /
          (α / (2 - α) * xMin ^ α * Y ^ (2 - α)) =
        voterEntropy u * (α * (2 - α) / (1 - α) ^ 2) * (xMin / Y) ^ α := by
    rw [Real.div_rpow hxMin.le hY.le, mul_pow,
      show (Y ^ (1 - α)) ^ 2 = Y ^ (2 - 2 * α) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hY.le]; congr 1; push_cast; ring,
      show Y ^ (2 - α) = Y ^ (2 - 2 * α) * Y ^ α by rw [← Real.rpow_add hY]; congr 1; ring]
    field_simp [h1.ne', h2.ne', (Real.rpow_pos_of_pos hxMin α).ne',
      (Real.rpow_pos_of_pos hY α).ne', (Real.rpow_pos_of_pos hY (2 - 2 * α)).ne']
  rw [hval] at hquot
  refine hquot.congr' ((eventually_cutoff_and_pos xMin hY hα0).mono fun n ⟨hn, hn_pos⟩ ↦ ?_)
  have hr1_sq : ((n : ℝ) ^ ((1 - α) / α)) ^ 2 = (n : ℝ) ^ (2 * (1 - α) / α) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
  have hr2_split : (n : ℝ) ^ ((2 - α) / α) = (n : ℝ) * (n : ℝ) ^ (2 * (1 - α) / α) := by
    calc (n : ℝ) ^ ((2 - α) / α)
        = (n : ℝ) ^ (1 + 2 * (1 - α) / α) := by congr 1; field_simp [hα0.ne']; ring
      _ = (n : ℝ) * (n : ℝ) ^ (2 * (1 - α) / α) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
  simp only [Pi.div_apply, truncConsensusPred]
  rw [div_pow, hr1_sq, hr2_split]
  field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 * (1 - α) / α)).ne',
    (truncParetoMoment_pos hxMin hn hα0 2).ne']

/-- Infinite-mean `IsTheta` scaling ($0 < \alpha < 1$): `truncConsensusPred =Θ[atTop] 1`. -/
theorem isTheta_truncConsensusPred_of_lt_one {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y α u =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  let ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_lt_one hxMin hY hα0 hα1 hu
  isTheta_one_of_tendsto_pos hlim hpos

/-- Unified five-regime consensus scaling across all $\alpha > 0$. -/
theorem exists_pos_tendsto_truncConsensusPred {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    ∃ c > 0, Tendsto (fun n : ℕ ↦
        truncConsensusPred xMin Y α u n /
          ((Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α))
      atTop (𝓝 c) := by
  rcases lt_trichotomy α 2 with hαlt2 | rfl | hαgt2
  · rcases lt_trichotomy α 1 with hαlt1 | rfl | hαgt1
    · obtain ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_lt_one hxMin hY hα hαlt1 hu
      rw [consensusLogExp_of_lt_one hαlt1, consensusSizeExp_of_le_one hαlt1.le]
      exact ⟨_, hpos, by simpa using hlim⟩
    · obtain ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_one hxMin hY hu
      rw [consensusLogExp_one, consensusSizeExp_one]
      exact ⟨_, hpos, hlim.congr' (Filter.Eventually.of_forall fun _ ↦ by simp)⟩
    · obtain ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_one_lt_of_lt_two hxMin hY hαgt1 hαlt2 hu
      rw [consensusLogExp_of_one_lt_of_lt_two hαgt1 hαlt2,
        consensusSizeExp_of_one_lt_of_lt_two hαgt1 hαlt2]
      exact ⟨_, hpos, by simpa using hlim⟩
  · obtain ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_two hxMin hY hu
    rw [consensusLogExp_two, consensusSizeExp_two]
    exact ⟨_, hpos, hlim.congr' (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.rpow_neg_one, Real.rpow_one])⟩
  · obtain ⟨hlim, hpos⟩ := tendsto_truncConsensusPred_of_two_lt hxMin hY hαgt2 hu
    rw [consensusLogExp_of_two_lt hαgt2, consensusSizeExp_of_two_le hαgt2.le]
    exact ⟨_, hpos, by simpa using hlim⟩

/-- Unified `IsTheta` consensus scaling across all $\alpha > 0$. -/
theorem isTheta_truncConsensusPred {xMin Y α u : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    truncConsensusPred xMin Y α u =Θ[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ consensusSizeExp α := by
  obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_truncConsensusPred hxMin hY hα hu
  exact isTheta_of_tendsto_pos hlim hc

/-! ### Section 4: Directed Degree Functionals, Consensus Prefactor `ϑ`, and Heavy-Tail Scaling -/

/-- Empirical $k$-th out-degree moment $\hat{m}_k^+$. -/
def empOutMoment {V : Type*} [Fintype V] (dOut : V → ℕ) (k : ℕ) : ℝ := empDegMoment dOut k
theorem empOutMoment_def {V : Type*} [Fintype V] (dOut : V → ℕ) (k : ℕ) :
    empOutMoment dOut k = empDegMoment dOut k := rfl

/-- Empirical $k$-th in-degree moment $\hat{m}_k^-$. -/
def empInMoment {V : Type*} [Fintype V] (dIn : V → ℕ) (k : ℕ) : ℝ := empDegMoment dIn k
theorem empInMoment_def {V : Type*} [Fintype V] (dIn : V → ℕ) (k : ℕ) :
    empInMoment dIn k = empDegMoment dIn k := rfl

/-- Empirical inverse out-degree moment $\frac{1}{|V|} \sum_{x \in V} (d_x^+)^{-1}$. -/
def empOutInvMoment {V : Type*} [Fintype V] (dOut : V → ℕ) : ℝ :=
  (∑ x : V, (dOut x : ℝ)⁻¹) / (Fintype.card V : ℝ)
theorem empOutInvMoment_def {V : Type*} [Fintype V] (dOut : V → ℕ) :
    empOutInvMoment dOut = (∑ x : V, (dOut x : ℝ)⁻¹) / (Fintype.card V : ℝ) := rfl

/-- Total number of directed stubs/edges $m = \sum_{x \in V} d_x^-$. -/
def totalEdges {V : Type*} [Fintype V] (dIn : V → ℕ) : ℕ := ∑ x : V, dIn x
theorem totalEdges_def {V : Type*} [Fintype V] (dIn : V → ℕ) :
    totalEdges dIn = ∑ x : V, dIn x := rfl

/-- Mean in-degree $\delta = m / |V|$. -/
def dcmDelta {V : Type*} [Fintype V] (dIn : V → ℕ) : ℝ :=
  (totalEdges dIn : ℝ) / (Fintype.card V : ℝ)
theorem dcmDelta_def {V : Type*} [Fintype V] (dIn : V → ℕ) :
    dcmDelta dIn = (totalEdges dIn : ℝ) / (Fintype.card V : ℝ) := rfl

/-- Size-biased second in-degree functional $\beta = \frac{1}{m} \sum_{x \in V} (d_x^-)^2$. -/
def dcmBeta {V : Type*} [Fintype V] (dIn : V → ℕ) : ℝ :=
  (∑ x : V, (dIn x : ℝ) ^ 2) / (totalEdges dIn : ℝ)
theorem dcmBeta_def {V : Type*} [Fintype V] (dIn : V → ℕ) :
    dcmBeta dIn = (∑ x : V, (dIn x : ℝ) ^ 2) / (totalEdges dIn : ℝ) := rfl

/-- Mixed degree-ratio functional $\rho = \frac{1}{m} \sum_{x \in V} \frac{d_x^-}{d_x^+}$. -/
def dcmRho {V : Type*} [Fintype V] (dOut dIn : V → ℕ) : ℝ :=
  (∑ x : V, (dIn x : ℝ) / (dOut x : ℝ)) / (totalEdges dIn : ℝ)
theorem dcmRho_def {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    dcmRho dOut dIn = (∑ x : V, (dIn x : ℝ) / (dOut x : ℝ)) / (totalEdges dIn : ℝ) := rfl

/-- Mixed quadratic-to-linear degree functional
$\gamma = \frac{1}{m} \sum_{x \in V} \frac{(d_x^-)^2}{d_x^+}$. -/
def dcmGamma {V : Type*} [Fintype V] (dOut dIn : V → ℕ) : ℝ :=
  (∑ x : V, (dIn x : ℝ) ^ 2 / (dOut x : ℝ)) / (totalEdges dIn : ℝ)
theorem dcmGamma_def {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    dcmGamma dOut dIn = (∑ x : V, (dIn x : ℝ) ^ 2 / (dOut x : ℝ)) / (totalEdges dIn : ℝ) := rfl

/-- Explicit directed configuration model consensus prefactor
$\vartheta(\mathbf{d}^+, \mathbf{d}^-)$. -/
def dcmTheta {V : Type*} [Fintype V] (dOut dIn : V → ℕ) : ℝ :=
  dcmDelta dIn / ((dcmGamma dOut dIn - dcmRho dOut dIn) / (1 - dcmRho dOut dIn) *
    (1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / dcmRho dOut dIn) + dcmBeta dIn - 1)
theorem dcmTheta_def {V : Type*} [Fintype V] (dOut dIn : V → ℕ) :
    dcmTheta dOut dIn = dcmDelta dIn /
      ((dcmGamma dOut dIn - dcmRho dOut dIn) / (1 - dcmRho dOut dIn) *
        (1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / dcmRho dOut dIn) + dcmBeta dIn - 1) := rfl

/-- Identity $\delta = \hat{m}_1^-$. -/
@[simp, grind =]
theorem dcmDelta_eq_empInMoment_one {V : Type*} [Fintype V] (dIn : V → ℕ) :
    dcmDelta dIn = empInMoment dIn 1 := by simp [dcmDelta, totalEdges, empInMoment, empDegMoment]

/-- Identity $\beta = \hat{m}_2^- / \hat{m}_1^-$ on any nonempty vertex set. -/
theorem dcmBeta_eq_div {V : Type*} [Fintype V] [Nonempty V] (dIn : V → ℕ) :
    dcmBeta dIn = empInMoment dIn 2 / empInMoment dIn 1 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dcmBeta, totalEdges, empInMoment, empDegMoment, pow_one, Nat.cast_sum]
  rw [div_div_div_cancel_right₀ hcard]

/-- Leading-order moment ratio identity $\delta / \beta = (\hat{m}_1^-)^2 / \hat{m}_2^-$. -/
theorem dcmDelta_div_dcmBeta {V : Type*} [Fintype V] [Nonempty V] (dIn : V → ℕ) :
    dcmDelta dIn / dcmBeta dIn = (empInMoment dIn 1) ^ 2 / empInMoment dIn 2 := by
  rw [dcmDelta_eq_empInMoment_one, dcmBeta_eq_div, div_div_eq_mul_div, sq]

/-- Exact deterministic bounds
$\frac{x_{\min}}{\delta} \hat{m}_{-1}^+ \le \rho \le x_{\min}^{-1}$. -/
theorem dcmRho_bounds {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 1 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    (xMin : ℝ) / dcmDelta dIn * empOutInvMoment dOut ≤ dcmRho dOut dIn ∧
      dcmRho dOut dIn ≤ 1 / (xMin : ℝ) := by
  have hxMin_pos : 0 < (xMin : ℝ) := by exact_mod_cast hxMin
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : 0 < (totalEdges dIn : ℝ) := by
    rw [totalEdges, Nat.cast_sum]
    exact Finset.sum_pos (fun x _ ↦ by exact_mod_cast (lt_of_lt_of_le hxMin (hIn x)))
      Finset.univ_nonempty
  constructor
  · have hsum : (xMin : ℝ) * ∑ x : V, (dOut x : ℝ)⁻¹ ≤ ∑ x : V, (dIn x : ℝ) / (dOut x : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hdOut_pos : 0 < (dOut x : ℝ) := by exact_mod_cast (lt_of_lt_of_le hxMin (hOut x))
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIn x) (inv_nonneg.mpr hdOut_pos.le)
    calc (xMin : ℝ) / dcmDelta dIn * empOutInvMoment dOut
        = ((xMin : ℝ) * ∑ x : V, (dOut x : ℝ)⁻¹) / (totalEdges dIn : ℝ) := by
            simp only [dcmDelta, empOutInvMoment]; field_simp [hcard.ne', hm_pos.ne']
      _ ≤ dcmRho dOut dIn := div_le_div_of_nonneg_right hsum hm_pos.le
  · have hsum : ∑ x : V, (dIn x : ℝ) / (dOut x : ℝ) ≤ (totalEdges dIn : ℝ) / (xMin : ℝ) := by
      rw [totalEdges, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun x _ ↦
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hxMin_pos (by exact_mod_cast hOut x)
    rw [dcmRho, div_le_iff₀ hm_pos]
    have hid : (totalEdges dIn : ℝ) / (xMin : ℝ) = 1 / (xMin : ℝ) * (totalEdges dIn : ℝ) := by ring
    linarith [hid]

/-- When $x_{\min} \ge 2$, $\rho \in (0, 1/2]$ and hence $\rho < 1$. -/
theorem dcmRho_pos_and_le_half {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    0 < dcmRho dOut dIn ∧ dcmRho dOut dIn ≤ 1 / 2 := by
  have hx1 : 1 ≤ xMin := by omega
  obtain ⟨hlo, hhi⟩ := dcmRho_bounds hx1 hOut hIn
  have hxMin_pos : 0 < (xMin : ℝ) := by exact_mod_cast hx1
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdelta_pos : 0 < dcmDelta dIn := by
    rw [dcmDelta_eq_empInMoment_one]
    exact empDegMoment_pos_of_exists_pos ⟨x₀, lt_of_lt_of_le hx1 (hIn x₀)⟩ 1
  have hinv_pos : 0 < empOutInvMoment dOut :=
    div_pos (Finset.sum_pos (fun x _ ↦ inv_pos.mpr (by exact_mod_cast lt_of_lt_of_le hx1 (hOut x)))
      Finset.univ_nonempty) (Nat.cast_pos.mpr Fintype.card_pos)
  exact ⟨lt_of_lt_of_le (by positivity) hlo,
    hhi.trans (one_div_le_one_div_of_le two_pos (by exact_mod_cast hxMin))⟩

/-- Exact deterministic bounds
$x_{\min}^2 \delta^{-1} \hat{m}_{-1}^+ \le x_{\min} \rho \le \gamma \le \beta / x_{\min}$. -/
theorem dcmGamma_bounds {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 1 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    (xMin : ℝ) ^ 2 / dcmDelta dIn * empOutInvMoment dOut ≤ (xMin : ℝ) * dcmRho dOut dIn ∧
      (xMin : ℝ) * dcmRho dOut dIn ≤ dcmGamma dOut dIn ∧
      dcmGamma dOut dIn ≤ dcmBeta dIn / (xMin : ℝ) := by
  have hxMin_pos : 0 < (xMin : ℝ) := by exact_mod_cast hxMin
  have hm_pos : 0 < (totalEdges dIn : ℝ) := by
    rw [totalEdges, Nat.cast_sum]
    exact Finset.sum_pos (fun x _ ↦ by exact_mod_cast (lt_of_lt_of_le hxMin (hIn x)))
      Finset.univ_nonempty
  obtain ⟨hlo, _⟩ := dcmRho_bounds hxMin hOut hIn
  refine ⟨?_, ?_, ?_⟩
  · calc (xMin : ℝ) ^ 2 / dcmDelta dIn * empOutInvMoment dOut
        = (xMin : ℝ) * ((xMin : ℝ) / dcmDelta dIn * empOutInvMoment dOut) := by ring
      _ ≤ (xMin : ℝ) * dcmRho dOut dIn := mul_le_mul_of_nonneg_left hlo hxMin_pos.le
  · rw [dcmRho, dcmGamma, mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hm_pos.le
    have hdOut_pos : 0 < (dOut x : ℝ) := by exact_mod_cast (lt_of_lt_of_le hxMin (hOut x))
    rw [← mul_div_assoc, sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hIn x) (Nat.cast_nonneg _)) hdOut_pos.le
  · rw [dcmGamma, dcmBeta, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun x _ ↦
      div_le_div_of_nonneg_left (sq_nonneg _) hxMin_pos (by exact_mod_cast hOut x)

/-- Truncated Pareto lower-bound constant $\frac{x_{\min}}{\delta_n} m_{-1}^+(n)$ is
$\Theta(\delta_n^{-1})$ for any sequence $\delta : \mathbb{N} \to \mathbb{R}$. -/
theorem isTheta_truncRhoLowerBound {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) (hα : 0 < α)
    (δ : ℕ → ℝ) :
    (fun n : ℕ ↦ xMin / δ n * truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α (-1)) =Θ[atTop]
      fun n : ℕ ↦ (δ n)⁻¹ := by
  have hm := tendsto_const_nhds (x := xMin).mul
    (tendsto_truncParetoMoment_of_lt (p := -1) hxMin hY hα (by linarith))
  have hval : xMin * (α / (α - (-1)) * xMin ^ (-1 : ℝ)) = α / (α + 1) := by
    rw [Real.rpow_neg_one, show α - (-1 : ℝ) = α + 1 by ring]; field_simp [hxMin.ne']
  rw [hval] at hm
  have h1 := isTheta_one_of_tendsto_pos hm (div_pos hα (by linarith))
  have hmul := (Asymptotics.isTheta_refl (fun n : ℕ ↦ (δ n)⁻¹) atTop).mul h1
  exact (Filter.EventuallyEq.trans_isTheta (Filter.Eventually.of_forall fun _ ↦ by ring) hmul).trans
    (Filter.EventuallyEq.isTheta (Filter.Eventually.of_forall fun n ↦ mul_one (δ n)⁻¹))

/-- Conjugate radical simplification
$\frac{1 - \sqrt{1 - \rho}}{\rho} = \frac{1}{1 + \sqrt{1 - \rho}}$ for $\rho \in (0, 1)$. -/
theorem one_sub_sqrt_one_sub_div {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    (1 - Real.sqrt (1 - ρ)) / ρ = 1 / (1 + Real.sqrt (1 - ρ)) := by
  have hpos : 0 < 1 + Real.sqrt (1 - ρ) := by positivity
  rw [div_eq_div_iff hρ.1.ne' hpos.ne']
  calc (1 - Real.sqrt (1 - ρ)) * (1 + Real.sqrt (1 - ρ))
      = 1 - Real.sqrt (1 - ρ) ^ 2 := by ring
    _ = 1 * ρ := by rw [Real.sq_sqrt (by linarith [hρ.2])]; ring

/-- Simplification of the $\rho$-factor in the denominator of $\vartheta$ for $\rho \in (0, 1)$. -/
theorem inv_one_sub_mul_one_sub_div {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    1 / (1 - ρ) * (1 - (1 - Real.sqrt (1 - ρ)) / ρ) =
      1 / (Real.sqrt (1 - ρ) * (1 + Real.sqrt (1 - ρ))) := by
  rw [one_sub_sqrt_one_sub_div hρ]
  have hsub : 0 < 1 - ρ := by linarith [hρ.2]
  have hs_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr hsub
  have h1s_pos : 0 < 1 + Real.sqrt (1 - ρ) := by positivity
  rw [one_sub_div h1s_pos.ne', add_sub_cancel_left, one_div_mul_eq_div, div_div,
    div_eq_div_iff (mul_ne_zero h1s_pos.ne' hsub.ne') (mul_ne_zero hs_pos.ne' h1s_pos.ne')]
  calc Real.sqrt (1 - ρ) * (Real.sqrt (1 - ρ) * (1 + Real.sqrt (1 - ρ)))
      = Real.sqrt (1 - ρ) ^ 2 * (1 + Real.sqrt (1 - ρ)) := by ring
    _ = 1 * ((1 + Real.sqrt (1 - ρ)) * (1 - ρ)) := by rw [Real.sq_sqrt hsub.le]; ring

/-- Small-$\rho$ limit: $\lim_{\rho \to 0^+} \frac{1 - \sqrt{1 - \rho}}{\rho} = \frac{1}{2}$. -/
theorem tendsto_one_sub_sqrt_one_sub_div :
    Tendsto (fun ρ : ℝ ↦ (1 - Real.sqrt (1 - ρ)) / ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun ρ : ℝ ↦ 1 / (1 + Real.sqrt (1 - ρ))) 0 :=
    ContinuousAt.div continuousAt_const (continuousAt_const.add
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)))
      (by norm_num)
  have hlim : Tendsto (fun ρ : ℝ ↦ 1 / (1 + Real.sqrt (1 - ρ))) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    rw [show (1 / 2 : ℝ) = 1 / (1 + Real.sqrt (1 - 0)) by norm_num]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ρ hρ ↦
    (one_sub_sqrt_one_sub_div hρ).symm)

/-- Unconditional deterministic sandwich for `dcmTheta` whenever all degrees are at least
$x_{\min} \ge 2$. -/
theorem dcmTheta_bounds {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    ((xMin : ℝ) / ((xMin : ℝ) + 1)) * ((empInMoment dIn 1) ^ 2 / empInMoment dIn 2) <
        dcmTheta dOut dIn ∧
      dcmTheta dOut dIn <
        ((xMin : ℝ) / ((xMin : ℝ) - 1)) * ((empInMoment dIn 1) ^ 2 / empInMoment dIn 2) := by
  have hx1 : 1 ≤ xMin := by omega
  have hx2 : (2 : ℝ) ≤ (xMin : ℝ) := by exact_mod_cast hxMin
  have hx_pos : 0 < (xMin : ℝ) := by linarith
  have hdIn_pos : ∀ x : V, 0 < dIn x := fun x ↦ lt_of_lt_of_le hx1 (hIn x)
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdelta_pos : 0 < dcmDelta dIn := by
    rw [dcmDelta_eq_empInMoment_one]; exact empDegMoment_pos_of_exists_pos ⟨x₀, hdIn_pos x₀⟩ 1
  have hm_pos : 0 < (totalEdges dIn : ℝ) := by
    rw [totalEdges, Nat.cast_sum]
    exact Finset.sum_pos (fun x _ ↦ Nat.cast_pos.mpr (hdIn_pos x)) Finset.univ_nonempty
  have hbeta_ge : (xMin : ℝ) ≤ dcmBeta dIn := by
    rw [dcmBeta, le_div_iff₀ hm_pos, totalEdges, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIn x) (Nat.cast_nonneg _)
  have hbeta_pos : 0 < dcmBeta dIn := lt_of_lt_of_le hx_pos hbeta_ge
  obtain ⟨hρ_pos, hρ_half⟩ := dcmRho_pos_and_le_half hxMin hOut hIn
  obtain ⟨_, hγ_lo, hγ_hi⟩ := dcmGamma_bounds hx1 hOut hIn
  have hγ_sub_pos : 0 < dcmGamma dOut dIn - dcmRho dOut dIn := by nlinarith
  set s := Real.sqrt (1 - dcmRho dOut dIn)
  have hs_sq : s ^ 2 = 1 - dcmRho dOut dIn := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_gt_half : 1 / 2 < s := by nlinarith [show (1 / 2 : ℝ) ^ 2 < s ^ 2 by rw [hs_sq]; linarith]
  set f := 1 / (1 - dcmRho dOut dIn) *
      (1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / dcmRho dOut dIn)
  have hf_eq : f = 1 / (s * (1 + s)) := inv_one_sub_mul_one_sub_div ⟨hρ_pos, by linarith⟩
  have hf_pos : 0 < f := by rw [hf_eq]; positivity
  have hf_lt_one : f < 1 := by
    rw [hf_eq, div_lt_one (by positivity), show s * (1 + s) = s + s ^ 2 by ring, hs_sq]; linarith
  set D := (dcmGamma dOut dIn - dcmRho dOut dIn) / (1 - dcmRho dOut dIn) *
      (1 - (1 - Real.sqrt (1 - dcmRho dOut dIn)) / dcmRho dOut dIn) + dcmBeta dIn - 1
  have hD_eq : D = (dcmGamma dOut dIn - dcmRho dOut dIn) * f + dcmBeta dIn - 1 := by
    simp only [D, f]; ring
  have hD_gt : ((xMin : ℝ) - 1) / (xMin : ℝ) * dcmBeta dIn < D := by
    have hid : dcmBeta dIn - ((xMin : ℝ) - 1) / (xMin : ℝ) * dcmBeta dIn =
        dcmBeta dIn / (xMin : ℝ) := by field_simp [hx_pos.ne']; ring
    linarith [hD_eq, (one_le_div hx_pos).mpr hbeta_ge, hid, mul_pos hγ_sub_pos hf_pos]
  have hD_lt : D < ((xMin : ℝ) + 1) / (xMin : ℝ) * dcmBeta dIn := by
    have hid : ((xMin : ℝ) + 1) / (xMin : ℝ) * dcmBeta dIn =
        dcmBeta dIn / (xMin : ℝ) + dcmBeta dIn := by field_simp [hx_pos.ne']; ring
    nlinarith [hD_eq, hid]
  have hlo_pos : 0 < ((xMin : ℝ) - 1) / (xMin : ℝ) * dcmBeta dIn :=
    mul_pos (div_pos (by linarith) hx_pos) hbeta_pos
  rw [← dcmDelta_div_dcmBeta dIn, show dcmTheta dOut dIn = dcmDelta dIn / D from rfl]
  constructor
  · have hdiv := div_lt_div_of_pos_left hdelta_pos (lt_trans hlo_pos hD_gt) hD_lt
    have halg : dcmDelta dIn / (((xMin : ℝ) + 1) / (xMin : ℝ) * dcmBeta dIn) =
        (xMin : ℝ) / ((xMin : ℝ) + 1) * (dcmDelta dIn / dcmBeta dIn) := by
      field_simp [hx_pos.ne', hbeta_pos.ne', (by linarith : (xMin : ℝ) + 1 ≠ 0)]
    rwa [halg] at hdiv
  · have hdiv := div_lt_div_of_pos_left hdelta_pos hlo_pos hD_gt
    have halg : dcmDelta dIn / (((xMin : ℝ) - 1) / (xMin : ℝ) * dcmBeta dIn) =
        (xMin : ℝ) / ((xMin : ℝ) - 1) * (dcmDelta dIn / dcmBeta dIn) := by
      field_simp [hx_pos.ne', hbeta_pos.ne', (by linarith : (xMin : ℝ) - 1 ≠ 0)]
    rwa [halg] at hdiv

/-- Strict positivity of `dcmTheta` whenever all degrees are at least $2$. -/
theorem dcmTheta_pos {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {xMin : ℕ}
    (hxMin : 2 ≤ xMin) (hOut : ∀ x : V, xMin ≤ dOut x) (hIn : ∀ x : V, xMin ≤ dIn x) :
    0 < dcmTheta dOut dIn := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hx1 : 1 ≤ xMin := by omega
  have hm1 : 0 < empInMoment dIn 1 :=
    empDegMoment_pos_of_exists_pos ⟨x₀, lt_of_lt_of_le hx1 (hIn x₀)⟩ 1
  have hm2 : 0 < empInMoment dIn 2 :=
    empDegMoment_pos_of_exists_pos ⟨x₀, lt_of_lt_of_le hx1 (hIn x₀)⟩ 2
  have hx_pos : 0 < (xMin : ℝ) := by exact_mod_cast hx1
  have hlo : 0 < ((xMin : ℝ) / ((xMin : ℝ) + 1)) * ((empInMoment dIn 1) ^ 2 / empInMoment dIn 2) :=
    by positivity
  exact lt_trans hlo (dcmTheta_bounds hxMin hOut hIn).1

/-- Universal deterministic `IsTheta` equivalence
$\vartheta_n(\mathbf{d}_n^+, \mathbf{d}_n^-) = \Theta((\hat{m}_1^-(n))^2 / \hat{m}_2^-(n))$ for
any sequence of bi-degree sequences with minimum degree at least $2$. -/
theorem isTheta_dcmTheta {V : ℕ → Type*} [∀ n, Fintype (V n)] [hV : ∀ n, Nonempty (V n)]
    (dOut dIn : (n : ℕ) → V n → ℕ) (hdeg : ∀ n x, 2 ≤ dOut n x ∧ 2 ≤ dIn n x) :
    (fun n : ℕ ↦ dcmTheta (dOut n) (dIn n)) =Θ[atTop]
      fun n : ℕ ↦ (empInMoment (dIn n) 1) ^ 2 / empInMoment (dIn n) 2 := by
  have hpoint : ∀ n : ℕ,
      0 < (empInMoment (dIn n) 1) ^ 2 / empInMoment (dIn n) 2 ∧
      (2 / 3 : ℝ) * ((empInMoment (dIn n) 1) ^ 2 / empInMoment (dIn n) 2) <
        dcmTheta (dOut n) (dIn n) ∧
      dcmTheta (dOut n) (dIn n) <
        2 * ((empInMoment (dIn n) 1) ^ 2 / empInMoment (dIn n) 2) := fun n ↦ by
    have : Nonempty (V n) := hV n
    obtain ⟨x₀⟩ := hV n
    have hb := dcmTheta_bounds (le_refl 2) (fun x ↦ (hdeg n x).1) (fun x ↦ (hdeg n x).2)
    have hm1 : 0 < empInMoment (dIn n) 1 :=
      empDegMoment_pos_of_exists_pos ⟨x₀, lt_of_lt_of_le zero_lt_two (hdeg n x₀).2⟩ 1
    have hm2 : 0 < empInMoment (dIn n) 2 :=
      empDegMoment_pos_of_exists_pos ⟨x₀, lt_of_lt_of_le zero_lt_two (hdeg n x₀).2⟩ 2
    exact ⟨by positivity,
      by linarith [hb.1, show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 by norm_num],
      by linarith [hb.2, show ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 by norm_num]⟩
  refine ⟨Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n ↦ ?_),
    Asymptotics.IsBigO.of_bound (3 / 2) (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  · obtain ⟨hm, hlo, hhi⟩ := hpoint n
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hm.le]; linarith
  · obtain ⟨hm, hlo, _⟩ := hpoint n
    rw [Real.norm_of_nonneg hm.le, Real.norm_of_nonneg (by linarith)]; linarith

/-- Exact evaluation of `dcmTheta` on any $d$-regular bi-degree sequence ($d \ge 2$):
$\vartheta = \sqrt{d / (d - 1)}$. -/
theorem dcmTheta_regular {V : Type*} [Fintype V] [Nonempty V] {dOut dIn : V → ℕ} {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ x : V, dOut x = d ∧ dIn x = d) :
    dcmTheta dOut dIn = Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
  rw [show dOut = fun _ ↦ d from funext fun x ↦ (hreg x).1,
    show dIn = fun _ ↦ d from funext fun x ↦ (hreg x).2]
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hm : (totalEdges (fun _ : V ↦ d) : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    simp [totalEdges]
  have hdelta : dcmDelta (fun _ : V ↦ d) = (d : ℝ) := by
    rw [dcmDelta, hm, mul_div_cancel_left₀ _ hcard]
  have hbeta : dcmBeta (fun _ : V ↦ d) = (d : ℝ) := by
    simp only [dcmBeta, hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard, hd_pos.ne']
  have hrho : dcmRho (fun _ : V ↦ d) (fun _ : V ↦ d) = ((d : ℝ))⁻¹ := by
    simp only [dcmRho, hm, div_self hd_pos.ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    field_simp [hcard, hd_pos.ne']
  have hgamma : dcmGamma (fun _ : V ↦ d) (fun _ : V ↦ d) = 1 := by
    simp only [dcmGamma, hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard, hd_pos.ne']
  rw [dcmTheta, hdelta, hbeta, hrho, hgamma]
  have hsub : 1 - ((d : ℝ))⁻¹ = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']
  rw [div_self (by rw [hsub]; exact div_ne_zero hd1_pos.ne' hd_pos.ne'), one_mul, hsub,
    div_inv_eq_mul,
    show 1 - (1 - Real.sqrt (((d : ℝ) - 1) / (d : ℝ))) * (d : ℝ) + (d : ℝ) - 1 =
      (d : ℝ) * Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) by ring,
    Real.sqrt_div hd1_pos.le, Real.sqrt_div hd_pos.le]
  have hsd1 := (Real.sqrt_pos.mpr hd1_pos).ne'
  rw [mul_div_assoc', div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero hd_pos.ne' hsd1) hsd1]
  calc (d : ℝ) * Real.sqrt (d : ℝ) * Real.sqrt ((d : ℝ) - 1)
      = Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) ^ 2 * Real.sqrt ((d : ℝ) - 1)) := by
          rw [Real.sq_sqrt hd_pos.le]; ring
    _ = Real.sqrt (d : ℝ) * ((d : ℝ) * Real.sqrt ((d : ℝ) - 1)) := by rw [Real.sq_sqrt hd_pos.le]

/-- Truncated Pareto proxy $\delta_n = m_1^-(n)$ along Fréchet cutoffs $M_n = Y n^{1/\alpha}$. -/
def truncDelta (xMin Y α : ℝ) (n : ℕ) : ℝ :=
  truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1
theorem truncDelta_def (xMin Y α : ℝ) (n : ℕ) :
    truncDelta xMin Y α n = truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1 := rfl

/-- Truncated Pareto proxy $\beta_n = m_2^-(n) / m_1^-(n)$ along $M_n = Y n^{1/\alpha}$. -/
def truncBeta (xMin Y α : ℝ) (n : ℕ) : ℝ :=
  truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 2 /
    truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1
theorem truncBeta_def (xMin Y α : ℝ) (n : ℕ) :
    truncBeta xMin Y α n = truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 2 /
      truncParetoMoment xMin (Y * (n : ℝ) ^ (1 / α)) α 1 := rfl

/-- Truncated Pareto leading-order prefactor proxy
$\delta_n / \beta_n = (m_1^-(n))^2 / m_2^-(n)$. -/
def truncThetaOrder (xMin Y α : ℝ) (n : ℕ) : ℝ := truncDelta xMin Y α n / truncBeta xMin Y α n
theorem truncThetaOrder_def (xMin Y α : ℝ) (n : ℕ) :
    truncThetaOrder xMin Y α n = truncDelta xMin Y α n / truncBeta xMin Y α n := rfl

/-- Truncated mean in-degree scaling for $\alpha > 1$: `truncDelta =Θ[atTop] 1`. -/
theorem isTheta_truncDelta_of_one_lt {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα1 : 1 < α) : truncDelta xMin Y α =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
  isTheta_one_of_tendsto_pos
    (tendsto_truncParetoMoment_of_lt (p := 1) hxMin hY (by linarith) hα1)
    (by rw [Real.rpow_one]; exact mul_pos (div_pos (by linarith) (by linarith)) hxMin)

/-- Truncated mean in-degree scaling at $\alpha = 1$: `truncDelta =Θ[atTop] log n`. -/
theorem isTheta_truncDelta_one {xMin Y : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) :
    truncDelta xMin Y 1 =Θ[atTop] fun n : ℕ ↦ Real.log (n : ℝ) :=
  isTheta_of_tendsto_pos (tendsto_truncParetoMoment_self_div_log (α := 1) hxMin hY one_pos)
    (Real.rpow_pos_of_pos hxMin 1)

/-- Truncated mean in-degree scaling for $0 < \alpha < 1$:
`truncDelta =Θ[atTop] n ^ ((1 - α) / α)`. -/
theorem isTheta_truncDelta_of_lt_one {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) :
    truncDelta xMin Y α =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((1 - α) / α) :=
  isTheta_of_tendsto_pos (tendsto_truncParetoMoment_of_gt_div_rpow (p := 1) hxMin hY hα0 hα1)
    (mul_pos (mul_pos (div_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hxMin α))
      (Real.rpow_pos_of_pos hY (1 - α)))

/-- Truncated $\beta_n$ scaling for $\alpha > 2$: `truncBeta =Θ[atTop] 1`. -/
theorem isTheta_truncBeta_of_two_lt {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα : 2 < α) : truncBeta xMin Y α =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have hm1_pos : 0 < α / (α - 1) * xMin ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact mul_pos (div_pos hα0 (by linarith)) hxMin
  have hm2_pos : 0 < α / (α - 2) * xMin ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact mul_pos (div_pos hα0 (by linarith)) (sq_pos_of_pos hxMin)
  exact isTheta_one_of_tendsto_pos
    (((tendsto_truncParetoMoment_of_lt (p := 2) hxMin hY hα0 hα).div
      (tendsto_truncParetoMoment_of_lt (p := 1) hxMin hY hα0 (by linarith)) hm1_pos.ne').congr'
      (Filter.Eventually.of_forall fun _ ↦ by rfl))
    (div_pos hm2_pos hm1_pos)

/-- Truncated $\beta_n$ scaling at $\alpha = 2$: `truncBeta =Θ[atTop] log n`. -/
theorem isTheta_truncBeta_two {xMin Y : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) :
    truncBeta xMin Y 2 =Θ[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hm1_pos : 0 < (2 : ℝ) / (2 - 1) * xMin ^ (1 : ℝ) := by rw [Real.rpow_one]; positivity
  exact isTheta_of_tendsto_pos
    (((tendsto_truncParetoMoment_self_div_log (α := 2) hxMin hY two_pos).div
      (tendsto_truncParetoMoment_of_lt (α := 2) (p := 1) hxMin hY two_pos one_lt_two)
      hm1_pos.ne').congr' (Filter.Eventually.of_forall fun _ ↦ by
        simp only [Pi.div_apply, truncBeta, div_right_comm]))
    (div_pos (Real.rpow_pos_of_pos hxMin 2) hm1_pos)

/-- Truncated $\beta_n$ scaling for $1 < \alpha < 2$: `truncBeta =Θ[atTop] n ^ ((2 - α) / α)`. -/
theorem isTheta_truncBeta_of_one_lt_of_lt_two {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα1 : 1 < α) (hα2 : α < 2) :
    truncBeta xMin Y α =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((2 - α) / α) := by
  have hα0 : 0 < α := by linarith
  have hm1_pos : 0 < α / (α - 1) * xMin ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact mul_pos (div_pos hα0 (by linarith)) hxMin
  have hm2_pos : 0 < α / (2 - α) * xMin ^ α * Y ^ (2 - α) :=
    mul_pos (mul_pos (div_pos hα0 (by linarith)) (Real.rpow_pos_of_pos hxMin α))
      (Real.rpow_pos_of_pos hY (2 - α))
  exact isTheta_of_tendsto_pos
    (((tendsto_truncParetoMoment_of_gt_div_rpow (p := 2) hxMin hY hα0 hα2).div
      (tendsto_truncParetoMoment_of_lt (p := 1) hxMin hY hα0 hα1) hm1_pos.ne').congr'
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.div_apply, truncBeta, div_right_comm]))
    (div_pos hm2_pos hm1_pos)

/-- Exact limit of `truncBeta` at $\alpha = 1$: `truncBeta / (n / log n) → Y > 0`. -/
theorem tendsto_truncBeta_one_div {xMin Y : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) :
    Tendsto (fun n : ℕ ↦ truncBeta xMin Y 1 n / ((n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 Y) := by
  have hquot := (tendsto_truncParetoMoment_of_gt_div_rpow (α := 1) (p := 2) hxMin hY one_pos
    one_lt_two).div (tendsto_truncParetoMoment_self_div_log (α := 1) hxMin hY one_pos)
    (Real.rpow_pos_of_pos hxMin 1).ne'
  have hval : ((1 : ℝ) / (2 - 1) * xMin ^ (1 : ℝ) * Y ^ (2 - (1 : ℝ))) / xMin ^ (1 : ℝ) = Y := by
    rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, Real.rpow_one]; field_simp [hxMin.ne']
  rw [hval] at hquot
  have hcut := (tendsto_frechetCutoff hY one_pos).eventually (eventually_gt_atTop xMin)
  refine hquot.congr' ?_
  filter_upwards [hcut, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn2)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn2))).ne'
  simp only [Pi.div_apply, truncBeta]
  rw [show ((2 : ℝ) - 1) / 1 = 1 by ring, Real.rpow_one]
  field_simp [hn_pos.ne', hlog_ne, (truncParetoMoment_pos hxMin hn one_pos 1).ne']

/-- True asymptotic scaling of `truncBeta` at $\alpha = 1$: `truncBeta =Θ[atTop] n / log n`. -/
theorem isTheta_truncBeta_one {xMin Y : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) :
    truncBeta xMin Y 1 =Θ[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) :=
  isTheta_of_tendsto_pos (tendsto_truncBeta_one_div hxMin hY) hY

/-- Exact limit of `truncBeta` for $0 < \alpha < 1$:
`truncBeta / n ^ (1 / α) → ((1 - α) / (2 - α)) * Y > 0`. -/
theorem tendsto_truncBeta_of_lt_one_div {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ truncBeta xMin Y α n / (n : ℝ) ^ (1 / α)) atTop
      (𝓝 ((1 - α) / (2 - α) * Y)) := by
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < 2 - α := by linarith
  have hm1_ne : α / (1 - α) * xMin ^ α * Y ^ (1 - α) ≠ 0 := by
    have := Real.rpow_pos_of_pos hxMin α; have := Real.rpow_pos_of_pos hY (1 - α); positivity
  have hquot := (tendsto_truncParetoMoment_of_gt_div_rpow (p := 2) hxMin hY hα0 (by linarith)).div
    (tendsto_truncParetoMoment_of_gt_div_rpow (p := 1) hxMin hY hα0 hα1) hm1_ne
  have hval :
      (α / (2 - α) * xMin ^ α * Y ^ (2 - α)) / (α / (1 - α) * xMin ^ α * Y ^ (1 - α)) =
        (1 - α) / (2 - α) * Y := by
    have hYsplit : Y ^ (2 - α) = Y * Y ^ (1 - α) := by
      calc Y ^ (2 - α) = Y ^ (1 + (1 - α)) := by congr 1; ring
        _ = Y * Y ^ (1 - α) := by rw [Real.rpow_add hY, Real.rpow_one]
    rw [hYsplit]; field_simp [hα0.ne', h1.ne', h2.ne', (Real.rpow_pos_of_pos hxMin α).ne',
      (Real.rpow_pos_of_pos hY (1 - α)).ne']
  rw [hval] at hquot
  refine hquot.congr' ((eventually_cutoff_and_pos xMin hY hα0).mono fun n ⟨hn, hn_pos⟩ ↦ ?_)
  have hr_split : (n : ℝ) ^ ((2 - α) / α) = (n : ℝ) ^ (1 / α) * (n : ℝ) ^ ((1 - α) / α) := by
    rw [← Real.rpow_add hn_pos]; congr 1; field_simp [hα0.ne']; ring
  simp only [Pi.div_apply, truncBeta]
  rw [hr_split]
  field_simp [(Real.rpow_pos_of_pos hn_pos (1 / α)).ne',
    (Real.rpow_pos_of_pos hn_pos ((1 - α) / α)).ne', (truncParetoMoment_pos hxMin hn hα0 1).ne']

/-- True asymptotic scaling of `truncBeta` for $0 < \alpha < 1$:
`truncBeta =Θ[atTop] n ^ (1 / α)`. -/
theorem isTheta_truncBeta_of_lt_one {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y)
    (hα0 : 0 < α) (hα1 : α < 1) :
    truncBeta xMin Y α =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / α) :=
  isTheta_of_tendsto_pos (tendsto_truncBeta_of_lt_one_div hxMin hY hα0 hα1)
    (mul_pos (div_pos (by linarith) (by linarith)) hY)

/-- Unified asymptotic scaling of `truncThetaOrder = δ_n / β_n = (m_1^-(n))^2 / m_2^-(n)` across
all five tail regimes ($\alpha > 0$). -/
theorem isTheta_truncThetaOrder {xMin Y α : ℝ} (hxMin : 0 < xMin) (hY : 0 < Y) (hα : 0 < α) :
    truncThetaOrder xMin Y α =Θ[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ consensusLogExp α * (n : ℝ) ^ (consensusSizeExp α - 1) := by
  have hu : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hH : voterEntropy (1 / 2) ≠ 0 := (voterEntropy_pos hu).ne'
  have hpred := isTheta_truncConsensusPred (u := 1 / 2) hxMin hY hα hu
  have heq :
      (fun n : ℕ ↦ (voterEntropy (1 / 2))⁻¹ * (truncConsensusPred xMin Y α (1 / 2) n / (n : ℝ)))
        =ᶠ[atTop] truncThetaOrder xMin Y α := by
    refine (eventually_cutoff_and_pos xMin hY hα).mono fun n ⟨hn, hn_pos⟩ ↦ ?_
    simp only [truncConsensusPred, truncThetaOrder, truncDelta, truncBeta]
    field_simp [hH, hn_pos.ne', (truncParetoMoment_pos hxMin hn hα 1).ne',
      (truncParetoMoment_pos hxMin hn hα 2).ne']
  have hdiv := (hpred.div (Asymptotics.isTheta_refl (fun n : ℕ ↦ (n : ℝ)) atTop)).const_mul_left
    (inv_ne_zero hH)
  refine (heq.symm.trans_isTheta hdiv).trans (Filter.EventuallyEq.isTheta ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  rw [mul_div_assoc, Real.rpow_sub (by exact_mod_cast hn1), Real.rpow_one]

/-! ### Section 5: Compiled-Source Discrepancy Witnesses -/

private theorem not_isTheta_of_isTheta_of_div_tendsto_zero {f h g : ℕ → ℝ}
    (hfh : f =Θ[atTop] h) (hhg : Tendsto (fun n : ℕ ↦ h n / g n) atTop (𝓝 0))
    (hg : ∀ᶠ n : ℕ in atTop, 0 < g n) (hh : ∀ᶠ n : ℕ in atTop, 0 ≤ h n) :
    ¬ (f =Θ[atTop] g) := by
  intro hfg
  obtain ⟨c, hc⟩ := (hfg.symm.trans hfh).1.bound
  have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ c * (h n / g n) := by
    filter_upwards [hc, hg, hh] with n hcn hgn hhn
    rw [Real.norm_of_nonneg hgn.le, Real.norm_of_nonneg hhn] at hcn
    rwa [← mul_div_assoc, le_div_iff₀ hgn, one_mul]
  have h0 : Tendsto (fun n : ℕ ↦ c * (h n / g n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds (x := c).mul hhg
  linarith [ge_of_tendsto h0 h1]

/-- At $\alpha = 3/2 \in (1, 2)$, the unparenthesized exponent $n^{2 - \alpha / \alpha} = n$ is not
asymptotically equivalent (`IsTheta`) to `truncConsensusPred 2 1 (3 / 2) (1 / 2)`, whereas the
parenthesized exponent $n^{2(\alpha - 1)/\alpha} = n^{2/3}$ is. -/
theorem not_isTheta_truncConsensusPred_inline_exp :
    ¬ (truncConsensusPred 2 1 (3 / 2) (1 / 2) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (2 - (3 / 2 : ℝ) / (3 / 2 : ℝ))) ∧
      (truncConsensusPred 2 1 (3 / 2) (1 / 2) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (2 * ((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))) := by
  have hu : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have htrue := isTheta_truncConsensusPred_of_one_lt_of_lt_two (xMin := 2) (Y := 1) (α := 3 / 2)
    two_pos one_pos (by norm_num) (by norm_num) hu
  refine ⟨not_isTheta_of_isTheta_of_div_tendsto_zero htrue ?_ ?_ ?_, htrue⟩
  · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    simp only [Function.comp_apply]
    rw [show 2 * ((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
      show 2 - (3 / 2 : ℝ) / (3 / 2 : ℝ) = 1 by norm_num, ← Real.rpow_sub hn_pos,
      show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]
  · exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦
      Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  · exact Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- At the Cauchy-tail threshold $\alpha = 1$, `truncBeta 2 1 1` is not $\Theta(n)$, whereas it is
$\Theta(n / \log n)$. -/
theorem not_isTheta_truncBeta_alpha_one_linear :
    ¬ (truncBeta 2 1 1 =Θ[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      (truncBeta 2 1 1 =Θ[atTop] fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) := by
  have htrue := isTheta_truncBeta_one (xMin := 2) (Y := 1) two_pos one_pos
  refine ⟨not_isTheta_of_isTheta_of_div_tendsto_zero htrue ?_ ?_ ?_, htrue⟩
  · refine (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      ((eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn2)
    simp only [Function.comp_apply]; field_simp [hn_pos.ne']
  · exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ by exact_mod_cast hn1
  · exact (eventually_ge_atTop (2 : ℕ)).mono fun n hn2 ↦ div_nonneg (Nat.cast_nonneg n)
      (Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hn2)))

/-- At $\alpha = 1/2 \in (0, 1)$, `truncBeta 2 1 (1 / 2)` is not
$\Theta(n^{(2 - \alpha)/\alpha}) = \Theta(n^3)$, whereas it is
$\Theta(n^{1/\alpha}) = \Theta(n^2)$. -/
theorem not_isTheta_truncBeta_alpha_half_rawSecondMoment :
    ¬ (truncBeta 2 1 (1 / 2) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ ((2 - (1 / 2 : ℝ)) / (1 / 2 : ℝ))) ∧
      (truncBeta 2 1 (1 / 2) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 / 2 : ℝ))) := by
  have htrue := isTheta_truncBeta_of_lt_one (xMin := 2) (Y := 1) (α := 1 / 2)
    two_pos one_pos (by norm_num) (by norm_num)
  refine ⟨not_isTheta_of_isTheta_of_div_tendsto_zero htrue ?_ ?_ ?_, htrue⟩
  · refine ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    simp only [Function.comp_apply]
    rw [show 1 / (1 / 2 : ℝ) = 2 by norm_num,
      show (2 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 3 by norm_num, ← Real.rpow_sub hn_pos,
      show (2 : ℝ) - 3 = -1 by norm_num]
  · exact (eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦
      Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
  · exact Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _

end Papers.arxiv_2506_12169

end

end
