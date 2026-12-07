module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Savelii
   Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov, "Variance Reduction Methods Do Not Need to
   Compute Full Gradients: Improved Efficiency through Shuffling", arXiv:2502.14648 (v2),
   https://arxiv.org/abs/2502.14648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries: Finite-Sum Setup, General Inequalities, and Moving-Average Recurrences

Shared Hilbert-space inequalities, finite-sum smoothness/strong-convexity bridges, online
moving-average gradient estimator identities, and telescoping/linear-rate algebraic helpers for the
formalization of `arXiv:2502.14648v2`.

## Main declarations

* `Papers.arxiv_2502_14648.scalar_two_mul_inner_le`,
  `Papers.arxiv_2502_14648.two_mul_inner_eq_norm_sq`,
  `Papers.arxiv_2502_14648.norm_add_sq_le_quad`,
  `Papers.arxiv_2502_14648.norm_add_sq_le_two_mul`,
  `Papers.arxiv_2502_14648.norm_sub_sq_le_two_mul`,
  `Papers.arxiv_2502_14648.norm_sum_sq_le_card_mul_sum`,
  `Papers.arxiv_2502_14648.norm_sum_fin_sq_le_mul_sum`,
  `Papers.arxiv_2502_14648.norm_sum_range_sq_le_mul_sum`,
  `Papers.arxiv_2502_14648.strongConvexOn_finiteSumObj`,
  `Papers.arxiv_2502_14648.isPolyakLojasiewicz_of_strongConvexOn`:
  elementary inner-product and norm inequalities together with finite-sum strong convexity and
  Polyak–Łojasiewicz bridges.
* `Papers.arxiv_2502_14648.movingAvgStep`, `Papers.arxiv_2502_14648.movingAvg`,
  `Papers.arxiv_2502_14648.movingAvg_eq_inv_smul_sum`:
  online moving-average recursion computing the exact arithmetic mean over an epoch without
  storing past gradients.
* `Papers.arxiv_2502_14648.avg_sq_le_of_lyapunov_descent`,
  `Papers.arxiv_2502_14648.div_le_sq_of_ceil_le`,
  `Papers.arxiv_2502_14648.linear_rate_pow_le_eps`:
  non-convex telescoping average-gradient bounds and linear-rate iteration complexity lemmas.
* `Papers.arxiv_2502_14648.IsFirstOrderTranscriptFrom`,
  `Papers.arxiv_2502_14648.queryListSpan`,
  `Papers.arxiv_2502_14648.ValidFirstOrderQueries`,
  `Papers.arxiv_2502_14648.exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries`:
  canonical Krylov/span first-order component-gradient oracle transcripts and compositional
  query-list calculus shared by the lower-bound and non-optimality analyses.

## Source correspondence

From `aistats2026.tex`:
* Section `\label{sec:setup}` (Assumptions `\ref{as1}`, `\ref{as2stronglyconvex}`,
  `\ref{as2nonconvex}`): uses `TauCeti.HasLipschitzGrad`, `StrongConvexOn`, `IsMinOn`, and
  `BddBelow (Set.range (TauCeti.finiteSumObj f))`.
* Section `\label{subsection:gradientapprox}` (Eqs. `\eqref{eq:withoutfullgrad}`–
  `\eqref{eq:withoutfullgradmovingaverage}`): `movingAvgStep`, `movingAvg`,
  `movingAvg_eq_inv_smul_sum`.
* Section `\label{sec:lower_bound_main}` (first-order component-gradient oracle model):
  `IsFirstOrderTranscriptFrom`, `queryListSpan`, `ValidFirstOrderQueries`.
* Appendix Section `\label{sec:basicineq}` (`\eqref{ineq3}`, `\eqref{ineq:norm}`,
  `\eqref{ineq:square}`, `\eqref{ineq4}`, `\eqref{ineq1}`, `\eqref{PL}`):
  `scalar_two_mul_inner_le`, `two_mul_inner_eq_norm_sq`, `norm_add_sq_le_quad`,
  `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`,
  `norm_sum_sq_le_card_mul_sum`, `isPolyakLojasiewicz_of_strongConvexOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_14648

/-! ### General Hilbert-space and finite-sum inequalities -/

section InnerProductInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Young-type scalar inner-product inequality: for `0 < α`,
`2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2`. -/
theorem scalar_two_mul_inner_le {α : ℝ} (hα : 0 < α) (x y : H) :
    2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2 := by
  have hsq : 0 ≤ ‖(1 / α) • x - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hα.le),
    real_inner_smul_left] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq hα.le
  have halg : α * (((1 / α) * ‖x‖) ^ 2 - 2 * ((1 / α) * ⟪x, y⟫) + ‖y‖ ^ 2) =
      ‖x‖ ^ 2 / α + α * ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
    field_simp [hα.ne']
    ring
  linarith

/-- Polarization identity for squared norms:
`2 * ⟪x, y⟫ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_sq (x y : H) :
    2 * ⟪x, y⟫ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  linarith [norm_add_sq_real x y]

/-- Young quadratic norm bound: for `0 < β`,
`‖x + y‖ ^ 2 ≤ (1 + β) * ‖x‖ ^ 2 + (1 + 1 / β) * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_quad {β : ℝ} (hβ : 0 < β) (x y : H) :
    ‖x + y‖ ^ 2 ≤ (1 + β) * ‖x‖ ^ 2 + (1 + 1 / β) * ‖y‖ ^ 2 := by
  have hsc := scalar_two_mul_inner_le (α := 1 / β) (one_div_pos.2 hβ) x y
  have hnorm := norm_add_sq_real x y
  have hdiv : ‖x‖ ^ 2 / (1 / β) = β * ‖x‖ ^ 2 := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
  linarith

/-- Symmetric `β = 1` squared-norm triangle inequality:
`‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul (x y : H) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  linarith [norm_add_sq_le_quad zero_lt_one x y]

/-- Symmetric `β = 1` squared-norm difference inequality:
`‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem norm_sub_sq_le_two_mul (x y : H) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg] using norm_add_sq_le_two_mul x (-y)

end InnerProductInequalities

section NormedGroupInequalities

variable {H : Type*} [NormedAddCommGroup H]

/-- Discrete Cauchy–Schwarz inequality for a `Finset` sum of vectors in a normed group:
`‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι) (x : ι → H) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le s x
  have hsq : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs : (∑ i ∈ s, (1 : ℝ) * ‖x i‖) ^ 2 ≤
      (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖x i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

/-- Discrete Cauchy–Schwarz inequality over `Fin n`:
`‖∑ i : Fin n, x i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2`. -/
theorem norm_sum_fin_sq_le_mul_sum {n : ℕ} (x : Fin n → H) :
    ‖∑ i : Fin n, x i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  simpa using norm_sum_sq_le_card_mul_sum Finset.univ x

/-- Discrete Cauchy–Schwarz inequality over `Finset.range m`:
`‖∑ i ∈ Finset.range m, x i‖ ^ 2 ≤ (m : ℝ) * ∑ i ∈ Finset.range m, ‖x i‖ ^ 2`. -/
theorem norm_sum_range_sq_le_mul_sum (m : ℕ) (x : ℕ → H) :
    ‖∑ i ∈ Finset.range m, x i‖ ^ 2 ≤ (m : ℝ) * ∑ i ∈ Finset.range m, ‖x i‖ ^ 2 := by
  simpa using norm_sum_sq_le_card_mul_sum (Finset.range m) x

end NormedGroupInequalities

section ConvexityAndPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `0 < n` and every component `f i` is `μ`-strongly convex on `Set.univ`, then the uniform
finite-sum objective `TauCeti.finiteSumObj f` is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_finiteSumObj {n : ℕ} (hn : 0 < n) {μ : ℝ} {f : Fin n → H → ℝ}
    (hf : ∀ i : Fin n, StrongConvexOn univ μ (f i)) :
    StrongConvexOn univ μ (TauCeti.finiteSumObj f) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [TauCeti.finiteSumObj_def, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      ∑ i : Fin n, (a * f i x + b * f i y - μ / 2 * a * b * ‖x - y‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      linarith [show f i (a • x + b • y) ≤
          a * f i x + b * f i y - a * b * (μ / 2 * ‖x - y‖ ^ 2) by
        simpa [smul_eq_mul] using (hf i).2 (mem_univ x) (mem_univ y) ha hb hab]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
  refine hmul.trans_eq ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_pos.ne']

/-- Global Polyak–Łojasiewicz inequality `TauCeti.IsPolyakLojasiewicz μ (f xStar) f g` for any
differentiable `μ`-strongly convex function (`0 < μ`) with global minimizer `xStar`. -/
theorem isPolyakLojasiewicz_of_strongConvexOn {μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ)
    (hstrong : StrongConvexOn univ μ f)
    (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    {xStar : H} (hxStar : IsMinOn f univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (f xStar) f g := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hμ, fun x ↦ ⟨hxStar (mem_univ x), ?_⟩⟩
  have hpl := TauCeti.sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hμ hstrong hd x xStar
  exact (le_div_iff₀ (by positivity : 0 < 2 * μ)).1 hpl |>.trans_eq' (by ring)

end ConvexityAndPL

/-! ### Online moving-average recursion -/

section MovingAverage

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single step of the online moving-average gradient estimator at zero-based step `t`:
`((t : ℝ) / (t + 1)) • v + ((t : ℝ) + 1)⁻¹ • u`. -/
def movingAvgStep (t : ℕ) (v u : H) : H :=
  ((t : ℝ) / ((t : ℝ) + 1)) • v + (((t : ℝ) + 1)⁻¹) • u

/-- Defining formula for `movingAvgStep`. -/
theorem movingAvgStep_def (t : ℕ) (v u : H) :
    movingAvgStep t v u = ((t : ℝ) / ((t : ℝ) + 1)) • v + (((t : ℝ) + 1)⁻¹) • u := rfl

/-- Online moving average sequence of vectors `u : ℕ → H` initialized at `0`. -/
def movingAvg (u : ℕ → H) : ℕ → H
  | 0 => 0
  | t + 1 => movingAvgStep t (movingAvg u t) (u t)

/-- Base value `movingAvg u 0 = 0`. -/
@[simp, grind =]
theorem movingAvg_zero (u : ℕ → H) : movingAvg u 0 = 0 := rfl

/-- Step recurrence for `movingAvg`. -/
@[simp, grind =]
theorem movingAvg_succ (u : ℕ → H) (t : ℕ) :
    movingAvg u (t + 1) = movingAvgStep t (movingAvg u t) (u t) := rfl

/-- Explicit weighted sum identity `(k : ℝ) • movingAvg u k = ∑ t ∈ Finset.range k, u t`
for every `k : ℕ`. -/
theorem natCast_smul_movingAvg_eq_sum (u : ℕ → H) (k : ℕ) :
    (k : ℝ) • movingAvg u k = ∑ t ∈ Finset.range k, u t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [movingAvg_succ, movingAvgStep_def, smul_add, smul_smul, smul_smul, Nat.cast_succ,
      mul_div_cancel₀ _ hk1, mul_inv_cancel₀ hk1, one_smul, ih, Finset.sum_range_succ]

/-- For `0 < k`, `movingAvg u k` equals the exact arithmetic mean
`(k : ℝ)⁻¹ • ∑ t ∈ Finset.range k, u t`. -/
theorem movingAvg_eq_inv_smul_sum (u : ℕ → H) {k : ℕ} (hk : 0 < k) :
    movingAvg u k = (k : ℝ)⁻¹ • ∑ t ∈ Finset.range k, u t := by
  have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  rw [← natCast_smul_movingAvg_eq_sum u k, smul_smul, inv_mul_cancel₀ hk0, one_smul]

/-- Specialization of `movingAvg_eq_inv_smul_sum` to a `Fin n`-indexed family (`0 < n`)
padded arbitrarily outside `0 ≤ t < n`. -/
theorem movingAvg_fin_eq_inv_smul_sum {n : ℕ} (hn : 0 < n) (u : ℕ → H) :
    movingAvg u n = (n : ℝ)⁻¹ • ∑ t : Fin n, u t := by
  rw [movingAvg_eq_inv_smul_sum u hn, Fin.sum_univ_eq_sum_range]

end MovingAverage

/-! ### Telescoping non-convex and linear-rate complexity bounds -/

section ConvergenceHelpers

/-- Telescoping non-convex stationarity bound from a shifted Lyapunov sequence `Δ : ℕ → ℝ`:
if `0 < c`, `∀ s ≥ 1, Δ s + c * a s ≤ Δ (s - 1)`, and `0 ≤ Δ S`, then for every `S ≥ 1`,
`(S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, a s ≤ Δ 0 / (c * S)`. -/
theorem avg_sq_le_of_lyapunov_descent {c : ℝ} (hc : 0 < c) {Δ a : ℕ → ℝ}
    (hstep : ∀ s ≥ 1, Δ s + c * a s ≤ Δ (s - 1)) {S : ℕ} (hS : 1 ≤ S) (hΔS : 0 ≤ Δ S) :
    (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, a s ≤ Δ 0 / (c * S) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have hsum_le : c * ∑ s ∈ Finset.Icc 1 S, a s ≤ Δ 0 - Δ S := by
    rw [Finset.mul_sum]
    have hind : ∀ k : ℕ, 1 ≤ k →
        ∑ s ∈ Finset.Icc 1 k, c * a s ≤ Δ 0 - Δ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hk with h1 | hm
        · have hm0 : m = 0 := by omega
          subst hm0
          simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
          linarith [hstep 1 le_rfl]
        · have hm1 : 1 ≤ m := by omega
          have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hs := hstep (m + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hs
          linarith [ih hm1]
    exact hind S hS
  have hc_sum : c * ∑ s ∈ Finset.Icc 1 S, a s ≤ Δ 0 := by linarith
  have hsum : ∑ s ∈ Finset.Icc 1 S, a s ≤ Δ 0 / c := (le_div_iff₀' hc).2 hc_sum
  calc
    (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, a s ≤ (S : ℝ)⁻¹ * (Δ 0 / c) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hS_pos.le)
    _ = Δ 0 / (c * S) := by field_simp [hc.ne', hS_pos.ne']

/-- Sufficient epoch count `S` so that `(S : ℝ)⁻¹ * ∑_{s=1}^S a_s ≤ ε ^ 2` given
`S ≥ 1` and `(S : ℝ)⁻¹ * ∑_{s=1}^S a_s ≤ Δ₀ / (c * S)`. -/
theorem div_le_sq_of_ceil_le {Δ₀ c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {S : ℕ} (hS1 : 1 ≤ S) (hS : Nat.ceil (Δ₀ / (c * ε ^ 2)) ≤ S) :
    Δ₀ / (c * S) ≤ ε ^ 2 := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have hle : Δ₀ / (c * ε ^ 2) ≤ S := (Nat.le_ceil _).trans (by exact_mod_cast hS)
  rw [div_le_iff₀ (mul_pos hc hS_pos)]
  have h1 : Δ₀ ≤ (S : ℝ) * (c * ε ^ 2) := (div_le_iff₀ (by positivity)).1 hle
  linarith [h1]

/-- Geometric contraction to `ε`-accuracy: if `0 < ρ < 1`, `0 ≤ Δ₀`, `0 < ε`, and
`Nat.ceil (Real.log (max 1 (Δ₀ / ε)) / ρ) ≤ S`, then `(1 - ρ) ^ S * Δ₀ ≤ ε`. -/
theorem linear_rate_pow_le_eps {ρ Δ₀ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hΔ₀ : 0 ≤ Δ₀)
    (hε : 0 < ε) {S : ℕ} (hS : Nat.ceil (Real.log (max 1 (Δ₀ / ε)) / ρ) ≤ S) :
    (1 - ρ) ^ S * Δ₀ ≤ ε := by
  set M : ℝ := max 1 (Δ₀ / ε)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hS_ge : Real.log M / ρ ≤ S := (Nat.le_ceil _).trans (by exact_mod_cast hS)
  have hlog_le : Real.log M ≤ ρ * S := ((div_le_iff₀ hρ0).1 hS_ge).trans_eq (mul_comm _ _)
  have hexp_le : M ≤ Real.exp (ρ * S) := by
    calc
      M = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp (ρ * S) := Real.exp_le_exp.2 hlog_le
  have hpow_exp : (1 - ρ) ^ S ≤ Real.exp (-ρ * S) := by
    have h1 : 1 - ρ ≤ Real.exp (-ρ) := by linarith [Real.add_one_le_exp (-ρ)]
    calc
      (1 - ρ) ^ S ≤ (Real.exp (-ρ)) ^ S := pow_le_pow_left₀ (by linarith) h1 S
      _ = Real.exp (-ρ * S) := by rw [← Real.exp_nat_mul]; ring_nf
  have hinv_exp : Real.exp (-ρ * S) ≤ M⁻¹ := by
    rw [show -ρ * (S : ℝ) = -(ρ * S) by ring, Real.exp_neg]
    exact inv_anti₀ hMpos hexp_le
  have hΔ_le : Δ₀ ≤ ε * M := by
    have hdiv : Δ₀ / ε ≤ M := le_max_right _ _
    exact (div_le_iff₀ hε).1 hdiv |>.trans_eq (by ring)
  calc
    (1 - ρ) ^ S * Δ₀ ≤ M⁻¹ * (ε * M) :=
      mul_le_mul (hpow_exp.trans hinv_exp) hΔ_le hΔ₀ (inv_nonneg.2 hMpos.le)
    _ = ε := by field_simp [hMpos.ne']

end ConvergenceHelpers

/-! ### Krylov/span first-order component-gradient oracle transcripts -/

section FirstOrderTranscripts

variable {n : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- An `N`-query Krylov/span first-order transcript for component gradients `g : Fin n → H → H`
starting from `x₀ : H`: each queried point `x t` (`t < N`) lies in `x₀ +` the `ℝ`-linear span of
strictly earlier queried component gradients `{g (idx r) (x r) | r < t}`, and the output `xHat`
lies in `x₀ +` the `ℝ`-linear span of all `N` queried component gradients. -/
def IsFirstOrderTranscriptFrom (g : Fin n → H → H) (x₀ : H) (idx : ℕ → Fin n) (x : ℕ → H)
    (xHat : H) (N : ℕ) : Prop :=
  (∀ t < N, x t - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin t ↦ g (idx r.1) (x r.1))) ∧
    xHat - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin N ↦ g (idx r.1) (x r.1))

/-- Defining formula for `IsFirstOrderTranscriptFrom`. -/
theorem isFirstOrderTranscriptFrom_def (g : Fin n → H → H) (x₀ : H) (idx : ℕ → Fin n)
    (x : ℕ → H) (xHat : H) (N : ℕ) :
    IsFirstOrderTranscriptFrom g x₀ idx x xHat N =
      ((∀ t < N, x t - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin t ↦ g (idx r.1) (x r.1))) ∧
        xHat - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin N ↦ g (idx r.1) (x r.1))) := rfl

/-- Characterization of `IsFirstOrderTranscriptFrom`. -/
@[simp]
theorem isFirstOrderTranscriptFrom_iff (g : Fin n → H → H) (x₀ : H) (idx : ℕ → Fin n)
    (x : ℕ → H) (xHat : H) (N : ℕ) :
    IsFirstOrderTranscriptFrom g x₀ idx x xHat N ↔
      (∀ t < N, x t - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin t ↦ g (idx r.1) (x r.1))) ∧
        xHat - x₀ ∈ Submodule.span ℝ (Set.range fun r : Fin N ↦ g (idx r.1) (x r.1)) := Iff.rfl

/-- Zero-query first-order transcript: `N = 0` forces `xHat = x₀`. -/
theorem isFirstOrderTranscriptFrom_zero_iff (g : Fin n → H → H) (x₀ : H) (idx : ℕ → Fin n)
    (x : ℕ → H) (xHat : H) :
    IsFirstOrderTranscriptFrom g x₀ idx x xHat 0 ↔ xHat = x₀ := by
  rw [isFirstOrderTranscriptFrom_iff]
  have hemp : (Set.range fun r : Fin 0 ↦ g (idx r.1) (x r.1)) = ∅ := by ext; simp
  simp [hemp, sub_eq_zero]

/-- Linear span in `H` of the component gradients evaluated along `qs : List (Fin n × H)`. -/
def queryListSpan (g : Fin n → H → H) (qs : List (Fin n × H)) : Submodule ℝ H :=
  Submodule.span ℝ {v : H | ∃ p ∈ qs, g p.1 p.2 = v}

/-- Defining formula for `queryListSpan`. -/
theorem queryListSpan_def (g : Fin n → H → H) (qs : List (Fin n × H)) :
    queryListSpan g qs = Submodule.span ℝ {v : H | ∃ p ∈ qs, g p.1 p.2 = v} := rfl

/-- Every query pair `p ∈ qs` contributes `g p.1 p.2` to `queryListSpan g qs`. -/
theorem mem_queryListSpan_of_mem {g : Fin n → H → H} {qs : List (Fin n × H)} {p : Fin n × H}
    (hp : p ∈ qs) : g p.1 p.2 ∈ queryListSpan g qs :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- Monotonicity of `queryListSpan` with respect to list membership inclusion. -/
theorem queryListSpan_mono {g : Fin n → H → H} {qs₁ qs₂ : List (Fin n × H)}
    (h : ∀ p ∈ qs₁, p ∈ qs₂) : queryListSpan g qs₁ ≤ queryListSpan g qs₂ :=
  Submodule.span_mono fun _ ⟨p, hp, heq⟩ ↦ ⟨p, h p hp, heq⟩

/-- Left append monotonicity of `queryListSpan`. -/
theorem queryListSpan_le_append_left (g : Fin n → H → H) (qs₁ qs₂ : List (Fin n × H)) :
    queryListSpan g qs₁ ≤ queryListSpan g (qs₁ ++ qs₂) :=
  queryListSpan_mono fun _ hp ↦ List.mem_append_left qs₂ hp

/-- Right append monotonicity of `queryListSpan`. -/
theorem queryListSpan_le_append_right (g : Fin n → H → H) (qs₁ qs₂ : List (Fin n × H)) :
    queryListSpan g qs₂ ≤ queryListSpan g (qs₁ ++ qs₂) :=
  queryListSpan_mono fun _ hp ↦ List.mem_append_right qs₁ hp

/-- Sequential Krylov/span validity of a query list `qs : List (Fin n × H)` from `x₀ : H`. -/
def ValidFirstOrderQueries (g : Fin n → H → H) (x₀ : H) (qs : List (Fin n × H)) : Prop :=
  ∀ t : Fin qs.length, (qs[t.1]).2 - x₀ ∈ queryListSpan g (qs.take t.1)

/-- Defining formula for `ValidFirstOrderQueries`. -/
theorem validFirstOrderQueries_def (g : Fin n → H → H) (x₀ : H) (qs : List (Fin n × H)) :
    ValidFirstOrderQueries g x₀ qs =
      (∀ t : Fin qs.length, (qs[t.1]).2 - x₀ ∈ queryListSpan g (qs.take t.1)) := rfl

/-- Empty query list is trivially valid from any `x₀`. -/
@[simp]
theorem validFirstOrderQueries_nil (g : Fin n → H → H) (x₀ : H) :
    ValidFirstOrderQueries g x₀ [] := fun t ↦ Fin.elim0 t

/-- Concatenation rule for `ValidFirstOrderQueries`. -/
theorem validFirstOrderQueries_append {g : Fin n → H → H} {x₀ : H}
    {qs₁ qs₂ : List (Fin n × H)} (h₁ : ValidFirstOrderQueries g x₀ qs₁)
    (h₂ : ∀ t : Fin qs₂.length, (qs₂[t.1]).2 - x₀ ∈ queryListSpan g (qs₁ ++ qs₂.take t.1)) :
    ValidFirstOrderQueries g x₀ (qs₁ ++ qs₂) := by
  intro t
  by_cases ht : t.1 < qs₁.length
  · rw [List.getElem_append_left ht, List.take_append_of_le_length ht.le]
    exact h₁ ⟨t.1, ht⟩
  · have hge : qs₁.length ≤ t.1 := Nat.le_of_not_lt ht
    have hk : t.1 - qs₁.length < qs₂.length := by
      have hlen : t.1 < qs₁.length + qs₂.length := by simpa using t.2
      omega
    rw [List.getElem_append_right hge, List.take_append, List.take_of_length_le hge]
    exact h₂ ⟨t.1 - qs₁.length, hk⟩

/-- Appending a batch `List.ofFn (fun r ↦ (σ r, y))` of queries at an already reachable point `y`
preserves `ValidFirstOrderQueries`. -/
theorem validFirstOrderQueries_append_ofFn_const {g : Fin n → H → H} {x₀ y : H}
    {qs : List (Fin n × H)} (hqs : ValidFirstOrderQueries g x₀ qs)
    (hy : y - x₀ ∈ queryListSpan g qs) {m : ℕ} (σ : Fin m → Fin n) :
    ValidFirstOrderQueries g x₀ (qs ++ List.ofFn (fun r : Fin m ↦ (σ r, y))) := by
  refine validFirstOrderQueries_append hqs fun t ↦ ?_
  have hget : ((List.ofFn fun r : Fin m ↦ (σ r, y))[t.1]).2 = y := by simp
  rw [hget]
  exact queryListSpan_le_append_left g qs _ hy

/-- Appending a single query `(i, y)` at an already reachable point `y` preserves
`ValidFirstOrderQueries`. -/
theorem validFirstOrderQueries_append_singleton {g : Fin n → H → H} {x₀ y : H}
    {qs : List (Fin n × H)} (hqs : ValidFirstOrderQueries g x₀ qs)
    (hy : y - x₀ ∈ queryListSpan g qs) (i : Fin n) :
    ValidFirstOrderQueries g x₀ (qs ++ [(i, y)]) := by
  simpa using validFirstOrderQueries_append_ofFn_const hqs hy (fun _ : Fin 1 ↦ i)

/-- Exact correspondence between `N`-query `IsFirstOrderTranscriptFrom` transcripts and length-`N`
`ValidFirstOrderQueries` lists when `0 < n`. -/
theorem exists_isFirstOrderTranscriptFrom_iff_validFirstOrderQueries (hn : 0 < n)
    (g : Fin n → H → H) (x₀ xHat : H) (N : ℕ) :
    (∃ (idx : ℕ → Fin n) (x : ℕ → H), IsFirstOrderTranscriptFrom g x₀ idx x xHat N) ↔
      ∃ qs : List (Fin n × H),
        qs.length = N ∧ ValidFirstOrderQueries g x₀ qs ∧ xHat - x₀ ∈ queryListSpan g qs := by
  constructor
  · rintro ⟨idx, x, hsteps, hxHat⟩
    let qs : List (Fin n × H) := List.ofFn fun r : Fin N ↦ (idx r.1, x r.1)
    have hlen : qs.length = N := List.length_ofFn
    have hset_take : ∀ t ≤ N,
        {v : H | ∃ p ∈ qs.take t, g p.1 p.2 = v} =
          Set.range (fun r : Fin t ↦ g (idx r.1) (x r.1)) := by
      intro t ht
      ext v
      simp only [Set.mem_ofPred, Set.mem_range]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        obtain ⟨k, hk, rfl⟩ := hp
        rw [List.length_take, hlen, Nat.min_eq_left ht] at hk
        refine ⟨⟨k, hk⟩, ?_⟩
        simp [qs, List.getElem_take]
      · rintro ⟨r, rfl⟩
        have hrN : r.1 < qs.length := by rw [hlen]; exact lt_of_lt_of_le r.2 ht
        refine ⟨qs[r.1], ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          refine ⟨r.1, by rw [List.length_take, hlen, Nat.min_eq_left ht]; exact r.2, ?_⟩
          simp [List.getElem_take]
        · simp [qs]
    refine ⟨qs, hlen, fun t ↦ ?_, ?_⟩
    · have htN : t.1 < N := by simpa [hlen] using t.2
      have hqt : (qs[t.1]).2 = x t.1 := by simp [qs]
      rw [hqt, queryListSpan_def, hset_take t.1 htN.le]
      exact hsteps t.1 htN
    · rw [queryListSpan_def, ← List.take_length (l := qs), hlen, hset_take N le_rfl]
      exact hxHat
  · rintro ⟨qs, rfl, hval, hxHat⟩
    let idx : ℕ → Fin n := fun t ↦ if h : t < qs.length then (qs[t]).1 else ⟨0, hn⟩
    let x : ℕ → H := fun t ↦ if h : t < qs.length then (qs[t]).2 else x₀
    have hset_take : ∀ t ≤ qs.length,
        Set.range (fun r : Fin t ↦ g (idx r.1) (x r.1)) =
          {v : H | ∃ p ∈ qs.take t, g p.1 p.2 = v} := by
      intro t ht
      ext v
      simp only [Set.mem_range, Set.mem_ofPred]
      constructor
      · rintro ⟨r, rfl⟩
        have hr : r.1 < qs.length := lt_of_lt_of_le r.2 ht
        refine ⟨qs[r.1], ?_, by simp [idx, x, hr]⟩
        rw [List.mem_iff_getElem]
        exact ⟨r.1, by rw [List.length_take, Nat.min_eq_left ht]; exact r.2,
          by simp [List.getElem_take]⟩
      · rintro ⟨p, hp, rfl⟩
        rw [List.mem_iff_getElem] at hp
        obtain ⟨k, hk, rfl⟩ := hp
        rw [List.length_take, Nat.min_eq_left ht] at hk
        have hk' : k < qs.length := lt_of_lt_of_le hk ht
        exact ⟨⟨k, hk⟩, by simp [idx, x, hk', List.getElem_take]⟩
    refine ⟨idx, x, ⟨fun t ht ↦ ?_, ?_⟩⟩
    · simp only [x, ht, ↓reduceDIte, hset_take t ht.le, ← queryListSpan_def]
      exact hval ⟨t, ht⟩
    · rw [hset_take qs.length le_rfl, List.take_length, ← queryListSpan_def]
      exact hxHat

end FirstOrderTranscripts

end Papers.arxiv_2502_14648

end
