module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2510_16468.Adaptive
public import Papers.arxiv_2510_16468.AdaptiveSteps
public import Papers.arxiv_2510_16468.StronglyConvexSet

import Papers.arxiv_2510_16468.Geometry
import Papers.arxiv_2510_16468.Smoothness

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Descent Lemma and Linear Convergence Rates

Formalization of the adaptive one-step descent inequality, adaptive gradient-regime counters,
running parameter maxima, and repaired linear convergence corollaries on strongly convex sets
and under the Polyak–Łojasiewicz condition from Section 4 of A. A. Vyguzov and F. S. Stonyakin,
*Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`, compiled source
`FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- **Adaptive one-step descent inequality**:
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.descent_le`.
- **Adaptive regime counters and running parameter maxima**:
  `Papers.arxiv_2510_16468.adaptLargeGradCount` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2510_16468.adaptSmallGradCount` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2510_16468.L₀RunMax` (`_def`),
  `Papers.arxiv_2510_16468.L₁RunMax` (`_def`).
- **Repaired adaptive linear convergence rates**:
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet`,
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 4, Lemma 4 (`FW_L0,L1.tex`, lines 627–637):
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.descent_le` (stated in the source for `k ≥ 1`, and
  proved here for all `k : ℕ`).
- Section 4, Corollary 1 (`FW_L0,L1.tex`, lines 640–648):
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet`.
- Section 4, Corollary 2 (`FW_L0,L1.tex`, lines 651–660):
  `Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz`.
  In `FW_L0,L1.tex` (v5), Corollaries 1 and 2 use `max {1 / 2, ...}` contraction bases, while
  classifying iterations into `T` and `K` using the true smoothness parameters `(L₀, L₁)` and
  evaluating the rate in terms of the adaptive running maxima `(L₀RunMax, L₁RunMax)`. Since the
  adaptive step size at step `i` is governed by the accepted parameters `(L₀Out i, L₁Out i)`,
  splitting iterations by `L₀Out i ≤ L₁Out i * ‖gradient f (x i)‖` (`adaptLargeGradCount`)
  versus `L₁Out i * ‖gradient f (x i)‖ < L₀Out i` (`adaptSmallGradCount`) yields the valid
  linear convergence rates proved here.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Adaptive descent lemma and repaired linear convergence rates -/

section DescentAndRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Adaptive descent inequality**: along an adaptive `(L₀, L₁)`-Frank–Wolfe trajectory on a
convex set `Q` (`1 ≤ rho`, `0 < L₀₀`, `0 < L₁₀`), every iteration `k` satisfies
`f (x (k + 1)) - f (x k) ≤ (⟪gradient f (x k), s k - x k⟫_ℝ / 2) *
  adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k)`. -/
theorem IsAdaptL0L1FWTraj.descent_le {Q : Set E} {f : E → ℝ} {rho L₀₀ L₁₀ : ℝ}
    {x s : ℕ → E} {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hrho : 1 ≤ rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) (k : ℕ) :
    f (x (k + 1)) - f (x k) ≤
      (⟪gradient f (x k), s k - x k⟫_ℝ / 2) *
        adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k) := by
  have hxk := htraj.mem hQ hrho hL₀₀ hL₁₀ k
  have hb := htraj.nonneg_bounds_in_out hrho hL₀₀.le hL₁₀.le k
  have hlmo := htraj.isLMO k
  obtain ⟨t, _, hpass, _, hL₀eq, hL₁eq, _, _, _, hx_next⟩ := htraj.step_spec k
  rw [← hL₀eq, ← hL₁eq, adaptCheckPasses_iff] at hpass
  dsimp only at hpass
  set α := adaptStepSize f (L₀Out k) (L₁Out k) (x k) (s k)
  have hinner : ⟪gradient f (x k), s k - x k⟫_ℝ ≤ 0 := by
    rw [inner_sub_right]; linarith [hlmo (x k) hxk]
  have hα_nn := adaptStepSize_nonneg_of_inner_nonpos hb.2.2.1 hb.2.2.2 hinner
  have hm := adaptStepSize_mul_denom_le_neg_inner hb.2.2.1 hb.2.2.2 hinner
  have hmul := mul_le_mul_of_nonneg_left hm (div_nonneg hα_nn zero_le_two)
  rw [show (α / 2) * (α * ((L₀Out k + L₁Out k * ‖gradient f (x k)‖) *
      ‖s k - x k‖ ^ 2 * Real.exp 1)) =
      ((L₀Out k + L₁Out k * ‖gradient f (x k)‖) * Real.exp 1 / 2) * α ^ 2 *
        ‖s k - x k‖ ^ 2 by ring] at hmul
  rw [hx_next]; linarith

/-- Number of iterations `i ∈ Finset.range n` in the adaptive large-gradient regime
`L₀Out i ≤ L₁Out i * ‖gradient f (x i)‖`. -/
noncomputable def adaptLargeGradCount (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    ℕ := by
  classical exact ((Finset.range n).filter fun i ↦ L₀Out i ≤ L₁Out i * ‖gradient f (x i)‖).card

/-- Definitional unfolding of `adaptLargeGradCount`. -/
theorem adaptLargeGradCount_def (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    adaptLargeGradCount f x L₀Out L₁Out n = by
      classical
        exact ((Finset.range n).filter fun i ↦ L₀Out i ≤ L₁Out i * ‖gradient f (x i)‖).card := by
  rfl

/-- Zero-step value of `adaptLargeGradCount`. -/
@[simp, grind =]
theorem adaptLargeGradCount_zero (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) :
    adaptLargeGradCount f x L₀Out L₁Out 0 = 0 := by
  classical simp [adaptLargeGradCount]

/-- Successor step formula for `adaptLargeGradCount`. -/
theorem adaptLargeGradCount_succ (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    adaptLargeGradCount f x L₀Out L₁Out (n + 1) = adaptLargeGradCount f x L₀Out L₁Out n +
      if L₀Out n ≤ L₁Out n * ‖gradient f (x n)‖ then 1 else 0 := by
  classical
  simp only [adaptLargeGradCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Number of iterations `i ∈ Finset.range n` in the adaptive small-gradient regime
`L₁Out i * ‖gradient f (x i)‖ < L₀Out i`. -/
noncomputable def adaptSmallGradCount (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    ℕ := by
  classical exact ((Finset.range n).filter fun i ↦ L₁Out i * ‖gradient f (x i)‖ < L₀Out i).card

/-- Definitional unfolding of `adaptSmallGradCount`. -/
theorem adaptSmallGradCount_def (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    adaptSmallGradCount f x L₀Out L₁Out n = by
      classical
        exact ((Finset.range n).filter fun i ↦ L₁Out i * ‖gradient f (x i)‖ < L₀Out i).card := by
  rfl

/-- Zero-step value of `adaptSmallGradCount`. -/
@[simp, grind =]
theorem adaptSmallGradCount_zero (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) :
    adaptSmallGradCount f x L₀Out L₁Out 0 = 0 := by
  classical simp [adaptSmallGradCount]

/-- Successor step formula for `adaptSmallGradCount`. -/
theorem adaptSmallGradCount_succ (f : E → ℝ) (x : ℕ → E) (L₀Out L₁Out : ℕ → ℝ) (n : ℕ) :
    adaptSmallGradCount f x L₀Out L₁Out (n + 1) = adaptSmallGradCount f x L₀Out L₁Out n +
      if L₁Out n * ‖gradient f (x n)‖ < L₀Out n then 1 else 0 := by
  classical
  simp only [adaptSmallGradCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- Running maximum of `L₀Out` over `Finset.range n` (or `L₀Out 0` at `n = 0`). -/
noncomputable def L₀RunMax (L₀Out : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then L₀Out 0 else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) L₀Out

/-- Definitional unfolding of `L₀RunMax`. -/
@[grind =]
theorem L₀RunMax_def (L₀Out : ℕ → ℝ) (n : ℕ) :
    L₀RunMax L₀Out n = if hn : n = 0 then L₀Out 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) L₀Out := by rfl

/-- Running maximum of `L₁Out` over `Finset.range n` (or `L₁Out 0` at `n = 0`). -/
noncomputable def L₁RunMax (L₁Out : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then L₁Out 0 else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) L₁Out

/-- Definitional unfolding of `L₁RunMax`. -/
@[grind =]
theorem L₁RunMax_def (L₁Out : ℕ → ℝ) (n : ℕ) :
    L₁RunMax L₁Out n = if hn : n = 0 then L₁Out 0
      else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) L₁Out := by rfl

private theorem le_runMax {u : ℕ → ℝ} {i n : ℕ} (hi : i < n) :
    u i ≤ if hn : n = 0 then u 0 else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) u := by
  split_ifs <;> [exact absurd ‹_› (by omega); exact Finset.le_sup' u (Finset.mem_range.2 hi)]

private theorem pos_runMax {u : ℕ → ℝ} (hpos : ∀ i, 0 < u i) (n : ℕ) :
    0 < if hn : n = 0 then u 0 else (Finset.range n).sup' (Finset.nonempty_range_iff.2 hn) u := by
  split_ifs with hn <;> [exact hpos 0;
    exact (hpos 0).trans_le (Finset.le_sup' u (Finset.mem_range.2 (Nat.pos_of_ne_zero hn)))]

private theorem adapt_nonunit_drop_le {f : E → ℝ} {L₀ L₁ : ℝ} {x xNext s : E}
    (hdesc : f xNext - f x ≤ (⟪gradient f x, s - x⟫_ℝ / 2) * adaptStepSize f L₀ L₁ x s)
    (hα_lt : adaptStepSize f L₀ L₁ x s < 1) :
    (-⟪gradient f x, s - x⟫_ℝ) ^ 2 /
        (2 * Real.exp 1 * (L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2) ≤ f x - f xNext := by
  rw [adaptStepSize_eq_of_lt_one hα_lt] at hdesc
  have heq : (⟪gradient f x, s - x⟫_ℝ / 2) *
      (-⟪gradient f x, s - x⟫_ℝ / ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1)) =
      -((-⟪gradient f x, s - x⟫_ℝ) ^ 2 /
        (2 * Real.exp 1 * (L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2)) := by
    rw [show 2 * Real.exp 1 * (L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 =
      2 * ((L₀ + L₁ * ‖gradient f x‖) * ‖s - x‖ ^ 2 * Real.exp 1) by ring,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    simp only [mul_inv]; ring
  linarith

private theorem adapt_unit_half_le {f : E → ℝ} {L₀ L₁ : ℝ} {x xNext s xStar : E}
    {r₁ r₀ : ℝ} (hfx_nn : 0 ≤ f x - f xStar) (hgap : f x - f xStar ≤ -⟪gradient f x, s - x⟫_ℝ)
    (hdesc : f xNext - f x ≤ (⟪gradient f x, s - x⟫_ℝ / 2) * adaptStepSize f L₀ L₁ x s)
    (hα1 : adaptStepSize f L₀ L₁ x s = 1) :
    (L₀ ≤ L₁ * ‖gradient f x‖ → f xNext - f xStar ≤ max (1 / 2) r₁ * (f x - f xStar)) ∧
    (L₁ * ‖gradient f x‖ < L₀ → f xNext - f xStar ≤ max (1 / 2) r₀ * (f x - f xStar)) := by
  rw [hα1, mul_one] at hdesc
  have hh : f xNext - f xStar ≤ (1 / 2) * (f x - f xStar) := by linarith
  exact ⟨fun _ ↦ hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx_nn),
    fun _ ↦ hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx_nn)⟩

private theorem adapt_max_step_le {α : Type*} {f : α → ℝ} {x xNext xStar : α} {r r' : ℝ}
    (hfx_nn : 0 ≤ f x - f xStar) (hdrop : r' * (f x - f xStar) ≤ f x - f xNext)
    (hr : r ≤ r') : f xNext - f xStar ≤ max (1 / 2) (1 - r) * (f x - f xStar) :=
  (by nlinarith [mul_le_mul_of_nonneg_right hr hfx_nn] :
    f xNext - f xStar ≤ (1 - r) * (f x - f xStar)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hfx_nn)

private theorem linear_rate_induction {f : E → ℝ} {x : ℕ → E} {L₀Out L₁Out : ℕ → ℝ}
    {xStar : E} {r₁ r₀ : ℝ} (hr₁ : 0 ≤ r₁) (hr₀ : 0 ≤ r₀) (n : ℕ)
    (hstep : ∀ i < n,
      (L₀Out i ≤ L₁Out i * ‖gradient f (x i)‖ →
        f (x (i + 1)) - f xStar ≤ r₁ * (f (x i) - f xStar)) ∧
      (L₁Out i * ‖gradient f (x i)‖ < L₀Out i →
        f (x (i + 1)) - f xStar ≤ r₀ * (f (x i) - f xStar))) :
    ∀ m ≤ n, f (x m) - f xStar ≤
      (f (x 0) - f xStar) * r₁ ^ adaptLargeGradCount f x L₀Out L₁Out m *
        r₀ ^ adaptSmallGradCount f x L₀Out L₁Out m := by
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hm)
    rw [adaptLargeGradCount_succ, adaptSmallGradCount_succ]
    by_cases hc : L₀Out k ≤ L₁Out k * ‖gradient f (x k)‖
    · simp only [hc, ↓reduceIte, not_lt.2 hc, add_zero, pow_succ]
      exact (((hstep k hm).1 hc).trans (mul_le_mul_of_nonneg_left ihk hr₁)).trans_eq (by ring)
    · have hlt := lt_of_not_ge hc
      simp only [hc, ↓reduceIte, hlt, add_zero, pow_succ]
      exact (((hstep k hm).2 hlt).trans (mul_le_mul_of_nonneg_left ihk hr₀)).trans_eq (by ring)

section RateTheorems

variable {Q : Set E} {f : E → ℝ} {rho L₀₀ L₁₀ : ℝ} {x s : ℕ → E}
  {L₀In L₁In L₀Out L₁Out : ℕ → ℝ} {nChecks : ℕ → ℕ} {togIn : ℕ → Bool}

/-- **Repaired adaptive linear convergence rate on strongly convex sets**:
under `Convex ℝ Q`, `IsStronglyConvexSet Q lam`, `ConvexOn ℝ Q f`, `xStar ∈ Q`,
`IsMinOn f Q xStar`, `0 < c`, `∀ i < n, c ≤ ‖gradient f (x i)‖`, `1 < rho`, `0 < L₀₀`, and
`0 < L₁₀`, using `max (1 / 2) ...` and the adaptive regime counts `adaptLargeGradCount` /
`adaptSmallGradCount` with running maximums `L₀RunMax` / `L₁RunMax`. -/
theorem IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet {lam c : ℝ} {xStar : E} {n : ℕ}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hQ_sc : IsStronglyConvexSet Q lam)
    (hf_conv : ConvexOn ℝ Q f) (hf_diff : ∀ i < n, DifferentiableAt ℝ f (x i))
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hc : 0 < c) (hgrad_lb : ∀ i < n, c ≤ ‖gradient f (x i)‖)
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) :
    f (x n) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁RunMax L₁Out n))) ^
          adaptLargeGradCount f x L₀Out L₁Out n *
        (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀RunMax L₀Out n))) ^
          adaptSmallGradCount f x L₀Out L₁Out n := by
  set M₁ := L₁RunMax L₁Out n; set M₀ := L₀RunMax L₀Out n
  have hM₁ : 0 < M₁ := pos_runMax (htraj.pos_L₁Out hrho hL₀₀ hL₁₀) n
  have hM₀ : 0 < M₀ := pos_runMax (htraj.pos_L₀Out hrho hL₀₀ hL₁₀) n
  refine linear_rate_induction (le_trans (by norm_num) (le_max_left _ _))
    (le_trans (by norm_num) (le_max_left _ _)) n (fun i hi ↦ ?_) n le_rfl
  have hxi := htraj.mem hQ hrho.le hL₀₀ hL₁₀ i
  have hsi := htraj.s_mem i; have hlmo := htraj.isLMO i
  have hb := htraj.pos_bounds_in_out hrho hL₀₀ hL₁₀ i
  have hL₀_pos := hb.2.2.1; have hL₁_pos := hb.2.2.2
  have hL₀_le : L₀Out i ≤ M₀ := le_runMax hi; have hL₁_le : L₁Out i ≤ M₁ := le_runMax hi
  have hchain := frankWolfeGapGrad_chain_of_isMinOn hf_conv (hf_diff i hi) hxi hxStar hmin
    (bddAbove_frankWolfeGapGrad_of_isLMO hlmo)
  rw [frankWolfeGapGrad_eq_neg_inner_of_isLMO hsi hlmo] at hchain
  have hgap := hchain.2.1.trans hchain.2.2; have hfx_nn := hchain.1
  have hdesc := htraj.descent_le hQ hrho.le hL₀₀ hL₁₀ i
  obtain ⟨_, _, _, _, _, _, _, _, _, hx_next⟩ := htraj.step_spec i
  rcases (adaptStepSize_le_one f (L₀Out i) (L₁Out i) (x i) (s i)).eq_or_lt with hα1 | hα_lt
  · exact adapt_unit_half_le hfx_nn hgap hdesc hα1
  · by_cases hsx : s i = x i
    · have hfx0 : f (x i) - f xStar = 0 := by
        rw [hsx, sub_self, inner_zero_right, neg_zero] at hgap; linarith
      have hx1 : x (i + 1) = x i := by rw [hx_next, hsx, sub_self, smul_zero, add_zero]
      simp only [hx1, hfx0, mul_zero]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · set a := L₀Out i + L₁Out i * ‖gradient f (x i)‖; have ha_pos : 0 < a := by positivity
      have hg_pos := hc.trans_le (hgrad_lb i hi); have hlam := hQ_sc.pos
      have hdrop2 : lam * ‖gradient f (x i)‖ / (Real.exp 1 * a) * (f (x i) - f xStar) ≤
          f (x i) - f (x (i + 1)) := by
        have hdrop := adapt_nonunit_drop_le hdesc hα_lt
        have h2 := div_le_div_of_nonneg_right (hQ_sc.scaling_ineq hsi hlmo hxi hsx)
          (by positivity [Real.exp_pos 1] : 0 ≤ 2 * Real.exp 1 * a)
        rw [show ((-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 / ‖s i - x i‖ ^ 2) /
              (2 * Real.exp 1 * a) =
            (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 /
              (2 * Real.exp 1 * a * ‖s i - x i‖ ^ 2) by field_simp,
          show (2 * lam * ‖gradient f (x i)‖ * (-⟪gradient f (x i), s i - x i⟫_ℝ)) /
              (2 * Real.exp 1 * a) =
            lam * ‖gradient f (x i)‖ / (Real.exp 1 * a) *
              (-⟪gradient f (x i), s i - x i⟫_ℝ) by
            field_simp [Real.exp_ne_zero 1, ha_pos.ne']] at h2
        linarith [mul_le_mul_of_nonneg_left hgap (by positivity [Real.exp_pos 1] :
          0 ≤ lam * ‖gradient f (x i)‖ / (Real.exp 1 * a))]
      refine ⟨fun _ ↦ adapt_max_step_le hfx_nn hdrop2 ?_,
        fun _ ↦ adapt_max_step_le hfx_nn hdrop2 ?_⟩
      · have ha_le : a ≤ 2 * M₁ * ‖gradient f (x i)‖ := by
          have := mul_le_mul_of_nonneg_right hL₁_le hg_pos.le; simp only [a]; linarith
        rw [div_le_div_iff₀ (by positivity [Real.exp_pos 1]) (by positivity [Real.exp_pos 1])]
        exact (by gcongr : lam * (Real.exp 1 * a) ≤
          lam * (Real.exp 1 * (2 * M₁ * ‖gradient f (x i)‖))).trans_eq (by ring)
      · have ha_le : a ≤ 2 * M₀ := by simp only [a]; linarith
        rw [div_le_div_iff₀ (by positivity [Real.exp_pos 1]) (by positivity [Real.exp_pos 1])]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_lb i hi) hlam.le)
          (mul_le_mul_of_nonneg_left ha_le (Real.exp_pos 1).le) (by positivity [Real.exp_pos 1])
          (by positivity)).trans_eq (by ring)

/-- **Repaired adaptive linear convergence rate under Polyak–Łojasiewicz and interior ball**:
under `Convex ℝ Q`, `Bornology.IsBounded Q`, `0 < r`, `Metric.ball xStar r ⊆ Q`, `ConvexOn ℝ Q f`,
`TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f)`, `1 < rho`, `0 < L₀₀`, and `0 < L₁₀`,
using `max (1 / 2) ...` and the adaptive regime counts `adaptLargeGradCount` /
`adaptSmallGradCount` with running maximums `L₀RunMax` / `L₁RunMax`. -/
theorem IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz {r μ : ℝ} {xStar : E} {n : ℕ}
    (htraj : IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn)
    (hQ : Convex ℝ Q) (hQ_bdd : Bornology.IsBounded Q)
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q)
    (hf_conv : ConvexOn ℝ Q f) (hf_diff : ∀ i < n, DifferentiableAt ℝ f (x i))
    (hpl : TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f))
    (hrho : 1 < rho) (hL₀₀ : 0 < L₀₀) (hL₁₀ : 0 < L₁₀) :
    f (x n) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁RunMax L₁Out n * Metric.diam Q ^ 2))) ^
          adaptLargeGradCount f x L₀Out L₁Out n *
        (max (1 / 2)
          (1 - r ^ 2 * μ / (2 * Real.exp 1 * L₀RunMax L₀Out n * Metric.diam Q ^ 2))) ^
          adaptSmallGradCount f x L₀Out L₁Out n := by
  set M₁ := L₁RunMax L₁Out n; set M₀ := L₀RunMax L₀Out n; set D := Metric.diam Q
  have hM₁ : 0 < M₁ := pos_runMax (htraj.pos_L₁Out hrho hL₀₀ hL₁₀) n
  have hM₀ : 0 < M₀ := pos_runMax (htraj.pos_L₀Out hrho hL₀₀ hL₁₀) n
  refine linear_rate_induction (le_trans (by norm_num) (le_max_left _ _))
    (le_trans (by norm_num) (le_max_left _ _)) n (fun i hi ↦ ?_) n le_rfl
  have hxi := htraj.mem hQ hrho.le hL₀₀ hL₁₀ i
  have hsi := htraj.s_mem i; have hlmo := htraj.isLMO i
  have hb := htraj.pos_bounds_in_out hrho hL₀₀ hL₁₀ i
  have hL₀_pos := hb.2.2.1; have hL₁_pos := hb.2.2.2
  have hL₀_le : L₀Out i ≤ M₀ := le_runMax hi; have hL₁_le : L₁Out i ≤ M₁ := le_runMax hi
  have hfx_nn := hpl.sub_nonneg (x i)
  have hgap : f (x i) - f xStar ≤ -⟪gradient f (x i), s i - x i⟫_ℝ :=
    (frankWolfeGapGrad_eq_neg_inner_of_isLMO hsi hlmo) ▸ frankWolfeGapGrad_ge_sub hf_conv
      (hf_diff i hi) hxi (hball (Metric.mem_ball_self hr))
      (bddAbove_frankWolfeGapGrad_of_isLMO hlmo)
  have hscale := mul_norm_gradient_le_neg_inner_of_ball_subset hr hball hf_conv (hf_diff i hi) hxi
    (hpl.le_apply (x i)) hsi hlmo
  have hdesc := htraj.descent_le hQ hrho.le hL₀₀ hL₁₀ i
  obtain ⟨_, _, _, _, _, _, _, _, _, hx_next⟩ := htraj.step_spec i
  rcases (adaptStepSize_le_one f (L₀Out i) (L₁Out i) (x i) (s i)).eq_or_lt with hα1 | hα_lt
  · exact adapt_unit_half_le hfx_nn hgap hdesc hα1
  · by_cases hsx : s i = x i
    · have hg0 : gradient f (x i) = 0 := by
        rw [hsx, sub_self, inner_zero_right, neg_zero] at hscale
        exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hscale hr) (norm_nonneg _))
      have hx1 : x (i + 1) = x i := by rw [hx_next, hsx, sub_self, smul_zero, add_zero]
      simp only [hx1, hpl.apply_eq_of_eq_zero hg0, sub_self, mul_zero]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · have hd_pos : 0 < ‖s i - x i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hsx))
      have hd_le_D : ‖s i - x i‖ ≤ D := by
        rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hQ_bdd hsi hxi
      have hD_pos : 0 < D := lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hsx)) hd_le_D
      set a := L₀Out i + L₁Out i * ‖gradient f (x i)‖; have ha_pos : 0 < a := by positivity
      have hdrop : (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * D ^ 2) ≤
          f (x i) - f (x (i + 1)) := (div_le_div_of_nonneg_left (sq_nonneg _)
        (by positivity [Real.exp_pos 1]) (by gcongr)).trans (adapt_nonunit_drop_le hdesc hα_lt)
      refine ⟨fun hlarge ↦ adapt_max_step_le hfx_nn ?_ le_rfl,
        fun _ ↦ adapt_max_step_le hfx_nn ?_ le_rfl⟩
      · have hg_pos : 0 < ‖gradient f (x i)‖ := by
          by_contra hle; have := le_antisymm (not_lt.1 hle) (norm_nonneg _)
          rw [this, mul_zero] at hlarge; linarith
        have ha_le : a ≤ 2 * M₁ * ‖gradient f (x i)‖ := by
          have := mul_le_mul_of_nonneg_right hL₁_le hg_pos.le; simp only [a]; linarith
        have hnum : r * ‖gradient f (x i)‖ * (f (x i) - f xStar) ≤
            (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul hscale hgap hfx_nn (hfx_nn.trans hgap)
        have h1 : (r * ‖gradient f (x i)‖ * (f (x i) - f xStar)) /
            (2 * Real.exp 1 * (2 * M₁ * ‖gradient f (x i)‖) * D ^ 2) ≤
            (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * D ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity [Real.exp_pos 1]) (by gcongr)
        rw [show (r * ‖gradient f (x i)‖ * (f (x i) - f xStar)) /
            (2 * Real.exp 1 * (2 * M₁ * ‖gradient f (x i)‖) * D ^ 2) =
            r / (4 * Real.exp 1 * M₁ * D ^ 2) * (f (x i) - f xStar) by
          field_simp [hg_pos.ne', Real.exp_ne_zero 1, hM₁.ne', hD_pos.ne']; ring] at h1
        linarith
      · have ha_le : a ≤ 2 * M₀ := by simp only [a]; linarith
        have hnum : 2 * r ^ 2 * μ * (f (x i) - f xStar) ≤
            (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) hscale 2
          nlinarith [hpl.two_mul_sub_le_norm_sq (x i), sq_nonneg r]
        have hμ := hpl.pos
        have h1 : (2 * r ^ 2 * μ * (f (x i) - f xStar)) / (2 * Real.exp 1 * (2 * M₀) * D ^ 2) ≤
            (-⟪gradient f (x i), s i - x i⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * D ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity [Real.exp_pos 1]) (by gcongr)
        rw [show (2 * r ^ 2 * μ * (f (x i) - f xStar)) / (2 * Real.exp 1 * (2 * M₀) * D ^ 2) =
            r ^ 2 * μ / (2 * Real.exp 1 * M₀ * D ^ 2) * (f (x i) - f xStar) by
          field_simp [Real.exp_ne_zero 1, hM₀.ne', hD_pos.ne']] at h1
        linarith

end RateTheorems

end DescentAndRates

end Papers.arxiv_2510_16468

end
