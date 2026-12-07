module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.ClosedLoopStability

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds

/-!
# Solvability Equivalence Between Exploratory and Non-Exploratory LQ Problems (Proposition 2)

This module formalizes Section V-B (Proposition 2, `document.tex`, lines 735–753) of
`arXiv:2506.13207v2` under standard Lean axioms, establishing the global-over-`x : ℝ` solvability
equivalence between the entropy-regularized exploratory LQ problem and the non-exploratory LQ
problem under Knightian volatility uncertainty:

1. **Proposition 2 statements (`IsProp2StatementA`, `IsProp2StatementB`)**:
   Exact quadratic value-function, control-optimality, and global admissibility formulations of
   statements `(a)` and `(b)`.
2. **Quadratic-residual vanishing lemma (`eq_zero_of_quad_residual_lowerExp`)**:
   Proves that if a closed-loop affine $G$-SDE policy attains the quadratic candidate value
   `quadValue α₂ α₁ k₀ x` across all initial states `x : ℝ` under discount dominance, then the HJB
   quadratic residual vanishes identically (`q₂ = 0`, `q₁ = 0`, `q₀ = 0`).
3. **Full Proposition 2 equivalence (`isProp2StatementA_iff_root_and_dom`,
   `isProp2StatementB_iff_root_and_dom`, `proposition2_equivalence`,
   `proposition2_solvability_iff_root`, `proposition2_of_pos_def`)**:
   Proves `(a) ↔ (b)` unconditionally across all `(A, F, C, D, M, I, K, P, Q, σLow, σHigh, ρ,
   lam)` (`0 ≤ σLow ≤ σHigh`, `0 < ρ`, `0 < K`, `0 < lam`) without additional positive-definiteness
   assumptions, and recovers unique solvability under `I ^ 2 / K < M` and
   `2 * A + C ^ 2 * σHigh ^ 2 < ρ`.

## Source correspondence

Formalizes Section V-B (Proposition 2, `document.tex`, lines 735–753 and 755–773) of
`document.tex` (`arXiv:2506.13207v2`).

## Formalization Notes

* Fixed-`x` Proposition 2 `(b) → (a)` fails at `x = 0` on the concrete counterexample in
  `GronwallStability.lean` (`lemma1_fixed_x_counterexample`); Proposition 2 holds globally over
  `∀ x : ℝ` (`proposition2_equivalence`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Proposition 2 statements and quadratic-residual vanishing helper -/

section Proposition2Statements

private lemma sigmaFinite_nnvolume_ee : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

/-- Statement (a) of Proposition 2 (`document.tex`, lines 738–746): `α₂ < 0` and for every initial
state `x : ℝ`, `optimalExploratoryControl` is admissible in `𝒜(x)`, attains `quadValue α₂ α₁ k₀Expl
x` with `k₀Expl = α₀ + (lam / (2 * ρ)) * (log (2 * π * e * lam / lqConcaveCurv K D σHigh α₂) - 1)`,
and realizes `exploratoryLQValue ... x = quadValue α₂ α₁ k₀Expl x`. -/
def IsProp2StatementA (A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ : ℝ) : Prop :=
  α₂ < 0 ∧
    ∀ x : ℝ,
      let k₀Expl := α₀ + (lam / (2 * ρ)) *
        (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
      let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
      IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θopt ∧
        exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θopt =
          quadValue α₂ α₁ k₀Expl x ∧
        exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
          quadValue α₂ α₁ k₀Expl x

/-- Definitional unfolding of `IsProp2StatementA`. -/
theorem isProp2StatementA_def (A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ : ℝ) :
    IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ =
      (α₂ < 0 ∧
        ∀ x : ℝ,
          let k₀Expl := α₀ + (lam / (2 * ρ)) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
          let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
          IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θopt ∧
            exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θopt =
              quadValue α₂ α₁ k₀Expl x ∧
            exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
              quadValue α₂ α₁ k₀Expl x) := by rfl

/-- Equivalence unfolding of `IsProp2StatementA`. -/
@[simp, grind =]
theorem isProp2StatementA_iff {A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ : ℝ} :
    IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ ↔
      α₂ < 0 ∧
        ∀ x : ℝ,
          let k₀Expl := α₀ + (lam / (2 * ρ)) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
          let θopt := optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
          IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θopt ∧
            exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θopt =
              quadValue α₂ α₁ k₀Expl x ∧
            exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
              quadValue α₂ α₁ k₀Expl x := by rfl

/-- Statement (b) of Proposition 2 (`document.tex`, lines 748–751): `α₂ < 0` and for every initial
state `x : ℝ`, `optimalNonExploratoryControl` is admissible in `𝒜^{ne}(x)`, attains
`quadValue α₂ α₁ α₀ x`, and realizes `nonExploratoryLQValue ... x = quadValue α₂ α₁ α₀ x`. -/
def IsProp2StatementB (A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ : ℝ) : Prop :=
  α₂ < 0 ∧
    ∀ x : ℝ,
      let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
      IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x uopt ∧
        nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x uopt =
          quadValue α₂ α₁ α₀ x ∧
        nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
          quadValue α₂ α₁ α₀ x

/-- Definitional unfolding of `IsProp2StatementB`. -/
theorem isProp2StatementB_def (A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ : ℝ) :
    IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ =
      (α₂ < 0 ∧
        ∀ x : ℝ,
          let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
          IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x uopt ∧
            nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x uopt =
              quadValue α₂ α₁ α₀ x ∧
            nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
              quadValue α₂ α₁ α₀ x) := by rfl

/-- Equivalence unfolding of `IsProp2StatementB`. -/
@[simp, grind =]
theorem isProp2StatementB_iff {A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ : ℝ} :
    IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ ↔
      α₂ < 0 ∧
        ∀ x : ℝ,
          let uopt := optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
          IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x uopt ∧
            nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x uopt =
              quadValue α₂ α₁ α₀ x ∧
            nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
              quadValue α₂ α₁ α₀ x := by rfl

private lemma lqPotentialPeak_quadValue_of_neg_ee (A F C D M I K P Q σLow σHigh : ℝ) {k₂ : ℝ}
    (hk₂ : k₂ < 0) (k₁ k₀ x : ℝ) :
    lqPotentialPeak A F C D M I K P Q σLow σHigh (deriv (quadValue k₂ k₁ k₀) x)
        (deriv (deriv (quadValue k₂ k₁ k₀)) x) x =
      (1 / 2 : ℝ) *
          ((k₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh k₂ +
            (C ^ 2 * σHigh ^ 2 + 2 * A) * k₂ - M) * x ^ 2 +
        ((k₂ * (F + C * D * σHigh ^ 2) - I) * (F * k₁ - Q) / lqConcaveCurv K D σHigh k₂ +
          A * k₁ - P) * x +
        (k₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh k₂) := by
  rw [deriv_quadValue, deriv_deriv_quadValue, lqPotentialPeak_def,
    lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hk₂.le,
    gLowerGen_of_neg σLow σHigh hk₂]
  have hdiv : ∀ a S : ℝ, a / (2 * S) = (1 / 2 : ℝ) * (a / S) := fun a S ↦ by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  rw [hdiv _ (lqConcaveCurv K D σHigh k₂)]; ring

private lemma not_forall_nonneg_quad_of_neg {a b c : ℝ} (ha : a < 0) :
    ¬ ∀ x : ℝ, 0 ≤ a * x ^ 2 + b * x + c := by
  intro h
  let x : ℝ := max 1 ((|b| + |c| + 1) / (-a))
  have hx1 : 1 ≤ x := le_max_left 1 _
  have hx2 : (|b| + |c| + 1) / (-a) ≤ x := le_max_right _ _
  have hmul : |b| + |c| + 1 ≤ -a * x := by
    have ha_pos : 0 < -a := neg_pos.mpr ha
    exact (div_le_iff₀' ha_pos).mp hx2
  have hx_sq : x ≤ x ^ 2 := by nlinarith
  have hax2 : (|b| + |c| + 1) * x ≤ -a * x ^ 2 := by
    have hx_nn : 0 ≤ x := by linarith
    have h1 := mul_le_mul_of_nonneg_right hmul hx_nn
    have h2 : (-a) * x * x = -a * x ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hx_sq (neg_pos.mpr ha).le]
  have hbx : b * x ≤ |b| * x := by
    have hx_nn : 0 ≤ x := by linarith
    exact mul_le_mul_of_nonneg_right (le_abs_self b) hx_nn
  have hcx : c ≤ |c| * x := by
    calc c ≤ |c| := le_abs_self c
      _ = |c| * 1 := (mul_one _).symm
      _ ≤ |c| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg c)
  have hval := h x
  nlinarith

private lemma abs_discQuad_poly_le {ρ α₂ α₁ k₀ A₁ A₂ B₁ B₂ C₁ σHigh y t : ℝ}
    (hσ : t ^ 2 ≤ σHigh ^ 2) :
    |-ρ * ((1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + k₀) + (α₂ * y + α₁) * (A₁ * y + A₂) +
        (1 / 2 : ℝ) * α₂ * (((B₁ * y + B₂) ^ 2 + C₁) * t ^ 2)| ≤
      (|-ρ * ((1 / 2 : ℝ) * α₂) + α₂ * A₁| + |-(ρ * α₁) + α₂ * A₂ + α₁ * A₁| / 2 +
          |α₂| * σHigh ^ 2 * B₁ ^ 2) * y ^ 2 +
        (|-(ρ * α₁) + α₂ * A₂ + α₁ * A₁| / 2 + |-ρ * k₀ + α₁ * A₂| +
          |α₂| * σHigh ^ 2 * (B₂ ^ 2 + |C₁| / 2)) := by
  have hy : |y| ≤ (y ^ 2 + 1) / 2 := by
    have h0 : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have hsq : (|y| - 1) ^ 2 = y ^ 2 - 2 * |y| + 1 := by
      calc (|y| - 1) ^ 2 = |y| ^ 2 - 2 * |y| + 1 := by ring
        _ = y ^ 2 - 2 * |y| + 1 := by rw [sq_abs]
    linarith
  let c₂ : ℝ := -ρ * ((1 / 2 : ℝ) * α₂) + α₂ * A₁
  let c₁ : ℝ := -(ρ * α₁) + α₂ * A₂ + α₁ * A₁
  let c₀ : ℝ := -ρ * k₀ + α₁ * A₂
  have hsplit : -ρ * ((1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + k₀) + (α₂ * y + α₁) * (A₁ * y + A₂) +
      (1 / 2 : ℝ) * α₂ * (((B₁ * y + B₂) ^ 2 + C₁) * t ^ 2) =
      (c₂ * y ^ 2 + c₁ * y + c₀) +
        (1 / 2 : ℝ) * α₂ * (((B₁ * y + B₂) ^ 2 + C₁) * t ^ 2) := by
    dsimp only [c₂, c₁, c₀]; ring
  have h1 : |c₂ * y ^ 2 + c₁ * y + c₀| ≤
      (|c₂| + |c₁| / 2) * y ^ 2 + (|c₁| / 2 + |c₀|) := by
    calc |c₂ * y ^ 2 + c₁ * y + c₀|
        ≤ |c₂ * y ^ 2 + c₁ * y| + |c₀| := abs_add_le _ _
      _ ≤ |c₂ * y ^ 2| + |c₁ * y| + |c₀| := by gcongr; exact abs_add_le _ _
      _ = |c₂| * y ^ 2 + |c₁| * |y| + |c₀| := by rw [abs_mul, abs_mul, abs_sq]
      _ ≤ |c₂| * y ^ 2 + |c₁| * ((y ^ 2 + 1) / 2) + |c₀| := by gcongr
      _ = (|c₂| + |c₁| / 2) * y ^ 2 + (|c₁| / 2 + |c₀|) := by ring
  have ht2 : |t ^ 2| ≤ σHigh ^ 2 := by rwa [abs_of_nonneg (sq_nonneg t)]
  have hB : |(B₁ * y + B₂) ^ 2 + C₁| ≤ 2 * B₁ ^ 2 * y ^ 2 + (2 * B₂ ^ 2 + |C₁|) := by
    have hsq : (B₁ * y + B₂) ^ 2 ≤ 2 * B₁ ^ 2 * y ^ 2 + 2 * B₂ ^ 2 := by
      nlinarith [sq_nonneg (B₁ * y - B₂)]
    calc |(B₁ * y + B₂) ^ 2 + C₁|
        ≤ |(B₁ * y + B₂) ^ 2| + |C₁| := abs_add_le _ _
      _ = (B₁ * y + B₂) ^ 2 + |C₁| := by rw [abs_of_nonneg (sq_nonneg _)]
      _ ≤ 2 * B₁ ^ 2 * y ^ 2 + 2 * B₂ ^ 2 + |C₁| := by linarith
      _ = 2 * B₁ ^ 2 * y ^ 2 + (2 * B₂ ^ 2 + |C₁|) := by ring
  have h2 : |(1 / 2 : ℝ) * α₂ * (((B₁ * y + B₂) ^ 2 + C₁) * t ^ 2)| ≤
      |α₂| * σHigh ^ 2 * B₁ ^ 2 * y ^ 2 + |α₂| * σHigh ^ 2 * (B₂ ^ 2 + |C₁| / 2) := by
    calc |(1 / 2 : ℝ) * α₂ * (((B₁ * y + B₂) ^ 2 + C₁) * t ^ 2)|
        = (1 / 2 : ℝ) * |α₂| * (|(B₁ * y + B₂) ^ 2 + C₁| * |t ^ 2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * |α₂| * ((2 * B₁ ^ 2 * y ^ 2 + (2 * B₂ ^ 2 + |C₁|)) * σHigh ^ 2) := by
          gcongr
      _ = |α₂| * σHigh ^ 2 * B₁ ^ 2 * y ^ 2 + |α₂| * σHigh ^ 2 * (B₂ ^ 2 + |C₁| / 2) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith [h1, h2])

private lemma eq_zero_of_quad_residual_lowerExp
    {σLow σHigh ρ α₂ α₁ k₀ A₁ A₂ B₁ B₂ C₁ q₂ q₁ q₀ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hα₂ : α₂ < 0)
    (hdom : 2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ)
    {σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    (hσ_sq : ∀ s y ω, (σCtrl s y ω) ^ 2 = (B₁ * y + B₂) ^ 2 + C₁)
    {X R : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hX_sol : ∀ x ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σCtrl (X x ϑ))
    (hR_int : ∀ x ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2)
        (nnvolume.prod stdWienerInfinitePi))
    (hR_si : ∀ x, IsScenarioIntegrable σLow σHigh
      (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume))
    (hR_pt : ∀ x ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      ∀ p : ℝ≥0 × SingleWienerSpace,
        discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2 +
            Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2 =
          Real.exp (-ρ * (p.1 : ℝ)) *
            ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀ +
              (1 / 2 : ℝ) * (-α₂) * (σCtrl p.1 (X x ϑ p.1 p.2) p.2) ^ 2 *
                (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)))
    (hval : ∀ x, gLowerExp σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) =
      quadValue α₂ α₁ k₀ x) :
    q₂ = 0 ∧ q₁ = 0 ∧ q₀ = 0 := by
  have := sigmaFinite_nnvolume_ee
  have hA₁ : A₁ < ρ := by
    have hB : 0 ≤ σHigh ^ 2 * B₁ ^ 2 := mul_nonneg (sq_nonneg σHigh) (sq_nonneg B₁)
    rcases le_total A₁ 0 with h | h <;> linarith
  have hsub_pos : 0 < ρ - A₁ := sub_pos.mpr hA₁
  have hE_int := integrable_exp_neg_mul_prod_nnvolume hρ
  have hE_eval : ∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ))
      ∂(nnvolume.prod stdWienerInfinitePi) = 1 / ρ := by
    rw [integral_prod _ hE_int]
    simp only [integral_const, measure_univ, ENNReal.toReal_one, Measure.real, smul_eq_mul,
      one_mul]
    exact integral_exp_neg_mul_nnvolume hρ
  let cIoc : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ * (s : ℝ)) ∂nnvolume
  have hcIoc_pos : 0 < cIoc := by
    have hconst1 : ∫ _ in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ) ∂nnvolume = Real.exp (-ρ) := by
      rw [setIntegral_const, Measure.real, ← Measure.restrict_apply_univ (Set.Ioc 0 1),
        ← timeMeasure_eq_nnvolume_restrict, timeMeasure_univ, ENNReal.coe_toReal,
        NNReal.coe_one, smul_eq_mul, one_mul]
    have hle : Real.exp (-ρ) ≤ cIoc := by
      rw [← hconst1]
      refine setIntegral_mono_on (integrableOn_const (hs := by
        have hsub : Set.Ioc (0 : ℝ≥0) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
        exact (isCompact_Icc.measure_lt_top.trans_le' (measure_mono hsub)).ne))
        (integrable_exp_neg_mul_nnvolume hρ).integrableOn measurableSet_Ioc fun s hs ↦ by
          have hs1 : (s : ℝ) ≤ 1 := hs.2
          exact Real.exp_le_exp.mpr (by nlinarith)
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hdom_all (x : ℝ) :
      TransversalityCondition σLow σHigh ρ (X x) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2)
          (nnvolume.prod stdWienerInfinitePi) ∧
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2)
          (nnvolume.prod stdWienerInfinitePi) ∧
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
            discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2)
          (nnvolume.prod stdWienerInfinitePi)) := by
    have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
        (ω : SingleWienerSpace) :
        2 * y * (A₁ * y + A₂) + (σCtrl s y ω) ^ 2 * σHigh ^ 2 ≤
          2 * y * (A₁ * y + A₂) + ((B₁ * y + B₂) ^ 2 + C₁) * σHigh ^ 2 := by
      rw [hσ_sq s y ω]
    obtain ⟨htr, hX2, -, -⟩ := affine_sq_dom_integrable (A₁ := A₁) (A₂ := A₂) (B₁ := B₁)
      (B₂ := B₂) (C₁ := C₁) h₀ hσ hρ hdom (hX_sol x) hcoeff
    refine ⟨htr, fun ϑ hϑ ↦ ?_⟩
    have hXm : Measurable (Function.uncurry (X x ϑ)) :=
      ((hX_sol x ϑ hϑ).isMultiItoProcess.isStronglyPredictable_X.mono
        singleWienerFiltration.predictable_le_prod).measurable
    have hϑm : Measurable (Function.uncurry ϑ) :=
      (hϑ.isStronglyPredictable.mono singleWienerFiltration.predictable_le_prod).measurable
    have hexp_m : Measurable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))
    have hX1 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2) (nnvolume.prod stdWienerInfinitePi) := by
      have hdom1 := ((hX2 ϑ hϑ).add hE_int).const_mul (1 / 2 : ℝ)
      have hm1 : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
          Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2) (nnvolume.prod stdWienerInfinitePi) :=
        (hexp_m.mul hXm).aestronglyMeasurable
      refine hdom1.mono' hm1 (Filter.Eventually.of_forall fun p ↦ ?_)
      have hy : |X x ϑ p.1 p.2| ≤ ((X x ϑ p.1 p.2) ^ 2 + 1) / 2 := by
        have h0 : 0 ≤ (|X x ϑ p.1 p.2| - 1) ^ 2 := sq_nonneg _
        have hsq : (|X x ϑ p.1 p.2| - 1) ^ 2 =
            (X x ϑ p.1 p.2) ^ 2 - 2 * |X x ϑ p.1 p.2| + 1 := by
          calc (|X x ϑ p.1 p.2| - 1) ^ 2 = |X x ϑ p.1 p.2| ^ 2 - 2 * |X x ϑ p.1 p.2| + 1 := by ring
            _ = (X x ϑ p.1 p.2) ^ 2 - 2 * |X x ϑ p.1 p.2| + 1 := by rw [sq_abs]
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      dsimp only [Pi.add_apply]
      nlinarith [Real.exp_pos (-ρ * (p.1 : ℝ))]
    have hG : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2)
        (nnvolume.prod stdWienerInfinitePi) := by
      have hrew : (fun p : ℝ≥0 × SingleWienerSpace ↦
            discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2) =
          fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
            (-ρ * ((1 / 2 : ℝ) * α₂ * (Function.uncurry (X x ϑ) p) ^ 2 +
                α₁ * Function.uncurry (X x ϑ) p + k₀) +
              (α₂ * Function.uncurry (X x ϑ) p + α₁) * (A₁ * Function.uncurry (X x ϑ) p + A₂) +
              (1 / 2 : ℝ) * α₂ *
                (((B₁ * Function.uncurry (X x ϑ) p + B₂) ^ 2 + C₁) *
                  (Function.uncurry ϑ p) ^ 2)) := by
        ext p
        rw [discQuadGen_def, quadValue_def]
        dsimp only [Function.uncurry]
        rw [mul_pow, hσ_sq]
      have hGm : AEStronglyMeasurable (fun p : ℝ≥0 × SingleWienerSpace ↦
          discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2)
          (nnvolume.prod stdWienerInfinitePi) := by
        rw [hrew]
        refine (hexp_m.mul ?_).aestronglyMeasurable
        exact (((measurable_const.mul (((measurable_const.mul (hXm.pow_const 2)).add
            (measurable_const.mul hXm)).add measurable_const)).add
            (((measurable_const.mul hXm).add measurable_const).mul
              ((measurable_const.mul hXm).add measurable_const))).add
            (measurable_const.mul (((((measurable_const.mul hXm).add measurable_const).pow_const
              2).add measurable_const).mul (hϑm.pow_const 2))))
      let K₂ : ℝ := |-ρ * ((1 / 2 : ℝ) * α₂) + α₂ * A₁| +
        |-(ρ * α₁) + α₂ * A₂ + α₁ * A₁| / 2 + |α₂| * σHigh ^ 2 * B₁ ^ 2
      let K₀ : ℝ := |-(ρ * α₁) + α₂ * A₂ + α₁ * A₁| / 2 + |-ρ * k₀ + α₁ * A₂| +
        |α₂| * σHigh ^ 2 * (B₂ ^ 2 + |C₁| / 2)
      have hdomG : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
          K₂ * (Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2) +
            K₀ * Real.exp (-ρ * (p.1 : ℝ))) (nnvolume.prod stdWienerInfinitePi) :=
        ((hX2 ϑ hϑ).const_mul K₂).add (hE_int.const_mul K₀)
      refine hdomG.mono' hGm (Filter.Eventually.of_forall fun p ↦ ?_)
      have hrew_pt := congrFun hrew p
      dsimp only [Function.uncurry] at hrew_pt
      rw [hrew_pt, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      have hbd := abs_discQuad_poly_le (ρ := ρ) (α₂ := α₂) (α₁ := α₁) (k₀ := k₀) (A₁ := A₁)
        (A₂ := A₂) (B₁ := B₁) (B₂ := B₂) (C₁ := C₁) (hϑ.sq_mem_Icc h₀ p.1 p.2).2
        (y := X x ϑ p.1 p.2)
      dsimp only [K₂, K₀]
      nlinarith [Real.exp_pos (-ρ * (p.1 : ℝ))]
    exact ⟨hX2 ϑ hϑ, hX1, hG⟩
  have hI₂_ge (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2) ≤
        ∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2
          ∂(nnvolume.prod stdWienerInfinitePi) := by
    have hX2 := (hdom_all x).2 ϑ hϑ |>.1
    rw [integral_prod _ hX2]
    have hs_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-ρ * (s : ℝ)) *
        ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi) nnvolume := by
      refine hX2.integral_prod_left.congr (.of_forall fun s ↦ ?_)
      dsimp only; exact integral_const_mul _ _
    have hge_Ioc : cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2) ≤
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume := by
      have hconst_eval : ∫ s in Set.Ioc (0 : ℝ≥0) 1,
          Real.exp (-ρ * (s : ℝ)) * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2) ∂nnvolume =
          cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2) :=
        integral_mul_const _ _
      rw [← hconst_eval]
      refine setIntegral_mono_on
        ((integrable_exp_neg_mul_nnvolume hρ).mul_const _).integrableOn
        hs_int.integrableOn measurableSet_Ioc fun s hs ↦ ?_
      refine mul_le_mul_of_nonneg_left (integral_sq_ge_on_Ioc_one (hX_sol x ϑ hϑ) hs)
        (Real.exp_pos _).le
    have hsub_tot : ∫ s in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume ≤
        ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume :=
      setIntegral_le_integral hs_int (.of_forall fun s ↦
        mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
    calc cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2)
        ≤ ∫ s in Set.Ioc (0 : ℝ≥0) 1, Real.exp (-ρ * (s : ℝ)) *
            ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume := hge_Ioc
      _ ≤ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
            ∫ ω, (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi ∂nnvolume := hsub_tot
      _ = ∫ s : ℝ≥0, ∫ ω, Real.exp (-ρ * (s : ℝ)) * (X x ϑ s ω) ^ 2 ∂stdWienerInfinitePi
            ∂nnvolume := by
          congr 1 with s; rw [integral_const_mul]
  have hid_eq (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      ∫ p : ℝ≥0 × SingleWienerSpace, Real.exp (-ρ * (p.1 : ℝ)) *
          ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀)
          ∂(nnvolume.prod stdWienerInfinitePi) =
        (1 / 2 : ℝ) * q₂ * (∫ p : ℝ≥0 × SingleWienerSpace,
            Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2
            ∂(nnvolume.prod stdWienerInfinitePi)) +
          q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ := by
    obtain ⟨hX2, hX1, _⟩ := (hdom_all x).2 ϑ hϑ
    have heq : (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀)) =
        fun p ↦ ((1 / 2 : ℝ) * q₂) * (Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2) +
          q₁ * (Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2) +
          q₀ * Real.exp (-ρ * (p.1 : ℝ)) := by ext p; ring
    have hX2m : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        ((1 / 2 : ℝ) * q₂) * (Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2))
        (nnvolume.prod stdWienerInfinitePi) := hX2.const_mul _
    have hX1m : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        q₁ * (Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi) := hX1.const_mul _
    have hE0m : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ q₀ * Real.exp (-ρ * (p.1 : ℝ)))
        (nnvolume.prod stdWienerInfinitePi) := hE_int.const_mul _
    have h12 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        ((1 / 2 : ℝ) * q₂) * (Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2) +
          q₁ * (Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2))
        (nnvolume.prod stdWienerInfinitePi) := hX2m.add hX1m
    rw [heq, integral_add h12 hE0m, integral_add hX2m hX1m, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_exp_neg_mul_affine_sol_eq hρ hA₁ (hX_sol x ϑ hϑ) hX1,
      hE_eval]
    ring
  have hdiff_all (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      (1 / 2 : ℝ) * q₂ * (∫ p : ℝ≥0 × SingleWienerSpace,
          Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2
          ∂(nnvolume.prod stdWienerInfinitePi)) +
        q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ ≤
        (∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume)
          ∂stdWienerInfinitePi) - quadValue α₂ α₁ k₀ x := by
    obtain ⟨hX2, hX1, hG⟩ := (hdom_all x).2 ϑ hϑ
    obtain ⟨T, hT, hlim⟩ := (hdom_all x).1.exists_seq_tendsto_zero hϑ
    have hsub := integral_running_sub_quadValue_eq hρ α₂ α₁ k₀ (hX_sol x ϑ hϑ) hG
      (hR_int x ϑ hϑ) hT hlim
    have hpoly_int : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
        Real.exp (-ρ * (p.1 : ℝ)) *
          ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀))
        (nnvolume.prod stdWienerInfinitePi) := by
      have heq : (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) *
            ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀)) =
          fun p ↦ ((1 / 2 : ℝ) * q₂) * (Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2) +
            q₁ * (Real.exp (-ρ * (p.1 : ℝ)) * X x ϑ p.1 p.2) +
            q₀ * Real.exp (-ρ * (p.1 : ℝ)) := by ext p; ring
      rw [heq]; exact ((hX2.const_mul _).add (hX1.const_mul _)).add (hE_int.const_mul _)
    have hpt_le : ∀ p : ℝ≥0 × SingleWienerSpace,
        Real.exp (-ρ * (p.1 : ℝ)) *
            ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀) ≤
          discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl ϑ (X x ϑ) p.1 p.2 +
            Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2 := fun p ↦ by
      rw [hR_pt x ϑ hϑ p]
      have hsq := (hϑ.sq_mem_Icc h₀ p.1 p.2).2
      have hnn : 0 ≤ Real.exp (-ρ * (p.1 : ℝ)) *
          ((1 / 2 : ℝ) * (-α₂) * (σCtrl p.1 (X x ϑ p.1 p.2) p.2) ^ 2 *
            (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (neg_pos.mpr hα₂).le) (sq_nonneg _))
          (sub_nonneg.mpr hsq))
      linarith
    have hmono := integral_mono hpoly_int (hG.add (hR_int x ϑ hϑ)) hpt_le
    rw [hid_eq x ϑ hϑ] at hmono
    exact hmono.trans_eq hsub.symm
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh (constVolatility σHigh) :=
    isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  have hdiff_zero (x : ℝ) :
      0 ≤ (1 / 2 : ℝ) * q₂ * (∫ p : ℝ≥0 × SingleWienerSpace,
          Real.exp (-ρ * (p.1 : ℝ)) * (X x (constVolatility σHigh) p.1 p.2) ^ 2
          ∂(nnvolume.prod stdWienerInfinitePi)) +
        q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ := by
    obtain ⟨_, _, hG⟩ := (hdom_all x).2 (constVolatility σHigh) hϑ₀
    obtain ⟨T, hT, hlim⟩ := (hdom_all x).1.exists_seq_tendsto_zero hϑ₀
    have hsub := integral_running_sub_quadValue_eq hρ α₂ α₁ k₀ (hX_sol x (constVolatility σHigh)
      hϑ₀) hG (hR_int x (constVolatility σHigh) hϑ₀) hT hlim
    have heq_fn : (fun p : ℝ≥0 × SingleWienerSpace ↦
          discQuadGen ρ α₂ α₁ k₀ (fun _ y _ ↦ A₁ * y + A₂) σCtrl (constVolatility σHigh)
            (X x (constVolatility σHigh)) p.1 p.2 +
          Real.exp (-ρ * (p.1 : ℝ)) * R x (constVolatility σHigh) p.1 p.2) =
        fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
          ((1 / 2 : ℝ) * q₂ * (X x (constVolatility σHigh) p.1 p.2) ^ 2 +
            q₁ * X x (constVolatility σHigh) p.1 p.2 + q₀) := by
      ext p
      rw [hR_pt x (constVolatility σHigh) hϑ₀ p, constVolatility_apply]
      ring
    rw [heq_fn, hid_eq x (constVolatility σHigh) hϑ₀] at hsub
    have hge := (hval x).symm.trans_le (gLowerExp_le_of_isAdmissibleVolatility hϑ₀
      (isScenarioIntegrable_iff.mp (hR_si x)).2.1)
    linarith
  have hq₂ : q₂ = 0 := by
    rcases lt_trichotomy q₂ 0 with hlt | heq | hgt
    · exfalso
      let a : ℝ := (1 / 2 : ℝ) * q₂ * cIoc * Real.exp (-(2 * |A₁| + 2))
      let b : ℝ := q₁ / (ρ - A₁)
      let c : ℝ := -(1 / 2 : ℝ) * q₂ * cIoc * A₂ ^ 2 + q₁ * (A₂ / (ρ * (ρ - A₁))) + q₀ / ρ
      have ha : a < 0 := by
        dsimp only [a]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hcIoc_pos) (Real.exp_pos _)
      refine not_forall_nonneg_quad_of_neg (b := b) (c := c) ha fun x ↦ ?_
      have hI := hI₂_ge x (constVolatility σHigh) hϑ₀
      have hmul : (1 / 2 : ℝ) * q₂ * (∫ p : ℝ≥0 × SingleWienerSpace,
            Real.exp (-ρ * (p.1 : ℝ)) * (X x (constVolatility σHigh) p.1 p.2) ^ 2
            ∂(nnvolume.prod stdWienerInfinitePi)) ≤
          (1 / 2 : ℝ) * q₂ * (cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2)) :=
        mul_le_mul_of_nonpos_left hI (by linarith)
      have hzero := hdiff_zero x
      have halg : a * x ^ 2 + b * x + c =
          (1 / 2 : ℝ) * q₂ * (cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2)) +
            q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ := by
        dsimp only [a, b, c]; ring
      linarith
    · exact heq
    · exfalso
      let a : ℝ := (1 / 2 : ℝ) * q₂ * cIoc * Real.exp (-(2 * |A₁| + 2))
      let b : ℝ := q₁ / (ρ - A₁)
      let c : ℝ := -(1 / 2 : ℝ) * q₂ * cIoc * A₂ ^ 2 + q₁ * (A₂ / (ρ * (ρ - A₁))) + q₀ / ρ
      have ha : 0 < a := by dsimp only [a]; positivity
      have hex : ∃ x : ℝ, 1 ≤ a * x ^ 2 + b * x + c := by
        by_contra hcon
        push Not at hcon
        refine not_forall_nonneg_quad_of_neg (b := -b) (c := 1 - c)
          (neg_lt_zero.mpr ha) fun x ↦ ?_
        have hlt1 := hcon x
        linarith
      obtain ⟨x, hx⟩ := hex
      have hlow_all : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
          quadValue α₂ α₁ k₀ x + 1 ≤
            ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume)
              ∂stdWienerInfinitePi := fun ϑ hϑ ↦ by
        have hI := hI₂_ge x ϑ hϑ
        have hmul : (1 / 2 : ℝ) * q₂ * (cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2)) ≤
            (1 / 2 : ℝ) * q₂ * (∫ p : ℝ≥0 × SingleWienerSpace,
              Real.exp (-ρ * (p.1 : ℝ)) * (X x ϑ p.1 p.2) ^ 2
              ∂(nnvolume.prod stdWienerInfinitePi)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
        have hall := hdiff_all x ϑ hϑ
        have halg : a * x ^ 2 + b * x + c =
            (1 / 2 : ℝ) * q₂ * (cIoc * (Real.exp (-(2 * |A₁| + 2)) * x ^ 2 - A₂ ^ 2)) +
              q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ := by
          dsimp only [a, b, c]; ring
        linarith
      have hgl := le_gLowerExp_of_forall_le hσ hlow_all
      rw [hval x] at hgl
      linarith
  have hq₁ : q₁ = 0 := by
    by_contra hne
    let c₁ : ℝ := q₁ / (ρ - A₁)
    let c₀ : ℝ := q₁ * (A₂ / (ρ * (ρ - A₁))) + q₀ / ρ
    have hc₁ : c₁ ≠ 0 := div_ne_zero hne hsub_pos.ne'
    let x : ℝ := -(c₀ + 1) / c₁
    have hzero := hdiff_zero x
    rw [hq₂, mul_zero, zero_mul, zero_add] at hzero
    have halg : q₁ * (x / (ρ - A₁) + A₂ / (ρ * (ρ - A₁))) + q₀ / ρ = c₁ * x + c₀ := by
      dsimp only [c₁, c₀]; ring
    have heval : c₁ * x + c₀ = -1 := by dsimp only [x]; field_simp [hc₁]; ring
    linarith
  have hq₀ : q₀ = 0 := by
    have hzero := hdiff_zero 0
    rw [hq₂, hq₁] at hzero
    have hge : 0 ≤ q₀ / ρ := by simpa using hzero
    have hall : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        quadValue α₂ α₁ k₀ 0 + q₀ / ρ ≤
          ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R 0 ϑ s ω ∂nnvolume)
            ∂stdWienerInfinitePi := fun ϑ hϑ ↦ by
      have h := hdiff_all 0 ϑ hϑ
      rw [hq₂, hq₁] at h
      have h0 : q₀ / ρ ≤
          ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R 0 ϑ s ω ∂nnvolume)
            ∂stdWienerInfinitePi - quadValue α₂ α₁ k₀ 0 := by
        simpa using h
      linarith
    have hgl := le_gLowerExp_of_forall_le hσ hall
    rw [hval 0] at hgl
    have hle : q₀ / ρ ≤ 0 := by linarith
    have hdiv0 : q₀ / ρ = 0 := le_antisymm hle hge
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hρ.ne'
  exact ⟨hq₂, hq₁, hq₀⟩

end Proposition2Statements

/-! ### 2. Solvability equivalence (`Proposition 2`, `\label{eq:15}` ↔ `\label{eq:2}`) -/

section SolvabilityEquivalence

/-- Complete characterization of Proposition 2 statement `(a)`: `IsProp2StatementA` holds if and
only if `(α₂, α₁, α₀ + ...)` satisfies the exploratory HJB equation (`IsExploratoryLQHJBRoot`)
AND the closed-loop discount-dominance condition `2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ`. -/
theorem isProp2StatementA_iff_root_and_dom {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (A F C D M I P Q α₂ α₁ α₀ : ℝ) :
    IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ ↔
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁
          (α₀ + (lam / (2 * ρ)) *
            (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)) ∧
        2 * closedLoopA1 A F C D I K σHigh α₂ +
          σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ := by
  let k₀Expl := α₀ + (lam / (2 * ρ)) *
    (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
  constructor
  · rintro ⟨hα₂, hall⟩
    have hdom : 2 * closedLoopA1 A F C D I K σHigh α₂ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ :=
      (lemma1_global_admissible_iff h₀ hσ hρ hK hlam hα₂.le A F C D M I P Q α₁).1.mpr
        fun x ↦ (hall x).1
    let A₁ := closedLoopA1 A F C D I K σHigh α₂
    let A₂ := closedLoopA2 F D Q K σHigh α₂ α₁
    let B₁ := closedLoopB1 F C D I K σHigh α₂
    let B₂ := closedLoopB2 F D Q K σHigh α₂ α₁
    let C₁ := closedLoopC1 lam K D σHigh α₂
    let σOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦
      Real.sqrt ((B₁ * y + B₂) ^ 2 + max 0 C₁)
    have hC₁_nn : 0 ≤ C₁ := by
      dsimp only [C₁]; rw [closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
      exact mul_nonneg (sq_nonneg D) (lqOptimalPolicyVar_pos hlam hK D σHigh hα₂.le).le
    have hσ_sq (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
        (σOpt s y ω) ^ 2 = (B₁ * y + B₂) ^ 2 + C₁ := by
      dsimp only [σOpt]; rw [max_eq_right hC₁_nn, Real.sq_sqrt (by positivity)]
    let X : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
      fun x ↦ optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x
    let θopt : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ :=
      fun x ↦ optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x
    let R : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
      fun x ϑ s ω ↦ lqRunningReturn M I K P Q lam (X x ϑ s ω) (θopt x ϑ s ω)
    have hX_sol (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σOpt (X x ϑ) :=
      isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam α₂ α₁ x
    have hind (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        exploratoryState A F C D x (θopt x) ϑ ≡ᵐ[stdWienerInfinitePi] X x ϑ :=
      exploratoryState_optimal_indist A F C D I Q hK hlam hϑ hα₂.le α₁ x
    have hR_int (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2)
          (nnvolume.prod stdWienerInfinitePi) := by
      have hsi := (hall x).1.isScenarioIntegrable_runningReturn
      refine (hsi.1 ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind x ϑ hϑ)]
        with p hp
      dsimp only [R]; rw [hp p.1]
    have hae_int (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqRunningReturn M I K P Q lam (exploratoryState A F C D x (θopt x) ϑ s ω)
            (θopt x ϑ s ω) ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume := by
      filter_upwards [hind x ϑ hϑ] with ω hω
      congr 1 with s; dsimp only [R]; rw [hω s]
    have hR_si (x : ℝ) : IsScenarioIntegrable σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) := by
      obtain ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
        isScenarioIntegrable_iff.mp (hall x).1.isScenarioIntegrable_runningReturn.2
      refine isScenarioIntegrable_iff.mpr
        ⟨fun ϑ hϑ ↦ (h1 ϑ hϑ).congr (hae_int x ϑ hϑ), ⟨a, ?_⟩, ⟨b, ?_⟩⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        exact (ha ⟨ϑ, hϑ, rfl⟩).trans_eq (integral_congr_ae (hae_int x ϑ hϑ))
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        exact (integral_congr_ae (hae_int x ϑ hϑ).symm).trans_le (hb ⟨ϑ, hϑ, rfl⟩)
    have hval (x : ℝ) : gLowerExp σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) =
        quadValue α₂ α₁ k₀Expl x := by
      have hg_eq : gLowerExp σLow σHigh
          (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) =
          exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x (θopt x) := by
        rw [exploratoryLQObjective_def, gLowerExp_def, gLowerExp_def]
        congr 1; ext y; constructor <;> rintro ⟨ϑ, hϑ, rfl⟩
        · exact ⟨ϑ, hϑ, integral_congr_ae (hae_int x ϑ hϑ)⟩
        · exact ⟨ϑ, hϑ, integral_congr_ae (hae_int x ϑ hϑ).symm⟩
      exact hg_eq.trans (hall x).2.1
    let b₂ := (α₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh α₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * α₂ - M
    let b₁ := (α₂ * (F + C * D * σHigh ^ 2) - I) * (F * α₁ - Q) / lqConcaveCurv K D σHigh α₂ +
      A * α₁ - P
    let b₀ := (α₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh α₂) +
      (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) - 1)
    let q₂ := b₂ - ρ * α₂
    let q₁ := b₁ - ρ * α₁
    let q₀ := b₀ - ρ * k₀Expl
    have hpt_id (y : ℝ) :
        -ρ * quadValue α₂ α₁ k₀Expl y + (α₂ * y + α₁) * (A₁ * y + A₂) +
            (1 / 2 : ℝ) * α₂ * (σOpt 0 y 0 * σHigh) ^ 2 +
            lqRunningReturn M I K P Q lam y
              (optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ y) =
          (1 / 2 : ℝ) * q₂ * y ^ 2 + q₁ * y + q₀ := by
      let v := quadValue α₂ α₁ k₀Expl
      have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
        rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hα₂
      have hv_pos := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂.le
      let vNN : ℝ≥0 := ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv_pos.le⟩
      have hexp := integrableOn_exp_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam
        (deriv v y) hS y
      let θy := optimalFeedbackDensity Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y
      have hopt_eq : θy = optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ y := by
        ext u
        rw [show θy u = optimalFeedbackDensity Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
            (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y u from rfl,
          optimalFeedbackDensity_lq_eq_gaussianPDFReal A F C D M I K P Q σLow σHigh hlam _ hS y u,
          optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂.le α₁ y u]
        have hμ : lqFeedbackMean F C D I Q K σLow σHigh (deriv v y) (deriv (deriv v) y) y =
            lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ y :=
          lqFeedbackMean_quadValue_of_nonpos F C D I Q K σLow σHigh hα₂.le α₁ k₀Expl y
        have hv_eq : (⟨lqFeedbackVar lam K D σLow σHigh (deriv (deriv v) y),
              (lqFeedbackVar_pos hlam hS).le⟩ : ℝ≥0) =
            ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv_pos.le⟩ := by
          ext
          change lqFeedbackVar lam K D σLow σHigh (deriv (deriv v) y) =
            lqOptimalPolicyVar lam K D σHigh α₂
          rw [deriv_deriv_quadValue,
            lqFeedbackVar_eq_lqOptimalPolicyVar_of_nonpos lam K D σLow σHigh hα₂.le]
        rw [hμ, hv_eq]
      have hval_g := hjbObjectiveIntegral_optimalFeedbackDensity (by simp) σLow σHigh hlam
        (lqDrift A F) (lqVol C D) (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y hexp
      have hd_y := isActionDensity_optimalFeedbackDensity (by simp) σLow σHigh lam
        (lqDrift A F) (lqVol C D) (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y hexp
      have hm1_y : Integrable (fun u ↦ u * θy u) volume := by
        rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
          σHigh hα₂.le α₁ y)]
        exact integrable_mul_gaussianPDFReal _ vNN
      have hm2_y : Integrable (fun u ↦ u ^ 2 * θy u) volume := by
        rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
          σHigh hα₂.le α₁ y)]
        exact integrable_sq_mul_gaussianPDFReal _ vNN
      have hlog_y : IntegrableOn (fun u ↦ θy u * Real.log (θy u)) Set.univ volume := by
        rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
          σHigh hα₂.le α₁ y)]
        exact integrableOn_mul_log_gaussianPDFReal _ hv_pos
      have hobj_int := hjbObjectiveExploratory_eq_hjbObjectiveIntegral σLow σHigh lam
        (deriv v y) (deriv (deriv v) y) y hd_y
        (integrableOn_lqReward_mul M I K P Q y hd_y hm1_y hm2_y)
        (integrableOn_lqVol_sq_mul C D y hd_y hm1_y hm2_y)
        (integrableOn_lqDrift_mul A F y hd_y hm1_y) hlog_y
      have hpeak := lqPotentialPeak_quadValue_of_neg_ee A F C D M I K P Q σLow σHigh hα₂ α₁ k₀Expl
        y
      have hlhs : hjbObjectiveExploratory Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
          (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y θy =
          (1 / 2 : ℝ) * b₂ * y ^ 2 + b₁ * y + b₀ := by
        rw [hobj_int, hval_g, mul_log_gibbsPartition_hjbPotential_lq A F C D M I K P Q σLow σHigh
          hlam _ hS y, hpeak, deriv_deriv_quadValue,
          lqHjbEffectiveCurv_eq_lqConcaveCurv_of_nonpos K D σLow σHigh hα₂.le]
        dsimp only [b₂, b₁, b₀]; ring
      have hmean_y : policyMean θy = lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ y := by
        rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
          σHigh hα₂.le α₁ y)]
        exact policyMean_gaussianPDFReal _ hv_pos
      have hvar_y : policyVar θy = lqOptimalPolicyVar lam K D σHigh α₂ := by
        rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
          σHigh hα₂.le α₁ y)]
        exact policyVar_gaussianPDFReal _ hv_pos
      have hσ_y : (σOpt 0 y 0) ^ 2 = (exploratoryVol Set.univ (lqVol C D) y θy) ^ 2 := by
        rw [hσ_sq 0 y 0, exploratoryVol_sq (lqVol C D) y hd_y,
          exploratoryVar_lqVol C D y hd_y hm1_y hm2_y, hmean_y, hvar_y, ← lqVol_def,
          lqVol_lqOptimalPolicyMean, ← closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
      have hb_y : A₁ * y + A₂ = exploratoryDrift Set.univ (lqDrift A F) y θy := by
        rw [exploratoryDrift_lqDrift A F y hd_y hm1_y, hmean_y, ← lqDrift_def,
          lqDrift_lqOptimalPolicyMean]
      rw [hjbObjectiveExploratory_def, ← lqRunningReturn_def, ← hb_y, ← hσ_y, hopt_eq,
        deriv_quadValue, deriv_deriv_quadValue, gLowerGen_of_neg σLow σHigh hα₂] at hlhs
      have hmul : (σOpt 0 y 0) ^ 2 * ((1 / 2 : ℝ) * σHigh ^ 2 * α₂) =
          (1 / 2 : ℝ) * α₂ * (σOpt 0 y 0 * σHigh) ^ 2 := by ring
      have hvy : quadValue α₂ α₁ k₀Expl y = (1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + k₀Expl :=
        quadValue_def α₂ α₁ k₀Expl y
      have hq_eq : (1 / 2 : ℝ) * q₂ * y ^ 2 + q₁ * y + q₀ =
          ((1 / 2 : ℝ) * b₂ * y ^ 2 + b₁ * y + b₀) -
            ρ * ((1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + k₀Expl) := by
        dsimp only [q₂, q₁, q₀]; ring
      rw [hmul] at hlhs
      rw [hvy, hq_eq]
      linarith
    have hR_pt (x : ℝ) (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ)
        (p : ℝ≥0 × SingleWienerSpace) :
        discQuadGen ρ α₂ α₁ k₀Expl (fun _ y _ ↦ A₁ * y + A₂) σOpt ϑ (X x ϑ) p.1 p.2 +
            Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2 =
          Real.exp (-ρ * (p.1 : ℝ)) *
            ((1 / 2 : ℝ) * q₂ * (X x ϑ p.1 p.2) ^ 2 + q₁ * X x ϑ p.1 p.2 + q₀ +
              (1 / 2 : ℝ) * (-α₂) * (σOpt p.1 (X x ϑ p.1 p.2) p.2) ^ 2 *
                (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)) := by
      have h0 := hpt_id (X x ϑ p.1 p.2)
      rw [discQuadGen_def]
      dsimp only [R]
      have hσ0 : σOpt p.1 (X x ϑ p.1 p.2) p.2 = σOpt 0 (X x ϑ p.1 p.2) 0 := rfl
      have hθ0 : θopt x ϑ p.1 p.2 =
          optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ (X x ϑ p.1 p.2) :=
        funext (optimalExploratoryControl_apply A F C D I Q K σHigh lam α₂ α₁ x ϑ p.1 p.2)
      rw [hσ0, hθ0]
      linear_combination Real.exp (-ρ * (p.1 : ℝ)) * h0
    obtain ⟨hq₂, hq₁, hq₀⟩ := eq_zero_of_quad_residual_lowerExp h₀ hσ hρ hα₂ hdom hσ_sq
      hX_sol hR_int hR_si hR_pt hval
    have hroot : IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam α₂ α₁ k₀Expl := by
      rw [isExploratoryLQHJBRoot_iff]
      refine ⟨hα₂, ?_, ?_, ?_⟩
      · dsimp only [q₂, b₂] at hq₂; linarith
      · dsimp only [q₁, b₁] at hq₁; linarith
      · dsimp only [q₀, b₀] at hq₀; linarith
    exact ⟨hroot, hdom⟩
  · rintro ⟨hroot, hdom⟩
    refine ⟨(isExploratoryLQHJBRoot_iff.mp hroot).1, fun x ↦ ?_⟩
    have hv := proposition1_exploratory_lq_verification h₀ hσ hρ hK hlam hroot hdom (x := x)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

/-- Complete characterization of Proposition 2 statement `(b)`: `IsProp2StatementB` holds if and
only if `(α₂, α₁, α₀)` satisfies the non-exploratory HJB equation (`IsNonExploratoryLQHJBRoot`)
AND the closed-loop discount-dominance condition `2 * A₁ + σHigh ^ 2 * B₁ ^ 2 < ρ`. -/
theorem isProp2StatementB_iff_root_and_dom {σLow σHigh ρ K : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    (A F C D M I P Q α₂ α₁ α₀ : ℝ) :
    IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ ↔
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ ∧
        2 * closedLoopA1 A F C D I K σHigh α₂ +
          σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ := by
  constructor
  · rintro ⟨hα₂, hall⟩
    have hdom : 2 * closedLoopA1 A F C D I K σHigh α₂ +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ :=
      (lemma1_global_admissible_iff h₀ hσ hρ hK one_pos hα₂.le A F C D M I P Q α₁).2.mpr
        fun x ↦ (hall x).1
    let A₁ := closedLoopA1 A F C D I K σHigh α₂
    let A₂ := closedLoopA2 F D Q K σHigh α₂ α₁
    let B₁ := closedLoopB1 F C D I K σHigh α₂
    let B₂ := closedLoopB2 F D Q K σHigh α₂ α₁
    let σOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦ B₁ * y + B₂
    have hσ_sq (s : ℝ≥0) (y : ℝ) (ω : SingleWienerSpace) :
        (σOpt s y ω) ^ 2 = (B₁ * y + B₂) ^ 2 + 0 := by dsimp only [σOpt]; ring
    let xOpt : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
      fun x ↦ optimalNonExploratoryState A F C D I Q K σHigh α₂ α₁ x
    let uopt : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
      fun x ↦ optimalNonExploratoryControl A F C D I Q K σHigh α₂ α₁ x
    let R : ℝ → VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ :=
      fun x ϑ s ω ↦ lqReward M I K P Q (xOpt x ϑ s ω) (uopt x ϑ s ω)
    have hX_sol (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        IsStrongGSDESolution ϑ x (fun _ y _ ↦ A₁ * y + A₂) σOpt (xOpt x ϑ) :=
      isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K α₂ α₁ x
    have hind (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        nonExploratoryState A F C D x (uopt x) ϑ ≡ᵐ[stdWienerInfinitePi] xOpt x ϑ :=
      nonExploratoryState_optimal_indist A F C D I Q K hϑ α₂ α₁ x
    have hR_int (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2)
          (nnvolume.prod stdWienerInfinitePi) := by
      have hsi := (hall x).1.isScenarioIntegrable_reward
      refine (hsi.1 ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hind x ϑ hϑ)]
        with p hp
      dsimp only [R]; rw [hp p.1]
    have hae_int (x : ℝ) (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqReward M I K P Q (nonExploratoryState A F C D x (uopt x) ϑ s ω)
            (uopt x ϑ s ω) ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume := by
      filter_upwards [hind x ϑ hϑ] with ω hω
      congr 1 with s; dsimp only [R]; rw [hω s]
    have hR_si (x : ℝ) : IsScenarioIntegrable σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) := by
      obtain ⟨h1, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
        isScenarioIntegrable_iff.mp (hall x).1.isScenarioIntegrable_reward.2
      refine isScenarioIntegrable_iff.mpr
        ⟨fun ϑ hϑ ↦ (h1 ϑ hϑ).congr (hae_int x ϑ hϑ), ⟨a, ?_⟩, ⟨b, ?_⟩⟩
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        exact (ha ⟨ϑ, hϑ, rfl⟩).trans_eq (integral_congr_ae (hae_int x ϑ hϑ))
      · rintro _ ⟨ϑ, hϑ, rfl⟩
        exact (integral_congr_ae (hae_int x ϑ hϑ).symm).trans_le (hb ⟨ϑ, hϑ, rfl⟩)
    have hval (x : ℝ) : gLowerExp σLow σHigh
        (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) =
        quadValue α₂ α₁ α₀ x := by
      have hg_eq : gLowerExp σLow σHigh
          (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) * R x ϑ s ω ∂nnvolume) =
          nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x (uopt x) := by
        rw [nonExploratoryLQObjective_def, gLowerExp_def, gLowerExp_def]
        congr 1; ext y; constructor <;> rintro ⟨ϑ, hϑ, rfl⟩
        · exact ⟨ϑ, hϑ, integral_congr_ae (hae_int x ϑ hϑ)⟩
        · exact ⟨ϑ, hϑ, integral_congr_ae (hae_int x ϑ hϑ).symm⟩
      exact hg_eq.trans (hall x).2.1
    let b₂ := (α₂ * (F + C * D * σHigh ^ 2) - I) ^ 2 / lqConcaveCurv K D σHigh α₂ +
      (C ^ 2 * σHigh ^ 2 + 2 * A) * α₂ - M
    let b₁ := (α₂ * (F + C * D * σHigh ^ 2) - I) * (F * α₁ - Q) / lqConcaveCurv K D σHigh α₂ +
      A * α₁ - P
    let b₀ := (α₁ * F - Q) ^ 2 / (2 * lqConcaveCurv K D σHigh α₂)
    let q₂ := b₂ - ρ * α₂
    let q₁ := b₁ - ρ * α₁
    let q₀ := b₀ - ρ * α₀
    have hpt_id (y : ℝ) :
        -ρ * quadValue α₂ α₁ α₀ y + (α₂ * y + α₁) * (A₁ * y + A₂) +
            (1 / 2 : ℝ) * α₂ * (σOpt 0 y 0 * σHigh) ^ 2 +
            lqReward M I K P Q y (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ y) =
          (1 / 2 : ℝ) * q₂ * y ^ 2 + q₁ * y + q₀ := by
      let v := quadValue α₂ α₁ α₀
      have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
        rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hα₂
      have heq_opt := ((isGreatest_nonExploratory_hjb_u A F C D M I K P Q σLow σHigh (deriv v y)
        hS y).2 (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ y)).mpr
          (lqFeedbackMean_quadValue_of_nonpos F C D I Q K σLow σHigh hα₂.le α₁ α₀ y).symm
      rw [nonExploratoryHjbObjective_def, deriv_quadValue, deriv_deriv_quadValue,
        gLowerGen_of_neg σLow σHigh hα₂, lqDrift_lqOptimalPolicyMean, lqVol_lqOptimalPolicyMean]
        at heq_opt
      have hpeak := lqPotentialPeak_quadValue_of_neg_ee A F C D M I K P Q σLow σHigh hα₂ α₁ α₀ y
      rw [deriv_quadValue, deriv_deriv_quadValue] at hpeak
      rw [hpeak] at heq_opt
      have hvy : quadValue α₂ α₁ α₀ y = (1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + α₀ :=
        quadValue_def α₂ α₁ α₀ y
      have hmul : (closedLoopB1 F C D I K σHigh α₂ * y + closedLoopB2 F D Q K σHigh α₂ α₁) ^ 2 *
          ((1 / 2 : ℝ) * σHigh ^ 2 * α₂) =
          (1 / 2 : ℝ) * α₂ * (σOpt 0 y 0 * σHigh) ^ 2 := by
        dsimp only [σOpt, B₁, B₂]; ring
      have hq_eq : (1 / 2 : ℝ) * q₂ * y ^ 2 + q₁ * y + q₀ =
          ((1 / 2 : ℝ) * b₂ * y ^ 2 + b₁ * y + b₀) -
            ρ * ((1 / 2 : ℝ) * α₂ * y ^ 2 + α₁ * y + α₀) := by
        dsimp only [q₂, q₁, q₀]; ring
      rw [hmul] at heq_opt
      rw [hvy, hq_eq]
      dsimp only [A₁, A₂]
      dsimp only [b₂, b₁, b₀] at heq_opt ⊢
      linarith
    have hR_pt (x : ℝ) (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ)
        (p : ℝ≥0 × SingleWienerSpace) :
        discQuadGen ρ α₂ α₁ α₀ (fun _ y _ ↦ A₁ * y + A₂) σOpt ϑ (xOpt x ϑ) p.1 p.2 +
            Real.exp (-ρ * (p.1 : ℝ)) * R x ϑ p.1 p.2 =
          Real.exp (-ρ * (p.1 : ℝ)) *
            ((1 / 2 : ℝ) * q₂ * (xOpt x ϑ p.1 p.2) ^ 2 + q₁ * xOpt x ϑ p.1 p.2 + q₀ +
              (1 / 2 : ℝ) * (-α₂) * (σOpt p.1 (xOpt x ϑ p.1 p.2) p.2) ^ 2 *
                (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)) := by
      have h0 := hpt_id (xOpt x ϑ p.1 p.2)
      rw [discQuadGen_def]
      dsimp only [R]
      have hσ0 : σOpt p.1 (xOpt x ϑ p.1 p.2) p.2 = σOpt 0 (xOpt x ϑ p.1 p.2) 0 := rfl
      have hu0 : uopt x ϑ p.1 p.2 =
          lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ (xOpt x ϑ p.1 p.2) :=
        optimalNonExploratoryControl_apply A F C D I Q K σHigh α₂ α₁ x ϑ p.1 p.2
      rw [hσ0, hu0]
      linear_combination Real.exp (-ρ * (p.1 : ℝ)) * h0
    obtain ⟨hq₂, hq₁, hq₀⟩ := eq_zero_of_quad_residual_lowerExp h₀ hσ hρ hα₂ hdom hσ_sq
      hX_sol hR_int hR_si hR_pt hval
    have hroot : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ := by
      rw [isNonExploratoryLQHJBRoot_iff]
      refine ⟨hα₂, ?_, ?_, ?_⟩
      · dsimp only [q₂, b₂] at hq₂; linarith
      · dsimp only [q₁, b₁] at hq₁; linarith
      · dsimp only [q₀, b₀] at hq₀; linarith
    exact ⟨hroot, hdom⟩
  · rintro ⟨hroot, hdom⟩
    refine ⟨(isNonExploratoryLQHJBRoot_iff.mp hroot).1, fun x ↦ ?_⟩
    have hv := nonExploratory_lq_verification h₀ hσ hρ hK hroot hdom (x := x)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

/-- Proposition 2 (`document.tex`, lines 735–753): unconditional global-in-`x` solvability
equivalence between the exploratory LQ problem (`IsProp2StatementA`) and the non-exploratory LQ
problem (`IsProp2StatementB`). -/
theorem proposition2_equivalence {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (A F C D M I P Q α₂ α₁ α₀ : ℝ) :
    IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ ↔
      IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ := by
  rw [isProp2StatementA_iff_root_and_dom h₀ hσ hρ hK hlam,
    isProp2StatementB_iff_root_and_dom h₀ hσ hρ hK,
    isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot A F C D M I K P Q σHigh hρ lam α₂ α₁ α₀]

/-- Existence-level solvability equivalence: an exploratory concave quadratic LQ solution exists
if and only if a non-exploratory concave quadratic LQ solution exists, if and only if a concave
Riccati HJB root satisfying closed-loop discount dominance exists. -/
theorem proposition2_solvability_iff_root {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (A F C D M I P Q : ℝ) :
    ((∃ α₂ α₁ α₀ : ℝ, IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀) ↔
      (∃ α₂ α₁ α₀ : ℝ, IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀)) ∧
    ((∃ α₂ α₁ α₀ : ℝ, IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀) ↔
      ∃ α₂ α₁ α₀ : ℝ,
        IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ α₂ α₁ α₀ ∧
          2 * closedLoopA1 A F C D I K σHigh α₂ +
            σHigh ^ 2 * (closedLoopB1 F C D I K σHigh α₂) ^ 2 < ρ) := by
  refine ⟨exists_congr fun α₂ ↦ exists_congr fun α₁ ↦ exists_congr fun α₀ ↦
      proposition2_equivalence h₀ hσ hρ hK hlam A F C D M I P Q α₂ α₁ α₀,
    exists_congr fun α₂ ↦ exists_congr fun α₁ ↦ exists_congr fun α₀ ↦
      isProp2StatementB_iff_root_and_dom h₀ hσ hρ hK A F C D M I P Q α₂ α₁ α₀⟩

/-- Unique positive-definite realization of both Proposition 2 statements: when `I ^ 2 / K < M` and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`, there exists a unique triple `(α₂, α₁, α₀)` simultaneously
satisfying `IsProp2StatementA` and `IsProp2StatementB`. -/
theorem proposition2_of_pos_def {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃! p : ℝ × ℝ × ℝ,
      IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam p.1 p.2.1 p.2.2 ∧
        IsProp2StatementB A F C D M I K P Q σLow σHigh ρ p.1 p.2.1 p.2.2 := by
  obtain ⟨⟨k₂, k₁, k₀Expl⟩, ⟨hroot_e, hdom⟩, huniq⟩ :=
    existsUnique_stabilizing_riccati_root A F C D M I hK P Q σHigh hρ lam hMI hopen
  let L := Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh k₂) - 1
  let α₀ := k₀Expl - (lam / (2 * ρ)) * L
  have hshift : k₀Expl = α₀ + (lam / (2 * ρ)) * L := by ring
  have hroot_b : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ α₀ :=
    (isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot A F C D M I K P Q σHigh hρ lam k₂ k₁
      α₀).mp (hshift ▸ hroot_e)
  have hB : IsProp2StatementB A F C D M I K P Q σLow σHigh ρ k₂ k₁ α₀ :=
    (isProp2StatementB_iff_root_and_dom h₀ hσ hρ hK A F C D M I P Q k₂ k₁ α₀).mpr
      ⟨hroot_b, hdom⟩
  have hA : IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam k₂ k₁ α₀ :=
    (proposition2_equivalence h₀ hσ hρ hK hlam A F C D M I P Q k₂ k₁ α₀).mpr hB
  refine ⟨(k₂, k₁, α₀), ⟨hA, hB⟩, ?_⟩
  rintro ⟨a₂, a₁, a₀⟩ ⟨hAa, _⟩
  obtain ⟨hr_a, hd_a⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀ hσ hρ hK hlam A F C D M I P Q a₂ a₁ a₀).mp hAa
  have heq := huniq (a₂, a₁, a₀ + (lam / (2 * ρ)) *
    (Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh a₂) - 1)) ⟨hr_a, hd_a⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  obtain ⟨h2', h3⟩ := Prod.mk.inj h2
  subst h1 h2'
  have ha0 : a₀ = α₀ := by dsimp only [α₀, L] at h3 ⊢; linarith
  subst ha0; rfl

end SolvabilityEquivalence

end Papers.arxiv_2506_13207

end
end
