/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, "A note on the
   Cucker-Smale model with time delay and communication failures", arXiv:2501.17743v2,
   https://arxiv.org/abs/2501.17743, DOI: https://doi.org/10.1007/s40574-025-00495-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17743.FlockingEngine

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Counterexamples for Source Discrepancies in the Pointwise-Delayed Model

Formalization of the literal position-coupled delayed system printed in Section 2 of
`arXiv:2501.17743v2` together with explicit two-agent one-dimensional counterexamples for the
printed acceleration equation in Section 2 and for the two proof-display typographical
discrepancies in Section 3 on genuine `Papers.arxiv_2501_17743.IsPointwiseDelaySol` trajectories
with strictly
positive constant delay.

## Main declarations

* `Papers.arxiv_2501_17743.IsLiteralPosCoupledSol`,
  `Papers.arxiv_2501_17743.isLiteralPosCoupledSol_def`,
  `Papers.arxiv_2501_17743.isLiteralPosCoupledSol_iff`,
  `Papers.arxiv_2501_17743.IsLiteralPosCoupledSol.of_hasDerivAt`:
  Carathéodory solution predicate with acceleration
  $\sum_{j \ne i} \alpha(t) b_{ij}(t) (x_j(t - \tau(t)) - x_i(t))$.
* `Papers.arxiv_2501_17743.harmonicPos`, `Papers.arxiv_2501_17743.harmonicVel`,
  `Papers.arxiv_2501_17743.isLiteralPosCoupledSol_harmonicPos`,
  `Papers.arxiv_2501_17743.exists_pos_delay_literalPosCoupledSol_not_flocking`: $C^\infty$
  antiphase harmonic
  solution with strictly positive delay $\tau(t) = 2\pi = \bar\tau$, $\psi \equiv 1/2$, and
  $\alpha \equiv 1$ ($T = \tilde{\alpha} = 2\pi$) satisfying $D_n = 2$ and
  $d_V(\pi/2 + 2\pi k) = 2$ for all $n, k \in \mathbb{N}$.
* `Papers.arxiv_2501_17743.stationaryGluedPos`, `Papers.arxiv_2501_17743.stationaryGluedVel`,
  `Papers.arxiv_2501_17743.isLiteralPosCoupledSol_stationaryGluedPos`,
  `Papers.arxiv_2501_17743.exists_zero_vel_init_literalPosCoupledSol_violating_bounds`:
  stationary-history
  solution on $[-1, 0]$ with $\tau \equiv 0 \in [0, 1]$ and $C_0^V = D_0 = 0$ that accelerates to
  unit speed and velocity diameter $2$ at $t = \pi / 2$.
* `Papers.arxiv_2501_17743.expDecayPos`, `Papers.arxiv_2501_17743.expDecayVel`,
  `Papers.arxiv_2501_17743.isPointwiseDelaySol_expDecayPos`,
  `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_printed_secondestimate`: exact
  `IsPointwiseDelaySol` trajectory with $\tau(t) = 1 = \bar\tau$ entering Case II at $n = 2$,
  satisfying the $-K T$ bound from line 341 while violating `\eqref{secondestimate}` ($+K T$).
* `Papers.arxiv_2501_17743.sepStatPos`,
  `Papers.arxiv_2501_17743.isPointwiseDelaySol_sepStatPos`,
  `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_unscaled_lim2`: stationary
  separated-agent
  `IsPointwiseDelaySol` trajectory with $\tau(t) = 1 = \bar\tau$ satisfying the $e^{-K T} / 3$
  Lyapunov bound while violating the unscaled $1 / 3$ displays on line 409 and `\eqref{lim2}`.

## Source correspondence

* `main.tex` (`arXiv:2501.17743v2`): Section 2,
  `\eqref{onoff}` (line 94), `\eqref{taubounded}`, `\eqref{weight}`, `\eqref{PE}`, `\eqref{incond}`,
  Definition 2.1, Theorem 2.1 (`\label{uf}`, `\eqref{vel}`), Remark 2.2;
  Section 3, Lemma 3.1, Definition 3.1,
  Lemma 3.2 (`\eqref{distgen}`), Remark 3.3, Lemma 3.4, Definition 3.2, Remark 3.7,
  Proposition 3.8 (`\label{lemma3}`, `\eqref{n-2}`, `\eqref{scalpos}`, `\eqref{secondestimate}`),
  and the Lyapunov proof of Theorem 2.1 (line 381, line 409, `\eqref{lim2}`).

## Formalization Notes

* In `\eqref{onoff}` (Section 2, line 94), the velocity equation prints position differences
  $x_j(t - \tau(t)) - x_i(t)$ in place of velocity differences $v_j(t - \tau(t)) - v_i(t)$ used in
  Section 3 (line 291). Under `Papers.arxiv_2501_17743.IsLiteralPosCoupledSol` and all standing
  and local
  hypotheses of Section 2 and Theorem 2.1,
  `Papers.arxiv_2501_17743.exists_pos_delay_literalPosCoupledSol_not_flocking` shows Proposition
  3.8, `\eqref{vel}` in Theorem 2.1, and Definition 2.1 fail even for $\tau(t) = 2\pi > 0$, while
  `Papers.arxiv_2501_17743.exists_zero_vel_init_literalPosCoupledSol_violating_bounds` shows
  Lemmas 3.1, 3.2 (`\eqref{distgen}`), and 3.4, Proposition 3.8, and Theorem 2.1
  fail for stationary initial history.
* In `\eqref{secondestimate}` (Section 3, line 344), $e^{-K T}$ from line 341 is printed as
  $e^{K T}$;
  `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_printed_secondestimate`
  exhibits
  a positive-delay `Papers.arxiv_2501_17743.IsPointwiseDelaySol` trajectory entering Case II
  (`\eqref{scalpos}`)
  for which the $-K T$ bound holds while the printed $+K T$ inequality fails.
* In lines 409 and 412 (`\eqref{lim2}`), the prefactor $e^{-K T}$ before $\frac{1}{3}\int_0^{\dots}$
  in $\mathcal{W}(t)$ (line 381) is omitted;
  `Papers.arxiv_2501_17743.exists_pos_delay_pointwiseSol_violating_unscaled_lim2` exhibits a
  positive-delay
  `Papers.arxiv_2501_17743.IsPointwiseDelaySol` trajectory satisfying the $e^{-K T} / 3$ bound
  while violating
  both unscaled $1 / 3$ inequalities.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2501_17743

section LiteralModel

/-- Carathéodory solution predicate for the delayed second-order system whose acceleration is
driven by delayed position differences
$\sum_{j \ne i} \alpha(t) b_{ij}(t) (x_j(t - \tau(t)) - x_i(t))$. -/
def IsLiteralPosCoupledSol {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
    (∀ i, ∀ T' ≥ 0,
      AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
    (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
    ∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt (v i) (∑ j ∈ Finset.univ.erase i,
      (α t * pointwiseCommRate N ψ τ x i j t) • (x j (t - τ t) - x i t)) t

theorem isLiteralPosCoupledSol_def {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLiteralPosCoupledSol τ_bar τ ψ α x₀ v₀ x v =
      ((∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        ∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt (v i) (∑ j ∈ Finset.univ.erase i,
          (α t * pointwiseCommRate N ψ τ x i j t) • (x j (t - τ t) - x i t)) t) := rfl

@[simp, grind =] theorem isLiteralPosCoupledSol_iff {N d : ℕ} (τ_bar : ℝ) (τ ψ α : ℝ → ℝ)
    (x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) :
    IsLiteralPosCoupledSol τ_bar τ ψ α x₀ v₀ x v ↔
      (∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s) ∧
        (∀ i, ∀ T' ≥ 0,
          AbsolutelyContinuousOnInterval (x i) 0 T' ∧ AbsolutelyContinuousOnInterval (v i) 0 T') ∧
        (∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t) ∧
        ∀ i, ∀ᵐ t ∂volume.restrict (Ioi 0), HasDerivAt (v i) (∑ j ∈ Finset.univ.erase i,
          (α t * pointwiseCommRate N ψ τ x i j t) • (x j (t - τ t) - x i t)) t := Iff.rfl

/-- Pointwise differentiability criterion on $(0, +\infty)$ for `IsLiteralPosCoupledSol`. -/
theorem IsLiteralPosCoupledSol.of_hasDerivAt {N d : ℕ} {τ_bar : ℝ} {τ ψ α : ℝ → ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hinit : ∀ i, ∀ s ∈ Icc (-τ_bar) 0, x i s = x₀ i s ∧ v i s = v₀ i s)
    (hx_cont : ∀ i, ContinuousOn (x i) (Ici 0)) (hv_cont : ∀ i, ContinuousOn (v i) (Ici 0))
    (hx_deriv : ∀ i, ∀ t > 0, HasDerivAt (x i) (v i t) t)
    (hv_deriv : ∀ i, ∀ t > 0, HasDerivAt (v i)
      (∑ j ∈ Finset.univ.erase i,
        (α t * pointwiseCommRate N ψ τ x i j t) • (x j (t - τ t) - x i t)) t)
    (hv_int : ∀ i, ∀ T' ≥ 0, IntegrableOn (fun t ↦ ∑ j ∈ Finset.univ.erase i,
      (α t * pointwiseCommRate N ψ τ x i j t) • (x j (t - τ t) - x i t)) (Icc 0 T')) :
    IsLiteralPosCoupledSol τ_bar τ ψ α x₀ v₀ x v := by
  rw [isLiteralPosCoupledSol_iff]
  refine ⟨hinit, fun i T' hT' ↦ ⟨?_, ?_⟩, hx_deriv,
    fun i ↦ ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ hv_deriv i t ht⟩
  · have hsub : uIcc 0 T' ⊆ Ici 0 := by rw [uIcc_of_le hT']; exact Icc_subset_Ici_self
    exact ((hx_cont i).mono hsub).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t ht ↦ hx_deriv i t ((min_eq_left hT').symm ▸ ht.1.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT').mpr
        ((hv_cont i).mono Icc_subset_Ici_self).integrableOn_Icc)
  · have hsub : uIcc 0 T' ⊆ Ici 0 := by rw [uIcc_of_le hT']; exact Icc_subset_Ici_self
    exact ((hv_cont i).mono hsub).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      countable_empty (fun t ht ↦ hv_deriv i t ((min_eq_left hT').symm ▸ ht.1.1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT').mpr (hv_int i T' hT'))

end LiteralModel

section Helpers

private lemma eq_zero_or_one_fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
private lemma inner_single_zero_one_self :
    ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      EuclideanSpace.single 0 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_single_zero_one, one_pow]
private lemma norm_smul_single_zero_one (a : ℝ) :
    ‖a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs]
private lemma norm_sub_smul_single_zero_one (a b : ℝ) :
    ‖a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) -
      b • EuclideanSpace.single 0 1‖ = |a - b| := by
  rw [← sub_smul, norm_smul_single_zero_one]

private lemma erase_zero_fin_two : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private lemma erase_one_fin_two : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

private lemma isBounded_range_const (c : ℝ) : Bornology.IsBounded (Set.range fun _ : ℝ ↦ c) :=
  (isCompact_singleton (x := c)).isBounded.subset (by rintro _ ⟨_, rfl⟩; rfl)

private lemma tendsto_integral_runningMin_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin (fun _ ↦ c) x) atTop atTop := by
  rw [tendsto_integral_runningMin_atTop_iff_of_antitone antitone_const,
    show (fun R : ℝ ↦ ∫ _ in (0 : ℝ)..R, c) = fun R : ℝ ↦ R * c by ext R; simp]
  exact Tendsto.atTop_mul_const hc tendsto_id

private lemma influenceSup_const {c : ℝ} (hc : 0 ≤ c) : influenceSup (fun _ ↦ c) = c := by
  rw [influenceSup_eq_sSup_range fun _ ↦ hc, Set.range_const, csSup_singleton]

private lemma commLowerBound_const {N d : ℕ} (c : ℝ) {τ_bar : ℝ} (hτ : 0 ≤ τ_bar)
    (x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    commLowerBound (fun _ ↦ c) τ_bar x v t = c :=
  (commLowerBound_def _ _ _ _ _).trans
    (runningMin_eq_of_antitoneOn (antitone_const.antitoneOn (Ici 0))
      (commLowerBound_arg_nonneg τ_bar hτ x v t))

private lemma integrableOn_posCoupledRHS_const {τ : ℝ → ℝ}
    {x : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)} (hτ : ContinuousOn τ (Ici 0))
    (hx : ∀ j, Continuous (x j)) (i : Fin 2) {T' : ℝ} :
    IntegrableOn (fun t ↦ ∑ j ∈ Finset.univ.erase i, ((1 : ℝ) *
      pointwiseCommRate 2 (fun _ ↦ (1 : ℝ) / 2) τ x i j t) •
        (x j (t - τ t) - x i t)) (Icc 0 T') := by
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have hlag : ContinuousOn (fun t ↦ t - τ t) (Icc 0 T') :=
    continuousOn_id.sub (hτ.mono Icc_subset_Ici_self)
  have hrate : ContinuousOn (fun t ↦ (1 : ℝ) *
      pointwiseCommRate 2 (fun _ ↦ (1 : ℝ) / 2) τ x i j t) (Icc 0 T') := by
    simp only [pointwiseCommRate_apply]; exact continuousOn_const
  exact (hrate.smul (((hx j).comp_continuousOn hlag).sub (hx i).continuousOn)).integrableOn_Icc

end Helpers

section PositiveDelayCounterexample

/-- Two-agent one-dimensional antiphase harmonic position trajectory
$x_0(t) = (\cos t) e_0$, $x_1(t) = (-\cos t) e_0$. -/
noncomputable def harmonicPos : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
  ![fun t ↦ Real.cos t • EuclideanSpace.single 0 1,
    fun t ↦ (-Real.cos t) • EuclideanSpace.single 0 1]

/-- Two-agent one-dimensional antiphase harmonic velocity trajectory
$v_0(t) = (-\sin t) e_0$, $v_1(t) = (\sin t) e_0$. -/
noncomputable def harmonicVel : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
  ![fun t ↦ (-Real.sin t) • EuclideanSpace.single 0 1,
    fun t ↦ Real.sin t • EuclideanSpace.single 0 1]

theorem harmonicPos_def : harmonicPos = ![fun t ↦ Real.cos t • EuclideanSpace.single 0 1,
    fun t ↦ (-Real.cos t) • EuclideanSpace.single 0 1] := rfl
theorem harmonicVel_def : harmonicVel = ![fun t ↦ (-Real.sin t) • EuclideanSpace.single 0 1,
    fun t ↦ Real.sin t • EuclideanSpace.single 0 1] := rfl

@[simp, grind =] theorem harmonicPos_zero (t : ℝ) :
    harmonicPos 0 t = Real.cos t • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem harmonicPos_one (t : ℝ) :
    harmonicPos 1 t = (-Real.cos t) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem harmonicVel_zero (t : ℝ) :
    harmonicVel 0 t = (-Real.sin t) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem harmonicVel_one (t : ℝ) :
    harmonicVel 1 t = Real.sin t • EuclideanSpace.single 0 1 := rfl
private lemma continuous_harmonicPos (i : Fin 2) : Continuous (harmonicPos i) := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [Real.continuous_cos.smul continuous_const, Real.continuous_cos.neg.smul continuous_const]
private lemma continuous_harmonicVel (i : Fin 2) : Continuous (harmonicVel i) := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [Real.continuous_sin.neg.smul continuous_const, Real.continuous_sin.smul continuous_const]

private lemma hasDerivAt_harmonicPos (i : Fin 2) (t : ℝ) :
    HasDerivAt (harmonicPos i) (harmonicVel i t) t := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [(Real.hasDerivAt_cos t).smul_const _,
    ((Real.hasDerivAt_cos t).neg.congr_deriv (neg_neg _)).smul_const _]

private lemma hasDerivAt_harmonicVel_posCoupled (i : Fin 2) (t : ℝ) :
    HasDerivAt (harmonicVel i) (∑ j ∈ Finset.univ.erase i,
      ((1 : ℝ) * pointwiseCommRate 2 (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 2 * Real.pi)
        harmonicPos i j t) • (harmonicPos j (t - 2 * Real.pi) - harmonicPos i t)) t := by
  have hcos : Real.cos (t - 2 * Real.pi) = Real.cos t := Real.cos_periodic.sub_eq t
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  · rw [erase_zero_fin_two, Finset.sum_singleton, pointwiseCommRate_apply, harmonicPos_one,
      harmonicPos_zero, hcos, ← sub_smul, smul_smul, show (1 : ℝ) * ((((2 : ℕ) : ℝ) - 1)⁻¹ *
        (1 / 2)) * (-Real.cos t - Real.cos t) = -Real.cos t by push_cast; ring]
    exact (Real.hasDerivAt_sin t).neg.smul_const _
  · rw [erase_one_fin_two, Finset.sum_singleton, pointwiseCommRate_apply, harmonicPos_zero,
      harmonicPos_one, hcos, ← sub_smul, smul_smul, show (1 : ℝ) * ((((2 : ℕ) : ℝ) - 1)⁻¹ *
        (1 / 2)) * (Real.cos t - -Real.cos t) = Real.cos t by push_cast; ring]
    exact (Real.hasDerivAt_sin t).smul_const _

/-- The antiphase harmonic trajectory `(harmonicPos, harmonicVel)` solves the literal
position-coupled delayed system with constant positive delay $\tau(t) = 2\pi$, constant influence
$\psi \equiv 1/2$, and constant weight $\alpha \equiv 1$. -/
theorem isLiteralPosCoupledSol_harmonicPos :
    IsLiteralPosCoupledSol (2 * Real.pi) (fun _ ↦ 2 * Real.pi) (fun _ ↦ (1 : ℝ) / 2)
      (fun _ ↦ 1) harmonicPos harmonicVel harmonicPos harmonicVel :=
  IsLiteralPosCoupledSol.of_hasDerivAt (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun i ↦ (continuous_harmonicPos i).continuousOn)
    (fun i ↦ (continuous_harmonicVel i).continuousOn) (fun i t _ ↦ hasDerivAt_harmonicPos i t)
    (fun i t _ ↦ hasDerivAt_harmonicVel_posCoupled i t)
    (fun i _ _ ↦ integrableOn_posCoupledRHS_const continuousOn_const continuous_harmonicPos i)

private lemma norm_sub_harmonicVel_one_zero (t : ℝ) :
    ‖harmonicVel 1 t - harmonicVel 0 t‖ = 2 * |Real.sin t| := by
  rw [harmonicVel_one, harmonicVel_zero, norm_sub_smul_single_zero_one,
    show Real.sin t - -Real.sin t = 2 * Real.sin t by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma velDiam_harmonicVel_eq (t : ℝ) : velDiam harmonicVel t = 2 * |Real.sin t| := by
  refine le_antisymm ((velDiam_le_iff (by positivity)).mpr fun i j ↦ ?_)
    (norm_sub_harmonicVel_one_zero t ▸ norm_sub_le_velDiam harmonicVel t 1 0)
  rcases eq_zero_or_one_fin_two i with rfl | rfl <;> rcases eq_zero_or_one_fin_two j with rfl | rfl
  · simp
  · rw [norm_sub_rev, norm_sub_harmonicVel_one_zero]
  · rw [norm_sub_harmonicVel_one_zero]
  · simp

private lemma velDiam_harmonicVel_peak (k : ℕ) :
    velDiam harmonicVel (Real.pi / 2 + 2 * Real.pi * (k : ℝ)) = 2 := by
  rw [velDiam_harmonicVel_eq, show Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
      Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]; norm_num

private lemma genVelDiam_harmonicVel_eq_two (n : ℕ) :
    genVelDiam harmonicVel (2 * Real.pi) (2 * Real.pi) n = 2 := by
  have hcont : ∀ i, ContinuousOn (harmonicVel i)
      (Icc ((n : ℝ) * (2 * Real.pi) - 2 * Real.pi) ((n : ℝ) * (2 * Real.pi))) :=
    fun i ↦ (continuous_harmonicVel i).continuousOn
  refine le_antisymm ((genVelDiam_le_iff (by decide) Real.two_pi_pos.le hcont).mpr
    fun i j s _ t _ ↦ ?_) ?_
  · have hnorm : ∀ k : Fin 2, ∀ r : ℝ, ‖harmonicVel k r‖ ≤ 1 := fun k r ↦ by
      rcases eq_zero_or_one_fin_two k with rfl | rfl
      · rw [harmonicVel_zero, norm_smul_single_zero_one, abs_neg]; exact Real.abs_sin_le_one r
      · rw [harmonicVel_one, norm_smul_single_zero_one]; exact Real.abs_sin_le_one r
    exact (norm_sub_le _ _).trans (by linarith [hnorm i s, hnorm j t])
  · have hs₀ : (n : ℝ) * (2 * Real.pi) - Real.pi / 2 ∈
        Icc ((n : ℝ) * (2 * Real.pi) - 2 * Real.pi) ((n : ℝ) * (2 * Real.pi)) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hle := norm_sub_le_genVelDiam_mem hcont (i := 0) (j := 1) hs₀ hs₀
    have hsin : Real.sin ((n : ℝ) * (2 * Real.pi) - Real.pi / 2) = -1 := by
      rw [show (n : ℝ) * (2 * Real.pi) - Real.pi / 2 =
          -(Real.pi / 2) + (n : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    rw [harmonicVel_zero, harmonicVel_one, norm_sub_smul_single_zero_one, hsin] at hle
    norm_num at hle; exact hle

private lemma not_tendsto_velDiam_harmonicVel :
    ¬ Tendsto (velDiam harmonicVel) atTop (𝓝 0) := fun htend ↦ by
  have hseq : Tendsto (fun k : ℕ ↦ Real.pi / 2 + 2 * Real.pi * (k : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop Real.two_pi_pos tendsto_natCast_atTop_atTop)
  exact absurd (tendsto_nhds_unique tendsto_const_nhds
    ((htend.comp hseq).congr velDiam_harmonicVel_peak)) (by norm_num)

/-- There exists a smooth two-agent one-dimensional trajectory with strictly positive constant
delay $\tau(t) = 2\pi = \bar\tau$ satisfying all continuity, positivity, boundedness, non-integrable
running-minimum, and Persistence Excitation hypotheses together with `IsLiteralPosCoupledSol`, yet
failing velocity-diameter convergence to zero, asymptotic flocking, exponential velocity-diameter
decay, and the three-window contraction inequality. -/
theorem exists_pos_delay_literalPosCoupledSol_not_flocking :
    ∃ (τ_bar T α_tilde : ℝ) (τ ψ α : ℝ → ℝ)
      (x₀ v₀ x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < τ_bar ∧ ContinuousOn τ (Ici 0) ∧ (∀ t ≥ 0, 0 < τ t) ∧ (∀ t ≥ 0, τ t ∈ Icc 0 τ_bar) ∧
      Continuous ψ ∧ (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ∧
      AEStronglyMeasurable α (volume.restrict (Ici 0)) ∧ (∀ t ≥ 0, α t ∈ Icc 0 1) ∧
      IsPersistentlyExcited τ_bar T α_tilde α ∧
      (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) ∧ (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) ∧
      IsLiteralPosCoupledSol τ_bar τ ψ α x₀ v₀ x v ∧
      ¬ Tendsto (velDiam v) atTop (𝓝 0) ∧ ¬ IsAsymptoticFlocking τ_bar x v ∧
      (¬ ∃ μ > 0, ∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) ∧
      ¬ (genVelDiam v τ_bar T 3 ≤
        (1 - stepContraction ψ τ_bar T α_tilde x v 2) * genVelDiam v τ_bar T 0) := by
  refine ⟨2 * Real.pi, 2 * Real.pi, 2 * Real.pi, fun _ ↦ 2 * Real.pi, fun _ ↦ (1 : ℝ) / 2,
    fun _ ↦ 1, harmonicPos, harmonicVel, harmonicPos, harmonicVel, Real.two_pi_pos,
    continuousOn_const, fun _ _ ↦ Real.two_pi_pos, fun _ _ ↦ ⟨Real.two_pi_pos.le, le_rfl⟩,
    continuous_const, fun _ ↦ by norm_num, isBounded_range_const ((1 : ℝ) / 2),
    tendsto_integral_runningMin_const (by norm_num), aestronglyMeasurable_const,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    isPersistentlyExcited_of_ae_eq_one Real.two_pi_pos (Eventually.of_forall fun _ ↦ rfl),
    fun i ↦ (continuous_harmonicPos i).continuousOn,
    fun i ↦ (continuous_harmonicVel i).continuousOn, isLiteralPosCoupledSol_harmonicPos,
    not_tendsto_velDiam_harmonicVel,
    fun hfl ↦ not_tendsto_velDiam_harmonicVel ((isAsymptoticFlocking_iff _ _ _).mp hfl).2, ?_, ?_⟩
  · rintro ⟨μ, hμ, hdecay⟩
    have hbd := hdecay (Real.pi / 2 + 6 * Real.pi) (by positivity)
    have hpeak : velDiam harmonicVel (Real.pi / 2 + 6 * Real.pi) = 2 := by
      simpa [show 2 * Real.pi * (3 : ℝ) = 6 * Real.pi by ring] using velDiam_harmonicVel_peak 3
    rw [hpeak, genVelDiam_harmonicVel_eq_two 0,
      show Real.pi / 2 + 6 * Real.pi - 3 * (2 * Real.pi) = Real.pi / 2 by ring] at hbd
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos] : -μ * (Real.pi / 2) < 0)]
  · rw [genVelDiam_harmonicVel_eq_two 3, genVelDiam_harmonicVel_eq_two 0]
    linarith [stepContraction_pos continuous_const (fun _ ↦ by norm_num : ∀ r, 0 < (1 : ℝ) / 2)
      Real.two_pi_pos.le (2 * Real.pi) Real.two_pi_pos harmonicPos harmonicVel 2]

end PositiveDelayCounterexample

section StationaryInitCounterexample

/-- Two-agent position trajectory equal to $\pm e_0$ on $(-\infty, 0]$ and $(\pm \cos t) e_0$ on
$[0, +\infty)$. -/
noncomputable def stationaryGluedPos (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  harmonicPos i (max t 0)

/-- Two-agent velocity trajectory equal to $0$ on $(-\infty, 0]$ and $(\mp \sin t) e_0$ on
$[0, +\infty)$. -/
noncomputable def stationaryGluedVel (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  harmonicVel i (max t 0)

theorem stationaryGluedPos_def (i : Fin 2) (t : ℝ) :
    stationaryGluedPos i t = harmonicPos i (max t 0) := rfl
theorem stationaryGluedVel_def (i : Fin 2) (t : ℝ) :
    stationaryGluedVel i t = harmonicVel i (max t 0) := rfl
@[simp, grind =] theorem stationaryGluedPos_apply (i : Fin 2) (t : ℝ) :
    stationaryGluedPos i t = harmonicPos i (max t 0) := rfl
@[simp, grind =] theorem stationaryGluedVel_apply (i : Fin 2) (t : ℝ) :
    stationaryGluedVel i t = harmonicVel i (max t 0) := rfl

private lemma continuous_stationaryGluedPos (i : Fin 2) : Continuous (stationaryGluedPos i) :=
  (continuous_harmonicPos i).comp (continuous_id.max continuous_const)
private lemma continuous_stationaryGluedVel (i : Fin 2) : Continuous (stationaryGluedVel i) :=
  (continuous_harmonicVel i).comp (continuous_id.max continuous_const)
private lemma stationaryGluedVel_eq_zero_of_nonpos (i : Fin 2) {s : ℝ} (hs : s ≤ 0) :
    stationaryGluedVel i s = 0 := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl <;> simp [max_eq_right hs]

/-- The glued trajectory `(stationaryGluedPos, stationaryGluedVel)` solves the literal
position-coupled system with $x_0 = \pm e_0, v_0 = 0$ on $[-1, 0]$, $\tau \equiv 0 \in [0, 1]$,
$\psi \equiv 1/2$, and $\alpha \equiv 1$. -/
theorem isLiteralPosCoupledSol_stationaryGluedPos :
    IsLiteralPosCoupledSol 1 (fun _ ↦ 0) (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 1)
      ![fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ -EuclideanSpace.single 0 1] 0
      stationaryGluedPos stationaryGluedVel := by
  refine IsLiteralPosCoupledSol.of_hasDerivAt
    (fun i s hs ↦ by rcases eq_zero_or_one_fin_two i with rfl | rfl <;> simp [max_eq_right hs.2])
    (fun i ↦ (continuous_stationaryGluedPos i).continuousOn)
    (fun i ↦ (continuous_stationaryGluedVel i).continuousOn) (fun i t ht ↦ ?_) (fun i t ht ↦ ?_)
    (fun i _ _ ↦
      integrableOn_posCoupledRHS_const continuousOn_const continuous_stationaryGluedPos i)
  · have hev : stationaryGluedPos i =ᶠ[𝓝 t] harmonicPos i := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_left hs.le]
    simpa [max_eq_left ht.le] using (hasDerivAt_harmonicPos i t).congr_of_eventuallyEq hev
  · have hev : stationaryGluedVel i =ᶠ[𝓝 t] harmonicVel i := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_left hs.le]
    have hrhs : (∑ j ∈ Finset.univ.erase i,
        ((1 : ℝ) * pointwiseCommRate 2 (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 0)
          stationaryGluedPos i j t) • (stationaryGluedPos j (t - 0) - stationaryGluedPos i t)) =
        ∑ j ∈ Finset.univ.erase i,
          ((1 : ℝ) * pointwiseCommRate 2 (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 2 * Real.pi)
            harmonicPos i j t) • (harmonicPos j (t - 2 * Real.pi) - harmonicPos i t) := by
      have hcos : Real.cos (t - 2 * Real.pi) = Real.cos t := Real.cos_periodic.sub_eq t
      rcases eq_zero_or_one_fin_two i with rfl | rfl
      · simp [erase_zero_fin_two, max_eq_left ht.le, hcos]
      · simp [erase_one_fin_two, max_eq_left ht.le, hcos]
    rw [hrhs]; exact (hasDerivAt_harmonicVel_posCoupled i t).congr_of_eventuallyEq hev

private lemma initVelSup_stationaryGluedVel : initVelSup stationaryGluedVel 1 = 0 := by
  refine le_antisymm ?_ (initVelSup_nonneg stationaryGluedVel 1); rw [initVelSup_def]
  have hne : (Set.univ ×ˢ Icc (-1 : ℝ) 0 : Set (Fin 2 × ℝ)).Nonempty :=
    ⟨(0, 0), trivial, by norm_num, le_rfl⟩
  refine csSup_le (hne.image _) fun _ ⟨⟨i, s⟩, ⟨_, _, hs⟩, hq⟩ ↦ ?_
  rw [← hq]; dsimp only; rw [stationaryGluedVel_eq_zero_of_nonpos i hs, norm_zero]

private lemma velInnerWindowSup_stationaryGluedVel (u : EuclideanSpace ℝ (Fin 1)) :
    velInnerWindowSup stationaryGluedVel 1 0 u = 0 := by
  have himg : ((fun q : Fin 2 × ℝ ↦ ⟪stationaryGluedVel q.1 q.2, u⟫_ℝ) ''
      (Set.univ ×ˢ Icc (0 - 1) 0)) = {0} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨(0, 0), ⟨trivial, by norm_num, le_rfl⟩, by
      dsimp only; rw [stationaryGluedVel_eq_zero_of_nonpos 0 le_rfl, inner_zero_left]⟩,
      fun _ ⟨⟨i, s⟩, ⟨_, _, hs⟩, hq⟩ ↦ by
        rw [← hq]; dsimp only; rw [stationaryGluedVel_eq_zero_of_nonpos i hs, inner_zero_left]⟩
  rw [velInnerWindowSup_def, himg, csSup_singleton]

private lemma genVelDiam_stationaryGluedVel_zero : genVelDiam stationaryGluedVel 1 1 0 = 0 := by
  refine le_antisymm ((genVelDiam_le_iff (by decide) zero_le_one
    (fun i ↦ (continuous_stationaryGluedVel i).continuousOn)).mpr fun i j s hs t ht ↦ ?_)
    (genVelDiam_nonneg stationaryGluedVel 1 1 0)
  rw [stationaryGluedVel_eq_zero_of_nonpos i (by simpa using hs.2),
    stationaryGluedVel_eq_zero_of_nonpos j (by simpa using ht.2), sub_self, norm_zero]

private lemma genVelDiam_stationaryGluedVel_three_pos :
    0 < genVelDiam stationaryGluedVel 1 1 3 := by
  by_contra hle; push Not at hle
  have hsin_zero : ∀ s ∈ Icc (2 : ℝ) 3, Real.sin s = 0 := fun s hs ↦ by
    have hmem : s ∈ Icc (((3 : ℕ) : ℝ) * 1 - 1) (((3 : ℕ) : ℝ) * 1) :=
      ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
    have hbd := (norm_sub_le_genVelDiam_mem (i := 1) (j := 0)
      (fun i ↦ (continuous_stationaryGluedVel i).continuousOn) hmem hmem).trans hle
    rw [stationaryGluedVel_apply, stationaryGluedVel_apply,
      max_eq_left (by linarith [hs.1] : 0 ≤ s), norm_sub_harmonicVel_one_zero] at hbd
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hev : Real.sin =ᶠ[𝓝 (5 / 2 : ℝ)] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (2 : ℝ) < 5 / 2)
      (by norm_num : (5 / 2 : ℝ) < 3)] with s hs using hsin_zero s hs
  have hcos0 : Real.cos (5 / 2) = 0 := (Real.hasDerivAt_sin (5 / 2)).unique
    ((hasDerivAt_const (5 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hsq := Real.sin_sq_add_cos_sq (5 / 2)
  rw [hsin_zero (5 / 2) (by norm_num), hcos0] at hsq; norm_num at hsq

/-- There exists a two-agent one-dimensional trajectory with stationary initial history on
$[-1, 0]$ satisfying all standing and local hypotheses of the pointwise-delayed model together
with `IsLiteralPosCoupledSol`, for which `initVelSup v τ_bar = 0` and `genVelDiam v τ_bar T 0 = 0`,
yet at $t = \pi / 2 > 0$ the scalar projection bound, the initial velocity supremum bound, the
window velocity diameter bound, the three-window contraction inequality, exponential decay, and
asymptotic flocking all fail. -/
theorem exists_zero_vel_init_literalPosCoupledSol_violating_bounds :
    ∃ (τ_bar T α_tilde : ℝ) (τ ψ α : ℝ → ℝ)
      (x₀ v₀ x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < τ_bar ∧ ContinuousOn τ (Ici 0) ∧ (∀ t ≥ 0, τ t ∈ Icc 0 τ_bar) ∧
      Continuous ψ ∧ (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ∧
      AEStronglyMeasurable α (volume.restrict (Ici 0)) ∧ (∀ t ≥ 0, α t ∈ Icc 0 1) ∧
      IsPersistentlyExcited τ_bar T α_tilde α ∧
      (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) ∧ (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) ∧
      IsLiteralPosCoupledSol τ_bar τ ψ α x₀ v₀ x v ∧
      initVelSup v τ_bar = 0 ∧ genVelDiam v τ_bar T 0 = 0 ∧
      velInnerWindowSup v τ_bar 0 (EuclideanSpace.single 0 1) <
        ⟪v 1 (Real.pi / 2), EuclideanSpace.single 0 1⟫_ℝ ∧
      initVelSup v τ_bar < ‖v 1 (Real.pi / 2)‖ ∧
      genVelDiam v τ_bar T 0 < ‖v 0 (Real.pi / 2) - v 1 (Real.pi / 2)‖ ∧
      ¬ (genVelDiam v τ_bar T 3 ≤
        (1 - stepContraction ψ τ_bar T α_tilde x v 2) * genVelDiam v τ_bar T 0) ∧
      (¬ ∃ μ > 0, ∀ t ≥ 0, velDiam v t ≤ genVelDiam v τ_bar T 0 * Real.exp (-μ * (t - 3 * T))) ∧
      ¬ IsAsymptoticFlocking τ_bar x v := by
  have hpi2_nn : 0 ≤ Real.pi / 2 := (div_pos Real.pi_pos zero_lt_two).le
  refine ⟨1, 1, 1, fun _ ↦ 0, fun _ ↦ (1 : ℝ) / 2, fun _ ↦ 1,
    ![fun _ ↦ EuclideanSpace.single 0 1, fun _ ↦ -EuclideanSpace.single 0 1], 0,
    stationaryGluedPos, stationaryGluedVel, zero_lt_one, continuousOn_const,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, continuous_const, fun _ ↦ by norm_num,
    isBounded_range_const ((1 : ℝ) / 2), tendsto_integral_runningMin_const (by norm_num),
    aestronglyMeasurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    isPersistentlyExcited_of_ae_eq_one zero_lt_one (Eventually.of_forall fun _ ↦ rfl),
    fun i ↦ by rcases eq_zero_or_one_fin_two i with rfl | rfl <;> exact continuousOn_const,
    fun _ ↦ continuousOn_const, isLiteralPosCoupledSol_stationaryGluedPos,
    initVelSup_stationaryGluedVel, genVelDiam_stationaryGluedVel_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [velInnerWindowSup_stationaryGluedVel, stationaryGluedVel_apply, max_eq_left hpi2_nn,
      harmonicVel_one, Real.sin_pi_div_two, one_smul, inner_single_zero_one_self]; exact zero_lt_one
  · rw [initVelSup_stationaryGluedVel, stationaryGluedVel_apply, max_eq_left hpi2_nn,
      harmonicVel_one, Real.sin_pi_div_two, one_smul, norm_single_zero_one]; exact zero_lt_one
  · rw [genVelDiam_stationaryGluedVel_zero, stationaryGluedVel_apply, stationaryGluedVel_apply,
      max_eq_left hpi2_nn, norm_sub_rev, norm_sub_harmonicVel_one_zero, Real.sin_pi_div_two]
    norm_num
  · rw [genVelDiam_stationaryGluedVel_zero, mul_zero, not_le]
    exact genVelDiam_stationaryGluedVel_three_pos
  · rintro ⟨μ, -, hdecay⟩
    have hbd := hdecay (Real.pi / 2) hpi2_nn
    have hle := norm_sub_le_velDiam stationaryGluedVel (Real.pi / 2) 1 0
    rw [genVelDiam_stationaryGluedVel_zero, zero_mul] at hbd
    rw [stationaryGluedVel_apply, stationaryGluedVel_apply, max_eq_left hpi2_nn,
      norm_sub_harmonicVel_one_zero, Real.sin_pi_div_two] at hle
    norm_num at hle; linarith
  · intro hfl
    have hev : velDiam stationaryGluedVel =ᶠ[atTop] velDiam harmonicVel := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [velDiam_def, velDiam_def]; congr 2; ext p; simp [max_eq_left ht]
    exact not_tendsto_velDiam_harmonicVel (((isAsymptoticFlocking_iff _ _ _).mp hfl).2.congr' hev)

end StationaryInitCounterexample

section PrintedSecondEstimateCounterexample

/-- Two-agent one-dimensional exponentially decaying position trajectory
$x_0(t) = (-e^{-t}) e_0$, $x_1(t) = e^{-t} e_0$. -/
noncomputable def expDecayPos : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
  ![fun t ↦ (-Real.exp (-t)) • EuclideanSpace.single 0 1,
    fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1]

/-- Two-agent one-dimensional exponentially decaying velocity trajectory
$v_0(t) = e^{-t} e_0$, $v_1(t) = (-e^{-t}) e_0$. -/
noncomputable def expDecayVel : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
  ![fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1,
    fun t ↦ (-Real.exp (-t)) • EuclideanSpace.single 0 1]

theorem expDecayPos_def : expDecayPos = ![fun t ↦ (-Real.exp (-t)) • EuclideanSpace.single 0 1,
    fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1] := rfl
theorem expDecayVel_def : expDecayVel = ![fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1,
    fun t ↦ (-Real.exp (-t)) • EuclideanSpace.single 0 1] := rfl

@[simp, grind =] theorem expDecayPos_zero (t : ℝ) :
    expDecayPos 0 t = (-Real.exp (-t)) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem expDecayPos_one (t : ℝ) :
    expDecayPos 1 t = Real.exp (-t) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem expDecayVel_zero (t : ℝ) :
    expDecayVel 0 t = Real.exp (-t) • EuclideanSpace.single 0 1 := rfl
@[simp, grind =] theorem expDecayVel_one (t : ℝ) :
    expDecayVel 1 t = (-Real.exp (-t)) • EuclideanSpace.single 0 1 := rfl

private lemma continuous_expDecayPos (i : Fin 2) : Continuous (expDecayPos i) := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [(Real.continuous_exp.comp continuous_neg).neg.smul continuous_const,
    (Real.continuous_exp.comp continuous_neg).smul continuous_const]

private lemma continuous_expDecayVel (i : Fin 2) : Continuous (expDecayVel i) := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [(Real.continuous_exp.comp continuous_neg).smul continuous_const,
    (Real.continuous_exp.comp continuous_neg).neg.smul continuous_const]

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
  ((hasDerivAt_neg t).exp).congr_deriv (by ring)

private lemma hasDerivAt_expDecayPos (i : Fin 2) (t : ℝ) :
    HasDerivAt (expDecayPos i) (expDecayVel i t) t := by
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  exacts [((hasDerivAt_exp_neg t).neg.congr_deriv (neg_neg _)).smul_const _,
    (hasDerivAt_exp_neg t).smul_const _]

private lemma hasDerivAt_expDecayVel (i : Fin 2) (t : ℝ) :
    HasDerivAt (expDecayVel i) (∑ j ∈ Finset.univ.erase i,
      ((1 : ℝ) * pointwiseCommRate 2 (fun _ ↦ (1 + Real.exp 1)⁻¹) (fun _ ↦ 1)
        expDecayPos i j t) • (expDecayVel j (t - 1) - expDecayVel i t)) t := by
  have hexp : Real.exp (-(t - 1)) = Real.exp 1 * Real.exp (-t) := by
    rw [show -(t - 1) = 1 + -t by ring, Real.exp_add]
  have hne : (1 : ℝ) + Real.exp 1 ≠ 0 := by positivity
  rcases eq_zero_or_one_fin_two i with rfl | rfl
  · rw [erase_zero_fin_two, Finset.sum_singleton, pointwiseCommRate_apply, expDecayVel_one,
      expDecayVel_zero, hexp, ← sub_smul, smul_smul, show (1 : ℝ) * ((((2 : ℕ) : ℝ) - 1)⁻¹ *
        (1 + Real.exp 1)⁻¹) * (-(Real.exp 1 * Real.exp (-t)) - Real.exp (-t)) =
        -Real.exp (-t) by push_cast; field_simp [hne]; ring]
    exact (hasDerivAt_exp_neg t).smul_const _
  · rw [erase_one_fin_two, Finset.sum_singleton, pointwiseCommRate_apply, expDecayVel_zero,
      expDecayVel_one, hexp, ← sub_smul, smul_smul, show (1 : ℝ) * ((((2 : ℕ) : ℝ) - 1)⁻¹ *
        (1 + Real.exp 1)⁻¹) * (Real.exp 1 * Real.exp (-t) - -Real.exp (-t)) =
        Real.exp (-t) by push_cast; field_simp [hne]; ring]
    exact ((hasDerivAt_exp_neg t).neg.congr_deriv (neg_neg _)).smul_const _

/-- The exponentially decaying trajectory `(expDecayPos, expDecayVel)` solves the velocity-aligned
pointwise-delayed Cucker-Smale system with strictly positive constant delay $\tau(t) = 1$,
constant influence $\psi \equiv (1 + e)^{-1}$, and constant weight $\alpha \equiv 1$. -/
theorem isPointwiseDelaySol_expDecayPos :
    IsPointwiseDelaySol 1 (fun _ ↦ 1) (fun _ ↦ (1 + Real.exp 1)⁻¹) (fun _ ↦ 1)
      expDecayPos expDecayVel expDecayPos expDecayVel := by
  refine IsPointwiseDelaySol.of_hasDerivAt (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun i ↦ (continuous_expDecayPos i).continuousOn)
    (fun i ↦ (continuous_expDecayVel i).continuousOn)
    (fun i t _ ↦ hasDerivAt_expDecayPos i t) (fun i t _ ↦ hasDerivAt_expDecayVel i t)
    fun i T' _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hlag : ContinuousOn (fun t : ℝ ↦ t - 1) (Icc 0 T') := continuousOn_id.sub continuousOn_const
  have hrate : ContinuousOn (fun t ↦ (1 : ℝ) *
      pointwiseCommRate 2 (fun _ ↦ (1 + Real.exp 1)⁻¹) (fun _ ↦ 1) expDecayPos i j t)
      (Icc 0 T') := by
    simp only [pointwiseCommRate_apply]; exact continuousOn_const
  exact (hrate.smul (((continuous_expDecayVel j).comp_continuousOn hlag).sub
    (continuous_expDecayVel i).continuousOn)).integrableOn_Icc

private lemma norm_sub_expDecayVel_zero_one (t : ℝ) :
    ‖expDecayVel 0 t - expDecayVel 1 t‖ = 2 * Real.exp (-t) := by
  rw [expDecayVel_zero, expDecayVel_one, norm_sub_smul_single_zero_one,
    show Real.exp (-t) - -Real.exp (-t) = 2 * Real.exp (-t) by ring,
    abs_of_pos (by positivity)]

private lemma velDiam_expDecayVel_eq (t : ℝ) : velDiam expDecayVel t = 2 * Real.exp (-t) := by
  refine le_antisymm ((velDiam_le_iff (by positivity)).mpr fun i j ↦ ?_)
    (norm_sub_expDecayVel_zero_one t ▸ norm_sub_le_velDiam expDecayVel t 0 1)
  rcases eq_zero_or_one_fin_two i with rfl | rfl <;> rcases eq_zero_or_one_fin_two j with rfl | rfl
  · rw [sub_self, norm_zero]; positivity
  · rw [norm_sub_expDecayVel_zero_one]
  · rw [norm_sub_rev, norm_sub_expDecayVel_zero_one]
  · rw [sub_self, norm_zero]; positivity

/-- There exists a smooth two-agent one-dimensional solution of `IsPointwiseDelaySol` with strictly
positive constant delay $\tau(t) = 1 = \bar\tau$ satisfying all hypotheses of the pointwise-delayed
flocking theorem and entering the nonnegative scalar-projection branch at $n = 2$, for which the
intended $-K T$ contraction estimate holds while the $+K T$ sign variant fails. -/
theorem exists_pos_delay_pointwiseSol_violating_printed_secondestimate :
    ∃ (τ_bar T α_tilde : ℝ) (τ ψ α : ℝ → ℝ)
      (x₀ v₀ x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < τ_bar ∧ ContinuousOn τ (Ici 0) ∧ (∀ t ≥ 0, 0 < τ t) ∧ (∀ t ≥ 0, τ t ∈ Icc 0 τ_bar) ∧
      Continuous ψ ∧ (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ∧
      AEStronglyMeasurable α (volume.restrict (Ici 0)) ∧ (∀ t ≥ 0, α t ∈ Icc 0 1) ∧
      IsPersistentlyExcited τ_bar T α_tilde α ∧
      (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) ∧ (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) ∧
      IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v ∧
      0 < velDiam v (2 * T) ∧ velDiam v (2 * T) = ‖v 0 (2 * T) - v 1 (2 * T)‖ ∧
      (‖v 0 (2 * T) - v 1 (2 * T)‖)⁻¹ • (v 0 (2 * T) - v 1 (2 * T)) =
        EuclideanSpace.single 0 1 ∧
      (∀ s ∈ Icc (2 * T - T - τ_bar) (2 * T),
        0 ≤ ⟪v 0 s - v 1 s, EuclideanSpace.single 0 1⟫_ℝ) ∧
      velDiam v (2 * T) ≤
        (1 - Real.exp (-influenceSup ψ * T) * commLowerBound ψ τ_bar x v (2 * T) * α_tilde) *
          genVelDiam v τ_bar T 1 ∧
      ¬ (velDiam v (2 * T) ≤
        (1 - Real.exp (influenceSup ψ * T) * commLowerBound ψ τ_bar x v (2 * T) * α_tilde) *
          genVelDiam v τ_bar T 1) := by
  let cψ : ℝ := (1 + Real.exp 1)⁻¹
  let T : ℝ := 2 * (1 + Real.exp 1)
  have hcψ_pos : 0 < cψ := by dsimp only [cψ]; positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have h1_ne : (1 : ℝ) + Real.exp 1 ≠ 0 := by positivity
  have hcψT : cψ * T = 2 := by dsimp only [cψ, T]; field_simp [h1_ne]
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hD1_low : 2 * Real.exp (-(T - 1)) ≤ genVelDiam expDecayVel 1 T 1 := by
    have hmem : T - 1 ∈ Icc (((1 : ℕ) : ℝ) * T - 1) (((1 : ℕ) : ℝ) * T) :=
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    simpa only [norm_sub_expDecayVel_zero_one] using
      norm_sub_le_genVelDiam_mem (i := 0) (j := 1)
        (fun k ↦ (continuous_expDecayVel k).continuousOn) hmem hmem
  refine ⟨1, T, T, fun _ ↦ 1, fun _ ↦ cψ, fun _ ↦ 1,
    expDecayPos, expDecayVel, expDecayPos, expDecayVel, zero_lt_one, continuousOn_const,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, continuous_const,
    fun _ ↦ hcψ_pos, isBounded_range_const cψ, tendsto_integral_runningMin_const hcψ_pos,
    aestronglyMeasurable_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    ⟨hT_pos, by dsimp only [T]; linarith [Real.exp_pos 1], hT_pos, fun t _ ↦ by simp⟩,
    fun i ↦ (continuous_expDecayPos i).continuousOn,
    fun i ↦ (continuous_expDecayVel i).continuousOn, isPointwiseDelaySol_expDecayPos,
    by rw [velDiam_expDecayVel_eq]; positivity,
    by rw [velDiam_expDecayVel_eq, norm_sub_expDecayVel_zero_one], ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_expDecayVel_zero_one, expDecayVel_zero, expDecayVel_one, ← sub_smul, smul_smul,
      show (2 * Real.exp (-(2 * T)))⁻¹ * (Real.exp (-(2 * T)) - -Real.exp (-(2 * T))) = 1 by
        have hpos : 0 < Real.exp (-(2 * T)) := Real.exp_pos _
        field_simp [hpos.ne']; ring,
      one_smul]
  · intro s _
    rw [expDecayVel_zero, expDecayVel_one, ← sub_smul, real_inner_smul_left,
      inner_single_zero_one_self, mul_one]
    linarith [Real.exp_pos (-s)]
  · rw [velDiam_expDecayVel_eq, influenceSup_const hcψ_pos.le,
      commLowerBound_const cψ zero_le_one, neg_mul, hcψT, mul_assoc, hcψT]
    have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; norm_num; exact hexp2
    have hT_le : -(T + 1) ≤ -2 := by dsimp only [T]; linarith [Real.exp_pos 1]
    have hexp_T1 : Real.exp (-(T + 1)) ≤ 1 - Real.exp (-2) * 2 :=
      (Real.exp_le_exp.mpr hT_le).trans (by linarith)
    calc 2 * Real.exp (-(2 * T))
      _ = Real.exp (-(T + 1)) * (2 * Real.exp (-(T - 1))) := by
          rw [mul_left_comm (Real.exp (-(T + 1))), ← Real.exp_add]; dsimp only [T]; congr 2; ring
      _ ≤ (1 - Real.exp (-2) * 2) * (2 * Real.exp (-(T - 1))) :=
          mul_le_mul_of_nonneg_right hexp_T1 (by positivity)
      _ ≤ (1 - Real.exp (-2) * 2) * genVelDiam expDecayVel 1 T 1 :=
          mul_le_mul_of_nonneg_left hD1_low (by linarith)
  · rw [velDiam_expDecayVel_eq, influenceSup_const hcψ_pos.le,
      commLowerBound_const cψ zero_le_one, hcψT, mul_assoc, hcψT, not_le]
    have hD1_pos : 0 < genVelDiam expDecayVel 1 T 1 :=
      (show 0 < 2 * Real.exp (-(T - 1)) by positivity).trans_le hD1_low
    exact (mul_neg_of_neg_of_pos (by linarith) hD1_pos).trans (by positivity)

end PrintedSecondEstimateCounterexample

section UnscaledLim2Counterexample

/-- Two-agent one-dimensional stationary separated position trajectory
$x_0(t) = 0$, $x_1(t) = e_0$. -/
noncomputable def sepStatPos : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1) :=
  ![0, fun _ ↦ EuclideanSpace.single 0 1]

theorem sepStatPos_def : sepStatPos = ![0, fun _ ↦ EuclideanSpace.single 0 1] := rfl
@[simp, grind =] theorem sepStatPos_zero (t : ℝ) : sepStatPos 0 t = 0 := rfl
@[simp, grind =] theorem sepStatPos_one (t : ℝ) : sepStatPos 1 t = EuclideanSpace.single 0 1 := rfl

/-- The stationary separated trajectory `(sepStatPos, 0)` solves `IsPointwiseDelaySol` with
strictly positive constant delay $\tau(t) = 1$, constant influence $\psi \equiv 1$, and constant
weight $\alpha \equiv 1$. -/
theorem isPointwiseDelaySol_sepStatPos :
    IsPointwiseDelaySol 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) sepStatPos 0 sepStatPos 0 := by
  refine IsPointwiseDelaySol.of_hasDerivAt (fun _ _ _ ↦ ⟨rfl, rfl⟩)
    (fun i ↦ by rcases eq_zero_or_one_fin_two i with rfl | rfl <;> exact continuousOn_const)
    (fun _ ↦ continuousOn_const)
    (fun i t _ ↦ by
      rcases eq_zero_or_one_fin_two i with rfl | rfl
      · exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))
      · exact hasDerivAt_const t (EuclideanSpace.single 0 1))
    (fun i t _ ↦ by
      simp only [Pi.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1)))
    fun _ _ _ ↦ by
      simp only [Pi.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
      exact integrableOn_zero

private lemma posDiam_sepStatPos (t : ℝ) : posDiam sepStatPos t = 1 := by
  refine le_antisymm ((posDiam_le_iff zero_le_one).mpr fun i j ↦ ?_) ?_
  · rcases eq_zero_or_one_fin_two i with rfl | rfl <;>
      rcases eq_zero_or_one_fin_two j with rfl | rfl <;> simp
  · simpa using norm_sub_le_posDiam sepStatPos t 1 0

private lemma initVelSup_zero_fin_two :
    initVelSup (0 : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)) 1 = 0 := by
  refine le_antisymm ?_ (initVelSup_nonneg _ 1); rw [initVelSup_def]
  have hne : (Set.univ ×ˢ Icc (-1 : ℝ) 0 : Set (Fin 2 × ℝ)).Nonempty :=
    ⟨(0, 0), trivial, by norm_num, le_rfl⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨_, _, rfl⟩; simp

private lemma initPosOsc_sepStatPos : initPosOsc sepStatPos 1 = 0 := by
  refine le_antisymm ?_ (initPosOsc_nonneg sepStatPos 1); rw [initPosOsc_def]
  have hne : (Set.univ ×ˢ (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 0) :
      Set (Fin 2 × (ℝ × ℝ))).Nonempty :=
    ⟨(0, (0, 0)), trivial, ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨⟨i, _⟩, _, rfl⟩
  rcases eq_zero_or_one_fin_two i with rfl | rfl <;> simp

private lemma genVelDiam_zero_fin_two (n : ℕ) :
    genVelDiam (0 : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)) 1 1 n = 0 :=
  le_antisymm ((genVelDiam_le_iff (by decide) zero_le_one
    (fun _ ↦ continuousOn_const)).mpr fun _ _ _ _ _ _ ↦ by simp) (genVelDiam_nonneg _ 1 1 n)

/-- There exists a stationary separated two-agent one-dimensional solution of `IsPointwiseDelaySol`
with strictly positive constant delay $\tau(t) = 1 = \bar\tau$ satisfying all hypotheses of the
pointwise-delayed flocking theorem, for which the $e^{-K T} / 3$-weighted integral bounds at both
$t = 2 T$ and the supremum limit hold while the unscaled $1 / 3$-weighted bounds fail. -/
theorem exists_pos_delay_pointwiseSol_violating_unscaled_lim2 :
    ∃ (τ_bar T α_tilde : ℝ) (τ ψ α : ℝ → ℝ)
      (x₀ v₀ x v : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 1)),
      0 < τ_bar ∧ ContinuousOn τ (Ici 0) ∧ (∀ t ≥ 0, 0 < τ t) ∧ (∀ t ≥ 0, τ t ∈ Icc 0 τ_bar) ∧
      Continuous ψ ∧ (∀ r, 0 < ψ r) ∧ Bornology.IsBounded (Set.range ψ) ∧
      Tendsto (fun R ↦ ∫ x in (0 : ℝ)..R, runningMin ψ x) atTop atTop ∧
      AEStronglyMeasurable α (volume.restrict (Ici 0)) ∧ (∀ t ≥ 0, α t ∈ Icc 0 1) ∧
      IsPersistentlyExcited τ_bar T α_tilde α ∧
      (∀ i, ContinuousOn (x₀ i) (Icc (-τ_bar) 0)) ∧ (∀ i, ContinuousOn (v₀ i) (Icc (-τ_bar) 0)) ∧
      IsPointwiseDelaySol τ_bar τ ψ α x₀ v₀ x v ∧
      BddAbove (posDiam x '' Ici (-τ_bar)) ∧
      (Real.exp (-influenceSup ψ * T) / 3) *
        (∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          runningMaxPosDiam x τ_bar (3 * (2 * T) + 2 * T)),
          min (Real.exp (-influenceSup ψ * (T + τ_bar)))
            (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)) ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T) ∧
      (Real.exp (-influenceSup ψ * T) / 3) *
        (∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          sSup (posDiam x '' Ici (-τ_bar))),
          min (Real.exp (-influenceSup ψ * (T + τ_bar)))
            (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)) ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T) ∧
      ¬ ((1 / 3 : ℝ) *
        (∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          runningMaxPosDiam x τ_bar (3 * (2 * T) + 2 * T)),
          min (Real.exp (-influenceSup ψ * (T + τ_bar)))
            (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)) ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T)) ∧
      ¬ ((1 / 3 : ℝ) *
        (∫ r in (0 : ℝ)..(τ_bar * initVelSup v τ_bar + initPosOsc x τ_bar +
          sSup (posDiam x '' Ici (-τ_bar))),
          min (Real.exp (-influenceSup ψ * (T + τ_bar)))
            (Real.exp (-influenceSup ψ * T) * α_tilde * runningMin ψ r)) ≤
        lyapunovFunctional ψ τ_bar T α_tilde x v (2 * T)) := by
  have hpos_eq : posDiam sepStatPos = fun _ ↦ (1 : ℝ) := funext posDiam_sepStatPos
  have hrm8 : runningMaxPosDiam sepStatPos 1 (3 * (2 * 1) + 2 * 1) = 1 := by
    rw [runningMaxPosDiam_def, hpos_eq,
      Nonempty.image_const (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 3 * (2 * 1) + 2 * 1)),
      csSup_singleton]
  have hsup : sSup (posDiam sepStatPos '' Ici (-1 : ℝ)) = 1 := by
    rw [hpos_eq, Nonempty.image_const nonempty_Ici, csSup_singleton]
  have hint_val : (∫ r in (0 : ℝ)..1,
      min (Real.exp (-influenceSup (fun _ ↦ (1 : ℝ)) * (1 + 1)))
        (Real.exp (-influenceSup (fun _ ↦ (1 : ℝ)) * 1) * 1 *
          runningMin (fun _ ↦ (1 : ℝ)) r)) = Real.exp (-2) := by
    rw [influenceSup_const zero_le_one]
    have hcongr : ∀ r ∈ uIcc (0 : ℝ) 1,
        min (Real.exp (-1 * (1 + 1))) (Real.exp (-1 * 1) * 1 * runningMin (fun _ ↦ (1 : ℝ)) r) =
          Real.exp (-2) := fun r hr ↦ by
      rw [uIcc_of_le zero_le_one] at hr
      rw [runningMin_eq_of_antitoneOn (antitone_const.antitoneOn (Ici 0)) hr.1]
      norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; simp
  have hE2 : lyapunovEnergy (fun _ ↦ 1) 1 1 1 sepStatPos 0 (2 * 1) = 0 := by
    rw [lyapunovEnergy_def, ite_eq_right (by norm_num)]; dsimp only
    rw [genVelDiam_zero_fin_two, zero_mul]
  have hW2 : lyapunovFunctional (fun _ ↦ 1) 1 1 1 sepStatPos 0 (2 * 1) =
      (Real.exp (-1) / 3) * Real.exp (-2) := by
    rw [lyapunovFunctional_def, hE2, initVelSup_zero_fin_two, initPosOsc_sepStatPos, hrm8]
    simp only [mul_zero, add_zero, zero_add]
    rw [hint_val, influenceSup_const zero_le_one]; norm_num
  have hstrict : (Real.exp (-1) / 3) * Real.exp (-2) < (1 / 3) * Real.exp (-2) :=
    mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num))
      (Real.exp_pos (-2))
  refine ⟨1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, sepStatPos, 0, sepStatPos, 0,
    zero_lt_one, continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    continuous_const, fun _ ↦ zero_lt_one, isBounded_range_const 1,
    tendsto_integral_runningMin_const zero_lt_one, aestronglyMeasurable_const,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    isPersistentlyExcited_of_ae_eq_one zero_lt_one (Eventually.of_forall fun _ ↦ rfl),
    fun i ↦ by rcases eq_zero_or_one_fin_two i with rfl | rfl <;> exact continuousOn_const,
    fun _ ↦ continuousOn_const, isPointwiseDelaySol_sepStatPos,
    ⟨1, by rintro _ ⟨_, _, rfl⟩; rw [posDiam_sepStatPos]⟩, ?_, ?_, ?_, ?_⟩
  · rw [hW2, initVelSup_zero_fin_two, initPosOsc_sepStatPos, hrm8]
    simp only [mul_zero, add_zero, zero_add]
    rw [hint_val, influenceSup_const zero_le_one, neg_one_mul]
  · rw [hW2, initVelSup_zero_fin_two, initPosOsc_sepStatPos, hsup]
    simp only [mul_zero, add_zero, zero_add]
    rw [hint_val, influenceSup_const zero_le_one, neg_one_mul]
  · rw [hW2, initVelSup_zero_fin_two, initPosOsc_sepStatPos, hrm8]
    simp only [mul_zero, add_zero, zero_add]; rw [hint_val, not_le]; exact hstrict
  · rw [hW2, initVelSup_zero_fin_two, initPosOsc_sepStatPos, hsup]
    simp only [mul_zero, add_zero, zero_add]; rw [hint_val, not_le]; exact hstrict

end UnscaledLim2Counterexample

end Papers.arxiv_2501_17743
