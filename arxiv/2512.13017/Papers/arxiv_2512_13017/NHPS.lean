module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.Tractability
public import Papers.arxiv_2512_13017.ExactPenalty
public import Papers.arxiv_2512_13017.Recurrence

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Nested Hinge-Proximal SGD (N-HPS): Subproblem Exact Penalty, Inner Contraction, and Schedule

Formalization of the constrained proximal subproblem, adaptive exact penalty equivalence,
inner-loop hinge-proximal gradient contraction, and outer-loop schedules and
trajectories of Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal Stochastic
Gradient Methods for Convex Optimization with Functional Constraints* (`arXiv:2512.13017`), proved
under standard Lean axioms. For the last-iterate convergence rates and
feasibility specialization (Supplementary Section D), see `Papers.arxiv_2512_13017.NHPSRates`.

## Main declarations

* `Papers.arxiv_2512_13017.nhpsSubproblemPoint`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_mem_and_ne_top`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_le_zero`,
  `Papers.arxiv_2512_13017.h_nhpsSubproblemPoint_ne_top`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_strong_convex_ineq`: exact single-constraint
  proximal subproblem point and its `1 / η`-strong convexity inequality.
* `Papers.arxiv_2512_13017.nhpsPenaltyParam`,
  `Papers.arxiv_2512_13017.nhpsAdaptivePenaltyParam`,
  `Papers.arxiv_2512_13017.nhpsAdaptiveRegBound`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_reg_sub_le`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_isMinOn_penalizedObj`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_isMinOn_penalizedObj_of_le`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_isMinOn_penalizedObj_zero_reg`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_isMinOn_penalizedObj_erealIndicator`,
  `Papers.arxiv_2512_13017.nhpsSubproblemPoint_penalized_strong_convex_ineq`,
  `Papers.arxiv_2512_13017.exists_nhps_unbounded_reg_penalty_counterexample`: exact hinge-penalty
  equivalence for the subproblem under regularizer-variation control (with duality bound
  `nhpsSubproblemPoint_reg_sub_le`) and a counterexample showing
  `γ_t = ‖z_t - xTil‖^2 / (2 η_t ν)` alone can fail when `h(xTil) > h(y_t)`.
* `Papers.arxiv_2512_13017.nhpsBeta`, `Papers.arxiv_2512_13017.nhpsAdaptiveBeta`,
  `Papers.arxiv_2512_13017.nhpsInnerStep`, `Papers.arxiv_2512_13017.nhpsInnerLoop`,
  `Papers.arxiv_2512_13017.nhpsInnerStep_contract`,
  `Papers.arxiv_2512_13017.nhpsInnerLoop_contract`,
  `Papers.arxiv_2512_13017.nhpsInnerLoop_contract_of_adaptivePenaltyParam`,
  `Papers.arxiv_2512_13017.nhpsInnerLoop_contract_of_penaltyParam`: inner-loop hinge-proximal
  gradient descent and linear contraction rate `((1 - β_t) / (1 + β_t)) ^ τ_t`.
* `Papers.arxiv_2512_13017.nhpsStepsize`, `Papers.arxiv_2512_13017.nhpsOmega`,
  `Papers.arxiv_2512_13017.nhpsInnerIters`, `Papers.arxiv_2512_13017.nhpsAdaptiveInnerIters`,
  `Papers.arxiv_2512_13017.nhpsOuterStep`, `Papers.arxiv_2512_13017.nhpsTraj`,
  `Papers.arxiv_2512_13017.nhpsTotalInnerIters`,
  `Papers.arxiv_2512_13017.h_nhpsOuterStep_ne_top`,
  `Papers.arxiv_2512_13017.h_nhpsTraj_ne_top`: diminishing outer-loop schedule, adaptive and
  non-adaptive inner-loop iteration budgets, trajectory definitions, and effective-domain
  invariance.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 5 (`\eqref{zsproblem}`–`\eqref{nhpsupdate}`, lines 636–655): `nhpsSubproblemPoint`,
  `nhpsPenaltyParam`, `nhpsAdaptivePenaltyParam`, `nhpsAdaptiveRegBound`,
  `nhpsSubproblemPoint_reg_sub_le`, `nhpsSubproblemPoint_isMinOn_penalizedObj`,
  `nhpsSubproblemPoint_isMinOn_penalizedObj_of_le`, `nhpsInnerStep`.
* Algorithm `\label{algo:NHPS}` (lines 658–674): `nhpsOuterStep`, `nhpsTraj`,
  `nhpsTotalInnerIters`.
* Lemma `\label{contract}` (`\eqref{eq:contract}`, lines 679–720): `nhpsBeta`, `nhpsAdaptiveBeta`,
  `nhpsInnerLoop`, `nhpsInnerStep_contract`, `nhpsInnerLoop_contract`,
  `nhpsInnerLoop_contract_of_adaptivePenaltyParam`, `nhpsInnerLoop_contract_of_penaltyParam`.
* Theorem `\label{nhps-thm}` (`\eqref{nthm-proof1}`–`\eqref{nhps-sfo}`, lines 722–812, parameter
  and schedule bounds): `nhpsStepsize`, `nhpsOmega`, `nhpsInnerIters`, `nhpsAdaptiveInnerIters`,
  `pow_nhpsBeta_nhpsInnerIters_le`, `pow_nhpsAdaptiveBeta_nhpsAdaptiveInnerIters_le`.

## Formalization notes

* Section 5 (lines 651–654) bounds the subproblem dual multiplier by
  `‖z_t - xTil‖^2 / (2 η_t ν)`, omitting the regularizer difference `(h(xTil) - h(y_t)) / ν`.
  This holds whenever `h(xTil) ≤ h(y_t)` (including `h = 0` and indicator functions of sets
  containing `xTil`), and more generally with `nhpsAdaptivePenaltyParam` when
  `h(xTil) - h(y_t) ≤ Bh`, but can fail when `h(xTil) > h(y_t)`, as shown by
  `exists_nhps_unbounded_reg_penalty_counterexample`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Constrained Proximal Subproblem, Exact Penalty, and Penalty Witness -/

section SubproblemDefs

variable {H : Type*} [NormedAddCommGroup H] {m : ℕ}

/-- Exact single-constraint proximal subproblem point
`y_t(z, j) = argmin_{u : g j u ≤ 0} (1 / (2 * η)) * ‖z - u‖^2 + h u`, defined via
`TauCeti.proximalMap` of `u ↦ h u + TauCeti.erealIndicator (constraintFeasibleSet g j) u`. -/
def nhpsSubproblemPoint (h : H → EReal) (g : Fin m → H → ℝ) (j : Fin m) (η : ℝ≥0) (z : H) : H :=
  TauCeti.proximalMap (fun u ↦ h u + TauCeti.erealIndicator (constraintFeasibleSet g j) u) η z

/-- Defining formula for `nhpsSubproblemPoint`. -/
theorem nhpsSubproblemPoint_def (h : H → EReal) (g : Fin m → H → ℝ) (j : Fin m) (η : ℝ≥0)
    (z : H) :
    nhpsSubproblemPoint h g j η z =
      TauCeti.proximalMap
        (fun u ↦ h u + TauCeti.erealIndicator (constraintFeasibleSet g j) u) η z := rfl

/-- Adaptive single-constraint penalty parameter `‖z - xTil‖ ^ 2 / (2 * η * ν)` when `h` does not
decrease from `xTil` to the subproblem minimizer. -/
def nhpsPenaltyParam (z xTil : H) (η : ℝ≥0) (ν : ℝ) : ℝ :=
  ‖z - xTil‖ ^ 2 / (2 * (η : ℝ) * ν)

/-- Defining formula for `nhpsPenaltyParam`. -/
theorem nhpsPenaltyParam_def (z xTil : H) (η : ℝ≥0) (ν : ℝ) :
    nhpsPenaltyParam z xTil η ν = ‖z - xTil‖ ^ 2 / (2 * (η : ℝ) * ν) := rfl

/-- `nhpsPenaltyParam` is nonnegative whenever `0 ≤ ν`. -/
theorem nhpsPenaltyParam_nonneg (z xTil : H) (η : ℝ≥0) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ nhpsPenaltyParam z xTil η ν := by rw [nhpsPenaltyParam_def]; positivity

/-- General adaptive single-constraint penalty parameter `(‖z - xTil‖ ^ 2 + 2 * η * Bh) /
(2 * η * ν)` accounting for a regularizer variation bound `(h xTil).toReal - (h y).toReal ≤ Bh`. -/
def nhpsAdaptivePenaltyParam (z xTil : H) (η : ℝ≥0) (ν Bh : ℝ) : ℝ :=
  (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) / (2 * (η : ℝ) * ν)

/-- Defining formula for `nhpsAdaptivePenaltyParam`. -/
theorem nhpsAdaptivePenaltyParam_def (z xTil : H) (η : ℝ≥0) (ν Bh : ℝ) :
    nhpsAdaptivePenaltyParam z xTil η ν Bh =
      (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) / (2 * (η : ℝ) * ν) := rfl

/-- At `Bh = 0`, `nhpsAdaptivePenaltyParam` reduces to `nhpsPenaltyParam`. -/
@[simp, grind =]
theorem nhpsAdaptivePenaltyParam_zero (z xTil : H) (η : ℝ≥0) (ν : ℝ) :
    nhpsAdaptivePenaltyParam z xTil η ν 0 = nhpsPenaltyParam z xTil η ν := by
  simp [nhpsAdaptivePenaltyParam_def, nhpsPenaltyParam_def]

/-- `nhpsAdaptivePenaltyParam` is nonnegative whenever `0 ≤ ν` and `0 ≤ Bh`. -/
theorem nhpsAdaptivePenaltyParam_nonneg (z xTil : H) (η : ℝ≥0) {ν Bh : ℝ}
    (hν : 0 ≤ ν) (hBh : 0 ≤ Bh) :
    0 ≤ nhpsAdaptivePenaltyParam z xTil η ν Bh := by rw [nhpsAdaptivePenaltyParam_def]; positivity

/-- Explicit regularizer-variation upper bound
`‖z - xTil‖ ^ 2 / (2 * η) + 2 * Btilde + 2 * η * Bstar` derived from strong duality at Slater
point `xTil` and subgradient optimality `vh ∈ ∂h(xStar)` with `‖vh‖ ^ 2 ≤ Bstar`. -/
def nhpsAdaptiveRegBound (η : ℝ≥0) (Btilde Bstar : ℝ) (z xTil : H) : ℝ :=
  ‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + 2 * Btilde + 2 * (η : ℝ) * Bstar

/-- Defining formula for `nhpsAdaptiveRegBound`. -/
theorem nhpsAdaptiveRegBound_def (η : ℝ≥0) (Btilde Bstar : ℝ) (z xTil : H) :
    nhpsAdaptiveRegBound η Btilde Bstar z xTil =
      ‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + 2 * Btilde + 2 * (η : ℝ) * Bstar := rfl

/-- `nhpsAdaptiveRegBound` is nonnegative whenever `0 ≤ Btilde` and `0 ≤ Bstar`. -/
theorem nhpsAdaptiveRegBound_nonneg (η : ℝ≥0) {Btilde Bstar : ℝ} (hBtilde : 0 ≤ Btilde)
    (hBstar : 0 ≤ Bstar) (z xTil : H) :
    0 ≤ nhpsAdaptiveRegBound η Btilde Bstar z xTil := by
  rw [nhpsAdaptiveRegBound_def]; positivity

/-- Combined numerator term `‖z - xTil‖ ^ 2 + 2 * η * nhpsAdaptiveRegBound η Btilde Bstar z xTil`
simplifies to `2 * ‖z - xTil‖ ^ 2 + 4 * η * Btilde + 4 * η ^ 2 * Bstar` for `0 < η`. -/
theorem norm_sq_add_two_mul_nhpsAdaptiveRegBound {η : ℝ≥0} (hη : 0 < η) (Btilde Bstar : ℝ)
    (z xTil : H) :
    ‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * nhpsAdaptiveRegBound η Btilde Bstar z xTil =
      2 * ‖z - xTil‖ ^ 2 + 4 * (η : ℝ) * Btilde + 4 * (η : ℝ) ^ 2 * Bstar := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  rw [nhpsAdaptiveRegBound_def]
  field_simp [hη_pos.ne']; ring

end SubproblemDefs

private lemma isProper_add_erealIndicator {H : Type*} {C : Set H} {h : H → EReal}
    (hh : TauCeti.IsProper h) (hfeas : ∃ x₀ ∈ C, h x₀ ≠ ⊤) :
    TauCeti.IsProper (fun x ↦ h x + TauCeti.erealIndicator C x) := by
  obtain ⟨x₀, hx₀C, hx₀_top⟩ := hfeas
  exact TauCeti.isProper_iff.2
    ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hh.ne_bot x, TauCeti.erealIndicator_ne_bot C x⟩,
      x₀, by simp only [TauCeti.erealIndicator_of_mem hx₀C, add_zero]; exact hx₀_top⟩

private lemma convex_epigraph_add_erealIndicator {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {C : Set H} {h : H → EReal} (hbot : ∀ x, h x ≠ ⊥)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hC_conv : Convex ℝ C) :
    Convex ℝ {p : H × ℝ | h p.1 + TauCeti.erealIndicator C p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hpC : p.1 ∈ C := not_not.1 fun ht ↦
    EReal.coe_ne_top p.2 (top_le_iff.1 ((by
      rw [TauCeti.erealIndicator_of_notMem ht, EReal.add_top_of_ne_bot (hbot p.1)] :
      h p.1 + TauCeti.erealIndicator C p.1 = ⊤) ▸ hp))
  have hqC : q.1 ∈ C := not_not.1 fun ht ↦
    EReal.coe_ne_top q.2 (top_le_iff.1 ((by
      rw [TauCeti.erealIndicator_of_notMem ht, EReal.add_top_of_ne_bot (hbot q.1)] :
      h q.1 + TauCeti.erealIndicator C q.1 = ⊤) ▸ hq))
  rw [TauCeti.erealIndicator_of_mem hpC, add_zero] at hp
  rw [TauCeti.erealIndicator_of_mem hqC, add_zero] at hq
  rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
    TauCeti.erealIndicator_of_mem (hC_conv hpC hqC ha hb hab), add_zero]
  exact hh_conv hp hq ha hb hab

private lemma lowerSemicontinuous_add_erealIndicator {H : Type*} [TopologicalSpace H]
    {C : Set H} {h : H → EReal} (hh_lsc : LowerSemicontinuous h)
    (hbot : ∀ x, h x ≠ ⊥) (hC_closed : IsClosed C) :
    LowerSemicontinuous (fun x ↦ h x + TauCeti.erealIndicator C x) := by
  intro x y hy
  dsimp only at hy
  by_cases hx : x ∈ C
  · rw [TauCeti.erealIndicator_of_mem hx, add_zero] at hy
    filter_upwards [hh_lsc x y hy] with z hz
    by_cases hzC : z ∈ C
    · rwa [TauCeti.erealIndicator_of_mem hzC, add_zero]
    · rw [TauCeti.erealIndicator_of_notMem hzC, EReal.add_top_of_ne_bot (hbot z)]
      exact hy.trans_le le_top
  · rw [TauCeti.erealIndicator_of_notMem hx, EReal.add_top_of_ne_bot (hbot x)] at hy
    filter_upwards [hC_closed.isOpen_compl.mem_nhds hx] with z hz
    rwa [TauCeti.erealIndicator_of_notMem hz, EReal.add_top_of_ne_bot (hbot z)]

private lemma strongConvexOn_norm_sub_sq_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ≥0} (hη : 0 < η) (z : H) :
    StrongConvexOn univ ((η : ℝ)⁻¹) (fun u : H ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  refine strongConvexOn_iff_convex.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff (u : H) : ‖z - u‖ ^ 2 / (2 * (η : ℝ)) - (η : ℝ)⁻¹ / 2 * ‖u‖ ^ 2 =
      (η : ℝ)⁻¹ / 2 * (‖z‖ ^ 2 - 2 * ⟪z, u⟫_ℝ) := by
    rw [norm_sub_sq_real]; field_simp [hη_pos.ne']; ring
  rw [hdiff, hdiff, hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : ‖z‖ ^ 2 = (a + b) * ‖z‖ ^ 2 := by rw [hab, one_mul]
  nlinarith [inv_nonneg.2 hη_pos.le]

section SubproblemProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- On a Hilbert space, `nhpsSubproblemPoint h g j η z` is feasible for the `j`-th constraint and
lies in the effective domain `{u | h u ≠ ⊤}`. -/
theorem nhpsSubproblemPoint_mem_and_ne_top {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤)
    (hη : 0 < η) (z : H) :
    nhpsSubproblemPoint h g j η z ∈ constraintFeasibleSet g j ∧
      h (nhpsSubproblemPoint h g j η z) ≠ ⊤ := by
  have htop := TauCeti.apply_proximalMap_ne_top (isProper_add_erealIndicator hh_prop hfeas)
    (convex_epigraph_add_erealIndicator hh_prop.ne_bot hh_conv
      (convex_constraintFeasibleSet hg_conv))
    (lowerSemicontinuous_add_erealIndicator hh_lsc hh_prop.ne_bot
      (isClosed_constraintFeasibleSet hg_cont)) hη z
  rw [← nhpsSubproblemPoint_def] at htop
  exact ⟨not_not.1 fun ht ↦ htop (by
      rw [TauCeti.erealIndicator_of_notMem ht, EReal.add_top_of_ne_bot (hh_prop.ne_bot _)]),
    fun ht ↦ htop (by
      rw [ht, EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)])⟩

/-- Feasibility of `nhpsSubproblemPoint h g j η z`: `g j (nhpsSubproblemPoint h g j η z) ≤ 0`. -/
theorem nhpsSubproblemPoint_le_zero {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤)
    (hη : 0 < η) (z : H) :
    g j (nhpsSubproblemPoint h g j η z) ≤ 0 :=
  mem_constraintFeasibleSet_iff.1
    (nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z).1

/-- Effective-domain membership `h (nhpsSubproblemPoint h g j η z) ≠ ⊤`. -/
theorem h_nhpsSubproblemPoint_ne_top {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤)
    (hη : 0 < η) (z : H) :
    h (nhpsSubproblemPoint h g j η z) ≠ ⊤ :=
  (nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z).2

/-- **`1 / η`-strong convexity inequality for the constrained subproblem:** for every feasible
point `u` (`g j u ≤ 0`) with `h u ≠ ⊤`, `y = nhpsSubproblemPoint h g j η z` satisfies
`2 * η * (h y).toReal + ‖z - y‖ ^ 2 + ‖u - y‖ ^ 2 ≤ 2 * η * (h u).toReal + ‖z - u‖ ^ 2`. -/
theorem nhpsSubproblemPoint_strong_convex_ineq {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤)
    (hη : 0 < η) (z : H) {u : H} (hu_feas : g j u ≤ 0) (hu_top : h u ≠ ⊤) :
    let y := nhpsSubproblemPoint h g j η z
    2 * (η : ℝ) * (h y).toReal + ‖z - y‖ ^ 2 + ‖u - y‖ ^ 2 ≤
      2 * (η : ℝ) * (h u).toReal + ‖z - u‖ ^ 2 := by
  intro y
  have hprop := isProper_add_erealIndicator hh_prop hfeas
  have hconv :=
    convex_epigraph_add_erealIndicator hh_prop.ne_bot hh_conv (convex_constraintFeasibleSet hg_conv)
  have hlsc := lowerSemicontinuous_add_erealIndicator hh_lsc hh_prop.ne_bot
    (isClosed_constraintFeasibleSet hg_cont)
  have hmem := TauCeti.proximalMap_mem_moreauYosidaResolvent hprop hconv hlsc hη z
  have hprox :=
    TauCeti.apply_add_add_le_apply_add_of_mem_moreauYosidaResolvent hprop hconv hη hmem u
  rw [← nhpsSubproblemPoint_def] at hprox
  obtain ⟨hy_feas, hy_top⟩ :=
    nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z
  rw [TauCeti.erealIndicator_of_mem hy_feas,
    TauCeti.erealIndicator_of_mem (mem_constraintFeasibleSet_iff.2 hu_feas),
    add_zero, add_zero, ← EReal.coe_toReal hy_top (hh_prop.ne_bot y),
    ← EReal.coe_toReal hu_top (hh_prop.ne_bot u),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_ne : (2 : ℝ) * (η : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hprox (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hlhs : 2 * (η : ℝ) * ((h y).toReal + ‖z - y‖ ^ 2 / (2 * (η : ℝ)) +
      ‖u - y‖ ^ 2 / (2 * (η : ℝ))) =
      2 * (η : ℝ) * (h y).toReal + ‖z - y‖ ^ 2 + ‖u - y‖ ^ 2 := by field_simp [hη_ne]
  have hrhs : 2 * (η : ℝ) * ((h u).toReal + ‖z - u‖ ^ 2 / (2 * (η : ℝ))) =
      2 * (η : ℝ) * (h u).toReal + ‖z - u‖ ^ 2 := by field_simp [hη_ne]
  linarith

private lemma isMinOn_quad_constrained_nhpsSubproblemPoint {h : H → EReal}
    {g : Fin m → H → ℝ} {j : Fin m} {η : ℝ≥0} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_cont : Continuous (g j))
    (hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤) (hη : 0 < η) (z : H) :
    IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) h)
      (feasibleSet (fun _ : Fin 1 ↦ g j)) (nhpsSubproblemPoint h g j η z) := by
  set y := nhpsSubproblemPoint h g j η z
  obtain ⟨_, hy_top⟩ :=
    nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z
  intro u hu
  simp only [Set.mem_ofPred_eq]
  by_cases hu_top : h u = ⊤
  · simp only [constrainedObj_def, hu_top, EReal.coe_add_top]; exact le_top
  · have hsc := nhpsSubproblemPoint_strong_convex_ineq hh_prop hh_conv hh_lsc hg_conv hg_cont
      hfeas hη z ((mem_feasibleSet_iff.1 hu) 0) hu_top
    change 2 * (η : ℝ) * (h y).toReal + ‖z - y‖ ^ 2 + ‖u - y‖ ^ 2 ≤
      2 * (η : ℝ) * (h u).toReal + ‖z - u‖ ^ 2 at hsc
    rw [← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hy_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot y)),
      ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hu_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot u)),
      EReal.coe_le_coe_iff, constrainedObj_toReal hy_top (hh_prop.ne_bot y),
      constrainedObj_toReal hu_top (hh_prop.ne_bot u)]
    have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
    have hη_ne : (2 : ℝ) * (η : ℝ) ≠ 0 := by positivity
    have hdiv := div_le_div_of_nonneg_right hsc (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
    have hlhs : (2 * (η : ℝ) * (h y).toReal + ‖z - y‖ ^ 2 + ‖u - y‖ ^ 2) / (2 * (η : ℝ)) =
        ‖z - y‖ ^ 2 / (2 * (η : ℝ)) + (h y).toReal + ‖u - y‖ ^ 2 / (2 * (η : ℝ)) := by
      field_simp [hη_ne]; ring
    have hrhs : (2 * (η : ℝ) * (h u).toReal + ‖z - u‖ ^ 2) / (2 * (η : ℝ)) =
        ‖z - u‖ ^ 2 / (2 * (η : ℝ)) + (h u).toReal := by field_simp [hη_ne]; ring
    have hsq_nn : 0 ≤ ‖u - y‖ ^ 2 / (2 * (η : ℝ)) := by positivity
    linarith

/-- **Exact penalty sufficiency for the single-constraint subproblem:** if `xTil` is strictly
Slater feasible for constraint `j` (`g j xTil ≤ -ν < 0`) with `(h xTil).toReal - (h y).toReal ≤ Bh`
and `nhpsAdaptivePenaltyParam z xTil η ν Bh ≤ γ`, then `y = nhpsSubproblemPoint h g j η z` is an
unconstrained global minimizer of `u ↦ ‖z - u‖ ^ 2 / (2 * η) + penaltyComponent h γ g j u`. -/
theorem nhpsSubproblemPoint_isMinOn_penalizedObj {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} {ν Bh γ : ℝ} {xTil : H} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_cont : Continuous (g j))
    (hη : 0 < η) (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : g j xTil ≤ -ν) (z : H)
    (hBh : (h xTil).toReal - (h (nhpsSubproblemPoint h g j η z)).toReal ≤ Bh)
    (hγ : nhpsAdaptivePenaltyParam z xTil η ν Bh ≤ γ) :
    IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) (penaltyComponent h γ g j))
      univ (nhpsSubproblemPoint h g j η z) := by
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
    ⟨xTil, mem_constraintFeasibleSet_iff.2 (hxTil_slater.trans (neg_nonpos.2 hν.le)), hxTil_top⟩
  set y := nhpsSubproblemPoint h g j η z
  obtain ⟨hy_feas, hy_top⟩ :=
    nhpsSubproblemPoint_mem_and_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hf_conv : ConvexOn ℝ univ (fun u : H ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) :=
    strongConvexOn_zero.1 ((strongConvexOn_norm_sub_sq_div hη z).mono (inv_nonneg.2 hη_pos.le))
  have hgap : ‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + (h xTil).toReal -
      ‖z - y‖ ^ 2 / (2 * (η : ℝ)) - (h y).toReal ≤ ‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + Bh := by
    have hsq_nn : 0 ≤ ‖z - y‖ ^ 2 / (2 * (η : ℝ)) := by positivity
    linarith
  have hγ_slater : ((1 : ℕ) : ℝ) * ((‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + Bh) / ν) ≤ γ := by
    rw [nhpsAdaptivePenaltyParam_def] at hγ
    have hrew : ((1 : ℕ) : ℝ) * ((‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) + Bh) / ν) =
        (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) / (2 * (η : ℝ) * ν) := by
      field_simp [hη_pos.ne', hν.ne']; ring
    linarith
  have hpen := isMinOn_penalizedObj_of_slater (g := fun _ : Fin 1 ↦ g j)
    hf_conv hh_prop hh_conv (fun _ ↦ hg_conv) hν hxTil_top (fun _ ↦ hxTil_slater)
    (mem_feasibleSet_iff.2 fun _ ↦ mem_constraintFeasibleSet_iff.1 hy_feas) hy_top
    (isMinOn_quad_constrained_nhpsSubproblemPoint hh_prop hh_conv hh_lsc hg_conv hg_cont
      hfeas hη z) hgap hγ_slater
  have hobj_eq : penalizedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) h γ (fun _ : Fin 1 ↦ g j) =
      constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) (penaltyComponent h γ g j) := by
    ext u; simp [penalizedObj_def, penaltyAvg_def, constrainedObj_def, penaltyComponent_def]
  rwa [hobj_eq] at hpen

/-- Exact penalty sufficiency with `nhpsPenaltyParam` whenever `(h xTil).toReal ≤ (h y).toReal`. -/
theorem nhpsSubproblemPoint_isMinOn_penalizedObj_of_le {h : H → EReal} {g : Fin m → H → ℝ}
    {j : Fin m} {η : ℝ≥0} {ν γ : ℝ} {xTil : H} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_cont : Continuous (g j))
    (hη : 0 < η) (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : g j xTil ≤ -ν) (z : H)
    (hh_le : (h xTil).toReal ≤ (h (nhpsSubproblemPoint h g j η z)).toReal)
    (hγ : nhpsPenaltyParam z xTil η ν ≤ γ) :
    IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ))) (penaltyComponent h γ g j))
      univ (nhpsSubproblemPoint h g j η z) :=
  nhpsSubproblemPoint_isMinOn_penalizedObj hh_prop hh_conv hh_lsc hg_conv hg_cont hη hν
    hxTil_top hxTil_slater z (sub_nonpos.2 hh_le) (by simpa using hγ)

/-- Exact penalty sufficiency with `nhpsPenaltyParam` when `h = 0`. -/
theorem nhpsSubproblemPoint_isMinOn_penalizedObj_zero_reg {g : Fin m → H → ℝ} {j : Fin m}
    {η : ℝ≥0} {ν γ : ℝ} {xTil : H} (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hη : 0 < η) (hν : 0 < ν) (hxTil_slater : g j xTil ≤ -ν)
    (z : H) (hγ : nhpsPenaltyParam z xTil η ν ≤ γ) :
    IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ)))
        (penaltyComponent (fun _ : H ↦ (0 : EReal)) γ g j))
      univ (nhpsSubproblemPoint (fun _ : H ↦ (0 : EReal)) g j η z) :=
  nhpsSubproblemPoint_isMinOn_penalizedObj_of_le
    (TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩)
    (by
      have heq : {p : H × ℝ | (0 : EReal) ≤ p.2} = {p : H × ℝ | (0 : ℝ) ≤ p.2} := by
        ext p; simp [← EReal.coe_zero]
      exact heq.symm ▸ convex_halfSpace_ge ((LinearMap.snd ℝ H ℝ).isLinear) 0)
    lowerSemicontinuous_const hg_conv hg_cont hη hν (EReal.coe_ne_top 0) hxTil_slater z
    le_rfl hγ

/-- Exact penalty sufficiency with `nhpsPenaltyParam` when `h = TauCeti.erealIndicator K` with
`xTil ∈ K`. -/
theorem nhpsSubproblemPoint_isMinOn_penalizedObj_erealIndicator
    {K : Set H} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) {g : Fin m → H → ℝ}
    {j : Fin m} {η : ℝ≥0} {ν γ : ℝ} {xTil : H} (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hη : 0 < η) (hν : 0 < ν) (hxTil_K : xTil ∈ K)
    (hxTil_slater : g j xTil ≤ -ν) (z : H) (hγ : nhpsPenaltyParam z xTil η ν ≤ γ) :
    IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ)))
        (penaltyComponent (TauCeti.erealIndicator K) γ g j))
      univ (nhpsSubproblemPoint (TauCeti.erealIndicator K) g j η z) := by
  have hh_prop := TauCeti.isProper_erealIndicator_iff.2 ⟨xTil, hxTil_K⟩
  have hh_conv := TauCeti.convex_epigraph_erealIndicator_iff.2 hK_conv
  have hh_lsc := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hK_closed
  have hxTil_top : TauCeti.erealIndicator K xTil ≠ ⊤ := by
    rw [ne_eq, TauCeti.erealIndicator_eq_top_iff]; exact not_not.2 hxTil_K
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, TauCeti.erealIndicator K u₀ ≠ ⊤ :=
    ⟨xTil, mem_constraintFeasibleSet_iff.2 (hxTil_slater.trans (neg_nonpos.2 hν.le)), hxTil_top⟩
  have hy_K : nhpsSubproblemPoint (TauCeti.erealIndicator K) g j η z ∈ K := by
    have hne := h_nhpsSubproblemPoint_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z
    rwa [ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not] at hne
  refine nhpsSubproblemPoint_isMinOn_penalizedObj_of_le hh_prop hh_conv hh_lsc hg_conv hg_cont
    hη hν hxTil_top hxTil_slater z ?_ hγ
  rw [TauCeti.erealIndicator_of_mem hxTil_K, TauCeti.erealIndicator_of_mem hy_K]

/-- **Duality bound on regularizer variation across the N-HPS subproblem:** from convexity and
Fréchet differentiability of `fAvg` at `xStar`, variational optimality `0 ≤ ⟪dfAvgStar + vh,
xTil - xStar⟫` with `vh ∈ ∂h(xStar)`, `‖vh‖ ^ 2 ≤ Bstar`, and Slater gap `≤ Btilde`, the
difference `(h xTil).toReal - (h (nhpsSubproblemPoint h g j η z)).toReal` is bounded by
`nhpsAdaptiveRegBound η Btilde Bstar z xTil`. -/
theorem nhpsSubproblemPoint_reg_sub_le {fAvg : H → ℝ} {dfAvgStar : H}
    {h : H → EReal} {g : Fin m → H → ℝ} {j : Fin m} {η : ℝ≥0} {Btilde Bstar : ℝ}
    {xTil xStar vh : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ConvexOn ℝ univ (g j))
    (hg_cont : Continuous (g j)) (hη : 0 < η)
    (hf_conv : ConvexOn ℝ univ fAvg)
    (hf_fderiv : HasFDerivAt fAvg (innerSL ℝ dfAvgStar) xStar)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_feas : g j xTil ≤ 0)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : 0 ≤ ⟪dfAvgStar + vh, xTil - xStar⟫_ℝ)
    (hgap : fAvg xTil + (h xTil).toReal - fAvg xStar - (h xStar).toReal ≤ Btilde)
    (hBstar : ‖vh‖ ^ 2 ≤ Bstar) (z : H) :
    (h xTil).toReal - (h (nhpsSubproblemPoint h g j η z)).toReal ≤
      nhpsAdaptiveRegBound η Btilde Bstar z xTil := by
  set y := nhpsSubproblemPoint h g j η z
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
    ⟨xTil, mem_constraintFeasibleSet_iff.2 hxTil_feas, hxTil_top⟩
  have hy_top : h y ≠ ⊤ :=
    h_nhpsSubproblemPoint_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z
  have hf_ineq := hf_conv.add_inner_le_of_hasFDerivAt (g := fun _ ↦ dfAvgStar) hf_fderiv xTil
  rw [inner_add_left] at hopt
  have hh_til : (h xTil).toReal - (h xStar).toReal ≤ Btilde + ⟪vh, xTil - xStar⟫_ℝ := by
    linarith
  have hh_y : (h xStar).toReal - (h y).toReal ≤ ⟪vh, xStar - y⟫_ℝ :=
    h_toReal_sub_le_inner hvh_sub hy_top
  have hinner_add : ⟪vh, xTil - xStar⟫_ℝ + ⟪vh, xStar - y⟫_ℝ = ⟪vh, xTil - y⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hyoung := inner_le_young vh (xTil - y) (by positivity : 0 < 2 * (η : ℝ))
  have hsc := nhpsSubproblemPoint_strong_convex_ineq hh_prop hh_conv hh_lsc hg_conv hg_cont
    hfeas hη z hxTil_feas hxTil_top
  dsimp only at hsc
  have hsc_div : ‖xTil - y‖ ^ 2 / (4 * (η : ℝ)) ≤
      ‖z - xTil‖ ^ 2 / (4 * (η : ℝ)) + (1 / 2 : ℝ) * ((h xTil).toReal - (h y).toReal) := by
    have h4 : 0 < 4 * (η : ℝ) := by positivity
    rw [div_le_iff₀ h4]
    have hzy_nn : 0 ≤ ‖z - y‖ ^ 2 := sq_nonneg _
    have hrew : (‖z - xTil‖ ^ 2 / (4 * (η : ℝ)) +
        (1 / 2 : ℝ) * ((h xTil).toReal - (h y).toReal)) * (4 * (η : ℝ)) =
        ‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * (h xTil).toReal - 2 * (η : ℝ) * (h y).toReal := by
      field_simp [hη_pos.ne']; ring
    linarith
  have hcomb : (h xTil).toReal - (h y).toReal ≤
      Btilde + (η : ℝ) * Bstar + ‖z - xTil‖ ^ 2 / (4 * (η : ℝ)) +
        (1 / 2 : ℝ) * ((h xTil).toReal - (h y).toReal) := by
    have hvh_le : (2 * (η : ℝ)) / 2 * ‖vh‖ ^ 2 ≤ (η : ℝ) * Bstar := by
      rw [show (2 * (η : ℝ)) / 2 = (η : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hBstar hη_pos.le
    have hyoung_rew : 1 / (2 * (2 * (η : ℝ))) * ‖xTil - y‖ ^ 2 =
        ‖xTil - y‖ ^ 2 / (4 * (η : ℝ)) := by field_simp [hη_pos.ne']; ring
    linarith
  rw [nhpsAdaptiveRegBound_def]
  have hhalf : ‖z - xTil‖ ^ 2 / (2 * (η : ℝ)) = 2 * (‖z - xTil‖ ^ 2 / (4 * (η : ℝ))) := by
    field_simp [hη_pos.ne']; ring
  linarith

end SubproblemProperties

section PenalizedStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- **`1 / η`-strong convexity inequality for the penalized subproblem:**
whenever `y` is an unconstrained minimizer of
`u ↦ ‖z - u‖ ^ 2 / (2 * η) + penaltyComponent h γ g j u`, every `u` with `h u ≠ ⊤` satisfies
`‖z - y‖ ^ 2 + 2 * η * ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u).toReal) +
  ‖u - y‖ ^ 2 ≤ ‖z - u‖ ^ 2`. -/
theorem nhpsSubproblemPoint_penalized_strong_convex_ineq {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {j : Fin m} {η : ℝ≥0} {z y : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hη : 0 < η) (hγ : 0 ≤ γ) (hg_conv : ConvexOn ℝ univ (g j)) (hy_top : h y ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ)))
      (penaltyComponent h γ g j)) univ y)
    {u : H} (hu_top : h u ≠ ⊤) :
    ‖z - y‖ ^ 2 + 2 * (η : ℝ) *
        ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u).toReal) +
      ‖u - y‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hgrowth := slater_dist_sq_le (m := 0) (g := Fin.elim0) (inv_pos.2 hη_pos)
    (strongConvexOn_norm_sub_sq_div hη z) (isProper_penaltyComponent hh_prop γ g j)
    (convex_epigraph_penaltyComponent hh_conv hγ hg_conv)
    (fun k ↦ Fin.elim0 k) (by simp) (penaltyComponent_ne_top_iff.2 hy_top)
    (fun v _ ↦ hmin (mem_univ v)) (by simp) (penaltyComponent_ne_top_iff.2 hu_top)
  have hη_ne : (2 : ℝ) * (η : ℝ) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgrowth (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hlhs : 2 * (η : ℝ) * ((η : ℝ)⁻¹ / 2 * ‖u - y‖ ^ 2) = ‖u - y‖ ^ 2 := by
    field_simp [hη_pos.ne']
  have hrhs : 2 * (η : ℝ) * (‖z - u‖ ^ 2 / (2 * (η : ℝ)) + (penaltyComponent h γ g j u).toReal -
      ‖z - y‖ ^ 2 / (2 * (η : ℝ)) - (penaltyComponent h γ g j y).toReal) =
      ‖z - u‖ ^ 2 - ‖z - y‖ ^ 2 - 2 * (η : ℝ) *
        ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u).toReal) := by
    field_simp [hη_ne]; ring
  linarith

end PenalizedStrongConvexity

/-- **Penalty parameter failure counterexample with linear regularizer:** on `H = ℝ` with
`g 0 u = u` (`dg 0 u = 1`, `Lg = 0`), Slater point `xTil = -1` (`ν = 1`), `z = 0`, `η = 1`, and
`h u = ((-4 * u : ℝ) : EReal)`, every Assumption `\ref{a1}` and Slater hypothesis on `(h, g)`
holds, the exact subproblem minimizer is `y_t = 0`, yet `γ_t = nhpsPenaltyParam z xTil η ν = 1 / 2`
fails to penalize `u = 1 > 0` (`value = -3 < 0`), so `y_t = 0` is not a penalized minimizer. -/
theorem exists_nhps_unbounded_reg_penalty_counterexample :
    ∃ (h : ℝ → EReal) (g dg : Fin 1 → ℝ → ℝ) (Lg : ℝ) (η : ℝ≥0) (ν z xTil : ℝ),
      TauCeti.IsProper h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧ LowerSemicontinuous h ∧
      ConvexOn ℝ univ (g 0) ∧ Continuous (g 0) ∧ TauCeti.HasLipschitzGrad Lg (g 0) (dg 0) ∧
      0 < η ∧ 0 < ν ∧ h xTil ≠ ⊤ ∧ g 0 xTil ≤ -ν ∧
      nhpsSubproblemPoint h g 0 η z = 0 ∧
      ¬ IsMinOn (constrainedObj (fun u ↦ ‖z - u‖ ^ 2 / (2 * (η : ℝ)))
          (penaltyComponent h (nhpsPenaltyParam z xTil η ν) g 0))
        univ (nhpsSubproblemPoint h g 0 η z) := by
  let h : ℝ → EReal := fun u ↦ ((-4 * u : ℝ) : EReal)
  let g : Fin 1 → ℝ → ℝ := fun _ u ↦ u
  let dg : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, h, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢; nlinarith
  have hh_lsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)).lowerSemicontinuous
  have hg_conv : ConvexOn ℝ univ (g 0) := convexOn_id convex_univ
  have hg_cont : Continuous (g 0) := continuous_id
  have hg_smooth : TauCeti.HasLipschitzGrad 0 (g 0) (dg 0) := by
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ by simp [dg]⟩
    refine (hasFDerivAt_id (𝕜 := ℝ) x).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [dg, innerSL_apply_apply (𝕜 := ℝ)]
  have hy0 : nhpsSubproblemPoint h g 0 1 0 = 0 := by
    have hfeas : ∃ u₀ ∈ constraintFeasibleSet g 0, h u₀ ≠ ⊤ :=
      ⟨0, by simp [g], EReal.coe_ne_top _⟩
    have hsc := nhpsSubproblemPoint_strong_convex_ineq hh_prop hh_conv hh_lsc hg_conv hg_cont
      hfeas zero_lt_one (0 : ℝ) (u := 0) (by simp [g]) (EReal.coe_ne_top _)
    set y := nhpsSubproblemPoint h g 0 1 0
    have hy_le : y ≤ 0 :=
      nhpsSubproblemPoint_le_zero hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas zero_lt_one 0
    simp only [h, EReal.toReal_coe, NNReal.coe_one, zero_sub, Real.norm_eq_abs, sq_abs] at hsc
    nlinarith [sq_nonneg y]
  refine ⟨h, g, dg, 0, 1, 1, 0, -1, hh_prop, hh_conv, hh_lsc, hg_conv, hg_cont, hg_smooth,
    zero_lt_one, zero_lt_one, EReal.coe_ne_top _, by norm_num [g], hy0, fun hmin ↦ ?_⟩
  have h1 := hmin (mem_univ (1 : ℝ))
  rw [hy0] at h1
  simp only [Set.mem_ofPred_eq, constrainedObj_def, penaltyComponent_def, h, g,
    nhpsPenaltyParam_def, NNReal.coe_one, Real.norm_eq_abs, sq_abs, hinge_def,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  norm_num at h1

/-! ### Section 2: Inner-Loop Contraction -/

section InnerLoopDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Inner-loop step-size fraction `β_t = 2 * ν / (2 * ν + Lg * ‖z - xTil‖ ^ 2)`. -/
def nhpsBeta (ν Lg : ℝ) (z xTil : H) : ℝ := 2 * ν / (2 * ν + Lg * ‖z - xTil‖ ^ 2)

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `nhpsBeta`. -/
theorem nhpsBeta_def (ν Lg : ℝ) (z xTil : H) :
    nhpsBeta ν Lg z xTil = 2 * ν / (2 * ν + Lg * ‖z - xTil‖ ^ 2) := rfl

omit [InnerProductSpace ℝ H] in
/-- `nhpsBeta ν Lg z xTil` is strictly positive whenever `0 < ν` and `0 ≤ Lg`. -/
theorem nhpsBeta_pos {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg) (z xTil : H) :
    0 < nhpsBeta ν Lg z xTil := by rw [nhpsBeta_def]; positivity

omit [InnerProductSpace ℝ H] in
/-- `nhpsBeta ν Lg z xTil ≤ 1` whenever `0 < ν` and `0 ≤ Lg`. -/
theorem nhpsBeta_le_one {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg) (z xTil : H) :
    nhpsBeta ν Lg z xTil ≤ 1 := by
  rw [nhpsBeta_def, div_le_one (by positivity : 0 < 2 * ν + Lg * ‖z - xTil‖ ^ 2)]
  have h0 : 0 ≤ Lg * ‖z - xTil‖ ^ 2 := by positivity
  linarith

omit [InnerProductSpace ℝ H] in
/-- For `β = nhpsBeta ν Lg z xTil` and `γ = nhpsPenaltyParam z xTil η ν`, the inner-loop
step-size condition `β * η * γ * Lg ≤ 1 - β` holds with equality. -/
theorem nhpsBeta_mul_penaltyParam_le {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg)
    (η : ℝ≥0) (z xTil : H) :
    nhpsBeta ν Lg z xTil * (η : ℝ) * nhpsPenaltyParam z xTil η ν * Lg ≤
      1 - nhpsBeta ν Lg z xTil := by
  rw [nhpsBeta_def, nhpsPenaltyParam_def]
  have hden : 2 * ν + Lg * ‖z - xTil‖ ^ 2 ≠ 0 := by positivity
  rcases eq_or_ne (η : ℝ) 0 with hη0 | hη_ne
  · simp only [hη0, mul_zero, zero_mul]
    rw [one_sub_div hden, show 2 * ν + Lg * ‖z - xTil‖ ^ 2 - 2 * ν = Lg * ‖z - xTil‖ ^ 2 by ring]
    positivity
  · exact (by field_simp [hden, hν.ne', hη_ne]; ring :
      2 * ν / (2 * ν + Lg * ‖z - xTil‖ ^ 2) * (η : ℝ) *
        (‖z - xTil‖ ^ 2 / (2 * (η : ℝ) * ν)) * Lg =
        1 - 2 * ν / (2 * ν + Lg * ‖z - xTil‖ ^ 2)).le

/-- Adaptive inner-loop step-size fraction
`β_t = 2 * ν / (2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * η * Bh))` matching
`nhpsAdaptivePenaltyParam z xTil η ν Bh`. -/
def nhpsAdaptiveBeta (ν Lg : ℝ) (η : ℝ≥0) (Bh : ℝ) (z xTil : H) : ℝ :=
  2 * ν / (2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `nhpsAdaptiveBeta`. -/
theorem nhpsAdaptiveBeta_def (ν Lg : ℝ) (η : ℝ≥0) (Bh : ℝ) (z xTil : H) :
    nhpsAdaptiveBeta ν Lg η Bh z xTil =
      2 * ν / (2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := rfl

omit [InnerProductSpace ℝ H] in
/-- At `Bh = 0`, `nhpsAdaptiveBeta` reduces to `nhpsBeta`. -/
@[simp, grind =]
theorem nhpsAdaptiveBeta_zero (ν Lg : ℝ) (η : ℝ≥0) (z xTil : H) :
    nhpsAdaptiveBeta ν Lg η 0 z xTil = nhpsBeta ν Lg z xTil := by
  simp [nhpsAdaptiveBeta_def, nhpsBeta_def]

omit [InnerProductSpace ℝ H] in
/-- `nhpsAdaptiveBeta` is strictly positive whenever `0 < ν`, `0 ≤ Lg`, and `0 ≤ Bh`. -/
theorem nhpsAdaptiveBeta_pos {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg) (η : ℝ≥0) {Bh : ℝ}
    (hBh : 0 ≤ Bh) (z xTil : H) : 0 < nhpsAdaptiveBeta ν Lg η Bh z xTil := by
  rw [nhpsAdaptiveBeta_def]; positivity

omit [InnerProductSpace ℝ H] in
/-- `nhpsAdaptiveBeta ≤ 1` whenever `0 < ν`, `0 ≤ Lg`, and `0 ≤ Bh`. -/
theorem nhpsAdaptiveBeta_le_one {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg) (η : ℝ≥0) {Bh : ℝ}
    (hBh : 0 ≤ Bh) (z xTil : H) : nhpsAdaptiveBeta ν Lg η Bh z xTil ≤ 1 := by
  rw [nhpsAdaptiveBeta_def,
    div_le_one (by positivity : 0 < 2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))]
  have h0 : 0 ≤ Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) := by positivity
  linarith

omit [InnerProductSpace ℝ H] in
/-- For `β = nhpsAdaptiveBeta ν Lg η Bh z xTil` and `γ = nhpsAdaptivePenaltyParam z xTil η ν Bh`,
the inner-loop step-size condition `β * η * γ * Lg ≤ 1 - β` holds with equality. -/
theorem nhpsAdaptiveBeta_mul_adaptivePenaltyParam_le {ν Lg : ℝ} (hν : 0 < ν) (hLg : 0 ≤ Lg)
    (η : ℝ≥0) {Bh : ℝ} (hBh : 0 ≤ Bh) (z xTil : H) :
    nhpsAdaptiveBeta ν Lg η Bh z xTil * (η : ℝ) *
        nhpsAdaptivePenaltyParam z xTil η ν Bh * Lg ≤
      1 - nhpsAdaptiveBeta ν Lg η Bh z xTil := by
  rw [nhpsAdaptiveBeta_def, nhpsAdaptivePenaltyParam_def]
  have hden : 2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) ≠ 0 := by positivity
  rcases eq_or_ne (η : ℝ) 0 with hη0 | hη_ne
  · simp only [hη0, mul_zero, zero_mul, add_zero]
    have hden0 : 2 * ν + Lg * ‖z - xTil‖ ^ 2 ≠ 0 := by positivity
    rw [one_sub_div hden0, show 2 * ν + Lg * ‖z - xTil‖ ^ 2 - 2 * ν = Lg * ‖z - xTil‖ ^ 2 by ring]
    positivity
  · exact (by field_simp [hden, hν.ne', hη_ne]; ring :
      2 * ν / (2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) * (η : ℝ) *
        ((‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) / (2 * (η : ℝ) * ν)) * Lg =
        1 - 2 * ν / (2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))).le

/-- Single inner-loop hinge-proximal gradient step:
`u_{s+1} = prox_{β * η * φ̃_j(·, u_s)}((1 - β) * u_s + β * z)`. -/
def nhpsInnerStep (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (β : ℝ) (z u : H) : H :=
  hingeProxStep h γ g dg j (Real.toNNReal β * η) u ((1 - β) • u + β • z)

/-- Defining formula for `nhpsInnerStep`. -/
theorem nhpsInnerStep_def (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (β : ℝ) (z u : H) :
    nhpsInnerStep h γ g dg j η β z u =
      hingeProxStep h γ g dg j (Real.toNNReal β * η) u ((1 - β) • u + β • z) := rfl

/-- Multi-step inner loop running `τ` steps of `nhpsInnerStep` starting from `x`. -/
def nhpsInnerLoop (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (β : ℝ) (z : H) : ℕ → H → H
  | 0, x => x
  | s + 1, x => nhpsInnerStep h γ g dg j η β z (nhpsInnerLoop h γ g dg j η β z s x)

/-- At `τ = 0`, `nhpsInnerLoop` returns the initial iterate `x`. -/
@[simp, grind =]
theorem nhpsInnerLoop_zero (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (β : ℝ) (z x : H) :
    nhpsInnerLoop h γ g dg j η β z 0 x = x := rfl

/-- One-step recursion for `nhpsInnerLoop` at `s + 1`. -/
@[simp, grind =]
theorem nhpsInnerLoop_succ (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (j : Fin m) (η : ℝ≥0) (β : ℝ) (z : H) (s : ℕ) (x : H) :
    nhpsInnerLoop h γ g dg j η β z (s + 1) x =
      nhpsInnerStep h γ g dg j η β z (nhpsInnerLoop h γ g dg j η β z s x) := rfl

end InnerLoopDefs

section InnerLoopContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}

/-- Every `nhpsInnerStep` iterate lies in `{u | h u ≠ ⊤}` when `0 < β` and `0 < η`. -/
theorem h_nhpsInnerStep_ne_top {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {j : Fin m} {η : ℝ≥0} {β : ℝ} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hγ : 0 ≤ γ) (hη : 0 < η) (hβ : 0 < β) (z u : H) :
    h (nhpsInnerStep h γ g dg j η β z u) ≠ ⊤ :=
  h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ (mul_pos (Real.toNNReal_pos.2 hβ) hη) u _

/-- Every `nhpsInnerLoop` iterate lies in `{u | h u ≠ ⊤}` when `h x ≠ ⊤`, `0 < β`, and `0 < η`. -/
theorem h_nhpsInnerLoop_ne_top {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {j : Fin m} {η : ℝ≥0} {β : ℝ} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hγ : 0 ≤ γ) (hη : 0 < η) (hβ : 0 < β) (z : H) (τ : ℕ) {x : H} (hx : h x ≠ ⊤) :
    h (nhpsInnerLoop h γ g dg j η β z τ x) ≠ ⊤ := by
  induction τ with
  | zero => exact hx
  | succ s ih =>
    rw [nhpsInnerLoop_succ]; exact h_nhpsInnerStep_ne_top hh_prop hh_conv hh_lsc hγ hη hβ z _

omit [CompleteSpace H] in
private lemma two_mul_inner_sub_eq_norm_sq (u z y u' : H) :
    2 * ⟪u - z, y - u'⟫_ℝ = ‖u' - u‖ ^ 2 + ‖y - z‖ ^ 2 - ‖z - u'‖ ^ 2 - ‖u - y‖ ^ 2 := by
  have h1 : ‖u' - u‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, u'⟫_ℝ + ‖u'‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq_real]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, norm_sub_sq_real y z,
    norm_sub_sq_real z u', norm_sub_sq_real u y, real_inner_comm y z]; ring

/-- **Single-step inner-loop contraction:** if `y` is an unconstrained minimizer of the penalized
subproblem objective, `0 < β`, and `β * η * γ * Lg ≤ 1 - β`, then
`‖nhpsInnerStep h γ g dg j η β z u - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) * ‖u - y‖ ^ 2`. -/
theorem nhpsInnerStep_contract {h : H → EReal} {γ Lg : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0} {β : ℝ} {z y : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hβ0 : 0 < β) (hstep : β * (η : ℝ) * γ * Lg ≤ 1 - β)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hy_top : h y ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun v ↦ ‖z - v‖ ^ 2 / (2 * (η : ℝ)))
      (penaltyComponent h γ g j)) univ y)
    (u : H) :
    ‖nhpsInnerStep h γ g dg j η β z u - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) * ‖u - y‖ ^ 2 := by
  set η' : ℝ≥0 := Real.toNNReal β * η
  have hη'_coe : (η' : ℝ) = β * (η : ℝ) := by simp [η', Real.coe_toNNReal β hβ0.le]
  have hη'_pos : 0 < η' := mul_pos (Real.toNNReal_pos.2 hβ0) hη
  set w : H := (1 - β) • u + β • z
  set u' : H := hingeProxStep h γ g dg j η' u w
  change ‖u' - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) * ‖u - y‖ ^ 2
  have h3pt := hingeProx_three_point_ineq hh_prop hh_conv hh_lsc hγ hη'_pos hg_conv hg_smooth
    hy_top u w
  change ‖u' - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 - (1 - (η' : ℝ) * γ * Lg) * ‖u' - u‖ ^ 2 +
    2 * ⟪u - w, y - u'⟫_ℝ + 2 * (η' : ℝ) *
      ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u').toReal) at h3pt
  have huw : u - w = β • (u - z) := by dsimp only [w]; module
  rw [huw, real_inner_smul_left, hη'_coe] at h3pt
  have hu'_top : h u' ≠ ⊤ :=
    h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ hη'_pos u w
  have hsc :
      ‖z - y‖ ^ 2 + 2 * (η : ℝ) *
          ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u').toReal) +
        ‖u' - y‖ ^ 2 ≤ ‖z - u'‖ ^ 2 :=
    nhpsSubproblemPoint_penalized_strong_convex_ineq hh_prop hh_conv hη hγ hg_conv
      hy_top hmin hu'_top
  have hsc_mul := mul_le_mul_of_nonneg_left hsc hβ0.le
  have hcross := congrArg (β * ·) (two_mul_inner_sub_eq_norm_sq u z y u')
  rw [norm_sub_rev z y] at hsc_mul
  have hcomb : (1 + β) * ‖u' - y‖ ^ 2 ≤
      (1 - β) * ‖u - y‖ ^ 2 - (1 - β - β * (η : ℝ) * γ * Lg) * ‖u' - u‖ ^ 2 := by
    have hmul1 : β * (2 * ⟪u - z, y - u'⟫_ℝ) = 2 * (β * ⟪u - z, y - u'⟫_ℝ) := by ring
    have hmul2 : β * (2 * (η : ℝ) * ((penaltyComponent h γ g j y).toReal -
        (penaltyComponent h γ g j u').toReal)) = 2 * (β * (η : ℝ)) *
        ((penaltyComponent h γ g j y).toReal - (penaltyComponent h γ g j u').toReal) := by ring
    linarith
  have hdrop : 0 ≤ (1 - β - β * (η : ℝ) * γ * Lg) * ‖u' - u‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hgoal : (1 + β) * ‖u' - y‖ ^ 2 ≤ (1 - β) * ‖u - y‖ ^ 2 := by linarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' (by linarith : 0 < 1 + β)).2 hgoal

/-- **Multi-step inner-loop contraction:** after `τ` inner iterations,
`‖nhpsInnerLoop h γ g dg j η β z τ x - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) ^ τ * ‖x - y‖ ^ 2`. -/
theorem nhpsInnerLoop_contract {h : H → EReal} {γ Lg : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0} {β : ℝ} {z y : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hstep : β * (η : ℝ) * γ * Lg ≤ 1 - β)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hy_top : h y ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun v ↦ ‖z - v‖ ^ 2 / (2 * (η : ℝ)))
      (penaltyComponent h γ g j)) univ y)
    (τ : ℕ) (x : H) :
    ‖nhpsInnerLoop h γ g dg j η β z τ x - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) ^ τ * ‖x - y‖ ^ 2 := by
  have hratio_nn : 0 ≤ (1 - β) / (1 + β) := by
    have h1 : 0 ≤ 1 - β := sub_nonneg.2 hβ1
    have h2 : 0 < 1 + β := by linarith
    positivity
  induction τ with
  | zero => rw [nhpsInnerLoop_zero, pow_zero, one_mul]
  | succ s ih =>
    rw [nhpsInnerLoop_succ, pow_succ]
    calc ‖nhpsInnerStep h γ g dg j η β z (nhpsInnerLoop h γ g dg j η β z s x) - y‖ ^ 2
        ≤ ((1 - β) / (1 + β)) * ‖nhpsInnerLoop h γ g dg j η β z s x - y‖ ^ 2 :=
          nhpsInnerStep_contract hh_prop hh_conv hh_lsc hγ hη hβ0 hstep hg_conv hg_smooth
            hy_top hmin (nhpsInnerLoop h γ g dg j η β z s x)
      _ ≤ ((1 - β) / (1 + β)) * (((1 - β) / (1 + β)) ^ s * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hratio_nn
      _ = ((1 - β) / (1 + β)) ^ s * ((1 - β) / (1 + β)) * ‖x - y‖ ^ 2 := by ring

/-- Specialization of `nhpsInnerLoop_contract` to `γ = nhpsPenaltyParam z xTil η ν` and
`β = nhpsBeta ν Lg z xTil` whenever `(h xTil).toReal ≤ (h y).toReal`. -/
theorem nhpsInnerLoop_contract_of_penaltyParam {h : H → EReal} {ν Lg : ℝ} {g : Fin m → H → ℝ}
    {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0} {xTil : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hη : 0 < η) (hν : 0 < ν)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : g j xTil ≤ -ν) (z : H)
    (hh_le : (h xTil).toReal ≤ (h (nhpsSubproblemPoint h g j η z)).toReal)
    (τ : ℕ) (x : H) :
    let γ := nhpsPenaltyParam z xTil η ν
    let β := nhpsBeta ν Lg z xTil
    let y := nhpsSubproblemPoint h g j η z
    ‖nhpsInnerLoop h γ g dg j η β z τ x - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) ^ τ * ‖x - y‖ ^ 2 := by
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
    ⟨xTil, mem_constraintFeasibleSet_iff.2 (hxTil_slater.trans (neg_nonpos.2 hν.le)), hxTil_top⟩
  have hg_cont : Continuous (g j) :=
    continuous_iff_continuousAt.2 fun u ↦ (hg_smooth.2.1 u).continuousAt
  exact nhpsInnerLoop_contract hh_prop hh_conv hh_lsc
    (nhpsPenaltyParam_nonneg z xTil η hν.le) hη
    (nhpsBeta_pos hν hg_smooth.1 z xTil) (nhpsBeta_le_one hν hg_smooth.1 z xTil)
    (nhpsBeta_mul_penaltyParam_le hν hg_smooth.1 η z xTil) hg_conv hg_smooth
    (h_nhpsSubproblemPoint_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z)
    (nhpsSubproblemPoint_isMinOn_penalizedObj_of_le hh_prop hh_conv hh_lsc hg_conv hg_cont
      hη hν hxTil_top hxTil_slater z hh_le le_rfl) τ x

/-- Specialization of `nhpsInnerLoop_contract` to `γ = nhpsAdaptivePenaltyParam z xTil η ν Bh`
and `β = nhpsAdaptiveBeta ν Lg η Bh z xTil` whenever `0 ≤ Bh` and
`(h xTil).toReal - (h y).toReal ≤ Bh`. -/
theorem nhpsInnerLoop_contract_of_adaptivePenaltyParam {h : H → EReal} {ν Lg : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {j : Fin m} {η : ℝ≥0} {xTil : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hη : 0 < η) (hν : 0 < ν)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : g j xTil ≤ -ν) (z : H) {Bh : ℝ} (hBh_nn : 0 ≤ Bh)
    (hBh : (h xTil).toReal - (h (nhpsSubproblemPoint h g j η z)).toReal ≤ Bh)
    (τ : ℕ) (x : H) :
    let γ := nhpsAdaptivePenaltyParam z xTil η ν Bh
    let β := nhpsAdaptiveBeta ν Lg η Bh z xTil
    let y := nhpsSubproblemPoint h g j η z
    ‖nhpsInnerLoop h γ g dg j η β z τ x - y‖ ^ 2 ≤ ((1 - β) / (1 + β)) ^ τ * ‖x - y‖ ^ 2 := by
  have hfeas : ∃ u₀ ∈ constraintFeasibleSet g j, h u₀ ≠ ⊤ :=
    ⟨xTil, mem_constraintFeasibleSet_iff.2 (hxTil_slater.trans (neg_nonpos.2 hν.le)), hxTil_top⟩
  have hg_cont : Continuous (g j) :=
    continuous_iff_continuousAt.2 fun u ↦ (hg_smooth.2.1 u).continuousAt
  exact nhpsInnerLoop_contract hh_prop hh_conv hh_lsc
    (nhpsAdaptivePenaltyParam_nonneg z xTil η hν.le hBh_nn) hη
    (nhpsAdaptiveBeta_pos hν hg_smooth.1 η hBh_nn z xTil)
    (nhpsAdaptiveBeta_le_one hν hg_smooth.1 η hBh_nn z xTil)
    (nhpsAdaptiveBeta_mul_adaptivePenaltyParam_le hν hg_smooth.1 η hBh_nn z xTil)
    hg_conv hg_smooth
    (h_nhpsSubproblemPoint_ne_top hh_prop hh_conv hh_lsc hg_conv hg_cont hfeas hη z)
    (nhpsSubproblemPoint_isMinOn_penalizedObj hh_prop hh_conv hh_lsc hg_conv hg_cont
      hη hν hxTil_top hxTil_slater z hBh le_rfl) τ x

end InnerLoopContraction

/-! ### Section 3: Outer-Loop Schedule, Inner Budget, and Trajectory Definitions -/

section OuterLoopDefs

/-- Diminishing outer step-size schedule `η_t = 2 * (μ + Lf) / (μ * Lf * t + 8 * (μ + Lf) ^ 2)`. -/
def nhpsStepsize (μ Lf : ℝ) (t : ℕ) : ℝ :=
  2 * (μ + Lf) / (μ * Lf * (t : ℝ) + 8 * (μ + Lf) ^ 2)

/-- Defining formula for `nhpsStepsize`. -/
theorem nhpsStepsize_def (μ Lf : ℝ) (t : ℕ) :
    nhpsStepsize μ Lf t = 2 * (μ + Lf) / (μ * Lf * (t : ℝ) + 8 * (μ + Lf) ^ 2) := rfl

/-- Algebraic identification of `nhpsStepsize μ Lf t` with
`reclemStepsize (μ * Lf / (μ + Lf)) (4 * (μ + Lf)) t`. -/
theorem nhpsStepsize_eq_reclemStepsize {μ Lf : ℝ} (hμLf : 0 < μ + Lf) (t : ℕ) :
    nhpsStepsize μ Lf t = reclemStepsize (μ * Lf / (μ + Lf)) (4 * (μ + Lf)) t := by
  rw [nhpsStepsize_def, reclemStepsize_def]; field_simp [hμLf.ne']; ring

/-- `nhpsStepsize μ Lf t` is strictly positive whenever `0 < μ` and `0 < Lf`. -/
theorem nhpsStepsize_pos {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < nhpsStepsize μ Lf t := by
  rw [nhpsStepsize_eq_reclemStepsize (add_pos hμ hLf) t]
  exact reclemStepsize_pos (by positivity) (by positivity) t

/-- Upper bound `nhpsStepsize μ Lf t ≤ (4 * (μ + Lf))⁻¹` for all `0 < μ`, `0 < Lf`, and `t`. -/
theorem nhpsStepsize_le_inv {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    nhpsStepsize μ Lf t ≤ (4 * (μ + Lf))⁻¹ := by
  rw [nhpsStepsize_eq_reclemStepsize (add_pos hμ hLf) t]
  exact reclemStepsize_le_inv (by positivity) (by positivity) t

/-- `nhpsStepsize μ Lf` is antitone in `t`. -/
theorem nhpsStepsize_antitone {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) :
    Antitone (nhpsStepsize μ Lf) := by
  intro s t hst
  rw [nhpsStepsize_eq_reclemStepsize (add_pos hμ hLf) s,
    nhpsStepsize_eq_reclemStepsize (add_pos hμ hLf) t]
  exact reclemStepsize_antitone (by positivity) (by positivity) hst

/-- Nonnegative outer step-size schedule `Real.toNNReal (nhpsStepsize μ Lf t)` for N-HPS. -/
abbrev nhpsStepsizeNN (μ Lf : ℝ) (t : ℕ) : ℝ≥0 := Real.toNNReal (nhpsStepsize μ Lf t)

/-- Upper bound `4 / nhpsStepsize μ Lf t ≤ ((t : ℝ) + 32) * ((μ + Lf) / 2)`. -/
theorem four_div_nhpsStepsize_le {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    4 / nhpsStepsize μ Lf t ≤ ((t : ℝ) + 32) * ((μ + Lf) / 2) := by
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  rw [nhpsStepsize_def, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (μ + Lf))]
  have ham : 4 * (μ * Lf) ≤ (μ + Lf) ^ 2 := by nlinarith [sq_nonneg (μ - Lf)]
  have hmul : 4 * (μ * Lf * (t : ℝ)) ≤ (μ + Lf) ^ 2 * (t : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right ham (Nat.cast_nonneg t); linarith
  have hlin : ((t : ℝ) + 32) * ((μ + Lf) / 2) * (2 * (μ + Lf)) =
      (μ + Lf) ^ 2 * (t : ℝ) + 32 * (μ + Lf) ^ 2 := by ring
  linarith

/-- Young-splitting balancing parameter `ω_t = (1 / η_t) * (1 / Lf + 1 / μ) - 2`. -/
def nhpsOmega (μ Lf η : ℝ) : ℝ := (1 / η) * (1 / Lf + 1 / μ) - 2

/-- Defining formula for `nhpsOmega`. -/
theorem nhpsOmega_def (μ Lf η : ℝ) : nhpsOmega μ Lf η = (1 / η) * (1 / Lf + 1 / μ) - 2 := rfl

/-- When `0 < μ`, `0 < Lf`, `0 < η`, and `η ≤ (4 * (μ + Lf))⁻¹`, we have `14 ≤ nhpsOmega μ Lf η`. -/
theorem fourteen_le_nhpsOmega {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (4 * (μ + Lf))⁻¹) : 14 ≤ nhpsOmega μ Lf η := by
  rw [nhpsOmega_def]
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  have hinv_ge : 4 * (μ + Lf) ≤ 1 / η := by
    rw [one_div]; exact (le_inv_comm₀ hη0 (by positivity)).1 hη_le
  have hsum : 1 / Lf + 1 / μ = (μ + Lf) / (μ * Lf) := by field_simp [hμ.ne', hLf.ne']
  rw [hsum]
  have h1 : 4 * (μ + Lf) * ((μ + Lf) / (μ * Lf)) ≤ (1 / η) * ((μ + Lf) / (μ * Lf)) :=
    mul_le_mul_of_nonneg_right hinv_ge (by positivity)
  have h2 : 16 ≤ 4 * (μ + Lf) * ((μ + Lf) / (μ * Lf)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hsq : 4 * (μ * Lf) ≤ (μ + Lf) ^ 2 := by nlinarith [sq_nonneg (μ - Lf)]
    nlinarith
  linarith

/-- Exact contraction-factor identity
`(1 + 1 / nhpsOmega μ Lf η) * (1 - 2 * μ * η * Lf / (μ + Lf)) = 1 - μ * η * Lf / (μ + Lf)`. -/
theorem nhpsOmega_contract_coeff {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (4 * (μ + Lf))⁻¹) :
    (1 + 1 / nhpsOmega μ Lf η) * (1 - 2 * μ * η * Lf / (μ + Lf)) =
      1 - μ * η * Lf / (μ + Lf) := by
  have hω : 14 ≤ nhpsOmega μ Lf η := fourteen_le_nhpsOmega hμ hLf hη0 hη_le
  have hω_ne : nhpsOmega μ Lf η ≠ 0 := by linarith
  have hμLf_ne : μ + Lf ≠ 0 := (add_pos hμ hLf).ne'
  have hden2 : μ + Lf - η * Lf * μ * 2 ≠ 0 := by
    have hmul : η * (4 * (μ + Lf)) ≤ 1 := by
      rw [inv_eq_one_div] at hη_le
      exact (le_div_iff₀ (by positivity)).1 hη_le
    nlinarith [sq_nonneg (μ - Lf)]
  rw [nhpsOmega_def] at hω_ne ⊢
  field_simp [hω_ne, hμ.ne', hLf.ne', hη0.ne', hμLf_ne, hden2]; ring

/-- Upper bound `1 + 1 / nhpsOmega μ Lf η ≤ 5 / 4` whenever `14 ≤ nhpsOmega μ Lf η`. -/
theorem one_add_inv_nhpsOmega_le {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (4 * (μ + Lf))⁻¹) : 1 + 1 / nhpsOmega μ Lf η ≤ 5 / 4 := by
  have hω : 14 ≤ nhpsOmega μ Lf η := fourteen_le_nhpsOmega hμ hLf hη0 hη_le
  have hdiv : 1 / nhpsOmega μ Lf η ≤ 1 / 14 := one_div_le_one_div_of_le (by norm_num) hω
  linarith

section OuterStructures

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- Inner-loop iteration count
`τ_t = max 1 (Nat.ceil ((1 / 2) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
  (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2)))`. -/
def nhpsInnerIters (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) : ℕ :=
  max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
    (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2)))

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `nhpsInnerIters`. -/
theorem nhpsInnerIters_def (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) :
    nhpsInnerIters μ Lf Lg ν t z xTil =
      max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2))) := rfl

omit [InnerProductSpace ℝ H] in
/-- `nhpsInnerIters` is always at least `1`. -/
theorem one_le_nhpsInnerIters (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) :
    1 ≤ nhpsInnerIters μ Lf Lg ν t z xTil := le_max_left 1 _

omit [InnerProductSpace ℝ H] in
/-- Upper bound on `(nhpsInnerIters μ Lf Lg ν t z xTil : ℝ)` for `1 ≤ t` and `0 < μ ≤ Lf`. -/
theorem nhpsInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg)
    (hν : 0 < ν) {t : ℕ} (ht : 1 ≤ t) (z xTil : H) :
    (nhpsInnerIters μ Lf Lg ν t z xTil : ℝ) ≤
      1 + (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := by
  have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  have hlog_nn : 0 ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) := Real.log_nonneg (by nlinarith)
  set y : ℝ := (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
    (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2)
  have hy_nn : 0 ≤ y := by positivity
  rw [nhpsInnerIters_def, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  linarith [Nat.ceil_lt_add_one hy_nn]

omit [InnerProductSpace ℝ H] in
/-- Sufficient inner-loop contraction guarantee: for `η = nhpsStepsize μ Lf t`,
`ω = nhpsOmega μ Lf η`, `β = nhpsBeta ν Lg z xTil`, and `τ = nhpsInnerIters μ Lf Lg ν t z xTil`,
we have `((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω)`. -/
theorem pow_nhpsBeta_nhpsInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg) (hν : 0 < ν) {t : ℕ} (ht : 1 ≤ t) (z xTil : H) :
    let η := nhpsStepsize μ Lf t
    let ω := nhpsOmega μ Lf η
    let β := nhpsBeta ν Lg z xTil
    let τ := nhpsInnerIters μ Lf Lg ν t z xTil
    ((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω) := by
  intro η ω β τ
  have hη_pos : 0 < η := nhpsStepsize_pos hμ hLf t
  have hω_ge : 14 ≤ ω := fourteen_le_nhpsOmega hμ hLf hη_pos (nhpsStepsize_le_inv hμ hLf t)
  have hω_pos : 0 < ω := by linarith
  have hr_pos : 0 < 1 / (4 * ω) := by positivity
  have hβ_pos : 0 < β := nhpsBeta_pos hν hLg z xTil
  have h1r : 1 / (1 / (4 * ω)) = 4 * ω := by field_simp [hω_pos.ne']
  have h4ω : 4 * ω ≤ ((t : ℝ) + 32) * (1 + Lf / μ) := by
    have h4ω_eq : 4 * ω = (4 / η) * (1 / Lf + 1 / μ - 2 * η) := by
      dsimp only [ω]; rw [nhpsOmega_def]; field_simp [hη_pos.ne']
    have h4η : 4 / η ≤ ((t : ℝ) + 32) * ((μ + Lf) / 2) := four_div_nhpsStepsize_le hμ hLf t
    have hLf_ge : Lf⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hμLf
    have hinv : 1 / Lf + 1 / μ - 2 * η ≤ 2 / μ := by
      rw [one_div, one_div, div_eq_mul_inv]; linarith
    have hinv_nn : 0 ≤ 1 / Lf + 1 / μ - 2 * η := by
      have h1 : η ≤ (4 * μ)⁻¹ :=
        (nhpsStepsize_le_inv hμ hLf t).trans (inv_anti₀ (by positivity) (by linarith))
      have h2 : 2 * (4 * μ)⁻¹ ≤ μ⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm 4 μ, ← mul_assoc,
          inv_mul_cancel₀ hμ.ne', one_mul]; norm_num
      rw [one_div, one_div]; linarith [show (0 : ℝ) < Lf⁻¹ by positivity]
    have hprod : ((t : ℝ) + 32) * ((μ + Lf) / 2) * (2 / μ) = ((t : ℝ) + 32) * (1 + Lf / μ) := by
      field_simp [hμ.ne']
    rw [h4ω_eq]; exact (mul_le_mul h4η hinv hinv_nn (by positivity)).trans_eq hprod
  have hlog_le : Real.log (1 / (1 / (4 * ω))) ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) := by
    rw [h1r]; exact Real.log_le_log (by positivity) h4ω
  have hdiv_eq : Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) / (2 * β) =
      (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := by
    dsimp only [β]; rw [nhpsBeta_def]
    have hden : 2 * ν + Lg * ‖z - xTil‖ ^ 2 ≠ 0 := by positivity
    field_simp [hν.ne', hden]
  have hceil : (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
      (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) ≤ (τ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  refine pow_one_sub_div_one_add_le hβ_pos (nhpsBeta_le_one hν hLg z xTil) hr_pos
    (one_le_nhpsInnerIters μ Lf Lg ν t z xTil) ?_
  calc Real.log (1 / (1 / (4 * ω))) / (2 * β)
      ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) / (2 * β) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
          (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := hdiv_eq
    _ ≤ (τ : ℝ) := hceil

/-- Adaptive inner-loop iteration count
`τ_t = max 1 (Nat.ceil ((1 / 2) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
  (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * η * Bh))))` matching `nhpsAdaptiveBeta`. -/
def nhpsAdaptiveInnerIters (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ) (z xTil : H) : ℕ :=
  max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
    (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))))

omit [InnerProductSpace ℝ H] in
/-- Defining formula for `nhpsAdaptiveInnerIters`. -/
theorem nhpsAdaptiveInnerIters_def (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ) (z xTil : H) :
    nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil =
      max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)))) := rfl

omit [InnerProductSpace ℝ H] in
/-- At `Bh = 0`, `nhpsAdaptiveInnerIters` reduces to `nhpsInnerIters`. -/
@[simp, grind =]
theorem nhpsAdaptiveInnerIters_zero (μ Lf Lg ν : ℝ) (η : ℝ≥0) (t : ℕ) (z xTil : H) :
    nhpsAdaptiveInnerIters μ Lf Lg ν η 0 t z xTil = nhpsInnerIters μ Lf Lg ν t z xTil := by
  simp [nhpsAdaptiveInnerIters_def, nhpsInnerIters_def]

omit [InnerProductSpace ℝ H] in
/-- `nhpsAdaptiveInnerIters` is always at least `1`. -/
theorem one_le_nhpsAdaptiveInnerIters (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ) (z xTil : H) :
    1 ≤ nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil := le_max_left 1 _

omit [InnerProductSpace ℝ H] in
/-- Upper bound on `(nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil : ℝ)` for `1 ≤ t`,
`0 < μ ≤ Lf`, `0 ≤ Lg`, `0 < ν`, and `0 ≤ Bh`. -/
theorem nhpsAdaptiveInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg)
    (hν : 0 < ν) (η : ℝ≥0) {Bh : ℝ} (hBh : 0 ≤ Bh) {t : ℕ} (ht : 1 ≤ t) (z xTil : H) :
    (nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil : ℝ) ≤
      1 + (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := by
  have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  have hlog_nn : 0 ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) := Real.log_nonneg (by nlinarith)
  set y : ℝ := (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
    (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))
  have hy_nn : 0 ≤ y := by positivity
  rw [nhpsAdaptiveInnerIters_def, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ?_
  linarith [Nat.ceil_lt_add_one hy_nn]

omit [InnerProductSpace ℝ H] in
/-- Sufficient adaptive inner-loop contraction guarantee: for `(η : ℝ) = nhpsStepsize μ Lf t`,
`ω = nhpsOmega μ Lf (η : ℝ)`, `β = nhpsAdaptiveBeta ν Lg η Bh z xTil`, and
`τ = nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil`, we have
`((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω)`. -/
theorem pow_nhpsAdaptiveBeta_nhpsAdaptiveInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ)
    (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg) (hν : 0 < ν) {t : ℕ} (ht : 1 ≤ t)
    {η : ℝ≥0} (hη : (η : ℝ) = nhpsStepsize μ Lf t) {Bh : ℝ} (hBh : 0 ≤ Bh) (z xTil : H) :
    let ω := nhpsOmega μ Lf (η : ℝ)
    let β := nhpsAdaptiveBeta ν Lg η Bh z xTil
    let τ := nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil
    ((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω) := by
  intro ω β τ
  have hη_pos : 0 < (η : ℝ) := by rw [hη]; exact nhpsStepsize_pos hμ hLf t
  have hη_le : (η : ℝ) ≤ (4 * (μ + Lf))⁻¹ := by rw [hη]; exact nhpsStepsize_le_inv hμ hLf t
  have hω_ge : 14 ≤ ω := fourteen_le_nhpsOmega hμ hLf hη_pos hη_le
  have hω_pos : 0 < ω := by linarith
  have hr_pos : 0 < 1 / (4 * ω) := by positivity
  have hβ_pos : 0 < β := nhpsAdaptiveBeta_pos hν hLg η hBh z xTil
  have h1r : 1 / (1 / (4 * ω)) = 4 * ω := by field_simp [hω_pos.ne']
  have h4ω : 4 * ω ≤ ((t : ℝ) + 32) * (1 + Lf / μ) := by
    have h4ω_eq : 4 * ω = (4 / (η : ℝ)) * (1 / Lf + 1 / μ - 2 * (η : ℝ)) := by
      dsimp only [ω]; rw [nhpsOmega_def]; field_simp [hη_pos.ne']
    have h4η : 4 / (η : ℝ) ≤ ((t : ℝ) + 32) * ((μ + Lf) / 2) := by
      rw [hη]; exact four_div_nhpsStepsize_le hμ hLf t
    have hLf_ge : Lf⁻¹ ≤ μ⁻¹ := inv_anti₀ hμ hμLf
    have hinv : 1 / Lf + 1 / μ - 2 * (η : ℝ) ≤ 2 / μ := by
      rw [one_div, one_div, div_eq_mul_inv]; linarith
    have hinv_nn : 0 ≤ 1 / Lf + 1 / μ - 2 * (η : ℝ) := by
      have h1 : (η : ℝ) ≤ (4 * μ)⁻¹ := hη_le.trans (inv_anti₀ (by positivity) (by linarith))
      have h2 : 2 * (4 * μ)⁻¹ ≤ μ⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm 4 μ, ← mul_assoc,
          inv_mul_cancel₀ hμ.ne', one_mul]; norm_num
      rw [one_div, one_div]; linarith [show (0 : ℝ) < Lf⁻¹ by positivity]
    have hprod : ((t : ℝ) + 32) * ((μ + Lf) / 2) * (2 / μ) = ((t : ℝ) + 32) * (1 + Lf / μ) := by
      field_simp [hμ.ne']
    rw [h4ω_eq]; exact (mul_le_mul h4η hinv hinv_nn (by positivity)).trans_eq hprod
  have hlog_le : Real.log (1 / (1 / (4 * ω))) ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) := by
    rw [h1r]; exact Real.log_le_log (by positivity) h4ω
  have hdiv_eq : Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) / (2 * β) =
      (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := by
    dsimp only [β]; rw [nhpsAdaptiveBeta_def]
    have hden : 2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) ≠ 0 := by positivity
    field_simp [hν.ne', hden]
  have hceil : (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
      (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) ≤ (τ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
  refine pow_one_sub_div_one_add_le hβ_pos (nhpsAdaptiveBeta_le_one hν hLg η hBh z xTil) hr_pos
    (one_le_nhpsAdaptiveInnerIters μ Lf Lg ν η Bh t z xTil) ?_
  calc Real.log (1 / (1 / (4 * ω))) / (2 * β)
      ≤ Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) / (2 * β) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (1 + Lf / μ)) *
          (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := hdiv_eq
    _ ≤ (τ : ℝ) := hceil

omit [InnerProductSpace ℝ H] in
/-- Adaptive outer-loop penalty schedule `s, z ↦ nhpsAdaptivePenaltyParam` wired with
`nhpsAdaptiveRegBound`. -/
abbrev nhpsAdaptivePenaltyFn (η : ℕ → ℝ≥0) (ν Btilde Bstar : ℝ) (xTil : H) (s : ℕ) (z : H) :
    ℝ :=
  nhpsAdaptivePenaltyParam z xTil (η s) ν (nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil)

omit [InnerProductSpace ℝ H] in
/-- Adaptive outer-loop inner step fraction schedule `s, z ↦ nhpsAdaptiveBeta` wired with
`nhpsAdaptiveRegBound`. -/
abbrev nhpsAdaptiveBetaFn (η : ℕ → ℝ≥0) (Lg ν Btilde Bstar : ℝ) (xTil : H) (s : ℕ) (z : H) : ℝ :=
  nhpsAdaptiveBeta ν Lg (η s) (nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil) z xTil

omit [InnerProductSpace ℝ H] in
/-- Adaptive outer-loop inner iteration budget schedule `s, z ↦ nhpsAdaptiveInnerIters` wired
with `nhpsAdaptiveRegBound`. -/
abbrev nhpsAdaptiveInnerItersFn (η : ℕ → ℝ≥0) (μ Lf Lg ν Btilde Bstar : ℝ) (xTil : H) (s : ℕ)
    (z : H) : ℕ :=
  nhpsAdaptiveInnerIters μ Lf Lg ν (η s) (nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil) s z xTil

/-- Single outer iteration of Nested HPS: takes an SGD step `z = x - η • df i x` and runs
`τFn z` inner hinge-proximal gradient steps starting from `x`. -/
def nhpsOuterStep (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (γFn : H → ℝ) (βFn : H → ℝ) (τFn : H → ℕ) (x : H) (i : ι) (j : Fin m) : H :=
  let z := x - (η : ℝ) • df i x
  nhpsInnerLoop h (γFn z) g dg j η (βFn z) z (τFn z) x

/-- Defining formula for `nhpsOuterStep`. -/
theorem nhpsOuterStep_def (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (η : ℝ≥0) (γFn : H → ℝ) (βFn : H → ℝ) (τFn : H → ℕ)
    (x : H) (i : ι) (j : Fin m) :
    nhpsOuterStep df h g dg η γFn βFn τFn x i j =
      let z := x - (η : ℝ) • df i x
      nhpsInnerLoop h (γFn z) g dg j η (βFn z) z (τFn z) x := rfl

/-- Multi-step stochastic trajectory of Nested HPS over `k` outer steps (`k = T - 1` produces
`x_T` from `x_1`). -/
def nhpsTraj (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (γFn : ℕ → H → ℝ) (βFn : ℕ → H → ℝ) (τFn : ℕ → H → ℕ)
    (x₁ : H) : ∀ k : ℕ, (Fin k → ι × Fin m) → H
  | 0 => fun _ ↦ x₁
  | k + 1 => fun ω ↦
      nhpsOuterStep df h g dg (η (k + 1)) (γFn (k + 1)) (βFn (k + 1)) (τFn (k + 1))
        (nhpsTraj df h g dg η γFn βFn τFn x₁ k (Fin.init ω))
        (ω (Fin.last k)).1 (ω (Fin.last k)).2

/-- At `k = 0` outer steps, `nhpsTraj` equals `x₁`. -/
@[simp, grind =]
theorem nhpsTraj_zero (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (γFn : ℕ → H → ℝ) (βFn : ℕ → H → ℝ) (τFn : ℕ → H → ℕ)
    (x₁ : H) (ω : Fin 0 → ι × Fin m) :
    nhpsTraj df h g dg η γFn βFn τFn x₁ 0 ω = x₁ := rfl

/-- One-step recursion for `nhpsTraj` at `k + 1`. -/
@[simp, grind =]
theorem nhpsTraj_succ (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (γFn : ℕ → H → ℝ) (βFn : ℕ → H → ℝ) (τFn : ℕ → H → ℕ)
    (x₁ : H) (k : ℕ) (ω : Fin (k + 1) → ι × Fin m) :
    nhpsTraj df h g dg η γFn βFn τFn x₁ (k + 1) ω =
      nhpsOuterStep df h g dg (η (k + 1)) (γFn (k + 1)) (βFn (k + 1)) (τFn (k + 1))
        (nhpsTraj df h g dg η γFn βFn τFn x₁ k (Fin.init ω))
        (ω (Fin.last k)).1 (ω (Fin.last k)).2 := rfl

/-- Total inner-loop iterations `∑ t ∈ Finset.Ico 1 T, τ_t` executed over outer iterations
`t = 1, ..., T - 1`. -/
def nhpsTotalInnerIters (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (γFn : ℕ → H → ℝ) (βFn : ℕ → H → ℝ) (τFn : ℕ → H → ℕ)
    (x₁ : H) (T : ℕ) (ω : Fin (T - 1) → ι × Fin m) : ℕ :=
  ∑ t ∈ (Finset.Ico 1 T).attach,
    have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right
      (Finset.mem_Ico.1 t.2).1 (Finset.mem_Ico.1 t.2).2
    let x_t := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
      (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)
    let i_t := (ω ⟨t.1 - 1, ht⟩).1
    τFn t.1 (x_t - (η t.1 : ℝ) • df i_t x_t)

/-- Defining formula for `nhpsTotalInnerIters`. -/
theorem nhpsTotalInnerIters_def (df : ι → H → H) (h : H → EReal) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (η : ℕ → ℝ≥0) (γFn : ℕ → H → ℝ) (βFn : ℕ → H → ℝ) (τFn : ℕ → H → ℕ)
    (x₁ : H) (T : ℕ) (ω : Fin (T - 1) → ι × Fin m) :
    nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω =
      ∑ t ∈ (Finset.Ico 1 T).attach,
        have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right
          (Finset.mem_Ico.1 t.2).1 (Finset.mem_Ico.1 t.2).2
        let x_t := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)
        let i_t := (ω ⟨t.1 - 1, ht⟩).1
        τFn t.1 (x_t - (η t.1 : ℝ) • df i_t x_t) := rfl

end OuterStructures

end OuterLoopDefs

section TrajectoryInvariance

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
variable {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}

/-- Every `nhpsOuterStep` iterate lies in `{u | h u ≠ ⊤}` when `h x ≠ ⊤`, `0 < η`, `0 ≤ γFn`,
and `0 < βFn`. -/
theorem h_nhpsOuterStep_ne_top {η : ℝ≥0} {γFn : H → ℝ} {βFn : H → ℝ} (τFn : H → ℕ)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hη : 0 < η)
    (hγ : ∀ z, 0 ≤ γFn z) (hβ : ∀ z, 0 < βFn z)
    {x : H} (hx : h x ≠ ⊤) (i : ι) (j : Fin m) :
    h (nhpsOuterStep df h g dg η γFn βFn τFn x i j) ≠ ⊤ :=
  h_nhpsInnerLoop_ne_top hh_prop hh_conv hh_lsc (hγ _) hη (hβ _) _ _ hx

/-- Every iterate along `nhpsTraj` lies in `{u | h u ≠ ⊤}` when `h x₁ ≠ ⊤`. -/
theorem h_nhpsTraj_ne_top {η : ℕ → ℝ≥0} {γFn : ℕ → H → ℝ} {βFn : ℕ → H → ℝ}
    (τFn : ℕ → H → ℕ) {x₁ : H} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hx₁ : h x₁ ≠ ⊤) {k : ℕ} (hη : ∀ t, 1 ≤ t → t ≤ k → 0 < η t)
    (hγ : ∀ t, 1 ≤ t → t ≤ k → ∀ z, 0 ≤ γFn t z)
    (hβ : ∀ t, 1 ≤ t → t ≤ k → ∀ z, 0 < βFn t z)
    (ω : Fin k → ι × Fin m) :
    h (nhpsTraj df h g dg η γFn βFn τFn x₁ k ω) ≠ ⊤ := by
  induction k with
  | zero => exact hx₁
  | succ k ih =>
    rw [nhpsTraj_succ]
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    exact h_nhpsOuterStep_ne_top _ hh_prop hh_conv hh_lsc
      (hη (k + 1) hk1 le_rfl) (hγ (k + 1) hk1 le_rfl) (hβ (k + 1) hk1 le_rfl)
      (ih (fun t h1 hle ↦ hη t h1 (Nat.le_succ_of_le hle))
        (fun t h1 hle ↦ hγ t h1 (Nat.le_succ_of_le hle))
        (fun t h1 hle ↦ hβ t h1 (Nat.le_succ_of_le hle)) _) _ _

end TrajectoryInvariance

end Papers.arxiv_2512_13017

end
