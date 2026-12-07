module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chee-Khian Sim, "A First Order Algorithm on
   an Optimization Problem with Improved Convergence when Problem is Convex", arXiv:2508.13302,
   https://arxiv.org/abs/2508.13302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13302.MainTheorems
public import «Papers».arxiv_2508_13302.AsymptoticNonconvex

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Existence Theorems, Joint Non-Vacuity Witnesses, and Lemma 4.1 Discrepancy Counterexample

Formalizes:
1. Existence of global minimizers (`exists_isMinOn_of_finiteDimensional`) and infinite Algorithm
   mFISTA trajectories (`exists_isMFISTASeq`) in finite-dimensional Hilbert spaces (in particular,
   `\mathbb{R}^n = \text{EuclideanSpace } \mathbb{R} (\text{Fin } n)`), along with global
   finite-dimensional complexity corollaries without external minimizer hypotheses.
2. Concrete 2-dimensional nonconvex (`euclidean_nonconvex_composite_witness`,
   `euclidean_nonconvex_mfista_convergent_witness`) and convex
   (`euclidean_convex_composite_witness`, `euclidean_convex_mfista_witness`) smooth composite
   optimization witnesses on
   `EuclideanSpace ℝ (Fin 2)` satisfying all standing assumptions simultaneously with
   `\underline{m} = 1 > 0` and `\underline{m} = 0`, respectively, together with full Algorithm
   mFISTA trajectories.
3. A concrete 1-dimensional counterexample on `EuclideanSpace ℝ (Fin 1)`
   (`key_inequality_printed_counterexample`) demonstrating that Lemma 4.1 (line 641) and
   Equation (26) (line 726) in `NonconvexFISTA_Ver6.tex` do not hold as printed with
   `\|y^\ast - y_k\|^2` and hold with the repaired `\|y^\ast - x_k\|^2` term.

## Main declarations

* `Papers.arxiv_2508_13302.exists_isMinOn_of_finiteDimensional`: existence of a global minimizer
  `yStar ∈ dom h` in finite-dimensional Hilbert spaces.
* `Papers.arxiv_2508_13302.exists_isMFISTASeq`: existence of an infinite Algorithm mFISTA
  trajectory `(y, x, v, Lseq)` from any initial point `y₀ ∈ dom h`.
* `Papers.arxiv_2508_13302.nonconvex_iteration_complexity_of_finiteDimensional`,
  `Papers.arxiv_2508_13302.convex_iteration_complexity_of_finiteDimensional`,
  `Papers.arxiv_2508_13302.convex_objective_gap_iteration_complexity_of_finiteDimensional`,
  `Papers.arxiv_2508_13302.convex_asymptotic_iteration_complexity_of_finiteDimensional`:
  finite-dimensional complexity corollaries discharging global minimizer existence automatically.
* `Papers.arxiv_2508_13302.euclidean_nonconvex_composite_witness`,
  `Papers.arxiv_2508_13302.euclidean_convex_composite_witness`,
  `Papers.arxiv_2508_13302.euclidean_convex_mfista_witness`,
  `Papers.arxiv_2508_13302.euclidean_nonconvex_mfista_convergent_witness`: joint non-vacuity
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2508_13302.key_inequality_printed_counterexample`: counterexample for
  `README.md` (`## Formalization Notes`) refuting the printed `\|y^\ast - y_k\|^2` formula in
  Lemma 4.1 and Equation (26) at `k = 2`.

## Source correspondence

Read against `NonconvexFISTA_Ver6.tex`:

* Problem (3) (line 242; existence of `y^\ast` and Algorithm mFISTA iterates):
  `exists_isMinOn_of_finiteDimensional`, `exists_isMFISTASeq`,
  `nonconvex_iteration_complexity_of_finiteDimensional`,
  `convex_iteration_complexity_of_finiteDimensional`,
  `convex_objective_gap_iteration_complexity_of_finiteDimensional`,
  `convex_asymptotic_iteration_complexity_of_finiteDimensional`,
  `euclidean_nonconvex_composite_witness`, `euclidean_convex_composite_witness`,
  `euclidean_convex_mfista_witness`, `euclidean_nonconvex_mfista_convergent_witness`.
* Lemma 4.1 (line 641), Equation (26) (line 726):
  `key_inequality_printed_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`). The 1-dimensional instance
`key_inequality_printed_counterexample` on `EuclideanSpace ℝ (Fin 1)` (`f(y) = -(1/2)‖y‖^2`,
`h = I_{[-10, 10]}`, `L = 1`, `C = 10`, `y_0 = 1`, `y^\ast = 10`) yields `y_1 = 5/4`,
`x_2 = 5/4`, `y_2 = 25/16`, `L_2 = 0`, and `\underline{m} = 1`, refuting the printed
`\|y^\ast - y_k\|^2` term in Lemma 4.1 (`k = 2`) and Equation (26) (`n = 2`) while confirming the
repaired `\|y^\ast - x_k\|^2` bound.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

section FiniteDimExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma nonempty_dom {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) :
    {z : H | h z ≠ ⊤}.Nonempty :=
  hp.isProper.exists_ne_top

private lemma lowerSemicontinuousOn_toReal {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) :
    LowerSemicontinuousOn (fun z : H ↦ (h z).toReal) {z : H | h z ≠ ⊤} := by
  intro z hz b hb
  have hlt : (b : EReal) < h z := by
    rw [← EReal.coe_toReal hz (hp.isProper.ne_bot z), EReal.coe_lt_coe_iff]
    exact hb
  have hopen : ∀ᶠ w in 𝓝 z, (b : EReal) < h w := hp.lowerSemicontinuous z (b : EReal) hlt
  have hdom : ∀ᶠ w in 𝓝[{z : H | h z ≠ ⊤}] z, h w ≠ ⊤ :=
    eventually_nhdsWithin_of_forall fun _ hw ↦ hw
  filter_upwards [nhdsWithin_le_nhds hopen, hdom] with w hw hw_top
  rw [← EReal.coe_toReal hw_top (hp.isProper.ne_bot w), EReal.coe_lt_coe_iff] at hw
  exact hw

variable [FiniteDimensional ℝ H]

private lemma isCompact_dom {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) :
    IsCompact {z : H | h z ≠ ⊤} := by
  refine (isCompact_closedBall (0 : H) C).of_isClosed_subset hp.isClosed_dom ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hp.norm_le_of_ne_top hz

/-- Existence of a global minimizer `yStar ∈ dom h` for the smooth composite optimization problem in
any finite-dimensional Hilbert space
(in particular `\mathbb{R}^n = \text{EuclideanSpace } \mathbb{R} (\text{Fin } n)`). -/
theorem exists_isMinOn_of_finiteDimensional {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) :
    ∃ yStar : H, h yStar ≠ ⊤ ∧
      ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z := by
  have hf_lsc : LowerSemicontinuousOn f {z : H | h z ≠ ⊤} :=
    ContinuousOn.lowerSemicontinuousOn fun z hz ↦
      (hp.differentiableAt (hp.dom_subset hz)).continuousAt.continuousWithinAt
  have hlsc : LowerSemicontinuousOn (TauCeti.compositeObj f h) {z : H | h z ≠ ⊤} :=
    hf_lsc.add (lowerSemicontinuousOn_toReal hp)
  obtain ⟨yStar, hyStar, hmin⟩ := hlsc.exists_isMinOn (nonempty_dom hp) (isCompact_dom hp)
  exact ⟨yStar, hyStar, fun z hz ↦ hmin hz⟩

private lemma exists_step2_min {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) (y_prev x_curr : H) (L_curr : ℝ) :
    ∃ y_next : H, h y_next ≠ ⊤ ∧
      ∀ z : H, h z ≠ ⊤ →
        perturbedQuadLinearization f L_curr y_prev y_next x_curr + (h y_next).toReal +
          2 * L * ‖y_next - x_curr‖ ^ 2 ≤
        perturbedQuadLinearization f L_curr y_prev z x_curr + (h z).toReal +
          2 * L * ‖z - x_curr‖ ^ 2 := by
  let g : H → ℝ := fun z ↦
    perturbedQuadLinearization f L_curr y_prev z x_curr + 2 * L * ‖z - x_curr‖ ^ 2
  have hg_cont : Continuous g := by
    dsimp [g, perturbedQuadLinearization]
    fun_prop
  have hlsc : LowerSemicontinuousOn (fun z : H ↦ g z + (h z).toReal) {z : H | h z ≠ ⊤} :=
    (hg_cont.lowerSemicontinuous.lowerSemicontinuousOn {z : H | h z ≠ ⊤}).add
      (lowerSemicontinuousOn_toReal hp)
  obtain ⟨y_next, hy_next, hmin⟩ := hlsc.exists_isMinOn (nonempty_dom hp) (isCompact_dom hp)
  refine ⟨y_next, hy_next, fun z hz ↦ ?_⟩
  have hle := hmin hz
  dsimp [g] at hle
  linarith

private noncomputable def mfistaState {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) (y₀ : H) : ℕ → H × H × ℝ
  | 0 => (y₀, y₀, 0)
  | m + 1 =>
    let st := mfistaState hp y₀ m
    let y_curr := Classical.choose (exists_step2_min hp st.1 st.2.1 st.2.2)
    let x_next := Optimization.metricProj Ω
      (y_curr + ((TauCeti.nesterovWeight m - 1) / TauCeti.nesterovWeight (m + 1)) •
        (y_curr - st.1))
    let L_next := max 0 (adaptiveCurvatureRatio f y_curr x_next)
    (y_curr, x_next, L_next)

/-- Existence of an infinite Algorithm mFISTA trajectory `(y, x, v, Lseq)` from any initial point
`y₀ ∈ dom h` in a finite-dimensional Hilbert space, with `y k ∈ dom h` and `x k ∈ Ω`. -/
theorem exists_isMFISTASeq {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    (hp : IsSmoothCompositeProblem f h Ω L C) {y₀ : H} (hy₀ : h y₀ ≠ ⊤) :
    ∃ y x v Lseq, IsMFISTASeq f h Ω L y₀ y x v Lseq ∧
      (∀ k : ℕ, h (y k) ≠ ⊤) ∧ (∀ k : ℕ, 1 ≤ k → x k ∈ Ω) := by
  let st := mfistaState hp y₀
  let y : ℕ → H := fun k ↦ (st k).1
  let x : ℕ → H := fun k ↦ if k = 0 then y₀ else (st (k - 1)).2.1
  let Lseq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (st (k - 1)).2.2
  let v : ℕ → H := fun k ↦
    gradient f (y k) - gradient f (x k) +
      Lseq k • (y (k - 1) - x k) + (4 * L) • (x k - y k)
  have hs : IsMFISTASeq f h Ω L y₀ y x v Lseq := by
    refine ⟨rfl, rfl, rfl, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
      have hspec := Classical.choose_spec (exists_step2_min hp (st m).1 (st m).2.1 (st m).2.2)
      simpa [y, x, Lseq, st, mfistaState] using hspec
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
      simp [y, x, st, mfistaState]
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
      simp [y, x, Lseq, st, mfistaState]
  exact ⟨y, x, v, Lseq, hs, hs.y_mem_dom hy₀, fun _ hk ↦ hs.x_mem hp hy₀ hk⟩

/-- Finite-dimensional nonconvex `O(ε^{-2})` iteration complexity without an external minimizer
hypothesis (global minimizer existence is discharged via `exists_isMinOn_of_finiteDimensional`). -/
theorem nonconvex_iteration_complexity_of_finiteDimensional {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) :
    ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-2 : ℝ) := by
  obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_of_finiteDimensional hp
  exact nonconvex_iteration_complexity hs hp hy₀ hyStar hmin

/-- Finite-dimensional convex `O(ε^{-2/3})` iteration complexity without an external minimizer
hypothesis. -/
theorem convex_iteration_complexity_of_finiteDimensional {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f) :
    ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v)) ∧
      (firstApproxIter f h ε y v : ℝ) ≤ M * ε ^ (-(2 : ℝ) / 3) := by
  obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_of_finiteDimensional hp
  exact convex_iteration_complexity hs hp hy₀ hconv hyStar hmin

/-- Finite-dimensional convex `O(ε^{-1/2})` objective-gap iteration complexity, existentially
quantifying the global minimizer `yStar`. -/
theorem convex_objective_gap_iteration_complexity_of_finiteDimensional {f : H → ℝ} {h : H → EReal}
    {Ω : Set H} {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f) :
    ∃ yStar : H, h yStar ≠ ⊤ ∧
      (∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) ∧
      ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
        M * ε ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) →
          TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar ≤ ε := by
  obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_of_finiteDimensional hp
  exact ⟨yStar, hyStar, hmin, convex_objective_gap_iteration_complexity hs hp hy₀ hconv hyStar hmin⟩

/-- Finite-dimensional convex asymptotic `o(ε^{-2/3})` iteration complexity without an external
minimizer hypothesis. -/
theorem convex_asymptotic_iteration_complexity_of_finiteDimensional {f : H → ℝ} {h : H → EReal}
    {Ω : Set H} {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f) :
    (∀ ε > 0, 1 ≤ firstApproxIter f h ε y v ∧
      IsApproxSolution f h ε (y (firstApproxIter f h ε y v)) (v (firstApproxIter f h ε y v))) ∧
      Tendsto (fun ε : ℝ ↦ ε ^ ((2 : ℝ) / 3) * (firstApproxIter f h ε y v : ℝ))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨yStar, hyStar, hmin⟩ := exists_isMinOn_of_finiteDimensional hp
  exact convex_asymptotic_iteration_complexity hs hp hy₀ hconv hyStar hmin

end FiniteDimExistence

section QuadraticWitnessHelpers

private lemma isProper_erealIndicator {E : Type*} {Ω : Set E} (hne : Ω.Nonempty) :
    TauCeti.IsProper (Optimization.erealIndicator Ω) := by
  obtain ⟨x, hx⟩ := hne
  exact TauCeti.isProper_iff.2 ⟨Optimization.erealIndicator_ne_bot Ω, x, by simp [hx]⟩

private lemma lowerSemicontinuous_erealIndicator {E : Type*} [TopologicalSpace E]
    {Ω : Set E} (hclosed : IsClosed Ω) :
    LowerSemicontinuous (Optimization.erealIndicator Ω) := by
  intro x b hb
  dsimp only at hb ⊢
  by_cases hx : x ∈ Ω
  · rw [Optimization.erealIndicator_of_mem hx] at hb
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ Ω
    · rw [Optimization.erealIndicator_of_mem hy]; exact hb
    · rw [Optimization.erealIndicator_of_notMem hy]; exact lt_of_lt_of_le hb le_top
  · filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
    rw [Optimization.erealIndicator_of_notMem hy]
    exact lt_of_lt_of_le hb le_top

private lemma convex_epigraph_erealIndicator {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} (hconv : Convex ℝ Ω) :
    Convex ℝ {p : E × ℝ | Optimization.erealIndicator Ω p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq] at hp hq ⊢
  have hp1 : p.1 ∈ Ω := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot, top_le_iff] at hp
    exact EReal.coe_ne_top _ hp
  have hq1 : q.1 ∈ Ω := by
    by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot, top_le_iff] at hq
    exact EReal.coe_ne_top _ hq
  have hp2 : (0 : ℝ) ≤ p.2 := by
    rw [Optimization.erealIndicator_of_mem hp1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp
    exact hp
  have hq2 : (0 : ℝ) ≤ q.2 := by
    rw [Optimization.erealIndicator_of_mem hq1, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hq
    exact hq
  have hmem : (a • p + b • q).1 ∈ Ω := hconv hp1 hq1 ha hb hab
  rw [Optimization.erealIndicator_of_mem hmem, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  change (0 : ℝ) ≤ a * p.2 + b * q.2
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma hasFDerivAt_const_mul_norm_sq (c : ℝ) (y : E) :
    HasFDerivAt (fun x : E ↦ c * ‖x‖ ^ 2) (innerSL ℝ ((2 * c) • y)) y := by
  have hinner := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have hfn : (fun x : E ↦ c * ‖x‖ ^ 2) = fun x : E ↦ c * ⟪id x, id x⟫ := by
    ext x
    simp only [id_eq, real_inner_self_eq_norm_sq]
  rw [hfn]
  convert hinner.const_mul c using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_smul_left, real_inner_comm v y]
  ring

omit [CompleteSpace E] in
private lemma differentiable_const_mul_norm_sq (c : ℝ) :
    Differentiable ℝ (fun x : E ↦ c * ‖x‖ ^ 2) := fun y ↦
  (hasFDerivAt_const_mul_norm_sq c y).differentiableAt

private lemma gradient_const_mul_norm_sq (c : ℝ) (y : E) :
    gradient (fun x : E ↦ c * ‖x‖ ^ 2) y = (2 * c) • y :=
  ((hasGradientAt_iff_hasFDerivAt).2 (hasFDerivAt_const_mul_norm_sq c y)).gradient

private lemma linearization_const_mul_norm_sq (c : ℝ) (u₁ u₂ : E) :
    (fun x : E ↦ c * ‖x‖ ^ 2) u₁ - linearization (fun x : E ↦ c * ‖x‖ ^ 2) u₁ u₂ =
      c * ‖u₁ - u₂‖ ^ 2 := by
  simp only [linearization_def, gradient_const_mul_norm_sq]
  have hsplit : u₁ = u₂ + (u₁ - u₂) := by abel
  have hnorm : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 + 2 * ⟪u₂, u₁ - u₂⟫ + ‖u₁ - u₂‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    exact norm_add_sq_real u₂ (u₁ - u₂)
  rw [hnorm, real_inner_smul_left]
  ring

private lemma isSmoothCompositeProblem_neg_half_norm_sq {R : ℝ} (hR : 0 < R) :
    IsSmoothCompositeProblem (fun y : E ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E) R))
      (Metric.closedBall (0 : E) R) 1 R := by
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hdom : {y : E | Optimization.erealIndicator (Metric.closedBall (0 : E) R) y ≠ ⊤} =
      Metric.closedBall (0 : E) R := by
    ext y; simp
  refine ⟨Metric.isClosed_closedBall, convex_closedBall (0 : E) R,
    fun u _ ↦ differentiable_const_mul_norm_sq (-(1 / 2 : ℝ)) u, zero_le_one, ?_,
    isProper_erealIndicator hne, lowerSemicontinuous_erealIndicator Metric.isClosed_closedBall,
    convex_epigraph_erealIndicator (convex_closedBall (0 : E) R), ?_, ?_, hR, ?_⟩
  · intro u₁ _ u₂ _
    rw [gradient_const_mul_norm_sq, gradient_const_mul_norm_sq, one_mul]
    have h1 : (2 * -(1 / 2 : ℝ)) • u₁ - (2 * -(1 / 2 : ℝ)) • u₂ = -(u₁ - u₂) := by module
    rw [h1, norm_neg]
  · rw [hdom]; exact Metric.isClosed_closedBall
  · rw [hdom]
  · intro y hy
    simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not, Metric.mem_closedBall,
      dist_zero_right] at hy
    exact hy

private lemma isSmoothCompositeProblem_half_norm_sq {R : ℝ} (hR : 0 < R) :
    IsSmoothCompositeProblem (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (Optimization.erealIndicator (Metric.closedBall (0 : E) R))
      (Metric.closedBall (0 : E) R) 1 R := by
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hdom : {y : E | Optimization.erealIndicator (Metric.closedBall (0 : E) R) y ≠ ⊤} =
      Metric.closedBall (0 : E) R := by
    ext y; simp
  refine ⟨Metric.isClosed_closedBall, convex_closedBall (0 : E) R,
    fun u _ ↦ differentiable_const_mul_norm_sq (1 / 2 : ℝ) u, zero_le_one, ?_,
    isProper_erealIndicator hne, lowerSemicontinuous_erealIndicator Metric.isClosed_closedBall,
    convex_epigraph_erealIndicator (convex_closedBall (0 : E) R), ?_, ?_, hR, ?_⟩
  · intro u₁ _ u₂ _
    rw [gradient_const_mul_norm_sq, gradient_const_mul_norm_sq, one_mul]
    have h1 : (2 * (1 / 2 : ℝ)) • u₁ - (2 * (1 / 2 : ℝ)) • u₂ = u₁ - u₂ := by module
    rw [h1]
  · rw [hdom]; exact Metric.isClosed_closedBall
  · rw [hdom]
  · intro y hy
    simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not, Metric.mem_closedBall,
      dist_zero_right] at hy
    exact hy

private lemma lowerCurvatureModulus_neg_half_norm_sq {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hne : ∃ u₁ ∈ Ω, ∃ u₂ ∈ Ω, u₁ ≠ u₂) :
    lowerCurvatureModulus (fun y : E ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2) Ω = 1 := by
  apply le_antisymm
  · refine csInf_le (bddBelow_lowerCurvatureSet _ _) ⟨zero_le_one, fun u₁ _ u₂ _ ↦ ?_⟩
    rw [linearization_const_mul_norm_sq]
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := hne
    have hmem := lowerCurvatureModulus_mem hΩ
      (fun u _ ↦ differentiable_const_mul_norm_sq (-(1 / 2 : ℝ)) u) zero_le_one
      (fun x₁ _ x₂ _ ↦ by
        rw [gradient_const_mul_norm_sq, gradient_const_mul_norm_sq, one_mul]
        have h1 : (2 * -(1 / 2 : ℝ)) • x₁ - (2 * -(1 / 2 : ℝ)) • x₂ = -(x₁ - x₂) := by module
        rw [h1, norm_neg])
    have hspec := hmem.2 u₁ hu₁ u₂ hu₂
    rw [linearization_const_mul_norm_sq] at hspec
    have hpos : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hne12))
    nlinarith

end QuadraticWitnessHelpers

section EuclideanWitnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: `f(y) = -(1/2)‖y‖^2` and
`h = I_{B(0, 1)}` satisfy all standing assumptions of the smooth composite optimization problem with
`L = 1`, `C = 1`, strict nonconvexity `\underline{m} = 1 > 0`, and global minimizer `e_0`. -/
theorem euclidean_nonconvex_composite_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.closedBall 0 1
    let f : E → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2
    let h : E → EReal := Optimization.erealIndicator Ω
    let yStar : E := EuclideanSpace.single 0 1
    IsSmoothCompositeProblem f h Ω 1 1 ∧
      lowerCurvatureModulus f Ω = 1 ∧
      h yStar ≠ ⊤ ∧
      ∀ z : E, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z := by
  intro E Ω f h yStar
  have hp := isSmoothCompositeProblem_neg_half_norm_sq (E := E) zero_lt_one
  have hyStar_norm_sq : ‖yStar‖ ^ 2 = 1 := by
    dsimp [yStar]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  have hyStar_norm : ‖yStar‖ = 1 := by
    nlinarith [norm_nonneg yStar]
  have hyStar_mem : yStar ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right, hyStar_norm]
  have hm : lowerCurvatureModulus f Ω = 1 := by
    refine lowerCurvatureModulus_neg_half_norm_sq (convex_closedBall (0 : E) 1)
      ⟨yStar, hyStar_mem, 0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    intro h0
    have h1 : ‖yStar‖ = ‖(0 : E)‖ := congrArg norm h0
    rw [hyStar_norm, norm_zero] at h1
    norm_num at h1
  refine ⟨hp, hm, by simp [h, hyStar_mem], fun z hz ↦ ?_⟩
  dsimp only [f, h] at hz ⊢
  simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
  have hz_norm : ‖z‖ ≤ 1 := by
    rwa [Metric.mem_closedBall, dist_zero_right] at hz
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    Optimization.erealIndicator_of_mem hyStar_mem,
    Optimization.erealIndicator_of_mem hz, hyStar_norm_sq]
  norm_num
  nlinarith [norm_nonneg z]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` in the convex case:
`f(y) = (1/2)‖y‖^2` and `h = I_{B(0, 1)}` satisfy all standing assumptions of the smooth composite
optimization problem with `L = 1`, `C = 1`, `ConvexOn ℝ Ω f`, `\underline{m} = 0`, and global
minimizer `0`. -/
theorem euclidean_convex_composite_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.closedBall 0 1
    let f : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let h : E → EReal := Optimization.erealIndicator Ω
    IsSmoothCompositeProblem f h Ω 1 1 ∧
      ConvexOn ℝ Ω f ∧
      lowerCurvatureModulus f Ω = 0 ∧
      h 0 ≠ ⊤ ∧
      ∀ z : E, h z ≠ ⊤ → TauCeti.compositeObj f h 0 ≤ TauCeti.compositeObj f h z := by
  intro E Ω f h
  have hp := isSmoothCompositeProblem_half_norm_sq (E := E) zero_lt_one
  have hconv : ConvexOn ℝ Ω f := by
    refine ⟨convex_closedBall (0 : E) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp [f]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hab1 : a * b * (‖x‖ - ‖y‖) ^ 2 ≥ 0 := by positivity
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          (1 - (a + b)) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) + a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      rw [hab, sub_self, zero_mul, zero_add] at hid
      linarith
    linarith
  have hm0 : lowerCurvatureModulus f Ω = 0 :=
    (lowerCurvatureModulus_eq_zero_iff_convexOn hp.convex_set (fun _ ↦ hp.differentiableAt)
      hp.lip_nonneg hp.2.2.2.2.1).2 hconv
  have h0_mem : (0 : E) ∈ Ω := Metric.mem_closedBall_self zero_le_one
  refine ⟨hp, hconv, hm0, by simp [h, h0_mem], fun z hz ↦ ?_⟩
  dsimp only [f, h] at hz ⊢
  simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
  rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    Optimization.erealIndicator_of_mem h0_mem, Optimization.erealIndicator_of_mem hz]
  simp only [EReal.toReal_zero, add_zero, norm_zero]
  nlinarith [sq_nonneg ‖z‖]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` in the convex case with an infinite
Algorithm mFISTA trajectory (`y₀ = e_0`). -/
theorem euclidean_convex_mfista_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.closedBall 0 1
    let f : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let h : E → EReal := Optimization.erealIndicator Ω
    let y₀ : E := EuclideanSpace.single 0 1
    IsSmoothCompositeProblem f h Ω 1 1 ∧
      ConvexOn ℝ Ω f ∧
      lowerCurvatureModulus f Ω = 0 ∧
      h y₀ ≠ ⊤ ∧
      h 0 ≠ ⊤ ∧
      (∀ z : E, h z ≠ ⊤ → TauCeti.compositeObj f h 0 ≤ TauCeti.compositeObj f h z) ∧
      ∃ y x v Lseq, IsMFISTASeq f h Ω 1 y₀ y x v Lseq := by
  intro E Ω f h y₀
  obtain ⟨hp, hconv, hm0, h0, hmin⟩ := euclidean_convex_composite_witness
  have hy₀_norm_sq : ‖y₀‖ ^ 2 = 1 := by
    dsimp [y₀]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  have hy₀_norm : ‖y₀‖ = 1 := by nlinarith [norm_nonneg y₀]
  have hy₀_mem : y₀ ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right, hy₀_norm]
  have hy₀_dom : h y₀ ≠ ⊤ := by simp [h, hy₀_mem]
  obtain ⟨y, x, v, Lseq, hs, -, -⟩ := exists_isMFISTASeq hp hy₀_dom
  exact ⟨hp, hconv, hm0, hy₀_dom, h0, hmin, y, x, v, Lseq, hs⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` in the nonconvex case with a full
Algorithm mFISTA trajectory converging to `yStar` (`y 0 ≠ y 1` and `y k → yStar`). -/
theorem euclidean_nonconvex_mfista_convergent_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.closedBall 0 1
    let f : E → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2
    let h : E → EReal := Optimization.erealIndicator Ω
    let y₀ : E := (4 / 5 : ℝ) • EuclideanSpace.single 0 1
    let yStar : E := EuclideanSpace.single 0 1
    IsSmoothCompositeProblem f h Ω 1 1 ∧
      lowerCurvatureModulus f Ω = 1 ∧
      h y₀ ≠ ⊤ ∧
      h yStar ≠ ⊤ ∧
      (∀ z : E, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) ∧
      ∃ y x v Lseq, IsMFISTASeq f h Ω 1 y₀ y x v Lseq ∧
        y 0 ≠ y 1 ∧ Tendsto y atTop (𝓝 yStar) := by
  intro E Ω f h y₀ yStar
  obtain ⟨hp, hm, hyStar_dom, hmin⟩ := euclidean_nonconvex_composite_witness
  have hyStar_norm_sq : ‖yStar‖ ^ 2 = 1 := by
    dsimp [yStar]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  have hyStar_norm : ‖yStar‖ = 1 := by nlinarith [norm_nonneg yStar]
  have hyStar_mem : yStar ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right, hyStar_norm]
  have hy₀_mem : y₀ ∈ Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [y₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ‖yStar‖ from rfl, hyStar_norm]
    norm_num
  have hy₀_dom : h y₀ ≠ ⊤ := by simp [h, hy₀_mem]
  let y : ℕ → E := fun k ↦ if k = 0 then y₀ else yStar
  let x : ℕ → E := fun k ↦ if k ≤ 1 then y₀ else yStar
  let Lseq : ℕ → ℝ := fun _ ↦ 0
  let v : ℕ → E := fun k ↦
    gradient f (y k) - gradient f (x k) + Lseq k • (y (k - 1) - x k) + (4 * (1 : ℝ)) • (x k - y k)
  have hs : IsMFISTASeq f h Ω 1 y₀ y x v Lseq := by
    refine ⟨rfl, rfl, rfl, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
    · intro k hk
      have hyk_eq : y k = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
      refine ⟨by rw [hyk_eq]; exact hyStar_dom, fun z hz ↦ ?_⟩
      have hz_mem : z ∈ Ω := by
        dsimp only [h] at hz
        rwa [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
      have hzk_norm : ‖z‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz_mem
      have hL_eq : Lseq k = 0 := rfl
      dsimp only [h]
      simp only [hL_eq, perturbedQuadLinearization_def, perturbedQuad_def, perturbedQuadGrad_def,
        zero_div, zero_mul, add_zero, zero_smul, hyk_eq,
        Optimization.erealIndicator_of_mem hyStar_mem, Optimization.erealIndicator_of_mem hz_mem,
        EReal.toReal_zero, mul_one]
      have hgrad : ∀ w : E, gradient f w = -w := fun w ↦ by
        rw [gradient_const_mul_norm_sq]; module
      rw [hgrad]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hx1_eq : x 1 = y₀ := rfl
        rw [hx1_eq]
        have hstep1 : ∀ w : E, ⟪-y₀, w - y₀⟫ + 2 * ‖w - y₀‖ ^ 2 =
            2 * ‖w - yStar‖ ^ 2 - 2 * ‖yStar - y₀‖ ^ 2 := fun w ↦ by
          have hw : w - y₀ = (w - yStar) + (yStar - y₀) := by abel
          have hy0_eq : -y₀ = (-4 : ℝ) • (yStar - y₀) := by dsimp [y₀, yStar]; module
          rw [hw, norm_add_sq_real, inner_add_right, hy0_eq, real_inner_smul_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq,
            real_inner_comm (w - yStar) (yStar - y₀)]
          ring
        have hyS := hstep1 yStar
        rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub] at hyS
        linarith [hyS, hstep1 z, sq_nonneg ‖z - yStar‖]
      · have hxk_eq : x k = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
        rw [hxk_eq, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero,
          add_zero]
        have hcs : ⟪yStar, z⟫ ≤ 1 := by
          calc ⟪yStar, z⟫ ≤ ‖yStar‖ * ‖z‖ := real_inner_le_norm yStar z
            _ = 1 * ‖z‖ := by rw [hyStar_norm]
            _ ≤ 1 := by linarith
        have hlin : 0 ≤ ⟪-yStar, z - yStar⟫ := by
          rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hyStar_norm_sq]
          linarith
        linarith [sq_nonneg ‖z - yStar‖]
    · intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hy1_eq : y 1 = yStar := rfl
        have hx2_eq : x 2 = yStar := rfl
        simp [hy1_eq, hx2_eq, TauCeti.nesterovWeight_zero,
          Optimization.metricProj_eq_self hyStar_mem]
      · have hyk_eq : y k = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
        have hyk1_eq : y (k - 1) = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
        have hxk1_eq : x (k + 1) = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
        simp [hyk_eq, hyk1_eq, hxk1_eq, Optimization.metricProj_eq_self hyStar_mem]
    · intro k hk
      have hyk_eq : y k = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
      have hxk1_eq : x (k + 1) = yStar := ite_eq_right_iff.2 fun h0 ↦ by omega
      simp [Lseq, hyk_eq, hxk1_eq]
  have hy01 : y 0 ≠ y 1 := by
    intro heq
    have hnorm : ‖y 0‖ = ‖y 1‖ := congrArg norm heq
    have hy0n : ‖y 0‖ = 4 / 5 := by
      change ‖(4 / 5 : ℝ) • yStar‖ = 4 / 5
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hyStar_norm, mul_one]
    have hy1n : ‖y 1‖ = 1 := hyStar_norm
    linarith
  have hlim : Tendsto y atTop (𝓝 yStar) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (ite_eq_right_iff.2 fun h0 ↦ by omega : y k = yStar).symm
  exact ⟨hp, hm, hy₀_dom, hyStar_dom, hmin, y, x, v, Lseq, hs, hy01, hlim⟩

end EuclideanWitnesses

section Lemma41DiscrepancyCounterexample

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def cePt (t : ℝ) : E1 := EuclideanSpace.single 0 t

private lemma norm_cePt_sq (t : ℝ) : ‖cePt t‖ ^ 2 = t ^ 2 := by
  dsimp [cePt]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
  simp [sq]

private lemma norm_cePt (t : ℝ) : ‖cePt t‖ = |t| := by
  have hsq : ‖cePt t‖ ^ 2 = |t| ^ 2 := by rw [norm_cePt_sq, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma inner_cePt (s t : ℝ) : ⟪cePt s, cePt t⟫ = s * t := by
  simp [cePt, EuclideanSpace.inner_single_left]

private lemma cePt_add (s t : ℝ) : cePt (s + t) = cePt s + cePt t := by
  ext i; fin_cases i; simp [cePt]

private lemma cePt_sub (s t : ℝ) : cePt (s - t) = cePt s - cePt t := by
  ext i; fin_cases i; simp [cePt]

private lemma cePt_smul (c t : ℝ) : c • cePt t = cePt (c * t) := by
  ext i; fin_cases i; simp [cePt]

private lemma unique_quad_step_cePt {r : ℝ} {w : E1}
    (hmin : ⟪cePt (-r), w - cePt r⟫ + 2 * (1 : ℝ) * ‖w - cePt r‖ ^ 2 ≤
      ⟪cePt (-r), cePt ((5 / 4 : ℝ) * r) - cePt r⟫ +
        2 * (1 : ℝ) * ‖cePt ((5 / 4 : ℝ) * r) - cePt r‖ ^ 2) :
    w = cePt ((5 / 4 : ℝ) * r) := by
  have h1 : ⟪cePt (-r), w - cePt r⟫ + 2 * (1 : ℝ) * ‖w - cePt r‖ ^ 2 =
      2 * ‖w - cePt ((5 / 4 : ℝ) * r)‖ ^ 2 - (1 / 8 : ℝ) * r ^ 2 := by
    have hsplit : w - cePt r = (w - cePt ((5 / 4 : ℝ) * r)) + cePt ((1 / 4 : ℝ) * r) := by
      have hdiff : cePt ((5 / 4 : ℝ) * r) - cePt r = cePt ((1 / 4 : ℝ) * r) := by
        rw [← cePt_sub]; congr 1; ring
      rw [← hdiff, sub_add_sub_cancel]
    have hcr : cePt (-r) = (-4 : ℝ) • cePt ((1 / 4 : ℝ) * r) := by
      rw [cePt_smul]; congr 1; ring
    rw [hsplit, norm_add_sq_real, inner_add_right, hcr, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_cePt_sq,
      real_inner_comm (w - cePt ((5 / 4 : ℝ) * r)) (cePt ((1 / 4 : ℝ) * r))]
    ring
  have h2 : ⟪cePt (-r), cePt ((5 / 4 : ℝ) * r) - cePt r⟫ +
      2 * (1 : ℝ) * ‖cePt ((5 / 4 : ℝ) * r) - cePt r‖ ^ 2 = -(1 / 8 : ℝ) * r ^ 2 := by
    rw [← cePt_sub, inner_cePt, norm_cePt_sq]; ring
  rw [h1, h2] at hmin
  have hnorm_zero : ‖w - cePt ((5 / 4 : ℝ) * r)‖ = 0 := by
    nlinarith [sq_nonneg ‖w - cePt ((5 / 4 : ℝ) * r)‖, norm_nonneg (w - cePt ((5 / 4 : ℝ) * r))]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm_zero)

/-- Concrete 1-dimensional counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the printed
`\|y^\ast - y_k\|^2` curvature remainder in Lemma 4.1 (`NonconvexFISTA_Ver6.tex:641`) and
Equation (26) (`NonconvexFISTA_Ver6.tex:726`) at `k = 2` (`n = 2`), while confirming that the
repaired `\|y^\ast - x_k\|^2` inequality holds. -/
theorem key_inequality_printed_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 10
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 1) → EReal := Optimization.erealIndicator Ω
    let y₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let yStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 10
    IsSmoothCompositeProblem f h Ω 1 10 ∧
      lowerCurvatureModulus f Ω = 1 ∧
      h y₀ ≠ ⊤ ∧
      h yStar ≠ ⊤ ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), h z ≠ ⊤ →
        TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) ∧
      ∃ y x v Lseq, IsMFISTASeq f h Ω 1 y₀ y x v Lseq ∧
        ¬ (TauCeti.nesterovWeight 1 ^ 2 *
              (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
            TauCeti.nesterovWeight 0 ^ 2 *
              (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
            (Lseq 2 / 2) * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - y 1‖ ^ 2 +
            1 * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - x 2‖ ^ 2 ≤
            2 * 1 * (‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - yStar‖ ^ 2 -
                ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
              ((lowerCurvatureModulus f Ω - Lseq 2) / 2) * TauCeti.nesterovWeight 1 *
                ‖yStar - y 2‖ ^ 2 +
              (Lseq 2 / 2) * TauCeti.nesterovWeight 1 * ‖y 1 - yStar‖ ^ 2) ∧
        ¬ (TauCeti.nesterovWeight 1 ^ 2 *
              (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
            (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
              Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
            1 * ∑ k ∈ Finset.Icc 2 2,
              TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
            2 * 1 * (‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 -
                ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
                (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
                  ‖yStar - y k‖ ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
                Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2) ∧
        (TauCeti.nesterovWeight 1 ^ 2 *
              (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
            TauCeti.nesterovWeight 0 ^ 2 *
              (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
            (Lseq 2 / 2) * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - y 1‖ ^ 2 +
            1 * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - x 2‖ ^ 2 ≤
            2 * 1 * (‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - yStar‖ ^ 2 -
                ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
              ((lowerCurvatureModulus f Ω - Lseq 2) / 2) * TauCeti.nesterovWeight 1 *
                ‖yStar - x 2‖ ^ 2 +
              (Lseq 2 / 2) * TauCeti.nesterovWeight 1 * ‖y 1 - yStar‖ ^ 2) := by
  intro Ω f h y₀ yStar
  have hp := isSmoothCompositeProblem_neg_half_norm_sq (E := E1) (by norm_num : (0 : ℝ) < 10)
  have hy₀_mem : cePt 1 ∈ Metric.closedBall (0 : E1) 10 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
  have hyStar_mem : cePt 10 ∈ Metric.closedBall (0 : E1) 10 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
  have hm : lowerCurvatureModulus f Ω = 1 := by
    refine lowerCurvatureModulus_neg_half_norm_sq (convex_closedBall (0 : E1) 10)
      ⟨cePt 10, hyStar_mem, 0, Metric.mem_closedBall_self (by norm_num), ?_⟩
    intro h0
    have h1 : ‖cePt 10‖ = ‖(0 : E1)‖ := congrArg norm h0
    rw [norm_cePt, norm_zero] at h1
    norm_num at h1
  have hmin : ∀ z : E1, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z := by
    intro z hz
    dsimp only [f, h, yStar] at hz ⊢
    simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at hz
    have hz_norm : ‖z‖ ≤ 10 := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hz
    change -(1 / 2 : ℝ) * ‖cePt 10‖ ^ 2 +
        (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt 10)).toReal ≤
      -(1 / 2 : ℝ) * ‖z‖ ^ 2 +
        (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) z).toReal
    rw [Optimization.erealIndicator_of_mem hyStar_mem,
      Optimization.erealIndicator_of_mem hz, norm_cePt_sq]
    norm_num
    nlinarith [norm_nonneg z]
  have hy₀_dom : h y₀ ≠ ⊤ := by
    dsimp only [h, y₀]
    change Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt 1) ≠ ⊤
    simp [hy₀_mem]
  have hyStar_dom : h yStar ≠ ⊤ := by
    dsimp only [h, yStar]
    change Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt 10) ≠ ⊤
    simp [hyStar_mem]
  obtain ⟨y, x, v, Lseq, hs, -, -⟩ := exists_isMFISTASeq hp hy₀_dom
  have hy0_eq : y 0 = cePt 1 := hs.1
  have hx1_eq : x 1 = cePt 1 := hs.2.1
  have hL1_eq : Lseq 1 = 0 := hs.2.2.1
  have hgrad_cePt : ∀ r : ℝ, gradient (fun w : E1 ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2) (cePt r) =
      cePt (-r) := fun r ↦ by
    rw [gradient_const_mul_norm_sq, cePt_smul]
    congr 1; ring
  have hy1_eq : y 1 = cePt (5 / 4) := by
    have hz1 : cePt (5 / 4) ∈ Metric.closedBall (0 : E1) 10 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
    have hy1_mem : y 1 ∈ Metric.closedBall (0 : E1) 10 := by
      have h1 := (hs.2.2.2.1 1 le_rfl).1
      simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at h1
      exact h1
    have hopt := (hs.2.2.2.1 1 le_rfl).2 (cePt (5 / 4)) (by
      change Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt (5 / 4)) ≠ ⊤
      simp [hz1])
    simp only [Nat.sub_self, hx1_eq, hL1_eq, perturbedQuadLinearization_def, perturbedQuad_def,
      perturbedQuadGrad_def, zero_div, zero_mul, add_zero, zero_smul,
      Optimization.erealIndicator_of_mem hy1_mem, Optimization.erealIndicator_of_mem hz1,
      hgrad_cePt] at hopt
    have hstep : ⟪cePt (-1), y 1 - cePt 1⟫ + 2 * (1 : ℝ) * ‖y 1 - cePt 1‖ ^ 2 ≤
        ⟪cePt (-1), cePt ((5 / 4 : ℝ) * 1) - cePt 1⟫ +
          2 * (1 : ℝ) * ‖cePt ((5 / 4 : ℝ) * 1) - cePt 1‖ ^ 2 := by
      norm_num at hopt ⊢
      linarith
    simpa using unique_quad_step_cePt hstep
  have hx2_eq : x 2 = cePt (5 / 4) := by
    have hstep := hs.2.2.2.2.2.1 1 le_rfl
    simp only [Nat.reduceAdd, Nat.sub_self, TauCeti.nesterovWeight_zero, sub_self, zero_div,
      zero_smul, add_zero, hy1_eq] at hstep
    have hmem : cePt (5 / 4) ∈ Metric.closedBall (0 : E1) 10 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
    rwa [Optimization.metricProj_eq_self hmem] at hstep
  have hL2_eq : Lseq 2 = 0 := by
    have hstep := hs.2.2.2.2.2.2 1 le_rfl
    simp only [Nat.reduceAdd, hy1_eq, hx2_eq, adaptiveCurvatureRatio_self, max_self] at hstep
    exact hstep
  have hy2_eq : y 2 = cePt (25 / 16) := by
    have hz2 : cePt ((5 / 4 : ℝ) * (5 / 4)) ∈ Metric.closedBall (0 : E1) 10 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
    have hy2_mem : y 2 ∈ Metric.closedBall (0 : E1) 10 := by
      have h2 := (hs.2.2.2.1 2 (by omega)).1
      simp only [ne_eq, Optimization.erealIndicator_eq_top_iff, not_not] at h2
      exact h2
    have hopt := (hs.2.2.2.1 2 (by omega)).2 (cePt ((5 / 4 : ℝ) * (5 / 4))) (by
      change Optimization.erealIndicator (Metric.closedBall (0 : E1) 10)
        (cePt ((5 / 4 : ℝ) * (5 / 4))) ≠ ⊤
      simp [hz2])
    simp only [Nat.reduceSubDiff, hx2_eq, hL2_eq, perturbedQuadLinearization_def, perturbedQuad_def,
      perturbedQuadGrad_def, zero_div, zero_mul, add_zero, zero_smul,
      Optimization.erealIndicator_of_mem hy2_mem, Optimization.erealIndicator_of_mem hz2,
      hgrad_cePt] at hopt
    have hstep : ⟪cePt (-(5 / 4)), y 2 - cePt (5 / 4)⟫ +
          2 * (1 : ℝ) * ‖y 2 - cePt (5 / 4)‖ ^ 2 ≤
        ⟪cePt (-(5 / 4)), cePt ((5 / 4 : ℝ) * (5 / 4)) - cePt (5 / 4)⟫ +
          2 * (1 : ℝ) * ‖cePt ((5 / 4 : ℝ) * (5 / 4)) - cePt (5 / 4)‖ ^ 2 := by
      linarith
    have heq := unique_quad_step_cePt hstep
    norm_num at heq
    exact heq
  have hy1_mem : cePt (5 / 4) ∈ Metric.closedBall (0 : E1) 10 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
  have hy2_mem : cePt (25 / 16) ∈ Metric.closedBall (0 : E1) 10 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_cePt]; norm_num
  have ha1_sq : TauCeti.nesterovWeight 1 ^ 2 = TauCeti.nesterovWeight 1 + 1 := by
    have hrec := TauCeti.nesterovWeight_sq_sub 0
    rw [TauCeti.nesterovWeight_zero] at hrec
    linarith
  have ha1_ge : 1 ≤ TauCeti.nesterovWeight 1 := TauCeti.one_le_nesterovWeight 1
  have hobj1 : TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar = 1575 / 32 := by
    dsimp only [f, h]
    change -(1 / 2 : ℝ) * ‖y 1‖ ^ 2 +
        (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (y 1)).toReal -
        (-(1 / 2 : ℝ) * ‖cePt 10‖ ^ 2 +
          (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt 10)).toReal) =
      1575 / 32
    rw [hy1_eq, Optimization.erealIndicator_of_mem hy1_mem,
      Optimization.erealIndicator_of_mem hyStar_mem, norm_cePt_sq, norm_cePt_sq]
    norm_num
  have hobj2 : TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar = 24975 / 512 := by
    dsimp only [f, h]
    change -(1 / 2 : ℝ) * ‖y 2‖ ^ 2 +
        (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (y 2)).toReal -
        (-(1 / 2 : ℝ) * ‖cePt 10‖ ^ 2 +
          (Optimization.erealIndicator (Metric.closedBall (0 : E1) 10) (cePt 10)).toReal) =
      24975 / 512
    rw [hy2_eq, Optimization.erealIndicator_of_mem hy2_mem,
      Optimization.erealIndicator_of_mem hyStar_mem, norm_cePt_sq, norm_cePt_sq]
    norm_num
  have hnorm_y2_x2 : ‖y 2 - x 2‖ ^ 2 = 25 / 256 := by
    rw [hy2_eq, hx2_eq, ← cePt_sub, norm_cePt_sq]; norm_num
  have hnorm_mom0 : ‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - yStar‖ ^ 2 = 1225 / 16 := by
    change ‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - cePt 10‖ ^ 2 = 1225 / 16
    rw [TauCeti.nesterovWeight_zero, one_smul, sub_add_cancel, hy1_eq, ← cePt_sub, norm_cePt_sq]
    norm_num
  have hnorm_mom1 : ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2 =
      ((5 / 16 : ℝ) * TauCeti.nesterovWeight 1 - 35 / 4) ^ 2 := by
    have hv : TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar =
        cePt ((5 / 16 : ℝ) * TauCeti.nesterovWeight 1 - 35 / 4) := by
      change TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - cePt 10 =
        cePt ((5 / 16 : ℝ) * TauCeti.nesterovWeight 1 - 35 / 4)
      rw [hy2_eq, hy1_eq, ← cePt_sub, cePt_smul, ← cePt_add, ← cePt_sub]
      congr 1; ring
    rw [hv, norm_cePt_sq]
  have hnorm_ystar_y2 : ‖yStar - y 2‖ ^ 2 = 18225 / 256 := by
    change ‖cePt 10 - y 2‖ ^ 2 = 18225 / 256
    rw [hy2_eq, ← cePt_sub, norm_cePt_sq]; norm_num
  have hprinted_false : ¬ (TauCeti.nesterovWeight 1 ^ 2 *
        (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
      TauCeti.nesterovWeight 0 ^ 2 *
        (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
      (Lseq 2 / 2) * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - y 1‖ ^ 2 +
      1 * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - x 2‖ ^ 2 ≤
      2 * 1 * (‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
        ((lowerCurvatureModulus f Ω - Lseq 2) / 2) * TauCeti.nesterovWeight 1 *
          ‖yStar - y 2‖ ^ 2 +
        (Lseq 2 / 2) * TauCeti.nesterovWeight 1 * ‖y 1 - yStar‖ ^ 2) := by
    rw [hobj2, hobj1, hL2_eq, hnorm_y2_x2, hnorm_mom0, hnorm_mom1, hm, hnorm_ystar_y2,
      TauCeti.nesterovWeight_zero]
    intro hle
    nlinarith
  have hsum_printed_false : ¬ (TauCeti.nesterovWeight 1 ^ 2 *
        (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
      (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
        Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      1 * ∑ k ∈ Finset.Icc 2 2,
        TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      2 * 1 * (‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
          (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
            ‖yStar - y k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 2,
          Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2) := by
    have hset : Finset.Icc 2 2 = {2} := Finset.Icc_self 2
    rw [hset, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton]
    intro hle
    apply hprinted_false
    rw [TauCeti.nesterovWeight_zero, one_smul, one_pow, one_mul]
    linarith
  have hrepaired : TauCeti.nesterovWeight 1 ^ 2 *
        (TauCeti.compositeObj f h (y 2) - TauCeti.compositeObj f h yStar) -
      TauCeti.nesterovWeight 0 ^ 2 *
        (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
      (Lseq 2 / 2) * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - y 1‖ ^ 2 +
      1 * TauCeti.nesterovWeight 1 ^ 2 * ‖y 2 - x 2‖ ^ 2 ≤
      2 * 1 * (‖TauCeti.nesterovWeight 0 • (y 1 - y 0) + y 0 - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight 1 • (y 2 - y 1) + y 1 - yStar‖ ^ 2) +
        ((lowerCurvatureModulus f Ω - Lseq 2) / 2) * TauCeti.nesterovWeight 1 *
          ‖yStar - x 2‖ ^ 2 +
        (Lseq 2 / 2) * TauCeti.nesterovWeight 1 * ‖y 1 - yStar‖ ^ 2 :=
    key_inequality hs hp hy₀_dom (by omega : 2 ≤ 2) hyStar_dom
  exact ⟨hp, hm, hy₀_dom, hyStar_dom, hmin, y, x, v, Lseq, hs,
    hprinted_false, hsum_printed_false, hrepaired⟩

end Lemma41DiscrepancyCounterexample

end Papers.arxiv_2508_13302

end
