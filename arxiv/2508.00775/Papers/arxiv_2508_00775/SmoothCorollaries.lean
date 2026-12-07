module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2508_00775.Characterization
public import Papers.arxiv_2508_00775.SmoothClasses

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Optimization Corollaries, Sharp Rate Counterexamples, and Linear-System QP

This module formalizes the complete characterization of linearly convergent augmented gradient
descent over smooth restricted-secant objectives, periodic perturbations of Nesterov's accelerated
gradient (NAG) method over strongly convex smooth objectives, concrete counterexamples establishing
the sharp step-size and subsampled-decay normalizations, and the linear-system quadratic program
instantiation from Andrea Martin, Ian R. Manchester, and Luca Furieri, *Learning to Optimize with
Guarantees: A Complete Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`,
Sections 3.1 and 4.2), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».corollary1_rsi_of_mem_Ioo`, `Papers.«arxiv-2508.00775».corollary1_rsi`,
  `Papers.«arxiv-2508.00775».corollary1_rsi_two_mul`, and
  `Papers.«arxiv-2508.00775».infDist_argminSet_neuralDecayAug_gradDescent_rsi`: complete
  characterization of augmented gradient descent over `RsiSmoothClass H β μ` for
  `η ∈ (0, μ / β ^ 2)` and at optimal `η = μ / (2 * β ^ 2)`, un-halved correspondence on
  `RsiSmoothClass H β (2 * μ)`, and closed-loop specialization of `neuralDecayAug` on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2508.00775».rsiLiteralRateCounterexample` and
  `Papers.«arxiv-2508.00775».counterexample_corollary1_literal_rsi_rate`: explicit 2D strongly
  convex quadratic `F(x) = (1 / 5) x_0^2 + (1 / 2) x_1^2` in `StronglyConvexSmoothClass _ 1 (2 / 5)`
  and `RsiSmoothClass _ 1 (4 / 5)` refuting `MemPExpHat` and trajectory decay at literal `η = 4 / 5`
  and `γ = 3 / 5` even under `constAug 0`.
* `Papers.«arxiv-2508.00775».nagOutput`, `Papers.«arxiv-2508.00775».exists_nag_period_lt_pow`,
  `Papers.«arxiv-2508.00775».corollary2_nag_periodic_decay`,
  `Papers.«arxiv-2508.00775».corollary2_nag_periodic_memPExp`,
  `Papers.«arxiv-2508.00775».corollary2_nag_periodic_memPExpHat`, and
  `Papers.«arxiv-2508.00775».counterexample_corollary2_unscaled_subsampled_rate`: primal output map,
  period existence, periodic NAG perturbation guarantees, and the counterexample on
  `EuclideanSpace ℝ (Fin d)` (`d > 0`) separating per-period `τ * γ` from subsampled `(τ * γ) ^ N`.
* `Papers.«arxiv-2508.00775».linearSystemQP`, `Papers.«arxiv-2508.00775».linearSystemAlgoCost`,
  `Papers.«arxiv-2508.00775».LinearSystemQPClass`, and
  `Papers.«arxiv-2508.00775».linearSystemQP_augmented_nag_convergence`: the least-squares objective
  `‖A x - b‖ ^ 2`, adjoint expansion, gradient formula, `StronglyConvexSmoothClass` membership,
  unique solvability `A xStar = b`, and augmented NAG convergence at rate
  `τ * √(1 - 1 / √(L₀ / μ₀))`.

## Source correspondence

* Section 3.1, Corollary 1 (`main.tex`, lines 201–223) and Section 4.1 equation (18) (`main.tex`,
  lines 401–407): `corollary1_rsi_of_mem_Ioo`, `corollary1_rsi`, `corollary1_rsi_two_mul`,
  `infDist_argminSet_neuralDecayAug_gradDescent_rsi`, `rsiLiteralRateCounterexample`, and
  `counterexample_corollary1_literal_rsi_rate`.
* Section 3.1, Corollary 2 (`main.tex`, lines 246–274): `nagOutput`,
  `nagOutput_mem_argminSet_of_mem_fixedPointSet_nagBaseline`,
  `norm_nagOutput_sub_le_infDist_fixedPointSet`, `exists_nag_period_lt_pow`,
  `corollary2_nag_periodic_decay_of_cert`, `corollary2_nag_periodic_decay`,
  `corollary2_nag_periodic_decay_of_eval_mul_pow`, `corollary2_nag_periodic_memPExp_of_cert`,
  `corollary2_nag_periodic_memPExp`, `corollary2_nag_periodic_memPExpHat_of_cert`,
  `corollary2_nag_periodic_memPExpHat`, and `counterexample_corollary2_unscaled_subsampled_rate`.
* Section 4.2, equation (20) (`main.tex`, lines 415–441): `linearSystemQP`, `linearSystemAlgoCost`,
  `linearSystemQP_eq_inner_adjoint`, `gradient_linearSystemQP`,
  `linearSystemQP_mem_stronglyConvexSmoothClass`, `existsUnique_apply_eq_and_argminSet_eq`,
  `LinearSystemQPClass`, and `linearSystemQP_augmented_nag_convergence`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2508_00775

/-! ### Complete characterization for augmented gradient descent on smooth RSI objectives -/

section RsiCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem gradient_eq_of_hasFDerivAt_innerSL' {F : H → ℝ} {g x : H}
    (h : HasFDerivAt F (innerSL ℝ g) x) : gradient F x = g := by
  have hdual : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by ext; rfl
  rw [← hdual, ← hasGradientAt_iff_hasFDerivAt] at h
  exact h.gradient

/-- Complete characterization of linearly convergent augmented gradient descent on
`RsiSmoothClass H β μ` (`0 < μ`, `μ < 2 * β`) for `η ∈ Set.Ioo 0 (μ / β ^ 2)` at contraction rate
`γ = Real.sqrt (1 - η * μ + η ^ 2 * β ^ 2)`: completeness over regular algorithms in `MemPExp`,
trajectory-level decay to `argminSet F`, and initial-distance-scaled `MemPExp` / `MemPExpHat`. -/
theorem corollary1_rsi_of_mem_Ioo [ProperSpace H] {β μ η : ℝ}
    (hμ : 0 < μ) (hμβ : μ < 2 * β) (hη : η ∈ Set.Ioo 0 (μ / β ^ 2)) :
    let γ : ℝ := Real.sqrt (1 - η * μ + η ^ 2 * β ^ 2)
    (∀ (m : ℕ) (σ : Alg (H → ℝ) H), MemPExp (gradDescentBaseline η) (RsiSmoothClass H β μ) m γ σ →
      IsRegularAlg m γ (RsiSmoothClass H β μ) σ →
      (∀ (F : H → ℝ) (x₀ : H),
        iterates (augmentedAlg (gradDescentBaseline η) (matchingAug (gradDescentBaseline η) σ))
          F x₀ = iterates σ F x₀) ∧
      (∀ F ∈ RsiSmoothClass H β μ, ∀ x₀ : H,
        (fun t ↦ matchingAug (gradDescentBaseline η) σ t F
          (iterateHistory (augmentedAlg (gradDescentBaseline η)
            (matchingAug (gradDescentBaseline η) σ)) F x₀ t)) ∈ ExpDecaySeq H m γ)) ∧
    (∀ (m : ℕ) (v : Alg (H → ℝ) H), ∀ F ∈ RsiSmoothClass H β μ, ∀ x₀ : H,
      (fun t ↦ v t F (iterateHistory (augmentedAlg (gradDescentBaseline η) v) F x₀ t)) ∈
        ExpDecaySeq H m γ →
      (fun t ↦ Metric.infDist (iterates (augmentedAlg (gradDescentBaseline η) v) F x₀ t)
        (argminSet F)) ∈ ExpDecaySeq ℝ (m + 1) γ) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (H → ℝ) H), pv ∈ PolyClass m →
      (∀ F ∈ RsiSmoothClass H β μ, ∀ (t : ℕ) (hist : Fin (t + 1) → H),
        ‖v t F hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (argminSet F)) →
      MemPExp (gradDescentBaseline η) (RsiSmoothClass H β μ) (m + 1) γ
        (augmentedAlg (gradDescentBaseline η) v) ∧
      MemPExpHat (gradDescentBaseline η) (RsiSmoothClass H β μ) γ
        (augmentedAlg (gradDescentBaseline η) v)) := by
  intro γ
  have hExp := gradDescentBaseline_memExp_rsi_of_mem_Ioo (H := H) hμ hμβ hη
  have hLip : ∀ F ∈ RsiSmoothClass H β μ, ∃ K : NNReal, LipschitzWith K (gradDescentBaseline η F) :=
    fun F hF ↦ ⟨_, lipschitzWith_gradDescentBaseline hη.1.le (mem_rsiSmoothClass_iff.mp hF).2.2.1⟩
  refine ⟨fun _ σ hσ hReg ↦ ⟨iterates_augmentedAlg_matchingAug (gradDescentBaseline η) σ,
      fun _ hF x₀ ↦ matchingAug_mem_expDecaySeq hLip hσ hReg hF x₀⟩,
    fun _ v _ hF x₀ hv ↦ ?_, fun _ pv v hpv hscale ↦ ?_⟩
  · have htraj := infDist_augmentedAlg_mem_expDecaySeq_of_memExp hExp hF x₀ hv
    rwa [fixedPointSet_gradDescentBaseline_of_rsi hη.1 hF] at htraj
  · have hpexp := augmentedAlg_memPExp_of_memExp_of_scaled hExp hpv fun F hF t hist ↦ by
      rw [fixedPointSet_gradDescentBaseline_of_rsi hη.1 hF]; exact hscale F hF t hist
    exact ⟨hpexp, hpexp.memPExpHat⟩

/-- Complete characterization of linearly convergent augmented gradient descent on
`RsiSmoothClass H β μ` (`0 < μ < 2 * β`) at optimal step size `μ / (2 * β ^ 2)` and contraction
rate `Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))`. -/
theorem corollary1_rsi [ProperSpace H] {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ < 2 * β) :
    (∀ (m : ℕ) (σ : Alg (H → ℝ) H),
      MemPExp (gradDescentBaseline (μ / (2 * β ^ 2))) (RsiSmoothClass H β μ) m
        (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) σ →
      IsRegularAlg m (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) (RsiSmoothClass H β μ) σ →
      (∀ (F : H → ℝ) (x₀ : H),
        iterates (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2)))
          (matchingAug (gradDescentBaseline (μ / (2 * β ^ 2))) σ)) F x₀ = iterates σ F x₀) ∧
      (∀ F ∈ RsiSmoothClass H β μ, ∀ x₀ : H,
        (fun t ↦ matchingAug (gradDescentBaseline (μ / (2 * β ^ 2))) σ t F
          (iterateHistory (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2)))
            (matchingAug (gradDescentBaseline (μ / (2 * β ^ 2))) σ)) F x₀ t)) ∈
          ExpDecaySeq H m (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))))) ∧
    (∀ (m : ℕ) (v : Alg (H → ℝ) H), ∀ F ∈ RsiSmoothClass H β μ, ∀ x₀ : H,
      (fun t ↦ v t F (iterateHistory
        (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2))) v) F x₀ t)) ∈
        ExpDecaySeq H m (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) →
      (fun t ↦ Metric.infDist
        (iterates (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2))) v) F x₀ t)
        (argminSet F)) ∈ ExpDecaySeq ℝ (m + 1) (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2)))) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (H → ℝ) H), pv ∈ PolyClass m →
      (∀ F ∈ RsiSmoothClass H β μ, ∀ (t : ℕ) (hist : Fin (t + 1) → H),
        ‖v t F hist‖ ≤ pv.eval (t : ℝ) * (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) ^ t *
          Metric.infDist (hist 0) (argminSet F)) →
      MemPExp (gradDescentBaseline (μ / (2 * β ^ 2))) (RsiSmoothClass H β μ) (m + 1)
        (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2)))
        (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2))) v) ∧
      MemPExpHat (gradDescentBaseline (μ / (2 * β ^ 2))) (RsiSmoothClass H β μ)
        (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2)))
        (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2))) v)) := by
  have hβ : 0 < β := by linarith
  have hη : μ / (2 * β ^ 2) ∈ Set.Ioo 0 (μ / β ^ 2) :=
    ⟨by positivity, (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos hβ])⟩
  have hrate : Real.sqrt (1 - (μ / (2 * β ^ 2)) * μ + (μ / (2 * β ^ 2)) ^ 2 * β ^ 2) =
      Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2)) := by congr 1; field_simp [hβ.ne']; ring
  have hgen := corollary1_rsi_of_mem_Ioo (H := H) hμ hμβ hη
  dsimp only at hgen; rwa [hrate] at hgen

/-- Un-halved RSI normalization correspondence: on `RsiSmoothClass H β (2 * μ)` with `0 < μ < β`,
the step size `μ / β ^ 2` and rate `Real.sqrt (1 - μ ^ 2 / β ^ 2)` hold verbatim. -/
theorem corollary1_rsi_two_mul [ProperSpace H] {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    (∀ (m : ℕ) (σ : Alg (H → ℝ) H),
      MemPExp (gradDescentBaseline (μ / β ^ 2)) (RsiSmoothClass H β (2 * μ)) m
        (Real.sqrt (1 - μ ^ 2 / β ^ 2)) σ →
      IsRegularAlg m (Real.sqrt (1 - μ ^ 2 / β ^ 2)) (RsiSmoothClass H β (2 * μ)) σ →
      (∀ (F : H → ℝ) (x₀ : H),
        iterates (augmentedAlg (gradDescentBaseline (μ / β ^ 2))
          (matchingAug (gradDescentBaseline (μ / β ^ 2)) σ)) F x₀ = iterates σ F x₀) ∧
      (∀ F ∈ RsiSmoothClass H β (2 * μ), ∀ x₀ : H,
        (fun t ↦ matchingAug (gradDescentBaseline (μ / β ^ 2)) σ t F
          (iterateHistory (augmentedAlg (gradDescentBaseline (μ / β ^ 2))
            (matchingAug (gradDescentBaseline (μ / β ^ 2)) σ)) F x₀ t)) ∈
          ExpDecaySeq H m (Real.sqrt (1 - μ ^ 2 / β ^ 2)))) ∧
    (∀ (m : ℕ) (v : Alg (H → ℝ) H), ∀ F ∈ RsiSmoothClass H β (2 * μ), ∀ x₀ : H,
      (fun t ↦ v t F (iterateHistory
        (augmentedAlg (gradDescentBaseline (μ / β ^ 2)) v) F x₀ t)) ∈
        ExpDecaySeq H m (Real.sqrt (1 - μ ^ 2 / β ^ 2)) →
      (fun t ↦ Metric.infDist
        (iterates (augmentedAlg (gradDescentBaseline (μ / β ^ 2)) v) F x₀ t)
        (argminSet F)) ∈ ExpDecaySeq ℝ (m + 1) (Real.sqrt (1 - μ ^ 2 / β ^ 2))) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg (H → ℝ) H), pv ∈ PolyClass m →
      (∀ F ∈ RsiSmoothClass H β (2 * μ), ∀ (t : ℕ) (hist : Fin (t + 1) → H),
        ‖v t F hist‖ ≤ pv.eval (t : ℝ) * (Real.sqrt (1 - μ ^ 2 / β ^ 2)) ^ t *
          Metric.infDist (hist 0) (argminSet F)) →
      MemPExp (gradDescentBaseline (μ / β ^ 2)) (RsiSmoothClass H β (2 * μ)) (m + 1)
        (Real.sqrt (1 - μ ^ 2 / β ^ 2))
        (augmentedAlg (gradDescentBaseline (μ / β ^ 2)) v) ∧
      MemPExpHat (gradDescentBaseline (μ / β ^ 2)) (RsiSmoothClass H β (2 * μ))
        (Real.sqrt (1 - μ ^ 2 / β ^ 2))
        (augmentedAlg (gradDescentBaseline (μ / β ^ 2)) v)) := by
  have hβ : 0 < β := hμ.trans hμβ
  have hη_eq : (2 * μ) / (2 * β ^ 2) = μ / β ^ 2 := by field_simp [hβ.ne']
  have hγ_eq : Real.sqrt (1 - (2 * μ) ^ 2 / (4 * β ^ 2)) = Real.sqrt (1 - μ ^ 2 / β ^ 2) := by
    congr 1; field_simp [hβ.ne']; ring
  have hcor := corollary1_rsi (H := H) (by positivity : 0 < 2 * μ) (by linarith : 2 * μ < 2 * β)
  rwa [hη_eq, hγ_eq] at hcor

end RsiCharacterization

/-- Specialization of `neuralDecayAug` to gradient descent on
`RsiSmoothClass (EuclideanSpace ℝ (Fin d)) β μ` (`0 < μ`, `μ < 2 * β`). -/
theorem infDist_argminSet_neuralDecayAug_gradDescent_rsi {d mBar : ℕ} {β μ : ℝ}
    {α : Fin (mBar + 1) → ℝ} (hμ : 0 < μ) (hμβ : μ < 2 * β) (hα : ∀ s : Fin (mBar + 1), 0 ≤ α s)
    (D : Alg (EuclideanSpace ℝ (Fin d) → ℝ) (EuclideanSpace ℝ (Fin d)))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : F ∈ RsiSmoothClass (EuclideanSpace ℝ (Fin d)) β μ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg (gradDescentBaseline (μ / (2 * β ^ 2)))
        (neuralDecayAug α (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) D)) F x₀ t)
      (argminSet F)) ∈ ExpDecaySeq ℝ (mBar + 1) (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) := by
  have hβ : 0 < β := by linarith
  have htraj := infDist_augmentedAlg_neuralDecayAug_mem_expDecaySeq
    (gradDescentBaseline_memExp_rsi (H := EuclideanSpace ℝ (Fin d)) hμ hμβ) hα D hF x₀
  rwa [fixedPointSet_gradDescentBaseline_of_rsi (by positivity) hF] at htraj

/-! ### 2D strongly convex counterexample to the un-halved RSI step size and rate -/

/-- Anisotropic 2D quadratic `F(x) = (1 / 5) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)` (`β = 1`, strong convexity `2 / 5`, RSI constant `μ = 4 / 5`). -/
def rsiLiteralRateCounterexample (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 5 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2

/-- Unfolding equation for `rsiLiteralRateCounterexample`. -/
theorem rsiLiteralRateCounterexample_def : rsiLiteralRateCounterexample =
    fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 5 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

/-- Pointwise evaluation of `rsiLiteralRateCounterexample`. -/
@[simp, grind =]
theorem rsiLiteralRateCounterexample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rsiLiteralRateCounterexample x = (1 / 5 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 := rfl

private theorem hasFDerivAt_rsiLiteralRateCounterexample (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt rsiLiteralRateCounterexample
      (innerSL ℝ (WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then (2 / 5 : ℝ) * x 0 else x 1)) x := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hsq : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := fun s ↦ by
    have h := (hasDerivAt_id' s).mul (hasDerivAt_id' s)
    have hfn : ((fun r : ℝ ↦ r) * fun r : ℝ ↦ r) = fun r : ℝ ↦ r ^ 2 := by ext r; simp [sq]
    rwa [hfn, show 1 * s + s * 1 = 2 * s by ring] at h
  have hd₀ := ((hsq (x 0)).const_mul (1 / 5 : ℝ)).comp_hasFDerivAt x p₀.hasFDerivAt
  have hd₁ := ((hsq (x 1)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x p₁.hasFDerivAt
  have hsum := hd₀.add hd₁
  have hfun : (((fun r : ℝ ↦ (1 / 5 : ℝ) * r ^ 2) ∘ ⇑p₀) +
      ((fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ∘ ⇑p₁)) = rsiLiteralRateCounterexample := by
    ext y; simp [rsiLiteralRateCounterexample_apply, p₀, p₁]
  rw [hfun] at hsum; refine hsum.congr_fderiv ?_; ext v
  change (1 / 5 : ℝ) * (2 * x.ofLp 0) * v.ofLp 0 + (1 / 2 : ℝ) * (2 * x.ofLp 1) * v.ofLp 1 =
    ⟪WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 / 5 : ℝ) * x.ofLp 0 else x.ofLp 1), v⟫_ℝ
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]; ring

private theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Explicit 2D strongly convex counterexample to the un-halved RSI step size and rate:
`rsiLiteralRateCounterexample` belongs to `StronglyConvexSmoothClass _ 1 (2 / 5)` and
`RsiSmoothClass _ 1 (4 / 5)`, yet at literal step size `μ / β ^ 2 = 4 / 5` and literal rate
`Real.sqrt (1 - μ ^ 2 / β ^ 2) = 3 / 5`, even under `constAug 0`, `augmentedAlg` fails `MemPExpHat`
and its trajectory from `EuclideanSpace.single 0 1` fails `ExpDecaySeq ℝ m' (3 / 5)` for all
`m' : ℕ`. -/
theorem counterexample_corollary1_literal_rsi_rate :
    rsiLiteralRateCounterexample ∈ StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin 2)) 1 (2 / 5) ∧
      rsiLiteralRateCounterexample ∈ RsiSmoothClass (EuclideanSpace ℝ (Fin 2)) 1 (4 / 5) ∧
      ((4 / 5 : ℝ) / (1 : ℝ) ^ 2 = 4 / 5 ∧
        Real.sqrt (1 - (4 / 5 : ℝ) ^ 2 / (1 : ℝ) ^ 2) = 3 / 5) ∧
      (∀ m : ℕ, (0 : ℕ → EuclideanSpace ℝ (Fin 2)) ∈
        ExpDecaySeq (EuclideanSpace ℝ (Fin 2)) m (3 / 5)) ∧
      ¬ MemPExpHat (gradDescentBaseline (4 / 5))
        (RsiSmoothClass (EuclideanSpace ℝ (Fin 2)) 1 (4 / 5)) (3 / 5)
        (augmentedAlg (gradDescentBaseline (4 / 5)) (constAug 0)) ∧
      ∀ m' : ℕ, (fun t ↦ Metric.infDist
        (iterates (augmentedAlg (gradDescentBaseline (4 / 5)) (constAug 0))
          rsiLiteralRateCounterexample (EuclideanSpace.single 0 (1 : ℝ)) t)
        (argminSet rsiLiteralRateCounterexample)) ∉ ExpDecaySeq ℝ m' (3 / 5) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let g : E2 → E2 := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then (2 / 5 : ℝ) * x 0 else x 1
  have hgrad : gradient rsiLiteralRateCounterexample = g :=
    funext fun x ↦ gradient_eq_of_hasFDerivAt_innerSL' (hasFDerivAt_rsiLiteralRateCounterexample x)
  have hsmooth : TauCeti.HasLipschitzGrad 1 rsiLiteralRateCounterexample
      (gradient rsiLiteralRateCounterexample) := by
    rw [hgrad, TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, hasFDerivAt_rsiLiteralRateCounterexample, fun x y ↦ ?_⟩
    rw [one_mul]; refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_sq_fin_two, norm_sq_fin_two]
    have hg0 : (g x - g y) 0 = (2 / 5 : ℝ) * (x 0 - y 0) := by
      change (2 / 5 : ℝ) * x 0 - (2 / 5 : ℝ) * y 0 = (2 / 5 : ℝ) * (x 0 - y 0); ring
    rw [hg0, show (g x - g y) 1 = x 1 - y 1 from rfl,
      show (x - y) 0 = x 0 - y 0 from rfl, show (x - y) 1 = x 1 - y 1 from rfl]
    nlinarith [sq_nonneg (x 0 - y 0)]
  have hsc_on : StrongConvexOn Set.univ (2 / 5) rsiLiteralRateCounterexample := by
    rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hshift : ∀ z : E2,
        rsiLiteralRateCounterexample z - (2 / 5 : ℝ) / 2 * ‖z‖ ^ 2 = (3 / 10 : ℝ) * (z 1) ^ 2 :=
      fun z ↦ by rw [rsiLiteralRateCounterexample_apply, norm_sq_fin_two]; ring
    simp only [hshift, smul_eq_mul]; rw [show (a • x + b • y) 1 = a * x 1 + b * y 1 from rfl]
    have hdiff : a * ((3 / 10 : ℝ) * (x 1) ^ 2) + b * ((3 / 10 : ℝ) * (y 1) ^ 2) -
        (3 / 10 : ℝ) * (a * x 1 + b * y 1) ^ 2 = (3 / 10 : ℝ) * (a * b * (x 1 - y 1) ^ 2) := by
      rw [show b = 1 - a by linarith]; ring
    nlinarith [hdiff, mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  have hsc : rsiLiteralRateCounterexample ∈ StronglyConvexSmoothClass E2 1 (2 / 5) :=
    mem_stronglyConvexSmoothClass_iff.mpr ⟨by norm_num, by norm_num, hsmooth, hsc_on⟩
  have hargmin : argminSet rsiLiteralRateCounterexample = {0} := by
    refine argminSet_eq_singleton_of_mem_stronglyConvexSmoothClass hsc ?_
    rw [mem_argminSet_iff, isMinOn_univ_iff]; intro y
    rw [rsiLiteralRateCounterexample_apply, rsiLiteralRateCounterexample_apply]
    simp only [Fin.isValue, one_div, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]; positivity
  have hrsi : rsiLiteralRateCounterexample ∈ RsiSmoothClass E2 1 (4 / 5) := by
    refine mem_rsiSmoothClass_iff.mpr ⟨by norm_num, by norm_num, hsmooth, ⟨0, by simp [hargmin]⟩,
      fun x xStar hxStar _ ↦ ?_⟩
    rw [hargmin] at hxStar ⊢
    rw [Set.mem_singleton_iff.mp hxStar, Metric.infDist_singleton, dist_zero_right, sub_zero,
      hgrad, norm_sq_fin_two]
    have hinner : ⟪g x, x⟫_ℝ = (2 / 5 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2 := by
      dsimp only [g]; rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner]; nlinarith [sq_nonneg (x 1)]
  have hparams : (4 / 5 : ℝ) / (1 : ℝ) ^ 2 = 4 / 5 ∧
      Real.sqrt (1 - (4 / 5 : ℝ) ^ 2 / (1 : ℝ) ^ 2) = 3 / 5 :=
    ⟨by norm_num, by rw [show (1 : ℝ) - (4 / 5 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2
      by norm_num, Real.sqrt_sq (by norm_num)]⟩
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp only [e₀]; rw [PiLp.norm_single, norm_one]
  have hiter : ∀ t : ℕ, iterates (augmentedAlg (gradDescentBaseline (4 / 5)) (constAug 0))
      rsiLiteralRateCounterexample e₀ t = ((17 / 25 : ℝ) ^ t) • e₀ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterates_augmentedAlg_succ, constAug_apply, Pi.zero_apply, add_zero, ih,
        gradDescentBaseline_apply, hgrad]
      ext i; fin_cases i
      · change ((17 / 25 : ℝ) ^ t * e₀ 0) -
            (4 / 5 : ℝ) * ((2 / 5 : ℝ) * ((17 / 25 : ℝ) ^ t * e₀ 0)) =
          (17 / 25 : ℝ) ^ (t + 1) * e₀ 0; ring
      · have he01 : e₀ 1 = 0 := by simp [e₀]
        change ((17 / 25 : ℝ) ^ t * e₀ 1) - (4 / 5 : ℝ) * ((17 / 25 : ℝ) ^ t * e₀ 1) =
          (17 / 25 : ℝ) ^ (t + 1) * e₀ 1
        rw [he01]; ring
  have hnot_traj : ∀ m' : ℕ,
      (fun t ↦ Metric.infDist (iterates (augmentedAlg (gradDescentBaseline (4 / 5)) (constAug 0))
        rsiLiteralRateCounterexample e₀ t) (argminSet rsiLiteralRateCounterexample)) ∉
        ExpDecaySeq ℝ m' (3 / 5) := fun m' ↦ by
    refine not_mem_expDecaySeq_of_subseq_ge (by norm_num)
      (by norm_num : (3 / 5 : ℝ) < 17 / 25) one_pos zero_lt_one (fun k ↦ ?_) m'
    rw [one_mul, one_mul, hiter (k + 1), hargmin, Metric.infDist_singleton, dist_zero_right,
      norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
  have hnot_hat : ¬ MemPExpHat (gradDescentBaseline (4 / 5)) (RsiSmoothClass E2 1 (4 / 5)) (3 / 5)
      (augmentedAlg (gradDescentBaseline (4 / 5)) (constAug 0)) := by
    rintro ⟨m', p, hcert⟩
    rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, _, hbound⟩
    have hfix := fixedPointSet_gradDescentBaseline_of_rsi (by norm_num : (0 : ℝ) < 4 / 5) hrsi
    have hd0 : Metric.infDist e₀ (argminSet rsiLiteralRateCounterexample) = 1 := by
      rw [hargmin, Metric.infDist_singleton, dist_zero_right, he₀_norm]
    refine hnot_traj m' (mem_expDecaySeq_iff.mpr ⟨hγ, p, hp, fun t ↦ ?_⟩)
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
    have hb := hbound rsiLiteralRateCounterexample hrsi e₀ t
    rwa [hfix, hd0, mul_one] at hb
  exact ⟨hsc, hrsi, hparams, fun m ↦ zero_mem_expDecaySeq m ⟨by norm_num, by norm_num⟩,
    hnot_hat, hnot_traj⟩

/-! ### Periodic perturbations of Nesterov's accelerated gradient (NAG) method -/

/-- Primal iterate output map `ξ ↦ ξ.fst` extracting `x_t : H` from `ξ_t : WithLp 2 (H × H)`. -/
def nagOutput {H : Type*} (ξ : WithLp 2 (H × H)) : H := ξ.fst

/-- Unfolding equation for `nagOutput`. -/
theorem nagOutput_def {H : Type*} (ξ : WithLp 2 (H × H)) : nagOutput ξ = ξ.fst := rfl

/-- Pointwise evaluation of `nagOutput`. -/
@[simp, grind =]
theorem nagOutput_apply {H : Type*} (ξ : WithLp 2 (H × H)) : nagOutput ξ = ξ.fst := rfl

section NagPeriodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem certifiesPExp_mono_deg {Prob Ξ : Type*} [PseudoMetricSpace Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p : Polynomial ℝ} {m₁ m₂ : ℕ} {γ : ℝ} {ν : Alg Prob Ξ}
    (hcert : CertifiesPExp π ℱ p m₁ γ ν) (hm : m₁ ≤ m₂) : CertifiesPExp π ℱ p m₂ γ ν := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, hne, hbound⟩
  exact certifiesPExp_iff.mpr ⟨hγ, PolyClass.mono hm hp, hne, hbound⟩

/-- Every fixed point `ξStar ∈ fixedPointSet (nagBaseline β μ) F` of `nagBaseline β μ` on
`StronglyConvexSmoothClass H β μ` projects via `nagOutput` to `argminSet F`. -/
theorem nagOutput_mem_argminSet_of_mem_fixedPointSet_nagBaseline {β μ : ℝ} {F : H → ℝ}
    {ξStar : WithLp 2 (H × H)} (hF : F ∈ StronglyConvexSmoothClass H β μ)
    (hξStar : ξStar ∈ fixedPointSet (nagBaseline β μ) F) :
    nagOutput ξStar ∈ argminSet F ∧ ξStar = WithLp.toLp 2 (nagOutput ξStar, nagOutput ξStar) := by
  rw [fixedPointSet_nagBaseline hF] at hξStar
  rcases hξStar with ⟨xStar, hxStar, rfl⟩; exact ⟨hxStar, rfl⟩

/-- When `xStar ∈ argminSet F` for `F ∈ StronglyConvexSmoothClass H β μ`, `nagOutput` reconstructs
`xStar` from any `ξStar ∈ fixedPointSet (nagBaseline β μ) F`. -/
theorem nagOutput_eq_of_mem_fixedPointSet_nagBaseline {β μ : ℝ} {F : H → ℝ}
    {xStar : H} {ξStar : WithLp 2 (H × H)} (hF : F ∈ StronglyConvexSmoothClass H β μ)
    (hxStar : xStar ∈ argminSet F) (hξStar : ξStar ∈ fixedPointSet (nagBaseline β μ) F) :
    nagOutput ξStar = xStar := by
  rw [fixedPointSet_nagBaseline_eq_singleton hF hxStar, Set.mem_singleton_iff] at hξStar
  subst hξStar; rfl

/-- Primal output error bound: for `F ∈ StronglyConvexSmoothClass H β μ` and `xStar ∈ argminSet F`,
`‖nagOutput ξ - xStar‖ ≤ Metric.infDist ξ (fixedPointSet (nagBaseline β μ) F)`. -/
theorem norm_nagOutput_sub_le_infDist_fixedPointSet {β μ : ℝ} {F : H → ℝ} {xStar : H}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) (hxStar : xStar ∈ argminSet F)
    (ξ : WithLp 2 (H × H)) :
    ‖nagOutput ξ - xStar‖ ≤ Metric.infDist ξ (fixedPointSet (nagBaseline β μ) F) := by
  rw [fixedPointSet_nagBaseline_eq_singleton hF hxStar, Metric.infDist_singleton, dist_eq_norm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, nagOutput_apply]
  change ‖ξ.fst - xStar‖ ^ 2 ≤ ‖ξ.fst - xStar‖ ^ 2 + ‖ξ.snd - xStar‖ ^ 2
  linarith [sq_nonneg ‖ξ.snd - xStar‖]

/-- For `0 < μ < β`, `γ = Real.sqrt (1 - 1 / Real.sqrt (β / μ))` satisfies `γ ∈ Set.Ioo 0 1` and
`1 < 1 / γ`. -/
theorem nagRate_mem_Ioo {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    Real.sqrt (1 - 1 / Real.sqrt (β / μ)) ∈ Set.Ioo 0 1 ∧
      1 < 1 / Real.sqrt (1 - 1 / Real.sqrt (β / μ)) := by
  have hsqrtκ : 1 < Real.sqrt (β / μ) :=
    (Real.lt_sqrt zero_le_one).mpr (by simpa using (one_lt_div hμ).mpr hμβ)
  have hinv_lt : 1 / Real.sqrt (β / μ) < 1 := (div_lt_one (by positivity)).mpr hsqrtκ
  have hinv_pos : 0 < 1 / Real.sqrt (β / μ) := by positivity
  have hγ_pos : 0 < Real.sqrt (1 - 1 / Real.sqrt (β / μ)) := Real.sqrt_pos.mpr (by linarith)
  have hγ_lt : Real.sqrt (1 - 1 / Real.sqrt (β / μ)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  exact ⟨⟨hγ_pos, hγ_lt⟩, (one_lt_div hγ_pos).mpr hγ_lt⟩

/-- For any `p ∈ PolyClass 0`, `γ ∈ Set.Ioo 0 1`, and `τ ∈ Set.Ioo 1 (1 / γ)`, there exists `N : ℕ`
with `0 < N`, `p.eval N < τ ^ N`, and `p.eval N * γ ^ N < 1`. -/
theorem exists_polyClass_zero_period_lt_pow {p : Polynomial ℝ} {γ τ : ℝ}
    (hp : p ∈ PolyClass 0) (hγ : γ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 1 (1 / γ)) :
    ∃ N : ℕ, 0 < N ∧ p.eval (N : ℝ) < τ ^ N ∧ p.eval (N : ℝ) * γ ^ N < 1 := by
  obtain ⟨N, hN, hlt⟩ := exists_pos_nat_eval_lt_pow hp hτ.1
  have hτγ : τ * γ < 1 := (lt_div_iff₀ hγ.1).mp hτ.2
  have hτγ_nn : 0 ≤ τ * γ := mul_nonneg (zero_lt_one.trans hτ.1).le hγ.1.le
  refine ⟨N, hN, hlt, ?_⟩
  calc p.eval (N : ℝ) * γ ^ N < τ ^ N * γ ^ N := mul_lt_mul_of_pos_right hlt (pow_pos hγ.1 N)
    _ = (τ * γ) ^ N := (mul_pow τ γ N).symm
    _ < 1 := by simpa only [one_pow] using pow_lt_pow_left₀ hτγ hτγ_nn hN.ne'

/-- Existence of a valid perturbation period for Nesterov's accelerated gradient method (`0 < μ < β`
and `τ ∈ Set.Ioo 1 (1 / γ)` with `γ = Real.sqrt (1 - 1 / Real.sqrt (β / μ))`). -/
theorem exists_nag_period_lt_pow {β μ τ : ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hτ : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt (β / μ)))) :
    ∃ N : ℕ, 0 < N ∧ (nagCertPoly β μ).eval (N : ℝ) < τ ^ N ∧
      (nagCertPoly β μ).eval (N : ℝ) * (Real.sqrt (1 - 1 / Real.sqrt (β / μ))) ^ N < 1 :=
  exists_polyClass_zero_period_lt_pow (nagCertPoly_mem_polyClass hμ hμβ)
    (nagRate_mem_Ioo hμ hμβ).1 hτ

/-- Periodic perturbation trajectory and primal convergence for `nagBaseline β μ` certified by any
degree-zero polynomial `p`. -/
theorem corollary2_nag_periodic_decay_of_cert {β μ γ τ : ℝ} {p : Polynomial ℝ} {m N : ℕ}
    {w : ℕ → WithLp 2 (H × H)} {F : H → ℝ} {xStar : H}
    (hcert : CertifiesPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) p 0 γ
      (ofBaseline (nagBaseline β μ)))
    (hτ : τ ∈ Set.Ioo 1 (1 / γ)) (hN : 0 < N) (hpN : p.eval (N : ℝ) < τ ^ N)
    (hw : w ∈ ExpDecaySeq (WithLp 2 (H × H)) m ((τ * γ) ^ N))
    (hF : F ∈ StronglyConvexSmoothClass H β μ) (hxStar : xStar ∈ argminSet F)
    (ξ₀ : WithLp 2 (H × H)) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t)
      (fixedPointSet (nagBaseline β μ) F)) ∈ ExpDecaySeq ℝ (m + 1) (τ * γ) ∧
    (fun t ↦ ‖nagOutput
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t) -
        xStar‖) ∈ ExpDecaySeq ℝ (m + 1) (τ * γ) := by
  have hγ : γ ∈ Set.Ioo 0 1 := (certifiesPExp_iff.mp hcert).1
  have hstate := sufficiency_polyexp_of_lt_pow (certifiesPExp_mono_deg hcert (Nat.zero_le m))
    hN hτ.1 ((lt_div_iff₀ hγ.1).mp hτ.2) hpN.le hw hF ξ₀
  refine ⟨hstate, mem_expDecaySeq_of_norm_le hstate zero_le_one fun t ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg Metric.infDist_nonneg]
  exact norm_nagOutput_sub_le_infDist_fixedPointSet hF hxStar _

/-- Repaired periodic perturbation trajectory and primal convergence for `nagBaseline β μ`
specialized to `nagCertPoly β μ` (`0 < μ < β`, `γ = Real.sqrt (1 - 1 / Real.sqrt (β / μ))`). -/
theorem corollary2_nag_periodic_decay {β μ τ : ℝ} {m N : ℕ}
    {w : ℕ → WithLp 2 (H × H)} {F : H → ℝ} {xStar : H} (hμ : 0 < μ) (hμβ : μ < β)
    (hτ : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt (β / μ))))
    (hN : 0 < N) (hpN : (nagCertPoly β μ).eval (N : ℝ) < τ ^ N)
    (hw : w ∈ ExpDecaySeq (WithLp 2 (H × H)) m
      ((τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ))) ^ N))
    (hF : F ∈ StronglyConvexSmoothClass H β μ) (hxStar : xStar ∈ argminSet F)
    (ξ₀ : WithLp 2 (H × H)) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t)
      (fixedPointSet (nagBaseline β μ) F)) ∈
      ExpDecaySeq ℝ (m + 1) (τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ))) ∧
    (fun t ↦ ‖nagOutput
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t) -
        xStar‖) ∈ ExpDecaySeq ℝ (m + 1) (τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ))) :=
  corollary2_nag_periodic_decay_of_cert (nagBaseline_certifiesPExp_zero hμ hμβ)
    hτ hN hpN hw hF hxStar ξ₀

/-- Tighter subsampled rate specialization: any `w ∈ ExpDecaySeq _ m (p.eval N * γ ^ N)` with
`p.eval N < τ ^ N` lies in `ExpDecaySeq _ m ((τ * γ) ^ N)` and yields state and primal decay. -/
theorem corollary2_nag_periodic_decay_of_eval_mul_pow {β μ γ τ : ℝ} {p : Polynomial ℝ}
    {m N : ℕ} {w : ℕ → WithLp 2 (H × H)} {F : H → ℝ} {xStar : H}
    (hcert : CertifiesPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) p 0 γ
      (ofBaseline (nagBaseline β μ)))
    (hτ : τ ∈ Set.Ioo 1 (1 / γ)) (hN : 0 < N) (hpN : p.eval (N : ℝ) < τ ^ N)
    (hw : w ∈ ExpDecaySeq (WithLp 2 (H × H)) m (p.eval (N : ℝ) * γ ^ N))
    (hF : F ∈ StronglyConvexSmoothClass H β μ) (hxStar : xStar ∈ argminSet F)
    (ξ₀ : WithLp 2 (H × H)) :
    w ∈ ExpDecaySeq (WithLp 2 (H × H)) m ((τ * γ) ^ N) ∧
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t)
      (fixedPointSet (nagBaseline β μ) F)) ∈ ExpDecaySeq ℝ (m + 1) (τ * γ) ∧
    (fun t ↦ ‖nagOutput
      (iterates (augmentedAlg (nagBaseline β μ) (constAug (periodicSignal N w))) F ξ₀ t) -
        xStar‖) ∈ ExpDecaySeq ℝ (m + 1) (τ * γ) := by
  have hγ : γ ∈ Set.Ioo 0 1 := (certifiesPExp_iff.mp hcert).1
  have hτγ : τ * γ < 1 := (lt_div_iff₀ hγ.1).mp hτ.2
  have hτγ_nn : 0 ≤ τ * γ := mul_nonneg (zero_lt_one.trans hτ.1).le hγ.1.le
  have hpow_lt1 : (τ * γ) ^ N < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hτγ hτγ_nn hN.ne'
  have hrate_le : p.eval (N : ℝ) * γ ^ N ≤ (τ * γ) ^ N := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpN.le (pow_nonneg hγ.1.le N)
  have hw_tau := ExpDecaySeq.mono_rate hrate_le hpow_lt1 hw
  exact ⟨hw_tau, corollary2_nag_periodic_decay_of_cert hcert hτ hN hpN hw_tau hF hxStar ξ₀⟩

/-- Initial-distance-scaled `MemPExp` periodic perturbation guarantee for `nagBaseline β μ`
certified by any degree-zero polynomial `p`. -/
theorem corollary2_nag_periodic_memPExp_of_cert {β μ γ τ : ℝ} {p pw : Polynomial ℝ} {m N : ℕ}
    {w : (H → ℝ) → WithLp 2 (H × H) → ℕ → WithLp 2 (H × H)}
    (hcert : CertifiesPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) p 0 γ
      (ofBaseline (nagBaseline β μ)))
    (hτ : τ ∈ Set.Ioo 1 (1 / γ)) (hN : 0 < N) (hpN : p.eval (N : ℝ) < τ ^ N)
    (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ StronglyConvexSmoothClass H β μ, ∀ (ξ₀ : WithLp 2 (H × H)) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * γ) ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet (nagBaseline β μ) F)) :
    MemPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) (m + 1) (τ * γ)
      (augmentedAlg (nagBaseline β μ) (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) := by
  have hγ : γ ∈ Set.Ioo 0 1 := (certifiesPExp_iff.mp hcert).1
  exact sufficiency_polyexp_memPExp_of_lt_pow (certifiesPExp_mono_deg hcert (Nat.zero_le m))
    hN hτ.1 ((lt_div_iff₀ hγ.1).mp hτ.2) hpN.le hpw hw

/-- Initial-distance-scaled `MemPExpHat` periodic perturbation guarantee for `nagBaseline β μ`
certified by any degree-zero polynomial `p`. -/
theorem corollary2_nag_periodic_memPExpHat_of_cert {β μ γ τ : ℝ} {p pw : Polynomial ℝ} {m N : ℕ}
    {w : (H → ℝ) → WithLp 2 (H × H) → ℕ → WithLp 2 (H × H)}
    (hcert : CertifiesPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) p 0 γ
      (ofBaseline (nagBaseline β μ)))
    (hτ : τ ∈ Set.Ioo 1 (1 / γ)) (hN : 0 < N) (hpN : p.eval (N : ℝ) < τ ^ N)
    (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ StronglyConvexSmoothClass H β μ, ∀ (ξ₀ : WithLp 2 (H × H)) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * γ) ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet (nagBaseline β μ) F)) :
    MemPExpHat (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) (τ * γ)
      (augmentedAlg (nagBaseline β μ) (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) :=
  (corollary2_nag_periodic_memPExp_of_cert hcert hτ hN hpN hpw hw).memPExpHat

/-- Initial-distance-scaled `MemPExp` periodic perturbation guarantee for `nagBaseline β μ`
specialized to `nagCertPoly β μ` (`0 < μ < β`, `γ = Real.sqrt (1 - 1 / Real.sqrt (β / μ))`). -/
theorem corollary2_nag_periodic_memPExp {β μ τ : ℝ} {pw : Polynomial ℝ} {m N : ℕ}
    {w : (H → ℝ) → WithLp 2 (H × H) → ℕ → WithLp 2 (H × H)} (hμ : 0 < μ) (hμβ : μ < β)
    (hτ : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt (β / μ))))
    (hN : 0 < N) (hpN : (nagCertPoly β μ).eval (N : ℝ) < τ ^ N) (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ StronglyConvexSmoothClass H β μ, ∀ (ξ₀ : WithLp 2 (H × H)) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ))) ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet (nagBaseline β μ) F)) :
    MemPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) (m + 1)
      (τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ)))
      (augmentedAlg (nagBaseline β μ) (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) :=
  corollary2_nag_periodic_memPExp_of_cert (nagBaseline_certifiesPExp_zero hμ hμβ)
    hτ hN hpN hpw hw

/-- Initial-distance-scaled `MemPExpHat` periodic perturbation guarantee for `nagBaseline β μ`
specialized to `nagCertPoly β μ` (`0 < μ < β`, `γ = Real.sqrt (1 - 1 / Real.sqrt (β / μ))`). -/
theorem corollary2_nag_periodic_memPExpHat {β μ τ : ℝ} {pw : Polynomial ℝ} {m N : ℕ}
    {w : (H → ℝ) → WithLp 2 (H × H) → ℕ → WithLp 2 (H × H)} (hμ : 0 < μ) (hμβ : μ < β)
    (hτ : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt (β / μ))))
    (hN : 0 < N) (hpN : (nagCertPoly β μ).eval (N : ℝ) < τ ^ N) (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ StronglyConvexSmoothClass H β μ, ∀ (ξ₀ : WithLp 2 (H × H)) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ))) ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet (nagBaseline β μ) F)) :
    MemPExpHat (nagBaseline β μ) (StronglyConvexSmoothClass H β μ)
      (τ * Real.sqrt (1 - 1 / Real.sqrt (β / μ)))
      (augmentedAlg (nagBaseline β μ) (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) :=
  (corollary2_nag_periodic_memPExp hμ hμβ hτ hN hpN hpw hw).memPExpHat

end NagPeriodic

/-! ### Counterexample to per-period `τ * γ` vs subsampled `(τ * γ) ^ N` periodic decay -/

private theorem iterates_periodicSignal_init_eq_constAug {Prob Ξ : Type*} [AddZeroClass Ξ]
    (π : Prob → Ξ → Ξ) (N : ℕ) (w : Prob → Ξ → ℕ → Ξ) (F : Prob) (ξ₀ : Ξ) :
    ∀ t : ℕ, iterates (augmentedAlg π (fun s G hist ↦ periodicSignal N (w G (hist 0)) s)) F ξ₀ t =
      iterates (augmentedAlg π (constAug (periodicSignal N (w F ξ₀)))) F ξ₀ t
  | 0 => by simp
  | t + 1 => by
    have h0 : iterateHistory
        (augmentedAlg π (fun s G hist ↦ periodicSignal N (w G (hist 0)) s)) F ξ₀ t 0 = ξ₀ := by
      rw [iterateHistory_apply, Fin.val_zero, iterates_zero]
    rw [iterates_augmentedAlg_succ, iterates_augmentedAlg_succ, constAug_apply, h0,
      iterates_periodicSignal_init_eq_constAug π N w F ξ₀ t]

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin d)` (`0 < d`) showing that an auxiliary
sequence `w` decaying only at rate `τ * γ` per period (rather than `(τ * γ) ^ N`) fails to preserve
per-iteration convergence rate `τ * γ` for `N ≥ 2`, even when `w` is scaled by initial fixed-point
distance `Metric.infDist ξ₀ (fixedPointSet (nagBaseline 16 9) F)`. -/
theorem counterexample_corollary2_unscaled_subsampled_rate {d : ℕ} (hd : 0 < d) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ξ := WithLp 2 (E × E)
    let γ : ℝ := Real.sqrt (1 - 1 / Real.sqrt (16 / 9))
    let F₀ : E → ℝ := fun x ↦ (9 / 2 : ℝ) * ‖x‖ ^ 2
    let ξ₀ : Ξ := WithLp.toLp 2 (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0)
    let wScaled : (E → ℝ) → Ξ → ℕ → Ξ := fun F ζ₀ k ↦
      ((3 / 4 : ℝ) ^ k * Metric.infDist ζ₀ (fixedPointSet (nagBaseline 16 9) F)) • ξ₀
    γ = 1 / 2 ∧ F₀ ∈ StronglyConvexSmoothClass E 16 9 ∧
      (3 / 2 : ℝ) ∈ Set.Ioo 1 (1 / γ) ∧ (3 / 2 : ℝ) * γ = 3 / 4 ∧
      (2 ≤ (5 : ℕ) ∧ (nagCertPoly 16 9).eval ((5 : ℕ) : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ)) ∧
      (∀ (F : E → ℝ) (ζ₀ : Ξ), wScaled F ζ₀ ∈ ExpDecaySeq Ξ 0 (3 / 4)) ∧
      (∀ (F : E → ℝ) (ζ₀ : Ξ), ζ₀ ∈ fixedPointSet (nagBaseline 16 9) F → wScaled F ζ₀ = 0) ∧
      ξ₀ ∉ fixedPointSet (nagBaseline 16 9) F₀ ∧
      (∀ m' : ℕ, (fun t ↦ Metric.infDist
        (iterates (augmentedAlg (nagBaseline 16 9) (constAug (periodicSignal 5 (wScaled F₀ ξ₀))))
          F₀ ξ₀ t) (fixedPointSet (nagBaseline 16 9) F₀)) ∉ ExpDecaySeq ℝ m' (3 / 4)) ∧
      ¬ MemPExpHat (nagBaseline 16 9) (StronglyConvexSmoothClass E 16 9) (3 / 4)
        (augmentedAlg (nagBaseline 16 9)
          (fun t F hist ↦ periodicSignal 5 (wScaled F (hist 0)) t)) := by
  intro E Ξ γ F₀ ξ₀ wScaled
  let i₀ : Fin d := ⟨0, hd⟩
  have hγ_eq : γ = 1 / 2 := by
    dsimp only [γ]
    rw [show (16 : ℝ) / 9 = (4 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (1 : ℝ) - 1 / (4 / 3 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF₀ : F₀ ∈ StronglyConvexSmoothClass E 16 9 :=
    half_mul_norm_sq_mem_stronglyConvexSmoothClass (by norm_num) (by norm_num)
  have hτ_mem : (3 / 2 : ℝ) ∈ Set.Ioo 1 (1 / γ) := by rw [hγ_eq]; constructor <;> norm_num
  have hτγ_eq : (3 / 2 : ℝ) * γ = 3 / 4 := by rw [hγ_eq]; norm_num
  have hN5 : 2 ≤ (5 : ℕ) ∧ (nagCertPoly 16 9).eval ((5 : ℕ) : ℝ) < (3 / 2 : ℝ) ^ (5 : ℕ) := by
    refine ⟨by decide, ?_⟩
    rw [eval_nagCertPoly, show (9 : ℝ) / 16 = (3 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    have hsq : ‖ξ₀‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖EuclideanSpace.single i₀ (1 : ℝ)‖ ^ 2 + ‖(0 : E)‖ ^ 2 = 1
      rw [PiLp.norm_single, norm_one, norm_zero]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg ξ₀), hsq, Real.sqrt_one]
  have hw_mem : ∀ (F : E → ℝ) (ζ₀ : Ξ), wScaled F ζ₀ ∈ ExpDecaySeq Ξ 0 (3 / 4) := fun F ζ₀ ↦ by
    let d₀ := Metric.infDist ζ₀ (fixedPointSet (nagBaseline 16 9) F)
    refine mem_expDecaySeq_iff.mpr ⟨⟨by norm_num, by norm_num⟩, Polynomial.C (max 1 d₀),
      const_mem_polyClass (le_max_left 1 d₀), fun k ↦ ?_⟩
    have hscal_nn : 0 ≤ (3 / 4 : ℝ) ^ k * d₀ :=
      mul_nonneg (pow_nonneg (by positivity) k) Metric.infDist_nonneg
    rw [Polynomial.eval_C]
    calc ‖wScaled F ζ₀ k‖ = ((3 / 4 : ℝ) ^ k * d₀) * ‖ξ₀‖ := by
          dsimp only [wScaled]; rw [norm_smul, Real.norm_of_nonneg hscal_nn]
      _ = d₀ * (3 / 4 : ℝ) ^ k := by rw [hξ₀_norm, mul_one, mul_comm]
      _ ≤ max 1 d₀ * (3 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right 1 d₀) (pow_nonneg (by positivity) k)
  have hw_fix : ∀ (F : E → ℝ) (ζ₀ : Ξ),
      ζ₀ ∈ fixedPointSet (nagBaseline 16 9) F → wScaled F ζ₀ = 0 := fun F ζ₀ hζ₀ ↦ by
    ext k : 1; simp only [wScaled, Metric.infDist_zero_of_mem hζ₀, mul_zero, zero_smul,
      Pi.zero_apply]
  have h0_min : (0 : E) ∈ argminSet F₀ :=
    mem_argminSet_iff.mpr (isMinOn_univ_iff.mpr fun y ↦ by dsimp only [F₀]; simp)
  have hfix_F₀ : fixedPointSet (nagBaseline 16 9) F₀ = {(0 : Ξ)} :=
    fixedPointSet_nagBaseline_eq_singleton hF₀ h0_min
  have hξ₀_not_fix : ξ₀ ∉ fixedPointSet (nagBaseline 16 9) F₀ := by
    rw [hfix_F₀, Set.mem_singleton_iff]
    intro h0; have h1 : (1 : ℝ) = 0 := by simpa [h0] using hξ₀_norm.symm
    norm_num at h1
  have hd0_ξ₀ : Metric.infDist ξ₀ (fixedPointSet (nagBaseline 16 9) F₀) = 1 := by
    rw [hfix_F₀, Metric.infDist_singleton, dist_zero_right, hξ₀_norm]
  have hnot_traj : ∀ m' : ℕ, (fun t ↦ Metric.infDist
      (iterates (augmentedAlg (nagBaseline 16 9) (constAug (periodicSignal 5 (wScaled F₀ ξ₀))))
        F₀ ξ₀ t) (fixedPointSet (nagBaseline 16 9) F₀)) ∉ ExpDecaySeq ℝ m' (3 / 4) := by
    intro m' hmem
    rcases mem_expDecaySeq_iff.mp hmem with ⟨_, p, hp, hp_bound⟩
    let ζ : ℕ → Ξ := fun k ↦ iterates (augmentedAlg (nagBaseline 16 9)
      (constAug (periodicSignal 5 (wScaled F₀ ξ₀)))) F₀ ξ₀ (5 * k)
    let C : ℝ := (nagCertPoly 16 9).eval (5 : ℝ)
    have hC_nn : 0 ≤ C := PolyClass.eval_nonneg
      (nagCertPoly_mem_polyClass (m := 0) (by norm_num) (by norm_num)) (by positivity)
    have hcert := nagBaseline_certifiesPExp_zero (H := E) (β := 16) (μ := 9)
      (by norm_num) (by norm_num)
    have hstep5 : ∀ x : Ξ, ‖(nagBaseline 16 9 F₀)^[5] x‖ ≤ C * (1 / 2 : ℝ) ^ 5 * ‖x‖ := fun x ↦ by
      have hb := (certifiesPExp_iff.mp hcert).2.2.2 F₀ hF₀ x 5
      change Metric.infDist (iterates (ofBaseline (nagBaseline 16 9)) F₀ x 5)
          (fixedPointSet (nagBaseline 16 9) F₀) ≤
        (nagCertPoly 16 9).eval (5 : ℝ) * γ ^ 5 *
          Metric.infDist x (fixedPointSet (nagBaseline 16 9) F₀) at hb
      simpa only [iterates_ofBaseline, hfix_F₀, Metric.infDist_singleton, dist_zero_right, hγ_eq,
        C] using hb
    have hζ_norm : ∀ k : ℕ, ‖ζ k‖ ≤ p.eval ((5 * k : ℕ) : ℝ) * ((3 / 4 : ℝ) ^ 5) ^ k := fun k ↦ by
      have hk := hp_bound (5 * k)
      rwa [hfix_F₀, Metric.infDist_singleton, dist_zero_right,
        Real.norm_of_nonneg (norm_nonneg _), pow_mul] at hk
    let P : Polynomial ℝ := p.comp (Polynomial.C (5 : ℝ) * (Polynomial.X + 1))
    let M : ℝ := (3 / 4 : ℝ) ^ 5 + C * (1 / 2 : ℝ) ^ 5
    have h1_le : ∀ k : ℕ, 1 ≤ M * (P.eval (k : ℝ) * (81 / 256 : ℝ) ^ k) := fun k ↦ by
      have hrec := iterates_periodicSignal_mul_succ (nagBaseline 16 9) (by decide : 0 < 5)
        (wScaled F₀ ξ₀) F₀ ξ₀ k
      change ζ (k + 1) = (nagBaseline 16 9 F₀)^[5] (ζ k) + wScaled F₀ ξ₀ k at hrec
      have hw_norm : ‖wScaled F₀ ξ₀ k‖ = (3 / 4 : ℝ) ^ k := by
        dsimp only [wScaled]; rw [hd0_ξ₀, mul_one, norm_smul, hξ₀_norm, mul_one,
          Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
      have htri : (3 / 4 : ℝ) ^ k ≤ ‖ζ (k + 1)‖ + C * (1 / 2 : ℝ) ^ 5 * ‖ζ k‖ := by
        calc (3 / 4 : ℝ) ^ k = ‖wScaled F₀ ξ₀ k‖ := hw_norm.symm
          _ = ‖ζ (k + 1) - (nagBaseline 16 9 F₀)^[5] (ζ k)‖ := by rw [hrec, add_sub_cancel_left]
          _ ≤ ‖ζ (k + 1)‖ + ‖(nagBaseline 16 9 F₀)^[5] (ζ k)‖ := norm_sub_le _ _
          _ ≤ ‖ζ (k + 1)‖ + C * (1 / 2 : ℝ) ^ 5 * ‖ζ k‖ := add_le_add le_rfl (hstep5 (ζ k))
      have hp_mono : p.eval ((5 * k : ℕ) : ℝ) ≤ p.eval ((5 * (k + 1) : ℕ) : ℝ) :=
        PolyClass.eval_mono hp (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega))
      have hP_eval : P.eval (k : ℝ) = p.eval ((5 * (k + 1) : ℕ) : ℝ) := by
        simp only [P, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_mul, Nat.cast_add,
          Nat.cast_ofNat, Nat.cast_one]
      have hpow_split : ((3 / 4 : ℝ) ^ 5) ^ k = (3 / 4 : ℝ) ^ k * (81 / 256 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have hζ_k_ub : ‖ζ k‖ ≤ P.eval (k : ℝ) * ((3 / 4 : ℝ) ^ 5) ^ k :=
        (hζ_norm k).trans
          (mul_le_mul_of_nonneg_right (hp_mono.trans_eq hP_eval.symm) (by positivity))
      have hζ_k1_ub : ‖ζ (k + 1)‖ ≤ (3 / 4 : ℝ) ^ 5 * P.eval (k : ℝ) * ((3 / 4 : ℝ) ^ 5) ^ k := by
        have h1 := hζ_norm (k + 1); rw [← hP_eval, pow_succ'] at h1; linarith
      have hcomb : (3 / 4 : ℝ) ^ k * 1 ≤
          (3 / 4 : ℝ) ^ k * (M * (P.eval (k : ℝ) * (81 / 256 : ℝ) ^ k)) := by
        calc (3 / 4 : ℝ) ^ k * 1 = (3 / 4 : ℝ) ^ k := mul_one _
          _ ≤ ‖ζ (k + 1)‖ + C * (1 / 2 : ℝ) ^ 5 * ‖ζ k‖ := htri
          _ ≤ (3 / 4 : ℝ) ^ 5 * P.eval (k : ℝ) * ((3 / 4 : ℝ) ^ 5) ^ k +
                C * (1 / 2 : ℝ) ^ 5 * (P.eval (k : ℝ) * ((3 / 4 : ℝ) ^ 5) ^ k) :=
              add_le_add hζ_k1_ub
                (mul_le_mul_of_nonneg_left hζ_k_ub (mul_nonneg hC_nn (by positivity)))
          _ = (3 / 4 : ℝ) ^ k * (M * (P.eval (k : ℝ) * (81 / 256 : ℝ) ^ k)) := by
              rw [hpow_split]; dsimp only [M]; ring
      exact le_of_mul_le_mul_left hcomb (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) k)
    have htend : Filter.Tendsto (fun k : ℕ ↦ M * (P.eval (k : ℝ) * (81 / 256 : ℝ) ^ k))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_eval_mul_pow_atTop_zero P (by norm_num) (by norm_num)).const_mul M
    rcases (htend.eventually (gt_mem_nhds zero_lt_one)).exists with ⟨k, hk⟩
    linarith [h1_le k]
  have hnot_hat : ¬ MemPExpHat (nagBaseline 16 9) (StronglyConvexSmoothClass E 16 9) (3 / 4)
      (augmentedAlg (nagBaseline 16 9)
        (fun t F hist ↦ periodicSignal 5 (wScaled F (hist 0)) t)) := by
    rintro ⟨m', p, hcert⟩
    rcases certifiesPExp_iff.mp hcert with ⟨hγ_34, hp, _, hbound⟩
    refine hnot_traj m' (mem_expDecaySeq_iff.mpr ⟨hγ_34, p, hp, fun t ↦ ?_⟩)
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
    have hb := hbound F₀ hF₀ ξ₀ t
    rwa [iterates_periodicSignal_init_eq_constAug, hd0_ξ₀, mul_one] at hb
  exact ⟨hγ_eq, hF₀, hτ_mem, hτγ_eq, hN5, hw_mem, hw_fix, hξ₀_not_fix, hnot_traj, hnot_hat⟩

/-! ### Linear-system quadratic program instantiation and augmented NAG convergence -/

section LinearSystemQP

/-- Least-squares quadratic program `x ↦ ‖A x - b‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def linearSystemQP {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖A x - b‖ ^ 2

/-- Unfolding equation for `linearSystemQP`. -/
theorem linearSystemQP_def {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    linearSystemQP A b = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖A x - b‖ ^ 2 := rfl

/-- Pointwise evaluation of `linearSystemQP`. -/
@[simp, grind =]
theorem linearSystemQP_apply {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b x : EuclideanSpace ℝ (Fin d)) : linearSystemQP A b x = ‖A x - b‖ ^ 2 := rfl

/-- Finite-horizon cumulative residual cost `∑ t ∈ Finset.range (T + 1), ‖A (xSeq t) - b‖ ^ 2`. -/
def linearSystemAlgoCost {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (T : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), ‖A (xSeq t) - b‖ ^ 2

/-- Unfolding equation for `linearSystemAlgoCost`. -/
theorem linearSystemAlgoCost_def {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (T : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    linearSystemAlgoCost A b T xSeq = ∑ t ∈ Finset.range (T + 1), ‖A (xSeq t) - b‖ ^ 2 := rfl

/-- Pointwise evaluation of `linearSystemAlgoCost`. -/
@[simp, grind =]
theorem linearSystemAlgoCost_apply {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (T : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    linearSystemAlgoCost A b T xSeq = ∑ t ∈ Finset.range (T + 1), ‖A (xSeq t) - b‖ ^ 2 := rfl

/-- Nonnegativity of `linearSystemAlgoCost`. -/
theorem linearSystemAlgoCost_nonneg {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (T : ℕ) (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    0 ≤ linearSystemAlgoCost A b T xSeq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Adjoint quadratic expansion of `linearSystemQP`:
`linearSystemQP A b x = ⟪(ContinuousLinearMap.adjoint A) (A x), x⟫_ℝ - 2 * ⟪b, A x⟫_ℝ + ‖b‖ ^ 2`. -/
theorem linearSystemQP_eq_inner_adjoint {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b x : EuclideanSpace ℝ (Fin d)) :
    linearSystemQP A b x =
      ⟪(ContinuousLinearMap.adjoint A) (A x), x⟫_ℝ - 2 * ⟪b, A x⟫_ℝ + ‖b‖ ^ 2 := by
  rw [linearSystemQP_apply, norm_sub_sq_real, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, real_inner_comm b (A x)]

/-- Fréchet derivative of `linearSystemQP A b` at `x`. -/
theorem hasFDerivAt_linearSystemQP {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (b x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (linearSystemQP A b)
      (innerSL ℝ ((2 : ℝ) • (ContinuousLinearMap.adjoint A) (A x - b))) x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hnorm : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (A x - b)) (A x - b) := by
    have hsmul :=
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (A x - b)).const_smul (2 : ℝ)
    rwa [show ((2 : ℝ) • fun u : E ↦ ‖u‖ ^ 2 / 2) = fun u : E ↦ ‖u‖ ^ 2 by
      ext u; simp only [Pi.smul_apply, smul_eq_mul]; ring] at hsmul
  refine (hnorm.comp x (A.hasFDerivAt.sub_const b)).congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]

/-- Exact Hilbert gradient formula for `linearSystemQP`:
`gradient (linearSystemQP A b) x = (2 : ℝ) • (ContinuousLinearMap.adjoint A) (A x - b)`. -/
theorem gradient_linearSystemQP {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (b x : EuclideanSpace ℝ (Fin d)) :
    gradient (linearSystemQP A b) x = (2 : ℝ) • (ContinuousLinearMap.adjoint A) (A x - b) :=
  gradient_eq_of_hasFDerivAt_innerSL' (hasFDerivAt_linearSystemQP A b x)

/-- Equivalence between Rayleigh-quotient spectral bounds `μ₀ ≤ ‖A v‖ ^ 2 / ‖v‖ ^ 2 ≤ L₀` on
`v ≠ 0` and everywhere-defined bounds `μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2`. -/
theorem forall_ne_zero_rayleigh_bounds_iff {d : ℕ} {L₀ μ₀ : ℝ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      μ₀ ≤ ‖A v‖ ^ 2 / ‖v‖ ^ 2 ∧ ‖A v‖ ^ 2 / ‖v‖ ^ 2 ≤ L₀) ↔
    (∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) := by
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · by_cases hv : v = 0
    · subst hv; simp
    · have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      exact ⟨(le_div_iff₀ hpos).mp (h v hv).1, (div_le_iff₀ hpos).mp (h v hv).2⟩
  · have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact ⟨(le_div_iff₀ hpos).mpr (h v).1, (div_le_iff₀ hpos).mpr (h v).2⟩

/-- Under two-sided spectral bounds `0 < μ₀ ≤ L₀` and
`∀ v, μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2`, `linearSystemQP A b` belongs to
`StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin d)) (2 * L₀) (2 * μ₀)`. -/
theorem linearSystemQP_mem_stronglyConvexSmoothClass {d : ℕ} {L₀ μ₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (b : EuclideanSpace ℝ (Fin d)) (hμ₀ : 0 < μ₀) (hμL : μ₀ ≤ L₀)
    (hspec : ∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) :
    linearSystemQP A b ∈
      StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin d)) (2 * L₀) (2 * μ₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hL₀ : 0 < L₀ := hμ₀.trans_le hμL
  have hnorm_A : ∀ v : E, ‖A v‖ ≤ Real.sqrt L₀ * ‖v‖ := fun v ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hL₀.le]; exact (hspec v).2
  have hnorm_adjA : ∀ v : E, ‖(ContinuousLinearMap.adjoint A) (A v)‖ ≤ L₀ * ‖v‖ := fun v ↦ by
    let u : E := (ContinuousLinearMap.adjoint A) (A v)
    rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; positivity
    · refine le_of_mul_le_mul_right ?_ hu_pos
      calc ‖u‖ * ‖u‖ = ⟪u, u⟫_ℝ := by rw [← sq, real_inner_self_eq_norm_sq]
        _ = ⟪A v, A u⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A u (A v)
        _ ≤ ‖A v‖ * ‖A u‖ := real_inner_le_norm (A v) (A u)
        _ ≤ (Real.sqrt L₀ * ‖v‖) * (Real.sqrt L₀ * ‖u‖) :=
            mul_le_mul (hnorm_A v) (hnorm_A u) (norm_nonneg _) (by positivity)
        _ = (L₀ * ‖v‖) * ‖u‖ := by
            rw [show (Real.sqrt L₀ * ‖v‖) * (Real.sqrt L₀ * ‖u‖) =
              (Real.sqrt L₀ ^ 2 * ‖v‖) * ‖u‖ by ring, Real.sq_sqrt hL₀.le]
  have hsmooth : TauCeti.HasLipschitzGrad (2 * L₀) (linearSystemQP A b)
      (gradient (linearSystemQP A b)) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by positivity, fun x ↦ gradient_linearSystemQP A b x ▸ hasFDerivAt_linearSystemQP A b x,
      fun x y ↦ ?_⟩
    rw [gradient_linearSystemQP, gradient_linearSystemQP, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right, ← map_sub, norm_smul, Real.norm_of_nonneg two_pos.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnorm_adjA (x - y)) two_pos.le
  have hconv_id : ∀ (u w : E) {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
      ‖α • u + β • w‖ ^ 2 = α * ‖u‖ ^ 2 + β * ‖w‖ ^ 2 - α * β * ‖u - w‖ ^ 2 := by
    intro u w α β hα hβ hαβ
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ, mul_pow, mul_pow,
      show β = 1 - α by linarith]; ring
  have hsc : StrongConvexOn Set.univ (2 * μ₀) (linearSystemQP A b) := by
    rw [strongConvexOn_iff_convex]; refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
    simp only [linearSystemQP_apply, smul_eq_mul, show (2 * μ₀) / 2 = μ₀ by ring]
    have haff : A (α • x + β • y) - b = α • (A x - b) + β • (A y - b) := by
      have hb1 : b = (α + β) • b := by rw [hαβ, one_smul]
      rw [map_add, map_smul, map_smul]; conv_lhs => rw [hb1]
      module
    have h1 := hconv_id (A x - b) (A y - b) hα hβ hαβ
    rw [← haff, sub_sub_sub_cancel_right, ← map_sub] at h1
    have h2 := hconv_id x y hα hβ hαβ
    have hlb : 0 ≤ α * β * (‖A (x - y)‖ ^ 2 - μ₀ * ‖x - y‖ ^ 2) :=
      mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr (hspec (x - y)).1)
    nlinarith [mul_le_mul_of_nonneg_left h2.le hμ₀.le, mul_le_mul_of_nonneg_left h2.ge hμ₀.le]
  exact mem_stronglyConvexSmoothClass_iff.mpr ⟨by positivity, by positivity, hsmooth, hsc⟩

/-- Under `0 < μ₀` and `∀ v, μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`, `A` is
injective and surjective, admits a unique solution `A xStar = b`, and satisfies
`argminSet (linearSystemQP A b) = {xStar}`. -/
theorem existsUnique_apply_eq_and_argminSet_eq {d : ℕ} {μ₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (b : EuclideanSpace ℝ (Fin d)) (hμ₀ : 0 < μ₀)
    (hlb : ∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2) :
    Function.Injective A ∧ Function.Surjective A ∧
      ∃! xStar : EuclideanSpace ℝ (Fin d),
        A xStar = b ∧ argminSet (linearSystemQP A b) = {xStar} := by
  have hinj : Function.Injective A := fun x y hxy ↦ by
    have h0 : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle : μ₀ * ‖x - y‖ ^ 2 ≤ 0 := by
      have h := hlb (x - y); rwa [h0, norm_zero, zero_pow two_ne_zero] at h
    have hnorm0 : ‖x - y‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hμ₀) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  obtain ⟨xStar, hxStar⟩ := hsurj b
  have hargmin : argminSet (linearSystemQP A b) = {xStar} := by
    ext y; rw [mem_argminSet_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have h0 : ‖A y - b‖ ^ 2 ≤ 0 := by
        simpa only [linearSystemQP_apply, hxStar, sub_self, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hy xStar
      have hAy : A y = b :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
      exact hinj (hAy.trans hxStar.symm)
    · rintro rfl z
      simp only [linearSystemQP_apply, hxStar, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]; exact sq_nonneg _
  exact ⟨hinj, hsurj, xStar, ⟨hxStar, hargmin⟩, fun y hy ↦ hinj (hy.1.trans hxStar.symm)⟩

/-- Class of linear-system quadratic objectives `x ↦ ‖A x - b‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`
whose operators satisfy `0 < μ₀ ≤ L₀` and `∀ v, μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2`. -/
def LinearSystemQPClass (d : ℕ) (L₀ μ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {F | 0 < μ₀ ∧ μ₀ ≤ L₀ ∧ ∃ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)),
    (∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) ∧
    F = linearSystemQP A b}

/-- Unfolding equation for `LinearSystemQPClass`. -/
theorem linearSystemQPClass_def (d : ℕ) (L₀ μ₀ : ℝ) :
    LinearSystemQPClass d L₀ μ₀ =
      {F | 0 < μ₀ ∧ μ₀ ≤ L₀ ∧ ∃ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d)),
        (∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) ∧
        F = linearSystemQP A b} := rfl

/-- Membership characterization for `LinearSystemQPClass`. -/
@[simp, grind =]
theorem mem_linearSystemQPClass_iff {d : ℕ} {L₀ μ₀ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} :
    F ∈ LinearSystemQPClass d L₀ μ₀ ↔
      0 < μ₀ ∧ μ₀ ≤ L₀ ∧ ∃ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b : EuclideanSpace ℝ (Fin d)),
        (∀ v : EuclideanSpace ℝ (Fin d), μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) ∧
        F = linearSystemQP A b := Iff.rfl

/-- Inclusion of `LinearSystemQPClass d L₀ μ₀` in
`StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin d)) (2 * L₀) (2 * μ₀)`. -/
theorem linearSystemQPClass_subset_stronglyConvexSmoothClass {d : ℕ} {L₀ μ₀ : ℝ} :
    LinearSystemQPClass d L₀ μ₀ ⊆
      StronglyConvexSmoothClass (EuclideanSpace ℝ (Fin d)) (2 * L₀) (2 * μ₀) := by
  rintro _ ⟨hμ₀, hμL, A, b, hspec, rfl⟩
  exact linearSystemQP_mem_stronglyConvexSmoothClass b hμ₀ hμL hspec

private theorem nagCertPoly_two_mul_eq {L₀ μ₀ : ℝ} (hL₀ : 0 < L₀) (hμ₀ : 0 < μ₀) :
    nagCertPoly (2 * L₀) (2 * μ₀) = nagCertPoly L₀ μ₀ := by
  rw [nagCertPoly_def, nagCertPoly_def]; congr 2
  rw [mul_div_mul_left μ₀ L₀ two_ne_zero]; field_simp [hμ₀.ne', hL₀.ne']

private theorem nagRate_two_mul_eq {L₀ μ₀ : ℝ} :
    Real.sqrt (1 - 1 / Real.sqrt ((2 * L₀) / (2 * μ₀))) =
      Real.sqrt (1 - 1 / Real.sqrt (L₀ / μ₀)) := by rw [mul_div_mul_left L₀ μ₀ two_ne_zero]

private theorem memPExp_mono_set {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ₁ ℱ₂ : Set Prob} {m : ℕ} {γ : ℝ} {ν : Alg Prob Ξ}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : MemPExp π ℱ₂ m γ ν) : MemPExp π ℱ₁ m γ ν := by
  rcases memPExp_iff.mp h with ⟨p, hcert⟩
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, hne, hbound⟩
  exact memPExp_iff.mpr ⟨p, certifiesPExp_iff.mpr
    ⟨hγ, hp, fun F hF ↦ hne F (hsub hF), fun F hF ↦ hbound F (hsub hF)⟩⟩

/-- Augmented NAG linear convergence for ill-conditioned linear systems `A x = b` on
`EuclideanSpace ℝ (Fin d)` (`0 < μ₀ < L₀`, `γ = Real.sqrt (1 - 1 / Real.sqrt (L₀ / μ₀))`):
`LinearSystemQPClass d L₀ μ₀ ⊆ StronglyConvexSmoothClass _ (2 * L₀) (2 * μ₀)`, every instance
admits a unique solution `xStar` with `A xStar = b` to which periodically augmented NAG converges
at rate `τ * γ` in both primal error and equation residual, and initial-distance-scaled periodic
augmentations belong to `MemPExp` and `MemPExpHat` over `LinearSystemQPClass d L₀ μ₀`. -/
theorem linearSystemQP_augmented_nag_convergence {d N : ℕ} {L₀ μ₀ τ : ℝ}
    (hμ₀ : 0 < μ₀) (hμL : μ₀ < L₀)
    (hτ : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt (L₀ / μ₀))))
    (hN : 0 < N) (hpN : (nagCertPoly L₀ μ₀).eval (N : ℝ) < τ ^ N) :
    let E := EuclideanSpace ℝ (Fin d)
    let γ : ℝ := Real.sqrt (1 - 1 / Real.sqrt (L₀ / μ₀))
    LinearSystemQPClass d L₀ μ₀ ⊆ StronglyConvexSmoothClass E (2 * L₀) (2 * μ₀) ∧
    (∀ (A : E →L[ℝ] E) (b : E),
      (∀ v : E, μ₀ * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 ∧ ‖A v‖ ^ 2 ≤ L₀ * ‖v‖ ^ 2) →
      ∃! xStar : E, A xStar = b ∧
        ∀ (m : ℕ) (w : ℕ → WithLp 2 (E × E)),
          w ∈ ExpDecaySeq (WithLp 2 (E × E)) m ((τ * γ) ^ N) →
          ∀ ξ₀ : WithLp 2 (E × E),
            (fun t ↦ ‖nagOutput (iterates (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
              (constAug (periodicSignal N w))) (linearSystemQP A b) ξ₀ t) - xStar‖) ∈
              ExpDecaySeq ℝ (m + 1) (τ * γ) ∧
            (fun t ↦ ‖A (nagOutput (iterates (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
              (constAug (periodicSignal N w))) (linearSystemQP A b) ξ₀ t)) - b‖) ∈
              ExpDecaySeq ℝ (m + 1) (τ * γ)) ∧
    (∀ (m : ℕ) (pw : Polynomial ℝ) (w : (E → ℝ) → WithLp 2 (E × E) → ℕ → WithLp 2 (E × E)),
      pw ∈ PolyClass m →
      (∀ F ∈ StronglyConvexSmoothClass E (2 * L₀) (2 * μ₀), ∀ (ξ₀ : WithLp 2 (E × E)) (k : ℕ),
        ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * γ) ^ N) ^ k *
          Metric.infDist ξ₀ (fixedPointSet (nagBaseline (2 * L₀) (2 * μ₀)) F)) →
      MemPExp (nagBaseline (2 * L₀) (2 * μ₀)) (LinearSystemQPClass d L₀ μ₀) (m + 1) (τ * γ)
        (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
          (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) ∧
      MemPExpHat (nagBaseline (2 * L₀) (2 * μ₀)) (LinearSystemQPClass d L₀ μ₀) (τ * γ)
        (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
          (fun t F hist ↦ periodicSignal N (w F (hist 0)) t))) := by
  intro E γ
  have hL₀ : 0 < L₀ := hμ₀.trans hμL
  have h2μ₀ : 0 < 2 * μ₀ := by positivity
  have h2μL : 2 * μ₀ < 2 * L₀ := by linarith
  have hτ2 : τ ∈ Set.Ioo 1 (1 / Real.sqrt (1 - 1 / Real.sqrt ((2 * L₀) / (2 * μ₀)))) := by
    rwa [nagRate_two_mul_eq]
  have hpN2 : (nagCertPoly (2 * L₀) (2 * μ₀)).eval (N : ℝ) < τ ^ N := by
    rwa [nagCertPoly_two_mul_eq hL₀ hμ₀]
  refine ⟨linearSystemQPClass_subset_stronglyConvexSmoothClass, fun A b hspec ↦ ?_,
    fun m pw w hpw hw ↦ ?_⟩
  · have hF := linearSystemQP_mem_stronglyConvexSmoothClass b hμ₀ hμL.le hspec
    obtain ⟨hinj, _, xStar, ⟨hxStar_eq, hargmin⟩, _⟩ :=
      existsUnique_apply_eq_and_argminSet_eq b hμ₀ fun v ↦ (hspec v).1
    have hxStar_mem : xStar ∈ argminSet (linearSystemQP A b) := by simp [hargmin]
    refine ⟨xStar, ⟨hxStar_eq, fun m w hw ξ₀ ↦ ?_⟩, fun y hy ↦ hinj (hy.1.trans hxStar_eq.symm)⟩
    have hw2 : w ∈ ExpDecaySeq (WithLp 2 (E × E)) m
        ((τ * Real.sqrt (1 - 1 / Real.sqrt ((2 * L₀) / (2 * μ₀)))) ^ N) := by
      rwa [nagRate_two_mul_eq]
    have hprimal : (fun t ↦ ‖nagOutput (iterates (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
        (constAug (periodicSignal N w))) (linearSystemQP A b) ξ₀ t) - xStar‖) ∈
        ExpDecaySeq ℝ (m + 1) (τ * γ) := by
      have hcor := (corollary2_nag_periodic_decay h2μ₀ h2μL hτ2 hN hpN2 hw2 hF hxStar_mem ξ₀).2
      rwa [nagRate_two_mul_eq] at hcor
    refine ⟨hprimal, mem_expDecaySeq_of_norm_le hprimal (Real.sqrt_nonneg L₀) fun t ↦ ?_⟩
    let xt := nagOutput (iterates (augmentedAlg (nagBaseline (2 * L₀) (2 * μ₀))
      (constAug (periodicSignal N w))) (linearSystemQP A b) ξ₀ t)
    change ‖‖A xt - b‖‖ ≤ Real.sqrt L₀ * ‖‖xt - xStar‖‖
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), ← hxStar_eq,
      ← map_sub]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hL₀.le]; exact (hspec (xt - xStar)).2
  · have hw2 : ∀ F ∈ StronglyConvexSmoothClass E (2 * L₀) (2 * μ₀),
        ∀ (ξ₀ : WithLp 2 (E × E)) (k : ℕ), ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) *
          ((τ * Real.sqrt (1 - 1 / Real.sqrt ((2 * L₀) / (2 * μ₀)))) ^ N) ^ k *
          Metric.infDist ξ₀ (fixedPointSet (nagBaseline (2 * L₀) (2 * μ₀)) F) := by
      rwa [nagRate_two_mul_eq]
    have hpexp_sc := corollary2_nag_periodic_memPExp h2μ₀ h2μL hτ2 hN hpN2 hpw hw2
    rw [nagRate_two_mul_eq] at hpexp_sc
    have hpexp_qp := memPExp_mono_set linearSystemQPClass_subset_stronglyConvexSmoothClass hpexp_sc
    exact ⟨hpexp_qp, hpexp_qp.memPExpHat⟩

/-- Non-vacuity witness for `LinearSystemQPClass 2 L₀ μ₀`: for any `0 < μ₀ < L₀`, the class is
inhabited by an anisotropic diagonal linear-system objective attaining both bounds `μ₀` and `L₀`. -/
theorem linearSystemQPClass_nonempty_fin_two {L₀ μ₀ : ℝ} (hμ₀ : 0 < μ₀) (hμL : μ₀ < L₀) :
    (LinearSystemQPClass 2 L₀ μ₀).Nonempty := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hL₀ : 0 < L₀ := hμ₀.trans hμL
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let A : E2 →L[ℝ] E2 := p₀.smulRight (Real.sqrt μ₀ • e₀) + p₁.smulRight (Real.sqrt L₀ • e₁)
  refine ⟨linearSystemQP A e₀, mem_linearSystemQPClass_iff.mpr ⟨hμ₀, hμL.le, A, e₀, ?_, rfl⟩⟩
  intro v
  have he00 : e₀ 0 = 1 := by simp [e₀]
  have he10 : e₁ 0 = 0 := by simp [e₁]
  have he01 : e₀ 1 = 0 := by simp [e₀]
  have he11 : e₁ 1 = 1 := by simp [e₁]
  have hAv0 : (A v) 0 = Real.sqrt μ₀ * v 0 := by
    change v 0 * (Real.sqrt μ₀ * e₀ 0) + v 1 * (Real.sqrt L₀ * e₁ 0) = Real.sqrt μ₀ * v 0
    rw [he00, he10]; ring
  have hAv1 : (A v) 1 = Real.sqrt L₀ * v 1 := by
    change v 0 * (Real.sqrt μ₀ * e₀ 1) + v 1 * (Real.sqrt L₀ * e₁ 1) = Real.sqrt L₀ * v 1
    rw [he01, he11]; ring
  have hAv_sq : ‖A v‖ ^ 2 = μ₀ * (v 0) ^ 2 + L₀ * (v 1) ^ 2 := by
    rw [norm_sq_fin_two, hAv0, hAv1, mul_pow, mul_pow, Real.sq_sqrt hμ₀.le, Real.sq_sqrt hL₀.le]
  rw [hAv_sq, norm_sq_fin_two]
  exact ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 0)]⟩

end LinearSystemQP

end Papers.arxiv_2508_00775

end
