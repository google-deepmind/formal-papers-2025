module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Slow convergence of ergodic averages for actions of amenable groups",
arXiv:2505.16987 (v2), https://arxiv.org/abs/2505.16987. Original paper copyright (c) 2025
Valery V. Ryzhikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2505_16987.AmenableSlowConvergence
public import Papers.arxiv_2505_16987.FlowSlowConvergence
public import Papers.arxiv_2505_16987.PointwiseSlowConvergence

/-!
# Slow Convergence of Ergodic Averages for Actions of Amenable Groups (`arXiv:2505.16987v2`)

Top-level umbrella module re-exporting the complete formalization of Valery V. Ryzhikov,
*Slow convergence of ergodic averages for actions of amenable groups* (`arXiv:2505.16987v2`,
`main.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- `Papers.arxiv_2505_16987.FlowSlowConvergence`: introductory discrete shifted Birkhoff averages,
  the exact difference identity $\frac{N}{N+1} P_N f - P_{N+1} f = -\frac{f \circ T^{N+1}}{N+1}$,
  non-$o(1/N)$ lower bound, Kozlov--Treschev $L^1$ flow ergodic theorem, **Theorem 1** (slow
  convergence of Borel measure-weighted flow averages), periodic circle counterexample, and
  irrational $2$-torus linear-flow witness.
- `Papers.arxiv_2505_16987.AmenableSlowConvergence`: weighted and uniform finite-set group
  averages, Følner $L^1$ mean ergodic theorem, **Perturbation Lemma** for summable
  $(F_k, c)$-invariant sequences (both eventual $k \ge N$ and small-sum $\forall k$ forms),
  **Theorem 2** (slow convergence of weighted and uniform Følner averages for countable discrete
  amenable group actions via `PaperLib.Dynamics.Amenable.OrnsteinWeiss`), $k = 0$
  counterexample without tail threshold, and irrational circle-rotation witness.
- `Papers.arxiv_2505_16987.PointwiseSlowConvergence`: automatic aperiodicity of ergodic
  automorphisms on atomless countably separated probability spaces, **Theorem 3** (one-sided and
  two-sided almost-everywhere slow convergence of Birkhoff averages), two-point atomic swap
  counterexample, and irrational circle-rotation witness.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology symmDiff

namespace Papers.arxiv_2505_16987

attribute [local instance] AddCircle.sqrtTwoMulAction

/-- **Joint intended-domain non-vacuity witness**: simultaneously realizes the hypotheses and
slow-convergence conclusions of Theorem 1 (irrational linear flow $(1, \sqrt{2})$ on
`(UnitAddTorus (Fin 2), volume)`), Theorem 2 (irrational rotation of `Multiplicative ℤ` by
`√2` on `(AddCircle (1 : ℝ), volume)`), and Theorem 3 (ergodic irrational rotation by `√2` on
`(AddCircle (1 : ℝ), volume)`). -/
theorem exists_joint_slow_convergence_witnesses
    (ν : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ν n)]
    (F : ℕ → Finset (Multiplicative ℤ))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {A₁' : Set (UnitAddTorus (Fin 2))} (hA₁'m : MeasurableSet A₁') (hA₁'pos : 0 < volume A₁')
    {A₂' : Set (AddCircle (1 : ℝ))} (hA₂'m : MeasurableSet A₂') (hA₂'pos : 0 < volume A₂')
    {ε : ℝ} (hε : 0 < ε) :
    (∃ A₁ : Set (UnitAddTorus (Fin 2)), MeasurableSet A₁ ∧ volume.real (A₁' ∆ A₁) < ε ∧
      {n : ℕ | a n < ∫ x,
        |@weightedFlowAverage (UnitAddTorus (Fin 2))
          (torusLinearAddAction ![1, Real.sqrt 2]).toVAdd (ν n) (A₁.indicator 1) x -
            volume.real A₁| ∂volume}.Infinite) ∧
    (∃ A₂ : Set (AddCircle (1 : ℝ)), MeasurableSet A₂ ∧
      (volume : Measure (AddCircle (1 : ℝ))).real (A₂' ∆ A₂) < ε ∧
      ∀ (w : ℕ → Multiplicative ℤ → ℝ),
        (∀ j, ∀ g ∈ F j, 0 ≤ w j g) →
        (∀ j, ∑ g ∈ F j, w j g = 1) →
        {j : ℕ | a j <
          ∫ x, |weightedGroupAverage (F j) (w j) (A₂.indicator 1) x -
            (volume : Measure (AddCircle (1 : ℝ))).real A₂| ∂volume}.Infinite) ∧
    (∃ Y : Set (AddCircle (1 : ℝ)), MeasurableSet Y ∧
      1 - ε < (volume : Measure (AddCircle (1 : ℝ))).real Y ∧
      ∀ᵐ x ∂(volume : Measure (AddCircle (1 : ℝ))),
        {n : ℕ | a n < birkhoffAverage ℝ
          (MeasurableEquiv.addLeft (Real.sqrt 2 : AddCircle (1 : ℝ)))
          (Y.indicator (1 : AddCircle (1 : ℝ) → ℝ)) n x -
            ∫ y, Y.indicator (1 : AddCircle (1 : ℝ) → ℝ) y ∂volume}.Infinite) :=
  ⟨exists_slow_weightedFlowAverage_torusLinear_one_sqrt_two ν ha hA₁'m hA₁'pos hε,
   exists_slow_weightedGroupAverage_addCircle_sqrt_two ha F hA₂'m hA₂'pos hε,
   (exists_slow_pointwise_birkhoffAverage_addCircle_sqrt_two ha hε).2⟩

end Papers.arxiv_2505_16987
