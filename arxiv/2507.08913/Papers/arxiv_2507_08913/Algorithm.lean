module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi He, Peiran Yu, Ziyi Chen, Heng Huang,
   "Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness", arXiv:2507.08913
   (v1), https://arxiv.org/abs/2507.08913. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SubquadraticSmoothness
public import PaperLib.Probability.Combinatorics.RandomPermutation.PrefixVariance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Problem Setup, Generalized Smoothness Assumptions, and Shuffling Algorithm

Foundational definitions, smoothness and variance assumptions, the shuffling-type gradient
algorithm, stopping time `escapeTime`, component-gradient bounds, and inner-epoch iterate-radius
control for He–Yu–Chen–Huang (`arXiv:2507.08913v1`), formalized under standard Lean axioms.

## Main declarations

- **Finite-sum objective & smoothness predicates**:
  `Papers.arxiv_2507_08913.finiteSumObj`, `Papers.arxiv_2507_08913.objInf`,
  `Papers.arxiv_2507_08913.IsL0L1HessianSmooth`,
  `Papers.arxiv_2507_08913.IsAlmostEverywhereLSmooth`.
- **Standing assumptions**:
  `Papers.arxiv_2507_08913.HasSubquadraticComponentSmoothness`,
  `Papers.arxiv_2507_08913.HasBoundedGradientVariance`.
- **Shuffling algorithm & stopping time**:
  `Papers.arxiv_2507_08913.shufflingEpoch`, `Papers.arxiv_2507_08913.shufflingIterate`,
  `Papers.arxiv_2507_08913.epochIter`, `Papers.arxiv_2507_08913.epochGradError`,
  `Papers.arxiv_2507_08913.escapeTime`, `Papers.arxiv_2507_08913.rrMeasure`.
- **Core lemmas & counterexample**:
  `Papers.arxiv_2507_08913.norm_component_grad_le`,
  `Papers.arxiv_2507_08913.norm_shufflingEpoch_sub_le`,
  `Papers.arxiv_2507_08913.norm_epochIter_sub_le`,
  `Papers.arxiv_2507_08913.lemma_epsilon_sq_counterexample`,
  `Papers.arxiv_2507_08913.norm_epochGradError_sq_le_of_norm_grad_le`,
  `Papers.arxiv_2507_08913.epoch_descent_le`.

## Source correspondence

From `icml_2025.tex` (`arXiv:2507.08913v1`):
- Equation `(P)` (`icml_2025.tex:122-125`): `finiteSumObj`.
- Definitions 2.1, 2.2, 2.3 (`icml_2025.tex:169-195`):
  `IsL0L1HessianSmooth`, `Optimization.IsBallLSmooth`, `IsAlmostEverywhereLSmooth`.
- Algorithm 1 (`icml_2025.tex:216-231`): `shufflingEpoch`, `shufflingIterate`.
- Assumptions 4.1, 4.2, 4.3 (`icml_2025.tex:242-280`): `objInf`,
  `HasSubquadraticComponentSmoothness`, `HasBoundedGradientVariance`.
- Lemmas A.1, A.2, A.3 and stopping time `τ` (`icml_2025.tex:625-677`):
  `norm_component_grad_le`, `escapeTime`, `epochGradError`.
- Lemma A.4 (`icml_2025.tex:681-684`): `norm_epochIter_sub_le` (repaired from
  the squared-norm discrepancy) and `lemma_epsilon_sq_counterexample`.
- Equation (6) (`icml_2025.tex:754-760`): `epoch_descent_le`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2507_08913

/-! ### Finite-sum objective and generalized smoothness definitions -/

section ObjectiveAndDefinitions

/-- The finite-sum objective $F(w) = \frac{1}{n}\sum_{i=1}^n f(w; i)$ on $\mathbb{R}^d$. -/
noncomputable def finiteSumObj {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i w

/-- Definitional unfolding of `finiteSumObj`. -/
theorem finiteSumObj_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    finiteSumObj f = fun w ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i w := by rfl

@[simp, grind =]
theorem finiteSumObj_apply {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    finiteSumObj f w = (n : ℝ)⁻¹ * ∑ i : Fin n, f i w := by rfl

/-- Fréchet gradient of `finiteSumObj f` as the finite mean of component gradients. -/
theorem hasGradientAt_finiteSumObj {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) w) :
    HasGradientAt (finiteSumObj f) ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) w) w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, f i x)
      (∑ i : Fin n, innerSL ℝ (gradient (f i) w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasGradientAt.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, finiteSumObj_def]
  refine (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp [smul_eq_mul, Finset.mul_sum]

/-- Gradient formula `∇ (finiteSumObj f) w = (n : ℝ)⁻¹ • ∑ i, ∇ (f i) w`. -/
theorem gradient_finiteSumObj {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) w) :
    gradient (finiteSumObj f) w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) w :=
  (hasGradientAt_finiteSumObj f w hf).gradient

/-- Infimum value $F^* := \inf_{w \in \mathbb{R}^d} F(w)$ of an objective `F`. -/
noncomputable def objInf {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range F)

/-- Definitional unfolding of `objInf`. -/
theorem objInf_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    objInf F = sInf (Set.range F) := by rfl

/-- When `F` is bounded below, `objInf F ≤ F w` for every `w`. -/
theorem objInf_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range F))
    (w : EuclideanSpace ℝ (Fin d)) :
    objInf F ≤ F w :=
  csInf_le hbdd ⟨w, rfl⟩

/-- `(L₀, L₁)`-smoothness via Hessian operator norm: `0 < L₀`, `0 < L₁`, `C²`, and
`‖∇² f w‖ ≤ L₀ + L₁ * ‖∇ f w‖` everywhere. -/
def IsL0L1HessianSmooth {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L₀ ∧ 0 < L₁ ∧ ContDiff ℝ 2 f ∧
    ∀ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (gradient f) w‖ ≤ L₀ + L₁ * ‖gradient f w‖

/-- Definitional unfolding of `IsL0L1HessianSmooth`. -/
theorem isL0L1HessianSmooth_def {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsL0L1HessianSmooth L₀ L₁ f =
      (0 < L₀ ∧ 0 < L₁ ∧ ContDiff ℝ 2 f ∧
        ∀ w, ‖fderiv ℝ (gradient f) w‖ ≤ L₀ + L₁ * ‖gradient f w‖) := by rfl

@[grind =]
theorem isL0L1HessianSmooth_iff {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsL0L1HessianSmooth L₀ L₁ f ↔
      0 < L₀ ∧ 0 < L₁ ∧ ContDiff ℝ 2 f ∧
        ∀ w, ‖fderiv ℝ (gradient f) w‖ ≤ L₀ + L₁ * ‖gradient f w‖ := by rfl

/-- Almost-everywhere Hessian formulation of `ℓ`-smoothness
(Definition 2.3, `icml_2025.tex:188-195`). -/
def IsAlmostEverywhereLSmooth {d : ℕ} (ℓ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
    Differentiable ℝ f ∧
    ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      DifferentiableAt ℝ (gradient f) w ∧ ‖fderiv ℝ (gradient f) w‖ ≤ ℓ ‖gradient f w‖

/-- Definitional unfolding of `IsAlmostEverywhereLSmooth`. -/
theorem isAlmostEverywhereLSmooth_def {d : ℕ} (ℓ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAlmostEverywhereLSmooth ℓ f =
      (ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Differentiable ℝ f ∧
        ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          DifferentiableAt ℝ (gradient f) w ∧ ‖fderiv ℝ (gradient f) w‖ ≤ ℓ ‖gradient f w‖) := by
  rfl

theorem isAlmostEverywhereLSmooth_iff {d : ℕ} (ℓ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAlmostEverywhereLSmooth ℓ f ↔
      ContinuousOn ℓ (Set.Ici 0) ∧ MonotoneOn ℓ (Set.Ici 0) ∧ (∀ u, 0 ≤ u → 0 < ℓ u) ∧
        Differentiable ℝ f ∧
        ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          DifferentiableAt ℝ (gradient f) w ∧ ‖fderiv ℝ (gradient f) w‖ ≤ ℓ ‖gradient f w‖ := by
  rfl

/-- `(L₀, L₁)`-Hessian smoothness is a special case of `IsAlmostEverywhereLSmooth` with the
affine modulus `u ↦ L₀ + L₁ * u`. -/
theorem IsL0L1HessianSmooth.isAlmostEverywhereLSmooth {d : ℕ} {L₀ L₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsL0L1HessianSmooth L₀ L₁ f) :
    IsAlmostEverywhereLSmooth (fun u ↦ L₀ + L₁ * u) f := by
  rcases (isL0L1HessianSmooth_iff L₀ L₁ f).1 h with ⟨hL₀, hL₁, hc2, hbound⟩
  rw [isAlmostEverywhereLSmooth_iff]
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ f) := by
    have hc2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
      simpa only [one_add_one_eq_two] using hc2
    exact (contDiff_succ_iff_fderiv.mp hc2').2.2.differentiable (by decide)
  have hgrad_diff : Differentiable ℝ (gradient f) := by
    let dualInv :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
        ).toContinuousLinearMap
    have hcomp : gradient f = dualInv ∘ fderiv ℝ f := funext fun _ ↦ rfl
    rw [hcomp]
    exact dualInv.differentiable.comp hfderiv_diff
  refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,
    fun u _ v _ huv ↦ add_le_add_right (mul_le_mul_of_nonneg_left huv hL₁.le) L₀,
    fun u hu ↦ by nlinarith, hc2.differentiable (by decide),
    Eventually.of_forall fun w ↦ ⟨hgrad_diff w, hbound w⟩⟩

/-- Component and finite-sum sub-quadratic `ℓ`-smoothness
(Assumption 4.2, `icml_2025.tex:247-250`). -/
def HasSubquadraticComponentSmoothness {d n : ℕ} (ℓ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Optimization.IsSubquadraticModulus ℓ ∧
    Optimization.IsBallLSmooth ℓ (finiteSumObj f) ∧
    ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i)

/-- Definitional unfolding of `HasSubquadraticComponentSmoothness`. -/
theorem hasSubquadraticComponentSmoothness_def {d n : ℕ} (ℓ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSubquadraticComponentSmoothness ℓ f =
      (Optimization.IsSubquadraticModulus ℓ ∧
        Optimization.IsBallLSmooth ℓ (finiteSumObj f) ∧
        ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i)) := by rfl

@[grind =]
theorem hasSubquadraticComponentSmoothness_iff {d n : ℕ} (ℓ : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSubquadraticComponentSmoothness ℓ f ↔
      Optimization.IsSubquadraticModulus ℓ ∧
        Optimization.IsBallLSmooth ℓ (finiteSumObj f) ∧
        ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i) := by rfl

/-- Accessor for the subquadratic modulus hypothesis. -/
theorem HasSubquadraticComponentSmoothness.subquadratic {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasSubquadraticComponentSmoothness ℓ f) :
    Optimization.IsSubquadraticModulus ℓ := h.1

/-- Accessor for `IsBallLSmooth` of the average objective `finiteSumObj f`. -/
theorem HasSubquadraticComponentSmoothness.obj_smooth {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasSubquadraticComponentSmoothness ℓ f) :
    Optimization.IsBallLSmooth ℓ (finiteSumObj f) := h.2.1

/-- Accessor for `IsBallLSmooth` of each component `f i`. -/
theorem HasSubquadraticComponentSmoothness.comp_smooth {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasSubquadraticComponentSmoothness ℓ f)
    (i : Fin n) :
    Optimization.IsBallLSmooth ℓ (f i) := h.2.2 i

/-- Affine bounded gradient variance (Assumption 4.3, `icml_2025.tex:273-280`):
`(1/n) ∑ i, ‖∇ f(w; i) - ∇ F(w)‖² ≤ A ‖∇ F(w)‖² + σ²` for constants `A, σ > 0`. -/
def HasBoundedGradientVariance {d n : ℕ} (A σ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < A ∧ 0 < σ ∧
    ∀ w : EuclideanSpace ℝ (Fin d),
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
        A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2

/-- Definitional unfolding of `HasBoundedGradientVariance`. -/
theorem hasBoundedGradientVariance_def {d n : ℕ} (A σ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedGradientVariance A σ f =
      (0 < A ∧ 0 < σ ∧
        ∀ w : EuclideanSpace ℝ (Fin d),
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
            A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2) := by rfl

@[grind =]
theorem hasBoundedGradientVariance_iff {d n : ℕ} (A σ : ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedGradientVariance A σ f ↔
      0 < A ∧ 0 < σ ∧
        ∀ w : EuclideanSpace ℝ (Fin d),
          (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
            A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2 := by rfl

/-- Accessor for positivity of `A` in `HasBoundedGradientVariance`. -/
theorem HasBoundedGradientVariance.pos_A {d n : ℕ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasBoundedGradientVariance A σ f) :
    0 < A := h.1

/-- Accessor for positivity of `σ` in `HasBoundedGradientVariance`. -/
theorem HasBoundedGradientVariance.pos_sigma {d n : ℕ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasBoundedGradientVariance A σ f) :
    0 < σ := h.2.1

/-- Accessor for the variance inequality in `HasBoundedGradientVariance`. -/
theorem HasBoundedGradientVariance.bound {d n : ℕ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : HasBoundedGradientVariance A σ f)
    (w : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
      A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2 := h.2.2 w

end ObjectiveAndDefinitions

/-! ### Shuffling-type gradient algorithm and stopping time -/

section AlgorithmAndStoppingTime

/-- One inner epoch of Algorithm 1 (`icml_2025.tex:216-231`): starting from `w₀`, update along
permutation `π` with stepsize `η` via `w_{j+1} = w_j - (η / n) • ∇ f (π j) w_j` for `j < n`. -/
noncomputable def shufflingEpoch {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | j + 1 =>
      if hj : j < n then
        let wPrev := shufflingEpoch f η π w₀ j
        wPrev - (η / (n : ℝ)) • gradient (f (π ⟨j, hj⟩)) wPrev
      else shufflingEpoch f η π w₀ j

@[simp, grind =]
theorem shufflingEpoch_zero {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    shufflingEpoch f η π w₀ 0 = w₀ := by
  rw [shufflingEpoch]

@[simp]
theorem shufflingEpoch_succ_of_lt {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j < n) :
    shufflingEpoch f η π w₀ (j + 1) =
      shufflingEpoch f η π w₀ j -
        (η / (n : ℝ)) • gradient (f (π ⟨j, hj⟩)) (shufflingEpoch f η π w₀ j) := by
  rw [shufflingEpoch]
  split_ifs
  rfl

@[simp]
theorem shufflingEpoch_succ_of_le {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : n ≤ j) :
    shufflingEpoch f η π w₀ (j + 1) = shufflingEpoch f η π w₀ j := by
  rw [shufflingEpoch]
  split_ifs with h
  · exact ((not_lt.2 hj) h).elim
  · rfl

/-- Telescoping sum formula for the displacement `shufflingEpoch ... k - w₀` when `k ≤ n`. -/
theorem shufflingEpoch_sub_init_eq {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ n) :
    shufflingEpoch f η π w₀ k - w₀ =
      -((η / (n : ℝ)) • ∑ j : Fin k,
        gradient (f (π (Fin.castLE hk j))) (shufflingEpoch f η π w₀ j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk_lt : k < n := hk
      have hk_le : k ≤ n := hk_lt.le
      rw [shufflingEpoch_succ_of_lt f η π w₀ hk_lt, sub_right_comm, ih hk_le,
        Fin.sum_univ_castSucc, smul_add]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.castLE_castSucc]
      have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk_lt⟩ := by ext; simp
      rw [hcast]
      abel

/-- Outer epoch sequence `shufflingIterate f ηSeq πSeq w₀ t` (`w_0^{(t+1)} = \tilde{w}_t`)
generated by Algorithm 1 starting from `w₀`. -/
noncomputable def shufflingIterate {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 =>
      shufflingEpoch f (ηSeq t) (πSeq t) (shufflingIterate f ηSeq πSeq w₀ t) n

@[simp, grind =]
theorem shufflingIterate_zero {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    shufflingIterate f ηSeq πSeq w₀ 0 = w₀ := by
  rw [shufflingIterate]

@[simp, grind =]
theorem shufflingIterate_succ {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    shufflingIterate f ηSeq πSeq w₀ (t + 1) =
      shufflingEpoch f (ηSeq t) (πSeq t) (shufflingIterate f ηSeq πSeq w₀ t) n := by
  rw [shufflingIterate]

/-- Inner iterate `w_j^{(t+1)}` at outer epoch `t` and inner step `j`. -/
noncomputable def epochIter {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (t j : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  shufflingEpoch f (ηSeq t) (πSeq t) (shufflingIterate f ηSeq πSeq w₀ t) j

theorem epochIter_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ηSeq : ℕ → ℝ)
    (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (t j : ℕ) :
    epochIter f ηSeq πSeq w₀ t j =
      shufflingEpoch f (ηSeq t) (πSeq t) (shufflingIterate f ηSeq πSeq w₀ t) j := by rfl

@[simp, grind =]
theorem epochIter_zero {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ηSeq : ℕ → ℝ)
    (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    epochIter f ηSeq πSeq w₀ t 0 = shufflingIterate f ηSeq πSeq w₀ t := by
  simp [epochIter_def]

@[simp, grind =]
theorem epochIter_end {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ηSeq : ℕ → ℝ)
    (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    epochIter f ηSeq πSeq w₀ t n = shufflingIterate f ηSeq πSeq w₀ (t + 1) := by
  simp [epochIter_def]

/-- Gradient drift error `ϵ_k^{(t+1)} := n⁻¹ ∑_{j < k} (∇ f(w_j; π_{j+1}) - ∇ f(w_0; π_{j+1}))`. -/
noncomputable def epochGradError {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ j : Fin n,
    if (j : ℕ) < k then
      gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀
    else 0

theorem epochGradError_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    epochGradError f η π w₀ k =
      (n : ℝ)⁻¹ • ∑ j : Fin n,
        if (j : ℕ) < k then
          gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀
        else 0 := by rfl

/-- Exact full-epoch displacement representation
`w_n - w₀ = -η • (∇ F(w₀) + ϵ_n)` (`icml_2025.tex:742`). -/
theorem shufflingEpoch_end_sub_init_eq {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (π : Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d))
    (hf : ∀ i : Fin n, DifferentiableAt ℝ (f i) w₀) :
    shufflingEpoch f η π w₀ n - w₀ =
      -(η • (gradient (finiteSumObj f) w₀ + epochGradError f η π w₀ n)) := by
  rw [shufflingEpoch_sub_init_eq f η π w₀ le_rfl, epochGradError_def,
    gradient_finiteSumObj f w₀ hf]
  have hsum_full :
      (∑ j : Fin n,
        if (j : ℕ) < n then
          gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀
        else 0) =
      (∑ j : Fin n, gradient (f (π j)) (shufflingEpoch f η π w₀ j)) -
        ∑ j : Fin n, gradient (f (π j)) w₀ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  have hperm_sum :
      (∑ j : Fin n, gradient (f (π j)) w₀) = ∑ i : Fin n, gradient (f i) w₀ :=
    Equiv.sum_comp π (fun i ↦ gradient (f i) w₀)
  have hcast :
      (∑ j : Fin n, gradient (f (π (Fin.castLE le_rfl j))) (shufflingEpoch f η π w₀ j)) =
      ∑ j : Fin n, gradient (f (π j)) (shufflingEpoch f η π w₀ j) := rfl
  rw [hsum_full, hperm_sum, hcast, ← smul_add, add_sub_cancel, div_eq_mul_inv, smul_smul]

/-- Zero-indexed stopping time `τ₀ := min {t < T | F(w_0^{(t+1)}) - F^* > H} ∧ T` (so `τ₀ = τ - 1`
relative to the 1-based stopping time `τ` in `icml_2025.tex:676`). -/
noncomputable def escapeTime {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (H : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ t < T,
        H < finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t) - objInf (finiteSumObj f) then
      Nat.find h
    else T

/-- Upper bound `escapeTime ≤ T`. -/
theorem escapeTime_le {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) (H : ℝ) :
    escapeTime f ηSeq πSeq w₀ T H ≤ T := by
  classical
  rw [escapeTime]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

/-- Before `escapeTime`, `F(w_t) - F^* ≤ H`. -/
theorem sub_objInf_le_of_lt_escapeTime {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {T t : ℕ} {H : ℝ} (ht : t < escapeTime f ηSeq πSeq w₀ T H) :
    finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t) - objInf (finiteSumObj f) ≤ H := by
  classical
  rw [escapeTime] at ht
  split_ifs at ht with h
  · have hnot := Nat.find_min h ht
    push Not at hnot
    exact hnot (ht.trans (Nat.find_spec h).1)
  · push Not at h
    exact h t ht

/-- If `escapeTime < T`, then at `t = escapeTime` the suboptimality exceeds `H`. -/
theorem lt_sub_objInf_of_escapeTime_lt {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {T : ℕ} {H : ℝ} (hlt : escapeTime f ηSeq πSeq w₀ T H < T) :
    H < finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (escapeTime f ηSeq πSeq w₀ T H)) -
      objInf (finiteSumObj f) := by
  classical
  rw [escapeTime] at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact (lt_irrefl T hlt).elim

/-- If `T > 0` and initially `F(w₀) - F^* ≤ H`, then `0 < escapeTime`. -/
theorem escapeTime_pos_of_sub_le {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {T : ℕ} {H : ℝ} (hT : 0 < T)
    (hinit : finiteSumObj f w₀ - objInf (finiteSumObj f) ≤ H) :
    0 < escapeTime f ηSeq πSeq w₀ T H := by
  classical
  rw [escapeTime]
  split_ifs with h
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hs := (Nat.find_spec h).2
    rw [h0, shufflingIterate_zero] at hs
    linarith
  · exact hT

/-- Characterization of `t < escapeTime f ηSeq πSeq w₀ T H`. -/
theorem lt_escapeTime_iff {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {T t : ℕ} {H : ℝ} :
    t < escapeTime f ηSeq πSeq w₀ T H ↔
      t < T ∧ ∀ s ≤ t,
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ s) - objInf (finiteSumObj f) ≤ H := by
  classical
  rw [escapeTime]
  split_ifs with h
  · constructor
    · intro ht
      refine ⟨ht.trans (Nat.find_spec h).1, fun s hs ↦ ?_⟩
      have hnot := Nat.find_min h (hs.trans_lt ht)
      push Not at hnot
      exact hnot ((hs.trans_lt ht).trans (Nat.find_spec h).1)
    · rintro ⟨_, hs⟩
      exact (Nat.lt_find_iff h t).2 fun s hst ⟨_, hgt⟩ ↦ by linarith [hs s hst, hgt]
  · constructor
    · intro ht
      push Not at h
      exact ⟨ht, fun s hs ↦ h s (hs.trans_lt ht)⟩
    · exact fun ht ↦ ht.1

/-- `shufflingIterate ... s` depends only on the prefix `(πSeq j)` for `j < s`. -/
theorem shufflingIterate_congr_lt {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) {π₁ π₂ : ℕ → Equiv.Perm (Fin n)} (w₀ : EuclideanSpace ℝ (Fin d))
    {s : ℕ} (hπ : ∀ j < s, π₁ j = π₂ j) :
    shufflingIterate f ηSeq π₁ w₀ s = shufflingIterate f ηSeq π₂ w₀ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      have hs : shufflingIterate f ηSeq π₁ w₀ s = shufflingIterate f ηSeq π₂ w₀ s :=
        ih fun j hj ↦ hπ j (Nat.lt_succ_of_lt hj)
      rw [shufflingIterate_succ, shufflingIterate_succ, hs, hπ s (Nat.lt_succ_self s)]

/-- Resampling `πSeq t` for `s ≤ t` does not change `shufflingIterate ... s`. -/
theorem shufflingIterate_update_of_le {d n T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : Fin T → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d))
    {t : Fin T} (σ : Equiv.Perm (Fin n)) {s : ℕ} (hst : s ≤ (t : ℕ)) :
    shufflingIterate f ηSeq
        (fun k ↦ if hk : k < T then Function.update πSeq t σ ⟨k, hk⟩ else 1) w₀ s =
      shufflingIterate f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ s := by
  refine shufflingIterate_congr_lt f ηSeq w₀ fun j hj ↦ ?_
  have hjT : j < T := (hj.trans_le hst).trans t.isLt
  have hne : (⟨j, hjT⟩ : Fin T) ≠ t := Fin.ne_of_lt (hj.trans_le hst)
  simp [hjT, Function.update_of_ne hne]

/-- Whether `t < escapeTime ...` is invariant under resampling `πSeq t`. -/
theorem lt_escapeTime_update_iff {d n T : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηSeq : ℕ → ℝ) (πSeq : Fin T → Equiv.Perm (Fin n)) (w₀ : EuclideanSpace ℝ (Fin d))
    (H : ℝ) (t : Fin T) (σ : Equiv.Perm (Fin n)) :
    (t : ℕ) < escapeTime f ηSeq
        (fun k ↦ if hk : k < T then Function.update πSeq t σ ⟨k, hk⟩ else 1) w₀ T H ↔
      (t : ℕ) < escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H := by
  simp only [lt_escapeTime_iff]
  constructor
  · rintro ⟨ht, hs⟩
    refine ⟨ht, fun s hst ↦ ?_⟩
    rw [← shufflingIterate_update_of_le f ηSeq πSeq w₀ σ hst]
    exact hs s hst
  · rintro ⟨ht, hs⟩
    refine ⟨ht, fun s hst ↦ ?_⟩
    rw [shufflingIterate_update_of_le f ηSeq πSeq w₀ σ hst]
    exact hs s hst

/-- Product uniform random-reshuffling probability measure on `Fin T → Equiv.Perm (Fin n)`. -/
noncomputable def rrMeasure (T n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure (Fin T → Equiv.Perm (Fin n)) :=
  Measure.pi fun _ : Fin T ↦ Equiv.Perm.uniformMeasure (Fin n)

theorem rrMeasure_def (T n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    rrMeasure T n = Measure.pi fun _ : Fin T ↦ Equiv.Perm.uniformMeasure (Fin n) := by rfl

instance instIsProbabilityMeasure_rrMeasure (T n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (rrMeasure T n) := by
  rw [rrMeasure_def]
  infer_instance

/-- Every real-valued function on `Fin T → Equiv.Perm (Fin n)` is integrable under
`rrMeasure T n`. -/
theorem integrable_rrMeasure {T n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (g : (Fin T → Equiv.Perm (Fin n)) → ℝ) :
    Integrable g (rrMeasure T n) := by
  classical
  have _ : MeasurableSingletonClass (Fin T → Equiv.Perm (Fin n)) :=
    ⟨fun x ↦ by
      have : ({x} : Set (Fin T → Equiv.Perm (Fin n))) = Set.univ.pi fun i ↦ {x i} := by
        ext y; simp [funext_iff]
      rw [this]
      exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)⟩
  have hm : Measurable g := measurable_of_finite g
  obtain ⟨x₀, -, hx₀⟩ :=
    Finset.univ.exists_max_image (fun x : Fin T → Equiv.Perm (Fin n) ↦ ‖g x‖) Finset.univ_nonempty
  exact Integrable.of_bound hm.aestronglyMeasurable ‖g x₀‖
    (Eventually.of_forall fun x ↦ hx₀ x (Finset.mem_univ x))

/-- Conditioning at epoch `t` before the stopping time `escapeTime`: integrating
`if t < escapeTime ... then g (πSeq t) (w_0^{(t+1)}) else 0` under `rrMeasure T n` equals
integrating its `uniformMeasure (Fin n)` expectation over `σ = πSeq t`. -/
theorem integral_ite_lt_escapeTime_eq {d n T : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (ηSeq : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin d))
    (H : ℝ) (t : Fin T) (g : Equiv.Perm (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        g (πSeq t)
          (shufflingIterate f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)
      else 0) ∂(rrMeasure T n) =
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (if (t : ℕ) < escapeTime f ηSeq
          (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
        ∫ σ : Equiv.Perm (Fin n),
          g σ (shufflingIterate f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)
          ∂(Equiv.Perm.uniformMeasure (Fin n))
      else 0) ∂(rrMeasure T n) := by
  let F : (Fin T → Equiv.Perm (Fin n)) → ℝ := fun πSeq ↦
    if (t : ℕ) < escapeTime f ηSeq
        (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
      g (πSeq t)
        (shufflingIterate f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)
    else 0
  have hstep := TauCeti.integral_integral_update_pi
    (fun _ : Fin T ↦ Equiv.Perm.uniformMeasure (Fin n)) t (integrable_rrMeasure F)
  rw [← rrMeasure_def] at hstep
  rw [← hstep]
  refine integral_congr_ae (Eventually.of_forall fun πSeq ↦ ?_)
  have heq : ∀ σ : Equiv.Perm (Fin n),
      F (Function.update πSeq t σ) =
        if (t : ℕ) < escapeTime f ηSeq
            (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H then
          g σ (shufflingIterate f ηSeq (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ t)
        else 0 := fun σ ↦ by
    simp only [F, Function.update_self,
      lt_escapeTime_update_iff f ηSeq πSeq w₀ H t σ,
      shufflingIterate_update_of_le f ηSeq πSeq w₀ σ le_rfl]
  simp_rw [heq]
  by_cases ht : (t : ℕ) < escapeTime f ηSeq
      (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H
  · simp [ht]
  · simp [ht]

end AlgorithmAndStoppingTime

/-! ### Component gradient bound, iterate radius, counterexample, and descent -/

section CoreLemmas

/-- Component gradient bound (Lemma A.2, `icml_2025.tex:634-638`): under
`HasBoundedGradientVariance A σ f` and `1 ≤ n`,
`‖∇ f(w; i)‖ ≤ √(2(1 + nA)) ‖∇ F(w)‖ + √(2n) σ`. -/
theorem norm_component_grad_le {d n : ℕ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hvar : HasBoundedGradientVariance A σ f) (w : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ‖gradient (f i) w‖ ≤
      Real.sqrt (2 * (1 + (n : ℝ) * A)) * ‖gradient (finiteSumObj f) w‖ +
        Real.sqrt (2 * (n : ℝ)) * σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have htri : ‖gradient (f i) w‖ ≤
      ‖gradient (f i) w - gradient (finiteSumObj f) w‖ + ‖gradient (finiteSumObj f) w‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (gradient (f i) w - gradient (finiteSumObj f) w) (gradient (finiteSumObj f) w)
  have hsq_tri : ‖gradient (f i) w‖ ^ 2 ≤
      (‖gradient (f i) w - gradient (finiteSumObj f) w‖ + ‖gradient (finiteSumObj f) w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : ‖gradient (f i) w‖ ^ 2 ≤
      2 * ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 +
        2 * ‖gradient (finiteSumObj f) w‖ ^ 2 := by
    nlinarith [hsq_tri,
      sq_nonneg (‖gradient (f i) w - gradient (finiteSumObj f) w‖ -
        ‖gradient (finiteSumObj f) w‖)]
  have hsingle : ‖gradient (f i) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
      ∑ j : Fin n, ‖gradient (f j) w - gradient (finiteSumObj f) w‖ ^ 2 :=
    Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (‖gradient (f j) w - gradient (finiteSumObj f) w‖)) (Finset.mem_univ i)
  have hsum_le : ∑ j : Fin n, ‖gradient (f j) w - gradient (finiteSumObj f) w‖ ^ 2 ≤
      (n : ℝ) * (A * ‖gradient (finiteSumObj f) w‖ ^ 2 + σ ^ 2) := by
    have hb := hvar.bound w
    have hmul := mul_le_mul_of_nonneg_left hb hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    exact hmul
  have hsq_all : ‖gradient (f i) w‖ ^ 2 ≤
      2 * (1 + (n : ℝ) * A) * ‖gradient (finiteSumObj f) w‖ ^ 2 + 2 * (n : ℝ) * σ ^ 2 := by
    nlinarith [hsq2, hsingle, hsum_le]
  have hA : 0 ≤ A := hvar.pos_A.le
  have hσ : 0 ≤ σ := hvar.pos_sigma.le
  have hG : 0 ≤ ‖gradient (finiteSumObj f) w‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ Real.sqrt (2 * (1 + (n : ℝ) * A)) * ‖gradient (finiteSumObj f) w‖ +
      Real.sqrt (2 * (n : ℝ)) * σ := by positivity
  have hrhs_sq :
      2 * (1 + (n : ℝ) * A) * ‖gradient (finiteSumObj f) w‖ ^ 2 + 2 * (n : ℝ) * σ ^ 2 ≤
        (Real.sqrt (2 * (1 + (n : ℝ) * A)) * ‖gradient (finiteSumObj f) w‖ +
          Real.sqrt (2 * (n : ℝ)) * σ) ^ 2 := by
    have hs1 : Real.sqrt (2 * (1 + (n : ℝ) * A)) ^ 2 = 2 * (1 + (n : ℝ) * A) :=
      Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hcross : 0 ≤ 2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * ‖gradient (finiteSumObj f) w‖) *
        (Real.sqrt (2 * (n : ℝ)) * σ) := by positivity
    nlinarith [hs1, hs2, hcross]
  have hle_sq : ‖gradient (f i) w‖ ^ 2 ≤
      (Real.sqrt (2 * (1 + (n : ℝ) * A)) * ‖gradient (finiteSumObj f) w‖ +
        Real.sqrt (2 * (n : ℝ)) * σ) ^ 2 := hsq_all.trans hrhs_sq
  have habs := sq_le_sq.1 hle_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nonneg] at habs

/-- Inner-epoch iterate radius bound (Lemma A.4, `icml_2025.tex:681-684`, general
component-gradient version): if `‖∇ f(w₀; i)‖ ≤ G'` for all `i`, `L := ℓ (2 * G')`,
`0 ≤ η ≤ 1 / (2 * L)`, and `k ≤ n` (`1 ≤ n`), then `‖w_k - w₀‖ ≤ G' / L`. -/
theorem norm_shufflingEpoch_sub_le {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ} (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ (2 * G')))
    (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    ‖shufflingEpoch f η π w₀ k - w₀‖ ≤ G' / ℓ (2 * G') := by
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad ⟨0, hn⟩)
  have hL_pos : 0 < ℓ (2 * G') := (hsmooth ⟨0, hn⟩).pos (by positivity)
  suffices hstrong : ∀ m : ℕ, ∀ j ≤ m, j ≤ n →
      ‖shufflingEpoch f η π w₀ j - w₀‖ ≤ G' / ℓ (2 * G') from
    hstrong k k le_rfl hk
  intro m
  induction m with
  | zero =>
      intro j hj _
      rw [Nat.le_zero.1 hj, shufflingEpoch_zero, sub_self, norm_zero]
      exact div_nonneg hG'0 hL_pos.le
  | succ m ih =>
      intro j hj hm_n
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hj)) with hj_lt | rfl
      · exact ih j (Nat.lt_succ_iff.1 hj_lt) hm_n
      · have hm_lt : m < n := hm_n
        have hgrad_step : ∀ j ≤ m, ∀ i : Fin n,
            ‖gradient (f i) (shufflingEpoch f η π w₀ j)‖ ≤ 2 * G' := fun r hr i ↦ by
          have hmem_r : shufflingEpoch f η π w₀ r ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact ih r hr (hr.trans hm_lt.le)
          have hmem_0 : w₀ ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) :=
            Metric.mem_closedBall_self (div_nonneg hG'0 hL_pos.le)
          have hlip := (hsmooth i).lipschitz_on_closedBall (hgrad i) hmem_r hmem_0
          have htri : ‖gradient (f i) (shufflingEpoch f η π w₀ r)‖ ≤
              ‖gradient (f i) w₀‖ +
                ‖gradient (f i) (shufflingEpoch f η π w₀ r) - gradient (f i) w₀‖ := by
            simpa [add_sub_cancel] using norm_add_le
              (gradient (f i) w₀) (gradient (f i) (shufflingEpoch f η π w₀ r) - gradient (f i) w₀)
          calc ‖gradient (f i) (shufflingEpoch f η π w₀ r)‖
              ≤ G' + ℓ (2 * G') * ‖shufflingEpoch f η π w₀ r - w₀‖ := by linarith [hgrad i, hlip]
            _ ≤ G' + ℓ (2 * G') * (G' / ℓ (2 * G')) := by
                gcongr; exact ih r hr (hr.trans hm_lt.le)
            _ = 2 * G' := by rw [mul_div_cancel₀ _ hL_pos.ne']; ring
        rw [shufflingEpoch_sub_init_eq f η π w₀ hm_n, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hη0 (Nat.cast_nonneg n))]
        have hsum_norm :
            ‖∑ j : Fin (m + 1),
              gradient (f (π (Fin.castLE hm_n j))) (shufflingEpoch f η π w₀ j)‖ ≤
            ((m + 1 : ℕ) : ℝ) * (2 * G') := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ j : Fin (m + 1),
                ‖gradient (f (π (Fin.castLE hm_n j))) (shufflingEpoch f η π w₀ j)‖
              ≤ ∑ _ : Fin (m + 1), (2 * G') :=
                Finset.sum_le_sum fun j _ ↦ hgrad_step j (Nat.lt_succ_iff.1 j.isLt) _
            _ = ((m + 1 : ℕ) : ℝ) * (2 * G') := by simp
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hm_n
        calc (η / (n : ℝ)) *
              ‖∑ j : Fin (m + 1),
                gradient (f (π (Fin.castLE hm_n j))) (shufflingEpoch f η π w₀ j)‖
            ≤ (η / (n : ℝ)) * (((m + 1 : ℕ) : ℝ) * (2 * G')) :=
              mul_le_mul_of_nonneg_left hsum_norm (div_nonneg hη0 hn_pos.le)
          _ ≤ (η / (n : ℝ)) * ((n : ℝ) * (2 * G')) := by
              gcongr
          _ = η * (2 * G') := by field_simp [hn_pos.ne']
          _ ≤ (1 / (2 * ℓ (2 * G'))) * (2 * G') := mul_le_mul_of_nonneg_right hη (by positivity)
          _ = G' / ℓ (2 * G') := by field_simp [hL_pos.ne']

/-- Stopping-time form of `norm_shufflingEpoch_sub_le` (Lemma A.4, `icml_2025.tex:681-684`,
repaired without the extraneous square): for `t < escapeTime ... H`, `0 ≤ η_t ≤ 1 / (2 * L)`,
and `k ≤ n`, `‖w_k^{(t+1)} - w_0^{(t+1)}‖ ≤ G' / ℓ (2 * G')`. -/
theorem norm_epochIter_sub_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {H : ℝ} {t : ℕ} (ht : t < escapeTime f ηSeq πSeq w₀ T H)
    (hη0 : 0 ≤ ηSeq t)
    (hη : ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
      Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ))))
    {k : ℕ} (hk : k ≤ n) :
    ‖epochIter f ηSeq πSeq w₀ t k - shufflingIterate f ηSeq πSeq w₀ t‖ ≤
      (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
        Real.sqrt (2 * (n : ℝ)) * σ) /
        ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
          Real.sqrt (2 * (n : ℝ)) * σ)) := by
  have hsub := sub_objInf_le_of_lt_escapeTime ht
  have hgrad_obj : ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ≤
      Optimization.gradSublevelSup ℓ H := by
    have hb := hsmooth.obj_smooth.norm_gradient_le_gradSublevelSup hsmooth.subquadratic
      (objInf_le hlow) (shufflingIterate f ηSeq πSeq w₀ t)
    exact hb.trans (Optimization.gradSublevelSup_mono hsmooth.subquadratic
      (sub_nonneg.2 (objInf_le hlow _)) hsub)
  have hgrad_comp : ∀ i : Fin n, ‖gradient (f i) (shufflingIterate f ηSeq πSeq w₀ t)‖ ≤
      Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
        Real.sqrt (2 * (n : ℝ)) * σ := fun i ↦
    (norm_component_grad_le hn hvar _ i).trans (by gcongr)
  exact norm_shufflingEpoch_sub_le hn hsmooth.comp_smooth hgrad_comp hη0 hη (πSeq t) hk

/-- Genuine counterexample refuting the literal squared-norm statement of Lemma A.4
(`icml_2025.tex:681-684`) under the standing Appendix A.1.1 parameter `H = 4 * Δ₁ / δ`
(`0 < δ < 1`): `‖w_0^{(t)} - w_k^{(t)}‖^2 ≤ G' / ℓ(2G')` fails on `d = 1, n = 1`,
`f_0(w) = ‖w‖² / 2`, `ℓ ≡ 1`, `A = 1`, `σ = 1`, `w_0 = 100` (`Δ₁ = 5000`), `δ = 1/4`
(`H = 80000`, `G = 400`), `η = 1/2`, where `‖w_0 - w_1‖ = 50 ≤ 800 + √2 = G'/ℓ(2G')`, yet
`‖w_0 - w_1‖^2 = 2500 > 800 + √2 = G'/ℓ(2G')`. -/
theorem lemma_epsilon_sq_counterexample :
    ∃ (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (A σ δ : ℝ)
      (ηSeq : ℕ → ℝ) (πSeq : ℕ → Equiv.Perm (Fin 1)) (w₀ : EuclideanSpace ℝ (Fin 1))
      (T : ℕ),
      BddBelow (Set.range (finiteSumObj f)) ∧
      HasSubquadraticComponentSmoothness ℓ f ∧
      HasBoundedGradientVariance A σ f ∧
      0 < δ ∧ δ < 1 ∧ 0 < T ∧
      let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
      let H := 4 * Δ₁ / δ
      let G := Optimization.gradSublevelSup ℓ H
      let G' := Real.sqrt (2 * (1 + (1 : ℝ) * A)) * G + Real.sqrt (2 * (1 : ℝ)) * σ
      let L := ℓ (2 * G')
      0 < ηSeq 0 ∧ ηSeq 0 ≤ 1 / (2 * L) ∧
      0 < escapeTime f ηSeq πSeq w₀ T H ∧
      G' / L < ‖epochIter f ηSeq πSeq w₀ 0 1 - shufflingIterate f ηSeq πSeq w₀ 0‖ ^ 2 := by
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ ‖w‖ ^ 2 / 2
  let ℓ : ℝ → ℝ := fun _ ↦ 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (100 : ℝ))
  let ηSeq : ℕ → ℝ := fun _ ↦ 1 / 2
  let πSeq : ℕ → Equiv.Perm (Fin 1) := fun _ ↦ 1
  have hobj_eq : finiteSumObj f = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w; simp [finiteSumObj, f]
  have hgrad_half : ∀ w : EuclideanSpace ℝ (Fin 1),
      gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) w = w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt w)).gradient
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity⟩
  have hinf : objInf (finiteSumObj f) = 0 := by
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun y ⟨x, hx⟩ ↦
      hx ▸ hobj_eq ▸ by positivity)
    exact csInf_le hlow ⟨0, by simp [f]⟩
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨Optimization.isSubquadraticModulus_const zero_lt_one, ?_, fun _ ↦ ?_⟩
    · rw [hobj_eq]; exact Optimization.isBallLSmooth_half_norm_sq
    · exact Optimization.isBallLSmooth_half_norm_sq
  have hvar : HasBoundedGradientVariance 1 1 f := by
    rw [hasBoundedGradientVariance_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w ↦ ?_⟩
    simp only [hobj_eq, f, hgrad_half, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hw₀_norm : ‖w₀‖ = 100 := by
    rw [EuclideanSpace.norm_eq]
    simp [w₀]
  have hΔ₁ : finiteSumObj f w₀ - objInf (finiteSumObj f) = 5000 := by
    rw [hinf, hobj_eq]
    change ‖w₀‖ ^ 2 / 2 - 0 = 5000
    rw [hw₀_norm]
    norm_num
  have hH_eq : 4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / (1 / 4 : ℝ) = 80000 := by
    rw [hΔ₁]; norm_num
  have htau : 0 < escapeTime f ηSeq πSeq w₀ 1 80000 :=
    escapeTime_pos_of_sub_le zero_lt_one (by linarith [hΔ₁])
  have hG : Optimization.gradSublevelSup ℓ 80000 = 400 := by
    rw [Optimization.gradSublevelSup_def]
    refine le_antisymm (csSup_le ⟨0, le_rfl, by norm_num [ℓ]⟩ fun u hu ↦ ?_)
      (le_csSup ((Optimization.isSubquadraticModulus_const zero_lt_one).bddAbove_gradSublevel _)
        ⟨by norm_num, by norm_num [ℓ]⟩)
    have hsq : u ^ 2 ≤ (400 : ℝ) ^ 2 := by simpa [ℓ] using by linarith [hu.2]
    nlinarith [hu.1]
  have hdiff : ‖epochIter f ηSeq πSeq w₀ 0 1 - shufflingIterate f ηSeq πSeq w₀ 0‖ ^ 2 = 2500 := by
    rw [epochIter_def, shufflingIterate_zero, shufflingEpoch_succ_of_lt _ _ _ _ zero_lt_one,
      shufflingEpoch_zero]
    simp only [Nat.cast_one, div_one, f, hgrad_half]
    have hsub : w₀ - ηSeq 0 • w₀ - w₀ = -(ηSeq 0 • w₀) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num [ηSeq]), hw₀_norm]
    norm_num [ηSeq]
  refine ⟨f, ℓ, 1, 1, 1 / 4, ηSeq, πSeq, w₀, 1, hlow, hsmooth, hvar, by norm_num, by norm_num,
    zero_lt_one, ?_⟩
  dsimp only
  rw [hH_eq]
  refine ⟨by norm_num [ηSeq], by norm_num [ηSeq, ℓ], htau, ?_⟩
  rw [hG, hdiff]
  have hsqrt2 : Real.sqrt (2 * (1 : ℝ)) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt4 : Real.sqrt (2 * (1 + (1 : ℝ) * 1)) = 2 := by
    rw [show (2 : ℝ) * (1 + 1 * 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [ℓ, div_one]
  rw [hsqrt4]
  nlinarith [hsqrt2]

/-- Objective gradient bound before stopping time `escapeTime`: for `0 ≤ H` and
`t < escapeTime f ηSeq πSeq w₀ T H`, `‖∇ F(w_0^{(t+1)})‖ ≤ gradSublevelSup ℓ H`. -/
theorem norm_gradient_finiteSumObj_le_of_lt_escapeTime {d n T : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {H : ℝ} {t : ℕ} (ht : t < escapeTime f ηSeq πSeq w₀ T H) :
    ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ≤
      Optimization.gradSublevelSup ℓ H := by
  have hsub := sub_objInf_le_of_lt_escapeTime ht
  have hb := hsmooth.obj_smooth.norm_gradient_le_gradSublevelSup hsmooth.subquadratic
    (objInf_le hlow) (shufflingIterate f ηSeq πSeq w₀ t)
  exact hb.trans (Optimization.gradSublevelSup_mono hsmooth.subquadratic
    (sub_nonneg.2 (objInf_le hlow _)) hsub)

/-- Component gradient bound before stopping time `escapeTime`: for `t < escapeTime ... H`,
`‖∇ f(w_0^{(t+1)}; i)‖ ≤ G'`. -/
theorem norm_component_grad_le_of_lt_escapeTime {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {H : ℝ} {t : ℕ} (ht : t < escapeTime f ηSeq πSeq w₀ T H) (i : Fin n) :
    ‖gradient (f i) (shufflingIterate f ηSeq πSeq w₀ t)‖ ≤
      Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
        Real.sqrt (2 * (n : ℝ)) * σ := by
  have hobj := norm_gradient_finiteSumObj_le_of_lt_escapeTime hlow hsmooth ht
  exact (norm_component_grad_le hn hvar _ i).trans
    (add_le_add (mul_le_mul_of_nonneg_left hobj (Real.sqrt_nonneg _)) le_rfl)

/-- Component gradient Lipschitz bound along an inner epoch when initial component gradients
are bounded by `G'` and `0 ≤ η ≤ 1 / (2 * ℓ (2 * G'))`. -/
theorem norm_gradient_shufflingEpoch_sub_le {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ} (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ (2 * G')))
    (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) (i : Fin n) :
    ‖gradient (f i) (shufflingEpoch f η π w₀ k) - gradient (f i) w₀‖ ≤
      ℓ (2 * G') * ‖shufflingEpoch f η π w₀ k - w₀‖ := by
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad ⟨0, hn⟩)
  have hL_pos : 0 < ℓ (2 * G') := (hsmooth i).pos (by positivity)
  have hmem_k : shufflingEpoch f η π w₀ k ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_shufflingEpoch_sub_le hn hsmooth hgrad hη0 hη π hk
  have hmem_0 : w₀ ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) :=
    Metric.mem_closedBall_self (div_nonneg hG'0 hL_pos.le)
  exact (hsmooth i).lipschitz_on_closedBall (hgrad i) hmem_k hmem_0

/-- Squared norm bound on `epochGradError`: when `∀ i, ‖∇ f(w₀; i)‖ ≤ G'`, `0 ≤ η ≤ 1/(2L)`,
and `L = ℓ (2 * G')`, we have `‖ϵ_n‖^2 ≤ (L^2 / n) ∑ j : Fin n, ‖w_j - w₀‖^2`. -/
theorem norm_epochGradError_sq_le_of_norm_grad_le {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ} (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ (2 * G'))) (π : Equiv.Perm (Fin n)) :
    ‖epochGradError f η π w₀ n‖ ^ 2 ≤
      (ℓ (2 * G') ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [epochGradError_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  have hsum_congr :
      (∑ j : Fin n,
        if (j : ℕ) < n then
          gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀
        else 0) =
      ∑ j : Fin n, (gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hsum_congr]
  have hcs :
      ‖∑ j : Fin n,
        (gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀)‖ ^ 2 ≤
      (n : ℝ) * ∑ j : Fin n,
        ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun j ↦ ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖)
    have htri :
        ‖∑ j : Fin n,
          (gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀)‖ ^ 2 ≤
        (∑ j : Fin n,
          ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    refine htri.trans ?_
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hcomp :
      ∑ j : Fin n,
        ‖gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀‖ ^ 2 ≤
      ℓ (2 * G') ^ 2 * ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := norm_gradient_shufflingEpoch_sub_le hn hsmooth hgrad hη0 hη π j.isLt.le (π j)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hj 2
    rwa [mul_pow] at hsq
  calc ((n : ℝ)⁻¹) ^ 2 *
        ‖∑ j : Fin n,
          (gradient (f (π j)) (shufflingEpoch f η π w₀ j) - gradient (f (π j)) w₀)‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (ℓ (2 * G') ^ 2 *
          ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2)) := by
        gcongr; exact hcs.trans (mul_le_mul_of_nonneg_left hcomp hn_pos.le)
    _ = (ℓ (2 * G') ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by
        field_simp [hn_pos.ne']

/-- General per-epoch quadratic descent inequality (Equation (6), `icml_2025.tex:754-760`):
when `‖∇ f(w₀; i)‖ ≤ G'` for all `i`, `0 ≤ η ≤ 1 / (2 * ℓ (2 * G'))`, and `L := ℓ (2 * G')`,
`F(w_n) - F(w₀) ≤ -(η / 2) ‖∇ F(w₀)‖^2 + (η L^2 / (2 n)) ∑ j < n, ‖w_j - w₀‖^2`. -/
theorem epoch_descent_le_of_norm_grad_le {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmoothObj : Optimization.IsBallLSmooth ℓ (finiteSumObj f))
    (hsmoothComp : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    {w₀ : EuclideanSpace ℝ (Fin d)} {G' η : ℝ}
    (hgrad : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ (2 * G'))) (π : Equiv.Perm (Fin n)) :
    finiteSumObj f (shufflingEpoch f η π w₀ n) - finiteSumObj f w₀ ≤
      -(η / 2) * ‖gradient (finiteSumObj f) w₀‖ ^ 2 +
        (η * ℓ (2 * G') ^ 2 / (2 * (n : ℝ))) *
          ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad ⟨0, hn⟩)
  have hL_pos : 0 < ℓ (2 * G') := hsmoothObj.pos (by positivity)
  have hgradF : ‖gradient (finiteSumObj f) w₀‖ ≤ G' := by
    rw [gradient_finiteSumObj f w₀ (fun i ↦ (hsmoothComp i).differentiable w₀),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (f i) w₀‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w₀‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, G' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hgrad i) (inv_nonneg.2 hn_pos.le)
      _ = G' := by simp [hn_pos.ne']
  have hmem_n : shufflingEpoch f η π w₀ n ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_shufflingEpoch_sub_le hn hsmoothComp hgrad hη0 hη π le_rfl
  have hmem_0 : w₀ ∈ Metric.closedBall w₀ (G' / ℓ (2 * G')) :=
    Metric.mem_closedBall_self (div_nonneg hG'0 hL_pos.le)
  have hquad := hsmoothObj.apply_le_add_inner_add_div_norm_sq hgradF hmem_n hmem_0
  have hdisp := shufflingEpoch_end_sub_init_eq f η π w₀
    (fun i ↦ (hsmoothComp i).differentiable w₀)
  set g := gradient (finiteSumObj f) w₀
  set e := epochGradError f η π w₀ n
  have hquad2 : finiteSumObj f (shufflingEpoch f η π w₀ n) - finiteSumObj f w₀ ≤
      -η * ⟪g, g + e⟫ + (ℓ (2 * G') * η ^ 2 / 2) * ‖g + e‖ ^ 2 := by
    have hinner : ⟪g, shufflingEpoch f η π w₀ n - w₀⟫ = -η * ⟪g, g + e⟫ := by
      rw [hdisp, inner_neg_right, inner_smul_right]; ring
    have hnormsq : ‖shufflingEpoch f η π w₀ n - w₀‖ ^ 2 = η ^ 2 * ‖g + e‖ ^ 2 := by
      rw [hdisp, norm_neg, norm_smul, Real.norm_of_nonneg hη0, mul_pow]
    rw [hinner, hnormsq] at hquad
    nlinarith [hquad]
  have hpol : 2 * ⟪g, g + e⟫ = ‖g‖ ^ 2 + ‖g + e‖ ^ 2 - ‖e‖ ^ 2 := by
    have hsub : g - (g + e) = -e := by abel
    have hnorm := norm_sub_sq_real g (g + e)
    rw [hsub, norm_neg] at hnorm
    linarith
  have hηL : ℓ (2 * G') * η ≤ 1 := by
    have h1 : ℓ (2 * G') * η ≤ ℓ (2 * G') * (1 / (2 * ℓ (2 * G'))) :=
      mul_le_mul_of_nonneg_left hη hL_pos.le
    have h2 : ℓ (2 * G') * (1 / (2 * ℓ (2 * G'))) = 1 / 2 := by field_simp [hL_pos.ne']
    linarith
  have hstep1 : -η * ⟪g, g + e⟫ + (ℓ (2 * G') * η ^ 2 / 2) * ‖g + e‖ ^ 2 ≤
      -(η / 2) * ‖g‖ ^ 2 + (η / 2) * ‖e‖ ^ 2 := by
    have hpol2 : -η * ⟪g, g + e⟫ = -(η / 2) * (‖g‖ ^ 2 + ‖g + e‖ ^ 2 - ‖e‖ ^ 2) := by
      nlinarith [hpol]
    have hrewrite :
        -η * ⟪g, g + e⟫ + (ℓ (2 * G') * η ^ 2 / 2) * ‖g + e‖ ^ 2 =
          -(η / 2) * ‖g‖ ^ 2 + (η / 2) * ‖e‖ ^ 2 -
            (η / 2) * (1 - ℓ (2 * G') * η) * ‖g + e‖ ^ 2 := by
      rw [hpol2]; ring
    have hrem : 0 ≤ (η / 2) * (1 - ℓ (2 * G') * η) * ‖g + e‖ ^ 2 := by
      have h1sub : 0 ≤ 1 - ℓ (2 * G') * η := sub_nonneg.2 hηL
      positivity
    linarith
  have herr := norm_epochGradError_sq_le_of_norm_grad_le hn hsmoothComp hgrad hη0 hη π
  have herr_mul : (η / 2) * ‖e‖ ^ 2 ≤
      (η * ℓ (2 * G') ^ 2 / (2 * (n : ℝ))) * ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by
    calc (η / 2) * ‖e‖ ^ 2
        ≤ (η / 2) * ((ℓ (2 * G') ^ 2 / (n : ℝ)) *
            ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
      _ = (η * ℓ (2 * G') ^ 2 / (2 * (n : ℝ))) *
            ∑ j : Fin n, ‖shufflingEpoch f η π w₀ j - w₀‖ ^ 2 := by ring
  linarith [hquad2, hstep1, herr_mul]

/-- Stopping-time per-epoch quadratic descent inequality (Equation (6), `icml_2025.tex:754-760`):
for `t < escapeTime f ηSeq πSeq w₀ T H` and `0 ≤ ηSeq t ≤ 1 / (2 * L)`,
`F(w_0^{(t+2)}) - F(w_0^{(t+1)}) ≤ -(η_t / 2) ‖∇ F(w_0^{(t+1)})‖^2`
`+ (η_t L^2 / (2 n)) ∑ j < n, ‖w_j^{(t+1)} - w_0^{(t+1)}‖^2`. -/
theorem epoch_descent_le {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    {ηSeq : ℕ → ℝ} {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)}
    {H : ℝ} {t : ℕ} (ht : t < escapeTime f ηSeq πSeq w₀ T H)
    (hη0 : 0 ≤ ηSeq t)
    (hη : ηSeq t ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
      Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)))) :
    finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f ηSeq πSeq w₀ t) ≤
      -(ηSeq t / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f ηSeq πSeq w₀ t)‖ ^ 2 +
        (ηSeq t * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 / (2 * (n : ℝ))) *
          ∑ j : Fin n, ‖epochIter f ηSeq πSeq w₀ t j - shufflingIterate f ηSeq πSeq w₀ t‖ ^ 2 := by
  have hgrad := norm_component_grad_le_of_lt_escapeTime hn hlow hsmooth hvar ht
  simpa only [shufflingIterate_succ, epochIter_def] using
    epoch_descent_le_of_norm_grad_le hn hsmooth.obj_smooth hsmooth.comp_smooth hgrad hη0 hη
      (πSeq t)

end CoreLemmas

end Papers.arxiv_2507_08913
