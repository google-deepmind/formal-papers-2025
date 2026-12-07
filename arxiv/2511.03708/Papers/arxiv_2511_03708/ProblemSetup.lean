module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Problem Setup, Distributional Assumptions, and Regret Inflation Criterion

Formalizes the batched nonparametric two-armed contextual bandit environment (`ContextualBandit`),
bounded-density, Hölder smoothness, and Tsybakov margin assumptions (`HasBoundedDensity`,
`IsHolderSmooth`, `HasMargin`), adaptive `M`-batch policies (`BatchedPolicy`), cumulative regret,
oracle minimax regret, the regret inflation criterion (`regretInflation`), the exponents
`batchGamma` and `oracleExponent`, and the supercritical regime reduction `propo_alpha_gt`
(`Section 2` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.unitCube`, `Papers.arxiv_2511_03708.toEuclidean`
- `Papers.arxiv_2511_03708.ContextualBandit`, `Papers.arxiv_2511_03708.roundLaw`,
  `Papers.arxiv_2511_03708.meanReward`, `Papers.arxiv_2511_03708.optReward`
- `Papers.arxiv_2511_03708.HasBoundedDensity`, `Papers.arxiv_2511_03708.IsHolderSmooth`,
  `Papers.arxiv_2511_03708.HasMargin`, `Papers.arxiv_2511_03708.envClass`
- `Papers.arxiv_2511_03708.BatchedPolicy`, `Papers.arxiv_2511_03708.runPolicy`,
  `Papers.arxiv_2511_03708.expectedRegret`, `Papers.arxiv_2511_03708.oracleRegret`,
  `Papers.arxiv_2511_03708.regretInflation`
- `Papers.arxiv_2511_03708.batchGamma`, `Papers.arxiv_2511_03708.hFun`,
  `Papers.arxiv_2511_03708.oracleExponent`, `Papers.arxiv_2511_03708.marginKnowledgeSet`
- `Papers.arxiv_2511_03708.propo_alpha_gt`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 2.1: distributional assumptions and supercritical `α > d / β` reduction.
- Section 2.2:
  regret, oracle minimax regret, and exponent parameters `γ(α)`, `h_M(α)`.
- Section 2.3: knowledge set `K` and regret inflation `RI(Γ, π)`.

## Formalization notes

- Standing Hölder parameter satisfies `0 < β ≤ 1` (`1 ≤ d`, `2 ≤ M ≤ T`).
- Proposition 1 item 1 holds on `supp(P_X)` in the margin sense
  `P_X(0 < |f^{(1)}(X) - f^{(-1)}(X)| ≤ δ) = 0` (`α = ∞`); on disconnected `supp(P_X)` (such
  as the paper's own hard-instance support), `f^{(1)} = f^{(-1)}` and `|f^{(1)} - f^{(-1)}| > δ₀'`
  can occur on separate components.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Covariate domain and Euclidean norm bounds -/

section Geometry

/-- The `d`-dimensional unit hypercube `[0, 1]^d` in `Fin d → ℝ` (endowed with `ℓ_∞` norm). -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional formula for `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitCube_def]
  exact ⟨fun h i ↦ h i (Set.mem_univ i), fun h i _ ↦ h i⟩

/-- `unitCube d` is closed. -/
theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := by
  rw [unitCube_def]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- `unitCube d` is measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

/-- `unitCube d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  rw [unitCube_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Embedding of `Fin d → ℝ` into the `ℓ₂` Hilbert space `EuclideanSpace ℝ (Fin d)`. -/
def toEuclidean {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm x

/-- Definitional formula for `toEuclidean`. -/
theorem toEuclidean_def {d : ℕ} (x : Fin d → ℝ) :
    toEuclidean x = (WithLp.equiv 2 (Fin d → ℝ)).symm x := by rfl

@[simp, grind =]
theorem toEuclidean_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    toEuclidean x i = x i := by
  simp [toEuclidean_def]

/-- `toEuclidean` preserves subtraction. -/
@[simp, grind =]
theorem toEuclidean_sub {d : ℕ} (x y : Fin d → ℝ) :
    toEuclidean (x - y) = toEuclidean x - toEuclidean y := by
  ext i; simp

/-- The `ℓ_∞` norm on `Fin d → ℝ` is bounded above by the `ℓ_2` Euclidean norm. -/
theorem norm_le_euclideanNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖x‖ ≤ ‖toEuclidean x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [EuclideanSpace.norm_eq]
  have hterm : ‖x i‖ ^ 2 ≤ ∑ j : Fin d, ‖toEuclidean x j‖ ^ 2 := by
    simpa [toEuclidean_apply] using
      Finset.single_le_sum (f := fun j : Fin d ↦ ‖toEuclidean x j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc ‖x i‖ = √(‖x i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ j : Fin d, ‖toEuclidean x j‖ ^ 2) := Real.sqrt_le_sqrt hterm

/-- The `ℓ_2` Euclidean norm is bounded above by `√d * ‖x‖_∞`. -/
theorem euclideanNorm_le_sqrt_mul_norm {d : ℕ} (x : Fin d → ℝ) :
    ‖toEuclidean x‖ ≤ √(d : ℝ) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖toEuclidean x i‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
    have hpt (i : Fin d) : ‖toEuclidean x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [toEuclidean_apply]
      exact sq_le_sq' (by linarith [norm_nonneg x, norm_nonneg (x i)]) (norm_le_pi_norm x i)
    calc ∑ i : Fin d, ‖toEuclidean x i‖ ^ 2 ≤ ∑ _ : Fin d, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  calc √(∑ i : Fin d, ‖toEuclidean x i‖ ^ 2)
      ≤ √((d : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(d : ℝ) * √(‖x‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = √(d : ℝ) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]

end Geometry

/-! ### Contextual bandit environment and distributional assumptions -/

section Environment

/-- A two-armed nonparametric contextual bandit environment on `[0, 1]^d` with rewards in
`[0, 1]`. Arm `true` corresponds to `k = 1` and arm `false` corresponds to `k = -1`. -/
structure ContextualBandit (d : ℕ) where
  /-- Marginal covariate distribution `P_X` on `Fin d → ℝ`. -/
  covariateLaw : Measure (Fin d → ℝ)
  /-- Conditional joint reward kernel `(Y^{(1)}, Y^{(-1)})` given covariate `x`. -/
  rewardKernel : Kernel (Fin d → ℝ) (ℝ × ℝ)
  /-- `P_X` is a probability measure. -/
  isProbabilityMeasure_covariateLaw : IsProbabilityMeasure covariateLaw
  /-- `P_X` is supported on `[0, 1]^d`. -/
  support_covariateLaw : covariateLaw (unitCube d)ᶜ = 0
  /-- The reward kernel is a Markov kernel. -/
  isMarkovKernel_rewardKernel : IsMarkovKernel rewardKernel
  /-- Conditional rewards take values in `[0, 1] × [0, 1]`. -/
  support_rewardKernel :
    ∀ x : Fin d → ℝ, rewardKernel x (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0

/-- Typeclass instance providing `IsProbabilityMeasure P.covariateLaw`. -/
instance ContextualBandit.instIsProbabilityMeasureCovariateLaw {d : ℕ}
    (P : ContextualBandit d) : IsProbabilityMeasure P.covariateLaw :=
  P.isProbabilityMeasure_covariateLaw

/-- Typeclass instance providing `IsMarkovKernel P.rewardKernel`. -/
instance ContextualBandit.instIsMarkovKernelRewardKernel {d : ℕ}
    (P : ContextualBandit d) : IsMarkovKernel P.rewardKernel :=
  P.isMarkovKernel_rewardKernel

/-- Joint distribution `P` of one round `(X, Y^{(1)}, Y^{(-1)})`. -/
noncomputable def roundLaw {d : ℕ} (P : ContextualBandit d) :
    Measure ((Fin d → ℝ) × ℝ × ℝ) :=
  P.covariateLaw ⊗ₘ P.rewardKernel

/-- Definitional formula for `roundLaw`. -/
theorem roundLaw_def {d : ℕ} (P : ContextualBandit d) :
    roundLaw P = P.covariateLaw ⊗ₘ P.rewardKernel := by rfl

instance isProbabilityMeasure_roundLaw {d : ℕ} (P : ContextualBandit d) :
    IsProbabilityMeasure (roundLaw P) := by
  rw [roundLaw_def]; infer_instance

/-- Mean reward function `f^{(k)}(x) = E[Y^{(k)} | X = x]` (`true ↔ 1`, `false ↔ -1`). -/
noncomputable def meanReward {d : ℕ} (P : ContextualBandit d) (k : Bool) (x : Fin d → ℝ) : ℝ :=
  ∫ y, (if k then y.1 else y.2) ∂(P.rewardKernel x)

/-- Definitional formula for `meanReward`. -/
theorem meanReward_def {d : ℕ} (P : ContextualBandit d) (k : Bool) (x : Fin d → ℝ) :
    meanReward P k x = ∫ y, (if k then y.1 else y.2) ∂(P.rewardKernel x) := by rfl

/-- `meanReward P k` is measurable. -/
theorem measurable_meanReward {d : ℕ} (P : ContextualBandit d) (k : Bool) :
    Measurable (meanReward P k) := by
  rw [show meanReward P k = fun x ↦ ∫ y, (if k then y.1 else y.2) ∂(P.rewardKernel x) from
    funext (meanReward_def P k)]
  exact (Measurable.stronglyMeasurable (by fun_prop :
    Measurable fun y : ℝ × ℝ ↦ if k then y.1 else y.2)).integral_kernel.measurable

/-- `meanReward P k x` takes values in `[0, 1]` for every `x`. -/
theorem meanReward_mem_Icc {d : ℕ} (P : ContextualBandit d) (k : Bool) (x : Fin d → ℝ) :
    meanReward P k x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meanReward_def]
  have hae : ∀ᵐ y ∂(P.rewardKernel x), (if k then y.1 else y.2) ∈ Set.Icc (0 : ℝ) 1 := by
    have hsupp := ae_iff.mpr (P.support_rewardKernel x)
    filter_upwards [hsupp] with y hy
    have hmem : y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simpa using hy
    cases k <;> simp [hmem.1, hmem.2]
  have hint : Integrable (fun y : ℝ × ℝ ↦ if k then y.1 else y.2) (P.rewardKernel x) := by
    refine Integrable.of_mem_Icc 0 1 ?_ hae
    exact (by fun_prop : Measurable fun y : ℝ × ℝ ↦ if k then y.1 else y.2).aemeasurable
  refine ⟨integral_nonneg_of_ae (hae.mono fun y hy ↦ hy.1), ?_⟩
  calc ∫ y, (if k then y.1 else y.2) ∂(P.rewardKernel x)
      ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂(P.rewardKernel x) :=
        integral_mono_ae hint (integrable_const 1) (hae.mono fun y hy ↦ hy.2)
    _ = 1 := by simp

/-- Optimal mean reward `f^\star(x) = max (f^{(1)}(x), f^{(-1)}(x))`. -/
noncomputable def optReward {d : ℕ} (P : ContextualBandit d) (x : Fin d → ℝ) : ℝ :=
  max (meanReward P true x) (meanReward P false x)

/-- Definitional formula for `optReward`. -/
theorem optReward_def {d : ℕ} (P : ContextualBandit d) (x : Fin d → ℝ) :
    optReward P x = max (meanReward P true x) (meanReward P false x) := by rfl

/-- `optReward P` is measurable. -/
theorem measurable_optReward {d : ℕ} (P : ContextualBandit d) : Measurable (optReward P) := by
  rw [show optReward P = fun x ↦ max (meanReward P true x) (meanReward P false x) from
    funext (optReward_def P)]
  exact (measurable_meanReward P true).max (measurable_meanReward P false)

/-- Instantaneous regret `f^\star(x) - f^{(k)}(x)` lies in `[0, 1]`. -/
theorem optReward_sub_meanReward_mem_Icc {d : ℕ} (P : ContextualBandit d) (k : Bool)
    (x : Fin d → ℝ) :
    optReward P x - meanReward P k x ∈ Set.Icc (0 : ℝ) 1 := by
  have hk := meanReward_mem_Icc P k x
  have h1 := meanReward_mem_Icc P true x
  have h2 := meanReward_mem_Icc P false x
  rw [optReward_def]
  refine ⟨?_, ?_⟩
  · cases k <;> simp
  · have hmax : max (meanReward P true x) (meanReward P false x) ≤ 1 := max_le h1.2 h2.2
    linarith [hk.1]

/-- **Assumption 1 (Bounded density)**:
`cLow * r^d ≤ P_X(B_∞(x, r)) ≤ cHigh * r^d` for all `x ∈ supp(P_X)` and `r ∈ (0, 1]`. -/
def HasBoundedDensity {d : ℕ} (P_X : Measure (Fin d → ℝ)) (cLow cHigh : ℝ) : Prop :=
  0 < cLow ∧ cLow ≤ cHigh ∧
    ∀ x ∈ P_X.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      cLow * r ^ d ≤ P_X.real (Metric.closedBall x r) ∧
        P_X.real (Metric.closedBall x r) ≤ cHigh * r ^ d

/-- Definitional formula for `HasBoundedDensity`. -/
theorem hasBoundedDensity_def {d : ℕ} (P_X : Measure (Fin d → ℝ)) (cLow cHigh : ℝ) :
    HasBoundedDensity P_X cLow cHigh ↔
      0 < cLow ∧ cLow ≤ cHigh ∧
        ∀ x ∈ P_X.support, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
          cLow * r ^ d ≤ P_X.real (Metric.closedBall x r) ∧
            P_X.real (Metric.closedBall x r) ≤ cHigh * r ^ d := by rfl

/-- **Assumption 2 (Smoothness)**:
each mean reward `f^{(k)}` is `(β, L)`-Hölder smooth on `[0, 1]^d` with respect to `ℓ₂`. -/
def IsHolderSmooth {d : ℕ} (f : Bool → (Fin d → ℝ) → ℝ) (β L : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ 0 < L ∧
    ∀ k : Bool, ∀ x ∈ unitCube d, ∀ x' ∈ unitCube d,
      |f k x - f k x'| ≤ L * ‖toEuclidean x - toEuclidean x'‖ ^ β

/-- Definitional formula for `IsHolderSmooth`. -/
theorem isHolderSmooth_def {d : ℕ} (f : Bool → (Fin d → ℝ) → ℝ) (β L : ℝ) :
    IsHolderSmooth f β L ↔
      0 < β ∧ β ≤ 1 ∧ 0 < L ∧
        ∀ k : Bool, ∀ x ∈ unitCube d, ∀ x' ∈ unitCube d,
          |f k x - f k x'| ≤ L * ‖toEuclidean x - toEuclidean x'‖ ^ β := by rfl

/-- Bridge from `IsHolderSmooth` to Mathlib's canonical `HolderOnWith` on `EuclideanSpace`. -/
theorem holderOnWith_of_isHolderSmooth {d : ℕ} {f : Bool → (Fin d → ℝ) → ℝ} {β L : ℝ}
    (hf : IsHolderSmooth f β L) (k : Bool) :
    HolderOnWith L.toNNReal β.toNNReal (fun x : EuclideanSpace ℝ (Fin d) ↦
      f k ((WithLp.equiv 2 (Fin d → ℝ)) x))
      ((WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' unitCube d) := by
  rcases hf with ⟨hβ0, _, hL0, hhold⟩
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
  have h1 : |f k ((WithLp.equiv 2 (Fin d → ℝ)) x) - f k ((WithLp.equiv 2 (Fin d → ℝ)) y)| ≤
      L * ‖x - y‖ ^ β := by
    have h := hhold k ((WithLp.equiv 2 (Fin d → ℝ)) x) hx ((WithLp.equiv 2 (Fin d → ℝ)) y) hy
    simpa [toEuclidean_def] using h
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hL0.le,
    Real.coe_toNNReal _ hβ0.le, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ0.le,
    ← ENNReal.ofReal_mul hL0.le]
  exact ENNReal.ofReal_le_ofReal h1

/-- Margin upper bound `D₀ δ^α` for finite `α` and `0` for `α = ⊤` (`∞`). -/
noncomputable def marginBound (α : ℝ≥0∞) (D₀ δ : ℝ) : ℝ :=
  match α with
  | (a : ℝ≥0) => D₀ * δ ^ (a : ℝ)
  | ⊤ => 0

@[simp, grind =]
theorem marginBound_top (D₀ δ : ℝ) : marginBound ⊤ D₀ δ = 0 := by rfl

@[simp, grind =]
theorem marginBound_coe (a : ℝ≥0) (D₀ δ : ℝ) :
    marginBound (a : ℝ≥0∞) D₀ δ = D₀ * δ ^ (a : ℝ) := by rfl

/-- **Assumption 3 (Margin)**:
for `α ∈ [0, ∞]` (`ℝ≥0∞`), `P_X(0 < |f^{(1)}(X) - f^{(-1)}(X)| ≤ δ) ≤ D₀ δ^α` for `δ ∈ [0, δ₀]`. -/
def HasMargin {d : ℕ} (P_X : Measure (Fin d → ℝ)) (f : Bool → (Fin d → ℝ) → ℝ)
    (α : ℝ≥0∞) (δ₀ D₀ : ℝ) : Prop :=
  δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < D₀ ∧
    ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      P_X.real {x | 0 < |f true x - f false x| ∧ |f true x - f false x| ≤ δ} ≤
        marginBound α D₀ δ

/-- Definitional formula for `HasMargin`. -/
theorem hasMargin_def {d : ℕ} (P_X : Measure (Fin d → ℝ)) (f : Bool → (Fin d → ℝ) → ℝ)
    (α : ℝ≥0∞) (δ₀ D₀ : ℝ) :
    HasMargin P_X f α δ₀ D₀ ↔
      δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < D₀ ∧
        ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
          P_X.real {x | 0 < |f true x - f false x| ∧ |f true x - f false x| ≤ δ} ≤
            marginBound α D₀ δ := by rfl

/-- The admissible environment class `Env_α` (`\mathcal{P}_α`) satisfying bounded density,
`(β, L)`-Hölder smoothness, and Tsybakov margin `α`. -/
def envClass (d : ℕ) (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞) : Set (ContextualBandit d) :=
  {P | HasBoundedDensity P.covariateLaw cLow cHigh ∧
    IsHolderSmooth (meanReward P) β L ∧
    HasMargin P.covariateLaw (meanReward P) α δ₀ D₀}

/-- Definitional membership characterization for `envClass`. -/
@[simp, grind =]
theorem mem_envClass_iff {d : ℕ} {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞}
    {P : ContextualBandit d} :
    P ∈ envClass d β L cLow cHigh δ₀ D₀ α ↔
      HasBoundedDensity P.covariateLaw cLow cHigh ∧
        IsHolderSmooth (meanReward P) β L ∧
        HasMargin P.covariateLaw (meanReward P) α δ₀ D₀ := Iff.rfl

end Environment

/-! ### Supercritical margin reduction (`Proposition 1` part 1, `main.tex:372–380`) -/

section MarginReduction

/-- **Proposition 1** (`main.tex:372–380`, supercritical case):
whenever `P ∈ envClass ... α` with `α < ⊤` and `d / β < α.toReal`, there exists `δ₀' ∈ (0, 1)`
such that every `x ∈ supp(P_X)` satisfies either `f^{(1)}(x) = f^{(-1)}(x)` or
`|f^{(1)}(x) - f^{(-1)}(x)| > δ₀'`, and `P ∈ envClass ... δ₀' D₀ ⊤`. -/
theorem propo_alpha_gt {d : ℕ} (hd : 1 ≤ d) {β L cLow cHigh δ₀ D₀ : ℝ} {α : ℝ≥0∞}
    {P : ContextualBandit d} (hP : P ∈ envClass d β L cLow cHigh δ₀ D₀ α)
    (hα_top : α ≠ ⊤) (hα_gt : (d : ℝ) / β < α.toReal) :
    ∃ δ₀' ∈ Set.Ioo (0 : ℝ) 1,
      P ∈ envClass d β L cLow cHigh δ₀' D₀ ⊤ ∧
      ∀ x ∈ P.covariateLaw.support,
        meanReward P true x = meanReward P false x ∨
          δ₀' < |meanReward P true x - meanReward P false x| := by
  have hbdd := hP.1
  have hsm := hP.2.1
  have hmarg := hP.2.2
  rcases hbdd with ⟨hcLow, hcHigh, hball⟩
  rcases hsm with ⟨hβ0, hβ1, hL0, hhold⟩
  rcases hmarg with ⟨⟨hδ0_pos, hδ0_lt⟩, hD0, hm⟩
  lift α to ℝ≥0 using hα_top
  have hα_pos : 0 < (α : ℝ) := lt_trans (by positivity) hα_gt
  let C1 : ℝ := (4 * L * √(d : ℝ)) ^ (-(d : ℝ) / β)
  let C2 : ℝ := D₀ * (3 / 2 : ℝ) ^ (α : ℝ)
  have hC1_pos : 0 < C1 := by
    apply Real.rpow_pos_of_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    positivity
  have hC2_pos : 0 < C2 := by positivity
  let expDiff : ℝ := (α : ℝ) - (d : ℝ) / β
  have hexp_pos : 0 < expDiff := sub_pos.mpr hα_gt
  let threshold : ℝ := (cLow * C1 / (2 * C2)) ^ (1 / expDiff)
  have hthresh_pos : 0 < threshold := Real.rpow_pos_of_pos (by positivity) _
  let δ₀' : ℝ := min (δ₀ / 2) (min (threshold / 2) (2 * L * √(d : ℝ)))
  have hδ₀'_pos : 0 < δ₀' := by positivity
  have hδ₀'_lt : δ₀' < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hnone (x₀ : Fin d → ℝ) (hx₀ : x₀ ∈ P.covariateLaw.support) :
      ¬ (0 < |meanReward P true x₀ - meanReward P false x₀| ∧
        |meanReward P true x₀ - meanReward P false x₀| ≤ δ₀') := by
    rintro ⟨hgap_pos, hgap_le⟩
    set η : ℝ := |meanReward P true x₀ - meanReward P false x₀|
    have hx₀_cube : x₀ ∈ unitCube d := by
      have hsub : P.covariateLaw.support ⊆ unitCube d :=
        Measure.support_subset_of_isClosed (isClosed_unitCube d)
          (ae_iff.mpr P.support_covariateLaw)
      exact hsub hx₀
    let r : ℝ := (η / (4 * L * √(d : ℝ))) ^ (1 / β)
    have hr_pos : 0 < r := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      exact Real.rpow_pos_of_pos (by positivity) _
    have hr_le_one : r ≤ 1 := by
      have hη_le : η ≤ 2 * L * √(d : ℝ) :=
        hgap_le.trans (le_trans (min_le_right _ _) (min_le_right _ _))
      have hbase_le : η / (4 * L * √(d : ℝ)) ≤ 1 := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        rw [div_le_one (by positivity)]
        linarith
      exact Real.rpow_le_one (by positivity) hbase_le (by positivity)
    have hsub_ball : Metric.closedBall x₀ r ∩ unitCube d ⊆
        {x | 0 < |meanReward P true x - meanReward P false x| ∧
          |meanReward P true x - meanReward P false x| ≤ 3 / 2 * η} := by
      intro x ⟨hxB, hxC⟩
      have hdist_inf : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxB
      have hdist_euc : ‖toEuclidean x - toEuclidean x₀‖ ≤ √(d : ℝ) * r := by
        rw [← toEuclidean_sub]
        exact (euclideanNorm_le_sqrt_mul_norm _).trans
          (mul_le_mul_of_nonneg_left hdist_inf (Real.sqrt_nonneg _))
      have hdiff_k (k : Bool) : |meanReward P k x - meanReward P k x₀| ≤ η / 4 := by
        calc |meanReward P k x - meanReward P k x₀|
            ≤ L * ‖toEuclidean x - toEuclidean x₀‖ ^ β := hhold k x hxC x₀ hx₀_cube
          _ ≤ L * (√(d : ℝ) * r) ^ β :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hdist_euc hβ0.le) hL0.le
          _ = L * (√(d : ℝ)) ^ β * r ^ β := by
              rw [Real.mul_rpow (Real.sqrt_nonneg _) hr_pos.le]; ring
          _ = L * (√(d : ℝ)) ^ β * (η / (4 * L * √(d : ℝ))) := by
              dsimp only [r]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
          _ ≤ η / 4 := by
              have hsqd_ge : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
              have hpow_le : (√(d : ℝ)) ^ β ≤ √(d : ℝ) := by
                calc (√(d : ℝ)) ^ β ≤ (√(d : ℝ)) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hsqd_ge hβ1
                  _ = √(d : ℝ) := Real.rpow_one _
              have hmul : L * (√(d : ℝ)) ^ β * (η / (4 * L * √(d : ℝ))) ≤
                  L * √(d : ℝ) * (η / (4 * L * √(d : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hL0.le)
                  (by positivity)
              have hid : L * √(d : ℝ) * (η / (4 * L * √(d : ℝ))) = η / 4 := by
                have hd_pos : (0 : ℝ) < √(d : ℝ) := by positivity
                field_simp [hL0.ne', hd_pos.ne']
              linarith
      have htri : |(|meanReward P true x - meanReward P false x| -
          |meanReward P true x₀ - meanReward P false x₀|)| ≤ η / 2 := by
        have h1 := abs_abs_sub_abs_le_abs_sub
          (meanReward P true x - meanReward P false x)
          (meanReward P true x₀ - meanReward P false x₀)
        have h2 : |(meanReward P true x - meanReward P false x) -
            (meanReward P true x₀ - meanReward P false x₀)| ≤
            |meanReward P true x - meanReward P true x₀| +
              |meanReward P false x - meanReward P false x₀| := by
          rw [show (meanReward P true x - meanReward P false x) -
              (meanReward P true x₀ - meanReward P false x₀) =
              (meanReward P true x - meanReward P true x₀) -
                (meanReward P false x - meanReward P false x₀) by ring]
          exact abs_sub _ _
        linarith [hdiff_k true, hdiff_k false]
      have habs := abs_le.1 htri
      exact ⟨by linarith, by linarith⟩
    have hlow : cLow * r ^ d ≤
        P.covariateLaw.real {x | 0 < |meanReward P true x - meanReward P false x| ∧
          |meanReward P true x - meanReward P false x| ≤ 3 / 2 * η} := by
      have hbm : P.covariateLaw.real (Metric.closedBall x₀ r) =
          P.covariateLaw.real (Metric.closedBall x₀ r ∩ unitCube d) := by
        rw [measureReal_def, measureReal_def]
        congr 1
        refine MeasureTheory.measure_congr ?_
        have hmem : ∀ᵐ x ∂P.covariateLaw, x ∈ unitCube d := ae_iff.mpr P.support_covariateLaw
        filter_upwards [hmem] with x hx
        simp [Set.mem_inter_iff, hx]
      have hle : P.covariateLaw.real (Metric.closedBall x₀ r ∩ unitCube d) ≤
          P.covariateLaw.real {x | 0 < |meanReward P true x - meanReward P false x| ∧
            |meanReward P true x - meanReward P false x| ≤ 3 / 2 * η} := by
        refine measureReal_mono hsub_ball (measure_ne_top _ _)
      linarith [(hball x₀ hx₀ r ⟨hr_pos, hr_le_one⟩).1]
    have hupp : P.covariateLaw.real {x | 0 < |meanReward P true x - meanReward P false x| ∧
          |meanReward P true x - meanReward P false x| ≤ 3 / 2 * η} ≤
        C2 * η ^ (α : ℝ) := by
      have h32 : 3 / 2 * η ∈ Set.Icc (0 : ℝ) δ₀ := by
        refine ⟨by positivity, ?_⟩
        have hη_le : η ≤ δ₀ / 2 := hgap_le.trans (min_le_left _ _)
        linarith
      have hm' := hm (3 / 2 * η) h32
      rw [marginBound_coe, Real.mul_rpow (by norm_num) hgap_pos.le] at hm'
      simpa [C2, mul_assoc] using hm'
    have hrd_eq : r ^ d = C1 * η ^ ((d : ℝ) / β) := by
      dsimp only [r, C1]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        div_eq_mul_inv η, Real.mul_rpow hgap_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        mul_comm (η ^ _)]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hcontra_pow : cLow * C1 * η ^ ((d : ℝ) / β) ≤ C2 * η ^ (α : ℝ) := by
      nlinarith [hlow, hupp]
    have hη_lt_thresh : η < threshold := by
      have hle : η ≤ threshold / 2 :=
        hgap_le.trans (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hpow_strict : C2 * η ^ (α : ℝ) < cLow * C1 * η ^ ((d : ℝ) / β) := by
      have hdiv_lt : η ^ expDiff < cLow * C1 / C2 := by
        have hlt1 : η ^ expDiff < threshold ^ expDiff :=
          Real.rpow_lt_rpow hgap_pos.le hη_lt_thresh hexp_pos
        have hthresh_eq : threshold ^ expDiff = cLow * C1 / (2 * C2) := by
          dsimp only [threshold]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
        linarith [show cLow * C1 / (2 * C2) < cLow * C1 / C2 by
          have : 0 < cLow * C1 / (2 * C2) := by positivity
          linarith [show cLow * C1 / C2 = 2 * (cLow * C1 / (2 * C2)) by ring]]
      have hα_eq : η ^ (α : ℝ) = η ^ ((d : ℝ) / β) * η ^ expDiff := by
        rw [← Real.rpow_add hgap_pos]
        congr 1; dsimp only [expDiff]; ring
      have h1 : C2 * η ^ (α : ℝ) = η ^ ((d : ℝ) / β) * (C2 * η ^ expDiff) := by
        rw [hα_eq]; ring
      have h2 : cLow * C1 * η ^ ((d : ℝ) / β) = η ^ ((d : ℝ) / β) * (cLow * C1) := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left ((lt_div_iff₀' hC2_pos).mp hdiv_lt)
        (Real.rpow_pos_of_pos hgap_pos _)
    linarith
  refine ⟨δ₀', ⟨hδ₀'_pos, hδ₀'_lt⟩, ⟨⟨hcLow, hcHigh, hball⟩, ⟨hβ0, hβ1, hL0, hhold⟩,
      ⟨⟨hδ₀'_pos, hδ₀'_lt⟩, hD0, fun δ hδ ↦ ?_⟩⟩, fun x hx ↦ ?_⟩
  · rw [marginBound_top]
    have hzero : P.covariateLaw
        {x | 0 < |meanReward P true x - meanReward P false x| ∧
          |meanReward P true x - meanReward P false x| ≤ δ} = 0 := by
      have hdisj : {x | 0 < |meanReward P true x - meanReward P false x| ∧
            |meanReward P true x - meanReward P false x| ≤ δ} ⊆
          P.covariateLaw.supportᶜ := by
        intro x ⟨h1, h2⟩ hx
        exact hnone x hx ⟨h1, h2.trans hδ.2⟩
      exact measure_mono_null hdisj Measure.measure_compl_support
    rw [measureReal_def, hzero]; simp
  · by_cases heq : meanReward P true x = meanReward P false x
    · exact Or.inl heq
    · right
      by_contra hle
      push Not at hle
      exact hnone x hx ⟨abs_pos.mpr (sub_ne_zero.mpr heq), hle⟩

end MarginReduction

/-! ### Batch policies, regret, oracle rate, and regret inflation -/

section PolicyAndRegret

/-- Full-observation sample vector across `T` rounds: `(X_t, Y_t^{(1)}, Y_t^{(-1)})`. -/
abbrev SampleSpace (d T : ℕ) := Fin T → (Fin d → ℝ) × ℝ × ℝ

/-- Observed trajectory vector `(X_t, A_t, Y_t^{(A_t)})` across `T` rounds. -/
abbrev ObsVec (d T : ℕ) := Fin T → (Fin d → ℝ) × Bool × ℝ

/-- Auxiliary private randomization seed on `[0, 1]^{T + 1}`. -/
abbrev PolicySeed (T : ℕ) := Fin (T + 1) → ℝ

/-- Probability distribution on `PolicySeed T`: i.i.d. uniform on `[0, 1]`. -/
noncomputable def seedMeasure (T : ℕ) : Measure (PolicySeed T) :=
  Measure.pi fun _ ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

instance isProbabilityMeasure_seedMeasure (T : ℕ) : IsProbabilityMeasure (seedMeasure T) := by
  have hunif : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num
  rw [seedMeasure]
  infer_instance

/-- Masking observations strictly after index `k`. -/
@[expose] def maskObs {d T : ℕ} (k : ℕ) (v : ObsVec d T) : ObsVec d T :=
  fun ℓ ↦ if ℓ.val < k then v ℓ else (0, false, 0)

/-- Masking contexts strictly after time `t`. -/
@[expose] def maskCtx {d T : ℕ} (t : Fin T) (X : Fin T → Fin d → ℝ) : Fin T → Fin d → ℝ :=
  fun ℓ ↦ if ℓ ≤ t then X ℓ else 0

/-- An adaptive `M`-batch policy over horizon `T` in dimension `d`. -/
structure BatchedPolicy (d M T : ℕ) where
  /-- Adaptive next batch endpoint `t_{b+1}`, inspecting only `maskObs t_b obs`. -/
  nextEnd : Fin M → PolicySeed T → ObsVec d T → ℕ
  /-- Arm selection rule `π_t`, inspecting `maskCtx t X` and previous-batch rewards
  `maskObs t_b obs`. -/
  chooseArm : Fin T → PolicySeed T → (Fin T → Fin d → ℝ) → ObsVec d T → Bool
  /-- Measurability of `nextEnd`. -/
  measurable_nextEnd : ∀ b, Measurable fun p : PolicySeed T × ObsVec d T ↦ nextEnd b p.1 p.2
  /-- Measurability of `chooseArm`. -/
  measurable_chooseArm :
    ∀ t, Measurable fun p : PolicySeed T × (Fin T → Fin d → ℝ) × ObsVec d T ↦
      chooseArm t p.1 p.2.1 p.2.2

/-- A policy has a fixed grid if `nextEnd` ignores observations and random seed. -/
@[expose] def BatchedPolicy.IsFixedGrid {d M T : ℕ} (pol : BatchedPolicy d M T) : Prop :=
  ∀ b seed₁ seed₂ obs₁ obs₂, pol.nextEnd b seed₁ obs₁ = pol.nextEnd b seed₂ obs₂

/-- One batch transition step executing batch `b` (`0 ≤ b < M`). -/
@[expose] def batchStep {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (b : Fin M) (st : (Fin (M + 1) → ℕ) × ObsVec d T) :
    (Fin (M + 1) → ℕ) × ObsVec d T :=
  let prev := st.1 b.castSucc
  let rem := M - 1 - b.val
  let tNext :=
    if b.val + 1 = M then T
    else min (T - rem) (max (prev + 1) (pol.nextEnd b seed (maskObs prev st.2)))
  let grid' := Function.update st.1 b.succ tNext
  let X : Fin T → Fin d → ℝ := fun ℓ ↦ (ω ℓ).1
  let obs' : ObsVec d T := fun ℓ ↦
    if prev ≤ ℓ.val ∧ ℓ.val < tNext then
      let a := pol.chooseArm ℓ seed (maskCtx ℓ X) (maskObs prev st.2)
      let y := if a then (ω ℓ).2.1 else (ω ℓ).2.2
      ((ω ℓ).1, a, y)
    else st.2 ℓ
  (grid', obs')

/-- Execute an `M`-batch policy on private seed `seed` and full i.i.d. sample `ω`, returning
`(grid, obs)`. -/
@[expose] def runPolicy {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) : (Fin (M + 1) → ℕ) × ObsVec d T :=
  Fin.foldl M (fun st b ↦ batchStep pol seed ω b st) (fun _ ↦ 0, fun _ ↦ (0, false, 0))

/-- Measurability of `maskObs k`. -/
theorem measurable_maskObs {d T : ℕ} (k : ℕ) : Measurable (maskObs (d := d) (T := T) k) := by
  refine Measurable.of_eval fun ℓ ↦ ?_
  by_cases h : ℓ.val < k
  · simp only [maskObs, h, ↓reduceIte]; exact measurable_pi_apply ℓ
  · simp [maskObs, h]

/-- Measurability of `maskCtx t`. -/
theorem measurable_maskCtx {d T : ℕ} (t : Fin T) : Measurable (maskCtx (d := d) (T := T) t) := by
  refine Measurable.of_eval fun ℓ ↦ ?_
  by_cases h : ℓ ≤ t
  · simp only [maskCtx, h, ↓reduceIte]; exact measurable_pi_apply ℓ
  · simp [maskCtx, h]

/-- `runPolicy` is measurable as a function of `(seed, ω)`. -/
theorem measurable_runPolicy {d M T : ℕ} (pol : BatchedPolicy d M T) :
    Measurable fun p : PolicySeed T × SampleSpace d T ↦ runPolicy pol p.1 p.2 := by
  have hstep (b : Fin M) :
      Measurable fun q : (PolicySeed T × SampleSpace d T) × ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
        batchStep pol q.1.1 q.1.2 b q.2 := by
    have hprev : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
        ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ q.2.1 b.castSucc :=
      (measurable_pi_apply _).comp measurable_snd.fst
    have hmask : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
        ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ maskObs (q.2.1 b.castSucc) q.2.2 := by
      refine Measurable.of_eval fun ℓ ↦ ?_
      change Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
          if ℓ.val < q.2.1 b.castSucc then q.2.2 ℓ else (0, false, 0)
      exact Measurable.ite (measurableSet_lt measurable_const hprev)
        ((measurable_pi_apply ℓ).comp measurable_snd.snd) measurable_const
    have htNext : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
        ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
        if b.val + 1 = M then T
        else min (T - (M - 1 - b.val)) (max (q.2.1 b.castSucc + 1)
          (pol.nextEnd b q.1.1 (maskObs (q.2.1 b.castSucc) q.2.2))) := by
      by_cases hb : b.val + 1 = M
      · simp [hb]
      · simp only [hb, ↓reduceIte]
        have hnext : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
            ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
            pol.nextEnd b q.1.1 (maskObs (q.2.1 b.castSucc) q.2.2) :=
          (pol.measurable_nextEnd b).comp (measurable_fst.fst.prodMk hmask)
        exact measurable_const.min ((hprev.add measurable_const).max hnext)
    have hgrid' : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
        ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
        Function.update q.2.1 b.succ
          (if b.val + 1 = M then T else min (T - (M - 1 - b.val))
            (max (q.2.1 b.castSucc + 1)
              (pol.nextEnd b q.1.1 (maskObs (q.2.1 b.castSucc) q.2.2)))) := by
      refine Measurable.of_eval fun j ↦ ?_
      by_cases hj : j = b.succ
      · subst hj; simpa using htNext
      · simp only [Function.update_of_ne hj]
        exact (measurable_pi_apply j).comp measurable_snd.fst
    have hobs' : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
        ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ fun ℓ : Fin T ↦
        if q.2.1 b.castSucc ≤ ℓ.val ∧ ℓ.val < (if b.val + 1 = M then T else
          min (T - (M - 1 - b.val)) (max (q.2.1 b.castSucc + 1)
            (pol.nextEnd b q.1.1 (maskObs (q.2.1 b.castSucc) q.2.2)))) then
          let a := pol.chooseArm ℓ q.1.1 (maskCtx ℓ (fun s ↦ (q.1.2 s).1))
            (maskObs (q.2.1 b.castSucc) q.2.2)
          let y := if a then (q.1.2 ℓ).2.1 else (q.1.2 ℓ).2.2
          ((q.1.2 ℓ).1, a, y)
        else q.2.2 ℓ := by
      refine Measurable.of_eval fun ℓ ↦ ?_
      have hcond : MeasurableSet {q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) |
          q.2.1 b.castSucc ≤ ℓ.val ∧ ℓ.val < (if b.val + 1 = M then T else
          min (T - (M - 1 - b.val)) (max (q.2.1 b.castSucc + 1)
            (pol.nextEnd b q.1.1 (maskObs (q.2.1 b.castSucc) q.2.2))))} :=
        (measurableSet_le hprev measurable_const).inter (measurableSet_lt measurable_const htNext)
      have hX : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ maskCtx ℓ (fun s ↦ (q.1.2 s).1) :=
        (measurable_maskCtx ℓ).comp (Measurable.of_eval fun s ↦
          measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst.snd))
      have harm : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
          pol.chooseArm ℓ q.1.1 (maskCtx ℓ (fun s ↦ (q.1.2 s).1))
            (maskObs (q.2.1 b.castSucc) q.2.2) :=
        (pol.measurable_chooseArm ℓ).comp (measurable_fst.fst.prodMk (hX.prodMk hmask))
      have hy1 : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ (q.1.2 ℓ).2.1 :=
        measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply ℓ).comp measurable_fst.snd))
      have hy2 : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ (q.1.2 ℓ).2.2 :=
        measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply ℓ).comp measurable_fst.snd))
      have hxℓ : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦ (q.1.2 ℓ).1 :=
        measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_fst.snd)
      have hy : Measurable fun q : (PolicySeed T × SampleSpace d T) ×
          ((Fin (M + 1) → ℕ) × ObsVec d T) ↦
          if pol.chooseArm ℓ q.1.1 (maskCtx ℓ (fun s ↦ (q.1.2 s).1))
            (maskObs (q.2.1 b.castSucc) q.2.2) then (q.1.2 ℓ).2.1 else (q.1.2 ℓ).2.2 :=
        Measurable.ite (measurableSet_eq_fun harm measurable_const) hy1 hy2
      exact Measurable.ite hcond (hxℓ.prodMk (harm.prodMk hy))
        ((measurable_pi_apply ℓ).comp measurable_snd.snd)
    exact hgrid'.prodMk hobs'
  change Measurable fun p : PolicySeed T × SampleSpace d T ↦
    (Fin.foldl M (fun (st : (Fin (M + 1) → ℕ) × ObsVec d T) b ↦ batchStep pol p.1 p.2 b st)
      (fun _ ↦ 0, fun _ ↦ (0, false, 0)))
  suffices ∀ (k : ℕ) (hk : k ≤ M), Measurable fun p : PolicySeed T × SampleSpace d T ↦
      Fin.foldl k (fun st (b : Fin k) ↦ batchStep pol p.1 p.2 ⟨b.val, lt_of_lt_of_le b.isLt hk⟩ st)
        (fun _ ↦ 0, fun _ ↦ (0, false, 0)) from this M le_rfl
  intro k hk
  induction k with
  | zero => simp [Fin.foldl_zero]
  | succ k ih =>
    simp_rw [Fin.foldl_succ_last]
    exact (hstep ⟨k, hk⟩).comp (measurable_id.prodMk (ih (Nat.le_of_succ_le hk)))

/-- Expected cumulative regret `R_T(Γ, π; P)`. -/
noncomputable def expectedRegret {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) : ℝ :=
  ∫ p : PolicySeed T × SampleSpace d T,
    ∑ t : Fin T,
      (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
    ∂((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P))

/-- Definitional formula for `expectedRegret`. -/
theorem expectedRegret_def {d M T : ℕ} (P : ContextualBandit d) (pol : BatchedPolicy d M T) :
    expectedRegret P pol =
      ∫ p : PolicySeed T × SampleSpace d T,
        ∑ t : Fin T,
          (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
        ∂((seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)) := by rfl

/-- `expectedRegret P pol` is nonnegative and bounded above by `T`. -/
theorem expectedRegret_mem_Icc {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) :
    expectedRegret P pol ∈ Set.Icc (0 : ℝ) T := by
  let μ := (seedMeasure T).prod (Measure.pi fun _ : Fin T ↦ roundLaw P)
  have : IsProbabilityMeasure μ := inferInstance
  let g : PolicySeed T × SampleSpace d T → ℝ := fun p ↦
    ∑ t : Fin T,
      (optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1)
  have hg_meas : Measurable g := by
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hx : Measurable fun p : PolicySeed T × SampleSpace d T ↦ (p.2 t).1 :=
      measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd)
    have ha : Measurable fun p : PolicySeed T × SampleSpace d T ↦
        ((runPolicy pol p.1 p.2).2 t).2.1 :=
      measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
        (measurable_snd.comp (measurable_runPolicy pol))))
    have hm_eq : (fun p : PolicySeed T × SampleSpace d T ↦
          optReward P (p.2 t).1 - meanReward P ((runPolicy pol p.1 p.2).2 t).2.1 (p.2 t).1) =
        fun p ↦ optReward P (p.2 t).1 -
          (if ((runPolicy pol p.1 p.2).2 t).2.1 = true then
            meanReward P true (p.2 t).1 else meanReward P false (p.2 t).1) := by
      ext p; cases ((runPolicy pol p.1 p.2).2 t).2.1 <;> simp
    rw [hm_eq]
    refine (measurable_optReward P |>.comp hx).sub ?_
    refine Measurable.ite (measurableSet_eq_fun ha measurable_const) ?_ ?_
    · exact (measurable_meanReward P true).comp hx
    · exact (measurable_meanReward P false).comp hx
  have hg_bnd : ∀ p, g p ∈ Set.Icc (0 : ℝ) T := fun p ↦ by
    refine ⟨Finset.sum_nonneg fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).1, ?_⟩
    calc ∑ t : Fin T, _ ≤ ∑ _t : Fin T, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (optReward_sub_meanReward_mem_Icc P _ _).2
      _ = (T : ℝ) := by simp
  have hint : Integrable g μ := Integrable.of_mem_Icc 0 T hg_meas.aemeasurable
    (Filter.Eventually.of_forall hg_bnd)
  rw [expectedRegret_def]
  refine ⟨integral_nonneg fun p ↦ (hg_bnd p).1, ?_⟩
  calc ∫ p, g p ∂μ ≤ ∫ _p, (T : ℝ) ∂μ :=
        integral_mono hint (integrable_const (T : ℝ)) fun p ↦ (hg_bnd p).2
    _ = T := by simp

/-- Oracle minimax regret `R_T^\star(α)` over `Env_α`. -/
noncomputable def oracleRegret (d M T : ℕ) (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞) : ℝ :=
  sInf (Set.range fun pol : BatchedPolicy d M T ↦
    sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α))

/-- Definitional formula for `oracleRegret`. -/
theorem oracleRegret_def (d M T : ℕ) (β L cLow cHigh δ₀ D₀ : ℝ) (α : ℝ≥0∞) :
    oracleRegret d M T β L cLow cHigh δ₀ D₀ α =
      sInf (Set.range fun pol : BatchedPolicy d M T ↦
        sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α)) := by rfl

/-- Possible margin parameter set `K = [0, d/β] ∪ {∞}`. -/
noncomputable def marginKnowledgeSet (d : ℕ) (β : ℝ) : Set ℝ≥0∞ :=
  Set.Icc (0 : ℝ≥0∞) (ENNReal.ofReal ((d : ℝ) / β)) ∪ {⊤}

/-- Definitional formula for `marginKnowledgeSet`. -/
theorem marginKnowledgeSet_def (d : ℕ) (β : ℝ) :
    marginKnowledgeSet d β = Set.Icc (0 : ℝ≥0∞) (ENNReal.ofReal ((d : ℝ) / β)) ∪ {⊤} := by rfl

/-- `marginKnowledgeSet d β` is nonempty and compact. -/
theorem isCompact_marginKnowledgeSet (d : ℕ) (β : ℝ) :
    IsCompact (marginKnowledgeSet d β) := by
  rw [marginKnowledgeSet_def]
  exact isCompact_Icc.union isCompact_singleton

/-- `marginKnowledgeSet d β` is nonempty. -/
theorem nonempty_marginKnowledgeSet (d : ℕ) (β : ℝ) :
    (marginKnowledgeSet d β).Nonempty :=
  ⟨⊤, by simp [marginKnowledgeSet_def]⟩

/-- Regret inflation `RI(Γ, π)` relative to a knowledge set `K`. -/
noncomputable def regretInflation (d M T : ℕ) (β L cLow cHigh δ₀ D₀ : ℝ)
    (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T) : ℝ :=
  sSup ((fun α ↦
    sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) /
      oracleRegret d M T β L cLow cHigh δ₀ D₀ α) '' K)

/-- Definitional formula for `regretInflation`. -/
theorem regretInflation_def (d M T : ℕ) (β L cLow cHigh δ₀ D₀ : ℝ)
    (K : Set ℝ≥0∞) (pol : BatchedPolicy d M T) :
    regretInflation d M T β L cLow cHigh δ₀ D₀ K pol =
      sSup ((fun α ↦
        sSup ((fun P ↦ expectedRegret P pol) '' envClass d β L cLow cHigh δ₀ D₀ α) /
          oracleRegret d M T β L cLow cHigh δ₀ D₀ α) '' K) := by rfl

/-- Rate exponent `γ(α) = β (α + 1) / (2 β + d)` for finite `α`. -/
noncomputable def batchGamma (d : ℕ) (β : ℝ) (α : ℝ≥0∞) : ℝ :=
  β * (α.toReal + 1) / (2 * β + d)

/-- Definitional formula for `batchGamma`. -/
theorem batchGamma_def (d : ℕ) (β : ℝ) (α : ℝ≥0∞) :
    batchGamma d β α = β * (α.toReal + 1) / (2 * β + d) := by rfl

/-- Rational geometric exponent function `h_M(γ) = (1 - γ) / (1 - γ^M)`. -/
noncomputable def hFun (M : ℕ) (g : ℝ) : ℝ :=
  (1 - g) / (1 - g ^ M)

/-- Definitional formula for `hFun`. -/
theorem hFun_def (M : ℕ) (g : ℝ) : hFun M g = (1 - g) / (1 - g ^ M) := by rfl

/-- For `g ≠ 1`, `hFun M g` equals the reciprocal of the finite geometric sum
`(∑ k ∈ Finset.range M, g ^ k)⁻¹`. -/
theorem hFun_eq_inv_geomSum {M : ℕ} {g : ℝ} (hg : g ≠ 1) :
    hFun M g = (∑ k ∈ Finset.range M, g ^ k)⁻¹ := by
  rw [hFun_def]
  have hgeom : (∑ k ∈ Finset.range M, g ^ k) * (1 - g) = 1 - g ^ M := by
    simpa [mul_comm] using geom_sum_mul_neg g M
  have h1g : 1 - g ≠ 0 := sub_ne_zero.mpr hg.symm
  rcases eq_or_ne (1 - g ^ M) 0 with hden | hden
  · rw [hden, div_zero]
    rw [hden] at hgeom
    have hsum0 : ∑ k ∈ Finset.range M, g ^ k = 0 := (mul_eq_zero.mp hgeom).resolve_right h1g
    simp [hsum0]
  · rw [div_eq_inv_mul, ← hgeom, mul_inv, mul_assoc, inv_mul_cancel₀ h1g, mul_one]

/-- Oracle rate exponent `h_M(α)`, with `h_M(∞) = 0`. -/
noncomputable def oracleExponent (d M : ℕ) (β : ℝ) (α : ℝ≥0∞) : ℝ :=
  if α = ⊤ then 0 else hFun M (batchGamma d β α)

/-- Definitional formula for `oracleExponent`. -/
theorem oracleExponent_def (d M : ℕ) (β : ℝ) (α : ℝ≥0∞) :
    oracleExponent d M β α = if α = ⊤ then 0 else hFun M (batchGamma d β α) := by rfl

@[simp, grind =]
theorem oracleExponent_top (d M : ℕ) (β : ℝ) : oracleExponent d M β ⊤ = 0 := by
  simp [oracleExponent_def]

@[simp, grind =]
theorem oracleExponent_coe (d M : ℕ) (β : ℝ) (a : ℝ≥0) :
    oracleExponent d M β (a : ℝ≥0∞) = hFun M (batchGamma d β (a : ℝ≥0∞)) := by
  simp [oracleExponent_def]

end PolicyAndRegret

end Papers.arxiv_2511_03708
