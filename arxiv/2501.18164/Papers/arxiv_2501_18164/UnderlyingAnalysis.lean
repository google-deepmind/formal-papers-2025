module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v1), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18164.RetractionEstimator

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# RSGD Trajectory, One-Step Descent Lemma, and Underlying Convergence Analysis

Formalization of the RSGD update rule (Section 2, `main.tex:121`), the one-step descent lemma
(Appendix D, Lemma 2, `main.tex:592`), and the underlying convergence analysis (Section 3,
Lemma 1, `main.tex:127`, and Appendix D.1, `main.tex:630`) of Kanata Oowada and Hideaki Iiduka,
*Faster Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size*,
`arXiv:2501.18164v1`, proved under standard Lean axioms:

1. **RSGD sample history and trajectory**: `RSGDHistory`, `histWeight`, `rsgdIter`, `rsgdExpect`,
   `expectedGradNormSq`, `minExpectedGradNormSqFrom`, `minExpectedGradNormSq`, and discrete
   cumulative stochastic first-order oracle count `totalSFO`.
2. **One-step retraction-smooth descent (Lemma 2, `main.tex:592`)**:
   `rsgd_descent_lemma` and telescoping sum `sum_Ico_expectedGradNormSq_le`.
3. **Underlying convergence analysis (Lemma 1, `main.tex:127`)**:
   `rsgd_underlying_analysis_from_window`, `rsgd_underlying_analysis_from_full`, and
   `rsgd_underlying_analysis`.

## Main declarations

* `Papers.arxiv_2501_18164.RSGDHistory`,
  `Papers.arxiv_2501_18164.histWeight`,
  `Papers.arxiv_2501_18164.rsgdIter`,
  `Papers.arxiv_2501_18164.rsgdExpect`,
  `Papers.arxiv_2501_18164.expectedGradNormSq`,
  `Papers.arxiv_2501_18164.minExpectedGradNormSqFrom`,
  `Papers.arxiv_2501_18164.minExpectedGradNormSq`,
  `Papers.arxiv_2501_18164.totalSFO`
* `Papers.arxiv_2501_18164.rsgd_descent_lemma`,
  `Papers.arxiv_2501_18164.sum_Ico_expectedGradNormSq_le`
* `Papers.arxiv_2501_18164.rsgd_underlying_analysis_from_window`,
  `Papers.arxiv_2501_18164.rsgd_underlying_analysis_from_full`,
  `Papers.arxiv_2501_18164.rsgd_underlying_analysis`

## Source correspondence

* Section 2, `main.tex:121` & Section 4.3, `main.tex:327`: `rsgdIter`, `totalSFO`.
* Appendix D, Lemma 2 (`main.tex:592`): `rsgd_descent_lemma`.
* Section 3, Lemma 1 (`main.tex:127`) and Appendix D.1 (`main.tex:630`):
  `rsgd_underlying_analysis`, `rsgd_underlying_analysis_from_full`,
  `rsgd_underlying_analysis_from_window`.
-/

public section

open Bundle Finset Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2501_18164

section RSGDTrajectoryAndAnalysis

/-- Sample space of minibatch histories `(ξ_0, ..., ξ_{t-1})` over the first `t` steps of RSGD with
batch-size schedule `b : ℕ → ℕ`. -/
@[expose]
def RSGDHistory (N : ℕ) (b : ℕ → ℕ) : ℕ → Type
  | 0 => PUnit
  | t + 1 => RSGDHistory N b t × BatchSample N (b t)

/-- Finite-type instance on `RSGDHistory N b t`. -/
instance instFintypeRSGDHistory (N : ℕ) (b : ℕ → ℕ) : (t : ℕ) → Fintype (RSGDHistory N b t)
  | 0 => inferInstanceAs (Fintype PUnit)
  | t + 1 => @instFintypeProd _ _ (instFintypeRSGDHistory N b t) inferInstance

/-- Product probability weight of an RSGD sample history `h : RSGDHistory N b t` under
`P : PMF (Fin N)`. -/
def histWeight {N : ℕ} (P : PMF (Fin N)) (b : ℕ → ℕ) : (t : ℕ) → RSGDHistory N b t → ℝ
  | 0, _ => 1
  | t + 1, h => histWeight P b t h.1 * batchWeight P (b t) h.2

/-- Nonnegativity of `histWeight` under `P : PMF (Fin N)`. -/
theorem histWeight_nonneg {N : ℕ} (P : PMF (Fin N)) (b : ℕ → ℕ) :
    ∀ (t : ℕ) (h : RSGDHistory N b t), 0 ≤ histWeight P b t h
  | 0, _ => zero_le_one
  | t + 1, h => mul_nonneg (histWeight_nonneg P b t h.1) (batchWeight_nonneg P (b t) h.2)

/-- The history weights `histWeight P b t` sum to `1` over `RSGDHistory N b t`. -/
theorem sum_histWeight_eq_one {N : ℕ} (P : PMF (Fin N)) (b : ℕ → ℕ) :
    ∀ t : ℕ, ∑ h : RSGDHistory N b t, histWeight P b t h = 1
  | 0 => by
    unfold histWeight
    change ∑ _ : PUnit, (1 : ℝ) = 1
    simp
  | t + 1 => by
    conv_lhs =>
      change ∑ h : RSGDHistory N b t × BatchSample N (b t),
        histWeight P b t h.1 * batchWeight P (b t) h.2
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_batchWeight_eq_one P (b t), mul_one]
    exact sum_histWeight_eq_one P b t

/-- Discrete cumulative stochastic first-order oracle (SFO) complexity `∑ t ∈ range T, b t`
executed over `T` iterations of RSGD with batch-size schedule `b : ℕ → ℕ`. -/
def totalSFO (b : ℕ → ℕ) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, b t

/-- Definitional unfolding of `totalSFO`. -/
theorem totalSFO_def (b : ℕ → ℕ) (T : ℕ) :
    totalSFO b T = ∑ t ∈ Finset.range T, b t := by
  unfold totalSFO; rfl

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The RSGD trajectory `x_{t+1} = R_{x_t}(-η_t • grad f_{B_t}(x_t))` starting at `x₀ : M` with
learning-rate schedule `η : ℕ → ℝ` and batch-size schedule `b : ℕ → ℕ`. -/
def rsgdIter (R : (x : M) → TangentSpace I x → M) {N : ℕ} (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) : (t : ℕ) → RSGDHistory N b t → M
  | 0, _ => x₀
  | t + 1, h =>
    let xt := rsgdIter R f_comp x₀ η b t h.1
    R xt (-η t • minibatchGrad I f_comp xt h.2)

/-- Initial state of `rsgdIter` at `t = 0`. -/
@[simp]
theorem rsgdIter_zero (R : (x : M) → TangentSpace I x → M) {N : ℕ} (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (h : RSGDHistory N b 0) :
    rsgdIter I R f_comp x₀ η b 0 h = x₀ := by
  unfold rsgdIter; rfl

/-- Recursive step of `rsgdIter` at `t + 1`. -/
@[simp]
theorem rsgdIter_succ (R : (x : M) → TangentSpace I x → M) {N : ℕ} (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (h : RSGDHistory N b t)
    (ξ : BatchSample N (b t)) :
    rsgdIter I R f_comp x₀ η b (t + 1) (h, ξ) =
      R (rsgdIter I R f_comp x₀ η b t h)
        (-η t • minibatchGrad I f_comp (rsgdIter I R f_comp x₀ η b t h) ξ) := by
  exact (rsgdIter.eq_2 I R f_comp x₀ η b t (h, ξ)).trans rfl

/-- Total expectation `𝔼[φ(x_t)]` of a test function `φ : M → ℝ` along the RSGD trajectory at
iteration `t`. -/
def rsgdExpect {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (φ : M → ℝ) : ℝ :=
  ∑ h : RSGDHistory N b t, histWeight P b t h * φ (rsgdIter I R f_comp x₀ η b t h)

/-- Definitional unfolding of `rsgdExpect`. -/
theorem rsgdExpect_def {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (φ : M → ℝ) :
    rsgdExpect I P R f_comp x₀ η b t φ =
      ∑ h : RSGDHistory N b t, histWeight P b t h * φ (rsgdIter I R f_comp x₀ η b t h) := by
  unfold rsgdExpect; rfl

/-- At `t = 0`, the total expectation `rsgdExpect` evaluates `φ` at the initial point `x₀`. -/
@[simp]
theorem rsgdExpect_zero {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (φ : M → ℝ) :
    rsgdExpect I P R f_comp x₀ η b 0 φ = φ x₀ := by
  unfold rsgdExpect histWeight rsgdIter
  change ∑ _ : PUnit, (1 : ℝ) * φ x₀ = φ x₀
  simp

/-- Total expectation of a constant function under `P : PMF (Fin N)`. -/
@[simp]
theorem rsgdExpect_const {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f_comp : Fin N → M → ℝ) (x₀ : M)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (c : ℝ) :
    rsgdExpect I P R f_comp x₀ η b t (fun _ ↦ c) = c := by
  simp only [rsgdExpect, ← Finset.sum_mul, sum_histWeight_eq_one P, one_mul]

/-- Monotonicity of `rsgdExpect` in the test function `φ`. -/
theorem rsgdExpect_mono {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f_comp : Fin N → M → ℝ) (x₀ : M)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) {φ ψ : M → ℝ} (hφψ : ∀ x : M, φ x ≤ ψ x) :
    rsgdExpect I P R f_comp x₀ η b t φ ≤ rsgdExpect I P R f_comp x₀ η b t ψ :=
  Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (hφψ _) (histWeight_nonneg P b t h)

/-- If `f_star ≤ φ x` for all `x : M`, then `f_star ≤ rsgdExpect ... t φ`. -/
theorem le_rsgdExpect_of_forall_le {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f_comp : Fin N → M → ℝ) (x₀ : M)
    (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) {φ : M → ℝ} {f_star : ℝ}
    (hstar : ∀ x : M, f_star ≤ φ x) :
    f_star ≤ rsgdExpect I P R f_comp x₀ η b t φ := by
  rw [← rsgdExpect_const I P R f_comp x₀ η b t f_star]
  exact rsgdExpect_mono I P R f_comp x₀ η b t hstar

/-- Tower property of `rsgdExpect` at step `t + 1`: total expectation decomposes into expectation
over the history up to `t` of the conditional minibatch expectation at step `t`. -/
theorem rsgdExpect_succ {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (φ : M → ℝ) :
    rsgdExpect I P R f_comp x₀ η b (t + 1) φ =
      ∑ h : RSGDHistory N b t, histWeight P b t h *
        expectBatch P (b t) (fun ξ ↦
          let xt := rsgdIter I R f_comp x₀ η b t h
          φ (R xt (-η t • minibatchGrad I f_comp xt ξ))) := by
  unfold rsgdExpect
  conv_lhs =>
    change ∑ p : RSGDHistory N b t × BatchSample N (b t),
      (histWeight P b t p.1 * batchWeight P (b t) p.2) *
        φ (R (rsgdIter I R f_comp x₀ η b t p.1)
          (-η t • minibatchGrad I f_comp (rsgdIter I R f_comp x₀ η b t p.1) p.2))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [expectBatch_def, Finset.mul_sum, mul_assoc]

/-- Expected squared Riemannian gradient norm `𝔼[‖grad f(x_t)‖_{x_t}^2]` at iteration `t`. -/
def expectedGradNormSq {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) : ℝ :=
  rsgdExpect I P R f_comp x₀ η b t (fun x ↦ ‖mgradient I f x‖ ^ 2)

/-- Definitional unfolding of `expectedGradNormSq`. -/
theorem expectedGradNormSq_def {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) :
    expectedGradNormSq I P R f f_comp x₀ η b t =
      rsgdExpect I P R f_comp x₀ η b t (fun x ↦ ‖mgradient I f x‖ ^ 2) := by
  unfold expectedGradNormSq; rfl

/-- Nonnegativity of `expectedGradNormSq`. -/
theorem expectedGradNormSq_nonneg {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) :
    0 ≤ expectedGradNormSq I P R f f_comp x₀ η b t :=
  Finset.sum_nonneg fun h _ ↦ mul_nonneg (histWeight_nonneg P b t h) (sq_nonneg _)

/-- Windowed minimum expected squared gradient norm
`min_{t ∈ {T_w, ..., T - 1}} 𝔼[‖grad f(x_t)‖_{x_t}^2]` (and `0` when `¬ (T_w < T)`). -/
def minExpectedGradNormSqFrom {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ)
    (T_w T : ℕ) : ℝ :=
  if h : T_w < T then
    (Finset.Ico T_w T).inf' (Finset.nonempty_Ico.mpr h)
      (fun t ↦ expectedGradNormSq I P R f f_comp x₀ η b t)
  else 0

/-- Full-horizon minimum expected squared gradient norm
`‖G_T‖^2 = min_{t ∈ {0, ..., T - 1}} 𝔼[‖grad f(x_t)‖_{x_t}^2]`. -/
def minExpectedGradNormSq {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (T : ℕ) : ℝ :=
  minExpectedGradNormSqFrom I P R f f_comp x₀ η b 0 T

/-- Definitional unfolding of `minExpectedGradNormSq`. -/
theorem minExpectedGradNormSq_def {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (T : ℕ) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T =
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b 0 T := by
  unfold minExpectedGradNormSq; rfl

/-- One-step evaluation of `minExpectedGradNormSq`: for `T = 1`, it equals
`‖mgradient I f x₀‖ ^ 2`. -/
@[simp]
theorem minExpectedGradNormSq_one {N : ℕ} (P : PMF (Fin N)) (R : (x : M) → TangentSpace I x → M)
    (f : M → ℝ) (f_comp : Fin N → M → ℝ) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) :
    minExpectedGradNormSq I P R f f_comp x₀ η b 1 = ‖mgradient I f x₀‖ ^ 2 := by
  unfold minExpectedGradNormSq minExpectedGradNormSqFrom expectedGradNormSq
  simp only [Nat.zero_lt_one, ↓reduceDIte, show Finset.Ico 0 1 = {0} by decide,
    Finset.inf'_singleton, rsgdExpect_zero]

variable {I}

/-- Lower bound on `minExpectedGradNormSqFrom`: if `c ≤ expectedGradNormSq ... t` for all
`t ∈ [T_w, T)` (`T_w < T`), then `c ≤ minExpectedGradNormSqFrom ... T_w T`. -/
theorem le_minExpectedGradNormSqFrom {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) {T_w T : ℕ} {c : ℝ} (hT : T_w < T)
    (hc : ∀ t ∈ Finset.Ico T_w T, c ≤ expectedGradNormSq I P R f f_comp x₀ η b t) :
    c ≤ minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T := by
  unfold minExpectedGradNormSqFrom
  rw [dite_eq_left hT]
  exact Finset.le_inf' _ _ hc

/-- For every `t ∈ [T_w, T)`, the windowed minimum `minExpectedGradNormSqFrom` is at most
`expectedGradNormSq ... t`. -/
theorem minExpectedGradNormSqFrom_le {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) {T_w T t : ℕ} (ht : t ∈ Finset.Ico T_w T) :
    minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
      expectedGradNormSq I P R f f_comp x₀ η b t := by
  have hTw : T_w < T := (Finset.mem_Ico.mp ht).1.trans_lt (Finset.mem_Ico.mp ht).2
  unfold minExpectedGradNormSqFrom
  split_ifs
  exact Finset.inf'_le _ ht

/-- For `t < T`, the full-horizon minimum `minExpectedGradNormSq` is at most
`expectedGradNormSq ... t`. -/
theorem minExpectedGradNormSq_le {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) {T t : ℕ} (ht : t < T) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
      expectedGradNormSq I P R f f_comp x₀ η b t :=
  minExpectedGradNormSqFrom_le P R f f_comp x₀ η b (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩)

/-- For `T_w < T`, the full-horizon minimum over `{0, ..., T - 1}` is at most the windowed minimum
over `{T_w, ..., T - 1}`. -/
theorem minExpectedGradNormSq_le_minExpectedGradNormSqFrom {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) {T_w T : ℕ} (hTw : T_w < T) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T := by
  unfold minExpectedGradNormSqFrom
  split_ifs
  exact Finset.le_inf' (Finset.nonempty_Ico.mpr hTw)
    (fun t ↦ expectedGradNormSq I P R f f_comp x₀ η b t)
    (fun t ht ↦ minExpectedGradNormSq_le P R f f_comp x₀ η b (Finset.mem_Ico.mp ht).2)

/-- Nonnegativity of `minExpectedGradNormSqFrom` under `P : PMF (Fin N)`. -/
theorem minExpectedGradNormSqFrom_nonneg {N : ℕ} (P : PMF (Fin N))
    (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (T_w T : ℕ) :
    0 ≤ minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T := by
  unfold minExpectedGradNormSqFrom
  split_ifs with h
  · exact Finset.le_inf' (Finset.nonempty_Ico.mpr h) _ fun t _ ↦
      expectedGradNormSq_nonneg I P R f f_comp x₀ η b t
  · exact le_rfl

/-- **RSGD One-Step Descent Lemma**. Under retraction smoothness (`IsRetractionSmooth I R f L_r`)
and bounded variance (`IsBoundedVarianceEstimator I P f f_comp σ`), for `0 < b t`,
`𝔼[f(x_{t+1})] ≤ 𝔼[f(x_t)] + L_r * σ^2 * η_t^2 / (2 * b_t) -`
`η_t * (1 - L_r * η_t / 2) * 𝔼[‖grad f(x_t)‖^2]`. -/
theorem rsgd_descent_lemma {N : ℕ} {P : PMF (Fin N)} {R : (x : M) → TangentSpace I x → M}
    {f : M → ℝ} {f_comp : Fin N → M → ℝ} {L_r σ : ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) (t : ℕ) (hb : 0 < b t) :
    rsgdExpect I P R f_comp x₀ η b (t + 1) f ≤
      rsgdExpect I P R f_comp x₀ η b t f +
        L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
        η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
  have hcond : ∀ x : M,
      expectBatch P (b t) (fun ξ ↦ f (R x (-η t • minibatchGrad I f_comp x ξ))) ≤
        f x + L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
          η t * (1 - L_r * η t / 2) * ‖mgradient I f x‖ ^ 2 := by
    intro x
    have hpt : ∀ ξ : BatchSample N (b t),
        f (R x (-η t • minibatchGrad I f_comp x ξ)) ≤
          f x - η t * inner ℝ (mgradient I f x) (minibatchGrad I f_comp x ξ) +
            (L_r * (η t) ^ 2 / 2) * ‖minibatchGrad I f_comp x ξ‖ ^ 2 := by
      intro ξ
      have h1 := hsm.apply_le x ((-η t) • minibatchGrad I f_comp x ξ)
      rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at h1
      simpa only [neg_smul] using (by linarith :
        f (R x ((-η t) • minibatchGrad I f_comp x ξ)) ≤
          f x - η t * inner ℝ (mgradient I f x) (minibatchGrad I f_comp x ξ) +
            (L_r * (η t) ^ 2 / 2) * ‖minibatchGrad I f_comp x ξ‖ ^ 2)
    have hexp := expectBatch_mono P (b t) hpt
    rw [expectBatch_add, expectBatch_sub, expectBatch_const P (b t),
      expectBatch_const_mul, expectBatch_const_mul,
      expectBatch_inner_minibatchGrad hest hb x] at hexp
    have hvar := expectBatch_norm_minibatchGrad_sq_le hest hb x
    have hLr_nonneg : 0 ≤ L_r * (η t) ^ 2 / 2 := by
      have := hsm.pos
      positivity
    have hmul := mul_le_mul_of_nonneg_left hvar hLr_nonneg
    have hbt_pos : (0 : ℝ) < (b t : ℝ) := Nat.cast_pos.mpr hb
    have hring : f x - η t * ‖mgradient I f x‖ ^ 2 +
        (L_r * (η t) ^ 2 / 2) * (σ ^ 2 / (b t : ℝ) + ‖mgradient I f x‖ ^ 2) =
        f x + L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
          η t * (1 - L_r * η t / 2) * ‖mgradient I f x‖ ^ 2 := by
      field_simp [hbt_pos.ne']
      ring
    linarith
  rw [rsgdExpect_succ]
  calc ∑ h : RSGDHistory N b t, histWeight P b t h *
          expectBatch P (b t) (fun ξ ↦
            let xt := rsgdIter I R f_comp x₀ η b t h
            f (R xt (-η t • minibatchGrad I f_comp xt ξ)))
      ≤ ∑ h : RSGDHistory N b t, histWeight P b t h *
          (f (rsgdIter I R f_comp x₀ η b t h) +
            L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
            η t * (1 - L_r * η t / 2) *
              ‖mgradient I f (rsgdIter I R f_comp x₀ η b t h)‖ ^ 2) :=
        Finset.sum_le_sum fun h _ ↦
          mul_le_mul_of_nonneg_left (hcond (rsgdIter I R f_comp x₀ η b t h))
            (histWeight_nonneg P b t h)
    _ = rsgdExpect I P R f_comp x₀ η b t f +
          L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
        have hexpand : ∀ h : RSGDHistory N b t,
            histWeight P b t h *
              (f (rsgdIter I R f_comp x₀ η b t h) +
                L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) -
                η t * (1 - L_r * η t / 2) *
                  ‖mgradient I f (rsgdIter I R f_comp x₀ η b t h)‖ ^ 2) =
              histWeight P b t h * f (rsgdIter I R f_comp x₀ η b t h) +
                histWeight P b t h * (L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ))) -
                (η t * (1 - L_r * η t / 2)) *
                  (histWeight P b t h *
                    ‖mgradient I f (rsgdIter I R f_comp x₀ η b t h)‖ ^ 2) := fun _ ↦ by ring
        simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum, sum_histWeight_eq_one P b t, one_mul]
        rfl

/-- Telescoping multi-step sum of the RSGD one-step descent inequality over an interval
`[T_w, T)`. -/
theorem sum_Ico_expectedGradNormSq_le {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ} {L_r σ : ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ) {T_w T : ℕ} (hTw : T_w ≤ T)
    (hb : ∀ t ∈ Finset.Ico T_w T, 0 < b t) :
    (∑ t ∈ Finset.Ico T_w T,
        η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t) ≤
      (rsgdExpect I P R f_comp x₀ η b T_w f - rsgdExpect I P R f_comp x₀ η b T f) +
        (L_r * σ ^ 2 / 2) * ∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * (b t : ℝ)⁻¹ := by
  have hstep : ∀ t ∈ Finset.Ico T_w T,
      η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t ≤
        (rsgdExpect I P R f_comp x₀ η b t f - rsgdExpect I P R f_comp x₀ η b (t + 1) f) +
          (L_r * σ ^ 2 / 2) * ((η t) ^ 2 * (b t : ℝ)⁻¹) := by
    intro t ht
    have hdes := rsgd_descent_lemma hsm hest x₀ η b t (hb t ht)
    have hdiv : L_r * σ ^ 2 * (η t) ^ 2 / (2 * (b t : ℝ)) =
        (L_r * σ ^ 2 / 2) * ((η t) ^ 2 * (b t : ℝ)⁻¹) := by ring
    linarith
  have htele :
      (∑ t ∈ Finset.Ico T_w T,
          (rsgdExpect I P R f_comp x₀ η b t f - rsgdExpect I P R f_comp x₀ η b (t + 1) f)) =
        rsgdExpect I P R f_comp x₀ η b T_w f - rsgdExpect I P R f_comp x₀ η b T f := by
    have h := Finset.sum_Ico_sub (fun t ↦ -rsgdExpect I P R f_comp x₀ η b t f) hTw
    have hpt : ∀ t : ℕ,
        -rsgdExpect I P R f_comp x₀ η b (t + 1) f - -rsgdExpect I P R f_comp x₀ η b t f =
          rsgdExpect I P R f_comp x₀ η b t f - rsgdExpect I P R f_comp x₀ η b (t + 1) f :=
      fun _ ↦ by ring
    simp_rw [hpt] at h
    linarith
  calc (∑ t ∈ Finset.Ico T_w T,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t)
      ≤ ∑ t ∈ Finset.Ico T_w T,
          ((rsgdExpect I P R f_comp x₀ η b t f - rsgdExpect I P R f_comp x₀ η b (t + 1) f) +
            (L_r * σ ^ 2 / 2) * ((η t) ^ 2 * (b t : ℝ)⁻¹)) :=
        Finset.sum_le_sum hstep
    _ = (∑ t ∈ Finset.Ico T_w T,
            (rsgdExpect I P R f_comp x₀ η b t f - rsgdExpect I P R f_comp x₀ η b (t + 1) f)) +
          (L_r * σ ^ 2 / 2) * ∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * (b t : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (rsgdExpect I P R f_comp x₀ η b T_w f - rsgdExpect I P R f_comp x₀ η b T f) +
          (L_r * σ ^ 2 / 2) * ∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * (b t : ℝ)⁻¹ := by
        rw [htele]

/-- **Windowed Underlying Analysis of RSGD (from `T_w` on `[T_w, T)`)**. Under retraction smoothness
and bounded variance, if `f_star ≤ f x` for all `x`, `T_w < T`, `η_max < 2 / L_r`,
`0 ≤ η t ≤ η_max` and `0 < b t` on `[T_w, T)`, and `0 < ∑_{t=T_w}^{T-1} η_t`, then
`min_{t ∈ [T_w, T)} 𝔼[‖grad f(x_t)‖^2] ≤`
`(2 * (𝔼[f(x_{T_w})] - f_star) / (2 - L_r * η_max)) / ∑_{t=T_w}^{T-1} η_t +`
`(L_r * σ^2 / (2 - L_r * η_max)) * (∑_{t=T_w}^{T-1} η_t^2 b_t⁻¹) / ∑_{t=T_w}^{T-1} η_t`. -/
theorem rsgd_underlying_analysis_from_window {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max : ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ)
    {T_w T : ℕ} (hTw : T_w < T) (hη_max_lt : η_max < 2 / L_r)
    (hη_range : ∀ t ∈ Finset.Ico T_w T, 0 ≤ η t ∧ η t ≤ η_max)
    (hη_sum : 0 < ∑ t ∈ Finset.Ico T_w T, η t)
    (hb : ∀ t ∈ Finset.Ico T_w T, 0 < b t) :
    minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
      (2 * (rsgdExpect I P R f_comp x₀ η b T_w f - f_star) / (2 - L_r * η_max)) *
        (1 / ∑ t ∈ Finset.Ico T_w T, η t) +
      (L_r * σ ^ 2 / (2 - L_r * η_max)) *
        ((∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * (b t : ℝ)⁻¹) / ∑ t ∈ Finset.Ico T_w T, η t) := by
  have hLr_pos : 0 < L_r := hsm.pos
  have hdenom_pos : 0 < 2 - L_r * η_max := by
    have : L_r * η_max < 2 := (lt_div_iff₀' hLr_pos).mp hη_max_lt
    linarith
  have hfac_pos : 0 < 1 - L_r * η_max / 2 := by linarith
  have hlower :
      (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T *
          (∑ t ∈ Finset.Ico T_w T, η t) ≤
        ∑ t ∈ Finset.Ico T_w T,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hηt := hη_range t ht
    have h1 : 1 - L_r * η_max / 2 ≤ 1 - L_r * η t / 2 := by
      have : L_r * η t ≤ L_r * η_max := mul_le_mul_of_nonneg_left hηt.2 hLr_pos.le
      linarith
    have hmin := minExpectedGradNormSqFrom_le P R f f_comp x₀ η b ht
    have hmin_nn := minExpectedGradNormSqFrom_nonneg P R f f_comp x₀ η b T_w T
    have hprod :
        (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
          (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t :=
      mul_le_mul h1 hmin hmin_nn (hfac_pos.le.trans h1)
    calc (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T * η t
        ≤ (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t * η t :=
          mul_le_mul_of_nonneg_right hprod hηt.1
      _ = η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by ring
  have htele := sum_Ico_expectedGradNormSq_le hsm hest x₀ η b hTw.le hb
  have hT_star : f_star ≤ rsgdExpect I P R f_comp x₀ η b T f :=
    le_rsgdExpect_of_forall_le I P R f_comp x₀ η b T hstar
  have hcomb' :
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T *
          ((1 - L_r * η_max / 2) * ∑ t ∈ Finset.Ico T_w T, η t) ≤
        (rsgdExpect I P R f_comp x₀ η b T_w f - f_star) +
          (L_r * σ ^ 2 / 2) * ∑ t ∈ Finset.Ico T_w T, (η t) ^ 2 * (b t : ℝ)⁻¹ := by
    linarith
  have hdiv_pos : 0 < (1 - L_r * η_max / 2) * ∑ t ∈ Finset.Ico T_w T, η t :=
    mul_pos hfac_pos hη_sum
  refine (le_div_iff₀ hdiv_pos).mpr hcomb' |>.trans_eq ?_
  have h1 : 1 - L_r * η_max / 2 = (2 - L_r * η_max) / 2 := by ring
  rw [h1]
  field_simp [hdenom_pos.ne', hη_sum.ne']

/-- **Windowed Underlying Analysis of RSGD (from `x₀` over full horizon `[0, T)`)**. When
`0 ≤ η t ≤ η_max < 2 / L_r` and `0 < b t` hold for all `t < T`, the nonnegativity of the warm-up
gradient terms on `[0, T_w)` allows telescoping over the entire horizon `[0, T)` to bound
`minExpectedGradNormSqFrom ... T_w T` in terms of `f x₀ - f_star` and
`∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹`. -/
theorem rsgd_underlying_analysis_from_full {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max : ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ)
    {T_w T : ℕ} (hTw : T_w < T) (hη_max_lt : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hη_sum : 0 < ∑ t ∈ Finset.Ico T_w T, η t)
    (hb : ∀ t < T, 0 < b t) :
    minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
      (2 * (f x₀ - f_star) / (2 - L_r * η_max)) *
        (1 / ∑ t ∈ Finset.Ico T_w T, η t) +
      (L_r * σ ^ 2 / (2 - L_r * η_max)) *
        ((∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹) / ∑ t ∈ Finset.Ico T_w T, η t) := by
  have hLr_pos : 0 < L_r := hsm.pos
  have hdenom_pos : 0 < 2 - L_r * η_max := by
    have : L_r * η_max < 2 := (lt_div_iff₀' hLr_pos).mp hη_max_lt
    linarith
  have hfac_pos : 0 < 1 - L_r * η_max / 2 := by linarith
  have hterm_nn : ∀ t < T,
      0 ≤ η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
    intro t ht
    have hηt := hη_range t ht
    have h1 : 0 ≤ 1 - L_r * η t / 2 := by
      have : L_r * η t ≤ L_r * η_max := mul_le_mul_of_nonneg_left hηt.2 hLr_pos.le
      linarith
    exact mul_nonneg (mul_nonneg hηt.1 h1) (expectedGradNormSq_nonneg I P R f f_comp x₀ η b t)
  have hlower_Ico :
      (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T *
          (∑ t ∈ Finset.Ico T_w T, η t) ≤
        ∑ t ∈ Finset.Ico T_w T,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hηt := hη_range t (Finset.mem_Ico.mp ht).2
    have h1 : 1 - L_r * η_max / 2 ≤ 1 - L_r * η t / 2 := by
      have : L_r * η t ≤ L_r * η_max := mul_le_mul_of_nonneg_left hηt.2 hLr_pos.le
      linarith
    have hmin := minExpectedGradNormSqFrom_le P R f f_comp x₀ η b ht
    have hmin_nn := minExpectedGradNormSqFrom_nonneg P R f f_comp x₀ η b T_w T
    have hprod :
        (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T ≤
          (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t :=
      mul_le_mul h1 hmin hmin_nn (hfac_pos.le.trans h1)
    calc (1 - L_r * η_max / 2) * minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T * η t
        ≤ (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t * η t :=
          mul_le_mul_of_nonneg_right hprod hηt.1
      _ = η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by ring
  have hIco_le_range :
      (∑ t ∈ Finset.Ico T_w T,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t) ≤
        ∑ t ∈ Finset.range T,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t := by
    rw [← Finset.sum_range_add_sum_Ico _ hTw.le]
    have hwarm_nn :
        0 ≤ ∑ t ∈ Finset.range T_w,
          η t * (1 - L_r * η t / 2) * expectedGradNormSq I P R f f_comp x₀ η b t :=
      Finset.sum_nonneg fun t ht ↦ hterm_nn t ((Finset.mem_range.mp ht).trans hTw)
    linarith
  have htele := sum_Ico_expectedGradNormSq_le hsm hest x₀ η b (Nat.zero_le T)
    (fun t ht ↦ hb t (Finset.mem_Ico.mp ht).2)
  rw [Nat.Ico_zero_eq_range, rsgdExpect_zero] at htele
  have hT_star : f_star ≤ rsgdExpect I P R f_comp x₀ η b T f :=
    le_rsgdExpect_of_forall_le I P R f_comp x₀ η b T hstar
  have hcomb' :
      minExpectedGradNormSqFrom I P R f f_comp x₀ η b T_w T *
          ((1 - L_r * η_max / 2) * ∑ t ∈ Finset.Ico T_w T, η t) ≤
        (f x₀ - f_star) +
          (L_r * σ ^ 2 / 2) * ∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹ := by
    linarith
  have hdiv_pos : 0 < (1 - L_r * η_max / 2) * ∑ t ∈ Finset.Ico T_w T, η t :=
    mul_pos hfac_pos hη_sum
  refine (le_div_iff₀ hdiv_pos).mpr hcomb' |>.trans_eq ?_
  have h1 : 1 - L_r * η_max / 2 = (2 - L_r * η_max) / 2 := by ring
  rw [h1]
  field_simp [hdenom_pos.ne', hη_sum.ne']

/-- **Underlying Convergence Analysis of RSGD**. Under retraction smoothness
(`IsRetractionSmooth I R f L_r`) and bounded variance (`IsBoundedVarianceEstimator I P f f_comp σ`),
if `f_star ≤ f x` for all `x : M`, `0 < T`, `η_max < 2 / L_r`, `0 ≤ η t ≤ η_max` and `0 < b t` for
all `t < T`, and `0 < ∑_{t=0}^{T-1} η_t`, then
`min_{t ∈ {0, ..., T-1}} 𝔼[‖grad f(x_t)‖^2] ≤ (2 * (f x₀ - f_star) / (2 - L_r * η_max)) *`
`(1 / ∑_{t=0}^{T-1} η_t) + (L_r * σ^2 / (2 - L_r * η_max)) *`
`((∑_{t=0}^{T-1} η_t^2 * b_t⁻¹) / ∑_{t=0}^{T-1} η_t)`. -/
theorem rsgd_underlying_analysis {N : ℕ} {P : PMF (Fin N)}
    {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {f_comp : Fin N → M → ℝ}
    {L_r σ f_star η_max : ℝ}
    (hsm : IsRetractionSmooth I R f L_r)
    (hest : IsBoundedVarianceEstimator I P f f_comp σ)
    (hstar : ∀ x : M, f_star ≤ f x) (x₀ : M) (η : ℕ → ℝ) (b : ℕ → ℕ)
    {T : ℕ} (hT : 0 < T) (hη_max_lt : η_max < 2 / L_r)
    (hη_range : ∀ t < T, 0 ≤ η t ∧ η t ≤ η_max)
    (hη_sum : 0 < ∑ t ∈ Finset.range T, η t)
    (hb : ∀ t < T, 0 < b t) :
    minExpectedGradNormSq I P R f f_comp x₀ η b T ≤
      (2 * (f x₀ - f_star) / (2 - L_r * η_max)) *
        (1 / ∑ t ∈ Finset.range T, η t) +
      (L_r * σ ^ 2 / (2 - L_r * η_max)) *
        ((∑ t ∈ Finset.range T, (η t) ^ 2 * (b t : ℝ)⁻¹) / ∑ t ∈ Finset.range T, η t) := by
  have h := rsgd_underlying_analysis_from_full hsm hest hstar x₀ η b hT hη_max_lt hη_range
    (by rwa [Nat.Ico_zero_eq_range]) hb
  rwa [Nat.Ico_zero_eq_range] at h

end RSGDTrajectoryAndAnalysis

end Papers.arxiv_2501_18164
