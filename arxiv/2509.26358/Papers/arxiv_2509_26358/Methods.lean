module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang,
   "HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations",
   arXiv:2509.26358 (v2), https://arxiv.org/abs/2509.26358. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.HomotopyContinuation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_26358.LowDimBenchmarks

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# HANN Methods: Box Domains, Auxiliary Homotopies, and Global Continuation

This module formalizes under standard Lean axioms the box search domains, $\ell^1$ system
residual, auxiliary homotopy models, coordinate Jacobian criteria, Krantz–Parks global implicit
homotopy continuation, sign-discrepancy counterexample, and intended-domain joint non-vacuity
witness from Sections 2 and 3 of Ling-Zhe Zai, Lei-Lei Guo, and Zhi-Yong Zhang, *"HANN: Homotopy
auxiliary neural network for solving nonlinear algebraic equations"* (`arXiv:2509.26358v2`).

## Main declarations

* `boxDomain`, `isCompact_boxDomain`, `nonempty_boxDomain_iff`: hyperrectangle search domain and
  bridges to `absValueBox` and `trigKinematicsBox`.
* `systemResidual`, `systemResidual_nonneg`, `systemResidual_eq_zero_iff`,
  `norm_le_systemResidual`, `systemResidual_le_sqrt_mul_norm`: $\ell^1$ residual norm and
  equivalence with the Euclidean norm.
* `hannHomotopy`, `hannScale`, `forall_mem_Icc_hannScale_ne_zero_iff`, `hannPosHomotopy`,
  `hannPosHomotopy_eq_neg`, `hannPosHomotopy_singleEq_eq`, `hannPosHomotopy_absValue_eq`:
  auxiliary homotopy models and sign-convention characterization.
* `jacobianX`, `partialT`, `jacobianX_eq_euclidHomotopyJacX`, `partialT_eq_euclidHomotopyPartT`,
  `hannHomotopy_singular_at_crit`, `singleEqSys_hannHomotopy_counterexample_at_point_zero_one`:
  coordinate partial matrices and singularity witness for positive $\gamma$ in `hannHomotopy`.
* `exists_contDiffOn_homotopy_zero`, `exists_contDiffOn_hannHomotopy_zero`,
  `exists_contDiffOn_hannPosHomotopy_zero`, `exists_singleEq_hannHomotopy_th_im_witness`:
  global implicit homotopy continuation theorem and intended-domain joint non-vacuity witness.

## Source correspondence

* Section 2 (`HANN0723.tex`, lines 110–135): eq. `\label{aleq}` (`boxDomain`), eq.
  `\label{h-model}` (`hannHomotopy`, `hannScale`), and theorem `\label{th-im}`
  (`exists_contDiffOn_homotopy_zero`).
* Section 3 (`HANN0723.tex`, lines 203, 212, 220, 290–293): $\ell^1$ residual (`systemResidual`),
  eqs. `\label{exa-1-homo}` and `\label{example-2-homo}` (`hannPosHomotopy`), and parameter test
  $x_0 = -15$, $\gamma = 0.01$ (`singleEqSys_hannHomotopy_counterexample_at_point_zero_one`).

## Formalization Notes

In `arXiv:2509.26358v2`, Section 2 writes `\label{h-model}` (line 118) with $\gamma(t - 1)$,
whereas Section 3 (`\label{exa-1-homo}`, line 212; `\label{example-2-homo}`, lines 291–292) writes
$\gamma(1 - t)$ with $\gamma = 0.01 > 0$ (line 220). Under `\label{h-model}` with any
$\gamma > 0$, $t + \gamma(t - 1)$ vanishes at $t_* = \gamma / (1 + \gamma) \in (0, 1)$, making
`hannHomotopy` constant in $\mathbf{x}$ with $D_x H = 0$ and no zero when $F(\mathbf{x}_0) \ne 0$
(`hannHomotopy_singular_at_crit`, `singleEqSys_hannHomotopy_counterexample_at_point_zero_one`).
Replacing $\gamma(t - 1)$ by $\gamma(1 - t)$ (`hannPosHomotopy`), or taking $\gamma < 0$ in
`hannHomotopy`, ensures $t + \gamma(1 - t) > 0$ on $[0, 1]$.
-/

@[expose] public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2509_26358

/-! ### 1. Box Domain and $\ell^1$ System Residual -/

section BoxAndResidual

/-- Hyperrectangle search domain $\prod_{i=1}^n [\alpha_i, \beta_i]$ inside
`EuclideanSpace ℝ (Fin n)`. -/
def boxDomain {n : ℕ} (α β : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x.ofLp i ∈ Set.Icc (α i) (β i)}

/-- Unfolding identity for `boxDomain`. -/
lemma boxDomain_def {n : ℕ} (α β : Fin n → ℝ) :
    boxDomain α β = {x | ∀ i, x.ofLp i ∈ Set.Icc (α i) (β i)} := rfl

/-- Coordinatewise membership characterization for `boxDomain`. -/
@[simp, grind =]
lemma mem_boxDomain_iff {n : ℕ} (α β : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ boxDomain α β ↔ ∀ i, x.ofLp i ∈ Set.Icc (α i) (β i) := Iff.rfl

/-- Every closed box domain `boxDomain α β` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_boxDomain {n : ℕ} (α β : Fin n → ℝ) : IsCompact (boxDomain α β) := by
  have himg : (WithLp.toLp 2) '' (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (α i) (β i)) =
      boxDomain α β := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, mem_boxDomain_iff]
    exact ⟨fun ⟨v, hv, hveq⟩ i ↦ by rw [← hveq]; exact hv i, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- `boxDomain α β` is nonempty if and only if `α i ≤ β i` for every coordinate `i`. -/
theorem nonempty_boxDomain_iff {n : ℕ} (α β : Fin n → ℝ) :
    (boxDomain α β).Nonempty ↔ ∀ i, α i ≤ β i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨WithLp.toLp 2 α, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- `absValueBox` from `LowDimBenchmarks` coincides with `boxDomain` on `[-15, 15]^2`. -/
theorem absValueBox_eq_boxDomain :
    absValueBox = boxDomain (fun _ : Fin 2 ↦ -15) (fun _ : Fin 2 ↦ 15) := by
  ext p; exact mem_absValueBox_iff

/-- `trigKinematicsBox` from `LowDimBenchmarks` coincides with `boxDomain` on `[-5, 5]^2`. -/
theorem trigKinematicsBox_eq_boxDomain :
    trigKinematicsBox = boxDomain (fun _ : Fin 2 ↦ -5) (fun _ : Fin 2 ↦ 5) := by
  ext p; exact mem_trigKinematicsBox_iff

/-- The $\ell^1$ system residual $\sum_{i=1}^n |F_i(\mathbf{x})|$ used in Section 3 to evaluate
predicted equation accuracy. -/
noncomputable def systemResidual {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ∑ i : Fin n, |(F x).ofLp i|

/-- Unfolding identity for `systemResidual`. -/
lemma systemResidual_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : systemResidual F x = ∑ i : Fin n, |(F x).ofLp i| := rfl

/-- `systemResidual F x` is always nonnegative. -/
theorem systemResidual_nonneg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ systemResidual F x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `systemResidual F x` vanishes if and only if `F x = 0`. -/
@[simp, grind =]
theorem systemResidual_eq_zero_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    systemResidual F x = 0 ↔ F x = 0 := by
  rw [systemResidual_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, forall_const, abs_eq_zero]
  exact ⟨fun h ↦ PiLp.ext h, fun h i ↦ by rw [h]; rfl⟩

/-- Euclidean-to-$\ell^1$ norm bound: `‖F x‖ ≤ systemResidual F x`. -/
theorem norm_le_systemResidual {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ‖F x‖ ≤ systemResidual F x := by
  have hsq : ‖F x‖ ^ 2 ≤ (systemResidual F x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, systemResidual_def, sq]
    calc ∑ i : Fin n, (F x).ofLp i ^ 2 = ∑ i : Fin n, |(F x).ofLp i| * |(F x).ofLp i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs]
      _ ≤ ∑ i : Fin n, |(F x).ofLp i| * (∑ j : Fin n, |(F x).ofLp j|) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg ((F x).ofLp j)) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = (∑ i : Fin n, |(F x).ofLp i|) * (∑ j : Fin n, |(F x).ofLp j|) := by rw [← Finset.sum_mul]
  nlinarith [norm_nonneg (F x), systemResidual_nonneg F x]

/-- Cauchy–Schwarz $\ell^1$-to-Euclidean norm bound:
`systemResidual F x ≤ Real.sqrt n * ‖F x‖`. -/
theorem systemResidual_le_sqrt_mul_norm {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    systemResidual F x ≤ Real.sqrt n * ‖F x‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |(F x).ofLp i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs, Fintype.card_fin] at hcs
  rw [← systemResidual_def, ← EuclideanSpace.real_norm_sq_eq] at hcs
  have hsq : (systemResidual F x) ^ 2 ≤ (Real.sqrt n * ‖F x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; exact hcs
  nlinarith [mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg (F x)), systemResidual_nonneg F x]

private lemma continuousAt_finset_sum_real {X ι : Type*} [TopologicalSpace X] {x : X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, ContinuousAt (g i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, g i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Continuity at a point of `systemResidual F` whenever `F` is continuous at that point. -/
theorem continuousAt_systemResidual {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContinuousAt F x) : ContinuousAt (systemResidual F) x :=
  continuousAt_finset_sum_real Finset.univ fun i _ ↦
    continuous_abs.continuousAt.comp ((PiLp.continuous_apply 2 _ i).continuousAt.comp hF)

/-- Global continuity of `systemResidual F` whenever `F` is continuous. -/
theorem continuous_systemResidual {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : Continuous F) :
    Continuous (systemResidual F) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_systemResidual hF.continuousAt

end BoxAndResidual

/-! ### 2. Homotopy Model and Positive-Parameter Sign Analysis -/

section HomotopyModels

/-- Auxiliary homotopy model $H(\mathbf{x}, t) = t F(\mathbf{x}) + \gamma (t - 1)
(F(\mathbf{x}) - F(\mathbf{x}_0))$ for the nonlinear system $F(\mathbf{x}) = 0$. -/
def hannHomotopy {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  p.2 • F p.1 + (γ * (p.2 - 1)) • (F p.1 - F x₀)

/-- Unfolding identity for `hannHomotopy`. -/
lemma hannHomotopy_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    hannHomotopy F x₀ γ p = p.2 • F p.1 + (γ * (p.2 - 1)) • (F p.1 - F x₀) := rfl

/-- Evaluation of `hannHomotopy` on a pair `(x, t)`. -/
@[simp, grind =]
lemma hannHomotopy_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hannHomotopy F x₀ γ (x, t) = t • F x + (γ * (t - 1)) • (F x - F x₀) := rfl

/-- Boundary identity at $t = 0$: `hannHomotopy F x₀ γ (x, 0) = (-γ) • (F x - F x₀)`. -/
@[grind =]
theorem hannHomotopy_zero_right {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannHomotopy F x₀ γ (x, 0) = (-γ) • (F x - F x₀) := by simp [hannHomotopy]

/-- Boundary identity at $t = 1$: `hannHomotopy F x₀ γ (x, 1) = F x`. -/
@[grind =]
theorem hannHomotopy_one_right {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannHomotopy F x₀ γ (x, 1) = F x := by simp [hannHomotopy]

/-- Starting-point identity at $t = 0$: `hannHomotopy F x₀ γ (x₀, 0) = 0`. -/
@[grind =]
theorem hannHomotopy_init {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannHomotopy F x₀ γ (x₀, 0) = 0 := by simp [hannHomotopy]

/-- Target zero equivalence at $t = 1$: `hannHomotopy F x₀ γ (x, 1) = 0 ↔ F x = 0`. -/
theorem hannHomotopy_one_eq_zero_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannHomotopy F x₀ γ (x, 1) = 0 ↔ F x = 0 := by rw [hannHomotopy_one_right]

/-- Leading $F(\mathbf{x})$-coefficient $t + \gamma(t - 1)$ in `hannHomotopy`. -/
def hannScale (γ t : ℝ) : ℝ := t + γ * (t - 1)

/-- Unfolding identity for `hannScale`. -/
lemma hannScale_def (γ t : ℝ) : hannScale γ t = t + γ * (t - 1) := rfl

/-- Pointwise evaluation formula for `hannScale`. -/
@[simp, grind =]
lemma hannScale_apply (γ t : ℝ) : hannScale γ t = t + γ * (t - 1) := rfl

/-- Decomposition of `hannHomotopy` separating the $F(\mathbf{x})$ and $F(\mathbf{x}_0)$ terms. -/
theorem hannHomotopy_eq_hannScale {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ t : ℝ) :
    hannHomotopy F x₀ γ (x, t) = hannScale γ t • F x - (γ * (t - 1)) • F x₀ := by
  rw [hannHomotopy_apply, hannScale_apply, smul_sub, add_smul]; abel

/-- When $\gamma < 0$, `hannScale γ t` is strictly positive for every $t \in [0, 1]$. -/
theorem hannScale_pos_of_neg {γ t : ℝ} (hγ : γ < 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < hannScale γ t := by
  have h1 : hannScale γ t = t + (-γ) * (1 - t) := by simp [hannScale]; ring
  rw [h1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · linarith
  · linarith [mul_nonneg (show 0 ≤ -γ by linarith) (sub_nonneg.mpr ht.2)]

/-- Sign characterization: `hannScale γ t = t + γ * (t - 1)` never vanishes on `[0, 1]` if and
only if `γ < 0`. -/
theorem forall_mem_Icc_hannScale_ne_zero_iff (γ : ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, hannScale γ t ≠ 0) ↔ γ < 0 := by
  refine ⟨fun h ↦ ?_, fun hγ t ht ↦ (hannScale_pos_of_neg hγ ht).ne'⟩
  have hγ_ne : γ ≠ 0 := fun h0 ↦ h 0 ⟨le_rfl, zero_le_one⟩ (by simp [hannScale_apply, h0])
  rcases lt_or_gt_of_ne hγ_ne with hneg | hpos
  · exact hneg
  · exfalso
    have hden : 0 < 1 + γ := by linarith
    apply h (γ / (1 + γ)) ⟨div_nonneg hpos.le hden.le, (div_le_one hden).mpr (by linarith)⟩
    dsimp [hannScale]; field_simp [hden.ne']; ring

/-- Positive-$\gamma$ homotopy model $H^+(\mathbf{x}, t) = t F(\mathbf{x}) + \gamma (1 - t)
(F(\mathbf{x}) - F(\mathbf{x}_0))$ used in the Section 3 benchmark formulations. -/
def hannPosHomotopy {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  p.2 • F p.1 + (γ * (1 - p.2)) • (F p.1 - F x₀)

/-- Unfolding identity for `hannPosHomotopy`. -/
lemma hannPosHomotopy_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    hannPosHomotopy F x₀ γ p = p.2 • F p.1 + (γ * (1 - p.2)) • (F p.1 - F x₀) := rfl

/-- Evaluation of `hannPosHomotopy` on a pair `(x, t)`. -/
@[simp, grind =]
lemma hannPosHomotopy_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    hannPosHomotopy F x₀ γ (x, t) = t • F x + (γ * (1 - t)) • (F x - F x₀) := rfl

/-- Exact sign relation: `hannPosHomotopy F x₀ γ = hannHomotopy F x₀ (-γ)`. -/
theorem hannPosHomotopy_eq_neg {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannPosHomotopy F x₀ γ = hannHomotopy F x₀ (-γ) := by
  ext ⟨x, t⟩ i
  simp only [hannPosHomotopy_apply, hannHomotopy_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.sub_apply]; ring

/-- Boundary identity at $t = 0$ for `hannPosHomotopy`. -/
@[grind =]
theorem hannPosHomotopy_zero_right {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannPosHomotopy F x₀ γ (x, 0) = γ • (F x - F x₀) := by
  rw [hannPosHomotopy_eq_neg, hannHomotopy_zero_right, neg_neg]

/-- Boundary identity at $t = 1$ for `hannPosHomotopy`. -/
@[grind =]
theorem hannPosHomotopy_one_right {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannPosHomotopy F x₀ γ (x, 1) = F x := by rw [hannPosHomotopy_eq_neg, hannHomotopy_one_right]

/-- Starting-point identity at $t = 0$ for `hannPosHomotopy`. -/
@[grind =]
theorem hannPosHomotopy_init {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannPosHomotopy F x₀ γ (x₀, 0) = 0 := by rw [hannPosHomotopy_eq_neg, hannHomotopy_init]

/-- Target zero equivalence at $t = 1$ for `hannPosHomotopy`. -/
theorem hannPosHomotopy_one_eq_zero_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    hannPosHomotopy F x₀ γ (x, 1) = 0 ↔ F x = 0 := by rw [hannPosHomotopy_one_right]

/-- For $\gamma = 1$, `hannPosHomotopy F x₀ 1` coincides identically with
`NumericalAnalysis.NonlinearEquations.newtonHomotopy F x₀`. -/
theorem hannPosHomotopy_one_eq_newtonHomotopy {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    hannPosHomotopy F x₀ 1 = NumericalAnalysis.NonlinearEquations.newtonHomotopy F x₀ := by
  ext ⟨x, t⟩ i
  simp only [hannPosHomotopy_apply, NumericalAnalysis.NonlinearEquations.newtonHomotopy_apply,
    one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring

/-- For $\gamma > 0$ and $t \in [0, 1]$, `0 < t + γ * (1 - t)`. -/
theorem pos_add_mul_one_sub_of_pos {γ t : ℝ} (hγ : 0 < γ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < t + γ * (1 - t) := by
  have h := hannScale_pos_of_neg (γ := -γ) (by linarith) ht
  rw [hannScale_apply] at h; linarith

/-- Coordinate identity connecting `hannPosHomotopy singleEqSys` to `singleEqHomotopy`. -/
theorem hannPosHomotopy_singleEq_apply_zero (x₀ x : EuclideanSpace ℝ (Fin 1)) (γ t : ℝ) :
    (hannPosHomotopy singleEqSys x₀ γ (x, t)).ofLp 0 =
      singleEqHomotopy (x₀.ofLp 0) γ (x.ofLp 0) t := by
  simp only [hannPosHomotopy_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
    singleEqSys_apply_zero, singleEqF_apply, singleEqHomotopy_def]; ring

/-- Vector identity connecting `hannPosHomotopy singleEqSys` to `singleEqHomotopy`. -/
theorem hannPosHomotopy_singleEq_eq (x₀ x : EuclideanSpace ℝ (Fin 1)) (γ t : ℝ) :
    hannPosHomotopy singleEqSys x₀ γ (x, t) =
      EuclideanSpace.single 0 (singleEqHomotopy (x₀.ofLp 0) γ (x.ofLp 0) t) := by
  ext i; fin_cases i; simpa using hannPosHomotopy_singleEq_apply_zero x₀ x γ t

/-- Exact identity connecting `hannPosHomotopy absValueSys` to `absValueHomotopy`. -/
theorem hannPosHomotopy_absValue_eq (p₀ p : EuclideanSpace ℝ (Fin 2)) (γ t : ℝ) :
    hannPosHomotopy absValueSys p₀ γ (p, t) = absValueHomotopy p₀ γ p t := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, hannPosHomotopy_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply, absValueSys_apply_zero, absValueHomotopy_def]
    change t * (p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2) +
        γ * (1 - t) * (p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2 - (p₀.ofLp 0 ^ 2 - p₀.ofLp 1 ^ 2)) =
      t * (p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2) +
        γ * (1 - t) * (p.ofLp 0 ^ 2 - p.ofLp 1 ^ 2 - p₀.ofLp 0 ^ 2 + p₀.ofLp 1 ^ 2)
    ring
  · simp only [Fin.mk_one, hannPosHomotopy_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.sub_apply, absValueSys_apply_one, absValueHomotopy_def]
    change t * (1 - |p.ofLp 0 - p.ofLp 1|) +
        γ * (1 - t) * (1 - |p.ofLp 0 - p.ofLp 1| - (1 - |p₀.ofLp 0 - p₀.ofLp 1|)) =
      t * (1 - |p.ofLp 0 - p.ofLp 1|) +
        γ * (1 - t) * (|p₀.ofLp 0 - p₀.ofLp 1| - |p.ofLp 0 - p.ofLp 1|)
    ring

/-- $C^k$ regularity of `hannHomotopy F x₀ γ` on $U \times \mathbb{R}$ when `F` is $C^k$ on $U$. -/
theorem contDiffOn_hannHomotopy {n : ℕ} {k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hF : ContDiffOn ℝ k F U) :
    ContDiffOn ℝ k (hannHomotopy F x₀ γ) (U ×ˢ (Set.univ : Set ℝ)) := by
  have hF1 : ContDiffOn ℝ k (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F p.1) (U ×ˢ Set.univ) :=
    hF.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  exact (contDiff_snd.contDiffOn.smul hF1).add
    ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).contDiffOn.smul
      (hF1.sub contDiffOn_const))

/-- $C^k$ regularity of `hannPosHomotopy F x₀ γ` on $U \times \mathbb{R}$ when `F` is $C^k$ on
$U$. -/
theorem contDiffOn_hannPosHomotopy {n : ℕ} {k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hF : ContDiffOn ℝ k F U) :
    ContDiffOn ℝ k (hannPosHomotopy F x₀ γ) (U ×ˢ (Set.univ : Set ℝ)) := by
  rw [hannPosHomotopy_eq_neg]; exact contDiffOn_hannHomotopy x₀ (-γ) hF

end HomotopyModels

/-! ### 3. Partial Derivative Matrices, Discrepancy Witness, and Continuation Theorem -/

section JacobianAndContinuation

/-- State $n \times n$ Jacobian matrix $\left(\frac{\partial H_i}{\partial x_j}\right)_{i,j}$
defined by coordinatewise scalar derivatives along the standard basis vectors. -/
noncomputable def jacobianX {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s : ℝ ↦ (H (x + s • EuclideanSpace.single j 1, t)).ofLp i) 0

/-- Unfolding identity for `jacobianX`. -/
lemma jacobianX_def {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    jacobianX H x t = Matrix.of fun i j ↦
      deriv (fun s : ℝ ↦ (H (x + s • EuclideanSpace.single j 1, t)).ofLp i) 0 := rfl

/-- Entrywise evaluation formula for `jacobianX`. -/
@[simp, grind =]
lemma jacobianX_apply {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i j : Fin n) :
    jacobianX H x t i j =
      deriv (fun s : ℝ ↦ (H (x + s • EuclideanSpace.single j 1, t)).ofLp i) 0 := rfl

/-- Parameter partial derivative vector $\left(\frac{\partial H_i}{\partial t}\right)_{i}$. -/
noncomputable def partialT {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ deriv (fun s : ℝ ↦ (H (x, s)).ofLp i) t

/-- Unfolding identity for `partialT`. -/
lemma partialT_def {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    partialT H x t = fun i ↦ deriv (fun s : ℝ ↦ (H (x, s)).ofLp i) t := rfl

/-- Entrywise evaluation formula for `partialT`. -/
@[simp, grind =]
lemma partialT_apply {n : ℕ} (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    partialT H x t i = deriv (fun s : ℝ ↦ (H (x, s)).ofLp i) t := rfl

/-- Coordinate partial Jacobian `jacobianX H x t` equals `euclidHomotopyJacX H x t` at every
point where `H` is Fréchet differentiable. -/
theorem jacobianX_eq_euclidHomotopyJacX {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hH : DifferentiableAt ℝ H (x, t)) :
    jacobianX H x t = NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX H x t := by
  ext i j
  rw [jacobianX_apply, NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX_apply]
  have hg : HasFDerivAt (fun z ↦ (H (z, t)).ofLp i) ((EuclideanSpace.proj i).comp
      (NumericalAnalysis.NonlinearEquations.homotopyPartialX H x t)) x := by
    change HasFDerivAt ((EuclideanSpace.proj i) ∘ fun z ↦ H (z, t)) _ x
    exact (EuclideanSpace.proj i).hasFDerivAt.comp x
      (NumericalAnalysis.NonlinearEquations.hasFDerivAt_homotopyPartialX hH)
  have hg0 : HasFDerivAt (fun z ↦ (H (z, t)).ofLp i) ((EuclideanSpace.proj i).comp
      (NumericalAnalysis.NonlinearEquations.homotopyPartialX H x t))
      (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hg
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add x
  exact (hg0.comp_hasDerivAt 0 hγ).deriv

/-- Parameter partial vector `partialT H x t` equals `euclidHomotopyPartT H x t` at every point
where `H` is Fréchet differentiable. -/
theorem partialT_eq_euclidHomotopyPartT {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hH : DifferentiableAt ℝ H (x, t)) :
    partialT H x t = NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT H x t := by
  funext i
  rw [partialT_apply, NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT_eq_deriv_coord hH]

/-- **Sign-convention singularity theorem**: for every $n$, $F$, $\mathbf{x}_0$, and $\gamma > 0$,
at $t_* = \gamma / (1 + \gamma) \in (0, 1)$, `hannHomotopy F x₀ γ (x, t_*)` collapses to
$t_* F(\mathbf{x}_0)$ independent of $\mathbf{x}$, so `jacobianX` vanishes identically (failing
nonsingularity for $0 < n$) and $H(\mathbf{x}, t_*) \ne 0$ whenever $F(\mathbf{x}_0) \ne 0$. -/
theorem hannHomotopy_singular_at_crit {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    let tCrit : ℝ := γ / (1 + γ)
    tCrit ∈ Set.Ioo (0 : ℝ) 1 ∧ tCrit ∈ Set.Icc (0 : ℝ) 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin n), hannHomotopy F x₀ γ (x, tCrit) = tCrit • F x₀) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), jacobianX (hannHomotopy F x₀ γ) x tCrit = 0) ∧
    (0 < n → ∀ x : EuclideanSpace ℝ (Fin n),
      ¬ IsUnit (jacobianX (hannHomotopy F x₀ γ) x tCrit).det) ∧
    (F x₀ ≠ 0 → ∀ x : EuclideanSpace ℝ (Fin n), hannHomotopy F x₀ γ (x, tCrit) ≠ 0) := by
  intro tCrit
  have hden : 0 < 1 + γ := by linarith
  have ht_oo : tCrit ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hγ hden, (div_lt_one hden).mpr (by linarith)⟩
  have hscale0 : hannScale γ tCrit = 0 := by
    dsimp [tCrit, hannScale]; field_simp [hden.ne']; ring
  have hcoeff : -(γ * (tCrit - 1)) = tCrit := by dsimp [tCrit]; field_simp [hden.ne']; ring
  have hconst : ∀ x : EuclideanSpace ℝ (Fin n),
      hannHomotopy F x₀ γ (x, tCrit) = tCrit • F x₀ := fun x ↦ by
    rw [hannHomotopy_eq_hannScale, hscale0, zero_smul, zero_sub, ← neg_smul, hcoeff]
  have hjac : ∀ x : EuclideanSpace ℝ (Fin n),
      jacobianX (hannHomotopy F x₀ γ) x tCrit = 0 := fun x ↦ by
    ext i j; rw [jacobianX_apply]
    have hfun : (fun s : ℝ ↦ (hannHomotopy F x₀ γ (x + s • EuclideanSpace.single j 1, tCrit)).ofLp
        i) = fun _ : ℝ ↦ (tCrit • F x₀).ofLp i := funext fun _ ↦ congrArg (·.ofLp i) (hconst _)
    rw [hfun, deriv_const]; rfl
  refine ⟨ht_oo, Set.Ioo_subset_Icc_self ht_oo, hconst, hjac, fun hn x hunit ↦ ?_,
    fun hFx₀ x hx ↦ ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hjac x, Matrix.det_zero] at hunit; exact not_isUnit_zero hunit
  · rw [hconst x, smul_eq_zero] at hx; exact hx.elim ht_oo.1.ne' hFx₀

/-- On the Section 3.1 benchmark function `singleEqF`, `x₀ = -15` satisfies
`0 < singleEqF (-15)` and `singleEqF (-15) ≠ 0`. -/
theorem singleEqF_neg_fifteen_pos : 0 < singleEqF (-15) ∧ singleEqF (-15) ≠ 0 := by
  have hsin_gt : 0 < Real.sin 15 := by
    have hper : Real.sin (15 - 4 * Real.pi) = Real.sin 15 := by
      rw [show (15 - 4 * Real.pi : ℝ) = 15 + ((-2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
      exact Real.sin_add_int_mul_two_pi 15 (-2)
    rw [← hper]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_lt_d4]) (by linarith [Real.pi_gt_d4])
  have hpos : 0 < singleEqF (-15) := by
    rw [singleEqF_apply, show (-15 : ℝ) = -(15 : ℝ) by norm_num, Real.sin_neg]; linarith
  exact ⟨hpos, hpos.ne'⟩

/-- Concrete Section 3.1 counterexample (`x₀ = -15 ∈ singleEqDomain`, `γ = 0.01`): under
`hannHomotopy`, at $t = 1 / 101 \in (0, 1)$, the Jacobian vanishes identically and the homotopy
equation has no solution anywhere in $\mathbb{R}$. -/
theorem singleEqSys_hannHomotopy_counterexample_at_point_zero_one :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-15)
    let γ : ℝ := 1 / 100
    let tCrit : ℝ := 1 / 101
    x₀.ofLp 0 ∈ singleEqDomain ∧ tCrit ∈ Set.Ioo (0 : ℝ) 1 ∧ singleEqSys x₀ ≠ 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), jacobianX (hannHomotopy singleEqSys x₀ γ) x tCrit = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      ¬ IsUnit (jacobianX (hannHomotopy singleEqSys x₀ γ) x tCrit).det) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), hannHomotopy singleEqSys x₀ γ (x, tCrit) ≠ 0) := by
  intro x₀ γ tCrit
  have hx₀_0 : x₀.ofLp 0 = -15 := by simp [x₀]
  have hx₀_dom : x₀.ofLp 0 ∈ singleEqDomain := by rw [mem_singleEqDomain_iff, hx₀_0]; norm_num
  have hFx₀ : singleEqSys x₀ ≠ 0 := by
    rw [ne_eq, singleEqSys_eq_zero_iff, hx₀_0]; exact singleEqF_neg_fifteen_pos.2
  have hcrit := hannHomotopy_singular_at_crit singleEqSys x₀ (by norm_num : (0 : ℝ) < 1 / 100)
  rw [show (1 / 100 : ℝ) / (1 + 1 / 100) = 1 / 101 by norm_num] at hcrit
  exact ⟨hx₀_dom, hcrit.1, hFx₀, hcrit.2.2.2.1, hcrit.2.2.2.2.1 Nat.zero_lt_one,
    hcrit.2.2.2.2.2 hFx₀⟩

/-- **Global Implicit Homotopy Continuation Theorem**: if `U` and `W` are open with
`U ×ˢ Set.Icc 0 1 ⊆ W`, `H` is `C¹` on `W`, `H (x₀, 0) = 0`, `{x | ‖x - x₀‖ < d} ⊆ U` (`0 < d`),
and on `U × [0, 1]` the coordinate Jacobian `jacobianX H x t` is invertible with
`‖(jacobianX H x t)⁻¹ *ᵥ partialT H x t‖ < d`, then there exists a `C¹` solution path
`x : [0, 1] → U` satisfying `x 0 = x₀`, `H (x t, t) = 0`, and `H (x 1, 1) = 0` (in Lean with
standard axioms). -/
theorem exists_contDiffOn_homotopy_zero {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ Set.Icc 0 1 ⊆ W)
    (hH : ContDiffOn ℝ 1 H W) (hx₀ : x₀ ∈ U) (hH0 : H (x₀, 0) = 0)
    (hd : 0 < d) (hball : {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ < d} ⊆ U)
    (hdet : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX H x t).det)
    (hvel : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ‖WithLp.toLp 2 ((jacobianX H x t)⁻¹ *ᵥ partialT H x t)‖ < d) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ H (x t, t) = 0) ∧ H (x 1, 1) = 0 := by
  have hball' : Metric.ball x₀ d ⊆ U := fun x hx ↦
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hdiff : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ H (x, t) :=
    fun x hx t ht ↦ (hH.contDiffAt (hW.mem_nhds (hUW ⟨hx, ht⟩))).differentiableAt one_ne_zero
  have hdet' : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX H x t).det :=
    fun x hx t ht ↦ by
      rw [← jacobianX_eq_euclidHomotopyJacX (hdiff x hx t ht)]; exact hdet x hx t ht
  have hvel' : ∀ x ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 ((NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX H x t)⁻¹ *ᵥ
        NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT H x t)‖ < d :=
    fun x hx t ht ↦ by
      rw [← jacobianX_eq_euclidHomotopyJacX (hdiff x hx t ht),
        ← partialT_eq_euclidHomotopyPartT (hdiff x hx t ht)]
      exact hvel x hx t ht
  obtain ⟨x, hx_cd, hx0, hx_ball, hx1, _⟩ :=
    NumericalAnalysis.NonlinearEquations.exists_contDiffOn_homotopy_zero_euclidean
      hU hW hUW hH hx₀ hH0 hd hball' hdet' hvel'
  exact ⟨x, hx_cd, hx0, fun t ht ↦ ⟨hball' (hx_ball t ht).1, (hx_ball t ht).2⟩, hx1⟩

/-- Specialization of `exists_contDiffOn_homotopy_zero` to `hannHomotopy F x₀ γ`, eliminating the
initial-condition binder via `hannHomotopy_init` and concluding `F (x 1) = 0`. -/
theorem exists_contDiffOn_hannHomotopy_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {γ d : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx₀ : x₀ ∈ U)
    (hd : 0 < d) (hball : {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ < d} ⊆ U)
    (hdet : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX (hannHomotopy F x₀ γ) x t).det)
    (hvel : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ‖WithLp.toLp 2 ((jacobianX (hannHomotopy F x₀ γ) x t)⁻¹ *ᵥ
        partialT (hannHomotopy F x₀ γ) x t)‖ < d) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ hannHomotopy F x₀ γ (x t, t) = 0) ∧
      F (x 1) = hannHomotopy F x₀ γ (x 1, 1) ∧ F (x 1) = 0 := by
  obtain ⟨x, hx_cd, hx0, hx_path, hx1⟩ :=
    exists_contDiffOn_homotopy_zero hU (hU.prod isOpen_univ)
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) (contDiffOn_hannHomotopy x₀ γ hF) hx₀
      (hannHomotopy_init F x₀ γ) hd hball hdet hvel
  exact ⟨x, hx_cd, hx0, hx_path, (hannHomotopy_one_right F x₀ (x 1) γ).symm,
    (hannHomotopy_one_eq_zero_iff F x₀ (x 1) γ).mp hx1⟩

/-- Specialization of `exists_contDiffOn_homotopy_zero` to `hannPosHomotopy F x₀ γ`, concluding
`F (x 1) = hannPosHomotopy F x₀ γ (x 1, 1) ∧ F (x 1) = 0`. -/
theorem exists_contDiffOn_hannPosHomotopy_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {γ d : ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (hx₀ : x₀ ∈ U)
    (hd : 0 < d) (hball : {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ < d} ⊆ U)
    (hdet : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX (hannPosHomotopy F x₀ γ) x t).det)
    (hvel : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ‖WithLp.toLp 2 ((jacobianX (hannPosHomotopy F x₀ γ) x t)⁻¹ *ᵥ
        partialT (hannPosHomotopy F x₀ γ) x t)‖ < d) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧ x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ hannPosHomotopy F x₀ γ (x t, t) = 0) ∧
      F (x 1) = hannPosHomotopy F x₀ γ (x 1, 1) ∧ F (x 1) = 0 := by
  rw [hannPosHomotopy_eq_neg] at hdet hvel ⊢
  exact exists_contDiffOn_hannHomotopy_zero hU hF hx₀ hd hball hdet hvel

private lemma singleEqSys_eq_smul (x : EuclideanSpace ℝ (Fin 1)) :
    singleEqSys x = singleEqF (x.ofLp 0) • EuclideanSpace.single (0 : Fin 1) 1 := by
  ext i; fin_cases i; simp [Fin.zero_eta, singleEqSys_apply_zero]

private lemma contDiffOn_singleEqSys :
    ContDiffOn ℝ 1 singleEqSys {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ singleEqDomain} := by
  have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp (PiLp.contDiff_ofLp (p := 2))
  have hinv : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / x.ofLp 0)
      {x | x.ofLp 0 ∈ singleEqDomain} :=
    contDiffOn_const.div hproj.contDiffOn fun _ hx ↦ ne_zero_of_mem_singleEqDomain hx
  have hsin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x.ofLp 0)) :=
    (Real.contDiff_sin.of_le le_top).comp hproj
  have hF_cd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ singleEqF (x.ofLp 0))
      {x | x.ofLp 0 ∈ singleEqDomain} :=
    ((hinv.sub hsin.contDiffOn).add contDiffOn_const).congr fun x _ ↦
      singleEqF_apply (x.ofLp 0)
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ContDiffOn ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 1) ↦ e0)
      {x | x.ofLp 0 ∈ singleEqDomain} := contDiffOn_const
  exact (hF_cd.smul he0).congr fun x _ ↦ singleEqSys_eq_smul x

private lemma hasFDerivAt_singleEqSys {z : EuclideanSpace ℝ (Fin 1)} (hz : z.ofLp 0 ≠ 0) :
    HasFDerivAt singleEqSys
      ((deriv singleEqF (z.ofLp 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) z := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hcomp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ singleEqF (x.ofLp 0))
      ((deriv singleEqF (z.ofLp 0)) • proj0) z :=
    (hasDerivAt_singleEqF hz).differentiableAt.hasDerivAt.comp_hasFDerivAt z proj0.hasFDerivAt
  have hsmul : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ singleEqF (x.ofLp 0) • e0)
      (((deriv singleEqF (z.ofLp 0)) • proj0).smulRight e0) z := hcomp.smul_const e0
  have heq_f : (fun x : EuclideanSpace ℝ (Fin 1) ↦ singleEqF (x.ofLp 0) • e0) = singleEqSys :=
    funext fun x ↦ (singleEqSys_eq_smul x).symm
  have heq_df : ((deriv singleEqF (z.ofLp 0)) • proj0).smulRight e0 =
      (deriv singleEqF (z.ofLp 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i; fin_cases i; simp [Fin.zero_eta, proj0, e0, mul_comm]
  rwa [heq_f, heq_df] at hsmul

private lemma singleEq_jacobianX_one {x₀ z : EuclideanSpace ℝ (Fin 1)} {t : ℝ}
    (hH : DifferentiableAt ℝ (hannPosHomotopy singleEqSys x₀ 1) (z, t))
    (hF : DifferentiableAt ℝ singleEqSys z) (hz : z.ofLp 0 ≠ 0) :
    jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t 0 0 = deriv singleEqF (z.ofLp 0) := by
  rw [jacobianX_eq_euclidHomotopyJacX hH,
    NumericalAnalysis.NonlinearEquations.euclidHomotopyJacX_apply,
    hannPosHomotopy_one_eq_newtonHomotopy,
    NumericalAnalysis.NonlinearEquations.homotopyPartialX_newtonHomotopy hF,
    (hasFDerivAt_singleEqSys hz).fderiv]
  simp

private lemma singleEq_partialT_one {x₀ z : EuclideanSpace ℝ (Fin 1)} {t : ℝ}
    (hH : DifferentiableAt ℝ (hannPosHomotopy singleEqSys x₀ 1) (z, t))
    (hF : DifferentiableAt ℝ singleEqSys z) :
    partialT (hannPosHomotopy singleEqSys x₀ 1) z t 0 = singleEqF (x₀.ofLp 0) := by
  rw [partialT_eq_euclidHomotopyPartT hH,
    NumericalAnalysis.NonlinearEquations.euclidHomotopyPartT_apply,
    hannPosHomotopy_one_eq_newtonHomotopy,
    NumericalAnalysis.NonlinearEquations.homotopyPartialT_newtonHomotopy hF,
    singleEqSys_apply_zero]

private lemma singleEq_witness_from_ball {U : Set (EuclideanSpace ℝ (Fin 1))}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {d c : ℝ}
    (hU_sub : U ⊆ {x | x.ofLp 0 ∈ singleEqDomain}) (hU_open : IsOpen U) (hx₀_U : x₀ ∈ U)
    (hd_pos : 0 < d) (hball_U : {x : EuclideanSpace ℝ (Fin 1) | ‖x - x₀‖ < d} ⊆ U)
    (hc_pos : 0 < c) (hderiv_ge : ∀ z ∈ U, c ≤ |deriv singleEqF (z.ofLp 0)|)
    (hFx₀_ne : singleEqSys x₀ ≠ 0) (hFx₀_small : |singleEqF (x₀.ofLp 0)| < c * d) :
    ∃ (U' : Set (EuclideanSpace ℝ (Fin 1))) (W : Set (EuclideanSpace ℝ (Fin 1) × ℝ))
      (x₀' : EuclideanSpace ℝ (Fin 1)) (d' : ℝ),
      let H := hannPosHomotopy singleEqSys x₀' 1
      U' ⊆ {x | x.ofLp 0 ∈ singleEqDomain} ∧ singleEqSys x₀' ≠ 0 ∧
      H = hannHomotopy singleEqSys x₀' (-1) ∧
      IsOpen U' ∧ IsOpen W ∧ U' ×ˢ Set.Icc 0 1 ⊆ W ∧
      ContDiffOn ℝ 1 H W ∧ x₀' ∈ U' ∧ H (x₀', 0) = 0 ∧
      0 < d' ∧ {x : EuclideanSpace ℝ (Fin 1) | ‖x - x₀'‖ < d'} ⊆ U' ∧
      (∀ x ∈ U', ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX H x t).det) ∧
      (∀ x ∈ U', ∀ t ∈ Set.Icc 0 1,
        ‖WithLp.toLp 2 ((jacobianX H x t)⁻¹ *ᵥ partialT H x t)‖ < d') ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧ x 0 = x₀' ∧ x 0 ≠ x 1 ∧
        (∀ t ∈ Set.Icc 0 1, x t ∈ U' ∧ H (x t, t) = 0) ∧ singleEqSys (x 1) = 0 := by
  let W : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := U ×ˢ Set.univ
  have hW_open : IsOpen W := hU_open.prod isOpen_univ
  have hUW : U ×ˢ Set.Icc (0 : ℝ) 1 ⊆ W := Set.prod_mono Set.Subset.rfl (Set.subset_univ _)
  have hH_cd : ContDiffOn ℝ 1 (hannPosHomotopy singleEqSys x₀ 1) W :=
    contDiffOn_hannPosHomotopy x₀ 1 (contDiffOn_singleEqSys.mono hU_sub)
  have hH0 : hannPosHomotopy singleEqSys x₀ 1 (x₀, 0) = 0 :=
    hannPosHomotopy_init singleEqSys x₀ 1
  have hH_diff : ∀ z ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (hannPosHomotopy singleEqSys x₀ 1) (z, t) := fun z hz t ht ↦
    (hH_cd.contDiffAt (hW_open.mem_nhds (hUW ⟨hz, ht⟩))).differentiableAt one_ne_zero
  have hF_diff : ∀ z ∈ U, DifferentiableAt ℝ singleEqSys z := fun z hz ↦
    ((contDiffOn_singleEqSys.mono hU_sub).contDiffAt (hU_open.mem_nhds hz)).differentiableAt
      one_ne_zero
  have hdet : ∀ z ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t).det := fun z hz t ht ↦ by
    rw [Matrix.det_fin_one, singleEq_jacobianX_one (hH_diff z hz t ht) (hF_diff z hz)
      (ne_zero_of_mem_singleEqDomain (hU_sub hz))]
    exact Ne.isUnit fun h0 ↦ by have hle := hderiv_ge z hz; rw [h0, abs_zero] at hle; linarith
  have hvel : ∀ z ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖WithLp.toLp 2 ((jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t)⁻¹ *ᵥ
        partialT (hannPosHomotopy singleEqSys x₀ 1) z t)‖ < d := fun z hz t ht ↦ by
    let v := WithLp.toLp 2 ((jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t)⁻¹ *ᵥ
      partialT (hannPosHomotopy singleEqSys x₀ 1) z t)
    have hv_norm : ‖v‖ = |v.ofLp 0| := by
      have hsq : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have hsr := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsr
    have hjac0 : jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t 0 0 =
        deriv singleEqF (z.ofLp 0) :=
      singleEq_jacobianX_one (hH_diff z hz t ht) (hF_diff z hz)
        (ne_zero_of_mem_singleEqDomain (hU_sub hz))
    have hinv_entry : (jacobianX (hannPosHomotopy singleEqSys x₀ 1) z t)⁻¹ 0 0 =
        (deriv singleEqF (z.ofLp 0))⁻¹ := by
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
        (Matrix.nonsing_inv_mul _ (hdet z hz t ht))
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, hjac0] at h00
      exact eq_inv_of_mul_eq_one_left h00
    have hv0 : v.ofLp 0 = (deriv singleEqF (z.ofLp 0))⁻¹ * singleEqF (x₀.ofLp 0) := by
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv_entry,
        singleEq_partialT_one (hH_diff z hz t ht) (hF_diff z hz)]
    rw [hv_norm, hv0, abs_mul, abs_inv]
    calc |deriv singleEqF (z.ofLp 0)|⁻¹ * |singleEqF (x₀.ofLp 0)|
        ≤ c⁻¹ * |singleEqF (x₀.ofLp 0)| :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (hderiv_ge z hz)) (abs_nonneg _)
      _ < c⁻¹ * (c * d) := mul_lt_mul_of_pos_left hFx₀_small (inv_pos.mpr hc_pos)
      _ = d := by field_simp [hc_pos.ne']
  obtain ⟨x, hx_cd, hx0, hx_path, hx1⟩ :=
    exists_contDiffOn_homotopy_zero hU_open hW_open hUW hH_cd hx₀_U hH0 hd_pos hball_U hdet hvel
  have hx1_sys : singleEqSys (x 1) = 0 := by
    rwa [← hannPosHomotopy_one_right singleEqSys x₀ (x 1) 1]
  exact ⟨U, W, x₀, d, hU_sub, hFx₀_ne, hannPosHomotopy_eq_neg singleEqSys x₀ 1,
    hU_open, hW_open, hUW, hH_cd, hx₀_U, hH0, hd_pos, hball_U, hdet, hvel,
    x, hx_cd, hx0, fun h01 ↦ hFx₀_ne (by rw [← hx0, h01]; exact hx1_sys), hx_path, hx1_sys⟩

/-- **Intended-domain joint non-vacuity theorem**: around an actual root of the Section 3.1
benchmark `singleEqSys` inside `singleEqDomain = (-40, 0)`, there exist an open subset
`U ⊆ {x | x.ofLp 0 ∈ singleEqDomain}`, a non-root starting point `x₀ ∈ U`, and a radius `d > 0`
satisfying all hypotheses of `exists_contDiffOn_homotopy_zero` simultaneously for
`H = hannPosHomotopy singleEqSys x₀ 1` (= `hannHomotopy singleEqSys x₀ (-1)`), producing a genuine
non-constant $C^1$ path `x : [0, 1] → U` from `x₀` to a root of `singleEqSys`. -/
theorem exists_singleEq_hannHomotopy_th_im_witness :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 1))) (W : Set (EuclideanSpace ℝ (Fin 1) × ℝ))
      (x₀ : EuclideanSpace ℝ (Fin 1)) (d : ℝ),
      let H := hannPosHomotopy singleEqSys x₀ 1
      U ⊆ {x | x.ofLp 0 ∈ singleEqDomain} ∧ singleEqSys x₀ ≠ 0 ∧
      H = hannHomotopy singleEqSys x₀ (-1) ∧
      IsOpen U ∧ IsOpen W ∧ U ×ˢ Set.Icc 0 1 ⊆ W ∧
      ContDiffOn ℝ 1 H W ∧ x₀ ∈ U ∧ H (x₀, 0) = 0 ∧
      0 < d ∧ {x : EuclideanSpace ℝ (Fin 1) | ‖x - x₀‖ < d} ⊆ U ∧
      (∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX H x t).det) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
        ‖WithLp.toLp 2 ((jacobianX H x t)⁻¹ *ᵥ partialT H x t)‖ < d) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 1),
        ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧ x 0 = x₀ ∧ x 0 ≠ x 1 ∧
        (∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ H (x t, t) = 0) ∧ singleEqSys (x 1) = 0 := by
  obtain ⟨r, hr_dom, hr_zero⟩ :=
    Set.nonempty_of_ncard_ne_zero (by rw [ncard_singleEqDomain_solutions_eq_thirteen]; decide)
  have hr_Ioo : r ∈ Set.Ioo (-40 : ℝ) 0 := mem_singleEqDomain_iff.mp hr_dom
  have hr_deriv_ne : deriv singleEqF r ≠ 0 := deriv_singleEqF_ne_zero_of_root hr_Ioo hr_zero
  obtain ⟨ε_iso, hε_iso_pos, h_iso⟩ := isolated_singleEqF_of_root hr_Ioo hr_zero
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ singleEqDomain}
  have hΩ_open : IsOpen Ω := by
    have hΩ_eq : Ω = (EuclideanSpace.proj (0 : Fin 1)) ⁻¹' Set.Ioo (-40 : ℝ) 0 := by
      ext x; exact mem_singleEqDomain_iff
    rw [hΩ_eq]; exact isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  let rVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  have hrVec_0 : rVec.ofLp 0 = r := by simp [rVec]
  have hrVec_Ω : rVec ∈ Ω := by simpa [Ω, hrVec_0] using hr_dom
  let c : ℝ := |deriv singleEqF r| / 2
  have hc_pos : 0 < c := by positivity
  have hderiv_cont : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -1 / (z.ofLp 0) ^ 2 -
      Real.cos (z.ofLp 0)) rVec := by
    have h0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) rVec :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousAt
    have hrVec_sq : rVec.ofLp 0 ^ 2 ≠ 0 := pow_ne_zero 2 (by rw [hrVec_0]; exact hr_Ioo.2.ne)
    exact (continuousAt_const.div (h0.pow 2) hrVec_sq).sub
      (Real.continuous_cos.continuousAt.comp h0)
  have hev_U : ∀ᶠ z in 𝓝 rVec, z ∈ Ω ∧
      c ≤ |-1 / (z.ofLp 0) ^ 2 - Real.cos (z.ofLp 0)| := by
    refine Filter.Eventually.and (hΩ_open.mem_nhds hrVec_Ω) ?_
    have heq : |deriv singleEqF r| = |-1 / (rVec.ofLp 0) ^ 2 - Real.cos (rVec.ofLp 0)| := by
      rw [hrVec_0, deriv_singleEqF hr_Ioo.2.ne]
    have hlim : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦
        |-1 / (z.ofLp 0) ^ 2 - Real.cos (z.ofLp 0)|) (𝓝 rVec) (𝓝 |deriv singleEqF r|) :=
      heq ▸ hderiv_cont.abs.tendsto
    exact (hlim.eventually (lt_mem_nhds (by dsimp [c]; linarith [abs_pos.mpr hr_deriv_ne]))).mono
      fun _ hz ↦ hz.le
  obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff.mp hev_U
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball rVec R
  have hev_r : ∀ᶠ s in 𝓝 r, |singleEqF s| < c * (R / 2) := by
    have hlim : Filter.Tendsto (fun s ↦ |singleEqF s|) (𝓝 r) (𝓝 0) := by
      simpa [hr_zero] using (hasDerivAt_singleEqF hr_Ioo.2.ne).continuousAt.abs.tendsto
    exact hlim.eventually (gt_mem_nhds (mul_pos hc_pos (by positivity)))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hev_r
  let δs : ℝ := min ((R / 2) / 2) (min (ρ / 2) (ε_iso / 2))
  have hδs_pos : 0 < δs := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (r + δs)
  have hx₀_0 : x₀.ofLp 0 = r + δs := by simp [x₀]
  have hdist_x₀ : dist x₀ rVec = δs := by
    have hnorm : ‖x₀ - rVec‖ ^ 2 = (x₀.ofLp 0 - rVec.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
    rw [hx₀_0, hrVec_0, show r + δs - r = δs by ring] at hnorm
    have hsq := congrArg Real.sqrt hnorm
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hδs_pos.le] at hsq
    rwa [dist_eq_norm]
  have hx₀_lt_d : dist x₀ rVec < R / 2 := by
    rw [hdist_x₀]; linarith [min_le_left ((R / 2) / 2) (min (ρ / 2) (ε_iso / 2))]
  have hx₀_U : x₀ ∈ U := by rw [Metric.mem_ball]; linarith
  have hball_U : {x : EuclideanSpace ℝ (Fin 1) | ‖x - x₀‖ < R / 2} ⊆ U := fun z hz ↦ by
    rw [Metric.mem_ball]
    linarith [dist_triangle z x₀ rVec, show dist z x₀ < R / 2 by simpa [dist_eq_norm] using hz]
  have hFx₀_ne : singleEqSys x₀ ≠ 0 := by
    rw [ne_eq, singleEqSys_eq_zero_iff, hx₀_0]; intro hz0
    have hlt : |(r + δs) - r| < ε_iso := by
      rw [show r + δs - r = δs by ring, abs_of_pos hδs_pos]
      linarith [(min_le_right ((R / 2) / 2) _).trans (min_le_right (ρ / 2) (ε_iso / 2))]
    linarith [h_iso (r + δs) hlt hz0]
  have hFx₀_small : |singleEqF (x₀.ofLp 0)| < c * (R / 2) := by
    rw [hx₀_0]; refine hρ ?_
    rw [Real.dist_eq, show r + δs - r = δs by ring, abs_of_pos hδs_pos]
    linarith [(min_le_right ((R / 2) / 2) _).trans (min_le_left (ρ / 2) (ε_iso / 2))]
  exact singleEq_witness_from_ball (fun _ hz ↦ (hR (Metric.mem_ball.mp hz)).1) Metric.isOpen_ball
    hx₀_U (by positivity) hball_U hc_pos
    (fun z hz ↦ by
      rw [deriv_singleEqF (ne_zero_of_mem_singleEqDomain ((hR (Metric.mem_ball.mp hz)).1))]
      exact (hR (Metric.mem_ball.mp hz)).2)
    hFx₀_ne hFx₀_small

end JacobianAndContinuation

end Papers.arxiv_2509_26358
