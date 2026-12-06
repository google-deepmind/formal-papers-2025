module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chidi Elijah Nwakpa, Chinedu Izuchukwu,
   Chibueze Christian Okeke, "Forward-Backward-Forward Dynamical System for Solving Mixed
   Variational Inequality Problems", arXiv:2511.18638, https://arxiv.org/abs/2511.18638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Definitions for the Forward-Backward-Forward Dynamical System for Mixed Variational Inequalities

Core definitions, generalized monotonicity notions, standing assumptions, equilibrium stability
predicates, and the continuous-time forward-backward-forward (FBF) dynamical system from
Nwakpa, Izuchukwu, and Okeke (`arXiv:2511.18638`).

## Main declarations

* Mixed variational inequality solution set: `mviSolutionSet`, `mem_mviSolutionSet_iff`,
  `mviSolutionSet_charIndicator_eq_vip`, `mviSolutionSet_zero_eq_argmin`.
* Generalized monotonicity and Lipschitz continuity on a subset: `IsLipschitzOnSet`,
  `IsMonotoneOnSet`, `IsStronglyMonotoneOnSet`, `IsPseudomonotoneOnSet`,
  `IsHPseudomonotoneOnSet`, `IsHStronglyPseudomonotoneOnSet`,
  `le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet`, `isHPseudomonotoneOnSet_charIndicator_iff`.
* Standing assumptions: `HasGeneralMonotonicityOn`, `IsSeqWeaklyContinuousOn`,
  `HasMVILyapunovAssumptions`, `HasMVIConvergenceAssumptions`.
* Equilibrium stability predicates: `IsEquilibriumPoint`, `IsAutonomousFlowSol`,
  `IsStableEquilibrium`, `IsAsymptoticallyStableEquilibrium`, `IsExponentiallyStableEquilibrium`,
  `IsGloballyExponentiallyStable`.
* FBF dynamical system and explicit discretization: `fbfAuxMap`, `fbfVectorField`,
  `IsStrongGlobalFBFSol`, `tsengFBFStep`, `tsengFBFIterate`.

## Source correspondence

- `Dynamical_system_for_MVIP.tex` (`arXiv:2511.18638`):
  - Eq. `(1.1)` and `(1.2)`: `mviSolutionSet`, `mviSolutionSet_charIndicator_eq_vip`,
    `mviSolutionSet_zero_eq_argmin`.
  - Definition 2.3, Eq. `(2.2)`, `(2.3)`: `IsEquilibriumPoint`,
    `IsAutonomousFlowSol`, `IsStableEquilibrium`, `IsAsymptoticallyStableEquilibrium`,
    `IsExponentiallyStableEquilibrium`, `IsGloballyExponentiallyStable`.
  - Definitions 2.4–2.5 and Remark 2.6: `IsLipschitzOnSet`, `IsMonotoneOnSet`,
    `IsStronglyMonotoneOnSet`, `IsPseudomonotoneOnSet`, `IsHPseudomonotoneOnSet`,
    `IsHStronglyPseudomonotoneOnSet`, `le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet`,
    `isHPseudomonotoneOnSet_charIndicator_iff`.
  - Assumptions 3.1: `HasGeneralMonotonicityOn`, `IsSeqWeaklyContinuousOn`,
    `HasMVILyapunovAssumptions`, `HasMVIConvergenceAssumptions`.
  - Eq. `(3.2)`, Remark 3.3, and Remark 3.8: `fbfAuxMap`, `fbfVectorField`,
    `IsStrongGlobalFBFSol`, `tsengFBFStep`, `tsengFBFIterate`.

## Formalization Notes

- In Remark 2.6(1), the inequality $\alpha \le \beta$ for an $\alpha$-strongly monotone and
  $\beta$-Lipschitz operator on $\mathcal{C}$ requires $\mathcal{C}$ to contain at least two
  distinct points (`C.Nontrivial`), as it is vacuous on empty or singleton sets.
- In Definition 2.3, the equilibrium condition $\mathcal{T}(\bar{c}) = 0$ for
  $\dot{\omega}(t) = \beta \mathcal{T}(\omega(t))$ corresponds to nonzero scaling $\beta \ne 0$;
  stability predicates are stated for general autonomous vector fields `F : H → H` and
  specialized to `fun x ↦ β • T x`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_18638

/-! ### 1. Mixed Variational Inequality Problem -/

section MVIProblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The solution set $S^{MVI(\mathcal{T}; h; \mathcal{C})}$ of the mixed variational inequality
problem: points $\bar{x} \in \mathcal{C}$ in the effective domain of $h$ such that
$\langle \mathcal{T}\bar{x}, u - \bar{x} \rangle + h(u) - h(\bar{x}) \ge 0$ for all
$u \in \mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def mviSolutionSet (T : H → H) (h : H → EReal) (C : Set H) : Set H :=
  {x ∈ C | h x ≠ ⊥ ∧ h x ≠ ⊤ ∧
    ∀ u ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → 0 ≤ ⟪T x, u - x⟫_ℝ + ((h u).toReal - (h x).toReal)}

/-- Definitional unfolding of `mviSolutionSet`. -/
theorem mviSolutionSet_def (T : H → H) (h : H → EReal) (C : Set H) :
    mviSolutionSet T h C =
      {x ∈ C | h x ≠ ⊥ ∧ h x ≠ ⊤ ∧
        ∀ u ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → 0 ≤ ⟪T x, u - x⟫_ℝ + ((h u).toReal - (h x).toReal)} :=
  rfl

/-- Membership characterization for `mviSolutionSet`. -/
@[simp, grind =]
theorem mem_mviSolutionSet_iff {T : H → H} {h : H → EReal} {C : Set H} {x : H} :
    x ∈ mviSolutionSet T h C ↔
      x ∈ C ∧ h x ≠ ⊥ ∧ h x ≠ ⊤ ∧
        ∀ u ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → 0 ≤ ⟪T x, u - x⟫_ℝ + ((h u).toReal - (h x).toReal) :=
  Iff.rfl

/-- When $h$ is finite-valued on $\mathcal{C}$, $S^{MVI(\mathcal{T}; h; \mathcal{C})}$ simplifies
to the standard real-valued inequality on $\mathcal{C}$. -/
theorem mem_mviSolutionSet_iff_of_finiteOn {T : H → H} {h : H → EReal} {C : Set H}
    (hfin : ∀ u ∈ C, h u ≠ ⊥ ∧ h u ≠ ⊤) {x : H} :
    x ∈ mviSolutionSet T h C ↔
      x ∈ C ∧ ∀ u ∈ C, 0 ≤ ⟪T x, u - x⟫_ℝ + ((h u).toReal - (h x).toReal) := by
  refine ⟨fun hx ↦ ⟨hx.1, fun u hu ↦ hx.2.2.2 u hu (hfin u hu).1 (hfin u hu).2⟩, ?_⟩
  rintro ⟨hxC, hle⟩
  exact ⟨hxC, (hfin x hxC).1, (hfin x hxC).2, fun u hu _ _ ↦ hle u hu⟩

/-- Specialization of the mixed variational inequality to $h = \delta_{\mathcal{C}}$
(`VariationalAnalysis.charIndicator C`), recovering Stampacchia's variational inequality problem. -/
theorem mviSolutionSet_charIndicator_eq_vip (T : H → H) (C : Set H) :
    mviSolutionSet T (VariationalAnalysis.charIndicator C) C =
      {x ∈ C | ∀ u ∈ C, 0 ≤ ⟪T x, u - x⟫_ℝ} := by
  ext x
  have hfin : ∀ u ∈ C,
      VariationalAnalysis.charIndicator C u ≠ ⊥ ∧ VariationalAnalysis.charIndicator C u ≠ ⊤ :=
    fun u hu ↦ by simp [VariationalAnalysis.charIndicator_of_mem hu]
  rw [mem_mviSolutionSet_iff_of_finiteOn hfin, Set.mem_ofPred_eq]
  refine and_congr_right fun hxC ↦ forall₂_congr fun u hu ↦ ?_
  simp [VariationalAnalysis.charIndicator_of_mem hxC, VariationalAnalysis.charIndicator_of_mem hu]

/-- Specialization of the mixed variational inequality to $\mathcal{T} \equiv 0$, recovering
constrained minimization of $h$ over $\mathcal{C}$. -/
theorem mviSolutionSet_zero_eq_argmin (h : H → EReal) (C : Set H)
    (hfin : ∀ u ∈ C, h u ≠ ⊥ ∧ h u ≠ ⊤) :
    mviSolutionSet (fun _ : H ↦ (0 : H)) h C = {x ∈ C | ∀ u ∈ C, (h x).toReal ≤ (h u).toReal} := by
  ext x
  rw [mem_mviSolutionSet_iff_of_finiteOn hfin, Set.mem_ofPred_eq]
  refine and_congr_right fun hxC ↦ forall₂_congr fun u hu ↦ ?_
  simp only [inner_zero_left, zero_add, sub_nonneg]

end MVIProblem

/-! ### 2. Lipschitz Continuity and Generalized Monotonicity on a Subset -/

section LipschitzOnDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $\beta$-Lipschitz continuous on $\mathcal{C}$
with constant $\beta > 0$. -/
@[expose, nolint defsWithUnderscore]
def IsLipschitzOnSet (C : Set H) (β : ℝ) (T : H → H) : Prop :=
  0 < β ∧ ∀ u ∈ C, ∀ v ∈ C, ‖T u - T v‖ ≤ β * ‖u - v‖

/-- Definitional unfolding of `IsLipschitzOnSet`. -/
theorem isLipschitzOnSet_def (C : Set H) (β : ℝ) (T : H → H) :
    IsLipschitzOnSet C β T = (0 < β ∧ ∀ u ∈ C, ∀ v ∈ C, ‖T u - T v‖ ≤ β * ‖u - v‖) :=
  rfl

/-- Logical equivalence for `IsLipschitzOnSet`. -/
@[simp, grind =]
theorem isLipschitzOnSet_iff {C : Set H} {β : ℝ} {T : H → H} :
    IsLipschitzOnSet C β T ↔ 0 < β ∧ ∀ u ∈ C, ∀ v ∈ C, ‖T u - T v‖ ≤ β * ‖u - v‖ :=
  Iff.rfl

/-- Global `LipschitzWith` implies `IsLipschitzOnSet` on every subset for any positive $\beta$. -/
theorem isLipschitzOnSet_of_lipschitzWith {K : ℝ≥0} {T : H → H} (hT : LipschitzWith K T)
    (C : Set H) {β : ℝ} (hβ : 0 < β) (hK : (K : ℝ) ≤ β) : IsLipschitzOnSet C β T := by
  refine ⟨hβ, fun u _ v _ ↦ ?_⟩
  calc ‖T u - T v‖ = dist (T u) (T v) := (dist_eq_norm _ _).symm
    _ ≤ (K : ℝ) * dist u v := hT.dist_le_mul u v
    _ = (K : ℝ) * ‖u - v‖ := by rw [dist_eq_norm]
    _ ≤ β * ‖u - v‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

end LipschitzOnDefs

section MonotonicityDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is monotone on $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def IsMonotoneOnSet (C : Set H) (T : H → H) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u - T v, u - v⟫_ℝ

/-- Definitional unfolding of `IsMonotoneOnSet`. -/
theorem isMonotoneOnSet_def (C : Set H) (T : H → H) :
    IsMonotoneOnSet C T = (∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u - T v, u - v⟫_ℝ) :=
  rfl

/-- Logical equivalence for `IsMonotoneOnSet`. -/
@[simp, grind =]
theorem isMonotoneOnSet_iff {C : Set H} {T : H → H} :
    IsMonotoneOnSet C T ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u - T v, u - v⟫_ℝ :=
  Iff.rfl

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $\alpha$-strongly monotone on $\mathcal{C}$
with constant $\alpha > 0$. -/
@[expose, nolint defsWithUnderscore]
def IsStronglyMonotoneOnSet (C : Set H) (α : ℝ) (T : H → H) : Prop :=
  0 < α ∧ ∀ u ∈ C, ∀ v ∈ C, α * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ

/-- Definitional unfolding of `IsStronglyMonotoneOnSet`. -/
theorem isStronglyMonotoneOnSet_def (C : Set H) (α : ℝ) (T : H → H) :
    IsStronglyMonotoneOnSet C α T =
      (0 < α ∧ ∀ u ∈ C, ∀ v ∈ C, α * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ) :=
  rfl

/-- Logical equivalence for `IsStronglyMonotoneOnSet`. -/
@[simp, grind =]
theorem isStronglyMonotoneOnSet_iff {C : Set H} {α : ℝ} {T : H → H} :
    IsStronglyMonotoneOnSet C α T ↔
      0 < α ∧ ∀ u ∈ C, ∀ v ∈ C, α * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ :=
  Iff.rfl

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is pseudomonotone on $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def IsPseudomonotoneOnSet (C : Set H) (T : H → H) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u, v - u⟫_ℝ → 0 ≤ ⟪T v, v - u⟫_ℝ

/-- Definitional unfolding of `IsPseudomonotoneOnSet`. -/
theorem isPseudomonotoneOnSet_def (C : Set H) (T : H → H) :
    IsPseudomonotoneOnSet C T = (∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u, v - u⟫_ℝ → 0 ≤ ⟪T v, v - u⟫_ℝ) :=
  rfl

/-- Logical equivalence for `IsPseudomonotoneOnSet`. -/
@[simp, grind =]
theorem isPseudomonotoneOnSet_iff {C : Set H} {T : H → H} :
    IsPseudomonotoneOnSet C T ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪T u, v - u⟫_ℝ → 0 ≤ ⟪T v, v - u⟫_ℝ :=
  Iff.rfl

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $h$-pseudomonotone on $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def IsHPseudomonotoneOnSet (C : Set H) (h : H → EReal) (T : H → H) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
    0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
    0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)

/-- Definitional unfolding of `IsHPseudomonotoneOnSet`. -/
theorem isHPseudomonotoneOnSet_def (C : Set H) (h : H → EReal) (T : H → H) :
    IsHPseudomonotoneOnSet C h T =
      (∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
        0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
        0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)) :=
  rfl

/-- Logical equivalence for `IsHPseudomonotoneOnSet`. -/
@[simp, grind =]
theorem isHPseudomonotoneOnSet_iff {C : Set H} {h : H → EReal} {T : H → H} :
    IsHPseudomonotoneOnSet C h T ↔
      ∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
        0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
        0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) :=
  Iff.rfl

/-- $\mathcal{T} : \mathcal{H} \to \mathcal{H}$ is $h$-strongly pseudomonotone on $\mathcal{C}$
with modulus $\mu > 0$. -/
@[expose, nolint defsWithUnderscore]
def IsHStronglyPseudomonotoneOnSet (C : Set H) (h : H → EReal) (μ : ℝ) (T : H → H) : Prop :=
  0 < μ ∧ ∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
    0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
    μ * ‖u - v‖ ^ 2 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)

/-- Definitional unfolding of `IsHStronglyPseudomonotoneOnSet`. -/
theorem isHStronglyPseudomonotoneOnSet_def (C : Set H) (h : H → EReal) (μ : ℝ) (T : H → H) :
    IsHStronglyPseudomonotoneOnSet C h μ T =
      (0 < μ ∧ ∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
        0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
        μ * ‖u - v‖ ^ 2 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)) :=
  rfl

/-- Logical equivalence for `IsHStronglyPseudomonotoneOnSet`. -/
@[simp, grind =]
theorem isHStronglyPseudomonotoneOnSet_iff {C : Set H} {h : H → EReal} {μ : ℝ} {T : H → H} :
    IsHStronglyPseudomonotoneOnSet C h μ T ↔
      0 < μ ∧ ∀ u ∈ C, ∀ v ∈ C, h u ≠ ⊥ → h u ≠ ⊤ → h v ≠ ⊥ → h v ≠ ⊤ →
        0 ≤ ⟪T u, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) →
        μ * ‖u - v‖ ^ 2 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) :=
  Iff.rfl

/-- Remark 2.6(1): If $\mathcal{T}$ is $\alpha$-strongly monotone and $\beta$-Lipschitz on a
nontrivial set $\mathcal{C}$ (containing at least two distinct points), then $\alpha \le \beta$. -/
theorem le_of_isStronglyMonotoneOnSet_of_isLipschitzOnSet {C : Set H} {α β : ℝ} {T : H → H}
    (hC : C.Nontrivial) (hsm : IsStronglyMonotoneOnSet C α T) (hlip : IsLipschitzOnSet C β T) :
    α ≤ β := by
  obtain ⟨u, hu, v, hv, huv⟩ := hC
  have hnorm_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have h1 : α * ‖u - v‖ ^ 2 ≤ ⟪T u - T v, u - v⟫_ℝ := hsm.2 u hu v hv
  have h2 : ⟪T u - T v, u - v⟫_ℝ ≤ ‖T u - T v‖ * ‖u - v‖ := real_inner_le_norm _ _
  have h3 : ‖T u - T v‖ * ‖u - v‖ ≤ (β * ‖u - v‖) * ‖u - v‖ :=
    mul_le_mul_of_nonneg_right (hlip.2 u hu v hv) hnorm_pos.le
  have hsq_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hmul : α * ‖u - v‖ ^ 2 ≤ β * ‖u - v‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul hsq_pos

/-- Remark 2.6(2): When $h = \delta_{\mathcal{C}}$ (`VariationalAnalysis.charIndicator C`),
$h$-pseudomonotonicity on $\mathcal{C}$ coincides with pseudomonotonicity on $\mathcal{C}$. -/
theorem isHPseudomonotoneOnSet_charIndicator_iff (C : Set H) (T : H → H) :
    IsHPseudomonotoneOnSet C (VariationalAnalysis.charIndicator C) T ↔
      IsPseudomonotoneOnSet C T := by
  refine ⟨fun h u hu v hv hinner ↦ ?_, fun h u hu v hv _ _ _ _ hinner ↦ ?_⟩
  · have h1 := h u hu v hv (by simp [VariationalAnalysis.charIndicator_of_mem hu])
      (by simp [VariationalAnalysis.charIndicator_of_mem hu])
      (by simp [VariationalAnalysis.charIndicator_of_mem hv])
      (by simp [VariationalAnalysis.charIndicator_of_mem hv])
      (by simpa [VariationalAnalysis.charIndicator_of_mem hu,
        VariationalAnalysis.charIndicator_of_mem hv] using hinner)
    simpa [VariationalAnalysis.charIndicator_of_mem hu,
      VariationalAnalysis.charIndicator_of_mem hv] using h1
  · simp only [VariationalAnalysis.charIndicator_of_mem hu,
      VariationalAnalysis.charIndicator_of_mem hv, EReal.toReal_zero, sub_self,
      add_zero] at hinner ⊢
    exact h u hu v hv hinner

/-- Monotonicity on $\mathcal{C}$ implies $h$-pseudomonotonicity on $\mathcal{C}$. -/
theorem IsMonotoneOnSet.isHPseudomonotoneOnSet {C : Set H} {h : H → EReal} {T : H → H}
    (hmono : IsMonotoneOnSet C T) : IsHPseudomonotoneOnSet C h T := by
  intro u hu v hv _ _ _ _ hinner
  have hm : 0 ≤ ⟪T v - T u, v - u⟫_ℝ := hmono v hv u hu
  rw [inner_sub_left] at hm
  linarith

/-- $h$-strong pseudomonotonicity implies $h$-pseudomonotonicity. -/
theorem IsHStronglyPseudomonotoneOnSet.isHPseudomonotoneOnSet {C : Set H} {h : H → EReal}
    {μ : ℝ} {T : H → H} (hsp : IsHStronglyPseudomonotoneOnSet C h μ T) :
    IsHPseudomonotoneOnSet C h T := by
  intro u hu v hv hub hut hvb hvt hinner
  exact (mul_nonneg hsp.1.le (sq_nonneg _)).trans
    (hsp.2 u hu v hv hub hut hvb hvt hinner)

end MonotonicityDefs

/-! ### 3. Standing Assumptions (Assumptions 3.1) -/

section Assumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The general monotonicity condition `(C_4)` on $\mathcal{C}$: for all $v \in \mathcal{C}$ and
$u \in S^{MVI(\mathcal{T}; h; \mathcal{C})}$,
$\langle \mathcal{T}v, v - u \rangle + h(v) - h(u) \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def HasGeneralMonotonicityOn (C : Set H) (h : H → EReal) (T : H → H) : Prop :=
  ∀ v ∈ C, ∀ u ∈ mviSolutionSet T h C, h v ≠ ⊥ → h v ≠ ⊤ → h u ≠ ⊥ → h u ≠ ⊤ →
    0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)

/-- Definitional unfolding of `HasGeneralMonotonicityOn`. -/
theorem hasGeneralMonotonicityOn_def (C : Set H) (h : H → EReal) (T : H → H) :
    HasGeneralMonotonicityOn C h T =
      (∀ v ∈ C, ∀ u ∈ mviSolutionSet T h C, h v ≠ ⊥ → h v ≠ ⊤ → h u ≠ ⊥ → h u ≠ ⊤ →
        0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal)) :=
  rfl

/-- Logical equivalence for `HasGeneralMonotonicityOn`. -/
@[simp, grind =]
theorem hasGeneralMonotonicityOn_iff {C : Set H} {h : H → EReal} {T : H → H} :
    HasGeneralMonotonicityOn C h T ↔
      ∀ v ∈ C, ∀ u ∈ mviSolutionSet T h C, h v ≠ ⊥ → h v ≠ ⊤ → h u ≠ ⊥ → h u ≠ ⊤ →
        0 ≤ ⟪T v, v - u⟫_ℝ + ((h v).toReal - (h u).toReal) :=
  Iff.rfl

/-- Remark 3.2(i): Any $h$-pseudomonotone operator on $\mathcal{C}$ satisfies the general
monotonicity condition `HasGeneralMonotonicityOn`. -/
theorem IsHPseudomonotoneOnSet.hasGeneralMonotonicityOn {C : Set H} {h : H → EReal} {T : H → H}
    (hp : IsHPseudomonotoneOnSet C h T) : HasGeneralMonotonicityOn C h T := by
  intro v hv u hu hvb hvt hub hut
  exact hp u hu.1 v hv hub hut hvb hvt (hu.2.2.2 v hv hvb hvt)

/-- Sequential weak continuity `(C_5)` of $\mathcal{T}$ on $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def IsSeqWeaklyContinuousOn (C : Set H) (T : H → H) : Prop :=
  ∀ (x : ℕ → H) (xBar : H),
    (∀ n, x n ∈ C) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
    Tendsto (fun n ↦ toWeakSpace ℝ H (T (x n))) atTop (𝓝 (toWeakSpace ℝ H (T xBar)))

/-- Definitional unfolding of `IsSeqWeaklyContinuousOn`. -/
theorem isSeqWeaklyContinuousOn_def (C : Set H) (T : H → H) :
    IsSeqWeaklyContinuousOn C T =
      (∀ (x : ℕ → H) (xBar : H),
        (∀ n, x n ∈ C) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (T (x n))) atTop (𝓝 (toWeakSpace ℝ H (T xBar)))) :=
  rfl

/-- Logical equivalence for `IsSeqWeaklyContinuousOn`. -/
@[simp, grind =]
theorem isSeqWeaklyContinuousOn_iff {C : Set H} {T : H → H} :
    IsSeqWeaklyContinuousOn C T ↔
      ∀ (x : ℕ → H) (xBar : H),
        (∀ n, x n ∈ C) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xBar)) →
        Tendsto (fun n ↦ toWeakSpace ℝ H (T (x n))) atTop (𝓝 (toWeakSpace ℝ H (T xBar))) :=
  Iff.rfl

/-- Conditions `(C_1)`–`(C_4)` (with general monotonicity on $\mathcal{C}$) used in the Lyapunov
monotonicity and $L^2$-integrability lemmas. -/
@[expose, nolint defsWithUnderscore]
def HasMVILyapunovAssumptions (C : Set H) (h : H → EReal) (T : H → H) (β : ℝ) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
  (mviSolutionSet T h C).Nonempty ∧
  0 < β ∧ LipschitzWith (Real.toNNReal β) T ∧
  VariationalAnalysis.IsProperPotential h ∧
  Convex ℝ {p : H × ℝ | h p.1 ≤ p.2} ∧
  LowerSemicontinuous h ∧
  (∀ x, h x ≠ ⊤ → x ∈ C) ∧
  (∀ x ∈ C, h x ≠ ⊤) ∧
  HasGeneralMonotonicityOn C h T

/-- Full standing Assumptions 3.1 (`ASS1`): `(C_1)`–`(C_5)`, including monotonicity of $\mathcal{T}$
and sequential weak continuity of $\mathcal{T}$ on $\mathcal{C}$. -/
@[expose, nolint defsWithUnderscore]
def HasMVIConvergenceAssumptions (C : Set H) (h : H → EReal) (T : H → H) (β : ℝ) : Prop :=
  HasMVILyapunovAssumptions C h T β ∧
  IsMonotoneOnSet Set.univ T ∧
  IsSeqWeaklyContinuousOn C T

/-- `HasMVIConvergenceAssumptions` implies `HasMVILyapunovAssumptions`. -/
theorem HasMVIConvergenceAssumptions.toLyapunov {C : Set H} {h : H → EReal} {T : H → H} {β : ℝ}
    (hA : HasMVIConvergenceAssumptions C h T β) : HasMVILyapunovAssumptions C h T β :=
  hA.1

end Assumptions

/-! ### 4. General Dynamical System Equilibrium & Stability Definitions (Definition 2.3) -/

section EquilibriumDefs

variable {H : Type*} [Zero H]

/-- Definition 2.3(I): $\bar{c} \in \mathcal{H}$ is an equilibrium point of the operator
$\mathcal{T}$ if $\mathcal{T}(\bar{c}) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsEquilibriumPoint (T : H → H) (cBar : H) : Prop :=
  T cBar = 0

/-- Logical equivalence for `IsEquilibriumPoint`. -/
@[simp, grind =]
theorem isEquilibriumPoint_iff {T : H → H} {cBar : H} :
    IsEquilibriumPoint T cBar ↔ T cBar = 0 :=
  Iff.rfl

end EquilibriumDefs

section StabilityDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A global classical trajectory $\omega : \mathbb{R} \to \mathcal{H}$ solving
$\dot{\omega}(t) = F(\omega(t))$ for all $t \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def IsAutonomousFlowSol (F : H → H) (ω : ℝ → H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (F (ω t)) t

/-- Logical equivalence for `IsAutonomousFlowSol`. -/
@[simp, grind =]
theorem isAutonomousFlowSol_iff {F : H → H} {ω : ℝ → H} :
    IsAutonomousFlowSol F ω ↔ ∀ t : ℝ, 0 ≤ t → HasDerivAt ω (F (ω t)) t :=
  Iff.rfl

/-- Definition 2.3(II): Lyapunov stability of an equilibrium point $\bar{c}$ for the autonomous
system $\dot{\omega}(t) = F(\omega(t))$. -/
@[expose, nolint defsWithUnderscore]
def IsStableEquilibrium (F : H → H) (cBar : H) : Prop :=
  IsEquilibriumPoint F cBar ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧
      ∀ ω : ℝ → H, IsAutonomousFlowSol F ω → ω 0 ∈ Metric.ball cBar δ →
        ∀ t : ℝ, 0 < t → ω t ∈ Metric.ball cBar ξ

/-- Definition 2.3(III): Asymptotic stability of an equilibrium point $\bar{c}$. -/
@[expose, nolint defsWithUnderscore]
def IsAsymptoticallyStableEquilibrium (F : H → H) (cBar : H) : Prop :=
  IsStableEquilibrium F cBar ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ω : ℝ → H, IsAutonomousFlowSol F ω → ω 0 ∈ Metric.ball cBar δ →
        Tendsto ω atTop (𝓝 cBar)

/-- Definition 2.3(IVa): Local exponential stability of an equilibrium point $\bar{c}$. -/
@[expose, nolint defsWithUnderscore]
def IsExponentiallyStableEquilibrium (F : H → H) (cBar : H) : Prop :=
  IsEquilibriumPoint F cBar ∧
    ∃ δ k α : ℝ, 0 < δ ∧ 0 < k ∧ 0 < α ∧
      ∀ ω : ℝ → H, IsAutonomousFlowSol F ω → ω 0 ∈ Metric.ball cBar δ →
        ∀ t : ℝ, 0 ≤ t → ‖ω t - cBar‖ ≤ k * ‖ω 0 - cBar‖ * Real.exp (-α * t)

/-- Definition 2.3(IVb): Global exponential stability (GES) of an equilibrium point $\bar{c}$:
there exist $k > 0$ and $\alpha > 0$ such that every solution $\omega$ satisfies
$\|\omega(t) - \bar{c}\| \le k \|\omega(0) - \bar{c}\| e^{-\alpha t}$ for all $t \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def IsGloballyExponentiallyStable (F : H → H) (cBar : H) : Prop :=
  IsEquilibriumPoint F cBar ∧
    ∃ k α : ℝ, 0 < k ∧ 0 < α ∧
      ∀ ω : ℝ → H, IsAutonomousFlowSol F ω →
        ∀ t : ℝ, 0 ≤ t → ‖ω t - cBar‖ ≤ k * ‖ω 0 - cBar‖ * Real.exp (-α * t)

/-- Global exponential stability implies local exponential stability. -/
theorem IsGloballyExponentiallyStable.toExponentiallyStable {F : H → H} {cBar : H}
    (hges : IsGloballyExponentiallyStable F cBar) :
    IsExponentiallyStableEquilibrium F cBar := by
  obtain ⟨heq, k, α, hk, hα, hbound⟩ := hges
  exact ⟨heq, 1, k, α, zero_lt_one, hk, hα, fun ω hω _ t ht ↦ hbound ω hω t ht⟩

/-- Global exponential stability implies Lyapunov stability. -/
theorem IsGloballyExponentiallyStable.toStable {F : H → H} {cBar : H}
    (hges : IsGloballyExponentiallyStable F cBar) :
    IsStableEquilibrium F cBar := by
  obtain ⟨heq, k, α, hk, hα, hbound⟩ := hges
  refine ⟨heq, fun ξ hξ ↦ ⟨ξ / k, div_pos hξ hk, fun ω hω h0 t ht ↦ ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at h0 ⊢
  have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc ‖ω t - cBar‖ ≤ k * ‖ω 0 - cBar‖ * Real.exp (-α * t) := hbound ω hω t ht.le
    _ ≤ k * ‖ω 0 - cBar‖ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = k * ‖ω 0 - cBar‖ := mul_one _
    _ < k * (ξ / k) := mul_lt_mul_of_pos_left h0 hk
    _ = ξ := mul_div_cancel₀ ξ hk.ne'

end StabilityDefs

/-! ### 5. Forward-Backward-Forward Dynamical System (Eq. 3.2, Remarks 3.3 & 3.8) -/

section FBFSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The auxiliary forward-backward point
$y(x) = \mathrm{prox}_{\lambda h}(x - \lambda \mathcal{T}x)$ from Eq. `(3.2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fbfAuxMap (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x : H) : H :=
  VariationalAnalysis.proximalOp h lam (x - (lam : ℝ) • T x)

/-- Definitional unfolding of `fbfAuxMap`. -/
theorem fbfAuxMap_def (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x : H) :
    fbfAuxMap h T lam x = VariationalAnalysis.proximalOp h lam (x - (lam : ℝ) • T x) :=
  rfl

/-- The forward-backward-forward vector field
$V(x) = y(x) - x + \lambda(\mathcal{T}(x) - \mathcal{T}(y(x)))$ governing Eq. `(3.2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fbfVectorField (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x : H) : H :=
  fbfAuxMap h T lam x - x + (lam : ℝ) • (T x - T (fbfAuxMap h T lam x))

/-- Definitional unfolding of `fbfVectorField`. -/
theorem fbfVectorField_def (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x : H) :
    fbfVectorField h T lam x =
      fbfAuxMap h T lam x - x + (lam : ℝ) • (T x - T (fbfAuxMap h T lam x)) :=
  rfl

/-- Remark 3.3: A trajectory $x : \mathbb{R} \to \mathcal{H}$ is a strong global solution of
Eq. `(3.2)` with initial value $x_0$ if $x$ is locally absolutely continuous on $[0, \rho]$
for every $\rho > 0$, satisfies $\dot{x}(t) = V(x(t))$ a.e. on $[0, \infty)$, and $x(0) = x_0$. -/
@[expose, nolint defsWithUnderscore]
def IsStrongGlobalFBFSol (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x₀ : H) (x : ℝ → H) : Prop :=
  (∀ ρ : ℝ, 0 < ρ → AbsolutelyContinuousOnInterval x 0 ρ) ∧
  (∀ᵐ t ∂volume.restrict (Set.Ici 0), HasDerivAt x (fbfVectorField h T lam (x t)) t) ∧
  x 0 = x₀

/-- Definitional unfolding of `IsStrongGlobalFBFSol`. -/
theorem isStrongGlobalFBFSol_def (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x₀ : H) (x : ℝ → H) :
    IsStrongGlobalFBFSol h T lam x₀ x =
      ((∀ ρ : ℝ, 0 < ρ → AbsolutelyContinuousOnInterval x 0 ρ) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ici 0), HasDerivAt x (fbfVectorField h T lam (x t)) t) ∧
        x 0 = x₀) :=
  rfl

/-- Logical equivalence for `IsStrongGlobalFBFSol`. -/
@[simp, grind =]
theorem isStrongGlobalFBFSol_iff {h : H → EReal} {T : H → H} {lam : ℝ≥0} {x₀ : H} {x : ℝ → H} :
    IsStrongGlobalFBFSol h T lam x₀ x ↔
      (∀ ρ : ℝ, 0 < ρ → AbsolutelyContinuousOnInterval x 0 ρ) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici 0), HasDerivAt x (fbfVectorField h T lam (x t)) t) ∧
      x 0 = x₀ :=
  Iff.rfl

/-- Remark 3.8: Explicit forward Euler discretization of Eq. `(3.2)` with relaxation
parameter $\hbar_n > 0$:
$x_{n+1} = (1 - \hbar_n) x_n + \hbar_n [y_n + \lambda (\mathcal{T}x_n - \mathcal{T}y_n)]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tsengFBFStep (h : H → EReal) (T : H → H) (lam : ℝ≥0) (hbar : ℝ) (x : H) : H :=
  (1 - hbar) • x + hbar • (fbfAuxMap h T lam x + (lam : ℝ) • (T x - T (fbfAuxMap h T lam x)))

/-- Relation between `tsengFBFStep` and `fbfVectorField`:
$x_{n+1} = x_n + \hbar_n V(x_n)$. -/
theorem tsengFBFStep_eq_add_smul_fbfVectorField (h : H → EReal) (T : H → H) (lam : ℝ≥0)
    (hbar : ℝ) (x : H) :
    tsengFBFStep h T lam hbar x = x + hbar • fbfVectorField h T lam x := by
  dsimp only [tsengFBFStep, fbfVectorField]
  module

/-- Unrelaxed explicit step ($\hbar_n = 1$) recovering Tseng's classical forward-backward-forward
iteration $x_{n+1} = y_n + \lambda[\mathcal{T}x_n - \mathcal{T}y_n]$. -/
theorem tsengFBFStep_one (h : H → EReal) (T : H → H) (lam : ℝ≥0) (x : H) :
    tsengFBFStep h T lam 1 x =
      fbfAuxMap h T lam x + (lam : ℝ) • (T x - T (fbfAuxMap h T lam x)) := by
  simp [tsengFBFStep]

/-- Sequence generated by Tseng's relaxed forward-backward-forward algorithm with step schedule
$\hbar : \mathbb{N} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tsengFBFIterate (h : H → EReal) (T : H → H) (lam : ℝ≥0) (hbar : ℕ → ℝ)
    (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => tsengFBFStep h T lam (hbar n) (tsengFBFIterate h T lam hbar x₀ n)

/-- Base case of `tsengFBFIterate`. -/
@[simp]
theorem tsengFBFIterate_zero (h : H → EReal) (T : H → H) (lam : ℝ≥0) (hbar : ℕ → ℝ) (x₀ : H) :
    tsengFBFIterate h T lam hbar x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `tsengFBFIterate`. -/
@[simp]
theorem tsengFBFIterate_succ (h : H → EReal) (T : H → H) (lam : ℝ≥0) (hbar : ℕ → ℝ) (x₀ : H)
    (n : ℕ) :
    tsengFBFIterate h T lam hbar x₀ (n + 1) =
      tsengFBFStep h T lam (hbar n) (tsengFBFIterate h T lam hbar x₀ n) :=
  rfl

end FBFSystem

end Papers.arxiv_2511_18638
