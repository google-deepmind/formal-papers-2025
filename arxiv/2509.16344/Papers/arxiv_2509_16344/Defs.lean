module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman G. Aksoy, Qidi Peng, "On a theorem
   of Nikol'skii", arXiv:2509.16344, https://arxiv.org/abs/2509.16344. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions and Subspace Distance Properties for Nikol'skii's Theorem

This module defines the core approximation-theoretic properties studied in Aksoy and Peng,
*"On a theorem of Nikol'skii"*, together with basic properties of the distance function
`x ↦ Metric.infDist x (Y : Set X)` to a linear subspace `Y` of a real or complex seminormed
space `X` (over `RCLike 𝕜`), all proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2509_16344.HasPropertyE`: the existence property (every closed subspace is
  proximinal).
* `Papers.arxiv_2509_16344.HasPropertyBf`: Nikol'skii's finite-step distance-prescription
  property `(B_f)`.
* `Papers.arxiv_2509_16344.HasPropertyBfFromOne`: variant of `(B_f)` prescribing distances
  for positive indices up to `N` and zero beyond `N`.
* `Papers.arxiv_2509_16344.HasPropertyB`: Property `(B)` for arbitrary strictly increasing
  sequences of closed subspaces and antitone null sequences.
* `Papers.arxiv_2509_16344.HasPropertyBDense`: dense-union Property `(B)`.
* `Papers.arxiv_2509_16344.HasPropertyBPair`: two-subspace unit-distance prescription
  property.
* `Papers.arxiv_2509_16344.SatisfiesBorodinCondition`: Borodin's fast-decay condition on
  real sequences.

## Main results

* Elementary metric, scaling, translation, subadditivity, Lipschitz, continuity, and
  coercivity properties of `Metric.infDist x (Y : Set X)`, including `infDist_bot`,
  `infDist_submodule_nonneg`, `infDist_submodule_le_norm`, `infDist_submodule_anti`,
  `infDist_submodule_closure`, `infDist_submodule_eq_zero_iff`, `infDist_submodule_pos_iff`,
  `infDist_submodule_smul`, `infDist_submodule_real_smul`, `infDist_submodule_neg`,
  `infDist_submodule_add_mem`, `infDist_submodule_sub_mem`, `infDist_submodule_add_mem_closure`,
  `infDist_submodule_add_le`, `abs_infDist_submodule_sub_le_infDist_add`,
  `abs_infDist_submodule_sub_le_norm_sub`, `continuous_infDist_submodule`,
  `continuous_infDist_add_smul`, `tendsto_infDist_add_smul_atTop`, and
  `tendsto_infDist_add_smul_atBot`.
* `Papers.arxiv_2509_16344.exists_infDist_add_smul_eq`: intermediate-value existence of a
  ray parameter attaining a prescribed distance to a subspace.
* `Papers.arxiv_2509_16344.exists_norm_eq_infDist_of_isProximinal` and
  `Papers.arxiv_2509_16344.exists_norm_eq_infDist_of_reflexive`: existence of a vector
  `y ∈ Y₂ \ Y₁` satisfying `Metric.infDist y (Y₁ : Set X) = ‖y‖` under relative proximinality
  or reflexivity.
-/

public section

namespace Papers.arxiv_2509_16344

section Properties

/-- A seminormed space `X` over `𝕜` has Property (E) (the existence property) if every closed
linear subspace of `X` is proximinal in `X`. -/
def HasPropertyE (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → NormedSpace.IsProximinal (Y : Set X)

/-- Definitional characterization of `HasPropertyE`. -/
theorem hasPropertyE_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyE 𝕜 X ↔
      ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → NormedSpace.IsProximinal (Y : Set X) :=
  Iff.rfl

/-- Characterization of `HasPropertyE`. -/
@[simp]
theorem hasPropertyE_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyE 𝕜 X ↔
      ∀ Y : Submodule 𝕜 X, IsClosed (Y : Set X) → NormedSpace.IsProximinal (Y : Set X) :=
  Iff.rfl

/-- A seminormed space `X` over `𝕜` has Nikol'skii's property `(B_f)` if for every strictly
increasing sequence of closed subspaces starting at `⊥` and every finite antitone sequence of
nonnegative reals `e : Fin (N + 1) → ℝ`, there exists `x : X` whose distances to `Y k` equal
`e k` for all `k : Fin (N + 1)` and vanish for all `n > N`. -/
def HasPropertyBf (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
    ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
      ∃ x : X, (∀ k : Fin (N + 1), Metric.infDist x (Y k : Set X) = e k) ∧
        (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0)

/-- Definitional characterization of `HasPropertyBf`. -/
theorem hasPropertyBf_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyBf 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
          ∃ x : X, (∀ k : Fin (N + 1), Metric.infDist x (Y k : Set X) = e k) ∧
            (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0) :=
  Iff.rfl

/-- Characterization of `HasPropertyBf`. -/
@[simp]
theorem hasPropertyBf_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyBf 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
          ∃ x : X, (∀ k : Fin (N + 1), Metric.infDist x (Y k : Set X) = e k) ∧
            (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0) :=
  Iff.rfl

/-- Variant of Nikol'skii's property `(B_f)` requiring distance matching only for positive indices
`0 < k.val` up to `N`, and vanishing distance for all `n > N`. -/
def HasPropertyBfFromOne (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
    ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
      ∃ x : X, (∀ k : Fin (N + 1), 0 < k.val → Metric.infDist x (Y k : Set X) = e k) ∧
        (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0)

/-- Definitional characterization of `HasPropertyBfFromOne`. -/
theorem hasPropertyBfFromOne_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBfFromOne 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
          ∃ x : X, (∀ k : Fin (N + 1), 0 < k.val → Metric.infDist x (Y k : Set X) = e k) ∧
            (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0) :=
  Iff.rfl

/-- Characterization of `HasPropertyBfFromOne`. -/
@[simp]
theorem hasPropertyBfFromOne_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBfFromOne 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), Y 0 = ⊥ → StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Antitone e → 0 ≤ e ⟨N, Nat.lt_succ_self N⟩ →
          ∃ x : X, (∀ k : Fin (N + 1), 0 < k.val → Metric.infDist x (Y k : Set X) = e k) ∧
            (∀ n : ℕ, N < n → Metric.infDist x (Y n : Set X) = 0) :=
  Iff.rfl

/-- A seminormed space `X` over `𝕜` has Property `(B)` if for every strictly increasing sequence
of closed subspaces `Y` and every antitone nonnegative sequence `d` converging to `0`, there
exists `x : X` with `Metric.infDist x (Y n : Set X) = d n` for all `n`. -/
def HasPropertyB (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
    ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
      ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n

/-- Definitional characterization of `HasPropertyB`. -/
theorem hasPropertyB_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyB 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
          ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n :=
  Iff.rfl

/-- Characterization of `HasPropertyB`. -/
@[simp]
theorem hasPropertyB_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasPropertyB 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
          ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n :=
  Iff.rfl

/-- A seminormed space `X` over `𝕜` has dense-union Property `(B)` if for every strictly
increasing sequence of closed subspaces `Y` with dense union and every antitone nonnegative
sequence `d` converging to `0`, there exists `x : X` with
`Metric.infDist x (Y n : Set X) = d n` for all `n`. -/
def HasPropertyBDense (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
    Dense (⋃ n : ℕ, (Y n : Set X)) →
    ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
      ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n

/-- Definitional characterization of `HasPropertyBDense`. -/
theorem hasPropertyBDense_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBDense 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        Dense (⋃ n : ℕ, (Y n : Set X)) →
        ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
          ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n :=
  Iff.rfl

/-- Characterization of `HasPropertyBDense`. -/
@[simp]
theorem hasPropertyBDense_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBDense 𝕜 X ↔
      ∀ (Y : ℕ → Submodule 𝕜 X), StrictMono Y → (∀ n, IsClosed (Y n : Set X)) →
        Dense (⋃ n : ℕ, (Y n : Set X)) →
        ∀ (d : ℕ → ℝ), Antitone d → (∀ n, 0 ≤ d n) → Filter.Tendsto d Filter.atTop (nhds 0) →
          ∃ x : X, ∀ n : ℕ, Metric.infDist x (Y n : Set X) = d n :=
  Iff.rfl

/-- Two-subspace unit-distance prescription property: for every proper nontrivial closed linear
subspace `Y` of `X`, there exists `x : X` at distance `1` from both `⊥` and `Y`. -/
def HasPropertyBPair (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) → Y ≠ ⊥ → Y ≠ ⊤ →
    ∃ x : X, Metric.infDist x ((⊥ : Submodule 𝕜 X) : Set X) = 1 ∧
      Metric.infDist x (Y : Set X) = 1

/-- Definitional characterization of `HasPropertyBPair`. -/
theorem hasPropertyBPair_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBPair 𝕜 X ↔
      ∀ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) → Y ≠ ⊥ → Y ≠ ⊤ →
        ∃ x : X, Metric.infDist x ((⊥ : Submodule 𝕜 X) : Set X) = 1 ∧
          Metric.infDist x (Y : Set X) = 1 :=
  Iff.rfl

/-- Characterization of `HasPropertyBPair` in terms of the norm. -/
@[simp]
theorem hasPropertyBPair_iff (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    HasPropertyBPair 𝕜 X ↔
      ∀ (Y : Submodule 𝕜 X), IsClosed (Y : Set X) → Y ≠ ⊥ → Y ≠ ⊤ →
        ∃ x : X, ‖x‖ = 1 ∧ Metric.infDist x (Y : Set X) = 1 := by
  simp [hasPropertyBPair_def, dist_zero_right]

/-- Borodin's fast-decay condition on a real sequence `d` starting from index `n₀`: `d` is
summable and for every `n ≥ n₀` with `0 < d n`, the tail sum satisfies
`∑' k, d (n + 1 + k) < d n`. -/
def SatisfiesBorodinCondition (d : ℕ → ℝ) (n₀ : ℕ) : Prop :=
  Summable d ∧ ∀ n : ℕ, n₀ ≤ n → 0 < d n → ∑' k : ℕ, d (n + 1 + k) < d n

/-- Definitional characterization of `SatisfiesBorodinCondition`. -/
theorem satisfiesBorodinCondition_def (d : ℕ → ℝ) (n₀ : ℕ) :
    SatisfiesBorodinCondition d n₀ ↔
      Summable d ∧ ∀ n : ℕ, n₀ ≤ n → 0 < d n → ∑' k : ℕ, d (n + 1 + k) < d n :=
  Iff.rfl

/-- Characterization of `SatisfiesBorodinCondition`. -/
theorem satisfiesBorodinCondition_iff (d : ℕ → ℝ) (n₀ : ℕ) :
    SatisfiesBorodinCondition d n₀ ↔
      Summable d ∧ ∀ n : ℕ, n₀ ≤ n → 0 < d n → ∑' k : ℕ, d (n + 1 + k) < d n :=
  Iff.rfl

end Properties

section SubspaceDistance

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The distance from `x` to the trivial subspace `⊥` equals `‖x‖`. -/
theorem infDist_bot (x : X) : Metric.infDist x ((⊥ : Submodule 𝕜 X) : Set X) = ‖x‖ := by
  simp [dist_zero_right]

/-- The distance from `x` to any linear subspace `Y` is nonnegative. -/
theorem infDist_submodule_nonneg (x : X) (Y : Submodule 𝕜 X) :
    0 ≤ Metric.infDist x (Y : Set X) :=
  Metric.infDist_nonneg

/-- The distance from `x` to any linear subspace `Y` is at most `‖x‖`. -/
theorem infDist_submodule_le_norm (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist x (Y : Set X) ≤ ‖x‖ := by
  calc
    Metric.infDist x (Y : Set X) ≤ dist x 0 := Metric.infDist_le_dist_of_mem Y.zero_mem
    _ = ‖x‖ := dist_zero_right x

/-- The distance to a subspace is antitone in the subspace under inclusion. -/
theorem infDist_submodule_anti {Y₁ Y₂ : Submodule 𝕜 X} (h : Y₁ ≤ Y₂) (x : X) :
    Metric.infDist x (Y₂ : Set X) ≤ Metric.infDist x (Y₁ : Set X) :=
  Metric.infDist_le_infDist_of_subset h ⟨0, Y₁.zero_mem⟩

/-- Taking the topological closure of a subspace does not change the distance to it. -/
theorem infDist_submodule_closure (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist x (closure (Y : Set X)) = Metric.infDist x (Y : Set X) :=
  Metric.infDist_closure

/-- The distance from `x` to a subspace `Y` vanishes if and only if `x` lies in the closure of
`Y`. -/
theorem infDist_submodule_eq_zero_iff (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist x (Y : Set X) = 0 ↔ x ∈ closure (Y : Set X) :=
  (Metric.mem_closure_iff_infDist_zero ⟨0, Y.zero_mem⟩).symm

/-- The distance from `x` to a subspace `Y` is strictly positive if and only if `x` does not lie
in the closure of `Y`. -/
theorem infDist_submodule_pos_iff (x : X) (Y : Submodule 𝕜 X) :
    0 < Metric.infDist x (Y : Set X) ↔ x ∉ closure (Y : Set X) := by
  rw [lt_iff_le_and_ne, and_iff_right Metric.infDist_nonneg, ne_comm,
    ← infDist_submodule_eq_zero_iff]

private theorem infDist_submodule_smul_le (c : 𝕜) (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist (c • x) (Y : Set X) ≤ ‖c‖ * Metric.infDist x (Y : Set X) := by
  by_cases hc : c = 0
  · subst hc
    simp [Metric.infDist_zero_of_mem Y.zero_mem]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← inv_mul_le_iff₀ hpos]
    refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y hy ↦ ?_
    rw [inv_mul_le_iff₀ hpos]
    calc
      Metric.infDist (c • x) (Y : Set X) ≤ dist (c • x) (c • y) :=
        Metric.infDist_le_dist_of_mem (Y.smul_mem c hy)
      _ = ‖c • x - c • y‖ := dist_eq_norm _ _
      _ = ‖c • (x - y)‖ := by rw [smul_sub]
      _ = ‖c‖ * dist x y := by rw [norm_smul, dist_eq_norm]

/-- Positive homogeneity of the distance to a linear subspace under scalar multiplication. -/
theorem infDist_submodule_smul (c : 𝕜) (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist (c • x) (Y : Set X) = ‖c‖ * Metric.infDist x (Y : Set X) := by
  by_cases hc : c = 0
  · subst hc
    simp [Metric.infDist_zero_of_mem Y.zero_mem]
  · refine le_antisymm (infDist_submodule_smul_le c x Y) ?_
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hinv := infDist_submodule_smul_le c⁻¹ (c • x) Y
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ hpos).mp hinv

/-- Scaling property of the distance to a linear subspace under real scalar multiplication. -/
theorem infDist_submodule_real_smul (t : ℝ) (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist ((t : 𝕜) • x) (Y : Set X) = |t| * Metric.infDist x (Y : Set X) := by
  rw [infDist_submodule_smul, RCLike.norm_ofReal]

/-- Negation invariance of the distance to a linear subspace. -/
theorem infDist_submodule_neg (x : X) (Y : Submodule 𝕜 X) :
    Metric.infDist (-x) (Y : Set X) = Metric.infDist x (Y : Set X) := by
  simpa using infDist_submodule_smul (-1 : 𝕜) x Y

private theorem infDist_submodule_add_mem_le (x : X) {v : X} {Y : Submodule 𝕜 X} (hv : v ∈ Y) :
    Metric.infDist (x + v) (Y : Set X) ≤ Metric.infDist x (Y : Set X) := by
  refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y hy ↦ ?_
  calc
    Metric.infDist (x + v) (Y : Set X) ≤ dist (x + v) (y + v) :=
      Metric.infDist_le_dist_of_mem (Y.add_mem hy hv)
    _ = dist x y := dist_add_right x y v

/-- Translation invariance of the distance to a subspace by elements of the subspace. -/
theorem infDist_submodule_add_mem (x : X) {v : X} {Y : Submodule 𝕜 X} (hv : v ∈ Y) :
    Metric.infDist (x + v) (Y : Set X) = Metric.infDist x (Y : Set X) := by
  refine le_antisymm (infDist_submodule_add_mem_le x hv) ?_
  simpa [add_neg_cancel_right] using infDist_submodule_add_mem_le (x + v) (Y.neg_mem hv)

/-- Translation invariance of the distance to a subspace under subtraction by elements of the
subspace. -/
theorem infDist_submodule_sub_mem (x : X) {v : X} {Y : Submodule 𝕜 X} (hv : v ∈ Y) :
    Metric.infDist (x - v) (Y : Set X) = Metric.infDist x (Y : Set X) := by
  rw [sub_eq_add_neg]
  exact infDist_submodule_add_mem x (Y.neg_mem hv)

/-- Translation invariance of the distance to a subspace by elements of its topological
closure. -/
theorem infDist_submodule_add_mem_closure (x : X) {v : X} {Y : Submodule 𝕜 X}
    (hv : v ∈ closure (Y : Set X)) :
    Metric.infDist (x + v) (Y : Set X) = Metric.infDist x (closure (Y : Set X)) := by
  rw [← infDist_submodule_closure (x + v) Y]
  have hv' : v ∈ Y.topologicalClosure :=
    SetLike.mem_coe.mp (by rwa [Submodule.topologicalClosure_coe])
  simpa [Submodule.topologicalClosure_coe] using
    infDist_submodule_add_mem (Y := Y.topologicalClosure) x hv'

/-- Subadditivity of the distance to a linear subspace. -/
theorem infDist_submodule_add_le (x₁ x₂ : X) (Y : Submodule 𝕜 X) :
    Metric.infDist (x₁ + x₂) (Y : Set X) ≤
      Metric.infDist x₁ (Y : Set X) + Metric.infDist x₂ (Y : Set X) := by
  rw [← sub_le_iff_le_add]
  refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y₁ hy₁ ↦ ?_
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine (Metric.le_infDist ⟨0, Y.zero_mem⟩).mpr fun y₂ hy₂ ↦ ?_
  rw [sub_le_iff_le_add']
  calc
    Metric.infDist (x₁ + x₂) (Y : Set X) ≤ dist (x₁ + x₂) (y₁ + y₂) :=
      Metric.infDist_le_dist_of_mem (Y.add_mem hy₁ hy₂)
    _ = ‖(x₁ - y₁) + (x₂ - y₂)‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    _ ≤ ‖x₁ - y₁‖ + ‖x₂ - y₂‖ := norm_add_le _ _
    _ = dist x₁ y₁ + dist x₂ y₂ := by simp [dist_eq_norm]

/-- Reverse triangle inequality for the distance to a linear subspace with additive right-hand
side. -/
theorem abs_infDist_submodule_sub_le_infDist_add (x₁ x₂ : X) (Y : Submodule 𝕜 X) :
    |Metric.infDist x₁ (Y : Set X) - Metric.infDist x₂ (Y : Set X)| ≤
      Metric.infDist (x₁ + x₂) (Y : Set X) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := infDist_submodule_add_le (x₁ + x₂) (-x₂) Y
    rw [add_neg_cancel_right, infDist_submodule_neg] at h
    linarith
  · have h := infDist_submodule_add_le (x₁ + x₂) (-x₁) Y
    have hx₂ : x₁ + x₂ + -x₁ = x₂ := by abel
    rw [hx₂, infDist_submodule_neg] at h
    linarith

/-- One-Lipschitz bound for the distance to a linear subspace. -/
theorem abs_infDist_submodule_sub_le_norm_sub (x₁ x₂ : X) (Y : Submodule 𝕜 X) :
    |Metric.infDist x₁ (Y : Set X) - Metric.infDist x₂ (Y : Set X)| ≤ ‖x₁ - x₂‖ := by
  calc
    |Metric.infDist x₁ (Y : Set X) - Metric.infDist x₂ (Y : Set X)|
      = |Metric.infDist x₁ (Y : Set X) - Metric.infDist (-x₂) (Y : Set X)| := by
        rw [infDist_submodule_neg]
    _ ≤ Metric.infDist (x₁ + -x₂) (Y : Set X) :=
        abs_infDist_submodule_sub_le_infDist_add x₁ (-x₂) Y
    _ ≤ ‖x₁ + -x₂‖ := infDist_submodule_le_norm (x₁ + -x₂) Y
    _ = ‖x₁ - x₂‖ := by rw [sub_eq_add_neg]

/-- Continuity of the distance function `x ↦ Metric.infDist x (Y : Set X)`. -/
theorem continuous_infDist_submodule (Y : Submodule 𝕜 X) :
    Continuous (fun x : X ↦ Metric.infDist x (Y : Set X)) :=
  Metric.continuous_infDist_pt (Y : Set X)

/-- Continuity of the distance to `Y` along a real line `t ↦ x + (t : 𝕜) • y`. -/
theorem continuous_infDist_add_smul (x y : X) (Y : Submodule 𝕜 X) :
    Continuous (fun t : ℝ ↦ Metric.infDist (x + (t : 𝕜) • y) (Y : Set X)) :=
  (continuous_infDist_submodule Y).comp
    (continuous_const.add (RCLike.continuous_ofReal.smul continuous_const))

private theorem abs_mul_infDist_sub_le_infDist_add_smul (x y : X) (Y : Submodule 𝕜 X) (t : ℝ) :
    |t| * Metric.infDist y (Y : Set X) - Metric.infDist x (Y : Set X) ≤
      Metric.infDist (x + (t : 𝕜) • y) (Y : Set X) := by
  have h := abs_infDist_submodule_sub_le_infDist_add ((t : 𝕜) • y) x Y
  rw [infDist_submodule_real_smul, add_comm ((t : 𝕜) • y) x] at h
  exact (le_abs_self _).trans h

/-- Coercivity at `+∞`: if `y ∉ closure (Y : Set X)`, then the distance from `x + (t : 𝕜) • y`
to `Y` tends to `+∞` as `t → +∞`. -/
theorem tendsto_infDist_add_smul_atTop (x : X) {y : X} {Y : Submodule 𝕜 X}
    (hy : y ∉ closure (Y : Set X)) :
    Filter.Tendsto (fun t : ℝ ↦ Metric.infDist (x + (t : 𝕜) • y) (Y : Set X))
      Filter.atTop Filter.atTop := by
  have hc : 0 < Metric.infDist y (Y : Set X) := (infDist_submodule_pos_iff y Y).mpr hy
  have hlin : Filter.Tendsto (fun t : ℝ ↦ t * Metric.infDist y (Y : Set X) -
      Metric.infDist x (Y : Set X)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.atTop_mul_const hc).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [abs_of_nonneg ht] using abs_mul_infDist_sub_le_infDist_add_smul x y Y t

/-- Coercivity at `-∞`: if `y ∉ closure (Y : Set X)`, then the distance from `x + (t : 𝕜) • y`
to `Y` tends to `+∞` as `t → -∞`. -/
theorem tendsto_infDist_add_smul_atBot (x : X) {y : X} {Y : Submodule 𝕜 X}
    (hy : y ∉ closure (Y : Set X)) :
    Filter.Tendsto (fun t : ℝ ↦ Metric.infDist (x + (t : 𝕜) • y) (Y : Set X))
      Filter.atBot Filter.atTop := by
  have hc : 0 < Metric.infDist y (Y : Set X) := (infDist_submodule_pos_iff y Y).mpr hy
  have hlin : Filter.Tendsto (fun t : ℝ ↦ (-t) * Metric.infDist y (Y : Set X) -
      Metric.infDist x (Y : Set X)) Filter.atBot Filter.atTop :=
    (Filter.tendsto_neg_atBot_atTop.atTop_mul_const hc).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atBot ?_ hlin
  filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
  simpa [abs_of_nonpos ht] using abs_mul_infDist_sub_le_infDist_add_smul x y Y t

/-- Intermediate-value distance attainment along a ray: if `y ∉ closure (Y : Set X)` and
`Metric.infDist x (Y : Set X) ≤ r`, then there exists `t ≥ 0` with
`Metric.infDist (x + (t : 𝕜) • y) (Y : Set X) = r`. -/
theorem exists_infDist_add_smul_eq (x : X) {y : X} {Y : Submodule 𝕜 X}
    (hy : y ∉ closure (Y : Set X)) {r : ℝ} (hr : Metric.infDist x (Y : Set X) ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ Metric.infDist (x + (t : 𝕜) • y) (Y : Set X) = r := by
  let f : ℝ → ℝ := fun t ↦ Metric.infDist (x + (t : 𝕜) • y) (Y : Set X)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_infDist_add_smul x y Y).continuousOn
  have hf_top : Filter.Tendsto f Filter.atTop Filter.atTop :=
    tendsto_infDist_add_smul_atTop x hy
  have hr_mem : r ∈ Set.Ici (f 0) := by
    simpa [f] using hr
  rcases intermediate_value_Ici hf_cont hf_top hr_mem with ⟨t, ht, hft⟩
  exact ⟨t, ht, hft⟩

/-- If `Y₁ < Y₂` and every element of `Y₂` has a best approximation in `Y₁`, then there exists
`y ∈ Y₂ \ Y₁` attaining its norm as its distance to `Y₁`. -/
theorem exists_norm_eq_infDist_of_isProximinal {Y₁ Y₂ : Submodule 𝕜 X} (hY : Y₁ < Y₂)
    (hprox : ∀ x ∈ Y₂, (NormedSpace.metricProjSet (Y₁ : Set X) x).Nonempty) :
    ∃ y ∈ Y₂, y ∉ Y₁ ∧ Metric.infDist y (Y₁ : Set X) = ‖y‖ := by
  have hnotle : ¬ Y₂ ≤ Y₁ := not_le_of_gt hY
  rcases IsConcreteLE.not_le_iff_exists.mp hnotle with ⟨x, hxY₂, hxY₁⟩
  rcases hprox x hxY₂ with ⟨v, hv⟩
  rw [NormedSpace.mem_metricProjSet_iff_norm_sub_eq_infDist] at hv
  rcases hv with ⟨hvY₁, hnorm⟩
  refine ⟨x - v, Y₂.sub_mem hxY₂ (hY.le hvY₁), ?_, ?_⟩
  · intro hsub
    have hx : x = (x - v) + v := by abel
    rw [hx] at hxY₁
    exact hxY₁ (Y₁.add_mem hsub hvY₁)
  · rw [infDist_submodule_sub_mem x hvY₁, hnorm]

/-- In a reflexive seminormed space over `RCLike 𝕜`, whenever `Y₁ < Y₂` and `Y₁` is closed, there
exists `y ∈ Y₂ \ Y₁` satisfying `Metric.infDist y (Y₁ : Set X) = ‖y‖`. -/
theorem exists_norm_eq_infDist_of_reflexive
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {Y₁ Y₂ : Submodule 𝕜 X} (hY₁ : IsClosed (Y₁ : Set X)) (hY : Y₁ < Y₂) :
    ∃ y ∈ Y₂, y ∉ Y₁ ∧ Metric.infDist y (Y₁ : Set X) = ‖y‖ := by
  have hprox : NormedSpace.IsProximinal (Y₁ : Set X) :=
    Submodule.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual Y₁ hY₁ hX
  exact exists_norm_eq_infDist_of_isProximinal hY fun x _ ↦
    (NormedSpace.isProximinal_def (Y₁ : Set X)).mp hprox x

end SubspaceDistance

end Papers.arxiv_2509_16344
