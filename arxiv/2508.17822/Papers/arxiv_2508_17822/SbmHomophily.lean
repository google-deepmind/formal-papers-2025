module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
public import Papers.arxiv_2508_17822.Defs
import Papers.arxiv_2508_17822.PoissonAndEnsembles
import Papers.arxiv_2508_17822.OptimalConnectivity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# SBM Lifting, Expected Operators, and Sparse Geodesic Entry Bounds

This module formalizes the block-matrix lifting, confusion-matrix trace reduction, SBM expected
operator algebra, and general sparse-ensemble off-diagonal entrywise matrix-power bounds used for
the SBM higher-order homophily analysis of Rubin, Loomba, and Jones, *Limits of message passing
for node classification: How class-bottlenecks restrict signal-to-noise ratio*
(`arXiv:2508.17822v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Empirical class proportions, confusion-matrix lifting, and SBM expected matrix powers**:
   - `empClassProp`, `liftBlockMatrix`, `sbmBlockExpectedAdj`, `liftClassDiag`,
     `sbmDampedDiagVec`.
   - `weightedHomophily_liftBlockMatrix_eq_trace`, `totalConnectivity_liftBlockMatrix_eq`,
     `pow_sbmBlockNormOp_eq_lift`, `expectedAdjMatrix_sbmEdgeProb_apply_of_ne`,
     `expectedDegreeVec_sbmEdgeProb_apply`, `expectedMeanDegree_sbmEdgeProb`,
     `pow_sbmBlockExpectedAdj_eq`.
2. **General sparse-ensemble off-diagonal power entry bounds**:
   - `sparse_edist_prob_le_all` and unconditional `sparse_offdiag_pow_general_le` (combined with
     `SbmBounds.lean` and `PlantedPartition.lean` for `theorem:sbm_higher_order_homophily`,
     `lemma:sbm_homophily`, and `lemma:planted_partition_connectivity`).

## Source correspondence

`main.tex`:
- Block-matrix lifting & SBM confusion-matrix trace identities (`L1849`, `L1908–1911`,
  `L1964`, `L1974–1986`).
- Geodesic-boundary and subboundary entrywise bounds used in `theorem:sbm_higher_order_homophily`
  (`L1315–1329`, `L1945–1994`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators NNReal Topology unitInterval

namespace Papers.arxiv_2508_17822

/-! ### 1. Empirical Class Proportions, Block-Matrix Lifting, and SBM Algebra -/

section BlockMatrixLifting

/-- Empirical class proportion `empClassProp label u = |V|⁻¹ ∑ i, δ_{label i, u}`. -/
noncomputable def empClassProp {V κ : Type*} [Fintype V] [DecidableEq κ]
    (label : V → κ) (u : κ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, kroneckerDelta (label i) u

theorem empClassProp_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (label : V → κ) (u : κ) :
    empClassProp label u = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, kroneckerDelta (label i) u := by
  unfold empClassProp; rfl

theorem empClassProp_nonneg {V κ : Type*} [Fintype V] [DecidableEq κ]
    (label : V → κ) (u : κ) : 0 ≤ empClassProp label u := by
  rw [empClassProp_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ kroneckerDelta_nonneg _ _)

/-- Empirical class proportions sum to `1` over any finite label type on a nonempty vertex set. -/
theorem sum_empClassProp_eq_one {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [Nonempty V] (label : V → κ) : ∑ u : κ, empClassProp label u = 1 := by
  simp_rw [empClassProp_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i : V, ∑ u : κ, kroneckerDelta (label i) u = 1 := fun i ↦ by
    rw [Finset.sum_eq_single (label i)
      (fun u _ hu ↦ kroneckerDelta_apply_ne (Ne.symm hu))
      (fun hmem ↦ absurd (Finset.mem_univ (label i)) hmem), kroneckerDelta_apply_eq]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Confusion matrix entries are nonnegative. -/
theorem confusionMatrix_nonneg {V κ : Type*} [Fintype V] [DecidableEq κ]
    (y yHat : V → κ) (u v : κ) : 0 ≤ confusionMatrix y yHat u v := by
  rw [confusionMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (kroneckerDelta_nonneg _ _) (kroneckerDelta_nonneg _ _))

/-- Summing row `u` of `confusionMatrix y yHat` recovers `empClassProp yHat u`. -/
theorem sum_confusionMatrix_row {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (y yHat : V → κ) (u : κ) :
    ∑ v : κ, confusionMatrix y yHat u v = empClassProp yHat u := by
  simp_rw [confusionMatrix_apply, ← Finset.mul_sum, empClassProp_def]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  have h1 : ∑ v : κ, kroneckerDelta (y i) v = 1 := by
    rw [Finset.sum_eq_single (y i)
      (fun v _ hv ↦ kroneckerDelta_apply_ne (Ne.symm hv))
      (fun hmem ↦ absurd (Finset.mem_univ (y i)) hmem), kroneckerDelta_apply_eq]
  rw [h1, mul_one]

/-- Total sum of all entries of `confusionMatrix y yHat` is `1` on a nonempty vertex set. -/
theorem sum_confusionMatrix_eq_one {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [Nonempty V] (y yHat : V → κ) :
    ∑ u : κ, ∑ v : κ, confusionMatrix y yHat u v = 1 := by
  simp_rw [sum_confusionMatrix_row, sum_empClassProp_eq_one]

/-- Block-lifted vertex matrix `(|V|⁻¹ M (label i) (label j))_{i, j}`. -/
noncomputable def liftBlockMatrix {V κ : Type*} [Fintype V] (M : Matrix κ κ ℝ) (label : V → κ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ (Fintype.card V : ℝ)⁻¹ * M (label i) (label j)

theorem liftBlockMatrix_def {V κ : Type*} [Fintype V] (M : Matrix κ κ ℝ) (label : V → κ) :
    liftBlockMatrix M label =
      Matrix.of fun i j ↦ (Fintype.card V : ℝ)⁻¹ * M (label i) (label j) := by
  unfold liftBlockMatrix; rfl

@[simp]
theorem liftBlockMatrix_apply {V κ : Type*} [Fintype V] (M : Matrix κ κ ℝ) (label : V → κ)
    (i j : V) :
    liftBlockMatrix M label i j = (Fintype.card V : ℝ)⁻¹ * M (label i) (label j) := by
  rw [liftBlockMatrix_def, Matrix.of_apply]

/-- Weighted homophily of `liftBlockMatrix M yHat` w.r.t. `y` equals the confusion-matrix trace
`Tr(Cᵀ M C)` (`main.tex:1908–1911`, `L1974–1978`). -/
theorem weightedHomophily_liftBlockMatrix_eq_trace {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] (M : Matrix κ κ ℝ) (y yHat : V → κ) :
    weightedHomophily (liftBlockMatrix M yHat) y =
      ((confusionMatrix y yHat)ᵀ * M * confusionMatrix y yHat).trace := by
  rw [weightedHomophily_def, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdelta : ∀ i j : V,
      kroneckerDelta (y i) (y j) = ∑ w : κ, kroneckerDelta (y i) w * kroneckerDelta (y j) w := by
    intro i j
    rw [Finset.sum_eq_single (y i)
      (fun w _ hw ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hw), zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ (y i)) hmem), kroneckerDelta_apply_eq, one_mul,
      kroneckerDelta_comm (y j) (y i)]
  have hdecomp : ∀ i j : V,
      (Fintype.card V : ℝ)⁻¹ * liftBlockMatrix M yHat i j * kroneckerDelta (y i) (y j) =
        ∑ w : κ, ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w)) *
            M u v *
            ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat j) v * kroneckerDelta (y j) w)) := by
    intro i j
    rw [liftBlockMatrix_apply, hdelta i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (yHat i)
      (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [kroneckerDelta_apply_ne (Ne.symm hu)]; ring)
      (fun hmem ↦ absurd (Finset.mem_univ (yHat i)) hmem),
      Finset.sum_eq_single (yHat j)
      (fun v _ hv ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hv)]; ring)
      (fun hmem ↦ absurd (Finset.mem_univ (yHat j)) hmem),
      kroneckerDelta_apply_eq, kroneckerDelta_apply_eq]
    ring
  have hlhs : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, liftBlockMatrix M yHat i j *
        kroneckerDelta (y i) (y j) = ∑ w : κ, ∑ u : κ, ∑ v : κ,
      confusionMatrix y yHat u w * M u v * confusionMatrix y yHat v w := by
    have hmul : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, liftBlockMatrix M yHat i j *
          kroneckerDelta (y i) (y j) = ∑ i : V, ∑ j : V,
          (Fintype.card V : ℝ)⁻¹ * liftBlockMatrix M yHat i j * kroneckerDelta (y i) (y j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    calc ∑ i : V, ∑ j : V,
          (Fintype.card V : ℝ)⁻¹ * liftBlockMatrix M yHat i j * kroneckerDelta (y i) (y j)
        = ∑ i : V, ∑ j : V, ∑ w : κ, ∑ u : κ, ∑ v : κ,
            ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w)) *
              M u v *
            ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat j) v * kroneckerDelta (y j) w)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hdecomp i j
      _ = ∑ w : κ, ∑ u : κ, ∑ v : κ, ∑ i : V, ∑ j : V,
            ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w)) *
              M u v *
            ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat j) v * kroneckerDelta (y j) w)) := by
          simp_rw [Finset.sum_comm (s := (Finset.univ : Finset V))
            (t := (Finset.univ : Finset κ))]
      _ = ∑ w : κ, ∑ u : κ, ∑ v : κ,
            confusionMatrix y yHat u w * M u v * confusionMatrix y yHat v w := by
          refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun v _ ↦ ?_
          have hbi : (∑ i : V, (Fintype.card V : ℝ)⁻¹ *
              (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w)) =
              confusionMatrix y yHat u w := by
            rw [← Finset.mul_sum, ← confusionMatrix_apply]
          have hbj : (∑ j : V, (Fintype.card V : ℝ)⁻¹ *
              (kroneckerDelta (yHat j) v * kroneckerDelta (y j) w)) =
              confusionMatrix y yHat v w := by
            rw [← Finset.mul_sum, ← confusionMatrix_apply]
          have houter : ∀ i : V, (∑ j : V,
              (Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w) *
                M u v * ((Fintype.card V : ℝ)⁻¹ *
                (kroneckerDelta (yHat j) v * kroneckerDelta (y j) w))) =
              ((Fintype.card V : ℝ)⁻¹ * (kroneckerDelta (yHat i) u * kroneckerDelta (y i) w)) *
                (M u v * confusionMatrix y yHat v w) := fun i ↦ by
            rw [← hbj, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [Finset.sum_congr rfl fun i _ ↦ houter i, ← Finset.sum_mul, hbi]; ring
  rw [hlhs]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  calc
    (∑ u : κ, ∑ v : κ, confusionMatrix y yHat u w * M u v * confusionMatrix y yHat v w)
        = ∑ v : κ, ∑ u : κ, confusionMatrix y yHat u w * M u v * confusionMatrix y yHat v w :=
          Finset.sum_comm
    _ = ∑ v : κ, (∑ u : κ, (confusionMatrix y yHat)ᵀ w u * M u v) * confusionMatrix y yHat v w :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.transpose_apply]
    _ = (((confusionMatrix y yHat)ᵀ * M) * confusionMatrix y yHat) w w := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.mul_apply]

/-- Total connectivity of `liftBlockMatrix M yHat` equals `∑ u v, empClassProp yHat u * M u v *
empClassProp yHat v`. -/
theorem totalConnectivity_liftBlockMatrix_eq {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] (M : Matrix κ κ ℝ) (yHat : V → κ) :
    totalConnectivity (liftBlockMatrix M yHat) =
      ∑ u : κ, ∑ v : κ, empClassProp yHat u * M u v * empClassProp yHat v := by
  rw [totalConnectivity_def]
  have h1 : ∀ i j : V,
      liftBlockMatrix M yHat i j =
        ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            kroneckerDelta (yHat j) v := fun i j ↦ by
    rw [liftBlockMatrix_apply, Finset.sum_eq_single (yHat i)
      (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [kroneckerDelta_apply_ne (Ne.symm hu)]; ring)
      (fun hmem ↦ absurd (Finset.mem_univ (yHat i)) hmem),
      Finset.sum_eq_single (yHat j)
      (fun v _ hv ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hv)]; ring)
      (fun hmem ↦ absurd (Finset.mem_univ (yHat j)) hmem),
      kroneckerDelta_apply_eq, kroneckerDelta_apply_eq]; ring
  have hlhs_eq :
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ∑ j : V, liftBlockMatrix M yHat i j =
        ∑ i : V, ∑ j : V, ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h1 i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hlhs_eq]
  have hswap :
      (∑ i : V, ∑ j : V, ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v)) =
        ∑ u : κ, ∑ v : κ, ∑ i : V, ∑ j : V,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : V,
        ∑ i : V, ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) =
          ∑ u : κ, ∑ v : κ, ∑ i : V,
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
              ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) := fun j ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    have hinner_sum :
        (∑ j : V, ∑ i : V, ∑ u : κ, ∑ v : κ,
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v)) =
          ∑ j : V, ∑ u : κ, ∑ v : κ, ∑ i : V,
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * M u v *
              ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) :=
      Finset.sum_congr rfl fun j _ ↦ hinner j
    rw [hinner_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hui : (∑ i : V, (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) =
      empClassProp yHat u := by rw [← Finset.mul_sum, ← empClassProp_def]
  have hvj : (∑ j : V, (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) =
      empClassProp yHat v := by rw [← Finset.mul_sum, ← empClassProp_def]
  have hinner_j : ∀ i : V,
      (∑ j : V,
        (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u * M u v *
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v)) =
        ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) * (M u v * empClassProp yHat v) :=
    fun i ↦ by
      calc
        (∑ j : V,
          (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u * M u v *
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v))
            = ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) *
                (M u v * ∑ j : V, (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) *
              (M u v * empClassProp yHat v) := by rw [hvj]
  calc
    (∑ i : V, ∑ j : V,
        (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u * M u v *
          ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v))
        = ∑ i : V,
            ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) *
              (M u v * empClassProp yHat v) :=
          Finset.sum_congr rfl fun i _ ↦ hinner_j i
    _ = (∑ i : V, (Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat i) u) *
          (M u v * empClassProp yHat v) :=
        (Finset.sum_mul Finset.univ _ (M u v * empClassProp yHat v)).symm
    _ = empClassProp yHat u * M u v * empClassProp yHat v := by rw [hui]; ring

/-- Idealized SBM expected adjacency matrix `(|V|⁻¹ B (yHat i) (yHat j))_{i, j}` including diagonal
terms `i = j` (agrees with `expectedAdjMatrix` off-diagonal when `0 ≤ B / n ≤ 1`). -/
noncomputable def sbmBlockExpectedAdj {V κ : Type*} [Fintype V]
    (B : Matrix κ κ ℝ) (yHat : V → κ) : Matrix V V ℝ :=
  liftBlockMatrix B yHat

theorem sbmBlockExpectedAdj_def {V κ : Type*} [Fintype V] (B : Matrix κ κ ℝ) (yHat : V → κ) :
    sbmBlockExpectedAdj B yHat = liftBlockMatrix B yHat := by
  unfold sbmBlockExpectedAdj; rfl

theorem sbmBlockExpectedAdj_apply {V κ : Type*} [Fintype V] (B : Matrix κ κ ℝ) (yHat : V → κ)
    (i j : V) :
    sbmBlockExpectedAdj B yHat i j = (Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j) :=
  liftBlockMatrix_apply B yHat i j

/-- Multiplication identity for block-lifted matrices when empirical class counts equal `π`. -/
theorem liftBlockMatrix_mul_liftBlockMatrix {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (M N : Matrix κ κ ℝ) (π : κ → ℝ) (yHat : V → κ)
    (hπ : ∀ u : κ, empClassProp yHat u = π u) :
    liftBlockMatrix M yHat * liftBlockMatrix N yHat =
      liftBlockMatrix (M * sbmPiMat π * N) yHat := by
  ext i j
  have h1 : ∀ l : V, liftBlockMatrix M yHat i l * liftBlockMatrix N yHat l j =
      (Fintype.card V : ℝ)⁻¹ * ∑ w : κ,
        kroneckerDelta (yHat l) w * M (yHat i) w * ((Fintype.card V : ℝ)⁻¹ * N w (yHat j)) := by
    intro l
    rw [liftBlockMatrix_apply, liftBlockMatrix_apply, Finset.sum_eq_single (yHat l)
      (fun w _ hw ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hw), zero_mul, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ (yHat l)) hmem), kroneckerDelta_apply_eq, one_mul]
    ring
  have hw : ∀ w : κ, ∑ l : V, kroneckerDelta (yHat l) w * M (yHat i) w *
      ((Fintype.card V : ℝ)⁻¹ * N w (yHat j)) = M (yHat i) w * π w * N w (yHat j) := by
    intro w
    have hπw := hπ w
    rw [empClassProp_def] at hπw
    rw [← hπw, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Matrix.mul_apply]
  calc
    ∑ l : V, liftBlockMatrix M yHat i l * liftBlockMatrix N yHat l j
        = ∑ l : V, (Fintype.card V : ℝ)⁻¹ * ∑ w : κ,
          kroneckerDelta (yHat l) w * M (yHat i) w * ((Fintype.card V : ℝ)⁻¹ * N w (yHat j)) :=
        Finset.sum_congr rfl fun l _ ↦ h1 l
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ w : κ, ∑ l : V,
          kroneckerDelta (yHat l) w * M (yHat i) w * ((Fintype.card V : ℝ)⁻¹ * N w (yHat j)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Fintype.card V : ℝ)⁻¹ * ∑ w : κ, M (yHat i) w * π w * N w (yHat j) := by
        congr 1; exact Finset.sum_congr rfl fun w _ ↦ hw w
    _ = (Fintype.card V : ℝ)⁻¹ * ((M * sbmPiMat π) * N) (yHat i) (yHat j) := by
        congr 1; rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ ↦ by rw [sbmPiMat_def, Matrix.mul_diagonal]
    _ = liftBlockMatrix (M * sbmPiMat π * N) yHat i j := by
        rw [liftBlockMatrix_apply]

/-- Diagonal `V × V` matrix `diag(d (yHat i))` lifted from a class vector `d : κ → ℝ`. -/
def liftClassDiag {V κ : Type*} [DecidableEq V] (d : κ → ℝ) (yHat : V → κ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ d (yHat i)

theorem liftClassDiag_def {V κ : Type*} [DecidableEq V] (d : κ → ℝ) (yHat : V → κ) :
    liftClassDiag d yHat = Matrix.diagonal fun i ↦ d (yHat i) := by
  unfold liftClassDiag; rfl

@[simp]
theorem liftClassDiag_apply_self {V κ : Type*} [DecidableEq V] (d : κ → ℝ) (yHat : V → κ)
    (i : V) : liftClassDiag d yHat i i = d (yHat i) := by
  simp [liftClassDiag_def]

@[simp]
theorem liftClassDiag_apply_of_ne {V κ : Type*} [DecidableEq V] (d : κ → ℝ) (yHat : V → κ)
    {i j : V} (hij : i ≠ j) : liftClassDiag d yHat i j = 0 := by
  simp [liftClassDiag_def, hij]

theorem liftClassDiag_mul_liftBlockMatrix {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] (d : κ → ℝ) (M : Matrix κ κ ℝ) (yHat : V → κ) :
    liftClassDiag d yHat * liftBlockMatrix M yHat =
      liftBlockMatrix (Matrix.diagonal d * M) yHat := by
  ext i j
  rw [liftClassDiag_def, Matrix.diagonal_mul, liftBlockMatrix_apply, liftBlockMatrix_apply,
    Matrix.diagonal_mul]
  ring

theorem liftBlockMatrix_mul_liftClassDiag {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] (M : Matrix κ κ ℝ) (d : κ → ℝ) (yHat : V → κ) :
    liftBlockMatrix M yHat * liftClassDiag d yHat =
      liftBlockMatrix (M * Matrix.diagonal d) yHat := by
  ext i j
  rw [liftClassDiag_def, Matrix.mul_diagonal, liftBlockMatrix_apply, liftBlockMatrix_apply,
    Matrix.mul_diagonal]
  ring

/-- Idealized SBM symmetric normalized expected matrix power (`main.tex:1964`, exact):
`(D_{yHat}^{-1/2} E_blk[A] D_{yHat}^{-1/2}) ^ r = liftBlockMatrix (Π⁻¹/² Bhat^r Π⁻¹/²) yHat`
for `1 ≤ r` when empirical class proportions equal `π` (`∀ u, 0 < π u`). -/
theorem pow_sbmBlockNormOp_eq_lift {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (hπ_pos : ∀ u, 0 < π u) (yHat : V → κ)
    (hπ : ∀ u : κ, empClassProp yHat u = π u) :
    ∀ {r : ℕ}, 1 ≤ r →
      (liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat *
          sbmBlockExpectedAdj B yHat *
          liftClassDiag (fun u ↦ (Real.sqrt (sbmDegreeVec B π u))⁻¹) yHat) ^ r =
        liftBlockMatrix
          (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ r * sbmPiInvSqrtMat π) yHat
  | 0, hr => absurd hr (by omega)
  | 1, _ => by
      rw [pow_one, pow_one, sbmBlockExpectedAdj_def, liftClassDiag_mul_liftBlockMatrix,
        liftBlockMatrix_mul_liftClassDiag]
      congr 1
      ext u v
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (Real.sqrt (sbmDegreeVec B π u))⁻¹ * B u v * (Real.sqrt (sbmDegreeVec B π v))⁻¹ =
        ((sbmPiInvSqrtMat π * normalizedBlockMatrix B π) * sbmPiInvSqrtMat π) u v
      rw [sbmPiInvSqrtMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
        normalizedBlockMatrix_apply]
      have hsu : Real.sqrt (π u) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos u)).ne'
      have hsv : Real.sqrt (π v) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos v)).ne'
      field_simp [hsu, hsv]
  | r + 2, _ => by
      have ih := pow_sbmBlockNormOp_eq_lift B π hπ_pos yHat hπ (Nat.le_add_left 1 r)
      have h1 := pow_sbmBlockNormOp_eq_lift B π hπ_pos yHat hπ (r := 1) le_rfl
      rw [pow_succ, ih]
      conv_lhs => rhs; rw [← pow_one (liftClassDiag _ yHat * sbmBlockExpectedAdj B yHat *
        liftClassDiag _ yHat), h1]
      rw [liftBlockMatrix_mul_liftBlockMatrix _ _ π yHat hπ]
      congr 1
      have hmid : sbmPiInvSqrtMat π * sbmPiMat π * sbmPiInvSqrtMat π = 1 := by
        rw [sbmPiInvSqrtMat_def, sbmPiMat_def, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        ext u
        have hsne : Real.sqrt (π u) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos u)).ne'
        field_simp [hsne]
        exact (Real.sq_sqrt (hπ_pos u).le).symm
      calc
        (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ (r + 1) * sbmPiInvSqrtMat π) *
            sbmPiMat π *
            (sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ 1 * sbmPiInvSqrtMat π)
            = sbmPiInvSqrtMat π *
                (normalizedBlockMatrix B π ^ (r + 1) *
                  (sbmPiInvSqrtMat π * sbmPiMat π * sbmPiInvSqrtMat π) *
                  normalizedBlockMatrix B π) * sbmPiInvSqrtMat π := by
              rw [pow_one]; simp only [Matrix.mul_assoc]
        _ = sbmPiInvSqrtMat π * normalizedBlockMatrix B π ^ (r + 2) * sbmPiInvSqrtMat π := by
              rw [hmid, Matrix.mul_one, ← pow_succ]

/-- Off-diagonal equality between `expectedAdjMatrix (sbmEdgeProb B hB yHat n)` and
`sbmBlockExpectedAdj B yHat` when `0 ≤ B / n ≤ 1` and `n = Fintype.card V`. -/
theorem expectedAdjMatrix_sbmEdgeProb_apply_of_ne {V κ : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix κ κ ℝ} (hB : B.IsSymm) (yHat : V → κ) {n : ℕ} (hn : Fintype.card V = n)
    (h0 : ∀ u v, 0 ≤ B u v / (n : ℝ)) (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1)
    {i j : V} (hij : i ≠ j) :
    expectedAdjMatrix (sbmEdgeProb B hB yHat n) i j = sbmBlockExpectedAdj B yHat i j := by
  rw [expectedAdjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij, sbmEdgeProb_apply,
    sbmBlockExpectedAdj_apply, hn]
  have hmem : (Set.projIcc (0 : ℝ) 1 zero_le_one (B (yHat i) (yHat j) / (n : ℝ)) : ℝ) =
      B (yHat i) (yHat j) / (n : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h0 _ _, h1 _ _⟩)
  rw [hmem, div_eq_inv_mul]

/-- Exact relation between `expectedDegreeVec (sbmEdgeProb B hB yHat n) i` and the SBM class-wise
degree `sbmDegreeVec B π (yHat i)` when empirical class proportions equal `π`. -/
theorem expectedDegreeVec_sbmEdgeProb_apply {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm) (π : κ → ℝ) (yHat : V → κ) {n : ℕ}
    (hn : Fintype.card V = n) (h0 : ∀ u v, 0 ≤ B u v / (n : ℝ))
    (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1) (hπ : ∀ u, empClassProp yHat u = π u) (i : V) :
    expectedDegreeVec (sbmEdgeProb B hB yHat n) i =
      sbmDegreeVec B π (yHat i) - B (yHat i) (yHat i) / (n : ℝ) := by
  rw [expectedDegreeVec_apply]
  have hsum :
      ∑ j : V, expectedAdjMatrix (sbmEdgeProb B hB yHat n) i j =
        (∑ j : V, sbmBlockExpectedAdj B yHat i j) - sbmBlockExpectedAdj B yHat i i := by
    have hdiag0 : expectedAdjMatrix (sbmEdgeProb B hB yHat n) i i = 0 := by
      simp
    have h_eq :
        ∑ j ∈ Finset.univ.erase i, expectedAdjMatrix (sbmEdgeProb B hB yHat n) i j =
          ∑ j ∈ Finset.univ.erase i, sbmBlockExpectedAdj B yHat i j :=
      Finset.sum_congr rfl fun j hj ↦
        expectedAdjMatrix_sbmEdgeProb_apply_of_ne hB yHat hn h0 h1
          (Finset.ne_of_mem_erase hj).symm
    have hs1 := Finset.add_sum_erase Finset.univ
      (fun j ↦ expectedAdjMatrix (sbmEdgeProb B hB yHat n) i j) (Finset.mem_univ i)
    have hs2 := Finset.add_sum_erase Finset.univ
      (fun j ↦ sbmBlockExpectedAdj B yHat i j) (Finset.mem_univ i)
    rw [hdiag0, zero_add, h_eq] at hs1
    linarith
  rw [hsum, sbmBlockExpectedAdj_apply, hn]
  have hrow : ∑ j : V, sbmBlockExpectedAdj B yHat i j = sbmDegreeVec B π (yHat i) := by
    simp_rw [sbmBlockExpectedAdj_apply]
    have hj : ∀ j : V, (Fintype.card V : ℝ)⁻¹ * B (yHat i) (yHat j) =
        ∑ v : κ, B (yHat i) v * ((Fintype.card V : ℝ)⁻¹ * kroneckerDelta (yHat j) v) := fun j ↦ by
      rw [Finset.sum_eq_single (yHat j)
        (fun v _ hv ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hv)]; ring)
        (fun hmem ↦ absurd (Finset.mem_univ (yHat j)) hmem), kroneckerDelta_apply_eq]; ring
    simp_rw [hj]
    rw [Finset.sum_comm, sbmDegreeVec_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← empClassProp_def, hπ v]
  rw [hrow, div_eq_inv_mul]

/-- Exact mean expected degree of `sbmEdgeProb B hB yHat n` in terms of `sbmMeanDegree B π`. -/
theorem expectedMeanDegree_sbmEdgeProb {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB : B.IsSymm) (π : κ → ℝ) (yHat : V → κ) {n : ℕ}
    (hn : Fintype.card V = n) (hn_pos : 0 < n) (h0 : ∀ u v, 0 ≤ B u v / (n : ℝ))
    (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1) (hπ : ∀ u, empClassProp yHat u = π u) :
    expectedMeanDegree (sbmEdgeProb B hB yHat n) =
      sbmMeanDegree B π - (n : ℝ)⁻¹ * ∑ u : κ, π u * B u u := by
  rw [expectedMeanDegree_def, hn]
  simp_rw [expectedDegreeVec_sbmEdgeProb_apply hB π yHat hn h0 h1 hπ, Finset.sum_sub_distrib,
    mul_sub]
  congr 1
  · have hdeg_sum : ∑ i : V, sbmDegreeVec B π (yHat i) =
        ∑ u : κ, sbmDegreeVec B π u * ∑ i : V, kroneckerDelta (yHat i) u := by
      have hpt : ∀ i : V, sbmDegreeVec B π (yHat i) =
          ∑ u : κ, sbmDegreeVec B π u * kroneckerDelta (yHat i) u := fun i ↦ by
        rw [Finset.sum_eq_single (yHat i)
          (fun u _ hu ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hu), mul_zero])
          (fun hmem ↦ absurd (Finset.mem_univ (yHat i)) hmem), kroneckerDelta_apply_eq, mul_one]
      simp_rw [hpt]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hdeg_sum, Finset.mul_sum, sbmMeanDegree_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hu := hπ u
    rw [empClassProp_def, hn] at hu
    calc
      (n : ℝ)⁻¹ * (sbmDegreeVec B π u * ∑ i : V, kroneckerDelta (yHat i) u)
          = sbmDegreeVec B π u * ((n : ℝ)⁻¹ * ∑ i : V, kroneckerDelta (yHat i) u) := by ring
      _ = sbmDegreeVec B π u * π u := by rw [hu]
      _ = π u * sbmDegreeVec B π u := mul_comm _ _
  · have hdiag_sum : ∑ i : V, B (yHat i) (yHat i) / (n : ℝ) =
        (n : ℝ)⁻¹ * ∑ u : κ, B u u * ∑ i : V, kroneckerDelta (yHat i) u := by
      have hpt : ∀ i : V, B (yHat i) (yHat i) / (n : ℝ) =
          (n : ℝ)⁻¹ * ∑ u : κ, B u u * kroneckerDelta (yHat i) u := fun i ↦ by
        rw [Finset.sum_eq_single (yHat i)
          (fun u _ hu ↦ by rw [kroneckerDelta_apply_ne (Ne.symm hu), mul_zero])
          (fun hmem ↦ absurd (Finset.mem_univ (yHat i)) hmem), kroneckerDelta_apply_eq, mul_one,
          div_eq_inv_mul]
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hdiag_sum]
    have hsum : ∑ u : κ, B u u * ∑ i : V, kroneckerDelta (yHat i) u =
        (n : ℝ) * ∑ u : κ, π u * B u u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu := hπ u
      rw [empClassProp_def, hn] at hu
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      calc
        B u u * ∑ i : V, kroneckerDelta (yHat i) u
            = (n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : V, kroneckerDelta (yHat i) u) * B u u) := by
              field_simp [hne]
        _ = (n : ℝ) * (π u * B u u) := by rw [hu]
    rw [hsum]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hne]

/-- Entrywise comparison `expectedAdjMatrix (sbmEdgeProb B hB yHat n) ≤ sbmBlockExpectedAdj B
yHat`. -/
theorem expectedAdjMatrix_sbmEdgeProb_le_sbmBlockExpectedAdj {V κ : Type*} [Fintype V]
    [DecidableEq V] {B : Matrix κ κ ℝ} (hB : B.IsSymm) (yHat : V → κ) {n : ℕ}
    (hn : Fintype.card V = n) (h0 : ∀ u v, 0 ≤ B u v / (n : ℝ))
    (h1 : ∀ u v, B u v / (n : ℝ) ≤ 1) (i j : V) :
    expectedAdjMatrix (sbmEdgeProb B hB yHat n) i j ≤ sbmBlockExpectedAdj B yHat i j := by
  by_cases hij : i = j
  · subst hij
    rw [expectedAdjMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      sbmBlockExpectedAdj_apply, hn, ← div_eq_inv_mul]
    exact h0 (yHat i) (yHat i)
  · exact (expectedAdjMatrix_sbmEdgeProb_apply_of_ne hB yHat hn h0 h1 hij).le

/-- Entrywise monotonicity of powers of entrywise nonnegative matrices. -/
theorem matrix_pow_le_of_le {V : Type*} [Fintype V] [DecidableEq V] {A M : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAM : ∀ i j, A i j ≤ M i j) :
    ∀ (r : ℕ) (i j : V), (A ^ r) i j ≤ (M ^ r) i j
  | 0, i, j => by rw [pow_zero, pow_zero]
  | r + 1, i, j => by
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hAr : ∀ a b, 0 ≤ (A ^ r) a b := Matrix.pow_apply_nonneg hA r
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (matrix_pow_le_of_le hA hAM r i k)
        (hAM k j) (hA k j) ((hAr i k).trans (matrix_pow_le_of_le hA hAM r i k))

/-- Matrix power identity `sbmBlockExpectedAdj B yHat ^ (m + 1) =
liftBlockMatrix (B * (Π * B) ^ m) yHat` when empirical class proportions equal `π`
(`main.tex:1849`). -/
theorem pow_sbmBlockExpectedAdj_eq {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (yHat : V → κ)
    (hπ : ∀ u, empClassProp yHat u = π u) :
    ∀ m : ℕ, sbmBlockExpectedAdj B yHat ^ (m + 1) =
      liftBlockMatrix (B * (sbmPiMat π * B) ^ m) yHat
  | 0 => by rw [zero_add, pow_one, pow_zero, Matrix.mul_one]; rfl
  | m + 1 => by
      rw [pow_succ, pow_sbmBlockExpectedAdj_eq B π yHat hπ m, sbmBlockExpectedAdj_def,
        liftBlockMatrix_mul_liftBlockMatrix _ _ π yHat hπ]
      congr 1
      rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Classwise damped diagonal vector `d_u⁻¹ - d_u⁻² (1 - exp (-d_u))` appearing in
`lemma:sbm_homophily`. -/
noncomputable def sbmDampedDiagVec {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ)
    (u : κ) : ℝ :=
  (sbmDegreeVec B π u)⁻¹ -
    (sbmDegreeVec B π u)⁻¹ ^ 2 * (1 - Real.exp (-sbmDegreeVec B π u))

theorem sbmDampedDiagVec_def {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    sbmDampedDiagVec B π u =
      (sbmDegreeVec B π u)⁻¹ -
        (sbmDegreeVec B π u)⁻¹ ^ 2 * (1 - Real.exp (-sbmDegreeVec B π u)) := by
  unfold sbmDampedDiagVec; rfl

theorem sbmDampedDiagVec_nonneg {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ)
    (hd : 0 ≤ sbmDegreeVec B π u) : 0 ≤ sbmDampedDiagVec B π u := by
  by_cases h0 : sbmDegreeVec B π u = 0
  · simp [sbmDampedDiagVec_def, h0]
  · have hpos : 0 < sbmDegreeVec B π u := lt_of_le_of_ne hd (Ne.symm h0)
    have hnn : 0 < (sbmDegreeVec B π u).toNNReal := Real.toNNReal_pos.mpr hpos
    have hcoe : ((sbmDegreeVec B π u).toNNReal : ℝ) = sbmDegreeVec B π u :=
      Real.coe_toNNReal _ hd
    rw [sbmDampedDiagVec_def, ← hcoe, ← poisson_inv_add_two_eq_sub hnn]
    exact poisson_inv_add_two_nonneg _

theorem sbmDampedDiagVec_le_inv {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ)
    (hd : 0 ≤ sbmDegreeVec B π u) : sbmDampedDiagVec B π u ≤ (sbmDegreeVec B π u)⁻¹ := by
  rw [sbmDampedDiagVec_def]
  have hexp : 0 ≤ 1 - Real.exp (-sbmDegreeVec B π u) := by
    have := Real.exp_le_exp.mpr (neg_nonpos.mpr hd)
    linarith [Real.exp_zero]
  have hsq : 0 ≤ (sbmDegreeVec B π u)⁻¹ ^ 2 * (1 - Real.exp (-sbmDegreeVec B π u)) :=
    mul_nonneg (sq_nonneg _) hexp
  linarith

end BlockMatrixLifting

/-! ### 2. Sparse-Ensemble & SBM Higher-Order Homophily (`theorem:sbm_higher_order_homophily`) -/

section SbmHigherOrder

private lemma eventually_one_add_nonneg {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 ≤ 1 + ε n := by
  have hlt := hε.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  exact hlt.mono fun n hn ↦ by
    change ε n ∈ Metric.ball (0 : ℝ) 1 at hn
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hn
    linarith

private lemma pow_expectedAdjMatrix_nonneg_local {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∀ (t : ℕ) (u v : V), 0 ≤ (expectedAdjMatrix p ^ t) u v
  | 0, u, v => by
      rw [pow_zero]
      by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | t + 1, u, v => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦
        mul_nonneg (pow_expectedAdjMatrix_nonneg_local p t u w) (expectedAdjMatrix_nonneg p w v)

theorem sparse_edist_prob_le_all {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {p : ∀ n, Sym2 (V n) → unitInterval} {ℓ : ℕ}
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ ηp : ℕ → ℝ,
      (ηp =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc 1 ℓ, ∀ i j : V n, i ≠ j →
        (inhomogeneousRandomMeasure (V n) (p n)).real
            {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)} ≤
          (expectedAdjMatrix (p n) ^ t) i j + ηp n := by
  classical
  have hcdf_s : ∀ s ∈ Finset.Icc 1 ℓ,
      ∃ ηs : ℕ → ℝ, (ηs =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
        ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
          |(inhomogeneousRandomMeasure (V n) (p n)).real
              {G : SimpleGraph (V n) | G.edist i j ≤ (s : ℕ∞)} -
            ∑ u ∈ Finset.Icc 1 s, (expectedAdjMatrix (p n) ^ u) i j| ≤ ηs n := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsr : s ≤ ℓ := (Finset.mem_Icc.mp hs).2
    have hdeg_s : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * s)) =o[atTop]
        fun n ↦ (Fintype.card (V n) : ℝ) := by
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hdeg
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_right₀ (le_max_left 1 _) (by omega)
    exact underreaching_cdf_approx hs1 hsp hdeg_s
  have hprob_t : ∀ t ∈ Finset.Icc 1 ℓ,
      ∃ ηpt : ℕ → ℝ, (ηpt =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹) ∧
        ∀ᶠ n in atTop, ∀ i j : V n, i ≠ j →
          (inhomogeneousRandomMeasure (V n) (p n)).real
              {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)} ≤
            (expectedAdjMatrix (p n) ^ t) i j + ηpt n := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htl : t ≤ ℓ := (Finset.mem_Icc.mp ht).2
    obtain ⟨ηt, hηt_o, hηt_ev⟩ := hcdf_s t ht
    rcases Nat.eq_or_lt_of_le ht1 with rfl | hgt
    · refine ⟨ηt, hηt_o, hηt_ev.mono fun n hn i j hij ↦ ?_⟩
      have hset :
          {G : SimpleGraph (V n) | G.edist i j = ((1 : ℕ) : ℕ∞)} =
            {G : SimpleGraph (V n) | G.edist i j ≤ ((1 : ℕ) : ℕ∞)} := by
        ext G
        simp only [Set.mem_ofPred_eq, Nat.cast_one]
        refine ⟨fun h ↦ by rw [h], fun h ↦ le_antisymm h ?_⟩
        cases hd : G.edist i j with
        | top => exact le_top
        | coe k =>
            have hk0 : k ≠ 0 := fun h0 ↦
              hij (SimpleGraph.edist_eq_zero_iff.mp (by rw [hd, h0]; rfl))
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))
      have hsum :
          (∑ u ∈ Finset.Icc 1 1, (expectedAdjMatrix (p n) ^ u) i j) =
            (expectedAdjMatrix (p n) ^ 1) i j := by simp
      rw [hset]
      have h1 := (le_abs_self ((inhomogeneousRandomMeasure (V n) (p n)).real
        {G : SimpleGraph (V n) | G.edist i j ≤ ((1 : ℕ) : ℕ∞)} -
        ∑ u ∈ Finset.Icc 1 1, (expectedAdjMatrix (p n) ^ u) i j)).trans (hn i j hij)
      rw [hsum] at h1
      linarith
    · have hprev_mem : t - 1 ∈ Finset.Icc 1 ℓ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨ηp1, hηp1_o, hηp1_ev⟩ := hcdf_s (t - 1) hprev_mem
      refine ⟨fun n ↦ ηt n + ηp1 n, hηt_o.add hηp1_o, ?_⟩
      filter_upwards [hηt_ev, hηp1_ev] with n hnr hnp i j hij
      let μ := inhomogeneousRandomMeasure (V n) (p n)
      let A : Set (SimpleGraph (V n)) := {G | G.edist i j ≤ ((t - 1 : ℕ) : ℕ∞)}
      let B : Set (SimpleGraph (V n)) := {G | G.edist i j = (t : ℕ∞)}
      let C : Set (SimpleGraph (V n)) := {G | G.edist i j ≤ (t : ℕ∞)}
      have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun G hA hB ↦ by
        simp only [Set.mem_ofPred_eq, A, B] at hA hB
        rw [hB] at hA
        have hle : t ≤ t - 1 := Nat.cast_le.mp hA
        omega
      have hC_eq : C = A ∪ B := by
        ext G
        simp only [Set.mem_ofPred_eq, Set.mem_union, A, B, C]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inr heq
          · refine Or.inl ?_
            have hnt : G.edist i j ≠ ⊤ := ne_top_of_lt hlt
            rw [← ENat.natCast_toNat hnt] at hlt ⊢
            exact Nat.cast_le.mpr (Nat.le_pred_of_lt (Nat.cast_lt.mp hlt))
        · rintro (hA | hB)
          · exact hA.trans (Nat.cast_le.mpr (Nat.sub_le t 1))
          · exact hB.le
      have hmeas_C : μ.real B = μ.real C - μ.real A := by
        have hadd := measureReal_union (μ := μ) hAB_disj (Set.toFinite B).measurableSet
        rw [← hC_eq] at hadd
        linarith
      have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
      have hmat :
          (expectedAdjMatrix (p n) ^ t) i j =
            (∑ s ∈ Finset.Icc 1 t, (expectedAdjMatrix (p n) ^ s) i j) -
              (∑ s ∈ Finset.Icc 1 (t - 1), (expectedAdjMatrix (p n) ^ s) i j) := by
        rw [hIcc, Finset.sum_insert hnotmem]; ring
      have hcomb :
          μ.real B - (expectedAdjMatrix (p n) ^ t) i j =
            (μ.real C - ∑ s ∈ Finset.Icc 1 t, (expectedAdjMatrix (p n) ^ s) i j) -
              (μ.real A - ∑ s ∈ Finset.Icc 1 (t - 1), (expectedAdjMatrix (p n) ^ s) i j) := by
        rw [hmeas_C, hmat]; ring
      have habs : |μ.real B - (expectedAdjMatrix (p n) ^ t) i j| ≤ ηt n + ηp1 n := by
        rw [hcomb]
        exact (abs_sub _ _).trans (add_le_add (hnr i j hij) (hnp i j hij))
      have hbound := (le_abs_self (μ.real B - (expectedAdjMatrix (p n) ^ t) i j)).trans habs
      change μ.real B ≤ (expectedAdjMatrix (p n) ^ t) i j + (ηt n + ηp1 n)
      linarith
  choose ηpt hηpt_o hηpt_ev using fun t ht ↦ hprob_t t ht
  let ηp : ℕ → ℝ := fun n ↦
    ∑ s ∈ Finset.Icc 1 ℓ, if hs : s ∈ Finset.Icc 1 ℓ then |ηpt s hs n| else 0
  have hηp_o : ηp =o[atTop] fun n ↦ (Fintype.card (V n) : ℝ)⁻¹ := by
    have : ηp = ∑ s ∈ Finset.Icc 1 ℓ, fun n ↦
        if hs : s ∈ Finset.Icc 1 ℓ then |ηpt s hs n| else 0 := by
      funext n; simp [ηp]
    rw [this]
    refine Asymptotics.IsLittleO.sum fun s hs ↦ ?_
    have hns : (fun n ↦ if hs' : s ∈ Finset.Icc 1 ℓ then |ηpt s hs' n| else 0) =
        fun n ↦ ‖ηpt s hs n‖ := by
      funext n; simp [hs, Real.norm_eq_abs]
    rw [hns]
    exact (hηpt_o s hs).norm_left
  refine ⟨ηp, hηp_o, ?_⟩
  have hev_fin : ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc 1 ℓ, ∀ i j : V n, i ≠ j →
      (inhomogeneousRandomMeasure (V n) (p n)).real
          {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)} ≤
        (expectedAdjMatrix (p n) ^ t) i j +
          (if ht : t ∈ Finset.Icc 1 ℓ then ηpt t ht n else 0) := by
    rw [Filter.eventually_all_finset]
    intro t ht
    refine (hηpt_ev t ht).mono fun n hn i j hij ↦ ?_
    simpa [ht] using hn i j hij
  refine hev_fin.mono fun n hn t ht i j hij ↦ ?_
  have htn := hn t ht i j hij
  simp only [ht, ↓reduceDIte] at htn
  refine htn.trans ?_
  gcongr
  calc
    ηpt t ht n ≤ |ηpt t ht n| := le_abs_self _
    _ = if hs : t ∈ Finset.Icc 1 ℓ then |ηpt t hs n| else 0 := by simp [ht]
    _ ≤ ηp n := Finset.single_le_sum (f := fun s ↦ if hs : s ∈ Finset.Icc 1 ℓ then
        |ηpt s hs n| else 0) (fun s _ ↦ by by_cases hs : s ∈ Finset.Icc 1 ℓ <;> simp [hs]) ht

private lemma prob_mul_integral_cond_local {V : Type*} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ] (s : Set (SimpleGraph V)) (f : SimpleGraph V → ℝ) :
    μ.real s * ∫ G, f G ∂(μ[| s]) = ∫ G in s, f G ∂μ := by
  by_cases h0 : μ s = 0
  · have hm : μ.real s = 0 := by simp [measureReal_def, h0]
    have hres : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr h0
    simp [hm, hres]
  · have hne : μ.real s ≠ 0 := by
      rw [measureReal_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ s⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Unconditional sparse-ensemble expectation bound for `(G.moorePenroseSymmAdj ^ ℓ) i j` (`i ≠ j`)
when `1 ≤ ⟨d_n⟩` and `(max 1 ⟨d_n⟩)^{2ℓ} = o(|V n|)`. -/
theorem sparse_offdiag_pow_general_le {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hsp : IsSparseEnsemble V p)
    (hdeg : (fun n ↦ (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ)) =o[atTop]
      fun n ↦ (Fintype.card (V n) : ℝ)) :
    ∃ K_ε K : ℝ,
      0 < K_ε ∧ 0 < K ∧
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j →
          ∫ G, (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
            (1 + K_ε * (Fintype.card (V n) : ℝ)⁻¹) * (expectedSymmNormAdjMatrix (p n) ^ ℓ) i j +
              K * (expectedMeanDegree (p n))⁻¹ / (Fintype.card (V n) : ℝ) := by
  classical
  rcases (isSparseEnsemble_def V p).mp hsp with ⟨hcard, _, _, _, _, _⟩
  obtain ⟨K_ε, hK_ε, hb_ev⟩ :=
    setIntegral_pow_moorePenroseSymmAdj_boundary_symm_card_inv_le hℓ hsp
  have hsub_all : ∀ t ∈ Finset.Icc 1 (ℓ - 1), ∃ K_t > (0 : ℝ),
      ∀ᶠ n in atTop, 1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j →
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
              (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
            K_t * ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) *
              ((expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) +
                (Fintype.card (V n) : ℝ)⁻¹) := fun t ht ↦
    setIntegral_pow_moorePenroseSymmAdj_subboundary_le
      (by have := (Finset.mem_Icc.mp ht).2; omega) hsp
  choose K_t hK_t hsub_ev using hsub_all
  let Ksub_sum : ℝ := ∑ t : Finset.Icc 1 (ℓ - 1), K_t t.val t.property
  have hKsub_nn : 0 ≤ Ksub_sum :=
    Finset.sum_nonneg fun t _ ↦ (hK_t t.val t.property).le
  let K : ℝ := 1 + 2 * Ksub_sum
  have hK : 0 < K := by linarith
  have hcard_pos : ∀ᶠ n in atTop, (0 : ℝ) < (Fintype.card (V n) : ℝ) :=
    hcard.eventually_gt_atTop 0
  have hdeg_le : ∀ᶠ n in atTop,
      (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ) ≤ (Fintype.card (V n) : ℝ) := by
    refine (hdeg.bound zero_lt_one).mono fun n hn ↦ ?_
    rwa [one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  have hsub_fin : ∀ᶠ n in atTop, ∀ t ∈ Finset.Icc 1 (ℓ - 1),
      1 ≤ expectedMeanDegree (p n) →
        ∀ i j : V n, i ≠ j →
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
              (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
            (if ht : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht else 0) *
              ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) *
              ((expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) +
                (Fintype.card (V n) : ℝ)⁻¹) := by
    rw [Filter.eventually_all_finset]
    intro t ht
    refine (hsub_ev t ht).mono fun n hn hlam1 i j hij ↦ ?_
    simpa [ht] using hn hlam1 i j hij
  refine ⟨K_ε, K, hK_ε, hK, ?_⟩
  filter_upwards [hcard_pos, hdeg_le, hb_ev, hsub_fin] with
    n hnpos hdeg_n hn_b hn_sub hlam1 i j hij
  have hlam_pos : 0 < expectedMeanDegree (p n) := lt_of_lt_of_le zero_lt_one hlam1
  rw [expect_pow_moorePenroseSymmAdj_eq_sum_edist (p n) hij ℓ]
  simp_rw [prob_mul_integral_cond_local]
  have hIcc_split : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hℓ_not_mem : ℓ ∉ Finset.Icc 1 (ℓ - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc_split, Finset.sum_insert hℓ_not_mem]
  have hbd_ℓ := hn_b i j hij
  have hbd_sub :
      ∑ t ∈ Finset.Icc 1 (ℓ - 1),
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
              (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
        K * (expectedMeanDegree (p n))⁻¹ / (Fintype.card (V n) : ℝ) := by
    have hterm : ∀ t ∈ Finset.Icc 1 (ℓ - 1),
        ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
            (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n)) ≤
          ((if ht : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht else 0) *
            (2 * (expectedMeanDegree (p n))⁻¹)) / (Fintype.card (V n) : ℝ) := fun t ht ↦ by
      have htl : t < ℓ := by have := (Finset.mem_Icc.mp ht).2; omega
      have hKt_nn : 0 ≤ if ht' : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht' else 0 := by
        simp [ht, (hK_t t ht).le]
      have hpow_d : (expectedMeanDegree (p n)) ^ t *
          (expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) ≤ (expectedMeanDegree (p n))⁻¹ := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (ℓ + t + 1) / 2 = t + 1 + m :=
          ⟨(ℓ + t + 1) / 2 - (t + 1), by omega⟩
        rw [hm, pow_add, pow_add, pow_one, mul_assoc, ← mul_assoc ((expectedMeanDegree (p n)) ^ t),
          ← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow, one_mul]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hlam_pos.le)
          (pow_le_one₀ (inv_nonneg.mpr hlam_pos.le) ((inv_le_one₀ hlam_pos).mpr hlam1))
      have hd_le_max : (expectedMeanDegree (p n)) ^ (t + 1) ≤
          (max 1 (expectedMeanDegree (p n))) ^ (2 * ℓ) :=
        (pow_le_pow_left₀ hlam_pos.le (le_max_right 1 _) (t + 1)).trans
          (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
      have hd_div_le : (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ) ≤
          (expectedMeanDegree (p n))⁻¹ := by
        have h1 : (expectedMeanDegree (p n)) ^ (t + 1) / (Fintype.card (V n) : ℝ) ≤ 1 :=
          (div_le_one hnpos).mpr (hd_le_max.trans hdeg_n)
        calc
          (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)
              = (expectedMeanDegree (p n))⁻¹ *
                  ((expectedMeanDegree (p n)) ^ (t + 1) / (Fintype.card (V n) : ℝ)) := by
                rw [pow_succ]; field_simp [hlam_pos.ne']
          _ ≤ (expectedMeanDegree (p n))⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
          _ = (expectedMeanDegree (p n))⁻¹ := mul_one _
      have hstep := hn_sub t ht hlam1 i j hij
      refine hstep.trans ?_
      have hexp :
          (if ht' : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht' else 0) *
              ((expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)) *
              ((expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) +
                (Fintype.card (V n) : ℝ)⁻¹) =
            ((if ht' : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht' else 0) *
              ((expectedMeanDegree (p n)) ^ t *
                  (expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) +
                (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ))) /
              (Fintype.card (V n) : ℝ) := by
        field_simp [hnpos.ne']
      rw [hexp]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      refine mul_le_mul_of_nonneg_left ?_ hKt_nn
      calc
        (expectedMeanDegree (p n)) ^ t *
            (expectedMeanDegree (p n))⁻¹ ^ ((ℓ + t + 1) / 2) +
          (expectedMeanDegree (p n)) ^ t / (Fintype.card (V n) : ℝ)
            ≤ (expectedMeanDegree (p n))⁻¹ + (expectedMeanDegree (p n))⁻¹ :=
              add_le_add hpow_d hd_div_le
        _ = 2 * (expectedMeanDegree (p n))⁻¹ := by ring
    calc
      ∑ t ∈ Finset.Icc 1 (ℓ - 1),
          ∫ G in {G : SimpleGraph (V n) | G.edist i j = (t : ℕ∞)},
              (G.moorePenroseSymmAdj ^ ℓ) i j ∂(inhomogeneousRandomMeasure (V n) (p n))
          ≤ ∑ t ∈ Finset.Icc 1 (ℓ - 1),
              ((if ht : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht else 0) *
                (2 * (expectedMeanDegree (p n))⁻¹)) / (Fintype.card (V n) : ℝ) :=
            Finset.sum_le_sum hterm
      _ = (Ksub_sum * (2 * (expectedMeanDegree (p n))⁻¹)) / (Fintype.card (V n) : ℝ) := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
          congr 2
          dsimp [Ksub_sum]
          rw [← Finset.sum_coe_sort (Finset.Icc 1 (ℓ - 1))
            (fun t ↦ if ht : t ∈ Finset.Icc 1 (ℓ - 1) then K_t t ht else 0)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp [t.property]
      _ ≤ K * (expectedMeanDegree (p n))⁻¹ / (Fintype.card (V n) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hnpos.le
          have hK_le : 2 * Ksub_sum ≤ K := by dsimp [K]; linarith
          calc
            Ksub_sum * (2 * (expectedMeanDegree (p n))⁻¹)
                = (2 * Ksub_sum) * (expectedMeanDegree (p n))⁻¹ := by ring
            _ ≤ K * (expectedMeanDegree (p n))⁻¹ :=
                mul_le_mul_of_nonneg_right hK_le (inv_nonneg.mpr hlam_pos.le)
  linarith

end SbmHigherOrder

end Papers.arxiv_2508_17822
