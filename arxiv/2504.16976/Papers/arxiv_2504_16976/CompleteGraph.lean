module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2504_16976.GammaTransforms
public import Papers.arxiv_2504_16976.LoopClusters

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Markov Loop Clusters on Complete Graphs

Exact finite-`n` Green-matrix, partition-refinement, moment-cumulant, and factorial-moment formulas
under standard Lean axioms for Poisson ensembles of Markov loops on complete graphs with unit
conductances and constant killing rate `κ > 0`:

1. **Complete-graph network and spatial restriction** (`unitConductance`, `constKilling`,
   `completeLoopMeasure`, `completeLoopEnsemble`): vertex weights `|X| - 1 + κ`, uniform
   off-diagonal transition probabilities, rank-one killed Laplacian `(|X| + κ) • 1 - J`, and
   restriction of `completeGraph X` to a subset `D : Finset X` as `completeGraph D` with shifted
   killing `|X| - |D| + κ`.
2. **Explicit Green matrices and determinants** (`greenMatrix_completeGraph`,
   `restrictedGreenMatrix_completeGraph`, `det_greenMatrix_completeGraph`,
   `det_restrictedGreenMatrix_completeGraph`): closed-form rank-one resolvents `G` and `G^D` and
   their determinants `1 / (κ (|X| + κ)^{|X| - 1})` and
   `1 / ((|X| - |D| + κ) (|X| + κ)^{|D| - 1})`.
3. **Partition refinement and exponential-Gamma moments** (`prob_clusterPartition_le_completeGraph`,
   `prob_clusterPartition_le_eq_expGammaMoment`): exact law `P(C_α ≤ Q) = (∏ B ∈ Q, m_{|B|}^(α)) /
   m_{|X|}^(α)` in terms of the exponential-Gamma moments `m_j^(α) = (1 - j / (|X| + κ))^(-α)`.
4. **Isolated vertex subsets, isolated vertices `I_1`, and factorial moments** (`IsIsolatedSet`,
   `isolatedVertices`, `prob_forall_isIsolatedSet_completeGraph`,
   `prob_forall_mem_isolatedVertices_completeGraph`,
   `integral_descFactorial_card_isolatedVertices`): joint isolation probabilities of pairwise
   disjoint subsets and exact descending factorial moments of `|I_1|`.
5. **Single-cluster probability, size-`d` clusters `I_d`, and joint cluster factorial moments**
   (`prob_clusterPartition_eq_top_completeGraph`, `clustersOfSize`,
   `mem_parts_clusterPartition_iff_isIsolatedSet_and_restrict_eq_top`,
   `prob_forall_mem_parts_clusterPartition_completeGraph`,
   `integral_descFactorial_card_clustersOfSize`): connectedness formula `P(C_α = ⊤) = c_{|X|}^(α) /
   m_{|X|}^(α)`, spatial independence between exterior isolation and interior connectivity across
   disjoint subsets, joint cluster probabilities, and exact descending factorial moments of `|I_d|`.

## Main declarations

* `Papers.«arxiv-2504.16976».unitConductance`, `Papers.«arxiv-2504.16976».constKilling`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure`, `Papers.«arxiv-2504.16976».completeLoopEnsemble`.
* `Papers.«arxiv-2504.16976».greenMatrix_completeGraph`,
  `Papers.«arxiv-2504.16976».restrictedGreenMatrix_completeGraph`,
  `Papers.«arxiv-2504.16976».det_greenMatrix_completeGraph`,
  `Papers.«arxiv-2504.16976».det_restrictedGreenMatrix_completeGraph`,
  `Papers.«arxiv-2504.16976».det_restrictedGreenMatrix_completeGraph_zpow`.
* `Papers.«arxiv-2504.16976».prod_det_restrictedGreenMatrix_div_det_greenMatrix_completeGraph`,
  `Papers.«arxiv-2504.16976».prob_clusterPartition_le_completeGraph`,
  `Papers.«arxiv-2504.16976».prob_clusterPartition_le_eq_expGammaMoment`.
* `Papers.«arxiv-2504.16976».IsIsolatedSet`, `Papers.«arxiv-2504.16976».isolatedVertices`,
  `Papers.«arxiv-2504.16976».prob_forall_isIsolatedSet_completeGraph`,
  `Papers.«arxiv-2504.16976».prob_forall_mem_isolatedVertices_completeGraph`,
  `Papers.«arxiv-2504.16976».integral_descFactorial_card_isolatedVertices`.
* `Papers.«arxiv-2504.16976».prob_clusterPartition_eq_top_completeGraph`,
  `Papers.«arxiv-2504.16976».clustersOfSize`,
  `Papers.«arxiv-2504.16976».mem_parts_clusterPartition_iff_isIsolatedSet_and_restrict_eq_top`,
  `Papers.«arxiv-2504.16976».prob_forall_mem_parts_clusterPartition_completeGraph`,
  `Papers.«arxiv-2504.16976».integral_descFactorial_card_clustersOfSize`.

## Source correspondence

Corresponds to Section 2 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 127–186):
* Lines 128–141 (Lemma 1, `\label{lemdet}`): explicit Green matrices `G`, `G^D` and their
  determinants on the complete graph.
* Lines 142–153: partition refinement probabilities in terms of Green determinants and moments
  `m_j^(α)` of `Y^(α)`.
* Lines 154–164 (Eq. (3), `\label{anss}`): joint isolation probabilities for disjoint vertex sets
  `D_1, ..., D_k`, `k`-tuples of distinct vertices, and descending factorial moments of `|I_1|`.
* Lines 169–186 (Eq. (4), `\label{anis}`, and Proposition 3, `\label{fksh}`): single-cluster
  probability `c_n^(α) / m_n^(α)`, conditional and joint cluster probabilities via spatial loop
  independence, and descending factorial moments of `|I_d|`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Matrix

namespace Papers.arxiv_2504_16976

/-! ### 1. Complete-Graph Conductance, Killing, and Restriction Identities -/

section CompleteNetwork

/-- Unit conductance on `X`, equal to `0` on the diagonal and `1` between distinct vertices. -/
@[expose] def unitConductance (X : Type*) [DecidableEq X] (x y : X) : ℝ :=
  if x = y then 0 else 1

/-- Unfolding equation for `unitConductance`. -/
theorem unitConductance_def (X : Type*) [DecidableEq X] (x y : X) :
    unitConductance X x y = if x = y then 0 else 1 :=
  rfl

/-- Pointwise evaluation of `unitConductance`. -/
@[simp, grind =]
theorem unitConductance_apply (X : Type*) [DecidableEq X] (x y : X) :
    unitConductance X x y = if x = y then 0 else 1 :=
  rfl

/-- Diagonal entries of `unitConductance` vanish. -/
theorem unitConductance_self (X : Type*) [DecidableEq X] (x : X) :
    unitConductance X x x = 0 := by
  simp

/-- Off-diagonal entries of `unitConductance` equal `1`. -/
theorem unitConductance_of_ne {X : Type*} [DecidableEq X] {x y : X} (h : x ≠ y) :
    unitConductance X x y = 1 := by
  simp [h]

/-- Constant killing rate `κ` at every vertex of `X`. -/
@[expose] def constKilling (X : Type*) (κ : ℝ) (_ : X) : ℝ :=
  κ

/-- Unfolding equation for `constKilling`. -/
theorem constKilling_def (X : Type*) (κ : ℝ) (x : X) :
    constKilling X κ x = κ :=
  rfl

/-- Pointwise evaluation of `constKilling`. -/
@[simp, grind =]
theorem constKilling_apply (X : Type*) (κ : ℝ) (x : X) :
    constKilling X κ x = κ :=
  rfl

/-- The complete graph on any nonempty vertex type `X` is connected. -/
theorem connected_completeGraph (X : Type*) [Nonempty X] :
    (SimpleGraph.completeGraph X).Connected := by
  refine ⟨fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | h
  · exact SimpleGraph.Reachable.refl x
  · exact SimpleGraph.Adj.reachable h

/-- Symmetry of `unitConductance`. -/
theorem unitConductance_symm (X : Type*) [DecidableEq X] (x y : X) :
    unitConductance X x y = unitConductance X y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · simp [h, h.symm]

/-- Nonnegativity of `unitConductance`. -/
theorem unitConductance_nonneg (X : Type*) [DecidableEq X] (x y : X) :
    0 ≤ unitConductance X x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [h]

/-- Positivity of `unitConductance` characterizes adjacency in `SimpleGraph.completeGraph X`. -/
theorem unitConductance_pos_iff_adj (X : Type*) [DecidableEq X] (x y : X) :
    0 < unitConductance X x y ↔ (SimpleGraph.completeGraph X).Adj x y := by
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [h]

/-- Nonnegativity of `constKilling X κ` when `0 ≤ κ`. -/
theorem constKilling_nonneg (X : Type*) {κ : ℝ} (hκ : 0 ≤ κ) (x : X) :
    0 ≤ constKilling X κ x :=
  hκ

/-- Existence of a vertex with positive killing on a nonempty vertex set when `0 < κ`. -/
theorem exists_constKilling_pos (X : Type*) [Nonempty X] {κ : ℝ} (hκ : 0 < κ) :
    ∃ x : X, 0 < constKilling X κ x :=
  ⟨Classical.arbitrary X, hκ⟩

/-- Sum of unit conductances out of any vertex `x : X` equals `|X| - 1` in `ℕ`. -/
theorem sum_unitConductance_natSub (X : Type*) [Fintype X] [DecidableEq X] (x : X) :
    (∑ y : X, unitConductance X x y) = ((Fintype.card X - 1 : ℕ) : ℝ) := by
  have heq : (∑ y : X, unitConductance X x y) = ∑ y ∈ Finset.univ.erase x, (1 : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun y ↦ unitConductance X x y) (Finset.mem_univ x)]
    simp only [unitConductance_self, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ unitConductance_of_ne (Finset.ne_of_mem_erase hy).symm
  rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Total vertex weight on `SimpleGraph.completeGraph X` in `ℕ`-subtraction form. -/
theorem vertexWeight_completeGraph_natSub (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ)
    (x : X) :
    vertexWeight (unitConductance X) (constKilling X κ) x =
      ((Fintype.card X - 1 : ℕ) : ℝ) + κ := by
  rw [vertexWeight_apply, sum_unitConductance_natSub, constKilling_apply]

/-- Total vertex weight `λ_x = |X| - 1 + κ` on `SimpleGraph.completeGraph X`. -/
theorem vertexWeight_completeGraph (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ) (x : X) :
    vertexWeight (unitConductance X) (constKilling X κ) x =
      (Fintype.card X : ℝ) - 1 + κ := by
  have _ : Nonempty X := ⟨x⟩
  rw [vertexWeight_completeGraph_natSub, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Transition probability `P_{x, y}` on `SimpleGraph.completeGraph X`: `0` on the diagonal and
`1 / (|X| - 1 + κ)` off the diagonal. -/
theorem transMatrix_completeGraph_apply (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ)
    (x y : X) :
    transMatrix (unitConductance X) (constKilling X κ) x y =
      if x = y then 0 else 1 / ((Fintype.card X : ℝ) - 1 + κ) := by
  rw [transMatrix_apply, vertexWeight_completeGraph, unitConductance_apply]
  split_ifs <;> simp

/-- Killed Laplacian `L = (|X| + κ) • 1 - J` on `SimpleGraph.completeGraph X`. -/
theorem killedLaplacian_completeGraph (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ) :
    killedLaplacian (unitConductance X) (constKilling X κ) =
      ((Fintype.card X : ℝ) + κ) • (1 : Matrix X X ℝ) - onesMatrix X := by
  ext x y
  rw [killedLaplacian_apply, vertexWeight_completeGraph, unitConductance_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, onesMatrix_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Inducing `SimpleGraph.completeGraph X` on any subset `D : Finset X` yields
`SimpleGraph.completeGraph D`. -/
theorem induce_completeGraph (X : Type*) (D : Finset X) :
    (SimpleGraph.completeGraph X).induce (D : Set X) = SimpleGraph.completeGraph D := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [SimpleGraph.completeGraph, Subtype.mk.injEq]

/-- Restricting `unitConductance X` to `D : Finset X` yields `unitConductance D`. -/
@[simp]
theorem restrictedConductance_unitConductance (X : Type*) [DecidableEq X] (D : Finset X) :
    restrictedConductance (unitConductance X) D = unitConductance D := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [restrictedConductance_apply, unitConductance_apply, Subtype.mk.injEq]

/-- Restricting `constKilling X κ` under `unitConductance X` to `D : Finset X` yields constant
killing `|X| - |D| + κ` on `D`. -/
@[simp]
theorem restrictedKilling_constKilling (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ)
    (D : Finset X) :
    restrictedKilling (unitConductance X) (constKilling X κ) D =
      constKilling D ((Fintype.card X : ℝ) - (D.card : ℝ) + κ) := by
  ext ⟨x, hx⟩
  rw [restrictedKilling_apply, constKilling_apply, constKilling_apply]
  have hsum : (∑ y ∈ Finset.univ \ D, unitConductance X x y) =
      ((Finset.univ \ D).card : ℝ) := by
    have h1 : ∀ y ∈ Finset.univ \ D, unitConductance X x y = 1 := fun y hy ↦ by
      refine unitConductance_of_ne fun hxy ↦ ?_
      exact (Finset.mem_sdiff.mp hy).2 (hxy ▸ hx)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    Nat.cast_sub (Finset.card_le_univ D)]
  ring

/-- Markov loop measure `ν` on the complete graph `K_n` (`Fin n`) with unit conductances and
constant killing `κ`. -/
@[expose] noncomputable def completeLoopMeasure (n : ℕ) (κ : ℝ) :
    Measure (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
  loopMeasure (SimpleGraph.completeGraph (Fin n))
    (unitConductance (Fin n)) (constKilling (Fin n) κ)

/-- Unfolding equation for `completeLoopMeasure`. -/
theorem completeLoopMeasure_def (n : ℕ) (κ : ℝ) :
    completeLoopMeasure n κ =
      loopMeasure (SimpleGraph.completeGraph (Fin n))
        (unitConductance (Fin n)) (constKilling (Fin n) κ) :=
  rfl

/-- Poisson loop ensemble `DL_α` on the complete graph `K_n` (`Fin n`) with unit conductances,
constant killing `κ`, and intensity parameter `α`. -/
@[expose] noncomputable def completeLoopEnsemble (n : ℕ) (κ α : ℝ) :
    Measure (LoopConfig (SimpleGraph.completeGraph (Fin n))) :=
  poissonLoopEnsemble (SimpleGraph.completeGraph (Fin n))
    (unitConductance (Fin n)) (constKilling (Fin n) κ) α

/-- Unfolding equation for `completeLoopEnsemble`. -/
theorem completeLoopEnsemble_def (n : ℕ) (κ α : ℝ) :
    completeLoopEnsemble n κ α =
      poissonLoopEnsemble (SimpleGraph.completeGraph (Fin n))
        (unitConductance (Fin n)) (constKilling (Fin n) κ) α :=
  rfl

/-- `completeLoopEnsemble n κ α` is a probability measure. -/
instance isProbabilityMeasure_completeLoopEnsemble (n : ℕ) (κ α : ℝ) :
    IsProbabilityMeasure (completeLoopEnsemble n κ α) := by
  rw [completeLoopEnsemble_def]
  infer_instance

end CompleteNetwork

/-! ### 2. Explicit Green Matrices `G`, `G^D`, and Lemma 1 (`\label{lemdet}`) -/

section GreenMatrices

/-- Explicit Green matrix `G = (1 / (κ (|X| + κ))) • (κ • 1 + J)` on the complete graph over `X`
when `κ ≠ 0` and `|X| + κ ≠ 0`. -/
theorem greenMatrix_completeGraph {X : Type*} [Fintype X] [DecidableEq X] {κ : ℝ}
    (hκ : κ ≠ 0) (hnκ : (Fintype.card X : ℝ) + κ ≠ 0) :
    greenMatrix (unitConductance X) (constKilling X κ) =
      (1 / (κ * ((Fintype.card X : ℝ) + κ))) •
        (κ • (1 : Matrix X X ℝ) + onesMatrix X) := by
  have hab : ((Fintype.card X : ℝ) + κ) + (Fintype.card X : ℝ) * (-1 : ℝ) ≠ 0 := by
    simpa [mul_neg, mul_one, add_neg_cancel_comm] using hκ
  have hneg : -onesMatrix X = (-1 : ℝ) • onesMatrix X := by simp
  rw [greenMatrix_def, killedLaplacian_completeGraph, sub_eq_add_neg, hneg,
    inv_smul_one_add_smul_onesMatrix hnκ hab]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    onesMatrix_apply, smul_eq_mul]
  ring

/-- Explicit restricted Green matrix
`G^D = (1 / ((|X| - |D| + κ) (|X| + κ))) • ((|X| - |D| + κ) • 1 + J_D)` on `D : Finset X` when
`|X| - |D| + κ ≠ 0` and `|X| + κ ≠ 0`. -/
theorem restrictedGreenMatrix_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    {κ : ℝ} {D : Finset X}
    (hdκ : (Fintype.card X : ℝ) - (D.card : ℝ) + κ ≠ 0)
    (hnκ : (Fintype.card X : ℝ) + κ ≠ 0) :
    restrictedGreenMatrix (unitConductance X) (constKilling X κ) D =
      (1 / (((Fintype.card X : ℝ) - (D.card : ℝ) + κ) * ((Fintype.card X : ℝ) + κ))) •
        (((Fintype.card X : ℝ) - (D.card : ℝ) + κ) • (1 : Matrix D D ℝ) + onesMatrix D) := by
  have hcard_add : (Fintype.card D : ℝ) + ((Fintype.card X : ℝ) - (D.card : ℝ) + κ) =
      (Fintype.card X : ℝ) + κ := by
    rw [Fintype.card_coe]
    ring
  have hnκ' : (Fintype.card D : ℝ) + ((Fintype.card X : ℝ) - (D.card : ℝ) + κ) ≠ 0 := by
    rwa [hcard_add]
  rw [restrictedGreenMatrix_eq_greenMatrix, restrictedConductance_unitConductance,
    restrictedKilling_constKilling, greenMatrix_completeGraph hdκ hnκ', hcard_add]

/-- Determinant of the Green matrix on `SimpleGraph.completeGraph X` for nonempty `X`:
`det G = 1 / (κ (|X| + κ)^{|X| - 1})`. -/
theorem det_greenMatrix_completeGraph (X : Type*) [Fintype X] [DecidableEq X] [Nonempty X]
    (κ : ℝ) :
    (greenMatrix (unitConductance X) (constKilling X κ)).det =
      1 / (κ * ((Fintype.card X : ℝ) + κ) ^ (Fintype.card X - 1)) := by
  have hneg : -onesMatrix X = (-1 : ℝ) • onesMatrix X := by simp
  rw [greenMatrix_def, killedLaplacian_completeGraph, sub_eq_add_neg, hneg,
    det_inv_smul_one_add_smul_onesMatrix, one_div]
  congr 1
  ring

/-- Specialization of `det_greenMatrix_completeGraph` to `Fin n` for `1 ≤ n`. -/
theorem det_greenMatrix_completeGraph_fin {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) :
    (greenMatrix (unitConductance (Fin n)) (constKilling (Fin n) κ)).det =
      1 / (κ * ((n : ℝ) + κ) ^ (n - 1)) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using det_greenMatrix_completeGraph (Fin n) κ

/-- Determinant of the restricted Green matrix `G^D` for any nonempty subset `D : Finset X`:
`det G^D = 1 / ((|X| - |D| + κ) (|X| + κ)^{|D| - 1})`. -/
theorem det_restrictedGreenMatrix_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    (κ : ℝ) {D : Finset X} (hD : D.Nonempty) :
    (restrictedGreenMatrix (unitConductance X) (constKilling X κ) D).det =
      1 / (((Fintype.card X : ℝ) - (D.card : ℝ) + κ) *
        ((Fintype.card X : ℝ) + κ) ^ (D.card - 1)) := by
  have _ : Nonempty D := hD.to_subtype
  rw [restrictedGreenMatrix_eq_greenMatrix, restrictedConductance_unitConductance,
    restrictedKilling_constKilling, det_greenMatrix_completeGraph, Fintype.card_coe]
  congr 2
  ring

/-- Specialization of `det_restrictedGreenMatrix_completeGraph` to `Fin n`. -/
theorem det_restrictedGreenMatrix_completeGraph_fin {n : ℕ} (κ : ℝ) {D : Finset (Fin n)}
    (hD : D.Nonempty) :
    (restrictedGreenMatrix (unitConductance (Fin n)) (constKilling (Fin n) κ) D).det =
      1 / (((n : ℝ) - (D.card : ℝ) + κ) * ((n : ℝ) + κ) ^ (D.card - 1)) := by
  simpa using det_restrictedGreenMatrix_completeGraph κ hD

/-- Determinant of the restricted Green matrix `G^D` in `zpow` form for arbitrary `D : Finset X`
(including `D = ∅`) whenever `|X| + κ ≠ 0`. -/
theorem det_restrictedGreenMatrix_completeGraph_zpow {X : Type*} [Fintype X] [DecidableEq X]
    {κ : ℝ} (hnκ : (Fintype.card X : ℝ) + κ ≠ 0) (D : Finset X) :
    (restrictedGreenMatrix (unitConductance X) (constKilling X κ) D).det =
      1 / (((Fintype.card X : ℝ) - (D.card : ℝ) + κ) *
        ((Fintype.card X : ℝ) + κ) ^ ((D.card : ℤ) - 1)) := by
  have hcard_add : (Fintype.card D : ℝ) + ((Fintype.card X : ℝ) - (D.card : ℝ) + κ) =
      (Fintype.card X : ℝ) + κ := by
    rw [Fintype.card_coe]
    ring
  have hnκ' : (Fintype.card D : ℝ) + ((Fintype.card X : ℝ) - (D.card : ℝ) + κ) ≠ 0 := by
    rwa [hcard_add]
  have hneg : -onesMatrix D = (-1 : ℝ) • onesMatrix D := by simp
  rw [restrictedGreenMatrix_eq_greenMatrix, restrictedConductance_unitConductance,
    restrictedKilling_constKilling, greenMatrix_def, killedLaplacian_completeGraph,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', sub_eq_add_neg, hneg,
    det_smul_one_add_smul_onesMatrix_zpow hnκ', hcard_add, Fintype.card_coe, one_div]
  congr 1
  ring

end GreenMatrices

/-! ### 3. Partition Refinement and Exponential-Gamma Moment Ratios -/

section PartitionMoments

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Real.mul_rpow hfa (Finset.prod_nonneg hfs),
      Finset.prod_insert ha, ih hfs]

/-- Ratio `(∏ B ∈ Q.parts, det G^B) / det G` across any partition `Q` of a nonempty vertex set `X`
on the complete graph with killing `κ > 0`:
`(κ / (κ + |X|)) * ∏ B ∈ Q.parts, (1 - |B| / (|X| + κ))⁻¹`. -/
theorem prod_det_restrictedGreenMatrix_div_det_greenMatrix_completeGraph
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {κ : ℝ} (hκ : 0 < κ)
    (Q : Finpartition (Finset.univ : Finset X)) :
    (∏ B ∈ Q.parts, (restrictedGreenMatrix (unitConductance X) (constKilling X κ) B).det) /
        (greenMatrix (unitConductance X) (constKilling X κ)).det =
      (κ / (κ + (Fintype.card X : ℝ))) *
        ∏ B ∈ Q.parts, (1 - (B.card : ℝ) / ((Fintype.card X : ℝ) + κ))⁻¹ := by
  set N : ℕ := Fintype.card X
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have hnκ_pos : 0 < (N : ℝ) + κ :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) hκ
  have hnκ : (N : ℝ) + κ ≠ 0 := hnκ_pos.ne'
  have hpart : ∀ B ∈ Q.parts,
      (restrictedGreenMatrix (unitConductance X) (constKilling X κ) B).det =
        (1 - (B.card : ℝ) / ((N : ℝ) + κ))⁻¹ * (((N : ℝ) + κ) ^ B.card)⁻¹ := by
    intro B hB
    have hB_ne : B.Nonempty := Q.nonempty_of_mem_parts hB
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
    rw [det_restrictedGreenMatrix_completeGraph κ hB_ne]
    change 1 / (((N : ℝ) - (B.card : ℝ) + κ) * ((N : ℝ) + κ) ^ (B.card - 1)) = _
    have hpow : ((N : ℝ) + κ) ^ B.card = ((N : ℝ) + κ) ^ (B.card - 1) * ((N : ℝ) + κ) := by
      rw [← pow_succ, Nat.sub_add_cancel hB_pos]
    have hfac : ((N : ℝ) - (B.card : ℝ) + κ) * ((N : ℝ) + κ) ^ (B.card - 1) =
        (1 - (B.card : ℝ) / ((N : ℝ) + κ)) * (((N : ℝ) + κ) ^ B.card) := by
      rw [hpow]
      field_simp [hnκ]
      ring
    rw [hfac, one_div, mul_inv]
  have hsum_card : ∑ B ∈ Q.parts, B.card = N := by
    simpa [N] using Q.sum_card_parts
  have hpow_prod : (∏ B ∈ Q.parts, (((N : ℝ) + κ) ^ B.card)⁻¹) = (((N : ℝ) + κ) ^ N)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum_card]
  rw [Finset.prod_congr rfl hpart, Finset.prod_mul_distrib, hpow_prod,
    det_greenMatrix_completeGraph]
  change ((∏ B ∈ Q.parts, (1 - (B.card : ℝ) / ((N : ℝ) + κ))⁻¹) * (((N : ℝ) + κ) ^ N)⁻¹) /
      (1 / (κ * ((N : ℝ) + κ) ^ (N - 1))) =
    (κ / (κ + (N : ℝ))) * ∏ B ∈ Q.parts, (1 - (B.card : ℝ) / ((N : ℝ) + κ))⁻¹
  have hpowN : ((N : ℝ) + κ) ^ N = ((N : ℝ) + κ) ^ (N - 1) * ((N : ℝ) + κ) := by
    rw [← pow_succ, Nat.sub_add_cancel hN_pos]
  have hpow_ne : ((N : ℝ) + κ) ^ (N - 1) ≠ 0 := pow_ne_zero _ hnκ
  have hκN : κ + (N : ℝ) = (N : ℝ) + κ := add_comm _ _
  rw [hpowN, hκN]
  field_simp [hκ.ne', hnκ, hpow_ne]

/-- Probability that `clusterPartition` refines `Q` (`clusterPartition ≤ Q`, meaning every
connected component of `occupiedEdgeGraph` is contained in a single part of `Q`) on the complete
graph over `X` with intensity `α ≥ 0` and killing `κ > 0`. -/
theorem prob_clusterPartition_le_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 < κ)
    (Q : Finpartition (Finset.univ : Finset X)) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | clusterPartition (SimpleGraph.completeGraph X) ω ≤ Q} =
      (κ / (κ + (Fintype.card X : ℝ))) ^ α *
        ∏ B ∈ Q.parts, (1 - (B.card : ℝ) / ((Fintype.card X : ℝ) + κ)) ^ (-α) := by
  rw [prob_clusterPartition_le (SimpleGraph.completeGraph X) hα (connected_completeGraph X)
      (unitConductance_symm X) (unitConductance_nonneg X) (unitConductance_pos_iff_adj X)
      (constKilling_nonneg X hκ.le) (exists_constKilling_pos X hκ) Q,
    prod_det_restrictedGreenMatrix_div_det_greenMatrix_completeGraph hκ Q]
  set N : ℝ := (Fintype.card X : ℝ)
  have hN_nonneg : 0 ≤ N := Nat.cast_nonneg _
  have hnκ_pos : 0 < N + κ := add_pos_of_nonneg_of_pos hN_nonneg hκ
  have hκN_pos : 0 < κ + N := by linarith
  have hfac_pos : ∀ B ∈ Q.parts, 0 < 1 - (B.card : ℝ) / (N + κ) := by
    intro B _
    have hle : (B.card : ℝ) ≤ N := Nat.cast_le.mpr (Finset.card_le_univ B)
    exact sub_pos.mpr ((div_lt_one hnκ_pos).mpr (by linarith))
  have hprod_nonneg : 0 ≤ ∏ B ∈ Q.parts, (1 - (B.card : ℝ) / (N + κ))⁻¹ :=
    Finset.prod_nonneg fun B hB ↦ inv_nonneg.mpr (hfac_pos B hB).le
  rw [Real.mul_rpow (div_pos hκ hκN_pos).le hprod_nonneg,
    finset_prod_rpow Q.parts _ (fun B hB ↦ inv_nonneg.mpr (hfac_pos B hB).le)]
  congr 1
  refine Finset.prod_congr rfl fun B hB ↦ ?_
  rw [Real.inv_rpow (hfac_pos B hB).le, Real.rpow_neg (hfac_pos B hB).le]

/-- Specialization of `prob_clusterPartition_le_completeGraph` to `completeLoopEnsemble n κ α` for
`1 ≤ n`. -/
theorem prob_clusterPartition_le_completeLoopEnsemble {n : ℕ} (hn : 1 ≤ n) {α κ : ℝ}
    (hα : 0 ≤ α) (hκ : 0 < κ) (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (completeLoopEnsemble n κ α).real
      {ω | clusterPartition (SimpleGraph.completeGraph (Fin n)) ω ≤ Q} =
      (κ / (κ + (n : ℝ))) ^ α *
        ∏ B ∈ Q.parts, (1 - (B.card : ℝ) / ((n : ℝ) + κ)) ^ (-α) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [completeLoopEnsemble_def] using prob_clusterPartition_le_completeGraph hα hκ Q

/-- Partition-refinement probability on `SimpleGraph.completeGraph X` expressed as the moment ratio
`(∏ B ∈ Q.parts, m_{|B|}^(α)) / m_{|X|}^(α)` for `α > 0` and `κ > 0`. -/
theorem prob_clusterPartition_le_eq_expGammaMoment {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (Q : Finpartition (Finset.univ : Finset X)) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | clusterPartition (SimpleGraph.completeGraph X) ω ≤ Q} =
      (∏ B ∈ Q.parts, expGammaMoment α (Fintype.card X) κ B.card) /
        expGammaMoment α (Fintype.card X) κ (Fintype.card X) := by
  rw [prob_clusterPartition_le_completeGraph hα.le hκ Q]
  set N : ℕ := Fintype.card X
  have hnκ : 0 < (N : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) hκ
  have hB_eq : ∀ B ∈ Q.parts,
      expGammaMoment α N κ B.card = (1 - (B.card : ℝ) / ((N : ℝ) + κ)) ^ (-α) := by
    intro B _
    have hle : (B.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ B)
    exact expGammaMoment_eq hα hnκ (by linarith)
  have hdiv_pos : 0 < κ / ((N : ℝ) + κ) := div_pos hκ hnκ
  rw [Finset.prod_congr rfl hB_eq, expGammaMoment_self hα hκ N, Real.rpow_neg hdiv_pos.le,
    div_inv_eq_mul, mul_comm, add_comm κ (N : ℝ)]

/-- Specialization of `prob_clusterPartition_le_eq_expGammaMoment` to `completeLoopEnsemble n κ α`
for `1 ≤ n`. -/
theorem prob_clusterPartition_le_completeLoopEnsemble_eq_expGammaMoment {n : ℕ} (hn : 1 ≤ n)
    {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (Q : Finpartition (Finset.univ : Finset (Fin n))) :
    (completeLoopEnsemble n κ α).real
      {ω | clusterPartition (SimpleGraph.completeGraph (Fin n)) ω ≤ Q} =
      (∏ B ∈ Q.parts, expGammaMoment α n κ B.card) / expGammaMoment α n κ n := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [completeLoopEnsemble_def] using prob_clusterPartition_le_eq_expGammaMoment hα hκ Q

end PartitionMoments

/-! ### 4. Isolated Vertex Subsets, `I_1`, and Eq. (3) (`\label{anss}`) -/

section IsolatedVertices

private lemma integrable_sum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    Integrable (fun ω ↦ ∑ i ∈ S, (E i).indicator (1 : Ω → ℝ) ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ S hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact ((integrable_const (1 : ℝ)).indicator (hE i₀ (Finset.mem_insert_self i₀ S))).add
      (ih fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (S : Finset ι) {E : ι → Set Ω} (hE : ∀ i ∈ S, MeasurableSet (E i)) :
    ∫ ω, (∑ i ∈ S, (E i).indicator (1 : Ω → ℝ) ω) ∂μ =
      ∑ i ∈ S, μ.real (E i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ S hi₀ ih =>
    have hm₀ : MeasurableSet (E i₀) := hE i₀ (Finset.mem_insert_self i₀ S)
    have hmS : ∀ i ∈ S, MeasurableSet (E i) := fun i hi ↦ hE i (Finset.mem_insert_of_mem hi)
    have hint₀ : Integrable ((E i₀).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hm₀
    simp_rw [Finset.sum_insert hi₀]
    rw [integral_add hint₀ (integrable_sum_indicator_one S hmS), integral_indicator_one hm₀,
      ih hmS]

/-- A vertex subset `D : Finset X` is isolated in loop configuration `ω` if every active loop `ξ`
(`0 < ω ξ`) is either supported entirely inside `D` or disjoint from `D`. -/
@[expose] def IsIsolatedSet {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (ω : LoopConfig G) (D : Finset X) : Prop :=
  ∀ ξ : DiscreteLoop G, 0 < ω ξ → ξ.vertices ⊆ D ∨ Disjoint ξ.vertices D

/-- Unfolding equation for `IsIsolatedSet`. -/
theorem isIsolatedSet_def {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (ω : LoopConfig G) (D : Finset X) :
    IsIsolatedSet G ω D =
      (∀ ξ : DiscreteLoop G, 0 < ω ξ → ξ.vertices ⊆ D ∨ Disjoint ξ.vertices D) :=
  rfl

/-- Characterization of `IsIsolatedSet G ω D`. -/
@[simp, grind =]
theorem isIsolatedSet_iff {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    (ω : LoopConfig G) (D : Finset X) :
    IsIsolatedSet G ω D ↔
      ∀ ξ : DiscreteLoop G, 0 < ω ξ → ξ.vertices ⊆ D ∨ Disjoint ξ.vertices D :=
  Iff.rfl

/-- The empty subset is always isolated in any loop configuration. -/
theorem isIsolatedSet_empty {X : Type*} [DecidableEq X] (G : SimpleGraph X) (ω : LoopConfig G) :
    IsIsolatedSet G ω ∅ :=
  fun _ _ ↦ Or.inr (Finset.disjoint_empty_right _)

/-- A subset `D` is isolated in `ω` iff the cluster of every vertex `x ∈ D` in
`clusterPartition G ω` is contained in `D`. -/
theorem isIsolatedSet_iff_part_subset {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (D : Finset X) :
    IsIsolatedSet G ω D ↔ ∀ x ∈ D, (clusterPartition G ω).part x ⊆ D := by
  constructor
  · intro hiso x hx y hy
    rw [mem_part_clusterPartition_iff, SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact hx
    | @tail a b _ hab ih =>
      obtain ⟨-, ξ, hω, hξ⟩ := hab
      rcases hiso ξ hω with hsub | hdisj
      · exact hsub hξ.mem_vertices_right
      · exact (Finset.disjoint_left.mp hdisj hξ.mem_vertices_left ih).elim
  · intro hpart ξ hω
    by_cases hdisj : Disjoint ξ.vertices D
    · exact Or.inr hdisj
    · left
      obtain ⟨x, hxξ, hxD⟩ := Finset.not_disjoint_iff.mp hdisj
      intro y hyξ
      apply hpart x hxD
      rw [mem_part_clusterPartition_iff]
      exact reachable_occupiedEdgeGraph_of_mem_vertices hω hxξ hyξ

/-- Measurability of `{ω | IsIsolatedSet G ω D}`. -/
theorem measurableSet_isIsolatedSet {X : Type*} [Countable X] [DecidableEq X]
    (G : SimpleGraph X) (D : Finset X) :
    MeasurableSet {ω : LoopConfig G | IsIsolatedSet G ω D} := by
  have heq : {ω : LoopConfig G | IsIsolatedSet G ω D} =
      ⋂ ξ ∈ ({ξ : DiscreteLoop G | ¬ (ξ.vertices ⊆ D ∨ Disjoint ξ.vertices D)}),
        {ω : LoopConfig G | ω ξ = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isIsolatedSet_iff, Set.mem_iInter]
    constructor
    · intro h ξ hnot
      exact Nat.eq_zero_of_not_pos fun hpos ↦ hnot (h ξ hpos)
    · intro h ξ hpos
      by_contra hnot
      exact hpos.ne' (h ξ hnot)
  rw [heq]
  exact MeasurableSet.biInter (Set.to_countable _) fun ξ _ ↦
    (measurable_pi_apply ξ) (MeasurableSet.singleton 0)

/-- The finite set `I_1` of isolated vertices in `clusterPartition G ω`, i.e., vertices `x : X`
whose connected component in `occupiedEdgeGraph G ω` is `{x}`. -/
@[expose] noncomputable def isolatedVertices {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) : Finset X :=
  Finset.univ.filter fun x ↦ ({x} : Finset X) ∈ (clusterPartition G ω).parts

/-- Unfolding equation for `isolatedVertices`. -/
theorem isolatedVertices_def {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) :
    isolatedVertices G ω =
      Finset.univ.filter fun x ↦ ({x} : Finset X) ∈ (clusterPartition G ω).parts :=
  rfl

/-- Membership in `isolatedVertices G ω` iff `{x}` is a part of `clusterPartition G ω`. -/
@[simp, grind =]
theorem mem_isolatedVertices_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (x : X) :
    x ∈ isolatedVertices G ω ↔ ({x} : Finset X) ∈ (clusterPartition G ω).parts := by
  simp [isolatedVertices_def]

/-- A vertex `x` lies in `isolatedVertices G ω` iff `{x}` is isolated as a vertex subset. -/
theorem mem_isolatedVertices_iff_isIsolatedSet {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (x : X) :
    x ∈ isolatedVertices G ω ↔ IsIsolatedSet G ω {x} := by
  rw [mem_isolatedVertices_iff, isIsolatedSet_iff_part_subset]
  constructor
  · intro hmem y hy
    rw [Finset.mem_singleton.mp hy,
      (clusterPartition G ω).part_eq_of_mem hmem (Finset.mem_singleton_self x)]
  · intro hsub
    have hx_mem : x ∈ (clusterPartition G ω).part x :=
      (clusterPartition G ω).mem_part (Finset.mem_univ x)
    have hpart_eq : (clusterPartition G ω).part x = {x} :=
      Finset.Subset.antisymm (hsub x (Finset.mem_singleton_self x))
        (Finset.singleton_subset_iff.mpr hx_mem)
    rw [← hpart_eq]
    exact (clusterPartition G ω).part_mem.mpr (Finset.mem_univ x)

/-- A vertex `x` lies in `isolatedVertices G ω` iff no active loop `ξ` (`0 < ω ξ`) visits `x`. -/
theorem mem_isolatedVertices_iff_forall_notMem_vertices {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) (x : X) :
    x ∈ isolatedVertices G ω ↔ ∀ ξ : DiscreteLoop G, 0 < ω ξ → x ∉ ξ.vertices := by
  rw [mem_isolatedVertices_iff_isIsolatedSet, isIsolatedSet_iff]
  refine forall₂_congr fun ξ _ ↦ ?_
  rw [Finset.disjoint_singleton_right]
  refine ⟨fun h ↦ h.elim (fun hsub ↦ ?_) id, Or.inr⟩
  exfalso
  have hle : ξ.vertices.card ≤ ({x} : Finset X).card := Finset.card_le_card hsub
  have hge : 2 ≤ ξ.vertices.card := ξ.two_le_card_vertices
  rw [Finset.card_singleton] at hle
  omega

/-- Measurability of `{ω | x ∈ isolatedVertices G ω}`. -/
theorem measurableSet_mem_isolatedVertices {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (x : X) :
    MeasurableSet {ω : LoopConfig G | x ∈ isolatedVertices G ω} := by
  simp_rw [mem_isolatedVertices_iff_isIsolatedSet]
  exact measurableSet_isIsolatedSet G {x}

/-- Measurability of the isolated-vertex count `ω ↦ (isolatedVertices G ω).card`. -/
@[fun_prop]
theorem measurable_card_isolatedVertices {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) :
    Measurable fun ω : LoopConfig G ↦ (isolatedVertices G ω).card := by
  have heq : (fun ω : LoopConfig G ↦ (isolatedVertices G ω).card) =
      fun ω ↦ ∑ x : X, if x ∈ isolatedVertices G ω then (1 : ℕ) else 0 := by
    ext ω
    have hfilt : isolatedVertices G ω =
        Finset.univ.filter (fun x ↦ x ∈ isolatedVertices G ω) := by
      ext x
      simp
    conv_lhs => rw [hfilt]
    rw [Finset.sum_boole, Nat.cast_id]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    Measurable.ite (measurableSet_mem_isolatedVertices G x) measurable_const measurable_const

/-- Joint probability that pairwise disjoint vertex subsets `D 0, ..., D (k - 1)` are all isolated
on `SimpleGraph.completeGraph X`:
`((∏ i, m_{|D_i|}^(α)) * m_{|X| - ∑ |D_i|}^(α)) / m_{|X|}^(α)`. -/
theorem prob_forall_isIsolatedSet_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) {k : ℕ} {D : Fin k → Finset X}
    (hD : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | ∀ i : Fin k, IsIsolatedSet (SimpleGraph.completeGraph X) ω (D i)} =
      ((∏ i : Fin k, expGammaMoment α (Fintype.card X) κ (D i).card) *
          expGammaMoment α (Fintype.card X) κ (Fintype.card X - ∑ i : Fin k, (D i).card)) /
        expGammaMoment α (Fintype.card X) κ (Fintype.card X) := by
  classical
  let U : Finset X := Finset.univ.biUnion D
  let R : Finset X := Finset.univ \ U
  let S_ne : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ (D i).Nonempty
  have hD_inj : Set.InjOn D (S_ne : Set (Fin k)) := by
    intro i hi j hj hij
    by_contra hne
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.disjoint_left.mp (hD hne) hx (hij ▸ hx)
  have hR_disj : ∀ i : Fin k, Disjoint R (D i) := fun i ↦
    Finset.disjoint_left.mpr fun x hxR hxD ↦
      (Finset.mem_sdiff.mp hxR).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxD⟩)
  have hR_notMem : R.Nonempty → R ∉ S_ne.image D := by
    rintro ⟨x, hxR⟩ hmem
    obtain ⟨i, -, hDi⟩ := Finset.mem_image.mp hmem
    exact Finset.disjoint_left.mp (hR_disj i) hxR (hDi ▸ hxR)
  let parts : Finset (Finset X) := if R.Nonempty then insert R (S_ne.image D) else S_ne.image D
  have hmem_parts : ∀ B : Finset X,
      B ∈ parts ↔ (R.Nonempty ∧ B = R) ∨ ∃ i ∈ S_ne, D i = B := by
    intro B
    dsimp [parts]
    split_ifs with hR
    · simp [hR]
    · simp [hR]
  let Q : Finpartition (Finset.univ : Finset X) :=
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ h₁ B₂ h₂ hne ↦ by
        rw [Function.onFun, id_eq]
        rcases (hmem_parts B₁).mp h₁ with ⟨_, rfl⟩ | ⟨i, _, rfl⟩ <;>
          rcases (hmem_parts B₂).mp h₂ with ⟨_, rfl⟩ | ⟨j, _, rfl⟩
        · exact (hne rfl).elim
        · exact hR_disj j
        · exact (hR_disj i).symm
        · exact hD fun hij ↦ hne (congrArg D hij)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
        by_cases hxU : x ∈ U
        · obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
          have hi : i ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi⟩⟩
          exact ⟨D i, (hmem_parts (D i)).mpr (Or.inr ⟨i, hi, rfl⟩), hxi⟩
        · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩
          exact ⟨R, (hmem_parts R).mpr (Or.inl ⟨⟨x, hxR⟩, rfl⟩), hxR⟩
      bot_notMem := by
        rw [Finset.bot_eq_empty, hmem_parts]
        rintro (⟨hR, hRe⟩ | ⟨i, hi, hDi⟩)
        · exact hR.ne_empty hRe.symm
        · exact (Finset.mem_filter.mp hi).2.ne_empty hDi }
  have hevent : {ω : LoopConfig (SimpleGraph.completeGraph X) |
      ∀ i : Fin k, IsIsolatedSet (SimpleGraph.completeGraph X) ω (D i)} =
      {ω | clusterPartition (SimpleGraph.completeGraph X) ω ≤ Q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, clusterPartition_le_iff, isIsolatedSet_iff]
    constructor
    · intro hiso ξ hω
      by_cases hex : ∃ i : Fin k, ξ.vertices ⊆ D i
      · obtain ⟨i, hsub⟩ := hex
        obtain ⟨v, hv⟩ := ξ.vertices_nonempty
        have hi : i ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, hsub hv⟩⟩
        exact ⟨D i, (hmem_parts (D i)).mpr (Or.inr ⟨i, hi, rfl⟩), hsub⟩
      · push Not at hex
        have hsubR : ξ.vertices ⊆ R := by
          intro v hv
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvU ↦ ?_⟩
          obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvU
          rcases hiso i ξ hω with hsub | hdisj
          · exact hex i hsub
          · exact Finset.disjoint_left.mp hdisj hv hvi
        obtain ⟨v, hv⟩ := ξ.vertices_nonempty
        exact ⟨R, (hmem_parts R).mpr (Or.inl ⟨⟨v, hsubR hv⟩, rfl⟩), hsubR⟩
    · intro hle i ξ hω
      obtain ⟨B, hB, hsub⟩ := hle ξ hω
      rcases (hmem_parts B).mp hB with ⟨_, rfl⟩ | ⟨j, _, rfl⟩
      · exact Or.inr ((hR_disj i).mono_left hsub)
      · by_cases hij : j = i
        · exact Or.inl (hij ▸ hsub)
        · exact Or.inr ((hD hij).mono_left hsub)
  rw [hevent, prob_clusterPartition_le_eq_expGammaMoment hα hκ Q]
  congr 1
  have hprod_S : (∏ B ∈ S_ne.image D, expGammaMoment α (Fintype.card X) κ B.card) =
      ∏ i : Fin k, expGammaMoment α (Fintype.card X) κ (D i).card := by
    rw [Finset.prod_image hD_inj]
    refine Finset.prod_subset (Finset.subset_univ S_ne) fun i _ hi ↦ ?_
    have hemp : D i = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    rw [hemp, Finset.card_empty, expGammaMoment_zero hα]
  have hcard_R : R.card = Fintype.card X - ∑ i : Fin k, (D i).card := by
    have hU_card : U.card = ∑ i : Fin k, (D i).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hD hij
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hU_card]
  change (∏ B ∈ parts, expGammaMoment α (Fintype.card X) κ B.card) = _
  dsimp [parts]
  split_ifs with hR
  · rw [Finset.prod_insert (hR_notMem hR), hprod_S, hcard_R, mul_comm]
  · have hR_emp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    have hR0 : Fintype.card X - ∑ i : Fin k, (D i).card = 0 := by
      rw [← hcard_R, hR_emp, Finset.card_empty]
    rw [hprod_S, hR0, expGammaMoment_zero hα, mul_one]

/-- Probability that `k` distinct vertices `x 0, ..., x (k - 1)` are all isolated on
`SimpleGraph.completeGraph X`:
`(κ^α / (k + κ)^α) * (1 - 1 / (|X| + κ))^(-k α)`. -/
theorem prob_forall_mem_isolatedVertices_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) {k : ℕ} {x : Fin k → X}
    (hx : Function.Injective x) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | ∀ i : Fin k, x i ∈ isolatedVertices (SimpleGraph.completeGraph X) ω} =
      (κ ^ α / ((k : ℝ) + κ) ^ α) *
        (1 - 1 / ((Fintype.card X : ℝ) + κ)) ^ (-(k : ℝ) * α) := by
  let D : Fin k → Finset X := fun i ↦ {x i}
  have hD : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦
    Finset.disjoint_singleton.mpr (hx.ne hij)
  have hevent : {ω : LoopConfig (SimpleGraph.completeGraph X) |
      ∀ i : Fin k, x i ∈ isolatedVertices (SimpleGraph.completeGraph X) ω} =
      {ω | ∀ i : Fin k, IsIsolatedSet (SimpleGraph.completeGraph X) ω (D i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, D, mem_isolatedVertices_iff_isIsolatedSet]
  rw [hevent, prob_forall_isIsolatedSet_completeGraph hα hκ hD]
  set N : ℕ := Fintype.card X
  have hk_le : k ≤ N := by
    simpa [N] using Fintype.card_le_of_injective x hx
  have hN_pos : 1 ≤ N := Fintype.card_pos
  have h1_lt : ((1 : ℕ) : ℝ) < (N : ℝ) + κ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
    norm_num
    linarith
  have hnκ_pos : 0 < (N : ℝ) + κ := by linarith
  have hm1 : expGammaMoment α N κ 1 = (1 - 1 / ((N : ℝ) + κ)) ^ (-α) := by
    simpa using expGammaMoment_eq hα hnκ_pos h1_lt
  have hbase_pos : 0 < 1 - 1 / ((N : ℝ) + κ) :=
    sub_pos.mpr ((div_lt_one hnκ_pos).mpr (by simpa using h1_lt))
  have hkκ_pos : 0 < (k : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hκ
  simp only [D, Finset.card_singleton, Finset.prod_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [mul_div_assoc, expGammaMoment_sub_div_self hα hκ hk_le, hm1,
    ← Real.rpow_natCast _ k, ← Real.rpow_mul hbase_pos.le, Real.div_rpow hκ.le hkκ_pos.le]
  have hexp : -α * (k : ℝ) = -(k : ℝ) * α := by ring
  rw [hexp, mul_comm]

private lemma descFactorial_card_eq_sum_embedding {Y : Type*} [Fintype Y] [DecidableEq Y]
    (S : Finset Y) (k : ℕ) :
    (S.card.descFactorial k : ℝ) =
      ∑ g : Fin k ↪ Y, if ∀ i : Fin k, g i ∈ S then (1 : ℝ) else 0 := by
  classical
  let e : (Fin k ↪ S) ≃ {g : Fin k ↪ Y // ∀ i : Fin k, g i ∈ S} :=
    { toFun := fun f ↦
        ⟨⟨fun i ↦ (f i).1, fun i j h ↦ f.injective (Subtype.ext h)⟩, fun i ↦ (f i).2⟩
      invFun := fun g ↦
        ⟨fun i ↦ ⟨g.1 i, g.2 i⟩, fun i j h ↦ g.1.injective (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : S.card.descFactorial k =
      (Finset.univ.filter fun g : Fin k ↪ Y ↦ ∀ i : Fin k, g i ∈ S).card := by
    calc
      S.card.descFactorial k = Fintype.card (Fin k ↪ S) := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      _ = Fintype.card {g : Fin k ↪ Y // ∀ i : Fin k, g i ∈ S} := Fintype.card_congr e
      _ = (Finset.univ.filter fun g : Fin k ↪ Y ↦ ∀ i : Fin k, g i ∈ S).card :=
        Fintype.card_of_subtype _ fun _ ↦
          Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [hcard, Finset.sum_boole]

/-- Exact `k`-th descending factorial moment of the isolated-vertex count
`|(isolatedVertices (completeGraph X) ω)|`:
`|X|_{(k)} * (κ^α / (k + κ)^α) * (1 - 1 / (|X| + κ))^(-k α)`. -/
theorem integral_descFactorial_card_isolatedVertices {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    ∫ ω, (((isolatedVertices (SimpleGraph.completeGraph X) ω).card.descFactorial k : ℝ))
        ∂(poissonLoopEnsemble (SimpleGraph.completeGraph X)
          (unitConductance X) (constKilling X κ) α) =
      ((Fintype.card X).descFactorial k : ℝ) *
        (κ ^ α / ((k : ℝ) + κ) ^ α) *
        (1 - 1 / ((Fintype.card X : ℝ) + κ)) ^ (-(k : ℝ) * α) := by
  classical
  let G := SimpleGraph.completeGraph X
  let μ := poissonLoopEnsemble G (unitConductance X) (constKilling X κ) α
  let E : (Fin k ↪ X) → Set (LoopConfig G) :=
    fun g ↦ {ω : LoopConfig G | ∀ i : Fin k, g i ∈ isolatedVertices G ω}
  have hmE : ∀ g : Fin k ↪ X, MeasurableSet (E g) := fun g ↦ by
    have heq : E g = ⋂ i : Fin k, {ω : LoopConfig G | g i ∈ isolatedVertices G ω} := by
      ext ω
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_mem_isolatedVertices G (g i)
  have hfun : (fun ω : LoopConfig G ↦ (((isolatedVertices G ω).card.descFactorial k : ℝ))) =
      fun ω ↦ ∑ g : Fin k ↪ X, (E g).indicator (1 : LoopConfig G → ℝ) ω := by
    ext ω
    rw [descFactorial_card_eq_sum_embedding]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [E, Set.indicator_apply]
  change ∫ ω, (((isolatedVertices G ω).card.descFactorial k : ℝ)) ∂μ = _
  rw [hfun, integral_sum_indicator_one Finset.univ (fun g _ ↦ hmE g)]
  have hterm : ∀ g ∈ (Finset.univ : Finset (Fin k ↪ X)),
      μ.real (E g) =
        (κ ^ α / ((k : ℝ) + κ) ^ α) *
          (1 - 1 / ((Fintype.card X : ℝ) + κ)) ^ (-(k : ℝ) * α) :=
    fun g _ ↦ prob_forall_mem_isolatedVertices_completeGraph hα hκ g.injective
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Specialization of `integral_descFactorial_card_isolatedVertices` to `completeLoopEnsemble n κ α`
for `1 ≤ n`. -/
theorem integral_descFactorial_card_isolatedVertices_fin {n : ℕ} (hn : 1 ≤ n) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    ∫ ω, (((isolatedVertices (SimpleGraph.completeGraph (Fin n)) ω).card.descFactorial k : ℝ))
        ∂(completeLoopEnsemble n κ α) =
      (n.descFactorial k : ℝ) * (κ ^ α / ((k : ℝ) + κ) ^ α) *
        (1 - 1 / ((n : ℝ) + κ)) ^ (-(k : ℝ) * α) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [completeLoopEnsemble_def] using
    integral_descFactorial_card_isolatedVertices (X := Fin n) hα hκ k

end IsolatedVertices

/-! ### 5. Connectedness Eq. (4) (`\label{anis}`), `I_d`, and Proposition 3 (`\label{fksh}`) -/

section ClustersOfSize

private lemma ennreal_toReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ENNReal.toReal_mul, Finset.prod_insert ha, ih]

/-- Probability that the entire complete graph `SimpleGraph.completeGraph X` forms a single
connected cluster (`clusterPartition = ⊤`):
`P(C_α = ⊤) = c_{|X|}^(α) / m_{|X|}^(α)`. -/
theorem prob_clusterPartition_eq_top_completeGraph {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | clusterPartition (SimpleGraph.completeGraph X) ω = ⊤} =
      expGammaCumulant α (Fintype.card X) κ (Fintype.card X) /
        expGammaMoment α (Fintype.card X) κ (Fintype.card X) := by
  classical
  let topP : Finpartition (Finset.univ : Finset X) := ⊤
  have huniv_ne : (Finset.univ : Finset X) ≠ ⊥ :=
    Finset.nonempty_iff_ne_empty.mp Finset.univ_nonempty
  have hparts_top : topP.parts = {Finset.univ} := by
    obtain ⟨B, hB⟩ := topP.parts_nonempty huniv_ne
    have hsub : topP.parts ⊆ {Finset.univ} := Finpartition.parts_top_subset (Finset.univ : Finset X)
    have hB_eq : B = Finset.univ := Finset.mem_singleton.mp (hsub hB)
    ext C
    refine ⟨fun hC ↦ hsub hC, fun hC ↦ ?_⟩
    rcases Finset.mem_singleton.mp hC with rfl
    exact hB_eq ▸ hB
  have href_top : finpartitionsRefining topP = Finset.univ := by ext τ; simp [topP, le_top]
  rw [prob_clusterPartition_eq (SimpleGraph.completeGraph X) α topP, href_top,
    expGammaCumulant_eq_sum_finpartition α (Fintype.card X) κ
      (Finset.univ : Finset X) Finset.card_univ,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hprod_top :
      (∏ B : topP.parts, (((τ.restrict (topP.le B.2)).parts.card - 1).factorial : ℝ)) =
        ((τ.parts.card - 1).factorial : ℝ) := by
    have hcard_B : ∀ B : topP.parts,
        (τ.restrict (topP.le B.2)).parts.card = τ.parts.card := fun B ↦ by
      have hB_eq : B.1 = Finset.univ := Finset.mem_singleton.mp (hparts_top ▸ B.2)
      rw [card_parts_restrict (le_top : τ ≤ topP) B.2]
      congr 1; ext A; simp [hB_eq]
    simp_rw [hcard_B]
    simp [hparts_top]
  have hcard_top : topP.parts.card = 1 := by rw [hparts_top, Finset.card_singleton]
  rw [hcard_top, hprod_top, prob_clusterPartition_le_eq_expGammaMoment hα hκ τ, mul_div_assoc]

/-- Specialization of `prob_clusterPartition_eq_top_completeGraph` to `completeLoopEnsemble n κ α`
for `1 ≤ n`. -/
theorem prob_clusterPartition_eq_top_completeLoopEnsemble {n : ℕ} (hn : 1 ≤ n) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) :
    (completeLoopEnsemble n κ α).real
      {ω | clusterPartition (SimpleGraph.completeGraph (Fin n)) ω = ⊤} =
      expGammaCumulant α n κ n / expGammaMoment α n κ n := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [completeLoopEnsemble_def] using
    prob_clusterPartition_eq_top_completeGraph (X := Fin n) hα hκ

/-- Probability that the loops of `DL_α` supported inside a nonempty subset `D : Finset X` span `D`
as a single connected cluster: `c_{|D|}^(α) / m_{|D|}^(α)`. -/
theorem prob_restrictLoopConfig_clusterPartition_eq_top_completeGraph
    {X : Type*} [Fintype X] [DecidableEq X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {D : Finset X} (hD : D.Nonempty) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | clusterPartition ((SimpleGraph.completeGraph X).induce (D : Set X))
        (restrictLoopConfig D ω) = ⊤} =
      expGammaCumulant α (Fintype.card X) κ D.card /
        expGammaMoment α (Fintype.card X) κ D.card := by
  have _ : Nonempty D := hD.to_subtype
  have hlaw := hasLaw_restrictLoopConfig (SimpleGraph.completeGraph X)
    (unitConductance X) (constKilling X κ) α D
  have hmeas := measurableSet_clusterPartition_eq
    ((SimpleGraph.completeGraph X).induce (D : Set X)) ⊤
  have hmap := hlaw.measureReal_eq (p := fun ζ ↦
    clusterPartition ((SimpleGraph.completeGraph X).induce (D : Set X)) ζ = ⊤) hmeas
  rw [hmap]
  change (fun G₁ : SimpleGraph D ↦
      (poissonLoopEnsemble G₁ (restrictedConductance (unitConductance X) D)
        (restrictedKilling (unitConductance X) (constKilling X κ) D) α).real
      {ζ : LoopConfig G₁ | clusterPartition G₁ ζ = ⊤})
    ((SimpleGraph.completeGraph X).induce (D : Set X)) = _
  have hκ' : 0 < (Fintype.card X : ℝ) - (D.card : ℝ) + κ := by
    have hle : (D.card : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ D)
    linarith
  rw [induce_completeGraph X D, restrictedConductance_unitConductance,
    restrictedKilling_constKilling]
  dsimp only
  rw [prob_clusterPartition_eq_top_completeGraph hα hκ', Fintype.card_coe,
    expGammaCumulant_shift, expGammaMoment_shift]

/-- The finite set `I_d` of clusters of cardinality `d` in `clusterPartition G ω`. -/
@[expose] noncomputable def clustersOfSize {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) : Finset (Finset X) :=
  (clusterPartition G ω).parts.filter fun B ↦ B.card = d

/-- Unfolding equation for `clustersOfSize`. -/
theorem clustersOfSize_def {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) :
    clustersOfSize G d ω = (clusterPartition G ω).parts.filter fun B ↦ B.card = d :=
  rfl

/-- Characterization of membership in `clustersOfSize G d ω`. -/
@[simp, grind =]
theorem mem_clustersOfSize_iff {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) (ω : LoopConfig G) (B : Finset X) :
    B ∈ clustersOfSize G d ω ↔ B ∈ (clusterPartition G ω).parts ∧ B.card = d := by
  simp [clustersOfSize_def]

/-- The number of size-`1` clusters `|I_1|` equals `(isolatedVertices G ω).card`. -/
@[simp]
theorem card_clustersOfSize_one {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (ω : LoopConfig G) :
    (clustersOfSize G 1 ω).card = (isolatedVertices G ω).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ ({x} : Finset X))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ Finset.singleton_injective h) (fun B hB ↦ ?_)
  · rw [mem_clustersOfSize_iff]
    exact ⟨(mem_isolatedVertices_iff G ω x).mp hx, Finset.card_singleton x⟩
  · obtain ⟨hB_mem, hB_card⟩ := (mem_clustersOfSize_iff G 1 ω B).mp hB
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hB_card
    exact ⟨x, (mem_isolatedVertices_iff G ω x).mpr hB_mem, rfl⟩

/-- Measurability of `{ω | D ∈ (clusterPartition G ω).parts}`. -/
theorem measurableSet_mem_parts_clusterPartition {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (D : Finset X) :
    MeasurableSet {ω : LoopConfig G | D ∈ (clusterPartition G ω).parts} := by
  classical
  have heq : {ω : LoopConfig G | D ∈ (clusterPartition G ω).parts} =
      ⋃ Q ∈ (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset X) ↦ D ∈ Q.parts),
        {ω : LoopConfig G | clusterPartition G ω = Q} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    exact ⟨fun h ↦ ⟨clusterPartition G ω, h, rfl⟩, fun ⟨Q, hQ, heq⟩ ↦ heq ▸ hQ⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun Q _ ↦
    measurableSet_clusterPartition_eq G Q

/-- Measurability of the size-`d` cluster count `ω ↦ (clustersOfSize G d ω).card`. -/
@[fun_prop]
theorem measurable_card_clustersOfSize {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (d : ℕ) :
    Measurable fun ω : LoopConfig G ↦ (clustersOfSize G d ω).card := by
  have hsub : ∀ ω : LoopConfig G,
      clustersOfSize G d ω =
        (Finset.univ.filter fun B : Finset X ↦ B.card = d).filter
          (fun B ↦ B ∈ (clusterPartition G ω).parts) := by
    intro ω
    ext B
    simp [mem_clustersOfSize_iff, and_comm]
  have heq : (fun ω : LoopConfig G ↦ (clustersOfSize G d ω).card) =
      fun ω ↦ ∑ B ∈ Finset.univ.filter (fun B : Finset X ↦ B.card = d),
        if B ∈ (clusterPartition G ω).parts then (1 : ℕ) else 0 := by
    ext ω
    rw [hsub ω, Finset.sum_boole, Nat.cast_id]
  rw [heq]
  exact Finset.measurable_sum _ fun B _ ↦
    Measurable.ite (measurableSet_mem_parts_clusterPartition G B) measurable_const measurable_const

private lemma adj_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet
    {X : Type*} [DecidableEq X] {G : SimpleGraph X} {ω : LoopConfig G} {D : Finset X}
    (hiso : IsIsolatedSet G ω D) (x y : D) :
    (occupiedEdgeGraph G ω).Adj x.1 y.1 ↔
      (occupiedEdgeGraph (G.induce (D : Set X)) (restrictLoopConfig D ω)).Adj x y := by
  simp only [occupiedEdgeGraph_adj, Subtype.coe_ne_coe, restrictLoopConfig_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨ξ, hω, hξ⟩
    have hnot_disj : ¬ Disjoint ξ.vertices D :=
      Finset.not_disjoint_iff.mpr ⟨x.1, hξ.mem_vertices_left, x.2⟩
    have hsub : ξ.vertices ⊆ D := (hiso ξ hω).resolve_right hnot_disj
    have hmem : ξ ∈ Set.range (DiscreteLoop.ofInduce (G := G) (D := D)) := by
      rw [DiscreteLoop.range_ofInduce]
      exact hsub
    obtain ⟨ζ, rfl⟩ := hmem
    exact ⟨ζ, hω, (DiscreteLoop.hasEdge_ofInduce_iff ζ x y).mp hξ⟩
  · rintro ⟨ζ, hω, hζ⟩
    exact ⟨DiscreteLoop.ofInduce ζ, hω, (DiscreteLoop.hasEdge_ofInduce_iff ζ x y).mpr hζ⟩

private lemma reachable_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet
    {X : Type*} [DecidableEq X] {G : SimpleGraph X} {ω : LoopConfig G} {D : Finset X}
    (hiso : IsIsolatedSet G ω D) (x y : D) :
    (occupiedEdgeGraph G ω).Reachable x.1 y.1 ↔
      (occupiedEdgeGraph (G.induce (D : Set X)) (restrictLoopConfig D ω)).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro hrt
    have haux : ∀ {z : X}, Relation.ReflTransGen (occupiedEdgeGraph G ω).Adj x.1 z →
        ∃ hz : z ∈ D,
          Relation.ReflTransGen
            (occupiedEdgeGraph (G.induce (D : Set X)) (restrictLoopConfig D ω)).Adj x ⟨z, hz⟩ := by
      intro z hz_rt
      induction hz_rt with
      | refl => exact ⟨x.2, .refl⟩
      | @tail a b _ hab ih =>
        obtain ⟨ha, hreach_a⟩ := ih
        obtain ⟨hne, ξ, hω, hξ⟩ := hab
        have hsub : ξ.vertices ⊆ D := (hiso ξ hω).resolve_right
          (Finset.not_disjoint_iff.mpr ⟨a, hξ.mem_vertices_left, ha⟩)
        have hb : b ∈ D := hsub hξ.mem_vertices_right
        have hadj_D :
            (occupiedEdgeGraph (G.induce (D : Set X)) (restrictLoopConfig D ω)).Adj
              ⟨a, ha⟩ ⟨b, hb⟩ :=
          (adj_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet hiso ⟨a, ha⟩ ⟨b, hb⟩).mp
            ⟨hne, ξ, hω, hξ⟩
        exact ⟨hb, hreach_a.tail hadj_D⟩
    obtain ⟨hy, hreach⟩ := haux hrt
    exact hreach
  · intro hrt
    induction hrt with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      exact ih.tail ((adj_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet hiso a b).mpr hab)

/-- Structural cluster decomposition: a nonempty subset `D : Finset X` is a connected cluster of
`clusterPartition G ω` if and only if `D` is isolated in `ω` and the restricted configuration
`restrictLoopConfig D ω` connects all of `D`. -/
theorem mem_parts_clusterPartition_iff_isIsolatedSet_and_restrict_eq_top
    {X : Type*} [Fintype X] [DecidableEq X] (G : SimpleGraph X) (ω : LoopConfig G)
    {D : Finset X} (hD : D.Nonempty) :
    D ∈ (clusterPartition G ω).parts ↔
      IsIsolatedSet G ω D ∧
        clusterPartition (G.induce (D : Set X)) (restrictLoopConfig D ω) = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hD
  constructor
  · intro hmem
    have hiso : IsIsolatedSet G ω D := by
      rw [isIsolatedSet_iff_part_subset]
      intro x hx
      rw [(clusterPartition G ω).part_eq_of_mem hmem hx]
    refine ⟨hiso, (clusterPartition_eq_top_iff _ _).mpr fun u v ↦ ?_⟩
    rw [← reachable_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet hiso u v,
      ← mem_part_clusterPartition_iff, (clusterPartition G ω).part_eq_of_mem hmem u.2]
    exact v.2
  · rintro ⟨hiso, htop⟩
    have hpart_eq : (clusterPartition G ω).part x₀ = D := by
      ext y
      constructor
      · intro hy
        exact (isIsolatedSet_iff_part_subset G ω D).mp hiso x₀ hx₀ hy
      · intro hy
        rw [mem_part_clusterPartition_iff,
          reachable_occupiedEdgeGraph_restrict_iff_of_isIsolatedSet hiso ⟨x₀, hx₀⟩ ⟨y, hy⟩]
        exact (clusterPartition_eq_top_iff _ _).mp htop ⟨x₀, hx₀⟩ ⟨y, hy⟩
    rw [← hpart_eq]
    exact (clusterPartition G ω).part_mem.mpr (Finset.mem_univ x₀)

/-- Joint probability that pairwise disjoint nonempty subsets `D 0, ..., D (k - 1)` are all
clusters of `clusterPartition (completeGraph X) ω`, in moment-cumulant ratio form:
`((∏ i, c_{|D_i|}^(α)) * m_{|X| - ∑ |D_i|}^(α)) / m_{|X|}^(α)`. -/
theorem prob_forall_mem_parts_clusterPartition_eq_expGammaMoment
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {k : ℕ} {D : Fin k → Finset X} (hD_ne : ∀ i : Fin k, (D i).Nonempty)
    (hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | ∀ i : Fin k, D i ∈ (clusterPartition (SimpleGraph.completeGraph X) ω).parts} =
      ((∏ i : Fin k, expGammaCumulant α (Fintype.card X) κ (D i).card) *
          expGammaMoment α (Fintype.card X) κ (Fintype.card X - ∑ i : Fin k, (D i).card)) /
        expGammaMoment α (Fintype.card X) κ (Fintype.card X) := by
  classical
  let G := SimpleGraph.completeGraph X
  let μ := poissonLoopEnsemble G (unitConductance X) (constKilling X κ) α
  let Z : DiscreteLoop G → LoopConfig G → ℕ := fun ξ ω ↦ ω ξ
  let U : Option (Fin k) → Set (DiscreteLoop G)
    | none => {ξ : DiscreteLoop G | ∃ i : Fin k, ¬ (ξ.vertices ⊆ D i ∨ Disjoint ξ.vertices (D i))}
    | some i => {ξ : DiscreteLoop G | ξ.vertices ⊆ D i}
  let E : Option (Fin k) → Set (LoopConfig G)
    | none => {ω : LoopConfig G | ∀ i : Fin k, IsIsolatedSet G ω (D i)}
    | some i => {ω : LoopConfig G |
        clusterPartition (G.induce (D i : Set X)) (restrictLoopConfig (D i) ω) = ⊤}
  have hmZ : ∀ ξ : DiscreteLoop G, Measurable (Z ξ) := fun ξ ↦ measurable_pi_apply ξ
  have hmE_block : ∀ o : Option (Fin k),
      MeasurableSet[TauCeti.Probability.blockSigma Z (U o)] (E o) := by
    rintro (_ | i)
    · have heq : E none = ⋂ ξ ∈ U none, {ω : LoopConfig G | Z ξ ω = 0} := by
        ext ω
        simp only [E, U, Z, Set.mem_ofPred_eq, isIsolatedSet_iff, Set.mem_iInter]
        constructor
        · rintro hiso ξ ⟨i, hnot⟩
          exact Nat.eq_zero_of_not_pos fun hpos ↦ hnot (hiso i ξ hpos)
        · intro h0 i ξ hpos
          by_contra hnot
          exact hpos.ne' (h0 ξ ⟨i, hnot⟩)
      rw [heq]
      exact MeasurableSet.biInter (Set.to_countable _) fun ξ hξ ↦
        (TauCeti.Probability.measurable_blockSigma_of_mem hξ) (MeasurableSet.singleton 0)
    · have hm_rest : Measurable[TauCeti.Probability.blockSigma Z (U (some i))]
          (fun ω : LoopConfig G ↦ restrictLoopConfig (D i) ω) :=
        @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z (U (some i))) _ _ fun ζ ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := U (some i))
            (i := DiscreteLoop.ofInduce ζ) (DiscreteLoop.vertices_ofInduce_subset ζ)
      exact hm_rest (measurableSet_clusterPartition_eq (G.induce (D i : Set X)) ⊤)
  have hmE : ∀ o : Option (Fin k), MeasurableSet (E o) := fun o ↦
    TauCeti.Probability.blockSigma_le (U o) (fun ξ _ ↦ hmZ ξ) _ (hmE_block o)
  have hU_disj : (Set.univ : Set (Option (Fin k))).PairwiseDisjoint U := by
    have hnone_some : ∀ j : Fin k, Disjoint (U none) (U (some j)) := by
      intro j
      rw [Set.disjoint_iff]
      rintro ξ ⟨⟨i, hnot⟩, hsub_j⟩
      by_cases hij : i = j
      · exact hnot (Or.inl (hij ▸ hsub_j))
      · exact hnot (Or.inr ((hD_disj (Ne.symm hij)).mono_left hsub_j))
    rintro (_ | i) _ (_ | j) _ hne
    · exact (hne rfl).elim
    · exact hnone_some j
    · exact (hnone_some i).symm
    · rw [Function.onFun, Set.disjoint_iff]
      rintro ξ ⟨h1, h2⟩
      obtain ⟨v, hv⟩ := ξ.vertices_nonempty
      exact Finset.disjoint_left.mp (hD_disj fun hij ↦ hne (congrArg some hij)) (h1 hv) (h2 hv)
  have hindZ : iIndepFun Z μ := iIndepFun_poissonLoopEnsemble G _ _ α
  have hindE : ProbabilityTheory.iIndepSet E μ := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hmE]
    intro S
    induction S using Finset.induction_on with
    | empty => simp [measure_univ]
    | @insert o₀ S ho₀ ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ho₀, ← ih]
      have hdisj_union : Disjoint (U o₀) (⋃ o ∈ S, U o) := by
        rw [Set.disjoint_iUnion₂_right]
        intro o ho
        exact hU_disj (Set.mem_univ o₀) (Set.mem_univ o) (fun heq ↦ ho₀ (heq ▸ ho))
      have hind_blocks : Indep (TauCeti.Probability.blockSigma Z (U o₀))
          (TauCeti.Probability.blockSigma Z (⋃ o ∈ S, U o)) μ :=
        TauCeti.Probability.indep_blockSigma_of_disjoint hindZ hmZ hdisj_union
      have hmS : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ o ∈ S, U o)]
          (⋂ o ∈ S, E o) := by
        refine MeasurableSet.biInter S.countable_toSet fun o ho ↦ ?_
        exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem ho) _ (hmE_block o)
      exact (Indep_iff _ _ _).1 hind_blocks _ _ (hmE_block o₀) hmS
  have hevent : {ω : LoopConfig G | ∀ i : Fin k, D i ∈ (clusterPartition G ω).parts} =
      ⋂ o ∈ (Finset.univ : Finset (Option (Fin k))), E o := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left, Option.forall,
      E]
    simp_rw [mem_parts_clusterPartition_iff_isIsolatedSet_and_restrict_eq_top G ω (hD_ne _),
      forall_and]
  have hmeas_prod : μ (⋂ o ∈ (Finset.univ : Finset (Option (Fin k))), E o) =
      ∏ o : Option (Fin k), μ (E o) :=
    (ProbabilityTheory.iIndepSet_iff_meas_biInter hmE).mp hindE Finset.univ
  change μ.real {ω : LoopConfig G | ∀ i : Fin k, D i ∈ (clusterPartition G ω).parts} = _
  rw [hevent, measureReal_def, hmeas_prod, ennreal_toReal_prod Finset.univ (fun o ↦ μ (E o)),
    Fintype.prod_option]
  simp_rw [← measureReal_def]
  have hE_none : μ.real (E none) =
      ((∏ i : Fin k, expGammaMoment α (Fintype.card X) κ (D i).card) *
          expGammaMoment α (Fintype.card X) κ (Fintype.card X - ∑ i : Fin k, (D i).card)) /
        expGammaMoment α (Fintype.card X) κ (Fintype.card X) :=
    prob_forall_isIsolatedSet_completeGraph hα hκ hD_disj
  have hE_some : ∀ i : Fin k, μ.real (E (some i)) =
      expGammaCumulant α (Fintype.card X) κ (D i).card /
        expGammaMoment α (Fintype.card X) κ (D i).card :=
    fun i ↦ prob_restrictLoopConfig_clusterPartition_eq_top_completeGraph hα hκ (hD_ne i)
  rw [hE_none]
  simp_rw [hE_some, Finset.prod_div_distrib]
  set N : ℕ := Fintype.card X
  have hnκ : 0 < (N : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) hκ
  have hm_prod_ne : (∏ i : Fin k, expGammaMoment α N κ (D i).card) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (expGammaMoment_pos hα hnκ
      (by have : ((D i).card : ℝ) ≤ N := Nat.cast_le.mpr (D i).card_le_univ; linarith)).ne'
  have hmN_ne : expGammaMoment α N κ N ≠ 0 := (expGammaMoment_pos hα hnκ (by linarith)).ne'
  field_simp [hm_prod_ne, hmN_ne]

/-- Closed-form joint probability that pairwise disjoint nonempty subsets `D 0, ..., D (k - 1)` are
all clusters of `clusterPartition (completeGraph X) ω`:
`(∏ i, c_{|D_i|}^(α)) * (κ / (∑ |D_i| + κ))^α`. -/
theorem prob_forall_mem_parts_clusterPartition_completeGraph
    {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    {k : ℕ} {D : Fin k → Finset X} (hD_ne : ∀ i : Fin k, (D i).Nonempty)
    (hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j)) :
    (poissonLoopEnsemble (SimpleGraph.completeGraph X)
        (unitConductance X) (constKilling X κ) α).real
      {ω | ∀ i : Fin k, D i ∈ (clusterPartition (SimpleGraph.completeGraph X) ω).parts} =
      (∏ i : Fin k, expGammaCumulant α (Fintype.card X) κ (D i).card) *
        (κ / (((∑ i : Fin k, (D i).card : ℕ) : ℝ) + κ)) ^ α := by
  have hsum_le : (∑ i : Fin k, (D i).card) ≤ Fintype.card X := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hD_disj hij)]
    exact Finset.card_le_univ _
  rw [prob_forall_mem_parts_clusterPartition_eq_expGammaMoment hα hκ hD_ne hD_disj,
    mul_div_assoc, expGammaMoment_sub_div_self hα hκ hsum_le]

private abbrev DisjointTupleOfSize (X : Type*) (d k : ℕ) : Type _ :=
  {D : Fin k → Finset X //
    (∀ i : Fin k, (D i).card = d) ∧ ∀ i j : Fin k, i ≠ j → Disjoint (D i) (D j)}

private lemma card_disjointTupleOfSize (X : Type*) [Fintype X] [DecidableEq X] (d k : ℕ) :
    Fintype.card (DisjointTupleOfSize X d k) =
      ∏ j ∈ Finset.range k, (Fintype.card X - j * d).choose d := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    let _ : Unique (DisjointTupleOfSize X d 0) :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        uniq := fun ⟨D, _, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    exact Fintype.card_unique
  | succ k ih =>
    let stepEquiv : DisjointTupleOfSize X d (k + 1) ≃
        Σ p : DisjointTupleOfSize X d k,
          ↥((Finset.univ \ Finset.univ.biUnion p.1).powersetCard d) :=
      { toFun := fun ⟨D, hcard, hdisj⟩ ↦
          ⟨⟨fun i ↦ D i.castSucc, fun i ↦ hcard i.castSucc,
              fun i j hij ↦ hdisj i.castSucc j.castSucc ((Fin.castSucc_injective k).ne hij)⟩,
            ⟨D (Fin.last k), Finset.mem_powersetCard.mpr ⟨fun x hx ↦
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦ by
                obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp hxU
                exact Finset.disjoint_left.mp
                  (hdisj i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne) hxi hx⟩,
              hcard (Fin.last k)⟩⟩⟩
        invFun := fun ⟨⟨D₀, hcard₀, hdisj₀⟩, ⟨B, hB⟩⟩ ↦
          ⟨Fin.snoc D₀ B,
            Fin.forall_fin_succ'.mpr ⟨by simpa using hcard₀,
              by simpa using (Finset.mem_powersetCard.mp hB).2⟩,
            by
              have hB_sub := (Finset.mem_powersetCard.mp hB).1
              have hdisj_B : ∀ i : Fin k, Disjoint (D₀ i) B := fun i ↦
                Finset.disjoint_left.mpr fun x hxi hxB ↦
                  (Finset.mem_sdiff.mp (hB_sub hxB)).2
                    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩)
              intro a b
              refine Fin.lastCases ?_ (fun i ↦ ?_) a
              · refine Fin.lastCases (fun hab ↦ (hab rfl).elim) (fun j _ ↦ ?_) b
                simpa using (hdisj_B j).symm
              · refine Fin.lastCases (fun _ ↦ ?_) (fun j hij ↦ ?_) b
                · simpa using hdisj_B i
                · simpa using hdisj₀ i j fun h ↦ hij (congrArg Fin.castSucc h)⟩
        left_inv := fun ⟨D, _, _⟩ ↦ Subtype.ext (Fin.snoc_init_self D)
        right_inv := fun ⟨⟨D₀, _, _⟩, ⟨B, _⟩⟩ ↦ by
          ext : 1
          · ext i x; simp [Fin.snoc_castSucc]
          · ext x; simp [Fin.snoc_last] }
    have hfiber : ∀ p : DisjointTupleOfSize X d k,
        Fintype.card ↥((Finset.univ \ Finset.univ.biUnion p.1).powersetCard d) =
          (Fintype.card X - k * d).choose d := fun ⟨D₀, hcard₀, hdisj₀⟩ ↦ by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj₀ i j hij)]
      simp [hcard₀]
    rw [Fintype.card_congr stepEquiv, Fintype.card_sigma,
      Finset.sum_congr rfl (fun p _ ↦ hfiber p),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ih, Finset.prod_range_succ]

private lemma descFactorial_card_clustersOfSize_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) {d : ℕ} (hd : 1 ≤ d) (ω : LoopConfig G) (k : ℕ) :
    (((clustersOfSize G d ω).card.descFactorial k : ℝ)) =
      ∑ D : DisjointTupleOfSize X d k,
        if ∀ i : Fin k, D.1 i ∈ (clusterPartition G ω).parts then (1 : ℝ) else 0 := by
  classical
  rw [descFactorial_card_eq_sum_embedding (clustersOfSize G d ω) k]
  have hinj : ∀ D : DisjointTupleOfSize X d k, Function.Injective D.1 := by
    rintro ⟨D, hcard, hdisj⟩ i j hij
    dsimp only at hij
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hcard i]; omega)
    exact Finset.disjoint_left.mp (hdisj i j hne) hx (hij ▸ hx)
  let embOf : DisjointTupleOfSize X d k → (Fin k ↪ Finset X) := fun D ↦ ⟨D.1, hinj D⟩
  have hemb_inj : Function.Injective embOf := fun _ _ h ↦ Subtype.ext (congrArg DFunLike.coe h)
  have h1 : (∑ D : DisjointTupleOfSize X d k,
      if ∀ i : Fin k, D.1 i ∈ (clusterPartition G ω).parts then (1 : ℝ) else 0) =
      ∑ g ∈ Finset.univ.image embOf,
        if ∀ i : Fin k, g i ∈ clustersOfSize G d ω then (1 : ℝ) else 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    congr 1
    exact propext ⟨fun h i ↦ (mem_clustersOfSize_iff G d ω (D.1 i)).mpr ⟨h i, D.2.1 i⟩,
      fun h i ↦ ((mem_clustersOfSize_iff G d ω (D.1 i)).mp (h i)).1⟩
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg_not ↦ ?_
  rw [ite_eq_right_iff]
  intro hg_mem
  exact (hg_not (Finset.mem_image.mpr ⟨⟨g,
    fun i ↦ ((mem_clustersOfSize_iff G d ω (g i)).mp (hg_mem i)).2,
    fun i j hij ↦ (clusterPartition G ω).disjoint
      ((mem_clustersOfSize_iff G d ω (g i)).mp (hg_mem i)).1
      ((mem_clustersOfSize_iff G d ω (g j)).mp (hg_mem j)).1
      (g.injective.ne hij)⟩, Finset.mem_univ _, rfl⟩)).elim

/-- Exact `k`-th descending factorial moment of the size-`d` cluster count `|I_d|` (`1 ≤ d`) on
`SimpleGraph.completeGraph X`:
`(∏ j ∈ range k, C(|X| - j d, d)) * (c_d^(α))^k * (κ / (k d + κ))^α`. -/
theorem integral_descFactorial_card_clustersOfSize {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∫ ω, (((clustersOfSize (SimpleGraph.completeGraph X) d ω).card.descFactorial k : ℝ))
        ∂(poissonLoopEnsemble (SimpleGraph.completeGraph X)
          (unitConductance X) (constKilling X κ) α) =
      (∏ j ∈ Finset.range k, ((Fintype.card X - j * d).choose d : ℝ)) *
        (expGammaCumulant α (Fintype.card X) κ d) ^ k *
        (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α := by
  let G := SimpleGraph.completeGraph X
  let μ := poissonLoopEnsemble G (unitConductance X) (constKilling X κ) α
  let E : DisjointTupleOfSize X d k → Set (LoopConfig G) :=
    fun D ↦ {ω : LoopConfig G | ∀ i : Fin k, D.1 i ∈ (clusterPartition G ω).parts}
  have hmE : ∀ D : DisjointTupleOfSize X d k, MeasurableSet (E D) := fun D ↦ by
    have heq : E D = ⋂ i : Fin k, {ω : LoopConfig G | D.1 i ∈ (clusterPartition G ω).parts} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_mem_parts_clusterPartition G (D.1 i)
  have hfun : (fun ω : LoopConfig G ↦ (((clustersOfSize G d ω).card.descFactorial k : ℝ))) =
      fun ω ↦ ∑ D : DisjointTupleOfSize X d k, (E D).indicator (1 : LoopConfig G → ℝ) ω := by
    ext ω
    rw [descFactorial_card_clustersOfSize_eq_sum G hd ω k]
    exact Finset.sum_congr rfl fun D _ ↦ by simp [E, Set.indicator_apply]
  change ∫ ω, (((clustersOfSize G d ω).card.descFactorial k : ℝ)) ∂μ = _
  rw [hfun, integral_sum_indicator_one Finset.univ (fun D _ ↦ hmE D)]
  have hterm : ∀ D ∈ (Finset.univ : Finset (DisjointTupleOfSize X d k)),
      μ.real (E D) = (expGammaCumulant α (Fintype.card X) κ d) ^ k *
        (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α := fun D _ ↦ by
    have hD_ne : ∀ i : Fin k, (D.1 i).Nonempty := fun i ↦
      Finset.card_pos.mp (by rw [D.2.1 i]; omega)
    have hD_disj : Pairwise fun i j ↦ Disjoint (D.1 i) (D.1 j) := fun i j hij ↦ D.2.2 i j hij
    rw [prob_forall_mem_parts_clusterPartition_completeGraph hα hκ hD_ne hD_disj]
    simp [D.2.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, card_disjointTupleOfSize,
    nsmul_eq_mul, Nat.cast_prod, mul_assoc]

/-- Specialization of `integral_descFactorial_card_clustersOfSize` to `completeLoopEnsemble n κ α`
for `1 ≤ n` and `1 ≤ d`. -/
theorem integral_descFactorial_card_clustersOfSize_fin {n : ℕ} (hn : 1 ≤ n) {α κ : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∫ ω, (((clustersOfSize (SimpleGraph.completeGraph (Fin n)) d ω).card.descFactorial k : ℝ))
        ∂(completeLoopEnsemble n κ α) =
      (∏ j ∈ Finset.range k, ((n - j * d).choose d : ℝ)) *
        (expGammaCumulant α n κ d) ^ k *
        (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa [completeLoopEnsemble_def] using
    integral_descFactorial_card_clustersOfSize (X := Fin n) hα hκ hd k

end ClustersOfSize

end Papers.arxiv_2504_16976
