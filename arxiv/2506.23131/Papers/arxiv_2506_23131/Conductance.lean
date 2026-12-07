module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import TauCeti.Order.Lattice.Submodular

/-!
# Directed Graph Conductance and Submodular Transformations

Discrete digraph conductance, submodular transformations, and binary `{0, 1}` cut analysis for
Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance Estimation in Digraphs: Submodular
Transformation, Lovász Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`), modeled on real weight matrices `W : Matrix V V ℝ`
inside `namespace Papers.arxiv_2506_23131` over
`PaperLib.Combinatorics.Digraph.WeightedLaplacian` and `TauCeti.Order.Lattice.Submodular`.

## Main declarations

- **Degrees, volumes, and cuts**: `totalDegree`, `deltaDegree`, `digraphVol`, `HasPosTotalDegree`,
  `hasPosTotalDegree_iff_forall_min_digraphVol_pos`, `outCut`, `inCut`, `minDirCut`,
  `outCut_sub_inCut_eq_sum_deltaDegree`, `isSubmodular_outCut`, `isSubmodular_inCut`,
  `directedPath3`, `not_isSubmodular_minDirCut_directedPath3`.
- **Directed conductance**: `properBipartitions`, `outConductance`, `inConductance`,
  `dirConductance`, `minOutConductance`, `minInConductance`, `minDirConductance`,
  `exists_isLeast_dirConductance`, `minOutConductance_eq_minInConductance`,
  `minDirConductance_eq_min_minOutConductance_minInConductance`.
- **Submodular transformations**: `IsSubmodularTransformation`, `submodTransCut`,
  `submodTransConductance`, `minSubmodTransConductance`, `digraphArcTrans`,
  `isSubmodularTransformation_digraphArcTrans`, `minSubmodTransConductance_digraphArcTrans`.
- **Binary quadratic cut analysis**: `indVec`, `nonconstBinaryVecs`, `gurobiCutNum`, `gurobiRatio`,
  `gurobiCutNum_indVec`, `singleArc2`, `minDirConductance_singleArc2_ne_sInf_gurobiRatio`,
  `min_sum_max_sub_indVec_eq_minDirCut`, `sInf_repairedBinaryRatio_eq_minDirConductance`.

## Source correspondence

- `article.tex`:
  - Section 1 and Appendix B: Sections 1–2 below.
  - Section 2.1 (`\label{subsec: submodular}`, Example 2.2, Remark 2.3):
    `not_isSubmodular_minDirCut_directedPath3` and
    Section 3 below.
  - Section 4.1 (line 1114 `{0, 1}` quadratic formulation): Section 4 below.

## Formalization Notes

- `article.tex`, Section 4.1, line 1114 ("Compare with Gurobi"):
  for `x = indVec S`, `∑_{i,j} w_{ij} (x_i + x_j - 2 x_i x_j) = outCut W S + inCut W S`
  (`gurobiCutNum_indVec`), equal to `2 * minDirCut W S` on weight-balanced digraphs
  (`gurobiCutNum_indVec_of_isWeightBalanced`) and separating the `{0, 1}` ratio (`1`) from
  `minDirConductance` (`0`) on `singleArc2` (`minDirConductance_singleArc2_ne_sInf_gurobiRatio`).
  Replacing the numerator with
  `min (∑_{i,j} w_{ij} max(0, x_i - x_j)) (∑_{i,j} w_{ij} max(0, x_j - x_i))` recovers
  `minDirCut W S` (`min_sum_max_sub_indVec_eq_minDirCut`) and `minDirConductance W`
  (`sInf_repairedBinaryRatio_eq_minDirConductance`).
-/

public section

open Matrix
open scoped BigOperators Pointwise

namespace Papers.arxiv_2506_23131

/-! ### 1. Weighted digraph degrees, volumes, and directed cuts -/

section DegreesAndVolume
variable {V : Type*} [Fintype V]

/-- Total incident weight `d_v = d^+_v + d^-_v` of vertex `v` in a weighted digraph `W`. -/
def totalDegree (W : Matrix V V ℝ) (v : V) : ℝ := W.outWeight v + W.inWeight v

theorem totalDegree_def (W : Matrix V V ℝ) :
    totalDegree W = fun v ↦ W.outWeight v + W.inWeight v := by rfl
@[simp, grind =] theorem totalDegree_apply (W : Matrix V V ℝ) (v : V) :
    totalDegree W v = W.outWeight v + W.inWeight v := by rfl

/-- For a nonnegative weight matrix, every vertex has nonnegative total degree. -/
theorem totalDegree_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (v : V) :
    0 ≤ totalDegree W v :=
  add_nonneg (outWeight_nonneg hW.apply_nonneg v) (inWeight_nonneg hW.apply_nonneg v)

/-- Net degree imbalance `d^δ_v = d^+_v - d^-_v` of vertex `v` in a weighted digraph `W`. -/
def deltaDegree (W : Matrix V V ℝ) (v : V) : ℝ := W.outWeight v - W.inWeight v

theorem deltaDegree_def (W : Matrix V V ℝ) :
    deltaDegree W = fun v ↦ W.outWeight v - W.inWeight v := by rfl
@[simp, grind =] theorem deltaDegree_apply (W : Matrix V V ℝ) (v : V) :
    deltaDegree W v = W.outWeight v - W.inWeight v := by rfl

/-- The sum of degree imbalances `d^δ_v` over all vertices vanishes identically. -/
theorem sum_deltaDegree_eq_zero (W : Matrix V V ℝ) : ∑ v, deltaDegree W v = 0 := by
  simp only [deltaDegree_apply, Finset.sum_sub_distrib, sum_outWeight_eq_sum_inWeight, sub_self]

/-- Every vertex has zero degree imbalance if and only if `W` is weight-balanced. -/
theorem deltaDegree_eq_zero_iff_isWeightBalanced (W : Matrix V V ℝ) :
    (∀ v, deltaDegree W v = 0) ↔ W.IsWeightBalanced := by
  simp only [deltaDegree_apply, sub_eq_zero, isWeightBalanced_iff]

/-- Digraph volume `Vol(S) = ∑_{v ∈ S} d_v` of a vertex subset `S`. -/
def digraphVol (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, totalDegree W v

@[grind =] theorem digraphVol_def (W : Matrix V V ℝ) (S : Finset V) :
    digraphVol W S = ∑ v ∈ S, totalDegree W v := by rfl
@[simp, grind =] theorem digraphVol_empty (W : Matrix V V ℝ) : digraphVol W ∅ = 0 := by
  rw [digraphVol_def, Finset.sum_empty]
@[simp] theorem digraphVol_singleton (W : Matrix V V ℝ) (v : V) :
    digraphVol W {v} = totalDegree W v := by
  rw [digraphVol_def, Finset.sum_singleton]

/-- For a nonnegative weight matrix, the volume of every vertex subset is nonnegative. -/
theorem digraphVol_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    0 ≤ digraphVol W S := by
  rw [digraphVol_def]; exact Finset.sum_nonneg fun v _ ↦ totalDegree_nonneg hW v

/-- Total digraph volume `Vol(V)` equals twice the sum of all arc weights. -/
theorem digraphVol_univ_eq_two_mul_sum (W : Matrix V V ℝ) :
    digraphVol W Finset.univ = 2 * ∑ i, ∑ j, W i j := by
  rw [digraphVol_def]
  simp only [totalDegree_apply, Finset.sum_add_distrib, ← sum_outWeight_eq_sum_inWeight,
    outWeight_def, two_mul]

/-- Additivity of digraph volume across a vertex subset and its complement. -/
theorem digraphVol_add_digraphVol_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    digraphVol W S + digraphVol W Sᶜ = digraphVol W Finset.univ := by
  simp only [digraphVol_def]; exact Finset.sum_add_sum_compl S (totalDegree W)

/-- Predicate asserting that every vertex of `W` has strictly positive total degree `d_v > 0`. -/
@[expose] def HasPosTotalDegree (W : Matrix V V ℝ) : Prop := ∀ v, 0 < totalDegree W v

theorem hasPosTotalDegree_def (W : Matrix V V ℝ) :
    HasPosTotalDegree W ↔ ∀ v, 0 < totalDegree W v := Iff.rfl
@[grind =] theorem hasPosTotalDegree_iff {W : Matrix V V ℝ} :
    HasPosTotalDegree W ↔ ∀ v, 0 < totalDegree W v := Iff.rfl

/-- Under `HasPosTotalDegree`, every nonempty vertex subset has strictly positive volume. -/
theorem HasPosTotalDegree.digraphVol_pos_of_nonempty {W : Matrix V V ℝ} (hW : HasPosTotalDegree W)
    {S : Finset V} (hS : S.Nonempty) : 0 < digraphVol W S := by
  rw [digraphVol_def]; exact Finset.sum_pos (fun v _ ↦ hW v) hS

/-- Under `HasPosTotalDegree` on a nonempty vertex set, total volume `Vol(V)` is positive. -/
theorem HasPosTotalDegree.digraphVol_univ_pos [Nonempty V] {W : Matrix V V ℝ}
    (hW : HasPosTotalDegree W) : 0 < digraphVol W Finset.univ :=
  hW.digraphVol_pos_of_nonempty Finset.univ_nonempty

private lemma compl_nonempty_of_ne_univ [DecidableEq V] {S : Finset V} (hSu : S ≠ Finset.univ) :
    Sᶜ.Nonempty := by
  by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc
  exact hSu <| Finset.eq_univ_iff_forall.mpr fun x ↦ by
    by_contra hx; exact Finset.notMem_empty x (hc ▸ Finset.mem_compl.mpr hx)

/-- On a nontrivial finite vertex set, every vertex has positive total degree if and only if every
nonempty proper vertex subset `S` has `0 < min (digraphVol W S) (digraphVol W Sᶜ)`. -/
theorem hasPosTotalDegree_iff_forall_min_digraphVol_pos [DecidableEq V] [Nontrivial V]
    (W : Matrix V V ℝ) :
    HasPosTotalDegree W ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        0 < min (digraphVol W S) (digraphVol W Sᶜ) := by
  refine ⟨fun hW S hS hSu ↦ lt_min (hW.digraphVol_pos_of_nonempty hS)
    (hW.digraphVol_pos_of_nonempty (compl_nonempty_of_ne_univ hSu)), fun h v ↦ ?_⟩
  obtain ⟨w, hwv⟩ := exists_ne v
  have hnu : ({v} : Finset V) ≠ Finset.univ := fun hu ↦
    hwv <| Finset.mem_singleton.mp (hu.symm ▸ Finset.mem_univ w)
  exact (lt_min_iff.mp (h {v} (Finset.singleton_nonempty v) hnu)).1.trans_eq
    (digraphVol_singleton W v)

/-- Positive and negative witnesses for `HasPosTotalDegree` on `Fin 3` and `Fin 2`. -/
theorem hasPosTotalDegree_witnesses :
    HasPosTotalDegree directedCycle3 ∧ ¬ HasPosTotalDegree (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨fun v ↦ ?_, fun h ↦ by have h0 := h 0; simp at h0⟩
  rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases v <;> norm_num [directedCycle3_apply]

end DegreesAndVolume

section DirectedCuts
variable {V : Type*} [Fintype V]

/-- Directed outgoing cut weight `cut^+(S) = ∑_{i ∈ S} ∑_{j ∈ Sᶜ} W i j`. -/
noncomputable def outCut (W : Matrix V V ℝ) (S : Finset V) : ℝ := by
  classical exact ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j

/-- Directed incoming cut weight `cut^-(S) = ∑_{i ∈ Sᶜ} ∑_{j ∈ S} W i j`. -/
noncomputable def inCut (W : Matrix V V ℝ) (S : Finset V) : ℝ := by
  classical exact ∑ i ∈ Sᶜ, ∑ j ∈ S, W i j

/-- Minimum directed cut weight `cut(S) = min (outCut W S) (inCut W S)`. -/
noncomputable def minDirCut (W : Matrix V V ℝ) (S : Finset V) : ℝ := min (outCut W S) (inCut W S)

@[grind =] theorem outCut_def [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    outCut W S = ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[grind =] theorem inCut_def [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inCut W S = ∑ i ∈ Sᶜ, ∑ j ∈ S, W i j := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[grind =] theorem minDirCut_def (W : Matrix V V ℝ) (S : Finset V) :
    minDirCut W S = min (outCut W S) (inCut W S) := by rfl

theorem outCut_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    0 ≤ outCut W S := by
  classical
  rw [outCut_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW.apply_nonneg i j

theorem inCut_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    0 ≤ inCut W S := by
  classical
  rw [inCut_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hW.apply_nonneg i j

theorem minDirCut_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    0 ≤ minDirCut W S := by
  rw [minDirCut_def]; exact le_min (outCut_nonneg hW S) (inCut_nonneg hW S)

@[simp, grind =] theorem outCut_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    outCut W Sᶜ = inCut W S := by rw [outCut_def, inCut_def, compl_compl]
@[simp, grind =] theorem inCut_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inCut W Sᶜ = outCut W S := by rw [inCut_def, outCut_def, compl_compl]

/-- Incoming cut weight of `S` equals outgoing cut weight of `Sᶜ`. -/
theorem inCut_eq_outCut_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inCut W S = outCut W Sᶜ := (outCut_compl W S).symm

@[simp, grind =] theorem minDirCut_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    minDirCut W Sᶜ = minDirCut W S := by
  rw [minDirCut_def, minDirCut_def, outCut_compl, inCut_compl, min_comm]

@[simp, grind =] theorem outCut_empty (W : Matrix V V ℝ) : outCut W ∅ = 0 := by
  classical rw [outCut_def, Finset.sum_empty]
@[simp, grind =] theorem outCut_univ (W : Matrix V V ℝ) : outCut W Finset.univ = 0 := by
  classical simp [outCut_def]
@[simp, grind =] theorem inCut_empty (W : Matrix V V ℝ) : inCut W ∅ = 0 := by
  classical simp [inCut_def]
@[simp, grind =] theorem inCut_univ (W : Matrix V V ℝ) : inCut W Finset.univ = 0 := by
  classical simp [inCut_def]
@[simp, grind =] theorem minDirCut_empty (W : Matrix V V ℝ) : minDirCut W ∅ = 0 := by
  simp [minDirCut_def]
@[simp, grind =] theorem minDirCut_univ (W : Matrix V V ℝ) : minDirCut W Finset.univ = 0 := by
  simp [minDirCut_def]
@[simp] theorem outCut_transpose (W : Matrix V V ℝ) (S : Finset V) : outCut Wᵀ S = inCut W S := by
  classical rw [outCut_def, inCut_def]; simp only [transpose_apply]; exact Finset.sum_comm

/-- Cut-imbalance identity: `outCut W S - inCut W S` equals the sum of `deltaDegree` over `S`. -/
theorem outCut_sub_inCut_eq_sum_deltaDegree (W : Matrix V V ℝ) (S : Finset V) :
    outCut W S - inCut W S = ∑ v ∈ S, deltaDegree W v := by
  classical
  rw [outCut_def, inCut_def]
  have h1 : ∑ i ∈ S, W.outWeight i = (∑ i ∈ S, ∑ j ∈ S, W i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j := by
    simp only [outWeight_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S (fun j ↦ W i j)).symm
  have h2 : ∑ i ∈ S, W.inWeight i = (∑ i ∈ S, ∑ j ∈ S, W j i) + ∑ i ∈ Sᶜ, ∑ j ∈ S, W i j := by
    simp only [inWeight_def]
    rw [← Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_sum_compl S (fun j ↦ W j i),
      Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := Sᶜ)]
  have h3 : ∑ v ∈ S, deltaDegree W v = (∑ i ∈ S, W.outWeight i) - ∑ i ∈ S, W.inWeight i := by
    simp [Finset.sum_sub_distrib]
  rw [h3, h1, h2, Finset.sum_comm (s := S) (t := S) (f := fun i j ↦ W j i)]; ring

/-- On a weight-balanced digraph, outgoing and incoming cut weights coincide on every subset. -/
theorem outCut_eq_inCut_of_isWeightBalanced {W : Matrix V V ℝ} (hW : W.IsWeightBalanced)
    (S : Finset V) : outCut W S = inCut W S :=
  sub_eq_zero.mp <| (outCut_sub_inCut_eq_sum_deltaDegree W S).trans <|
    Finset.sum_eq_zero fun v _ ↦ by simp [hW.outWeight_eq_inWeight v]

omit [Fintype V] in
private lemma single_arc_cut_submodular [DecidableEq V] {w : ℝ} (hw : 0 ≤ w) (i j : V)
    (S T : Finset V) :
    (if i ∈ S ∪ T ∧ j ∉ S ∪ T then w else 0) + (if i ∈ S ∩ T ∧ j ∉ S ∩ T then w else 0) ≤
      (if i ∈ S ∧ j ∉ S then w else 0) + (if i ∈ T ∧ j ∉ T then w else 0) := by
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;>
    simp [hiS, hiT, hjS, hjT] <;> linarith

private lemma outCut_eq_double_sum_ite [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    outCut W S = ∑ i : V, ∑ j : V, if i ∈ S ∧ j ∉ S then W i j else 0 := by
  rw [outCut_def,
    ← Finset.sum_add_sum_compl S (fun i ↦ ∑ j : V, if i ∈ S ∧ j ∉ S then W i j else 0)]
  have h0 : ∑ i ∈ Sᶜ, ∑ j : V, (if i ∈ S ∧ j ∉ S then W i j else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Finset.mem_compl.mp hi]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_add_sum_compl S (fun j ↦ if i ∈ S ∧ j ∉ S then W i j else 0)]
  have h1 : ∑ j ∈ S, (if i ∈ S ∧ j ∉ S then W i j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [hj]
  rw [h1, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hi, Finset.mem_compl.mp hj]

/-- For a nonnegative weight matrix, `outCut W` is submodular on `Finset V`. -/
theorem isSubmodular_outCut [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    TauCeti.IsSubmodular (outCut W) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  change outCut W (S ∪ T) + outCut W (S ∩ T) ≤ outCut W S + outCut W T
  simp only [outCut_eq_double_sum_ite, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    single_arc_cut_submodular (hW.apply_nonneg i j) i j S T

/-- For a nonnegative weight matrix, `inCut W` is submodular on `Finset V`. -/
theorem isSubmodular_inCut [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    TauCeti.IsSubmodular (inCut W) := by
  have htr : Wᵀ.IsNonnegWeightMatrix := isNonnegWeightMatrix_transpose_iff.mpr hW
  simpa [funext (outCut_transpose W)] using isSubmodular_outCut htr

/-- Concrete loopless nonnegative directed path `0 → 1 → 2` on `Fin 3`. -/
def directedPath3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

theorem directedPath3_def :
    directedPath3 =
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := by rfl
@[simp, grind =] theorem directedPath3_apply (i j : Fin 3) :
    directedPath3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := by rfl

/-- `directedPath3` is loopless, nonnegative, and has positive total degree at all vertices. -/
theorem directedPath3_properties :
    directedPath3.IsNonnegWeightMatrix ∧ (∀ i, directedPath3 i i = 0) ∧
      HasPosTotalDegree directedPath3 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by fin_cases i <;> simp, fun v ↦ ?_⟩
  · simp only [directedPath3_apply]; split_ifs <;> norm_num
  · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases v <;> norm_num [directedPath3_apply]

/-- On `directedPath3` (`0 → 1 → 2`), `minDirCut` fails submodularity at `{0, 1}` and `{1, 2}`. -/
theorem not_isSubmodular_minDirCut_directedPath3 :
    ¬ TauCeti.IsSubmodular (minDirCut directedPath3) := by
  rw [TauCeti.isSubmodular_def]; push Not
  refine ⟨{0, 1}, {1, 2}, ?_⟩
  have hS_in : inCut directedPath3 {0, 1} = 0 := by
    rw [inCut_def, (by decide : ({0, 1} : Finset (Fin 3))ᶜ = {2})]; simp
  have hT_out : outCut directedPath3 {1, 2} = 0 := by
    rw [outCut_def, (by decide : ({1, 2} : Finset (Fin 3))ᶜ = {0})]; simp
  have hc1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  have h1_out : outCut directedPath3 {1} = 1 := by
    rw [outCut_def, hc1, Finset.sum_singleton, Finset.sum_pair (by decide)]; norm_num
  have h1_in : inCut directedPath3 {1} = 1 := by
    rw [inCut_def, hc1, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
    norm_num
  rw [(by decide : ({0, 1} : Finset (Fin 3)) ⊔ {1, 2} = Finset.univ),
    (by decide : ({0, 1} : Finset (Fin 3)) ⊓ {1, 2} = {1}), minDirCut_univ, minDirCut_def,
    minDirCut_def, minDirCut_def, h1_out, h1_in, hS_in, hT_out,
    min_eq_right (outCut_nonneg directedPath3_properties.1 _),
    min_eq_left (inCut_nonneg directedPath3_properties.1 _)]
  norm_num

/-- Existential `Fin 3` witness of a loopless nonnegative digraph whose `minDirCut` is not
submodular. -/
theorem exists_not_isSubmodular_minDirCut_fin_three :
    ∃ W : Matrix (Fin 3) (Fin 3) ℝ, W.IsNonnegWeightMatrix ∧ (∀ i, W i i = 0) ∧
      HasPosTotalDegree W ∧ ¬ TauCeti.IsSubmodular (minDirCut W) :=
  ⟨directedPath3, directedPath3_properties.1, directedPath3_properties.2.1,
    directedPath3_properties.2.2, not_isSubmodular_minDirCut_directedPath3⟩

end DirectedCuts

/-! ### 2. Directed conductance and the minimum conductance formula -/

section ProperBipartitions

/-- Set of nontrivial proper vertex subsets `{S : Finset V | S.Nonempty ∧ S ≠ Finset.univ}`. -/
def properBipartitions (V : Type*) [Fintype V] : Set (Finset V) :=
  {S | S.Nonempty ∧ S ≠ Finset.univ}

theorem properBipartitions_def (V : Type*) [Fintype V] :
    properBipartitions V = {S | S.Nonempty ∧ S ≠ Finset.univ} := by rfl
@[simp, grind =] theorem mem_properBipartitions_iff {V : Type*} [Fintype V] {S : Finset V} :
    S ∈ properBipartitions V ↔ S.Nonempty ∧ S ≠ Finset.univ := by rfl
theorem properBipartitions_finite (V : Type*) [Fintype V] : (properBipartitions V).Finite :=
  Set.toFinite _

/-- On a nontrivial finite type `V`, `properBipartitions V` is nonempty. -/
theorem properBipartitions_nonempty {V : Type*} [Fintype V] [Nontrivial V] :
    (properBipartitions V).Nonempty := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  exact ⟨{x}, Finset.singleton_nonempty x, fun hu ↦
    hxy (Finset.mem_singleton.mp (hu.symm ▸ Finset.mem_univ y)).symm⟩

/-- `properBipartitions V` is closed under set complementation `S ↦ Sᶜ`. -/
theorem compl_mem_properBipartitions {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}
    (hS : S ∈ properBipartitions V) : Sᶜ ∈ properBipartitions V := by
  rw [mem_properBipartitions_iff] at hS ⊢
  refine ⟨compl_nonempty_of_ne_univ hS.2, fun hSc ↦ ?_⟩
  obtain ⟨x, hx⟩ := hS.1
  exact (Finset.mem_compl.mp (hSc ▸ Finset.mem_univ x)) hx

@[grind =] theorem compl_mem_properBipartitions_iff {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset V} : Sᶜ ∈ properBipartitions V ↔ S ∈ properBipartitions V :=
  ⟨fun h ↦ compl_compl S ▸ compl_mem_properBipartitions h, compl_mem_properBipartitions⟩

end ProperBipartitions

section ConductanceAndMinFormula
variable {V : Type*} [Fintype V]

/-- Outgoing conductance `φ^+(S) = outCut W S / min (digraphVol W S) (digraphVol W Sᶜ)`. -/
noncomputable def outConductance (W : Matrix V V ℝ) (S : Finset V) : ℝ := by
  classical exact outCut W S / min (digraphVol W S) (digraphVol W Sᶜ)

/-- Incoming conductance `φ^-(S) = inCut W S / min (digraphVol W S) (digraphVol W Sᶜ)`. -/
noncomputable def inConductance (W : Matrix V V ℝ) (S : Finset V) : ℝ := by
  classical exact inCut W S / min (digraphVol W S) (digraphVol W Sᶜ)

/-- Directed conductance `φ_D(S) = minDirCut W S / min (digraphVol W S) (digraphVol W Sᶜ)`. -/
noncomputable def dirConductance (W : Matrix V V ℝ) (S : Finset V) : ℝ := by
  classical exact minDirCut W S / min (digraphVol W S) (digraphVol W Sᶜ)

@[grind =] theorem outConductance_def [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    outConductance W S = outCut W S / min (digraphVol W S) (digraphVol W Sᶜ) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[grind =] theorem inConductance_def [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inConductance W S = inCut W S / min (digraphVol W S) (digraphVol W Sᶜ) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[grind =] theorem dirConductance_def [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    dirConductance W S = minDirCut W S / min (digraphVol W S) (digraphVol W Sᶜ) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

@[simp, grind =] theorem outConductance_empty (W : Matrix V V ℝ) : outConductance W ∅ = 0 := by
  classical simp [outConductance_def]
@[simp, grind =] theorem outConductance_univ (W : Matrix V V ℝ) :
    outConductance W Finset.univ = 0 := by classical simp [outConductance_def]
@[simp, grind =] theorem inConductance_empty (W : Matrix V V ℝ) : inConductance W ∅ = 0 := by
  classical simp [inConductance_def]
@[simp, grind =] theorem inConductance_univ (W : Matrix V V ℝ) :
    inConductance W Finset.univ = 0 := by classical simp [inConductance_def]
@[simp, grind =] theorem dirConductance_empty (W : Matrix V V ℝ) : dirConductance W ∅ = 0 := by
  classical simp [dirConductance_def]
@[simp, grind =] theorem dirConductance_univ (W : Matrix V V ℝ) :
    dirConductance W Finset.univ = 0 := by classical simp [dirConductance_def]

theorem dirConductance_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    0 ≤ dirConductance W S := by
  classical
  rw [dirConductance_def]
  exact div_nonneg (minDirCut_nonneg hW S)
    (le_min (digraphVol_nonneg hW S) (digraphVol_nonneg hW Sᶜ))

@[simp, grind =] theorem outConductance_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    outConductance W Sᶜ = inConductance W S := by
  rw [outConductance_def, inConductance_def, outCut_compl, compl_compl, min_comm]
@[simp, grind =] theorem inConductance_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inConductance W Sᶜ = outConductance W S := by
  rw [inConductance_def, outConductance_def, inCut_compl, compl_compl, min_comm]

/-- Incoming conductance of `S` coincides with outgoing conductance of `Sᶜ`. -/
theorem inConductance_eq_outConductance_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    inConductance W S = outConductance W Sᶜ := (outConductance_compl W S).symm

@[simp, grind =] theorem dirConductance_compl [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    dirConductance W Sᶜ = dirConductance W S := by
  rw [dirConductance_def, dirConductance_def, minDirCut_compl, compl_compl, min_comm]

/-- For a nonnegative weight matrix, directed conductance equals
`min (outConductance W S) (inConductance W S)`. -/
theorem dirConductance_eq_min_outConductance_inConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    dirConductance W S = min (outConductance W S) (inConductance W S) := by
  classical
  have hd : 0 ≤ min (digraphVol W S) (digraphVol W Sᶜ) :=
    le_min (digraphVol_nonneg hW S) (digraphVol_nonneg hW Sᶜ)
  rw [dirConductance_def, outConductance_def, inConductance_def, minDirCut_def]
  rcases le_total (outCut W S) (inCut W S) with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hd)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hd)]

/-- Global outgoing conductance `φ^+(W) = inf_{∅ ≠ S ⊂ V} φ^+(S)`. -/
noncomputable def minOutConductance (W : Matrix V V ℝ) : ℝ :=
  sInf (outConductance W '' properBipartitions V)

/-- Global incoming conductance `φ^-(W) = inf_{∅ ≠ S ⊂ V} φ^-(S)`. -/
noncomputable def minInConductance (W : Matrix V V ℝ) : ℝ :=
  sInf (inConductance W '' properBipartitions V)

/-- Global directed conductance `φ_D(W) = inf_{∅ ≠ S ⊂ V} φ_D(S)`. -/
noncomputable def minDirConductance (W : Matrix V V ℝ) : ℝ :=
  sInf (dirConductance W '' properBipartitions V)

@[grind =] theorem minOutConductance_def (W : Matrix V V ℝ) :
    minOutConductance W = sInf (outConductance W '' properBipartitions V) := by rfl
@[grind =] theorem minInConductance_def (W : Matrix V V ℝ) :
    minInConductance W = sInf (inConductance W '' properBipartitions V) := by rfl
@[grind =] theorem minDirConductance_def (W : Matrix V V ℝ) :
    minDirConductance W = sInf (dirConductance W '' properBipartitions V) := by rfl

private lemma exists_isLeast_image_properBipartitions [Nontrivial V] (f : Finset V → ℝ) :
    ∃ S ∈ properBipartitions V,
      IsLeast (f '' properBipartitions V) (f S) ∧ f S = sInf (f '' properBipartitions V) := by
  let B : Finset (Finset V) := (properBipartitions_finite V).toFinset
  obtain ⟨S, hSB, hmin⟩ := B.exists_min_image f
    ((Set.Finite.toFinset_nonempty _).mpr properBipartitions_nonempty)
  have hS : S ∈ properBipartitions V := (Set.Finite.mem_toFinset _).mp hSB
  have hleast : IsLeast (f '' properBipartitions V) (f S) :=
    ⟨⟨S, hS, rfl⟩, fun _ ⟨T, hT, hTx⟩ ↦ hTx ▸ hmin T ((Set.Finite.mem_toFinset _).mpr hT)⟩
  exact ⟨S, hS, hleast, hleast.csInf_eq.symm⟩

theorem exists_isLeast_outConductance [Nontrivial V] (W : Matrix V V ℝ) :
    ∃ S ∈ properBipartitions V,
      IsLeast (outConductance W '' properBipartitions V) (outConductance W S) ∧
        outConductance W S = minOutConductance W := by
  rw [minOutConductance_def]; exact exists_isLeast_image_properBipartitions (outConductance W)

theorem exists_isLeast_inConductance [Nontrivial V] (W : Matrix V V ℝ) :
    ∃ S ∈ properBipartitions V,
      IsLeast (inConductance W '' properBipartitions V) (inConductance W S) ∧
        inConductance W S = minInConductance W := by
  rw [minInConductance_def]; exact exists_isLeast_image_properBipartitions (inConductance W)

/-- Attainment of `IsLeast` for `dirConductance W` on `properBipartitions V`. -/
theorem exists_isLeast_dirConductance [Nontrivial V] (W : Matrix V V ℝ) :
    ∃ S ∈ properBipartitions V,
      IsLeast (dirConductance W '' properBipartitions V) (dirConductance W S) ∧
        dirConductance W S = minDirConductance W := by
  rw [minDirConductance_def]; exact exists_isLeast_image_properBipartitions (dirConductance W)

theorem minOutConductance_le (W : Matrix V V ℝ) {S : Finset V} (hS : S ∈ properBipartitions V) :
    minOutConductance W ≤ outConductance W S := by
  rw [minOutConductance_def]
  exact csInf_le ((properBipartitions_finite V).image (outConductance W)).bddBelow ⟨S, hS, rfl⟩
theorem minInConductance_le (W : Matrix V V ℝ) {S : Finset V} (hS : S ∈ properBipartitions V) :
    minInConductance W ≤ inConductance W S := by
  rw [minInConductance_def]
  exact csInf_le ((properBipartitions_finite V).image (inConductance W)).bddBelow ⟨S, hS, rfl⟩
theorem minDirConductance_le (W : Matrix V V ℝ) {S : Finset V} (hS : S ∈ properBipartitions V) :
    minDirConductance W ≤ dirConductance W S := by
  rw [minDirConductance_def]
  exact csInf_le ((properBipartitions_finite V).image (dirConductance W)).bddBelow ⟨S, hS, rfl⟩
theorem minDirConductance_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    0 ≤ minDirConductance W := by
  rw [minDirConductance_def]
  exact Real.sInf_nonneg fun _ ⟨S, _, hS⟩ ↦ hS ▸ dirConductance_nonneg hW S

/-- Complement symmetry equates global outgoing conductance and global incoming conductance. -/
theorem minOutConductance_eq_minInConductance (W : Matrix V V ℝ) :
    minOutConductance W = minInConductance W := by
  classical
  rw [minOutConductance_def, minInConductance_def]; congr 1; ext y
  exact ⟨fun ⟨S, hS, hy⟩ ↦ ⟨Sᶜ, compl_mem_properBipartitions hS, by simpa using hy⟩,
    fun ⟨S, hS, hy⟩ ↦ ⟨Sᶜ, compl_mem_properBipartitions hS, by simpa using hy⟩⟩

/-- Minimum conductance identity: for a nonnegative weight matrix,
`minDirConductance W = min (minOutConductance W) (minInConductance W)`. -/
theorem minDirConductance_eq_min_minOutConductance_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) :
    minDirConductance W = min (minOutConductance W) (minInConductance W) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hemp : properBipartitions V = ∅ := by
      ext S; simp only [mem_properBipartitions_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, hx⟩
      exact not_not.mpr <| Finset.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim x y ▸ hx
    simp [minDirConductance_def, minOutConductance_def, minInConductance_def, hemp]
  · refine le_antisymm ?_ ?_
    · obtain ⟨S₀, hS₀, _, hmin⟩ := exists_isLeast_outConductance W
      obtain ⟨T₀, hT₀, _, hmin'⟩ := exists_isLeast_inConductance W
      have h1 : minDirConductance W ≤ outConductance W S₀ :=
        (minDirConductance_le W hS₀).trans <| by
          rw [dirConductance_eq_min_outConductance_inConductance hW S₀]; exact min_le_left _ _
      have h2 : minDirConductance W ≤ inConductance W T₀ :=
        (minDirConductance_le W hT₀).trans <| by
          rw [dirConductance_eq_min_outConductance_inConductance hW T₀]; exact min_le_right _ _
      exact le_min (hmin ▸ h1) (hmin' ▸ h2)
    · obtain ⟨S₀, hS₀, _, hmin⟩ := exists_isLeast_dirConductance W
      rw [← hmin, dirConductance_eq_min_outConductance_inConductance hW S₀]
      exact min_le_min (minOutConductance_le W hS₀) (minInConductance_le W hS₀)

/-- For a nonnegative weight matrix, `minDirConductance W = minOutConductance W`. -/
theorem minDirConductance_eq_minOutConductance {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    minDirConductance W = minOutConductance W := by
  rw [minDirConductance_eq_min_minOutConductance_minInConductance hW,
    ← minOutConductance_eq_minInConductance W, min_self]

/-- For a nonnegative weight matrix, `minDirConductance W = minInConductance W`. -/
theorem minDirConductance_eq_minInConductance {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) :
    minDirConductance W = minInConductance W := by
  rw [minDirConductance_eq_minOutConductance hW, minOutConductance_eq_minInConductance W]

end ConductanceAndMinFormula

/-! ### 3. Conductance under submodular transformations -/

section SubmodularTransformations

/-- A map `F : Finset V → E → ℝ` is a submodular transformation if every coordinate `S ↦ F S e`
is submodular on `Finset V`. -/
@[expose] def IsSubmodularTransformation {V E : Type*} [Lattice (Finset V)]
    (F : Finset V → E → ℝ) : Prop :=
  ∀ e, TauCeti.IsSubmodular (fun S ↦ F S e)

theorem isSubmodularTransformation_def {V E : Type*} [Lattice (Finset V)] (F : Finset V → E → ℝ) :
    IsSubmodularTransformation F ↔ ∀ e, TauCeti.IsSubmodular (fun S ↦ F S e) := Iff.rfl
@[grind =] theorem isSubmodularTransformation_iff {V E : Type*} [Lattice (Finset V)]
    {F : Finset V → E → ℝ} :
    IsSubmodularTransformation F ↔ ∀ e, TauCeti.IsSubmodular (fun S ↦ F S e) := Iff.rfl

/-- Cut function `cut_F(S) = ∑_e F_e(S)` induced by a transformation `F : Finset V → E → ℝ`. -/
def submodTransCut {V E : Type*} [Fintype E] (F : Finset V → E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, F S e

@[grind =] theorem submodTransCut_def {V E : Type*} [Fintype E] (F : Finset V → E → ℝ)
    (S : Finset V) : submodTransCut F S = ∑ e, F S e := by rfl

/-- The cut function `submodTransCut F` of any submodular transformation `F` is submodular. -/
theorem IsSubmodularTransformation.isSubmodular_submodTransCut {V E : Type*} [Lattice (Finset V)]
    [Fintype E] {F : Finset V → E → ℝ} (hF : IsSubmodularTransformation F) :
    TauCeti.IsSubmodular (submodTransCut F) := by
  classical
  have hsum : ∀ s : Finset E, TauCeti.IsSubmodular (fun S ↦ ∑ e ∈ s, F S e) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using TauCeti.isSubmodular_const (0 : ℝ)
    | insert a s has ih => simpa only [Finset.sum_insert has] using (hF a).add ih
  simpa only [funext (submodTransCut_def F)] using hsum Finset.univ

/-- Conductance `φ_F(S) = min (cut_F S) (cut_F Sᶜ) / min (Vol S) (Vol Sᶜ)` under `F`. -/
noncomputable def submodTransConductance {V E : Type*} [Fintype V] [Fintype E] (W : Matrix V V ℝ)
    (F : Finset V → E → ℝ) (S : Finset V) : ℝ := by
  classical
  exact min (submodTransCut F S) (submodTransCut F Sᶜ) / min (digraphVol W S) (digraphVol W Sᶜ)

@[grind =] theorem submodTransConductance_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (W : Matrix V V ℝ) (F : Finset V → E → ℝ) (S : Finset V) :
    submodTransConductance W F S =
      min (submodTransCut F S) (submodTransCut F Sᶜ) / min (digraphVol W S) (digraphVol W Sᶜ) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

@[simp, grind =] theorem submodTransConductance_compl {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (W : Matrix V V ℝ) (F : Finset V → E → ℝ) (S : Finset V) :
    submodTransConductance W F Sᶜ = submodTransConductance W F S := by
  rw [submodTransConductance_def, submodTransConductance_def, compl_compl, min_comm,
    min_comm (digraphVol W Sᶜ)]

/-- Global conductance `φ_F(W) = inf_{∅ ≠ S ⊂ V} φ_F(S)` under a transformation `F`. -/
noncomputable def minSubmodTransConductance {V E : Type*} [Fintype V] [Fintype E]
    (W : Matrix V V ℝ) (F : Finset V → E → ℝ) : ℝ :=
  sInf (submodTransConductance W F '' properBipartitions V)

@[grind =] theorem minSubmodTransConductance_def {V E : Type*} [Fintype V] [Fintype E]
    (W : Matrix V V ℝ) (F : Finset V → E → ℝ) :
    minSubmodTransConductance W F =
      sInf (submodTransConductance W F '' properBipartitions V) := by rfl

/-- Digraph single-arc transformation sending `(S, (i, j))` to `W i j` if `i ∈ S` and `j ∉ S`,
and `0` otherwise. -/
noncomputable def digraphArcTrans {V : Type*} (W : Matrix V V ℝ) (S : Finset V) (e : V × V) : ℝ :=
  by classical exact if e.1 ∈ S ∧ e.2 ∉ S then W e.1 e.2 else 0

theorem digraphArcTrans_def {V : Type*} [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    digraphArcTrans W S = fun e : V × V ↦ if e.1 ∈ S ∧ e.2 ∉ S then W e.1 e.2 else 0 := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[simp, grind =] theorem digraphArcTrans_apply {V : Type*} [DecidableEq V] (W : Matrix V V ℝ)
    (S : Finset V) (e : V × V) :
    digraphArcTrans W S e = if e.1 ∈ S ∧ e.2 ∉ S then W e.1 e.2 else 0 :=
  congrFun (digraphArcTrans_def W S) e

/-- For a nonnegative weight matrix `W`, `digraphArcTrans W` is a submodular transformation. -/
theorem isSubmodularTransformation_digraphArcTrans {V : Type*} [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : IsSubmodularTransformation (digraphArcTrans W) := fun e ↦ by
  rw [TauCeti.isSubmodular_def]; intro S T
  simpa only [digraphArcTrans_apply] using
    single_arc_cut_submodular (hW.apply_nonneg e.1 e.2) e.1 e.2 S T

/-- Summing `digraphArcTrans W` over all vertex pairs recovers `outCut W S`. -/
@[simp, grind =] theorem submodTransCut_digraphArcTrans {V : Type*} [Fintype V] (W : Matrix V V ℝ)
    (S : Finset V) : submodTransCut (digraphArcTrans W) S = outCut W S := by
  classical rw [submodTransCut_def, Fintype.sum_prod_type, outCut_eq_double_sum_ite]; simp

/-- Summing `digraphArcTrans W` at `Sᶜ` recovers `inCut W S`. -/
theorem submodTransCut_digraphArcTrans_compl {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (S : Finset V) : submodTransCut (digraphArcTrans W) Sᶜ = inCut W S := by
  rw [submodTransCut_digraphArcTrans, outCut_compl]

/-- Conductance under `digraphArcTrans W` coincides identically with `dirConductance W`. -/
@[simp, grind =] theorem submodTransConductance_digraphArcTrans {V : Type*} [Fintype V]
    (W : Matrix V V ℝ) (S : Finset V) :
    submodTransConductance W (digraphArcTrans W) S = dirConductance W S := by
  classical
  rw [submodTransConductance_def, dirConductance_def, submodTransCut_digraphArcTrans,
    submodTransCut_digraphArcTrans_compl, minDirCut_def]

/-- Global conductance under `digraphArcTrans W` coincides with `minDirConductance W`. -/
@[simp, grind =] theorem minSubmodTransConductance_digraphArcTrans {V : Type*} [Fintype V]
    (W : Matrix V V ℝ) :
    minSubmodTransConductance W (digraphArcTrans W) = minDirConductance W := by
  simp [minSubmodTransConductance_def, minDirConductance_def]

/-- Negative witness on `Fin 2`: a transformation failing `IsSubmodularTransformation`. -/
theorem exists_not_isSubmodularTransformation_fin_two :
    ∃ F : Finset (Fin 2) → (Fin 2 × Fin 2) → ℝ, ¬ IsSubmodularTransformation F := by
  refine ⟨fun S _ ↦ if S = Finset.univ then 1 else 0, fun hF ↦ ?_⟩
  have h01 := (hF (0, 1)).apply {0} {1}
  rw [(by decide : ({0} : Finset (Fin 2)) ⊔ {1} = Finset.univ),
    (by decide : ({0} : Finset (Fin 2)) ⊓ {1} = ∅)] at h01
  simp [(by decide : ({0} : Finset (Fin 2)) ≠ Finset.univ),
    (by decide : ({1} : Finset (Fin 2)) ≠ Finset.univ),
    (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)] at h01
  linarith

end SubmodularTransformations

/-! ### 4. Gurobi `{0, 1}` quadratic cut formula and erratum counterexample -/

section GurobiQuadraticFormula

/-- `{0, 1}`-indicator vector `𝟏_S` of a finite subset `S : Finset V`. -/
noncomputable def indVec {V : Type*} (S : Finset V) (i : V) : ℝ := by
  classical exact if i ∈ S then 1 else 0

theorem indVec_def {V : Type*} [DecidableEq V] (S : Finset V) :
    indVec S = fun i ↦ if i ∈ S then (1 : ℝ) else 0 := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[simp, grind =] theorem indVec_apply {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    indVec S i = if i ∈ S then 1 else 0 := congrFun (indVec_def S) i
theorem indVec_apply_of_mem {V : Type*} {S : Finset V} {i : V} (hi : i ∈ S) : indVec S i = 1 := by
  classical simp [hi]
theorem indVec_apply_of_notMem {V : Type*} {S : Finset V} {i : V} (hi : i ∉ S) :
    indVec S i = 0 := by classical simp [hi]
@[simp, grind =] theorem indVec_empty {V : Type*} : indVec (∅ : Finset V) = 0 := by
  classical ext i; simp
@[simp, grind =] theorem indVec_univ {V : Type*} [Fintype V] :
    indVec (Finset.univ : Finset V) = fun _ ↦ 1 := by classical ext i; simp
theorem indVec_compl {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (i : V) :
    indVec Sᶜ i = 1 - indVec S i := by by_cases hi : i ∈ S <;> simp [hi]
theorem indVec_eq_zero_or_one {V : Type*} (S : Finset V) (i : V) :
    indVec S i = 0 ∨ indVec S i = 1 := by classical by_cases hi : i ∈ S <;> simp [hi]

/-- Set of nonconstant `{0, 1}`-valued vectors `{x | (∀ i, x i = 0 ∨ x i = 1) ∧ x ≠ 0 ∧ x ≠ 1}`. -/
def nonconstBinaryVecs (V : Type*) : Set (V → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ x ≠ 0 ∧ x ≠ fun _ ↦ 1}

@[simp, grind =] theorem mem_nonconstBinaryVecs_iff {V : Type*} {x : V → ℝ} :
    x ∈ nonconstBinaryVecs V ↔ (∀ i, x i = 0 ∨ x i = 1) ∧ x ≠ 0 ∧ x ≠ fun _ ↦ 1 := by rfl

section FiniteGurobi
variable {V : Type*} [Fintype V]

theorem sum_totalDegree_mul_indVec (W : Matrix V V ℝ) (S : Finset V) :
    ∑ i, totalDegree W i * indVec S i = digraphVol W S := by
  classical
  simp only [indVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
    digraphVol_def]

theorem sum_totalDegree_mul_one_sub_indVec [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    ∑ i, totalDegree W i * (1 - indVec S i) = digraphVol W Sᶜ := by
  simp_rw [← indVec_compl S]; exact sum_totalDegree_mul_indVec W Sᶜ

/-- Quadratic cut numerator `∑_{i, j} W i j * (x i + x j - 2 * x i * x j)` in `{0, 1}` variables. -/
def gurobiCutNum (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, W i j * (x i + x j - 2 * x i * x j)

@[grind =] theorem gurobiCutNum_def (W : Matrix V V ℝ) (x : V → ℝ) :
    gurobiCutNum W x = ∑ i, ∑ j, W i j * (x i + x j - 2 * x i * x j) := by rfl
@[simp, grind =] theorem gurobiCutNum_zero (W : Matrix V V ℝ) : gurobiCutNum W 0 = 0 := by
  simp [gurobiCutNum_def]

/-- On a `{0, 1}`-indicator `indVec S`, `gurobiCutNum` evaluates to `outCut W S + inCut W S`. -/
theorem gurobiCutNum_indVec (W : Matrix V V ℝ) (S : Finset V) :
    gurobiCutNum W (indVec S) = outCut W S + inCut W S := by
  classical
  have hterm : ∀ i j : V,
      W i j * (indVec S i + indVec S j - 2 * indVec S i * indVec S j) =
        (if i ∈ S ∧ j ∉ S then W i j else 0) + (if i ∉ S ∧ j ∈ S then W i j else 0) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [indVec_apply, hi, hj, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        and_self, and_true, and_false] <;> ring
  rw [gurobiCutNum_def]
  simp_rw [hterm, Finset.sum_add_distrib, ← outCut_eq_double_sum_ite]
  congr 1
  have hin := outCut_eq_double_sum_ite Wᵀ S
  rw [outCut_transpose] at hin; rw [hin]
  simp only [transpose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [and_comm]

/-- On a weight-balanced digraph, `gurobiCutNum W (indVec S)` equals `2 * minDirCut W S`. -/
theorem gurobiCutNum_indVec_of_isWeightBalanced {W : Matrix V V ℝ} (hW : W.IsWeightBalanced)
    (S : Finset V) : gurobiCutNum W (indVec S) = 2 * minDirCut W S := by
  rw [gurobiCutNum_indVec W S, minDirCut_def, outCut_eq_inCut_of_isWeightBalanced hW S, min_self,
    two_mul]

/-- Binary ratio `gurobiCutNum W x / min (∑_i d_i x_i) (∑_i d_i (1 - x_i))`. -/
noncomputable def gurobiRatio (W : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  gurobiCutNum W x / min (∑ i, totalDegree W i * x i) (∑ i, totalDegree W i * (1 - x i))

@[grind =] theorem gurobiRatio_def (W : Matrix V V ℝ) (x : V → ℝ) :
    gurobiRatio W x =
      gurobiCutNum W x / min (∑ i, totalDegree W i * x i) (∑ i, totalDegree W i * (1 - x i)) := by
  rfl

private lemma image_indVec_properBipartitions :
    indVec '' properBipartitions V = nonconstBinaryVecs V := by
  classical
  ext x; refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨⟨i, hi⟩, hSu⟩ := mem_properBipartitions_iff.mp hS
    rw [mem_nonconstBinaryVecs_iff]
    refine ⟨indVec_eq_zero_or_one S, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have h10 := congrFun h0 i; simp [hi] at h10
    · obtain ⟨j, hj⟩ := compl_nonempty_of_ne_univ hSu
      have h01 := congrFun h1 j; simp [Finset.mem_compl.mp hj] at h01
  · rw [mem_nonconstBinaryVecs_iff]
    rintro ⟨h01, hx0, hx1⟩
    let S : Finset V := Finset.univ.filter fun i ↦ x i = 1
    have hind : indVec S = x := by ext i; rcases h01 i with hi | hi <;> simp [S, hi]
    have hne : S.Nonempty := by
      by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe
      exact hx0 (hind ▸ hSe ▸ indVec_empty)
    exact ⟨S, mem_properBipartitions_iff.mpr ⟨hne, fun hSu ↦ hx1 (hind ▸ hSu ▸ indVec_univ)⟩, hind⟩

theorem gurobiRatio_indVec (W : Matrix V V ℝ) (S : Finset V) :
    gurobiRatio W (indVec S) = outConductance W S + inConductance W S := by
  classical
  rw [gurobiRatio_def, gurobiCutNum_indVec, sum_totalDegree_mul_indVec,
    sum_totalDegree_mul_one_sub_indVec, outConductance_def, inConductance_def, add_div]

private lemma sum_max_sub_indVec_eq_outCut (W : Matrix V V ℝ) (S : Finset V) :
    (∑ i, ∑ j, W i j * max 0 (indVec S i - indVec S j)) = outCut W S := by
  classical
  rw [outCut_eq_double_sum_ite]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Exact `{0, 1}` minimum directed cut formula recovering `minDirCut W S`. -/
theorem min_sum_max_sub_indVec_eq_minDirCut (W : Matrix V V ℝ) (S : Finset V) :
    min (∑ i, ∑ j, W i j * max 0 (indVec S i - indVec S j))
      (∑ i, ∑ j, W i j * max 0 (indVec S j - indVec S i)) = minDirCut W S := by
  have hin : (∑ i, ∑ j, W i j * max 0 (indVec S j - indVec S i)) = inCut W S := by
    have h := sum_max_sub_indVec_eq_outCut Wᵀ S
    simp only [outCut_transpose, transpose_apply] at h; rwa [Finset.sum_comm] at h
  rw [sum_max_sub_indVec_eq_outCut, hin, minDirCut_def]

/-- Minimizing the repaired `max`-difference ratio over all nonconstant `{0, 1}` vectors equals
`minDirConductance W`. -/
theorem sInf_repairedBinaryRatio_eq_minDirConductance (W : Matrix V V ℝ) :
    sInf ((fun x : V → ℝ ↦
      min (∑ i, ∑ j, W i j * max 0 (x i - x j)) (∑ i, ∑ j, W i j * max 0 (x j - x i)) /
        min (∑ i, totalDegree W i * x i) (∑ i, totalDegree W i * (1 - x i))) ''
      nonconstBinaryVecs V) = minDirConductance W := by
  classical
  rw [← image_indVec_properBipartitions, ← Set.image_comp, minDirConductance_def]
  congr 1; ext y
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  simp only [Function.comp_apply, min_sum_max_sub_indVec_eq_minDirCut, sum_totalDegree_mul_indVec,
    sum_totalDegree_mul_one_sub_indVec, dirConductance_def]

end FiniteGurobi

/-- Single-arc digraph on `Fin 2` with weight `1` on `0 → 1` and `0` elsewhere. -/
def singleArc2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem singleArc2_def :
    singleArc2 = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem singleArc2_apply (i j : Fin 2) :
    singleArc2 i j = if i = 0 ∧ j = 1 then 1 else 0 := by rfl

/-- `singleArc2` is loopless, nonnegative, and has positive total degree `1` at every vertex. -/
theorem singleArc2_properties :
    singleArc2.IsNonnegWeightMatrix ∧ (∀ i, singleArc2 i i = 0) ∧
      HasPosTotalDegree singleArc2 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by fin_cases i <;> simp, fun v ↦ ?_⟩
  · simp only [singleArc2_apply]; split_ifs <;> norm_num
  · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases v <;> norm_num [singleArc2_apply]

/-- The directed conductance of `singleArc2` equals `0`. -/
theorem minDirConductance_singleArc2 : minDirConductance singleArc2 = 0 := by
  refine le_antisymm ?_ (minDirConductance_nonneg singleArc2_properties.1)
  have hmem : ({0} : Finset (Fin 2)) ∈ properBipartitions (Fin 2) :=
    mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩
  refine (minDirConductance_le singleArc2 hmem).trans_eq ?_
  have hin : inCut singleArc2 {0} = 0 := by
    rw [inCut_def, (by decide : ({0} : Finset (Fin 2))ᶜ = {1})]; simp
  rw [dirConductance_def, minDirCut_def, hin,
    min_eq_right (outCut_nonneg singleArc2_properties.1 _), zero_div]

/-- The infimum of `gurobiRatio singleArc2` over nonconstant `{0, 1}` vectors equals `1`. -/
theorem sInf_gurobiRatio_singleArc2 :
    sInf (gurobiRatio singleArc2 '' nonconstBinaryVecs (Fin 2)) = 1 := by
  have hprop : properBipartitions (Fin 2) = {{0}, {1}} := by
    ext S; simp only [mem_properBipartitions_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.nonempty_iff_ne_empty]; revert S; decide
  have hd : ∀ i : Fin 2, totalDegree singleArc2 i = 1 := fun i ↦ by
    rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> norm_num [singleArc2_apply]
  have hval : ∀ S : Finset (Fin 2), S = {0} ∨ S = {1} →
      gurobiRatio singleArc2 (indVec S) = 1 := by
    rintro S (rfl | rfl)
    · rw [gurobiRatio_indVec, outConductance_def, inConductance_def,
        (by decide : ({0} : Finset (Fin 2))ᶜ = {1}), outCut_def, inCut_def,
        (by decide : ({0} : Finset (Fin 2))ᶜ = {1}), digraphVol_singleton, digraphVol_singleton,
        hd 0, hd 1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_singleton]; norm_num
    · rw [gurobiRatio_indVec, outConductance_def, inConductance_def,
        (by decide : ({1} : Finset (Fin 2))ᶜ = {0}), outCut_def, inCut_def,
        (by decide : ({1} : Finset (Fin 2))ᶜ = {0}), digraphVol_singleton, digraphVol_singleton,
        hd 0, hd 1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_singleton]; norm_num
  have himg : gurobiRatio singleArc2 '' nonconstBinaryVecs (Fin 2) = {1} := by
    rw [← image_indVec_properBipartitions, ← Set.image_comp, hprop, Set.image_insert_eq,
      Set.image_singleton]
    simp [Function.comp_apply, hval {0} (Or.inl rfl), hval {1} (Or.inr rfl)]
  rw [himg, csInf_singleton]

/-- Counterexample to the `{0, 1}` quadratic conductance formula on unbalanced digraphs:
`minDirConductance singleArc2 = 0 ≠ 1`. -/
theorem minDirConductance_singleArc2_ne_sInf_gurobiRatio :
    minDirConductance singleArc2 ≠
      sInf (gurobiRatio singleArc2 '' nonconstBinaryVecs (Fin 2)) := by
  rw [minDirConductance_singleArc2, sInf_gurobiRatio_singleArc2]; exact zero_ne_one

end GurobiQuadraticFormula

end Papers.arxiv_2506_23131

end
