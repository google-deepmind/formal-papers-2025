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

public import Papers.arxiv_2506_23131.BoundaryIndicators
public import Papers.arxiv_2506_23131.SubproblemSolver

/-!
# Boundary-Detected Subgradient Selection and Strict Descent for Digraph Conductance

Boundary-detected subgradient selection (with Source Erratum 4 counterexamples and sharp repair)
and the exact strict-descent and stationarity equivalences of Theorem 3.4 in Sihong Shao, Chuan
Yang, and Xinyang Ye, *Conductance Estimation in Digraphs: Submodular Transformation, Lovász
Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`, Section 3.1, lines 863–945), developed in
`namespace Papers.arxiv_2506_23131` on top of `Papers.arxiv_2506_23131.BoundaryIndicators` and
`Papers.arxiv_2506_23131.SubproblemSolver`.

## Main declarations

- **Repaired Algorithm 3.2 subgradient selector**: `selectSubgradU`, `selectMedianPivot`,
  `selectSubgradV`, `selectSubgradY`, `selectSubgradient`, `selectSubgradU_mem_vecSubdiff`,
  `selectSubgradV_mem_vecSubdiff`, `selectSubgradY_mem_vecSubdiff`,
  `selectSubgradient_mem_vecSubdiff`, `selectSubgradient_apply_self`,
  `dsiBoundaryB_div_digraphVol_mem_image`.
- **Source Erratum 4 verbatim selector and counterexamples**: `paperSelectSubgradY`,
  `paperSelectSubgradient`, `paperSelectSubgradY_notMem_vecSubdiff_singleArc2`, `erratum4Digraph`,
  `erratum4Digraph_properties`, `paperSelectSubgradient_sum_abs_eq_one_erratum4Digraph`.
- **Theorem 3.4 strict-descent guarantee and equivalences**: `one_lt_sum_abs_selectSubgradient`,
  `dsiSubproblemVal_selectSubgradient_neg`, `dsiRatio_lt_of_isMinOn_selectSubgradient`,
  `dsiRatio_solveSubproblemTop_selectSubgradient_lt`,
  `dsiBoundarySet_nonempty_iff_exists_one_lt_sum_abs`,
  `dsiBoundarySet_nonempty_iff_exists_dsiSubproblemVal_neg`,
  `dsiBoundarySet_eq_empty_iff_forall_sum_abs_eq_one`,
  `dsiBoundarySet_eq_empty_iff_forall_dsiSubproblemVal_eq_zero`,
  `dsiRatio_solveSubproblemTop_selectSubgradient_erratum4Digraph_lt`,
  `dsiBoundarySet_singleArc2_signedInd_eq_empty`.

## Source correspondence

- `article.tex`, Section 3.1:
  - Algorithm 3.2 (`\label{alg:subgradient selection}`, lines 900–938): Section 1 below.
  - Theorem 3.4 (`\label{them:subgradient select strict decrease}`, lines 863–897): Section 3
    below.

## Formalization Notes

- `article.tex`, Section 3.1, Algorithm 3.2, lines 931–934
  (`arXiv:2506.23131v1`): defines the `y`-component as `χ_{i*} d^δ` when `J(x) = 0` and
  `sign(J(x)) d^δ` otherwise. Two independent edge cases arise:
  1. When `J_0(x) < 0`, `J(x) = |J_0(x)| > 0`, so `sign(J(x)) = 1 ≠ sign(J_0(x)) = -1`,
     producing `+d^δ ∉ ∂J(x)` and `s ∉ ∂Q_r(x)` on `singleArc2` at `![-1, 1]`
     (`paperSelectSubgradY_notMem_vecSubdiff_singleArc2`).
  2. When `J(x) = 0` and `d^δ_{i*} < 0`, `χ_{i*} d^δ_{i*} = -χ_{i*} |d^δ_{i*}|`, whereas achieving
     `b_{i*}` requires `+χ_{i*} |d^δ_{i*}| = χ_{i*} sign(d^δ_{i*}) d^δ_{i*}`; on
     `erratum4Digraph` at `![0, 1, 1]`, `1 ∈ V_b` (`V_b = {1}`) yet the verbatim selector gives a
     valid subgradient with `∑ i, |s i| = 1` and `L(s) = 0`
     (`paperSelectSubgradient_sum_abs_eq_one_erratum4Digraph`).
  Replacing `sign(J)` with `posSign (netImbalance W x)` and `χ_{i*} d^δ` with
  `(χ_{i*} * posSign (d^δ_{i*})) d^δ` (`selectSubgradY`, `selectSubgradient`) makes
  `selectSubgradient ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`, recovers `b_{i*} / Vol(V)`
  at coordinate `i*`, and restores `1 < ∑ i, |s i|` and `dsiSubproblemVal p s < 0` whenever
  `i* ∈ V_b`.
-/

public section

open Matrix Optimization
open scoped BigOperators

namespace Papers.arxiv_2506_23131

/-! ### 1. Repaired boundary-detected subgradient selector (Algorithm 3.2) -/

section SubgradientSelector
variable {V : Type*} [Fintype V]

/-- Edge-sum subgradient component `u` constructed from boundary signs `dsiBoundaryChi W`,
permutation `σ`, and target vertex `iStar`. -/
noncomputable def selectSubgradU (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) : ℝ := by
  classical
  exact if i = iStar then
      edgeSubgradP W x iStar +
        ∑ j ∈ negEqNeighbors W x iStar, symWeight W iStar j * dsiBoundaryChi W x α iStar
    else if i ∈ negEqNeighbors W x iStar then
      edgeSubgradP W x i + symWeight W i iStar * dsiBoundaryChi W x α iStar +
        ∑ j ∈ (negEqNeighbors W x i).erase iStar,
          symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i)
    else
      edgeSubgradP W x i +
        ∑ j ∈ negEqNeighbors W x i,
          symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i)

theorem selectSubgradU_def [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradU W x α σ iStar = fun i ↦
      if i = iStar then
        edgeSubgradP W x iStar +
          ∑ j ∈ negEqNeighbors W x iStar, symWeight W iStar j * dsiBoundaryChi W x α iStar
      else if i ∈ negEqNeighbors W x iStar then
        edgeSubgradP W x i + symWeight W i iStar * dsiBoundaryChi W x α iStar +
          ∑ j ∈ (negEqNeighbors W x i).erase iStar,
            symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i)
      else
        edgeSubgradP W x i +
          ∑ j ∈ negEqNeighbors W x i,
            symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

theorem selectSubgradU_apply [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) :
    selectSubgradU W x α σ iStar i =
      if i = iStar then
        edgeSubgradP W x iStar +
          ∑ j ∈ negEqNeighbors W x iStar, symWeight W iStar j * dsiBoundaryChi W x α iStar
      else if i ∈ negEqNeighbors W x iStar then
        edgeSubgradP W x i + symWeight W i iStar * dsiBoundaryChi W x α iStar +
          ∑ j ∈ (negEqNeighbors W x i).erase iStar,
            symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i)
      else
        edgeSubgradP W x i +
          ∑ j ∈ negEqNeighbors W x i,
            symWeight W i j * dsiBoundaryChi W x α (if σ.symm i ≤ σ.symm j then j else i) := by
  exact congrFun (selectSubgradU_def W x α σ iStar) i

/-- Evaluation of `selectSubgradU W` at the selected vertex `iStar`. -/
@[simp, grind =] theorem selectSubgradU_apply_self (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradU W x α σ iStar iStar =
      edgeSubgradP W x iStar + dsiBoundaryChi W x α iStar * edgeSubgradQ W x iStar := by
  classical
  simp only [selectSubgradU_apply, ↓reduceIte, ← Finset.sum_mul, ← edgeSubgradQ_def]; ring

/-- For any nonnegative weight matrix `W`, `selectSubgradU W x α σ iStar` belongs to
`vecSubdiff (edgeSumAbs W) x`. -/
theorem selectSubgradU_mem_vecSubdiff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) (α : ℝ) (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradU W x α σ iStar ∈ vecSubdiff (edgeSumAbs W) x := by
  classical
  let pick : V → V → V := fun a b ↦ if σ.symm a ≤ σ.symm b then b else a
  have hpick_comm : ∀ a b, pick a b = pick b a := fun a b ↦ by
    dsimp only [pick]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : σ.symm a ≠ σ.symm b := σ.symm.injective.ne hab
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt.le, not_le.mpr hlt]
      · simp [not_le.mpr hgt, hgt.le]
  let η : V → V → ℝ := fun a b ↦
    if x a + x b = 0 then
      if a = iStar ∨ b = iStar then dsiBoundaryChi W x α iStar
      else dsiBoundaryChi W x α (pick a b)
    else posSign (x a + x b)
  have hsym : ∀ a b, η a b = η b a := fun a b ↦ by
    dsimp only [η]; rw [add_comm (x b) (x a), hpick_comm a b]; simp only [or_comm]
  have hη : ∀ a b, η a b ∈ setSgn (x a + x b) := fun a b ↦ by
    dsimp only [η]
    split_ifs with h0 hstar
    · rw [h0, setSgn_zero]
      exact abs_le.mp (le_of_eq (abs_dsiBoundaryChiOf W (dsiRatio W x) x α iStar))
    · rw [h0, setSgn_zero]
      exact abs_le.mp (le_of_eq (abs_dsiBoundaryChiOf W (dsiRatio W x) x α (pick a b)))
    · exact posSign_mem_setSgn _
  have hu_eq : selectSubgradU W x α σ iStar = fun i ↦ ∑ j, symWeight W i j * η i j := by
    ext i
    have hsplit : (∑ j, symWeight W i j * η i j) =
        edgeSubgradP W x i + ∑ j ∈ negEqNeighbors W x i, symWeight W i j * η i j := by
      rw [edgeSubgradP_eq_sum_ne_zero W x i, ← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ) (p := fun j ↦ j ∈ negEqNeighbors W x i)]
      have hterm1 : (∑ j, if x i + x j = 0 then 0 else symWeight W i j * posSign (x i + x j)) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ negEqNeighbors W x i), symWeight W i j * η i j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ negEqNeighbors W x i
        · have hj0 : x i + x j = 0 := (mem_negEqNeighbors_iff.mp hj).2
          simp [hj, hj0]
        · rw [mem_negEqNeighbors_iff, not_and_or] at hj
          rcases hj with hw0 | hx0
          · rw [not_not.mp hw0]; simp
          · dsimp only [η]; simp [hx0]
      have hterm2 : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ negEqNeighbors W x i),
          symWeight W i j * η i j) =
          ∑ j ∈ negEqNeighbors W x i, symWeight W i j * η i j := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← hterm1, hterm2, add_comm]
    rw [hsplit, selectSubgradU_apply]
    by_cases hi : i = iStar
    · subst hi; simp only [↓reduceIte, add_right_inj]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : x i + x j = 0 := (mem_negEqNeighbors_iff.mp hj).2
      dsimp only [η]; simp [hj0]
    · by_cases hmem : i ∈ negEqNeighbors W x iStar
      · have hmem' : iStar ∈ negEqNeighbors W x i :=
          (mem_negEqNeighbors_comm W x iStar i).mp hmem
        simp only [hi, hmem, ↓reduceIte]
        rw [← Finset.add_sum_erase (negEqNeighbors W x i) (fun j ↦ symWeight W i j * η i j) hmem']
        have hself : η i iStar = dsiBoundaryChi W x α iStar := by
          have hj0 : x i + x iStar = 0 := (mem_negEqNeighbors_iff.mp hmem').2
          dsimp only [η]; simp [hj0]
        rw [hself, ← add_assoc, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ iStar := (Finset.mem_erase.mp hj).1
        have hj0 : x i + x j = 0 := (mem_negEqNeighbors_iff.mp (Finset.mem_of_mem_erase hj)).2
        dsimp only [η, pick]; simp [hj0, hi, hji]
      · have hmem' : iStar ∉ negEqNeighbors W x i :=
          mt (mem_negEqNeighbors_comm W x i iStar).mp hmem
        simp only [hi, hmem, ↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ iStar := fun heq ↦ hmem' (heq ▸ hj)
        have hj0 : x i + x j = 0 := (mem_negEqNeighbors_iff.mp hj).2
        dsimp only [η, pick]; simp [hj0, hi, hji]
  rw [hu_eq]
  exact mem_vecSubdiff_edgeSumAbs_of_symm_signs hW hsym fun i j _ ↦ hη i j

/-- Median pivot vertex `j* ∈ medianCoords x α`: equal to `iStar` if `iStar ∈ medianCoords x α`,
and otherwise maximizing `σ.symm` over `medianCoords x α`. -/
noncomputable def selectMedianPivot (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) : V := by
  classical
  exact if iStar ∈ medianCoords x α then iStar
    else if hne : (medianCoords x α).Nonempty then
      σ (((medianCoords x α).image σ.symm).max' (hne.image σ.symm))
    else iStar

theorem selectMedianPivot_def [DecidableEq V] (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectMedianPivot x α σ iStar =
      if iStar ∈ medianCoords x α then iStar
      else if hne : (medianCoords x α).Nonempty then
        σ (((medianCoords x α).image σ.symm).max' (hne.image σ.symm))
      else iStar := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

/-- When `2 ≤ (medianCoords x α).card`, `selectMedianPivot x α σ iStar` belongs to
`medianCoords x α`. -/
theorem selectMedianPivot_mem_medianCoords {x : V → ℝ} {α : ℝ}
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) (hcard : 2 ≤ (medianCoords x α).card) :
    selectMedianPivot x α σ iStar ∈ medianCoords x α := by
  classical
  rw [selectMedianPivot_def]
  by_cases hi : iStar ∈ medianCoords x α
  · simp [hi]
  · have hne : (medianCoords x α).Nonempty := Finset.card_pos.mp (by omega)
    simp only [hi, hne, ↓reduceDIte, ↓reduceIte]
    obtain ⟨t, ht, heq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem ((medianCoords x α).image σ.symm) (hne.image σ.symm))
    rwa [← heq, σ.apply_symm_apply]

/-- Median-deviation subgradient component `v` constructed from `dsiBoundaryA W`, permutation `σ`,
and target vertex `iStar`. -/
noncomputable def selectSubgradV (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) : ℝ := by
  classical
  exact if (medianCoords x α).card ≤ 1 then
      if i ∈ medianCoords x α then medianImbalanceA W x α else dsiBoundaryA W x α i
    else
      let jStar := selectMedianPivot x α σ iStar
      if i = jStar ∨ i ∉ medianCoords x α then dsiBoundaryA W x α i
      else
        ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) /
          (medianWeightB W x α - totalDegree W jStar)) * totalDegree W i

theorem selectSubgradV_def [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradV W x α σ iStar = fun i ↦
      if (medianCoords x α).card ≤ 1 then
        if i ∈ medianCoords x α then medianImbalanceA W x α else dsiBoundaryA W x α i
      else
        let jStar := selectMedianPivot x α σ iStar
        if i = jStar ∨ i ∉ medianCoords x α then dsiBoundaryA W x α i
        else
          ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) /
            (medianWeightB W x α - totalDegree W jStar)) * totalDegree W i := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

theorem selectSubgradV_apply [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) :
    selectSubgradV W x α σ iStar i =
      if (medianCoords x α).card ≤ 1 then
        if i ∈ medianCoords x α then medianImbalanceA W x α else dsiBoundaryA W x α i
      else
        let jStar := selectMedianPivot x α σ iStar
        if i = jStar ∨ i ∉ medianCoords x α then dsiBoundaryA W x α i
        else
          ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) /
            (medianWeightB W x α - totalDegree W jStar)) * totalDegree W i := by
  exact congrFun (selectSubgradV_def W x α σ iStar) i

/-- Evaluation of `selectSubgradV W` at the selected vertex `iStar`. -/
@[simp, grind =] theorem selectSubgradV_apply_self (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradV W x α σ iStar iStar = dsiBoundaryA W x α iStar := by
  classical
  rw [selectSubgradV_apply]
  by_cases hcard : (medianCoords x α).card ≤ 1
  · simp only [hcard, ↓reduceIte]
    by_cases hi : iStar ∈ medianCoords x α
    · simp only [hi, ↓reduceIte]
      exact (dsiBoundaryAOf_of_card_le_one W (dsiRatio W x) hi hcard).symm
    · simp [hi]
  · simp only [hcard, ↓reduceIte]
    by_cases hi : iStar ∈ medianCoords x α
    · have hpiv : selectMedianPivot x α σ iStar = iStar := by simp [selectMedianPivot_def, hi]
      simp [hpiv]
    · simp [hi]

/-- For any nonnegative weight matrix `W` with positive total degrees and weighted median
`α ∈ weightedMedians W x`, `selectSubgradV W x α σ iStar` belongs to
`vecSubdiff (weightedMedianDev W) x`. -/
theorem selectSubgradV_mem_vecSubdiff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradV W x α σ iStar ∈ vecSubdiff (weightedMedianDev W) x := by
  classical
  rw [mem_vecSubdiff_weightedMedianDev_iff hW hα]
  have habsA := (mem_weightedMedians_iff_abs_le hW).mp hα
  by_cases hcard : (medianCoords x α).card ≤ 1
  · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · simp only [selectSubgradV_apply, hcard, hi, ↓reduceIte]
      exact dsiBoundaryAOf_of_notMem_medianCoords W (dsiRatio W x) hi
    · simp only [selectSubgradV_apply, hcard, hi, ↓reduceIte]
      have hcard1 : (medianCoords x α).card = 1 := by
        have h0 : 0 < (medianCoords x α).card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
      have hmed_eq : medianCoords x α = {i} := (Finset.mem_singleton.mp (ha_eq ▸ hi)) ▸ ha_eq
      have hB_eq : medianWeightB W x α = totalDegree W i := by
        rw [medianWeightB_def, hmed_eq, Finset.sum_singleton]
      exact hB_eq ▸ habsA
    · rcases Nat.lt_or_eq_of_le hcard with h0 | h1
      · have hempty : medianCoords x α = ∅ := Finset.card_eq_zero.mp (by omega)
        have hB0 : medianWeightB W x α = 0 := by rw [medianWeightB_def, hempty, Finset.sum_empty]
        rw [hB0] at habsA
        rw [hempty, Finset.sum_empty, abs_eq_zero.mp (le_antisymm habsA (abs_nonneg _))]
      · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
        rw [ha_eq, Finset.sum_singleton, selectSubgradV_apply]
        have ha_mem : a ∈ medianCoords x α := by rw [ha_eq]; exact Finset.mem_singleton_self a
        simp [hcard, ha_mem]
  · have hcard2 : 2 ≤ (medianCoords x α).card := by omega
    let jStar := selectMedianPivot x α σ iStar
    have hj_mem : jStar ∈ medianCoords x α := selectMedianPivot_mem_medianCoords σ iStar hcard2
    let B' := medianWeightB W x α - totalDegree W jStar
    have hB'_eq : B' = ∑ i ∈ (medianCoords x α).erase jStar, totalDegree W i := by
      have h := Finset.add_sum_erase (medianCoords x α) (totalDegree W) hj_mem
      rw [← medianWeightB_def] at h; dsimp only [B']; linarith
    have her_ne : ((medianCoords x α).erase jStar).Nonempty := by
      have hc := Finset.card_erase_of_mem hj_mem; exact Finset.card_pos.mp (by omega)
    have hB'_pos : 0 < B' := hB'_eq ▸ Finset.sum_pos (fun k _ ↦ hpos k) her_ne
    have ha_Icc := dsiBoundaryAOf_mem_Icc hW (dsiRatio W x) hα jStar
    have hAL_eq : medianSubgradAL W x α jStar =
        max (medianImbalanceA W x α - B') (-totalDegree W jStar) := by
      rw [medianSubgradAL_apply]; simp only [hj_mem, hcard2, ↓reduceIte]; congr 1
      dsimp only [B']; ring
    have hAR_eq : medianSubgradAR W x α jStar =
        min (medianImbalanceA W x α + B') (totalDegree W jStar) := by
      rw [medianSubgradAR_apply]; simp only [hj_mem, hcard2, ↓reduceIte]; congr 1
      dsimp only [B']; ring
    have ha_abs : |dsiBoundaryA W x α jStar| ≤ totalDegree W jStar := by
      rw [hAL_eq, hAR_eq] at ha_Icc
      exact abs_le.mpr ⟨le_trans (le_max_right _ _) ha_Icc.1,
        le_trans ha_Icc.2 (min_le_right _ _)⟩
    have hrem_abs : |medianImbalanceA W x α - dsiBoundaryA W x α jStar| ≤ B' := by
      rw [hAL_eq, hAR_eq] at ha_Icc
      have hlo : medianImbalanceA W x α - B' ≤ dsiBoundaryA W x α jStar :=
        (le_max_left _ _).trans ha_Icc.1
      have hhi : dsiBoundaryA W x α jStar ≤ medianImbalanceA W x α + B' :=
        ha_Icc.2.trans (min_le_left _ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [selectSubgradV_apply]
      simp only [hcard, hi, not_false_eq_true, or_true, ↓reduceIte]
      exact dsiBoundaryAOf_of_notMem_medianCoords W (dsiRatio W x) hi
    · rw [selectSubgradV_apply]; simp only [hcard, ↓reduceIte]
      change |if i = jStar ∨ i ∉ medianCoords x α then dsiBoundaryA W x α i
        else ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) / B') * totalDegree W i| ≤
          totalDegree W i
      by_cases hij : i = jStar
      · subst hij; simp only [true_or, ↓reduceIte]; exact ha_abs
      · simp only [hij, hi, not_true_eq_false, or_self, ↓reduceIte]
        rw [abs_mul, abs_of_nonneg (totalDegree_nonneg hW i), abs_div, abs_of_pos hB'_pos]
        exact (mul_le_mul_of_nonneg_right ((div_le_one hB'_pos).mpr hrem_abs)
          (totalDegree_nonneg hW i)).trans_eq (one_mul _)
    · rw [← Finset.add_sum_erase _ _ hj_mem]
      have hvj : selectSubgradV W x α σ iStar jStar = dsiBoundaryA W x α jStar := by
        rw [selectSubgradV_apply]; simp only [hcard, ↓reduceIte]
        change (if jStar = jStar ∨ jStar ∉ medianCoords x α then dsiBoundaryA W x α jStar
          else _) = _
        simp only [true_or, ↓reduceIte]
      have hver : ∑ i ∈ (medianCoords x α).erase jStar, selectSubgradV W x α σ iStar i =
          ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) / B') * B' := by
        nth_rw 2 [hB'_eq]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hji : i ≠ jStar := (Finset.mem_erase.mp hi).1
        have him : i ∈ medianCoords x α := Finset.mem_of_mem_erase hi
        rw [selectSubgradV_apply]; simp only [hcard, ↓reduceIte]
        change (if i = jStar ∨ i ∉ medianCoords x α then dsiBoundaryA W x α i
          else ((medianImbalanceA W x α - dsiBoundaryA W x α jStar) / B') * totalDegree W i) = _
        simp only [hji, him, not_true_eq_false, or_self, ↓reduceIte]
      rw [hvj, hver, div_mul_cancel₀ _ hB'_pos.ne']; ring

/-- Repaired net-imbalance subgradient component `y`: uses `(χ_{i*} * posSign (d^δ_{i*})) • d^δ`
when `J(x) = 0` and `posSign (J_0(x)) • d^δ` when `J(x) ≠ 0`. -/
noncomputable def selectSubgradY (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar : V) : V → ℝ :=
  if absNetImbalance W x = 0 then
    (dsiBoundaryChi W x α iStar * posSign (deltaDegree W iStar)) • deltaDegree W
  else posSign (netImbalance W x) • deltaDegree W

theorem selectSubgradY_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar : V) :
    selectSubgradY W x α iStar =
      if absNetImbalance W x = 0 then
        (dsiBoundaryChi W x α iStar * posSign (deltaDegree W iStar)) • deltaDegree W
      else posSign (netImbalance W x) • deltaDegree W := by rfl
theorem selectSubgradY_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar i : V) :
    selectSubgradY W x α iStar i =
      if absNetImbalance W x = 0 then
        (dsiBoundaryChi W x α iStar * posSign (deltaDegree W iStar)) * deltaDegree W i
      else posSign (netImbalance W x) * deltaDegree W i := by
  rw [selectSubgradY_def]; split_ifs <;> rfl

/-- Evaluation of `selectSubgradY W` at the selected vertex `iStar`. -/
@[simp, grind =] theorem selectSubgradY_apply_self (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (iStar : V) :
    selectSubgradY W x α iStar iStar =
      if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x iStar
      else dsiBoundaryChi W x α iStar * |deltaDegree W iStar| := by
  rw [selectSubgradY_apply]
  by_cases hJ : absNetImbalance W x = 0
  · simp only [hJ, ne_eq, not_true_eq_false, ↓reduceIte, mul_assoc, posSign_mul_self]
  · simp only [hJ, ne_eq, not_false_eq_true, ↓reduceIte, imbalanceSubgradL_apply, mul_comm]

/-- `selectSubgradY W x α iStar` always belongs to `vecSubdiff (absNetImbalance W) x`. -/
theorem selectSubgradY_mem_vecSubdiff (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar : V) :
    selectSubgradY W x α iStar ∈ vecSubdiff (absNetImbalance W) x := by
  rw [mem_vecSubdiff_absNetImbalance_iff]
  by_cases hJ : absNetImbalance W x = 0
  · have hnet0 : netImbalance W x = 0 := abs_eq_zero.mp (absNetImbalance_def W x ▸ hJ)
    refine ⟨dsiBoundaryChi W x α iStar * posSign (deltaDegree W iStar), ?_,
      by simp [selectSubgradY_def, hJ]⟩
    rw [hnet0, setSgn_zero]
    exact abs_le.mp <| by
      rw [abs_mul, abs_dsiBoundaryChiOf W (dsiRatio W x) x α iStar, abs_posSign, mul_one]
  · exact ⟨posSign (netImbalance W x), posSign_mem_setSgn _, by simp [selectSubgradY_def, hJ]⟩

/-- Repaired boundary-detected subgradient selector `(u + y + 2 r v) / Vol(V)` for
`dinkelbachQ W (dsiRatio W x)` at `x`. -/
noncomputable def selectSubgradient (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) : ℝ :=
  (selectSubgradU W x α σ iStar i + selectSubgradY W x α iStar i +
    2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ

theorem selectSubgradient_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradient W x α σ iStar = fun i ↦
      (selectSubgradU W x α σ iStar i + selectSubgradY W x α iStar i +
        2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ := by rfl
theorem selectSubgradient_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) :
    selectSubgradient W x α σ iStar i =
      (selectSubgradU W x α σ iStar i + selectSubgradY W x α iStar i +
        2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ := by rfl

/-- Evaluation of `selectSubgradient W` at the selected vertex `iStar` recovers
`dsiBoundaryB W x α iStar / digraphVol W Finset.univ`. -/
@[simp, grind =] theorem selectSubgradient_apply_self (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradient W x α σ iStar iStar =
      dsiBoundaryB W x α iStar / digraphVol W Finset.univ := by
  rw [selectSubgradient_apply, selectSubgradU_apply_self, selectSubgradY_apply_self,
    selectSubgradV_apply_self, dsiBoundaryB_apply, dsiBoundaryBOf_apply,
    dsiBoundaryA_apply, dsiBoundaryChi_apply]
  split_ifs <;> ring

/-- For any nonnegative weight matrix `W` with positive total degrees and weighted median
`α ∈ weightedMedians W x`, `selectSubgradient W x α σ iStar` belongs to
`vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` for every bijection `σ` and vertex `iStar`. -/
theorem selectSubgradient_mem_vecSubdiff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    selectSubgradient W x α σ iStar ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x := by
  have hr : 0 ≤ dsiRatio W x := by
    rw [dsiRatio_def]
    exact div_nonneg (dsiNumerator_nonneg hW x) (weightedMedianDev_nonneg hW x)
  exact mem_vecSubdiff_dinkelbachQ_of_components hr (digraphVol_nonneg hW Finset.univ)
    (selectSubgradU_mem_vecSubdiff hW x α σ iStar)
    (selectSubgradY_mem_vecSubdiff W x α iStar)
    (selectSubgradV_mem_vecSubdiff hW hpos hα σ iStar)

/-- Every boundary ratio `dsiBoundaryB W x α iStar / digraphVol W Finset.univ` belongs to the
`iStar`-th coordinate projection of `vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`. -/
theorem dsiBoundaryB_div_digraphVol_mem_image {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x)
    (iStar : V) :
    dsiBoundaryB W x α iStar / digraphVol W Finset.univ ∈
      (fun s ↦ s iStar) '' vecSubdiff (dinkelbachQ W (dsiRatio W x)) x := by
  obtain ⟨σ, _⟩ := exists_isBoundaryPerm W x α
  exact ⟨selectSubgradient W x α σ iStar, selectSubgradient_mem_vecSubdiff hW hpos hα σ iStar,
    selectSubgradient_apply_self W x α σ iStar⟩

end SubgradientSelector

/-! ### 2. Source Erratum 4 verbatim definitions and counterexamples -/

section Erratum4Verbatim
variable {V : Type*} [Fintype V]

/-- Uncorrected `y`-component selector (`χ_{i*} • d^δ` when `J = 0` and
`posSign (J(x)) • d^δ` otherwise). -/
noncomputable def paperSelectSubgradY (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar : V) :
    V → ℝ :=
  if absNetImbalance W x = 0 then dsiBoundaryChi W x α iStar • deltaDegree W
  else posSign (absNetImbalance W x) • deltaDegree W

/-- Uncorrected subgradient selector built from `paperSelectSubgradY`. -/
noncomputable def paperSelectSubgradient (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) : ℝ :=
  (selectSubgradU W x α σ iStar i + paperSelectSubgradY W x α iStar i +
    2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ

theorem paperSelectSubgradY_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar : V) :
    paperSelectSubgradY W x α iStar =
      if absNetImbalance W x = 0 then dsiBoundaryChi W x α iStar • deltaDegree W
      else posSign (absNetImbalance W x) • deltaDegree W := by rfl
theorem paperSelectSubgradY_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (iStar i : V) :
    paperSelectSubgradY W x α iStar i =
      if absNetImbalance W x = 0 then dsiBoundaryChi W x α iStar * deltaDegree W i
      else posSign (absNetImbalance W x) * deltaDegree W i := by
  rw [paperSelectSubgradY_def]; split_ifs <;> rfl
theorem paperSelectSubgradient_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar : V) :
    paperSelectSubgradient W x α σ iStar = fun i ↦
      (selectSubgradU W x α σ iStar i + paperSelectSubgradY W x α iStar i +
        2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ := by rfl
theorem paperSelectSubgradient_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) (iStar i : V) :
    paperSelectSubgradient W x α σ iStar i =
      (selectSubgradU W x α σ iStar i + paperSelectSubgradY W x α iStar i +
        2 * dsiRatio W x * selectSubgradV W x α σ iStar i) / digraphVol W Finset.univ := by rfl

end Erratum4Verbatim

section Erratum4Counterexamples

/-- Negative-`J_0` counterexample on `singleArc2` at `x = ![-1, 1]`: `netImbalance x = -2 < 0`,
so `paperSelectSubgradY` returns `+deltaDegree ∉ ∂J(x)` and `paperSelectSubgradient ∉ ∂Q_r(x)`
for every `α`, `σ`, and `iStar`. -/
theorem paperSelectSubgradY_notMem_vecSubdiff_singleArc2 (α : ℝ)
    (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) (iStar : Fin 2) :
    paperSelectSubgradY singleArc2 (![(-1 : ℝ), 1]) α iStar ∉
        vecSubdiff (absNetImbalance singleArc2) (![(-1 : ℝ), 1]) ∧
      paperSelectSubgradient singleArc2 (![(-1 : ℝ), 1]) α σ iStar ∉
        vecSubdiff (dinkelbachQ singleArc2 (dsiRatio singleArc2 (![(-1 : ℝ), 1])))
          (![(-1 : ℝ), 1]) := by
  let x : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hd : deltaDegree singleArc2 0 = 1 ∧ deltaDegree singleArc2 1 = -1 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [deltaDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
       norm_num [singleArc2_apply])
  have hnet : netImbalance singleArc2 x = -2 := by
    rw [netImbalance_def, Fin.sum_univ_two, hd.1, hd.2]; norm_num [x]
  have hJ : absNetImbalance singleArc2 x = 2 := by rw [absNetImbalance_def, hnet]; norm_num
  have hy_eq : paperSelectSubgradY singleArc2 x α iStar = deltaDegree singleArc2 := by
    rw [paperSelectSubgradY_def, hJ]; simp [posSign_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨fun hmem ↦ ?_, fun hs ↦ ?_⟩
  · rw [hy_eq, mem_vecSubdiff_absNetImbalance_iff] at hmem
    obtain ⟨c, hc, hce⟩ := hmem
    rw [hnet, setSgn_of_neg (by norm_num : (-2 : ℝ) < 0), Set.mem_singleton_iff] at hc
    have h0 := congrFun hce 0
    simp only [hc, Pi.smul_apply, smul_eq_mul] at h0; rw [hd.1] at h0; norm_num at h0
  · have ht0 : totalDegree singleArc2 0 = 1 ∧ totalDegree singleArc2 1 = 1 := by
      refine ⟨?_, ?_⟩ <;>
        (rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
         norm_num [singleArc2_apply])
    have hvol : digraphVol singleArc2 Finset.univ = 2 := by
      rw [digraphVol_def, Fin.sum_univ_two, ht0.1, ht0.2]; norm_num
    have hnorm : ‖x‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (Fin.forall_fin_two.mpr ⟨by norm_num [x], by norm_num [x]⟩))
      (by simpa only [Real.norm_eq_abs, x, Matrix.cons_val_zero, abs_neg, abs_one] using
        norm_le_pi_norm x 0)
    have hI : edgeSumAbs singleArc2 x = 0 := by
      rw [edgeSumAbs_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [singleArc2_apply, x]
    have hF : dsiNumerator singleArc2 x = 0 := by
      rw [dsiNumerator_def, hvol, hnorm, hI, hJ]; norm_num
    have hr : dsiRatio singleArc2 x = 0 := by rw [dsiRatio_def, hF, zero_div]
    have hQ : dinkelbachQ singleArc2 0 x = 1 := by rw [dinkelbachQ_def, hI, hJ, hvol]; norm_num
    have hu_dot : x ⬝ᵥ selectSubgradU singleArc2 x α σ iStar = 0 :=
      (((mem_vecSubdiff_edgeSumAbs_iff_homog singleArc2 x _).mp
        (selectSubgradU_mem_vecSubdiff singleArc2_properties.1 x α σ iStar)).1).trans hI
    have hdot := dinkelbachQ_dotProduct_eq hs
    rw [hr, hQ] at hdot
    have hs_dot : x ⬝ᵥ paperSelectSubgradient singleArc2 x α σ iStar = -1 := by
      have hx_s : x ⬝ᵥ paperSelectSubgradient singleArc2 x α σ iStar =
          (x ⬝ᵥ selectSubgradU singleArc2 x α σ iStar +
            x ⬝ᵥ paperSelectSubgradY singleArc2 x α iStar) /
            digraphVol singleArc2 Finset.univ := by
        simp only [dotProduct, paperSelectSubgradient_def, hr, mul_zero, zero_mul, add_zero,
          Finset.sum_div, mul_div_assoc', ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hy_dot : x ⬝ᵥ paperSelectSubgradY singleArc2 x α iStar = -2 := by
        rw [hy_eq, dotProduct, Fin.sum_univ_two, hd.1, hd.2]; norm_num [x]
      rw [hx_s, hu_dot, hy_dot, hvol]; norm_num
    linarith

/-- Unweighted 3-vertex loopless digraph with arcs `0 → 2`, `2 → 0`, `2 → 1` demonstrating the
`J = 0`, `d^δ_{i*} < 0` strict-descent failure of `paperSelectSubgradient`. -/
def erratum4Digraph : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem erratum4Digraph_def :
    erratum4Digraph = Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by rfl
@[simp, grind =] theorem erratum4Digraph_apply (i j : Fin 3) :
    erratum4Digraph i j =
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by rfl

/-- `erratum4Digraph` is nonnegative, loopless, and has strictly positive total degree at every
vertex. -/
theorem erratum4Digraph_properties :
    erratum4Digraph.IsNonnegWeightMatrix ∧ (∀ i, erratum4Digraph i i = 0) ∧
      HasPosTotalDegree erratum4Digraph := by
  refine ⟨fun i j ↦ ?_, fun i ↦ by fin_cases i <;> simp, fun v ↦ ?_⟩
  · simp only [erratum4Digraph_apply]; split_ifs <;> norm_num
  · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases v <;> norm_num [erratum4Digraph_apply]

private lemma erratum4Digraph_degrees :
    (totalDegree erratum4Digraph 0 = 2 ∧ totalDegree erratum4Digraph 1 = 1 ∧
        totalDegree erratum4Digraph 2 = 3) ∧
      (deltaDegree erratum4Digraph 0 = 0 ∧ deltaDegree erratum4Digraph 1 = -1 ∧
        deltaDegree erratum4Digraph 2 = 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (first
      | rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
      | rw [deltaDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
     norm_num [erratum4Digraph_apply])

/-- Balanced-imbalance (`J = 0`, `d^δ_{i*} < 0`) counterexample on `erratum4Digraph` at
`x = ![0, 1, 1]` and `α = 1`: `x` is nonconstant, `1 ∈ weightedMedians erratum4Digraph x`,
the canonical order isomorphism `σ` satisfies `IsBoundaryPerm`, and
`dsiBoundarySet erratum4Digraph x 1 = {1}`, yet `paperSelectSubgradient` belongs to `vecSubdiff`
with unit `ℓ^1` norm and zero subproblem value for every `1 ≤ p`, whereas the repaired
`selectSubgradient` has `ℓ^1` norm `> 1` and strictly negative subproblem value for every
`1 ≤ p`. -/
theorem paperSelectSubgradient_sum_abs_eq_one_erratum4Digraph :
    let x : Fin 3 → ℝ := ![0, 1, 1]
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
      (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv
    IsNonconstantVec x ∧
      (1 : ℝ) ∈ weightedMedians erratum4Digraph x ∧
      IsBoundaryPerm erratum4Digraph x 1 σ ∧
      dsiBoundarySet erratum4Digraph x 1 = {1} ∧
      paperSelectSubgradient erratum4Digraph x 1 σ 1 ∈
        vecSubdiff (dinkelbachQ erratum4Digraph (dsiRatio erratum4Digraph x)) x ∧
      (∑ i, |paperSelectSubgradient erratum4Digraph x 1 σ 1 i|) = 1 ∧
      (∀ (p : ENNReal) [Fact (1 ≤ p)],
        dsiSubproblemVal p (paperSelectSubgradient erratum4Digraph x 1 σ 1) = 0) ∧
      1 < ∑ i, |selectSubgradient erratum4Digraph x 1 σ 1 i| ∧
      (∀ (p : ENNReal) [Fact (1 ≤ p)],
        dsiSubproblemVal p (selectSubgradient erratum4Digraph x 1 σ 1) < 0) := by
  let x : Fin 3 → ℝ := ![0, 1, 1]
  let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv
  obtain ⟨⟨ht0, ht1, ht2⟩, ⟨hd0, hd1, hd2⟩⟩ := erratum4Digraph_degrees
  have hvol : digraphVol erratum4Digraph Finset.univ = 6 := by
    rw [digraphVol_def, Fin.sum_univ_three, ht0, ht1, ht2]; norm_num
  have hx_nonconst : IsNonconstantVec x := ⟨0, 1, by norm_num [x]⟩
  have hmed1 : medianCoords x 1 = {1, 2} := by ext j; fin_cases j <;> simp [x]
  have hA1 : medianImbalanceA erratum4Digraph x 1 = 2 := by
    rw [medianImbalanceA_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
      Fin.sum_univ_three, ht0, ht1, ht2]; norm_num [x]
  have hB1 : medianWeightB erratum4Digraph x 1 = 4 := by
    rw [medianWeightB_def, hmed1, Finset.sum_pair (by decide), ht1, ht2]; norm_num
  have h1_mem : (1 : ℝ) ∈ weightedMedians erratum4Digraph x := by
    rw [mem_weightedMedians_iff_abs_le erratum4Digraph_properties.1, hA1, hB1]
    norm_num
  have hI : edgeSumAbs erratum4Digraph x = 4 := by
    rw [edgeSumAbs_def, Fin.sum_univ_three]; simp only [Fin.sum_univ_three]
    norm_num [erratum4Digraph_apply, x]
  have hnet0 : netImbalance erratum4Digraph x = 0 := by
    rw [netImbalance_def, Fin.sum_univ_three, hd0, hd1, hd2]; norm_num [x]
  have hJ0 : absNetImbalance erratum4Digraph x = 0 := by
    rw [absNetImbalance_def, hnet0, abs_zero]
  have hN : weightedMedianDev erratum4Digraph x = 2 := by
    rw [← mem_weightedMedians_iff.mp h1_mem, Fin.sum_univ_three, ht0, ht1, ht2]; norm_num [x]
  have hnorm : ‖x‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num [x])
    (by simpa only [Real.norm_eq_abs, x, Matrix.cons_val_one, Matrix.cons_val_zero, abs_one] using
      norm_le_pi_norm x 1)
  have hr : dsiRatio erratum4Digraph x = 1 / 2 := by
    rw [dsiRatio_def, dsiNumerator_def, hvol, hnorm, hI, hJ0, hN]; norm_num
  have hq : ∀ i : Fin 3, edgeSubgradQ erratum4Digraph x i = 0 := fun i ↦ by
    rw [edgeSubgradQ_eq_sum_ite, Fin.sum_univ_three]
    fin_cases i <;> norm_num [symWeight_apply, erratum4Digraph_apply, x]
  have hp : edgeSubgradP erratum4Digraph x 0 = 2 ∧ edgeSubgradP erratum4Digraph x 1 = 1 ∧
      edgeSubgradP erratum4Digraph x 2 = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [edgeSubgradP_eq_sum_ne_zero, Fin.sum_univ_three]
       norm_num [symWeight_apply, erratum4Digraph_apply, x,
         posSign_of_pos zero_lt_one, posSign_of_pos zero_lt_two])
  have hneg_empty : ∀ i : Fin 3, negEqNeighbors erratum4Digraph x i = ∅ := fun i ↦ by
    ext j; simp only [mem_negEqNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
    fin_cases i <;> fin_cases j <;> norm_num [symWeight_apply, erratum4Digraph_apply, x]
  have hmaxPos : ∀ i : Fin 3, i ∈ maxPosCoords x ↔ i = 1 ∨ i = 2 := fun i ↦ by
    rw [mem_maxPosCoords_iff, hnorm]; fin_cases i <;> norm_num [x]
  have hmaxNeg : ∀ i : Fin 3, i ∉ maxNegCoords x := fun i ↦ by
    rw [mem_maxNegCoords_iff, hnorm]; fin_cases i <;> norm_num [x]
  have hcard2 : 2 ≤ (medianCoords x 1).card := by rw [hmed1]; decide
  have haL1 : medianSubgradAL erratum4Digraph x 1 1 = -1 := by
    have h1m : (1 : Fin 3) ∈ medianCoords x 1 := by rw [hmed1]; simp
    simp only [medianSubgradAL_apply, h1m, hcard2, ↓reduceIte, hA1, hB1, ht1]; norm_num
  have haL2 : medianSubgradAL erratum4Digraph x 1 2 = 1 := by
    have h2m : (2 : Fin 3) ∈ medianCoords x 1 := by rw [hmed1]; simp
    simp only [medianSubgradAL_apply, h2m, hcard2, ↓reduceIte, hA1, hB1, ht2]; norm_num
  have ha_vals : dsiBoundaryA erratum4Digraph x 1 0 = -2 ∧
      dsiBoundaryA erratum4Digraph x 1 1 = -1 ∧
      dsiBoundaryA erratum4Digraph x 1 2 = 1 := by
    have h0n : (0 : Fin 3) ∉ medianCoords x 1 := by rw [hmed1]; decide
    refine ⟨?_, ?_, ?_⟩
    · rw [dsiBoundaryA_apply,
        dsiBoundaryAOf_of_notMem_medianCoords erratum4Digraph (dsiRatio erratum4Digraph x) h0n,
        ht0]
      norm_num [x, posSign_of_neg (neg_lt_zero.mpr zero_lt_one)]
    · rw [dsiBoundaryA_apply, dsiBoundaryAOf_eq_medianSubgradAL_of_mem_maxPosCoords
        erratum4Digraph _ _ ((hmaxPos 1).mpr (Or.inl rfl)), haL1]
    · rw [dsiBoundaryA_apply, dsiBoundaryAOf_eq_medianSubgradAL_of_mem_maxPosCoords
        erratum4Digraph _ _ ((hmaxPos 2).mpr (Or.inr rfl)), haL2]
  have hchi_vals : dsiBoundaryChi erratum4Digraph x 1 0 = 1 ∧
      dsiBoundaryChi erratum4Digraph x 1 1 = -1 ∧
      dsiBoundaryChi erratum4Digraph x 1 2 = -1 := by
    refine ⟨?_, ?_, ?_⟩
    · have h0p : (0 : Fin 3) ∉ maxPosCoords x := by rw [hmaxPos]; decide
      rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply, ← dsiBoundaryA_apply, ha_vals.1]
      simp only [h0p, hmaxNeg 0, hJ0, ne_eq, not_true_eq_false, ↓reduceIte, hp.1, hr]
      norm_num [posSign_zero]
    · rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]
      simp only [(hmaxPos 1).mpr (Or.inl rfl), ↓reduceIte]
    · rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]
      simp only [(hmaxPos 2).mpr (Or.inr rfl), ↓reduceIte]
  have hb_vals : dsiBoundaryB erratum4Digraph x 1 0 = 0 ∧
      dsiBoundaryB erratum4Digraph x 1 1 = -1 ∧
      dsiBoundaryB erratum4Digraph x 1 2 = 3 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply, ← dsiBoundaryChi_apply,
        ← dsiBoundaryA_apply, hJ0, hp.1, hchi_vals.1, hd0, hr, ha_vals.1, hq 0]; norm_num
    · rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply, ← dsiBoundaryChi_apply,
        ← dsiBoundaryA_apply, hJ0, hp.2.1, hchi_vals.2.1, hd1, hr, ha_vals.2.1, hq 1]; norm_num
    · rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply, ← dsiBoundaryChi_apply,
        ← dsiBoundaryA_apply, hJ0, hp.2.2, hchi_vals.2.2, hd2, hr, ha_vals.2.2, hq 2]; norm_num
  have hmono3 : Monotone fun k : Fin 3 ↦ |dsiBoundaryB erratum4Digraph x 1 k| := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hperm : IsBoundaryPerm erratum4Digraph x 1 σ :=
    isBoundaryPerm_iff.mpr (hmono3.comp (Fin.castOrderIso (Fintype.card_fin 3)).monotone)
  have hVb : dsiBoundarySet erratum4Digraph x 1 = {1} := by
    ext i; fin_cases i
    · simp [mem_dsiBoundarySet_iff, hb_vals, hchi_vals]
    · simp only [Fin.mk_one, Finset.mem_singleton, iff_true, mem_dsiBoundarySet_iff,
        hb_vals, hchi_vals]
      exact ⟨by norm_num, fun j ↦ by fin_cases j <;> norm_num [hb_vals, hchi_vals]⟩
    · simp [mem_dsiBoundarySet_iff, hb_vals, hchi_vals]
  have hu_vals : selectSubgradU erratum4Digraph x 1 σ 1 0 = 2 ∧
      selectSubgradU erratum4Digraph x 1 σ 1 1 = 1 ∧
      selectSubgradU erratum4Digraph x 1 σ 1 2 = 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [selectSubgradU_apply]; simp [hneg_empty, hp.1, hp.2.1, hp.2.2])
  have hv_vals : selectSubgradV erratum4Digraph x 1 σ 1 0 = -2 ∧
      selectSubgradV erratum4Digraph x 1 σ 1 1 = -1 ∧
      selectSubgradV erratum4Digraph x 1 σ 1 2 = 3 := by
    have hcard_nle : ¬ (medianCoords x 1).card ≤ 1 := by rw [hmed1]; decide
    have hpiv : selectMedianPivot x 1 σ 1 = 1 := by
      have h1m : (1 : Fin 3) ∈ medianCoords x 1 := by rw [hmed1]; simp
      simp [selectMedianPivot_def, h1m]
    refine ⟨?_, (selectSubgradV_apply_self erratum4Digraph x 1 σ 1).trans ha_vals.2.1, ?_⟩
    · have h0n : (0 : Fin 3) ∉ medianCoords x 1 := by rw [hmed1]; decide
      rw [selectSubgradV_apply]
      simp only [hcard_nle, h0n, not_false_eq_true, or_true, ↓reduceIte, ha_vals.1]
    · have h2m : (2 : Fin 3) ∈ medianCoords x 1 := by rw [hmed1]; simp
      rw [selectSubgradV_apply]
      simp only [hcard_nle, hpiv, h2m, not_true_eq_false, ↓reduceIte,
        show ¬ ((2 : Fin 3) = 1 ∨ False) by decide, hA1, hB1, ha_vals.2.1, ht1, ht2]
      norm_num
  have hyp_mem : paperSelectSubgradY erratum4Digraph x 1 1 ∈
      vecSubdiff (absNetImbalance erratum4Digraph) x := by
    rw [mem_vecSubdiff_absNetImbalance_iff]
    refine ⟨dsiBoundaryChi erratum4Digraph x 1 1, ?_, by rw [paperSelectSubgradY_def, hJ0]; simp⟩
    rw [hnet0, setSgn_zero, hchi_vals.2.1]; norm_num
  have hs_paper : paperSelectSubgradient erratum4Digraph x 1 σ 1 ∈
      vecSubdiff (dinkelbachQ erratum4Digraph (dsiRatio erratum4Digraph x)) x :=
    mem_vecSubdiff_dinkelbachQ_of_components (by rw [hr]; norm_num)
      (by rw [hvol]; norm_num)
      (selectSubgradU_mem_vecSubdiff erratum4Digraph_properties.1 x 1 σ 1)
      hyp_mem
      (selectSubgradV_mem_vecSubdiff erratum4Digraph_properties.1
        erratum4Digraph_properties.2.2 h1_mem σ 1)
  have hyp_vals : paperSelectSubgradY erratum4Digraph x 1 1 0 = 0 ∧
      paperSelectSubgradY erratum4Digraph x 1 1 1 = 1 ∧
      paperSelectSubgradY erratum4Digraph x 1 1 2 = -1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [paperSelectSubgradY_apply, hJ0, hchi_vals.2.1, hd0]; norm_num
    · rw [paperSelectSubgradY_apply, hJ0, hchi_vals.2.1, hd1]; norm_num
    · rw [paperSelectSubgradY_apply, hJ0, hchi_vals.2.1, hd2]; norm_num
  have hyr_vals : selectSubgradY erratum4Digraph x 1 1 0 = 0 ∧
      selectSubgradY erratum4Digraph x 1 1 1 = -1 ∧
      selectSubgradY erratum4Digraph x 1 1 2 = 1 := by
    have hps : posSign (deltaDegree erratum4Digraph 1) = -1 := by
      rw [hd1]; exact posSign_of_neg (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [selectSubgradY_apply, hps, hJ0, hchi_vals.2.1, hd0]; norm_num
    · rw [selectSubgradY_apply, hps, hJ0, hchi_vals.2.1, hd1]; norm_num
    · rw [selectSubgradY_apply, hps, hJ0, hchi_vals.2.1, hd2]; norm_num
  have hsum_paper : (∑ i, |paperSelectSubgradient erratum4Digraph x 1 σ 1 i|) = 1 := by
    rw [Fin.sum_univ_three]
    simp only [paperSelectSubgradient_apply, hu_vals.1, hu_vals.2.1, hu_vals.2.2,
      hyp_vals.1, hyp_vals.2.1, hyp_vals.2.2, hv_vals.1, hv_vals.2.1, hv_vals.2.2, hr, hvol]
    norm_num
  have hsum_rep : 1 < ∑ i, |selectSubgradient erratum4Digraph x 1 σ 1 i| := by
    rw [Fin.sum_univ_three]
    simp only [selectSubgradient_apply, hu_vals.1, hu_vals.2.1, hu_vals.2.2,
      hyr_vals.1, hyr_vals.2.1, hyr_vals.2.2, hv_vals.1, hv_vals.2.1, hv_vals.2.2, hr, hvol]
    norm_num
  refine ⟨hx_nonconst, h1_mem, hperm, hVb, hs_paper, hsum_paper, fun p _ ↦ ?_,
    hsum_rep, fun p _ ↦ (dsiSubproblemVal_neg_iff p _).mpr hsum_rep⟩
  exact (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one erratum4Digraph_properties.1
    erratum4Digraph_properties.2.2 hx_nonconst hs_paper).mpr hsum_paper

end Erratum4Counterexamples

/-! ### 3. Strict-descent guarantee and boundary stationarity equivalences (Theorem 3.4) -/

section StrictDescentEquivalence
variable {V : Type*} [Fintype V]

/-- Strict `ℓ^1`-norm descent guarantee for the repaired boundary selector: whenever
`0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar` (in particular whenever
`iStar ∈ dsiBoundarySet W x α`), `selectSubgradient W x α σ iStar` violates sign inclusion at
`iStar` and satisfies `1 < ∑ i, |selectSubgradient W x α σ iStar i|`. -/
theorem one_lt_sum_abs_selectSubgradient {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} (hx : IsNonconstantVec x) {α : ℝ}
    (hα : α ∈ weightedMedians W x) (σ : Fin (Fintype.card V) ≃ V) {iStar : V}
    (hi : 0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar) :
    x iStar / ‖x‖ ∉ setSgn (selectSubgradient W x α σ iStar iStar) ∧
      1 < ∑ i, |selectSubgradient W x α σ iStar i| := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hs := selectSubgradient_mem_vecSubdiff hW hpos hα σ iStar
  have hnot_b : x iStar / ‖x‖ ∉ setSgn (dsiBoundaryB W x α iStar) :=
    (pos_dsiBoundaryBOf_mul_chi_iff_notMem_setSgn hW (dsiRatio W x) hx.norm_pos α iStar).mp hi
  have hnot_s : x iStar / ‖x‖ ∉ setSgn (selectSubgradient W x α σ iStar iStar) := by
    rw [selectSubgradient_apply_self W x α σ iStar]
    intro hmem
    apply hnot_b
    rw [mem_setSgn_iff] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have hmul := congrArg (· * digraphVol W Finset.univ) hmem.2
    have hdiv1 : (x iStar / ‖x‖) * (dsiBoundaryB W x α iStar / digraphVol W Finset.univ) *
        digraphVol W Finset.univ = (x iStar / ‖x‖) * dsiBoundaryB W x α iStar := by
      field_simp [hvol.ne']
    have hdiv2 : |dsiBoundaryB W x α iStar / digraphVol W Finset.univ| *
        digraphVol W Finset.univ = |dsiBoundaryB W x α iStar| := by
      rw [abs_div, abs_of_pos hvol, div_mul_cancel₀ _ hvol.ne']
    linarith
  exact ⟨hnot_s,
    (one_lt_sum_abs_iff_exists_div_norm_notMem_setSgn hW hpos hx hs).mpr ⟨iStar, hnot_s⟩⟩

/-- Strict negativity of the relaxed subproblem value `dsiSubproblemVal p` (`1 ≤ p`) at
`selectSubgradient W x α σ iStar` whenever
`0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar`. -/
theorem dsiSubproblemVal_selectSubgradient_neg {W : Matrix V V ℝ} (p : ENNReal) [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x)
    (σ : Fin (Fintype.card V) ≃ V) {iStar : V}
    (hi : 0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar) :
    dsiSubproblemVal p (selectSubgradient W x α σ iStar) < 0 := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  exact (dsiSubproblemVal_neg_iff p _).mpr
    (one_lt_sum_abs_selectSubgradient hW hpos hx hα σ hi).2

/-- One-step strict ratio descent for any global minimizer `xNext ∈ lpUnitSphere p V` (`1 ≤ p`) of
`dsiSubproblemObj (selectSubgradient W x α σ iStar)` whenever
`0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar`. -/
theorem dsiRatio_lt_of_isMinOn_selectSubgradient {W : Matrix V V ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x)
    (σ : Fin (Fintype.card V) ≃ V) {iStar : V}
    (hi : 0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar) {xNext : V → ℝ}
    (hxNext : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj (selectSubgradient W x α σ iStar)) (lpUnitSphere p V)
      xNext) :
    IsNonconstantVec xNext ∧ dsiRatio W xNext < dsiRatio W x :=
  dsiRatio_lt_of_isMinOn_of_one_lt_sum_abs hW hpos
    (selectSubgradient_mem_vecSubdiff hW hpos hα σ iStar)
    (one_lt_sum_abs_selectSubgradient hW hpos hx hα σ hi).2 hxNext hmin

/-- Closed-form `p = ⊤` one-step strict ratio descent via `solveSubproblemTop` applied to
`selectSubgradient W x α σ iStar` whenever
`0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar`. -/
theorem dsiRatio_solveSubproblemTop_selectSubgradient_lt {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x)
    (σ : Fin (Fintype.card V) ≃ V) {iStar : V}
    (hi : 0 < dsiBoundaryB W x α iStar * dsiBoundaryChi W x α iStar) :
    IsNonconstantVec (solveSubproblemTop (selectSubgradient W x α σ iStar)) ∧
      dsiRatio W (solveSubproblemTop (selectSubgradient W x α σ iStar)) < dsiRatio W x := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  exact dsiRatio_lt_of_isMinOn_selectSubgradient (p := ⊤) hW hpos hx hα σ hi
    (solveSubproblemTop_mem_lpUnitSphere _) (isMinOn_dsiSubproblemObj_solveSubproblemTop _)

/-- Dual `ℓ^1`-norm strict-descent equivalence: for any nonnegative weight matrix `W` with positive
total degrees, nonconstant vector `x`, and weighted median `α ∈ weightedMedians W x`,
`dsiBoundarySet W x α` is nonempty if and only if there exists
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` with `1 < ∑ i, |s i|`. -/
theorem dsiBoundarySet_nonempty_iff_exists_one_lt_sum_abs {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) :
    (dsiBoundarySet W x α).Nonempty ↔
      ∃ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, 1 < ∑ i, |s i| := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  constructor
  · rintro ⟨iStar, hiStar⟩
    obtain ⟨σ, _⟩ := exists_isBoundaryPerm W x α
    exact ⟨selectSubgradient W x α σ iStar,
      selectSubgradient_mem_vecSubdiff hW hpos hα σ iStar,
      (one_lt_sum_abs_selectSubgradient hW hpos hx hα σ
        (pos_of_mem_dsiBoundarySet hiStar)).2⟩
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨i, hi⟩ :=
      (one_lt_sum_abs_iff_exists_div_norm_notMem_setSgn hW hpos hx hs).mp hsum
    exact (dsiBoundarySet_nonempty_iff W x α).mpr
      ⟨i, (pos_mul_chi_and_notMem_setSgn_of_notMem_setSgn hW hvol hx hα hs hi).1⟩

/-- Subproblem-value strict-descent equivalence (`1 ≤ p`): for any nonnegative weight matrix `W`
with positive total degrees, nonconstant vector `x`, and weighted median `α ∈ weightedMedians W x`,
`dsiBoundarySet W x α` is nonempty if and only if there exists
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` with `dsiSubproblemVal p s < 0`. -/
theorem dsiBoundarySet_nonempty_iff_exists_dsiSubproblemVal_neg {W : Matrix V V ℝ} (p : ENNReal)
    [Fact (1 ≤ p)] (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) :
    (dsiBoundarySet W x α).Nonempty ↔
      ∃ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, dsiSubproblemVal p s < 0 := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  rw [dsiBoundarySet_nonempty_iff_exists_one_lt_sum_abs hW hpos hx hα]
  exact exists_congr fun s ↦ and_congr_right fun _ ↦ (dsiSubproblemVal_neg_iff p s).symm

/-- Complementary `ℓ^1`-norm stationarity characterization: `dsiBoundarySet W x α = ∅` if and only
if every subgradient `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` has unit `ℓ^1` norm
`∑ i, |s i| = 1`. -/
theorem dsiBoundarySet_eq_empty_iff_forall_sum_abs_eq_one {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) :
    dsiBoundarySet W x α = ∅ ↔
      ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, ∑ i, |s i| = 1 := by
  rw [← Finset.not_nonempty_iff_eq_empty,
    dsiBoundarySet_nonempty_iff_exists_one_lt_sum_abs hW hpos hx hα]
  push Not
  refine ⟨fun h s hs ↦ le_antisymm (h s hs)
    (one_le_sum_abs_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs), fun h s hs ↦ (h s hs).le⟩

/-- Complementary subproblem-value stationarity characterization (`1 ≤ p`):
`dsiBoundarySet W x α = ∅` if and only if every subgradient
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` satisfies `dsiSubproblemVal p s = 0`. -/
theorem dsiBoundarySet_eq_empty_iff_forall_dsiSubproblemVal_eq_zero {W : Matrix V V ℝ}
    (p : ENNReal) [Fact (1 ≤ p)] (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) :
    dsiBoundarySet W x α = ∅ ↔
      ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, dsiSubproblemVal p s = 0 := by
  rw [dsiBoundarySet_eq_empty_iff_forall_sum_abs_eq_one hW hpos hx hα]
  exact forall₂_congr fun s hs ↦
    (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one hW hpos hx hs).symm

end StrictDescentEquivalence

section ConcreteWitnesses

/-- Concrete strict-descent witness on `erratum4Digraph` at `![0, 1, 1]`: applying
`solveSubproblemTop` to `selectSubgradient erratum4Digraph (![0, 1, 1]) 1 σ 1` produces a
nonconstant vector strictly decreasing `dsiRatio erratum4Digraph`. -/
theorem dsiRatio_solveSubproblemTop_selectSubgradient_erratum4Digraph_lt :
    let x : Fin 3 → ℝ := ![0, 1, 1]
    let σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
      (Fin.castOrderIso (Fintype.card_fin 3)).toEquiv
    IsNonconstantVec (solveSubproblemTop (selectSubgradient erratum4Digraph x 1 σ 1)) ∧
      dsiRatio erratum4Digraph
        (solveSubproblemTop (selectSubgradient erratum4Digraph x 1 σ 1)) <
        dsiRatio erratum4Digraph x := by
  obtain ⟨hx, h1_mem, _, hVb, _⟩ := paperSelectSubgradient_sum_abs_eq_one_erratum4Digraph
  have h1_in : (1 : Fin 3) ∈ dsiBoundarySet erratum4Digraph (![0, 1, 1]) 1 := by
    rw [hVb]; exact Finset.mem_singleton_self 1
  exact dsiRatio_solveSubproblemTop_selectSubgradient_lt
    erratum4Digraph_properties.1 erratum4Digraph_properties.2.2 hx h1_mem
    ((Fin.castOrderIso (Fintype.card_fin 3)).toEquiv) (pos_of_mem_dsiBoundarySet h1_in)

/-- Concrete stationary boundary witness on `singleArc2` at `signedInd ({0} : Finset (Fin 2))`:
`0` is a weighted median and `dsiBoundarySet singleArc2 (signedInd {0}) α = ∅` for every weighted
median `α` (in particular at `α = 0`). -/
theorem dsiBoundarySet_singleArc2_signedInd_eq_empty :
    let x₀ : Fin 2 → ℝ := signedInd ({0} : Finset (Fin 2))
    (0 : ℝ) ∈ weightedMedians singleArc2 x₀ ∧
      (∀ α ∈ weightedMedians singleArc2 x₀, dsiBoundarySet singleArc2 x₀ α = ∅) ∧
      dsiBoundarySet singleArc2 x₀ 0 = ∅ := by
  let x₀ : Fin 2 → ℝ := signedInd ({0} : Finset (Fin 2))
  have hx₀ : IsNonconstantVec x₀ :=
    isNonconstantVec_signedInd_iff.mpr
      (mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty (0 : Fin 2), by decide⟩)
  have ht : totalDegree singleArc2 0 = 1 ∧ totalDegree singleArc2 1 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
       norm_num [singleArc2_apply])
  have h0_med : (0 : ℝ) ∈ weightedMedians singleArc2 x₀ := by
    rw [mem_weightedMedians_iff_abs_le singleArc2_properties.1]
    have hA : medianImbalanceA singleArc2 x₀ 0 = 0 := by
      rw [medianImbalanceA_def, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_two, Fin.sum_univ_two, ht.1, ht.2]; norm_num [x₀]
    have hB : 0 ≤ medianWeightB singleArc2 x₀ 0 := by
      rw [medianWeightB_def]
      exact Finset.sum_nonneg fun i _ ↦ totalDegree_nonneg singleArc2_properties.1 i
    rw [hA, abs_zero]; exact hB
  have hr₀ : dsiRatio singleArc2 x₀ = 0 := by
    have hvol : digraphVol singleArc2 Finset.univ = 2 := by
      rw [digraphVol_def, Fin.sum_univ_two, ht.1, ht.2]; norm_num
    have hI : edgeSumAbs singleArc2 x₀ = 0 := by
      rw [edgeSumAbs_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [singleArc2_apply, x₀]
    have hJ : absNetImbalance singleArc2 x₀ = 2 := by
      rw [absNetImbalance_def, netImbalance_eq_sum_mul_sub, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [singleArc2_apply, x₀]
    rw [dsiRatio_def, dsiNumerator_def, hvol, norm_signedInd, hI, hJ]; norm_num
  have hall : ∀ α ∈ weightedMedians singleArc2 x₀, dsiBoundarySet singleArc2 x₀ α = ∅ :=
    fun α hα ↦ by
      by_contra hne
      obtain ⟨iStar, hiStar⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨σ, _⟩ := exists_isBoundaryPerm singleArc2 x₀ α
      have hlt := (dsiRatio_solveSubproblemTop_selectSubgradient_lt
        singleArc2_properties.1 singleArc2_properties.2.2 hx₀ hα σ
        (pos_of_mem_dsiBoundarySet hiStar)).2
      have hnonneg : 0 ≤ dsiRatio singleArc2
          (solveSubproblemTop (selectSubgradient singleArc2 x₀ α σ iStar)) := by
        rw [dsiRatio_def]
        exact div_nonneg (dsiNumerator_nonneg singleArc2_properties.1 _)
          (weightedMedianDev_nonneg singleArc2_properties.1 _)
      linarith
  exact ⟨h0_med, hall, hall 0 h0_med⟩

end ConcreteWitnesses

end Papers.arxiv_2506_23131

end
