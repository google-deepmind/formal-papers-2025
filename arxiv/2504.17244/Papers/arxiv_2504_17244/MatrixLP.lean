module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Service Rate
   Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs", arXiv:2504.17244
   (v2), https://arxiv.org/abs/2504.17244. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17244.Defs

/-!
# Matrix Linear Programming Formulation, Kernel Dimension, and Strong Duality

This module formalizes the binary incidence-matrix and edge-label-matrix linear programming
formulation of Section 2.4 (`\label{rm:feasibility_check}`,
Proposition 2 `\label{prop:sum_bound}`) and Appendix A of Ly and
Soljanin (*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*,
`arXiv:2504.17244v2`) under standard Lean axioms.

## Main declarations

- `recoveryIncidenceMatrix`, `auxRecoveryIncidenceMatrix`, `recoveryLabelMatrix`: the `|V| × |E|`
  binary hypergraph incidence matrix `A` and `|E| × k` binary edge-label matrix `S`.
- `recoveryIncidenceMatrix_mulVec_apply`, `recoveryLabelMatrix_vecMul_eq`,
  `recoveryLabelMatrix_transpose_mulVec_eq`, `recoveryLabelMatrix_mulVec_ones`: matrix-vector
  identities connecting `A *ᵥ w`, `w ᵥ* S = Sᵀ *ᵥ w`, and `S *ᵥ 1 = 1`.
- `mem_serviceRateRegion_iff_matrixLP`, `finrank_ker_recoveryLabelMatrix_transpose`,
  `exampleOneLabelMatrix_rank_and_ker`: matrix LP reformulation (`Remark 2`), solution-space
  kernel dimension `|E| - rank(S) ≥ |E| - k`, and the Example 1 (`8 × 2`, rank `2`, dim `6`)
  witness.
- `sum_serviceRateVec_eq_dotProduct_ones`: dot-product algebraic proof of `Proposition 2`
  (`∑ j, d j = (w ᵥ* S) ⬝ᵥ 1 = w ⬝ᵥ 1 ≤ ν* = τ*`).
- `isIneqDualFeasible_recoveryIncidence_iff`, `isIneqPrimalFeasible_recoveryIncidence_iff`,
  `recovery_matrixLP_weak_duality`, `recovery_matrixLP_strong_duality`,
  `auxRecovery_matrixLP_strong_duality`: Appendix A primal/dual LP correspondence and strong
  duality via `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`
  on `(recoveryIncidenceMatrix G)ᵀ` and `(auxRecoveryIncidenceMatrix G i hi hk)ᵀ`.

## Formalization Notes

See `Papers/arxiv_2504_17244/ErrataExtra.lean` for Appendix A (L1919) on the unboundedness of
the dual fractional vertex cover polyhedron. Remark 2 (`|E| - rank(S) ≥ |E| - k`) holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Matrix definitions `A` and `S` and matrix-vector identities -/

section MatrixDefs

/-- The binary `|ι| × |E|` hypergraph incidence matrix `A` of `TauCeti.recoveryHypergraph G`:
entry `(l, e)` is `1` if server `l` lies in minimal recovery set `e.1.2`, and `0` otherwise. -/
def recoveryIncidenceMatrix {F κ ι : Type*} [Field F] [DecidableEq ι] (G : Matrix κ ι F) :
    Matrix ι (TauCeti.RecoveryEdge G) ℝ :=
  Matrix.of fun l e ↦ if l ∈ e.1.2 then 1 else 0

/-- Definitional unfolding of `recoveryIncidenceMatrix`. -/
lemma recoveryIncidenceMatrix_def {F κ ι : Type*} [Field F] [DecidableEq ι]
    (G : Matrix κ ι F) :
    recoveryIncidenceMatrix G = Matrix.of fun l e ↦ if l ∈ e.1.2 then 1 else 0 := rfl

/-- Entry evaluation of `recoveryIncidenceMatrix`. -/
@[simp, grind =]
lemma recoveryIncidenceMatrix_apply {F κ ι : Type*} [Field F] [DecidableEq ι]
    (G : Matrix κ ι F) (l : ι) (e : TauCeti.RecoveryEdge G) :
    recoveryIncidenceMatrix G l e = if l ∈ e.1.2 then 1 else 0 := rfl

/-- The binary `(n + i) × |E|` incidence matrix `A` of `auxRecoveryHypergraph G i hi hk`. -/
noncomputable def auxRecoveryIncidenceMatrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    Matrix (Fin n ⊕ Fin i) (TauCeti.RecoveryEdge G) ℝ :=
  let _ := Classical.decPred fun (p : (Fin n ⊕ Fin i) × TauCeti.RecoveryEdge G) ↦
    p.1 ∈ (auxRecoveryHypergraph G i hi hk).inc p.2
  Matrix.of fun v e ↦ if v ∈ (auxRecoveryHypergraph G i hi hk).inc e then 1 else 0

/-- Definitional unfolding of `auxRecoveryIncidenceMatrix`. -/
lemma auxRecoveryIncidenceMatrix_def {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    auxRecoveryIncidenceMatrix G i hi hk =
      (let _ := Classical.decPred fun (p : (Fin n ⊕ Fin i) × TauCeti.RecoveryEdge G) ↦
        p.1 ∈ (auxRecoveryHypergraph G i hi hk).inc p.2
       Matrix.of fun v e ↦ if v ∈ (auxRecoveryHypergraph G i hi hk).inc e then 1 else 0) := rfl

/-- Entry evaluation of `auxRecoveryIncidenceMatrix`. -/
@[simp, grind =]
lemma auxRecoveryIncidenceMatrix_apply {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n)
    (v : Fin n ⊕ Fin i) (e : TauCeti.RecoveryEdge G) [Decidable (v ∈
      (auxRecoveryHypergraph G i hi hk).inc e)] :
    auxRecoveryIncidenceMatrix G i hi hk v e =
      if v ∈ (auxRecoveryHypergraph G i hi hk).inc e then 1 else 0 := by
  classical
  by_cases h : v ∈ (auxRecoveryHypergraph G i hi hk).inc e <;>
    simp only [auxRecoveryIncidenceMatrix, Matrix.of_apply, h, ↓reduceIte]

/-- The binary `|E| × |κ|` edge-label matrix `S` of `G`: entry `(e, j)` is `1` if edge `e`
serves data object `j`, and `0` otherwise. -/
def recoveryLabelMatrix {F κ ι : Type*} [Field F] [DecidableEq κ] (G : Matrix κ ι F) :
    Matrix (TauCeti.RecoveryEdge G) κ ℝ :=
  Matrix.of fun e j ↦ if e.1.1 = j then 1 else 0

/-- Definitional unfolding of `recoveryLabelMatrix`. -/
lemma recoveryLabelMatrix_def {F κ ι : Type*} [Field F] [DecidableEq κ] (G : Matrix κ ι F) :
    recoveryLabelMatrix G = Matrix.of fun e j ↦ if e.1.1 = j then 1 else 0 := rfl

/-- Entry evaluation of `recoveryLabelMatrix`. -/
@[simp, grind =]
lemma recoveryLabelMatrix_apply {F κ ι : Type*} [Field F] [DecidableEq κ]
    (G : Matrix κ ι F) (e : TauCeti.RecoveryEdge G) (j : κ) :
    recoveryLabelMatrix G e j = if e.1.1 = j then 1 else 0 := rfl

section Identities

/-- `A *ᵥ w` at vertex `l` equals the sum of `w` over minimal recovery edges containing `l`. -/
lemma recoveryIncidenceMatrix_mulVec_apply {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq ι] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    (w : TauCeti.RecoveryEdge G → ℝ) (l : ι) :
    (recoveryIncidenceMatrix G *ᵥ w) l =
      ∑ e ∈ (TauCeti.recoveryHypergraph G).incEdges l, w e := by
  classical
  have hfilt : (TauCeti.recoveryHypergraph G).incEdges l =
      (Finset.univ : Finset (TauCeti.RecoveryEdge G)).filter (fun e ↦ l ∈ e.1.2) := by
    ext e
    simp [MultiHypergraph.mem_incEdges_iff, TauCeti.recoveryHypergraph_inc]
  rw [hfilt, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct, recoveryIncidenceMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : l ∈ e.1.2 <;> simp [h]

/-- `Aᵀ *ᵥ y` at edge `e` equals `∑ l ∈ e.1.2, y l`. -/
lemma recoveryIncidenceMatrix_transpose_mulVec_apply {F κ ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (G : Matrix κ ι F) (y : ι → ℝ) (e : TauCeti.RecoveryEdge G) :
    ((recoveryIncidenceMatrix G)ᵀ *ᵥ y) e = ∑ l ∈ e.1.2, y l := by
  classical
  have hL : ((recoveryIncidenceMatrix G)ᵀ *ᵥ y) e = ∑ l : ι, if l ∈ e.1.2 then y l else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, recoveryIncidenceMatrix_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : l ∈ e.1.2 <;> simp [h]
  rw [hL, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- On `auxRecoveryHypergraph`, `(auxRecoveryIncidenceMatrix *ᵥ w) v` equals the incident weight sum
`∑ e ∈ incEdges v, w e`. -/
lemma auxRecoveryIncidenceMatrix_mulVec_apply {F : Type*} [Field F] {k n i : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hi : i ≤ k) (hk : k ≤ n)
    [Fintype (TauCeti.RecoveryEdge G)] (w : TauCeti.RecoveryEdge G → ℝ) (v : Fin n ⊕ Fin i) :
    (auxRecoveryIncidenceMatrix G i hi hk *ᵥ w) v =
      ∑ e ∈ (auxRecoveryHypergraph G i hi hk).incEdges v, w e := by
  classical
  have hfilt : (auxRecoveryHypergraph G i hi hk).incEdges v =
      (Finset.univ : Finset (TauCeti.RecoveryEdge G)).filter
        (fun e ↦ v ∈ (auxRecoveryHypergraph G i hi hk).inc e) := by
    ext e
    simp [MultiHypergraph.mem_incEdges_iff]
  rw [hfilt, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct, auxRecoveryIncidenceMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : v ∈ (auxRecoveryHypergraph G i hi hk).inc e <;> simp [h]

/-- On `auxRecoveryHypergraph`, `(auxRecoveryIncidenceMatrixᵀ *ᵥ y) e` equals the incident vertex
sum `∑ v ∈ inc e, y v`. -/
lemma auxRecoveryIncidenceMatrix_transpose_mulVec_apply {F : Type*} [Field F] {k n i : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hi : i ≤ k) (hk : k ≤ n)
    (y : Fin n ⊕ Fin i → ℝ) (e : TauCeti.RecoveryEdge G) :
    ((auxRecoveryIncidenceMatrix G i hi hk)ᵀ *ᵥ y) e =
      ∑ v ∈ (auxRecoveryHypergraph G i hi hk).inc e, y v := by
  classical
  have hL : ((auxRecoveryIncidenceMatrix G i hi hk)ᵀ *ᵥ y) e =
      ∑ v : Fin n ⊕ Fin i, if v ∈ (auxRecoveryHypergraph G i hi hk).inc e then y v else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      auxRecoveryIncidenceMatrix_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : v ∈ (auxRecoveryHypergraph G i hi hk).inc e <;> simp [h]
  rw [hL, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Left-multiplying `recoveryLabelMatrix G` by `w` yields `TauCeti.serviceRateVec G w`. -/
lemma recoveryLabelMatrix_vecMul_eq {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq κ] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    (w : TauCeti.RecoveryEdge G → ℝ) :
    w ᵥ* recoveryLabelMatrix G = TauCeti.serviceRateVec G w := by
  classical
  ext j
  rw [TauCeti.serviceRateVec_apply_univ G w j, Finset.sum_filter]
  simp only [Matrix.vecMul, dotProduct, recoveryLabelMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : e.1.1 = j <;> simp [h]

/-- `(recoveryLabelMatrix G)ᵀ *ᵥ w = TauCeti.serviceRateVec G w`. -/
lemma recoveryLabelMatrix_transpose_mulVec_eq {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq κ] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    (w : TauCeti.RecoveryEdge G → ℝ) :
    (recoveryLabelMatrix G)ᵀ *ᵥ w = TauCeti.serviceRateVec G w := by
  rw [Matrix.mulVec_transpose, recoveryLabelMatrix_vecMul_eq]

/-- Each row of `recoveryLabelMatrix G` has a unique `1`, so `S *ᵥ 1 = 1`. -/
lemma recoveryLabelMatrix_mulVec_ones {F κ ι : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    (G : Matrix κ ι F) :
    recoveryLabelMatrix G *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext e
  simp only [Matrix.mulVec, dotProduct, recoveryLabelMatrix_apply, mul_one]
  rw [Finset.sum_eq_single e.1.1]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ e.1.1) h

end Identities

end MatrixDefs

/-! ### Section 2.4: Remark 2 LP Reformulation, Kernel Dimension, and Proposition 2 Proof -/

section RemarkTwoAndPropTwo

/-- **Section 2.4 Remark 2 (`rm:feasibility_check`, `eq:SRR_reformulation`)**: `d` lies in
`TauCeti.serviceRateRegion G 1` iff the matrix LP `w ≥ 0`, `A *ᵥ w ≤ 1`, `w ᵥ* S = d` is
feasible. -/
theorem mem_serviceRateRegion_iff_matrixLP {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    {d : κ → ℝ} :
    d ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) ↔
      ∃ w : TauCeti.RecoveryEdge G → ℝ,
        (∀ e, 0 ≤ w e) ∧
        (∀ l : ι, (recoveryIncidenceMatrix G *ᵥ w) l ≤ 1) ∧
        w ᵥ* recoveryLabelMatrix G = d := by
  rw [TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching,
    exists_congr fun w ↦ ?_]
  rw [MultiHypergraph.isFracMatching_iff]
  have hvec : w ᵥ* recoveryLabelMatrix G = TauCeti.serviceRateVec G w :=
    recoveryLabelMatrix_vecMul_eq G w
  constructor
  · rintro ⟨⟨hw0, hwc⟩, hsr⟩
    exact ⟨fun e ↦ hw0 e (TauCeti.mem_recoveryHypergraph_edges G e),
      fun l ↦ by rw [recoveryIncidenceMatrix_mulVec_apply]; exact hwc l (Finset.mem_univ l),
      hvec.trans hsr⟩
  · rintro ⟨hw0, hwc, hsr⟩
    refine ⟨⟨fun e _ ↦ hw0 e, fun l _ ↦ ?_⟩, hvec.symm.trans hsr⟩
    rw [← recoveryIncidenceMatrix_mulVec_apply]
    exact hwc l

/-- **Section 2.4 Remark 2 (`|E| - rank(S) ≥ |E| - k`)**: the solution difference subspace
`LinearMap.ker (recoveryLabelMatrix G)ᵀ.mulVecLin` has dimension `|E| - rank(S) ≥ |E| - k`, and
any two solutions `w₁, w₂` with `w₁ ᵥ* S = w₂ ᵥ* S` differ by an element of this kernel. -/
theorem finrank_ker_recoveryLabelMatrix_transpose {F κ ι : Type*} [Field F] [Fintype κ]
    [DecidableEq κ] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)] :
    Module.finrank ℝ (LinearMap.ker (recoveryLabelMatrix G)ᵀ.mulVecLin) =
        Fintype.card (TauCeti.RecoveryEdge G) - (recoveryLabelMatrix G).rank ∧
      Fintype.card (TauCeti.RecoveryEdge G) - Fintype.card κ ≤
        Module.finrank ℝ (LinearMap.ker (recoveryLabelMatrix G)ᵀ.mulVecLin) ∧
      (∀ w₁ w₂ : TauCeti.RecoveryEdge G → ℝ,
        w₁ ᵥ* recoveryLabelMatrix G = w₂ ᵥ* recoveryLabelMatrix G ↔
          w₁ - w₂ ∈ LinearMap.ker (recoveryLabelMatrix G)ᵀ.mulVecLin) := by
  let S := recoveryLabelMatrix G
  have hdim : Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) =
      Fintype.card (TauCeti.RecoveryEdge G) - S.rank := by
    rw [← Matrix.checkedBy_def, Matrix.finrank_checkedBy, Matrix.rank_transpose]
  have hge : Fintype.card (TauCeti.RecoveryEdge G) - Fintype.card κ ≤
      Module.finrank ℝ (LinearMap.ker Sᵀ.mulVecLin) := by
    rw [hdim]
    exact Nat.sub_le_sub_left (Matrix.rank_le_card_width S) _
  refine ⟨hdim, hge, fun w₁ w₂ ↦ ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
    Matrix.sub_vecMul, sub_eq_zero]

/-- **Section 2.4 Remark 2 concrete witness on Example 1**: `exampleOneLabelMatrix` (`8 × 2`)
has rank `2` and kernel dimension `8 - 2 = 6` (`exampleOne_fracMatchings` exhibits two distinct
feasible solutions `wVec₁ ≠ wVec₂` whose difference lies in this `6`-dimensional kernel). -/
theorem exampleOneLabelMatrix_rank_and_ker :
    exampleOneLabelMatrix.rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker exampleOneLabelMatrixᵀ.mulVecLin) = 6 ∧
      (let w₁ : Fin 8 → ℝ := ![1, 0, 0, 1 / 2, 0, 0, 0, 3 / 4]
       let w₂ : Fin 8 → ℝ := ![1 / 2, 0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 4]
       w₁ - w₂ ∈ LinearMap.ker exampleOneLabelMatrixᵀ.mulVecLin) := by
  have hsurj : exampleOneLabelMatrixᵀ.mulVec.Surjective := fun y ↦ by
    refine ⟨![y 0, y 1, 0, 0, 0, 0, 0, 0], ?_⟩
    ext j
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleOneLabelMatrix_apply]
  have hrankT : exampleOneLabelMatrixᵀ.rank = 2 := by
    have h := (Matrix.mulVec_surjective_iff_rank_eq_card).mp hsurj
    simpa using h
  have hrank : exampleOneLabelMatrix.rank = 2 := by
    rwa [Matrix.rank_transpose] at hrankT
  have hker : Module.finrank ℝ (LinearMap.ker exampleOneLabelMatrixᵀ.mulVecLin) = 6 := by
    rw [← Matrix.checkedBy_def, Matrix.finrank_checkedBy, hrankT, Fintype.card_fin]
  refine ⟨hrank, hker, ?_⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero]
  obtain ⟨⟨_, h₁, _, h₂⟩, _⟩ := exampleOne_fracMatchings
  rw [h₁, h₂]

/-- **Section 2.4 Proposition 2 (`prop:sum_bound`, L431–447)**: dot-product algebraic derivation of
`∑ j, d j = (w ᵥ* S) ⬝ᵥ 1 = w ⬝ᵥ (S *ᵥ 1) = w ⬝ᵥ 1 = ∑ e, w e ≤ ν*(Γ_G) = τ*(Γ_G)`. -/
theorem sum_serviceRateVec_eq_dotProduct_ones {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq κ] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    (w : TauCeti.RecoveryEdge G → ℝ) :
    ∑ j : κ, TauCeti.serviceRateVec G w j = (w ᵥ* recoveryLabelMatrix G) ⬝ᵥ (fun _ ↦ 1) ∧
      (w ᵥ* recoveryLabelMatrix G) ⬝ᵥ (fun _ ↦ 1) =
        w ⬝ᵥ (recoveryLabelMatrix G *ᵥ fun _ ↦ 1) ∧
      w ⬝ᵥ (recoveryLabelMatrix G *ᵥ fun _ ↦ 1) =
        ∑ e ∈ (TauCeti.recoveryHypergraph G).edges, w e ∧
      ((TauCeti.recoveryHypergraph G).IsFracMatching w →
        ∑ j : κ, TauCeti.serviceRateVec G w j ≤ (TauCeti.recoveryHypergraph G).vertexCoverNumber) :=
  by
  have h1 : ∑ j : κ, TauCeti.serviceRateVec G w j =
      (w ᵥ* recoveryLabelMatrix G) ⬝ᵥ (fun _ ↦ 1) := by
    rw [recoveryLabelMatrix_vecMul_eq]
    simp [dotProduct]
  have h2 : (w ᵥ* recoveryLabelMatrix G) ⬝ᵥ (fun _ ↦ 1) =
      w ⬝ᵥ (recoveryLabelMatrix G *ᵥ fun _ ↦ 1) := by
    rw [Matrix.dotProduct_mulVec]
  have h3 : w ⬝ᵥ (recoveryLabelMatrix G *ᵥ fun _ ↦ 1) =
      ∑ e ∈ (TauCeti.recoveryHypergraph G).edges, w e := by
    rw [recoveryLabelMatrix_mulVec_ones, TauCeti.recoveryHypergraph_edges]
    simp [dotProduct]
  refine ⟨h1, h2, h3, fun hw ↦ ?_⟩
  rw [h1, h2, h3, ← MultiHypergraph.matchingSize_def,
    ← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
      (TauCeti.recoveryHypergraph_inc_nonempty G)]
  exact MultiHypergraph.matchingSize_le_matchingNumber
    (TauCeti.recoveryHypergraph_inc_nonempty G) hw

end RemarkTwoAndPropTwo

/-! ### Appendix A: Primal/Dual Matrix LP Correspondence and Strong Duality -/

section AppendixDuality

/-- **Appendix A Primal LP equivalence (`TauCeti.recoveryHypergraph`)**: `w` is dual-feasible for
`((recoveryIncidenceMatrix G)ᵀ, 1, 1)` iff `w` is a fractional matching of
`TauCeti.recoveryHypergraph G`. -/
theorem isIneqDualFeasible_recoveryIncidence_iff {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] [DecidableEq ι] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)]
    (w : TauCeti.RecoveryEdge G → ℝ) :
    LinearProgramming.IsIneqDualFeasible (recoveryIncidenceMatrix G)ᵀ (fun _ ↦ 1) w ↔
      (TauCeti.recoveryHypergraph G).IsFracMatching w := by
  rw [LinearProgramming.isIneqDualFeasible_iff, MultiHypergraph.isFracMatching_iff,
    Matrix.transpose_transpose]
  constructor
  · rintro ⟨hwc, hw0⟩
    refine ⟨fun e _ ↦ hw0 e, fun l _ ↦ ?_⟩
    rw [← recoveryIncidenceMatrix_mulVec_apply]
    exact hwc l
  · rintro ⟨hw0, hwc⟩
    refine ⟨fun l ↦ ?_, fun e ↦ hw0 e (TauCeti.mem_recoveryHypergraph_edges G e)⟩
    rw [recoveryIncidenceMatrix_mulVec_apply]
    exact hwc l (Finset.mem_univ l)

/-- **Appendix A Dual LP equivalence (`TauCeti.recoveryHypergraph`)**: `y` is primal-feasible for
`((recoveryIncidenceMatrix G)ᵀ, 1, 1)` iff `y` is a fractional vertex cover of
`TauCeti.recoveryHypergraph G`. -/
theorem isIneqPrimalFeasible_recoveryIncidence_iff {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] [DecidableEq ι] (G : Matrix κ ι F) (y : ι → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (recoveryIncidenceMatrix G)ᵀ (fun _ ↦ 1) y ↔
      (TauCeti.recoveryHypergraph G).IsFracVertexCover y := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, MultiHypergraph.isFracVertexCover_iff]
  constructor
  · rintro ⟨hyc, hy0⟩
    refine ⟨fun l _ ↦ hy0 l, fun e _ ↦ ?_⟩
    rw [TauCeti.recoveryHypergraph_inc, ← recoveryIncidenceMatrix_transpose_mulVec_apply]
    exact hyc e
  · rintro ⟨hy0, hyc⟩
    refine ⟨fun e ↦ ?_, fun l ↦ hy0 l (Finset.mem_univ l)⟩
    rw [recoveryIncidenceMatrix_transpose_mulVec_apply, ← TauCeti.recoveryHypergraph_inc]
    exact hyc e (TauCeti.mem_recoveryHypergraph_edges G e)

/-- **Appendix A Weak Duality**: via `LinearProgramming.ineq_weak_duality` on
`(recoveryIncidenceMatrix G)ᵀ`, every fractional matching size is bounded above by every
fractional vertex cover size. -/
theorem recovery_matrixLP_weak_duality {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    (G : Matrix κ ι F) [Finite (TauCeti.RecoveryEdge G)]
    {w : TauCeti.RecoveryEdge G → ℝ} {y : ι → ℝ}
    (hw : (TauCeti.recoveryHypergraph G).IsFracMatching w)
    (hy : (TauCeti.recoveryHypergraph G).IsFracVertexCover y) :
    (TauCeti.recoveryHypergraph G).matchingSize w ≤
      (TauCeti.recoveryHypergraph G).vertexCoverSize y := by
  classical
  let : Fintype (TauCeti.RecoveryEdge G) := Fintype.ofFinite _
  have hwD := (isIneqDualFeasible_recoveryIncidence_iff G w).mpr hw
  have hyP := (isIneqPrimalFeasible_recoveryIncidence_iff G y).mpr hy
  have hweak := LinearProgramming.ineq_weak_duality hyP hwD
  have hobj_w : (fun _ : TauCeti.RecoveryEdge G ↦ (1 : ℝ)) ⬝ᵥ w =
      (TauCeti.recoveryHypergraph G).matchingSize w := by
    rw [MultiHypergraph.matchingSize_def, TauCeti.recoveryHypergraph_edges]
    simp [dotProduct]
  have hobj_y : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ y =
      (TauCeti.recoveryHypergraph G).vertexCoverSize y := by
    rw [MultiHypergraph.vertexCoverSize_def, TauCeti.recoveryHypergraph_verts]
    simp [dotProduct]
  rwa [hobj_w, hobj_y] at hweak

/-- **Appendix A Strong Duality (`TauCeti.recoveryHypergraph`)**: direct matrix-LP invocation of
`LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible` and
`LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible` on
`(recoveryIncidenceMatrix G)ᵀ`, yielding optimal primal/dual weights attaining
`ν*(Γ_G) = τ*(Γ_G)`. -/
theorem recovery_matrixLP_strong_duality {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq ι] (G : Matrix κ ι F) [Fintype (TauCeti.RecoveryEdge G)] :
    let A : Matrix (TauCeti.RecoveryEdge G) ι ℝ := (recoveryIncidenceMatrix G)ᵀ
    let H := TauCeti.recoveryHypergraph G
    (∃ y : ι → ℝ, LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y) ∧
    (∃ w : TauCeti.RecoveryEdge G → ℝ, LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) w) ∧
    (sInf (((fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ ·) ''
        {y : ι → ℝ | LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y}) =
      sSup (((fun _ : TauCeti.RecoveryEdge G ↦ (1 : ℝ)) ⬝ᵥ ·) ''
        {w : TauCeti.RecoveryEdge G → ℝ |
          LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) w})) ∧
    ∃ (y : ι → ℝ) (w : TauCeti.RecoveryEdge G → ℝ),
      LinearProgramming.IsIneqPrimalOptimal A (fun _ ↦ 1) (fun _ ↦ 1) y ∧
      LinearProgramming.IsIneqDualOptimal A (fun _ ↦ 1) (fun _ ↦ 1) w ∧
      H.IsFracVertexCover y ∧ H.IsFracMatching w ∧
      H.matchingSize w = H.matchingNumber ∧
      H.vertexCoverSize y = H.vertexCoverNumber ∧
      H.matchingNumber = H.vertexCoverNumber := by
  dsimp only
  let A : Matrix (TauCeti.RecoveryEdge G) ι ℝ := (recoveryIncidenceMatrix G)ᵀ
  let H := TauCeti.recoveryHypergraph G
  obtain ⟨y₀, hy₀⟩ := MultiHypergraph.nonempty_fracVertexCover_of_nonempty_inc
    (TauCeti.recoveryHypergraph_inc_nonempty G)
  have hP : ∃ y : ι → ℝ, LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y :=
    ⟨y₀, (isIneqPrimalFeasible_recoveryIncidence_iff G y₀).mpr hy₀⟩
  have hD : ∃ w : TauCeti.RecoveryEdge G → ℝ,
      LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) w :=
    ⟨0, (isIneqDualFeasible_recoveryIncidence_iff G 0).mpr (MultiHypergraph.isFracMatching_zero H)⟩
  have hsInfSup := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hP hD
  obtain ⟨y, w, hy_opt, hw_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hy_cov : H.IsFracVertexCover y :=
    (isIneqPrimalFeasible_recoveryIncidence_iff G y).mp hy_opt.isIneqPrimalFeasible
  have hw_match : H.IsFracMatching w :=
    (isIneqDualFeasible_recoveryIncidence_iff G w).mp hw_opt.isIneqDualFeasible
  have hobj_w : (fun _ : TauCeti.RecoveryEdge G ↦ (1 : ℝ)) ⬝ᵥ w = H.matchingSize w := by
    rw [MultiHypergraph.matchingSize_def, TauCeti.recoveryHypergraph_edges]
    simp [dotProduct]
  have hobj_y : (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ y = H.vertexCoverSize y := by
    rw [MultiHypergraph.vertexCoverSize_def, TauCeti.recoveryHypergraph_verts]
    simp [dotProduct]
  have hmatch_eq_cov : H.matchingSize w = H.vertexCoverSize y := by rw [← hobj_w, ← hobj_y, hEq]
  have hmatch_num : H.matchingSize w = H.matchingNumber := by
    refine le_antisymm
      (MultiHypergraph.matchingSize_le_matchingNumber (TauCeti.recoveryHypergraph_inc_nonempty G)
        hw_match)
      ?_
    rw [hmatch_eq_cov, MultiHypergraph.matchingNumber_def]
    exact csSup_le ⟨H.matchingSize 0, ⟨0, MultiHypergraph.isFracMatching_zero H, rfl⟩⟩
      (by rintro _ ⟨w', hw', rfl⟩
          exact MultiHypergraph.matchingSize_le_vertexCoverSize hw' hy_cov)
  have hcov_num : H.vertexCoverSize y = H.vertexCoverNumber := by
    refine le_antisymm ?_ (MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cov)
    rw [← hmatch_eq_cov, MultiHypergraph.vertexCoverNumber_def]
    exact le_csInf ⟨H.vertexCoverSize y₀, ⟨y₀, hy₀, rfl⟩⟩
      (by rintro _ ⟨y', hy', rfl⟩
          exact MultiHypergraph.matchingSize_le_vertexCoverSize hw_match hy')
  exact ⟨hP, hD, hsInfSup, y, w, hy_opt, hw_opt, hy_cov, hw_match, hmatch_num, hcov_num,
    hmatch_num.symm.trans (hmatch_eq_cov.trans hcov_num)⟩

end AppendixDuality

section AuxAppendixDuality

/-- **Appendix A Strong Duality (`auxRecoveryHypergraph`)**: matrix-LP strong duality applied
directly to `(auxRecoveryIncidenceMatrix G i hi hk)ᵀ` on the `(n + i)`-vertex auxiliary recovery
hypergraph `Γ_i(n, k)`. -/
theorem auxRecovery_matrixLP_strong_duality {F : Type*} [Field F] {k n i : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hi : i ≤ k) (hk : k ≤ n)
    [Fintype (TauCeti.RecoveryEdge G)] :
    let A : Matrix (TauCeti.RecoveryEdge G) (Fin n ⊕ Fin i) ℝ :=
      (auxRecoveryIncidenceMatrix G i hi hk)ᵀ
    let Haux := auxRecoveryHypergraph G i hi hk
    ∃ (y : Fin n ⊕ Fin i → ℝ) (w : TauCeti.RecoveryEdge G → ℝ),
      LinearProgramming.IsIneqPrimalOptimal A (fun _ ↦ 1) (fun _ ↦ 1) y ∧
      LinearProgramming.IsIneqDualOptimal A (fun _ ↦ 1) (fun _ ↦ 1) w ∧
      Haux.IsFracVertexCover y ∧ Haux.IsFracMatching w ∧
      Haux.matchingSize w = Haux.matchingNumber ∧
      Haux.vertexCoverSize y = Haux.vertexCoverNumber ∧
      Haux.matchingNumber = Haux.vertexCoverNumber := by
  classical
  dsimp only
  let A : Matrix (TauCeti.RecoveryEdge G) (Fin n ⊕ Fin i) ℝ :=
    (auxRecoveryIncidenceMatrix G i hi hk)ᵀ
  let Haux := auxRecoveryHypergraph G i hi hk
  have hP_iff : ∀ y : Fin n ⊕ Fin i → ℝ,
      LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y ↔ Haux.IsFracVertexCover y := by
    intro y
    rw [LinearProgramming.isIneqPrimalFeasible_iff, MultiHypergraph.isFracVertexCover_iff]
    constructor
    · rintro ⟨hyc, hy0⟩
      refine ⟨fun v _ ↦ hy0 v, fun e _ ↦ ?_⟩
      rw [← auxRecoveryIncidenceMatrix_transpose_mulVec_apply]
      exact hyc e
    · rintro ⟨hy0, hyc⟩
      refine ⟨fun e ↦ ?_, fun v ↦ hy0 v (Finset.mem_univ v)⟩
      rw [auxRecoveryIncidenceMatrix_transpose_mulVec_apply]
      exact hyc e (mem_auxRecoveryHypergraph_edges G i hi hk e)
  have hD_iff : ∀ w : TauCeti.RecoveryEdge G → ℝ,
      LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) w ↔ Haux.IsFracMatching w := by
    intro w
    rw [LinearProgramming.isIneqDualFeasible_iff, MultiHypergraph.isFracMatching_iff,
      Matrix.transpose_transpose]
    constructor
    · rintro ⟨hwc, hw0⟩
      refine ⟨fun e _ ↦ hw0 e, fun v _ ↦ ?_⟩
      rw [← auxRecoveryIncidenceMatrix_mulVec_apply]
      exact hwc v
    · rintro ⟨hw0, hwc⟩
      refine ⟨fun v ↦ ?_, fun e ↦ hw0 e (mem_auxRecoveryHypergraph_edges G i hi hk e)⟩
      rw [auxRecoveryIncidenceMatrix_mulVec_apply]
      exact hwc v (Finset.mem_univ v)
  obtain ⟨y₀, hy₀⟩ := MultiHypergraph.nonempty_fracVertexCover_of_nonempty_inc
    (auxRecoveryHypergraph_inc_nonempty G i hi hk)
  have hP : ∃ y, LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y :=
    ⟨y₀, (hP_iff y₀).mpr hy₀⟩
  have hD : ∃ w, LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) w :=
    ⟨0, (hD_iff 0).mpr (MultiHypergraph.isFracMatching_zero Haux)⟩
  obtain ⟨y, w, hy_opt, hw_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hy_cov : Haux.IsFracVertexCover y := (hP_iff y).mp hy_opt.isIneqPrimalFeasible
  have hw_match : Haux.IsFracMatching w := (hD_iff w).mp hw_opt.isIneqDualFeasible
  have hHaux_edges : Haux.edges = Finset.univ := by ext e; simp [Haux]
  have hobj_w : (fun _ : TauCeti.RecoveryEdge G ↦ (1 : ℝ)) ⬝ᵥ w = Haux.matchingSize w := by
    rw [MultiHypergraph.matchingSize_def, hHaux_edges]
    simp [dotProduct]
  have hobj_y : (fun _ : Fin n ⊕ Fin i ↦ (1 : ℝ)) ⬝ᵥ y = Haux.vertexCoverSize y := by
    rw [MultiHypergraph.vertexCoverSize_def, auxRecoveryHypergraph_verts]
    simp [dotProduct]
  have hmatch_eq_cov : Haux.matchingSize w = Haux.vertexCoverSize y := by
    rw [← hobj_w, ← hobj_y, hEq]
  have hmatch_num : Haux.matchingSize w = Haux.matchingNumber := by
    refine le_antisymm
      (MultiHypergraph.matchingSize_le_matchingNumber (auxRecoveryHypergraph_inc_nonempty G i hi hk)
        hw_match)
      ?_
    rw [hmatch_eq_cov, MultiHypergraph.matchingNumber_def]
    exact csSup_le ⟨Haux.matchingSize 0, ⟨0, MultiHypergraph.isFracMatching_zero Haux, rfl⟩⟩
      (by rintro _ ⟨w', hw', rfl⟩
          exact MultiHypergraph.matchingSize_le_vertexCoverSize hw' hy_cov)
  have hcov_num : Haux.vertexCoverSize y = Haux.vertexCoverNumber := by
    refine le_antisymm ?_ (MultiHypergraph.vertexCoverNumber_le_vertexCoverSize hy_cov)
    rw [← hmatch_eq_cov, MultiHypergraph.vertexCoverNumber_def]
    exact le_csInf ⟨Haux.vertexCoverSize y₀, ⟨y₀, hy₀, rfl⟩⟩
      (by rintro _ ⟨y', hy', rfl⟩
          exact MultiHypergraph.matchingSize_le_vertexCoverSize hw_match hy')
  exact ⟨y, w, hy_opt, hw_opt, hy_cov, hw_match, hmatch_num, hcov_num,
    hmatch_num.symm.trans (hmatch_eq_cov.trans hcov_num)⟩

end AuxAppendixDuality

end Papers.arxiv_2504_17244
