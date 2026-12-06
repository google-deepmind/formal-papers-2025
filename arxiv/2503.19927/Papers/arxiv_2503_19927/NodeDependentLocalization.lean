module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
   Miguel Romance, "Fully personalized PageRank and algebraic methods to distribute a random
   walker", arXiv:2503.19927 (v1), https://arxiv.org/abs/2503.19927v1, DOI:
   https://doi.org/10.1007/s40314-025-03336-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19927.ParametricPageRank

/-!
# Node-Dependent Restart PageRank: Realization, Diagonal Dominance, and Localization

Formalization of the realization, diagonal dominance, and localization results of Section 4.3 of
Contreras-Aso, Criado, and Romance (`arXiv:2503.19927v1`),
proved under standard Lean axioms over `TopologicalSpace.stdSimplexInterior`:

1. **Standard PageRank realization of node-dependent restart PageRank (NPR)**
   (Theorem 9 and Eq. (18), `content_PRcontrol.tex:513-525`):
   `exists_posSimplex_pageRankVec_eq_ndrPageRankVec` and
   `exists_posSimplex_pageRankVec_eq_ndrPageRankVec_of_ndr`.
2. **Column-entry diagonal dominance of the NPR resolvent** (Lemma 10,
   `content_PRcontrol.tex:577-584`):
   `one_sub_diagonal_mul_isStrictlyRowDiagDominant`,
   `inv_one_sub_diagonal_mul_offDiag_lt_diag`, and `ndr_diagDom_lemma`.
3. **Localization interval of NPR** (Definition 2 and Theorem 11,
   `content_PRcontrol.tex:605-620`): `nprLocalization`,
   row-normalized resolvent fundamental matrix `nprFundMatrix`, `nprFundMatrix_const`,
   `nprFundMatrix_offDiag_lt_diag`, and `nprLocalization_eq_Ioo`.

## Main declarations

- `Papers.arxiv_2503_19927.exists_posSimplex_pageRankVec_eq_ndrPageRankVec`
- `Papers.arxiv_2503_19927.exists_posSimplex_pageRankVec_eq_ndrPageRankVec_of_ndr`
- `Papers.arxiv_2503_19927.one_sub_diagonal_mul_isStrictlyRowDiagDominant`
- `Papers.arxiv_2503_19927.inv_one_sub_diagonal_mul_offDiag_lt_diag`
- `Papers.arxiv_2503_19927.ndr_diagDom_lemma`
- `Papers.arxiv_2503_19927.nprLocalization`
- `Papers.arxiv_2503_19927.nprFundMatrix`
- `Papers.arxiv_2503_19927.nprFundMatrix_const`
- `Papers.arxiv_2503_19927.nprFundMatrix_offDiag_lt_diag`
- `Papers.arxiv_2503_19927.nprLocalization_eq_Ioo`

## Source correspondence

- `content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3:
  - Theorem 9 (`content_PRcontrol.tex:513-519`) and Eq. (18) (`content_PRcontrol.tex:523-525`):
    `exists_posSimplex_pageRankVec_eq_ndrPageRankVec`,
    `exists_posSimplex_pageRankVec_eq_ndrPageRankVec_of_ndr`.
  - Lemma 10 (`content_PRcontrol.tex:577-584`):
    `one_sub_diagonal_mul_isStrictlyRowDiagDominant`,
    `inv_one_sub_diagonal_mul_offDiag_lt_diag`, `ndr_diagDom_lemma`.
  - Definition 2 and Theorem 11 (`content_PRcontrol.tex:605-620`):
    `nprLocalization`, `nprFundMatrix`, `nprFundMatrix_const`, `nprFundMatrix_offDiag_lt_diag`,
    `nprLocalization_eq_Ioo`.

## Formalization Notes

- In `content_PRcontrol.tex`, Section 4.3, the normalizing factor
  `γ` in Eq. (19) (`content_PRcontrol.tex:527-529`) is `∑ j, (wᵀ (I - A P)⁻¹)_j` rather than
  `wᵀ (I - A)⁻¹ e`, and the localization matrix for NPR in Theorem 11
  (`content_PRcontrol.tex:615-620`) is the row-normalized resolvent `nprFundMatrix` rather than
  `γ (I - A P)⁻¹` (reducing to `prFundMatrix` via `nprFundMatrix_const` when `α_vec` is constant).
- `nprLocalization_eq_Ioo` requires `[Nontrivial V]` (`|V| ≥ 2`) because on a 1-vertex graph,
  `stdSimplexInterior V` is a singleton `{1}` whereas `Set.Ioo 1 1 = ∅`.
- See `Papers/arxiv_2503_19927/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2503_19927

open Matrix Finset TopologicalSpace

public section

section NprRealization

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isUnit_det_of_unit {A : Matrix V V ℝ} (hu : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hu

private lemma vecMul_one_sub_smul_apply (P : Matrix V V ℝ) (α : ℝ) (x : V → ℝ) (j : V) :
    (x ᵥ* (1 - α • P)) j = x j - α * (x ᵥ* P) j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_vecMul_one_sub_smul {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    (α : ℝ) (x : V → ℝ) :
    ∑ j, (x ᵥ* (1 - α • P)) j = (1 - α) * ∑ i, x i := by
  simp_rw [vecMul_one_sub_smul_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumP : ∑ j, (x ᵥ* P) j = ∑ i, x i := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP i, mul_one]
  rw [hsumP]
  ring

/-- **Realization of node-dependent restart PageRank via standard PageRank** (unnormalized form):
for row-stochastic `P`, node dampings `α_vec i ∈ (0, 1)`, `w ∈ stdSimplexInterior V`, and
`α ∈ (0, 1)`, if
`α * (unnormNdrPageRankVec P α_vec w ᵥ* P) i < unnormNdrPageRankVec P α_vec w i` for every `i`,
then there exists `v ∈ stdSimplexInterior V` with
`pageRankVec P α v = ndrPageRankVec P α_vec w`. -/
theorem exists_posSimplex_pageRankVec_eq_ndrPageRankVec {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hcond : ∀ i : V, α * (unnormNdrPageRankVec P α_vec w ᵥ* P) i <
      unnormNdrPageRankVec P α_vec w i) :
    ∃ v ∈ stdSimplexInterior V, pageRankVec P α v = ndrPageRankVec P α_vec w := by
  let u := unnormNdrPageRankVec P α_vec w
  let γ := ndrNormFactor P α_vec w
  have hγ : 0 < γ := ndrNormFactor_pos hP hα0 hα1 hw
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hc : 0 < γ * (1 - α) := mul_pos hγ h1α
  let v : V → ℝ := (γ * (1 - α))⁻¹ • (u ᵥ* (1 - α • P))
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    simp only [v, Pi.smul_apply, smul_eq_mul, vecMul_one_sub_smul_apply]
    exact mul_pos (inv_pos.mpr hc) (sub_pos.mpr (hcond i))
  have hv_sum : ∑ i, v i = 1 := by
    simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_vecMul_one_sub_smul hP α u]
    have hsum_u : ∑ i, u i = γ := (ndrNormFactor_def P α_vec w).symm
    rw [hsum_u, mul_comm (1 - α) γ, inv_mul_cancel₀ hc.ne']
  refine ⟨v, mem_stdSimplexInterior_iff.mpr ⟨hv_pos, hv_sum⟩, ?_⟩
  have hu := isUnit_one_sub_smul_rowStochastic hP hα.1.le hα.2
  ext j
  have hinv := congrFun (Matrix.vecMul_vecMul u (1 - α • P) (1 - α • P)⁻¹) j
  rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_unit hu), Matrix.vecMul_one] at hinv
  rw [pageRankVec_apply, ndrPageRankVec_def]
  change (1 - α) * (v ᵥ* (1 - α • P)⁻¹) j = γ⁻¹ * u j
  dsimp only [v]
  rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hinv]
  field_simp [hγ.ne', h1α.ne']

/-- **Realization of node-dependent restart PageRank via standard PageRank** (normalized form):
equivalent statement directly in terms of `ndrPageRankVec P α_vec w`. -/
theorem exists_posSimplex_pageRankVec_eq_ndrPageRankVec_of_ndr {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hcond : ∀ i : V, α * (ndrPageRankVec P α_vec w ᵥ* P) i <
      ndrPageRankVec P α_vec w i) :
    ∃ v ∈ stdSimplexInterior V, pageRankVec P α v = ndrPageRankVec P α_vec w := by
  have hγ := ndrNormFactor_pos hP hα0 hα1 hw
  refine exists_posSimplex_pageRankVec_eq_ndrPageRankVec hP hα0 hα1 hw hα fun i ↦ ?_
  have hi := hcond i
  rw [ndrPageRankVec_def, Matrix.smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul] at hi
  have hi' : (ndrNormFactor P α_vec w)⁻¹ * (α * (unnormNdrPageRankVec P α_vec w ᵥ* P) i) <
      (ndrNormFactor P α_vec w)⁻¹ * unnormNdrPageRankVec P α_vec w i := by linarith
  exact lt_of_mul_lt_mul_left hi' (inv_nonneg.mpr hγ.le)

end NprRealization

section NprDiagonalDominance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict row diagonal dominance of `1 - Matrix.diagonal α_vec * P`
(Lemma 10, `content_PRcontrol.tex:577-584`, item 1). -/
theorem one_sub_diagonal_mul_isStrictlyRowDiagDominant {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) :
    (1 - Matrix.diagonal α_vec * P).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_one_sub_diagonal_mul hP hα0 hα1

private lemma inv_one_sub_diagonal_mul_row_eq {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) (r i : V) :
    (1 - Matrix.diagonal α_vec * P)⁻¹ r i =
      (if r = i then (1 : ℝ) else 0) +
        α_vec r * ∑ m, P r m * (1 - Matrix.diagonal α_vec * P)⁻¹ m i := by
  have hu := isUnit_one_sub_diagonal_mul hP hα0 hα1
  have hid := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - Matrix.diagonal α_vec * P)
    (isUnit_det_of_unit hu)) r) i
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hid
  linarith

/-- Every off-diagonal entry `(1 - Matrix.diagonal α_vec * P)⁻¹ k i` (`k ≠ i`) is strictly less
than the diagonal entry `(1 - Matrix.diagonal α_vec * P)⁻¹ i i`. -/
theorem inv_one_sub_diagonal_mul_offDiag_lt_diag {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) {k i : V} (hki : k ≠ i) :
    (1 - Matrix.diagonal α_vec * P)⁻¹ k i < (1 - Matrix.diagonal α_vec * P)⁻¹ i i := by
  let Yinv := (1 - Matrix.diagonal α_vec * P)⁻¹
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  let M : ℝ := Finset.univ.sup' hne (fun r ↦ Yinv r i)
  obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun r ↦ Yinv r i)
  have hle_M : ∀ r : V, Yinv r i ≤ M := fun r ↦
    Finset.le_sup' (fun r ↦ Yinv r i) (Finset.mem_univ r)
  have hM_pos : 0 < M :=
    (diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 i).trans_le (hle_M i)
  have hk₀_eq_i : k₀ = i := by
    by_contra hk₀_ne
    have hrow := inv_one_sub_diagonal_mul_row_eq hP hα0 hα1 k₀ i
    simp only [hk₀_ne, ↓reduceIte, zero_add] at hrow
    have hsum_le : ∑ m, P k₀ m * Yinv m i ≤ M := by
      calc ∑ m, P k₀ m * Yinv m i
          ≤ ∑ m, P k₀ m * M :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hle_M m) (hP.1 k₀ m)
        _ = (∑ m, P k₀ m) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [Matrix.sum_row_of_mem_rowStochastic hP k₀, one_mul]
    have hlt : Yinv k₀ i < M := by
      calc Yinv k₀ i = α_vec k₀ * ∑ m, P k₀ m * Yinv m i := hrow
        _ ≤ α_vec k₀ * M := mul_le_mul_of_nonneg_left hsum_le (hα0 k₀).le
        _ < 1 * M := mul_lt_mul_of_pos_right (hα1 k₀) hM_pos
        _ = M := one_mul M
    linarith [hk₀_eq]
  have hle_diag : ∀ r : V, Yinv r i ≤ Yinv i i := fun r ↦ by
    have hM_diag : M = Yinv k₀ i := hk₀_eq
    rw [hk₀_eq_i] at hM_diag
    rw [← hM_diag]
    exact hle_M r
  have hdiag_pos : 0 < Yinv i i := diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 i
  have hrow_k := inv_one_sub_diagonal_mul_row_eq hP hα0 hα1 k i
  simp only [hki, ↓reduceIte, zero_add] at hrow_k
  have hsum_k : ∑ m, P k m * Yinv m i ≤ Yinv i i := by
    calc ∑ m, P k m * Yinv m i
        ≤ ∑ m, P k m * Yinv i i :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hle_diag m) (hP.1 k m)
      _ = (∑ m, P k m) * Yinv i i := (Finset.sum_mul _ _ _).symm
      _ = Yinv i i := by rw [Matrix.sum_row_of_mem_rowStochastic hP k, one_mul]
  calc Yinv k i = α_vec k * ∑ m, P k m * Yinv m i := hrow_k
    _ ≤ α_vec k * Yinv i i := mul_le_mul_of_nonneg_left hsum_k (hα0 k).le
    _ < 1 * Yinv i i := mul_lt_mul_of_pos_right (hα1 k) hdiag_pos
    _ = Yinv i i := one_mul _

/-- **Diagonal Dominance Lemma for Node-Dependent Restart PageRank**: for `P ∈
Matrix.rowStochastic ℝ V`, `α_vec i ∈ (0, 1)`, and
`c > 0`, letting `X := c • (1 - Matrix.diagonal α_vec * P)⁻¹`:
1. `1 - Matrix.diagonal α_vec * P` is strictly row diagonally dominant;
2. `X` is strictly column-entry diagonally dominant (`|X k i| < |X i i|` for `k ≠ i`);
3. `X` is entrywise nonnegative and column `i` attains its strict maximum at `X i i`. -/
theorem ndr_diagDom_lemma {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α_vec : V → ℝ} (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {c : ℝ} (hc : 0 < c) :
    let X := c • (1 - Matrix.diagonal α_vec * P)⁻¹
    (1 - Matrix.diagonal α_vec * P).IsStrictlyRowDiagDominant ∧
      (∀ i k, k ≠ i → |X k i| < |X i i|) ∧
      ((∀ k i, 0 ≤ X k i) ∧ (∀ i k, X k i ≤ X i i) ∧ (∀ i k, k ≠ i → X k i < X i i)) := by
  intro X
  have hnonneg : ∀ k i, 0 ≤ X k i := fun k i ↦
    mul_nonneg hc.le (inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 k i)
  have hlt : ∀ i k, k ≠ i → X k i < X i i := fun i k hki ↦
    mul_lt_mul_of_pos_left (inv_one_sub_diagonal_mul_offDiag_lt_diag hP hα0 hα1 hki) hc
  have hle : ∀ i k, X k i ≤ X i i := fun i k ↦ by
    by_cases hki : k = i
    · subst hki; exact le_rfl
    · exact (hlt i k hki).le
  refine ⟨one_sub_diagonal_mul_isStrictlyRowDiagDominant hP hα0 hα1, fun i k hki ↦ ?_,
    hnonneg, hle, hlt⟩
  rw [abs_of_nonneg (hnonneg k i), abs_of_nonneg (hnonneg i i)]
  exact hlt i k hki

end NprDiagonalDominance

section NprLocalization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The localization set of node `i` under node-dependent restart PageRank: all achievable
`i`-th coordinates `ndrPageRankVec P α_vec w i` as `w` varies over `stdSimplexInterior V`. -/
def nprLocalization (P : Matrix V V ℝ) (α_vec : V → ℝ) (i : V) : Set ℝ :=
  {x : ℝ | ∃ w ∈ stdSimplexInterior V, ndrPageRankVec P α_vec w i = x}

/-- Membership characterization for `nprLocalization`. -/
@[simp] theorem mem_nprLocalization_iff {P : Matrix V V ℝ} {α_vec : V → ℝ} {i : V} {x : ℝ} :
    x ∈ nprLocalization P α_vec i ↔
      ∃ w ∈ stdSimplexInterior V, ndrPageRankVec P α_vec w i = x :=
  Iff.rfl

/-- Row-normalized resolvent fundamental matrix for node-dependent restart PageRank, whose
`(j, i)` entry is
`(1 - Matrix.diagonal α_vec * P)⁻¹ j i / ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r`.
When `α_vec` is constant `α`, this reduces to `prFundMatrix P α = (1 - α) • (1 - α • P)⁻¹`. -/
noncomputable def nprFundMatrix (P : Matrix V V ℝ) (α_vec : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun j i ↦
    (1 - Matrix.diagonal α_vec * P)⁻¹ j i / ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r

/-- Definitional expansion of `nprFundMatrix`. -/
theorem nprFundMatrix_def (P : Matrix V V ℝ) (α_vec : V → ℝ) :
    nprFundMatrix P α_vec = Matrix.of fun j i ↦
      (1 - Matrix.diagonal α_vec * P)⁻¹ j i / ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r := by
  simp [nprFundMatrix]

/-- Entry formula for `nprFundMatrix`. -/
@[simp] theorem nprFundMatrix_apply (P : Matrix V V ℝ) (α_vec : V → ℝ) (j i : V) :
    nprFundMatrix P α_vec j i =
      (1 - Matrix.diagonal α_vec * P)⁻¹ j i / ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r := by
  simp [nprFundMatrix]

/-- Constant node-dependent damping recovers `prFundMatrix`. -/
theorem nprFundMatrix_const {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    nprFundMatrix P (fun _ ↦ α) = prFundMatrix P α := by
  have hdiag : Matrix.diagonal (fun _ : V ↦ α) * P = α • P := by
    ext j i
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  ext j i
  rw [nprFundMatrix_apply, prFundMatrix_apply, hdiag,
    sum_row_inv_one_sub_smul_rowStochastic hP hα.1.le hα.2 j, div_inv_eq_mul, mul_comm]

private lemma rowSum_inv_one_sub_diagonal_mul_pos {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) (j : V) :
    0 < ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r :=
  Finset.sum_pos'
    (fun r _ ↦ inv_one_sub_diagonal_mul_nonneg hP hα0 hα1 j r)
    ⟨j, Finset.mem_univ j, diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 j⟩

private lemma rowSum_inv_one_sub_diagonal_mul_eq {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) (j : V) :
    ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r =
      1 + α_vec j * ∑ m, P j m * ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ m r := by
  calc ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r
      = ∑ r, ((if j = r then (1 : ℝ) else 0) +
          α_vec j * ∑ m, P j m * (1 - Matrix.diagonal α_vec * P)⁻¹ m r) :=
        Finset.sum_congr rfl fun r _ ↦ inv_one_sub_diagonal_mul_row_eq hP hα0 hα1 j r
    _ = (∑ r, if j = r then (1 : ℝ) else 0) +
          α_vec j * ∑ r, ∑ m, P j m * (1 - Matrix.diagonal α_vec * P)⁻¹ m r := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 1 + α_vec j * ∑ m, P j m * ∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ m r := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]

/-- Strict column-entry dominance of `nprFundMatrix`: for `j ≠ i`,
`nprFundMatrix P α_vec j i < nprFundMatrix P α_vec i i`. -/
theorem nprFundMatrix_offDiag_lt_diag {P : Matrix V V ℝ} (hP : P ∈ Matrix.rowStochastic ℝ V)
    {α_vec : V → ℝ} (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) {j i : V} (hji : j ≠ i) :
    nprFundMatrix P α_vec j i < nprFundMatrix P α_vec i i := by
  let Yinv := (1 - Matrix.diagonal α_vec * P)⁻¹
  let s : V → ℝ := fun r ↦ ∑ c, Yinv r c
  have hs_pos : ∀ r, 0 < s r := fun r ↦ rowSum_inv_one_sub_diagonal_mul_pos hP hα0 hα1 r
  have hne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ i⟩
  let M : ℝ := Finset.univ.sup' hne (fun r ↦ Yinv r i / s r)
  obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun r ↦ Yinv r i / s r)
  have hle_M : ∀ r : V, Yinv r i / s r ≤ M := fun r ↦
    Finset.le_sup' (fun r ↦ Yinv r i / s r) (Finset.mem_univ r)
  have hmul_le : ∀ r : V, Yinv r i ≤ M * s r := fun r ↦
    (div_le_iff₀ (hs_pos r)).mp (hle_M r)
  have hM_pos : 0 < M :=
    (div_pos (diag_inv_one_sub_diagonal_mul_pos hP hα0 hα1 i) (hs_pos i)).trans_le (hle_M i)
  have hstep : ∀ r : V, r ≠ i → Yinv r i / s r < M := fun r hri ↦ by
    have hrow := inv_one_sub_diagonal_mul_row_eq hP hα0 hα1 r i
    simp only [hri, ↓reduceIte, zero_add] at hrow
    have hs_eq := rowSum_inv_one_sub_diagonal_mul_eq hP hα0 hα1 r
    have hsum_le : ∑ m, P r m * Yinv m i ≤ M * ∑ m, P r m * s m := by
      calc ∑ m, P r m * Yinv m i
          ≤ ∑ m, P r m * (M * s m) :=
            Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hmul_le m) (hP.1 r m)
        _ = M * ∑ m, P r m * s m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hnum_lt : Yinv r i < M * s r := by
      calc Yinv r i = α_vec r * ∑ m, P r m * Yinv m i := hrow
        _ ≤ α_vec r * (M * ∑ m, P r m * s m) := mul_le_mul_of_nonneg_left hsum_le (hα0 r).le
        _ = M * (α_vec r * ∑ m, P r m * s m) := by ring
        _ < M * (1 + α_vec r * ∑ m, P r m * s m) :=
            mul_lt_mul_of_pos_left (by linarith) hM_pos
        _ = M * s r := by rw [← hs_eq]
    exact (div_lt_iff₀ (hs_pos r)).mpr hnum_lt
  have hk₀_eq_i : k₀ = i := by
    by_contra hk₀_ne
    linarith [hstep k₀ hk₀_ne, hk₀_eq]
  have hM_eq : M = Yinv i i / s i := by
    have hM_diag : M = Yinv k₀ i / s k₀ := hk₀_eq
    rw [hk₀_eq_i] at hM_diag
    exact hM_diag
  rw [nprFundMatrix_apply, nprFundMatrix_apply, ← hM_eq]
  exact hstep j hji

private lemma ndrPageRankVec_eq_convexComb_nprFundMatrix {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {w : V → ℝ} (hw : w ∈ stdSimplexInterior V) (i : V) :
    ∃ θ ∈ stdSimplexInterior V,
      ndrPageRankVec P α_vec w i = ∑ j, θ j * nprFundMatrix P α_vec j i := by
  let Yinv := (1 - Matrix.diagonal α_vec * P)⁻¹
  let s : V → ℝ := fun j ↦ ∑ r, Yinv j r
  have hs_pos : ∀ j, 0 < s j := fun j ↦ rowSum_inv_one_sub_diagonal_mul_pos hP hα0 hα1 j
  have hw_pos := (mem_stdSimplexInterior_iff.mp hw).1
  let γ := ndrNormFactor P α_vec w
  have hγ_pos : 0 < γ := ndrNormFactor_pos hP hα0 hα1 hw
  have hγ_eq : γ = ∑ j, w j * s j := by
    dsimp only [γ, Yinv, s]
    rw [ndrNormFactor_def]
    simp_rw [unnormNdrPageRankVec_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
  let θ : V → ℝ := fun j ↦ (w j * s j) / γ
  have hθ : θ ∈ stdSimplexInterior V := by
    refine mem_stdSimplexInterior_iff.mpr
      ⟨fun j ↦ div_pos (mul_pos (hw_pos j) (hs_pos j)) hγ_pos, ?_⟩
    simp only [θ, ← Finset.sum_div, ← hγ_eq]
    exact div_self hγ_pos.ne'
  refine ⟨θ, hθ, ?_⟩
  rw [ndrPageRankVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [θ, nprFundMatrix_apply, s, Yinv, γ]
  have hsj : (∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r) ≠ 0 := (hs_pos j).ne'
  field_simp [hγ_pos.ne', hsj]

private lemma exists_posSimplex_ndrPageRankVec_of_convexComb {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1)
    {θ : V → ℝ} (hθ : θ ∈ stdSimplexInterior V) (i : V) :
    ∃ w ∈ stdSimplexInterior V,
      ndrPageRankVec P α_vec w i = ∑ j, θ j * nprFundMatrix P α_vec j i := by
  let Yinv := (1 - Matrix.diagonal α_vec * P)⁻¹
  let s : V → ℝ := fun j ↦ ∑ r, Yinv j r
  have hs_pos : ∀ j, 0 < s j := fun j ↦ rowSum_inv_one_sub_diagonal_mul_pos hP hα0 hα1 j
  have hθ_pos := (mem_stdSimplexInterior_iff.mp hθ).1
  have hθ_sum := (mem_stdSimplexInterior_iff.mp hθ).2
  let Z : ℝ := ∑ k, θ k / s k
  have hZ_pos : 0 < Z := by
    obtain ⟨i₀⟩ := nonempty_of_mem_stdSimplexInterior hθ
    exact Finset.sum_pos' (fun k _ ↦ div_nonneg (hθ_pos k).le (hs_pos k).le)
      ⟨i₀, Finset.mem_univ i₀, div_pos (hθ_pos i₀) (hs_pos i₀)⟩
  let w : V → ℝ := fun j ↦ (θ j / s j) / Z
  have hw : w ∈ stdSimplexInterior V := by
    refine mem_stdSimplexInterior_iff.mpr
      ⟨fun j ↦ div_pos (div_pos (hθ_pos j) (hs_pos j)) hZ_pos, ?_⟩
    simp only [w, ← Finset.sum_div]
    exact div_self hZ_pos.ne'
  have hγ_eq : ndrNormFactor P α_vec w = Z⁻¹ := by
    rw [ndrNormFactor_def]
    simp_rw [unnormNdrPageRankVec_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ j, ∑ r, w j * (1 - Matrix.diagonal α_vec * P)⁻¹ j r = θ j / Z := fun j ↦ by
      rw [← Finset.mul_sum]
      change w j * s j = θ j / Z
      simp only [w]
      have hsj : s j ≠ 0 := (hs_pos j).ne'
      field_simp [hsj, hZ_pos.ne']
    simp_rw [hterm, ← Finset.sum_div, hθ_sum, one_div]
  refine ⟨w, hw, ?_⟩
  rw [ndrPageRankVec_apply, hγ_eq, inv_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [w, nprFundMatrix_apply, s, Yinv]
  have hsj : (∑ r, (1 - Matrix.diagonal α_vec * P)⁻¹ j r) ≠ 0 := (hs_pos j).ne'
  field_simp [hsj, hZ_pos.ne']

/-- **Localization theorem for node-dependent restart PageRank**: on any nontrivial finite vertex
set `V`, for row-stochastic `P` and node dampings `α_vec i ∈ (0, 1)`, the set of achievable
`i`-th NPR scores over `stdSimplexInterior V` is the open interval
`Set.Ioo (min_j nprFundMatrix P α_vec j i) (nprFundMatrix P α_vec i i)`. -/
theorem nprLocalization_eq_Ioo [Nontrivial V] {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ V) {α_vec : V → ℝ}
    (hα0 : ∀ i, 0 < α_vec i) (hα1 : ∀ i, α_vec i < 1) (i : V) :
    nprLocalization P α_vec i =
      Set.Ioo (Finset.univ.inf' Finset.univ_nonempty fun j ↦ nprFundMatrix P α_vec j i)
        (nprFundMatrix P α_vec i i) := by
  let a : V → ℝ := fun j ↦ nprFundMatrix P α_vec j i
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have ha_le : ∀ j, a j ≤ a i := fun j ↦ by
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact (nprFundMatrix_offDiag_lt_diag hP hα0 hα1 hji).le
  have hm_le : ∀ j, m ≤ a j := fun j ↦ Finset.inf'_le a (Finset.mem_univ j)
  obtain ⟨j_min, _, hj_min_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  have hm_eq : m = a j_min := hj_min_eq
  have hj_min_ne_i : j_min ≠ i := by
    intro heq
    obtain ⟨j₀, hj₀⟩ := exists_ne i
    have hlt : a j₀ < a i := nprFundMatrix_offDiag_lt_diag hP hα0 hα1 hj₀
    have hle := hm_le j₀
    rw [hm_eq, heq] at hle
    linarith
  have hm_lt_ai : m < a i := by
    rw [hm_eq]
    exact nprFundMatrix_offDiag_lt_diag hP hα0 hα1 hj_min_ne_i
  have haj_lt_ai : a j_min < a i := hm_eq ▸ hm_lt_ai
  ext x
  simp only [mem_nprLocalization_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨θ, hθ, hconv⟩ := ndrPageRankVec_eq_convexComb_nprFundMatrix hP hα0 hα1 hw i
    have hθ_pos := (mem_stdSimplexInterior_iff.mp hθ).1
    have hθ_sum := (mem_stdSimplexInterior_iff.mp hθ).2
    rw [hconv]
    refine ⟨?_, ?_⟩
    · have hsum_lt : ∑ j, θ j * m < ∑ j, θ j * a j :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hm_le j) (hθ_pos j).le)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hm_lt_ai (hθ_pos i)⟩
      rwa [← Finset.sum_mul, hθ_sum, one_mul] at hsum_lt
    · have hsum_lt : ∑ j, θ j * a j < ∑ j, θ j * a i :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (ha_le j) (hθ_pos j).le)
          ⟨j_min, Finset.mem_univ j_min, mul_lt_mul_of_pos_left haj_lt_ai (hθ_pos j_min)⟩
      rwa [← Finset.sum_mul, hθ_sum, one_mul] at hsum_lt
  · rintro ⟨hmx, hxai⟩
    let N : ℝ := (Fintype.card V : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    let u_unif : V → ℝ := fun _ ↦ N⁻¹
    have hu_sum : ∑ j, u_unif j = 1 := by
      simp only [u_unif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hN_pos.ne'
    have hu_unif : u_unif ∈ stdSimplexInterior V :=
      mem_stdSimplexInterior_iff.mpr ⟨fun _ ↦ inv_pos.mpr hN_pos, hu_sum⟩
    have hu_pos := (mem_stdSimplexInterior_iff.mp hu_unif).1
    let μ_unif : ℝ := ∑ j, u_unif j * a j
    have hm_lt_μ : m < μ_unif := by
      have hsum_lt : ∑ j, u_unif j * m < ∑ j, u_unif j * a j :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hm_le j) (hu_pos j).le)
          ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hm_lt_ai (hu_pos i)⟩
      rwa [← Finset.sum_mul, hu_sum, one_mul] at hsum_lt
    have hμ_lt_ai : μ_unif < a i := by
      have hsum_lt : ∑ j, u_unif j * a j < ∑ j, u_unif j * a i :=
        Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (ha_le j) (hu_pos j).le)
          ⟨j_min, Finset.mem_univ j_min, mul_lt_mul_of_pos_left haj_lt_ai (hu_pos j_min)⟩
      rwa [← Finset.sum_mul, hu_sum, one_mul] at hsum_lt
    have hdiff_pos : 0 < a i - m := sub_pos.mpr hm_lt_ai
    let δ : ℝ := min (1 / 2) (min ((x - m) / (2 * (a i - m))) ((a i - x) / (2 * (a i - m))))
    have hδ_pos : 0 < δ :=
      lt_min (by norm_num) (lt_min (div_pos (sub_pos.mpr hmx) (by linarith))
        (div_pos (sub_pos.mpr hxai) (by linarith)))
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_lower : δ * (a i - m) < x - m := by
      have h1 : δ ≤ (x - m) / (2 * (a i - m)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 := (le_div_iff₀ (by linarith : 0 < 2 * (a i - m))).mp h1
      linarith [sub_pos.mpr hmx]
    have hδ_upper : δ * (a i - m) < a i - x := by
      have h1 : δ ≤ (a i - x) / (2 * (a i - m)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (by linarith : 0 < 2 * (a i - m))).mp h1
      linarith [sub_pos.mpr hxai]
    let e_min : V → ℝ := fun j ↦ if j = j_min then 1 else 0
    let e_i : V → ℝ := fun j ↦ if j = i then 1 else 0
    let θ₀ : V → ℝ := δ • u_unif + (1 - δ) • e_min
    let θ₁ : V → ℝ := δ • u_unif + (1 - δ) • e_i
    have hθ₀ : θ₀ ∈ stdSimplexInterior V := by
      refine mem_stdSimplexInterior_iff.mpr ⟨fun j ↦ ?_, ?_⟩
      · have h1 := mul_pos hδ_pos (hu_pos j)
        have h2 : 0 ≤ (1 - δ) * e_min j := by
          by_cases hj : j = j_min <;> simp [e_min, hj, sub_nonneg.mpr hδ_lt_one.le]
        simp only [θ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [θ₀, e_min, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hu_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    have hθ₁ : θ₁ ∈ stdSimplexInterior V := by
      refine mem_stdSimplexInterior_iff.mpr ⟨fun j ↦ ?_, ?_⟩
      · have h1 := mul_pos hδ_pos (hu_pos j)
        have h2 : 0 ≤ (1 - δ) * e_i j := by
          by_cases hj : j = i <;> simp [e_i, hj, sub_nonneg.mpr hδ_lt_one.le]
        simp only [θ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [θ₁, e_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hu_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    let y₀ : ℝ := ∑ j, θ₀ j * a j
    let y₁ : ℝ := ∑ j, θ₁ j * a j
    have hy₀_eq : y₀ = δ * μ_unif + (1 - δ) * m := by
      simp only [y₀, θ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, μ_unif]
      have hs1 : ∑ j, δ * u_unif j * a j = δ * ∑ j, u_unif j * a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hs2 : ∑ j, (1 - δ) * e_min j * a j = (1 - δ) * m := by
        have hsingle : ∀ j, (1 - δ) * e_min j * a j =
            if j = j_min then (1 - δ) * a j_min else 0 := fun j ↦ by
          by_cases hj : j = j_min <;> simp [e_min, hj]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hm_eq]
      rw [hs1, hs2]
    have hy₁_eq : y₁ = δ * μ_unif + (1 - δ) * a i := by
      simp only [y₁, θ₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, μ_unif]
      have hs1 : ∑ j, δ * u_unif j * a j = δ * ∑ j, u_unif j * a j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hs2 : ∑ j, (1 - δ) * e_i j * a j = (1 - δ) * a i := by
        have hsingle : ∀ j, (1 - δ) * e_i j * a j =
            if j = i then (1 - δ) * a i else 0 := fun j ↦ by
          by_cases hj : j = i <;> simp [e_i, hj]
        simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hs1, hs2]
    have hy₀_lt_x : y₀ < x := by
      have h1 : y₀ - m = δ * (μ_unif - m) := by linarith [hy₀_eq]
      have h2 : δ * (μ_unif - m) ≤ δ * (a i - m) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      linarith
    have hx_lt_y₁ : x < y₁ := by
      have h1 : a i - y₁ = δ * (a i - μ_unif) := by linarith [hy₁_eq]
      have h2 : δ * (a i - μ_unif) ≤ δ * (a i - m) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      linarith
    let lam : ℝ := (x - y₀) / (y₁ - y₀)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr hy₀_lt_x) (sub_pos.mpr (hy₀_lt_x.trans hx_lt_y₁))
    have hlam1 : lam < 1 :=
      (div_lt_one (sub_pos.mpr (hy₀_lt_x.trans hx_lt_y₁))).mpr (by linarith)
    let θ : V → ℝ := (1 - lam) • θ₀ + lam • θ₁
    have hθ : θ ∈ stdSimplexInterior V := by
      refine mem_stdSimplexInterior_iff.mpr ⟨fun j ↦ ?_, ?_⟩
      · simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos (mul_pos (sub_pos.mpr hlam1) ((mem_stdSimplexInterior_iff.mp hθ₀).1 j))
          (mul_pos hlam0 ((mem_stdSimplexInterior_iff.mp hθ₁).1 j))
      · simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, (mem_stdSimplexInterior_iff.mp hθ₀).2,
          (mem_stdSimplexInterior_iff.mp hθ₁).2]
        ring
    have hθ_val : ∑ j, θ j * a j = x := by
      have hsum : ∑ j, θ j * a j = (1 - lam) * y₀ + lam * y₁ := by
        simp only [θ, y₀, y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun j _ ↦ by ring)
          (Finset.sum_congr rfl fun j _ ↦ by ring)
      rw [hsum]
      have hy01 : y₁ - y₀ ≠ 0 := (sub_pos.mpr (hy₀_lt_x.trans hx_lt_y₁)).ne'
      simp only [lam]
      field_simp [hy01]
      ring
    obtain ⟨w, hw, hw_eq⟩ := exists_posSimplex_ndrPageRankVec_of_convexComb hP hα0 hα1 hθ i
    exact ⟨w, hw, hw_eq.trans hθ_val⟩

end NprLocalization

end

end Papers.arxiv_2503_19927
