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

public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular

/-!
# Systematic MDS Matrices, Interpolated Codes, and Auxiliary Recovery Hypergraphs

This module formalizes the foundational objects and basic properties of Section 2 of Ly and
Soljanin (*Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*,
`arXiv:2504.17244v2`):

- Systematic `[k + n, k]` MDS generator matrices `IsSystematicMDSMatrix` over arbitrary fields `F`
  and explicit existence over finite fields of size `q ≥ k + n - 1` (covering `q ≥ k + n + 1`).
- The family of interpolated `[n, k]` MDS generator matrices `G_i(n, k)` (`mdsInterpMatrix M i hi`)
  for `0 ≤ i ≤ k`, proofs that `G_i` is MDS and differs from `G_{i+1}` only in column `i`
  (1-indexed `i + 1`), and the exact classification of minimal recovery sets of `G_i` (size `1`
  or `k`).
- `(k, r)`-quasi-uniform hypergraphs (`IsQuasiUniform`), the auxiliary-vertex recovery hypergraph
  `Γ_i(n, k)` (`auxRecoveryHypergraph`) with `n + i` vertices proving `(k, 2)`-quasi-uniformity
  and fractional-matching / LP-duality equivalence with `TauCeti.recoveryHypergraph`, the capacity
  bound `∑ e ∈ H.edges, w e * (H.inc e).card ≤ H.verts.card`, and Example 1 (`Γ_2(4, 2)` over
  `ZMod 7`).

## Main declarations

- `IsSystematicMDSMatrix`, `isSystematicMDSMatrix_iff_isMDS_generatedBy`,
  `exists_systematicMDSMatrix_of_le_card`: systematic MDS generator matrices and finite-field
  existence.
- `mdsInterpColEmb`, `mdsInterpMatrix`, `isMDS_generatedBy_mdsInterpMatrix`,
  `isMinimalRecoverySet_mdsInterpMatrix_iff`: interpolated MDS matrices `G_i(n, k)` and minimal
  recovery set classification.
- `IsQuasiUniform`, `auxRecoveryHypergraph`, `auxRecoveryHypergraph_isQuasiUniform`,
  `auxRecoveryHypergraph_isFracMatching_iff`, `auxRecoveryHypergraph_matchingNumber_eq`,
  `auxRecoveryHypergraph_vertexCoverNumber_eq`: auxiliary recovery hypergraphs and LP equivalence.
- `sum_mul_card_inc_le_card_verts`: hypergraph capacity bound.
- `zmodSevenParityMatrix`, `zmodSevenSysMDSMatrix`, `exampleOne_fracMatchings`: concrete
  `Γ_2(4, 2)` fractional matching witness over `ZMod 7`.

## Source correspondence

- `SRR_of_MDS_T-IT_revision1.tex` (`arXiv:2504.17244v2`):
  - Section 2.1 (L180–198): `IsSystematicMDSMatrix`, `exists_systematicMDSMatrix_of_le_card`,
    `mdsInterpMatrix`, `mdsInterpMatrix_col_eq_of_ne`, `isMDS_generatedBy_mdsInterpMatrix`.
  - Section 2.2 (L234–255, Eqs. (1)–(3)):
    `isMinimalRecoverySet_mdsInterpMatrix_iff`, `card_mdsRecoveryEdges_eq`,
    `TauCeti.serviceRateRegion`.
  - Section 2.3 (L259–290, Definition 1): `IsQuasiUniform`, `auxRecoveryHypergraph`,
    `auxRecoveryHypergraph_isQuasiUniform`, `auxRecoveryHypergraph_isUniform_zero`.
  - Section 2.4 (`\label{ex:matching}`,
    Appendix A): `auxRecoveryHypergraph_isFracMatching_iff`,
    `mem_serviceRateRegion_iff_exists_isFracMatching_aux`,
    `auxRecoveryHypergraph_matchingNumber_eq`, `auxRecoveryHypergraph_vertexCoverNumber_eq`,
    `exampleOne_fracMatchings`.
  - Section 6.1 (`\label{lemma:MatchingBound}`, L976): `sum_mul_card_inc_le_card_verts`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2504_17244

open scoped Matrix

/-! ### Systematic `[k + n, k]` MDS matrices and finite-field existence -/

section SystematicMDS

variable {F : Type*} [Field F] {k n : ℕ}

/-- A `k × (k + n)` generator matrix `M` over `F` is a **systematic MDS matrix** if its first `k`
columns are the standard basis vectors `Pi.single j 1` and every `k`-element subset of columns is
linearly independent over `F`. -/
def IsSystematicMDSMatrix (M : Matrix (Fin k) (Fin (k + n)) F) : Prop :=
  (∀ j : Fin k, M.col (Fin.castAdd n j) = Pi.single j 1) ∧
    ∀ s : Set (Fin (k + n)), s.ncard = k → LinearIndepOn F M.col s

/-- Definitional unfolding of `IsSystematicMDSMatrix`. -/
lemma isSystematicMDSMatrix_def (M : Matrix (Fin k) (Fin (k + n)) F) :
    IsSystematicMDSMatrix M =
      ((∀ j : Fin k, M.col (Fin.castAdd n j) = Pi.single j 1) ∧
        ∀ s : Set (Fin (k + n)), s.ncard = k → LinearIndepOn F M.col s) := rfl

/-- Characterization of `IsSystematicMDSMatrix`. -/
@[simp, grind =]
lemma isSystematicMDSMatrix_iff {M : Matrix (Fin k) (Fin (k + n)) F} :
    IsSystematicMDSMatrix M ↔
      (∀ j : Fin k, M.col (Fin.castAdd n j) = Pi.single j 1) ∧
        ∀ s : Set (Fin (k + n)), s.ncard = k → LinearIndepOn F M.col s := Iff.rfl

/-- Systematic column property of `IsSystematicMDSMatrix`. -/
theorem IsSystematicMDSMatrix.col_castAdd {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (j : Fin k) :
    M.col (Fin.castAdd n j) = Pi.single j 1 := hM.1 j

/-- Every subset of at most `k` columns of a systematic MDS matrix is linearly independent. -/
theorem IsSystematicMDSMatrix.linearIndepOn_col {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) {s : Set (Fin (k + n))} (hs : s.ncard ≤ k) :
    LinearIndepOn F M.col s := by
  classical
  have hs_fin : s.toFinset.card ≤ k := by rwa [← Set.ncard_eq_toFinset_card']
  have hle_univ : k ≤ (Finset.univ : Finset (Fin (k + n))).card := by simp
  obtain ⟨t, hst, ht_card⟩ := Finset.exists_superset_card_eq hs_fin hle_univ
  have hli : LinearIndepOn F M.col (t : Set (Fin (k + n))) :=
    hM.2 (t : Set (Fin (k + n))) (by rwa [Set.ncard_coe_finset])
  exact hli.mono fun x hx ↦ Finset.mem_coe.mpr (hst (Set.mem_toFinset.mpr hx))

/-- Every systematic `k × (k + n)` matrix has linearly independent rows over `F`. -/
theorem linearIndependent_row_of_col_castAdd {M : Matrix (Fin k) (Fin (k + n)) F}
    (hsys : ∀ j : Fin k, M.col (Fin.castAdd n j) = Pi.single j 1) :
    LinearIndependent F M.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hval := congrFun hg (Fin.castAdd n j)
  have hsum : (∑ r : Fin k, g r * M r (Fin.castAdd n j)) = g j := by
    rw [Finset.sum_eq_single j]
    · have hj : M j (Fin.castAdd n j) = 1 := by
        simpa [Matrix.col_apply] using congrFun (hsys j) j
      rw [hj, mul_one]
    · intro r _ hrj
      have hr : M r (Fin.castAdd n j) = 0 := by
        simpa [Matrix.col_apply, Pi.single_eq_of_ne hrj] using congrFun (hsys j) r
      rw [hr, mul_zero]
    · simp
  simpa [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, hsum]
    using hval

/-- Rows of a systematic MDS matrix are linearly independent over `F`. -/
theorem IsSystematicMDSMatrix.linearIndependent_row {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) : LinearIndependent F M.row :=
  linearIndependent_row_of_col_castAdd hM.1

/-- For `0 < k`, a `k × (k + n)` matrix `M` is systematic MDS iff its first `k` columns are
`Pi.single j 1` and its generated row code `M.generatedBy` is MDS in `TauCeti.IsMDS`. -/
theorem isSystematicMDSMatrix_iff_isMDS_generatedBy [DecidableEq F] (hk : 0 < k)
    {M : Matrix (Fin k) (Fin (k + n)) F} :
    IsSystematicMDSMatrix M ↔
      (∀ j : Fin k, M.col (Fin.castAdd n j) = Pi.single j 1) ∧ TauCeti.IsMDS M.generatedBy := by
  constructor
  · intro hM
    refine ⟨hM.1, ?_⟩
    have hli : LinearIndependent F M.row := hM.linearIndependent_row
    have hfin : Module.finrank F M.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]
    have hne : M.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
    rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne
      (Matrix.isGeneratorMatrix_generatedBy M) hli]
    intro s hs
    rw [hfin] at hs
    exact hM.2 s hs
  · rintro ⟨hsys, hmds⟩
    refine ⟨hsys, fun s hs ↦ ?_⟩
    have hli : LinearIndependent F M.row := linearIndependent_row_of_col_castAdd hsys
    have hfin : Module.finrank F M.generatedBy = k := by
      rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]
    have hne : M.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
    rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne
      (Matrix.isGeneratorMatrix_generatedBy M) hli] at hmds
    exact hmds s (hs.trans hfin.symm)

/-- When `C : Matrix (Fin k) (Fin n) F` is totally nonsingular, `Matrix.systematicParityCheck C`
is a systematic MDS matrix. -/
theorem isSystematicMDSMatrix_systematicParityCheck {C : Matrix (Fin k) (Fin n) F}
    (hC : PaperLib.Matrix.IsTotallyNonsingular C) :
    IsSystematicMDSMatrix (PaperLib.Matrix.systematicParityCheck C) := by
  refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
  · ext r
    rw [Matrix.col_apply, PaperLib.Matrix.systematicParityCheck_apply_lt C r (by simp)]
    simp [Pi.single_apply, Fin.ext_iff, eq_comm]
  · exact PaperLib.Matrix.linearIndepOn_col_systematicParityCheck hC hs.le

/-- **Existence of systematic `[k + n, k]` MDS matrices over finite fields**: whenever `0 < n` and
`k + n - 1 ≤ Fintype.card F` (in particular when `k + n + 1 ≤ Fintype.card F`), there exists a
systematic MDS matrix `M : Matrix (Fin k) (Fin (k + n)) F`. -/
theorem exists_systematicMDSMatrix_of_le_card [Fintype F] (hn : 0 < n)
    (hcard : k + n - 1 ≤ Fintype.card F) :
    ∃ M : Matrix (Fin k) (Fin (k + n)) F, IsSystematicMDSMatrix M := by
  rw [← Nat.card_eq_fintype_card] at hcard
  obtain ⟨C, hC⟩ := PaperLib.Matrix.exists_isTotallyNonsingular_of_le_natCard (F := F) hn hcard
  exact ⟨PaperLib.Matrix.systematicParityCheck C, isSystematicMDSMatrix_systematicParityCheck hC⟩

/-- **Paper field-size threshold existence**: when `0 < n` and `k + n + 1 ≤ Fintype.card F`, there
exists a systematic MDS matrix `M : Matrix (Fin k) (Fin (k + n)) F`. -/
theorem exists_systematicMDSMatrix_of_add_one_le_card [Fintype F] (hn : 0 < n)
    (hcard : k + n + 1 ≤ Fintype.card F) :
    ∃ M : Matrix (Fin k) (Fin (k + n)) F, IsSystematicMDSMatrix M :=
  exists_systematicMDSMatrix_of_le_card hn (by omega)

end SystematicMDS

/-! ### Interpolated matrices `G_i(n, k)` and classification of minimal recovery sets -/

section InterpolatedMDS

/-- Column-selection embedding for `G_i(n, k)`: maps `l < i` to systematic column
`Fin.castAdd n l` and `i ≤ l` to parity column `Fin.natAdd k l`. -/
def mdsInterpColEmb (k n i : ℕ) (hi : i ≤ k) : Fin n ↪ Fin (k + n) where
  toFun l :=
    if h : l.1 < i then Fin.castAdd n ⟨l.1, lt_of_lt_of_le h hi⟩ else Fin.natAdd k l
  inj' l₁ l₂ h := by
    dsimp only at h
    split_ifs at h with h₁ h₂
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    · exact Fin.ext (by
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hval
        omega)

/-- Definitional unfolding of `mdsInterpColEmb`. -/
lemma mdsInterpColEmb_def (k n i : ℕ) (hi : i ≤ k) (l : Fin n) :
    mdsInterpColEmb k n i hi l =
      if h : l.1 < i then Fin.castAdd n ⟨l.1, lt_of_lt_of_le h hi⟩ else Fin.natAdd k l := rfl

/-- Evaluation of `mdsInterpColEmb` on systematic positions `l.1 < i`. -/
@[simp, grind =]
lemma mdsInterpColEmb_apply_lt (k n i : ℕ) (hi : i ≤ k) {l : Fin n} (h : l.1 < i) :
    mdsInterpColEmb k n i hi l = Fin.castAdd n ⟨l.1, lt_of_lt_of_le h hi⟩ := by
  simp [mdsInterpColEmb_def, h]

/-- Evaluation of `mdsInterpColEmb` on non-systematic positions `i ≤ l.1`. -/
@[simp, grind =]
lemma mdsInterpColEmb_apply_ge (k n i : ℕ) (hi : i ≤ k) {l : Fin n} (h : i ≤ l.1) :
    mdsInterpColEmb k n i hi l = Fin.natAdd k l := by
  simp [mdsInterpColEmb_def, show ¬ l.1 < i by omega]

/-- The **interpolated `[n, k]` MDS generator matrix** `G_i(n, k)` obtained by selecting the `i`
leftmost systematic columns and the `n - i` rightmost parity columns of `M`. -/
def mdsInterpMatrix {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) : Matrix (Fin k) (Fin n) F :=
  M.submatrix id (mdsInterpColEmb k n i hi)

/-- Definitional unfolding of `mdsInterpMatrix`. -/
lemma mdsInterpMatrix_def {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) :
    mdsInterpMatrix M i hi = M.submatrix id (mdsInterpColEmb k n i hi) := rfl

/-- Entry evaluation of `mdsInterpMatrix` on systematic columns `l.1 < i`. -/
@[simp, grind =]
lemma mdsInterpMatrix_apply_lt {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) (r : Fin k) {l : Fin n} (h : l.1 < i) :
    mdsInterpMatrix M i hi r l = M r (Fin.castAdd n ⟨l.1, lt_of_lt_of_le h hi⟩) := by
  simp [mdsInterpMatrix_def, h]

/-- Entry evaluation of `mdsInterpMatrix` on parity columns `i ≤ l.1`. -/
@[simp, grind =]
lemma mdsInterpMatrix_apply_ge {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) (r : Fin k) {l : Fin n} (h : i ≤ l.1) :
    mdsInterpMatrix M i hi r l = M r (Fin.natAdd k l) := by
  simp [mdsInterpMatrix_def, h]

/-- Column evaluation of `mdsInterpMatrix` on systematic positions `l.1 < i`. -/
lemma mdsInterpMatrix_col_lt {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) {l : Fin n} (h : l.1 < i) :
    (mdsInterpMatrix M i hi).col l = M.col (Fin.castAdd n ⟨l.1, lt_of_lt_of_le h hi⟩) := by
  ext r; simp [h]

/-- Column evaluation of `mdsInterpMatrix` on parity positions `i ≤ l.1`. -/
lemma mdsInterpMatrix_col_ge {F : Type*} {k n : ℕ} (M : Matrix (Fin k) (Fin (k + n)) F)
    (i : ℕ) (hi : i ≤ k) {l : Fin n} (h : i ≤ l.1) :
    (mdsInterpMatrix M i hi).col l = M.col (Fin.natAdd k l) := by
  ext r; simp [h]

/-- `G_i` and `G_{i+1}` agree on every column except `l.1 = i`. -/
lemma mdsInterpMatrix_col_eq_of_ne {F : Type*} {k n : ℕ}
    (M : Matrix (Fin k) (Fin (k + n)) F) {i : ℕ} (hi : i ≤ k) (hi' : i + 1 ≤ k)
    {l : Fin n} (hl : l.1 ≠ i) :
    (mdsInterpMatrix M (i + 1) hi').col l = (mdsInterpMatrix M i hi).col l := by
  by_cases hlt : l.1 < i
  · rw [mdsInterpMatrix_col_lt M (i + 1) hi' (by omega), mdsInterpMatrix_col_lt M i hi hlt]
  · rw [mdsInterpMatrix_col_ge M (i + 1) hi' (by omega),
      mdsInterpMatrix_col_ge M i hi (by omega)]

section InterpolatedProps

variable {F : Type*} [Field F] {k n i : ℕ}

/-- Systematic columns `l.1 < i` of `G_i(n, k)` equal the standard basis vector `Pi.single j 1`.
-/
lemma mdsInterpMatrix_col_sys {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) (j : Fin k) (hj : j.1 < i) (hn : j.1 < n) :
    (mdsInterpMatrix M i hi).col ⟨j.1, hn⟩ = Pi.single j 1 := by
  rw [mdsInterpMatrix_col_lt M i hi hj]
  exact hM.col_castAdd j

/-- Any subset of at most `k` columns of `G_i(n, k)` is linearly independent over `F`. -/
theorem mdsInterpMatrix_linearIndepOn_col {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) {s : Set (Fin n)} (hs : s.ncard ≤ k) :
    LinearIndepOn F (mdsInterpMatrix M i hi).col s := by
  have himg : Set.ncard ((mdsInterpColEmb k n i hi) '' s) ≤ k := by
    rwa [Set.ncard_image_of_injective s (mdsInterpColEmb k n i hi).injective]
  have hli := hM.linearIndepOn_col himg
  rw [linearIndepOn_iff'] at hli ⊢
  intro t c hts hsum x hxt
  classical
  let emb := mdsInterpColEmb k n i hi
  let c' : Fin (k + n) → F := fun y ↦ if hy : y ∈ Set.range emb then
    let l := Classical.choose hy
    if l ∈ t then c l else 0 else 0
  have hc'_eq : ∀ l : Fin n, c' (emb l) = if l ∈ t then c l else 0 := fun l ↦ by
    have hy : emb l ∈ Set.range emb := ⟨l, rfl⟩
    simp only [c', hy, ↓reduceDIte]
    have hch : Classical.choose hy = l := emb.injective (Classical.choose_spec hy)
    rw [hch]
  have hts' : (t.image emb : Set (Fin (k + n))) ⊆ emb '' s := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨l, hlt, rfl⟩
    exact ⟨l, hts hlt, rfl⟩
  have hsum' : ∑ y ∈ t.image emb, c' y • M.col y = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
    calc ∑ l ∈ t, c' (emb l) • M.col (emb l)
        = ∑ l ∈ t, c l • (mdsInterpMatrix M i hi).col l := by
          refine Finset.sum_congr rfl fun l hlt ↦ ?_
          simp only [hc'_eq l, hlt, ↓reduceIte]; rfl
      _ = 0 := hsum
  have hres := hli (t.image emb) c' hts' hsum' (emb x) (Finset.mem_image_of_mem emb hxt)
  simpa [hc'_eq x, hxt] using hres

/-- When `k ≤ n`, `G_i(n, k)` has linearly independent rows over `F`. -/
theorem mdsInterpMatrix_linearIndependent_row {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) (hk : k ≤ n) :
    LinearIndependent F (mdsInterpMatrix M i hi).row := by
  let G := mdsInterpMatrix M i hi
  let A : Matrix (Fin k) (Fin k) F := G.submatrix id (Fin.castLE hk)
  have hcolA : LinearIndependent F A.col := by
    have hli := mdsInterpMatrix_linearIndepOn_col hM hi (s := Set.range (Fin.castLE hk)) (by
      rw [Set.ncard_range_of_injective (Fin.castLE_injective hk), Nat.card_eq_fintype_card,
        Fintype.card_fin])
    exact (linearIndepOn_range_iff (Fin.castLE_injective hk) G.col).mp hli
  have hu : IsUnit A := Matrix.linearIndependent_col_iff_isUnit.mp hcolA
  have hrowA : LinearIndependent F A.row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr hu
  rw [Fintype.linearIndependent_iff] at hrowA ⊢
  intro g hg
  apply hrowA g
  ext j
  simpa [A] using congrFun hg (Fin.castLE hk j)

/-- For `0 < k` and `k ≤ n`, the code generated by `G_i(n, k)` is MDS (`TauCeti.IsMDS`). -/
theorem isMDS_generatedBy_mdsInterpMatrix [DecidableEq F] {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hk0 : 0 < k) (hi : i ≤ k) (hk : k ≤ n) :
    TauCeti.IsMDS (mdsInterpMatrix M i hi).generatedBy := by
  let G := mdsInterpMatrix M i hi
  have hli : LinearIndependent F G.row := mdsInterpMatrix_linearIndependent_row hM hi hk
  have hfin : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]
  have hne : G.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne
    (Matrix.isGeneratorMatrix_generatedBy G) hli]
  intro s hs
  rw [hfin] at hs
  exact mdsInterpMatrix_linearIndepOn_col hM hi hs.le

private lemma span_col_eq_top_of_card_eq {G : Matrix (Fin k) (Fin n) F} {R : Finset (Fin n)}
    (hli : LinearIndepOn F G.col (R : Set (Fin n))) (hcard : R.card = k) :
    Submodule.span F (G.col '' (R : Set (Fin n))) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have himg : G.col '' (R : Set (Fin n)) = Set.range (fun x : R ↦ G.col x.1) :=
    Set.ext fun _ ↦
      ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩, fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  have hli' : LinearIndependent F (fun x : R ↦ G.col x.1) := hli
  rw [himg, finrank_span_eq_card hli', Fintype.card_coe, hcard,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma not_isRecoverySet_of_card_lt_and_notMem {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) (hk : k ≤ n) {j : Fin k} {R : Finset (Fin n)}
    (hcard : R.card < k)
    (hnot : ∀ hj : j.1 < i, ⟨j.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hk⟩ ∉ R) :
    ¬ TauCeti.IsRecoverySet (mdsInterpMatrix M i hi) j R := by
  classical
  intro hR
  rw [TauCeti.isRecoverySet_iff] at hR
  let emb := mdsInterpColEmb k n i hi
  let ej : Fin (k + n) := Fin.castAdd n j
  have hej_not : ej ∉ R.image emb := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨l, hlR, hl_eq⟩
    by_cases hli : l.1 < i
    · rw [mdsInterpColEmb_apply_lt k n i hi hli] at hl_eq
      have hlj : l.1 = j.1 := by simpa [ej] using congrArg Fin.val hl_eq
      have hj_lt : j.1 < i := hlj ▸ hli
      have hl_eq' : l = ⟨j.1, lt_of_lt_of_le hj_lt (hi.trans hk)⟩ := Fin.ext hlj
      exact hnot hj_lt (hl_eq' ▸ hlR)
    · have hval := congrArg Fin.val hl_eq
      rw [mdsInterpColEmb_apply_ge k n i hi (by omega), Fin.val_natAdd] at hval
      have hj_lt := j.2
      simp only [ej, Fin.val_castAdd] at hval
      omega
  have hej_not' : ej ∉ emb '' (R : Set (Fin n)) := by
    simpa [Finset.mem_image] using hej_not
  have hncard : (insert ej (emb '' (R : Set (Fin n)))).ncard ≤ k := by
    have h1 : (insert ej (emb '' (R : Set (Fin n)))).ncard =
        (emb '' (R : Set (Fin n))).ncard + 1 :=
      Set.ncard_insert_of_notMem hej_not' (Set.toFinite _)
    rw [h1, Set.ncard_image_of_injective (R : Set (Fin n)) emb.injective, Set.ncard_coe_finset]
    omega
  have hli := hM.linearIndepOn_col hncard
  have hnot_span : M.col ej ∉ Submodule.span F (M.col '' (emb '' (R : Set (Fin n)))) := by
    have hmem := (linearIndepOn_iff_notMem_span.mp hli) ej (Set.mem_insert _ _)
    rwa [Set.insert_sdiff_self_of_notMem hej_not'] at hmem
  have himg_eq : (mdsInterpMatrix M i hi).col '' (R : Set (Fin n)) =
      M.col '' (emb '' (R : Set (Fin n))) := by
    have hcol : ∀ x : Fin n, (mdsInterpMatrix M i hi).col x = M.col (emb x) := fun _ ↦ rfl
    ext v
    simp [hcol]
  have hcol_ej : M.col ej = Pi.single j 1 := hM.col_castAdd j
  rw [himg_eq, ← hcol_ej] at hR
  exact hnot_span hR

/-- **Exact classification of minimal recovery sets in `G_i(n, k)`** (`Remark 1`): for `i ≤ k`
and `k ≤ n`, `R` is a minimal recovery set for
data object `j : Fin k` iff either `j.1 < i` and `R = {⟨j.1, _⟩}` (systematic size-1 edge), or
`R` avoids systematic column `j` (when `j.1 < i`) and has size `k` (non-systematic size-`k` edge).
-/
theorem isMinimalRecoverySet_mdsInterpMatrix_iff {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) (hk : k ≤ n)
    {j : Fin k} {R : Finset (Fin n)} :
    TauCeti.IsMinimalRecoverySet (mdsInterpMatrix M i hi) j R ↔
      (j.1 < i ∧ R = {⟨j.1, lt_of_lt_of_le j.2 hk⟩}) ∨
        ((j.1 < i → ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ∉ R) ∧ R.card = k) := by
  classical
  let G := mdsInterpMatrix M i hi
  let sysCol : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  constructor
  · intro hmin
    by_cases hsys : j.1 < i ∧ sysCol ∈ R
    · left
      refine ⟨hsys.1, ?_⟩
      by_contra hne
      have hss : {sysCol} ⊂ R :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hsys.2, fun h ↦ hne h.symm⟩
      apply hmin.not_isRecoverySet_ssubset hss
      rw [TauCeti.isRecoverySet_iff, Finset.coe_singleton, Set.image_singleton,
        mdsInterpMatrix_col_sys hM hi j hsys.1 _]
      exact Submodule.subset_span (Set.mem_singleton _)
    · right
      have hnot : j.1 < i → sysCol ∉ R := fun hj hmem ↦ hsys ⟨hj, hmem⟩
      refine ⟨hnot, ?_⟩
      by_contra hcard_ne
      rcases lt_or_gt_of_ne hcard_ne with hlt | hgt
      · exact not_isRecoverySet_of_card_lt_and_notMem hM hi hk hlt hnot hmin.isRecoverySet
      · obtain ⟨R', hR'_sub, hR'_card⟩ := Finset.exists_subset_card_eq hgt.le
        have hss : R' ⊂ R :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hR'_sub, fun heq ↦ by subst heq; omega⟩
        apply hmin.not_isRecoverySet_ssubset hss
        rw [TauCeti.isRecoverySet_iff, span_col_eq_top_of_card_eq
          (mdsInterpMatrix_linearIndepOn_col hM hi
            (by rw [Set.ncard_coe_finset]; exact hR'_card.le))
          hR'_card]
        exact Submodule.mem_top
  · rintro (⟨hj, rfl⟩ | ⟨hnot, hcard⟩)
    · refine ⟨?_, fun R' hss hR' ↦ ?_⟩
      · rw [TauCeti.isRecoverySet_iff, Finset.coe_singleton, Set.image_singleton,
          mdsInterpMatrix_col_sys hM hi j hj _]
        exact Submodule.subset_span (Set.mem_singleton _)
      · obtain ⟨x, hx⟩ := hR'.nonempty
        exact hss.not_subset (Finset.singleton_subset_iff.mpr
          ((Finset.mem_singleton.mp (hss.subset hx)) ▸ hx))
    · refine ⟨?_, fun R' hss hR' ↦ ?_⟩
      · rw [TauCeti.isRecoverySet_iff, span_col_eq_top_of_card_eq
          (mdsInterpMatrix_linearIndepOn_col hM hi
            (by rw [Set.ncard_coe_finset]; exact hcard.le))
          hcard]
        exact Submodule.mem_top
      · have hlt : R'.card < k := hcard ▸ Finset.card_lt_card hss
        have hnot' : j.1 < i → sysCol ∉ R' := fun hj hmem ↦ hnot hj (hss.subset hmem)
        exact not_isRecoverySet_of_card_lt_and_notMem hM hi hk hlt hnot' hR'

/-- Every minimal recovery set in `G_i(n, k)` has cardinality `1` (systematic) or `k`
(non-systematic). -/
theorem card_eq_one_or_eq_of_isMinimalRecoverySet {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hi : i ≤ k) (hk : k ≤ n)
    {j : Fin k} {R : Finset (Fin n)}
    (hR : TauCeti.IsMinimalRecoverySet (mdsInterpMatrix M i hi) j R) :
    R.card = 1 ∨ R.card = k := by
  rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp hR with
    ⟨_, rfl⟩ | ⟨_, hcard⟩
  · exact Or.inl (Finset.card_singleton _)
  · exact Or.inr hcard

/-- Exact count of minimal recovery sets for object `j : Fin k` in `G_i(n, k)`:
`1 + (n - 1).choose k` when `j.1 < i`, and `n.choose k` when `i ≤ j.1`. -/
theorem card_mdsRecoveryEdges_eq {M : Matrix (Fin k) (Fin (k + n)) F}
    (hM : IsSystematicMDSMatrix M) (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) (j : Fin k) :
    (@Finset.filter (Finset (Fin n))
      (fun R ↦ TauCeti.IsMinimalRecoverySet (mdsInterpMatrix M i hi) j R)
      (Classical.decPred _) Finset.univ).card =
      if j.1 < i then 1 + (n - 1).choose k else n.choose k := by
  classical
  let G := mdsInterpMatrix M i hi
  let sysCol : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  by_cases hj : j.1 < i
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hj hn]
    let nonSys := (Finset.univ.erase sysCol).powersetCard k
    have hns_not : {sysCol} ∉ nonSys := fun h ↦ by
      have hcard := (Finset.mem_powersetCard.mp h).2
      rw [Finset.card_singleton] at hcard
      omega
    have heq : @Finset.filter (Finset (Fin n))
        (fun R ↦ TauCeti.IsMinimalRecoverySet G j R) (Classical.decPred _) Finset.univ =
        insert {sysCol} nonSys := by
      ext R
      rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_insert,
        Finset.mem_powersetCard, and_iff_right (Finset.mem_univ _),
        isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk]
      simp [hj, sysCol, Finset.subset_erase]
    rw [heq, Finset.card_insert_of_notMem hns_not, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    have heq : @Finset.filter (Finset (Fin n))
        (fun R ↦ TauCeti.IsMinimalRecoverySet G j R) (Classical.decPred _) Finset.univ =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext R
      rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powersetCard,
        and_iff_right (Finset.mem_univ _),
        isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk]
      simp [hj]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end InterpolatedProps

end InterpolatedMDS

/-! ### Quasi-uniform hypergraphs, capacity bound, and auxiliary recovery hypergraphs -/

section QuasiUniformAndAux

/-- **Definition 1 (`(k, r)`-quasi-uniform hypergraph)**: every active hyperedge has cardinality
`k` or `r`. -/
def IsQuasiUniform {V E : Type*} (H : MultiHypergraph V E) (k r : ℕ) : Prop :=
  ∀ e ∈ H.edges, (H.inc e).card = k ∨ (H.inc e).card = r

/-- Definitional unfolding of `IsQuasiUniform`. -/
lemma isQuasiUniform_def {V E : Type*} (H : MultiHypergraph V E) (k r : ℕ) :
    IsQuasiUniform H k r = (∀ e ∈ H.edges, (H.inc e).card = k ∨ (H.inc e).card = r) := rfl

/-- Characterization of `IsQuasiUniform`. -/
@[simp, grind =]
lemma isQuasiUniform_iff {V E : Type*} {H : MultiHypergraph V E} {k r : ℕ} :
    IsQuasiUniform H k r ↔ ∀ e ∈ H.edges, (H.inc e).card = k ∨ (H.inc e).card = r := Iff.rfl

/-- Every `k`-uniform hypergraph is `(k, r)`-quasi-uniform for any `r`. -/
theorem IsQuasiUniform.of_isUniform {V E : Type*} {H : MultiHypergraph V E} {k : ℕ}
    (hH : H.IsUniform k) (r : ℕ) : IsQuasiUniform H k r :=
  fun e he ↦ Or.inl (hH e he)

/-- **Capacity bound (`lemma:MatchingBound`)**: for any fractional matching `w` on a finite
multi-hypergraph `H`, `∑ e ∈ H.edges, w e * (H.inc e).card ≤ H.verts.card`. -/
theorem sum_mul_card_inc_le_card_verts {V E : Type*} {H : MultiHypergraph V E} {w : E → ℝ}
    (hw : H.IsFracMatching w) :
    ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) ≤ (H.verts.card : ℝ) := by
  classical
  have h1 : ∑ e ∈ H.edges, w e * ((H.inc e).card : ℝ) =
      ∑ e ∈ H.edges, ∑ _ ∈ H.inc e, w e := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap :
      ∑ e ∈ H.edges, ∑ _ ∈ H.inc e, w e =
        ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e := by
    have hL :
        ∑ e ∈ H.edges, ∑ _ ∈ H.inc e, w e =
          ∑ e ∈ H.edges, ∑ v ∈ H.verts, if v ∈ H.inc e then w e else 0 :=
      Finset.sum_congr rfl fun e he ↦ by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (H.inc_subset_verts he)]
    have hR :
        ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e =
          ∑ v ∈ H.verts, ∑ e ∈ H.edges, if v ∈ H.inc e then w e else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by
        have hfilt : H.incEdges v = H.edges.filter (fun e ↦ v ∈ H.inc e) := by
          ext e; rw [MultiHypergraph.mem_incEdges_iff, Finset.mem_filter]
        rw [hfilt, Finset.sum_filter]
    rw [hL, hR, Finset.sum_comm]
  have h2 : ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e ≤ (H.verts.card : ℝ) := by
    calc ∑ v ∈ H.verts, ∑ e ∈ H.incEdges v, w e
        ≤ ∑ _ ∈ H.verts, (1 : ℝ) := Finset.sum_le_sum fun v hv ↦ hw.sum_incEdges_le hv
      _ = (H.verts.card : ℝ) := by simp
  exact h1.trans_le (hswap.trans_le h2)

/-- The **auxiliary-vertex recovery hypergraph** `Γ_i(n, k)` on `Fin n ⊕ Fin i` (`n` server
vertices `Sum.inl l` and `i` auxiliary zero vertices `(0_k)_m = Sum.inr m`). Systematic
recovery edges of size `1` receive their matching auxiliary vertex `(0_k)_m` to form size-`2`
edges, making `Γ_i(n, k)` `(k, 2)`-quasi-uniform without modifying server capacities. -/
noncomputable def auxRecoveryHypergraph {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    MultiHypergraph (Fin n ⊕ Fin i) (TauCeti.RecoveryEdge G) :=
  let _ := Classical.decPred (fun p : Fin k × Finset (Fin n) ↦
    TauCeti.IsMinimalRecoverySet G p.1 p.2)
  { verts := Finset.univ
    edges := Finset.univ
    inc := fun e ↦
      if h : e.1.2.card = 1 ∧ e.1.1.1 < i then
        {Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le h.2 hi) hk⟩, Sum.inr ⟨e.1.1.1, h.2⟩}
      else
        e.1.2.map ⟨Sum.inl, Sum.inl_injective⟩
    inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
    inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) }

/-- Vertex set of `auxRecoveryHypergraph`. -/
@[simp, grind =]
lemma auxRecoveryHypergraph_verts {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph G i hi hk).verts = Finset.univ := rfl

/-- Cardinality of the vertex set of `auxRecoveryHypergraph` is `n + i`. -/
lemma card_auxRecoveryHypergraph_verts {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph G i hi hk).verts.card = n + i := by
  simp [auxRecoveryHypergraph_verts, Fintype.card_sum]

/-- Every edge belongs to `(auxRecoveryHypergraph G i hi hk).edges`. -/
@[simp]
lemma mem_auxRecoveryHypergraph_edges {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n)
    (e : TauCeti.RecoveryEdge G) :
    e ∈ (auxRecoveryHypergraph G i hi hk).edges := by
  classical exact Finset.mem_univ _

/-- Incidence evaluation on a systematic edge of `auxRecoveryHypergraph`. -/
lemma auxRecoveryHypergraph_inc_sys {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n)
    {e : TauCeti.RecoveryEdge G} (hcard : e.1.2.card = 1) (hj : e.1.1.1 < i) :
    (auxRecoveryHypergraph G i hi hk).inc e =
      {Sum.inl ⟨e.1.1.1, lt_of_lt_of_le (lt_of_lt_of_le hj hi) hk⟩, Sum.inr ⟨e.1.1.1, hj⟩} := by
  simp only [auxRecoveryHypergraph, hcard, hj, and_self, ↓reduceDIte]

/-- Incidence evaluation on a non-systematic edge of `auxRecoveryHypergraph`. -/
lemma auxRecoveryHypergraph_inc_nonSys {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n)
    {e : TauCeti.RecoveryEdge G} (hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i)) :
    (auxRecoveryHypergraph G i hi hk).inc e = e.1.2.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  simp only [auxRecoveryHypergraph, hnot, ↓reduceDIte]

/-- Every hyperedge of `auxRecoveryHypergraph` is nonempty. -/
theorem auxRecoveryHypergraph_inc_nonempty {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (i : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    ∀ e ∈ (auxRecoveryHypergraph G i hi hk).edges,
      ((auxRecoveryHypergraph G i hi hk).inc e).Nonempty := by
  intro e _
  by_cases h : e.1.2.card = 1 ∧ e.1.1.1 < i
  · rw [auxRecoveryHypergraph_inc_sys G i hi hk h.1 h.2]
    exact Finset.insert_nonempty _ _
  · rw [auxRecoveryHypergraph_inc_nonSys G i hi hk h]
    exact e.2.nonempty.map

/-- **`Γ_i(n, k)` is `(k, 2)`-quasi-uniform** for any `2 ≤ k`, `i ≤ k`, `k ≤ n`. -/
theorem auxRecoveryHypergraph_isQuasiUniform {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    IsQuasiUniform (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk) k 2 := by
  intro e _
  rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
    ⟨hj, hR⟩ | ⟨_, hcard⟩
  · right
    have hcard1 : e.1.2.card = 1 := by rw [hR, Finset.card_singleton]
    rw [auxRecoveryHypergraph_inc_sys _ i hi hk hcard1 hj]
    exact Finset.card_pair (by intro h; cases h)
  · left
    have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
    rw [auxRecoveryHypergraph_inc_nonSys _ i hi hk hnot, Finset.card_map, hcard]

/-- **`Γ_0(n, k)` is `k`-uniform** for `k ≤ n`. -/
theorem auxRecoveryHypergraph_isUniform_zero {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk : k ≤ n) :
    (auxRecoveryHypergraph (mdsInterpMatrix M 0 (Nat.zero_le k)) 0 (Nat.zero_le k) hk).IsUniform
      k := by
  intro e _
  rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM (Nat.zero_le k) hk).mp e.2 with
    ⟨hj, _⟩ | ⟨_, hcard⟩
  · omega
  · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < 0) := fun ⟨_, h⟩ ↦ by omega
    rw [auxRecoveryHypergraph_inc_nonSys _ 0 (Nat.zero_le k) hk hnot, Finset.card_map, hcard]

/-- A weight vector `w` is a fractional matching of `auxRecoveryHypergraph` for `G_i(n, k)` iff it
is a fractional matching of `TauCeti.recoveryHypergraph G_i`. -/
theorem auxRecoveryHypergraph_isFracMatching_iff {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n)
    (w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ) :
    (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).IsFracMatching w ↔
      (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).IsFracMatching w := by
  classical
  let G := mdsInterpMatrix M i hi
  let Haux := auxRecoveryHypergraph G i hi hk
  let H := TauCeti.recoveryHypergraph G
  have hinc_inl : ∀ (l : Fin n) (e : TauCeti.RecoveryEdge G),
      Sum.inl l ∈ Haux.inc e ↔ l ∈ H.inc e := fun l e ↦ by
    rcases (isMinimalRecoverySet_mdsInterpMatrix_iff hM hi hk).mp e.2 with
      ⟨hj, hR⟩ | ⟨_, hcard⟩
    · have hcard1 : e.1.2.card = 1 := by rw [hR, Finset.card_singleton]
      rw [auxRecoveryHypergraph_inc_sys G i hi hk hcard1 hj]
      simp [H, hR, Fin.ext_iff]
    · have hnot : ¬(e.1.2.card = 1 ∧ e.1.1.1 < i) := fun ⟨hc, _⟩ ↦ by omega
      rw [auxRecoveryHypergraph_inc_nonSys G i hi hk hnot]
      simp [H]
  have hincEdges_inl : ∀ l : Fin n, Haux.incEdges (Sum.inl l) = H.incEdges l := fun l ↦ by
    ext e
    simp only [Haux, H, MultiHypergraph.mem_incEdges_iff, mem_auxRecoveryHypergraph_edges,
      TauCeti.mem_recoveryHypergraph_edges, true_and]
    exact hinc_inl l e
  rw [MultiHypergraph.isFracMatching_iff, MultiHypergraph.isFracMatching_iff]
  constructor
  · rintro ⟨hw0, hwc⟩
    refine ⟨fun e _ ↦ hw0 e (mem_auxRecoveryHypergraph_edges G i hi hk e), fun l _ ↦ ?_⟩
    rw [← hincEdges_inl l]
    exact hwc (Sum.inl l) (Finset.mem_univ _)
  · rintro ⟨hw0, hwc⟩
    refine ⟨fun e _ ↦ hw0 e (TauCeti.mem_recoveryHypergraph_edges G e), fun v _ ↦ ?_⟩
    rcases v with l | m
    · rw [hincEdges_inl l]
      exact hwc l (Finset.mem_univ l)
    · let l₀ : Fin n := ⟨m.1, lt_of_lt_of_le (lt_of_lt_of_le m.2 hi) hk⟩
      have hsub : Haux.incEdges (Sum.inr m) ⊆ Haux.incEdges (Sum.inl l₀) := by
        intro e he
        rw [MultiHypergraph.mem_incEdges_iff] at he ⊢
        refine ⟨he.1, ?_⟩
        by_cases h : e.1.2.card = 1 ∧ e.1.1.1 < i
        · have hmem := he.2
          rw [auxRecoveryHypergraph_inc_sys G i hi hk h.1 h.2] at hmem ⊢
          rcases Finset.mem_insert.mp hmem with h_abs | h_inr
          · cases h_abs
          · have hm_eq : e.1.1.1 = m.1 := by
              have hfin := Sum.inr.inj (Finset.mem_singleton.mp h_inr)
              exact congrArg Fin.val hfin.symm
            simp [l₀, hm_eq]
        · have hmem := he.2
          rw [auxRecoveryHypergraph_inc_nonSys G i hi hk h] at hmem
          simp at hmem
      calc ∑ e ∈ Haux.incEdges (Sum.inr m), w e
          ≤ ∑ e ∈ Haux.incEdges (Sum.inl l₀), w e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
              hw0 e (TauCeti.mem_recoveryHypergraph_edges G e)
        _ = ∑ e ∈ H.incEdges l₀, w e := by rw [hincEdges_inl l₀]
        _ ≤ 1 := hwc l₀ (Finset.mem_univ l₀)

/-- `matchingNumber` of `auxRecoveryHypergraph` equals that of `TauCeti.recoveryHypergraph`. -/
theorem auxRecoveryHypergraph_matchingNumber_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).matchingNumber =
      (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).matchingNumber := by
  let G := mdsInterpMatrix M i hi
  have hsz : ∀ w, (auxRecoveryHypergraph G i hi hk).matchingSize w =
      (TauCeti.recoveryHypergraph G).matchingSize w := fun w ↦ by
    rw [MultiHypergraph.matchingSize_def, MultiHypergraph.matchingSize_def]
    refine Finset.sum_congr (by ext e; simp) fun _ _ ↦ rfl
  rw [MultiHypergraph.matchingNumber_def, MultiHypergraph.matchingNumber_def]
  congr 1; ext r; constructor <;> rintro ⟨w, hw, rfl⟩
  · exact ⟨w, (auxRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk w).mp hw, (hsz w).symm⟩
  · exact ⟨w, (auxRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk w).mpr hw, hsz w⟩

/-- `vertexCoverNumber` of `auxRecoveryHypergraph` equals that of `TauCeti.recoveryHypergraph`. -/
theorem auxRecoveryHypergraph_vertexCoverNumber_eq {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) :
    (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).vertexCoverNumber =
      (TauCeti.recoveryHypergraph (mdsInterpMatrix M i hi)).vertexCoverNumber := by
  rw [← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
      (auxRecoveryHypergraph_inc_nonempty _ i hi hk),
    ← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
      (TauCeti.recoveryHypergraph_inc_nonempty _)]
  exact auxRecoveryHypergraph_matchingNumber_eq hM hk2 hi hk

/-- **Proposition 1 (`prop:demand_to_matching`) on `Γ_i(n, k)`**: `λ ∈ serviceRateRegion G_i 1` iff
`λ = serviceRateVec G_i w` for some fractional matching `w` in `auxRecoveryHypergraph`. -/
theorem mem_serviceRateRegion_iff_exists_isFracMatching_aux {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {d : Fin k → ℝ} :
    d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1) ↔
      ∃ w : TauCeti.RecoveryEdge (mdsInterpMatrix M i hi) → ℝ,
        (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).IsFracMatching w ∧
          TauCeti.serviceRateVec (mdsInterpMatrix M i hi) w = d := by
  rw [TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching]
  refine exists_congr fun w ↦ and_congr_left fun _ ↦ ?_
  exact (auxRecoveryHypergraph_isFracMatching_iff hM hk2 hi hk w).symm

/-- **Proposition 2 (`prop:sum_bound`) on `Γ_i(n, k)`**: every `d ∈ S_i(n, k)` satisfies
`∑ j, d j ≤ (auxRecoveryHypergraph G_i i hi hk).vertexCoverNumber`. -/
theorem sum_le_auxVertexCoverNumber_of_mem_serviceRateRegion {F : Type*} [Field F] {k n i : ℕ}
    {M : Matrix (Fin k) (Fin (k + n)) F} (hM : IsSystematicMDSMatrix M)
    (hk2 : 2 ≤ k) (hi : i ≤ k) (hk : k ≤ n) {d : Fin k → ℝ}
    (hd : d ∈ TauCeti.serviceRateRegion (mdsInterpMatrix M i hi) (fun _ ↦ 1)) :
    ∑ j : Fin k, d j ≤
      (auxRecoveryHypergraph (mdsInterpMatrix M i hi) i hi hk).vertexCoverNumber := by
  rw [auxRecoveryHypergraph_vertexCoverNumber_eq hM hk2 hi hk,
    ← MultiHypergraph.matchingNumber_eq_vertexCoverNumber
      (TauCeti.recoveryHypergraph_inc_nonempty _)]
  exact TauCeti.sum_le_matchingNumber_of_mem_serviceRateRegion hd

end QuasiUniformAndAux

/-! ### Example 1 (`ex:matching`): `Γ_2(4, 2)` over `ZMod 7` -/

section ExampleOne

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit `2 × 4` Cauchy-type parity matrix over `ZMod 7` (`α = 3`, powers `3^0, 3^1, 3^2, 3^3`):
columns `[1, 1], [1, 3], [1, 2], [1, 6]`. -/
def zmodSevenParityMatrix : Matrix (Fin 2) (Fin 4) (ZMod 7) :=
  Matrix.of fun r c ↦ if r.1 = 0 then 1 else ![(1 : ZMod 7), 3, 2, 6] c

/-- Definitional unfolding of `zmodSevenParityMatrix`. -/
lemma zmodSevenParityMatrix_def :
    zmodSevenParityMatrix =
      Matrix.of fun r c ↦ if r.1 = 0 then (1 : ZMod 7) else ![(1 : ZMod 7), 3, 2, 6] c := rfl

/-- Entry evaluation of `zmodSevenParityMatrix`. -/
@[simp, grind =]
lemma zmodSevenParityMatrix_apply (r : Fin 2) (c : Fin 4) :
    zmodSevenParityMatrix r c = if r.1 = 0 then 1 else ![(1 : ZMod 7), 3, 2, 6] c := rfl

/-- `zmodSevenParityMatrix` is totally nonsingular over `ZMod 7`. -/
theorem isTotallyNonsingular_zmodSevenParityMatrix :
    PaperLib.Matrix.IsTotallyNonsingular zmodSevenParityMatrix := by
  rw [PaperLib.Matrix.isTotallyNonsingular_iff]
  intro m f g
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have : m = 0 := by omega
    subst this; simp
  · rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, zmodSevenParityMatrix_apply]
    generalize (f 0 : Fin 2) = x0; generalize (g 0 : Fin 4) = y0
    fin_cases x0 <;> fin_cases y0 <;> decide
  · by_cases hm2 : m = 2
    · subst hm2
      have hne_f : f 0 ≠ f 1 := f.injective.ne (by decide)
      have hne_g : g 0 ≠ g 1 := g.injective.ne (by decide)
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, zmodSevenParityMatrix_apply]
      generalize (f 0 : Fin 2) = x0 at *; generalize (f 1 : Fin 2) = x1 at *
      generalize (g 0 : Fin 4) = y0 at *; generalize (g 1 : Fin 4) = y1 at *
      fin_cases x0 <;> fin_cases x1 <;> fin_cases y0 <;> fin_cases y1 <;>
        (try exact absurd rfl hne_f) <;> (try exact absurd rfl hne_g) <;> decide
    · have hlt : 2 < m := by omega
      exfalso
      have hle := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega

/-- Explicit `2 × 6` systematic MDS generator matrix `M` over `ZMod 7` (`k = 2, n = 4`). -/
def zmodSevenSysMDSMatrix : Matrix (Fin 2) (Fin (2 + 4)) (ZMod 7) :=
  PaperLib.Matrix.systematicParityCheck zmodSevenParityMatrix

/-- Definitional unfolding of `zmodSevenSysMDSMatrix`. -/
lemma zmodSevenSysMDSMatrix_def :
    zmodSevenSysMDSMatrix = PaperLib.Matrix.systematicParityCheck zmodSevenParityMatrix := rfl

/-- `zmodSevenSysMDSMatrix` is a systematic MDS matrix over `ZMod 7`. -/
theorem isSystematicMDSMatrix_zmodSevenSysMDSMatrix :
    IsSystematicMDSMatrix zmodSevenSysMDSMatrix :=
  isSystematicMDSMatrix_systematicParityCheck isTotallyNonsingular_zmodSevenParityMatrix

/-- The `6 × 8` hypergraph incidence matrix `A` from Example 1 (`\label{ex:matching}`, L322). -/
def exampleOneIncidenceMatrix : Matrix (Fin 6) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    if (![![1, 1, 1, 0, 0, 0, 0, 0],
          ![1, 0, 0, 0, 0, 0, 0, 0],
          ![0, 1, 0, 1, 1, 1, 0, 0],
          ![0, 0, 1, 1, 1, 0, 1, 0],
          ![0, 0, 0, 0, 0, 1, 1, 1],
          ![0, 0, 0, 0, 0, 0, 0, 1]] : Fin 6 → Fin 8 → ℕ) r c = 1 then 1 else 0

/-- The `8 × 2` edge-label matrix `S` from Example 1 (`\label{ex:matching}`, L376). -/
def exampleOneLabelMatrix : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun c j ↦
    if (![![1, 0, 0, 1, 0, 1, 1, 0],
          ![0, 1, 1, 0, 1, 0, 0, 1]] : Fin 2 → Fin 8 → ℕ) j c = 1 then 1 else 0

/-- Entry evaluation of `exampleOneIncidenceMatrix`. -/
@[simp, grind =]
lemma exampleOneIncidenceMatrix_apply (r : Fin 6) (c : Fin 8) :
    exampleOneIncidenceMatrix r c =
      if (![![1, 1, 1, 0, 0, 0, 0, 0],
            ![1, 0, 0, 0, 0, 0, 0, 0],
            ![0, 1, 0, 1, 1, 1, 0, 0],
            ![0, 0, 1, 1, 1, 0, 1, 0],
            ![0, 0, 0, 0, 0, 1, 1, 1],
            ![0, 0, 0, 0, 0, 0, 0, 1]] : Fin 6 → Fin 8 → ℕ) r c = 1 then 1 else 0 := rfl

/-- Entry evaluation of `exampleOneLabelMatrix`. -/
@[simp, grind =]
lemma exampleOneLabelMatrix_apply (c : Fin 8) (j : Fin 2) :
    exampleOneLabelMatrix c j =
      if (![![1, 0, 0, 1, 0, 1, 1, 0],
            ![0, 1, 1, 0, 1, 0, 0, 1]] : Fin 2 → Fin 8 → ℕ) j c = 1 then 1 else 0 := rfl

private noncomputable def exOneEdge (j : Fin 2) (R : Finset (Fin 4))
    (h : TauCeti.IsMinimalRecoverySet (mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)) j R) :
    TauCeti.RecoveryEdge (mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)) :=
  ⟨(j, R), h⟩

/-- **Example 1 (`\label{ex:matching}`, L318–347)**: the two fractional matchings
`w₁ = [1, 0, 0, 0.5, 0, 0, 0, 0.75]` and `w₂ = [0.5, 0, 0.5, 0.5, 0, 0.5, 0, 0.25]` in
`Γ_2(4, 2)` over `ZMod 7` satisfy the matrix LP constraints (`A *ᵥ w ≤ 1`, `Sᵀ *ᵥ w = (1.5, 0.75)`)
and induce two distinct valid fractional matchings in `auxRecoveryHypergraph` achieving
`![3 / 2, 3 / 4] ∈ serviceRateRegion (G_2(4, 2)) (fun _ ↦ 1)`. -/
theorem exampleOne_fracMatchings :
    let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
    let Haux := auxRecoveryHypergraph G 2 (le_refl 2) (by decide)
    let wVec₁ : Fin 8 → ℝ := ![1, 0, 0, 1 / 2, 0, 0, 0, 3 / 4]
    let wVec₂ : Fin 8 → ℝ := ![1 / 2, 0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 4]
    ((∀ l : Fin 6, (exampleOneIncidenceMatrix *ᵥ wVec₁) l ≤ 1) ∧
      exampleOneLabelMatrixᵀ *ᵥ wVec₁ = ![3 / 2, 3 / 4] ∧
      (∀ l : Fin 6, (exampleOneIncidenceMatrix *ᵥ wVec₂) l ≤ 1) ∧
      exampleOneLabelMatrixᵀ *ᵥ wVec₂ = ![3 / 2, 3 / 4]) ∧
    ∃ w₁ w₂ : TauCeti.RecoveryEdge G → ℝ,
      w₁ ≠ w₂ ∧ Haux.IsFracMatching w₁ ∧ Haux.IsFracMatching w₂ ∧
        TauCeti.serviceRateVec G w₁ = ![3 / 2, 3 / 4] ∧
        TauCeti.serviceRateVec G w₂ = ![3 / 2, 3 / 4] ∧
        (![3 / 2, 3 / 4] : Fin 2 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) := by
  classical
  dsimp only
  have hM := isSystematicMDSMatrix_zmodSevenSysMDSMatrix
  let G := mdsInterpMatrix zmodSevenSysMDSMatrix 2 (le_refl 2)
  let Haux := auxRecoveryHypergraph G 2 (le_refl 2) (by decide)
  have hm00 : TauCeti.IsMinimalRecoverySet G 0 {0} :=
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inl ⟨by decide, rfl⟩)
  have hm11 : TauCeti.IsMinimalRecoverySet G 1 {1} :=
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inl ⟨by decide, rfl⟩)
  have hm023 : TauCeti.IsMinimalRecoverySet G 0 {2, 3} :=
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inr ⟨by decide, by decide⟩)
  have hm103 : TauCeti.IsMinimalRecoverySet G 1 {0, 3} :=
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inr ⟨by decide, by decide⟩)
  have hm012 : TauCeti.IsMinimalRecoverySet G 0 {1, 2} :=
    (isMinimalRecoverySet_mdsInterpMatrix_iff hM (le_refl 2) (by decide)).mpr
      (Or.inr ⟨by decide, by decide⟩)
  let e0 : TauCeti.RecoveryEdge G := exOneEdge 0 {0} hm00
  let e2 : TauCeti.RecoveryEdge G := exOneEdge 1 {0, 3} hm103
  let e3 : TauCeti.RecoveryEdge G := exOneEdge 0 {2, 3} hm023
  let e5 : TauCeti.RecoveryEdge G := exOneEdge 0 {1, 2} hm012
  let e7 : TauCeti.RecoveryEdge G := exOneEdge 1 {1} hm11
  let w₁ : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    (if e = e0 then 1 else 0) + (if e = e3 then 1 / 2 else 0) + (if e = e7 then 3 / 4 else 0)
  let w₂ : TauCeti.RecoveryEdge G → ℝ := fun e ↦
    (if e = e0 then 1 / 2 else 0) + (if e = e2 then 1 / 2 else 0) +
      (if e = e3 then 1 / 2 else 0) + (if e = e5 then 1 / 2 else 0) +
      (if e = e7 then 1 / 4 else 0)
  have hne_0_3 : e0 ≠ e3 := fun h ↦ by
    have := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
    simp [e0, e3, exOneEdge] at this
  have hne_0_7 : e0 ≠ e7 := fun h ↦ by
    have := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.1) h
    simp [e0, e7, exOneEdge] at this
  have hw_ne : w₁ ≠ w₂ := fun h ↦ by
    have h0 := congrFun h e0
    simp [w₁, w₂, hne_0_3, hne_0_7, show e0 ≠ e2 from fun h ↦ by
      have := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.1) h
      simp [e0, e2, exOneEdge] at this, show e0 ≠ e5 from fun h ↦ by
      have := congrArg (fun e : TauCeti.RecoveryEdge G ↦ e.1.2.card) h
      simp [e0, e5, exOneEdge] at this] at h0
  have hterm : ∀ (P : TauCeti.RecoveryEdge G → Prop) [DecidablePred P]
      (a : TauCeti.RecoveryEdge G) (r : ℝ),
      ∑ e ∈ (TauCeti.recoveryHypergraph G).edges.filter P, (if e = a then r else 0) =
        if P a then r else 0 := fun P _ a r ↦ by
    rw [Finset.sum_ite_eq']
    by_cases hPa : P a
    · simp [hPa]
    · simp [hPa]
  have hinc_e : ∀ (l : Fin 4) (e : TauCeti.RecoveryEdge G),
      e ∈ (TauCeti.recoveryHypergraph G).incEdges l ↔ l ∈ e.1.2 := fun l e ↦ by
    simp
  have hfilt_eq : ∀ P : TauCeti.RecoveryEdge G → Prop,
      @Finset.filter (TauCeti.RecoveryEdge G) P (Classical.decPred _)
        (TauCeti.recoveryHypergraph G).edges = (TauCeti.recoveryHypergraph G).edges.filter P := by
    intro P; congr!
  have hw₁_H : (TauCeti.recoveryHypergraph G).IsFracMatching w₁ := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by
        dsimp only [w₁]
        repeat' first | apply add_nonneg | split_ifs | norm_num,
      fun l _ ↦ ?_⟩
    have heq : (TauCeti.recoveryHypergraph G).incEdges l =
        (TauCeti.recoveryHypergraph G).edges.filter (fun e ↦ l ∈ e.1.2) := by
      ext e; rw [hinc_e, Finset.mem_filter]; exact ⟨fun h ↦ ⟨by simp, h⟩, fun h ↦ h.2⟩
    rw [heq]
    simp only [w₁, Finset.sum_add_distrib, hterm]
    fin_cases l <;> simp [e0, e3, e7, exOneEdge] <;> norm_num
  have hw₂_H : (TauCeti.recoveryHypergraph G).IsFracMatching w₂ := by
    rw [MultiHypergraph.isFracMatching_iff]
    refine ⟨fun e _ ↦ by
        dsimp only [w₂]
        repeat' first | apply add_nonneg | split_ifs | norm_num,
      fun l _ ↦ ?_⟩
    have heq : (TauCeti.recoveryHypergraph G).incEdges l =
        (TauCeti.recoveryHypergraph G).edges.filter (fun e ↦ l ∈ e.1.2) := by
      ext e; rw [hinc_e, Finset.mem_filter]; exact ⟨fun h ↦ ⟨by simp, h⟩, fun h ↦ h.2⟩
    rw [heq]
    simp only [w₂, Finset.sum_add_distrib, hterm]
    fin_cases l <;> simp [e0, e2, e3, e5, e7, exOneEdge] <;> norm_num
  have hsr₁ : TauCeti.serviceRateVec G w₁ = ![3 / 2, 3 / 4] := by
    ext j
    rw [TauCeti.serviceRateVec_apply, hfilt_eq]
    simp only [w₁, Finset.sum_add_distrib, hterm]
    (fin_cases j <;> simp [e0, e3, e7, exOneEdge]); norm_num
  have hsr₂ : TauCeti.serviceRateVec G w₂ = ![3 / 2, 3 / 4] := by
    ext j
    rw [TauCeti.serviceRateVec_apply, hfilt_eq]
    simp only [w₂, Finset.sum_add_distrib, hterm]
    fin_cases j <;> simp [e0, e2, e3, e5, e7, exOneEdge] <;> norm_num
  have hmat : (∀ l : Fin 6, (exampleOneIncidenceMatrix *ᵥ
        (![1, 0, 0, 1 / 2, 0, 0, 0, 3 / 4] : Fin 8 → ℝ)) l ≤ 1) ∧
      exampleOneLabelMatrixᵀ *ᵥ (![1, 0, 0, 1 / 2, 0, 0, 0, 3 / 4] : Fin 8 → ℝ) =
        ![3 / 2, 3 / 4] ∧
      (∀ l : Fin 6, (exampleOneIncidenceMatrix *ᵥ
        (![1 / 2, 0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 4] : Fin 8 → ℝ)) l ≤ 1) ∧
      exampleOneLabelMatrixᵀ *ᵥ (![1 / 2, 0, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 4] : Fin 8 → ℝ) =
        ![3 / 2, 3 / 4] := by
    refine ⟨fun l ↦ ?_, ?_, fun l ↦ ?_, ?_⟩
    · fin_cases l <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleOneIncidenceMatrix_apply]
    · ext j; fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleOneLabelMatrix_apply]
    · fin_cases l <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleOneIncidenceMatrix_apply]
    · ext j; fin_cases j <;>
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, exampleOneLabelMatrix_apply]
  have hw₁_aux := (auxRecoveryHypergraph_isFracMatching_iff hM (by decide) (le_refl 2)
    (by decide) w₁).mpr hw₁_H
  have hw₂_aux := (auxRecoveryHypergraph_isFracMatching_iff hM (by decide) (le_refl 2)
    (by decide) w₂).mpr hw₂_H
  have hmem : (![3 / 2, 3 / 4] : Fin 2 → ℝ) ∈ TauCeti.serviceRateRegion G (fun _ ↦ 1) :=
    TauCeti.mem_serviceRateRegion_one_iff_exists_isFracMatching.mpr ⟨w₁, hw₁_H, hsr₁⟩
  exact ⟨hmat, w₁, w₂, hw_ne, hw₁_aux, hw₂_aux, hsr₁, hsr₂, hmem⟩

end ExampleOne

end Papers.arxiv_2504_17244
