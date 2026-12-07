module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Data.Finset.Sort

/-!
# PMISR Independent Sets and Diagonal Dominance Cleanup (DDC)

Formalization of the two-pass algebraic coarse/fine (CF) splitting algorithm PMISR DDC
(Parallel Modified Independent Set for Reduction multigrids and Diagonal Dominance Cleanup)
for linear systems `A *ᵥ x = b` over `ℝ`:

1. **Strong connection graph $S + S^T$ and PMISR**: rowwise off-diagonal maxima
   `rowMaxOffDiag`, strong connection relation `strongAdj`, binary strong-connection matrix
   `strongConnMatrix`, symmetrized strong-connection graph `symStrongGraph`, and PMISR
   independent sets `IsPMISRIndependent`. Proves strict off-diagonal bounds on `A_ff`,
   exact diagonality and invertibility of `A_ff` at strong threshold `0`, maximal independent
   set extension, and a Luby-style priority iteration `lubyIterate` that produces an
   independent set at every step and terminates in a maximal independent set under injective
   priorities.
2. **Diagonal Dominance Cleanup (DDC)**: fine-block off-diagonal sums `fineOffDiagSum`,
   dominance margins `fineRowDomMargin`, guarded ratios `fineDiagDomRatio`, bounded normalized
   ratios `fineNormalizedDiagDom`, exact equivalence with `Matrix.IsStrictlyRowDiagDominant`
   on the fine submatrix `fineSubmatrix A F`, monotonicity when converting F-points to
   C-points, idempotence and `IsUnit` guarantees for threshold cleanup `ddcCleanupPass`,
   least-dominant selection `ddcFractionPass` / `ddcCleanupStep`, and `1000`-bin histogram
   DDC selection `ddcHistogramPass` (`ddcDefaultBins = 1000`).
3. **Non-vacuity and separation witnesses on `Fin 4` and `Fin 100`**: an explicit asymmetric
   `4 × 4` matrix where `{0, 1, 2}` is a maximal PMISR independent set at threshold `1 / 2` whose
   fine block fails row diagonal dominance, while one DDC pass drops `0` to `C` and yields a
   strictly row diagonally dominant, invertible fine submatrix; a threshold-`0` upwind
   tridiagonal witness yielding diagonal `A_ff`; and a `Fin 100` 1% (`1000`-bin) histogram
   DDC witness `witness_ddcHistogramPass_1000`.

## Main declarations

- `rowMaxOffDiag`, `strongAdj`, `strongConnMatrix`, `symStrongGraph`, `IsPMISRIndependent`,
  `fineSubmatrix`.
- `norm_lt_or_eq_zero_of_isPMISRIndependent`, `isDiag_fineSubmatrix_of_isPMISRIndependent_zero`,
  `exists_maximal_isPMISRIndependent`, `lubyStep`, `lubyIterate`,
  `lubyIterate_isIndepSet`, `lubyIterate_maximal_isIndepSet`.
- `fineOffDiagSum`, `fineRowDomMargin`, `fineDiagDomRatio`, `fineNormalizedDiagDom`,
  `isStrictlyRowDiagDominant_fineSubmatrix_iff`, `ddcCleanupPass`,
  `isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass`,
  `isUnit_fineSubmatrix_ddcCleanupPass`, `ddcFractionPass`, `ddcCleanupStep`,
  `ddcCleanupStep_iterate_isUnit`, `ddcDefaultBins`, `ddcHistogramBin`, `ddcHistogramCounts`,
  `ddcHistogramCumCount`, `ddcHistogramBoundaryCount`, `ddcHistogramClosestBoundary`,
  `ddcHistogramDrop`, `ddcHistogramPass`, `ddcHistogramPass_uniform_worstCase`,
  `ddcHistogramPass_exact_of_separated`.
- `witness_pmisr_not_diagDom_ddc_isUnit`, `witness_threshold_zero_isDiag`,
  `witness_ddcHistogramPass_1000`.

## Source correspondence

- `paper.tex`, Section `sec:reduction` (threshold `0`
  special case) and Section `sec:cf_splitting` (PMISR independent set in $S + S^T$, Luby
  iterations, DDC passes, and 1000-bin histogram ratio binning under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2508_17517

open scoped Matrix NNReal

/-! ### 1. Strong connections and the symmetrized graph $S + S^T$ -/

section StrongGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum `‖A i j‖` over off-diagonal indices `j ≠ i` in row `i` (returning `0` when
`Finset.univ.erase i = ∅`). -/
noncomputable def rowMaxOffDiag (A : Matrix V V ℝ) (i : V) : ℝ :=
  (((Finset.univ.erase i).sup fun j ↦ ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Definitional formula for `rowMaxOffDiag`. -/
theorem rowMaxOffDiag_def (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i = (((Finset.univ.erase i).sup fun j ↦ ‖A i j‖₊ : ℝ≥0) : ℝ) := by rfl

/-- `rowMaxOffDiag A i` is always nonnegative. -/
theorem rowMaxOffDiag_nonneg (A : Matrix V V ℝ) (i : V) : 0 ≤ rowMaxOffDiag A i :=
  NNReal.coe_nonneg _

/-- Every off-diagonal entry norm `‖A i j‖` (`i ≠ j`) is bounded above by `rowMaxOffDiag A i`. -/
theorem norm_le_rowMaxOffDiag (A : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    ‖A i j‖ ≤ rowMaxOffDiag A i := by
  rw [rowMaxOffDiag_def]
  exact_mod_cast Finset.le_sup (f := fun k ↦ ‖A i k‖₊)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- For `0 ≤ r`, `rowMaxOffDiag A i ≤ r` iff every off-diagonal entry norm in row `i` is `≤ r`. -/
theorem rowMaxOffDiag_le_iff (A : Matrix V V ℝ) (i : V) {r : ℝ} (hr : 0 ≤ r) :
    rowMaxOffDiag A i ≤ r ↔ ∀ j, i ≠ j → ‖A i j‖ ≤ r := by
  let r0 : ℝ≥0 := ⟨r, hr⟩
  have hcoe : (r0 : ℝ) = r := rfl
  rw [rowMaxOffDiag_def, ← hcoe, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h j hij ↦ h j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    fun h j hj ↦ h j (Finset.mem_erase.mp hj).1.symm⟩

/-- `rowMaxOffDiag A i = 0` iff every off-diagonal entry in row `i` is `0`. -/
theorem rowMaxOffDiag_eq_zero_iff (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i = 0 ↔ ∀ j, i ≠ j → A i j = 0 := by
  rw [le_antisymm_iff, and_iff_left (rowMaxOffDiag_nonneg A i), rowMaxOffDiag_le_iff A i le_rfl]
  simp only [norm_le_zero_iff]

/-- The row off-diagonal maximum is bounded by the row off-diagonal `ℓ₁` sum. -/
theorem rowMaxOffDiag_le_offDiagRowSum (A : Matrix V V ℝ) (i : V) :
    rowMaxOffDiag A i ≤ A.offDiagRowSum i :=
  (rowMaxOffDiag_le_iff A i (A.offDiagRowSum_nonneg i)).mpr fun j hij ↦ by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (A i k))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)

/-- Directed strong-connection relation `S_{ij}` at threshold `θ`: `i ≠ j`, `0 < ‖A i j‖`, and
`θ * rowMaxOffDiag A i ≤ ‖A i j‖`. Requiring `0 < ‖A i j‖` ensures zero entries are never
marked strong (even at `θ = 0` or on all-zero rows). -/
def strongAdj (A : Matrix V V ℝ) (θ : ℝ) (i j : V) : Prop :=
  i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖

/-- Definitional formula for `strongAdj`. -/
theorem strongAdj_def (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    strongAdj A θ i j ↔ i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖ := Iff.rfl

/-- Simplification characterization of `strongAdj`. -/
@[simp, grind =] theorem strongAdj_iff {A : Matrix V V ℝ} {θ : ℝ} {i j : V} :
    strongAdj A θ i j ↔ i ≠ j ∧ 0 < ‖A i j‖ ∧ θ * rowMaxOffDiag A i ≤ ‖A i j‖ := Iff.rfl

/-- At threshold `θ = 0`, `strongAdj A 0` coincides with off-diagonal nonzero adjacency
`A.OffDiagAdj`. -/
theorem strongAdj_zero_iff (A : Matrix V V ℝ) (i j : V) :
    strongAdj A 0 i j ↔ A.OffDiagAdj i j := by simp [strongAdj_def, Matrix.offDiagAdj_iff]

/-- `strongAdj` is irreflexive. -/
theorem strongAdj_irrefl (A : Matrix V V ℝ) (θ : ℝ) (i : V) : ¬ strongAdj A θ i i := fun h ↦ h.1 rfl

/-- `strongAdj A θ` is antitone in the threshold `θ`. -/
theorem strongAdj_anti (A : Matrix V V ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {i j : V}
    (h : strongAdj A θ₂ i j) : strongAdj A θ₁ i j :=
  ⟨h.1, h.2.1, (mul_le_mul_of_nonneg_right hθ (rowMaxOffDiag_nonneg A i)).trans h.2.2⟩

/-- Binary adjacency matrix `S` of strong connections of `A` at threshold `θ`. -/
noncomputable def strongConnMatrix (A : Matrix V V ℝ) (θ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ by classical exact if strongAdj A θ i j then 1 else 0

/-- Definitional formula for `strongConnMatrix`. -/
theorem strongConnMatrix_def (A : Matrix V V ℝ) (θ : ℝ) :
    strongConnMatrix A θ =
      Matrix.of fun i j ↦ by classical exact if strongAdj A θ i j then 1 else 0 := by rfl

/-- Entrywise characterization of `strongConnMatrix`. -/
@[simp] theorem strongConnMatrix_apply (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    strongConnMatrix A θ i j = by classical exact if strongAdj A θ i j then 1 else 0 := by rfl

/-- Diagonal entries of `strongConnMatrix A θ` vanish. -/
theorem strongConnMatrix_diag (A : Matrix V V ℝ) (θ : ℝ) (i : V) :
    strongConnMatrix A θ i i = 0 := by classical simp [strongConnMatrix_apply]

/-- Symmetrized strong-connection graph corresponding to `S + Sᵀ`. -/
def symStrongGraph (A : Matrix V V ℝ) (θ : ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel (strongAdj A θ)

/-- Definitional formula for `symStrongGraph`. -/
theorem symStrongGraph_def (A : Matrix V V ℝ) (θ : ℝ) :
    symStrongGraph A θ = SimpleGraph.fromRel (strongAdj A θ) := by rfl

/-- Adjacency in `symStrongGraph A θ` holds iff `i ≠ j` and either `i` strongly depends on `j`
or `j` strongly depends on `i`. -/
@[simp, grind =] theorem symStrongGraph_adj (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    (symStrongGraph A θ).Adj i j ↔ i ≠ j ∧ (strongAdj A θ i j ∨ strongAdj A θ j i) :=
  Iff.rfl

/-- Adjacency in `symStrongGraph A θ` coincides with nonzero off-diagonal entries of the
symmetrized strong-connection matrix `S + Sᵀ`. -/
theorem symStrongGraph_adj_iff_add_transpose_ne_zero (A : Matrix V V ℝ) (θ : ℝ) (i j : V) :
    (symStrongGraph A θ).Adj i j ↔
      (strongConnMatrix A θ + (strongConnMatrix A θ)ᵀ) i j ≠ 0 := by
  classical
  rw [symStrongGraph_adj, Matrix.add_apply, Matrix.transpose_apply, strongConnMatrix_apply,
    strongConnMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ne_eq, not_false_eq_true, true_and]
    split_ifs
    · exact iff_of_true (Or.inl ‹_›) (by norm_num)
    · exact iff_of_true (Or.inl ‹_›) (by norm_num)
    · exact iff_of_true (Or.inr ‹_›) (by norm_num)
    · refine iff_of_false ?_ (by norm_num)
      rintro (h | h) <;> contradiction

/-- At threshold `0`, adjacency in `symStrongGraph A 0` coincides with `A.OffDiagAdj i j ∨
A.OffDiagAdj j i`. -/
theorem symStrongGraph_zero_adj (A : Matrix V V ℝ) (i j : V) :
    (symStrongGraph A 0).Adj i j ↔ A.OffDiagAdj i j ∨ A.OffDiagAdj j i := by
  rw [symStrongGraph_adj]
  simp only [strongAdj_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), h⟩⟩

/-- `symStrongGraph A θ` is antitone in the threshold `θ`. -/
theorem symStrongGraph_anti (A : Matrix V V ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    symStrongGraph A θ₂ ≤ symStrongGraph A θ₁ := fun _ _ h ↦
  ⟨h.1, h.2.imp (strongAdj_anti A hθ) (strongAdj_anti A hθ)⟩

end StrongGraph

/-! ### 2. PMISR independent sets, $A_{\mathrm{ff}}$ bounds, and Luby iteration -/

section FineSubmatrix

/-- The principal fine-point submatrix `A_ff` indexed by `↥F`. -/
def fineSubmatrix {V : Type*} (A : Matrix V V ℝ) (F : Finset V) : Matrix F F ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional formula for `fineSubmatrix`. -/
theorem fineSubmatrix_def {V : Type*} (A : Matrix V V ℝ) (F : Finset V) :
    fineSubmatrix A F = A.submatrix Subtype.val Subtype.val := by rfl

/-- Entrywise evaluation of `fineSubmatrix`. -/
@[simp, grind =] theorem fineSubmatrix_apply {V : Type*} (A : Matrix V V ℝ) (F : Finset V)
    (i j : F) : fineSubmatrix A F i j = A i.1 j.1 := by rfl

end FineSubmatrix

section MaximalIndep

/-- Every finite graph admits a maximal independent set extending a given independent finset
`F₀`. -/
theorem exists_maximal_isIndepSet_extending {V : Type*} [Finite V] (G : SimpleGraph V)
    {F₀ : Finset V} (hF₀ : G.IsIndepSet (F₀ : Set V)) :
    ∃ F : Finset V, F₀ ⊆ F ∧ Maximal G.IsIndepSet (F : Set V) := by
  classical
  have := Fintype.ofFinite V
  let cands : Finset (Finset V) :=
    Finset.univ.filter fun S ↦ F₀ ⊆ S ∧ G.IsIndepSet (S : Set V)
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image cands Finset.card
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hF₀⟩⟩
  obtain ⟨hsub, hF_ind⟩ := (Finset.mem_filter.mp hF_mem).2
  refine ⟨F, hsub, hF_ind, fun T hT hFT x hx ↦ ?_⟩
  by_contra hxF
  have hins : insert x F ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans (Finset.subset_insert x F), ?_⟩
    refine hT.mono ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset hx hFT
  have hcard := hF_max (insert x F) hins
  rw [Finset.card_insert_of_notMem hxF] at hcard
  omega

end MaximalIndep

section PMISR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `F : Finset V` of F-points is PMISR-independent at threshold `θ` when it forms an
independent set in `symStrongGraph A θ` (corresponding to `S + Sᵀ`). -/
def IsPMISRIndependent (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) : Prop :=
  (symStrongGraph A θ).IsIndepSet (F : Set V)

/-- Definitional formula for `IsPMISRIndependent`. -/
theorem isPMISRIndependent_def (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) :
    IsPMISRIndependent A θ F ↔ (symStrongGraph A θ).IsIndepSet (F : Set V) := Iff.rfl

/-- Elementwise characterization of `IsPMISRIndependent`. -/
@[simp, grind =] theorem isPMISRIndependent_iff (A : Matrix V V ℝ) (θ : ℝ) (F : Finset V) :
    IsPMISRIndependent A θ F ↔ ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ strongAdj A θ i j := by
  rw [isPMISRIndependent_def, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h i hi j hj hij hs ↦ h hi hj hij ⟨hij, Or.inl hs⟩, fun h i hi j hj hij hadj ↦ ?_⟩
  rcases hadj.2 with h1 | h2
  · exact h i hi j hj hij h1
  · exact h j hj i hi hij.symm h2

/-- Any subset of a PMISR-independent set is PMISR-independent. -/
theorem IsPMISRIndependent.subset {A : Matrix V V ℝ} {θ : ℝ} {F F' : Finset V}
    (hsub : F' ⊆ F) (hF : IsPMISRIndependent A θ F) : IsPMISRIndependent A θ F' :=
  fun _ hi _ hj ↦ hF (hsub hi) (hsub hj)

/-- Increasing the strong threshold preserves PMISR independence. -/
theorem IsPMISRIndependent.mono_threshold {A : Matrix V V ℝ} {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    {F : Finset V} (hF : IsPMISRIndependent A θ₁ F) : IsPMISRIndependent A θ₂ F :=
  fun _ hi _ hj hij hadj ↦ hF hi hj hij (symStrongGraph_anti A hθ hadj)

/-- Off-diagonal entries in a PMISR-independent block `A_ff` either vanish or lie strictly below
`θ * rowMaxOffDiag A i`. -/
theorem norm_lt_or_eq_zero_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) {i j : V} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j) :
    A i j = 0 ∨ ‖A i j‖ < θ * rowMaxOffDiag A i := by
  have hns : ¬ strongAdj A θ i j := (isPMISRIndependent_iff A θ F).mp hF i hi j hj hij
  rw [strongAdj_iff] at hns
  push Not at hns
  rcases eq_or_ne (A i j) 0 with h0 | hne
  · exact Or.inl h0
  · exact Or.inr (hns hij (norm_pos_iff.mpr hne))

/-- Every nonzero off-diagonal entry of `A_ff` in a PMISR-independent set is strictly bounded by
`θ * rowMaxOffDiag A i`. -/
theorem norm_lt_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) {i j : V} (hi : i ∈ F) (hj : j ∈ F) (hij : i ≠ j)
    (hne : A i j ≠ 0) : ‖A i j‖ < θ * rowMaxOffDiag A i :=
  (norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij).resolve_left hne

/-- When `0 < θ` and `0 < rowMaxOffDiag A i`, every off-diagonal entry `A i j` (`i, j ∈ F`)
satisfies `‖A i j‖ < θ * rowMaxOffDiag A i`. -/
theorem norm_lt_of_isPMISRIndependent_of_pos {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) (hθ : 0 < θ) {i j : V} (hi : i ∈ F) (hj : j ∈ F)
    (hij : i ≠ j) (hmax : 0 < rowMaxOffDiag A i) : ‖A i j‖ < θ * rowMaxOffDiag A i := by
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij with h0 | hlt
  · rw [h0, norm_zero]; exact mul_pos hθ hmax
  · exact hlt

/-- For `0 ≤ θ`, every off-diagonal entry in a PMISR-independent block `A_ff` satisfies
`‖A i j‖ ≤ θ * rowMaxOffDiag A i`. -/
theorem norm_le_of_isPMISRIndependent {A : Matrix V V ℝ} {θ : ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A θ F) (hθ : 0 ≤ θ) {i j : V} (hi : i ∈ F) (hj : j ∈ F)
    (hij : i ≠ j) : ‖A i j‖ ≤ θ * rowMaxOffDiag A i := by
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF hi hj hij with h0 | hlt
  · rw [h0, norm_zero]; exact mul_nonneg hθ (rowMaxOffDiag_nonneg A i)
  · exact hlt.le

/-- **Threshold-0 specialization**: when the strong threshold is `0`, any PMISR independent set
`F` produces a diagonal submatrix `A_ff`. -/
theorem isDiag_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A 0 F) : (fineSubmatrix A F).IsDiag := by
  intro i j hij
  have hij_val : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
  rcases norm_lt_or_eq_zero_of_isPMISRIndependent hF i.2 j.2 hij_val with h0 | hlt
  · exact h0
  · rw [zero_mul] at hlt; exact absurd hlt (norm_nonneg _).not_gt

/-- When the strong threshold is `0` and diagonal entries on `F` are nonzero, `A_ff` is strictly
row diagonally dominant. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ}
    {F : Finset V} (hF : IsPMISRIndependent A 0 F) (hdiag : ∀ i ∈ F, A i i ≠ 0) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant := by
  have hD : (fineSubmatrix A F).IsDiag := isDiag_fineSubmatrix_of_isPMISRIndependent_zero hF
  intro i
  have hsum : (fineSubmatrix A F).offDiagRowSum i = 0 := by
    rw [Matrix.offDiagRowSum_def]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [hD (Finset.mem_erase.mp hj).1.symm, norm_zero]
  rw [hsum, fineSubmatrix_apply]
  exact norm_pos_iff.mpr (hdiag i.1 i.2)

/-- When the strong threshold is `0` and diagonal entries on `F` are nonzero, `A_ff` is
invertible (`IsUnit`). -/
theorem isUnit_fineSubmatrix_of_isPMISRIndependent_zero {A : Matrix V V ℝ} {F : Finset V}
    (hF : IsPMISRIndependent A 0 F) (hdiag : ∀ i ∈ F, A i i ≠ 0) :
    IsUnit (fineSubmatrix A F) :=
  (isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero hF hdiag).isUnit

/-- Every matrix `A` and strong threshold `θ` admits a maximal PMISR independent set. -/
theorem exists_maximal_isPMISRIndependent (A : Matrix V V ℝ) (θ : ℝ) :
    ∃ F : Finset V, Maximal (symStrongGraph A θ).IsIndepSet (F : Set V) := by
  obtain ⟨F, -, hmax⟩ := exists_maximal_isIndepSet_extending (symStrongGraph A θ) (F₀ := ∅)
    (by simp [SimpleGraph.IsIndepSet])
  exact ⟨F, hmax⟩

section Luby

variable {α : Type*} [LinearOrder α]

/-- One Luby-style local-maximum selection on active vertices `U` under priority `w`: a vertex
`v ∈ U` is selected if it strictly dominates every active neighbor `u ∈ U`. -/
def lubyWinners (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) : Finset V :=
  U.filter fun v ↦ ∀ u ∈ U, G.Adj v u → w u < w v

/-- Definitional formula for `lubyWinners`. -/
theorem lubyWinners_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyWinners G w U = U.filter fun v ↦ ∀ u ∈ U, G.Adj v u → w u < w v := by rfl

/-- Membership characterization for `lubyWinners`. -/
@[simp, grind =] theorem mem_lubyWinners_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → α) (U : Finset V) (v : V) :
    v ∈ lubyWinners G w U ↔ v ∈ U ∧ ∀ u ∈ U, G.Adj v u → w u < w v :=
  Finset.mem_filter

/-- Selected Luby winners belong to the active set `U`. -/
theorem lubyWinners_subset (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyWinners G w U ⊆ U := Finset.filter_subset _ U

/-- The Luby local-maximum winners in `U` always form an independent set in `G`. -/
theorem isIndepSet_lubyWinners (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    G.IsIndepSet (lubyWinners G w U : Set V) := by
  intro v hv u hu _ hadj
  obtain ⟨hvU, hvmax⟩ := (mem_lubyWinners_iff G w U v).mp (Finset.mem_coe.mp hv)
  obtain ⟨huU, humax⟩ := (mem_lubyWinners_iff G w U u).mp (Finset.mem_coe.mp hu)
  exact lt_asymm (hvmax u huU hadj) (humax v hvU hadj.symm)

/-- When `w` is injective on a nonempty active set `U`, at least one vertex enters `lubyWinners`. -/
theorem exists_mem_lubyWinners_of_injOn (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    {U : Finset V} (hU : U.Nonempty) (hw : Set.InjOn w U) :
    (lubyWinners G w U).Nonempty := by
  obtain ⟨v₀, hv₀, hv₀_max⟩ := Finset.exists_max_image U w hU
  refine ⟨v₀, (mem_lubyWinners_iff G w U v₀).mpr ⟨hv₀, fun u hu hadj ↦ ?_⟩⟩
  refine lt_of_le_of_ne (hv₀_max u hu) fun heq ↦ hadj.ne (hw hu hv₀ heq).symm

/-- Remaining active vertices after removing `lubyWinners G w U` and their neighbors from `U`. -/
def lubyNextActive (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) : Finset V :=
  U.filter fun u ↦ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u

/-- Definitional formula for `lubyNextActive`. -/
theorem lubyNextActive_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyNextActive G w U =
      U.filter fun u ↦ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u := by rfl

/-- Membership characterization for `lubyNextActive`. -/
@[simp, grind =] theorem mem_lubyNextActive_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → α) (U : Finset V) (u : V) :
    u ∈ lubyNextActive G w U ↔
      u ∈ U ∧ u ∉ lubyWinners G w U ∧ ∀ v ∈ lubyWinners G w U, ¬ G.Adj v u :=
  Finset.mem_filter

/-- The remaining active set `lubyNextActive` is a subset of `U`. -/
theorem lubyNextActive_subset (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (U : Finset V) :
    lubyNextActive G w U ⊆ U := Finset.filter_subset _ U

/-- One parallel Luby-type PMIS/PMISR step advancing `(F, U)` to `(F ∪ W, U')`. -/
def lubyStep (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (p : Finset V × Finset V) :
    Finset V × Finset V :=
  (p.1 ∪ lubyWinners G w p.2, lubyNextActive G w p.2)

/-- `n`-step Luby iteration starting from `(∅, Finset.univ)` (allowing fixed `n_loops^max` or
full termination). -/
def lubyIterate (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    ℕ → Finset V × Finset V
  | 0 => (∅, Finset.univ)
  | n + 1 => lubyStep G w (lubyIterate G w n)

private lemma lubyIterate_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    ∀ n : ℕ, let p := lubyIterate G w n
      G.IsIndepSet (p.1 : Set V) ∧ Disjoint p.1 p.2 ∧
        (∀ f ∈ p.1, ∀ u ∈ p.2, ¬ G.Adj f u) ∧ (∀ v : V, v ∉ p.1 → v ∉ p.2 → ∃ f ∈ p.1, G.Adj f v)
  | 0 => ⟨by simp [lubyIterate, SimpleGraph.IsIndepSet], Finset.disjoint_empty_left _,
      fun _ hf ↦ (Finset.notMem_empty _ hf).elim, fun v _ hvU ↦ (hvU (Finset.mem_univ v)).elim⟩
  | n + 1 => by
    obtain ⟨hInd, hDisj, hNoEdge, hDom⟩ := lubyIterate_invariant G w n
    set F := (lubyIterate G w n).1; set U := (lubyIterate G w n).2
    set W := lubyWinners G w U; set U' := lubyNextActive G w U
    refine ⟨fun a ha b hb hab hadj ↦ ?_, Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haF | haW <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbF | hbW
      · exact hInd haF hbF hab hadj
      · exact hNoEdge a haF b (lubyWinners_subset G w U hbW) hadj
      · exact hNoEdge b hbF a (lubyWinners_subset G w U haW) hadj.symm
      · exact isIndepSet_lubyWinners G w U haW hbW hab hadj
    · exact hDisj.mono_right (lubyNextActive_subset G w U)
    · exact Finset.disjoint_left.mpr fun x hxW hxU' ↦
        ((mem_lubyNextActive_iff G w U x).mp hxU').2.1 hxW
    · intro f hf u hu hadj
      have hu_mem := (mem_lubyNextActive_iff G w U u).mp hu
      exact (Finset.mem_union.mp hf).elim (fun h ↦ hNoEdge f h u hu_mem.1 hadj)
        (fun h ↦ hu_mem.2.2 f h hadj)
    · intro v hvFW hvU'
      have hvF : v ∉ F := fun h ↦ hvFW (Finset.mem_union_left W h)
      have hvW : v ∉ W := fun h ↦ hvFW (Finset.mem_union_right F h)
      by_cases hvU : v ∈ U
      · have hnot : ¬ (v ∉ W ∧ ∀ f ∈ W, ¬ G.Adj f v) :=
          fun hc ↦ hvU' ((mem_lubyNextActive_iff G w U v).mpr ⟨hvU, hc⟩)
        push Not at hnot; obtain ⟨f, hfW, hadj⟩ := hnot hvW
        exact ⟨f, Finset.mem_union_right F hfW, hadj⟩
      · obtain ⟨f, hfF, hadj⟩ := hDom v hvF hvU; exact ⟨f, Finset.mem_union_left W hfF, hadj⟩

/-- Every step of `lubyIterate G w n` produces a valid independent set in `G`. -/
theorem lubyIterate_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) (n : ℕ) :
    G.IsIndepSet ((lubyIterate G w n).1 : Set V) :=
  (lubyIterate_invariant G w n).1

/-- The selected set `(lubyIterate G w n).1` grows monotonically with `n`. -/
theorem lubyIterate_fst_mono (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → α) :
    Monotone fun n ↦ (lubyIterate G w n).1 :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

/-- When `w` is injective and active vertices remain, one Luby step strictly reduces `U.card`. -/
theorem lubyIterate_card_snd_lt (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hU : (lubyIterate G w n).2.Nonempty) :
    (lubyIterate G w (n + 1)).2.card < (lubyIterate G w n).2.card := by
  obtain ⟨v₀, hv₀⟩ := exists_mem_lubyWinners_of_injOn G hU hw.injOn
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨lubyNextActive_subset G w _, fun heq ↦ ?_⟩)
  have hv₀_mem : v₀ ∈ (lubyIterate G w (n + 1)).2 := heq ▸ lubyWinners_subset G w _ hv₀
  exact ((mem_lubyNextActive_iff G w _ v₀).mp hv₀_mem).2.1 hv₀

/-- Under injective priorities `w`, all vertices are resolved after `Fintype.card V` steps. -/
theorem lubyIterate_snd_empty_of_le (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card V ≤ n) :
    (lubyIterate G w n).2 = ∅ := by
  have hle : ∀ k : ℕ, (lubyIterate G w k).2.card ≤ Fintype.card V - k := fun k ↦ by
    induction k with
    | zero => simp [lubyIterate]
    | succ k ih =>
      by_cases hE : (lubyIterate G w k).2 = ∅
      · simp [lubyIterate, lubyStep, lubyNextActive, hE]
      · have hlt := lubyIterate_card_snd_lt G hw (Finset.nonempty_iff_ne_empty.mpr hE); omega
  exact Finset.card_eq_zero.mp (Nat.le_zero.mp ((hle n).trans (Nat.sub_eq_zero_of_le hn).le))

/-- Under injective priorities `w`, `lubyIterate G w n` produces a maximal independent set once
`Fintype.card V ≤ n`. -/
theorem lubyIterate_maximal_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → α}
    (hw : Function.Injective w) {n : ℕ} (hn : Fintype.card V ≤ n) :
    Maximal G.IsIndepSet ((lubyIterate G w n).1 : Set V) := by
  obtain ⟨hInd, -, -, hDom⟩ := lubyIterate_invariant G w n
  have hE : (lubyIterate G w n).2 = ∅ := lubyIterate_snd_empty_of_le G hw hn
  refine ⟨hInd, fun T hT hFT x hx ↦ ?_⟩
  by_contra hxF
  obtain ⟨f, hfF, hadj⟩ := hDom x hxF (by rw [hE]; exact Finset.notMem_empty x)
  exact hT (hFT hfF) hx hadj.ne hadj

/-- Every `n`-step Luby iteration on `symStrongGraph A θ` gives a PMISR-independent set. -/
theorem isPMISRIndependent_lubyIterate (A : Matrix V V ℝ) (θ : ℝ)
    [DecidableRel (symStrongGraph A θ).Adj] (w : V → α) (n : ℕ) :
    IsPMISRIndependent A θ (lubyIterate (symStrongGraph A θ) w n).1 :=
  lubyIterate_isIndepSet (symStrongGraph A θ) w n

/-- With injective priorities `w` and `Fintype.card V ≤ n`, `lubyIterate` on `symStrongGraph A θ`
terminates in a maximal PMISR independent set. -/
theorem maximal_isPMISRIndependent_lubyIterate (A : Matrix V V ℝ) (θ : ℝ)
    [DecidableRel (symStrongGraph A θ).Adj] {w : V → α} (hw : Function.Injective w)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    Maximal (symStrongGraph A θ).IsIndepSet
      ((lubyIterate (symStrongGraph A θ) w n).1 : Set V) :=
  lubyIterate_maximal_isIndepSet (symStrongGraph A θ) hw hn

end Luby

end PMISR

/-! ### 3. Diagonal Dominance Cleanup (DDC) and invertibility guarantees -/

section DDC

variable {V : Type*} [DecidableEq V]

/-- Off-diagonal `ℓ₁` norm sum within the fine block `F` for row `i`:
`∑ j ∈ F.erase i, ‖A i j‖`. -/
noncomputable def fineOffDiagSum (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ∑ j ∈ F.erase i, ‖A i j‖

/-- Definitional formula for `fineOffDiagSum`. -/
theorem fineOffDiagSum_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineOffDiagSum A F i = ∑ j ∈ F.erase i, ‖A i j‖ := by rfl

/-- `fineOffDiagSum A F i` is always nonnegative. -/
theorem fineOffDiagSum_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineOffDiagSum A F i :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- On the empty set, `fineOffDiagSum A ∅ i = 0`. -/
@[simp, grind =] theorem fineOffDiagSum_empty (A : Matrix V V ℝ) (i : V) :
    fineOffDiagSum A ∅ i = 0 := by
  simp [fineOffDiagSum_def]

/-- Converting F-points to C-points (`F' ⊆ F`) cannot increase `fineOffDiagSum`. -/
theorem fineOffDiagSum_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineOffDiagSum A F' i ≤ fineOffDiagSum A F i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub)
    fun _ _ _ ↦ norm_nonneg _

/-- `fineOffDiagSum A F i` is bounded above by the full-matrix `A.offDiagRowSum i`. -/
theorem fineOffDiagSum_le_offDiagRowSum [Fintype V] (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineOffDiagSum A F i ≤ A.offDiagRowSum i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i (Finset.subset_univ F))
    fun _ _ _ ↦ norm_nonneg _

/-- Diagonal-dominance margin of row `i` restricted to the fine block `F`:
`‖A i i‖ - fineOffDiagSum A F i`. -/
noncomputable def fineRowDomMargin (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ - fineOffDiagSum A F i

/-- Definitional formula for `fineRowDomMargin`. -/
theorem fineRowDomMargin_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineRowDomMargin A F i = ‖A i i‖ - fineOffDiagSum A F i := by rfl

/-- Converting F-points to C-points (`F' ⊆ F`) can only increase `fineRowDomMargin`. -/
theorem fineRowDomMargin_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A F' i :=
  sub_le_sub_left (fineOffDiagSum_mono A hsub i) _

/-- Exact identification between `fineOffDiagSum A F i` and `(fineSubmatrix A F).offDiagRowSum`. -/
theorem fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix (A : Matrix V V ℝ) (F : Finset V)
    {i : V} (hi : i ∈ F) :
    fineOffDiagSum A F i = (fineSubmatrix A F).offDiagRowSum ⟨i, hi⟩ := by
  rw [fineOffDiagSum_def, Matrix.offDiagRowSum_def]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, Finset.mem_of_mem_erase hj⟩)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_erase.mp hj).1 (congr_arg Subtype.val heq), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
    (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- Exact identification between `fineRowDomMargin A F i` and `(fineSubmatrix A F).rowDomMargin`. -/
theorem fineRowDomMargin_eq_rowDomMargin_fineSubmatrix (A : Matrix V V ℝ) (F : Finset V)
    {i : V} (hi : i ∈ F) :
    fineRowDomMargin A F i = (fineSubmatrix A F).rowDomMargin ⟨i, hi⟩ := by
  rw [fineRowDomMargin_def, Matrix.rowDomMargin_def,
    fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi, fineSubmatrix_apply]

/-- Weak row diagonal dominance of `A_ff` in terms of `fineOffDiagSum`. -/
theorem isRowDiagDominant_fineSubmatrix_iff (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsRowDiagDominant ↔ ∀ i ∈ F, fineOffDiagSum A F i ≤ ‖A i i‖ := by
  rw [Matrix.isRowDiagDominant_iff]
  refine ⟨fun h i hi ↦ by
      simpa [fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi] using h ⟨i, hi⟩,
    fun h i ↦ by rw [← fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F i.2, fineSubmatrix_apply]
                 exact h i.1 i.2⟩

/-- Weak row diagonal dominance of `A_ff` in terms of `fineRowDomMargin`. -/
theorem isRowDiagDominant_fineSubmatrix_iff_margin (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsRowDiagDominant ↔ ∀ i ∈ F, 0 ≤ fineRowDomMargin A F i := by
  simp only [isRowDiagDominant_fineSubmatrix_iff, fineRowDomMargin_def, sub_nonneg]

/-- Strict row diagonal dominance of `A_ff` in terms of `fineOffDiagSum`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_iff (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant ↔ ∀ i ∈ F, fineOffDiagSum A F i < ‖A i i‖ := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  refine ⟨fun h i hi ↦ by
      simpa [fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F hi] using h ⟨i, hi⟩,
    fun h i ↦ by rw [← fineOffDiagSum_eq_offDiagRowSum_fineSubmatrix A F i.2, fineSubmatrix_apply]
                 exact h i.1 i.2⟩

/-- Strict row diagonal dominance of `A_ff` in terms of `fineRowDomMargin`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_iff_margin (A : Matrix V V ℝ) (F : Finset V) :
    (fineSubmatrix A F).IsStrictlyRowDiagDominant ↔ ∀ i ∈ F, 0 < fineRowDomMargin A F i := by
  simp only [isStrictlyRowDiagDominant_fineSubmatrix_iff, fineRowDomMargin_def, sub_pos]

/-- Strict row diagonal dominance of `A_ff` is inherited by every principal sub-block `F' ⊆ F`. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_mono {A : Matrix V V ℝ} {F' F : Finset V}
    (hsub : F' ⊆ F) (hF : (fineSubmatrix A F).IsStrictlyRowDiagDominant) :
    (fineSubmatrix A F').IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_fineSubmatrix_iff] at hF ⊢
  exact fun i hi ↦ (fineOffDiagSum_mono A hsub i).trans_lt (hF i (hsub hi))

/-- Raw diagonal dominance ratio `‖A i i‖ / fineOffDiagSum A F i` of row `i` in `A_ff`
(meaningful when `0 < fineOffDiagSum A F i`). -/
noncomputable def fineDiagDomRatio (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ / fineOffDiagSum A F i

/-- Definitional formula for `fineDiagDomRatio`. -/
theorem fineDiagDomRatio_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineDiagDomRatio A F i = ‖A i i‖ / fineOffDiagSum A F i := by rfl

/-- `fineDiagDomRatio A F i` is nonnegative. -/
theorem fineDiagDomRatio_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineDiagDomRatio A F i := div_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i)

/-- When `0 < fineOffDiagSum A F i`, `τ < fineDiagDomRatio A F i` iff
`τ * fineOffDiagSum A F i < ‖A i i‖`. -/
theorem lt_fineDiagDomRatio_iff_of_pos {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) (τ : ℝ) :
    τ < fineDiagDomRatio A F i ↔ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  rw [fineDiagDomRatio_def, lt_div_iff₀ hpos]

/-- When `0 < fineOffDiagSum A F i`, `fineDiagDomRatio A F i ≤ τ` iff
`‖A i i‖ ≤ τ * fineOffDiagSum A F i`. -/
theorem fineDiagDomRatio_le_iff_of_pos {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) (τ : ℝ) :
    fineDiagDomRatio A F i ≤ τ ↔ ‖A i i‖ ≤ τ * fineOffDiagSum A F i := by
  rw [fineDiagDomRatio_def, div_le_iff₀ hpos]

/-- When `F' ⊆ F` and `0 < fineOffDiagSum A F' i`, `fineDiagDomRatio` cannot decrease. -/
theorem fineDiagDomRatio_mono_of_pos (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F)
    {i : V} (hpos : 0 < fineOffDiagSum A F' i) :
    fineDiagDomRatio A F i ≤ fineDiagDomRatio A F' i :=
  div_le_div_of_nonneg_left (norm_nonneg _) hpos (fineOffDiagSum_mono A hsub i)

/-- Bounded normalized diagonal dominance ratio `‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i)` in
`[0, 1]`: equals `1` on nonzero purely diagonal rows (`fineOffDiagSum = 0, A i i ≠ 0`), equals
`0` when `A i i = 0`, and strictly orders rows with `0 < fineOffDiagSum` by `fineDiagDomRatio`. -/
noncomputable def fineNormalizedDiagDom (A : Matrix V V ℝ) (F : Finset V) (i : V) : ℝ :=
  ‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i)

/-- Definitional formula for `fineNormalizedDiagDom`. -/
theorem fineNormalizedDiagDom_def (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i = ‖A i i‖ / (‖A i i‖ + fineOffDiagSum A F i) := by rfl

/-- `fineNormalizedDiagDom A F i` is nonnegative. -/
theorem fineNormalizedDiagDom_nonneg (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    0 ≤ fineNormalizedDiagDom A F i :=
  div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i))

/-- `fineNormalizedDiagDom A F i` is at most `1`. -/
theorem fineNormalizedDiagDom_le_one (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i ≤ 1 := by
  rw [fineNormalizedDiagDom_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (fineOffDiagSum_nonneg A F i))
    (add_nonneg (norm_nonneg _) (fineOffDiagSum_nonneg A F i))

/-- `fineNormalizedDiagDom A F i = 1` iff `A i i ≠ 0` and `fineOffDiagSum A F i = 0`. -/
theorem fineNormalizedDiagDom_eq_one_iff (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    fineNormalizedDiagDom A F i = 1 ↔ A i i ≠ 0 ∧ fineOffDiagSum A F i = 0 := by
  rw [fineNormalizedDiagDom_def]
  have hs := fineOffDiagSum_nonneg A F i
  rcases eq_or_lt_of_le (norm_nonneg (A i i)) with ha0 | ha_pos
  · simp [norm_eq_zero.mp ha0.symm]
  · rw [div_eq_one_iff_eq (by linarith : ‖A i i‖ + fineOffDiagSum A F i ≠ 0)]
    simp only [left_eq_add, norm_ne_zero_iff.mp ha_pos.ne', ne_eq, not_false_eq_true, true_and]

/-- For `0 ≤ τ`, `τ / (1 + τ) < fineNormalizedDiagDom A F i` iff
`τ * fineOffDiagSum A F i < ‖A i i‖`. -/
theorem fineNormalizedDiagDom_gt_iff_mul_lt (A : Matrix V V ℝ) (F : Finset V) (i : V)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    τ / (1 + τ) < fineNormalizedDiagDom A F i ↔ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  rw [fineNormalizedDiagDom_def]
  have hs := fineOffDiagSum_nonneg A F i
  have h1τ : 0 < 1 + τ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (A i i)) with ha0 | ha_pos
  · rw [← ha0, zero_div]
    exact ⟨fun h ↦ False.elim (not_lt_of_ge (div_nonneg hτ h1τ.le) h),
      fun h ↦ False.elim (not_lt_of_ge (mul_nonneg hτ hs) h)⟩
  · rw [div_lt_div_iff₀ h1τ (by linarith : 0 < ‖A i i‖ + fineOffDiagSum A F i)]
    constructor <;> intro h <;> nlinarith

/-- Unconditional strict dominance characterization:
`1 / 2 < fineNormalizedDiagDom A F i ↔ 0 < fineRowDomMargin A F i`. -/
theorem half_lt_fineNormalizedDiagDom_iff (A : Matrix V V ℝ) (F : Finset V) (i : V) :
    1 / 2 < fineNormalizedDiagDom A F i ↔ 0 < fineRowDomMargin A F i := by
  have h := fineNormalizedDiagDom_gt_iff_mul_lt A F i zero_le_one
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_mul] at h
  simpa [fineRowDomMargin_def, sub_pos] using h

/-- Monotonicity of `fineNormalizedDiagDom` when converting F-points to C-points (`F' ⊆ F`). -/
theorem fineNormalizedDiagDom_mono (A : Matrix V V ℝ) {F' F : Finset V} (hsub : F' ⊆ F) (i : V) :
    fineNormalizedDiagDom A F i ≤ fineNormalizedDiagDom A F' i := by
  rw [fineNormalizedDiagDom_def, fineNormalizedDiagDom_def]
  rcases eq_or_lt_of_le (norm_nonneg (A i i)) with ha0 | ha_pos
  · simp [← ha0]
  · exact div_le_div_of_nonneg_left ha_pos.le
      (add_pos_of_pos_of_nonneg ha_pos (fineOffDiagSum_nonneg A F' i))
      (add_le_add_right (fineOffDiagSum_mono A hsub i) _)

/-- Relation to `fineDiagDomRatio` when `0 < fineOffDiagSum A F i`. -/
theorem fineNormalizedDiagDom_eq_ratio_div {A : Matrix V V ℝ} {F : Finset V} {i : V}
    (hpos : 0 < fineOffDiagSum A F i) :
    fineNormalizedDiagDom A F i =
      fineDiagDomRatio A F i / (fineDiagDomRatio A F i + 1) := by
  rw [fineNormalizedDiagDom_def, fineDiagDomRatio_def]
  have hsum : ‖A i i‖ + fineOffDiagSum A F i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (norm_nonneg _) hpos).ne'
  field_simp [hpos.ne', hsum]

/-- Threshold DDC cleanup pass: retains F-points `i ∈ F` satisfying
`τ * fineOffDiagSum A F i < ‖A i i‖` (for `τ = 1`, rows strictly diagonally dominant in `A_ff`). -/
noncomputable def ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) : Finset V := by
  classical exact F.filter fun i ↦ τ * fineOffDiagSum A F i < ‖A i i‖

/-- Definitional formula for `ddcCleanupPass`. -/
theorem ddcCleanupPass_def (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) :
    ddcCleanupPass A F τ = by
      classical exact F.filter fun i ↦ τ * fineOffDiagSum A F i < ‖A i i‖ := by rfl

/-- Membership characterization for `ddcCleanupPass`. -/
@[simp, grind =] theorem mem_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) (i : V) :
    i ∈ ddcCleanupPass A F τ ↔ i ∈ F ∧ τ * fineOffDiagSum A F i < ‖A i i‖ := by
  classical simp [ddcCleanupPass_def]

/-- A DDC pass produces a subset of `F` (only converting F-points to C-points). -/
theorem ddcCleanupPass_subset (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) :
    ddcCleanupPass A F τ ⊆ F := fun _ hi ↦ ((mem_ddcCleanupPass A F τ _).mp hi).1

/-- For `0 ≤ τ`, `ddcCleanupPass` is idempotent: once every retained row passes threshold `τ`,
dropping entries shrinks `fineOffDiagSum` so a second pass removes nothing further. -/
theorem ddcCleanupPass_idem (A : Matrix V V ℝ) (F : Finset V) {τ : ℝ} (hτ : 0 ≤ τ) :
    ddcCleanupPass A (ddcCleanupPass A F τ) τ = ddcCleanupPass A F τ := by
  ext i; rw [mem_ddcCleanupPass]
  refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, (mul_le_mul_of_nonneg_left (fineOffDiagSum_mono A
    (ddcCleanupPass_subset A F τ) i) hτ).trans_lt ((mem_ddcCleanupPass A F τ i).mp hi).2⟩⟩

/-- For `1 ≤ τ`, the fine submatrix after one `ddcCleanupPass` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    (fineSubmatrix A (ddcCleanupPass A F τ)).IsStrictlyRowDiagDominant := by
  rw [isStrictlyRowDiagDominant_fineSubmatrix_iff]
  intro i hi
  calc
    fineOffDiagSum A (ddcCleanupPass A F τ) i ≤ fineOffDiagSum A F i :=
      fineOffDiagSum_mono A (ddcCleanupPass_subset A F τ) i
    _ = 1 * fineOffDiagSum A F i := (one_mul _).symm
    _ ≤ τ * fineOffDiagSum A F i := mul_le_mul_of_nonneg_right hτ (fineOffDiagSum_nonneg A F i)
    _ < ‖A i i‖ := ((mem_ddcCleanupPass A F τ i).mp hi).2

/-- **DDC invertibility guarantee**: for `1 ≤ τ`, the fine submatrix after one `ddcCleanupPass` is
a unit (`IsUnit`) in `Matrix (ddcCleanupPass A F τ) (ddcCleanupPass A F τ) ℝ`. -/
theorem isUnit_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) : IsUnit (fineSubmatrix A (ddcCleanupPass A F τ)) :=
  (isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass A F hτ).isUnit

/-- Determinant nonvanishing of `A_ff` after one `ddcCleanupPass` with `1 ≤ τ`. -/
theorem det_ne_zero_fineSubmatrix_ddcCleanupPass (A : Matrix V V ℝ) (F : Finset V)
    {τ : ℝ} (hτ : 1 ≤ τ) : (fineSubmatrix A (ddcCleanupPass A F τ)).det ≠ 0 :=
  (isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass A F hτ).det_ne_zero

/-- Row dominance margins can only improve after `ddcCleanupPass`. -/
theorem rowDomMargin_le_ddcCleanupPass_margin (A : Matrix V V ℝ) (F : Finset V) (τ : ℝ) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A (ddcCleanupPass A F τ) i :=
  fineRowDomMargin_mono A (ddcCleanupPass_subset A F τ) i

/-- Lexicographic order on `↥F` comparing normalized diagonal dominance scores first and breaking
ties by a fixed enumeration `idx : F ≃ Fin (Fintype.card F)`. -/
def domOrderRel {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F))
    (u v : F) : Prop :=
  score u.1 < score v.1 ∨ (score u.1 = score v.1 ∧ idx u ≤ idx v)

/-- Transitivity of the lexicographic diagonal-dominance tie-break order `domOrderRel`. -/
instance domOrderRel_isTrans {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    IsTrans F (domOrderRel score idx) where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨e1, i1⟩ <;> rcases hbc with h2 | ⟨e2, i2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, i1.trans i2⟩

/-- Antisymmetry of `domOrderRel` via tie-breaking injection `idx`. -/
instance domOrderRel_antisymm {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    Std.Antisymm (domOrderRel score idx) where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨e1, i1⟩ <;> rcases hba with h2 | ⟨_, i2⟩
    · exact False.elim (lt_asymm h1 h2)
    · exact False.elim (by linarith)
    · exact False.elim (by linarith)
    · exact idx.injective (le_antisymm i1 i2)

/-- Totality of the lexicographic diagonal-dominance tie-break order `domOrderRel`. -/
instance domOrderRel_total {F : Finset V} (score : V → ℝ) (idx : F ≃ Fin (Fintype.card F)) :
    Std.Total (domOrderRel score idx) where
  total a b := by
    rcases lt_trichotomy (score a.1) (score b.1) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total (idx a) (idx b)).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))
    · exact Or.inr (Or.inl hgt)

/-- The `k` least diagonally dominant vertices of `F` (ordered by `fineNormalizedDiagDom`,
with tie-breaking via `Fintype.equivFin F`). -/
noncomputable def ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) : Finset V := by
  classical
  let r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
  exact (((F.attach.sort r).take k).map Subtype.val).toFinset

/-- Definitional formula for `ddcDropLowest`. -/
theorem ddcDropLowest_def (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcDropLowest A F k = by
      classical
      let r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
      exact (((F.attach.sort r).take k).map Subtype.val).toFinset := by rfl

/-- Every vertex selected by `ddcDropLowest` lies in `F`. -/
theorem ddcDropLowest_subset (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcDropLowest A F k ⊆ F := by
  classical intro v hv; rw [ddcDropLowest_def] at hv
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv); exact u.2

/-- Exact cardinality of `ddcDropLowest A F k` is `min k F.card`. -/
theorem card_ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    (ddcDropLowest A F k).card = min k F.card := by
  classical
  rw [ddcDropLowest_def]
  set r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
  rw [List.toFinset_card_of_nodup
    (List.Nodup.map Subtype.val_injective (F.attach.sort_nodup r).take),
    List.length_map, List.length_take, Finset.length_sort, Finset.card_attach]

/-- Fixed-count DDC pass removing the `k` least diagonally dominant vertices from `F`. -/
noncomputable def ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) : Finset V :=
  F \ ddcDropLowest A F k

/-- Definitional formula for `ddcFractionPass`. -/
theorem ddcFractionPass_def (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcFractionPass A F k = F \ ddcDropLowest A F k := by rfl

/-- `ddcFractionPass` converts only F-points to C-points. -/
theorem ddcFractionPass_subset (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    ddcFractionPass A F k ⊆ F := Finset.sdiff_subset

/-- Exact cardinality after one fixed-count DDC pass: `F.card - min k F.card`. -/
theorem card_ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) :
    (ddcFractionPass A F k).card = F.card - min k F.card := by
  rw [ddcFractionPass_def, Finset.card_sdiff_of_subset (ddcDropLowest_subset A F k),
    card_ddcDropLowest]

/-- Every dropped vertex in `ddcDropLowest A F k` has normalized diagonal dominance at most that
of every retained vertex in `ddcFractionPass A F k`. -/
theorem fineNormalizedDiagDom_le_of_mem_ddcDropLowest (A : Matrix V V ℝ) (F : Finset V) (k : ℕ)
    {u v : V} (hu : u ∈ ddcDropLowest A F k) (hv : v ∈ ddcFractionPass A F k) :
    fineNormalizedDiagDom A F u ≤ fineNormalizedDiagDom A F v := by
  classical
  set r := domOrderRel (fineNormalizedDiagDom A F) (Fintype.equivFin F)
  set l := F.attach.sort r
  rw [ddcDropLowest_def] at hu
  obtain ⟨u', hu'_take, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  let v' : F := ⟨v, (Finset.mem_sdiff.mp hv).1⟩
  have hv'_not_take : v' ∉ l.take k := fun h ↦ (Finset.mem_sdiff.mp hv).2
    (by rw [ddcDropLowest_def]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v', h, rfl⟩))
  have hv'_drop : v' ∈ l.drop k := ((List.mem_append.mp ((List.take_append_drop k l).symm ▸
    (Finset.mem_sort r).mpr (Finset.mem_attach F v'))).resolve_left hv'_not_take)
  obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hu'_take
  obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hv'_drop
  have hi_k : i < k := lt_of_lt_of_le hi_len (List.length_take_le k l)
  have hi_l : i < l.length := lt_of_lt_of_le hi_len (List.length_take_le' k l)
  have hkj_l : k + j < l.length := by rw [List.length_drop] at hj_len; omega
  have hrel : r l[i] l[k + j] := (F.attach.pairwise_sort r).rel_get_of_lt (by
    change (⟨i, hi_l⟩ : Fin l.length) < ⟨k + j, hkj_l⟩; exact Fin.mk_lt_mk.mpr (by omega))
  rw [← hi_eq, List.getElem_take]
  change fineNormalizedDiagDom A F l[i].1 ≤ fineNormalizedDiagDom A F v'.1
  rw [← hj_eq, List.getElem_drop]
  exact hrel.elim le_of_lt (fun h ↦ h.1.le)

/-- Converting least-dominant F-points via `ddcFractionPass` improves all remaining margins. -/
theorem fineRowDomMargin_le_ddcFractionPass (A : Matrix V V ℝ) (F : Finset V) (k : ℕ) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A (ddcFractionPass A F k) i :=
  fineRowDomMargin_mono A (ddcFractionPass_subset A F k) i

/-- Fixed-percentage DDC pass dropping `⌊q * F.card⌋₊` least diagonally dominant F-points. -/
noncomputable def ddcPercentagePass (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) : Finset V :=
  ddcFractionPass A F (Nat.floor (q * F.card))

/-- Definitional formula for `ddcPercentagePass`. -/
theorem ddcPercentagePass_def (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) :
    ddcPercentagePass A F q = ddcFractionPass A F (Nat.floor (q * F.card)) := by rfl

/-- `ddcPercentagePass` converts only F-points to C-points. -/
theorem ddcPercentagePass_subset (A : Matrix V V ℝ) (F : Finset V) (q : ℝ) :
    ddcPercentagePass A F q ⊆ F := ddcFractionPass_subset A F _

/-- One conditional DDC cleanup step: stops once `A_ff` is strictly row diagonally dominant, and
otherwise drops the `k` least diagonally dominant F-points. -/
noncomputable def ddcCleanupStep (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) : Finset V := by
  classical exact if (fineSubmatrix A F).IsStrictlyRowDiagDominant then F else ddcFractionPass A F k

private lemma ddcCleanupStep_eq_self {A : Matrix V V ℝ} {k : ℕ} {F : Finset V}
    (h : (fineSubmatrix A F).IsStrictlyRowDiagDominant) : ddcCleanupStep A k F = F := by
  classical dsimp only [ddcCleanupStep]; split_ifs; rfl

private lemma ddcCleanupStep_eq_ddcFractionPass {A : Matrix V V ℝ} {k : ℕ} {F : Finset V}
    (h : ¬ (fineSubmatrix A F).IsStrictlyRowDiagDominant) :
    ddcCleanupStep A k F = ddcFractionPass A F k := by
  classical dsimp only [ddcCleanupStep]; split_ifs; rfl

/-- `ddcCleanupStep` produces a subset of `F`. -/
theorem ddcCleanupStep_subset (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) :
    ddcCleanupStep A k F ⊆ F := by
  classical dsimp only [ddcCleanupStep]; split_ifs
  · exact Finset.Subset.rfl
  · exact ddcFractionPass_subset A F k

/-- Iterated conditional DDC passes `(ddcCleanupStep A k)^[m] F` stay inside `F`. -/
theorem ddcCleanupStep_iterate_subset (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) (m : ℕ) :
    (ddcCleanupStep A k)^[m] F ⊆ F := by
  induction m with
  | zero => exact Finset.Subset.rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact (ddcCleanupStep_subset A k _).trans ih

/-- Iterated conditional DDC passes are antitone in the step count `m`. -/
theorem ddcCleanupStep_iterate_antitone (A : Matrix V V ℝ) (k : ℕ) (F : Finset V) :
    Antitone fun m ↦ (ddcCleanupStep A k)^[m] F :=
  antitone_nat_of_succ_le fun _ ↦ by
    rw [Function.iterate_succ_apply']; exact ddcCleanupStep_subset A k _

/-- With `1 ≤ k`, iterating `ddcCleanupStep A k` at least `F.card` times produces a strictly
row diagonally dominant fine submatrix. -/
theorem ddcCleanupStep_iterate_isStrictlyRowDiagDominant (A : Matrix V V ℝ) {k : ℕ} (hk : 1 ≤ k)
    (F : Finset V) {m : ℕ} (hm : F.card ≤ m) :
    (fineSubmatrix A ((ddcCleanupStep A k)^[m] F)).IsStrictlyRowDiagDominant := by
  have hbound : ∀ t : ℕ, (fineSubmatrix A ((ddcCleanupStep A k)^[t] F)).IsStrictlyRowDiagDominant ∨
      ((ddcCleanupStep A k)^[t] F).card ≤ F.card - t := fun t ↦ by
    induction t with
    | zero => exact Or.inr (by simp)
    | succ t ih =>
      rcases ih with hdom | hcard
      · refine Or.inl ?_; rw [Function.iterate_succ_apply']
        exact (ddcCleanupStep_eq_self hdom).symm ▸ hdom
      · by_cases hdom : (fineSubmatrix A ((ddcCleanupStep A k)^[t] F)).IsStrictlyRowDiagDominant
        · refine Or.inl ?_; rw [Function.iterate_succ_apply']
          exact (ddcCleanupStep_eq_self hdom).symm ▸ hdom
        · refine Or.inr ?_
          rw [Function.iterate_succ_apply', ddcCleanupStep_eq_ddcFractionPass hdom,
            card_ddcFractionPass]
          have hne : ((ddcCleanupStep A k)^[t] F).Nonempty := Finset.nonempty_iff_ne_empty.mpr
            fun he ↦ hdom fun i ↦ False.elim (by simpa [he] using i.2)
          have hpos := hne.card_pos; omega
  rcases hbound m with hdom | hcard
  · exact hdom
  · have hzero : ((ddcCleanupStep A k)^[m] F) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard.trans (Nat.sub_eq_zero_of_le hm).le))
    exact fun i ↦ False.elim (by simpa [hzero] using i.2)

/-- With `1 ≤ k`, iterating `ddcCleanupStep A k` at least `F.card` times yields an invertible
(`IsUnit`) fine submatrix. -/
theorem ddcCleanupStep_iterate_isUnit (A : Matrix V V ℝ) {k : ℕ} (hk : 1 ≤ k) (F : Finset V)
    {m : ℕ} (hm : F.card ≤ m) :
    IsUnit (fineSubmatrix A ((ddcCleanupStep A k)^[m] F)) :=
  (ddcCleanupStep_iterate_isStrictlyRowDiagDominant A hk F hm).isUnit

/-- Default histogram bin count (`1000` bins) for parallel DDC ratio binning. -/
def ddcDefaultBins : ℕ := 1000

/-- Histogram bin index in `{0, …, numBins - 1}` for a normalized diagonal dominance ratio. -/
noncomputable def ddcHistogramBin (numBins : ℕ) (r : ℝ) : ℕ :=
  min (numBins - 1) (Nat.floor ((numBins : ℝ) * r))

/-- For `1 ≤ numBins`, `ddcHistogramBin numBins r < numBins`. -/
theorem ddcHistogramBin_lt {numBins : ℕ} (hbins : 1 ≤ numBins) (r : ℝ) :
    ddcHistogramBin numBins r < numBins :=
  (Nat.min_le_left _ _).trans_lt (Nat.sub_lt hbins zero_lt_one)

/-- For `b + 1 < numBins` and `0 ≤ r`, bin index `≤ b` iff `r < (b + 1) / numBins`. -/
theorem ddcHistogramBin_le_iff {numBins b : ℕ} (hb : b + 1 < numBins) {r : ℝ} (hr : 0 ≤ r) :
    ddcHistogramBin numBins r ≤ b ↔ r < ((b + 1 : ℕ) : ℝ) / (numBins : ℝ) := by
  have hnum : (0 : ℝ) < (numBins : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hb
  rw [ddcHistogramBin, min_le_iff, or_iff_right (by omega), ← Nat.lt_succ_iff,
    Nat.floor_lt (mul_nonneg hnum.le hr), mul_comm, ← lt_div_iff₀ hnum]

/-- `ddcHistogramBin numBins` is monotone in the dominance ratio `r`. -/
theorem ddcHistogramBin_mono (numBins : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ddcHistogramBin numBins r₁ ≤ ddcHistogramBin numBins r₂ :=
  min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))

/-- Histogram bin count: F-points whose normalized diagonal dominance falls in bin `b`. -/
noncomputable def ddcHistogramCounts (A : Matrix V V ℝ) (F : Finset V) (numBins b : ℕ) : ℕ :=
  (F.filter fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i) = b).card

/-- Cumulative histogram count of F-points in bins `0, …, b`. -/
noncomputable def ddcHistogramCumCount (A : Matrix V V ℝ) (F : Finset V) (numBins b : ℕ) : ℕ :=
  (F.filter fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i) ≤ b).card

/-- Cumulative histogram count equals the sum of bin counts over `0, …, b`. -/
theorem ddcHistogramCumCount_eq_sum (A : Matrix V V ℝ) (F : Finset V) (numBins b : ℕ) :
    ddcHistogramCumCount A F numBins b =
      ∑ c ∈ Finset.range (b + 1), ddcHistogramCounts A F numBins c := by
  rw [ddcHistogramCumCount, Finset.card_eq_sum_card_fiberwise
    (f := fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i))
    (t := Finset.range (b + 1)) (fun i hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))]
  refine Finset.sum_congr rfl fun c hc ↦ congr_arg Finset.card (Finset.ext fun i ↦ ?_)
  have hc' : c ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  simp only [Finset.mem_filter, and_assoc]
  exact ⟨fun ⟨hi, _, heq⟩ ↦ ⟨hi, heq⟩, fun ⟨hi, heq⟩ ↦ ⟨hi, heq ▸ hc', heq⟩⟩

/-- For `1 ≤ numBins`, the final cumulative histogram count equals `F.card`. -/
theorem ddcHistogramCumCount_last (A : Matrix V V ℝ) (F : Finset V) {numBins : ℕ}
    (hbins : 1 ≤ numBins) : ddcHistogramCumCount A F numBins (numBins - 1) = F.card := by
  rw [ddcHistogramCumCount, Finset.filter_true_of_mem]
  exact fun i _ ↦ Nat.le_sub_one_of_lt (ddcHistogramBin_lt hbins _)

/-- Number of F-points falling strictly below histogram bin boundary `k`. -/
noncomputable def ddcHistogramBoundaryCount (A : Matrix V V ℝ) (F : Finset V)
    (numBins k : ℕ) : ℕ :=
  if k = 0 then 0 else ddcHistogramCumCount A F numBins (k - 1)

/-- `ddcHistogramBoundaryCount` counts F-points with `ddcHistogramBin < k`. -/
theorem ddcHistogramBoundaryCount_eq_card_lt (A : Matrix V V ℝ) (F : Finset V) (numBins k : ℕ) :
    ddcHistogramBoundaryCount A F numBins k =
      (F.filter fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i) < k).card := by
  by_cases hk : k = 0
  · subst hk; simp [ddcHistogramBoundaryCount]
  · simp only [ddcHistogramBoundaryCount, hk, ↓reduceIte, ddcHistogramCumCount]
    refine congr_arg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by omega⟩, fun ⟨a, b⟩ ↦ ⟨a, by omega⟩⟩

/-- Closest bin boundary `k ≤ numBins` minimizing distance to target drop count `⌊q * F.card⌋₊`. -/
noncomputable def ddcHistogramClosestBoundary (A : Matrix V V ℝ) (F : Finset V)
    (numBins : ℕ) (q : ℝ) : ℕ :=
  Classical.choose <| Finset.exists_min_image (Finset.range (numBins + 1))
    (fun k ↦ Int.natAbs ((ddcHistogramBoundaryCount A F numBins k : ℤ) -
      (Nat.floor (q * F.card) : ℤ))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

/-- The selected closest bin boundary satisfies `k* ≤ numBins`. -/
theorem ddcHistogramClosestBoundary_le_numBins (A : Matrix V V ℝ) (F : Finset V)
    (numBins : ℕ) (q : ℝ) : ddcHistogramClosestBoundary A F numBins q ≤ numBins :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Classical.choose_spec
    (Finset.exists_min_image (Finset.range (numBins + 1))
      (fun k ↦ Int.natAbs ((ddcHistogramBoundaryCount A F numBins k : ℤ) -
        (Nat.floor (q * F.card) : ℤ))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)).1)

/-- Optimality of `ddcHistogramClosestBoundary` over all bin boundaries `j ≤ numBins`. -/
theorem ddcHistogramClosestBoundary_le (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ)
    {j : ℕ} (hj : j ≤ numBins) :
    Int.natAbs ((ddcHistogramBoundaryCount A F numBins
        (ddcHistogramClosestBoundary A F numBins q) : ℤ) - (Nat.floor (q * F.card) : ℤ)) ≤
      Int.natAbs ((ddcHistogramBoundaryCount A F numBins j : ℤ) -
        (Nat.floor (q * F.card) : ℤ)) :=
  (Classical.choose_spec (Finset.exists_min_image (Finset.range (numBins + 1))
    (fun k ↦ Int.natAbs ((ddcHistogramBoundaryCount A F numBins k : ℤ) -
      (Nat.floor (q * F.card) : ℤ))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)).2
    j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- F-points converted to C-points by histogram-binning DDC at target fraction `q`. -/
noncomputable def ddcHistogramDrop (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ) :
    Finset V :=
  F.filter fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i) <
    ddcHistogramClosestBoundary A F numBins q

/-- Retained F-points after histogram-binning DDC at target fraction `q`. -/
noncomputable def ddcHistogramPass (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ) :
    Finset V :=
  F \ ddcHistogramDrop A F numBins q

/-- Dropped points in `ddcHistogramDrop` all belong to `F`. -/
theorem ddcHistogramDrop_subset (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ) :
    ddcHistogramDrop A F numBins q ⊆ F := Finset.filter_subset _ _

/-- Exact cardinality of `ddcHistogramDrop` is `ddcHistogramBoundaryCount` at `k*`. -/
theorem card_ddcHistogramDrop (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ) :
    (ddcHistogramDrop A F numBins q).card =
      ddcHistogramBoundaryCount A F numBins (ddcHistogramClosestBoundary A F numBins q) :=
  (ddcHistogramBoundaryCount_eq_card_lt A F numBins _).symm

/-- `ddcHistogramPass` converts only F-points to C-points. -/
theorem ddcHistogramPass_subset (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ) :
    ddcHistogramPass A F numBins q ⊆ F := Finset.sdiff_subset

/-- Row dominance margins can only improve after `ddcHistogramPass`. -/
theorem fineRowDomMargin_le_ddcHistogramPass (A : Matrix V V ℝ) (F : Finset V)
    (numBins : ℕ) (q : ℝ) (i : V) :
    fineRowDomMargin A F i ≤ fineRowDomMargin A (ddcHistogramPass A F numBins q) i :=
  fineRowDomMargin_mono A (ddcHistogramPass_subset A F numBins q) i

/-- Dropped vertices in `ddcHistogramDrop` have strictly smaller `fineNormalizedDiagDom` than
retained vertices in `ddcHistogramPass`. -/
theorem fineNormalizedDiagDom_lt_of_mem_ddcHistogramDrop (A : Matrix V V ℝ) (F : Finset V)
    (numBins : ℕ) (q : ℝ) {u v : V} (hu : u ∈ ddcHistogramDrop A F numBins q)
    (hv : v ∈ ddcHistogramPass A F numBins q) :
    fineNormalizedDiagDom A F u < fineNormalizedDiagDom A F v := by
  have hv_mem := Finset.mem_sdiff.mp hv
  exact lt_of_not_ge fun hle ↦ hv_mem.2 (Finset.mem_filter.mpr
    ⟨hv_mem.1, (ddcHistogramBin_mono numBins hle).trans_lt (Finset.mem_filter.mp hu).2⟩)

/-- Dropped vertices in `ddcHistogramDrop` have `fineNormalizedDiagDom` at most that of
retained vertices in `ddcHistogramPass`. -/
theorem fineNormalizedDiagDom_le_of_mem_ddcHistogramDrop (A : Matrix V V ℝ) (F : Finset V)
    (numBins : ℕ) (q : ℝ) {u v : V} (hu : u ∈ ddcHistogramDrop A F numBins q)
    (hv : v ∈ ddcHistogramPass A F numBins q) :
    fineNormalizedDiagDom A F u ≤ fineNormalizedDiagDom A F v :=
  (fineNormalizedDiagDom_lt_of_mem_ddcHistogramDrop A F numBins q hu hv).le

/-- Optimality of `(ddcHistogramDrop A F numBins q).card` relative to `⌊q * F.card⌋₊`. -/
theorem card_ddcHistogramDrop_closest (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ) (q : ℝ)
    {k : ℕ} (hk : k ≤ numBins) :
    Int.natAbs (((ddcHistogramDrop A F numBins q).card : ℤ) - (Nat.floor (q * F.card) : ℤ)) ≤
      Int.natAbs ((ddcHistogramBoundaryCount A F numBins k : ℤ) -
        (Nat.floor (q * F.card) : ℤ)) := by
  rw [card_ddcHistogramDrop]; exact ddcHistogramClosestBoundary_le A F numBins q hk

/-- **Structured-grid worst case**: when all rows in `F` share the same `fineNormalizedDiagDom`,
every vertex falls into the same bin, so `ddcHistogramDrop` is either `∅` or `F`. -/
theorem ddcHistogramPass_uniform_worstCase (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ)
    (q : ℝ) (hconst : ∀ i ∈ F, ∀ j ∈ F,
      fineNormalizedDiagDom A F i = fineNormalizedDiagDom A F j) :
    (ddcHistogramDrop A F numBins q = ∅ ∧ ddcHistogramPass A F numBins q = F) ∨
      (ddcHistogramDrop A F numBins q = F ∧ ddcHistogramPass A F numBins q = ∅) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact Or.inl ⟨Finset.filter_empty _, Finset.sdiff_empty⟩
  · by_cases hlt : ddcHistogramBin numBins (fineNormalizedDiagDom A F i₀) <
        ddcHistogramClosestBoundary A F numBins q
    · have hd : ddcHistogramDrop A F numBins q = F := by
        rw [ddcHistogramDrop, Finset.filter_true_of_mem]
        exact fun i hi ↦ by rwa [hconst i hi i₀ hi₀]
      exact Or.inr ⟨hd, by rw [ddcHistogramPass, hd, Finset.sdiff_self]⟩
    · have hd : ddcHistogramDrop A F numBins q = ∅ := by
        rw [ddcHistogramDrop, Finset.filter_false_of_mem]
        exact fun i hi ↦ by rwa [hconst i hi i₀ hi₀]
      exact Or.inl ⟨hd, by rw [ddcHistogramPass, hd, Finset.sdiff_empty]⟩

/-- When a bin boundary `k ≤ numBins` hits `⌊q * F.card⌋₊` exactly, `ddcHistogramDrop` and
`ddcHistogramPass` match `ddcDropLowest` and `ddcPercentagePass`. -/
theorem ddcHistogramPass_exact_of_boundary (A : Matrix V V ℝ) (F : Finset V) (numBins : ℕ)
    (q : ℝ) (hex : ∃ k ≤ numBins,
      ddcHistogramBoundaryCount A F numBins k = Nat.floor (q * F.card)) :
    (ddcHistogramDrop A F numBins q).card = Nat.floor (q * F.card) ∧
      ddcHistogramDrop A F numBins q = ddcDropLowest A F (Nat.floor (q * F.card)) ∧
      ddcHistogramPass A F numBins q = ddcPercentagePass A F q := by
  obtain ⟨k, hk, hkeq⟩ := hex
  have hopt := card_ddcHistogramDrop_closest A F numBins q hk
  rw [hkeq, sub_self, Int.natAbs_zero, Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero] at hopt
  have hcard1 : (ddcHistogramDrop A F numBins q).card = Nat.floor (q * F.card) := by omega
  have hcard2 : (ddcDropLowest A F (Nat.floor (q * F.card))).card = Nat.floor (q * F.card) := by
    rw [card_ddcDropLowest, min_eq_left
      (hcard1 ▸ Finset.card_le_card (ddcHistogramDrop_subset A F numBins q))]
  have hdrop : ddcHistogramDrop A F numBins q = ddcDropLowest A F (Nat.floor (q * F.card)) := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (hcard2.trans hcard1.symm).le
    by_contra hu2
    obtain ⟨v, hv2, hv1⟩ := Finset.not_subset.mp
      fun (hsub : ddcDropLowest A F (Nat.floor (q * F.card)) ⊆ ddcHistogramDrop A F numBins q) ↦
        hu2 (Finset.eq_of_subset_of_card_le hsub (hcard1.trans hcard2.symm).le ▸ hu)
    have hlt := fineNormalizedDiagDom_lt_of_mem_ddcHistogramDrop A F numBins q hu
      (Finset.mem_sdiff.mpr ⟨ddcDropLowest_subset A F _ hv2, hv1⟩)
    have hle := fineNormalizedDiagDom_le_of_mem_ddcDropLowest A F (Nat.floor (q * F.card)) hv2
      (Finset.mem_sdiff.mpr ⟨ddcHistogramDrop_subset A F numBins q hu, hu2⟩)
    exact (lt_of_lt_of_le hlt hle).false
  exact ⟨hcard1, hdrop, by rw [ddcHistogramPass, ddcPercentagePass, ddcFractionPass_def, hdrop]⟩

private lemma exists_ddcHistogramBoundaryCount_eq_of_injOn {A : Matrix V V ℝ} {F : Finset V}
    {numBins : ℕ} (hbins : 1 ≤ numBins)
    (hinj : Set.InjOn (fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i)) F)
    {m : ℕ} (hm : m ≤ F.card) :
    ∃ k ≤ numBins, ddcHistogramBoundaryCount A F numBins k = m := by
  let f := fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i)
  have hstep : ∀ k, ddcHistogramBoundaryCount A F numBins (k + 1) ≤
      ddcHistogramBoundaryCount A F numBins k + 1 := fun k ↦ by
    rw [ddcHistogramBoundaryCount_eq_card_lt, ddcHistogramBoundaryCount_eq_card_lt]
    have hsp : (F.filter fun i ↦ f i < k + 1) =
        (F.filter fun i ↦ f i < k) ∪ (F.filter fun i ↦ f i = k) := by
      ext i; by_cases hk : f i = k
      · simp [Finset.mem_filter, hk]
      · simp [Finset.mem_filter, hk]; omega
    have hle1 : (F.filter fun i ↦ f i = k).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    rw [hsp]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left hle1 _)
  have hivt : ∀ k t, t ≤ ddcHistogramBoundaryCount A F numBins k →
      ∃ j ≤ k, ddcHistogramBoundaryCount A F numBins j = t := by
    intro k; induction k with
    | zero =>
      intro t ht
      simp only [ddcHistogramBoundaryCount_eq_card_lt, Nat.not_lt_zero, Finset.filter_false,
        Finset.card_empty] at ht
      exact ⟨0, le_rfl, by rw [ddcHistogramBoundaryCount_eq_card_lt]; simp [Nat.le_zero.mp ht]⟩
    | succ k ih =>
      intro t ht; by_cases htk : t ≤ ddcHistogramBoundaryCount A F numBins k
      · obtain ⟨j, hj, hjeq⟩ := ih t htk; exact ⟨j, hj.trans (Nat.le_succ k), hjeq⟩
      · have hs := hstep k; exact ⟨k + 1, le_rfl, by omega⟩
  refine hivt numBins m ?_
  rw [ddcHistogramBoundaryCount_eq_card_lt, Finset.filter_true_of_mem]
  · exact hm
  · exact fun i _ ↦ ddcHistogramBin_lt hbins _

/-- When distinct vertices of `F` fall in distinct histogram bins and `q ≤ 1`,
`ddcHistogramDrop` achieves exact count `⌊q * F.card⌋₊` and matches `ddcPercentagePass`. -/
theorem ddcHistogramPass_exact_of_separated (A : Matrix V V ℝ) (F : Finset V) {numBins : ℕ}
    (hbins : 1 ≤ numBins) {q : ℝ} (hq : q ≤ 1)
    (hinj : Set.InjOn (fun i ↦ ddcHistogramBin numBins (fineNormalizedDiagDom A F i)) F) :
    (ddcHistogramDrop A F numBins q).card = Nat.floor (q * F.card) ∧
      ddcHistogramDrop A F numBins q = ddcDropLowest A F (Nat.floor (q * F.card)) ∧
      ddcHistogramPass A F numBins q = ddcPercentagePass A F q :=
  ddcHistogramPass_exact_of_boundary A F numBins q
    (exists_ddcHistogramBoundaryCount_eq_of_injOn hbins hinj
      (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hq)))

end DDC

/-! ### 4. Non-vacuity and separation witnesses on `Fin 4` and `Fin 100` -/

section Witnesses

/-- Explicit `4 × 4` asymmetric matrix separating PMISR independence from DDC diagonal dominance:
`F = {0, 1, 2}` is a maximal independent set in `symStrongGraph` at threshold `1 / 2`, fails
row diagonal dominance at row `0`, and becomes strictly row diagonally dominant and invertible
after one DDC pass drops `0` to `C`. -/
def witnessMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -1, -1, -4], ![-1, 3, -1, -4], ![-1, 0, 3, -4], ![0, 0, 0, 5]]

/-- Explicit F-point set `{0, 1, 2} ⊆ Fin 4` for the PMISR/DDC separation witness. -/
def witnessF : Finset (Fin 4) := {0, 1, 2}

private lemma witnessMatrix_rowMax (i : Fin 4) :
    rowMaxOffDiag witnessMatrix i = if i = 3 then 0 else 4 := by
  by_cases hi : i = 3
  · subst hi; simp only [↓reduceIte]
    exact (rowMaxOffDiag_eq_zero_iff witnessMatrix 3).mpr fun j hj ↦ by
      fin_cases j <;> simp_all [witnessMatrix]
  · simp only [hi, ↓reduceIte]
    refine le_antisymm ((rowMaxOffDiag_le_iff witnessMatrix i (by norm_num)).mpr fun j hij ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> simp_all [witnessMatrix]
    · have h3 := norm_le_rowMaxOffDiag witnessMatrix hi; fin_cases i <;> simp_all [witnessMatrix]

private lemma witness_strongAdj_iff (i j : Fin 4) :
    strongAdj witnessMatrix (1 / 2) i j ↔ (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 := by
  rw [strongAdj_iff, witnessMatrix_rowMax i]
  fin_cases i <;> fin_cases j <;> simp [witnessMatrix] <;> norm_num

/-- **PMISR vs. DDC separation witness on `Fin 4`**:
- `witnessMatrix` is asymmetric;
- `witnessF = {0, 1, 2}` is a maximal PMISR independent set at threshold `1 / 2` (and is reached
  in one step of `lubyIterate` with priorities `![3, 2, 1, 0]`);
- `fineSubmatrix witnessMatrix witnessF` is not row diagonally dominant (failing at row `0`);
- both `ddcCleanupPass witnessMatrix witnessF 1` and `ddcFractionPass witnessMatrix witnessF 1`
  equal `{1, 2}`, whose fine submatrix is strictly row diagonally dominant and `IsUnit`. -/
theorem witness_pmisr_not_diagDom_ddc_isUnit :
    let : DecidableRel (symStrongGraph witnessMatrix (1 / 2)).Adj := Classical.decRel _
    witnessMatrix 1 2 ≠ witnessMatrix 2 1 ∧
      IsPMISRIndependent witnessMatrix (1 / 2) witnessF ∧
      Maximal (symStrongGraph witnessMatrix (1 / 2)).IsIndepSet (witnessF : Set (Fin 4)) ∧
      (lubyIterate (symStrongGraph witnessMatrix (1 / 2)) (![(3 : ℕ), 2, 1, 0]) 1).1 =
        witnessF ∧
      ¬ (fineSubmatrix witnessMatrix witnessF).IsRowDiagDominant ∧
      ¬ (fineSubmatrix witnessMatrix witnessF).IsStrictlyRowDiagDominant ∧
      ddcCleanupPass witnessMatrix witnessF 1 = {1, 2} ∧
      ddcFractionPass witnessMatrix witnessF 1 = {1, 2} ∧
      Matrix.IsStrictlyRowDiagDominant
        (fineSubmatrix witnessMatrix (ddcCleanupPass witnessMatrix witnessF 1)) ∧
      IsUnit (fineSubmatrix witnessMatrix (ddcCleanupPass witnessMatrix witnessF 1)) := by
  let : DecidableRel (symStrongGraph witnessMatrix (1 / 2)).Adj := Classical.decRel _
  have hasym : witnessMatrix 1 2 ≠ witnessMatrix 2 1 := by simp [witnessMatrix]
  have hpmisr : IsPMISRIndependent witnessMatrix (1 / 2) witnessF := by
    rw [isPMISRIndependent_iff]; intro i hi j hj hij hs
    rw [witness_strongAdj_iff] at hs; rcases hs with ⟨_, rfl⟩; simp [witnessF] at hj
  have hmax : Maximal (symStrongGraph witnessMatrix (1 / 2)).IsIndepSet (witnessF : Set (Fin 4)) :=
    ⟨hpmisr, fun T hT hFT x hx ↦ by
      by_contra hxF
      have hx3 : x = 3 := by fin_cases x <;> simp_all [witnessF]
      subst hx3
      have h0T : (0 : Fin 4) ∈ T := hFT (by simp [witnessF])
      exact hT h0T hx (by decide) (by
        rw [symStrongGraph_adj]; exact ⟨by decide, Or.inl ((witness_strongAdj_iff 0 3).mpr
          ⟨Or.inl rfl, rfl⟩)⟩)⟩
  have hluby : (lubyIterate (symStrongGraph witnessMatrix (1 / 2)) (![(3 : ℕ), 2, 1, 0]) 1).1 =
      witnessF := by
    ext i; simp only [lubyIterate, lubyStep, Finset.empty_union, mem_lubyWinners_iff,
      Finset.mem_univ, true_and, symStrongGraph_adj, witness_strongAdj_iff]
    fin_cases i
    · exact iff_of_true (fun u _ _ ↦ by fin_cases u <;> simp_all) (by decide)
    · exact iff_of_true (fun u _ _ ↦ by fin_cases u <;> simp_all) (by decide)
    · exact iff_of_true (fun u _ _ ↦ by fin_cases u <;> simp_all) (by decide)
    · simp only [witnessF, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ False.elim (by have h0 := h 0 trivial; simp at h0),
        fun h ↦ by cases h <;> simp_all⟩
  have hoff : ∀ i : Fin 4, fineOffDiagSum witnessMatrix witnessF i =
      if i = 0 then 2 else if i = 1 then 2 else if i = 2 then 1 else 0 := fun i ↦ by
    fin_cases i <;> dsimp
    · rw [fineOffDiagSum_def, show witnessF.erase 0 = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]; norm_num
    · rw [fineOffDiagSum_def, show witnessF.erase 1 = {0, 2} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]; norm_num
    · rw [fineOffDiagSum_def, show witnessF.erase 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [witnessMatrix]
    · rw [fineOffDiagSum_def, show witnessF.erase 3 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; simp [witnessMatrix]
  have hnot_weak : ¬ (fineSubmatrix witnessMatrix witnessF).IsRowDiagDominant := fun hdom ↦ by
    have h0 := (isRowDiagDominant_fineSubmatrix_iff _ _).mp hdom 0 (by simp [witnessF])
    rw [hoff 0] at h0; simp [witnessMatrix] at h0
  have hnot_strict : ¬ (fineSubmatrix witnessMatrix witnessF).IsStrictlyRowDiagDominant :=
    fun h ↦ hnot_weak h.isRowDiagDominant
  have hddc : ddcCleanupPass witnessMatrix witnessF 1 = {1, 2} := by
    ext i; rw [mem_ddcCleanupPass, hoff i]
    fin_cases i <;> simp [witnessF, witnessMatrix]; norm_num
  have hfrac : ddcFractionPass witnessMatrix witnessF 1 = {1, 2} := by
    have hdrop1 : (ddcDropLowest witnessMatrix witnessF 1).card = 1 := by
      rw [card_ddcDropLowest]; decide
    have h0_drop : (0 : Fin 4) ∈ ddcDropLowest witnessMatrix witnessF 1 := by
      by_contra h0
      obtain ⟨u, hu⟩ :=
        Finset.card_pos.mp (by omega : 0 < (ddcDropLowest witnessMatrix witnessF 1).card)
      have hle := fineNormalizedDiagDom_le_of_mem_ddcDropLowest witnessMatrix witnessF 1 hu
        (Finset.mem_sdiff.mpr ⟨by simp [witnessF], h0⟩)
      rw [fineNormalizedDiagDom_def, fineNormalizedDiagDom_def, hoff u, hoff 0] at hle
      have huF : u ∈ witnessF := ddcDropLowest_subset witnessMatrix witnessF 1 hu
      have hu_ne : u ≠ 0 := fun h ↦ h0 (h ▸ hu)
      fin_cases u <;> simp_all [witnessF, witnessMatrix] <;> norm_num at hle
    have hdrop_eq : ddcDropLowest witnessMatrix witnessF 1 = {0} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨h0_drop, fun x hx ↦ by
        by_contra hne
        have hcard : ({0, x} : Finset (Fin 4)).card ≤ 1 := hdrop1 ▸ Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨h0_drop, Finset.singleton_subset_iff.mpr hx⟩)
        rw [Finset.card_pair (Ne.symm hne)] at hcard; omega⟩
    rw [ddcFractionPass_def, hdrop_eq]; decide
  have hstrict_after :=
    isStrictlyRowDiagDominant_fineSubmatrix_ddcCleanupPass witnessMatrix witnessF le_rfl
  exact ⟨hasym, hpmisr, hmax, hluby, hnot_weak, hnot_strict, hddc, hfrac,
    hstrict_after, hstrict_after.isUnit⟩

/-- **Threshold-0 upwind tridiagonal witness on `Fin 4`**: at strong threshold `0`, the red-black
set `{0, 2}` is PMISR-independent, giving a diagonal and invertible `2 × 2` block `A_ff`. -/
theorem witness_threshold_zero_isDiag :
    let T : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![2, 0, 0, 0], ![-1, 2, 0, 0], ![0, -1, 2, 0], ![0, 0, -1, 2]]
    let F : Finset (Fin 4) := {0, 2}
    IsPMISRIndependent T 0 F ∧ (fineSubmatrix T F).IsDiag ∧ IsUnit (fineSubmatrix T F) := by
  intro T F
  have hpmisr : IsPMISRIndependent T 0 F := by
    rw [isPMISRIndependent_iff]; intro i hi j hj hij hs
    rw [strongAdj_zero_iff, Matrix.offDiagAdj_iff] at hs
    fin_cases i <;> fin_cases j <;> simp_all [F, T]
  exact ⟨hpmisr, isDiag_fineSubmatrix_of_isPMISRIndependent_zero hpmisr,
    isUnit_fineSubmatrix_of_isPMISRIndependent_zero hpmisr fun i _ ↦ by
      fin_cases i <;> simp_all [F, T]⟩

/-- **1000-bin 1% DDC histogram pass witness on `Fin 100`**: row `0` has normalized dominance
ratio `1 / 2` (bin `500`), while rows `1, …, 99` are diagonal with ratio `1` (bin `999`).
One `ddcHistogramPass` at `ddcDefaultBins = 1000` and `q = 1 / 100` drops `{0}`, yielding a
strictly row diagonally dominant, invertible `99 × 99` fine block. -/
theorem witness_ddcHistogramPass_1000 :
    let A : Matrix (Fin 100) (Fin 100) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = j then 2 else 0
    let F : Finset (Fin 100) := Finset.univ
    ¬ (fineSubmatrix A F).IsStrictlyRowDiagDominant ∧
      (ddcHistogramDrop A F ddcDefaultBins (1 / 100)).card = 1 ∧
      ddcHistogramDrop A F ddcDefaultBins (1 / 100) = {0} ∧
      ddcHistogramPass A F ddcDefaultBins (1 / 100) = Finset.univ.erase 0 ∧
      ddcHistogramPass A F ddcDefaultBins (1 / 100) = ddcPercentagePass A F (1 / 100) ∧
      (fineSubmatrix A (ddcHistogramPass A F ddcDefaultBins (1 / 100))).IsStrictlyRowDiagDominant ∧
      IsUnit (fineSubmatrix A (ddcHistogramPass A F ddcDefaultBins (1 / 100))) := by
  intro A F
  have hfloor : Nat.floor ((1 / 100 : ℝ) * F.card) = 1 := by rw [Finset.card_fin]; norm_num
  have hoff0 : fineOffDiagSum A F 0 = 1 := by
    rw [fineOffDiagSum_def, Finset.sum_eq_single_of_mem 1
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)]
    · simp [A]
    · intro j hj h1; have h0 := (Finset.mem_erase.mp hj).1; simp [A, h0, h1, h0.symm]
  have hoff_pos : ∀ i : Fin 100, i ≠ 0 → fineOffDiagSum A F i = 0 := fun i hi ↦ by
    rw [fineOffDiagSum_def, Finset.sum_eq_zero]
    intro j hj; have hji := (Finset.mem_erase.mp hj).1; simp [A, hi, hji.symm]
  have hbin0 : ddcHistogramBin ddcDefaultBins (fineNormalizedDiagDom A F 0) = 500 := by
    rw [fineNormalizedDiagDom_def, hoff0, ddcHistogramBin, ddcDefaultBins,
      show A 0 0 = 1 by simp [A]]; norm_num
  have hbin_pos : ∀ i : Fin 100, i ≠ 0 →
      ddcHistogramBin ddcDefaultBins (fineNormalizedDiagDom A F i) = 999 := fun i hi ↦ by
    rw [fineNormalizedDiagDom_def, hoff_pos i hi, ddcHistogramBin, ddcDefaultBins,
      show A i i = 2 by simp [A, hi]]; norm_num
  have hnot_dom : ¬ (fineSubmatrix A F).IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_fineSubmatrix_iff]; push Not
    exact ⟨0, Finset.mem_univ _, by rw [hoff0]; simp [A]⟩
  have hb501 : ddcHistogramBoundaryCount A F ddcDefaultBins 501 = 1 := by
    rw [ddcHistogramBoundaryCount_eq_card_lt, show (F.filter fun i ↦
        ddcHistogramBin ddcDefaultBins (fineNormalizedDiagDom A F i) < 501) = {0} from by
      ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      by_cases hi : i = 0
      · subst hi; rw [hbin0]; decide
      · simp only [hi, iff_false, not_lt]; rw [hbin_pos i hi]; decide, Finset.card_singleton]
  obtain ⟨hcard_drop, _, hpass_pct⟩ := ddcHistogramPass_exact_of_boundary A F ddcDefaultBins
    (1 / 100) ⟨501, by norm_num [ddcDefaultBins], by rw [hb501, hfloor]⟩
  have hdrop_eq : ddcHistogramDrop A F ddcDefaultBins (1 / 100) = {0} := by
    have hk_gt : 500 < ddcHistogramClosestBoundary A F ddcDefaultBins (1 / 100) := by
      by_contra hle; push Not at hle
      have hemp : ddcHistogramDrop A F ddcDefaultBins (1 / 100) = ∅ :=
        Finset.filter_false_of_mem fun i _ ↦ by
          by_cases hi : i = 0 <;> [rw [hi, hbin0]; rw [hbin_pos i hi]] <;> omega
      rw [hemp, Finset.card_empty] at hcard_drop; omega
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hbin0]; exact hk_gt⟩))
      (show (ddcHistogramDrop A F ddcDefaultBins (1 / 100)).card ≤
        ({0} : Finset (Fin 100)).card from by rw [hcard_drop, hfloor, Finset.card_singleton])).symm
  have hpass_eq : ddcHistogramPass A F ddcDefaultBins (1 / 100) = Finset.univ.erase 0 := by
    rw [ddcHistogramPass, hdrop_eq, Finset.sdiff_singleton_eq_erase]
  have hdom : (fineSubmatrix A (ddcHistogramPass A F ddcDefaultBins
      (1 / 100))).IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_fineSubmatrix_iff, hpass_eq]
    exact fun i hi ↦ (fineOffDiagSum_mono A (Finset.erase_subset _ _) i).trans_lt (by
      have hne := (Finset.mem_erase.mp hi).1; rw [hoff_pos i hne]; simp [A, hne])
  exact ⟨hnot_dom, by rw [hcard_drop, hfloor], hdrop_eq, hpass_eq, hpass_pct, hdom, hdom.isUnit⟩

end Witnesses

end Papers.arxiv_2508_17517
