module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import PaperLib.Statistics.Whitening.PCAOptimality
public import Papers.arxiv_2505_00940.Defs

/-!
# The Fantope $\mathcal{F}^k$ and Ky Fan Variational Principle

This module formalizes the convex Fantope relaxation, initialization, sorted eigendecomposition
utilities, and Ky Fan variational principle from Sections 3.1, 3.2, and 5 of Wang, Liu, Lei, Bach,
and Guo (`arXiv:2505.00940v3`):

1. **The Fantope $\mathcal{F}^k$**: `fantope`, `rankKProjectors_subset_fantope`,
   `convex_fantope`, `isClosed_fantope`, `isCompact_fantope`, `fantope_nonempty_iff`,
   `initFantopeMatrix`, `initFantopeMatrix_mem_fantope`, and `initFantopeMatrix_posDef`.
2. **Sorted eigendecomposition bridges and Ky Fan variational principle**: spectral
   characterizations on `Matrix.IsSortedEigenDecomp`
   (`frobenius_norm_sq_eq_sum_sq_of_isSortedEigenDecomp`,
   `eigenvalues_mem_Icc_and_sum_of_mem_fantope`,
   `traceInner_le_sum_top_eigenvalues_of_mem_fantope`,
   `traceInner_topKProjector_eq_sum_top_eigenvalues`,
   `sSup_traceInner_fantope_eq_sum_top_eigenvalues`,
   `sSup_traceInner_rankKProjectors_eq_sum_top_eigenvalues`).

## Main declarations

- `Papers.arxiv_2505_00940.fantope`, `Papers.arxiv_2505_00940.initFantopeMatrix`,
  `Papers.arxiv_2505_00940.rankKProjectors_subset_fantope`,
  `Papers.arxiv_2505_00940.convex_fantope`, `Papers.arxiv_2505_00940.isCompact_fantope`,
  `Papers.arxiv_2505_00940.fantope_nonempty_iff`: Fantope geometry and initialization.
- `Papers.arxiv_2505_00940.traceInner_le_sum_top_eigenvalues_of_mem_fantope`,
  `Papers.arxiv_2505_00940.traceInner_topKProjector_eq_sum_top_eigenvalues`,
  `Papers.arxiv_2505_00940.sSup_traceInner_fantope_eq_sum_top_eigenvalues`: Ky Fan variational
  principle on $\mathcal{F}^k$ and attainment on $\mathcal{P}^k$.

## Source correspondence

- `main.tex`:
  - Section 3.1 (Fantope relaxation): `fantope`, `rankKProjectors_subset_fantope`,
    `convex_fantope`, `isCompact_fantope`.
  - Section 3.2 (Mirror-Prox algorithm) and Section 5 (dual eigenvalue sum):
    `initFantopeMatrix`, `traceInner_le_sum_top_eigenvalues_of_mem_fantope`,
    `traceInner_topKProjector_eq_sum_top_eigenvalues`,
    `sSup_traceInner_fantope_eq_sum_top_eigenvalues`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_00940

open Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. The Fantope $\mathcal{F}^k$ and Ky Fan Variational Principle -/

section FantopeAndKyFan

/-- The `k`-dimensional Fantope in $\mathbb{R}^{d \times d}$ (`\label{eq: fantope}`):
$\mathcal{F}^k = \{M \in \mathbb{R}^{d \times d} :
M = M^\top, 0 \preceq M \preceq I_d, \mathrm{Tr}(M) = k\}$. -/
@[expose] def fantope (d k : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {M | M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = (k : ℝ)}

/-- Definitional equation for `fantope`. -/
theorem fantope_def (d k : ℕ) :
    fantope d k =
      {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = (k : ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_fantope_iff {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ fantope d k ↔ M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = (k : ℝ) :=
  Iff.rfl

/-- Every matrix in `fantope d k` is positive semidefinite. -/
theorem posSemidef_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : M.PosSemidef :=
  hM.1

/-- For every `M ∈ fantope d k`, `1 - M` is positive semidefinite. -/
theorem one_sub_posSemidef_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : (1 - M).PosSemidef :=
  hM.2.1

/-- Every matrix in `fantope d k` has trace `k`. -/
theorem trace_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : M.trace = (k : ℝ) :=
  hM.2.2

/-- Every matrix in `fantope d k` is Hermitian. -/
theorem isHermitian_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : M.IsHermitian :=
  hM.1.isHermitian

/-- Every matrix in `fantope d k` is symmetric. -/
theorem isSymm_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.1.isHermitian

/-- Explicit symmetric characterization of `fantope d k`. -/
theorem mem_fantope_iff_isSymm {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ fantope d k ↔ M.IsSymm ∧ M.PosSemidef ∧ (1 - M).PosSemidef ∧ M.trace = (k : ℝ) :=
  ⟨fun h ↦ ⟨isSymm_of_mem_fantope h, h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every matrix `M ∈ fantope d k` has trace norm `k`. -/
theorem traceNorm_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) : M.traceNorm = (k : ℝ) := by
  rw [hM.1.traceNorm_eq_trace_real, hM.2.2]

/-- Every diagonal entry of `M ∈ fantope d k` is nonnegative. -/
theorem diag_nonneg_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (i : Fin d) : 0 ≤ M i i := by
  simpa using hM.1.diag_nonneg (i := i)

/-- Every diagonal entry of `M ∈ fantope d k` is at most `1`. -/
theorem diag_le_one_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (i : Fin d) : M i i ≤ 1 := by
  have h1 : 0 ≤ (1 : Matrix (Fin d) (Fin d) ℝ) i i - M i i := hM.2.1.diag_nonneg
  rw [Matrix.one_apply_eq] at h1
  linarith

/-- Entrywise bound `|M i j| ≤ 1` for every `M ∈ fantope d k`. -/
theorem abs_apply_le_one_of_mem_fantope {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (i j : Fin d) : |M i j| ≤ 1 := by
  have hsymm : M j i = M i j := (isSymm_of_mem_fantope hM).apply i j
  have hii : M i i ≤ 1 := diag_le_one_of_mem_fantope hM i
  have hjj : M j j ≤ 1 := diag_le_one_of_mem_fantope hM j
  have hplus := hM.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hminus := hM.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, Matrix.mulVec_single_one, single_dotProduct, one_mul,
    Matrix.col_apply, hsymm] at hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Orthogonal conjugation `Uᵀ * M * U` preserves membership in `fantope d k`. -/
theorem orthogonal_conj_mem_fantope {d k : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ fantope d k) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Uᵀ * M * U ∈ fantope d k := by
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.conjTranspose_mul_mul_same U
  · have hsub : 1 - Uᵀ * M * U = Uᵀ * (1 - M) * U := by
      calc 1 - Uᵀ * M * U
        _ = Uᵀ * U - Uᵀ * M * U := by rw [hUtU]
        _ = Uᵀ * (1 - M) * U := by noncomm_ring
    rw [hsub]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.2.1.conjTranspose_mul_mul_same U
  · rw [Matrix.trace_mul_comm (Uᵀ * M) U, ← Matrix.mul_assoc, hUUt, Matrix.one_mul, hM.2.2]

/-- Every rank-`k` orthogonal projector lies in the `k`-dimensional Fantope:
$\mathcal{P}^k \subseteq \mathcal{F}^k$. -/
theorem rankKProjectors_subset_fantope (d k : ℕ) :
    rankKProjectors d k ⊆ fantope d k :=
  fun _ hP ↦ ⟨posSemidef_of_mem_rankKProjectors hP,
    one_sub_posSemidef_of_mem_rankKProjectors hP,
    trace_of_mem_rankKProjectors hP⟩

/-- The `k`-dimensional Fantope `fantope d k` is convex. -/
theorem convex_fantope (d k : ℕ) : Convex ℝ (fantope d k) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  refine ⟨(hM₁.1.smul ha).add (hM₂.1.smul hb), ?_, ?_⟩
  · have hsub : 1 - (a • M₁ + b • M₂) = a • (1 - M₁) + b • (1 - M₂) := by
      calc 1 - (a • M₁ + b • M₂)
        _ = (a + b) • (1 : Matrix (Fin d) (Fin d) ℝ) - (a • M₁ + b • M₂) := by
          rw [hab, one_smul]
        _ = a • (1 - M₁) + b • (1 - M₂) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    rw [hsub]
    exact (hM₁.2.1.smul ha).add (hM₂.2.1.smul hb)
  · simp [Matrix.trace_add, Matrix.trace_smul, hM₁.2.2, hM₂.2.2, ← add_mul, hab]

private lemma continuous_sum_univ_fantope {α X : Type*} [Fintype α] [TopologicalSpace X]
    (f : α → X → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x : X ↦ ∑ a : α, f a x) := by
  classical
  have h : ∀ s : Finset α, Continuous (fun x : X ↦ ∑ a ∈ s, f a x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x : X ↦ ∑ b ∈ insert a s, f b x) =
          (fun x : X ↦ f a x + ∑ b ∈ s, f b x) := by
        ext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

/-- The `k`-dimensional Fantope `fantope d k` is closed in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isClosed_fantope (d k : ℕ) : IsClosed (fantope d k) := by
  have heq : fantope d k =
      {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef} ∩
      ((fun M : Matrix (Fin d) (Fin d) ℝ ↦ 1 - M) ⁻¹'
        {M : Matrix (Fin d) (Fin d) ℝ | M.PosSemidef}) ∩
      {M : Matrix (Fin d) (Fin d) ℝ | ∑ i : Fin d, M i i = (k : ℝ)} := by
    ext M
    simp [fantope_def, Matrix.trace, and_assoc]
  rw [heq]
  refine IsClosed.inter
    (isClosed_setOfPred_posSemidef.inter
      (isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)))
    (isClosed_eq ?_ continuous_const)
  exact continuous_sum_univ_fantope (fun i (M : Matrix (Fin d) (Fin d) ℝ) ↦ M i i)
    fun i ↦ continuous_id.matrix_elem i i

/-- The `k`-dimensional Fantope `fantope d k` is compact in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isCompact_fantope (d k : ℕ) : IsCompact (fantope d k) := by
  have hsub : fantope d k ⊆ Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦
      Set.Icc (-1 : ℝ) 1 := by
    intro M hM i _ j _
    exact abs_le.mp (abs_apply_le_one_of_mem_fantope hM i j)
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_fantope d k) hsub

/-- Nonemptiness criterion for `fantope d k`: `(fantope d k).Nonempty ↔ k ≤ d`. -/
theorem fantope_nonempty_iff (d k : ℕ) :
    (fantope d k).Nonempty ↔ k ≤ d := by
  constructor
  · rintro ⟨M, hM⟩
    have htr : (k : ℝ) = ∑ i : Fin d, M i i := (trace_of_mem_fantope hM).symm
    have hle : ∑ i : Fin d, M i i ≤ ∑ _ : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ diag_le_one_of_mem_fantope hM i
    have hcast : (k : ℝ) ≤ (d : ℝ) := by simpa [← htr] using hle
    exact_mod_cast hcast
  · intro hk
    obtain ⟨P, hP⟩ := (rankKProjectors_nonempty_iff d k).mpr hk
    exact ⟨P, rankKProjectors_subset_fantope d k hP⟩

/-- The initial Mirror-Prox Fantope iterate $M^0 = \frac{k}{d} I_d$. -/
@[expose] noncomputable def initFantopeMatrix (d k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  ((k : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equation for `initFantopeMatrix`. -/
theorem initFantopeMatrix_def (d k : ℕ) :
    initFantopeMatrix d k = ((k : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- For `0 < d` and `k ≤ d`, the scaled identity matrix `initFantopeMatrix d k` belongs to
`fantope d k`. -/
theorem initFantopeMatrix_mem_fantope {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    initFantopeMatrix d k ∈ fantope d k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hkd_le : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk
  have hdiv_nn : 0 ≤ (k : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg k) hd_pos.le
  have hdiv_le1 : (k : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hkd_le
  refine ⟨Matrix.PosSemidef.one.smul hdiv_nn, ?_, ?_⟩
  · have hsub : 1 - initFantopeMatrix d k =
        (1 - (k : ℝ) / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [initFantopeMatrix_def, sub_smul, one_smul]
    rw [hsub]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hdiv_le1)
  · rw [initFantopeMatrix_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hd_pos.ne']

/-- For `0 < k` and `k ≤ d`, `initFantopeMatrix d k` is strictly positive definite. -/
theorem initFantopeMatrix_posDef {d k : ℕ} (hk0 : 0 < k) (hk : k ≤ d) :
    (initFantopeMatrix d k).PosDef := by
  have hd : 0 < d := lt_of_lt_of_le hk0 hk
  have hpos : 0 < (k : ℝ) / (d : ℝ) :=
    div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hd)
  have heq : initFantopeMatrix d k = Matrix.diagonal (fun _ : Fin d ↦ (k : ℝ) / (d : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [initFantopeMatrix_def, hij]
  rw [heq]
  exact Matrix.PosDef.diagonal fun _ ↦ hpos

/-- For any sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W`, conjugating `M` by `W`
yields `Matrix.diagonal gam`. -/
theorem transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Preorder ι] {M W : Matrix ι ι ℝ} {gam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) :
    Wᵀ * M * W = Matrix.diagonal gam := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hW, _, hdecomp⟩
  have hWtW : Wᵀ * W = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hW
  rw [hdecomp]
  calc Wᵀ * (W * Matrix.diagonal gam * Wᵀ) * W
    _ = (Wᵀ * W) * Matrix.diagonal gam * (Wᵀ * W) := by simp [Matrix.mul_assoc]
    _ = Matrix.diagonal gam := by rw [hWtW, Matrix.one_mul, Matrix.mul_one]

/-- Every matrix admitting a sorted orthogonal eigendecomposition is symmetric. -/
theorem isSymm_of_isSortedEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {M W : Matrix ι ι ℝ} {gam : ι → ℝ} (heig : Matrix.IsSortedEigenDecomp M gam W) :
    M.IsSymm := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨_, _, hdecomp⟩
  rw [Matrix.IsSymm, hdecomp, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- For a sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W`, the trace of `M` equals
the sum of its eigenvalues `∑ i, gam i`. -/
theorem sum_eigenvalues_eq_trace_of_isSortedEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {M W : Matrix ι ι ℝ} {gam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) :
    ∑ i : ι, gam i = M.trace := by
  have hW : W ∈ Matrix.orthogonalGroup ι ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUUt : W * Wᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hW
  calc ∑ i : ι, gam i
    _ = (Matrix.diagonal gam).trace := (Matrix.trace_diagonal gam).symm
    _ = (Wᵀ * M * W).trace := by
      rw [← transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp heig]
    _ = M.trace := by
      rw [Matrix.trace_mul_comm (Wᵀ * M) W, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]

/-- For a sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W` of a positive-semidefinite
matrix `M`, every eigenvalue `gam i` is nonnegative. -/
theorem eigenvalues_nonneg_of_isSortedEigenDecomp_posSemidef {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Preorder ι] {M W : Matrix ι ι ℝ} {gam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) (hM : M.PosSemidef) (i : ι) :
    0 ≤ gam i := by
  have hdiag : (Matrix.diagonal gam).PosSemidef := by
    rw [← transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp heig]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same W
  simpa using hdiag.diag_nonneg (i := i)

/-- For a sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W`, the trace norm of `M`
equals the sum of absolute eigenvalues `∑ i, |gam i|`. -/
theorem traceNorm_eq_sum_abs_eigenvalues_of_isSortedEigenDecomp {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Preorder ι] {M W : Matrix ι ι ℝ} {gam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) :
    M.traceNorm = ∑ i : ι, |gam i| := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hW, _, hdecomp⟩
  have hWt : Wᵀ ∈ Matrix.unitaryGroup ι ℝ := by
    have hWtW : Wᵀ * W = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hW
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact hWtW
  conv_lhs => rw [hdecomp]
  rw [Matrix.traceNorm_mul_unitary _ ⟨Wᵀ, hWt⟩, Matrix.traceNorm_unitary_mul ⟨W, hW⟩,
    Matrix.traceNorm_diagonal]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- For a matrix `M` with sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W`, the
squared Frobenius norm `‖M‖ ^ 2` equals `∑ i, (gam i) ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq_of_isSortedEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {M W : Matrix ι ι ℝ} {gam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) :
    ‖M‖ ^ 2 = ∑ i, (gam i) ^ 2 := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hW, _, hdecomp⟩
  have hWtW : Wᵀ * W = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hW
  rw [← real_inner_self_eq_norm_sq, ← traceInner_def M M,
    traceInner_eq_trace_mul_of_isSymm (isSymm_of_isSortedEigenDecomp heig) M]
  have hMM : M * M = W * (Matrix.diagonal (fun i ↦ (gam i) ^ 2) * Wᵀ) := by
    rw [hdecomp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᵀ W, hWtW, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal gam),
      Matrix.diagonal_mul_diagonal]
    simp only [sq]
  rw [hMM, Matrix.trace_mul_comm W, Matrix.mul_assoc, hWtW, Matrix.mul_one,
    Matrix.trace_diagonal]

/-- For any `M ∈ fantope d k` with sorted eigendecomposition `Matrix.IsSortedEigenDecomp M gam W`,
every eigenvalue lies in `[0, 1]` and the eigenvalues sum to `k`. -/
theorem eigenvalues_mem_Icc_and_sum_of_mem_fantope {d k : ℕ}
    {M W : Matrix (Fin d) (Fin d) ℝ} {gam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp M gam W) (hM : M ∈ fantope d k) :
    (∀ i : Fin d, 0 ≤ gam i ∧ gam i ≤ 1) ∧ ∑ i : Fin d, gam i = (k : ℝ) := by
  have hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hdiag : Matrix.diagonal gam ∈ fantope d k := by
    rw [← transpose_mul_mul_eq_diagonal_of_isSortedEigenDecomp heig]
    exact orthogonal_conj_mem_fantope hM hW
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using diag_nonneg_of_mem_fantope hdiag i
  · simpa using diag_le_one_of_mem_fantope hdiag i
  · simpa [Matrix.trace] using trace_of_mem_fantope hdiag

/-- Expansion of `traceInner A M` in the eigenbasis of `A`: if
`Matrix.IsSortedEigenDecomp A lam U`, then `traceInner A M = ∑ i, lam i * (Uᵀ * M * U) i i`. -/
theorem traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Preorder ι] {A U M : Matrix ι ι ℝ} {lam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) :
    traceInner A M = ∑ i : ι, lam i * (Uᵀ * M * U) i i := by
  have hdecomp : A = U * Matrix.diagonal lam * Uᵀ := (Matrix.isSortedEigenDecomp_iff.mp heig).2.2
  rw [traceInner_eq_trace_mul_of_isSymm (isSymm_of_isSortedEigenDecomp heig) M]
  conv_lhs => rw [hdecomp]
  have hassoc : U * Matrix.diagonal lam * Uᵀ * M = U * (Matrix.diagonal lam * Uᵀ * M) := by
    simp [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm U (Matrix.diagonal lam * Uᵀ * M), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_assoc, Matrix.diagonal_mul]

private lemma sum_fin_castLE_eq_sum_filter_lt {d k : ℕ} (hk : k ≤ d) (f : Fin d → ℝ) :
    ∑ i : Fin k, f (Fin.castLE hk i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), f i := by
  have himg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨by rintro ⟨i, rfl⟩; exact i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hk hab]

private lemma card_filter_lt_eq {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter (fun i : Fin d ↦ i.1 < k)).card = k := by
  have himg : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun i : Fin d ↦ i.1 < k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨by rintro ⟨i, rfl⟩; exact i.2, fun hx ↦ ⟨⟨x.1, hx⟩, Fin.ext rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- **Ky Fan maximum principle on the Fantope** (`\label{eq: omega_star}`): for any
matrix `A` with sorted eigendecomposition `Matrix.IsSortedEigenDecomp A lam U`, any
`M ∈ fantope d k`, and `hk : k ≤ d`, the trace inner product satisfies
`traceInner A M ≤ ∑ i : Fin k, lam (Fin.castLE hk i)`. -/
theorem traceInner_le_sum_top_eigenvalues_of_mem_fantope {d k : ℕ}
    {A U M : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hM : M ∈ fantope d k) (hk : k ≤ d) :
    traceInner A M ≤ ∑ i : Fin k, lam (Fin.castLE hk i) := by
  rcases Matrix.isSortedEigenDecomp_iff.mp heig with ⟨hU, hanti, _⟩
  let D : Matrix (Fin d) (Fin d) ℝ := Uᵀ * M * U
  have hD : D ∈ fantope d k := orthogonal_conj_mem_fantope hM hU
  have hD_nn : ∀ i : Fin d, 0 ≤ D i i := diag_nonneg_of_mem_fantope hD
  have hD_le1 : ∀ i : Fin d, D i i ≤ 1 := diag_le_one_of_mem_fantope hD
  have hD_sum : ∑ i : Fin d, D i i = (k : ℝ) := trace_of_mem_fantope hD
  rw [traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp heig,
    sum_fin_castLE_eq_sum_filter_lt hk]
  change ∑ i : Fin d, lam i * D i i ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), lam i
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.cast_zero] at hD_sum
    have hD0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hD_nn i).mp hD_sum
    have hsum0 : ∑ i : Fin d, lam i * D i i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hD0 i (Finset.mem_univ i), mul_zero]
    simp [hsum0]
  let Fk : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 < k)
  let idx : Fin d := ⟨k - 1, by omega⟩
  let c : ℝ := lam idx
  have hcard : (Fk.card : ℝ) = (k : ℝ) := by exact_mod_cast card_filter_lt_eq hk
  have hshift : (∑ i : Fin d, lam i * D i i) - (Fk.card : ℝ) * c =
      ∑ i : Fin d, (lam i - c) * D i i := by
    rw [hcard, ← hD_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm_le : ∀ i : Fin d,
      (lam i - c) * D i i ≤ if i ∈ Fk then lam i - c else 0 := by
    intro i
    by_cases hi : i ∈ Fk
    · simp only [hi, ↓reduceIte]
      have hilt : i.1 < k := (Finset.mem_filter.mp hi).2
      have hile : i ≤ idx := Fin.mk_le_mk.mpr (by omega)
      have hdiff_nn : 0 ≤ lam i - c := sub_nonneg.mpr (hanti hile)
      nlinarith [hD_le1 i]
    · simp only [hi, ↓reduceIte]
      have hige : ¬ i.1 < k := fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      have hidx_le : idx ≤ i := Fin.mk_le_mk.mpr (by omega)
      have hdiff_np : lam i - c ≤ 0 := sub_nonpos.mpr (hanti hidx_le)
      exact mul_nonpos_of_nonpos_of_nonneg hdiff_np (hD_nn i)
  have hsum_le : ∑ i : Fin d, (lam i - c) * D i i ≤
      (∑ i ∈ Fk, lam i) - (Fk.card : ℝ) * c := by
    calc ∑ i : Fin d, (lam i - c) * D i i
      _ ≤ ∑ i : Fin d, (if i ∈ Fk then lam i - c else 0) :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ∑ i ∈ Fk, (lam i - c) := by simp
      _ = (∑ i ∈ Fk, lam i) - (Fk.card : ℝ) * c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Ky Fan attainment at `topKProjector k U`**: for any matrix `A` with sorted eigendecomposition
`Matrix.IsSortedEigenDecomp A lam U` and `hk : k ≤ d`, the rank-`k` projector `topKProjector k U`
onto the top `k` eigenvectors of `A` attains
`traceInner A (topKProjector k U) = ∑ i : Fin k, lam (Fin.castLE hk i)`. -/
theorem traceInner_topKProjector_eq_sum_top_eigenvalues {d k : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hk : k ≤ d) :
    traceInner A (topKProjector k U) = ∑ i : Fin k, lam (Fin.castLE hk i) := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  rw [traceInner_eq_sum_eigenvalues_mul_diag_of_isSortedEigenDecomp heig,
    sum_fin_castLE_eq_sum_filter_lt hk]
  have hconj : Uᵀ * topKProjector k U * U = topKDiag d k := by
    rw [topKProjector_def]
    calc Uᵀ * (U * topKDiag d k * Uᵀ) * U
      _ = (Uᵀ * U) * topKDiag d k * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = topKDiag d k := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  simp [topKDiag_def, Finset.sum_filter]

/-- Set-supremum Ky Fan identity on `fantope d k`:
$\sup_{M \in \mathcal{F}^k} \langle A, M \rangle = \sum_{i=1}^k \lambda_i(A)$. -/
theorem sSup_traceInner_fantope_eq_sum_top_eigenvalues {d k : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hk : k ≤ d) :
    sSup ((fun M ↦ traceInner A M) '' fantope d k) =
      ∑ i : Fin k, lam (Fin.castLE hk i) := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hP_mem : topKProjector k U ∈ fantope d k :=
    rankKProjectors_subset_fantope d k (topKProjector_mem_rankKProjectors hk hU)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨traceInner A (topKProjector k U), topKProjector k U, hP_mem, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩
    exact traceInner_le_sum_top_eigenvalues_of_mem_fantope heig hM hk
  · refine (traceInner_topKProjector_eq_sum_top_eigenvalues heig hk).symm.trans_le ?_
    refine le_csSup ?_ ⟨topKProjector k U, hP_mem, rfl⟩
    refine ⟨∑ i : Fin k, lam (Fin.castLE hk i), ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact traceInner_le_sum_top_eigenvalues_of_mem_fantope heig hM hk

/-- Set-supremum Ky Fan identity on `rankKProjectors d k`:
$\sup_{P \in \mathcal{P}^k} \langle A, P \rangle = \sum_{i=1}^k \lambda_i(A)$. -/
theorem sSup_traceInner_rankKProjectors_eq_sum_top_eigenvalues {d k : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp A lam U) (hk : k ≤ d) :
    sSup ((fun P ↦ traceInner A P) '' rankKProjectors d k) =
      ∑ i : Fin k, lam (Fin.castLE hk i) := by
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hP_mem : topKProjector k U ∈ rankKProjectors d k :=
    topKProjector_mem_rankKProjectors hk hU
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨traceInner A (topKProjector k U), topKProjector k U, hP_mem, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact traceInner_le_sum_top_eigenvalues_of_mem_fantope heig
      (rankKProjectors_subset_fantope d k hP) hk
  · refine (traceInner_topKProjector_eq_sum_top_eigenvalues heig hk).symm.trans_le ?_
    refine le_csSup ?_ ⟨topKProjector k U, hP_mem, rfl⟩
    refine ⟨∑ i : Fin k, lam (Fin.castLE hk i), ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    exact traceInner_le_sum_top_eigenvalues_of_mem_fantope heig
      (rankKProjectors_subset_fantope d k hP) hk

end FantopeAndKyFan

end Papers.arxiv_2505_00940
