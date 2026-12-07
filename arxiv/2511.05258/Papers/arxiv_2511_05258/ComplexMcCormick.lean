module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.PSDTensorDuality

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Complex McCormick Inequalities, Violating Branching, and Alternating Heuristic

Sections 4.1.3, 4.2, and 4.3 of *Convex semidefinite tensor optimization and quantum
entanglement* (`arXiv:2511.05258v1`):
- **Entry bounds (`thm.implication`, `eq.implieq`)**: `hermRealPart`, `hermImagPart`,
  `thm_implication`, `eq_implieq_of_cond3`, `typo_E'_not_isHermitian`.
- **Kronecker (`eq.zk`) & boxes**: `deltaIdx`, `hermKronReindex`, `eq_zk_kronecker`, `eq_zk_re`,
  `eq_zk_im`, `defaultRealBox`, `defaultImagBox`.
- **Aggregated McCormick (`eq.mccons`)**: `aggMcCormickValid`, `aggMcCormickValid_of_mem_eq`,
  `aggMcCormickValid_of_densitySet`, and `paperv2.tex:1059` counterexamples.
- **Violating branching (`eq.mcconsviolate`, Prop at Sec 4.2)**: `mcconsViolateTerm1..4`,
  `mcconsTotalViolation`, `0 < s ↔ ¬ aggMcCormickValid`, `paperv2.tex:1211` counterexamples,
  `prop_branch_infeasible_both`, `branchScore`.
- **Alternating heuristic (Sec 4.3)**: `contractExceptMode`,
  `inner_hermDensityProd_update_eq_contract`, `rankOne_min_densitySet`, `rankOne_max_densitySet`,
  `alternating_min_update_optimal`, `alternating_max_update_optimal`.

## Formalization Notes
1. **`paperv2.tex:1006`**: Uses non-Hermitian `[1, 1; -1, 1]` and prints `tr[Z' E]`. Using
   Hermitian PSD `!![1, Complex.I; -Complex.I, 1]` yields `U'_{11} + U'_{22} + 2 V'_{12}`.
2. **`paperv2.tex:1059`**: Repeats `under(u_A u_B) - over(v_A v_B)`, failing on
   `I₂ / 2 ⊗ I₂ / 2` (`1/4 ≤ 0`). Repaired `aggMcCormickValid` uses `overPair - underPair`.
3. **`paperv2.tex:1211`, `1215`**: `1211` repeats `1059` and uses `max` (false positives), and
   `1215` uses `max` (missed violations); `min` gives `0 < s ↔ ¬ aggMcCormickValid`.
4. **`paperv2.tex:1240–1245`**: `1240–1242` write `max` while `1245` takes the most negative
   eigenvalue (`min`, as in `(BSS)`). Both are formalized under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05258

open scoped ComplexOrder Kronecker

/-! ### Hermitian real/imaginary splitting and `thm.implication` -/

/-- Real part `U = hermRealPart Z` of a complex matrix `Z`. -/
def hermRealPart {n : Type*} (Z : Matrix n n ℂ) : Matrix n n ℝ := Matrix.of fun i j ↦ (Z i j).re

lemma hermRealPart_def {n : Type*} (Z : Matrix n n ℂ) :
    hermRealPart Z = Matrix.of fun i j ↦ (Z i j).re := by rfl

@[simp, grind =] lemma hermRealPart_apply {n : Type*} (Z : Matrix n n ℂ) (i j : n) :
    hermRealPart Z i j = (Z i j).re := by rfl

/-- Imaginary part `V = hermImagPart Z` of a complex matrix `Z`. -/
def hermImagPart {n : Type*} (Z : Matrix n n ℂ) : Matrix n n ℝ := Matrix.of fun i j ↦ (Z i j).im

lemma hermImagPart_def {n : Type*} (Z : Matrix n n ℂ) :
    hermImagPart Z = Matrix.of fun i j ↦ (Z i j).im := by rfl

@[simp, grind =] lemma hermImagPart_apply {n : Type*} (Z : Matrix n n ℂ) (i j : n) :
    hermImagPart Z i j = (Z i j).im := by rfl

/-- When `Z` is Hermitian, its real part `hermRealPart Z` is real symmetric. -/
theorem hermRealPart_isSymm {n : Type*} {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (hermRealPart Z).IsSymm := by
  ext i j
  simpa [hermRealPart_apply, Matrix.conjTranspose_apply] using
    (congrArg Complex.re (congrFun (congrFun hZ.eq j) i)).symm

/-- When `Z` is Hermitian, its imaginary part `hermImagPart Z` is real skew-symmetric. -/
theorem hermImagPart_transpose {n : Type*} {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) :
    (hermImagPart Z).transpose = -hermImagPart Z := by
  ext i j
  have him := congrArg Complex.im (congrFun (congrFun hZ.eq j) i)
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at him
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hermImagPart_apply]; linarith

/-- Diagonal imaginary entries of a Hermitian matrix vanish. -/
theorem hermImagPart_diag {n : Type*} {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (i : n) :
    hermImagPart Z i i = 0 := by
  have hii := congrFun (congrFun (hermImagPart_transpose hZ) i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hermImagPart_apply] at hii
  rw [hermImagPart_apply]; linarith

/-- Decomposition `Z = U + i V` of any complex matrix into real and imaginary parts. -/
theorem eq_hermRealPart_add_I_smul_hermImagPart {n : Type*} (Z : Matrix n n ℂ) :
    Z = (hermRealPart Z).map Complex.ofReal +
      Complex.I • (hermImagPart Z).map Complex.ofReal := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, hermRealPart_apply,
    hermImagPart_apply, smul_eq_mul]; rw [mul_comm, Complex.re_add_im]

/-- Condition 1 of `thm.implication`: `Z` is a density matrix (`Z ⪰ 0` and `tr(Z) = 1`). -/
def cond1 {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) : Prop := Z.PosSemidef ∧ Z.trace = 1

@[simp, grind =] lemma cond1_iff {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} :
    cond1 Z ↔ Z.PosSemidef ∧ Z.trace = 1 := by rfl

/-- Condition 2 of `thm.implication`: `0 ⪯ Z ⪯ I`. -/
def cond2 {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) : Prop := Z.PosSemidef ∧ (1 - Z).PosSemidef

@[simp, grind =] lemma cond2_iff {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} :
    cond2 Z ↔ Z.PosSemidef ∧ (1 - Z).PosSemidef := by rfl

/-- Condition 3 of `thm.implication`: every `2 × 2` principal submatrix of `Z` and `I - Z` is
positive semidefinite. -/
def cond3 {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ a b : Fin d,
    (Z.submatrix ![a, b] ![a, b]).PosSemidef ∧ ((1 - Z).submatrix ![a, b] ![a, b]).PosSemidef

@[simp, grind =] lemma cond3_iff {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} :
    cond3 Z ↔ ∀ a b : Fin d, (Z.submatrix ![a, b] ![a, b]).PosSemidef ∧
      ((1 - Z).submatrix ![a, b] ![a, b]).PosSemidef := by rfl

/-- Condition 4 of `thm.implication`: entrywise `[0, 1]` real diagonal, zero imaginary diagonal,
and `[-1, 1]` off-diagonal bounds. -/
def cond4 {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ a b : Fin d, 0 ≤ (Z a a).re ∧ (Z a a).re ≤ 1 ∧ (Z a a).im = 0 ∧
    (a ≠ b → -1 ≤ (Z a b).re ∧ (Z a b).re ≤ 1 ∧ -1 ≤ (Z a b).im ∧ (Z a b).im ≤ 1)

@[simp, grind =] lemma cond4_iff {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} :
    cond4 Z ↔ ∀ a b : Fin d, 0 ≤ (Z a a).re ∧ (Z a a).re ≤ 1 ∧ (Z a a).im = 0 ∧
      (a ≠ b → -1 ≤ (Z a b).re ∧ (Z a b).re ≤ 1 ∧ -1 ≤ (Z a b).im ∧ (Z a b).im ≤ 1) := by rfl

/-- Implication `1 → 2` of `thm.implication`: every density matrix satisfies `0 ⪯ Z ⪯ I`. -/
theorem cond1_imp_cond2 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond1 Z) : cond2 Z := by
  rw [cond1_iff] at h; rw [cond2_iff]; refine ⟨h.1, ?_⟩
  have hHerm := h.1.isHermitian
  have htr_re : ∑ j : Fin d, hHerm.eigenvalues j = 1 := by
    have htr := hHerm.trace_eq_sum_eigenvalues; rw [h.2] at htr
    simpa using (congrArg Complex.re htr).symm
  have h1 := hHerm.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : ℂ)
  rw [one_smul, Unitary.conjStarAlgAut_apply] at h1; rw [h1]
  refine (Matrix.PosSemidef.diagonal fun j ↦ ?_).mul_mul_conjTranspose_same _
  have heig : hHerm.eigenvalues j ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ h.1.eigenvalues_nonneg k) (Finset.mem_univ j)).trans_eq
      htr_re
  simpa [Pi.zero_apply, one_mul] using (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr heig)

/-- Implication `2 → 3` of `thm.implication`: `0 ⪯ Z ⪯ I` passes to `2 × 2` submatrices. -/
theorem cond2_imp_cond3 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond2 Z) : cond3 Z := by
  rw [cond2_iff] at h; rw [cond3_iff]
  exact fun a b ↦ ⟨h.1.submatrix ![a, b], h.2.submatrix ![a, b]⟩

/-- Diagonal bounds implied by `cond3`. -/
theorem cond3_diag_bounds {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond3 Z) (a : Fin d) :
    0 ≤ (Z a a).re ∧ (Z a a).re ≤ 1 ∧ (Z a a).im = 0 := by
  rw [cond3_iff] at h
  obtain ⟨hre0, him0⟩ := RCLike.nonneg_iff.mp
    (by simpa [Matrix.submatrix_apply] using (h a a).1.diag_nonneg (i := 0) : (0 : ℂ) ≤ Z a a)
  obtain ⟨hre1, _⟩ := RCLike.nonneg_iff.mp (by
    simpa [Matrix.submatrix_apply] using (h a a).2.diag_nonneg (i := 0) : (0 : ℂ) ≤ (1 - Z) a a)
  change 0 ≤ (Z a a).re at hre0; change (Z a a).im = 0 at him0
  change 0 ≤ ((1 - Z) a a).re at hre1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hre1
  exact ⟨hre0, by linarith, him0⟩

/-- Sharp `2 × 2` off-diagonal bounds `eq.implieq` derived from `cond3` using Hermitian PSD test
matrices `E = !![1, 1; 1, 1]` and `E' = !![1, Complex.I; -Complex.I, 1]`. -/
theorem eq_implieq_of_cond3 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond3 Z) {a b : Fin d}
    (hab : a ≠ b) :
    -((Z a a).re + (Z b b).re) / 2 ≤ (Z a b).re ∧
      (Z a b).re ≤ (2 - ((Z a a).re + (Z b b).re)) / 2 ∧
      -((Z a a).re + (Z b b).re) / 2 ≤ (Z a b).im ∧
      (Z a b).im ≤ (2 - ((Z a a).re + (Z b b).re)) / 2 := by
  rw [cond3_iff] at h; obtain ⟨hZ', h1Z'⟩ := h a b
  let Z' : Matrix (Fin 2) (Fin 2) ℂ := Z.submatrix ![a, b] ![a, b]
  have h1Z'_eq : (1 - Z).submatrix ![a, b] ![a, b] = 1 - Z' := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;> simp [Z', Matrix.one_apply, hab, hab.symm]
  rw [h1Z'_eq] at h1Z'
  have hba : Z b a = star (Z a b) := by
    have h01 := congrFun (congrFun hZ'.isHermitian.eq 1) 0
    change star (Z a b) = Z b a at h01; exact h01.symm
  let vE : Fin 2 → ℂ := ![1, 1]; let vE' : Fin 2 → ℂ := ![1, -Complex.I]
  have hbound (v : Fin 2 → ℂ) (hv2 : (v 0 * star (v 0) + v 1 * star (v 1)).re = 2) :
      0 ≤ Matrix.hermTraceInner Z' (Matrix.vecMulVec v (star v)) ∧
        Matrix.hermTraceInner Z' (Matrix.vecMulVec v (star v)) ≤ 2 := by
    have hpsd := Matrix.posSemidef_vecMulVec_self_star v
    have h1 := h1Z'.hermTraceInner_nonneg hpsd
    rw [Matrix.hermTraceInner_sub_left, Matrix.hermTraceInner_def, Matrix.one_mul,
      Matrix.trace, Fin.sum_univ_two] at h1
    simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, hv2] at h1
    exact ⟨hZ'.hermTraceInner_nonneg hpsd, by linarith⟩
  have hE_tr : Matrix.hermTraceInner Z' (Matrix.vecMulVec vE (star vE)) =
      (Z a a).re + (Z b b).re + 2 * (Z a b).re := by
    rw [Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      RCLike.star_def, map_one, mul_one, Z', vE, hba, Complex.add_re, Complex.conj_re]; ring
  have hE'_tr : Matrix.hermTraceInner Z' (Matrix.vecMulVec vE' (star vE')) =
      (Z a a).re + (Z b b).re + 2 * (Z a b).im := by
    rw [Matrix.hermTraceInner_def, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply,
      Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      RCLike.star_def, map_one, map_neg, Complex.conj_I, neg_neg, mul_one, one_mul, neg_mul,
      Complex.I_mul_I, Z', vE', hba, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
  obtain ⟨hE0, hE2⟩ := hbound vE (by simp [vE]; norm_num)
  obtain ⟨hE'0, hE'2⟩ := hbound vE' (by simp [vE']; norm_num)
  rw [hE_tr] at hE0 hE2; rw [hE'_tr] at hE'0 hE'2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Implication `3 → 4` of `thm.implication`: `cond3 Z` implies the entrywise bounds `cond4 Z`.
-/
theorem cond3_imp_cond4 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond3 Z) : cond4 Z := by
  rw [cond4_iff]; intro a b
  obtain ⟨ha0, ha1, haim⟩ := cond3_diag_bounds h a; obtain ⟨hb0, hb1, _⟩ := cond3_diag_bounds h b
  exact ⟨ha0, ha1, haim, fun hab ↦ by
    obtain ⟨_, _, _, _⟩ := eq_implieq_of_cond3 h hab
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Full chain `1 → 2 → 3 → 4` of Theorem `thm.implication`. -/
theorem thm_implication {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℂ) :
    (cond1 Z → cond2 Z) ∧ (cond2 Z → cond3 Z) ∧ (cond3 Z → cond4 Z) :=
  ⟨cond1_imp_cond2, cond2_imp_cond3, cond3_imp_cond4⟩

/-- Erratum verification: the matrix `!![1, 1; -1, 1]` is not Hermitian. -/
theorem typo_E'_not_isHermitian : ¬ (!![(1 : ℂ), 1; -1, 1]).IsHermitian := by
  intro h; have h01 := congrFun (congrFun h.eq 0) 1
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h01; norm_num at h01

/-! ### Complex Kronecker expansion (`eq.zk`) and default boxes -/

/-- Flattening equivalence `δ(i_A, i_B) = i_A * d_B + i_B`. -/
def deltaIdx (d_A d_B : ℕ) : Fin d_A × Fin d_B ≃ Fin (d_A * d_B) := finProdFinEquiv

lemma deltaIdx_def (d_A d_B : ℕ) : deltaIdx d_A d_B = finProdFinEquiv := by rfl

@[simp, grind =] lemma deltaIdx_val (d_A d_B : ℕ) (i : Fin d_A) (j : Fin d_B) :
    (deltaIdx d_A d_B (i, j)).1 = i.1 * d_B + j.1 := by
  rw [deltaIdx_def]; change (j : ℕ) + d_B * (i : ℕ) = _; ring

@[simp, grind =] lemma deltaIdx_symm_apply (d_A d_B : ℕ) (p : Fin (d_A * d_B)) :
    (deltaIdx d_A d_B).symm p = (p.divNat, p.modNat) := by rfl

/-- Hermitian Kronecker product `Z_A ⊗ₖ Z_B` reindexed via `deltaIdx d_A d_B`. -/
def hermKronReindex {d_A d_B : ℕ} (Z_A : Matrix.HermFrobenius (Fin d_A))
    (Z_B : Matrix.HermFrobenius (Fin d_B)) : Matrix.HermFrobenius (Fin (d_A * d_B)) :=
  Matrix.HermFrobenius.ofIsHermitian
    ((Z_A.toMatrix ⊗ₖ Z_B.toMatrix).submatrix (deltaIdx d_A d_B).symm (deltaIdx d_A d_B).symm)
    ((Z_A.isHermitian_toMatrix.kronecker Z_B.isHermitian_toMatrix).submatrix _)

lemma toMatrix_hermKronReindex {d_A d_B : ℕ} (Z_A : Matrix.HermFrobenius (Fin d_A))
    (Z_B : Matrix.HermFrobenius (Fin d_B)) :
    (hermKronReindex Z_A Z_B).toMatrix = (Z_A.toMatrix ⊗ₖ Z_B.toMatrix).submatrix
      (deltaIdx d_A d_B).symm (deltaIdx d_A d_B).symm := by rfl

@[simp, grind =] lemma toMatrix_hermKronReindex_deltaIdx {d_A d_B : ℕ}
    (Z_A : Matrix.HermFrobenius (Fin d_A)) (Z_B : Matrix.HermFrobenius (Fin d_B))
    (i_A j_A : Fin d_A) (i_B j_B : Fin d_B) :
    (hermKronReindex Z_A Z_B).toMatrix (deltaIdx d_A d_B (i_A, i_B))
      (deltaIdx d_A d_B (j_A, j_B)) = Z_A.toMatrix i_A j_A * Z_B.toMatrix i_B j_B := by
  simp [toMatrix_hermKronReindex, Matrix.submatrix_apply]

/-- Kronecker product of two density matrices is a density matrix under `hermKronReindex`. -/
theorem hermKronReindex_mem_densitySet {d_A d_B : ℕ} {Z_A : Matrix.HermFrobenius (Fin d_A)}
    {Z_B : Matrix.HermFrobenius (Fin d_B)} (hA : Z_A ∈ densitySet (Fin d_A))
    (hB : Z_B ∈ densitySet (Fin d_B)) :
    hermKronReindex Z_A Z_B ∈ densitySet (Fin (d_A * d_B)) := by
  refine ⟨?_, ?_⟩
  · rw [toMatrix_hermKronReindex, Matrix.posSemidef_submatrix_equiv]; exact hA.1.kronecker hB.1
  · rw [toMatrix_hermKronReindex, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp (deltaIdx d_A d_B).symm
      fun q : Fin d_A × Fin d_B ↦ (Z_A.toMatrix ⊗ₖ Z_B.toMatrix) q q]
    change (Z_A.toMatrix ⊗ₖ Z_B.toMatrix).trace = 1
    rw [Matrix.trace_kronecker, hA.2, hB.2, mul_one]

/-- Real and imaginary parts of `eq.zk` directly on `Z_A ⊗ₖ Z_B`. -/
theorem eq_zk_kronecker {m n : Type*} (Z_A : Matrix m m ℂ) (Z_B : Matrix n n ℂ)
    (i_A j_A : m) (i_B j_B : n) :
    ((Z_A ⊗ₖ Z_B) (i_A, i_B) (j_A, j_B)).re =
      (Z_A i_A j_A).re * (Z_B i_B j_B).re - (Z_A i_A j_A).im * (Z_B i_B j_B).im ∧
      ((Z_A ⊗ₖ Z_B) (i_A, i_B) (j_A, j_B)).im =
        (Z_A i_A j_A).im * (Z_B i_B j_B).re + (Z_A i_A j_A).re * (Z_B i_B j_B).im := by
  rw [Matrix.kronecker_apply, Complex.mul_re, Complex.mul_im]; exact ⟨rfl, by ring⟩

/-- Real part of `eq.zk` under `deltaIdx`. -/
theorem eq_zk_re {d_A d_B : ℕ} (Z_A : Matrix.HermFrobenius (Fin d_A))
    (Z_B : Matrix.HermFrobenius (Fin d_B)) (i_A j_A : Fin d_A) (i_B j_B : Fin d_B) :
    ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx d_A d_B (i_A, i_B))
      (deltaIdx d_A d_B (j_A, j_B))).re =
      (Z_A.toMatrix i_A j_A).re * (Z_B.toMatrix i_B j_B).re -
        (Z_A.toMatrix i_A j_A).im * (Z_B.toMatrix i_B j_B).im := by
  rw [toMatrix_hermKronReindex_deltaIdx, Complex.mul_re]

/-- Imaginary part of `eq.zk` under `deltaIdx`. -/
theorem eq_zk_im {d_A d_B : ℕ} (Z_A : Matrix.HermFrobenius (Fin d_A))
    (Z_B : Matrix.HermFrobenius (Fin d_B)) (i_A j_A : Fin d_A) (i_B j_B : Fin d_B) :
    ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx d_A d_B (i_A, i_B))
      (deltaIdx d_A d_B (j_A, j_B))).im =
      (Z_A.toMatrix i_A j_A).im * (Z_B.toMatrix i_B j_B).re +
        (Z_A.toMatrix i_A j_A).re * (Z_B.toMatrix i_B j_B).im := by
  rw [toMatrix_hermKronReindex_deltaIdx, Complex.mul_im]; ring

/-- Default interval box `[0, 1]` (diagonal) / `[-1, 1]` (off-diagonal) for real entries. -/
def defaultRealBox {d : ℕ} (i j : Fin d) : IntervalBox :=
  if i = j then IntervalBox.unitBox else IntervalBox.symmUnitBox

lemma defaultRealBox_def {d : ℕ} (i j : Fin d) :
    defaultRealBox i j = if i = j then IntervalBox.unitBox else IntervalBox.symmUnitBox := by rfl

@[simp, grind =] lemma defaultRealBox_diag {d : ℕ} (i : Fin d) :
    defaultRealBox i i = IntervalBox.unitBox := by
  rw [defaultRealBox_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp, grind =] lemma defaultRealBox_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    defaultRealBox i j = IntervalBox.symmUnitBox := by
  rw [defaultRealBox_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

/-- Default interval box `[0, 0]` (diagonal) / `[-1, 1]` (off-diagonal) for imaginary entries. -/
def defaultImagBox {d : ℕ} (i j : Fin d) : IntervalBox :=
  if i = j then IntervalBox.zeroBox else IntervalBox.symmUnitBox

lemma defaultImagBox_def {d : ℕ} (i j : Fin d) :
    defaultImagBox i j = if i = j then IntervalBox.zeroBox else IntervalBox.symmUnitBox := by rfl

@[simp, grind =] lemma defaultImagBox_diag {d : ℕ} (i : Fin d) :
    defaultImagBox i i = IntervalBox.zeroBox := by
  rw [defaultImagBox_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp, grind =] lemma defaultImagBox_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    defaultImagBox i j = IntervalBox.symmUnitBox := by
  rw [defaultImagBox_def, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

/-- Every matrix satisfying `cond4` has real parts in `defaultRealBox i j`. -/
theorem re_mem_defaultRealBox_of_cond4 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond4 Z)
    (i j : Fin d) : (defaultRealBox i j).mem (Z i j).re := by
  rw [cond4_iff] at h; by_cases hij : i = j
  · subst hij; simpa [IntervalBox.mem_iff] using ⟨(h i i).1, (h i i).2.1⟩
  · simpa [hij, IntervalBox.mem_iff] using ⟨((h i j).2.2.2 hij).1, ((h i j).2.2.2 hij).2.1⟩

/-- Every matrix satisfying `cond4` has imaginary parts in `defaultImagBox i j`. -/
theorem im_mem_defaultImagBox_of_cond4 {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℂ} (h : cond4 Z)
    (i j : Fin d) : (defaultImagBox i j).mem (Z i j).im := by
  rw [cond4_iff] at h; by_cases hij : i = j
  · subst hij; have him := (h i i).2.2.1; simpa [IntervalBox.mem_iff] using ⟨him.ge, him.le⟩
  · simpa [hij, IntervalBox.mem_iff] using ⟨((h i j).2.2.2 hij).2.2.1, ((h i j).2.2.2 hij).2.2.2⟩

/-- Every density matrix `Z ∈ densitySet (Fin d)` has real parts inside `defaultRealBox`. -/
theorem re_mem_defaultRealBox_of_mem_densitySet {d : ℕ} {Z : Matrix.HermFrobenius (Fin d)}
    (hZ : Z ∈ densitySet (Fin d)) (i j : Fin d) : (defaultRealBox i j).mem (Z.toMatrix i j).re :=
  re_mem_defaultRealBox_of_cond4 (cond3_imp_cond4 (cond2_imp_cond3 (cond1_imp_cond2 hZ))) i j

/-- Every density matrix `Z ∈ densitySet (Fin d)` has imaginary parts inside `defaultImagBox`. -/
theorem im_mem_defaultImagBox_of_mem_densitySet {d : ℕ} {Z : Matrix.HermFrobenius (Fin d)}
    (hZ : Z ∈ densitySet (Fin d)) (i j : Fin d) : (defaultImagBox i j).mem (Z.toMatrix i j).im :=
  im_mem_defaultImagBox_of_cond4 (cond3_imp_cond4 (cond2_imp_cond3 (cond1_imp_cond2 hZ))) i j

/-! ### Aggregated McCormick inequalities (`eq.mccons`) and `L1059` counterexample -/

private lemma underPair_apply (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
    IntervalBox.underPair B₁ B₂ x y i = if i = 0 then B₂.hi * x + B₁.hi * y - B₁.hi * B₂.hi
      else B₂.lo * x + B₁.lo * y - B₁.lo * B₂.lo := by fin_cases i <;> rfl

private lemma overPair_apply (B₁ B₂ : IntervalBox) (x y : ℝ) (i : Fin 2) :
    IntervalBox.overPair B₁ B₂ x y i = if i = 0 then B₂.lo * x + B₁.hi * y - B₁.hi * B₂.lo
      else B₂.hi * x + B₁.lo * y - B₁.lo * B₂.hi := by fin_cases i <;> rfl

/-- Repaired aggregated McCormick inequalities `eq.mccons`, using `overPair` for `u_A u_B` and
`underPair` for `v_A v_B` in the upper bound on `μ_{AB}`. -/
def aggMcCormickValid (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) : Prop :=
  (∀ i j : Fin 2,
    IntervalBox.underPair BuA BuB uA uB i - IntervalBox.overPair BvA BvB vA vB j ≤ μAB) ∧
  (∀ i j : Fin 2,
    μAB ≤ IntervalBox.overPair BuA BuB uA uB i - IntervalBox.underPair BvA BvB vA vB j) ∧
  (∀ i j : Fin 2,
    IntervalBox.underPair BuA BvB uA vB i + IntervalBox.underPair BvA BuB vA uB j ≤ νAB) ∧
  (∀ i j : Fin 2,
    νAB ≤ IntervalBox.overPair BuA BvB uA vB i + IntervalBox.overPair BvA BuB vA uB j)

@[simp, grind =] lemma aggMcCormickValid_iff (BuA BuB BvA BvB : IntervalBox)
    (uA uB vA vB μAB νAB : ℝ) :
    aggMcCormickValid BuA BuB BvA BvB uA uB vA vB μAB νAB ↔
      ((∀ i j : Fin 2, IntervalBox.underPair BuA BuB uA uB i -
        IntervalBox.overPair BvA BvB vA vB j ≤ μAB) ∧
      (∀ i j : Fin 2, μAB ≤ IntervalBox.overPair BuA BuB uA uB i -
        IntervalBox.underPair BvA BvB vA vB j) ∧
      (∀ i j : Fin 2, IntervalBox.underPair BuA BvB uA vB i +
        IntervalBox.underPair BvA BuB vA uB j ≤ νAB) ∧
      (∀ i j : Fin 2, νAB ≤ IntervalBox.overPair BuA BvB uA vB i +
        IntervalBox.overPair BvA BuB vA uB j)) := by rfl

/-- Soundness of repaired `aggMcCormickValid` whenever each scalar lies in its box and
`μ_{AB} = u_A u_B - v_A v_B`, `ν_{AB} = v_A u_B + u_A v_B`. -/
theorem aggMcCormickValid_of_mem_eq {BuA BuB BvA BvB : IntervalBox} {uA uB vA vB μAB νAB : ℝ}
    (huA : BuA.mem uA) (huB : BuB.mem uB) (hvA : BvA.mem vA) (hvB : BvB.mem vB)
    (hμ : μAB = uA * uB - vA * vB) (hν : νAB = vA * uB + uA * vB) :
    aggMcCormickValid BuA BuB BvA BvB uA uB vA vB μAB νAB := by
  rw [aggMcCormickValid_iff]; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · linarith [IntervalBox.underEst_le_mul huA huB i, IntervalBox.mul_le_overEst hvA hvB j]
  · linarith [IntervalBox.mul_le_overEst huA huB i, IntervalBox.underEst_le_mul hvA hvB j]
  · linarith [IntervalBox.underEst_le_mul huA hvB i, IntervalBox.underEst_le_mul hvA huB j]
  · linarith [IntervalBox.mul_le_overEst huA hvB i, IntervalBox.mul_le_overEst hvA huB j]

/-- Soundness of repaired `aggMcCormickValid` for Kronecker products of density matrices under
default boxes `defaultRealBox` and `defaultImagBox`. -/
theorem aggMcCormickValid_of_densitySet {d_A d_B : ℕ} {Z_A : Matrix.HermFrobenius (Fin d_A)}
    {Z_B : Matrix.HermFrobenius (Fin d_B)} (hA : Z_A ∈ densitySet (Fin d_A))
    (hB : Z_B ∈ densitySet (Fin d_B)) (i_A j_A : Fin d_A) (i_B j_B : Fin d_B) :
    aggMcCormickValid (defaultRealBox i_A j_A) (defaultRealBox i_B j_B)
      (defaultImagBox i_A j_A) (defaultImagBox i_B j_B)
      (Z_A.toMatrix i_A j_A).re (Z_B.toMatrix i_B j_B).re
      (Z_A.toMatrix i_A j_A).im (Z_B.toMatrix i_B j_B).im
      ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx d_A d_B (i_A, i_B))
        (deltaIdx d_A d_B (j_A, j_B))).re
      ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx d_A d_B (i_A, i_B))
        (deltaIdx d_A d_B (j_A, j_B))).im :=
  aggMcCormickValid_of_mem_eq (re_mem_defaultRealBox_of_mem_densitySet hA i_A j_A)
    (re_mem_defaultRealBox_of_mem_densitySet hB i_B j_B)
    (im_mem_defaultImagBox_of_mem_densitySet hA i_A j_A)
    (im_mem_defaultImagBox_of_mem_densitySet hB i_B j_B)
    (eq_zk_re Z_A Z_B i_A j_A i_B j_B) (eq_zk_im Z_A Z_B i_A j_A i_B j_B)

/-- Verbatim un-repaired upper-bound McCormick inequality
`μ_{AB} ≤ underPair(u_A, u_B) - overPair(v_A, v_B)`. -/
def verbatimMcCormick1059 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) : Prop :=
  ∀ i j : Fin 2,
    μAB ≤ IntervalBox.underPair BuA BuB uA uB i - IntervalBox.overPair BvA BvB vA vB j

@[simp, grind =] lemma verbatimMcCormick1059_iff (BuA BuB BvA BvB : IntervalBox)
    (uA uB vA vB μAB : ℝ) : verbatimMcCormick1059 BuA BuB BvA BvB uA uB vA vB μAB ↔
      ∀ i j : Fin 2, μAB ≤ IntervalBox.underPair BuA BuB uA uB i -
        IntervalBox.overPair BvA BvB vA vB j := by rfl

/-- Counterexample refuting `verbatimMcCormick1059` on `unitBox`, `zeroBox` at
`u_A = u_B = 1/2, v_A = v_B = 0, μ_{AB} = 1/4`. -/
theorem not_verbatimMcCormick1059_unitBox_half :
    ¬ verbatimMcCormick1059 IntervalBox.unitBox IntervalBox.unitBox IntervalBox.zeroBox
      IntervalBox.zeroBox (1 / 2) (1 / 2) 0 0 (1 / 4) := by
  rw [verbatimMcCormick1059_iff]; intro h; have h00 := h 0 0
  simp only [underPair_apply, overPair_apply, ↓reduceIte, IntervalBox.hi_unitBox,
    IntervalBox.lo_zeroBox, IntervalBox.hi_zeroBox] at h00; norm_num at h00

/-- Density-matrix counterexample refuting `verbatimMcCormick1059` on `Z_A = Z_B = I₂ / 2`
while confirming repaired `aggMcCormickValid` holds. -/
theorem exists_densitySet_not_verbatimMcCormick1059 :
    ∃ (Z_A Z_B : Matrix.HermFrobenius (Fin 2)),
      Z_A ∈ densitySet (Fin 2) ∧ Z_B ∈ densitySet (Fin 2) ∧
        aggMcCormickValid (@defaultRealBox 2 0 0) (@defaultRealBox 2 0 0)
          (@defaultImagBox 2 0 0) (@defaultImagBox 2 0 0)
          (Z_A.toMatrix 0 0).re (Z_B.toMatrix 0 0).re (Z_A.toMatrix 0 0).im (Z_B.toMatrix 0 0).im
          ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx 2 2 (0, 0)) (deltaIdx 2 2 (0, 0))).re
          ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx 2 2 (0, 0)) (deltaIdx 2 2 (0, 0))).im ∧
        ¬ verbatimMcCormick1059 (@defaultRealBox 2 0 0) (@defaultRealBox 2 0 0)
          (@defaultImagBox 2 0 0) (@defaultImagBox 2 0 0)
          (Z_A.toMatrix 0 0).re (Z_B.toMatrix 0 0).re (Z_A.toMatrix 0 0).im (Z_B.toMatrix 0 0).im
          ((hermKronReindex Z_A Z_B).toMatrix (deltaIdx 2 2 (0, 0))
            (deltaIdx 2 2 (0, 0))).re := by
  let Z : Matrix.HermFrobenius (Fin 2) :=
    (1 / 2 : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
  have hZ : Z ∈ densitySet (Fin 2) := ⟨Matrix.PosSemidef.one.smul (by norm_num), by
    change ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 1
    simp [Matrix.trace_smul, Complex.real_smul]⟩
  have hre : (Z.toMatrix 0 0).re = 1 / 2 := by simp [Z]
  have him : (Z.toMatrix 0 0).im = 0 := by simp [Z]
  refine ⟨Z, Z, hZ, hZ, aggMcCormickValid_of_densitySet hZ hZ 0 0 0 0, ?_⟩
  rw [show ((hermKronReindex Z Z).toMatrix (deltaIdx 2 2 (0, 0)) (deltaIdx 2 2 (0, 0))).re =
    1 / 4 by rw [eq_zk_re, hre, him]; norm_num, hre, him]
  simpa using not_verbatimMcCormick1059_unitBox_half

/-! ### Branching violation terms (`eq.mcconsviolate`), Proposition `L1221`, and score -/

/-- Violation term for the lower bound on `μ_{AB}` in `eq.mcconsviolate`. -/
def mcconsViolateTerm1 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) : ℝ :=
  max ((Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.underPair BuA BuB uA uB p.1 - IntervalBox.overPair BvA BvB vA vB p.2) - μAB) 0

lemma mcconsViolateTerm1_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) :
    mcconsViolateTerm1 BuA BuB BvA BvB uA uB vA vB μAB = max ((Finset.univ.sup'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.underPair BuA BuB uA uB p.1 -
        IntervalBox.overPair BvA BvB vA vB p.2) - μAB) 0 := by rfl

/-- Repaired violation term for the upper bound on `μ_{AB}` in `eq.mcconsviolate`. -/
def mcconsViolateTerm2 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) : ℝ :=
  max (μAB - Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.overPair BuA BuB uA uB p.1 - IntervalBox.underPair BvA BvB vA vB p.2) 0

lemma mcconsViolateTerm2_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) :
    mcconsViolateTerm2 BuA BuB BvA BvB uA uB vA vB μAB = max (μAB - Finset.univ.inf'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.overPair BuA BuB uA uB p.1 -
        IntervalBox.underPair BvA BvB vA vB p.2) 0 := by rfl

/-- Violation term for the lower bound on `ν_{AB}` in `eq.mcconsviolate`. -/
def mcconsViolateTerm3 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB νAB : ℝ) : ℝ :=
  max ((Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.underPair BuA BvB uA vB p.1 + IntervalBox.underPair BvA BuB vA uB p.2) - νAB) 0

lemma mcconsViolateTerm3_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB νAB : ℝ) :
    mcconsViolateTerm3 BuA BuB BvA BvB uA uB vA vB νAB = max ((Finset.univ.sup'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.underPair BuA BvB uA vB p.1 +
        IntervalBox.underPair BvA BuB vA uB p.2) - νAB) 0 := by rfl

/-- Repaired violation term for the upper bound on `ν_{AB}` in `eq.mcconsviolate`. -/
def mcconsViolateTerm4 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB νAB : ℝ) : ℝ :=
  max (νAB - Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.overPair BuA BvB uA vB p.1 + IntervalBox.overPair BvA BuB vA uB p.2) 0

lemma mcconsViolateTerm4_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB νAB : ℝ) :
    mcconsViolateTerm4 BuA BuB BvA BvB uA uB vA vB νAB = max (νAB - Finset.univ.inf'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.overPair BuA BvB uA vB p.1 +
        IntervalBox.overPair BvA BuB vA uB p.2) 0 := by rfl

/-- Total McCormick violation score `s = s_1 + s_2 + s_3 + s_4` for a subnode. -/
def mcconsTotalViolation (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) : ℝ :=
  mcconsViolateTerm1 BuA BuB BvA BvB uA uB vA vB μAB +
    mcconsViolateTerm2 BuA BuB BvA BvB uA uB vA vB μAB +
    mcconsViolateTerm3 BuA BuB BvA BvB uA uB vA vB νAB +
    mcconsViolateTerm4 BuA BuB BvA BvB uA uB vA vB νAB

lemma mcconsTotalViolation_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) :
    mcconsTotalViolation BuA BuB BvA BvB uA uB vA vB μAB νAB =
      mcconsViolateTerm1 BuA BuB BvA BvB uA uB vA vB μAB +
        mcconsViolateTerm2 BuA BuB BvA BvB uA uB vA vB μAB +
        mcconsViolateTerm3 BuA BuB BvA BvB uA uB vA vB νAB +
        mcconsViolateTerm4 BuA BuB BvA BvB uA uB vA vB νAB := by rfl

/-- `mcconsTotalViolation` is always nonnegative. -/
theorem mcconsTotalViolation_nonneg (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) :
    0 ≤ mcconsTotalViolation BuA BuB BvA BvB uA uB vA vB μAB νAB :=
  add_nonneg (add_nonneg (add_nonneg (le_max_right _ 0) (le_max_right _ 0))
    (le_max_right _ 0)) (le_max_right _ 0)

/-- Exact equivalence between strictly positive total violation `0 < s` and infeasibility of the
reference point for `aggMcCormickValid`. -/
theorem mcconsTotalViolation_pos_iff_not_aggMcCormickValid
    (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) :
    0 < mcconsTotalViolation BuA BuB BvA BvB uA uB vA vB μAB νAB ↔
      ¬ aggMcCormickValid BuA BuB BvA BvB uA uB vA vB μAB νAB := by
  have hp_sup (f : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
      0 < max ((Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ f p.1 p.2) - c) 0 ↔
        ¬ ∀ i j : Fin 2, f i j ≤ c := by
    rw [lt_max_iff, lt_self_iff_false, or_false, sub_pos, Finset.lt_sup'_iff]
    simp only [Finset.mem_univ, true_and, Prod.exists, not_forall, not_le]
  have hp_inf (f : Fin 2 → Fin 2 → ℝ) (c : ℝ) :
      0 < max (c - Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ f p.1 p.2) 0 ↔
        ¬ ∀ i j : Fin 2, c ≤ f i j := by
    rw [lt_max_iff, lt_self_iff_false, or_false, sub_pos, Finset.inf'_lt_iff]
    simp only [Finset.mem_univ, true_and, Prod.exists, not_forall, not_le]
  have h1 : 0 ≤ mcconsViolateTerm1 BuA BuB BvA BvB uA uB vA vB μAB := le_max_right _ 0
  have h2 : 0 ≤ mcconsViolateTerm2 BuA BuB BvA BvB uA uB vA vB μAB := le_max_right _ 0
  have h3 : 0 ≤ mcconsViolateTerm3 BuA BuB BvA BvB uA uB vA vB νAB := le_max_right _ 0
  have h4 : 0 ≤ mcconsViolateTerm4 BuA BuB BvA BvB uA uB vA vB νAB := le_max_right _ 0
  rw [mcconsTotalViolation_def, aggMcCormickValid_iff, not_and_or, not_and_or, not_and_or]
  rw [mcconsViolateTerm1_def] at h1 ⊢; rw [mcconsViolateTerm2_def] at h2 ⊢
  rw [mcconsViolateTerm3_def] at h3 ⊢; rw [mcconsViolateTerm4_def] at h4 ⊢
  rw [← hp_sup _ μAB, ← hp_inf _ μAB, ← hp_sup _ νAB, ← hp_inf _ νAB]
  exact ⟨fun _ ↦ by by_contra! hall; linarith,
    fun h ↦ by rcases h with h | h | h | h <;> linarith⟩

/-- Zero total violation characterizes feasibility of `aggMcCormickValid`. -/
theorem mcconsTotalViolation_eq_zero_iff_aggMcCormickValid
    (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB νAB : ℝ) :
    mcconsTotalViolation BuA BuB BvA BvB uA uB vA vB μAB νAB = 0 ↔
      aggMcCormickValid BuA BuB BvA BvB uA uB vA vB μAB νAB := by
  have hnn := mcconsTotalViolation_nonneg BuA BuB BvA BvB uA uB vA vB μAB νAB
  have hpos := mcconsTotalViolation_pos_iff_not_aggMcCormickValid
    BuA BuB BvA BvB uA uB vA vB μAB νAB
  exact ⟨fun h0 ↦ by_contra fun hn ↦ by linarith [hpos.mpr hn],
    fun hv ↦ by linarith [show ¬ (0 : ℝ) < _ from fun h ↦ (hpos.mp h) hv]⟩

/-- Verbatim un-repaired violation term for the upper bound on `μ_{AB}`, repeating the
under/over swap and taking `max` instead of `min`. -/
def verbatimViolateTerm2L1211 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) : ℝ :=
  max (μAB - Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.underPair BuA BuB uA uB p.1 - IntervalBox.overPair BvA BvB vA vB p.2) 0

lemma verbatimViolateTerm2L1211_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) :
    verbatimViolateTerm2L1211 BuA BuB BvA BvB uA uB vA vB μAB = max (μAB - Finset.univ.sup'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.underPair BuA BuB uA uB p.1 -
        IntervalBox.overPair BvA BvB vA vB p.2) 0 := by rfl

/-- `verbatimViolateTerm2L1211` produces a false positive (`1/4 > 0`) at a valid reference point
(`u_A = u_B = 1/2, v_A = v_B = 0, μ_{AB} = 1/4, ν_{AB} = 0`) where `mcconsTotalViolation = 0`. -/
theorem verbatimViolateTerm2L1211_pos_on_valid :
    aggMcCormickValid .unitBox .unitBox .zeroBox .zeroBox (1 / 2) (1 / 2) 0 0 (1 / 4) 0 ∧
      mcconsTotalViolation .unitBox .unitBox .zeroBox .zeroBox (1 / 2) (1 / 2) 0 0 (1 / 4) 0 = 0 ∧
      0 < verbatimViolateTerm2L1211 .unitBox .unitBox .zeroBox .zeroBox
        (1 / 2) (1 / 2) 0 0 (1 / 4) := by
  have hvalid := aggMcCormickValid_of_mem_eq (BuA := .unitBox) (BuB := .unitBox)
    (BvA := .zeroBox) (BvB := .zeroBox) (uA := 1 / 2) (uB := 1 / 2) (vA := 0) (vB := 0)
    (μAB := 1 / 4) (νAB := 0) (by simp [IntervalBox.mem_iff]; norm_num)
    (by simp [IntervalBox.mem_iff]; norm_num) (by simp [IntervalBox.mem_iff])
    (by simp [IntervalBox.mem_iff]) (by norm_num) (by norm_num)
  refine ⟨hvalid,
    (mcconsTotalViolation_eq_zero_iff_aggMcCormickValid _ _ _ _ _ _ _ _ _ _).mpr hvalid, ?_⟩
  rw [verbatimViolateTerm2L1211_def, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
  refine lt_of_le_of_lt (Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_) (by norm_num : (0 : ℝ) < 1 / 4)
  fin_cases i <;> fin_cases j <;> simp [underPair_apply, overPair_apply] <;> norm_num

/-- Half-repaired violation term using `overPair - underPair` but `max` instead of `min`. -/
def verbatimMaxOverTerm2 (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) : ℝ :=
  max (μAB - Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
    IntervalBox.overPair BuA BuB uA uB p.1 - IntervalBox.underPair BvA BvB vA vB p.2) 0

lemma verbatimMaxOverTerm2_def (BuA BuB BvA BvB : IntervalBox) (uA uB vA vB μAB : ℝ) :
    verbatimMaxOverTerm2 BuA BuB BvA BvB uA uB vA vB μAB = max (μAB - Finset.univ.sup'
      Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ IntervalBox.overPair BuA BuB uA uB p.1 -
        IntervalBox.underPair BvA BvB vA vB p.2) 0 := by rfl

/-- Replacing `min` by `max` in the upper-bound violation term misses violations
(`verbatimMaxOverTerm2 = 0` while `¬ aggMcCormickValid` and `0 < mcconsViolateTerm2`). -/
theorem verbatimMaxOverTerm2_zero_on_invalid :
    ¬ aggMcCormickValid .symmUnitBox .symmUnitBox .zeroBox .zeroBox (1 / 2) 0 0 0 1 0 ∧
      0 < mcconsViolateTerm2 .symmUnitBox .symmUnitBox .zeroBox .zeroBox (1 / 2) 0 0 0 1 ∧
      verbatimMaxOverTerm2 .symmUnitBox .symmUnitBox .zeroBox .zeroBox (1 / 2) 0 0 0 1 = 0 := by
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have h00 := (aggMcCormickValid_iff _ _ _ _ _ _ _ _ _ _).mp h |>.2.1 0 0
    simp only [overPair_apply, underPair_apply, ↓reduceIte, IntervalBox.lo_symmUnitBox,
      IntervalBox.hi_symmUnitBox, IntervalBox.hi_zeroBox] at h00; norm_num at h00
  · rw [mcconsViolateTerm2_def, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
    linarith [(Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦
      IntervalBox.overPair .symmUnitBox .symmUnitBox (1 / 2) 0 p.1 -
        IntervalBox.underPair .zeroBox .zeroBox 0 0 p.2)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans_eq
      (by simp [overPair_apply, underPair_apply]; norm_num : _ = (1 / 2 : ℝ))]
  · rw [verbatimMaxOverTerm2_def]; apply max_eq_right
    linarith [Eq.trans_le (by simp [overPair_apply, underPair_apply]; norm_num : (3 / 2 : ℝ) = _)
      (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦
        IntervalBox.overPair .symmUnitBox .symmUnitBox (1 / 2) 0 p.1 -
          IntervalBox.underPair .zeroBox .zeroBox 0 0 p.2)
        (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2))))]

/-- Branching infeasibility proposition (Section 4.2): if splitting `BuA` at `u'_A` gives strictly
positive total violations `s₁ > 0` and `s₂ > 0` in both child boxes, then the reference point is
infeasible in both subnodes. -/
theorem prop_branch_infeasible_both (BuA BuB BvA BvB : IntervalBox)
    (u'A u'B v'A v'B μ'AB ν'AB : ℝ)
    (hs₁ : 0 < mcconsTotalViolation (BuA.splitLeft u'A) BuB BvA BvB u'A u'B v'A v'B μ'AB ν'AB)
    (hs₂ : 0 < mcconsTotalViolation (BuA.splitRight u'A) BuB BvA BvB u'A u'B v'A v'B μ'AB ν'AB) :
    ¬ aggMcCormickValid (BuA.splitLeft u'A) BuB BvA BvB u'A u'B v'A v'B μ'AB ν'AB ∧
      ¬ aggMcCormickValid (BuA.splitRight u'A) BuB BvA BvB u'A u'B v'A v'B μ'AB ν'AB :=
  ⟨(mcconsTotalViolation_pos_iff_not_aggMcCormickValid _ _ _ _ _ _ _ _ _ _).mp hs₁,
    (mcconsTotalViolation_pos_iff_not_aggMcCormickValid _ _ _ _ _ _ _ _ _ _).mp hs₂⟩

/-- Non-vacuity witness for `prop_branch_infeasible_both`: `(0, 0, 0, 0, 1/2, 0)` is parent-valid
on `[-1, 1] × [-1, 1] × [0, 0] × [0, 0]`, yet splitting `BuA` at `0` makes both subnodes
infeasible. -/
theorem exists_branch_infeasible_both_of_parent_valid :
    aggMcCormickValid .symmUnitBox .symmUnitBox .zeroBox .zeroBox 0 0 0 0 (1 / 2) 0 ∧
      0 < mcconsTotalViolation (.splitLeft .symmUnitBox 0) .symmUnitBox .zeroBox .zeroBox
        0 0 0 0 (1 / 2) 0 ∧
      0 < mcconsTotalViolation (.splitRight .symmUnitBox 0) .symmUnitBox .zeroBox .zeroBox
        0 0 0 0 (1 / 2) 0 := by
  have hL : 0 < mcconsViolateTerm2 (.splitLeft .symmUnitBox 0) .symmUnitBox .zeroBox .zeroBox
      0 0 0 0 (1 / 2) := by
    rw [mcconsViolateTerm2_def, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
    linarith [(Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦
      IntervalBox.overPair (.splitLeft .symmUnitBox 0) .symmUnitBox 0 0 p.1 -
        IntervalBox.underPair .zeroBox .zeroBox 0 0 p.2)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans_eq
      (by simp [overPair_apply, underPair_apply] : _ = (0 : ℝ))]
  have hR : 0 < mcconsViolateTerm2 (.splitRight .symmUnitBox 0) .symmUnitBox .zeroBox .zeroBox
      0 0 0 0 (1 / 2) := by
    rw [mcconsViolateTerm2_def, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
    linarith [(Finset.inf'_le (fun p : Fin 2 × Fin 2 ↦
      IntervalBox.overPair (.splitRight .symmUnitBox 0) .symmUnitBox 0 0 p.1 -
        IntervalBox.underPair .zeroBox .zeroBox 0 0 p.2)
      (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2)))).trans_eq
      (by simp [overPair_apply, underPair_apply] : _ = (0 : ℝ))]
  refine ⟨?_, ?_, ?_⟩
  · rw [aggMcCormickValid_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      · simp only [underPair_apply, overPair_apply, IntervalBox.lo_symmUnitBox,
          IntervalBox.hi_symmUnitBox, IntervalBox.lo_zeroBox, IntervalBox.hi_zeroBox]
        split_ifs <;> norm_num
  · rw [mcconsTotalViolation_def]; exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (le_max_right _ 0) hL) (le_max_right _ 0)) (le_max_right _ 0)
  · rw [mcconsTotalViolation_def]; exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (le_max_right _ 0) hR) (le_max_right _ 0)) (le_max_right _ 0)

/-- Empirical branching score `s = (5/6) min(s_1, s_2) + (1/6) max(s_1, s_2)`. -/
def branchScore (s₁ s₂ : ℝ) : ℝ := (5 / 6 : ℝ) * min s₁ s₂ + (1 / 6 : ℝ) * max s₁ s₂

lemma branchScore_def (s₁ s₂ : ℝ) :
    branchScore s₁ s₂ = (5 / 6 : ℝ) * min s₁ s₂ + (1 / 6 : ℝ) * max s₁ s₂ := by rfl

/-- Symmetry of `Papers.arxiv_2511_05258.branchScore`. -/
theorem branchScore_symm (s₁ s₂ : ℝ) : branchScore s₁ s₂ = branchScore s₂ s₁ := by
  rw [branchScore_def, branchScore_def, min_comm, max_comm]

/-- `branchScore s₁ s₂` always lies in `[min s₁ s₂, max s₁ s₂]`. -/
theorem branchScore_bounds (s₁ s₂ : ℝ) :
    min s₁ s₂ ≤ branchScore s₁ s₂ ∧ branchScore s₁ s₂ ≤ max s₁ s₂ := by
  rw [branchScore_def]; have hle : min s₁ s₂ ≤ max s₁ s₂ := min_le_max
  exact ⟨by linarith, by linarith⟩

/-- Nonnegative subnode scores yield nonnegative `branchScore` inside `[min s₁ s₂, max s₁ s₂]`. -/
theorem branchScore_nonneg_bounds {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    0 ≤ branchScore s₁ s₂ ∧ min s₁ s₂ ≤ branchScore s₁ s₂ ∧ branchScore s₁ s₂ ≤ max s₁ s₂ :=
  ⟨le_trans (le_min hs₁ hs₂) (branchScore_bounds s₁ s₂).1, branchScore_bounds s₁ s₂⟩

/-- Strictly positive subnode violation scores give a strictly positive `branchScore`. -/
theorem branchScore_pos {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) : 0 < branchScore s₁ s₂ :=
  lt_of_lt_of_le (lt_min hs₁ hs₂) (branchScore_bounds s₁ s₂).1

/-! ### Section 4.3 alternating heuristic contraction and rank-1 spectral optimality -/

/-- Mode-`k'` tensor contraction `χ_{k'}` of `χ : HermTensorSpace d` against fixed Hermitian
subsystem matrices `X j` (`j ≠ k'`). -/
def contractExceptMode {m : ℕ} {d : Fin m → ℕ} (χ : HermTensorSpace d)
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k' : Fin m) :
    Matrix.HermFrobenius (Fin (d k')) :=
  let e := Matrix.piSplitRight k' (fun k ↦ Fin (d k))
  Matrix.HermFrobenius.ofIsHermitian (Matrix.of fun a b ↦
    ∑ α, ∑ β, χ.toMatrix (e.symm (α, a)) (e.symm (β, b)) *
      ∏ j : {j : Fin m // j ≠ k'}, (X j.1).toMatrix (β j) (α j)) <| by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul, star_prod]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    have hχ : star (χ.toMatrix (e.symm (α, b)) (e.symm (β, a))) =
        χ.toMatrix (e.symm (β, a)) (e.symm (α, b)) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun χ.isHermitian_toMatrix.eq (e.symm (β, a))) (e.symm (α, b))
    have hX : (∏ j : {j : Fin m // j ≠ k'}, star ((X j.1).toMatrix (β j) (α j))) =
        ∏ j : {j : Fin m // j ≠ k'}, (X j.1).toMatrix (α j) (β j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun (X j.1).isHermitian_toMatrix.eq (α j)) (β j)
    rw [hχ, hX, mul_comm]

@[simp, grind =] lemma toMatrix_contractExceptMode_apply {m : ℕ} {d : Fin m → ℕ}
    (χ : HermTensorSpace d) (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k' : Fin m)
    (a b : Fin (d k')) :
    (contractExceptMode χ X k').toMatrix a b =
      ∑ α, ∑ β, χ.toMatrix ((Matrix.piSplitRight k' (fun k ↦ Fin (d k))).symm (α, a))
        ((Matrix.piSplitRight k' (fun k ↦ Fin (d k))).symm (β, b)) *
        ∏ j : {j : Fin m // j ≠ k'}, (X j.1).toMatrix (β j) (α j) := by rfl

/-- Exact multilinearity contraction identity (Section 4.3): updating mode `k'` of
`hermDensityProd X` to `Y` evaluates the Frobenius inner product against `χ` via
`contractExceptMode χ X k'`. -/
theorem inner_hermDensityProd_update_eq_contract {m : ℕ} {d : Fin m → ℕ}
    (χ : HermTensorSpace d) (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k' : Fin m)
    (Y : Matrix.HermFrobenius (Fin (d k'))) :
    inner ℝ χ (hermDensityProd (Function.update X k' Y)) =
      inner ℝ (contractExceptMode χ X k') Y := by
  classical
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul]
  congr 1; let e := Matrix.piSplitRight k' (fun k ↦ Fin (d k))
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toMatrix_hermDensityProd_apply]
  rw [← Equiv.sum_comp e.symm]; simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  conv_lhs => enter [2, α]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [toMatrix_contractExceptMode_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k', Function.update_self,
    Matrix.piSplitRight_symm_apply_self, Matrix.piSplitRight_symm_apply_self,
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Function.update_of_ne j.2, Matrix.piSplitRight_symm_apply_ne j.2,
        Matrix.piSplitRight_symm_apply_ne j.2]]
  ring

/-- Any unit vector `v` yields a rank-1 density matrix `outerSelf v ∈ densitySet n`. -/
theorem outerSelf_mem_densitySet_of_norm_eq_one {n : Type*} [Fintype n]
    {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) : Matrix.HermFrobenius.outerSelf v ∈ densitySet n :=
  ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v, by
    have hnorm : ∑ i : n, ‖v.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq v, hv, one_pow]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.HermFrobenius.toMatrix_outerSelf,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact_mod_cast hnorm⟩

/-- Frobenius inner product of `M : Matrix.HermFrobenius n` against
`outerSelf (eigenvectorBasis i)` equals the `i`-th eigenvalue of `M`. -/
theorem inner_outerSelf_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.HermFrobenius n) (i : n) :
    inner ℝ M (Matrix.HermFrobenius.outerSelf (M.isHermitian_toMatrix.eigenvectorBasis i)) =
      M.isHermitian_toMatrix.eigenvalues i := by
  rw [Matrix.HermFrobenius.inner_outerSelf_eq]
  exact (M.isHermitian_toMatrix.eigenvalues_eq i).symm

private theorem rankOne_eigenvector_convex {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.HermFrobenius n) (i₀ : n) :
    let v := M.isHermitian_toMatrix.eigenvectorBasis i₀
    ‖v‖ = 1 ∧ Matrix.HermFrobenius.outerSelf v ∈ densitySet n ∧
      inner ℝ M (Matrix.HermFrobenius.outerSelf v) = M.isHermitian_toMatrix.eigenvalues i₀ ∧
      ∀ Y ∈ densitySet n, ∃ q : n → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        inner ℝ M Y = ∑ i, M.isHermitian_toMatrix.eigenvalues i * q i := by
  let hM := M.isHermitian_toMatrix; let U : Matrix n n ℂ := hM.eigenvectorUnitary
  have hU_apply (a i : n) : (hM.eigenvectorBasis i).ofLp a = U a i :=
    (hM.eigenvectorUnitary_apply a i).symm
  have hv_norm : ‖hM.eigenvectorBasis i₀‖ = 1 := hM.eigenvectorBasis.orthonormal.norm_eq_one i₀
  refine ⟨hv_norm, outerSelf_mem_densitySet_of_norm_eq_one hv_norm,
    inner_outerSelf_eigenvectorBasis M i₀, fun Y hY ↦ ?_⟩
  let w : n → ℂ := fun i ↦
    star (hM.eigenvectorBasis i).ofLp ⬝ᵥ Y.toMatrix.mulVec (hM.eigenvectorBasis i).ofLp
  refine ⟨fun i ↦ (w i).re, fun i ↦ hY.1.re_dotProduct_nonneg _, ?_, ?_⟩
  · have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    have hsum_c : ∑ i : n, w i = 1 := by
      have h1 : ∑ i : n, w i =
          ∑ b : n, ∑ a : n, (∑ i : n, U a i * star (U b i)) * Y.toMatrix b a := by
        simp only [w, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, hU_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]; simp_rw [show ∀ a b : n, (∑ i : n, U a i * star (U b i)) = (1 : Matrix n n ℂ) a b
        from fun a b ↦ by simpa [Matrix.mul_apply] using congrFun (congrFun hU a) b]
      simpa [Matrix.one_apply, Finset.sum_ite_eq', Matrix.trace, Matrix.diag_apply] using hY.2
    simpa only [Complex.re_sum, Complex.one_re] using congrArg Complex.re hsum_c
  · rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    have htr : (M.toMatrix * Y.toMatrix).trace =
        ∑ i : n, RCLike.ofReal (hM.eigenvalues i) * w i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      simp_rw [hM.apply_eq_sum_eigenvalues, Finset.sum_mul]
      conv_lhs => enter [2, a]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      simp only [w, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, hU_apply]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [U]; ring
    rw [congrArg Complex.re htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.mul_re]

/-- Rank-1 spectral optimality (minimization, `(BSS)` direction): if `i₀` minimizes the
eigenvalues of `M`, then `v := M.isHermitian_toMatrix.eigenvectorBasis i₀` minimizes
`inner ℝ M Y` over `Y ∈ densitySet n`. -/
theorem rankOne_min_densitySet {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.HermFrobenius n) {i₀ : n}
    (hi₀ : ∀ i, M.isHermitian_toMatrix.eigenvalues i₀ ≤ M.isHermitian_toMatrix.eigenvalues i) :
    let v := M.isHermitian_toMatrix.eigenvectorBasis i₀
    ‖v‖ = 1 ∧ Matrix.HermFrobenius.outerSelf v ∈ densitySet n ∧
      inner ℝ M (Matrix.HermFrobenius.outerSelf v) = M.isHermitian_toMatrix.eigenvalues i₀ ∧
      ∀ Y ∈ densitySet n, inner ℝ M (Matrix.HermFrobenius.outerSelf v) ≤ inner ℝ M Y := by
  obtain ⟨hv_norm, hv_mem, hv_val, hconv⟩ := rankOne_eigenvector_convex M i₀
  refine ⟨hv_norm, hv_mem, hv_val, fun Y hY ↦ ?_⟩
  obtain ⟨q, hq_nn, hq_sum, hMY⟩ := hconv Y hY; rw [hv_val, hMY]
  rw [show M.isHermitian_toMatrix.eigenvalues i₀ =
    ∑ i, M.isHermitian_toMatrix.eigenvalues i₀ * q i by rw [← Finset.mul_sum, hq_sum, mul_one]]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀ i) (hq_nn i)

/-- Rank-1 spectral optimality (maximization, Section 4.3): if `i₀` maximizes the eigenvalues of
`M`, then `v := M.isHermitian_toMatrix.eigenvectorBasis i₀` maximizes `inner ℝ M Y` over
`Y ∈ densitySet n`. -/
theorem rankOne_max_densitySet {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.HermFrobenius n) {i₀ : n}
    (hi₀ : ∀ i, M.isHermitian_toMatrix.eigenvalues i ≤ M.isHermitian_toMatrix.eigenvalues i₀) :
    let v := M.isHermitian_toMatrix.eigenvectorBasis i₀
    ‖v‖ = 1 ∧ Matrix.HermFrobenius.outerSelf v ∈ densitySet n ∧
      inner ℝ M (Matrix.HermFrobenius.outerSelf v) = M.isHermitian_toMatrix.eigenvalues i₀ ∧
      ∀ Y ∈ densitySet n, inner ℝ M Y ≤ inner ℝ M (Matrix.HermFrobenius.outerSelf v) := by
  obtain ⟨hv_norm, hv_mem, hv_val, hconv⟩ := rankOne_eigenvector_convex M i₀
  refine ⟨hv_norm, hv_mem, hv_val, fun Y hY ↦ ?_⟩
  obtain ⟨q, hq_nn, hq_sum, hMY⟩ := hconv Y hY; rw [hv_val, hMY]
  rw [show M.isHermitian_toMatrix.eigenvalues i₀ =
    ∑ i, M.isHermitian_toMatrix.eigenvalues i₀ * q i by rw [← Finset.mul_sum, hq_sum, mul_one]]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hi₀ i) (hq_nn i)

/-- Alternating heuristic single-mode step (minimization, `(BSS)` direction): updating mode `k'`
with `outerSelf v` for a unit eigenvector `v` of the minimum eigenvalue of
`contractExceptMode χ X k'` minimizes `inner ℝ χ (hermDensityProd (update X k' Y))`. -/
theorem alternating_min_update_optimal {m : ℕ} {d : Fin m → ℕ} (χ : HermTensorSpace d)
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k' : Fin m) (hk' : 0 < d k') :
    ∃ v : EuclideanSpace ℂ (Fin (d k')),
      ‖v‖ = 1 ∧ Matrix.HermFrobenius.outerSelf v ∈ densitySet (Fin (d k')) ∧
        ∀ Y ∈ densitySet (Fin (d k')),
          inner ℝ χ (hermDensityProd (Function.update X k' (Matrix.HermFrobenius.outerSelf v))) ≤
            inner ℝ χ (hermDensityProd (Function.update X k' Y)) := by
  let M := contractExceptMode χ X k'; have : Nonempty (Fin (d k')) := ⟨⟨0, hk'⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    M.isHermitian_toMatrix.eigenvalues Finset.univ_nonempty
  obtain ⟨hv_norm, hv_mem, _, hmin⟩ := rankOne_min_densitySet M fun i ↦ hi₀ i (Finset.mem_univ i)
  refine ⟨M.isHermitian_toMatrix.eigenvectorBasis i₀, hv_norm, hv_mem, fun Y hY ↦ ?_⟩
  simp_rw [inner_hermDensityProd_update_eq_contract]; exact hmin Y hY

/-- Alternating heuristic single-mode step (maximization, Section 4.3): updating mode `k'` with
`outerSelf v` for a unit eigenvector `v` of the maximum eigenvalue of `contractExceptMode χ X k'`
maximizes `inner ℝ χ (hermDensityProd (update X k' Y))`. -/
theorem alternating_max_update_optimal {m : ℕ} {d : Fin m → ℕ} (χ : HermTensorSpace d)
    (X : ∀ k, Matrix.HermFrobenius (Fin (d k))) (k' : Fin m) (hk' : 0 < d k') :
    ∃ v : EuclideanSpace ℂ (Fin (d k')),
      ‖v‖ = 1 ∧ Matrix.HermFrobenius.outerSelf v ∈ densitySet (Fin (d k')) ∧
        ∀ Y ∈ densitySet (Fin (d k')),
          inner ℝ χ (hermDensityProd (Function.update X k' Y)) ≤
            inner ℝ χ
              (hermDensityProd (Function.update X k' (Matrix.HermFrobenius.outerSelf v))) := by
  let M := contractExceptMode χ X k'; have : Nonempty (Fin (d k')) := ⟨⟨0, hk'⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
    M.isHermitian_toMatrix.eigenvalues Finset.univ_nonempty
  obtain ⟨hv_norm, hv_mem, _, hmax⟩ := rankOne_max_densitySet M fun i ↦ hi₀ i (Finset.mem_univ i)
  refine ⟨M.isHermitian_toMatrix.eigenvectorBasis i₀, hv_norm, hv_mem, fun Y hY ↦ ?_⟩
  simp_rw [inner_hermDensityProd_update_eq_contract]; exact hmax Y hY

/-- Concrete witness separating the `(BSS)` minimization (most negative eigenvalue `-1`) from the
maximization (`+1`) on `diag(1, -1)`. -/
theorem alternating_spectral_sign_witness :
    let d : Fin 2 → ℂ := ![1, -1]
    let M : Matrix.HermFrobenius (Fin 2) := Matrix.HermFrobenius.ofIsHermitian (Matrix.diagonal d)
      (Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun i ↦ by fin_cases i <;> simp [d]))
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    Matrix.HermFrobenius.outerSelf e₀ ∈ densitySet (Fin 2) ∧
      Matrix.HermFrobenius.outerSelf e₁ ∈ densitySet (Fin 2) ∧
      inner ℝ M (Matrix.HermFrobenius.outerSelf e₁) = -1 ∧
      inner ℝ M (Matrix.HermFrobenius.outerSelf e₀) = 1 ∧
      (∀ Y ∈ densitySet (Fin 2), inner ℝ M (Matrix.HermFrobenius.outerSelf e₁) ≤ inner ℝ M Y) ∧
      (∀ Y ∈ densitySet (Fin 2),
        inner ℝ M Y ≤ inner ℝ M (Matrix.HermFrobenius.outerSelf e₀)) := by
  intro d M e₀ e₁
  have hv0 : inner ℝ M (Matrix.HermFrobenius.outerSelf e₀) = 1 := by
    rw [Matrix.HermFrobenius.inner_outerSelf_eq]; simp [M, d, e₀, dotProduct, Matrix.mulVec]
  have hv1 : inner ℝ M (Matrix.HermFrobenius.outerSelf e₁) = -1 := by
    rw [Matrix.HermFrobenius.inner_outerSelf_eq]; simp [M, d, e₁, dotProduct, Matrix.mulVec]
  have hbound : ∀ Y ∈ densitySet (Fin 2), -1 ≤ inner ℝ M Y ∧ inner ℝ M Y ≤ 1 := fun Y hY ↦ by
    have hy0 : 0 ≤ (Y.toMatrix 0 0).re := (RCLike.nonneg_iff.mp (hY.1.diag_nonneg (i := 0))).1
    have hy1 : 0 ≤ (Y.toMatrix 1 1).re := (RCLike.nonneg_iff.mp (hY.1.diag_nonneg (i := 1))).1
    have htr : (Y.toMatrix 0 0).re + (Y.toMatrix 1 1).re = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re hY.2
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    have hM : (M.toMatrix * Y.toMatrix).trace.re = (Y.toMatrix 0 0).re - (Y.toMatrix 1 1).re := by
      simp [M, d, Matrix.trace, Matrix.diagonal_mul, Fin.sum_univ_two]; ring
    rw [hM]; exact ⟨by linarith, by linarith⟩
  exact ⟨outerSelf_mem_densitySet_of_norm_eq_one (by simp [e₀]),
    outerSelf_mem_densitySet_of_norm_eq_one (by simp [e₁]), hv1, hv0,
    fun Y hY ↦ hv1.symm ▸ (hbound Y hY).1, fun Y hY ↦ hv0.symm ▸ (hbound Y hY).2⟩

attribute [nolint defsWithUnderscore]
  hermRealPart hermImagPart cond1 cond2 cond3 cond4 deltaIdx hermKronReindex defaultRealBox
  defaultImagBox aggMcCormickValid verbatimMcCormick1059 mcconsViolateTerm1 mcconsViolateTerm2
  mcconsViolateTerm3 mcconsViolateTerm4 mcconsTotalViolation verbatimViolateTerm2L1211
  verbatimMaxOverTerm2 branchScore contractExceptMode

end Papers.arxiv_2511_05258
