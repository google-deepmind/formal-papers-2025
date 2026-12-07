module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2510_26631.Preliminaries
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Coupled Graph Laplacian, Trace Identities, and Mapping Characteristic

This module formalizes Section 3.1 (Coupled Laplacian mapping, Lemma 1, and Theorem 1), the
quadratic-form and kernel/range decompositions of Subsection 3.1.1, and Subsection 3.1.3
(Characteristic of the mapping) of *Natural methods of unsupervised topological alignment*
(`arXiv:2510.26631v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_26631.coupledDegree`, `Papers.arxiv_2510_26631.coupledLaplacian`: degree
  matrix `D` and coupled graph Laplacian `L = D - W` of a complex weight matrix `W`.
- `Papers.arxiv_2510_26631.commute_coupledDegree_diagonal`,
  `Papers.arxiv_2510_26631.forall_commute_coupledDegree_iff_diag_eq`,
  `Papers.arxiv_2510_26631.not_commute_coupledDegree_witness`: commutativity of `D` with diagonal
  matrices, characterization of full matrix commutativity via equal vertex degrees, and a connected
  `3 × 3` counterexample for general non-scalar degree matrices.
- `Papers.arxiv_2510_26631.cInner_coupledLaplacian_eq_half_sum`,
  `Papers.arxiv_2510_26631.arg_cInner_coupledLaplacian_mem_Icc`,
  `Papers.arxiv_2510_26631.arg_cInner_coupledLaplacian_mem_Ioo`: pairwise squared-difference
  identity and first-quadrant argument bounds for `(L x, x)`.
- `Papers.arxiv_2510_26631.posSemidef_entryRe_coupledLaplacian`,
  `Papers.arxiv_2510_26631.posSemidef_realPart_coupledLaplacian`,
  `Papers.arxiv_2510_26631.posSemidef_entryIm_coupledLaplacian`,
  `Papers.arxiv_2510_26631.posSemidef_imagPart_coupledLaplacian`: positive semidefiniteness of the
  entrywise and Hermitian real/imaginary components of `L`.
- `Papers.arxiv_2510_26631.ker_coupledLaplacian_eq_ker_conjTranspose`,
  `Papers.arxiv_2510_26631.range_coupledLaplacian_eq_ker_orthogonal`,
  `Papers.arxiv_2510_26631.isCompl_ker_range_coupledLaplacian`,
  `Papers.arxiv_2510_26631.finrank_ker_coupledLaplacian_eq_one`: kernel/adjoint-kernel equality,
  orthogonal range complementation, and one-dimensional constant kernel on connected support graphs.
- `Papers.arxiv_2510_26631.trace_conjTranspose_mul_coupledLaplacian_mul`,
  `Papers.arxiv_2510_26631.mul_conjTranspose_eq_exp_smul_inv_coupledDegree`,
  `trace_conjTranspose_mul_coupledLaplacian_eq_of_conjTranspose_mul_coupledDegree`:
  pairwise row-distance trace identity and phase-scaled `D`-orthonormality trace invariance.
- `Papers.arxiv_2510_26631.weightMatrixOfKernel`,
  `Papers.arxiv_2510_26631.mappingCharacteristic`,
  `Papers.arxiv_2510_26631.coupledLaplacian_phaseTrace_witness`,
  `Papers.arxiv_2510_26631.coupledLaplacian_unitDegree_witness`: kernel-induced weight matrices,
  the mapping characteristic functional `f(\psi) = e^{i\theta} \sum_j (1 - W_{jj} / D_{jj})`, and
  unconditional `2 × 2` witnesses for phase-scaled trace invariance and unit-degree benchmarks.

## Source correspondence

- Section 3.1 intro (lines 261–279 of `Aligh-arXive.tex`): `coupledDegree`, `coupledLaplacian`,
  `conjTranspose_coupledLaplacian_eq_conjMatrix`, `not_isHermitian_coupledLaplacian_witness`,
  `commute_coupledDegree_diagonal`, `forall_commute_coupledDegree_iff_diag_eq`,
  `not_commute_coupledDegree_witness`, `entryRe_coupledLaplacian_diag`,
  `sum_abs_offDiag_le_entryRe_coupledLaplacian_diag`, `posSemidef_entryRe_coupledLaplacian`,
  `posSemidef_realPart_coupledLaplacian`, `posSemidef_entryIm_coupledLaplacian`,
  `posSemidef_imagPart_coupledLaplacian`.
- Lemma 1 (`\label{L1}`, lines 280–311, eq. `\eqref{1y}`):
  `trace_conjTranspose_mul_eq_sum_cInner`, `trace_conjTranspose_mul_coupledLaplacian_mul`,
  `coupledLaplacian_phaseTrace_witness`.
- Theorem 1 (`\label{T1}`, lines 313–362, eqs. `\eqref{cond_A}`, `\eqref{trace_prop}`,
  `\eqref{AA_prop}`): `mul_conjTranspose_eq_exp_smul_inv_coupledDegree`,
  `trace_conjTranspose_mul_coupledLaplacian_eq_of_conjTranspose_mul_coupledDegree`,
  `coupledLaplacian_phaseTrace_witness`.
- Subsection 3.1.1 intro (lines 375–390, eqs. `\eqref{5i}`, `\eqref{8x}`):
  `cInner_coupledLaplacian_eq_half_sum`, `arg_cInner_coupledLaplacian_mem_Icc`,
  `arg_cInner_coupledLaplacian_mem_Ioo`, `arg_cInner_coupledLaplacian_eq_zero_witness`,
  `supportGraph`, `coupledLaplacian_mulVec_eq_zero_iff`,
  `ker_coupledLaplacian_eq_ker_conjTranspose`, `range_coupledLaplacian_eq_ker_orthogonal`,
  `isCompl_ker_range_coupledLaplacian`, `coupledLaplacian_mulVec_eq_zero_iff_const`,
  `finrank_ker_coupledLaplacian_eq_one`.
- Subsection 3.1.3 (Characteristic of the mapping, lines 873–909): `weightMatrixOfKernel`,
  `mappingCharacteristic`, `trace_inv_coupledDegree_mul_coupledLaplacian`,
  `trace_conjTranspose_mul_coupledLaplacian_eq_mappingCharacteristic`,
  `sum_rowVec_sub_sq_mul_eq_two_mul_mappingCharacteristic`, `norm_diag_div_coupledDegree_le_one`,
  `mappingCharacteristic_of_diag_zero`,
  `trace_conjTranspose_mul_coupledLaplacian_of_diag_zero_of_coupledDegree_eq_one`,
  `coupledLaplacian_phaseTrace_witness`, `coupledLaplacian_unitDegree_witness`.

## Formalization Notes

- Section 3.1 intro (line 274 of `Aligh-arXive.tex`, `arXiv:2510.26631v2`) remarks that because
  `D` is a diagonal matrix it commutes with an arbitrary `n × n` matrix. A diagonal matrix `D`
  commutes with every diagonal matrix (`commute_coupledDegree_diagonal`), and commutes with every
  matrix in `Matrix n n ℂ` if and only if all diagonal degrees coincide
  (`forall_commute_coupledDegree_iff_diag_eq`); `not_commute_coupledDegree_witness` exhibits a
  connected `3 × 3` symmetric nonnegative-weight graph with nonzero degrees where `D * W ≠ W * D`.
  No downstream proof in the paper uses `D M = M D`.
- Subsection 3.1.1 (line 380 of `Aligh-arXive.tex`, `arXiv:2510.26631v2`) writes
  `\arg(L x, x)_{\mathbb{C}^n} \in (0, \pi / 2)` for `x \in \mathbb{C}^n`. Under nonnegative real
  and imaginary weights, `(L x, x)` lies in the closed first quadrant (`\arg \in [0, \pi / 2]`,
  `arg_cInner_coupledLaplacian_mem_Icc`), and lies strictly in `(0, \pi / 2)` precisely when both
  real and imaginary quadratic forms are strictly positive (`arg_cInner_coupledLaplacian_mem_Ioo`);
  when `W` has real weights (`\mathrm{Im}\, W = 0`), `(L x, x)` is positive real on non-constant
  vectors so `\arg(L x, x) = 0` (`arg_cInner_coupledLaplacian_eq_zero_witness`).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

/-! ### Section 3.1: Coupled Degree, Coupled Laplacian, and Commutativity Analysis -/

/-- Diagonal degree matrix `D` of a complex weight matrix `W`, with diagonal entries
`D_{jj} = ∑_k W_{kj}`. -/
def coupledDegree {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun j ↦ ∑ k : n, W k j

/-- Definitional unfolding of `coupledDegree`. -/
theorem coupledDegree_def {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    coupledDegree W = Matrix.diagonal fun j ↦ ∑ k : n, W k j := by rfl

/-- Diagonal entry of `coupledDegree W`. -/
@[simp, grind =]
theorem coupledDegree_apply_same {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (j : n) :
    coupledDegree W j j = ∑ k : n, W k j := by simp [coupledDegree_def]

/-- Off-diagonal entry of `coupledDegree W`. -/
@[simp, grind =]
theorem coupledDegree_apply_ne {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    {s j : n} (h : s ≠ j) :
    coupledDegree W s j = 0 := by simp [coupledDegree_def, h]

/-- Coupled graph Laplacian `L = D - W` associated with a complex weight matrix `W`. -/
def coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) : Matrix n n ℂ :=
  coupledDegree W - W

/-- Definitional unfolding of `coupledLaplacian`. -/
theorem coupledLaplacian_def {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    coupledLaplacian W = coupledDegree W - W := by rfl

/-- Diagonal entry of `coupledLaplacian W`. -/
@[simp, grind =]
theorem coupledLaplacian_apply_same {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (j : n) :
    coupledLaplacian W j j = (∑ k : n, W k j) - W j j := by simp [coupledLaplacian_def]

/-- Off-diagonal entry of `coupledLaplacian W`. -/
@[simp, grind =]
theorem coupledLaplacian_apply_ne {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    {s j : n} (h : s ≠ j) :
    coupledLaplacian W s j = -W s j := by simp [coupledLaplacian_def, h]

/-- Symmetry (`Dᵀ = D`) of `coupledDegree W`. -/
theorem isSymm_coupledDegree {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    (coupledDegree W).IsSymm := Matrix.isSymm_diagonal _

/-- Complex symmetry (`Lᵀ = L`) of `coupledLaplacian W` when `W` is symmetric. -/
theorem isSymm_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W.IsSymm) :
    (coupledLaplacian W).IsSymm := (isSymm_coupledDegree W).sub hW

/-- Adjoint identity `L^* = \bar{L}` for a symmetric complex weight matrix `W`. -/
theorem conjTranspose_coupledLaplacian_eq_conjMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) :
    (coupledLaplacian W)ᴴ = conjMatrix (coupledLaplacian W) :=
  conjTranspose_eq_conjMatrix_of_isSymm (isSymm_coupledLaplacian hW)

/-- On the simple `{0, 1}` weight matrix of a graph `G`, `coupledDegree` specializes to Mathlib's
`SimpleGraph.degMatrix ℂ`. -/
theorem coupledDegree_simpleWeightMatrix_eq_degMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (G : SimpleGraph n) [DecidableRel G.Adj] :
    coupledDegree ((simpleWeightMatrix G).map Complex.ofReal) = G.degMatrix ℂ := by
  ext s j
  by_cases hsj : s = j
  · subst hsj
    simp only [coupledDegree_apply_same, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
      Matrix.map_apply, simpleWeightMatrix_eq_adjMatrix, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : G.Adj k s
    · simp [h, h.symm]
    · simp [h, mt SimpleGraph.Adj.symm h]
  · simp [SimpleGraph.degMatrix, hsj]

/-- On the simple `{0, 1}` weight matrix of a graph `G`, `coupledLaplacian` specializes to
Mathlib's `SimpleGraph.lapMatrix ℂ`. -/
theorem coupledLaplacian_simpleWeightMatrix_eq_lapMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (G : SimpleGraph n) [DecidableRel G.Adj] :
    coupledLaplacian ((simpleWeightMatrix G).map Complex.ofReal) = G.lapMatrix ℂ := by
  rw [coupledLaplacian_def, coupledDegree_simpleWeightMatrix_eq_degMatrix, SimpleGraph.lapMatrix]
  congr 1
  ext s j
  simp only [Matrix.map_apply, simpleWeightMatrix_eq_adjMatrix, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- Every diagonal matrix commutes with `coupledDegree W`. -/
theorem commute_coupledDegree_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (d : n → ℂ) :
    Commute (coupledDegree W) (Matrix.diagonal d) := by
  rw [commute_iff_eq, coupledDegree_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ ↦ mul_comm _ _)

/-- `coupledDegree W` commutes with every `n × n` complex matrix if and only if all vertex degrees
`D_{ss}` coincide. -/
theorem forall_commute_coupledDegree_iff_diag_eq {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) :
    (∀ M : Matrix n n ℂ, Commute (coupledDegree W) M) ↔
      ∀ s j : n, coupledDegree W s s = coupledDegree W j j := by
  constructor
  · intro h s j
    have hsj := congrFun (congrFun (h (Matrix.single s j 1)).eq s) j
    rw [coupledDegree_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at hsj
    simpa [Matrix.single] using hsj
  · intro h M
    rw [commute_iff_eq]
    ext s j
    rw [coupledDegree_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hdsj : (∑ k : n, W k s) = ∑ k : n, W k j := by
      simpa [coupledDegree_apply_same] using h s j
    rw [hdsj, mul_comm]

/-- Concrete `2 × 2` symmetric weight matrix with nonnegative real and imaginary parts, nonzero
degrees, and non-Hermitian coupled Laplacian `L`, witnessing that `L` is in general not
selfadjoint. -/
theorem not_isHermitian_coupledLaplacian_witness :
    ∃ W : Matrix (Fin 2) (Fin 2) ℂ,
      W.IsSymm ∧
      (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, 0 ≤ (W s j).im) ∧
      (∀ s, coupledDegree W s s ≠ 0) ∧
      ¬(coupledLaplacian W).IsHermitian := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun s j ↦ if s = j then 0 else Complex.I
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · ext s j; fin_cases s <;> fin_cases j <;> rfl
  · intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  · intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  · intro s; fin_cases s <;> simp [W, Fin.sum_univ_two, Complex.I_ne_zero]
  · intro hH
    have h01 := congrFun (congrFun hH 0) 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [Matrix.conjTranspose_apply, coupledLaplacian_apply_ne _ hne,
      coupledLaplacian_apply_ne _ hne.symm] at h01
    have him := congrArg Complex.im h01
    simp [W] at him
    norm_num at him

/-- The all-ones vector lies in the kernel of `coupledLaplacian W` when `W` is symmetric. -/
theorem coupledLaplacian_mulVec_one {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W.IsSymm) :
    coupledLaplacian W *ᵥ 1 = 0 := by
  ext s
  simp only [Matrix.mulVec, dotProduct, coupledLaplacian_def, Matrix.sub_apply, Pi.one_apply,
    mul_one, Pi.zero_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single s (fun j _ hjs ↦ coupledDegree_apply_ne W hjs.symm)
    (fun hs ↦ absurd (Finset.mem_univ s) hs), coupledDegree_apply_same]
  have hsum : (∑ k : n, W k s) = ∑ j : n, W s j :=
    Finset.sum_congr rfl fun k _ ↦ hW.apply s k
  rw [hsum, sub_self]

/-- The all-ones vector lies in the kernel of `(coupledLaplacian W)ᴴ` when `W` is symmetric. -/
theorem conjTranspose_coupledLaplacian_mulVec_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) :
    (coupledLaplacian W)ᴴ *ᵥ 1 = 0 := by
  ext s
  have h0 := congrFun (coupledLaplacian_mulVec_one hW) s
  rw [conjTranspose_coupledLaplacian_eq_conjMatrix hW]
  simp only [Matrix.mulVec, dotProduct, conjMatrix_apply, Pi.one_apply, mul_one, Pi.zero_apply,
    ← map_sum]
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h0
  rw [h0, map_zero]

/-! ### Section 3.1: Quadratic Form, Argument Bounds, and Positive Semidefinite Components -/

/-- Pairwise squared-difference formula for the quadratic form of the coupled graph Laplacian:
`(L x, x)_{ℂ^n} = \frac{1}{2} ∑_{s, j} |x_s - x_j|^2 W_{sj}` for any symmetric `W`. -/
theorem cInner_coupledLaplacian_eq_half_sum {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (x : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x =
      (1 / 2 : ℂ) * ∑ s : n, ∑ j : n, ((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j := by
  have hnorm : ∀ s j : n,
      ((‖x s - x j‖ ^ 2 : ℝ) : ℂ) =
        x s * starRingEnd ℂ (x s) + x j * starRingEnd ℂ (x j) -
          x s * starRingEnd ℂ (x j) - x j * starRingEnd ℂ (x s) := by
    intro s j
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub]; ring
  simp_rw [hnorm]
  have h1 :
      (∑ s : n, ∑ j : n, x s * starRingEnd ℂ (x s) * W s j) =
        ∑ s : n, (∑ k : n, W k s) * x s * starRingEnd ℂ (x s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsum : (∑ j : n, W s j) = ∑ k : n, W k s :=
      Finset.sum_congr rfl fun k _ ↦ hW.apply k s
    rw [hsum]; ring
  have h2 :
      (∑ s : n, ∑ j : n, x j * starRingEnd ℂ (x j) * W s j) =
        ∑ s : n, (∑ k : n, W k s) * x s * starRingEnd ℂ (x s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  have h3 :
      (∑ s : n, ∑ j : n, x s * starRingEnd ℂ (x j) * W s j) =
        ∑ s : n, ∑ j : n, W s j * x j * starRingEnd ℂ (x s) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hW.apply j s]; ring
  have h4 :
      (∑ s : n, ∑ j : n, x j * starRingEnd ℂ (x s) * W s j) =
        ∑ s : n, ∑ j : n, W s j * x j * starRingEnd ℂ (x s) :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit :
      (∑ s : n, ∑ j : n,
          (x s * starRingEnd ℂ (x s) + x j * starRingEnd ℂ (x j) -
            x s * starRingEnd ℂ (x j) - x j * starRingEnd ℂ (x s)) * W s j) =
        2 * ((∑ s : n, (∑ k : n, W k s) * x s * starRingEnd ℂ (x s)) -
          ∑ s : n, ∑ j : n, W s j * x j * starRingEnd ℂ (x s)) := by
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
    ring
  rw [hsplit]
  have hLHS :
      cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x =
        (∑ s : n, (∑ k : n, W k s) * x s * starRingEnd ℂ (x s)) -
          ∑ s : n, ∑ j : n, W s j * x j * starRingEnd ℂ (x s) := by
    rw [cInner_def]
    have hrow :
        ∀ s : n,
          (Matrix.toEuclideanLin (coupledLaplacian W) x) s * starRingEnd ℂ (x s) =
            (∑ k : n, W k s) * x s * starRingEnd ℂ (x s) -
              ∑ j : n, W s j * x j * starRingEnd ℂ (x s) := by
      intro s
      rw [toEuclideanLin_apply]
      simp_rw [coupledLaplacian_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
        sub_mul, Finset.sum_mul]
      congr 1
      rw [Finset.sum_eq_single s
        (fun j _ hjs ↦ by rw [coupledDegree_apply_ne W hjs.symm, zero_mul, zero_mul])
        (fun hs ↦ absurd (Finset.mem_univ s) hs), coupledDegree_apply_same,
        Finset.sum_mul, Finset.sum_mul]
    simp_rw [hrow, Finset.sum_sub_distrib]
  rw [hLHS]; ring

/-- Real part of the coupled Laplacian quadratic form `(L x, x)_{ℂ^n}`. -/
theorem re_cInner_coupledLaplacian_eq_half_sum {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (x : EuclideanSpace ℂ n) :
    (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).re =
      (1 / 2 : ℝ) * ∑ s : n, ∑ j : n, ‖x s - x j‖ ^ 2 * (W s j).re := by
  rw [cInner_coupledLaplacian_eq_half_sum hW x]
  simp [-Complex.ofReal_pow]

/-- Imaginary part of the coupled Laplacian quadratic form `(L x, x)_{ℂ^n}`. -/
theorem im_cInner_coupledLaplacian_eq_half_sum {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (x : EuclideanSpace ℂ n) :
    (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).im =
      (1 / 2 : ℝ) * ∑ s : n, ∑ j : n, ‖x s - x j‖ ^ 2 * (W s j).im := by
  rw [cInner_coupledLaplacian_eq_half_sum hW x]
  simp [-Complex.ofReal_pow]

/-- Nonnegativity of `\mathrm{Re}(L x, x)` when `W` is symmetric with nonnegative real entries. -/
theorem re_cInner_coupledLaplacian_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (x : EuclideanSpace ℂ n) :
    0 ≤ (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).re := by
  rw [re_cInner_coupledLaplacian_eq_half_sum hW x]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hRe s j)

/-- Nonnegativity of `\mathrm{Im}(L x, x)` when `W` is symmetric with nonnegative imaginary
entries. -/
theorem im_cInner_coupledLaplacian_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hIm : ∀ s j, 0 ≤ (W s j).im)
    (x : EuclideanSpace ℂ n) :
    0 ≤ (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).im := by
  rw [im_cInner_coupledLaplacian_eq_half_sum hW x]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (hIm s j)

/-- Closed first-quadrant argument bound `\arg(L x, x)_{\mathbb{C}^n} \in [0, \pi / 2]` for any
symmetric weight matrix `W` with nonnegative real and imaginary entries. -/
theorem arg_cInner_coupledLaplacian_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) (x : EuclideanSpace ℂ n) :
    Complex.arg (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) ∈
      Set.Icc 0 (Real.pi / 2) :=
  ⟨Complex.arg_nonneg_iff.mpr (im_cInner_coupledLaplacian_nonneg hW hIm x),
    Complex.arg_le_pi_div_two_iff.mpr (Or.inl (re_cInner_coupledLaplacian_nonneg hW hRe x))⟩

/-- Strict open first-quadrant argument bound `\arg(L x, x)_{\mathbb{C}^n} \in (0, \pi / 2)`
whenever both real and imaginary parts of `(L x, x)` are strictly positive. -/
theorem arg_cInner_coupledLaplacian_mem_Ioo {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} {x : EuclideanSpace ℂ n}
    (hRePos : 0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).re)
    (hImPos : 0 < (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x).im) :
    Complex.arg (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) ∈
      Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hImPos.le)
      (Ne.symm fun h0 ↦ hImPos.ne' (Complex.arg_eq_zero_iff.mp h0).2),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hRePos)⟩

/-- Diagonal entry of `entryRe (coupledLaplacian W)` equals `∑_{k ≠ j} \mathrm{Re} W_{kj}`. -/
theorem entryRe_coupledLaplacian_diag {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (j : n) :
    entryRe (coupledLaplacian W) j j = ∑ k ∈ Finset.univ.erase j, (W k j).re := by
  simp only [entryRe_apply, coupledLaplacian_apply_same, Complex.sub_re, Complex.re_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring

/-- Diagonal entry of `entryIm (coupledLaplacian W)` equals `∑_{k ≠ j} \mathrm{Im} W_{kj}`. -/
theorem entryIm_coupledLaplacian_diag {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ)
    (j : n) :
    entryIm (coupledLaplacian W) j j = ∑ k ∈ Finset.univ.erase j, (W k j).im := by
  simp only [entryIm_apply, coupledLaplacian_apply_same, Complex.sub_im, Complex.im_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring

/-- Diagonal dominance of `entryRe (coupledLaplacian W)` when `\mathrm{Re} W_{sj} ≥ 0`. -/
theorem sum_abs_offDiag_le_entryRe_coupledLaplacian_diag {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hRe : ∀ s j, 0 ≤ (W s j).re) (j : n) :
    (∑ k ∈ Finset.univ.erase j, |entryRe (coupledLaplacian W) k j|) ≤
      entryRe (coupledLaplacian W) j j := by
  rw [entryRe_coupledLaplacian_diag]
  refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
  simp [Finset.ne_of_mem_erase hk, abs_of_nonneg (hRe k j)]

/-- Positive semidefiniteness of the entrywise real part `\mathrm{Re}(L)` when `W` is symmetric
with nonnegative real entries. -/
theorem posSemidef_entryRe_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re) :
    (entryRe (coupledLaplacian W)).PosSemidef := by
  have hSymm : (entryRe (coupledLaplacian W)).IsHermitian := by
    ext s j
    simp only [Matrix.conjTranspose_apply, star_trivial, entryRe_apply,
      (isSymm_coupledLaplacian hW).apply j s]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun x ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 fun s ↦ (x s : ℂ)
  have hquad :
      star x ⬝ᵥ (entryRe (coupledLaplacian W) *ᵥ x) =
        (cInner (Matrix.toEuclideanLin (coupledLaplacian W) xE) xE).re := by
    rw [cInner_def, Complex.re_sum]
    simp only [Matrix.mulVec, dotProduct, entryRe_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [xE]; ring
  rw [hquad]
  exact re_cInner_coupledLaplacian_nonneg hW hRe xE

/-- Positive semidefiniteness of the Hermitian real component `\mathfrak{Re} L` when `W` is
symmetric with nonnegative real entries. -/
theorem posSemidef_realPart_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re) :
    (Matrix.realPart (coupledLaplacian W)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_realPart (coupledLaplacian W)) fun x ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hquad :
      star x ⬝ᵥ (Matrix.realPart (coupledLaplacian W) *ᵥ x) =
        cInner (Matrix.toEuclideanLin (Matrix.realPart (coupledLaplacian W)) xE) xE := by
    rw [cInner_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [toEuclideanLin_apply]
    simp [Matrix.mulVec, dotProduct, xE, mul_comm]
  rw [hquad, cInner_realPart_left, Complex.zero_le_real]
  exact re_cInner_coupledLaplacian_nonneg hW hRe xE

/-- Positive semidefiniteness of the entrywise imaginary part `\mathrm{Im}(L)` when `W` is
symmetric with nonnegative imaginary entries. -/
theorem posSemidef_entryIm_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hIm : ∀ s j, 0 ≤ (W s j).im) :
    (entryIm (coupledLaplacian W)).PosSemidef := by
  have hSymm : (entryIm (coupledLaplacian W)).IsHermitian := by
    ext s j
    simp only [Matrix.conjTranspose_apply, star_trivial, entryIm_apply,
      (isSymm_coupledLaplacian hW).apply j s]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun x ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 fun s ↦ (x s : ℂ)
  have hquad :
      star x ⬝ᵥ (entryIm (coupledLaplacian W) *ᵥ x) =
        (cInner (Matrix.toEuclideanLin (coupledLaplacian W) xE) xE).im := by
    rw [cInner_def, Complex.im_sum]
    simp only [Matrix.mulVec, dotProduct, entryIm_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [xE]; ring
  rw [hquad]
  exact im_cInner_coupledLaplacian_nonneg hW hIm xE

/-- Positive semidefiniteness of the Hermitian imaginary component `\mathfrak{Im} L` when `W` is
symmetric with nonnegative imaginary entries. -/
theorem posSemidef_imagPart_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hIm : ∀ s j, 0 ≤ (W s j).im) :
    (Matrix.imagPart (coupledLaplacian W)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_imagPart (coupledLaplacian W)) fun x ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hquad :
      star x ⬝ᵥ (Matrix.imagPart (coupledLaplacian W) *ᵥ x) =
        cInner (Matrix.toEuclideanLin (Matrix.imagPart (coupledLaplacian W)) xE) xE := by
    rw [cInner_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [toEuclideanLin_apply]
    simp [Matrix.mulVec, dotProduct, xE, mul_comm]
  rw [hquad, cInner_imagPart_left, Complex.zero_le_real]
  exact im_cInner_coupledLaplacian_nonneg hW hIm xE

/-! ### Section 3.1: Kernel Characterization, Adjoint Kernel, Range Splitting, and Witnesses -/

/-- Support graph of a complex weight matrix `W`, with an edge between distinct vertices `s` and
`j` whenever `W s j ≠ 0` or `W j s ≠ 0`. -/
def supportGraph {n : Type*} (W : Matrix n n ℂ) : SimpleGraph n where
  Adj s j := s ≠ j ∧ (W s j ≠ 0 ∨ W j s ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `supportGraph`. -/
theorem supportGraph_def {n : Type*} (W : Matrix n n ℂ) :
    supportGraph W =
      { Adj := fun s j ↦ s ≠ j ∧ (W s j ≠ 0 ∨ W j s ≠ 0)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- General adjacency characterization for `supportGraph`. -/
theorem supportGraph_adj {n : Type*} (W : Matrix n n ℂ) (s j : n) :
    (supportGraph W).Adj s j ↔ s ≠ j ∧ (W s j ≠ 0 ∨ W j s ≠ 0) := Iff.rfl

/-- Simplified adjacency characterization for `supportGraph W` when `W` is symmetric. -/
@[simp, grind =]
theorem supportGraph_adj_of_isSymm {n : Type*} {W : Matrix n n ℂ} (hW : W.IsSymm) (s j : n) :
    (supportGraph W).Adj s j ↔ s ≠ j ∧ W s j ≠ 0 := by
  simp [supportGraph_adj, hW.apply j s]

/-- Connected `3 × 3` symmetric nonnegative-weight witness with nonzero degrees where `D =
coupledDegree W` fails to commute with `W` because vertex degrees are unequal. -/
theorem not_commute_coupledDegree_witness :
    ∃ W : Matrix (Fin 3) (Fin 3) ℂ,
      W.IsSymm ∧
      (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, 0 ≤ (W s j).im) ∧
      (supportGraph W).Connected ∧
      (∀ s, coupledDegree W s s ≠ 0) ∧
      coupledDegree W * W ≠ W * coupledDegree W := by
  let W : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun s j ↦
      if (s = 0 ∧ j = 1) ∨ (s = 1 ∧ j = 0) ∨ (s = 1 ∧ j = 2) ∨ (s = 2 ∧ j = 1) then
        1 + Complex.I
      else 0
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hRe : ∀ s j, 0 ≤ (W s j).re := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hIm : ∀ s j, 0 ≤ (W s j).im := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hadj01 : (supportGraph W).Adj 0 1 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; exact ⟨by decide, by simpa [W] using h1I⟩
  have hadj12 : (supportGraph W).Adj 1 2 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; exact ⟨by decide, by simpa [W] using h1I⟩
  have hConn : (supportGraph W).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach1 : ∀ k : Fin 3, (supportGraph W).Reachable k 1 := fun k ↦ by
      fin_cases k
      · exact hadj01.reachable
      · exact .rfl
      · exact hadj12.symm.reachable
    exact (hreach1 u).trans (hreach1 v).symm
  have hDeg : ∀ s : Fin 3, coupledDegree W s s ≠ 0 := by
    intro s; fin_cases s <;>
      · intro h0
        have hre := congrArg Complex.re h0
        simp [W, Fin.sum_univ_three] at hre
  have hNe : coupledDegree W * W ≠ W * coupledDegree W := by
    intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    rw [coupledDegree_def, Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
    have him := congrArg Complex.im h01
    simp [W, Fin.sum_univ_three] at him
  exact ⟨W, hWsymm, hRe, hIm, hConn, hDeg, hNe⟩

/-- Connected `2 × 2` symmetric nonnegative real-weight witness (`\mathrm{Im}\, W = 0`) and
non-constant vector `x` with `(L x, x) ≠ 0` and `\arg(L x, x) = 0 \notin (0, \pi / 2)`. -/
theorem arg_cInner_coupledLaplacian_eq_zero_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)),
      W.IsSymm ∧
      (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, 0 ≤ (W s j).im) ∧
      (supportGraph W).Connected ∧
      (∀ s, coupledDegree W s s ≠ 0) ∧
      cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x ≠ 0 ∧
      Complex.arg (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) = 0 ∧
      Complex.arg (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) ∉
        Set.Ioo 0 (Real.pi / 2) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun s j ↦ if s = j then 0 else 1
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hRe : ∀ s j, 0 ≤ (W s j).re := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hIm : ∀ s j, 0 ≤ (W s j).im := by intro s j; fin_cases s <;> fin_cases j <;> simp [W]
  have hadj01 : (supportGraph W).Adj 0 1 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; simp [W]
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl⟩
  have hDeg : ∀ s, coupledDegree W s s ≠ 0 := by
    intro s; fin_cases s <;> simp [W, Fin.sum_univ_two]
  have hval : cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x = (4 : ℂ) := by
    rw [cInner_def, Fin.sum_univ_two, toEuclideanLin_apply, toEuclideanLin_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [W, x, Fin.sum_univ_two]
    norm_num
  have harg : Complex.arg (cInner (Matrix.toEuclideanLin (coupledLaplacian W) x) x) = 0 := by
    rw [hval]; exact Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)
  exact ⟨W, x, hWsymm, hRe, hIm, hConn, hDeg, by rw [hval]; norm_num, harg,
    by rw [harg]; simp⟩

/-- A vector `x` lies in the kernel of `coupledLaplacian W` (for symmetric `W` with nonnegative
real and imaginary entries) if and only if `x` is constant across every edge with `W s j ≠ 0`. -/
theorem coupledLaplacian_mulVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) (x : n → ℂ) :
    coupledLaplacian W *ᵥ x = 0 ↔ ∀ s j : n, W s j ≠ 0 → x s = x j := by
  constructor
  · intro hx s j hWsj
    let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have hLx : Matrix.toEuclideanLin (coupledLaplacian W) xE = 0 := by
      ext k
      simpa [Matrix.toLpLin_apply, xE] using congrFun hx k
    have hzero : cInner (Matrix.toEuclideanLin (coupledLaplacian W) xE) xE = 0 := by
      rw [hLx, cInner_zero_left]
    have hre_zero :
        ∑ u : n, ∑ v : n, ‖xE u - xE v‖ ^ 2 * (W u v).re = 0 := by
      have h := re_cInner_coupledLaplacian_eq_half_sum hW xE
      rw [hzero, Complex.zero_re] at h; linarith
    have him_zero :
        ∑ u : n, ∑ v : n, ‖xE u - xE v‖ ^ 2 * (W u v).im = 0 := by
      have h := im_cInner_coupledLaplacian_eq_half_sum hW xE
      rw [hzero, Complex.zero_im] at h; linarith
    have hre_term : ‖xE s - xE j‖ ^ 2 * (W s j).re = 0 := by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hRe u v)).mp hre_zero
        s (Finset.mem_univ s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        mul_nonneg (sq_nonneg _) (hRe s v)).mp hrow j (Finset.mem_univ j)
    have him_term : ‖xE s - xE j‖ ^ 2 * (W s j).im = 0 := by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hIm u v)).mp him_zero
        s (Finset.mem_univ s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        mul_nonneg (sq_nonneg _) (hIm s v)).mp hrow j (Finset.mem_univ j)
    have hsq : ‖xE s - xE j‖ ^ 2 = 0 := by
      by_contra hnsq
      apply hWsj
      exact Complex.ext ((mul_eq_zero.mp hre_term).resolve_left hnsq)
        ((mul_eq_zero.mp him_term).resolve_left hnsq)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hx
    ext s
    simp only [Matrix.mulVec, dotProduct, coupledLaplacian_def, Matrix.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [Finset.sum_eq_single s
      (fun j _ hjs ↦ by rw [coupledDegree_apply_ne W hjs.symm, zero_mul])
      (fun hs ↦ absurd (Finset.mem_univ s) hs),
      coupledDegree_apply_same, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hW.apply s j]
    by_cases h0 : W s j = 0
    · simp [h0]
    · rw [hx s j h0, sub_self]

/-- Kernel equality `\mathrm{N}(L) = \mathrm{N}(L^*)` for the coupled graph Laplacian `L`. -/
theorem ker_coupledLaplacian_eq_ker_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) :
    LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W)) =
      LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W)ᴴ) := by
  ext x
  simp only [LinearMap.mem_ker]
  have hker₁ :
      Matrix.toEuclideanLin (coupledLaplacian W) x = 0 ↔
        coupledLaplacian W *ᵥ x.ofLp = 0 := by
    rw [Matrix.toLpLin_apply]
    exact ⟨congrArg WithLp.ofLp, fun h ↦ by simp [h]⟩
  have hker₂ :
      Matrix.toEuclideanLin (coupledLaplacian W)ᴴ x = 0 ↔
        (coupledLaplacian W)ᴴ *ᵥ x.ofLp = 0 := by
    rw [Matrix.toLpLin_apply]
    exact ⟨congrArg WithLp.ofLp, fun h ↦ by simp [h]⟩
  rw [hker₁, hker₂, conjTranspose_coupledLaplacian_eq_conjMatrix hW]
  have hconj :
      conjMatrix (coupledLaplacian W) *ᵥ x.ofLp = 0 ↔
        coupledLaplacian W *ᵥ star x.ofLp = 0 := by
    constructor <;> intro h <;> ext s <;>
      simpa [Matrix.mulVec, dotProduct] using congrArg (starRingEnd ℂ) (congrFun h s)
  rw [hconj, coupledLaplacian_mulVec_eq_zero_iff hW hRe hIm,
    coupledLaplacian_mulVec_eq_zero_iff hW hRe hIm]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ star_inj.symm

/-- Range characterization `\mathrm{R}(L) = \mathrm{N}(L)^\perp` for the coupled graph Laplacian
`L`. -/
theorem range_coupledLaplacian_eq_ker_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) :
    LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W)) =
      (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W)))ᗮ := by
  let T := Matrix.toEuclideanLin (coupledLaplacian W)
  have hker : LinearMap.ker T = LinearMap.ker T.adjoint := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact ker_coupledLaplacian_eq_ker_conjTranspose hW hRe hIm
  have horth := LinearMap.orthogonal_ker T.adjoint
  rw [LinearMap.adjoint_adjoint, ← hker] at horth
  exact horth.symm

/-- Direct-sum decomposition `ℂ^n = \mathrm{N}(L) ⊕ \mathrm{R}(L)` for the coupled graph Laplacian
`L`. -/
theorem isCompl_ker_range_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) :
    IsCompl (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W)))
      (LinearMap.range (Matrix.toEuclideanLin (coupledLaplacian W))) := by
  rw [range_coupledLaplacian_eq_ker_orthogonal hW hRe hIm]
  exact Submodule.isCompl_orthogonal _

/-- When `supportGraph W` is connected, the kernel of `coupledLaplacian W` consists precisely of
the constant vectors `fun _ ↦ a`. -/
theorem coupledLaplacian_mulVec_eq_zero_iff_const {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) (hConn : (supportGraph W).Connected) (x : n → ℂ) :
    coupledLaplacian W *ᵥ x = 0 ↔ ∃ a : ℂ, x = fun _ ↦ a := by
  rw [coupledLaplacian_mulVec_eq_zero_iff hW hRe hIm]
  constructor
  · intro hx
    obtain ⟨s₀⟩ := hConn.nonempty
    refine ⟨x s₀, funext fun j ↦ ?_⟩
    obtain ⟨p⟩ := hConn.preconnected j s₀
    induction p with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      exact (hx u v ((supportGraph_adj_of_isSymm hW u v).mp hadj).2).trans ih
  · rintro ⟨a, rfl⟩ _ _ _; rfl

/-- When `supportGraph W` is connected, the kernel `\mathrm{N}(L)` of the coupled graph Laplacian
has complex dimension `1`. -/
theorem finrank_ker_coupledLaplacian_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) (hConn : (supportGraph W).Connected) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W))) = 1 := by
  let v₁ : EuclideanSpace ℂ n := WithLp.toLp 2 fun _ : n ↦ (1 : ℂ)
  have hv₁ : v₁ ≠ 0 := by
    obtain ⟨s₀⟩ := hConn.nonempty
    intro h0
    have hs₀ : v₁ s₀ = 0 := by simp [h0]
    simp [v₁] at hs₀
  have hspan :
      LinearMap.ker (Matrix.toEuclideanLin (coupledLaplacian W)) = Submodule.span ℂ {v₁} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    have hker :
        Matrix.toEuclideanLin (coupledLaplacian W) x = 0 ↔
          coupledLaplacian W *ᵥ x.ofLp = 0 := by
      rw [Matrix.toLpLin_apply]
      exact ⟨congrArg WithLp.ofLp, fun h ↦ by simp [h]⟩
    rw [hker, coupledLaplacian_mulVec_eq_zero_iff_const hW hRe hIm hConn]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      ext s
      simpa [v₁] using (congrFun ha s).symm
    · rintro ⟨a, rfl⟩
      exact ⟨a, funext fun s ↦ by simp [v₁]⟩
  rw [hspan, finrank_span_singleton hv₁]

/-! ### Section 3.1: Trace Identities for `X^* L X` -/

/-- Coordinate trace formula `\mathrm{tr}(X^* M X) = ∑_q (M x_q, x_q)_{ℂ^n}` over the columns `x_q`
of `X`. -/
theorem trace_conjTranspose_mul_eq_sum_cInner {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (M : Matrix n n ℂ) (X : Matrix n m ℂ) :
    (Xᴴ * M * X).trace =
      ∑ q : m, cInner (Matrix.toEuclideanLin M (colVec X q)) (colVec X q) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cInner_def]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply,
    toEuclideanLin_apply, colVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace-distance identity `\mathrm{tr}(X^* L X) = \frac{1}{2} ∑_{s, j} ‖x_s^· - x_j^·‖_{ℂ^m}^2
W_{sj}` for any symmetric weight matrix `W : Matrix n n ℂ` and embedding matrix
`X : Matrix n m ℂ`. -/
theorem trace_conjTranspose_mul_coupledLaplacian_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {W : Matrix n n ℂ} (hW : W.IsSymm) (X : Matrix n m ℂ) :
    (Xᴴ * coupledLaplacian W * X).trace =
      (1 / 2 : ℂ) * ∑ s : n, ∑ j : n, ((‖rowVec X s - rowVec X j‖ ^ 2 : ℝ) : ℂ) * W s j := by
  rw [trace_conjTranspose_mul_eq_sum_cInner]
  simp_rw [cInner_coupledLaplacian_eq_half_sum hW, ← Finset.mul_sum, norm_rowVec_sub_sq,
    Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [colVec_apply]

/-- Under `X^* D X = e^{i\theta} I` on a square matrix `X`, both `X` and `D = coupledDegree W` are
invertible and `X X^* = e^{i\theta} D^{-1}`. -/
theorem mul_conjTranspose_eq_exp_smul_inv_coupledDegree {n : Type*} [Fintype n] [DecidableEq n]
    (W X : Matrix n n ℂ) {θ : ℝ}
    (hX : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ)) :
    IsUnit X ∧ IsUnit (coupledDegree W) ∧
      X * Xᴴ = Complex.exp (Complex.I * θ) • (coupledDegree W)⁻¹ := by
  set c : ℂ := Complex.exp (Complex.I * θ)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have h1 : (c⁻¹ • (Xᴴ * coupledDegree W)) * X = 1 := by
    rw [Matrix.smul_mul, hX, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 : X * (c⁻¹ • (Xᴴ * coupledDegree W)) = 1 := mul_eq_one_comm.mp h1
  have h3 : (c⁻¹ • (X * Xᴴ)) * coupledDegree W = 1 := by
    simpa [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] using h2
  have h4 : coupledDegree W * (c⁻¹ • (X * Xᴴ)) = 1 := mul_eq_one_comm.mp h3
  have hXunit : IsUnit X := ⟨⟨X, c⁻¹ • (Xᴴ * coupledDegree W), h2, h1⟩, rfl⟩
  have hDunit : IsUnit (coupledDegree W) :=
    ⟨⟨coupledDegree W, c⁻¹ • (X * Xᴴ), h4, h3⟩, rfl⟩
  have hDinv : (coupledDegree W)⁻¹ = c⁻¹ • (X * Xᴴ) := Matrix.inv_eq_left_inv h3
  refine ⟨hXunit, hDunit, ?_⟩
  rw [hDinv, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Under the phase-scaled `D`-orthonormality constraint `X^* D X = e^{i\theta} I` on a square
matrix `X : Matrix n n ℂ`, the trace `\mathrm{tr}(X^* L X)` equals
`e^{i\theta} \, \mathrm{tr}(D^{-1} L)`. -/
theorem trace_conjTranspose_mul_coupledLaplacian_eq_of_conjTranspose_mul_coupledDegree
    {n : Type*} [Fintype n] [DecidableEq n] (W X : Matrix n n ℂ) {θ : ℝ}
    (hX : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ)) :
    (Xᴴ * coupledLaplacian W * X).trace =
      Complex.exp (Complex.I * θ) * ((coupledDegree W)⁻¹ * coupledLaplacian W).trace := by
  obtain ⟨_, _, hXX⟩ := mul_conjTranspose_eq_exp_smul_inv_coupledDegree W X hX
  calc
    (Xᴴ * coupledLaplacian W * X).trace
      = ((X * Xᴴ) * coupledLaplacian W).trace := by rw [Matrix.trace_mul_cycle]
    _ = ((Complex.exp (Complex.I * θ) • (coupledDegree W)⁻¹) * coupledLaplacian W).trace := by
          rw [hXX]
    _ = Complex.exp (Complex.I * θ) * ((coupledDegree W)⁻¹ * coupledLaplacian W).trace := by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-! ### Subsection 3.1.3: Characteristic of the Mapping -/

/-- Complex weight matrix `W_{sj} = \psi(x_s, x_j)` generated by a pairwise kernel
`\psi : \alpha → \alpha → ℂ` evaluated on sample points `x : n → \alpha`. -/
def weightMatrixOfKernel {n α : Type*} (ψ : α → α → ℂ) (x : n → α) : Matrix n n ℂ :=
  Matrix.of fun s j ↦ ψ (x s) (x j)

/-- Definitional unfolding of `weightMatrixOfKernel`. -/
theorem weightMatrixOfKernel_def {n α : Type*} (ψ : α → α → ℂ) (x : n → α) :
    weightMatrixOfKernel ψ x = Matrix.of fun s j ↦ ψ (x s) (x j) := by rfl

/-- Entry evaluation of `weightMatrixOfKernel`. -/
@[simp, grind =]
theorem weightMatrixOfKernel_apply {n α : Type*} (ψ : α → α → ℂ) (x : n → α) (s j : n) :
    weightMatrixOfKernel ψ x s j = ψ (x s) (x j) := by rfl

/-- Symmetry of `weightMatrixOfKernel ψ x` when `ψ` is symmetric. -/
theorem isSymm_weightMatrixOfKernel {n α : Type*} {ψ : α → α → ℂ}
    (hψ : ∀ u v, ψ u v = ψ v u) (x : n → α) :
    (weightMatrixOfKernel ψ x).IsSymm := by
  ext s j; exact hψ (x j) (x s)

/-- Mapping characteristic functional `f(\psi) = e^{i\theta} ∑_j (1 - W_{jj} / D_{jj})`. -/
noncomputable def mappingCharacteristic {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * θ) * ∑ j : n, (1 - W j j / coupledDegree W j j)

/-- Definitional unfolding of `mappingCharacteristic`. -/
theorem mappingCharacteristic_def {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℂ) (θ : ℝ) :
    mappingCharacteristic W θ =
      Complex.exp (Complex.I * θ) * ∑ j : n, (1 - W j j / coupledDegree W j j) := by rfl

/-- Explicit diagonal sum formula `\mathrm{tr}(D^{-1} L) = ∑_j (1 - W_{jj} / D_{jj})` when every
degree `D_{jj}` is nonzero. -/
theorem trace_inv_coupledDegree_mul_coupledLaplacian {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hD : ∀ j : n, coupledDegree W j j ≠ 0) :
    ((coupledDegree W)⁻¹ * coupledLaplacian W).trace =
      ∑ j : n, (1 - W j j / coupledDegree W j j) := by
  have hmul :
      (Matrix.diagonal fun j ↦ (coupledDegree W j j)⁻¹) * coupledDegree W = 1 := by
    conv_lhs => rhs; rw [coupledDegree_def]
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun j : n ↦ (coupledDegree W j j)⁻¹ * ∑ k : n, W k j) = fun _ ↦ 1 := by
      ext j
      rw [← coupledDegree_apply_same, inv_mul_cancel₀ (hD j)]
    rw [h1, Matrix.diagonal_one]
  rw [Matrix.inv_eq_left_inv hmul, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, coupledLaplacian_def, Matrix.sub_apply]
  have hdj : coupledDegree W j j ≠ 0 := hD j
  field_simp [hdj]

/-- Under `D_{jj} ≠ 0` and `X^* D X = e^{i\theta} I`, `\mathrm{tr}(X^* L X)` equals the mapping
characteristic `mappingCharacteristic W θ`. -/
theorem trace_conjTranspose_mul_coupledLaplacian_eq_mappingCharacteristic
    {n : Type*} [Fintype n] [DecidableEq n] {W X : Matrix n n ℂ} {θ : ℝ}
    (hD : ∀ j : n, coupledDegree W j j ≠ 0)
    (hX : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ)) :
    (Xᴴ * coupledLaplacian W * X).trace = mappingCharacteristic W θ := by
  rw [trace_conjTranspose_mul_coupledLaplacian_eq_of_conjTranspose_mul_coupledDegree W X hX,
    trace_inv_coupledDegree_mul_coupledLaplacian hD, mappingCharacteristic_def]

/-- Under symmetry of `W`, nonzero degrees `D_{jj} ≠ 0`, and `X^* D X = e^{i\theta} I`, the
weighted sum of squared row distances equals `2 * mappingCharacteristic W θ`. -/
theorem sum_rowVec_sub_sq_mul_eq_two_mul_mappingCharacteristic
    {n : Type*} [Fintype n] [DecidableEq n] {W X : Matrix n n ℂ} {θ : ℝ}
    (hW : W.IsSymm) (hD : ∀ j : n, coupledDegree W j j ≠ 0)
    (hX : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ)) :
    (∑ s : n, ∑ j : n, ((‖rowVec X s - rowVec X j‖ ^ 2 : ℝ) : ℂ) * W s j) =
      2 * mappingCharacteristic W θ := by
  have htr := trace_conjTranspose_mul_coupledLaplacian_eq_mappingCharacteristic hD hX
  rw [trace_conjTranspose_mul_coupledLaplacian_mul hW X] at htr
  linear_combination 2 * htr

/-- Bound `‖W_{jj}‖ ≤ ‖D_{jj}‖` when the `j`-th column of `W` has nonnegative real and imaginary
parts. -/
theorem norm_diag_le_norm_coupledDegree {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} {j : n}
    (hCol : ∀ k : n, 0 ≤ (W k j).re ∧ 0 ≤ (W k j).im) :
    ‖W j j‖ ≤ ‖coupledDegree W j j‖ := by
  have hre : (W j j).re ≤ (coupledDegree W j j).re := by
    rw [coupledDegree_apply_same, Complex.re_sum]
    exact Finset.single_le_sum (fun k _ ↦ (hCol k).1) (Finset.mem_univ j)
  have him : (W j j).im ≤ (coupledDegree W j j).im := by
    rw [coupledDegree_apply_same, Complex.im_sum]
    exact Finset.single_le_sum (fun k _ ↦ (hCol k).2) (Finset.mem_univ j)
  have hre0 : 0 ≤ (W j j).re := (hCol j).1
  have him0 : 0 ≤ (W j j).im := (hCol j).2
  have hsq : Complex.normSq (W j j) ≤ Complex.normSq (coupledDegree W j j) := by
    simp only [Complex.normSq_apply]; nlinarith
  rw [Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_le_sqrt hsq

/-- Diagonal ratio bound `‖W_{jj} / D_{jj}‖ ≤ 1` when `D_{jj} ≠ 0` and the `j`-th column of `W`
has nonnegative real and imaginary parts. -/
theorem norm_diag_div_coupledDegree_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} {j : n} (hD : coupledDegree W j j ≠ 0)
    (hCol : ∀ k : n, 0 ≤ (W k j).re ∧ 0 ≤ (W k j).im) :
    ‖W j j / coupledDegree W j j‖ ≤ 1 := by
  rw [norm_div]
  exact (div_le_one₀ (norm_pos_iff.mpr hD)).mpr (norm_diag_le_norm_coupledDegree hCol)

/-- When `W` has zero diagonal (`W_{ss} = 0`), the mapping characteristic equals `n e^{i\theta}`. -/
theorem mappingCharacteristic_of_diag_zero {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (θ : ℝ) (hDiag : ∀ s : n, W s s = 0) :
    mappingCharacteristic W θ = (Fintype.card n : ℂ) * Complex.exp (Complex.I * θ) := by
  simp [mappingCharacteristic_def, hDiag, mul_comm]

/-- When `W` has zero diagonal (`W_{ss} = 0`) and nonzero degrees (`D_{ss} ≠ 0`),
`\mathrm{tr}(D^{-1} L) = n`. -/
theorem trace_inv_coupledDegree_mul_coupledLaplacian_of_diag_zero
    {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hDiag : ∀ s : n, W s s = 0) (hD : ∀ s : n, coupledDegree W s s ≠ 0) :
    ((coupledDegree W)⁻¹ * coupledLaplacian W).trace = (Fintype.card n : ℂ) := by
  rw [trace_inv_coupledDegree_mul_coupledLaplacian hD]
  simp [hDiag]

/-- Unit-degree zero-diagonal benchmark (`D_{ss} = 1` and `W_{ss} = 0`, as for row/column
probability distributions without self-loops): for any `X` satisfying `X^* X = e^{i\theta} I`,
`\mathrm{tr}(X^* L X) = n e^{i\theta}`. -/
theorem trace_conjTranspose_mul_coupledLaplacian_of_diag_zero_of_coupledDegree_eq_one
    {n : Type*} [Fintype n] [DecidableEq n] {W X : Matrix n n ℂ} {θ : ℝ}
    (hDiag : ∀ s : n, W s s = 0) (hD1 : ∀ s : n, coupledDegree W s s = 1)
    (hX : Xᴴ * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ)) :
    (Xᴴ * coupledLaplacian W * X).trace = (Fintype.card n : ℂ) * Complex.exp (Complex.I * θ) := by
  have hDeq : coupledDegree W = 1 := by
    ext s j
    by_cases hsj : s = j
    · subst hsj
      rw [Matrix.one_apply_eq]
      exact hD1 s
    · rw [coupledDegree_apply_ne W hsj, Matrix.one_apply_ne hsj]
  have hDne : ∀ s : n, coupledDegree W s s ≠ 0 := fun s ↦ by rw [hD1 s]; exact one_ne_zero
  have hX' : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) := by
    rwa [hDeq, Matrix.mul_one]
  rw [trace_conjTranspose_mul_coupledLaplacian_eq_mappingCharacteristic hDne hX',
    mappingCharacteristic_of_diag_zero θ hDiag]

/-- Unconditional non-degenerate `2 × 2` witness for the pairwise row-distance trace identity,
phase-scaled `D`-orthonormality trace invariance, and `mappingCharacteristic` at `\theta = \pi / 4`
with strictly positive real and imaginary symmetric weights `W_{sj} = 1 + i`, non-Hermitian `L`,
connected support graph, nonzero degrees, and non-diagonal `X` satisfying
`X^* D X = e^{i\pi/4} I`. -/
theorem coupledLaplacian_phaseTrace_witness :
    ∃ W X : Matrix (Fin 2) (Fin 2) ℂ,
      W.IsSymm ∧
      (∀ s j, 0 < (W s j).re) ∧
      (∀ s j, 0 < (W s j).im) ∧
      ¬(coupledLaplacian W).IsHermitian ∧
      (supportGraph W).Connected ∧
      (∀ s, coupledDegree W s s ≠ 0) ∧
      (∀ d : Fin 2 → ℂ, X ≠ Matrix.diagonal d) ∧
      Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * (Real.pi / 4)) • 1 ∧
      IsUnit X ∧
      IsUnit (coupledDegree W) ∧
      (Xᴴ * coupledLaplacian W * X).trace = mappingCharacteristic W (Real.pi / 4) ∧
      (Xᴴ * coupledLaplacian W * X).trace =
        (1 / 2 : ℂ) * ∑ s : Fin 2, ∑ j : Fin 2,
          ((‖rowVec X s - rowVec X j‖ ^ 2 : ℝ) : ℂ) * W s j ∧
      ‖W 0 0 / coupledDegree W 0 0‖ = 1 / 2 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1 + Complex.I
  let r : ℝ := (2 * Real.sqrt (Real.sqrt 2))⁻¹
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, -1]]
  let X : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ) • M
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hRe : ∀ s j, 0 < (W s j).re := fun s j ↦ by simp [W]
  have hIm : ∀ s j, 0 < (W s j).im := fun s j ↦ by simp [W]
  have hNotHerm : ¬(coupledLaplacian W).IsHermitian := by
    intro hH
    have h00 := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp [W, coupledLaplacian_def, coupledDegree_def] at h00
    norm_num at h00
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hadj01 : (supportGraph W).Adj 0 1 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; exact ⟨by decide, by simpa [W] using h1I⟩
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl⟩
  have hDeg : ∀ s, coupledDegree W s s ≠ 0 := fun s h0 ↦ by
    have hre := congrArg Complex.re h0
    simp [W] at hre
  have hr_pos : 0 < r := by positivity
  have hXnonDiag : ∀ d : Fin 2 → ℂ, X ≠ Matrix.diagonal d := by
    intro d hd
    have h01 := congrFun (congrFun hd 0) 1
    exact hr_pos.ne' (by simpa [X, M] using h01)
  have hDeq : coupledDegree W = (2 * (1 + Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext s j; fin_cases s <;> fin_cases j <;> simp [W] <;> ring
  have hMM : Mᴴ * M = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext s j; fin_cases s <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsq2 : (2 * Real.sqrt (Real.sqrt 2)) ^ 2 = 4 * Real.sqrt 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]; norm_num
  have hr2 : r ^ 2 * (4 * Real.sqrt 2) = 1 := by
    dsimp only [r]
    rw [inv_pow, hsq2, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr two_pos))]
  have h1I_exp :
      (1 + Complex.I : ℂ) =
        (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hsqrt2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos (Real.pi / 4),
      ← Complex.ofReal_sin (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four, mul_add,
      ← mul_assoc, ← Complex.ofReal_mul, hsqrt2]
    simp
  have hXDX' :
      Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • 1 := by
    dsimp only [X]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hDeq, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, hMM,
      smul_smul, smul_smul, smul_smul]
    congr 1
    rw [h1I_exp]
    have hcoef :
        (r : ℂ) * (r : ℂ) * (2 * ((Real.sqrt 2 : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))) * 2 =
          ((r ^ 2 * (4 * Real.sqrt 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hcoef, hr2, Complex.ofReal_one, one_mul]
  have hXDX : Xᴴ * coupledDegree W * X = Complex.exp (Complex.I * (Real.pi / 4)) • 1 := by
    simpa [Complex.ofReal_div] using hXDX'
  obtain ⟨hXunit, hDunit, _⟩ := mul_conjTranspose_eq_exp_smul_inv_coupledDegree W X hXDX'
  have hTraceMap :=
    trace_conjTranspose_mul_coupledLaplacian_eq_mappingCharacteristic hDeg hXDX'
  have hTraceLem1 := trace_conjTranspose_mul_coupledLaplacian_mul hWsymm X
  have hRatio : ‖W 0 0 / coupledDegree W 0 0‖ = 1 / 2 := by
    have hdiv : W 0 0 / coupledDegree W 0 0 = (1 / 2 : ℂ) := by
      rw [coupledDegree_apply_same, Fin.sum_univ_two]
      simp only [W, Matrix.of_apply]
      rw [show (1 + Complex.I) + (1 + Complex.I) = (1 + Complex.I) * 2 by ring,
        div_mul_cancel_left₀ h1I]
      norm_num
    rw [hdiv]
    norm_num
  exact ⟨W, X, hWsymm, hRe, hIm, hNotHerm, hConn, hDeg, hXnonDiag, hXDX, hXunit, hDunit,
    hTraceMap, hTraceLem1, hRatio⟩

/-- Unconditional non-degenerate `2 × 2` witness for the zero-diagonal unit-degree benchmark
(`W_{ss} = 0` and `D_{ss} = 1` for real symmetric `W`, and complex non-diagonal `X` satisfying
`X^* X = e^{i\theta} I` giving `\mathrm{tr}(X^* L X) = 2 e^{i\theta}`). -/
theorem coupledLaplacian_unitDegree_witness :
    ∃ (W X : Matrix (Fin 2) (Fin 2) ℂ) (θ : ℝ),
      W.IsSymm ∧
      (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, (W s j).im = 0) ∧
      (supportGraph W).Connected ∧
      (∀ s, W s s = 0) ∧
      (∀ s, coupledDegree W s s = 1) ∧
      (∀ d : Fin 2 → ℂ, X ≠ Matrix.diagonal d) ∧
      Xᴴ * X = Complex.exp (Complex.I * θ) • 1 ∧
      (Xᴴ * coupledLaplacian W * X).trace = mappingCharacteristic W θ ∧
      (Xᴴ * coupledLaplacian W * X).trace = 2 * Complex.exp (Complex.I * θ) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun s j ↦ if s = j then 0 else 1
  let θ : ℝ := 2 * Real.pi
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![Complex.I, 1]]
  let X : Matrix (Fin 2) (Fin 2) ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • M
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hRe : ∀ s j, 0 ≤ (W s j).re := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W]
  have hIm : ∀ s j, (W s j).im = 0 := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W]
  have hadj01 : (supportGraph W).Adj 0 1 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; simp [W]
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl⟩
  have hDiag : ∀ s, W s s = 0 := fun s ↦ by fin_cases s <;> simp [W]
  have hDeg1 : ∀ s, coupledDegree W s s = 1 := fun s ↦ by
    fin_cases s <;> simp [W, Fin.sum_univ_two]
  have hXnonDiag : ∀ d : Fin 2 → ℂ, X ≠ Matrix.diagonal d := by
    intro d hd
    have h01 := congrFun (congrFun hd 0) 1
    simp [X, M] at h01
  have hMM : Mᴴ * M = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext s j
    fin_cases s
    · fin_cases j
      · simp [M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hexp : Complex.exp (Complex.I * θ) = 1 := by
    dsimp only [θ]
    rw [mul_comm Complex.I, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have hXX : Xᴴ * X = Complex.exp (Complex.I * θ) • 1 := by
    dsimp only [X]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, hMM, smul_smul, smul_smul, hexp, one_smul]
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hTrace :=
    trace_conjTranspose_mul_coupledLaplacian_of_diag_zero_of_coupledDegree_eq_one hDiag hDeg1 hXX
  have hMap : mappingCharacteristic W θ = 2 * Complex.exp (Complex.I * θ) := by
    simpa using mappingCharacteristic_of_diag_zero θ hDiag
  exact ⟨W, X, θ, hWsymm, hRe, hIm, hConn, hDiag, hDeg1, hXnonDiag, hXX,
    hTrace.trans hMap.symm, hTrace⟩

end Papers.arxiv_2510_26631
