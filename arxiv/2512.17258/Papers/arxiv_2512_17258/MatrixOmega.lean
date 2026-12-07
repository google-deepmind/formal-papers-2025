module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QuantumWalk.MatrixSpectralProj
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.LinearAlgebra.Eigenspace.Matrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Spectral Projections, Main Eigenvalues, and the $\omega$-Function of a Symmetric Matrix

This module develops main eigenvalues, all-ones spectral projection weights, and the rational
$\omega$-function associated with a real symmetric matrix $A \in M_\iota(\mathbb{R})$ over an
arbitrary finite index type $\iota$, built on canonical `spectrum ℝ A`,
`Matrix.euclideanEigenspace`, and `Matrix.realSpectralProj`, establishing its resolvent
representation, regularity, Wronskian-type derivative bound, and asymptotic and polar limits.

## Main declarations

- **Spectrum, main eigenvalues & poles**: `Papers.arxiv_2512_17258.finite_spectrum_real`,
  `Papers.arxiv_2512_17258.IsMatrixMainEigenvalue`,
  `Papers.arxiv_2512_17258.matrixMainEigenvalues`,
  `Papers.arxiv_2512_17258.matrixMainEigenvalues_subset_spectrum`,
  `Papers.arxiv_2512_17258.finite_matrixMainEigenvalues`,
  `Papers.arxiv_2512_17258.matrixMainEigenvalues_adjMatrix`,
  `Papers.arxiv_2512_17258.matrixMainOtherCount`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaPoles`.
- **Resolvent, all-ones weights & auxiliary finsets**:
  `Papers.arxiv_2512_17258.det_add_smul_one_ne_zero_iff`,
  `Papers.arxiv_2512_17258.isUnit_add_smul_one_of_det_ne_zero`,
  `Papers.arxiv_2512_17258.add_smul_one_inv_eq_sum_realSpectralProj`,
  `Papers.arxiv_2512_17258.projAllOnesSq`, `Papers.arxiv_2512_17258.sum_projAllOnesSq`,
  `Papers.arxiv_2512_17258.nonempty_matrixMainEigenvalues`,
  `Papers.arxiv_2512_17258.matrixMainOtherFinset`,
  `Papers.arxiv_2512_17258.matrixMainAugFinset`,
  `Papers.arxiv_2512_17258.matrixMainAugOrderEmb`.
- **The $\omega$-function & its limits**:
  `Papers.arxiv_2512_17258.matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixCoronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega_eq_one_add_mul_resolvent`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega_eq_card_add_one_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.one_le_matrixCoronaOmega_sub_mul_deriv`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega_zero`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_atTop`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsGT_atBot_of_gt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsLT_atTop_of_gt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsGT_atTop_of_lt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsLT_atBot_of_lt_neg_two`.

## Source correspondence

Corresponds to Section 3 (Subsection 3.1 and Subsection 3.2 lines 805–978) of
`FBOS_QEC_CoronaGraph_20251219.tex`:
- `\label{03sec:Main eigenvalues}` and `\label{03eqn:spectral decomposition of A}`:
  `Matrix.euclideanEigenspace`, `Matrix.realSpectralProj`, `Matrix.sum_realSpectralProj_eq_one`,
  `Matrix.sum_smul_realSpectralProj_eq`, `Matrix.realSpectralProj_mul_realSpectralProj_of_ne`,
  `Papers.arxiv_2512_17258.IsMatrixMainEigenvalue`,
  `Papers.arxiv_2512_17258.matrixMainEigenvalues`,
  `Papers.arxiv_2512_17258.nonempty_matrixMainEigenvalues`.
- `\label{03eqn:def of omega(lambda)}`,
  and `\label{03eqn:ascending order alpha}`: `Papers.arxiv_2512_17258.matrixCoronaOmegaPoles`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega_eq_one_add_mul_resolvent`,
  `Papers.arxiv_2512_17258.analyticAt_matrixCoronaOmega`,
  `Papers.arxiv_2512_17258.matrixMainOtherCount`,
  `Papers.arxiv_2512_17258.matrixMainOtherCount_eq_zero_iff`,
  `Papers.arxiv_2512_17258.matrixCoronaOmega_eq_card_add_one_of_matrixMainOtherCount_eq_zero`,
  `Papers.arxiv_2512_17258.matrixMainAugOrderEmb`.
- `\label{03lem:behaviour of omega(lambda)}`: `Papers.arxiv_2512_17258.matrixCoronaOmega_zero`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_atTop`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_atBot`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsGT_atBot_of_gt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsLT_atTop_of_gt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsGT_atTop_of_lt_neg_two`,
  `Papers.arxiv_2512_17258.tendsto_matrixCoronaOmega_nhdsLT_atBot_of_lt_neg_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open Filter Set Matrix SimpleGraph
open scoped Matrix Topology

/-! ### 1. Real Spectrum, Main Eigenvalues, and Poles -/

section EigenvalueSets

variable {ι : Type*} [Fintype ι]

/-- Every square real matrix has a finite real spectrum. -/
theorem finite_spectrum_real [DecidableEq ι] (A : Matrix ι ι ℝ) : (spectrum ℝ A).Finite :=
  A.charpoly.roots.toFinset.finite_toSet.subset fun _ hα ↦
    Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hα))

/-- A real scalar $\alpha$ is a main eigenvalue of $A$ if $A$ admits a nonzero real eigenvector
$v$ for $\alpha$ whose coordinate sum $\langle \mathbf{1}, v \rangle = \sum_i v_i$ is nonzero. -/
def IsMatrixMainEigenvalue (A : Matrix ι ι ℝ) (α : ℝ) : Prop :=
  ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = α • v ∧ ∑ i : ι, v i ≠ 0

theorem isMatrixMainEigenvalue_def (A : Matrix ι ι ℝ) (α : ℝ) :
    IsMatrixMainEigenvalue A α ↔
      ∃ v : ι → ℝ, v ≠ 0 ∧ A *ᵥ v = α • v ∧ ∑ i : ι, v i ≠ 0 := by rfl

@[simp, grind =]
theorem isMatrixMainEigenvalue_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    IsMatrixMainEigenvalue A α ↔ ∃ v : ι → ℝ, A *ᵥ v = α • v ∧ ∑ i : ι, v i ≠ 0 :=
  ⟨fun ⟨v, _, hv, hs⟩ ↦ ⟨v, hv, hs⟩,
   fun ⟨v, hv, hs⟩ ↦ ⟨v, fun h0 ↦ hs (by simp [h0]), hv, hs⟩⟩

/-- The set $\mathrm{ev}_{\mathrm{M}}(A)$ of real main eigenvalues of $A$. -/
def matrixMainEigenvalues (A : Matrix ι ι ℝ) : Set ℝ := {α : ℝ | IsMatrixMainEigenvalue A α}

theorem matrixMainEigenvalues_def (A : Matrix ι ι ℝ) :
    matrixMainEigenvalues A = {α : ℝ | IsMatrixMainEigenvalue A α} := by rfl

@[simp, grind =]
theorem mem_matrixMainEigenvalues_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    α ∈ matrixMainEigenvalues A ↔ IsMatrixMainEigenvalue A α := by rfl

/-- Every main eigenvalue of $A$ lies in `spectrum ℝ A`. -/
theorem matrixMainEigenvalues_subset_spectrum [DecidableEq ι] (A : Matrix ι ι ℝ) :
    matrixMainEigenvalues A ⊆ spectrum ℝ A :=
  fun _ ⟨v, hv0, hv, _⟩ ↦ Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hv⟩

/-- Every square real matrix has finitely many real main eigenvalues. -/
theorem finite_matrixMainEigenvalues (A : Matrix ι ι ℝ) : (matrixMainEigenvalues A).Finite := by
  classical
  exact (finite_spectrum_real A).subset (matrixMainEigenvalues_subset_spectrum A)

/-- The count $k_A = |\mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}|$ of main eigenvalues of $A$
distinct from $-2$. -/
noncomputable def matrixMainOtherCount (A : Matrix ι ι ℝ) : ℕ :=
  (matrixMainEigenvalues A \ {-2}).ncard

theorem matrixMainOtherCount_def (A : Matrix ι ι ℝ) :
    matrixMainOtherCount A = (matrixMainEigenvalues A \ {-2}).ncard := by rfl

/-- The pole set $\{-\alpha - 2 \mid \alpha \in \mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}\}$ of
the rational function $\omega_A$. -/
def matrixCoronaOmegaPoles (A : Matrix ι ι ℝ) : Set ℝ :=
  (fun α ↦ -α - 2) '' (matrixMainEigenvalues A \ {-2})

theorem matrixCoronaOmegaPoles_def (A : Matrix ι ι ℝ) :
    matrixCoronaOmegaPoles A = (fun α ↦ -α - 2) '' (matrixMainEigenvalues A \ {-2}) := by rfl

@[simp, grind =]
theorem mem_matrixCoronaOmegaPoles_iff (A : Matrix ι ι ℝ) (lam : ℝ) :
    lam ∈ matrixCoronaOmegaPoles A ↔ -lam - 2 ∈ matrixMainEigenvalues A ∧ lam ≠ 0 := by
  rw [matrixCoronaOmegaPoles_def, mem_image]
  refine ⟨?_, fun ⟨hmem, hne⟩ ↦
    ⟨-lam - 2, ⟨hmem, fun h ↦ hne (by simp at h; linarith)⟩, by ring⟩⟩
  rintro ⟨α, ⟨hα, hne⟩, rfl⟩
  exact ⟨(show -(-α - 2) - 2 = α by ring).symm ▸ hα, fun h ↦ hne (by simp; linarith)⟩

theorem neg_sub_two_mem_matrixCoronaOmegaPoles_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    -α - 2 ∈ matrixCoronaOmegaPoles A ↔ α ∈ matrixMainEigenvalues A ∧ α ≠ -2 := by
  rw [mem_matrixCoronaOmegaPoles_iff, show -(-α - 2) - 2 = α by ring]
  exact and_congr_right fun _ ↦ ⟨fun h hEq ↦ h (by linarith), fun h hEq ↦ h (by linarith)⟩

theorem zero_notMem_matrixCoronaOmegaPoles (A : Matrix ι ι ℝ) :
    0 ∉ matrixCoronaOmegaPoles A := by simp

end EigenvalueSets

/-! ### 2. Resolvent Expansion and All-Ones Spectral Weights -/

section ResolventAndWeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The shifted matrix $A + c I$ has nonzero determinant iff $-c \notin \mathrm{spec}(A)$. -/
theorem det_add_smul_one_ne_zero_iff (A : Matrix ι ι ℝ) (c : ℝ) :
    (A + c • 1).det ≠ 0 ↔ -c ∉ spectrum ℝ A := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, not_iff_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul,
      add_eq_zero_iff_eq_neg]

/-- Whenever $\det(A + c I) \neq 0$, the shifted matrix $A + c I$ is invertible. -/
theorem isUnit_add_smul_one_of_det_ne_zero (A : Matrix ι ι ℝ) {c : ℝ}
    (hdet : (A + c • 1).det ≠ 0) : IsUnit (A + c • 1) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit

/-- Spectral resolvent expansion of $(A + c I)^{-1}$ whenever $\det(A + c I) \neq 0$. -/
theorem add_smul_one_inv_eq_sum_realSpectralProj {A : Matrix ι ι ℝ} (hA : A.IsSymm) {c : ℝ}
    (hdet : (A + c • 1).det ≠ 0) :
    (A + c • 1)⁻¹ =
      ∑ α ∈ A.charpoly.roots.toFinset, (α + c)⁻¹ • A.realSpectralProj α := by
  have hnc : -c ∉ spectrum ℝ A := (det_add_smul_one_ne_zero_iff A c).mp hdet
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_sum]
  refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans (Matrix.sum_realSpectralProj_eq_one hH)
  have hα_mem : α ∈ spectrum ℝ A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hα))
  have hne : α + c ≠ 0 := fun h0 ↦ hnc (by convert hα_mem using 1; linarith)
  rw [Matrix.mul_smul, Matrix.add_mul, A.mul_realSpectralProj, Matrix.smul_mul,
    Matrix.one_mul, ← add_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The squared Euclidean norm $\|E_\alpha \mathbf{1}\|^2 = \langle E_\alpha \mathbf{1},
E_\alpha \mathbf{1} \rangle$ of the spectral projection of the all-ones vector. -/
noncomputable def projAllOnesSq (A : Matrix ι ι ℝ) (α : ℝ) : ℝ :=
  dotProduct (A.realSpectralProj α *ᵥ 1) (A.realSpectralProj α *ᵥ 1)

theorem projAllOnesSq_def (A : Matrix ι ι ℝ) (α : ℝ) :
    projAllOnesSq A α =
      dotProduct (A.realSpectralProj α *ᵥ 1) (A.realSpectralProj α *ᵥ 1) := by rfl

/-- Every all-ones spectral weight $\|E_\alpha \mathbf{1}\|^2$ is nonnegative. -/
theorem projAllOnesSq_nonneg (A : Matrix ι ι ℝ) (α : ℝ) : 0 ≤ projAllOnesSq A α :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Because $E_\alpha$ is symmetric and idempotent, $\|E_\alpha \mathbf{1}\|^2 =
\langle \mathbf{1}, E_\alpha \mathbf{1} \rangle$. -/
theorem projAllOnesSq_eq_dotProduct_one (A : Matrix ι ι ℝ) (α : ℝ) :
    projAllOnesSq A α = dotProduct 1 (A.realSpectralProj α *ᵥ 1) := by
  rw [projAllOnesSq_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    A.realSpectralProj_transpose, Matrix.mulVec_mulVec, A.realSpectralProj_mul_self,
    dotProduct_comm]

/-- A real scalar $\alpha$ is a main eigenvalue of $A$ iff $E_\alpha \mathbf{1} \neq 0$. -/
theorem mem_matrixMainEigenvalues_iff_realSpectralProj_mulVec_one_ne_zero (A : Matrix ι ι ℝ)
    (α : ℝ) : α ∈ matrixMainEigenvalues A ↔ A.realSpectralProj α *ᵥ 1 ≠ 0 := by
  rw [mem_matrixMainEigenvalues_iff, isMatrixMainEigenvalue_iff]
  constructor
  · rintro ⟨v, hv, hsum⟩ h0
    have hdot : dotProduct 1 v = 0 := by
      rw [← A.realSpectralProj_mulVec_eq_self hv, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, A.realSpectralProj_transpose, h0, zero_dotProduct]
    exact hsum (by simpa [dotProduct] using hdot)
  · intro hne
    refine ⟨A.realSpectralProj α *ᵥ 1, A.realSpectralProj_mulVec_eq_smul α 1, fun hsum ↦ hne ?_⟩
    have hsq : projAllOnesSq A α = 0 := by
      rw [projAllOnesSq_eq_dotProduct_one]; simpa [dotProduct] using hsum
    rw [projAllOnesSq_def, dotProduct,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hsq
    ext i; exact mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))

/-- A real scalar $\alpha$ is a main eigenvalue of $A$ iff $\|E_\alpha \mathbf{1}\|^2 > 0$. -/
theorem mem_matrixMainEigenvalues_iff_projAllOnesSq_pos (A : Matrix ι ι ℝ) (α : ℝ) :
    α ∈ matrixMainEigenvalues A ↔ 0 < projAllOnesSq A α := by
  rw [mem_matrixMainEigenvalues_iff_realSpectralProj_mulVec_one_ne_zero]
  refine ⟨fun h ↦ lt_of_le_of_ne (projAllOnesSq_nonneg A α) fun h0 ↦ h ?_,
    fun h h0 ↦ by simp [projAllOnesSq_def, h0] at h⟩
  have hsum : ∑ i : ι, (A.realSpectralProj α *ᵥ 1) i * (A.realSpectralProj α *ᵥ 1) i = 0 := by
    simpa [projAllOnesSq_def, dotProduct] using h0.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hsum
  ext i; exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

theorem projAllOnesSq_eq_zero_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    projAllOnesSq A α = 0 ↔ α ∉ matrixMainEigenvalues A := by
  rw [mem_matrixMainEigenvalues_iff_projAllOnesSq_pos, not_lt,
    le_antisymm_iff, and_iff_left (projAllOnesSq_nonneg A α)]

private lemma finite_matrixMainEigenvalues_toFinset_subset_roots (A : Matrix ι ι ℝ) :
    (finite_matrixMainEigenvalues A).toFinset ⊆ A.charpoly.roots.toFinset := by
  intro α hα
  have hspec := matrixMainEigenvalues_subset_spectrum A ((Set.Finite.mem_toFinset _).mp hα)
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec))

/-- Normalization identity $\sum_{\alpha \in \mathrm{ev}_{\mathrm{M}}(A)} \|E_\alpha \mathbf{1}\|^2
= |\iota|$ for a real symmetric matrix $A$. -/
theorem sum_projAllOnesSq {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∑ α ∈ (finite_matrixMainEigenvalues A).toFinset, projAllOnesSq A α = Fintype.card ι := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  rw [Finset.sum_subset (finite_matrixMainEigenvalues_toFinset_subset_roots A)
    (fun α _ hnot ↦ (projAllOnesSq_eq_zero_iff A α).mpr
      (mt (Set.Finite.mem_toFinset _).mpr hnot))]
  simp_rw [projAllOnesSq_eq_dotProduct_one, ← dotProduct_sum, ← Matrix.sum_mulVec,
    Matrix.sum_realSpectralProj_eq_one hH, Matrix.one_mulVec]
  simp [dotProduct]

end ResolventAndWeights

/-! ### 3. Main Eigenvalue Cardinality and Auxiliary Finsets -/

section MainEigenvalueCard

variable {ι : Type*} [Fintype ι]

/-- Every real symmetric matrix on a nonempty finite index type has at least one main eigenvalue. -/
theorem nonempty_matrixMainEigenvalues [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (matrixMainEigenvalues A).Nonempty := by
  classical
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sum_projAllOnesSq hA] at hpos
  obtain ⟨α, hα, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨α, (Set.Finite.mem_toFinset _).mp hα⟩

/-- A real symmetric matrix on a nonempty finite index type attains
`sInf (matrixMainEigenvalues A)`. -/
theorem isLeast_sInf_matrixMainEigenvalues [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    IsLeast (matrixMainEigenvalues A) (sInf (matrixMainEigenvalues A)) := by
  have hs := finite_matrixMainEigenvalues A
  have hne' := hs.toFinset_nonempty.mpr (nonempty_matrixMainEigenvalues hA)
  have hmin : IsLeast (hs.toFinset : Set ℝ) (hs.toFinset.min' hne') :=
    ⟨Finset.min'_mem _ hne', fun x hx ↦ Finset.min'_le _ x (by simpa using hx)⟩
  rw [Set.Finite.coe_toFinset] at hmin
  rwa [← hmin.csInf_eq] at hmin

/-- The finite set $\mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}$ as a `Finset ℝ`. -/
noncomputable def matrixMainOtherFinset (A : Matrix ι ι ℝ) : Finset ℝ :=
  ((finite_matrixMainEigenvalues A).sdiff (t := {-2})).toFinset

theorem matrixMainOtherFinset_def (A : Matrix ι ι ℝ) :
    matrixMainOtherFinset A = ((finite_matrixMainEigenvalues A).sdiff (t := {-2})).toFinset := by
  rfl

@[simp, grind =]
theorem mem_matrixMainOtherFinset_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    α ∈ matrixMainOtherFinset A ↔ α ∈ matrixMainEigenvalues A ∧ α ≠ -2 := by
  simp [matrixMainOtherFinset_def]

@[simp]
theorem coe_matrixMainOtherFinset (A : Matrix ι ι ℝ) :
    (matrixMainOtherFinset A : Set ℝ) = matrixMainEigenvalues A \ {-2} :=
  Set.Finite.coe_toFinset _

@[simp]
theorem card_matrixMainOtherFinset (A : Matrix ι ι ℝ) :
    (matrixMainOtherFinset A).card = matrixMainOtherCount A := by
  rw [matrixMainOtherCount_def, ← coe_matrixMainOtherFinset A, Set.ncard_coe_finset]

/-- Whenever $\lambda \notin \mathrm{matrixCoronaOmegaPoles}(A)$ and $\alpha \in
\mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}$, $\alpha + 2 + \lambda \neq 0$. -/
theorem add_two_add_ne_zero_of_notMem_matrixCoronaOmegaPoles (A : Matrix ι ι ℝ) {lam α : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) (hα : α ∈ matrixMainOtherFinset A) :
    α + 2 + lam ≠ 0 :=
  fun h0 ↦ hlam ((show lam = -α - 2 by linarith) ▸
    (neg_sub_two_mem_matrixCoronaOmegaPoles_iff A α).mpr
      ((mem_matrixMainOtherFinset_iff A α).mp hα))

/-- The augmented finite set $\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\}$ as a `Finset ℝ`. -/
noncomputable def matrixMainAugFinset (A : Matrix ι ι ℝ) : Finset ℝ :=
  ((finite_matrixMainEigenvalues A).union (Set.finite_singleton (-2))).toFinset

theorem matrixMainAugFinset_def (A : Matrix ι ι ℝ) :
    matrixMainAugFinset A =
      ((finite_matrixMainEigenvalues A).union (Set.finite_singleton (-2))).toFinset := by rfl

@[simp, grind =]
theorem mem_matrixMainAugFinset_iff (A : Matrix ι ι ℝ) (α : ℝ) :
    α ∈ matrixMainAugFinset A ↔ α ∈ matrixMainEigenvalues A ∨ α = -2 := by
  simp [matrixMainAugFinset_def, or_comm]

@[simp]
theorem coe_matrixMainAugFinset (A : Matrix ι ι ℝ) :
    (matrixMainAugFinset A : Set ℝ) = matrixMainEigenvalues A ∪ {-2} :=
  Set.Finite.coe_toFinset _

/-- $|\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\}| = k_A + 1$ unconditionally. -/
theorem ncard_matrixMainEigenvalues_union_neg_two (A : Matrix ι ι ℝ) :
    (matrixMainEigenvalues A ∪ {-2}).ncard = matrixMainOtherCount A + 1 := by
  have heq : matrixMainEigenvalues A ∪ {-2} = (matrixMainEigenvalues A \ {-2}) ∪ {-2} := by
    ext x; simp [or_iff_not_imp_right]
  rw [heq, Set.ncard_union_eq Set.disjoint_sdiff_left (finite_matrixMainEigenvalues A).sdiff
    (Set.finite_singleton (-2)), Set.ncard_singleton, matrixMainOtherCount_def]

@[simp]
theorem card_matrixMainAugFinset (A : Matrix ι ι ℝ) :
    (matrixMainAugFinset A).card = matrixMainOtherCount A + 1 := by
  rw [← Set.ncard_coe_finset, coe_matrixMainAugFinset,
    ncard_matrixMainEigenvalues_union_neg_two]

/-- If $-2 \in \mathrm{ev}_{\mathrm{M}}(A)$, then $|\mathrm{ev}_{\mathrm{M}}(A)| = k_A + 1$. -/
theorem ncard_matrixMainEigenvalues_of_neg_two_mem (A : Matrix ι ι ℝ)
    (h : -2 ∈ matrixMainEigenvalues A) :
    (matrixMainEigenvalues A).ncard = matrixMainOtherCount A + 1 := by
  rw [← Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h),
    ncard_matrixMainEigenvalues_union_neg_two]

/-- If $-2 \notin \mathrm{ev}_{\mathrm{M}}(A)$, then $|\mathrm{ev}_{\mathrm{M}}(A)| = k_A$. -/
theorem ncard_matrixMainEigenvalues_of_neg_two_notMem (A : Matrix ι ι ℝ)
    (h : -2 ∉ matrixMainEigenvalues A) :
    (matrixMainEigenvalues A).ncard = matrixMainOtherCount A := by
  have hd : matrixMainEigenvalues A \ {-2} = matrixMainEigenvalues A := by
    ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro hx rfl; exact h hx
  rw [matrixMainOtherCount_def, hd]

/-- For a symmetric matrix on a nonempty index type, $k_A = 0$ holds iff
$\mathrm{ev}_{\mathrm{M}}(A) = \{-2\}$. -/
theorem matrixMainOtherCount_eq_zero_iff [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    matrixMainOtherCount A = 0 ↔ matrixMainEigenvalues A = {-2} := by
  rw [matrixMainOtherCount_def, Set.ncard_eq_zero (hs := (finite_matrixMainEigenvalues A).sdiff),
    sdiff_eq_empty]
  exact ⟨fun h ↦ Set.Subset.antisymm h (Set.singleton_subset_iff.mpr <| by
    obtain ⟨x, hx⟩ := nonempty_matrixMainEigenvalues hA
    exact (Set.mem_singleton_iff.mp (h hx)) ▸ hx), fun h ↦ h.le⟩

/-- $1 \le k_A$ iff $\mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}$ is nonempty. -/
theorem one_le_matrixMainOtherCount_iff_nonempty (A : Matrix ι ι ℝ) :
    1 ≤ matrixMainOtherCount A ↔ (matrixMainEigenvalues A \ {-2}).Nonempty := by
  rw [Nat.one_le_iff_ne_zero, matrixMainOtherCount_def, ne_eq,
    Set.ncard_eq_zero (hs := (finite_matrixMainEigenvalues A).sdiff), Set.nonempty_iff_ne_empty]

/-- For a symmetric matrix on a nonempty index type, $1 \le k_A$ holds iff
$\mathrm{ev}_{\mathrm{M}}(A) \neq \{-2\}$. -/
theorem one_le_matrixMainOtherCount_iff_ne_singleton [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : 1 ≤ matrixMainOtherCount A ↔ matrixMainEigenvalues A ≠ {-2} := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, matrixMainOtherCount_eq_zero_iff hA]

/-- Ascending order embedding $\alpha_1 < \alpha_2 < \dots < \alpha_{k_A + 1}$ of
$\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\}$, indexed by `Fin (matrixMainOtherCount A + 1)`. -/
noncomputable def matrixMainAugOrderEmb (A : Matrix ι ι ℝ) :
    Fin (matrixMainOtherCount A + 1) ↪o ℝ :=
  (matrixMainAugFinset A).orderEmbOfFin (card_matrixMainAugFinset A)

theorem matrixMainAugOrderEmb_def (A : Matrix ι ι ℝ) :
    matrixMainAugOrderEmb A =
      (matrixMainAugFinset A).orderEmbOfFin (card_matrixMainAugFinset A) := by rfl

@[simp]
theorem range_matrixMainAugOrderEmb (A : Matrix ι ι ℝ) :
    Set.range (matrixMainAugOrderEmb A) = matrixMainEigenvalues A ∪ {-2} := by
  rw [matrixMainAugOrderEmb_def, Finset.range_orderEmbOfFin, coe_matrixMainAugFinset]

theorem matrixMainAugOrderEmb_mem (A : Matrix ι ι ℝ) (i : Fin (matrixMainOtherCount A + 1)) :
    matrixMainAugOrderEmb A i ∈ matrixMainEigenvalues A ∪ {-2} :=
  range_matrixMainAugOrderEmb A ▸ Set.mem_range_self i

/-- The initial value $\alpha_1 = \mathrm{matrixMainAugOrderEmb}\, A\, 0$ equals
$\inf (\mathrm{ev}_{\mathrm{M}}(A) \cup \{-2\})$. -/
theorem matrixMainAugOrderEmb_zero_eq_sInf (A : Matrix ι ι ℝ) :
    matrixMainAugOrderEmb A 0 = sInf (matrixMainEigenvalues A ∪ {-2}) := by
  refine (IsLeast.csInf_eq ⟨matrixMainAugOrderEmb_mem A 0, fun x hx ↦ ?_⟩).symm
  rw [← range_matrixMainAugOrderEmb A] at hx
  rcases hx with ⟨j, rfl⟩
  exact (matrixMainAugOrderEmb A).monotone (Fin.zero_le j)

end MainEigenvalueCard

/-! ### 4. The $\omega$-Function, Resolvent Representation, and Asymptotic Behaviour -/

section CoronaOmega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rational $\omega$-function associated with $A$, defined by
$\omega_A(\lambda) = 1 + \|E_{-2}\mathbf{1}\|^2 +
\sum_{\alpha \in \mathrm{ev}_{\mathrm{M}}(A) \setminus \{-2\}}
\frac{\lambda}{\alpha + 2 + \lambda} \|E_\alpha \mathbf{1}\|^2$. -/
noncomputable def matrixCoronaOmega (A : Matrix ι ι ℝ) (lam : ℝ) : ℝ :=
  1 + projAllOnesSq A (-2) +
    ∑ α ∈ matrixMainOtherFinset A, (lam / (α + 2 + lam)) * projAllOnesSq A α

theorem matrixCoronaOmega_def (A : Matrix ι ι ℝ) (lam : ℝ) :
    matrixCoronaOmega A lam =
      1 + projAllOnesSq A (-2) +
        ∑ α ∈ matrixMainOtherFinset A, (lam / (α + 2 + lam)) * projAllOnesSq A α := by rfl

/-- Whenever $\det(A + (2 + \lambda) I) \neq 0$, $\lambda$ is not a pole of $\omega_A$. -/
theorem notMem_matrixCoronaOmegaPoles_of_det_ne_zero (A : Matrix ι ι ℝ) {lam : ℝ}
    (hdet : (A + (2 + lam) • 1).det ≠ 0) : lam ∉ matrixCoronaOmegaPoles A := by
  have hne := (det_add_smul_one_ne_zero_iff A (2 + lam)).mp hdet
  exact fun h ↦ hne (matrixMainEigenvalues_subset_spectrum A
    (by convert ((mem_matrixCoronaOmegaPoles_iff A lam).mp h).1 using 1; ring))

/-- Resolvent representation $\omega_A(\lambda) = 1 + \lambda \langle \mathbf{1},
(A + (2 + \lambda) I)^{-1} \mathbf{1} \rangle$ whenever $\det(A + (2 + \lambda) I) \neq 0$. -/
theorem matrixCoronaOmega_eq_one_add_mul_resolvent {A : Matrix ι ι ℝ} (hA : A.IsSymm) {lam : ℝ}
    (hdet : (A + (2 + lam) • 1).det ≠ 0) :
    matrixCoronaOmega A lam = 1 + lam * dotProduct 1 ((A + (2 + lam) • 1)⁻¹ *ᵥ 1) := by
  rw [add_smul_one_inv_eq_sum_realSpectralProj hA hdet, Matrix.sum_mulVec, dotProduct_sum]
  have hsum : ∑ α ∈ A.charpoly.roots.toFinset,
        dotProduct 1 (((α + (2 + lam))⁻¹ • A.realSpectralProj α) *ᵥ 1) =
      ∑ α ∈ (finite_matrixMainEigenvalues A).toFinset,
        (α + 2 + lam)⁻¹ * projAllOnesSq A α := by
    rw [← Finset.sum_subset (finite_matrixMainEigenvalues_toFinset_subset_roots A)]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← projAllOnesSq_eq_dotProduct_one,
        add_assoc]
    · intro α _ hnot
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← projAllOnesSq_eq_dotProduct_one,
        (projAllOnesSq_eq_zero_iff A α).mpr (mt (Set.Finite.mem_toFinset _).mpr hnot), mul_zero]
  rw [hsum, Finset.mul_sum, matrixCoronaOmega_def]
  by_cases hneg2 : -2 ∈ matrixMainEigenvalues A
  · have hlam0 : lam ≠ 0 := fun h0 ↦ (det_add_smul_one_ne_zero_iff A (2 + 0)).mp (h0 ▸ hdet)
      (by simpa using matrixMainEigenvalues_subset_spectrum A hneg2)
    have hmem : -2 ∈ (finite_matrixMainEigenvalues A).toFinset :=
      (Set.Finite.mem_toFinset _).mpr hneg2
    have herase : (finite_matrixMainEigenvalues A).toFinset.erase (-2) =
        matrixMainOtherFinset A := by
      ext α; simp [and_comm]
    rw [← Finset.add_sum_erase _ _ hmem, herase, show (-2 : ℝ) + 2 + lam = lam by ring,
      ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, ← add_assoc]
    refine congrArg ((1 + projAllOnesSq A (-2)) + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [div_eq_mul_inv, mul_assoc]
  · have hEq : (finite_matrixMainEigenvalues A).toFinset = matrixMainOtherFinset A := by
      ext α; simp only [Set.Finite.mem_toFinset, mem_matrixMainOtherFinset_iff, iff_self_and]
      rintro hα rfl; exact hneg2 hα
    rw [hEq, (projAllOnesSq_eq_zero_iff A (-2)).mpr hneg2, add_zero]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [div_eq_mul_inv, mul_assoc]

/-- Decomposition $1 + \|E_{-2}\mathbf{1}\|^2 + \sum_{\alpha \neq -2} \|E_\alpha \mathbf{1}\|^2 =
|\iota| + 1$ for a symmetric matrix $A$. -/
theorem one_add_projAllOnesSq_add_sum_other {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    1 + projAllOnesSq A (-2) +
      ∑ α ∈ matrixMainOtherFinset A, projAllOnesSq A α = (Fintype.card ι : ℝ) + 1 := by
  rw [← sum_projAllOnesSq hA]
  by_cases hneg2 : -2 ∈ matrixMainEigenvalues A
  · have hmem : -2 ∈ (finite_matrixMainEigenvalues A).toFinset :=
      (Set.Finite.mem_toFinset _).mpr hneg2
    have herase : (finite_matrixMainEigenvalues A).toFinset.erase (-2) =
        matrixMainOtherFinset A := by
      ext α; simp [and_comm]
    rw [← Finset.add_sum_erase _ _ hmem, herase]; ring
  · have hEq : (finite_matrixMainEigenvalues A).toFinset = matrixMainOtherFinset A := by
      ext α; simp only [Set.Finite.mem_toFinset, mem_matrixMainOtherFinset_iff, iff_self_and]
      rintro hα rfl; exact hneg2 hα
    rw [hEq, (projAllOnesSq_eq_zero_iff A (-2)).mpr hneg2]; ring

/-- When $k_A = 0$, $\omega_A$ is identically equal to the constant $|\iota| + 1$. -/
theorem matrixCoronaOmega_eq_card_add_one_of_matrixMainOtherCount_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hk : matrixMainOtherCount A = 0) (lam : ℝ) :
    matrixCoronaOmega A lam = (Fintype.card ι : ℝ) + 1 := by
  have hempty : matrixMainOtherFinset A = ∅ :=
    Finset.card_eq_zero.mp ((card_matrixMainOtherFinset A).trans hk)
  simp [matrixCoronaOmega_def, hempty, ← one_add_projAllOnesSq_add_sum_other hA]

/-- Away from its pole set, $\omega_A$ is real-analytic. -/
theorem analyticAt_matrixCoronaOmega (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    AnalyticAt ℝ (matrixCoronaOmega A) lam := by
  have hfun : matrixCoronaOmega A = fun x ↦ 1 + projAllOnesSq A (-2) +
      ∑ α ∈ matrixMainOtherFinset A, (x / (α + 2 + x)) * projAllOnesSq A α :=
    funext (matrixCoronaOmega_def A)
  rw [hfun]
  refine analyticAt_const.add ?_
  have hsum : ∀ s : Finset ℝ, (∀ α ∈ s, α + 2 + lam ≠ 0) →
      AnalyticAt ℝ (fun x ↦ ∑ α ∈ s, (x / (α + 2 + x)) * projAllOnesSq A α) lam := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simpa using analyticAt_const
    | cons a s has ih =>
      simp_rw [Finset.sum_cons]
      exact (((analyticAt_id.div (analyticAt_const.add analyticAt_id)
        (hs a (Finset.mem_cons_self a s))).mul analyticAt_const).add
        (ih fun α hα ↦ hs α (Finset.mem_cons_of_mem hα)))
  exact hsum (matrixMainOtherFinset A) fun α hα ↦
    add_two_add_ne_zero_of_notMem_matrixCoronaOmegaPoles A hlam hα

theorem differentiableAt_matrixCoronaOmega (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    DifferentiableAt ℝ (matrixCoronaOmega A) lam :=
  (analyticAt_matrixCoronaOmega A hlam).differentiableAt

theorem continuousAt_matrixCoronaOmega (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    ContinuousAt (matrixCoronaOmega A) lam :=
  (analyticAt_matrixCoronaOmega A hlam).continuousAt

theorem continuousOn_matrixCoronaOmega (A : Matrix ι ι ℝ) :
    ContinuousOn (matrixCoronaOmega A) (matrixCoronaOmegaPoles A)ᶜ :=
  fun _ hlam ↦ (continuousAt_matrixCoronaOmega A hlam).continuousWithinAt

/-- Wronskian identity for $\omega_A(\lambda) - \lambda \omega_A'(\lambda)$ away from poles. -/
theorem matrixCoronaOmega_sub_mul_deriv (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    matrixCoronaOmega A lam - lam * deriv (matrixCoronaOmega A) lam =
      1 + projAllOnesSq A (-2) +
        ∑ α ∈ matrixMainOtherFinset A, (lam / (α + 2 + lam)) ^ 2 * projAllOnesSq A α := by
  have hterm : ∀ α ∈ matrixMainOtherFinset A,
      HasDerivAt (fun x ↦ (x / (α + 2 + x)) * projAllOnesSq A α)
        (((α + 2) / (α + 2 + lam) ^ 2) * projAllOnesSq A α) lam := fun α hα ↦ by
    have hne := add_two_add_ne_zero_of_notMem_matrixCoronaOmegaPoles A hlam hα
    convert ((hasDerivAt_id' lam).div ((hasDerivAt_id' lam).const_add (α + 2)) hne).mul_const
      (projAllOnesSq A α) using 1
    field_simp [hne]; ring
  have hfull : HasDerivAt (matrixCoronaOmega A)
      (∑ α ∈ matrixMainOtherFinset A, ((α + 2) / (α + 2 + lam) ^ 2) * projAllOnesSq A α)
      lam := by
    have hfun : matrixCoronaOmega A = fun x ↦ 1 + projAllOnesSq A (-2) +
        ∑ α ∈ matrixMainOtherFinset A, (x / (α + 2 + x)) * projAllOnesSq A α :=
      funext (matrixCoronaOmega_def A)
    rw [hfun]
    simpa using (HasDerivAt.sum fun α hα ↦ hterm α hα).const_add (1 + projAllOnesSq A (-2))
  rw [hfull.deriv, matrixCoronaOmega_def, Finset.mul_sum, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun α hα ↦ ?_)
  have hne := add_two_add_ne_zero_of_notMem_matrixCoronaOmegaPoles A hlam hα
  field_simp [hne]; ring

/-- Away from the poles of $\omega_A$, $\omega_A(\lambda) - \lambda \omega_A'(\lambda) \ge 1$. -/
theorem one_le_matrixCoronaOmega_sub_mul_deriv (A : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : lam ∉ matrixCoronaOmegaPoles A) :
    1 ≤ matrixCoronaOmega A lam - lam * deriv (matrixCoronaOmega A) lam := by
  rw [matrixCoronaOmega_sub_mul_deriv A hlam, add_assoc]
  have h1 := projAllOnesSq_nonneg A (-2)
  have h2 : 0 ≤ ∑ α ∈ matrixMainOtherFinset A,
      (lam / (α + 2 + lam)) ^ 2 * projAllOnesSq A α :=
    Finset.sum_nonneg fun α _ ↦ mul_nonneg (sq_nonneg _) (projAllOnesSq_nonneg A α)
  linarith

/-- At $\lambda = 0$, $\omega_A(0) = 1 + \|E_{-2}\mathbf{1}\|^2$. -/
@[simp]
theorem matrixCoronaOmega_zero (A : Matrix ι ι ℝ) :
    matrixCoronaOmega A 0 = 1 + projAllOnesSq A (-2) := by
  simp [matrixCoronaOmega_def]

/-- If $-2 \notin \mathrm{ev}_{\mathrm{M}}(A)$, then $\omega_A(0) = 1$. -/
theorem matrixCoronaOmega_zero_eq_one_of_notMem (A : Matrix ι ι ℝ)
    (h : -2 ∉ matrixMainEigenvalues A) :
    matrixCoronaOmega A 0 = 1 := by
  rw [matrixCoronaOmega_zero, (projAllOnesSq_eq_zero_iff A (-2)).mpr h, add_zero]

/-- If $-2 \in \mathrm{ev}_{\mathrm{M}}(A)$, then $1 < \omega_A(0)$. -/
theorem one_lt_matrixCoronaOmega_zero_of_mem (A : Matrix ι ι ℝ)
    (h : -2 ∈ matrixMainEigenvalues A) :
    1 < matrixCoronaOmega A 0 := by
  rw [matrixCoronaOmega_zero]
  linarith [(mem_matrixMainEigenvalues_iff_projAllOnesSq_pos A (-2)).mp h]

private lemma tendsto_sum_finset {α : Type*} {l : Filter ℝ} (s : Finset α) (f : α → ℝ → ℝ)
    (g : α → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun x ↦ ∑ a ∈ s, f a x) l (𝓝 (∑ a ∈ s, g a)) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma tendsto_div_add_infty {l : Filter ℝ} (hinv : Tendsto Inv.inv l (𝓝 0))
    (hshift : ∀ c : ℝ, Tendsto (fun x ↦ c + x) l l)
    (hev : ∀ c : ℝ, ∀ᶠ x in l, c + x ≠ 0) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x / (c + x)) l (𝓝 1) := by
  have h_sub : Tendsto (fun x : ℝ ↦ 1 - c * (c + x)⁻¹) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (hinv.comp (hshift c)))
  refine h_sub.congr' ?_
  filter_upwards [hev c] with x hne
  field_simp [hne]; ring

/-- As $\lambda \to +\infty$, $\omega_A(\lambda) \to |\iota| + 1$. -/
theorem tendsto_matrixCoronaOmega_atTop {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (matrixCoronaOmega A) atTop (𝓝 ((Fintype.card ι : ℝ) + 1)) := by
  rw [← one_add_projAllOnesSq_add_sum_other hA]
  have hfun : matrixCoronaOmega A = fun x ↦ 1 + projAllOnesSq A (-2) +
      ∑ α ∈ matrixMainOtherFinset A, (x / (α + 2 + x)) * projAllOnesSq A α :=
    funext (matrixCoronaOmega_def A)
  rw [hfun]
  refine tendsto_const_nhds.add ?_
  have hd := tendsto_div_add_infty tendsto_inv_atTop_zero
    (fun c ↦ tendsto_const_nhds.add_atTop tendsto_id)
    (fun c ↦ (eventually_gt_atTop (-c)).mono fun x hx ↦ by linarith)
  simpa only [one_mul] using tendsto_sum_finset (matrixMainOtherFinset A)
    (fun α x ↦ (x / (α + 2 + x)) * projAllOnesSq A α) (fun α ↦ 1 * projAllOnesSq A α)
    fun α _ ↦ (hd (α + 2)).mul tendsto_const_nhds

/-- As $\lambda \to -\infty$, $\omega_A(\lambda) \to |\iota| + 1$. -/
theorem tendsto_matrixCoronaOmega_atBot {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    Tendsto (matrixCoronaOmega A) atBot (𝓝 ((Fintype.card ι : ℝ) + 1)) := by
  rw [← one_add_projAllOnesSq_add_sum_other hA]
  have hfun : matrixCoronaOmega A = fun x ↦ 1 + projAllOnesSq A (-2) +
      ∑ α ∈ matrixMainOtherFinset A, (x / (α + 2 + x)) * projAllOnesSq A α :=
    funext (matrixCoronaOmega_def A)
  rw [hfun]
  refine tendsto_const_nhds.add ?_
  have hd := tendsto_div_add_infty tendsto_inv_atBot_zero
    (fun c ↦ tendsto_const_nhds.add_atBot tendsto_id)
    (fun c ↦ (eventually_lt_atBot (-c)).mono fun x hx ↦ by linarith)
  simpa only [one_mul] using tendsto_sum_finset (matrixMainOtherFinset A)
    (fun α x ↦ (x / (α + 2 + x)) * projAllOnesSq A α) (fun α ↦ 1 * projAllOnesSq A α)
    fun α _ ↦ (hd (α + 2)).mul tendsto_const_nhds

private lemma tendsto_inv_sub_nhdsGT (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ (x - x₀)⁻¹) (𝓝[>] x₀) atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa using (continuous_sub_right x₀).tendsto x₀
  refine tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact sub_pos.mpr hx

private lemma tendsto_neg_inv_sub_nhdsLT (x₀ : ℝ) :
    Tendsto (fun x : ℝ ↦ -((x - x₀)⁻¹)) (𝓝[<] x₀) atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ x₀ - x) (𝓝 x₀) (𝓝 0) := by
    simpa using (continuous_sub_left x₀).tendsto x₀
  have hpos : Tendsto (fun x : ℝ ↦ (x₀ - x)⁻¹) (𝓝[<] x₀) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  exact hpos.congr fun x ↦ by rw [← inv_neg, neg_sub]

private lemma matrixCoronaOmega_pole_decomp {A : Matrix ι ι ℝ} {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A) (hne : α ≠ -2) :
    ∃ R : ℝ → ℝ, ContinuousAt R (-α - 2) ∧ 0 < projAllOnesSq A α ∧
      ∀ lam, matrixCoronaOmega A lam =
        R lam + (lam * projAllOnesSq A α) * (lam - (-α - 2))⁻¹ := by
  refine ⟨fun lam ↦ 1 + projAllOnesSq A (-2) +
    ∑ β ∈ (matrixMainOtherFinset A).erase α, (lam / (β + 2 + lam)) * projAllOnesSq A β, ?_,
    (mem_matrixMainEigenvalues_iff_projAllOnesSq_pos A α).mp hα, fun lam ↦ ?_⟩
  · refine continuousAt_const.add ?_
    refine tendsto_sum_finset ((matrixMainOtherFinset A).erase α)
      (fun β x ↦ (x / (β + 2 + x)) * projAllOnesSq A β)
      (fun β ↦ ((-α - 2) / (β + 2 + (-α - 2))) * projAllOnesSq A β) fun β hβ ↦ ?_
    have hne' : β + 2 + (-α - 2) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hβ).1 (by linarith)
    exact ((continuous_id'.continuousAt.div
      (continuous_const.add continuous_id').continuousAt hne').mul continuousAt_const).tendsto
  · have hmem : α ∈ matrixMainOtherFinset A := (mem_matrixMainOtherFinset_iff A α).mpr ⟨hα, hne⟩
    rw [matrixCoronaOmega_def, ← Finset.add_sum_erase _ _ hmem,
      show α + 2 + lam = lam - (-α - 2) by ring, div_eq_mul_inv]
    ring

/-- Right-hand polar limit $\lim_{\lambda \downarrow -\alpha - 2} \omega_A(\lambda) = -\infty$ for
$\alpha \in \mathrm{ev}_{\mathrm{M}}(A)$ with $\alpha > -2$. -/
theorem tendsto_matrixCoronaOmega_nhdsGT_atBot_of_gt_neg_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A) (hgt : -2 < α) :
    Tendsto (matrixCoronaOmega A) (𝓝[>] (-α - 2)) atBot := by
  obtain ⟨R, hR, hw, hEq⟩ := matrixCoronaOmega_pole_decomp hα (by linarith)
  have hnum : Tendsto (fun x ↦ -(x * projAllOnesSq A α)) (𝓝[>] (-α - 2))
      (𝓝 (-((-α - 2) * projAllOnesSq A α))) :=
    ((continuousAt_id.mul continuousAt_const).neg).continuousWithinAt
  have hpos := hnum.pos_mul_atTop (neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) hw))
    (tendsto_inv_sub_nhdsGT (-α - 2))
  exact (hR.continuousWithinAt.add_atBot ((tendsto_neg_atTop_atBot.comp hpos).congr
    fun x ↦ by dsimp; ring)).congr fun x ↦ (hEq x).symm

/-- Left-hand polar limit $\lim_{\lambda \uparrow -\alpha - 2} \omega_A(\lambda) = +\infty$ for
$\alpha \in \mathrm{ev}_{\mathrm{M}}(A)$ with $\alpha > -2$. -/
theorem tendsto_matrixCoronaOmega_nhdsLT_atTop_of_gt_neg_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A) (hgt : -2 < α) :
    Tendsto (matrixCoronaOmega A) (𝓝[<] (-α - 2)) atTop := by
  obtain ⟨R, hR, hw, hEq⟩ := matrixCoronaOmega_pole_decomp hα (by linarith)
  have hnum : Tendsto (fun x ↦ -(x * projAllOnesSq A α)) (𝓝[<] (-α - 2))
      (𝓝 (-((-α - 2) * projAllOnesSq A α))) :=
    ((continuousAt_id.mul continuousAt_const).neg).continuousWithinAt
  have hpos := hnum.pos_mul_atTop (neg_pos.mpr (mul_neg_of_neg_of_pos (by linarith) hw))
    (tendsto_neg_inv_sub_nhdsLT (-α - 2))
  exact (hR.continuousWithinAt.add_atTop (hpos.congr fun x ↦ by ring)).congr
    fun x ↦ (hEq x).symm

/-- Right-hand polar limit $\lim_{\lambda \downarrow -\alpha - 2} \omega_A(\lambda) = +\infty$ for
$\alpha \in \mathrm{ev}_{\mathrm{M}}(A)$ with $\alpha < -2$. -/
theorem tendsto_matrixCoronaOmega_nhdsGT_atTop_of_lt_neg_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A) (hlt : α < -2) :
    Tendsto (matrixCoronaOmega A) (𝓝[>] (-α - 2)) atTop := by
  obtain ⟨R, hR, hw, hEq⟩ := matrixCoronaOmega_pole_decomp hα (by linarith)
  have hnum : Tendsto (fun x ↦ x * projAllOnesSq A α) (𝓝[>] (-α - 2))
      (𝓝 ((-α - 2) * projAllOnesSq A α)) :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
  have hpos := hnum.pos_mul_atTop (mul_pos (by linarith) hw) (tendsto_inv_sub_nhdsGT (-α - 2))
  exact (hR.continuousWithinAt.add_atTop hpos).congr fun x ↦ (hEq x).symm

/-- Left-hand polar limit $\lim_{\lambda \uparrow -\alpha - 2} \omega_A(\lambda) = -\infty$ for
$\alpha \in \mathrm{ev}_{\mathrm{M}}(A)$ with $\alpha < -2$. -/
theorem tendsto_matrixCoronaOmega_nhdsLT_atBot_of_lt_neg_two (A : Matrix ι ι ℝ) {α : ℝ}
    (hα : α ∈ matrixMainEigenvalues A) (hlt : α < -2) :
    Tendsto (matrixCoronaOmega A) (𝓝[<] (-α - 2)) atBot := by
  obtain ⟨R, hR, hw, hEq⟩ := matrixCoronaOmega_pole_decomp hα (by linarith)
  have hnum : Tendsto (fun x ↦ x * projAllOnesSq A α) (𝓝[<] (-α - 2))
      (𝓝 ((-α - 2) * projAllOnesSq A α)) :=
    (continuousAt_id.mul continuousAt_const).continuousWithinAt
  have hpos := hnum.pos_mul_atTop (mul_pos (by linarith) hw) (tendsto_neg_inv_sub_nhdsLT (-α - 2))
  exact (hR.continuousWithinAt.add_atBot ((tendsto_neg_atTop_atBot.comp hpos).congr
    fun x ↦ by dsimp; ring)).congr fun x ↦ (hEq x).symm

/-- The set of genuine real zeros of $\omega_A$ outside its pole set
`matrixCoronaOmegaPoles A`. -/
def matrixCoronaOmegaZeroSet (A : Matrix ι ι ℝ) : Set ℝ :=
  {lam : ℝ | lam ∉ matrixCoronaOmegaPoles A ∧ matrixCoronaOmega A lam = 0}

theorem matrixCoronaOmegaZeroSet_def (A : Matrix ι ι ℝ) :
    matrixCoronaOmegaZeroSet A =
      {lam : ℝ | lam ∉ matrixCoronaOmegaPoles A ∧ matrixCoronaOmega A lam = 0} := by rfl

@[simp, grind =]
theorem mem_matrixCoronaOmegaZeroSet_iff (A : Matrix ι ι ℝ) (lam : ℝ) :
    lam ∈ matrixCoronaOmegaZeroSet A ↔
      lam ∉ matrixCoronaOmegaPoles A ∧ matrixCoronaOmega A lam = 0 := by rfl

/-- The pole set and zero set of $\omega_A$ are disjoint. -/
theorem disjoint_matrixCoronaOmegaPoles_zeroSet (A : Matrix ι ι ℝ) :
    Disjoint (matrixCoronaOmegaPoles A) (matrixCoronaOmegaZeroSet A) :=
  Set.disjoint_left.mpr fun _ hp hz ↦ hz.1 hp

/-- Zero is never a zero of $\omega_A$, since $\omega_A(0) \ge 1$. -/
theorem zero_notMem_matrixCoronaOmegaZeroSet (A : Matrix ι ι ℝ) :
    0 ∉ matrixCoronaOmegaZeroSet A := by
  rw [mem_matrixCoronaOmegaZeroSet_iff, not_and_or]; right
  rw [matrixCoronaOmega_zero]; linarith [projAllOnesSq_nonneg A (-2)]

end CoronaOmega

/-! ### 5. `SimpleGraph` Adjacency Matrix Bridge -/

/-- The main eigenvalues of the real adjacency matrix of a finite simple graph coincide with
`SimpleGraph.mainEigenvalues`. -/
@[simp]
theorem matrixMainEigenvalues_adjMatrix {V₂ : Type*} [Fintype V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    matrixMainEigenvalues (H.adjMatrix ℝ) = H.mainEigenvalues := by
  ext α; simp

end Papers.arxiv_2512_17258
