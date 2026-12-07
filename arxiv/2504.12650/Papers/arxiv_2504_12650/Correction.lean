module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Papers.arxiv_2504_12650.Geometry
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# S-TaSP Normal Correction, $\mathrm{SO}(n)$ Preservation, and Fourth-Order Taylor Remainder

This module formalizes Theorem 1 (`thm:correction`), Appendix A (block-diagonal skew-symmetric
Schur and matrix exponential formulas), and Appendix B Lemma 2 of Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`):

1. **Normal correction and geometry preservation (Theorem 1, `thm:correction`)**:
   For $R_0 \in \mathrm{SO}(n)$ and $Z \in \mathfrak{so}(n)$ such that $I - Z^T Z$ is positive
   definite, the symmetric normal correction $\mathbf{C} = \sqrt{I - Z^T Z} - I$ satisfies
   $R_0 \mathbf{C} \in N_{R_0}\mathrm{SO}(n)$ and
   $R_0 + R_0 Z + R_0 \mathbf{C} = R_0(I + Z + \mathbf{C}) \in \mathrm{SO}(n)$.
2. **Totalized S-TaSP update step (`taspStep`)**:
   Maps $(R, Z) \in \mathrm{SO}(n) \times \mathfrak{so}(n)$ to $R(I + Z + \mathbf{C})$ whenever
   $I - Z^T Z$ is positive definite (in particular whenever $\|Z\|_{\mathrm{op}} < 1$ or
   $\|Z\|_F < 1$) and to $R$ otherwise, preserving $\mathrm{SO}(n)$ unconditionally.
3. **Block-diagonal canonical forms and matrix exponential (Appendix A)**:
   Block-diagonal matrices $E_n(\lambda_1, \dots, \lambda_l)$ and
   $D_n(\lambda_1, \dots, \lambda_l)$ and the exponential identity
   $\exp(P E_n(\theta) P^T) = P(D_n(\cos \theta) + E_n(\sin \theta))P^T$.
4. **Fourth-order approximation bound (Appendix B, unnumbered Lemma 2)**:
   For any $Z \in \mathfrak{so}(n)$ with $I - Z^T Z$ positive definite,
   $\|\mathbf{C} - \frac{1}{2} Z^2\|_F \le \frac{1}{2} \|Z\|_F^4$, together with the global
   step-remainder bound $\|\mathrm{taspStep}(R, Z) - R(I + Z + \frac{1}{2}Z^2)\|_F \le
   (2\sqrt{n} + \frac{3}{2}) \|Z\|_F^4$ for all $Z \in \mathfrak{so}(n)$.

## Main declarations

- `Papers.arxiv_2504_12650.taspCorrection`,
  `Papers.arxiv_2504_12650.taspCorrection_transpose`,
  `Papers.arxiv_2504_12650.mul_taspCorrection_mem_normalSpaceSO`:
  symmetric normal correction term $\mathbf{C} = \sqrt{I - Z^T Z} - I$.
- `Papers.arxiv_2504_12650.one_add_add_taspCorrection_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2504_12650.add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup`:
  Theorem 1 (`thm:correction`).
- `Papers.arxiv_2504_12650.taspStep`,
  `Papers.arxiv_2504_12650.taspStep_coe_of_posDef`,
  `Papers.arxiv_2504_12650.posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one`:
  totalized geometry-preserving update and norm acceptance criteria.
- `Papers.arxiv_2504_12650.blockSkewDiag`, `Papers.arxiv_2504_12650.blockIdDiag`,
  `Papers.arxiv_2504_12650.exp_blockSkewDiag`,
  `Papers.arxiv_2504_12650.exp_conj_blockSkewDiag`:
  Appendix A block-diagonal Schur and exponential formulas.
- `Papers.arxiv_2504_12650.frobenius_norm_taspCorrection_sub_half_sq_le`,
  `Papers.arxiv_2504_12650.frobenius_norm_taspStep_sub_taylor_le`:
  Appendix B Lemma 2 fourth-order bound and global step remainder bound.

## Source correspondence

- Theorem 1 (`thm:correction`, `main_new.tex`, lines 164–170) & Appendix A (`lines 376–418`):
  `taspCorrection`, `one_add_add_taspCorrection_mem_specialOrthogonalGroup`,
  `add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup`, `blockSkewDiag`, `blockIdDiag`,
  `exp_blockSkewDiag`, `exp_conj_blockSkewDiag`.
- Appendix B Lemma 2 (`main_new.tex`, lines 433–465):
  `frobenius_norm_taspCorrection_sub_half_sq_le`, `frobenius_norm_taspStep_sub_taylor_le`.

## Formalization Notes

- Theorem 1 (`main_new.tex`, line 165) writes "the normal correction term $\mathbf{C}_0 \in N_{R_0}
  \mathrm{SO}(n)$" for the symmetric matrix $\mathbf{C} = \sqrt{I - \matZ^T \matZ} - I$; the
  normal vector in $N_{R_0}\mathrm{SO}(n)$ is $R_0 \mathbf{C}$
  (`mul_taspCorrection_mem_normalSpaceSO`).
-/

public section

noncomputable section

open Matrix NormedSpace
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2504_12650

section NormalCorrection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normal correction matrix $\mathbf{C} = \sqrt{I - Z^T Z} - I$ in Theorem 1 (`thm:correction`). -/
def taspCorrection (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (1 - Zᵀ * Z) - 1

/-- Definitional expansion of `taspCorrection`. -/
theorem taspCorrection_def (Z : Matrix ι ι ℝ) :
    taspCorrection Z = CFC.sqrt (1 - Zᵀ * Z) - 1 := by unfold taspCorrection; rfl

/-- `taspCorrection Z` is always a symmetric matrix (`C ∈ \mathrm{Sym}(n)`). -/
theorem taspCorrection_transpose (Z : Matrix ι ι ℝ) :
    (taspCorrection Z)ᵀ = taspCorrection Z := by
  have hpsd : (CFC.sqrt (1 - Zᵀ * Z)).PosSemidef :=
    Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 - Zᵀ * Z))
  rw [taspCorrection_def, Matrix.transpose_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    hpsd.isHermitian.eq, Matrix.transpose_one]

/-- `taspCorrection Z` belongs to `symmSubmodule ι`. -/
theorem taspCorrection_mem_symmSubmodule (Z : Matrix ι ι ℝ) :
    taspCorrection Z ∈ symmSubmodule ι :=
  mem_symmSubmodule_iff.mpr (taspCorrection_transpose Z)

/-- For any $R_0 \in \mathrm{SO}(n)$, $R_0 \mathbf{C} \in N_{R_0}\mathrm{SO}(n)$. -/
theorem mul_taspCorrection_mem_normalSpaceSO (R₀ : Matrix.specialOrthogonalGroup ι ℝ)
    (Z : Matrix ι ι ℝ) :
    (R₀ : Matrix ι ι ℝ) * taspCorrection Z ∈ normalSpaceSO R₀ :=
  mul_mem_normalSpaceSO (taspCorrection_mem_symmSubmodule Z)

/-- Simplification `1 + Z + taspCorrection Z = CFC.sqrt (1 - Zᵀ * Z) + Z`. -/
theorem one_add_add_taspCorrection_eq (Z : Matrix ι ι ℝ) :
    1 + Z + taspCorrection Z = CFC.sqrt (1 - Zᵀ * Z) + Z := by
  rw [taspCorrection_def]
  abel

/-- For skew-symmetric $Z \in \mathfrak{so}(n)$, $\sqrt{I - Z^T Z}$ commutes with $Z$. -/
theorem commute_cfcSqrt_one_sub_transpose_mul {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) :
    Commute (CFC.sqrt (1 - Zᵀ * Z)) Z := by
  let : NormedRing (Matrix ι ι ℝ) := Matrix.instL2OpNormedRing
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcomm : Commute (1 - Zᵀ * Z) Z := by
    rw [mem_skewSymmSubmodule_iff.mp hZ, neg_mul]
    simp only [Commute, SemiconjBy, sub_mul, mul_sub, one_mul, mul_one, neg_mul, mul_neg,
      Matrix.mul_assoc]
  rw [CFC.sqrt_eq_cfc]
  exact hcomm.cfc_nnreal NNReal.sqrt

/-- Orthogonality of $I + Z + \mathbf{C}$ when $Z \in \mathfrak{so}(n)$ and $I - Z^T Z$ is
positive definite. -/
theorem one_add_add_taspCorrection_mem_orthogonalGroup {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) (hpd : (1 - Zᵀ * Z).PosDef) :
    1 + Z + taspCorrection Z ∈ Matrix.orthogonalGroup ι ℝ := by
  have hcomm : CFC.sqrt (1 - Zᵀ * Z) * Z = Z * CFC.sqrt (1 - Zᵀ * Z) :=
    (commute_cfcSqrt_one_sub_transpose_mul hZ).eq
  have hsq : CFC.sqrt (1 - Zᵀ * Z) * CFC.sqrt (1 - Zᵀ * Z) = 1 - Zᵀ * Z :=
    CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg
  have hpsd : (CFC.sqrt (1 - Zᵀ * Z)).PosSemidef :=
    Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (1 - Zᵀ * Z))
  have hsymm : (CFC.sqrt (1 - Zᵀ * Z))ᵀ = CFC.sqrt (1 - Zᵀ * Z) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hpsd.isHermitian.eq]
  set S := CFC.sqrt (1 - Zᵀ * Z)
  have h1_eq : 1 + Z + taspCorrection Z = S + Z := one_add_add_taspCorrection_eq Z
  rw [Matrix.mem_orthogonalGroup_iff', h1_eq, Matrix.transpose_add,
    hsymm, mem_skewSymmSubmodule_iff.mp hZ]
  calc
    (S + -Z) * (S + Z) = S * S + (S * Z - Z * S) - Z * Z := by noncomm_ring
    _ = (1 - Zᵀ * Z) + 0 - Z * Z := by rw [hsq, hcomm, sub_self]
    _ = 1 := by
      rw [mem_skewSymmSubmodule_iff.mp hZ]
      simp [sub_eq_add_neg, add_assoc]

omit [Fintype ι] [DecidableEq ι] in
private lemma posSemidef_add_posDef {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hA.2 x
  have h2 := hB.2 hx
  simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add] at h1 h2 ⊢
  linarith

private lemma posDef_one_sub_smul_transpose_mul {Z : Matrix ι ι ℝ}
    (hpd : (1 - Zᵀ * Z).PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - (t • Z)ᵀ * (t • Z)).PosDef := by
  have heq : 1 - (t • Z)ᵀ * (t • Z) =
      (1 - t ^ 2) • (1 : Matrix ι ι ℝ) + t ^ 2 • (1 - Zᵀ * Z) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  · have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have h1_psd : ((1 - t ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sub_nonneg.mpr ht2_le)
    have h2_pd : (t ^ 2 • (1 - Zᵀ * Z)).PosDef := hpd.smul ht2_pos
    exact posSemidef_add_posDef h1_psd h2_pd

/-- Determinant of $I + Z + \mathbf{C}$ is $+1$ when $Z \in \mathfrak{so}(n)$ and $I - Z^T Z$ is
positive definite. -/
theorem det_one_add_add_taspCorrection_eq_one {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) (hpd : (1 - Zᵀ * Z).PosDef) :
    (1 + Z + taspCorrection Z).det = 1 := by
  rcases isEmpty_or_nonempty ι with hempty | hnonempty
  · exact Matrix.det_isEmpty
  · let : NormedAddCommGroup (Matrix ι ι ℝ) := Matrix.instL2OpNormedAddCommGroup
    let : NormedSpace ℝ (Matrix ι ι ℝ) := Matrix.instL2OpNormedSpace
    let g : ℝ → Matrix ι ι ℝ := fun t ↦ 1 - (t • Z)ᵀ * (t • Z)
    let path : ℝ → Matrix ι ι ℝ := fun t ↦ CFC.sqrt (g t) + t • Z
    have hg_cont : Continuous g := by
      unfold g
      fun_prop
    have hg_maps : Set.MapsTo g (Set.Icc (0 : ℝ) 1) {P : Matrix ι ι ℝ | P.PosDef} :=
      fun t ht ↦ posDef_one_sub_smul_transpose_mul hpd ht
    have hsqrt_cont : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ)
        {P : Matrix ι ι ℝ | P.PosDef} :=
      (Matrix.contDiffOn_sqrt (𝕜 := ℝ) (k := 0)).continuousOn
    have hpath_cont : ContinuousOn path (Set.Icc (0 : ℝ) 1) :=
      (hsqrt_cont.comp hg_cont.continuousOn hg_maps).add
        (continuous_id.smul continuous_const).continuousOn
    have hdet_cont : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) := by fun_prop
    have hdet_path_cont : ContinuousOn (fun t ↦ (path t).det) (Set.Icc (0 : ℝ) 1) :=
      hdet_cont.comp_continuousOn hpath_cont
    have h0 : (path 0).det = 1 := by
      simp [path, g, CFC.sqrt_one]
    have h1_eq : path 1 = 1 + Z + taspCorrection Z := by
      simp [path, g, one_add_add_taspCorrection_eq]
    have horth1 : path 1 ∈ Matrix.orthogonalGroup ι ℝ := by
      rw [h1_eq]
      exact one_add_add_taspCorrection_mem_orthogonalGroup hZ hpd
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup horth1 with hpos | hneg
    · rwa [h1_eq] at hpos
    · exfalso
      have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hdet_path_cont
      have hzero_mem : (0 : ℝ) ∈ Set.Icc ((path 1).det) ((path 0).det) := by
        rw [h0, hneg]
        norm_num
      obtain ⟨c, hc_mem, hc_det⟩ := hivt hzero_mem
      have hc_orth : path c ∈ Matrix.orthogonalGroup ι ℝ := by
        have hc_eq : path c = 1 + (c • Z) + taspCorrection (c • Z) := by
          simp [path, g, one_add_add_taspCorrection_eq]
        rw [hc_eq]
        exact one_add_add_taspCorrection_mem_orthogonalGroup
          (Submodule.smul_mem _ c hZ) (posDef_one_sub_smul_transpose_mul hpd hc_mem)
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hc_orth with h1 | hm1 <;>
        linarith

/-- **Theorem 1 (`thm:correction`, unit form)**: for $Z \in \mathfrak{so}(n)$ with $I - Z^T Z$
positive definite, $I + Z + \mathbf{C} \in \mathrm{SO}(n)$. -/
theorem one_add_add_taspCorrection_mem_specialOrthogonalGroup {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) (hpd : (1 - Zᵀ * Z).PosDef) :
    1 + Z + taspCorrection Z ∈ Matrix.specialOrthogonalGroup ι ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨one_add_add_taspCorrection_mem_orthogonalGroup hZ hpd,
      det_one_add_add_taspCorrection_eq_one hZ hpd⟩

/-- **Theorem 1 (`thm:correction`, full form)**: for $R_0 \in \mathrm{SO}(n)$ and
$Z \in \mathfrak{so}(n)$ with $I - Z^T Z$ positive definite,
$R_0 + R_0 Z + R_0 \mathbf{C} \in \mathrm{SO}(n)$. -/
theorem add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup
    (R₀ : Matrix.specialOrthogonalGroup ι ℝ) {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) (hpd : (1 - Zᵀ * Z).PosDef) :
    (R₀ : Matrix ι ι ℝ) + (R₀ : Matrix ι ι ℝ) * Z +
      (R₀ : Matrix ι ι ℝ) * taspCorrection Z ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  have hfac : (R₀ : Matrix ι ι ℝ) + (R₀ : Matrix ι ι ℝ) * Z +
      (R₀ : Matrix ι ι ℝ) * taspCorrection Z =
      (R₀ : Matrix ι ι ℝ) * (1 + Z + taspCorrection Z) := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
  rw [hfac]
  exact Submonoid.mul_mem _ R₀.2 (one_add_add_taspCorrection_mem_specialOrthogonalGroup hZ hpd)

/-- Totalized geometry-preserving S-TaSP update step on $\mathrm{SO}(n)$:
applies $R(I + Z + \mathbf{C})$ whenever $I - Z^T Z$ is positive definite and $R$ otherwise. -/
def taspStep (R : Matrix.specialOrthogonalGroup ι ℝ) (Z : Matrix ι ι ℝ) :
    Matrix.specialOrthogonalGroup ι ℝ := by
  classical
  exact if h : Z ∈ skewSymmSubmodule ι ∧ (1 - Zᵀ * Z).PosDef then
    ⟨(R : Matrix ι ι ℝ) + (R : Matrix ι ι ℝ) * Z + (R : Matrix ι ι ℝ) * taspCorrection Z,
      add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup R h.1 h.2⟩
  else
    R

/-- Definitional expansion of the underlying matrix of `taspStep`. -/
theorem taspStep_coe_def (R : Matrix.specialOrthogonalGroup ι ℝ) (Z : Matrix ι ι ℝ) :
    (taspStep R Z : Matrix ι ι ℝ) =
      by classical exact if Z ∈ skewSymmSubmodule ι ∧ (1 - Zᵀ * Z).PosDef then
        (R : Matrix ι ι ℝ) + (R : Matrix ι ι ℝ) * Z + (R : Matrix ι ι ℝ) * taspCorrection Z
      else
        (R : Matrix ι ι ℝ) := by
  classical
  unfold taspStep
  split_ifs <;> rfl

/-- When $Z \in \mathfrak{so}(n)$ and $I - Z^T Z$ is positive definite, `taspStep R Z` has
underlying matrix $R(I + Z + \mathbf{C})$. -/
theorem taspStep_coe_of_posDef (R : Matrix.specialOrthogonalGroup ι ℝ) {Z : Matrix ι ι ℝ}
    (hZ : Z ∈ skewSymmSubmodule ι) (hpd : (1 - Zᵀ * Z).PosDef) :
    (taspStep R Z : Matrix ι ι ℝ) =
      (R : Matrix ι ι ℝ) * (1 + Z + taspCorrection Z) := by
  classical
  have hstep : taspStep R Z =
      ⟨(R : Matrix ι ι ℝ) + (R : Matrix ι ι ℝ) * Z + (R : Matrix ι ι ℝ) * taspCorrection Z,
        add_mul_add_mul_taspCorrection_mem_specialOrthogonalGroup R hZ hpd⟩ := by
    unfold taspStep
    exact dite_eq_left ⟨hZ, hpd⟩
  rw [hstep]
  simp [Matrix.mul_add]

/-- If $\|Z\|_{\mathrm{op}} < 1$, then $I - Z^T Z$ is positive definite. -/
theorem posDef_one_sub_transpose_mul_of_l2_opNorm_lt_one (Z : Matrix ι ι ℝ)
    (hnorm : @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Z < 1) :
    (1 - Zᵀ * Z).PosDef := by
  let : NormedAddCommGroup (Matrix ι ι ℝ) := Matrix.instL2OpNormedAddCommGroup
  have hherm : (1 - Zᵀ * Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine ⟨hherm, fun x hx ↦ ?_⟩
  have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (1 - Zᵀ * Z) i j * xj) =
      (⇑x) ⬝ᵥ ((1 - Zᵀ * Z) *ᵥ ⇑x) := by
    simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum_eq]
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (⇑x)
  have hv_ne : v ≠ 0 := fun h ↦ hx (DFunLike.coe_injective (congrArg WithLp.ofLp h))
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hquad : (⇑x) ⬝ᵥ ((1 - Zᵀ * Z) *ᵥ ⇑x) = ‖v‖ ^ 2 - ‖Matrix.toEuclideanLin Z v‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [v, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, dotProduct]
    simp only [sq]
    rfl
  rw [hquad]
  have hop : ‖Matrix.toEuclideanLin Z v‖ ≤ ‖Z‖ * ‖v‖ := Matrix.l2_opNorm_mulVec Z v
  have hsq : ‖Matrix.toEuclideanLin Z v‖ ^ 2 ≤ (‖Z‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hZ_nonneg : 0 ≤ ‖Z‖ := norm_nonneg Z
  have h1 : ‖Z‖ ^ 2 < 1 := by nlinarith
  nlinarith [sq_pos_of_pos hv_norm_pos]

/-- Euclidean operator norm is bounded above by the Frobenius norm. -/
theorem l2_opNorm_le_frobenius_norm (Z : Matrix ι ι ℝ) :
    @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Z ≤
      @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z := by
  let : NormedAddCommGroup (Matrix ι ι ℝ) := Matrix.instL2OpNormedAddCommGroup
  have hfrob_nonneg :
      0 ≤ @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z := by
    let : SeminormedAddCommGroup (Matrix ι ι ℝ) := Matrix.frobeniusSeminormedAddCommGroup
    exact norm_nonneg Z
  change ‖(Matrix.toEuclideanLin Z).toContinuousLinearMap‖ ≤
      @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z
  rw [ContinuousLinearMap.opNorm_le_iff hfrob_nonneg]
  intro v
  have hsq : ‖Matrix.toEuclideanLin Z v‖ ^ 2 ≤
      (@Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    have hfrob : @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z ^ 2 =
        ∑ i : ι, ∑ j : ι, Z i j ^ 2 := by
      open scoped Matrix.Norms.Frobenius in
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
      simp [sq]
    rw [hfrob, EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖(Matrix.toEuclideanLin Z v).ofLp i‖ ^ 2
        = ∑ i : ι, (∑ j : ι, Z i j * v.ofLp j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : ι, (∑ j : ι, Z i j ^ 2) * (∑ j : ι, v.ofLp j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ Z i j) (fun j ↦ v.ofLp j)
      _ = (∑ i : ι, ∑ j : ι, Z i j ^ 2) * ∑ j : ι, ‖v.ofLp j‖ ^ 2 := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfrob_nonneg (norm_nonneg v))).mp hsq

/-- If $\|Z\|_F < 1$, then $I - Z^T Z$ is positive definite. -/
theorem posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one (Z : Matrix ι ι ℝ)
    (hnorm : @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm Z < 1) :
    (1 - Zᵀ * Z).PosDef :=
  posDef_one_sub_transpose_mul_of_l2_opNorm_lt_one Z
    (lt_of_le_of_lt (l2_opNorm_le_frobenius_norm Z) hnorm)

end NormalCorrection

section AppendixABlockForm

/-- Block-diagonal skew-symmetric matrix $E_n(\lambda_1, \dots, \lambda_l)$ (Appendix A,
line 379) with $2 \times 2$ blocks $\begin{pmatrix} 0 & \lambda_k \\ -\lambda_k & 0 \end{pmatrix}$
on indices $(2k, 2k+1)$ for $k < l$ and $0$ elsewhere. -/
def blockSkewDiag (n l : ℕ) (lam : Fin l → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then lam ⟨i.1 / 2, h.1⟩
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then -lam ⟨i.1 / 2, h.1⟩
      else 0
    else 0

/-- Block-diagonal scalar-pair matrix $D_n(\lambda_1, \dots, \lambda_l)$ (Appendix A,
line 380) with $2 \times 2$ blocks $\lambda_k I_2$ on indices $(2k, 2k+1)$ for $k < l$ and $1$
on the remaining diagonal entries. -/
def blockIdDiag (n l : ℕ) (lam : Fin l → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    if h : i.1 / 2 < l then lam ⟨i.1 / 2, h⟩ else 1

/-- `blockSkewDiag n l lam` is skew-symmetric (`E_n(λ) ∈ \mathfrak{so}(n)`). -/
theorem blockSkewDiag_mem_skewSymmSubmodule (n l : ℕ) (lam : Fin l → ℝ) :
    blockSkewDiag n l lam ∈ skewSymmSubmodule (Fin n) := by
  rw [mem_skewSymmSubmodule_iff]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewDiag, Matrix.of_apply]
  by_cases h : j.1 / 2 < l ∧ j.1 / 2 = i.1 / 2
  · have h' : i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2 := ⟨h.2 ▸ h.1, h.2.symm⟩
    rw [dite_eq_left h, dite_eq_left h']
    have hidx : (⟨j.1 / 2, h.1⟩ : Fin l) = ⟨i.1 / 2, h'.1⟩ := Fin.ext h.2
    rw [hidx]
    rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
      simp [hi, hj]
  · have h' : ¬ (i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2) := fun ⟨h1, h2⟩ ↦ h ⟨h2 ▸ h1, h2.symm⟩
    rw [dite_eq_right h, dite_eq_right h', neg_zero]

/-- Square of `blockSkewDiag`: $E_n(\lambda)^2$ is diagonal with entries $-\lambda_k^2$ on the
$l$ $2 \times 2$ blocks and $0$ beyond $2l$ (provided $2l \le n$). -/
theorem blockSkewDiag_sq (n l : ℕ) (hl : 2 * l ≤ n) (lam : Fin l → ℝ) :
    blockSkewDiag n l lam ^ 2 =
      Matrix.diagonal fun i : Fin n ↦ if h : i.1 / 2 < l then -(lam ⟨i.1 / 2, h⟩ ^ 2) else 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [blockSkewDiag, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    by_cases h : i.1 / 2 < l
    · rw [dite_eq_left h]
      have hpartner_lt : 2 * (i.1 / 2) + (1 - i.1 % 2) < n := by omega
      let p : Fin n := ⟨2 * (i.1 / 2) + (1 - i.1 % 2), hpartner_lt⟩
      rw [Finset.sum_eq_single p]
      · have hp_div : p.1 / 2 = i.1 / 2 := by dsimp [p]; omega
        have hp_mod : p.1 % 2 = 1 - i.1 % 2 := by dsimp [p]; omega
        have hp_cond : p.1 / 2 < l ∧ p.1 / 2 = i.1 / 2 := ⟨hp_div ▸ h, hp_div⟩
        have hi_cond : i.1 / 2 < l ∧ i.1 / 2 = p.1 / 2 := ⟨h, hp_div.symm⟩
        have hidx : (⟨p.1 / 2, hp_cond.1⟩ : Fin l) = ⟨i.1 / 2, h⟩ := Fin.ext hp_div
        rw [dite_eq_left hi_cond, dite_eq_left hp_cond, hidx]
        rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm <;>
          simp [hm, hp_mod] <;> ring
      · intro x _ hx
        by_cases hx_div : x.1 / 2 = i.1 / 2
        · have hx_mod : x.1 % 2 = i.1 % 2 := by
            have hpval : p.1 = 2 * (i.1 / 2) + (1 - i.1 % 2) := rfl
            have hne_val : x.1 ≠ p.1 := Fin.val_ne_of_ne hx
            omega
          have h1 : i.1 / 2 < l ∧ i.1 / 2 = x.1 / 2 := ⟨h, hx_div.symm⟩
          rw [dite_eq_left h1]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm <;>
            simp [hx_mod, hm]
        · have hne1 : ¬ (i.1 / 2 < l ∧ i.1 / 2 = x.1 / 2) := fun ⟨_, h2⟩ ↦ hx_div h2.symm
          rw [dite_eq_right hne1, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne1 : ¬ (i.1 / 2 < l ∧ i.1 / 2 = x.1 / 2) := fun ⟨h1, _⟩ ↦ h h1
      rw [dite_eq_right hne1, zero_mul]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : i.1 / 2 < l ∧ i.1 / 2 = x.1 / 2
    · by_cases h2 : x.1 / 2 < l ∧ x.1 / 2 = j.1 / 2
      · have hdiv : i.1 / 2 = j.1 / 2 := h1.2.trans h2.2
        have hmod : i.1 % 2 ≠ j.1 % 2 := by
          intro hmod
          apply hij
          ext
          omega
        rw [dite_eq_left h1, dite_eq_left h2]
        rcases Nat.mod_two_eq_zero_or_one i.1 with hmi | hmi <;>
          rcases Nat.mod_two_eq_zero_or_one j.1 with hmj | hmj <;>
          rcases Nat.mod_two_eq_zero_or_one x.1 with hmx | hmx <;>
          simp_all
      · rw [dite_eq_right h2, mul_zero]
    · rw [dite_eq_right h1, zero_mul]

/-- Exponential of `blockSkewDiag n l hl θ` (Appendix A, lines 413–417):
$\exp(E_n(\theta_1, \dots, \theta_l)) = D_n(\cos \theta_1, \dots, \cos \theta_l) +
E_n(\sin \theta_1, \dots, \sin \theta_l)$. -/
theorem exp_blockSkewDiag (n l : ℕ) (hl : 2 * l ≤ n) (θ : Fin l → ℝ) :
    exp (blockSkewDiag n l θ) =
      blockIdDiag n l (fun k ↦ Real.cos (θ k)) + blockSkewDiag n l (fun k ↦ Real.sin (θ k)) := by
  let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.instL2OpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  have heven : ∀ m : ℕ, blockSkewDiag n l θ ^ (2 * m) =
      Matrix.diagonal fun i : Fin n ↦
        if h : i.1 / 2 < l then (-1 : ℝ) ^ m * θ ⟨i.1 / 2, h⟩ ^ (2 * m)
        else if m = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, ih, blockSkewDiag_sq n l hl θ,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : i.1 / 2 < l
      · simp only [h, ↓reduceDIte]
        ring
      · simp [h]
  have hodd : ∀ m : ℕ, blockSkewDiag n l θ ^ (2 * m + 1) =
      blockSkewDiag n l (fun k ↦ (-1 : ℝ) ^ m * θ k ^ (2 * m + 1)) := by
    intro m
    rw [pow_succ, heven m]
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [blockSkewDiag, Matrix.of_apply]
    by_cases h : i.1 / 2 < l
    · rw [dite_eq_left h]
      by_cases h2 : i.1 / 2 = j.1 / 2
      · have hc : i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2 := ⟨h, h2⟩
        rw [dite_eq_left hc, dite_eq_left hc]
        rcases Nat.mod_two_eq_zero_or_one i.1 with hmi | hmi <;>
          rcases Nat.mod_two_eq_zero_or_one j.1 with hmj | hmj <;>
          simp [hmi, hmj] <;> ring
      · have hc : ¬ (i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2) := fun ⟨_, h'⟩ ↦ h2 h'
        rw [dite_eq_right hc, dite_eq_right hc, mul_zero]
    · have hc : ¬ (i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2) := fun ⟨h', _⟩ ↦ h h'
      rw [dite_eq_right h, dite_eq_right hc, dite_eq_right hc, mul_zero]
  have heven_sum : HasSum (fun m : ℕ ↦ ((2 * m).factorial : ℝ)⁻¹ • blockSkewDiag n l θ ^ (2 * m))
      (blockIdDiag n l (fun k ↦ Real.cos (θ k))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.sum_apply]
    change HasSum
      (fun m : ℕ ↦ (((2 * m).factorial : ℝ)⁻¹ • blockSkewDiag n l θ ^ (2 * m)) i j)
      (blockIdDiag n l (fun k ↦ Real.cos (θ k)) i j)
    by_cases hij : i = j
    · subst hij
      by_cases h : i.1 / 2 < l
      · simp only [Matrix.smul_apply, smul_eq_mul, heven, blockIdDiag, Matrix.diagonal_apply_eq,
          h, ↓reduceDIte]
        refine (Real.hasSum_cos (θ ⟨i.1 / 2, h⟩)).congr_fun fun m ↦ ?_
        ring
      · simp only [Matrix.smul_apply, smul_eq_mul, heven, blockIdDiag, Matrix.diagonal_apply_eq,
          h, ↓reduceDIte]
        refine (hasSum_single (0 : ℕ) (f := fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0)
          fun m hm ↦ by simp [hm]).congr_fun fun m ↦ ?_
        split_ifs with hm <;> simp [hm]
    · simp only [Matrix.smul_apply, smul_eq_mul, heven, blockIdDiag,
        Matrix.diagonal_apply_ne _ hij, mul_zero]
      exact hasSum_zero
  have hodd_sum : HasSum
      (fun m : ℕ ↦ ((2 * m + 1).factorial : ℝ)⁻¹ • blockSkewDiag n l θ ^ (2 * m + 1))
      (blockSkewDiag n l (fun k ↦ Real.sin (θ k))) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    simp only [Matrix.sum_apply]
    change HasSum
      (fun m : ℕ ↦ (((2 * m + 1).factorial : ℝ)⁻¹ • blockSkewDiag n l θ ^ (2 * m + 1)) i j)
      (blockSkewDiag n l (fun k ↦ Real.sin (θ k)) i j)
    simp_rw [Matrix.smul_apply, smul_eq_mul, hodd, blockSkewDiag, Matrix.of_apply]
    by_cases h : i.1 / 2 < l ∧ i.1 / 2 = j.1 / 2
    · rcases Nat.mod_two_eq_zero_or_one i.1 with hmi | hmi <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hmj | hmj
      · simp [h, hmi, hmj]
      · simp only [dite_eq_left h, hmi, hmj, ↓reduceIte, and_self]
        refine (Real.hasSum_sin (θ ⟨i.1 / 2, h.1⟩)).congr_fun fun m ↦ ?_
        ring
      · simp only [dite_eq_left h, hmi, hmj, one_ne_zero, false_and, ↓reduceIte, and_self]
        refine (Real.hasSum_sin (θ ⟨i.1 / 2, h.1⟩)).neg.congr_fun fun m ↦ ?_
        ring
      · simp [h, hmi, hmj]
    · simp [h]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  exact (heven_sum.even_add_odd hodd_sum).tsum_eq

/-- Orthogonal conjugation of `exp_blockSkewDiag` (Appendix A, line 410):
$\exp(P E_n(\theta) P^T) = P(D_n(\cos \theta) + E_n(\sin \theta))P^T$ for $P \in \mathrm{O}(n)$. -/
theorem exp_conj_blockSkewDiag {n l : ℕ} (hl : 2 * l ≤ n)
    (P : Matrix.orthogonalGroup (Fin n) ℝ) (θ : Fin l → ℝ) :
    exp ((P : Matrix (Fin n) (Fin n) ℝ) * blockSkewDiag n l θ * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      (P : Matrix (Fin n) (Fin n) ℝ) *
        (blockIdDiag n l (fun k ↦ Real.cos (θ k)) + blockSkewDiag n l (fun k ↦ Real.sin (θ k))) *
        (P : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.instL2OpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    { val := (P : Matrix (Fin n) (Fin n) ℝ)ᵀ
      inv := (P : Matrix (Fin n) (Fin n) ℝ)
      val_inv := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp P.2
      inv_val := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp P.2 }
  have hexp := Matrix.exp_units_conj' u (blockSkewDiag n l θ)
  change exp ((P : Matrix (Fin n) (Fin n) ℝ) * blockSkewDiag n l θ *
    (P : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
    (P : Matrix (Fin n) (Fin n) ℝ) * exp (blockSkewDiag n l θ) * (P : Matrix (Fin n) (Fin n) ℝ)ᵀ
    at hexp
  rw [hexp, exp_blockSkewDiag n l hl θ]

end AppendixABlockForm

section AppendixBLemma2

/-- Scalar Taylor remainder bound (Appendix B, line 458):
$-\frac{1}{2} x^2 \le \sqrt{1 - x} - 1 + \frac{1}{2} x \le 0$ for all $x \in [0, 1]$. -/
theorem scalar_sqrt_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -(1 / 2 : ℝ) * x ^ 2 ≤ Real.sqrt (1 - x) - 1 + (1 / 2 : ℝ) * x ∧
      Real.sqrt (1 - x) - 1 + (1 / 2 : ℝ) * x ≤ 0 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  constructor
  · have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 := by nlinarith
    have hsq : (1 - (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2) ^ 2 ≤ 1 - x := by
      have hid : (1 - x) - (1 - (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2) ^ 2 =
          (1 / 4 : ℝ) * x ^ 2 * (3 - 2 * x - x ^ 2) := by ring
      have hpos : 0 ≤ (1 / 4 : ℝ) * x ^ 2 * (3 - 2 * x - x ^ 2) := by nlinarith
      linarith
    have hle : 1 - (1 / 2 : ℝ) * x - (1 / 2 : ℝ) * x ^ 2 ≤ Real.sqrt (1 - x) := by
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_le_sqrt hsq
    linarith
  · have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) * x := by linarith
    have hsq : 1 - x ≤ (1 - (1 / 2 : ℝ) * x) ^ 2 := by nlinarith
    have hle : Real.sqrt (1 - x) ≤ 1 - (1 / 2 : ℝ) * x := by
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_le_sqrt hsq
    linarith

open scoped Matrix.Norms.Frobenius in
/-- **Appendix B Lemma 2 (`lines 433–465`)**:
For any $Z \in \mathfrak{so}(n)$ with $I - Z^T Z$ positive definite,
$\|\mathbf{C} - \frac{1}{2} Z^2\|_F \le \frac{1}{2} \|Z\|_F^4$. -/
theorem frobenius_norm_taspCorrection_sub_half_sq_le {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ skewSymmSubmodule (Fin n))
    (hpd : (1 - Zᵀ * Z).PosDef) :
    ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖ ≤ (1 / 2 : ℝ) * ‖Z‖ ^ 4 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Zᵀ * Z
  have hA_psd : A.PosSemidef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Z
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  let U := hA_herm.eigenvectorUnitary
  let μ : Fin n → ℝ := hA_herm.eigenvalues
  have hU_orth : (U : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hstar : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hstar
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ hA_psd.eigenvalues_nonneg i
  have hμ_lt_one : ∀ i, μ i < 1 := by
    intro i
    let u : Fin n → ℝ := (U : Matrix (Fin n) (Fin n) ℝ).col i
    have hu_dot : u ⬝ᵥ u = 1 := by
      simpa [u] using Matrix.col_dotProduct_col_of_mem_orthogonalGroup hU_orth i i
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, zero_dotProduct] at hu_dot
      exact zero_ne_one hu_dot
    have hpos : 0 < star u ⬝ᵥ ((1 - A) *ᵥ u) := hpd.dotProduct_mulVec_pos hu_ne
    rw [star_trivial] at hpos
    have hAu : A *ᵥ u = μ i • u := by
      have heig := hA_herm.mulVec_eigenvectorBasis i
      simpa [u, U, μ, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.col_apply] using heig
    have hquad : u ⬝ᵥ ((1 - A) *ᵥ u) = 1 - μ i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hAu, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hu_dot, mul_one]
    rw [hquad] at hpos
    linarith
  have hA_diag : A = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal μ * star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [U, μ] using hA_herm.spectral_theorem
  have hU_star_mul : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have hU_mul_star : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hconj_diag : ∀ d : Fin n → ℝ,
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ) *
        ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ)) =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ d i * d i) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := by
    intro d
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star _) _ _, hU_star_mul, Matrix.one_mul]
    simp only [← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
  let S_cand : Matrix (Fin n) (Fin n) ℝ :=
    (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (1 - μ i)) *
      star (U : Matrix (Fin n) (Fin n) ℝ)
  have hS_nonneg : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ S_cand := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hdiag_psd : (Matrix.diagonal (fun i ↦ Real.sqrt (1 - μ i))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg _
    simpa [S_cand, Matrix.star_eq_conjTranspose] using
      hdiag_psd.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
  have hS_sq : S_cand * S_cand = 1 - A := by
    rw [hconj_diag]
    have hdiag_eq : Matrix.diagonal (fun i ↦ Real.sqrt (1 - μ i) * Real.sqrt (1 - μ i)) =
        Matrix.diagonal (fun i ↦ 1 - μ i) := by
      congr 1; funext i; exact Real.mul_self_sqrt (sub_nonneg.mpr (hμ_lt_one i).le)
    rw [hdiag_eq, hA_diag]
    have h1sub : Matrix.diagonal (fun i ↦ 1 - μ i) = 1 - Matrix.diagonal μ := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [h1sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul_star]
  have hsqrt_eq : CFC.sqrt (1 - A) = S_cand := by
    rw [← hS_sq]
    exact CFC.sqrt_mul_self S_cand hS_nonneg
  let err : Fin n → ℝ := fun i ↦ Real.sqrt (1 - μ i) - 1 + (1 / 2 : ℝ) * μ i
  have hZ2 : Z ^ 2 = -A := by
    calc
      Z ^ 2 = Z * Z := sq Z
      _ = -((-Z) * Z) := by rw [neg_mul, neg_neg]
      _ = -(Zᵀ * Z) := by rw [mem_skewSymmSubmodule_iff.mp hZ]
  have hdiff_eq : taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2) =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal err *
        (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    rw [taspCorrection_def, show 1 - Zᵀ * Z = 1 - A from rfl, hsqrt_eq, hZ2, smul_neg,
      sub_neg_eq_add, hA_diag]
    simp only [S_cand, Matrix.star_eq_conjTranspose]
    have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem U.2
    have hcomb : (U : Matrix (Fin n) (Fin n) ℝ) *
        (Matrix.diagonal (fun i ↦ Real.sqrt (1 - μ i)) - 1 +
          (1 / 2 : ℝ) • Matrix.diagonal μ) *
        (U : Matrix (Fin n) (Fin n) ℝ)ᴴ =
        (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (1 - μ i)) *
          (U : Matrix (Fin n) (Fin n) ℝ)ᴴ - 1 +
          (1 / 2 : ℝ) • ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal μ *
            (U : Matrix (Fin n) (Fin n) ℝ)ᴴ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, hUU]
    rw [← hcomb]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [err, hij]
  have hnorm_err_sq : ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖ ^ 2 = ∑ i, err i ^ 2 := by
    rw [hdiff_eq, Matrix.frobenius_norm_unitary_conj U (Matrix.diagonal err),
      norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [RCLike.re_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [Matrix.diagonal_apply_ne err hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnorm_Z_sq : ‖Z‖ ^ 2 = ∑ i, μ i := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [RCLike.re_to_real]
    change A.trace = ∑ i, μ i
    rw [hA_diag, Matrix.trace_mul_cycle, hU_star_mul, Matrix.one_mul, Matrix.trace_diagonal]
  have herr_le : ∀ i, err i ^ 2 ≤ (1 / 4 : ℝ) * μ i ^ 4 := by
    intro i
    obtain ⟨hlo, hhi⟩ := scalar_sqrt_one_sub_bounds (hμ_nonneg i) (hμ_lt_one i).le
    have h1 : -(1 / 2 * μ i ^ 2) ≤ err i := by dsimp [err]; linarith
    have h2 : err i ≤ 1 / 2 * μ i ^ 2 := by dsimp [err]; linarith [sq_nonneg (μ i)]
    have habs : |err i| ≤ (1 / 2 : ℝ) * μ i ^ 2 := abs_le.mpr ⟨h1, h2⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith [show ((1 / 2 : ℝ) * μ i ^ 2) ^ 2 = (1 / 4 : ℝ) * μ i ^ 4 by ring]
  have hsum_pow4 : ∑ i, μ i ^ 4 ≤ (∑ i, μ i) ^ 4 := by
    have hsum_nonneg : 0 ≤ ∑ j, μ j := Finset.sum_nonneg fun j _ ↦ hμ_nonneg j
    have hterm : ∀ i ∈ Finset.univ, μ i ^ 4 ≤ (∑ j, μ j) ^ 3 * μ i := by
      intro i _
      have hle : μ i ≤ ∑ j, μ j := Finset.single_le_sum (fun j _ ↦ hμ_nonneg j) (Finset.mem_univ i)
      have hpow : μ i ^ 3 ≤ (∑ j, μ j) ^ 3 := pow_le_pow_left₀ (hμ_nonneg i) hle 3
      calc
        μ i ^ 4 = μ i ^ 3 * μ i := by ring
        _ ≤ (∑ j, μ j) ^ 3 * μ i := mul_le_mul_of_nonneg_right hpow (hμ_nonneg i)
    calc
      ∑ i, μ i ^ 4 ≤ ∑ i, (∑ j, μ j) ^ 3 * μ i := Finset.sum_le_sum hterm
      _ = (∑ j, μ j) ^ 3 * ∑ i, μ i := (Finset.mul_sum _ _ _).symm
      _ = (∑ i, μ i) ^ 4 := by ring
  have hfinal_sq : ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖Z‖ ^ 4) ^ 2 := by
    calc
      ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖ ^ 2
        = ∑ i, err i ^ 2 := hnorm_err_sq
      _ ≤ ∑ i, (1 / 4 : ℝ) * μ i ^ 4 := Finset.sum_le_sum fun i _ ↦ herr_le i
      _ = (1 / 4 : ℝ) * ∑ i, μ i ^ 4 := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * (∑ i, μ i) ^ 4 := by gcongr
      _ = (1 / 4 : ℝ) * (‖Z‖ ^ 2) ^ 4 := by rw [hnorm_Z_sq]
      _ = ((1 / 2 : ℝ) * ‖Z‖ ^ 4) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfinal_sq

open scoped Matrix.Norms.Frobenius in
/-- Global fourth-order Taylor remainder bound for `taspStep R Z` across all
$Z \in \mathfrak{so}(n)$, both inside and outside the positive-definiteness domain
$\{I - Z^T Z \succ 0\}$. -/
theorem frobenius_norm_taspStep_sub_taylor_le {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z ∈ skewSymmSubmodule (Fin n)) :
    ‖(taspStep R Z : Matrix (Fin n) (Fin n) ℝ) -
        (R : Matrix (Fin n) (Fin n) ℝ) * (1 + Z + (1 / 2 : ℝ) • (Z ^ 2))‖ ≤
      (2 * Real.sqrt n + 3 / 2) * ‖Z‖ ^ 4 := by
  let U : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨(R : Matrix (Fin n) (Fin n) ℝ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp R.2.1⟩
  by_cases hpd : (1 - Zᵀ * Z).PosDef
  · have hstep : (taspStep R Z : Matrix (Fin n) (Fin n) ℝ) -
        (R : Matrix (Fin n) (Fin n) ℝ) * (1 + Z + (1 / 2 : ℝ) • (Z ^ 2)) =
        (U : Matrix (Fin n) (Fin n) ℝ) * (taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)) := by
      rw [taspStep_coe_of_posDef R hZ hpd]
      simp only [U, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
      abel
    rw [hstep, Matrix.frobenius_norm_unitary_mul U]
    calc
      ‖taspCorrection Z - (1 / 2 : ℝ) • (Z ^ 2)‖
        ≤ (1 / 2 : ℝ) * ‖Z‖ ^ 4 := frobenius_norm_taspCorrection_sub_half_sq_le hZ hpd
      _ ≤ (2 * Real.sqrt n + 3 / 2) * ‖Z‖ ^ 4 := by
          have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
          nlinarith [pow_nonneg (norm_nonneg Z) 4]
  · have hnorm_ge : 1 ≤ ‖Z‖ := by
      by_contra hlt
      push Not at hlt
      exact hpd (posDef_one_sub_transpose_mul_of_frobenius_norm_lt_one Z hlt)
    have hstep_eq : taspStep R Z = R := by
      classical
      unfold taspStep
      exact dite_eq_right fun h ↦ absurd h.2 hpd
    have hstep : (taspStep R Z : Matrix (Fin n) (Fin n) ℝ) -
        (R : Matrix (Fin n) (Fin n) ℝ) * (1 + Z + (1 / 2 : ℝ) • (Z ^ 2)) =
        -((U : Matrix (Fin n) (Fin n) ℝ) * (Z + (1 / 2 : ℝ) • (Z ^ 2))) := by
      rw [hstep_eq]
      simp only [U, Matrix.mul_add, Matrix.mul_one]
      abel
    rw [hstep, norm_neg, Matrix.frobenius_norm_unitary_mul U]
    have hZ_pow : ‖Z‖ ≤ ‖Z‖ ^ 4 ∧ ‖Z‖ ^ 2 ≤ ‖Z‖ ^ 4 := by
      have h1 : ‖Z‖ ≤ ‖Z‖ ^ 2 := by nlinarith
      have h2 : ‖Z‖ ^ 2 ≤ ‖Z‖ ^ 4 := by nlinarith [sq_nonneg ‖Z‖]
      exact ⟨h1.trans h2, h2⟩
    have hZ2 : ‖Z ^ 2‖ ≤ ‖Z‖ ^ 2 := by
      rw [sq]
      exact (norm_mul_le Z Z).trans_eq (sq ‖Z‖).symm
    calc
      ‖Z + (1 / 2 : ℝ) • (Z ^ 2)‖
        ≤ ‖Z‖ + ‖(1 / 2 : ℝ) • (Z ^ 2)‖ := norm_add_le _ _
      _ = ‖Z‖ + (1 / 2 : ℝ) * ‖Z ^ 2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖Z‖ ^ 4 + (1 / 2 : ℝ) * ‖Z‖ ^ 4 := by linarith [hZ_pow.1, hZ_pow.2]
      _ = (3 / 2 : ℝ) * ‖Z‖ ^ 4 := by ring
      _ ≤ (2 * Real.sqrt n + 3 / 2) * ‖Z‖ ^ 4 := by
          have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
          nlinarith [pow_nonneg (norm_nonneg Z) 4]

end AppendixBLemma2

end Papers.arxiv_2504_12650
