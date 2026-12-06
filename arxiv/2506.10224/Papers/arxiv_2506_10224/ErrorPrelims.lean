module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v1),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Error Analysis Preliminaries: Local Logarithmic Lipschitz Constants and Grönwall Inequalities

This module formalizes Section 5.1 of Diaz, McQuarrie, Tencer, and Blonigan (`arXiv:2506.10224v1`)
under standard Lean axioms:

1. **Local logarithmic Lipschitz constant (Definition 5.1)**: `localLogLipschitz`, its sharp local
   finiteness predicate `HasFiniteLocalLogLipschitz`, one-sided inner-product bounds
   (`qInner_sub_le_localLogLipschitz_of_hasFinite`, `qInner_sub_le_localLogLipschitz`), and
   comparison with Söderlind's global constant (`localLogLipschitz_le_qLogLipschitzConst`).
2. **Weighted matrix logarithmic norm (Definition 5.2)**: `symmPart`, `matrixLogNorm`, affine
   identity (`localLogLipschitz_affine_eq_matrixLogNorm`), Cholesky congruence reduction
   (`choleskyCongruence`, `isUnit_det_of_posDef_eq_mul_transpose`,
   `matrixLogNorm_eq_matrixLogNorm_one_choleskyCongruence`), and symmetric-part maximum-eigenvalue
   representation (`matrixLogNorm_eq_sup_eigenvalues_symmPart`,
   `matrixLogNorm_eq_sup_eigenvalues_symmPart_of_posDef`).
3. **Time-varying Grönwall inequalities (Lemma 5.1)**: the exact `IntervalIntegrable` scalar
   Grönwall inequality (`gronwall_le_of_hasDerivAt_le`, `gronwall_le_of_hasDerivAt_Icc_le`) proved
   via Vitali–Carathéodory lower-semicontinuous majorants and absolute continuity, together with
   its regularized weighted-norm extension (`qNorm_le_timeVarying_gronwall`).

## Main declarations

- `Papers.arxiv_2506_10224.symmPart`, `Papers.arxiv_2506_10224.isHermitian_symmPart`,
  `Papers.arxiv_2506_10224.localLogLipschitz`,
  `Papers.arxiv_2506_10224.HasFiniteLocalLogLipschitz`,
  `Papers.arxiv_2506_10224.qInner_sub_le_localLogLipschitz_of_hasFinite`,
  `Papers.arxiv_2506_10224.localLogLipschitz_le_qLogLipschitzConst`
- `Papers.arxiv_2506_10224.matrixLogNorm`,
  `Papers.arxiv_2506_10224.localLogLipschitz_affine_eq_matrixLogNorm`,
  `Papers.arxiv_2506_10224.choleskyCongruence`,
  `Papers.arxiv_2506_10224.isUnit_det_of_posDef_eq_mul_transpose`,
  `Papers.arxiv_2506_10224.matrixLogNorm_eq_sup_eigenvalues_symmPart`,
  `Papers.arxiv_2506_10224.matrixLogNorm_eq_sup_eigenvalues_symmPart_of_posDef`
- `Papers.arxiv_2506_10224.gronwall_le_of_hasDerivAt_le`,
  `Papers.arxiv_2506_10224.gronwall_le_of_hasDerivAt_Icc_le`,
  `Papers.arxiv_2506_10224.qNorm_le_timeVarying_gronwall`

## Source correspondence

- `main.tex`: Section 5.1,
  Definition 5.1,
  Definition 5.2, and Lemma 5.1.

## Formalization Notes

None.
-/

public section

open MeasureTheory (volume)
open intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2506_10224

/-! ### 1. Local Logarithmic Lipschitz Constant and Weighted Matrix Logarithmic Norm -/

section LocalLogLipschitz

private lemma exists_ne_vec {n_x : Type*} [Nonempty n_x] (x : n_x → ℝ) :
    ∃ z : n_x → ℝ, z ≠ x := by
  obtain ⟨i₀⟩ := ‹Nonempty n_x›
  exact ⟨fun i ↦ x i + 1, fun h ↦ by have hi : x i₀ + 1 = x i₀ := congr_fun h i₀; linarith⟩

/-- The symmetric part $\frac{1}{2}(A + A^{\mathsf{T}})$ of a real square matrix $A$. -/
noncomputable def symmPart {n_x : Type*} (A : Matrix n_x n_x ℝ) : Matrix n_x n_x ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Unfolded definition of `symmPart`. -/
theorem symmPart_def {n_x : Type*} (A : Matrix n_x n_x ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- The symmetric part `symmPart A` of any real matrix is symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_symmPart {n_x : Type*} (A : Matrix n_x n_x ℝ) : (symmPart A).IsHermitian := by
  change (symmPart A)ᵀ = symmPart A
  rw [symmPart_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

variable {n_x : Type*} [Fintype n_x]

/-- **Definition 5.1**: the local logarithmic Lipschitz constant
$\Lambda_M[b](x) = \sup_{z \ne x} \langle z - x, b(z) - b(x) \rangle_M / \|z - x\|_M^2$. -/
noncomputable def localLogLipschitz (M : Matrix n_x n_x ℝ)
    (b : (n_x → ℝ) → (n_x → ℝ)) (x : n_x → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
    c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)}

/-- Unfolded definition of `localLogLipschitz`. -/
theorem localLogLipschitz_def (M : Matrix n_x n_x ℝ) (b : (n_x → ℝ) → (n_x → ℝ)) (x : n_x → ℝ) :
    localLogLipschitz M b x = sSup {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
      c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)} := by rfl

/-- Sharp local finiteness guard for `localLogLipschitz M b x`: the Rayleigh-type quotient set
defining $\Lambda_M[b](x)$ is bounded above (so the supremum is finite, without requiring global
Lipschitz continuity of $b$). -/
def HasFiniteLocalLogLipschitz (M : Matrix n_x n_x ℝ)
    (b : (n_x → ℝ) → (n_x → ℝ)) (x : n_x → ℝ) : Prop :=
  BddAbove {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
    c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)}

/-- Unfolded definition of `HasFiniteLocalLogLipschitz`. -/
theorem hasFiniteLocalLogLipschitz_def (M : Matrix n_x n_x ℝ)
    (b : (n_x → ℝ) → (n_x → ℝ)) (x : n_x → ℝ) :
    HasFiniteLocalLogLipschitz M b x = BddAbove {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
      c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)} := by rfl

private lemma localLogLipschitzSet_nonempty [Nonempty n_x] (M : Matrix n_x n_x ℝ)
    (b : (n_x → ℝ) → (n_x → ℝ)) (x : n_x → ℝ) :
    {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
      c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)}.Nonempty := by
  obtain ⟨z, hz⟩ := exists_ne_vec x; exact ⟨_, z, hz, rfl⟩

/-- The quotient set defining `localLogLipschitz M b x` is bounded above whenever `M.PosDef` and
`Matrix.IsQLipschitz M b`. -/
theorem bddAbove_localLogLipschitzSet {M : Matrix n_x n_x ℝ} {b : (n_x → ℝ) → (n_x → ℝ)}
    (hM : M.PosDef) (hb : Matrix.IsQLipschitz M b) (x : n_x → ℝ) :
    BddAbove {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
      c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)} := by
  obtain ⟨C, hC⟩ := hb.bddAbove_qLogLipschitzSet hM
  exact ⟨C, fun _ ⟨z, hz, hcz⟩ ↦ hC ⟨z, x, hz, hcz⟩⟩

/-- Global $M$-Lipschitz continuity implies `HasFiniteLocalLogLipschitz M b x` at every point. -/
theorem hasFiniteLocalLogLipschitz_of_isQLipschitz {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} (hM : M.PosDef) (hb : Matrix.IsQLipschitz M b) (x : n_x → ℝ) :
    HasFiniteLocalLogLipschitz M b x :=
  bddAbove_localLogLipschitzSet hM hb x

/-- Pointwise one-sided inner-product bound from `BddAbove` of the local quotient set at `x`. -/
theorem qInner_sub_le_localLogLipschitz_of_bddAbove {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} {x : n_x → ℝ} (hM : M.PosDef)
    (hbdd : BddAbove {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
      c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)}) (z : n_x → ℝ) :
    Matrix.qInner M (z - x) (b z - b x) ≤ localLogLipschitz M b x * Matrix.qNormSq M (z - x) := by
  by_cases hzx : z = x
  · simp [hzx]
  · exact (div_le_iff₀ (Matrix.qNormSq_pos hM (sub_ne_zero.mpr hzx))).mp
      (le_csSup hbdd ⟨z, hzx, rfl⟩)

/-- Fundamental one-sided inner-product inequality under the sharp local finiteness guard
`HasFiniteLocalLogLipschitz M b x`. -/
theorem qInner_sub_le_localLogLipschitz_of_hasFinite {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} {x : n_x → ℝ} (hM : M.PosDef)
    (hb : HasFiniteLocalLogLipschitz M b x) (z : n_x → ℝ) :
    Matrix.qInner M (z - x) (b z - b x) ≤ localLogLipschitz M b x * Matrix.qNormSq M (z - x) :=
  qInner_sub_le_localLogLipschitz_of_bddAbove hM hb z

/-- Fundamental one-sided inner-product inequality for `localLogLipschitz`:
$\langle z - x, b(z) - b(x) \rangle_M \le \Lambda_M[b](x)\, \|z - x\|_M^2$. -/
theorem qInner_sub_le_localLogLipschitz {M : Matrix n_x n_x ℝ} {b : (n_x → ℝ) → (n_x → ℝ)}
    (hM : M.PosDef) (hb : Matrix.IsQLipschitz M b) (x z : n_x → ℝ) :
    Matrix.qInner M (z - x) (b z - b x) ≤ localLogLipschitz M b x * Matrix.qNormSq M (z - x) :=
  qInner_sub_le_localLogLipschitz_of_hasFinite hM
    (hasFiniteLocalLogLipschitz_of_isQLipschitz hM hb x) z

/-- Upper-bound characterization of `localLogLipschitz M b x` under `HasFiniteLocalLogLipschitz`. -/
theorem localLogLipschitz_le_iff_of_hasFinite [Nonempty n_x] {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} (hM : M.PosDef) {x : n_x → ℝ}
    (hb : HasFiniteLocalLogLipschitz M b x) {μ : ℝ} :
    localLogLipschitz M b x ≤ μ ↔
      ∀ z : n_x → ℝ, Matrix.qInner M (z - x) (b z - b x) ≤ μ * Matrix.qNormSq M (z - x) :=
  ⟨fun h z ↦ (qInner_sub_le_localLogLipschitz_of_hasFinite hM hb z).trans
      (mul_le_mul_of_nonneg_right h (Matrix.qNormSq_nonneg hM.posSemidef _)),
    fun h ↦ csSup_le (localLogLipschitzSet_nonempty M b x) fun _ ⟨z, hzx, hc⟩ ↦
      hc ▸ (div_le_iff₀ (Matrix.qNormSq_pos hM (sub_ne_zero.mpr hzx))).mpr (h z)⟩

/-- Upper-bound characterization of `localLogLipschitz M b x` on a nonempty index type. -/
theorem localLogLipschitz_le_iff [Nonempty n_x] {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} (hM : M.PosDef) (hb : Matrix.IsQLipschitz M b)
    (x : n_x → ℝ) {μ : ℝ} :
    localLogLipschitz M b x ≤ μ ↔
      ∀ z : n_x → ℝ, Matrix.qInner M (z - x) (b z - b x) ≤ μ * Matrix.qNormSq M (z - x) :=
  localLogLipschitz_le_iff_of_hasFinite hM (hasFiniteLocalLogLipschitz_of_isQLipschitz hM hb x)

/-- Comparison with Söderlind's global constant: $\Lambda_M[b](x) \le M_M[b]$. -/
theorem localLogLipschitz_le_qLogLipschitzConst {M : Matrix n_x n_x ℝ}
    {b : (n_x → ℝ) → (n_x → ℝ)} (hM : M.PosDef) (hb : Matrix.IsQLipschitz M b) (x : n_x → ℝ) :
    localLogLipschitz M b x ≤ Matrix.qLogLipschitzConst M b := by
  by_cases hne : Nonempty n_x
  · exact (localLogLipschitz_le_iff hM hb x).mpr fun z ↦
      hb.qInner_sub_le_qLogLipschitzConst hM z x
  · have hsub : Subsingleton (n_x → ℝ) := ⟨fun u v ↦ funext fun i ↦ (hne ⟨i⟩).elim⟩
    have hempty₁ : {c : ℝ | ∃ z : n_x → ℝ, z ≠ x ∧
        c = Matrix.qInner M (z - x) (b z - b x) / Matrix.qNormSq M (z - x)} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun z hzx _ ↦ hzx (hsub.elim z x)
    have hempty₂ : {c : ℝ | ∃ u v : n_x → ℝ, u ≠ v ∧
        c = Matrix.qInner M (u - v) (b u - b v) / Matrix.qNormSq M (u - v)} = ∅ := by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun u v huv _ ↦ huv (hsub.elim u v)
    rw [localLogLipschitz_def, Matrix.qLogLipschitzConst_def, hempty₁, hempty₂]

/-- The local logarithmic Lipschitz constant of the zero vector field vanishes on a nonempty index
type. -/
@[simp, grind =]
theorem localLogLipschitz_zero [Nonempty n_x] (M : Matrix n_x n_x ℝ) (x : n_x → ℝ) :
    localLogLipschitz M (fun _ ↦ 0) x = 0 := by
  obtain ⟨z₀, hz₀⟩ := exists_ne_vec x
  refine le_antisymm
    (csSup_le (localLogLipschitzSet_nonempty M (fun _ ↦ 0) x) fun _ ⟨z, _, hc⟩ ↦ by
      rw [hc, sub_self, Matrix.qInner_zero_right, zero_div])
    (le_csSup ⟨0, fun _ ⟨z, _, hc⟩ ↦ by rw [hc, sub_self, Matrix.qInner_zero_right, zero_div]⟩
      ⟨z₀, hz₀, by rw [sub_self, Matrix.qInner_zero_right, zero_div]⟩)

/-- **Definition 5.2**: the logarithmic norm of a matrix $B \in \mathbb{R}^{n_x \times n_x}$ with
respect to $M$: $\lambda_M(B) = \sup_{x \ne 0} \langle x, B x \rangle_M / \|x\|_M^2$. -/
noncomputable def matrixLogNorm (M B : Matrix n_x n_x ℝ) : ℝ :=
  sSup {c : ℝ | ∃ x : n_x → ℝ, x ≠ 0 ∧ c = Matrix.qInner M x (B *ᵥ x) / Matrix.qNormSq M x}

/-- Unfolded definition of `matrixLogNorm`. -/
theorem matrixLogNorm_def (M B : Matrix n_x n_x ℝ) :
    matrixLogNorm M B = sSup {c : ℝ | ∃ x : n_x → ℝ, x ≠ 0 ∧
      c = Matrix.qInner M x (B *ᵥ x) / Matrix.qNormSq M x} := by rfl

/-- **Affine function identity**: $\Lambda_M[B(\cdot) + d](x) = \lambda_M(B)$. -/
theorem localLogLipschitz_affine_eq_matrixLogNorm (M B : Matrix n_x n_x ℝ) (d x : n_x → ℝ) :
    localLogLipschitz M (fun z ↦ B *ᵥ z + d) x = matrixLogNorm M B := by
  rw [localLogLipschitz_def, matrixLogNorm_def]; congr 1; ext c; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hzx, hc⟩ ↦ ⟨z - x, sub_ne_zero.mpr hzx, ?_⟩,
    fun ⟨v, hv, hc⟩ ↦ ⟨v + x, fun h ↦ hv (add_right_cancel (b := x) (by simpa using h)), ?_⟩⟩
  · rw [hc, show (B *ᵥ z + d) - (B *ᵥ x + d) = B *ᵥ (z - x) by
      rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]]
  · rw [hc, add_sub_cancel_right, show (B *ᵥ (v + x) + d) - (B *ᵥ x + d) = B *ᵥ v by
      rw [add_sub_add_right_eq_sub, Matrix.mulVec_add, add_sub_cancel_right]]

/-- Specialization of `localLogLipschitz_affine_eq_matrixLogNorm` to a linear map $b(z) = B z$. -/
@[simp, grind =]
theorem localLogLipschitz_mulVec_eq_matrixLogNorm (M B : Matrix n_x n_x ℝ) (x : n_x → ℝ) :
    localLogLipschitz M B.mulVec x = matrixLogNorm M B := by
  simpa only [add_zero] using localLogLipschitz_affine_eq_matrixLogNorm M B 0 x

/-- The Rayleigh quotient set defining `matrixLogNorm M B` is bounded above whenever `M.PosDef`. -/
theorem bddAbove_matrixLogNormSet {M : Matrix n_x n_x ℝ} (hM : M.PosDef) (B : Matrix n_x n_x ℝ) :
    BddAbove {c : ℝ | ∃ x : n_x → ℝ, x ≠ 0 ∧
      c = Matrix.qInner M x (B *ᵥ x) / Matrix.qNormSq M x} := by
  simpa only [sub_zero, Matrix.mulVec_zero] using
    bddAbove_localLogLipschitzSet hM (Matrix.isQLipschitz_mulVec hM B) 0

/-- Fundamental Rayleigh inequality: $\langle x, B x \rangle_M \le \lambda_M(B)\, \|x\|_M^2$. -/
theorem qInner_mulVec_le_matrixLogNorm {M : Matrix n_x n_x ℝ} (hM : M.PosDef)
    (B : Matrix n_x n_x ℝ) (x : n_x → ℝ) :
    Matrix.qInner M x (B *ᵥ x) ≤ matrixLogNorm M B * Matrix.qNormSq M x := by
  have h := qInner_sub_le_localLogLipschitz hM (Matrix.isQLipschitz_mulVec hM B) 0 x
  simpa only [sub_zero, Matrix.mulVec_zero, localLogLipschitz_mulVec_eq_matrixLogNorm] using h

/-- Upper-bound characterization of `matrixLogNorm M B` on a nonempty index type. -/
theorem matrixLogNorm_le_iff [Nonempty n_x] {M : Matrix n_x n_x ℝ} (hM : M.PosDef)
    (B : Matrix n_x n_x ℝ) {μ : ℝ} :
    matrixLogNorm M B ≤ μ ↔
      ∀ x : n_x → ℝ, Matrix.qInner M x (B *ᵥ x) ≤ μ * Matrix.qNormSq M x := by
  rw [← localLogLipschitz_mulVec_eq_matrixLogNorm M B 0,
    localLogLipschitz_le_iff hM (Matrix.isQLipschitz_mulVec hM B) 0]
  simp only [sub_zero, Matrix.mulVec_zero]

/-- Quadratic-form invariance under taking the symmetric part:
$y^{\mathsf{T}} (\frac{1}{2}(A + A^{\mathsf{T}}) y) = y^{\mathsf{T}} (A y)$. -/
theorem dotProduct_symmPart_mulVec (A : Matrix n_x n_x ℝ) (y : n_x → ℝ) :
    dotProduct y (symmPart A *ᵥ y) = dotProduct y (A *ᵥ y) := by
  have htr : dotProduct y (Aᵀ *ᵥ y) = dotProduct y (A *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    htr, smul_eq_mul]; ring

/-- The Cholesky-congruent matrix $\tilde{B} = L^{\mathsf{T}} B L^{-\mathsf{T}}$. -/
noncomputable def choleskyCongruence [DecidableEq n_x] (L B : Matrix n_x n_x ℝ) :
    Matrix n_x n_x ℝ := Lᵀ * B * (L⁻¹)ᵀ

/-- Unfolded definition of `choleskyCongruence`. -/
theorem choleskyCongruence_def [DecidableEq n_x] (L B : Matrix n_x n_x ℝ) :
    choleskyCongruence L B = Lᵀ * B * (L⁻¹)ᵀ := by rfl

/-- Any factor `L` in a Cholesky factorization `M = L * Lᵀ` of a positive-definite matrix `M` has
invertible determinant (`IsUnit L.det`). -/
theorem isUnit_det_of_posDef_eq_mul_transpose [DecidableEq n_x] {M L : Matrix n_x n_x ℝ}
    (hM_pd : M.PosDef) (hM : M = L * Lᵀ) : IsUnit L.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have hdet_pos : 0 < M.det := hM_pd.det_pos
  rw [hM, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hdet_pos
  exact lt_irrefl 0 hdet_pos

/-- Under $M = L L^{\mathsf{T}}$, $\|x\|_M^2 = (L^{\mathsf{T}} x)^{\mathsf{T}}
(L^{\mathsf{T}} x)$. -/
theorem qNormSq_eq_dotProduct_transpose_mulVec {M L : Matrix n_x n_x ℝ} (hM : M = L * Lᵀ)
    (x : n_x → ℝ) : Matrix.qNormSq M x = dotProduct (Lᵀ *ᵥ x) (Lᵀ *ᵥ x) := by
  rw [Matrix.qNormSq_def, Matrix.qInner_def, hM, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Under $M = L L^{\mathsf{T}}$ with $\det L$ invertible,
$\langle x, B x \rangle_M = (L^{\mathsf{T}} x)^{\mathsf{T}} (\tilde{B} (L^{\mathsf{T}} x)) =
(L^{\mathsf{T}} x)^{\mathsf{T}} (\frac{1}{2}(\tilde{B} + \tilde{B}^{\mathsf{T}})
(L^{\mathsf{T}} x))$. -/
theorem qInner_eq_dotProduct_symmPart_choleskyCongruence [DecidableEq n_x]
    {M L : Matrix n_x n_x ℝ} (hM : M = L * Lᵀ) (hL : IsUnit L.det)
    (B : Matrix n_x n_x ℝ) (x : n_x → ℝ) :
    Matrix.qInner M x (B *ᵥ x) = dotProduct (Lᵀ *ᵥ x) (choleskyCongruence L B *ᵥ (Lᵀ *ᵥ x)) ∧
    Matrix.qInner M x (B *ᵥ x) =
      dotProduct (Lᵀ *ᵥ x) (symmPart (choleskyCongruence L B) *ᵥ (Lᵀ *ᵥ x)) := by
  have hcancel : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL, Matrix.transpose_one]
  have hvec : choleskyCongruence L B *ᵥ (Lᵀ *ᵥ x) = Lᵀ *ᵥ (B *ᵥ x) := by
    rw [choleskyCongruence_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      hcancel, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have h1 : Matrix.qInner M x (B *ᵥ x) =
      dotProduct (Lᵀ *ᵥ x) (choleskyCongruence L B *ᵥ (Lᵀ *ᵥ x)) := by
    rw [hvec, Matrix.qInner_def, hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  exact ⟨h1, by rw [h1, dotProduct_symmPart_mulVec]⟩

/-- Cholesky congruence reduction: $\lambda_M(B) = \lambda_I(L^{\mathsf{T}} B L^{-\mathsf{T}})$. -/
theorem matrixLogNorm_eq_matrixLogNorm_one_choleskyCongruence [DecidableEq n_x]
    {M L : Matrix n_x n_x ℝ} (hM : M = L * Lᵀ) (hL : IsUnit L.det) (B : Matrix n_x n_x ℝ) :
    matrixLogNorm M B = matrixLogNorm 1 (choleskyCongruence L B) := by
  have hcancel₁ : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv L hL, Matrix.transpose_one]
  have hcancel₂ : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hL, Matrix.transpose_one]
  rw [matrixLogNorm_def, matrixLogNorm_def]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, Matrix.qInner_one, Matrix.qNormSq_one]
  refine ⟨fun ⟨x, hx, hc⟩ ↦ ⟨Lᵀ *ᵥ x, fun h0 ↦ hx ?_, ?_⟩,
    fun ⟨y, hy, hc⟩ ↦ ⟨(L⁻¹)ᵀ *ᵥ y, fun h0 ↦ hy ?_, ?_⟩⟩
  · calc x = ((L⁻¹)ᵀ * Lᵀ) *ᵥ x := by rw [hcancel₁, Matrix.one_mulVec]
      _ = (L⁻¹)ᵀ *ᵥ (Lᵀ *ᵥ x) := (Matrix.mulVec_mulVec x (L⁻¹)ᵀ Lᵀ).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rw [hc, (qInner_eq_dotProduct_symmPart_choleskyCongruence hM hL B x).1,
      qNormSq_eq_dotProduct_transpose_mulVec hM x]
  · calc y = (Lᵀ * (L⁻¹)ᵀ) *ᵥ y := by rw [hcancel₂, Matrix.one_mulVec]
      _ = Lᵀ *ᵥ ((L⁻¹)ᵀ *ᵥ y) := (Matrix.mulVec_mulVec y Lᵀ (L⁻¹)ᵀ).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · have hLy : Lᵀ *ᵥ ((L⁻¹)ᵀ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, hcancel₂, Matrix.one_mulVec]
    rw [hc, (qInner_eq_dotProduct_symmPart_choleskyCongruence hM hL B ((L⁻¹)ᵀ *ᵥ y)).1,
      qNormSq_eq_dotProduct_transpose_mulVec hM ((L⁻¹)ᵀ *ᵥ y), hLy]

/-- Symmetric-part invariance: $\lambda_I(A) = \lambda_I(\frac{1}{2}(A + A^{\mathsf{T}}))$. -/
theorem matrixLogNorm_one_eq_symmPart [DecidableEq n_x] (A : Matrix n_x n_x ℝ) :
    matrixLogNorm 1 A = matrixLogNorm 1 (symmPart A) := by
  rw [matrixLogNorm_def, matrixLogNorm_def]; congr 1; ext c
  simp only [Set.mem_ofPred_eq, Matrix.qInner_one, Matrix.qNormSq_one, dotProduct_symmPart_mulVec]

/-- For a real symmetric matrix $S$ on a nonempty finite index type,
`hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues`. -/
theorem eigenvalues₀_zero_eq_sup'_eigenvalues [DecidableEq n_x] [Nonempty n_x]
    {S : Matrix n_x n_x ℝ} (hS : S.IsHermitian) :
    hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
  let e : Fin (Fintype.card n_x) ≃ n_x :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n_x))
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty hS.eigenvalues fun i _ ↦ ?_)
  · rw [← hS.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
    exact Finset.le_sup' hS.eigenvalues (Finset.mem_univ _)
  · have hi : hS.eigenvalues i = hS.eigenvalues₀ (e.symm i) := by
      simpa only [e, Equiv.apply_symm_apply] using hS.eigenvalues_apply_equivOfCardEq (e.symm i)
    rw [hi]; exact hS.eigenvalues₀_antitone (Fin.zero_le _)

/-- For a real symmetric matrix $S$ on a nonempty finite index type, $\lambda_I(S)$ equals the
maximum eigenvalue of $S$. -/
theorem matrixLogNorm_one_eq_sup'_eigenvalues [DecidableEq n_x] [Nonempty n_x]
    {S : Matrix n_x n_x ℝ} (hS : S.IsHermitian) :
    matrixLogNorm 1 S = Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
  rw [← eigenvalues₀_zero_eq_sup'_eigenvalues hS]
  refine le_antisymm ?_ ?_
  · refine (matrixLogNorm_le_iff Matrix.PosDef.one S).mpr fun x ↦ ?_
    rw [Matrix.qInner_one, Matrix.qNormSq_one]
    have hray := hS.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 x)
    have hinner : ⟪WithLp.toLp 2 x, S.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ =
        dotProduct x (S *ᵥ x) := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.inner_toEuclideanCLM S (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    rwa [hinner, hnorm] at hray
  · let e : Fin (Fintype.card n_x) ≃ n_x :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n_x))
    let i₀ : n_x := e ⟨0, Fintype.card_pos⟩
    let v : n_x → ℝ := (hS.eigenvectorBasis i₀).ofLp
    have hv_norm : dotProduct v v = 1 := by
      have hn : ‖hS.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hS.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hn
      simpa only [dotProduct, v, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using hn
    have hle := qInner_mulVec_le_matrixLogNorm Matrix.PosDef.one S v
    rw [Matrix.qInner_one, Matrix.qNormSq_one, hS.mulVec_eigenvectorBasis i₀, dotProduct_smul,
      smul_eq_mul, hv_norm, mul_one, mul_one] at hle
    rwa [← hS.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]

/-- **Spectral representation of the weighted matrix logarithmic norm**: when $M = L L^{\mathsf{T}}$
with $\det L$ invertible on a nonempty finite index type,
$\lambda_M(B) = \max \sigma(\frac{1}{2}(\tilde{B} + \tilde{B}^{\mathsf{T}}))$, where
$\tilde{B} = L^{\mathsf{T}} B L^{-\mathsf{T}}$. -/
theorem matrixLogNorm_eq_sup_eigenvalues_symmPart [DecidableEq n_x] [Nonempty n_x]
    {M L : Matrix n_x n_x ℝ} (hM : M = L * Lᵀ) (hL : IsUnit L.det) (B : Matrix n_x n_x ℝ) :
    matrixLogNorm M B = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_symmPart (choleskyCongruence L B)).eigenvalues := by
  rw [matrixLogNorm_eq_matrixLogNorm_one_choleskyCongruence hM hL B, matrixLogNorm_one_eq_symmPart,
    matrixLogNorm_one_eq_sup'_eigenvalues (isHermitian_symmPart (choleskyCongruence L B))]

/-- **Definition 5.2 (Positive-definite Cholesky form)**: when $M \succ 0$ and
$M = L L^{\mathsf{T}}$, $\det L$ is automatically invertible and
$\lambda_M(B) = \max \sigma(\frac{1}{2}(\tilde{B} + \tilde{B}^{\mathsf{T}}))$. -/
theorem matrixLogNorm_eq_sup_eigenvalues_symmPart_of_posDef [DecidableEq n_x] [Nonempty n_x]
    {M L : Matrix n_x n_x ℝ} (hM_pd : M.PosDef) (hM : M = L * Lᵀ) (B : Matrix n_x n_x ℝ) :
    matrixLogNorm M B = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_symmPart (choleskyCongruence L B)).eigenvalues :=
  matrixLogNorm_eq_sup_eigenvalues_symmPart hM (isUnit_det_of_posDef_eq_mul_transpose hM_pd hM) B

end LocalLogLipschitz

/-! ### 2. Lemma 5.1: Exact Integrable Grönwall and Regularized Weighted-Norm Grönwall -/

section Gronwall

private lemma continuousOn_exp_integral_right_of_integrable {β : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hβ : IntervalIntegrable β volume 0 t) :
    ContinuousOn (fun s ↦ Real.exp (∫ τ in s..t, β τ)) (Set.Icc 0 t) := by
  have hB_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, β τ) (Set.Icc 0 t) := by
    have hac := hβ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
    simpa only [Set.uIcc_of_le ht] using hac.uniformContinuousOn.continuousOn
  have hsub_cont : ContinuousOn
      (fun s ↦ Real.exp ((∫ τ in (0 : ℝ)..t, β τ) - ∫ τ in (0 : ℝ)..s, β τ)) (Set.Icc 0 t) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hB_cont)
  refine hsub_cont.congr fun s hs ↦ ?_
  dsimp only; congr 1
  have hadj := integral_add_adjacent_intervals
    (hβ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
    (hβ.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
  change (∫ τ in (0 : ℝ)..s, β τ) + ∫ τ in s..t, β τ = ∫ τ in (0 : ℝ)..t, β τ at hadj
  linarith

private lemma integral_neg_mul_exp_integral_right {β : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hβ : IntervalIntegrable β volume 0 t) :
    (∫ s in (0 : ℝ)..t, (-β s) * Real.exp (∫ τ in s..t, β τ)) =
      1 - Real.exp (∫ τ in (0 : ℝ)..t, β τ) := by
  let B : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, β τ
  let F : ℝ → ℝ := fun s ↦ Real.exp (B t - B s)
  have hB_ac : AbsolutelyContinuousOnInterval B 0 t :=
    hβ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
  have hB_cont : ContinuousOn B (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using hB_ac.uniformContinuousOn.continuousOn
  have hB_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc 0 t, B t - B s ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      (continuousOn_const.sub hB_cont)).bddAbove
    exact ⟨M, fun s hs ↦ hM ⟨s, hs, rfl⟩⟩
  obtain ⟨M, hM⟩ := hB_bdd
  have hF_ac : AbsolutelyContinuousOnInterval F 0 t := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    let K : ℝ := Real.exp M
    have hK_pos : 0 < K := Real.exp_pos M
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (absolutelyContinuousOnInterval_iff B 0 t).mp hB_ac (ε / K) (div_pos hε hK_pos)
    refine ⟨δ, hδ_pos, fun E hE hlen ↦ ?_⟩
    have hsum_le :
        (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) ≤
          K * ∑ i ∈ Finset.range E.1, dist (B (E.2 i).1) (B (E.2 i).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h1 : (E.2 i).1 ∈ Set.Icc 0 t := by
        simpa only [Set.uIcc_of_le ht] using (hE.1 i hi).1
      have h2 : (E.2 i).2 ∈ Set.Icc 0 t := by
        simpa only [Set.uIcc_of_le ht] using (hE.1 i hi).2
      have hx1 : B t - B (E.2 i).1 ≤ M := hM _ h1
      have hx2 : B t - B (E.2 i).2 ≤ M := hM _ h2
      have hlip :
          |Real.exp (B t - B (E.2 i).1) - Real.exp (B t - B (E.2 i).2)| ≤
            K * |(B t - B (E.2 i).1) - (B t - B (E.2 i).2)| := by
        have hconv := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
          (s := Set.Iic M) (C := K)
          (fun x _ ↦ Real.differentiableAt_exp)
          (fun x hx ↦ by
            rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos x).le]
            exact Real.exp_le_exp.mpr hx)
          (convex_Iic M) hx2 hx1
        simpa only [Real.norm_eq_abs] using hconv
      simpa only [F, Real.dist_eq, show (B t - B (E.2 i).1) - (B t - B (E.2 i).2) =
        -(B (E.2 i).1 - B (E.2 i).2) by ring, abs_neg] using hlip
    calc
      (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2))
          ≤ K * ∑ i ∈ Finset.range E.1, dist (B (E.2 i).1) (B (E.2 i).2) := hsum_le
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hδ E hE hlen) hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hftc := hF_ac.integral_deriv_eq_sub
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
      deriv F s = (-β s) * Real.exp (∫ τ in s..t, β τ) := by
    filter_upwards [hβ.ae_hasDerivAt_integral] with s hs hs_mem
    have hs_uicc : s ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hs_mem
    have hs_icc : s ∈ Set.Icc 0 t := by rwa [Set.uIcc_of_le ht] at hs_uicc
    have hBd : HasDerivAt B (β s) s := hs hs_uicc 0 Set.left_mem_uIcc
    have hFd : HasDerivAt F (Real.exp (B t - B s) * (-β s)) s := by
      have hsub : HasDerivAt (fun x ↦ B t - B x) (-β s) s := by
        simpa only [zero_sub] using (hasDerivAt_const s (B t)).fun_sub hBd
      exact hsub.exp
    have hadj := integral_add_adjacent_intervals
      (hβ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs_icc)))
      (hβ.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs_icc) Set.right_mem_uIcc))
    change B s + ∫ τ in s..t, β τ = B t at hadj
    rw [hFd.deriv, show B t - B s = ∫ τ in s..t, β τ by linarith, mul_comm]
  rw [← integral_congr_ae hae, hftc]
  simp only [F, B, sub_self, Real.exp_zero, integral_same, sub_zero]

private lemma integral_mono_ae_ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_of_le hab]
  exact MeasureTheory.integral_mono_ae hf.1 hg.1 h

private lemma exists_between_coe_ereal {x : ℝ} {y : EReal} (h : (x : EReal) < y) :
    ∃ m : ℝ, x < m ∧ (m : EReal) < y := by
  cases y with
  | bot => exact absurd h not_lt_bot
  | top => exact ⟨x + 1, by linarith, EReal.coe_lt_top _⟩
  | coe r =>
    have hxr : x < r := EReal.coe_lt_coe_iff.mp h
    exact ⟨(x + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma lt_toReal_of_coe_lt {m : ℝ} {y : EReal} (hm : (m : EReal) < y) (hy : y < ⊤) :
    m < y.toReal := by
  cases y with
  | bot => exact absurd hm not_lt_bot
  | top => exact absurd hy (lt_irrefl ⊤)
  | coe r => simpa only [EReal.toReal_coe] using EReal.coe_lt_coe_iff.mp hm

private lemma antitone_endpoints_of_right_decrease {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg_cont : ContinuousOn g (Set.Icc 0 t))
    (hdec : ∀ s ∈ Set.Ioo 0 t, ∃ δ > 0, ∀ z ∈ Set.Ioo s (s + δ), g z < g s) :
    g t ≤ g 0 := by
  by_contra hlt
  push Not at hlt
  let c : ℝ := (g 0 + g t) / 2
  have hc0 : g 0 < c := by dsimp [c]; linarith
  have hct : c < g t := by dsimp [c]; linarith
  let S : Set ℝ := {x ∈ Set.Icc 0 t | g x ≤ c}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht.le⟩, hc0.le⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
  let x₀ : ℝ := sSup S
  have hx₀_ge : 0 ≤ x₀ := le_csSup hS_bdd ⟨⟨le_rfl, ht.le⟩, hc0.le⟩
  have hx₀_le : x₀ ≤ t := csSup_le hS_ne fun _ hx ↦ hx.1.2
  have hx₀_icc : x₀ ∈ Set.Icc 0 t := ⟨hx₀_ge, hx₀_le⟩
  have hgx₀_le : g x₀ ≤ c := by
    by_contra hgt
    push Not at hgt
    have hnhds : ∀ᶠ x in 𝓝[Set.Icc 0 t] x₀, c < g x :=
      (hg_cont x₀ hx₀_icc).eventually (lt_mem_nhds hgt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (show x₀ - δ < x₀ by linarith)
    have hy_le : y ≤ x₀ := le_csSup hS_bdd hyS
    have hy_dist : dist y x₀ < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hcy : c < g y := hδ hy_dist hyS.1
    linarith [hyS.2]
  have hx₀_lt : x₀ < t := lt_of_le_of_ne hx₀_le fun heq ↦ by rw [heq] at hgx₀_le; linarith
  have hgt_right : ∀ z ∈ Set.Ioo x₀ t, c < g z := fun z hz ↦ by
    by_contra hle
    push Not at hle
    have hzS : z ∈ S := ⟨⟨by linarith [hz.1], hz.2.le⟩, hle⟩
    linarith [le_csSup hS_bdd hzS, hz.1]
  have hgx₀_ge : c ≤ g x₀ := by
    by_contra hlt_c
    push Not at hlt_c
    have hnhds : ∀ᶠ x in 𝓝[Set.Icc 0 t] x₀, g x < c :=
      (hg_cont x₀ hx₀_icc).eventually (gt_mem_nhds hlt_c)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    let z : ℝ := min ((x₀ + t) / 2) (x₀ + δ / 2)
    have hz_gt : x₀ < z := lt_min (by linarith) (by linarith)
    have hz_lt : z < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hz_dist : dist z x₀ < δ := by
      have hz_le : z ≤ x₀ + δ / 2 := min_le_right _ _
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hgz_lt : g z < c := hδ hz_dist ⟨by linarith, hz_lt.le⟩
    linarith [hgt_right z ⟨hz_gt, hz_lt⟩]
  have hgx₀_eq : g x₀ = c := le_antisymm hgx₀_le hgx₀_ge
  have hx₀_pos : 0 < x₀ := lt_of_le_of_ne hx₀_ge fun heq ↦ by
    rw [← heq] at hgx₀_eq; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hdec x₀ ⟨hx₀_pos, hx₀_lt⟩
  let z : ℝ := min ((x₀ + t) / 2) (x₀ + δ / 2)
  have hz_gt : x₀ < z := lt_min (by linarith) (by linarith)
  have hz_lt_t : z < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz_lt_δ : z < x₀ + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgz_lt : g z < g x₀ := hδ z ⟨hz_gt, hz_lt_δ⟩
  linarith [hgt_right z ⟨hz_gt, hz_lt_t⟩]

private lemma exp_sub_one_le_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Real.exp ε - 1 ≤ 2 * ε := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have h1_pos : 0 < 1 - ε := by linarith
  have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hinv : (1 - ε) * Real.exp ε ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_le : Real.exp ε ≤ 1 / (1 - ε) := (le_div_iff₀' h1_pos).mpr hinv
  have hdiv : 1 / (1 - ε) - 1 ≤ 2 * ε := by
    rw [div_sub_one h1_pos.ne', sub_sub_cancel, div_le_iff₀ h1_pos]
    nlinarith
  linarith

private lemma gronwall_le_of_hasDerivAt_le_pos {α β u u' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hα : IntervalIntegrable α volume 0 t) (hβ : IntervalIntegrable β volume 0 t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t)) (hu_pos : ∀ s ∈ Set.Icc 0 t, 0 < u s)
    (hu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, u' s ≤ β s * u s + α s) :
    u t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * u 0 := by
  let μ : MeasureTheory.Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hα_int : MeasureTheory.Integrable α μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hα
  have hβ_int : MeasureTheory.Integrable β μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hβ
  let E_β : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in s..t, β τ)
  have hEβ_cont : ContinuousOn E_β (Set.Icc 0 t) :=
    continuousOn_exp_integral_right_of_integrable ht.le hβ
  have hEβ_bdd : ∃ M_E : ℝ, 0 < M_E ∧ ∀ s ∈ Set.Icc 0 t, E_β s ≤ M_E := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hEβ_cont).bddAbove
    exact ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun s hs ↦ (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M_E, hME_pos, hME_le⟩ := hEβ_bdd
  have hαEβ_int : IntervalIntegrable (fun s ↦ α s * E_β s) volume 0 t :=
    hα.mul_continuousOn (by rwa [Set.uIcc_of_le ht.le])
  have hα_abs_int : IntervalIntegrable (fun s ↦ |α s|) volume 0 t := hα.abs
  let C_err : ℝ := Real.exp 1 * M_E + 2 * M_E * (∫ s in (0 : ℝ)..t, |α s|) + 2 * M_E * u 0
  have hC_pos : 0 < C_err := by
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..t, |α s| := integral_nonneg ht.le fun s _ ↦ abs_nonneg _
    have hu0_pos : 0 < u 0 := hu_pos 0 ⟨le_rfl, ht.le⟩
    dsimp [C_err]; nlinarith [Real.exp_pos 1]
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      u t ≤ ((∫ s in (0 : ℝ)..t, α s * E_β s) + E_β 0 * u 0) + ε * C_err := fun ε hε hε_half ↦ by
    obtain ⟨g_β, hβ_lt, hgβ_lsc, hb_int_μ, hgβ_top, hb_int_lt⟩ :=
      MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt (μ := μ) β hβ_int hε
    obtain ⟨g_α, hα_lt, hgα_lsc, ha_int_μ, hgα_top, ha_int_lt⟩ :=
      MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt (μ := μ) α hα_int hε
    let b : ℝ → ℝ := fun x ↦ (g_β x).toReal
    let a : ℝ → ℝ := fun x ↦ (g_α x).toReal
    have hb_int : IntervalIntegrable b volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hb_int_μ
    have ha_int : IntervalIntegrable a volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr ha_int_μ
    have hb_ge_ae : ∀ᵐ x ∂μ, β x ≤ b x := by
      filter_upwards [hgβ_top] with x hx
      exact (lt_toReal_of_coe_lt (hβ_lt x) hx).le
    have ha_ge_ae : ∀ᵐ x ∂μ, α x ≤ a x := by
      filter_upwards [hgα_top] with x hx
      exact (lt_toReal_of_coe_lt (hα_lt x) hx).le
    let B_b : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, b τ
    let E_b : ℝ → ℝ := fun s ↦ Real.exp (-B_b s)
    let g_w : ℝ → ℝ := fun s ↦ E_b s * u s - ∫ r in (0 : ℝ)..s, E_b r * a r
    have hBb_cont : ContinuousOn B_b (Set.Icc 0 t) := by
      have hac := hb_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
      simpa only [Set.uIcc_of_le ht.le] using hac.uniformContinuousOn.continuousOn
    have hEb_cont : ContinuousOn E_b (Set.Icc 0 t) :=
      Real.continuous_exp.comp_continuousOn hBb_cont.neg
    have hEba_int : IntervalIntegrable (fun r ↦ E_b r * a r) volume 0 t :=
      ha_int.continuousOn_mul (by rwa [Set.uIcc_of_le ht.le])
    have hgw_cont : ContinuousOn g_w (Set.Icc 0 t) := by
      have hac :=
        hEba_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) Set.left_mem_uIcc
      have hint_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, E_b r * a r) (Set.Icc 0 t) := by
        simpa only [Set.uIcc_of_le ht.le] using hac.uniformContinuousOn.continuousOn
      exact (hEb_cont.mul hu_cont).sub hint_cont
    have hgw_dec : ∀ s ∈ Set.Ioo 0 t, ∃ δ > 0, ∀ z ∈ Set.Ioo s (s + δ), g_w z < g_w s := by
      intro s hs
      have hs_icc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hs
      obtain ⟨m_β, hmβ_gt, hmβ_lt⟩ := exists_between_coe_ereal (hβ_lt s)
      obtain ⟨m_α, hmα_gt, hmα_lt⟩ := exists_between_coe_ereal (hα_lt s)
      have hus_pos : 0 < u s := hu_pos s hs_icc
      have hstrict : -m_β * u s + u' s < m_α := by
        have h1 : β s * u s < m_β * u s := mul_lt_mul_of_pos_right hmβ_gt hus_pos
        linarith [hineq s hs]
      let η : ℝ := (m_α - (-m_β * u s + u' s)) / 3
      have hη_pos : 0 < η := by dsimp [η]; linarith
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hgβ_lsc s m_β hmβ_lt)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp (hgα_lsc s m_α hmα_lt)
      let φ : ℝ → ℝ := fun z ↦ Real.exp (-m_β * (z - s)) * u z
      have hφ_deriv : HasDerivAt φ (-m_β * u s + u' s) s := by
        have hexp_d : HasDerivAt (fun z ↦ Real.exp (-m_β * (z - s))) (-m_β) s := by
          have hlin : HasDerivAt (fun z ↦ -m_β * (z - s)) (-m_β) s := by
            simpa only [mul_one] using ((hasDerivAt_id' s).sub_const s).const_mul (-m_β)
          simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hlin.exp
        have hmul := hexp_d.fun_mul (hu_deriv s hs)
        simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using hmul
      have hslope_ev := (hasDerivAt_iff_tendsto_slope.mp hφ_deriv).eventually
        (gt_mem_nhds (show -m_β * u s + u' s < m_α - 2 * η by dsimp [η]; linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_ev
      obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := hslope_ev
      have hEb_at : ContinuousAt (fun r ↦ (E_b r / E_b s) * m_α) s := by
        have hEb_ca : ContinuousAt E_b s := hEb_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
        exact (hEb_ca.div_const (E_b s)).mul_const m_α
      have hEb_val : (E_b s / E_b s) * m_α = m_α := by
        rw [div_self (Real.exp_pos _).ne', one_mul]
      obtain ⟨δ₄, hδ₄_pos, hδ₄⟩ := Metric.eventually_nhds_iff.mp
        (hEb_at.eventually (lt_mem_nhds (show m_α - η < (E_b s / E_b s) * m_α by
          rw [hEb_val]; linarith)))
      let δ : ℝ := min (t - s) (min δ₁ (min δ₂ (min δ₃ δ₄)))
      have hδ_pos : 0 < δ := lt_min (by linarith [hs.2])
        (lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃_pos hδ₄_pos)))
      refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
      have hz_lt_t : z < t := by
        have : δ ≤ t - s := min_le_left _ _
        linarith [hz.2]
      have hz_icc : z ∈ Set.Icc 0 t := ⟨by linarith [hs.1, hz.1], hz_lt_t.le⟩
      have hsub_ioc : Set.Ioc s z ⊆ Set.Ioc 0 t := fun r hr ↦
        ⟨lt_trans hs.1 hr.1, hr.2.trans hz_lt_t.le⟩
      have hb_sz_int : IntervalIntegrable b volume s z :=
        hb_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs_icc)
          (Set.Icc_subset_uIcc hz_icc))
      have hb_ae_sz : ∀ᵐ r ∂(volume.restrict (Set.Ioc s z)), m_β ≤ b r := by
        have htop_sz : ∀ᵐ r ∂(volume.restrict (Set.Ioc s z)), g_β r < ⊤ :=
          MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_ioc hgβ_top
        filter_upwards [htop_sz, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r htop hr
        have hdist : dist r s < δ₁ := by
          have : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hz.2]
        exact (lt_toReal_of_coe_lt (hδ₁ hdist) htop).le
      have hBb_diff : m_β * (z - s) ≤ B_b z - B_b s := by
        have hadj := integral_add_adjacent_intervals
          (hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs_icc)))
          hb_sz_int
        change B_b s + ∫ r in s..z, b r = B_b z at hadj
        have hmono : (∫ _ in s..z, m_β) ≤ ∫ r in s..z, b r :=
          integral_mono_ae_ioc hz.1.le intervalIntegrable_const hb_sz_int hb_ae_sz
        rw [integral_const, smul_eq_mul, mul_comm] at hmono
        linarith
      have hratio_le : E_b z / E_b s ≤ Real.exp (-m_β * (z - s)) := by
        dsimp only [E_b]
        rw [← Real.exp_sub]
        exact Real.exp_le_exp.mpr (by linarith)
      have hφ_lt : φ z - u s < (m_α - 2 * η) * (z - s) := by
        have hz_dist : dist z s < δ₃ := by
          have : δ ≤ δ₃ := (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
        have hsl := hδ₃ hz_dist (ne_of_gt hz.1)
        rw [slope_def_field] at hsl
        have hφs : φ s = u s := by simp [φ]
        rw [hφs] at hsl
        exact (div_lt_iff₀ (sub_pos.mpr hz.1)).mp hsl
      have hEba_sz_int : IntervalIntegrable (fun r ↦ E_b r * a r) volume s z :=
        hEba_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs_icc)
          (Set.Icc_subset_uIcc hz_icc))
      have ha_ae_sz : ∀ᵐ r ∂(volume.restrict (Set.Ioc s z)),
          m_α - η ≤ (E_b r / E_b s) * a r := by
        have htop_sz : ∀ᵐ r ∂(volume.restrict (Set.Ioc s z)), g_α r < ⊤ :=
          MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub_ioc hgα_top
        filter_upwards [htop_sz, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r htop hr
        have hdist2 : dist r s < δ₂ := by
          have : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hz.2]
        have hdist4 : dist r s < δ₄ := by
          have : δ ≤ δ₄ := (min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, hz.2]
        have hma : m_α < a r := lt_toReal_of_coe_lt (hδ₂ hdist2) htop
        have hEb_pos : 0 < E_b r / E_b s := div_pos (Real.exp_pos _) (Real.exp_pos _)
        have h1 : m_α - η < (E_b r / E_b s) * m_α := hδ₄ hdist4
        have h2 : (E_b r / E_b s) * m_α ≤ (E_b r / E_b s) * a r :=
          mul_le_mul_of_nonneg_left hma.le hEb_pos.le
        linarith
      have hint_ge : (m_α - η) * (z - s) ≤ (E_b s)⁻¹ * ∫ r in s..z, E_b r * a r := by
        have hmono : (∫ _ in s..z, (m_α - η)) ≤ ∫ r in s..z, (E_b r / E_b s) * a r :=
          integral_mono_ae_ioc hz.1.le intervalIntegrable_const
            (by
              simpa only [div_eq_inv_mul, mul_assoc] using hEba_sz_int.const_mul (E_b s)⁻¹)
            ha_ae_sz
        rw [integral_const, smul_eq_mul, mul_comm] at hmono
        have hpull : (∫ r in s..z, (E_b r / E_b s) * a r) =
            (E_b s)⁻¹ * ∫ r in s..z, E_b r * a r := by
          rw [← integral_const_mul]
          exact integral_congr fun r _ ↦ by ring
        rwa [hpull] at hmono
      have hEb_s_pos : 0 < E_b s := Real.exp_pos _
      have huz_pos : 0 < u z := hu_pos z hz_icc
      have hstep : E_b z / E_b s * u z - u s < (E_b s)⁻¹ * ∫ r in s..z, E_b r * a r := by
        have h1 : E_b z / E_b s * u z ≤ φ z :=
          mul_le_mul_of_nonneg_right hratio_le huz_pos.le
        have h2 : (m_α - 2 * η) * (z - s) < (m_α - η) * (z - s) :=
          mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hz.1)
        linarith
      have hmul := mul_lt_mul_of_pos_left hstep hEb_s_pos
      have hlhs : E_b s * (E_b z / E_b s * u z - u s) = E_b z * u z - E_b s * u s := by
        field_simp [hEb_s_pos.ne']
      have hrhs : E_b s * ((E_b s)⁻¹ * ∫ r in s..z, E_b r * a r) = ∫ r in s..z, E_b r * a r := by
        field_simp [hEb_s_pos.ne']
      rw [hlhs, hrhs] at hmul
      have hadj_a := integral_add_adjacent_intervals
        (hEba_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs_icc)))
        hEba_sz_int
      dsimp only [g_w]
      linarith
    have hgt : g_w t ≤ g_w 0 := antitone_endpoints_of_right_decrease ht hgw_cont hgw_dec
    have hgw0 : g_w 0 = u 0 := by
      simp only [g_w, E_b, B_b, integral_same, neg_zero, Real.exp_zero, one_mul, sub_zero]
    rw [hgw0] at hgt
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hgt) (Real.exp_pos (B_b t)).le
    rw [← mul_assoc, ← Real.exp_add, show B_b t + -B_b t = 0 by ring, Real.exp_zero, one_mul,
      mul_add, ← integral_const_mul] at hmul
    let E_b_right : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in s..t, b τ)
    have hint_eq : (∫ s in (0 : ℝ)..t, Real.exp (B_b t) * (E_b s * a s)) =
        ∫ s in (0 : ℝ)..t, a s * E_b_right s := by
      refine integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hs
      have hadj := integral_add_adjacent_intervals
        (hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
        (hb_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
      change B_b s + ∫ τ in s..t, b τ = B_b t at hadj
      dsimp only [E_b, E_b_right]
      rw [← mul_assoc, ← Real.exp_add, mul_comm,
        show B_b t + -B_b s = ∫ τ in s..t, b τ by linarith]
    rw [hint_eq] at hmul
    have hEb_right_cont : ContinuousOn E_b_right (Set.Icc 0 t) :=
      continuousOn_exp_integral_right_of_integrable ht.le hb_int
    have haEb_int : IntervalIntegrable (fun s ↦ a s * E_b_right s) volume 0 t :=
      ha_int.mul_continuousOn (by rwa [Set.uIcc_of_le ht.le])
    have hb_diff_lt : (∫ τ in (0 : ℝ)..t, (b τ - β τ)) < ε := by
      rw [integral_sub hb_int hβ, integral_of_le ht.le, integral_of_le ht.le]
      change (∫ τ, b τ ∂μ) - (∫ τ, β τ ∂μ) < ε
      linarith
    have ha_diff_lt : (∫ s in (0 : ℝ)..t, (a s - α s)) < ε := by
      rw [integral_sub ha_int hα, integral_of_le ht.le, integral_of_le ht.le]
      change (∫ s, a s ∂μ) - (∫ s, α s ∂μ) < ε
      linarith
    have hEb_diff : ∀ s ∈ Set.Icc 0 t,
        E_β s ≤ E_b_right s ∧ E_b_right s ≤ Real.exp ε * E_β s := fun s hs ↦ by
      have hst_sub : Set.Ioc s t ⊆ Set.Ioc 0 t := fun τ hτ ↦ ⟨lt_of_le_of_lt hs.1 hτ.1, hτ.2⟩
      have h0s_sub : Set.Ioc 0 s ⊆ Set.Ioc 0 t := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hs.2⟩
      have hge_st : ∀ᵐ τ ∂(volume.restrict (Set.Ioc s t)), β τ ≤ b τ :=
        MeasureTheory.ae_restrict_of_ae_restrict_of_subset hst_sub hb_ge_ae
      have hge_0s : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 s)), β τ ≤ b τ :=
        MeasureTheory.ae_restrict_of_ae_restrict_of_subset h0s_sub hb_ge_ae
      have h1 : (∫ τ in s..t, β τ) ≤ ∫ τ in s..t, b τ :=
        integral_mono_ae_ioc hs.2
          (hβ.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
          (hb_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
          hge_st
      have h0s : 0 ≤ ∫ τ in (0 : ℝ)..s, (b τ - β τ) := by
        have hle := integral_mono_ae_ioc hs.1
          (hβ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
          (hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
          hge_0s
        rw [integral_sub
          (hb_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
          (hβ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))]
        linarith
      have hadj := integral_add_adjacent_intervals
        ((hb_int.sub hβ).mono_set
          (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hs)))
        ((hb_int.sub hβ).mono_set
          (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
      have h2 : (∫ τ in s..t, b τ) - (∫ τ in s..t, β τ) ≤ ε := by
        rw [← integral_sub
          (hb_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))
          (hβ.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) Set.right_mem_uIcc))]
        linarith
      refine ⟨Real.exp_le_exp.mpr h1, ?_⟩
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_ε : Real.exp ε - 1 ≤ 2 * ε := exp_sub_one_le_two_mul hε.le hε_half
    have hEb_sub : ∀ s ∈ Set.Icc 0 t, E_b_right s - E_β s ≤ 2 * ε * M_E := fun s hs ↦ by
      have h1 := (hEb_diff s hs).2
      have h2 := hME_le s hs
      have h3 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε.le)
      have h4 : E_b_right s - E_β s ≤ (Real.exp ε - 1) * E_β s := by linarith
      have h5 : (Real.exp ε - 1) * E_β s ≤ (2 * ε) * M_E :=
        mul_le_mul hexp_ε h2 (Real.exp_pos _).le (by linarith)
      linarith
    have hEb_upper : ∀ s ∈ Set.Icc 0 t, E_b_right s ≤ Real.exp 1 * M_E := fun s hs ↦ by
      have h1 := (hEb_diff s hs).2
      have h2 : Real.exp ε ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      exact h1.trans (mul_le_mul h2 (hME_le s hs) (Real.exp_pos _).le (Real.exp_pos 1).le)
    have hint_diff :
        (∫ s in (0 : ℝ)..t, a s * E_b_right s) - (∫ s in (0 : ℝ)..t, α s * E_β s) ≤
          ε * (Real.exp 1 * M_E + 2 * M_E * ∫ s in (0 : ℝ)..t, |α s|) := by
      rw [← integral_sub haEb_int hαEβ_int]
      have hae_diff : ∀ᵐ s ∂μ,
          a s * E_b_right s - α s * E_β s ≤
            (a s - α s) * (Real.exp 1 * M_E) + |α s| * (2 * ε * M_E) := by
        filter_upwards [ha_ge_ae, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hsa hs_ioc
        have hs_icc : s ∈ Set.Icc 0 t := Set.Ioc_subset_Icc_self hs_ioc
        have h1 : (a s - α s) * E_b_right s ≤ (a s - α s) * (Real.exp 1 * M_E) :=
          mul_le_mul_of_nonneg_left (hEb_upper s hs_icc) (by linarith)
        have h2 : α s * (E_b_right s - E_β s) ≤ |α s| * (2 * ε * M_E) := by
          have hnn : 0 ≤ E_b_right s - E_β s := sub_nonneg.mpr (hEb_diff s hs_icc).1
          calc α s * (E_b_right s - E_β s)
              ≤ |α s| * (E_b_right s - E_β s) := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
            _ ≤ |α s| * (2 * ε * M_E) :=
                mul_le_mul_of_nonneg_left (hEb_sub s hs_icc) (abs_nonneg _)
        linarith
      have hmono := integral_mono_ae_ioc ht.le (haEb_int.sub hαEβ_int)
        (((ha_int.sub hα).mul_const (Real.exp 1 * M_E)).add
          (hα_abs_int.mul_const (2 * ε * M_E))) hae_diff
      rw [integral_add ((ha_int.sub hα).mul_const _) (hα_abs_int.mul_const _),
        integral_mul_const, integral_mul_const] at hmono
      have hterm1 : (∫ s in (0 : ℝ)..t, (a s - α s)) * (Real.exp 1 * M_E) ≤
          ε * (Real.exp 1 * M_E) :=
        mul_le_mul_of_nonneg_right ha_diff_lt.le (mul_nonneg (Real.exp_pos 1).le hME_pos.le)
      linarith
    have hu0_diff : Real.exp (B_b t) * u 0 - E_β 0 * u 0 ≤ ε * (2 * M_E * u 0) := by
      have h0 : Real.exp (B_b t) = E_b_right 0 := rfl
      rw [h0, ← sub_mul]
      have h1 := hEb_sub 0 ⟨le_rfl, ht.le⟩
      have h2 := mul_le_mul_of_nonneg_right h1 (hu_pos 0 ⟨le_rfl, ht.le⟩).le
      linarith
    dsimp only [C_err]
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (1 / 2) (δ / C_err)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ hC_pos)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε * C_err ≤ δ := by
    have : ε ≤ δ / C_err := min_le_right _ _
    exact (le_div_iff₀ hC_pos).mp this
  linarith [hε_bound ε hε_pos hε_half]

/-- **Lemma 5.1 (Exact integrable time-varying scalar Grönwall inequality)**: if $0 \le t$,
$\alpha, \beta : [0, t] \to \mathbb{R}$ are integrable (`IntervalIntegrable`), $u$ is continuous on
$[0, t]$ and differentiable on $(0, t)$ with $u'(s) \le \beta(s) u(s) + \alpha(s)$ for all
$s \in (0, t)$, then
$u(t) \le \int_0^t \alpha(s) e^{\int_s^t \beta(\tau)\,\mathrm{d}\tau}\,\mathrm{d}s +
e^{\int_0^t \beta(\tau)\,\mathrm{d}\tau} u(0)$. -/
theorem gronwall_le_of_hasDerivAt_le {α β u u' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hα : IntervalIntegrable α volume 0 t) (hβ : IntervalIntegrable β volume 0 t)
    (hu_cont : ContinuousOn u (Set.Icc 0 t)) (hu_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, u' s ≤ β s * u s + α s) :
    u t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * u 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hu_cont).bddBelow
  let C : ℝ := max (-m + 1) 1
  have hC_ge : -m + 1 ≤ C := le_max_left _ _
  let v : ℝ → ℝ := fun s ↦ u s + C
  let α₁ : ℝ → ℝ := fun s ↦ α s - C * β s
  have hv_cont : ContinuousOn v (Set.Icc 0 t) := hu_cont.add continuousOn_const
  have hv_pos : ∀ s ∈ Set.Icc 0 t, 0 < v s := fun s hs ↦ by
    have hms : m ≤ u s := hm ⟨s, hs, rfl⟩
    dsimp [v]; linarith
  have hv_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt v (u' s) s := fun s hs ↦
    (hu_deriv s hs).add_const C
  have hv_ineq : ∀ s ∈ Set.Ioo 0 t, u' s ≤ β s * v s + α₁ s := fun s hs ↦ by
    dsimp [v, α₁]; linarith [hineq s hs]
  have hα₁ : IntervalIntegrable α₁ volume 0 t := hα.sub (hβ.const_mul C)
  have hgron := gronwall_le_of_hasDerivAt_le_pos ht_pos hα₁ hβ hv_cont hv_pos hv_deriv hv_ineq
  let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in s..t, β τ)
  have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
    continuousOn_exp_integral_right_of_integrable ht hβ
  have hαE_int : IntervalIntegrable (fun s ↦ α s * E s) volume 0 t :=
    hα.mul_continuousOn (by rwa [Set.uIcc_of_le ht])
  have hβE_int : IntervalIntegrable (fun s ↦ (-β s) * E s) volume 0 t :=
    hβ.neg.mul_continuousOn (by rwa [Set.uIcc_of_le ht])
  have hsplit : (∫ s in (0 : ℝ)..t, α₁ s * E s) =
      (∫ s in (0 : ℝ)..t, α s * E s) + C * (∫ s in (0 : ℝ)..t, (-β s) * E s) := by
    rw [show (fun s ↦ α₁ s * E s) = fun s ↦ α s * E s + C * ((-β s) * E s) by
        ext s; dsimp [α₁]; ring,
      integral_add hαE_int (hβE_int.const_mul C), integral_const_mul]
  have hcancel := integral_neg_mul_exp_integral_right ht hβ
  change u t + C ≤ (∫ s in (0 : ℝ)..t, α₁ s * E s) + E 0 * (u 0 + C) at hgron
  rw [hsplit, hcancel] at hgron
  change u t ≤ (∫ s in (0 : ℝ)..t, α s * E s) + E 0 * u 0
  linarith

/-- Specialization of `gronwall_le_of_hasDerivAt_le` when `u` is differentiable on $[0, t]$. -/
theorem gronwall_le_of_hasDerivAt_Icc_le {α β u u' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hα : IntervalIntegrable α volume 0 t) (hβ : IntervalIntegrable β volume 0 t)
    (hu_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Set.Icc 0 t, u' s ≤ β s * u s + α s) :
    u t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * u 0 :=
  gronwall_le_of_hasDerivAt_le ht hα hβ
    (fun s hs ↦ (hu_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hu_deriv s (Set.Ioo_subset_Icc_self hs))
    (fun s hs ↦ hineq s (Set.Ioo_subset_Icc_self hs))

private lemma hasDerivAt_sqrt_qNormSq_add_sq_local {n_x : Type*} [Fintype n_x]
    {M : Matrix n_x n_x ℝ} (hM : M.PosSemidef) {e : ℝ → n_x → ℝ} {v : n_x → ℝ} {τ : ℝ}
    (he : HasDerivAt e v τ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun s ↦ Real.sqrt (Matrix.qNormSq M (e s) + ε ^ 2))
      (Matrix.qInner M (e τ) v / Real.sqrt (Matrix.qNormSq M (e τ) + ε ^ 2)) τ := by
  have hMsymm : Mᵀ = M := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1
  have hsq : HasDerivAt (fun s ↦ Matrix.qNormSq M (e s) + ε ^ 2)
      (2 * Matrix.qInner M (e τ) v) τ := by
    have hmul := ((Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM he
      (Dynamics.hasFDerivAt_quadraticForm hMsymm (e τ))).const_mul (2 : ℝ)).add_const (ε ^ 2)
    have hfun : (fun s ↦ 2 * ((1 / 2 : ℝ) * (e s ⬝ᵥ M *ᵥ e s)) + ε ^ 2) =
        fun s ↦ Matrix.qNormSq M (e s) + ε ^ 2 := by
      ext s; rw [Matrix.qNormSq_def, Matrix.qInner_def]; ring
    have hder : 2 * ((M *ᵥ e τ) ⬝ᵥ v) = 2 * Matrix.qInner M (e τ) v := by
      rw [Matrix.qInner_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsymm]
    rwa [hfun, hder] at hmul
  have hpos : 0 < Matrix.qNormSq M (e τ) + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (Matrix.qNormSq_nonneg hM (e τ)) (sq_pos_of_pos hε)
  have hsqrt := hsq.sqrt hpos.ne'; rwa [mul_div_mul_left _ _ two_ne_zero] at hsqrt

/-- **Time-varying regularized weighted-norm Grönwall inequality (`IntervalIntegrable` form)**:
if `M.PosSemidef`, $0 \le t$, $\alpha, \beta$ are integrable on $[0, t]$ with $\alpha(s) \ge 0$,
and $\langle e(s), e'(s) \rangle_M \le \beta(s) \|e(s)\|_M^2 + \alpha(s) \|e(s)\|_M$, then
$\|e(t)\|_M \le \int_0^t \alpha(s) e^{\int_s^t \beta(\tau)\,\mathrm{d}\tau}\,\mathrm{d}s +
e^{\int_0^t \beta(\tau)\,\mathrm{d}\tau} \|e(0)\|_M$. -/
theorem qNorm_le_timeVarying_gronwall {n_x : Type*} [Fintype n_x] {M : Matrix n_x n_x ℝ}
    (hM : M.PosSemidef) {e e' : ℝ → n_x → ℝ} {α β : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ s ∈ Set.Icc 0 t, HasDerivAt e (e' s) s)
    (hα : IntervalIntegrable α volume 0 t) (hβ : IntervalIntegrable β volume 0 t)
    (hα_nn : ∀ s ∈ Set.Icc 0 t, 0 ≤ α s)
    (hdiff : ∀ s ∈ Set.Icc 0 t,
      Matrix.qInner M (e s) (e' s) ≤ β s * Matrix.qNormSq M (e s) + α s * Matrix.qNorm M (e s)) :
    Matrix.qNorm M (e t) ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * Matrix.qNorm M (e 0) := by
  let μ_neg : ℝ → ℝ := fun s ↦ max (-β s) 0
  let E_int : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in s..t, β τ)
  have hμ_int : IntervalIntegrable μ_neg volume 0 t := by
    have hμ_eq : μ_neg = fun s ↦ (-β s + |-β s|) / 2 := by
      ext s
      dsimp only [μ_neg]
      rcases le_total (-β s) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    rw [hμ_eq]
    exact (hβ.neg.add hβ.neg.abs).div_const 2
  have hE_cont : ContinuousOn E_int (Set.Icc 0 t) :=
    continuousOn_exp_integral_right_of_integrable ht hβ
  have hαE_int : IntervalIntegrable (fun s ↦ α s * E_int s) volume 0 t :=
    hα.mul_continuousOn (by rwa [Set.uIcc_of_le ht])
  have hμE_int : IntervalIntegrable (fun s ↦ μ_neg s * E_int s) volume 0 t :=
    hμ_int.mul_continuousOn (by rwa [Set.uIcc_of_le ht])
  have hreg : ∀ ε : ℝ, 0 < ε → Matrix.qNorm M (e t) ≤
      ((∫ s in (0 : ℝ)..t, α s * E_int s) + E_int 0 * Matrix.qNorm M (e 0)) +
        ε * ((∫ s in (0 : ℝ)..t, μ_neg s * E_int s) + E_int 0) := fun ε hε ↦ by
    let φ : ℝ → ℝ := fun s ↦ Real.sqrt (Matrix.qNormSq M (e s) + ε ^ 2)
    let φ' : ℝ → ℝ := fun s ↦ Matrix.qInner M (e s) (e' s) / φ s
    let α_ε : ℝ → ℝ := fun s ↦ α s + ε * μ_neg s
    have hα_ε_int : IntervalIntegrable α_ε volume 0 t := hα.add (hμ_int.const_mul ε)
    have hφ_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt φ (φ' s) s := fun s hs ↦
      hasDerivAt_sqrt_qNormSq_add_sq_local hM (he s hs) hε
    have hφ_ineq : ∀ s ∈ Set.Icc 0 t, φ' s ≤ β s * φ s + α_ε s := fun s hs ↦ by
      have hε_le : ε ≤ φ s := by
        rw [← Real.sqrt_sq hε.le]
        exact Real.sqrt_le_sqrt (by linarith [Matrix.qNormSq_nonneg hM (e s)])
      have hφ_pos : 0 < φ s := lt_of_lt_of_le hε hε_le
      have hq_le : Matrix.qNorm M (e s) ≤ φ s := by
        rw [Matrix.qNorm_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hφ_sq : φ s ^ 2 = Matrix.qNormSq M (e s) + ε ^ 2 :=
        Real.sq_sqrt (add_nonneg (Matrix.qNormSq_nonneg hM (e s)) (sq_nonneg ε))
      have hμ_ge : -β s ≤ μ_neg s := le_max_left (-β s) 0
      have hμ_nn : 0 ≤ μ_neg s := le_max_right (-β s) 0
      have h1 : 0 ≤ α s * (φ s - Matrix.qNorm M (e s)) := mul_nonneg (hα_nn s hs) (by linarith)
      have h2a : 0 ≤ μ_neg s * (φ s - ε) := mul_nonneg hμ_nn (by linarith)
      have h2b : 0 ≤ (μ_neg s + β s) * ε := mul_nonneg (by linarith) hε.le
      have h2 : 0 ≤ (β s * ε + μ_neg s * φ s) * ε := mul_nonneg (by linarith) hε.le
      have hident : (β s * φ s + α_ε s) * φ s =
          β s * (φ s ^ 2 - ε ^ 2) + α s * Matrix.qNorm M (e s) +
            α s * (φ s - Matrix.qNorm M (e s)) + (β s * ε + μ_neg s * φ s) * ε := by
        dsimp only [α_ε]; ring
      rw [hφ_sq, add_sub_cancel_right] at hident
      exact (div_le_iff₀ hφ_pos).mpr (by linarith [hdiff s hs, h1, h2, hident])
    have hgron := gronwall_le_of_hasDerivAt_Icc_le ht hα_ε_int hβ hφ_deriv hφ_ineq
    have hφt_ge : Matrix.qNorm M (e t) ≤ φ t := by
      rw [Matrix.qNorm_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hφ0_le : φ 0 ≤ Matrix.qNorm M (e 0) + ε :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg (Matrix.qNorm_nonneg M _) hε.le, by
        rw [add_sq, Matrix.qNorm_sq hM]; nlinarith [Matrix.qNorm_nonneg M (e 0)]⟩
    have hint_split : (∫ s in (0 : ℝ)..t, α_ε s * E_int s) =
        (∫ s in (0 : ℝ)..t, α s * E_int s) + ε * ∫ s in (0 : ℝ)..t, μ_neg s * E_int s := by
      rw [show (fun s ↦ α_ε s * E_int s) =
          fun s ↦ α s * E_int s + ε * (μ_neg s * E_int s) by ext s; dsimp only [α_ε]; ring,
        integral_add hαE_int (hμE_int.const_mul ε), integral_const_mul]
    change φ t ≤ (∫ s in (0 : ℝ)..t, α_ε s * E_int s) + E_int 0 * φ 0 at hgron
    rw [hint_split] at hgron
    have hmul0 := mul_le_mul_of_nonneg_left hφ0_le (Real.exp_pos (∫ τ in (0 : ℝ)..t, β τ)).le
    linarith
  set C : ℝ := (∫ s in (0 : ℝ)..t, μ_neg s * E_int s) + E_int 0
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos
    (integral_nonneg ht fun s _ ↦ mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
    (Real.exp_pos _)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h := hreg (δ / C) (div_pos hδ hC_pos); rwa [div_mul_cancel₀ δ hC_pos.ne'] at h

end Gronwall

end Papers.arxiv_2506_10224
