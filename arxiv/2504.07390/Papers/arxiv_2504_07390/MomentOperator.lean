module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Operators, Approximate Unitary Designs, and Convolution Decay

This file formalizes the Preliminary section of Yada, Suzuki, Mitsuhashi, and Yoshioka,
*Non-Haar random circuits form unitary designs as fast as Haar random circuits*
(`arXiv:2504.07390`, `main.tex` lines 141–183):

* `opNormMat`: the `L^2` operator norm `\|A\|` on `Matrix n n ℂ`, defined via
  `Matrix.toEuclideanCLM` (definitionally equal to the `Matrix.Norms.L2Operator` norm).
* `momentKernel`: the `t`-th moment kernel `U^{\otimes t, t} = U^{\otimes t} \otimes U^{*\otimes t}`
  using `Matrix.piKronecker` from `PaperLib.InformationTheory.QuantumEntropy.Multipartite`.
* `haarProbUnitary` and `haarMomentOp`: the normalized Haar probability measure on `U(q)`
  (via `TauCeti.haarProb`) and its moment operator `M_{\mathrm{Haar}}^{(t)} = P^{(t)}`,
  proved to equal the orthogonal projection onto the invariant subspace
  `\mathrm{Inv}(\mathrm{U}(q)^{\otimes t, t})`.
* `momentOp`, `residualOp`, and `spectralGap`: the moment operator `M_\nu^{(t)}`, the
  orthogonal residual `R_\nu^{(t)} = M_\nu^{(t)} - P^{(t)}`, and the spectral gap
  `\Delta_\nu^{(t)} = 1 - \|M_\nu^{(t)} - P^{(t)}\|`.
* `IsApproxUnitaryDesign`: Definition 1 (`def:approx_design`, Eq. `eq:def_approx_design`).
* `momentOp_listMconv_sub_haar_norm_le`: Lemma 1 (`lem:basic_tool_design_formation`),
  proving `\|M_{\chi_L}^{(t)} - M_{\mathrm{Haar}}^{(t)}\|`
  `\le \exp(-\sum_{i=1}^L \Delta_{\nu_i}^{(t)})`.
-/

public section

open Matrix MeasureTheory
open scoped Kronecker MeasureTheory InnerProductSpace

namespace Papers.arxiv_2504_07390

section OperatorNormAPI

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The `L^2` operator norm `‖A‖` of a square complex matrix `A : Matrix n n ℂ`, defined via
the `⋆`-algebra equivalence `Matrix.toEuclideanCLM`. -/
noncomputable def opNormMat (A : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

lemma opNormMat_eq_l2OpNorm (A : Matrix n n ℂ) :
    open scoped Matrix.Norms.L2Operator in
    opNormMat A = ‖A‖ := by
  rfl

lemma opNormMat_eq_norm_toEuclideanCLM (A : Matrix n n ℂ) :
    opNormMat A = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  rfl

lemma opNormMat_nonneg (A : Matrix n n ℂ) : 0 ≤ opNormMat A :=
  norm_nonneg _

@[simp]
lemma opNormMat_zero : opNormMat (0 : Matrix n n ℂ) = 0 := by
  simp [opNormMat]

lemma opNormMat_eq_zero_iff (A : Matrix n n ℂ) : opNormMat A = 0 ↔ A = 0 := by
  rw [opNormMat, norm_eq_zero]
  exact map_eq_zero_iff (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective

lemma opNormMat_one_le : opNormMat (1 : Matrix n n ℂ) ≤ 1 := by
  rw [opNormMat, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma opNormMat_add_le (A B : Matrix n n ℂ) :
    opNormMat (A + B) ≤ opNormMat A + opNormMat B := by
  rw [opNormMat, map_add]
  exact norm_add_le _ _

lemma opNormMat_smul (c : ℂ) (A : Matrix n n ℂ) :
    opNormMat (c • A) = ‖c‖ * opNormMat A := by
  rw [opNormMat, map_smul, norm_smul, opNormMat]

lemma opNormMat_real_smul (r : ℝ) (A : Matrix n n ℂ) :
    opNormMat ((r : ℂ) • A) = |r| * opNormMat A := by
  rw [opNormMat_smul, Complex.norm_real, Real.norm_eq_abs]

lemma opNormMat_mul_le (A B : Matrix n n ℂ) :
    opNormMat (A * B) ≤ opNormMat A * opNormMat B := by
  rw [opNormMat, map_mul]
  exact norm_mul_le _ _

lemma opNormMat_conjTranspose (A : Matrix n n ℂ) :
    opNormMat Aᴴ = opNormMat A := by
  open scoped Matrix.Norms.L2Operator in
  simpa [opNormMat_eq_l2OpNorm] using Matrix.l2_opNorm_conjTranspose A

lemma opNormMat_conjTranspose_mul_self (A : Matrix n n ℂ) :
    opNormMat (Aᴴ * A) = opNormMat A ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  rw [opNormMat_eq_l2OpNorm, opNormMat_eq_l2OpNorm, sq]
  exact Matrix.l2_opNorm_conjTranspose_mul_self A

lemma opNormMat_mul_conjTranspose_self (A : Matrix n n ℂ) :
    opNormMat (A * Aᴴ) = opNormMat A ^ 2 := by
  have h := opNormMat_conjTranspose_mul_self Aᴴ
  simpa [Matrix.conjTranspose_conjTranspose, opNormMat_conjTranspose] using h

lemma opNormMat_starProjection_le_one {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    opNormMat P ≤ 1 := by
  have hsq : opNormMat P ^ 2 = opNormMat P := by
    rw [← opNormMat_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  nlinarith [opNormMat_nonneg P]

lemma opNormMat_le_of_nonneg_of_le {A B : Matrix n n ℂ}
    (hA : open scoped MatrixOrder in 0 ≤ A)
    (hAB : open scoped MatrixOrder in A ≤ B) :
    opNormMat A ≤ opNormMat B := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hAB hA

lemma opNormMat_unitary_le_one {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    opNormMat U ≤ 1 := by
  have hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : opNormMat U ^ 2 ≤ 1 := by
    rw [← opNormMat_conjTranspose_mul_self, hmul]
    exact opNormMat_one_le
  nlinarith [opNormMat_nonneg U]

lemma opNormMat_reindex (e : n ≃ m) (A : Matrix n n ℂ) :
    opNormMat (Matrix.reindex e e A) = opNormMat A := by
  let U : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ m :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hconj : Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e A) =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).comp
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, U,
      LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun j ↦ by simp)
  rw [opNormMat, opNormMat, hconj]
  have h1 : ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap)‖ =
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ :=
    U.toLinearIsometry.norm_toContinuousLinearMap_comp
  rw [h1]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ U.symm

lemma mul_conjTranspose_le_sq_smul_one {A : Matrix n n ℂ} {g : ℝ}
    (hg : 0 ≤ g) (hA : opNormMat A ≤ g) :
    open scoped MatrixOrder in
    A * Aᴴ ≤ ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder in
  have h1 : A * Aᴴ ≤ algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) :=
    CStarAlgebra.mul_star_le_algebraMap_norm_sq A
  refine le_trans h1 ?_
  rw [Matrix.le_iff]
  have hsub : ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      algebraMap ℝ (Matrix n n ℂ) (‖A‖ ^ 2) =
      ((g ^ 2 - ‖A‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, h]
  rw [hsub]
  have hsq : ‖A‖ ^ 2 ≤ g ^ 2 := by
    have hA' : ‖A‖ ≤ g := by rwa [← opNormMat_eq_l2OpNorm]
    nlinarith [norm_nonneg A]
  exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hsq)

lemma conjTranspose_mul_le_sq_smul_one {A : Matrix n n ℂ} {g : ℝ}
    (hg : 0 ≤ g) (hA : opNormMat A ≤ g) :
    open scoped MatrixOrder in
    Aᴴ * A ≤ ((g ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  have h := mul_conjTranspose_le_sq_smul_one (A := Aᴴ) hg (by rwa [opNormMat_conjTranspose])
  rwa [Matrix.conjTranspose_conjTranspose] at h

omit [DecidableEq n] in
lemma conjugate_le_of_le (A : Matrix n n ℂ) {B C : Matrix n n ℂ}
    (hBC : open scoped MatrixOrder in B ≤ C) :
    open scoped MatrixOrder in
    A * B * Aᴴ ≤ A * C * Aᴴ := by
  open scoped MatrixOrder ComplexOrder in
  rw [Matrix.le_iff] at hBC ⊢
  have hdiff : A * C * Aᴴ - A * B * Aᴴ = A * (C - B) * Aᴴ := by noncomm_ring
  rw [hdiff]
  exact hBC.mul_mul_conjTranspose_same A

omit [DecidableEq n] in
lemma conjTranspose_conjugate_le_of_le (A : Matrix n n ℂ) {B C : Matrix n n ℂ}
    (hBC : open scoped MatrixOrder in B ≤ C) :
    open scoped MatrixOrder in
    Aᴴ * B * A ≤ Aᴴ * C * A := by
  have h := conjugate_le_of_le Aᴴ hBC
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- Helper Loewner inequality: if `P` is a star projection and `P R = 0` with `‖R‖ ≤ g`, then
`R Rᴴ ≤ g^2 (1 - P)`. -/
lemma mul_conjTranspose_le_sq_one_sub_of_orth {P R : Matrix n n ℂ} {g : ℝ}
    (hP : IsStarProjection P) (hPR : P * R = 0) (hg : 0 ≤ g) (hR : opNormMat R ≤ g) :
    open scoped MatrixOrder in
    R * Rᴴ ≤ ((g ^ 2 : ℝ) : ℂ) • (1 - P) := by
  open scoped MatrixOrder in
  have hQ : (1 - P) * R = R := by rw [sub_mul, one_mul, hPR, sub_zero]
  have hQsa : (1 - P)ᴴ = 1 - P := hP.one_sub.isSelfAdjoint.star_eq
  have hQsq : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
  have hconj := conjugate_le_of_le (1 - P) (mul_conjTranspose_le_sq_smul_one hg hR)
  have hlhs : (1 - P) * (R * Rᴴ) * (1 - P)ᴴ = R * Rᴴ := by
    calc
      (1 - P) * (R * Rᴴ) * (1 - P)ᴴ = ((1 - P) * R) * ((1 - P) * R)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R * Rᴴ := by rw [hQ]
  have hrhs : (1 - P) * (((g ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)) * (1 - P)ᴴ =
      ((g ^ 2 : ℝ) : ℂ) • (1 - P) := by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, hQsa, hQsq]
  rwa [hlhs, hrhs] at hconj

end OperatorNormAPI

section TensorPowerAndKernel

lemma piKronecker_const_map_star {ι : Type*} (U : Matrix ι ι ℂ) (t : ℕ) :
    Matrix.piKronecker (fun _ : Fin t ↦ U.map star) =
      (Matrix.piKronecker (fun _ : Fin t ↦ U)).map star := by
  ext a b
  simp [Matrix.piKronecker_apply, map_prod]

lemma piKronecker_const_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    Matrix.piKronecker (fun _ : Fin t ↦ U) ∈ Matrix.unitaryGroup (Fin t → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.piKronecker_conjTranspose (fun _ : Fin t ↦ U), Matrix.piKronecker_mul]
  simp [hU]

@[fun_prop]
lemma continuous_piKronecker_const {ι : Type*} (t : ℕ) :
    Continuous (fun U : Matrix ι ι ℂ ↦ Matrix.piKronecker (fun _ : Fin t ↦ U)) := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [Matrix.piKronecker_apply]
  fun_prop

/-- The `t`-th moment kernel `U^{\otimes t, t} = U^{\otimes t} \otimes U^{*\otimes t}` acting on
`((Fin t → ι) × (Fin t → ι))`. -/
def momentKernel {ι : Type*} (U : Matrix ι ι ℂ) (t : ℕ) :
    Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
  Matrix.piKronecker (fun _ : Fin t ↦ U) ⊗ₖ
    (Matrix.piKronecker (fun _ : Fin t ↦ U)).map star

@[simp]
lemma momentKernel_apply {ι : Type*} (U : Matrix ι ι ℂ) (t : ℕ)
    (p q : (Fin t → ι) × (Fin t → ι)) :
    momentKernel U t p q =
      (∏ k : Fin t, U (p.1 k) (q.1 k)) * star (∏ k : Fin t, U (p.2 k) (q.2 k)) := by
  simp [momentKernel, Matrix.piKronecker_apply]

lemma momentKernel_one {ι : Type*} [DecidableEq ι] (t : ℕ) :
    momentKernel (1 : Matrix ι ι ℂ) t = 1 := by
  ext p q
  simp only [momentKernel_apply]
  by_cases h : p = q
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 ↦ h (Prod.ext h1 h2)
      have hne : ∃ k : Fin t, p.2 k ≠ q.2 k := by
        by_contra hall
        push Not at hall
        exact h2 (funext hall)
      obtain ⟨k, hk⟩ := hne
      have hz : ∏ j : Fin t, (1 : Matrix ι ι ℂ) (p.2 j) (q.2 j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
      simp [hz]
    · have hne : ∃ k : Fin t, p.1 k ≠ q.1 k := by
        by_contra hall
        push Not at hall
        exact h1 (funext hall)
      obtain ⟨k, hk⟩ := hne
      have hz : ∏ j : Fin t, (1 : Matrix ι ι ℂ) (p.1 j) (q.1 j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
      simp [hz]

lemma momentKernel_mul {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ) (t : ℕ) :
    momentKernel (U * V) t = momentKernel U t * momentKernel V t := by
  have hmul_star : (U * V).map star = U.map star * V.map star := by
    ext i j
    simp [Matrix.mul_apply]
  have hmap : (Matrix.piKronecker (fun _ : Fin t ↦ U * V)).map star =
      (Matrix.piKronecker (fun _ : Fin t ↦ U)).map star *
        (Matrix.piKronecker (fun _ : Fin t ↦ V)).map star := by
    rw [← piKronecker_const_map_star, ← piKronecker_const_map_star,
      ← piKronecker_const_map_star, hmul_star,
      ← Matrix.piKronecker_mul (fun _ : Fin t ↦ U.map star) (fun _ : Fin t ↦ V.map star)]
  change Matrix.piKronecker (fun _ : Fin t ↦ U * V) ⊗ₖ
      (Matrix.piKronecker (fun _ : Fin t ↦ U * V)).map star =
    (Matrix.piKronecker (fun _ : Fin t ↦ U) ⊗ₖ
      (Matrix.piKronecker (fun _ : Fin t ↦ U)).map star) *
    (Matrix.piKronecker (fun _ : Fin t ↦ V) ⊗ₖ
      (Matrix.piKronecker (fun _ : Fin t ↦ V)).map star)
  rw [hmap, ← Matrix.piKronecker_mul (fun _ : Fin t ↦ U) (fun _ : Fin t ↦ V),
    Matrix.mul_kronecker_mul]

lemma momentKernel_conjTranspose {ι : Type*} (U : Matrix ι ι ℂ) (t : ℕ) :
    momentKernel Uᴴ t = (momentKernel U t)ᴴ := by
  ext p q
  simp only [momentKernel_apply, Matrix.conjTranspose_apply, star_mul', star_star, star_prod]

lemma momentKernel_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    momentKernel U t ∈ Matrix.unitaryGroup ((Fin t → ι) × (Fin t → ι)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← momentKernel_conjTranspose, ← momentKernel_mul, hU, momentKernel_one]

lemma opNormMat_momentKernel_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    opNormMat (momentKernel U t) ≤ 1 :=
  opNormMat_unitary_le_one (momentKernel_mem_unitaryGroup hU t)

@[fun_prop]
lemma continuous_momentKernel {ι : Type*} (t : ℕ) :
    Continuous (fun U : Matrix ι ι ℂ ↦ momentKernel U t) := by
  refine continuous_matrix fun p q ↦ ?_
  simp only [momentKernel_apply]
  fun_prop

@[fun_prop]
lemma continuous_momentKernel_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ momentKernel (U : Matrix ι ι ℂ) t) :=
  (continuous_momentKernel t).comp continuous_subtype_val

@[fun_prop]
lemma measurable_momentKernel_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Measurable (fun U : Matrix.unitaryGroup ι ℂ ↦ momentKernel (U : Matrix ι ι ℂ) t) :=
  (continuous_momentKernel_unitary t).measurable

end TensorPowerAndKernel

section MomentOperatorAndHaar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma secondCountable_matrix (m n : Type*) [Finite m] [Finite n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

private lemma borelSpace_unitaryGroup_prod :
    BorelSpace (Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ) := by
  have : SecondCountableTopology (Matrix ι ι ℂ) := secondCountable_matrix ι ι
  have : SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  exact Prod.borelSpace

private lemma measurableMul₂_unitaryGroup :
    MeasurableMul₂ (Matrix.unitaryGroup ι ℂ) := by
  have : BorelSpace (Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ) :=
    borelSpace_unitaryGroup_prod
  exact ⟨continuous_mul.measurable⟩

end MomentOperatorAndHaar

/-- The normalized Haar probability measure on the unitary group `U(q) = Matrix.unitaryGroup ι ℂ`,
reusing `TauCeti.haarProb`. -/
noncomputable def haarProbUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Matrix.unitaryGroup ι ℂ) :=
  TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)

section MomentOperatorHaarProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma haarProbUnitary_isProbabilityMeasure :
    IsProbabilityMeasure (haarProbUnitary ι) := by
  dsimp [haarProbUnitary]
  infer_instance

lemma haarProbUnitary_isHaarMeasure :
    (haarProbUnitary ι).IsHaarMeasure := by
  dsimp [haarProbUnitary]
  infer_instance

lemma haarProbUnitary_isMulRightInvariant :
    (haarProbUnitary ι).IsMulRightInvariant := by
  dsimp [haarProbUnitary]
  infer_instance

lemma haarProbUnitary_isInvInvariant :
    (haarProbUnitary ι).IsInvInvariant := by
  dsimp [haarProbUnitary]
  infer_instance

/-- The `t`-th moment operator `M_\nu^{(t)} = \mathbb{E}_{U \sim \nu}[U^{\otimes t, t}]` of a
measure `\nu` on `Matrix.unitaryGroup ι ℂ`, defined entrywise via Bochner integration. -/
noncomputable def momentOp (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
  Matrix.of fun p q ↦ ∫ U, momentKernel (U : Matrix ι ι ℂ) t p q ∂ν

@[simp]
lemma momentOp_apply (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ)
    (p q : (Fin t → ι) × (Fin t → ι)) :
    momentOp ν t p q = ∫ U, momentKernel (U : Matrix ι ι ℂ) t p q ∂ν := by
  rfl

lemma integrable_momentKernel_apply (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsFiniteMeasure ν] (t : ℕ) (p q : (Fin t → ι) × (Fin t → ι)) :
    Integrable (fun U : Matrix.unitaryGroup ι ℂ ↦ momentKernel (U : Matrix ι ι ℂ) t p q) ν :=
  (((continuous_apply q).comp (continuous_apply p)).comp
    (continuous_momentKernel_unitary t)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma momentOp_dirac (U : Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    momentOp (Measure.dirac U) t = momentKernel (U : Matrix ι ι ℂ) t := by
  ext p q
  simp only [momentOp_apply]
  exact integral_dirac' _ U ((((continuous_apply q).comp (continuous_apply p)).comp
    (continuous_momentKernel_unitary t)).stronglyMeasurable)

lemma momentOp_dirac_one (t : ℕ) :
    momentOp (Measure.dirac (1 : Matrix.unitaryGroup ι ℂ)) t = 1 := by
  rw [momentOp_dirac]
  exact momentKernel_one t

lemma momentOp_add (ν₁ ν₂ : Measure (Matrix.unitaryGroup ι ℂ))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (t : ℕ) :
    momentOp (ν₁ + ν₂) t = momentOp ν₁ t + momentOp ν₂ t := by
  ext p q
  simp only [momentOp_apply, Matrix.add_apply]
  exact integral_add_measure (integrable_momentKernel_apply ν₁ t p q)
    (integrable_momentKernel_apply ν₂ t p q)

lemma momentOp_smul (c : ENNReal) (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    momentOp (c • ν) t = (c.toReal : ℂ) • momentOp ν t := by
  ext p q
  simp only [momentOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_smul_measure]
  simp [Complex.real_smul]

lemma momentOp_finset_sum {α : Type*} (s : Finset α)
    (ν : α → Measure (Matrix.unitaryGroup ι ℂ)) (hfin : ∀ a ∈ s, IsFiniteMeasure (ν a)) (t : ℕ) :
    momentOp (∑ a ∈ s, ν a) t = ∑ a ∈ s, momentOp (ν a) t := by
  ext p q
  simp only [momentOp_apply, Matrix.sum_apply]
  exact MeasureTheory.integral_finsetSum_measure fun a ha ↦ by
    have : IsFiniteMeasure (ν a) := hfin a ha
    exact integrable_momentKernel_apply (ν a) t p q

/-- Convolution of unitary ensembles corresponds to multiplication of moment operators:
`M_{\nu_2 * \nu_1}^{(t)} = M_{\nu_2}^{(t)} M_{\nu_1}^{(t)}`. -/
lemma momentOp_mconv (ν₂ ν₁ : Measure (Matrix.unitaryGroup ι ℂ))
    [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₁] (t : ℕ) :
    momentOp (ν₂ ∗ₘ ν₁) t = momentOp ν₂ t * momentOp ν₁ t := by
  have : BorelSpace (Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ) :=
    borelSpace_unitaryGroup_prod
  ext p q
  simp only [momentOp_apply, Matrix.mul_apply]
  have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
      momentKernel (U : Matrix ι ι ℂ) t p q) :=
    ((continuous_apply q).comp (continuous_apply p)).comp (continuous_momentKernel_unitary t)
  rw [Measure.mconv, integral_map continuous_mul.aemeasurable hcont.aestronglyMeasurable]
  have hmul : ∀ z : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
      momentKernel ((z.1 * z.2 : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) t p q =
        ∑ r, momentKernel (z.1 : Matrix ι ι ℂ) t p r *
          momentKernel (z.2 : Matrix ι ι ℂ) t r q := by
    intro z
    change momentKernel ((z.1 : Matrix ι ι ℂ) * (z.2 : Matrix ι ι ℂ)) t p q = _
    rw [momentKernel_mul, Matrix.mul_apply]
  simp_rw [hmul]
  have hint_prod : ∀ r, Integrable
      (fun z : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ ↦
        momentKernel (z.1 : Matrix ι ι ℂ) t p r * momentKernel (z.2 : Matrix ι ι ℂ) t r q)
      (ν₂.prod ν₁) := fun r ↦
    (integrable_momentKernel_apply ν₂ t p r).mul_prod (integrable_momentKernel_apply ν₁ t r q)
  rw [MeasureTheory.integral_finsetSum _ fun r _ ↦ hint_prod r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact integral_prod_mul (fun U : Matrix.unitaryGroup ι ℂ ↦ momentKernel (U : Matrix ι ι ℂ) t p r)
    (fun U : Matrix.unitaryGroup ι ℂ ↦ momentKernel (U : Matrix ι ι ℂ) t r q)

lemma momentOp_map_inv (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    momentOp (ν.map Inv.inv) t = (momentOp ν t)ᴴ := by
  ext p q
  simp only [momentOp_apply, Matrix.conjTranspose_apply]
  have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦
      momentKernel (U : Matrix ι ι ℂ) t p q) :=
    ((continuous_apply q).comp (continuous_apply p)).comp (continuous_momentKernel_unitary t)
  rw [integral_map continuous_inv.aemeasurable hcont.aestronglyMeasurable]
  have hinv : ∀ U : Matrix.unitaryGroup ι ℂ,
      momentKernel ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) t p q =
        star (momentKernel (U : Matrix ι ι ℂ) t q p) := by
    intro U
    have hcoe : ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (U : Matrix ι ι ℂ)ᴴ := rfl
    rw [hcoe, momentKernel_conjTranspose, Matrix.conjTranspose_apply]
  simp_rw [hinv]
  exact integral_conj

lemma toEuclideanCLM_momentOp_apply (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsFiniteMeasure ν] (t : ℕ)
    (v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v =
      ∫ U, Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v ∂ν := by
  have hint : Integrable
      (fun U : Matrix.unitaryGroup ι ℂ ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v) ν :=
    ((Matrix.continuous_uncurry_toEuclideanCLM (𝕜 := ℂ)).comp
      ((continuous_momentKernel_unitary t).prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext p
  let ev : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)) →L[ℝ] ℂ :=
    { toFun := fun x ↦ x.ofLp p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (PiLp.continuous_apply 2 (fun _ ↦ ℂ) p) }
  have hev := ev.integral_comp_comm hint
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v).ofLp p =
    ev (∫ U, Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v ∂ν)
  rw [← hev]
  simp only [ev, ContinuousLinearMap.coe_mk', Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, momentOp_apply]
  have hsum : ∑ q, (∫ U, momentKernel (U : Matrix ι ι ℂ) t p q ∂ν) * v.ofLp q =
      ∑ q, ∫ U, momentKernel (U : Matrix ι ι ℂ) t p q * v.ofLp q ∂ν := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (integral_mul_const _ _).symm
  rw [hsum, ← MeasureTheory.integral_finsetSum _ fun q _ ↦
    (integrable_momentKernel_apply ν t p q).mul_const _]
  rfl

lemma opNormMat_momentOp_le_one (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    opNormMat (momentOp ν t) ≤ 1 := by
  rw [opNormMat]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [toEuclideanCLM_momentOp_apply ν t v, one_mul]
  calc
    ‖∫ U, Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v ∂ν‖
      ≤ ∫ U, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Matrix.unitaryGroup ι ℂ, ‖v‖ ∂ν := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) (ae_of_all _ fun U ↦ ?_)
        calc
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v‖
            ≤ opNormMat (momentKernel (U : Matrix ι ι ℂ) t) * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ v
          _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
              (opNormMat_momentKernel_le_one U.2 t) (norm_nonneg v)
          _ = ‖v‖ := one_mul _
    _ = ‖v‖ := by simp

lemma momentOp_mul_conjTranspose_le_one (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    open scoped MatrixOrder in
    momentOp ν t * (momentOp ν t)ᴴ ≤ 1 := by
  simpa using mul_conjTranspose_le_sq_smul_one zero_le_one (opNormMat_momentOp_le_one ν t)

end MomentOperatorHaarProps

/-- The `t`-th moment operator of the Haar probability measure on `U(q)`, denoted
`M_{\mathrm{Haar}}^{(t)} = P^{(t)}`. -/
noncomputable def haarMomentOp (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
  momentOp (haarProbUnitary ι) t

lemma haarMomentOp_eq_momentOp (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    haarMomentOp ι t = momentOp (haarProbUnitary ι) t := by
  rfl

section HaarProjectorProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma momentKernel_mul_haarMomentOp (U : Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    momentKernel (U : Matrix ι ι ℂ) t * haarMomentOp ι t = haarMomentOp ι t := by
  have : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  have : (haarProbUnitary ι).IsHaarMeasure := haarProbUnitary_isHaarMeasure
  have : MeasurableMul₂ (Matrix.unitaryGroup ι ℂ) := measurableMul₂_unitaryGroup
  rw [haarMomentOp, ← momentOp_dirac U t, ← momentOp_mconv, Measure.dirac_mconv]
  congr 1
  exact Measure.IsMulLeftInvariant.map_mul_left_eq_self U

lemma haarMomentOp_mul_momentKernel (U : Matrix.unitaryGroup ι ℂ) (t : ℕ) :
    haarMomentOp ι t * momentKernel (U : Matrix ι ι ℂ) t = haarMomentOp ι t := by
  have : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  have : (haarProbUnitary ι).IsMulRightInvariant := haarProbUnitary_isMulRightInvariant
  have : MeasurableMul₂ (Matrix.unitaryGroup ι ℂ) := measurableMul₂_unitaryGroup
  rw [haarMomentOp, ← momentOp_dirac U t, ← momentOp_mconv, Measure.mconv_dirac]
  congr 1
  exact MeasureTheory.map_mul_right_eq_self (haarProbUnitary ι) U

lemma haarMomentOp_conjTranspose (t : ℕ) :
    (haarMomentOp ι t)ᴴ = haarMomentOp ι t := by
  have : (haarProbUnitary ι).IsInvInvariant := haarProbUnitary_isInvInvariant
  rw [haarMomentOp, ← momentOp_map_inv]
  congr 1
  exact Measure.inv_eq_self (haarProbUnitary ι)

lemma haarMomentOp_isHermitian (t : ℕ) :
    (haarMomentOp ι t).IsHermitian :=
  haarMomentOp_conjTranspose t

lemma momentOp_mul_haarMomentOp (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    momentOp ν t * haarMomentOp ι t = haarMomentOp ι t := by
  ext p q
  simp only [Matrix.mul_apply, momentOp_apply]
  have h1 : ∑ r, (∫ U, momentKernel (U : Matrix ι ι ℂ) t p r ∂ν) * haarMomentOp ι t r q =
      ∑ r, ∫ U, momentKernel (U : Matrix ι ι ℂ) t p r * haarMomentOp ι t r q ∂ν :=
    Finset.sum_congr rfl fun r _ ↦ (integral_mul_const _ _).symm
  rw [h1, ← MeasureTheory.integral_finsetSum _ fun r _ ↦
    (integrable_momentKernel_apply ν t p r).mul_const _]
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      ∑ r, momentKernel (U : Matrix ι ι ℂ) t p r * haarMomentOp ι t r q =
        haarMomentOp ι t p q := fun U ↦ by
    simpa [Matrix.mul_apply] using congrFun (congrFun (momentKernel_mul_haarMomentOp U t) p) q
  simp_rw [hpt]
  simp [haarMomentOp]

lemma haarMomentOp_mul_momentOp (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    haarMomentOp ι t * momentOp ν t = haarMomentOp ι t := by
  ext p q
  simp only [Matrix.mul_apply, momentOp_apply]
  have h1 : ∑ r, haarMomentOp ι t p r * (∫ U, momentKernel (U : Matrix ι ι ℂ) t r q ∂ν) =
      ∑ r, ∫ U, haarMomentOp ι t p r * momentKernel (U : Matrix ι ι ℂ) t r q ∂ν :=
    Finset.sum_congr rfl fun r _ ↦ (integral_const_mul _ _).symm
  rw [h1, ← MeasureTheory.integral_finsetSum _ fun r _ ↦
    (integrable_momentKernel_apply ν t r q).const_mul _]
  have hpt : ∀ U : Matrix.unitaryGroup ι ℂ,
      ∑ r, haarMomentOp ι t p r * momentKernel (U : Matrix ι ι ℂ) t r q =
        haarMomentOp ι t p q := fun U ↦ by
    simpa [Matrix.mul_apply] using congrFun (congrFun (haarMomentOp_mul_momentKernel U t) p) q
  simp_rw [hpt]
  simp [haarMomentOp]

lemma haarMomentOp_mul_self (t : ℕ) :
    haarMomentOp ι t * haarMomentOp ι t = haarMomentOp ι t := by
  have : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
  exact momentOp_mul_haarMomentOp (haarProbUnitary ι) t

lemma haarMomentOp_isStarProjection (t : ℕ) :
    IsStarProjection (haarMomentOp ι t) :=
  ⟨haarMomentOp_mul_self t, haarMomentOp_conjTranspose t⟩

end HaarProjectorProps

/-- The invariant subspace `\mathrm{Inv}(\mathrm{U}(q)^{\otimes t, t})` inside the Euclidean space
on `(Fin t → ι) × (Fin t → ι)`. -/
def momentInvariantSubspace (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) where
  carrier := {v | ∀ U : Matrix.unitaryGroup ι ℂ,
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v}
  zero_mem' := fun U ↦ by simp
  add_mem' := fun {x y} hx hy U ↦ by simp [hx U, hy U]
  smul_mem' := fun c {x} hx U ↦ by simp [hx U]

lemma mem_momentInvariantSubspace_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))} :
    v ∈ momentInvariantSubspace ι t ↔
      ∀ U : Matrix.unitaryGroup ι ℂ,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v :=
  Iff.rfl

section ResidualAndGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Haar moment operator `M_{\mathrm{Haar}}^{(t)} = P^{(t)}` equals the orthogonal projection
onto the invariant subspace `\mathrm{Inv}(\mathrm{U}(q)^{\otimes t, t})` (`main.tex` L146). -/
theorem haarMomentOp_eq_starProjection_invariants (t : ℕ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) =
      (momentInvariantSubspace ι t).starProjection := by
  have : (momentInvariantSubspace ι t).HasOrthogonalProjection := inferInstance
  refine ContinuousLinearMap.ext fun v ↦ ?_
  set P := Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t)
  have hmem : P v ∈ momentInvariantSubspace ι t := by
    intro U
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) * P = P := by
      dsimp [P]
      rw [← map_mul, momentKernel_mul_haarMomentOp]
    exact congrArg (fun f ↦ f v) hmul
  have horth : v - P v ∈ (momentInvariantSubspace ι t)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hPw : P w = w := by
      have : IsProbabilityMeasure (haarProbUnitary ι) := haarProbUnitary_isProbabilityMeasure
      have hw' : ∀ U : Matrix.unitaryGroup ι ℂ,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) w = w := hw
      dsimp [P, haarMomentOp]
      rw [toEuclideanCLM_momentOp_apply (haarProbUnitary ι) t w]
      simp_rw [hw']
      rw [integral_const, probReal_univ, one_smul]
    have hself : P.adjoint = P := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t)) = P
      rw [← map_star]
      exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (haarMomentOp_conjTranspose t)
    calc
      ⟪w, v - P v⟫_ℂ = ⟪w, v⟫_ℂ - ⟪w, P v⟫_ℂ := inner_sub_right _ _ _
      _ = ⟪w, v⟫_ℂ - ⟪P.adjoint w, v⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪w, v⟫_ℂ - ⟪w, v⟫_ℂ := by rw [hself, hPw]
      _ = 0 := sub_self _
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

/-- The residual operator `R_\nu^{(t)} = M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}`. -/
noncomputable def residualOp (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
  momentOp ν t - haarMomentOp ι t

lemma momentOp_eq_haar_add_residual (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    momentOp ν t = haarMomentOp ι t + residualOp ν t := by
  simp [residualOp]

lemma haarMomentOp_mul_residualOp (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    haarMomentOp ι t * residualOp ν t = 0 := by
  rw [residualOp, mul_sub, haarMomentOp_mul_momentOp, haarMomentOp_mul_self, sub_self]

lemma residualOp_mul_haarMomentOp (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    residualOp ν t * haarMomentOp ι t = 0 := by
  rw [residualOp, sub_mul, momentOp_mul_haarMomentOp, haarMomentOp_mul_self, sub_self]

lemma haarMomentOp_mul_residualOp_conjTranspose (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    haarMomentOp ι t * (residualOp ν t)ᴴ = 0 := by
  have h := congrArg Matrix.conjTranspose (residualOp_mul_haarMomentOp ν t)
  simpa [Matrix.conjTranspose_mul, haarMomentOp_conjTranspose] using h

lemma residualOp_conjTranspose_mul_haarMomentOp (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    (residualOp ν t)ᴴ * haarMomentOp ι t = 0 := by
  have h := congrArg Matrix.conjTranspose (haarMomentOp_mul_residualOp ν t)
  simpa [Matrix.conjTranspose_mul, haarMomentOp_conjTranspose] using h

lemma momentOp_mul_conjTranspose_eq_haar_add_residual (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    momentOp ν t * (momentOp ν t)ᴴ =
      haarMomentOp ι t + residualOp ν t * (residualOp ν t)ᴴ := by
  conv_lhs => rw [momentOp_eq_haar_add_residual ν t]
  rw [Matrix.conjTranspose_add, haarMomentOp_conjTranspose, add_mul, mul_add, mul_add,
    haarMomentOp_mul_self, haarMomentOp_mul_residualOp_conjTranspose,
    residualOp_mul_haarMomentOp]
  simp

lemma conjTranspose_mul_momentOp_eq_haar_add_residual (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    (momentOp ν t)ᴴ * momentOp ν t =
      haarMomentOp ι t + (residualOp ν t)ᴴ * residualOp ν t := by
  conv_lhs => rw [momentOp_eq_haar_add_residual ν t]
  rw [Matrix.conjTranspose_add, haarMomentOp_conjTranspose, add_mul, mul_add, mul_add,
    haarMomentOp_mul_self, haarMomentOp_mul_residualOp,
    residualOp_conjTranspose_mul_haarMomentOp]
  simp

lemma residualOp_eq (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    residualOp ν t = momentOp ν t - haarMomentOp ι t := by
  rfl

lemma residualOp_mul_conjTranspose_eq (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    residualOp ν t * (residualOp ν t)ᴴ =
      momentOp ν t * (momentOp ν t)ᴴ - haarMomentOp ι t := by
  rw [momentOp_mul_conjTranspose_eq_haar_add_residual ν t]
  abel

lemma residualOp_mconv (ν₂ ν₁ : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₁] (t : ℕ) :
    residualOp (ν₂ ∗ₘ ν₁) t = residualOp ν₂ t * residualOp ν₁ t := by
  rw [residualOp, momentOp_mconv, momentOp_eq_haar_add_residual ν₂ t,
    momentOp_eq_haar_add_residual ν₁ t, add_mul, mul_add, mul_add, haarMomentOp_mul_self,
    haarMomentOp_mul_residualOp, residualOp_mul_haarMomentOp]
  simp

lemma opNormMat_one_sub_haarMomentOp_le_one (t : ℕ) :
    opNormMat (1 - haarMomentOp ι t) ≤ 1 :=
  opNormMat_starProjection_le_one (haarMomentOp_isStarProjection t).one_sub

lemma opNormMat_residualOp_le_one (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    opNormMat (residualOp ν t) ≤ 1 := by
  have hfact : residualOp ν t = (1 - haarMomentOp ι t) * momentOp ν t := by
    rw [sub_mul, one_mul, haarMomentOp_mul_momentOp, residualOp]
  rw [hfact]
  calc
    opNormMat ((1 - haarMomentOp ι t) * momentOp ν t)
      ≤ opNormMat (1 - haarMomentOp ι t) * opNormMat (momentOp ν t) := opNormMat_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (opNormMat_one_sub_haarMomentOp_le_one t)
        (opNormMat_momentOp_le_one ν t) (opNormMat_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The `t`-th spectral gap `\Delta_\nu^{(t)} = 1 - \|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|`
(`main.tex` L165). -/
noncomputable def spectralGap (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) : ℝ :=
  1 - opNormMat (residualOp ν t)

lemma spectralGap_eq (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    spectralGap ν t = 1 - opNormMat (residualOp ν t) := by
  rfl

lemma one_sub_spectralGap (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    1 - spectralGap ν t = opNormMat (residualOp ν t) := by
  simp [spectralGap]

lemma spectralGap_nonneg (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) :
    0 ≤ spectralGap ν t := by
  rw [spectralGap, sub_nonneg]
  exact opNormMat_residualOp_le_one ν t

lemma spectralGap_le_one (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) :
    spectralGap ν t ≤ 1 := by
  rw [spectralGap]
  linarith [opNormMat_nonneg (residualOp ν t)]

lemma spectralGap_haar (t : ℕ) :
    spectralGap (haarProbUnitary ι) t = 1 := by
  simp [spectralGap, residualOp, haarMomentOp]

lemma residualOp_mul_conjTranspose_le (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (hgap : 1 - spectralGap ν t ≤ g) :
    open scoped MatrixOrder in
    residualOp ν t * (residualOp ν t)ᴴ ≤ ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp ι t) :=
  mul_conjTranspose_le_sq_one_sub_of_orth (haarMomentOp_isStarProjection t)
    (haarMomentOp_mul_residualOp ν t) hg (by rwa [← one_sub_spectralGap ν t])

lemma conjTranspose_mul_residualOp_le (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (hgap : 1 - spectralGap ν t ≤ g) :
    open scoped MatrixOrder in
    (residualOp ν t)ᴴ * residualOp ν t ≤ ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp ι t) := by
  have hnorm : opNormMat (residualOp ν t)ᴴ ≤ g := by
    rw [opNormMat_conjTranspose, ← one_sub_spectralGap ν t]
    exact hgap
  simpa [Matrix.conjTranspose_conjTranspose] using
    mul_conjTranspose_le_sq_one_sub_of_orth (haarMomentOp_isStarProjection t)
      (haarMomentOp_mul_residualOp_conjTranspose ν t) hg hnorm

lemma momentOp_mul_conjTranspose_le_haar_add (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (hgap : 1 - spectralGap ν t ≤ g) :
    open scoped MatrixOrder in
    momentOp ν t * (momentOp ν t)ᴴ ≤
      haarMomentOp ι t + ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp ι t) := by
  open scoped MatrixOrder in
  rw [momentOp_mul_conjTranspose_eq_haar_add_residual ν t]
  exact add_le_add le_rfl (residualOp_mul_conjTranspose_le ν t hg hgap)

lemma conjTranspose_mul_momentOp_le_haar_add (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (t : ℕ) {g : ℝ} (hg : 0 ≤ g)
    (hgap : 1 - spectralGap ν t ≤ g) :
    open scoped MatrixOrder in
    (momentOp ν t)ᴴ * momentOp ν t ≤
      haarMomentOp ι t + ((g ^ 2 : ℝ) : ℂ) • (1 - haarMomentOp ι t) := by
  open scoped MatrixOrder in
  rw [conjTranspose_mul_momentOp_eq_haar_add_residual ν t]
  exact add_le_add le_rfl (conjTranspose_mul_residualOp_le ν t hg hgap)

end ResidualAndGap

section DesignAndLemmaOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Definition 1** (`def:approx_design`, Eq. `eq:def_approx_design` in `main.tex` L151–158):
For `\varepsilon \ge 0` and `t \in \mathbb{N}`, a probability distribution `\nu` on `U(q)` is an
`\varepsilon`-approximate unitary `t`-design if and only if
`\|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\| \le \varepsilon / q^{2t}`. -/
def IsApproxUnitaryDesign (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ opNormMat (momentOp ν t - haarMomentOp ι t) ≤
    ε / (Fintype.card ι : ℝ) ^ (2 * t)

lemma isApproxUnitaryDesign_iff (ν : Measure (Matrix.unitaryGroup ι ℂ)) (t : ℕ) (ε : ℝ) :
    IsApproxUnitaryDesign ν t ε ↔
      0 ≤ ε ∧ opNormMat (residualOp ν t) ≤ ε / (Fintype.card ι : ℝ) ^ (2 * t) := by
  rfl

/-- Iterated multiplicative convolution `\nu_L * \cdots * \nu_1` of a list of measures on a monoid.
For an empty list this is `Measure.dirac 1`, and for `ν :: νs` it is `ν ∗ₘ listMconv νs`. -/
noncomputable def listMconv {M : Type*} [Monoid M] [MeasurableSpace M] :
    List (Measure M) → Measure M
  | [] => Measure.dirac 1
  | ν :: νs => ν ∗ₘ listMconv νs

lemma listMconv_nil {M : Type*} [Monoid M] [MeasurableSpace M] :
    listMconv ([] : List (Measure M)) = Measure.dirac 1 := by
  rfl

lemma listMconv_cons {M : Type*} [Monoid M] [MeasurableSpace M]
    (ν : Measure M) (νs : List (Measure M)) :
    listMconv (ν :: νs) = ν ∗ₘ listMconv νs := by
  rfl

lemma isProbabilityMeasure_listMconv {M : Type*} [Monoid M] [MeasurableSpace M]
    {νs : List (Measure M)} (hprob : ∀ ν ∈ νs, IsProbabilityMeasure ν) :
    IsProbabilityMeasure (listMconv νs) := by
  induction νs with
  | nil =>
    rw [listMconv_nil]
    infer_instance
  | cons ν νs ih =>
    rw [listMconv_cons]
    have : IsProbabilityMeasure ν := hprob ν List.mem_cons_self
    have : IsProbabilityMeasure (listMconv νs) :=
      ih fun μ hμ ↦ hprob μ (List.mem_cons_of_mem _ hμ)
    infer_instance

/-- The `L`-fold convolution power `\nu^{*L}` of a unitary ensemble `\nu`. -/
noncomputable def powMconv {M : Type*} [Monoid M] [MeasurableSpace M]
    (ν : Measure M) : ℕ → Measure M
  | 0 => Measure.dirac 1
  | L + 1 => ν ∗ₘ powMconv ν L

lemma powMconv_zero {M : Type*} [Monoid M] [MeasurableSpace M] (ν : Measure M) :
    powMconv ν 0 = Measure.dirac 1 := by
  rfl

lemma powMconv_succ {M : Type*} [Monoid M] [MeasurableSpace M] (ν : Measure M) (L : ℕ) :
    powMconv ν (L + 1) = ν ∗ₘ powMconv ν L := by
  rfl

lemma powMconv_eq_listMconv_replicate {M : Type*} [Monoid M] [MeasurableSpace M]
    (ν : Measure M) (L : ℕ) :
    powMconv ν L = listMconv (List.replicate L ν) := by
  induction L with
  | zero => rfl
  | succ L ih => simp [powMconv_succ, List.replicate_succ, listMconv_cons, ih]

lemma isProbabilityMeasure_powMconv {M : Type*} [Monoid M] [MeasurableSpace M]
    (ν : Measure M) [IsProbabilityMeasure ν] (L : ℕ) :
    IsProbabilityMeasure (powMconv ν L) := by
  rw [powMconv_eq_listMconv_replicate]
  exact isProbabilityMeasure_listMconv fun μ hμ ↦ by
    rw [List.eq_of_mem_replicate hμ]
    infer_instance

lemma opNormMat_residualOp_listMconv_le_prod
    (νs : List (Measure (Matrix.unitaryGroup ι ℂ)))
    (hprob : ∀ ν ∈ νs, IsProbabilityMeasure ν) (t : ℕ) :
    opNormMat (residualOp (listMconv νs) t) ≤
      (νs.map fun ν ↦ 1 - spectralGap ν t).prod := by
  induction νs with
  | nil =>
    simp only [listMconv_nil, List.map_nil, List.prod_nil, residualOp, momentOp_dirac_one]
    exact opNormMat_one_sub_haarMomentOp_le_one t
  | cons ν νs ih =>
    have : IsProbabilityMeasure ν := hprob ν List.mem_cons_self
    have : IsProbabilityMeasure (listMconv νs) :=
      isProbabilityMeasure_listMconv fun μ hμ ↦ hprob μ (List.mem_cons_of_mem _ hμ)
    rw [listMconv_cons, residualOp_mconv, List.map_cons, List.prod_cons]
    calc
      opNormMat (residualOp ν t * residualOp (listMconv νs) t)
        ≤ opNormMat (residualOp ν t) * opNormMat (residualOp (listMconv νs) t) :=
          opNormMat_mul_le _ _
      _ ≤ (1 - spectralGap ν t) * (νs.map fun μ ↦ 1 - spectralGap μ t).prod := by
          rw [one_sub_spectralGap ν t]
          exact mul_le_mul_of_nonneg_left
            (ih fun μ hμ ↦ hprob μ (List.mem_cons_of_mem _ hμ)) (opNormMat_nonneg _)

/-- **Lemma 1** (`lem:basic_tool_design_formation` in `main.tex` L167–172):
The moment operator of the `L`-fold convolution `\chi_L = \nu_L * \cdots * \nu_1` satisfies
`\|M_{\chi_L}^{(t)} - M_{\mathrm{Haar}}^{(t)}\| \le \exp(-\sum_{i=1}^L \Delta_{\nu_i}^{(t)})`. -/
theorem momentOp_listMconv_sub_haar_norm_le {L : ℕ}
    (νs : Fin L → Measure (Matrix.unitaryGroup ι ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (νs i)) (t : ℕ) :
    opNormMat (momentOp (listMconv (List.ofFn νs)) t - haarMomentOp ι t) ≤
      Real.exp (-∑ i : Fin L, spectralGap (νs i) t) := by
  have hprob' : ∀ ν ∈ List.ofFn νs, IsProbabilityMeasure ν := by
    intro ν hν
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hν
    exact hprob i
  have hprod := opNormMat_residualOp_listMconv_le_prod (List.ofFn νs) hprob' t
  rw [List.map_ofFn, List.prod_ofFn] at hprod
  calc
    opNormMat (momentOp (listMconv (List.ofFn νs)) t - haarMomentOp ι t)
      ≤ ∏ i : Fin L, (1 - spectralGap (νs i) t) := hprod
    _ ≤ ∏ i : Fin L, Real.exp (-spectralGap (νs i) t) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · rw [one_sub_spectralGap]
          exact opNormMat_nonneg _
        · have h := Real.add_one_le_exp (-spectralGap (νs i) t)
          linarith
    _ = Real.exp (-∑ i : Fin L, spectralGap (νs i) t) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]

/-- Specialization of Lemma 1 to the `L`-fold self-convolution `\nu^{*L}`. -/
theorem momentOp_powMconv_sub_haar_norm_le (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] (L t : ℕ) :
    opNormMat (momentOp (powMconv ν L) t - haarMomentOp ι t) ≤
      Real.exp (-(L : ℝ) * spectralGap ν t) := by
  have h := momentOp_listMconv_sub_haar_norm_le (fun _ : Fin L ↦ ν) (fun _ ↦ inferInstance) t
  have hof : List.ofFn (fun _ : Fin L ↦ ν) = List.replicate L ν := by
    apply List.ext_getElem <;> simp
  rw [hof, ← powMconv_eq_listMconv_replicate] at h
  simpa [Finset.sum_const, nsmul_eq_mul, neg_mul] using h

/-- General depth sufficiency from Lemma 1: if `\nu` has spectral gap at least `\gamma > 0`, then
`\nu^{*L}` is an `\varepsilon`-approximate unitary `t`-design whenever
`L \ge \gamma^{-1} (2 t \log q - \log \varepsilon)`. -/
theorem isApproxUnitaryDesign_powMconv_of_gap_le (ν : Measure (Matrix.unitaryGroup ι ℂ))
    [IsProbabilityMeasure ν] [Nonempty ι] (L t : ℕ) {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hgap : γ ≤ spectralGap ν t)
    (hL : γ⁻¹ * (2 * (t : ℝ) * Real.log (Fintype.card ι : ℝ) - Real.log ε) ≤ (L : ℝ)) :
    IsApproxUnitaryDesign (powMconv ν L) t ε := by
  refine ⟨hε.le, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hexp_bound : 2 * (t : ℝ) * Real.log (Fintype.card ι : ℝ) - Real.log ε ≤
      (L : ℝ) * spectralGap ν t := by
    have hmul := mul_le_mul_of_nonneg_left hL hγ.le
    rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul] at hmul
    have hLgap : γ * (L : ℝ) ≤ (L : ℝ) * spectralGap ν t := by
      rw [mul_comm γ (L : ℝ)]
      exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg L)
    exact le_trans hmul hLgap
  have hnorm := momentOp_powMconv_sub_haar_norm_le ν L t
  calc
    opNormMat (momentOp (powMconv ν L) t - haarMomentOp ι t)
      ≤ Real.exp (-(L : ℝ) * spectralGap ν t) := hnorm
    _ ≤ Real.exp (Real.log ε - 2 * (t : ℝ) * Real.log (Fintype.card ι : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = ε / (Fintype.card ι : ℝ) ^ (2 * t) := by
        rw [Real.exp_sub, Real.exp_log hε]
        have hpow : Real.exp (2 * (t : ℝ) * Real.log (Fintype.card ι : ℝ)) =
            (Fintype.card ι : ℝ) ^ (2 * t) := by
          have h1 : 2 * (t : ℝ) * Real.log (Fintype.card ι : ℝ) =
              ((2 * t : ℕ) : ℝ) * Real.log (Fintype.card ι : ℝ) := by push_cast; ring
          rw [h1, mul_comm, Real.exp_mul, Real.exp_log hcard_pos, Real.rpow_natCast]
        rw [hpow]

end DesignAndLemmaOne

end Papers.arxiv_2504_07390
