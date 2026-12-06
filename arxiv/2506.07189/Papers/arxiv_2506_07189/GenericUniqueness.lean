module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Gaeta, Sebastian Walcher, "On
   gauge transforms of autonomous ordinary differential equations", arXiv:2506.07189,
   https://arxiv.org/abs/2506.07189, DOI: https://doi.org/10.1007/s12346-025-01416-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2506_07189.Identification
public import Papers.arxiv_2506_07189.Symmetries
public import TauCeti.Topology.Algebra.MvPolynomial.HomogeneousSubmodule

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.MvPolynomial.HomogeneousSubmodule
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Generic Uniqueness for Nonlinear Gauge Transforms with Vanishing Linear Part

This module formalizes the second half of Section 4.2 of Giuseppe Gaeta and Sebastian Walcher,
*On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189`),
establishing the Lie-bracket obstruction `r_k(x) = D_t q_k(0, x) = [B, p_k](x)` on homogeneous
polynomial vector fields, Zariski openness and density (as well as Euclidean density) of the
generic uniqueness locus `Q_{k-1} ⊆ P_{k-1}` for `k ≥ 2`, and unique determination of the matrix
parameter `B`, the gauge curve `A(t) = exp(-t B)`, and the autonomous system from a single
generic homogeneous component `q_k`.

## Main declarations

* `HomogPolyField`, `evalHomogField`, `evalHomogField_injective`, `analyticOnNhd_evalHomogField`,
  `fderiv_evalHomogField_apply`, `homogTerm_evalHomogField`, `homogPolyField`,
  `evalHomogField_homogPolyField`, `homogPolyField_evalHomogField`: the finite-dimensional vector
  space `P_{k-1}` of degree-`k` homogeneous polynomial vector fields on `ι → ℝ` and its
  isomorphism with homogeneous Taylor components.
* `lieBracketHomog`, `evalHomogField_lieBracketHomog`, `adHomog`, `adHomogLinear`: the Lie
  bracket `[B, p](x) = Dp(x)(B x) - B p(x)` on `P_{k-1}` and its adjoint linear map `B ↦ [B, p]`.
* `hasDerivAt_exp_neg_smul_mulVec_evalHomogField`, `hasDerivAt_homogTerm_of_exp_conj`,
  `hasDerivAt_homogTerm_zero_of_exp_conj`, `deriv_homogTerm_zero_eq_lieBracket`,
  `homogPolyField_deriv_homogTerm_zero`: time differentiation of `exp(-t B) p_k(exp(t B) x)`
  and the Lie-bracket equation `r_k(x) = D_t q_k(0, x) = [B, p_k](x)`.
* `genericUniqueHomogSet`, `isOpen_zariski_genericUniqueHomogSet`, `diagHomogField`,
  `diagHomogField_mem_genericUniqueHomogSet`, `nonempty_genericUniqueHomogSet`,
  `dense_zariski_genericUniqueHomogSet`, `dense_genericUniqueHomogSet`: Zariski openness,
  nonemptiness via the diagonal field `x ↦ (x_i^k)_i`, Zariski density, and Euclidean density of
  `Q_{k-1} = {p ∈ P_{k-1} | B ↦ [B, p] is injective}` for `k ≥ 2`.
* `unique_matrix_of_exp_conj`, `unique_matrix_and_curve_of_isLocalGaugeTransformAtZero`,
  `unique_matrix_and_field_of_isGaugeTransform`, `unique_matrix_conj_of_isGaugeTransform`,
  `eq_of_isGaugeTransform_of_homogTerm_eq_generic`: unique determination of `B`, `A`, `f`, and
  the full nonautonomous system `q` whenever `p_k ∈ Q_{k-1}`.

## Source correspondence

* Section 4.2, `\eqref{brackrest}` and space `P_{j-1}` (lines 421–437): `HomogPolyField`,
  `evalHomogField`, `homogPolyField`, `lieBracketHomog`, `evalHomogField_lieBracketHomog`,
  `hasDerivAt_homogTerm_of_exp_conj`, `deriv_homogTerm_zero_eq_lieBracket`,
  `homogPolyField_deriv_homogTerm_zero`.
* Section 4.2, Proposition 5 (`\label{restricpop}`, `\eqref{testmap}`, lines 440–456):
  `adHomog`, `adHomogLinear`, `genericUniqueHomogSet`,
  `isOpen_zariski_genericUniqueHomogSet`, `diagHomogField`,
  `diagHomogField_mem_genericUniqueHomogSet`, `nonempty_genericUniqueHomogSet`,
  `dense_zariski_genericUniqueHomogSet`, `dense_genericUniqueHomogSet`,
  `unique_matrix_of_exp_conj`, `unique_matrix_and_curve_of_isLocalGaugeTransformAtZero`,
  `unique_matrix_and_field_of_isGaugeTransform`, `unique_matrix_conj_of_isGaugeTransform`.
* Section 4.2, Remark 6 (`\label{uniqrem}`, lines 457–460):
  `unique_of_lieBracketHomog_eq`, `eq_of_isGaugeTransform_of_homogTerm_eq_generic`.

-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ENNReal

namespace Papers.arxiv_2506_07189

section PrivateHelpers

private noncomputable def mulVecCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin M) ‖M‖ fun x ↦ Matrix.linfty_opNorm_mulVec M x

@[simp]
private theorem mulVecCLM_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    mulVecCLM M x = M *ᵥ x := rfl

private theorem fderiv_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y ↦ M *ᵥ y) x = mulVecCLM M := (mulVecCLM M).hasFDerivAt.fderiv

private theorem hasDerivAt_matrix_normed_iff {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} :
    @HasDerivAt ℝ _ (Matrix ι ι ℝ)
        Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
        (Matrix.linftyOpTopologicalSpace ι ι ℝ) _ A A' t ↔ HasDerivAt A A' t := by convert! Iff.rfl

private theorem exp_smul_mul_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) = 1 := by
  have h : NormedSpace.exp (t • B + -t • B) = NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) :=
    NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left t).smul_right (-t))
  rw [← h, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_neg_smul_mul_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : NormedSpace.exp (-t • B) * NormedSpace.exp (t • B) = 1 := by
  simpa only [neg_neg] using exp_smul_mul_exp_neg_smul (-t) B

private theorem matrix_exp_neg_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : (NormedSpace.exp (-t • B))⁻¹ = NormedSpace.exp (t • B) :=
  Matrix.inv_eq_right_inv (exp_neg_smul_mul_exp_smul t B)

private theorem hasDerivAt_exp_neg_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • B)) (-(NormedSpace.exp (-t • B) * B)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-B)))
      (NormedSpace.exp (t • (-B)) * (-B)) t :=
    hasDerivAt_matrix_normed_iff.1 (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) t)
  simpa only [smul_neg, ← neg_smul, mul_neg] using h0

private theorem hasDerivAt_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (t • B)) t :=
  hasDerivAt_matrix_normed_iff.1 (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B t)

private theorem matrix_inv_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem eq_exp_neg_smul_of_zero_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (hA0 : A 0 = 1)
    (hd : ∀ t, HasDerivAt A (0 * A t - A t * B) t) (t : ℝ) :
    A t = NormedSpace.exp (-t • B) := by
  simpa only [TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, hA0, one_mul] using
    eq_dysonSeriesLeft_mul_exp_of_hasDerivAt (C := fun _ ↦ 0) continuous_const hd t

private theorem iteratedDeriv_pow_zero (j k : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ t ^ k) 0 = if j = k then (k.factorial : ℝ) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k <;> simp
  | succ j ih =>
    have hderiv : deriv (fun t : ℝ ↦ t ^ k) = fun t : ℝ ↦ (k : ℝ) * t ^ (k - 1) := by
      ext t; simp
    have hf : ContDiffAt ℝ j (fun t : ℝ ↦ t ^ (k - 1)) 0 := (contDiff_id.pow (k - 1)).contDiffAt
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul (k : ℝ) hf, ih (k - 1)]
    cases k with
    | zero => simp
    | succ m =>
      simp [Nat.factorial_succ]

private noncomputable def polyOfLinear {V σ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype σ] (b : Module.Basis σ ℝ V) (φ : V →ₗ[ℝ] ℝ) : MvPolynomial σ ℝ :=
  ∑ s : σ, MvPolynomial.C (φ (b s)) * MvPolynomial.X s

private theorem eval_polyOfLinear {V σ : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype σ] (b : Module.Basis σ ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) :
    MvPolynomial.eval (b.equivFun v) (polyOfLinear b φ) = φ v := by
  conv_rhs => rw [← b.sum_equivFun v]
  simp only [polyOfLinear, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
    smul_eq_mul, mul_comm]

end PrivateHelpers

/-! ### Homogeneous Polynomial Vector Fields and Taylor Extraction -/

section HomogPolyFields

/-- The vector space `P_{k-1}` of homogeneous polynomial vector fields `(ι → ℝ) → (ι → ℝ)` of
degree `k`. -/
abbrev HomogPolyField (ι : Type*) (k : ℕ) :=
  ι → MvPolynomial.homogeneousSubmodule ι ℝ k

/-- Evaluation of a homogeneous polynomial vector field `p : HomogPolyField ι k` at `x : ι → ℝ`. -/
noncomputable def evalHomogField {ι : Type*} {k : ℕ} (p : HomogPolyField ι k)
    (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ MvPolynomial.eval x (p i : MvPolynomial ι ℝ)

/-- Function-level unfolding of `evalHomogField`. -/
theorem evalHomogField_def {ι : Type*} {k : ℕ} (p : HomogPolyField ι k) :
    evalHomogField p = fun x i ↦ MvPolynomial.eval x (p i : MvPolynomial ι ℝ) := rfl

/-- Coordinatewise evaluation of `evalHomogField`. -/
@[simp, grind =]
theorem evalHomogField_apply {ι : Type*} {k : ℕ} (p : HomogPolyField ι k) (x : ι → ℝ) (i : ι) :
    evalHomogField p x i = MvPolynomial.eval x (p i : MvPolynomial ι ℝ) := rfl

/-- Evaluation of the zero homogeneous polynomial vector field. -/
@[simp]
theorem evalHomogField_zero {ι : Type*} {k : ℕ} (x : ι → ℝ) :
    evalHomogField (0 : HomogPolyField ι k) x = 0 := by
  ext i; simp [evalHomogField_apply]

/-- Evaluation distributes over addition of homogeneous polynomial vector fields. -/
theorem evalHomogField_add {ι : Type*} {k : ℕ} (p q : HomogPolyField ι k) (x : ι → ℝ) :
    evalHomogField (p + q) x = evalHomogField p x + evalHomogField q x := by
  ext i; simp [evalHomogField_apply]

/-- Evaluation distributes over subtraction of homogeneous polynomial vector fields. -/
theorem evalHomogField_sub {ι : Type*} {k : ℕ} (p q : HomogPolyField ι k) (x : ι → ℝ) :
    evalHomogField (p - q) x = evalHomogField p x - evalHomogField q x := by
  ext i; simp [evalHomogField_apply]

/-- Evaluation commutes with scalar multiplication of homogeneous polynomial vector fields. -/
theorem evalHomogField_smul_fun {ι : Type*} {k : ℕ} (c : ℝ) (p : HomogPolyField ι k) (x : ι → ℝ) :
    evalHomogField (c • p) x = c • evalHomogField p x := by
  ext i; simp [evalHomogField_apply, smul_eq_mul]

/-- Degree-`k` homogeneity of `evalHomogField p` in the spatial argument `x`. -/
theorem evalHomogField_smul_arg {ι : Type*} {k : ℕ} (p : HomogPolyField ι k) (c : ℝ) (x : ι → ℝ) :
    evalHomogField p (c • x) = (c ^ k) • evalHomogField p x := by
  ext i
  rw [evalHomogField_apply, ((MvPolynomial.mem_homogeneousSubmodule k _).mp (p i).2).eval_smul c x,
    Pi.smul_apply, evalHomogField_apply, smul_eq_mul]

/-- Evaluation on `ι → ℝ` is injective on `HomogPolyField ι k`. -/
theorem evalHomogField_injective {ι : Type*} {k : ℕ} :
    Function.Injective (evalHomogField (ι := ι) (k := k)) := by
  intro p q hpq
  ext i : 2
  exact MvPolynomial.funext fun x ↦ congrFun (congrFun hpq x) i

/-- Every homogeneous polynomial vector field is globally real-analytic on `ι → ℝ`. -/
theorem analyticOnNhd_evalHomogField {ι : Type*} [Fintype ι] {k : ℕ}
    (p : HomogPolyField ι k) : AnalyticOnNhd ℝ (evalHomogField p) Set.univ :=
  TauCeti.analyticOnNhd_eval_family fun i ↦ (p i : MvPolynomial ι ℝ)

/-- Every homogeneous polynomial vector field is everywhere differentiable on `ι → ℝ`. -/
theorem differentiable_evalHomogField {ι : Type*} [Finite ι] {k : ℕ}
    (p : HomogPolyField ι k) : Differentiable ℝ (evalHomogField p) := by
  have := Fintype.ofFinite ι
  exact fun x ↦ (analyticOnNhd_evalHomogField p x (mem_univ x)).differentiableAt

/-- Directional Fréchet derivative of `evalHomogField p` in terms of formal partial derivatives. -/
theorem fderiv_evalHomogField_apply {ι : Type*} [Fintype ι] {k : ℕ}
    (p : HomogPolyField ι k) (x v : ι → ℝ) (i : ι) :
    fderiv ℝ (evalHomogField p) x v i =
      ∑ j : ι, MvPolynomial.eval x (MvPolynomial.pderiv j (p i : MvPolynomial ι ℝ)) * v j := by
  have hd := (TauCeti.hasFDerivAt_eval_family (fun l ↦ (p l : MvPolynomial ι ℝ)) x).fderiv
  change (fderiv ℝ (fun y l ↦ MvPolynomial.eval y (p l : MvPolynomial ι ℝ)) x v) i = _
  rw [hd]
  simp [ContinuousLinearMap.pi_apply]

/-- The degree-`j` homogeneous Taylor part of `evalHomogField p` equals `evalHomogField p` when
`j = k` and `0` otherwise. -/
theorem homogTerm_evalHomogField {ι : Type*} [Fintype ι] {k : ℕ}
    (p : HomogPolyField ι k) (j : ℕ) (x : ι → ℝ) :
    homogTerm (evalHomogField p) j x = if j = k then evalHomogField p x else 0 := by
  obtain ⟨P, r, hP⟩ := analyticOnNhd_evalHomogField p 0 (mem_univ 0)
  let L : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) x
  have h1 : HasFPowerSeriesAt (f := fun t : ℝ ↦ evalHomogField p (L t))
      (P.compContinuousLinearMap L) 0 := by
    have hP0 : HasFPowerSeriesOnBall (evalHomogField p) P (L 0) r := by
      simpa only [map_zero] using hP
    exact hP0.compContinuousLinearMap.hasFPowerSeriesAt
  obtain ⟨r', hP'⟩ := h1
  have hL1 : L 1 = x := by simp [L]
  have hcomp : (⇑L ∘ fun _ : Fin j ↦ (1 : ℝ)) = fun _ ↦ x := funext fun _ ↦ hL1
  have hP_eq : homogTerm (evalHomogField p) j x =
      (P.compContinuousLinearMap L) j (fun _ ↦ 1) := by
    rw [hasFPowerSeriesOnBall_homogTerm_eq hP j x,
      FormalMultilinearSeries.compContinuousLinearMap_apply, hcomp]
  have hser_eq : (P.compContinuousLinearMap L) j (fun _ ↦ 1) =
      ((j.factorial : ℝ)⁻¹) • iteratedDeriv j (fun t : ℝ ↦ evalHomogField p (L t)) 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hP'.iteratedFDeriv_eq_sum_of_completeSpace]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]
  have hfun : (fun t : ℝ ↦ evalHomogField p (L t)) = fun t : ℝ ↦ (t ^ k) • evalHomogField p x :=
    funext fun t ↦ by simp [L, evalHomogField_smul_arg]
  have hf : ContDiffAt ℝ j (fun t : ℝ ↦ t ^ k) 0 := (contDiff_id.pow k).contDiffAt
  rw [hP_eq, hser_eq, hfun, iteratedDeriv_smul_const hf, iteratedDeriv_pow_zero]
  by_cases hjk : j = k
  · subst hjk
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    simp [smul_smul, inv_mul_cancel₀ hfac]
  · simp [hjk]

/-- Extraction of the degree-`k` homogeneous Taylor part of `g : (ι → ℝ) → (ι → ℝ)` as an
element of `HomogPolyField ι k`. -/
noncomputable def homogPolyField {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ))
    (k : ℕ) : HomogPolyField ι k := by
  classical
  exact fun i ↦
    ⟨∑ r : Fin k → ι,
        MvPolynomial.C
            ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g 0 (fun a ↦ Pi.single (r a) 1) i) *
          ∏ a : Fin k, MvPolynomial.X (r a),
      (MvPolynomial.mem_homogeneousSubmodule k _).2 <|
        MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun r _ ↦ by
          refine MvPolynomial.IsHomogeneous.C_mul ?_ _
          have hprod : ∀ (s : Finset (Fin k)),
              (∏ a ∈ s, (MvPolynomial.X (R := ℝ) (r a))).IsHomogeneous s.card := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using MvPolynomial.isHomogeneous_one ι ℝ
            | @insert a t hat ih =>
              rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, add_comm]
              exact (MvPolynomial.isHomogeneous_X ℝ (r a)).mul ih
          simpa only [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ⟩

/-- Evaluating `homogPolyField g k` at `x` recovers `homogTerm g k x`. -/
theorem evalHomogField_homogPolyField {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ))
    (k : ℕ) (x : ι → ℝ) :
    evalHomogField (homogPolyField g k) x = homogTerm g k x := by
  classical
  have hx : x = ∑ j : ι, x j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hmult := (iteratedFDeriv ℝ k g 0).toMultilinearMap.map_sum
    (g := fun (_ : Fin k) (j : ι) ↦ x j • (Pi.single j (1 : ℝ) : ι → ℝ))
  ext i
  rw [homogTerm_def]
  conv_rhs => rw [hx]
  change MvPolynomial.eval x _ =
    ((k.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ k g 0).toMultilinearMap
      (fun _ : Fin k ↦ ∑ j : ι, x j • Pi.single j 1) i
  rw [hmult]
  simp only [homogPolyField, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    RingHom.id_apply, ContinuousMultilinearMap.coe_coe, MultilinearMap.map_smul_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_assoc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- `homogPolyField` is left-inverse to `evalHomogField`. -/
@[simp]
theorem homogPolyField_evalHomogField {ι : Type*} [Fintype ι] {k : ℕ}
    (p : HomogPolyField ι k) : homogPolyField (evalHomogField p) k = p :=
  evalHomogField_injective <| funext fun x ↦ by
    simp [evalHomogField_homogPolyField, homogTerm_evalHomogField]

/-- Equality of degree-`k` homogeneous Taylor parts implies equality in `HomogPolyField ι k`. -/
theorem homogPolyField_congr {ι : Type*} [Fintype ι] {g₁ g₂ : (ι → ℝ) → (ι → ℝ)} {k : ℕ}
    (h : ∀ x, homogTerm g₁ k x = homogTerm g₂ k x) :
    homogPolyField g₁ k = homogPolyField g₂ k :=
  evalHomogField_injective <| funext fun x ↦ by
    rw [evalHomogField_homogPolyField, evalHomogField_homogPolyField, h x]

end HomogPolyFields

/-! ### Lie Bracket on `HomogPolyField` and Time-Derivative Obstruction -/

section LieBracketAndObstruction

variable {ι : Type*} [Fintype ι]

/-- The Lie bracket `[B, p]` of a linear vector field `x ↦ B *ᵥ x` and a degree-`k` homogeneous
polynomial vector field `p` (`1 ≤ k`), as an element of `HomogPolyField ι k`. -/
noncomputable def lieBracketHomog {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ)
    (p : HomogPolyField ι k) : HomogPolyField ι k :=
  fun i ↦
    ⟨∑ j : ι, MvPolynomial.pderiv j (p i : MvPolynomial ι ℝ) *
        (∑ l : ι, MvPolynomial.C (B j l) * MvPolynomial.X l) -
      ∑ j : ι, MvPolynomial.C (B i j) * (p j : MvPolynomial ι ℝ),
      (MvPolynomial.mem_homogeneousSubmodule k _).2 <| by
        refine MvPolynomial.IsHomogeneous.sub ?_ ?_
        · refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
          have h1 : (MvPolynomial.pderiv j (p i : MvPolynomial ι ℝ)).IsHomogeneous (k - 1) :=
            ((MvPolynomial.mem_homogeneousSubmodule k _).mp (p i).2).pderiv
          have h2 : (∑ l : ι, MvPolynomial.C (B j l) * MvPolynomial.X l :
              MvPolynomial ι ℝ).IsHomogeneous 1 :=
            MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ ↦
              (MvPolynomial.isHomogeneous_X ℝ l).C_mul (B j l)
          simpa only [Nat.sub_add_cancel hk] using h1.mul h2
        · refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
          exact ((MvPolynomial.mem_homogeneousSubmodule k _).mp (p j).2).C_mul (B i j)⟩

/-- Coordinatewise polynomial evaluation of `lieBracketHomog`. -/
@[simp, grind =]
theorem lieBracketHomog_apply {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ) (p : HomogPolyField ι k)
    (i : ι) :
    (lieBracketHomog hk B p i : MvPolynomial ι ℝ) =
      ∑ j : ι, MvPolynomial.pderiv j (p i : MvPolynomial ι ℝ) *
          (∑ l : ι, MvPolynomial.C (B j l) * MvPolynomial.X l) -
        ∑ j : ι, MvPolynomial.C (B i j) * (p j : MvPolynomial ι ℝ) := rfl

/-- Evaluating `lieBracketHomog hk B p` at `x` agrees with the analytic Lie bracket
`VectorField.lieBracket ℝ (fun y ↦ B *ᵥ y) (evalHomogField p) x`. -/
theorem evalHomogField_lieBracketHomog {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ)
    (p : HomogPolyField ι k) (x : ι → ℝ) :
    evalHomogField (lieBracketHomog hk B p) x =
      VectorField.lieBracket ℝ (fun y ↦ B *ᵥ y) (evalHomogField p) x := by
  ext i
  rw [evalHomogField_apply, lieBracketHomog_apply, VectorField.lieBracket, Pi.sub_apply,
    fderiv_evalHomogField_apply, fderiv_mulVec]
  simp only [mulVecCLM_apply, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.mulVec, dotProduct, evalHomogField_apply]

/-- Additivity of `lieBracketHomog` in the matrix argument. -/
theorem lieBracketHomog_add_left {k : ℕ} (hk : 1 ≤ k) (B₁ B₂ : Matrix ι ι ℝ)
    (p : HomogPolyField ι k) :
    lieBracketHomog hk (B₁ + B₂) p = lieBracketHomog hk B₁ p + lieBracketHomog hk B₂ p := by
  apply evalHomogField_injective
  ext x i
  rw [evalHomogField_add, Pi.add_apply, evalHomogField_lieBracketHomog,
    evalHomogField_lieBracketHomog, evalHomogField_lieBracketHomog,
    VectorField.lieBracket, VectorField.lieBracket, VectorField.lieBracket,
    fderiv_mulVec, fderiv_mulVec, fderiv_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, mulVecCLM_apply, Matrix.add_mulVec, map_add]
  ring

/-- Scalar compatibility of `lieBracketHomog` in the matrix argument. -/
theorem lieBracketHomog_smul_left {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (B : Matrix ι ι ℝ)
    (p : HomogPolyField ι k) :
    lieBracketHomog hk (c • B) p = c • lieBracketHomog hk B p := by
  apply evalHomogField_injective
  ext x i
  rw [evalHomogField_smul_fun, Pi.smul_apply, evalHomogField_lieBracketHomog,
    evalHomogField_lieBracketHomog, VectorField.lieBracket, VectorField.lieBracket,
    fderiv_mulVec, fderiv_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, mulVecCLM_apply, Matrix.smul_mulVec, map_smul,
    smul_eq_mul]
  ring

/-- Additivity of `lieBracketHomog` in the homogeneous vector-field argument. -/
theorem lieBracketHomog_add_right {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ)
    (p₁ p₂ : HomogPolyField ι k) :
    lieBracketHomog hk B (p₁ + p₂) = lieBracketHomog hk B p₁ + lieBracketHomog hk B p₂ := by
  apply evalHomogField_injective
  ext x i
  rw [evalHomogField_add, Pi.add_apply, evalHomogField_lieBracketHomog,
    evalHomogField_lieBracketHomog, evalHomogField_lieBracketHomog]
  have hf : (evalHomogField (p₁ + p₂)) = evalHomogField p₁ + evalHomogField p₂ :=
    funext fun y ↦ evalHomogField_add p₁ p₂ y
  simp only [VectorField.lieBracket, hf, fderiv_add (differentiable_evalHomogField p₁ x)
    (differentiable_evalHomogField p₂ x), fderiv_mulVec, Pi.sub_apply, Pi.add_apply,
    add_apply, mulVecCLM_apply, Matrix.mulVec_add]
  ring

/-- Scalar compatibility of `lieBracketHomog` in the homogeneous vector-field argument. -/
theorem lieBracketHomog_smul_right {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ)
    (c : ℝ) (p : HomogPolyField ι k) :
    lieBracketHomog hk B (c • p) = c • lieBracketHomog hk B p := by
  apply evalHomogField_injective
  ext x i
  rw [evalHomogField_smul_fun, Pi.smul_apply, evalHomogField_lieBracketHomog,
    evalHomogField_lieBracketHomog]
  have hf : evalHomogField (c • p) = c • evalHomogField p :=
    funext fun y ↦ evalHomogField_smul_fun c p y
  simp only [VectorField.lieBracket, hf, fderiv_const_smul (differentiable_evalHomogField p x) c,
    fderiv_mulVec, Pi.sub_apply, Pi.smul_apply, smul_apply, mulVecCLM_apply,
    Matrix.mulVec_smul, smul_eq_mul]
  ring

/-- The adjoint operator `adHomog hk p B = [B, p]` mapping `P_0 = Matrix ι ι ℝ` to `P_{k-1}`. -/
noncomputable def adHomog {k : ℕ} (hk : 1 ≤ k) (p : HomogPolyField ι k)
    (B : Matrix ι ι ℝ) : HomogPolyField ι k :=
  lieBracketHomog hk B p

/-- Function-level unfolding of `adHomog`. -/
theorem adHomog_def {k : ℕ} (hk : 1 ≤ k) (p : HomogPolyField ι k) :
    adHomog hk p = fun B ↦ lieBracketHomog hk B p := rfl

/-- Evaluation of `adHomog` on a matrix `B`. -/
@[simp, grind =]
theorem adHomog_apply {k : ℕ} (hk : 1 ≤ k) (p : HomogPolyField ι k) (B : Matrix ι ι ℝ) :
    adHomog hk p B = lieBracketHomog hk B p := rfl

/-- The linear map `B ↦ [B, p]` from `Matrix ι ι ℝ` to `HomogPolyField ι k`. -/
noncomputable def adHomogLinear {k : ℕ} (hk : 1 ≤ k) (p : HomogPolyField ι k) :
    Matrix ι ι ℝ →ₗ[ℝ] HomogPolyField ι k where
  toFun := adHomog hk p
  map_add' B₁ B₂ := lieBracketHomog_add_left hk B₁ B₂ p
  map_smul' c B := by simp only [adHomog_apply, RingHom.id_apply, lieBracketHomog_smul_left]

@[simp]
theorem adHomogLinear_apply {k : ℕ} (hk : 1 ≤ k) (p : HomogPolyField ι k) (B : Matrix ι ι ℝ) :
    adHomogLinear hk p B = adHomog hk p B := rfl

private noncomputable def adHomogRightLinear {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ) :
    HomogPolyField ι k →ₗ[ℝ] HomogPolyField ι k where
  toFun := lieBracketHomog hk B
  map_add' := lieBracketHomog_add_right hk B
  map_smul' c p := by simp only [RingHom.id_apply, lieBracketHomog_smul_right]

/-- Time derivative of `t ↦ exp(-t B) p(exp(t B) x)` for any differentiable vector field `p`. -/
theorem hasDerivAt_exp_neg_smul_mulVec_of_differentiable [DecidableEq ι]
    (B : Matrix ι ι ℝ) {p : (ι → ℝ) → (ι → ℝ)} (hp : Differentiable ℝ p) (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • B) *ᵥ p (NormedSpace.exp (s • B) *ᵥ x))
      (NormedSpace.exp (-t • B) *ᵥ
        VectorField.lieBracket ℝ (fun z ↦ B *ᵥ z) p (NormedSpace.exp (t • B) *ᵥ x)) t := by
  let y : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp (s • B) *ᵥ x
  have hy : HasDerivAt y (B *ᵥ y t) t := by
    refine (hasDerivAt_mulVec (hasDerivAt_exp_smul_matrix B t) (hasDerivAt_const t x)).congr_deriv
      ?_
    rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec]
  have hpy : HasDerivAt (fun s ↦ p (y s)) (fderiv ℝ p (y t) (B *ᵥ y t)) t :=
    (hp (y t)).hasFDerivAt.comp_hasDerivAt t hy
  refine (hasDerivAt_mulVec (hasDerivAt_exp_neg_smul_matrix B t) hpy).congr_deriv ?_
  dsimp only [y]
  rw [VectorField.lieBracket, fderiv_mulVec, mulVecCLM_apply, Matrix.neg_mulVec, neg_add_eq_sub,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Time derivative of `t ↦ exp(-t B) (evalHomogField p)(exp(t B) x)` in terms of `[B, p]`. -/
theorem hasDerivAt_exp_neg_smul_mulVec_evalHomogField [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (B : Matrix ι ι ℝ) (p : HomogPolyField ι k) (t : ℝ) (x : ι → ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp (-s • B) *ᵥ evalHomogField p (NormedSpace.exp (s • B) *ᵥ x))
      (NormedSpace.exp (-t • B) *ᵥ
        evalHomogField (lieBracketHomog hk B p) (NormedSpace.exp (t • B) *ᵥ x)) t := by
  simpa only [evalHomogField_lieBracketHomog] using
    hasDerivAt_exp_neg_smul_mulVec_of_differentiable B (differentiable_evalHomogField p) t x

/-- **Time-derivative formula for `q_j(t, x) = exp(-t B) q_j(0, exp(t B) x)`** at arbitrary `t`. -/
theorem hasDerivAt_homogTerm_of_exp_conj [DecidableEq ι]
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {B : Matrix ι ι ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hexp : ∀ s y, homogTerm (q s) j y =
      NormedSpace.exp (-s • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (s • B) *ᵥ y))
    (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ homogTerm (q s) j x)
      (NormedSpace.exp (-t • B) *ᵥ
        evalHomogField (lieBracketHomog hj B (homogPolyField (q 0) j))
          (NormedSpace.exp (t • B) *ᵥ x)) t := by
  have hfun : (fun s : ℝ ↦ homogTerm (q s) j x) =
      fun s : ℝ ↦ NormedSpace.exp (-s • B) *ᵥ
        evalHomogField (homogPolyField (q 0) j) (NormedSpace.exp (s • B) *ᵥ x) :=
    funext fun s ↦ by rw [hexp s x, evalHomogField_homogPolyField]
  rw [hfun]
  exact hasDerivAt_exp_neg_smul_mulVec_evalHomogField hj B (homogPolyField (q 0) j) t x

/-- **Lie-bracket equation `D_t q_j(0, x) = [B, p_j](x)`** at `t = 0`. -/
theorem hasDerivAt_homogTerm_zero_of_exp_conj [DecidableEq ι]
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {B : Matrix ι ι ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hexp : ∀ s y, homogTerm (q s) j y =
      NormedSpace.exp (-s • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (s • B) *ᵥ y))
    (x : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ homogTerm (q s) j x)
      (evalHomogField (lieBracketHomog hj B (homogPolyField (q 0) j)) x) 0 := by
  simpa only [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
    hasDerivAt_homogTerm_of_exp_conj hj hexp 0 x

/-- Derivative evaluation `deriv (fun s ↦ homogTerm (q s) j x) 0 = [B, p_j](x)`. -/
theorem deriv_homogTerm_zero_eq_lieBracket [DecidableEq ι]
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {B : Matrix ι ι ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hexp : ∀ s y, homogTerm (q s) j y =
      NormedSpace.exp (-s • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (s • B) *ᵥ y))
    (x : ι → ℝ) :
    deriv (fun s : ℝ ↦ homogTerm (q s) j x) 0 =
      evalHomogField (lieBracketHomog hj B (homogPolyField (q 0) j)) x :=
  (hasDerivAt_homogTerm_zero_of_exp_conj hj hexp x).deriv

/-- Polynomial form `r_j = [B, p_j]` of the `t = 0` time-derivative obstruction. -/
theorem homogPolyField_deriv_homogTerm_zero [DecidableEq ι]
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {B : Matrix ι ι ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hexp : ∀ s y, homogTerm (q s) j y =
      NormedSpace.exp (-s • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (s • B) *ᵥ y)) :
    homogPolyField (fun x ↦ deriv (fun s : ℝ ↦ homogTerm (q s) j x) 0) j =
      lieBracketHomog hj B (homogPolyField (q 0) j) := by
  have heq : (fun x ↦ deriv (fun s : ℝ ↦ homogTerm (q s) j x) 0) =
      evalHomogField (lieBracketHomog hj B (homogPolyField (q 0) j)) :=
    funext (deriv_homogTerm_zero_eq_lieBracket hj hexp)
  rw [heq, homogPolyField_evalHomogField]

end LieBracketAndObstruction

/-! ### Generic Uniqueness Locus `Q_{k-1}`: Zariski Openness and Density -/

section GenericLocus

/-- The generic uniqueness locus `Q_{k-1} ⊆ P_{k-1}` consisting of degree-`k` homogeneous
polynomial vector fields `p` for which `B ↦ [B, p]` is injective. -/
def genericUniqueHomogSet (ι : Type*) [Fintype ι] {k : ℕ} (hk : 1 ≤ k) :
    Set (HomogPolyField ι k) :=
  {p : HomogPolyField ι k | Function.Injective (adHomog hk p)}

/-- Kernel characterization of `genericUniqueHomogSet`: `p ∈ Q_{k-1}` iff `[B, p] = 0` implies
`B = 0`. -/
theorem mem_genericUniqueHomogSet_iff {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    (p : HomogPolyField ι k) :
    p ∈ genericUniqueHomogSet ι hk ↔ ∀ B : Matrix ι ι ℝ, lieBracketHomog hk B p = 0 → B = 0 := by
  change Function.Injective (adHomogLinear hk p) ↔ _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine forall_congr' fun B ↦ ?_
  simp only [LinearMap.mem_ker, adHomogLinear_apply, adHomog_apply]

/-- Uniqueness of solutions `B` to `[B, p] = r` whenever `p ∈ genericUniqueHomogSet ι hk`. -/
theorem unique_of_lieBracketHomog_eq {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k)
    {p : HomogPolyField ι k} (hp : p ∈ genericUniqueHomogSet ι hk)
    {B₁ B₂ : Matrix ι ι ℝ} (h : lieBracketHomog hk B₁ p = lieBracketHomog hk B₂ p) :
    B₁ = B₂ :=
  hp h

private theorem exists_minor_witness_adHomog.{u} {ι : Type u} [Fintype ι] {k : ℕ} (hk : 1 ≤ k) :
    ∃ (σ : Type u) (τ : Type) (_ : Fintype σ) (_ : Fintype τ)
      (bV : Module.Basis σ ℝ (HomogPolyField ι k)) (D : (τ ↪ σ) → MvPolynomial σ ℝ),
      ∀ p : HomogPolyField ι k,
        p ∈ genericUniqueHomogSet ι hk ↔
          ∃ e : τ ↪ σ, MvPolynomial.eval (bV.equivFun p) (D e) ≠ 0 := by
  classical
  let κ := {s : ι →₀ ℕ // s.degree = k}
  have hfin_κ : Finite κ :=
    (TauCeti.homogeneousMonomialBasis (σ := ι) (R := ℝ) k).linearIndependent.finite
  let _ : Fintype κ := Fintype.ofFinite κ
  let bV : Module.Basis (Σ _ : ι, κ) ℝ (HomogPolyField ι k) :=
    Pi.basis fun _ : ι ↦ TauCeti.homogeneousMonomialBasis (σ := ι) (R := ℝ) k
  let τ := Fin (Module.finrank ℝ (Matrix ι ι ℝ))
  let bM : Module.Basis τ ℝ (Matrix ι ι ℝ) := Module.finBasis ℝ (Matrix ι ι ℝ)
  let Mpoly : Matrix (Σ _ : ι, κ) τ (MvPolynomial (Σ _ : ι, κ) ℝ) :=
    Matrix.of fun i j ↦
      polyOfLinear bV ((bV.coord i).comp (adHomogRightLinear hk (bM j)))
  let D : (τ ↪ Σ _ : ι, κ) → MvPolynomial (Σ _ : ι, κ) ℝ := fun e ↦ (Mpoly.submatrix e id).det
  refine ⟨Σ _ : ι, κ, τ, inferInstance, inferInstance, bV, D, fun p ↦ ?_⟩
  let M : Matrix (Σ _ : ι, κ) τ ℝ := LinearMap.toMatrix bM bV (adHomogLinear hk p)
  have hM_eq : M = Mpoly.map (MvPolynomial.eval (bV.equivFun p)) := by
    ext i j
    simp only [M, Mpoly, Matrix.map_apply, Matrix.of_apply, eval_polyOfLinear,
      LinearMap.coe_comp, Function.comp_apply, Module.Basis.coord_apply]
    rw [LinearMap.toMatrix_apply]
    rfl
  have hinj_iff : Function.Injective (adHomog hk p) ↔ Function.Injective M.mulVec := by
    change Function.Injective (adHomogLinear hk p) ↔ Function.Injective M.mulVecLin
    have hcomm : (bV.equivFun.toLinearMap ∘ₗ adHomogLinear hk p) =
        (M.mulVecLin ∘ₗ bM.equivFun.toLinearMap) := by
      ext B i
      exact (congrFun (LinearMap.toMatrix_mulVec_repr bM bV (adHomogLinear hk p) B) i).symm
    refine ⟨fun hinj ↦ ?_, fun hinj ↦ ?_⟩
    · have h1 : Function.Injective (M.mulVecLin ∘ₗ bM.equivFun.toLinearMap) := by
        rw [← hcomm]; exact bV.equivFun.injective.comp hinj
      exact Function.Injective.of_comp_right h1 bM.equivFun.surjective
    · have h1 : Function.Injective (bV.equivFun.toLinearMap ∘ₗ adHomogLinear hk p) := by
        rw [hcomm]; exact hinj.comp bM.equivFun.injective
      exact fun B₁ B₂ hB ↦ h1 (congrArg bV.equivFun hB)
  rw [genericUniqueHomogSet, Set.mem_ofPred_eq, hinj_iff, Matrix.mulVec_injective_iff]
  have hcol : LinearIndependent ℝ M.col ↔ LinearIndependent ℝ Mᵀ.row := Iff.rfl
  rw [hcol, Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]
  refine exists_congr fun e ↦ ?_
  have hdet : (Mᵀ.submatrix id e).det = (M.submatrix e id).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [hdet, hM_eq, Matrix.submatrix_map]
  have hmap : ((Mpoly.submatrix e id).map (MvPolynomial.eval (bV.equivFun p))).det =
      MvPolynomial.eval (bV.equivFun p) (D e) :=
    (RingHom.map_det (MvPolynomial.eval (bV.equivFun p)) (Mpoly.submatrix e id)).symm
  rw [hmap]

/-- **Zariski openness of `Q_{k-1}`** (`Proposition 5`): `{p ∈ P_{k-1} | B ↦ [B, p] is injective}`
is open in `Module.zariskiTopology ℝ (HomogPolyField ι k)`. -/
theorem isOpen_zariski_genericUniqueHomogSet {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1 ≤ k) :
    @IsOpen (HomogPolyField ι k) (Module.zariskiTopology ℝ (HomogPolyField ι k))
      (genericUniqueHomogSet ι hk) := by
  let _ : TopologicalSpace (HomogPolyField ι k) := Module.zariskiTopology ℝ (HomogPolyField ι k)
  obtain ⟨σ, τ, _, _, bV, D, hmem⟩ := exists_minor_witness_adHomog (ι := ι) hk
  have heq : genericUniqueHomogSet ι hk =
      ⋃ e : τ ↪ σ, {p : HomogPolyField ι k | MvPolynomial.eval (bV.equivFun p) (D e) ≠ 0} := by
    ext p; simp only [Set.mem_iUnion, hmem p]; rfl
  rw [heq]
  exact isOpen_iUnion fun e ↦ Module.isOpen_zariski_principal bV (D e)

/-- The canonical diagonal homogeneous polynomial vector field `x ↦ (x_i ^ k)_i` in
`HomogPolyField ι k`. -/
noncomputable def diagHomogField (ι : Type*) (k : ℕ) : HomogPolyField ι k :=
  fun i ↦ ⟨(MvPolynomial.X i) ^ k,
    (MvPolynomial.mem_homogeneousSubmodule k _).2 <| by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ i).pow k⟩

/-- Coordinatewise evaluation of `diagHomogField`. -/
theorem evalHomogField_diagHomogField {ι : Type*} (k : ℕ) (x : ι → ℝ) (i : ι) :
    evalHomogField (diagHomogField ι k) x i = (x i) ^ k := by
  simp [evalHomogField_apply, diagHomogField]

/-- For every `k ≥ 2`, the diagonal field `diagHomogField ι k` belongs to `Q_{k-1}`. -/
theorem diagHomogField_mem_genericUniqueHomogSet {ι : Type*} [Fintype ι]
    {k : ℕ} (hk : 2 ≤ k) :
    diagHomogField ι k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k) := by
  classical
  rw [mem_genericUniqueHomogSet_iff]
  intro B hB
  have hk_ne : k ≠ 0 := by omega
  have hk1_ne : k - 1 ≠ 0 := by omega
  have heval (x : ι → ℝ) (i : ι) :
      (k : ℝ) * (x i) ^ (k - 1) * (B *ᵥ x) i - (B *ᵥ fun l ↦ (x l) ^ k) i = 0 := by
    have h0 := congrFun (congrFun (congrArg evalHomogField hB) x) i
    rw [evalHomogField_lieBracketHomog, evalHomogField_zero, Pi.zero_apply,
      VectorField.lieBracket, Pi.sub_apply, fderiv_evalHomogField_apply, fderiv_mulVec] at h0
    have hsum : (∑ j : ι, MvPolynomial.eval x
        (MvPolynomial.pderiv j ((diagHomogField ι k i : MvPolynomial ι ℝ))) * (B *ᵥ x) j) =
        (k : ℝ) * (x i) ^ (k - 1) * (B *ᵥ x) i := by
      rw [Finset.sum_eq_single i]
      · simp [diagHomogField, Derivation.leibniz_pow]
      · intro j _ hji
        simp [diagHomogField, Derivation.leibniz_pow, Pi.single_eq_of_ne hji.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hvec : evalHomogField (diagHomogField ι k) x = fun l ↦ (x l) ^ k :=
      funext (evalHomogField_diagHomogField k x)
    simpa only [mulVecCLM_apply, hsum, hvec] using h0
  ext i j
  have hsingle_pow : (fun l : ι ↦ ((Pi.single j (1 : ℝ) : ι → ℝ) l) ^ k) = Pi.single j 1 := by
    ext l
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [Pi.single_eq_of_ne hlj, zero_pow hk_ne]
  have h1 := heval (Pi.single j 1) i
  rw [hsingle_pow, Matrix.mulVec_single_one, Matrix.col_apply] at h1
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, one_pow, mul_one] at h1
    have hsub : ((k : ℝ) - 1) * B i i = 0 := by linarith
    have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact (mul_eq_zero.1 hsub).resolve_left (by linarith)
  · rw [Pi.single_eq_of_ne hij, zero_pow hk1_ne] at h1
    simp only [mul_zero, zero_mul, zero_sub, neg_eq_zero] at h1
    exact h1

/-- Nonemptiness of `Q_{k-1}` for all `k ≥ 2`. -/
theorem nonempty_genericUniqueHomogSet {ι : Type*} [Fintype ι] {k : ℕ} (hk : 2 ≤ k) :
    (genericUniqueHomogSet ι (by omega : 1 ≤ k)).Nonempty := by
  classical
  exact ⟨diagHomogField ι k, diagHomogField_mem_genericUniqueHomogSet hk⟩

/-- **Zariski density of `Q_{k-1}`** (`Proposition 5`): for `k ≥ 2`, `genericUniqueHomogSet ι`
is dense in `Module.zariskiTopology ℝ (HomogPolyField ι k)`. -/
theorem dense_zariski_genericUniqueHomogSet {ι : Type*} [Fintype ι] {k : ℕ} (hk : 2 ≤ k) :
    @Dense (HomogPolyField ι k) (Module.zariskiTopology ℝ (HomogPolyField ι k))
      (genericUniqueHomogSet ι (by omega : 1 ≤ k)) :=
  Module.dense_of_isOpen_zariski (isOpen_zariski_genericUniqueHomogSet _)
    (nonempty_genericUniqueHomogSet hk)

/-- **Euclidean/product-topology density of `Q_{k-1}`**: for `k ≥ 2`, `genericUniqueHomogSet ι`
is dense in `HomogPolyField ι k` with respect to the standard module/product topology. -/
theorem dense_genericUniqueHomogSet {ι : Type*} [Fintype ι] {k : ℕ} (hk : 2 ≤ k) :
    Dense (genericUniqueHomogSet ι (by omega : 1 ≤ k)) := by
  classical
  obtain ⟨σ, τ, _, _, bV, D, hmem⟩ := exists_minor_witness_adHomog (ι := ι) (by omega : 1 ≤ k)
  obtain ⟨p₀, hp₀⟩ := nonempty_genericUniqueHomogSet (ι := ι) hk
  obtain ⟨e₀, he₀⟩ := (hmem p₀).1 hp₀
  have hDe₀ : D e₀ ≠ 0 := fun h0 ↦ he₀ (by simp [h0])
  let eHomeo : HomogPolyField ι k ≃ₜ (σ → ℝ) :=
    { bV.equivFun with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap bV.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap bV.equivFun.symm.toLinearMap }
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let S : Set (σ → ℝ) := eHomeo '' U
  have hS_open : IsOpen S := (eHomeo.isOpenMap U hU)
  have hS_ne : S.Nonempty := hUne.image eHomeo
  have hS_int : (interior S).Nonempty := by rwa [hS_open.interior_eq]
  have hvan : ∀ y ∈ S, MvPolynomial.eval y (D e₀) = 0 := by
    rintro y ⟨p, hpU, rfl⟩
    change MvPolynomial.eval (bV.equivFun p) (D e₀) = 0
    by_contra hne
    have hpQ : p ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k) := (hmem p).2 ⟨e₀, hne⟩
    exact Set.eq_empty_iff_forall_notMem.1 hdisj p ⟨hpU, hpQ⟩
  exact hDe₀ (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hS_int hvan)

end GenericLocus

/-! ### Uniqueness Theorems for Nonlinear Gauge Transforms (Proposition 5 & Remark 6) -/

section Uniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniqueness of `B` from a single generic homogeneous component** (`Proposition 5`): if
`q_k(t, x) = exp(-t B) q_k(0, exp(t B) x)` holds for two matrices `B₁, B₂` and
`p_k = q_k(0, ·) ∈ Q_{k-1}` (`k ≥ 2`), then `B₁ = B₂`. -/
theorem unique_matrix_of_exp_conj {q : ℝ → (ι → ℝ) → (ι → ℝ)} {B₁ B₂ : Matrix ι ι ℝ}
    {k : ℕ} (hk : 2 ≤ k)
    (hp : homogPolyField (q 0) k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k))
    (h₁ : ∀ t x, homogTerm (q t) k x =
      NormedSpace.exp (-t • B₁) *ᵥ homogTerm (q 0) k (NormedSpace.exp (t • B₁) *ᵥ x))
    (h₂ : ∀ t x, homogTerm (q t) k x =
      NormedSpace.exp (-t • B₂) *ᵥ homogTerm (q 0) k (NormedSpace.exp (t • B₂) *ᵥ x)) :
    B₁ = B₂ := by
  have hk1 : 1 ≤ k := by omega
  have hbr1 := homogPolyField_deriv_homogTerm_zero hk1 h₁
  have hbr2 := homogPolyField_deriv_homogTerm_zero hk1 h₂
  exact unique_of_lieBracketHomog_eq hk1 hp (hbr1.symm.trans hbr2)

/-- **Normalized local uniqueness for gauge transforms with vanishing linear part**
(`Proposition 5`): if `C = 0`, `q(t, ·)` is real-analytic at `0`, `p_k ∈ Q_{k-1}` (`k ≥ 2`), and
`(A₁, f₁)`, `(A₂, f₂)` both realize `q` locally around `0` with `A₁ 0 = 1` and `A₂ 0 = 1`, then
`linearPartMatrix f₁ = linearPartMatrix f₂`, `A₁ = A₂`, and `f₁ =ᶠ[𝓝 0] f₂`. -/
theorem unique_matrix_and_curve_of_isLocalGaugeTransformAtZero
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {A₁ A₂ : ℝ → Matrix ι ι ℝ} {f₁ f₂ : (ι → ℝ) → (ι → ℝ)}
    {k : ℕ} (hk : 2 ≤ k)
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticAt ℝ (q t) 0)
    (hp : homogPolyField (q 0) k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k))
    (hA₁ : IsGaugeCurve A₁) (hA₁0 : A₁ 0 = 1) (hf₁ : AnalyticAt ℝ f₁ 0)
    (hq₁ : ∀ t, q t =ᶠ[𝓝 0] gaugeTransform A₁ f₁ t)
    (hA₂ : IsGaugeCurve A₂) (hA₂0 : A₂ 0 = 1) (hf₂ : AnalyticAt ℝ f₂ 0)
    (hq₂ : ∀ t, q t =ᶠ[𝓝 0] gaugeTransform A₂ f₂ t) :
    linearPartMatrix f₁ = linearPartMatrix f₂ ∧ A₁ = A₂ ∧ f₁ =ᶠ[𝓝 0] f₂ := by
  have extract (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
      (hA : IsGaugeCurve A) (hA0 : A 0 = 1) (hf : AnalyticAt ℝ f 0)
      (hqf : ∀ t, q t =ᶠ[𝓝 0] gaugeTransform A f t) :
      (∀ t, A t = NormedSpace.exp (-t • linearPartMatrix f)) ∧
        (∀ t x, homogTerm (q t) k x =
          NormedSpace.exp (-t • linearPartMatrix f) *ᵥ
            homogTerm (q 0) k (NormedSpace.exp (t • linearPartMatrix f) *ᵥ x)) := by
    obtain ⟨_, hlin_all, hhom_all⟩ := (gaugeTransform_eventuallyEq_iff_homogTerm hf hq).1 hqf
    obtain ⟨_, _, hhom0⟩ :=
      deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform hA0 hf (hqf 0)
    have hd : ∀ t, HasDerivAt A (0 * A t - A t * linearPartMatrix f) t := by
      simpa only [hC] using (linearPart_cond_iff_hasDerivAt hA).1 hlin_all
    have hA_exp := eq_exp_neg_smul_of_zero_linear hA0 hd
    refine ⟨hA_exp, fun t x ↦ ?_⟩
    rw [hhom_all k hk t x, hA_exp t, matrix_exp_neg_smul_inv, hhom0 k hk]
  obtain ⟨hA₁_exp, hhom₁⟩ := extract A₁ f₁ hA₁ hA₁0 hf₁ hq₁
  obtain ⟨hA₂_exp, hhom₂⟩ := extract A₂ f₂ hA₂ hA₂0 hf₂ hq₂
  have hBeq : linearPartMatrix f₁ = linearPartMatrix f₂ :=
    unique_matrix_of_exp_conj hk hp hhom₁ hhom₂
  have hAeq : A₁ = A₂ := funext fun t ↦ by rw [hA₁_exp t, hA₂_exp t, hBeq]
  have hfeq : f₁ =ᶠ[𝓝 0] f₂ := by
    have h0 := (hq₁ 0).symm.trans (hq₂ 0)
    filter_upwards [h0] with x hx
    have hx' : deriv A₁ 0 *ᵥ x + f₁ x = deriv A₁ 0 *ᵥ x + f₂ x := by
      simpa only [gaugeTransform_apply, hA₁0, hA₂0, hAeq, matrix_inv_one, Matrix.mul_one,
        Matrix.one_mulVec] using hx
    exact add_left_cancel hx'
  exact ⟨hBeq, hAeq, hfeq⟩

/-- **Normalized global uniqueness for gauge transforms with vanishing linear part**
(`Proposition 5`): if `C = 0`, `q(t, ·)` is globally real-analytic, `p_k ∈ Q_{k-1}` (`k ≥ 2`), and
`q = gaugeTransform A₁ f₁ = gaugeTransform A₂ f₂` with `A₁ 0 = 1` and `A₂ 0 = 1`, then
`linearPartMatrix f₁ = linearPartMatrix f₂`, `A₁ = A₂`, and `f₁ = f₂`. -/
theorem unique_matrix_and_field_of_isGaugeTransform
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {A₁ A₂ : ℝ → Matrix ι ι ℝ} {f₁ f₂ : (ι → ℝ) → (ι → ℝ)}
    {k : ℕ} (hk : 2 ≤ k)
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ)
    (hp : homogPolyField (q 0) k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k))
    (hA₁ : IsGaugeCurve A₁) (hA₁0 : A₁ 0 = 1) (hq₁ : q = gaugeTransform A₁ f₁)
    (hA₂ : IsGaugeCurve A₂) (hA₂0 : A₂ 0 = 1) (hq₂ : q = gaugeTransform A₂ f₂) :
    linearPartMatrix f₁ = linearPartMatrix f₂ ∧ A₁ = A₂ ∧ f₁ = f₂ := by
  have hf_an (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
      (hA0 : A 0 = 1) (hqf : q = gaugeTransform A f) : AnalyticAt ℝ f 0 := by
    have hf_eq : f = fun x ↦ q 0 x - deriv A 0 *ᵥ x := funext fun x ↦ by
      have hx := congrFun (congrFun hqf 0) x
      rw [gaugeTransform_apply, hA0, matrix_inv_one, Matrix.mul_one, Matrix.one_mulVec,
        Matrix.one_mulVec] at hx
      rw [hx]; abel
    rw [hf_eq]
    exact (hq 0 0 (mem_univ 0)).sub ((mulVecCLM (deriv A 0)).analyticAt 0)
  obtain ⟨hB, hA, hfev⟩ := unique_matrix_and_curve_of_isLocalGaugeTransformAtZero hk hC
    (fun t ↦ hq t 0 (mem_univ 0)) hp
    hA₁ hA₁0 (hf_an A₁ f₁ hA₁0 hq₁) (fun t ↦ by rw [hq₁])
    hA₂ hA₂0 (hf_an A₂ f₂ hA₂0 hq₂) (fun t ↦ by rw [hq₂])
  refine ⟨hB, hA, funext fun x ↦ ?_⟩
  have hx := congrFun (congrFun (hq₁.symm.trans hq₂) 0) x
  have hx' : deriv A₁ 0 *ᵥ x + f₁ x = deriv A₁ 0 *ᵥ x + f₂ x := by
    simpa only [gaugeTransform_apply, hA₁0, hA₂0, hA, matrix_inv_one, Matrix.mul_one,
      Matrix.one_mulVec] using hx
  exact add_left_cancel hx'

/-- **General (unnormalized) conjugacy uniqueness for gauge transforms with vanishing linear part**
(`Proposition 5`): without assuming `A_i 0 = 1`, `A_i(0) · Df_i(0) · A_i(0)⁻¹` and
`A_i(t) A_i(0)⁻¹` are uniquely determined whenever `p_k ∈ Q_{k-1}` (`k ≥ 2`). -/
theorem unique_matrix_conj_of_isGaugeTransform
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {A₁ A₂ : ℝ → Matrix ι ι ℝ} {f₁ f₂ : (ι → ℝ) → (ι → ℝ)}
    {k : ℕ} (hk : 2 ≤ k)
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ)
    (hp : homogPolyField (q 0) k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k))
    (hA₁ : IsGaugeCurve A₁) (hq₁ : q = gaugeTransform A₁ f₁)
    (hA₂ : IsGaugeCurve A₂) (hq₂ : q = gaugeTransform A₂ f₂) :
    A₁ 0 * linearPartMatrix f₁ * (A₁ 0)⁻¹ = A₂ 0 * linearPartMatrix f₂ * (A₂ 0)⁻¹ ∧
      ∀ t, A₁ t * (A₁ 0)⁻¹ = A₂ t * (A₂ 0)⁻¹ := by
  let normA (A : ℝ → Matrix ι ι ℝ) : ℝ → Matrix ι ι ℝ := fun t ↦ A t * (A 0)⁻¹
  let normF (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) : (ι → ℝ) → (ι → ℝ) :=
    fun x ↦ A 0 *ᵥ f ((A 0)⁻¹ *ᵥ x)
  have hnormGC (A : ℝ → Matrix ι ι ℝ) (hA : IsGaugeCurve A) : IsGaugeCurve (normA A) :=
    hA.mul ⟨differentiable_const _, fun _ ↦ Matrix.isUnit_nonsing_inv_iff.2 (hA.isUnit 0)⟩
  have hnorm0 (A : ℝ → Matrix ι ι ℝ) (hA : IsGaugeCurve A) : normA A 0 = 1 :=
    Matrix.mul_nonsing_inv (A 0) ((Matrix.isUnit_iff_isUnit_det (A 0)).mp (hA.isUnit 0))
  have hnormQ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) (hA : IsGaugeCurve A)
      (hqf : q = gaugeTransform A f) : q = gaugeTransform (normA A) (normF A f) := by
    rw [hqf]; exact gaugeTransform_mul_inv_zero hA f
  have hlin_conj (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
      (hA : IsGaugeCurve A) (hqf : q = gaugeTransform A f) :
      linearPartMatrix (normF A f) = A 0 * linearPartMatrix f * (A 0)⁻¹ := by
    have hf_eq : f = fun x ↦ (A 0)⁻¹ *ᵥ (q 0 (A 0 *ᵥ x) - deriv A 0 *ᵥ x) := funext fun x ↦ by
      have hx := congrFun (congrFun hqf 0) (A 0 *ᵥ x)
      have hinvL : (A 0)⁻¹ * A 0 = 1 :=
        Matrix.nonsing_inv_mul (A 0) ((Matrix.isUnit_iff_isUnit_det (A 0)).mp (hA.isUnit 0))
      rw [gaugeTransform_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        hinvL, Matrix.mul_one, Matrix.one_mulVec] at hx
      calc f x = ((A 0)⁻¹ * A 0) *ᵥ f x := by rw [hinvL, Matrix.one_mulVec]
        _ = (A 0)⁻¹ *ᵥ (q 0 (A 0 *ᵥ x) - deriv A 0 *ᵥ x) := by
            rw [hx, Matrix.mulVec_sub, Matrix.mulVec_add, add_sub_cancel_left, Matrix.mulVec_mulVec]
    have hf_diff : DifferentiableAt ℝ f 0 := by
      rw [hf_eq]
      have hq0_diff : DifferentiableAt ℝ (q 0) (mulVecCLM (A 0) 0) :=
        (hq 0 (mulVecCLM (A 0) 0) (mem_univ _)).differentiableAt
      exact (mulVecCLM (A 0)⁻¹).differentiableAt.comp 0
        ((hq0_diff.comp 0 (mulVecCLM (A 0)).differentiableAt).sub
          (mulVecCLM (deriv A 0)).differentiableAt)
    have hf0 : HasFDerivAt f (fderiv ℝ f 0) ((mulVecCLM (A 0)⁻¹) 0) := by
      simpa only [map_zero] using hf_diff.hasFDerivAt
    have hnf : HasFDerivAt (normF A f)
        ((mulVecCLM (A 0)).comp ((fderiv ℝ f 0).comp (mulVecCLM (A 0)⁻¹))) 0 :=
      (mulVecCLM (A 0)).hasFDerivAt.comp 0 (hf0.comp 0 (mulVecCLM (A 0)⁻¹).hasFDerivAt)
    ext i j
    have hmul : (linearPartMatrix (normF A f) *ᵥ Pi.single j 1) i =
        ((A 0 * linearPartMatrix f * (A 0)⁻¹) *ᵥ Pi.single j 1) i := by
      rw [linearPartMatrix_mulVec, hnf.fderiv]
      simp only [ContinuousLinearMap.comp_apply, mulVecCLM_apply, ← linearPartMatrix_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    simpa [Matrix.mulVec_single] using hmul
  obtain ⟨hB, hA, _⟩ := unique_matrix_and_field_of_isGaugeTransform hk hC hq hp
    (hnormGC A₁ hA₁) (hnorm0 A₁ hA₁) (hnormQ A₁ f₁ hA₁ hq₁)
    (hnormGC A₂ hA₂) (hnorm0 A₂ hA₂) (hnormQ A₂ f₂ hA₂ hq₂)
  rw [hlin_conj A₁ f₁ hA₁ hq₁, hlin_conj A₂ f₂ hA₂ hq₂] at hB
  exact ⟨hB, fun t ↦ congrFun hA t⟩

/-- **Complete determination of the nonautonomous system (`Remark 6`)**: if `q₁, q₂` are
real-analytic gauge transforms with vanishing linear part, identical initial vector field
`q₁ 0 = q₂ 0`, and identical degree-`k` component `homogTerm (q₁ t) k = homogTerm (q₂ t) k` for
some `k ≥ 2` with `homogPolyField (q₁ 0) k ∈ Q_{k-1}`, then `q₁ = q₂`. -/
theorem eq_of_isGaugeTransform_of_homogTerm_eq_generic
    {q₁ q₂ : ℝ → (ι → ℝ) → (ι → ℝ)} {k : ℕ} (hk : 2 ≤ k)
    (hC₁ : ∀ t, linearPartMatrix (q₁ t) = 0) (hq₁ : ∀ t, AnalyticOnNhd ℝ (q₁ t) Set.univ)
    (hC₂ : ∀ t, linearPartMatrix (q₂ t) = 0) (hq₂ : ∀ t, AnalyticOnNhd ℝ (q₂ t) Set.univ)
    (hinit : q₁ 0 = q₂ 0)
    (hp : homogPolyField (q₁ 0) k ∈ genericUniqueHomogSet ι (by omega : 1 ≤ k))
    (hk_eq : ∀ t x, homogTerm (q₁ t) k x = homogTerm (q₂ t) k x)
    (hgt₁ : IsGaugeTransform q₁) (hgt₂ : IsGaugeTransform q₂) :
    q₁ = q₂ := by
  obtain ⟨B₁, hc₁, hhom₁⟩ := (isGaugeTransform_iff_of_linearPartMatrix_eq_zero hC₁ hq₁).1 hgt₁
  obtain ⟨B₂, hc₂, hhom₂⟩ := (isGaugeTransform_iff_of_linearPartMatrix_eq_zero hC₂ hq₂).1 hgt₂
  have hhom₂' : ∀ t x, homogTerm (q₁ t) k x =
      NormedSpace.exp (-t • B₂) *ᵥ homogTerm (q₁ 0) k (NormedSpace.exp (t • B₂) *ᵥ x) := by
    intro t x
    rw [hk_eq t x, hhom₂ k hk t x, hinit]
  have hBeq : B₁ = B₂ := unique_matrix_of_exp_conj hk hp (hhom₁ k hk) hhom₂'
  funext t
  refine (eq_iff_forall_homogTerm_eq_of_analyticOnNhd (hq₁ t) (hq₂ t)).2 fun j x ↦ ?_
  rcases j with _ | _ | m
  · simp only [homogTerm_zero, hc₁ t, hc₂ t, hinit, hBeq]
  · rw [homogTerm_one_eq_linearPartMatrix, homogTerm_one_eq_linearPartMatrix, hC₁ t, hC₂ t]
  · rw [hhom₁ (m + 2) (by omega) t x, hhom₂ (m + 2) (by omega) t x, hinit, hBeq]

end Uniqueness

end Papers.arxiv_2506_07189
