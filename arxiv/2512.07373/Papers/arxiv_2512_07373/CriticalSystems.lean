module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic

/-!
# Critical Systems, Signed Discriminants, and Affine/Scaling Invariance

Foundational definitions and invariance theorems for critical systems, positive singular zeros,
signed discriminants, affine exponent transformations, lower-dimensional support reductions, and
positive coordinate rescalings of signomials, formalized under standard Lean axioms:

- **Differential operators and singular zeros**: `jacobianMatrix`, `hessianMatrix`, `toricGrad`,
  Fréchet derivative `hasFDerivAt_evalSignomial`, `IsPosSingularZero`, `posSingSet`,
  `mem_posSingSet_iff_fderiv_eq_zero`, and bridges to `Signomial.IsPositiveSingularZero`.
- **Critical systems and discriminants**: `critMatrix`, `critSystem`,
  `critSystem_eq_critMatrix_mulVec`, `posIncidenceVariety`, `signedDiscriminant`,
  `complexToricGrad`, `complexSingSet`, `complexLaurentOfCoeff`, and `complexADiscriminant`.
- **Affine, lower-dimensional, and scaling invariance**: `transformSignomial`,
  `posSingSetTransformEquiv`, `posSingSet_transformSignomial_nonempty_iff`,
  `isCopositive_transformSignomial_iff`, `reindexCoeff`, `mem_signedDiscriminant_image_iff`,
  `embedFinLE`, `projFinLE`, `embedSignomial`, `projectSignomial`,
  `exists_affineEquiv_coord_zero_of_supportDim`, `scaleSignomial`,
  `one_mem_posSingSet_scaleSignomial_iff`, and `one_mem_posSingSet_iff_of_hasSignedSupport`.

## Main declarations

- `Papers.arxiv_2512_07373.jacobianMatrix`, `Papers.arxiv_2512_07373.hessianMatrix`,
  `Papers.arxiv_2512_07373.toricGrad`, `Papers.arxiv_2512_07373.posSingSet`.
- `Papers.arxiv_2512_07373.critMatrix`, `Papers.arxiv_2512_07373.critSystem`,
  `Papers.arxiv_2512_07373.posIncidenceVariety`, `Papers.arxiv_2512_07373.signedDiscriminant`,
  `Papers.arxiv_2512_07373.complexSingSet`, `Papers.arxiv_2512_07373.complexADiscriminant`.
- `Papers.arxiv_2512_07373.transformSignomial`,
  `Papers.arxiv_2512_07373.posSingSet_transformSignomial_nonempty_iff`,
  `Papers.arxiv_2512_07373.isCopositive_transformSignomial_iff`,
  `Papers.arxiv_2512_07373.mem_signedDiscriminant_image_iff`,
  `Papers.arxiv_2512_07373.exists_affineEquiv_coord_zero_of_supportDim`,
  `Papers.arxiv_2512_07373.projectSignomial`, `Papers.arxiv_2512_07373.scaleSignomial`,
  `Papers.arxiv_2512_07373.one_mem_posSingSet_iff_of_hasSignedSupport`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`, updated
2026-07-07).

- Eq. (2.5), Eq. (2.8):
  `toricGrad`, `IsPosSingularZero`, `posSingSet`, `critMatrix`, `critSystem`,
  `posIncidenceVariety`, `signedDiscriminant`, `complexSingSet`, `complexADiscriminant`.
- Lemma 2.7,
  Remark 2.8:
  `transformSignomial`, `posSingSet_transformSignomial_nonempty_iff`,
  `isCopositive_transformSignomial_iff`, `mem_signedDiscriminant_image_iff`,
  `exists_affineEquiv_coord_zero_of_supportDim`, `projectSignomial`.
- Remark 3.8:
  `scaleSignomial`, `one_mem_posSingSet_scaleSignomial_iff`,
  `one_mem_posSingSet_iff_of_hasSignedSupport`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section CriticalSystemsAndInvariance

/-- Calculus Jacobian matrix $J_G(x) \in \mathbb{R}^{k \times m}$ of a map
$G \colon \mathbb{R}^m \to \mathbb{R}^k$ at $x$. -/
noncomputable def jacobianMatrix {m k : ℕ} (G : (Fin m → ℝ) → (Fin k → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1)

theorem jacobianMatrix_def {m k : ℕ} (G : (Fin m → ℝ) → (Fin k → ℝ)) (x : Fin m → ℝ) :
    jacobianMatrix G x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1) := by rfl

@[simp, grind =]
theorem jacobianMatrix_apply {m k : ℕ} (G : (Fin m → ℝ) → (Fin k → ℝ)) (x : Fin m → ℝ)
    (i : Fin k) (j : Fin m) :
    jacobianMatrix G x i j = fderiv ℝ (fun y ↦ G y i) x (Pi.single j 1) := by rfl

/-- Calculus Hessian matrix $\mathrm{Hess}(F)(x) \in \mathbb{R}^{n \times n}$ of a scalar function
$F \colon \mathbb{R}^n \to \mathbb{R}$ at $x$. -/
noncomputable def hessianMatrix {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1)

theorem hessianMatrix_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    hessianMatrix F x =
      Matrix.of fun i j ↦
        fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1) := by rfl

@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    hessianMatrix F x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ F y (Pi.single j 1)) x (Pi.single i 1) := by rfl

/-- Toric gradient
$(x_1 \frac{\partial f}{\partial x_1}(x), \dots, x_n \frac{\partial f}{\partial x_n}(x))$
of a signomial $f$ at $x \in \mathbb{R}^n$. -/
noncomputable def toricGrad {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  f.sum fun a coeff ↦ coeff * a i * Signomial.monomialRpow a x

theorem toricGrad_def {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad f x i = f.sum fun a coeff ↦ coeff * a i * Signomial.monomialRpow a x := by rfl

theorem toricGrad_eq_sum_support {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad f x i = ∑ a ∈ f.support, f a * a i * Signomial.monomialRpow a x := by rfl

@[simp]
theorem toricGrad_zero {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (0 : RealSignomial n) x i = 0 := by simp [toricGrad]

@[simp]
theorem toricGrad_single {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (Finsupp.single a c) x i = c * a i * Signomial.monomialRpow a x := by simp [toricGrad]

theorem toricGrad_add {n : ℕ} (f g : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (f + g) x i = toricGrad f x i + toricGrad g x i :=
  Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

theorem toricGrad_smul {n : ℕ} (r : ℝ) (f : RealSignomial n) (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (r • f) x i = r * toricGrad f x i := by
  rw [toricGrad_def, Finsupp.sum_smul_index (fun _ ↦ by ring)]
  rw [toricGrad_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change r * f a * a i * Signomial.monomialRpow a x = r * (f a * a i * Signomial.monomialRpow a x)
  ring

theorem toricGrad_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (q : ι → RealSignomial n)
    (x : Fin n → ℝ) (i : Fin n) :
    toricGrad (∑ j ∈ s, q j) x i = ∑ j ∈ s, toricGrad (q j) x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, toricGrad_add, ih, Finset.sum_insert hnot]

private lemma hasFDerivAt_rpowMonomial {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    HasFDerivAt (Signomial.monomialRpow a)
      (∑ i : Fin n, (a i * (x i)⁻¹ * Signomial.monomialRpow a x) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  classical
  have hlog : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ a i * Real.log (y i))
      ((a i * (x i)⁻¹) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := fun i ↦ by
    have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) x :=
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have h1 :=
      (Real.hasDerivAt_log (Signomial.mem_posOrthant_iff.mp hx i).ne').comp_hasFDerivAt x hproj
    refine (h1.const_mul (a i)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ i : Fin n, a i * Real.log (y i))
      (∑ i : Fin n, (a i * (x i)⁻¹) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hlog i
  have hexp := (Real.hasDerivAt_exp (∑ i : Fin n, a i * Real.log (x i))).comp_hasFDerivAt x hsum
  have heq_nhds : Signomial.monomialRpow a =ᶠ[𝓝 x]
      fun y : Fin n → ℝ ↦ Real.exp (∑ i : Fin n, a i * Real.log (y i)) := by
    filter_upwards [(Signomial.isOpen_posOrthant n).mem_nhds hx] with y hy
    simpa only [coordLog_apply] using monomialRpow_eq_exp_coordLog a hy
  refine (hexp.congr_of_eventuallyEq heq_nhds).congr_fderiv ?_
  ext v
  rw [monomialRpow_eq_exp_coordLog a hx]
  simp only [coordLog_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fréchet derivative of `evalSignomial f` on $\mathbb{R}^n_{>0}$. -/
theorem hasFDerivAt_evalSignomial {n : ℕ} (f : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    HasFDerivAt (evalSignomial f)
      (∑ i : Fin n, ((x i)⁻¹ * toricGrad f x i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  classical
  have hterm : ∀ a ∈ f.support, HasFDerivAt (fun y ↦ f a * Signomial.monomialRpow a y)
      (∑ i : Fin n, (f a * a i * (x i)⁻¹ * Signomial.monomialRpow a x) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    fun a _ ↦ by
      refine ((hasFDerivAt_rpowMonomial a hx).const_mul (f a)).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
        Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum := HasFDerivAt.sum hterm
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp [evalSignomial_eq_sum_support]
  · ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, toricGrad_eq_sum_support,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

theorem fderiv_evalSignomial_single_mul {n : ℕ} (f : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) (i : Fin n) :
    x i * fderiv ℝ (evalSignomial f) x (Pi.single i 1) = toricGrad f x i := by
  classical
  have hfd := (hasFDerivAt_evalSignomial f hx).fderiv
  rw [hfd]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [mul_inv_cancel_left₀ (Signomial.mem_posOrthant_iff.mp hx i).ne']

theorem deriv_evalSignomial_update_mul {n : ℕ} (f : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) (i : Fin n) :
    x i * deriv (fun t : ℝ ↦ evalSignomial f (Function.update x i t)) (x i) =
      toricGrad f x i := by
  classical
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i 1) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hij : j = i
    · subst hij
      simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
    · simpa [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (x i) (x j)
  have hcomp := (hasFDerivAt_evalSignomial f
    (by simpa [Function.update_self] using hx)).comp_hasDerivAt (x i) hupd
  have hderiv : deriv (fun t : ℝ ↦ evalSignomial f (Function.update x i t)) (x i) =
      fderiv ℝ (evalSignomial f) x (Pi.single i 1) := by
    change deriv (evalSignomial f ∘ fun t : ℝ ↦ Function.update x i t) (x i) = _
    rw [hcomp.deriv, (hasFDerivAt_evalSignomial f hx).fderiv]
    simp
  rw [hderiv]
  exact fderiv_evalSignomial_single_mul f hx i

/-- A point $x \in \mathbb{R}^n$ is a **positive singular zero** of $f \in \mathcal{S}_n$ if
$x \in \mathbb{R}^n_{>0}$, $f(x) = 0$, and $x_i \frac{\partial f}{\partial x_i}(x) = 0$
for all $i$. -/
def IsPosSingularZero {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) : Prop :=
  x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 ∧ ∀ i : Fin n, toricGrad f x i = 0

theorem isPosSingularZero_def {n : ℕ} (f : RealSignomial n) (x : Fin n → ℝ) :
    IsPosSingularZero f x =
      (x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 ∧
        ∀ i : Fin n, toricGrad f x i = 0) := by rfl

@[simp, grind =]
theorem isPosSingularZero_iff {n : ℕ} {f : RealSignomial n} {x : Fin n → ℝ} :
    IsPosSingularZero f x ↔
      x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 ∧
        ∀ i : Fin n, toricGrad f x i = 0 := Iff.rfl

/-- Set of positive singular zeros $\mathrm{Sing}_{>0}(f) \subseteq \mathbb{R}^n_{>0}$. -/
def posSingSet {n : ℕ} (f : RealSignomial n) : Set (Fin n → ℝ) := {x | IsPosSingularZero f x}

theorem posSingSet_def {n : ℕ} (f : RealSignomial n) :
    posSingSet f = {x | IsPosSingularZero f x} := by rfl

@[simp, grind =]
theorem mem_posSingSet_iff {n : ℕ} {f : RealSignomial n} {x : Fin n → ℝ} :
    x ∈ posSingSet f ↔
      x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 ∧
        ∀ i : Fin n, toricGrad f x i = 0 := Iff.rfl

theorem posSingSet_subset_posZeroSet {n : ℕ} (f : RealSignomial n) :
    posSingSet f ⊆ posZeroSet f := fun _ hx ↦ mem_posZeroSet_iff.mpr ⟨hx.1, hx.2.1⟩

theorem posSingSet_subset_posOrthant {n : ℕ} (f : RealSignomial n) :
    posSingSet f ⊆ Signomial.posOrthant n := fun _ hx ↦ hx.1

theorem mem_posSingSet_iff_fderiv_eq_zero {n : ℕ} {f : RealSignomial n} {x : Fin n → ℝ} :
    x ∈ posSingSet f ↔
      x ∈ Signomial.posOrthant n ∧ evalSignomial f x = 0 ∧ fderiv ℝ (evalSignomial f) x = 0 := by
  refine and_congr_right fun hx ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hgrad
    ext v
    rw [← Finset.univ_sum_single v, map_sum]
    change ∑ i : Fin n, fderiv ℝ (evalSignomial f) x (Pi.single i (v i)) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpi : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
      ext j; by_cases hij : j = i <;> simp [hij]
    rw [hpi, map_smul, smul_eq_mul]
    have hmul := fderiv_evalSignomial_single_mul f hx i
    rw [hgrad i] at hmul
    exact mul_eq_zero.mpr
      (Or.inr ((mul_eq_zero.mp hmul).resolve_left (Signomial.mem_posOrthant_iff.mp hx i).ne'))
  · intro hfderiv i
    rw [← fderiv_evalSignomial_single_mul f hx i, hfderiv]
    simp

/-- Matrix $C = \hat{A}\,\mathrm{diag}(\sigma) \in \mathbb{R}^{(n+1) \times \#\mathcal{A}}$ of the
critical system of $(\mathcal{A}_+, \mathcal{A}_-)$. -/
noncomputable def critMatrix {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) : Matrix (Fin (n + 1)) ↑(Apos ∪ Aneg) ℝ :=
  Matrix.of fun k a ↦ Fin.cases (1 : ℝ) (fun i ↦ a.1 i) k * signVec Apos Aneg a

theorem critMatrix_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    critMatrix Apos Aneg =
      Matrix.of fun k a ↦ Fin.cases (1 : ℝ) (fun i ↦ a.1 i) k * signVec Apos Aneg a := by rfl

/-- Critical system $F(c, x) = (f_c(x), x_1 \partial_1 f_c(x), \dots, x_n \partial_n f_c(x))
\in \mathbb{R}^{n+1}$ associated with $(\mathcal{A}_+, \mathcal{A}_-)$. -/
noncomputable def critSystem {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.cons (evalSignomial (signomialOfNonsigned Apos Aneg c) x)
    (toricGrad (signomialOfNonsigned Apos Aneg c) x)

theorem critSystem_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    critSystem Apos Aneg c x =
      Fin.cons (evalSignomial (signomialOfNonsigned Apos Aneg c) x)
        (toricGrad (signomialOfNonsigned Apos Aneg c) x) := by rfl

@[simp]
theorem critSystem_zero {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    critSystem Apos Aneg c x 0 = evalSignomial (signomialOfNonsigned Apos Aneg c) x := by rfl

@[simp]
theorem critSystem_succ {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    critSystem Apos Aneg c x i.succ = toricGrad (signomialOfNonsigned Apos Aneg c) x i := by rfl

/-- Matrix-vector representation $F(c, x) = C (c \star x^A)$ of `critSystem`. -/
theorem critSystem_eq_critMatrix_mulVec {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    critSystem Apos Aneg c x =
      critMatrix Apos Aneg *ᵥ fun a : ↑(Apos ∪ Aneg) ↦ c a * Signomial.monomialRpow a.1 x := by
  ext k
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · simp only [critSystem_zero, signomialOfNonsigned_def, evalSignomial_finset_sum,
      evalSignomial_single, critMatrix_def]
    rw [Matrix.mulVec]
    change ∑ a, _ = ∑ a, _
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [Matrix.of_apply]; ring
  · simp only [critSystem_succ, signomialOfNonsigned_def, toricGrad_finset_sum,
      toricGrad_single, critMatrix_def]
    rw [Matrix.mulVec]
    change ∑ a, _ = ∑ a, _
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [Matrix.of_apply]; ring

theorem critSystem_eq_zero_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ} {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    critSystem Apos Aneg c x = 0 ↔ x ∈ posSingSet (signomialOfNonsigned Apos Aneg c) := by
  rw [funext_iff, Fin.forall_fin_succ, mem_posSingSet_iff]
  simp [hx]

/-- Positive incidence variety $\mathcal{I}_{>0}(\mathcal{A}_+, \mathcal{A}_-) =
\{(c, x) \in \mathbb{R}^{\mathcal{A}}_{>0} \times \mathbb{R}^n_{>0} \mid F(c, x) = 0\}$. -/
def posIncidenceVariety {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) : Set ((↑(Apos ∪ Aneg) → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧ p.2 ∈ Signomial.posOrthant n ∧
    critSystem Apos Aneg p.1 p.2 = 0}

theorem posIncidenceVariety_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    posIncidenceVariety Apos Aneg =
      {p | p.1 ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧ p.2 ∈ Signomial.posOrthant n ∧
        critSystem Apos Aneg p.1 p.2 = 0} := by rfl

@[simp, grind =]
theorem mem_posIncidenceVariety_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {p : (↑(Apos ∪ Aneg) → ℝ) × (Fin n → ℝ)} :
    p ∈ posIncidenceVariety Apos Aneg ↔
      p.1 ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧ p.2 ∈ Signomial.posOrthant n ∧
        critSystem Apos Aneg p.1 p.2 = 0 := Iff.rfl

/-- Signed $(\mathcal{A}_+, \mathcal{A}_-)$-discriminant
$\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-) =
\pi(\mathcal{I}_{>0}(\mathcal{A}_+, \mathcal{A}_-))$. -/
def signedDiscriminant {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) : Set (↑(Apos ∪ Aneg) → ℝ) :=
  Prod.fst '' posIncidenceVariety Apos Aneg

theorem signedDiscriminant_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    signedDiscriminant Apos Aneg = Prod.fst '' posIncidenceVariety Apos Aneg := by rfl

@[simp, grind =]
theorem mem_signedDiscriminant_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ} :
    c ∈ signedDiscriminant Apos Aneg ↔
      c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧
        (posSingSet (signomialOfNonsigned Apos Aneg c)).Nonempty := by
  simp only [signedDiscriminant_def, Set.mem_image, Prod.exists, mem_posIncidenceVariety_iff]
  constructor
  · rintro ⟨c', x, ⟨hc', hx, hcrit⟩, rfl⟩
    exact ⟨hc', x, (critSystem_eq_zero_iff hx).mp hcrit⟩
  · rintro ⟨hc, x, hx⟩
    exact ⟨c, x, ⟨hc, hx.1, (critSystem_eq_zero_iff hx.1).mpr hx⟩, rfl⟩

/-- Complex toric gradient $(z_1 \frac{\partial p}{\partial z_1}(z), \dots,
z_n \frac{\partial p}{\partial z_n}(z))$ of a complex Laurent polynomial $p$. -/
noncomputable def complexToricGrad {n : ℕ} (p : LaurentPoly n ℂ) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  p.coeff.sum fun a coeff ↦ coeff * (a i : ℂ) * complexMonomial a z

theorem complexToricGrad_def {n : ℕ} (p : LaurentPoly n ℂ) (z : Fin n → ℂ) (i : Fin n) :
    complexToricGrad p z i =
      p.coeff.sum fun a coeff ↦ coeff * (a i : ℂ) * complexMonomial a z := by rfl

/-- Set of complex singular zeros $\mathrm{Sing}(p) \subseteq (\mathbb{C}^*)^n$ of a complex Laurent
polynomial $p$. -/
def complexSingSet {n : ℕ} (p : LaurentPoly n ℂ) : Set (Fin n → ℂ) :=
  {z ∈ complexTorus n | evalComplexLaurent p z = 0 ∧ ∀ i : Fin n, complexToricGrad p z i = 0}

theorem complexSingSet_def {n : ℕ} (p : LaurentPoly n ℂ) :
    complexSingSet p =
      {z ∈ complexTorus n | evalComplexLaurent p z = 0 ∧
        ∀ i : Fin n, complexToricGrad p z i = 0} := by rfl

@[simp, grind =]
theorem mem_complexSingSet_iff {n : ℕ} {p : LaurentPoly n ℂ} {z : Fin n → ℂ} :
    z ∈ complexSingSet p ↔
      z ∈ complexTorus n ∧ evalComplexLaurent p z = 0 ∧
        ∀ i : Fin n, complexToricGrad p z i = 0 := Iff.rfl

/-- Complex Laurent polynomial $\sum_{a \in \mathcal{A}} c_a z^a$ with support contained in
$\mathcal{A} \subseteq \mathbb{Z}^n$. -/
noncomputable def complexLaurentOfCoeff {n : ℕ} (A : Finset (Fin n → ℤ)) (c : ↑A → ℂ) :
    LaurentPoly n ℂ :=
  ∑ a : ↑A, AddMonoidAlgebra.single a.1 (c a)

theorem complexLaurentOfCoeff_def {n : ℕ} (A : Finset (Fin n → ℤ)) (c : ↑A → ℂ) :
    complexLaurentOfCoeff A c = ∑ a : ↑A, AddMonoidAlgebra.single a.1 (c a) := by rfl

/-- Classical $\mathcal{A}$-discriminant variety
$\nabla_{\mathbb{C}}(\mathcal{A}) = \mathrm{Zar}\{c \in \mathbb{C}^{\mathcal{A}} \mid
\mathrm{Sing}(\sum_{a \in \mathcal{A}} c_a z^a) \neq \varnothing\}$. -/
noncomputable def complexADiscriminant {n : ℕ} (A : Finset (Fin n → ℤ)) : Set (↑A → ℂ) :=
  MvPolynomial.zariskiClosure ℂ {c : ↑A → ℂ | (complexSingSet (complexLaurentOfCoeff A c)).Nonempty}

theorem complexADiscriminant_def {n : ℕ} (A : Finset (Fin n → ℤ)) :
    complexADiscriminant A =
      MvPolynomial.zariskiClosure ℂ
        {c : ↑A → ℂ | (complexSingSet (complexLaurentOfCoeff A c)).Nonempty} := by rfl

/-- RealSignomial $f^{(\psi)} = \sum_{a} f(a) x^{\psi(a)}$ obtained by applying an invertible affine
transformation $\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}} \mathbb{R}^n$ to the exponents of
$f$. -/
noncomputable def transformSignomial {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) : RealSignomial n :=
  f.mapDomain ψ

theorem transformSignomial_def {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (f : RealSignomial n) :
    transformSignomial ψ f = f.mapDomain ψ := by rfl

theorem transformSignomial_apply_image {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) (a : Fin n → ℝ) :
    transformSignomial ψ f (ψ a) = f a :=
  Finsupp.mapDomain_apply_of_injective ψ.injective f a

@[simp]
theorem transformSignomial_apply {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) (b : Fin n → ℝ) :
    transformSignomial ψ f b = f (ψ.symm b) := by
  conv_lhs => rw [← ψ.apply_symm_apply b]
  exact transformSignomial_apply_image ψ f (ψ.symm b)

theorem transformSignomial_add {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (f g : RealSignomial n) :
    transformSignomial ψ (f + g) = transformSignomial ψ f + transformSignomial ψ g :=
  Finsupp.mapDomain_add

theorem transformSignomial_smul {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (r : ℝ) (f : RealSignomial n) :
    transformSignomial ψ (r • f) = r • transformSignomial ψ f :=
  Finsupp.mapDomain_smul r f

theorem transformSignomial_finset_sum {n : ℕ} {ι : Type*} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (s : Finset ι) (q : ι → RealSignomial n) :
    transformSignomial ψ (∑ i ∈ s, q i) = ∑ i ∈ s, transformSignomial ψ (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [transformSignomial_def]
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, transformSignomial_add, ih, Finset.sum_insert hnot]

@[simp]
theorem transformSignomial_symm_cancel {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) :
    transformSignomial ψ.symm (transformSignomial ψ f) = f := by
  ext a; simp

@[simp]
theorem posSupport_transformSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (f : RealSignomial n) :
    posSupport (transformSignomial ψ f) = (posSupport f).image ψ := by
  ext b
  simp only [mem_posSupport_iff, transformSignomial_apply, Finset.mem_image]
  exact ⟨fun h ↦ ⟨ψ.symm b, h, ψ.apply_symm_apply b⟩,
    fun ⟨a, ha, hab⟩ ↦ by rwa [← hab, ψ.symm_apply_apply]⟩

@[simp]
theorem negSupport_transformSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (f : RealSignomial n) :
    negSupport (transformSignomial ψ f) = (negSupport f).image ψ := by
  ext b
  simp only [mem_negSupport_iff, transformSignomial_apply, Finset.mem_image]
  exact ⟨fun h ↦ ⟨ψ.symm b, h, ψ.apply_symm_apply b⟩,
    fun ⟨a, ha, hab⟩ ↦ by rwa [← hab, ψ.symm_apply_apply]⟩

@[simp]
theorem hasSignedSupport_transformSignomial_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)} :
    HasSignedSupport (transformSignomial ψ f) (Apos.image ψ) (Aneg.image ψ) ↔
      HasSignedSupport f Apos Aneg := by
  simp only [hasSignedSupport_def, posSupport_transformSignomial, negSupport_transformSignomial,
    Finset.image_inj ψ.injective]

/-- Linear-part matrix $M \in \mathbb{R}^{n \times n}$ of an affine equivalence
$\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}} \mathbb{R}^n$. -/
noncomputable def affineLinearMatrix {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ψ.linear.toLinearMap

private lemma affineEquiv_eq_mulVec_add {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (a : Fin n → ℝ) :
    ψ a = affineLinearMatrix ψ *ᵥ a + ψ 0 := by
  have h := ψ.toAffineMap.map_vadd 0 a
  simpa [vadd_eq_add, affineLinearMatrix, LinearMap.toMatrix'_mulVec, add_comm] using h

private lemma affineLinearMatrix_mul_symm {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    affineLinearMatrix ψ * affineLinearMatrix ψ.symm = 1 := by
  rw [affineLinearMatrix, affineLinearMatrix, ← LinearMap.toMatrix'_comp]
  have hcomp : ψ.linear.toLinearMap.comp ψ.symm.linear.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    exact LinearEquiv.apply_symm_apply ψ.linear x
  rw [hcomp, LinearMap.toMatrix'_id]

private lemma affineLinearMatrix_symm_mul {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) :
    affineLinearMatrix ψ.symm * affineLinearMatrix ψ = 1 := by
  rw [affineLinearMatrix, affineLinearMatrix, ← LinearMap.toMatrix'_comp]
  have hcomp : ψ.symm.linear.toLinearMap.comp ψ.linear.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    exact LinearEquiv.symm_apply_apply ψ.linear x
  rw [hcomp, LinearMap.toMatrix'_id]

private lemma evalSignomial_transformSignomial {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    evalSignomial (transformSignomial ψ f) x =
      Signomial.monomialRpow (ψ 0) x * evalSignomial f (monomialMap (affineLinearMatrix ψ) x) := by
  rw [evalSignomial_def, transformSignomial_def,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    evalSignomial_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [affineEquiv_eq_mulVec_add ψ a, monomialRpow_mulVec_add _ _ _ hx]
  ring

private lemma toricGrad_transformSignomial {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) (i : Fin n) :
    toricGrad (transformSignomial ψ f) x i =
      (ψ 0) i * evalSignomial (transformSignomial ψ f) x +
        Signomial.monomialRpow (ψ 0) x *
          (affineLinearMatrix ψ *ᵥ toricGrad f (monomialMap (affineLinearMatrix ψ) x)) i := by
  rw [evalSignomial_transformSignomial ψ f hx, toricGrad_def, transformSignomial_def,
    Finsupp.sum_mapDomain_index (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
    evalSignomial_def, Finsupp.sum, Finsupp.sum]
  simp only [Matrix.mulVec, dotProduct, toricGrad_def, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := f.support), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [affineEquiv_eq_mulVec_add ψ a, monomialRpow_mulVec_add _ _ _ hx]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  set p := Signomial.monomialRpow (ψ 0) x *
    Signomial.monomialRpow a (monomialMap (affineLinearMatrix ψ) x)
  calc f a * ((∑ j : Fin n, affineLinearMatrix ψ i j * a j) + ψ 0 i) * p
      = f a * (∑ j : Fin n, affineLinearMatrix ψ i j * a j) * p + f a * ψ 0 i * p := by ring
    _ = (∑ j : Fin n, Signomial.monomialRpow (ψ 0) x * (affineLinearMatrix ψ i j *
          (f a * a j * Signomial.monomialRpow a (monomialMap (affineLinearMatrix ψ) x)))) +
          ψ 0 i * (Signomial.monomialRpow (ψ 0) x *
            (f a * Signomial.monomialRpow a (monomialMap (affineLinearMatrix ψ) x))) := by
          congr 1
          · rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by dsimp [p]; ring
          · dsimp [p]; ring
    _ = ψ 0 i * (Signomial.monomialRpow (ψ 0) x *
          (f a * Signomial.monomialRpow a (monomialMap (affineLinearMatrix ψ) x))) +
          ∑ j : Fin n, Signomial.monomialRpow (ψ 0) x * (affineLinearMatrix ψ i j *
            (f a * a j * Signomial.monomialRpow a (monomialMap (affineLinearMatrix ψ) x))) :=
        add_comm _ _

theorem mem_posSingSet_transformSignomial_iff {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {f : RealSignomial n} {x : Fin n → ℝ} :
    x ∈ posSingSet (transformSignomial ψ f) ↔
      x ∈ Signomial.posOrthant n ∧ monomialMap (affineLinearMatrix ψ) x ∈ posSingSet f := by
  refine ⟨fun ⟨hx, heval, hgrad⟩ ↦ ⟨hx, monomialMap_mem_posOrthant _ hx, ?_, ?_⟩,
    fun ⟨hx, _, heval, hgrad⟩ ↦ ⟨hx, ?_, fun i ↦ ?_⟩⟩
  · have h := evalSignomial_transformSignomial ψ f hx
    rw [heval] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Signomial.monomialRpow_pos (ψ 0) hx).ne'
  · have hmv : affineLinearMatrix ψ *ᵥ toricGrad f (monomialMap (affineLinearMatrix ψ) x) = 0 := by
      ext i
      have hi := toricGrad_transformSignomial ψ f hx i
      rw [hgrad i, heval, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_left (Signomial.monomialRpow_pos (ψ 0) hx).ne'
    have hinv := congrArg (affineLinearMatrix ψ.symm *ᵥ ·) hmv
    rw [Matrix.mulVec_mulVec, affineLinearMatrix_symm_mul ψ, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact fun j ↦ congrFun hinv j
  · rw [evalSignomial_transformSignomial ψ f hx, heval, mul_zero]
  · have hev0 : evalSignomial (transformSignomial ψ f) x = 0 := by
      rw [evalSignomial_transformSignomial ψ f hx, heval, mul_zero]
    rw [toricGrad_transformSignomial ψ f hx i, hev0, mul_zero, zero_add,
      show toricGrad f (monomialMap (affineLinearMatrix ψ) x) = 0 from funext hgrad,
      Matrix.mulVec_zero, Pi.zero_apply, mul_zero]

/-- Explicit bijection $\mathrm{Sing}_{>0}(f^{(\psi)}) \simeq \mathrm{Sing}_{>0}(f)$ induced by the
monomial automorphism $x \mapsto x^M$. -/
noncomputable def posSingSetTransformEquiv {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) :
    posSingSet (transformSignomial ψ f) ≃ posSingSet f where
  toFun x := ⟨monomialMap (affineLinearMatrix ψ) x.1,
    ((mem_posSingSet_transformSignomial_iff ψ).mp x.2).2⟩
  invFun y := ⟨monomialMap (affineLinearMatrix ψ.symm) y.1, by
    rw [mem_posSingSet_transformSignomial_iff ψ]
    refine ⟨monomialMap_mem_posOrthant _ y.2.1, ?_⟩
    rw [monomialMap_comp _ _ y.2.1, affineLinearMatrix_symm_mul ψ, monomialMap_one y.2.1]
    exact y.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [monomialMap_comp _ _ x.2.1, affineLinearMatrix_mul_symm ψ, monomialMap_one x.2.1]
  right_inv y := Subtype.ext <| by
    dsimp only
    rw [monomialMap_comp _ _ y.2.1, affineLinearMatrix_symm_mul ψ, monomialMap_one y.2.1]

/-- **Affine invariance of positive singular zeros**: $\mathrm{Sing}_{>0}(f) \neq \varnothing$ if
and only if $\mathrm{Sing}_{>0}(f^{(\psi)}) \neq \varnothing$. -/
theorem posSingSet_transformSignomial_nonempty_iff {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) :
    (posSingSet f).Nonempty ↔ (posSingSet (transformSignomial ψ f)).Nonempty :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨((posSingSetTransformEquiv ψ f).symm ⟨y, hy⟩).1,
      ((posSingSetTransformEquiv ψ f).symm ⟨y, hy⟩).2⟩,
   fun ⟨x, hx⟩ ↦ ⟨(posSingSetTransformEquiv ψ f ⟨x, hx⟩).1,
      (posSingSetTransformEquiv ψ f ⟨x, hx⟩).2⟩⟩

/-- **Affine invariance of copositivity**: $f$ is copositive if and only if $f^{(\psi)}$ is
copositive. -/
theorem isCopositive_transformSignomial_iff {n : ℕ} (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    (f : RealSignomial n) :
    IsCopositive f ↔ IsCopositive (transformSignomial ψ f) := by
  simp only [isCopositive_iff]
  refine ⟨fun hf x hx ↦ ?_, fun hf y hy ↦ ?_⟩
  · rw [evalSignomial_transformSignomial ψ f hx]
    exact mul_nonneg (Signomial.monomialRpow_pos (ψ 0) hx).le
      (hf _ (monomialMap_mem_posOrthant _ hx))
  · let x := monomialMap (affineLinearMatrix ψ.symm) y
    have hx : x ∈ Signomial.posOrthant n := monomialMap_mem_posOrthant _ hy
    have hxy : monomialMap (affineLinearMatrix ψ) x = y := by
      dsimp [x]
      rw [monomialMap_comp _ _ hy, affineLinearMatrix_symm_mul ψ, monomialMap_one hy]
    have hnn := hf x hx
    rw [evalSignomial_transformSignomial ψ f hx, hxy] at hnn
    exact nonneg_of_mul_nonneg_right hnn (Signomial.monomialRpow_pos (ψ 0) hx)

/-- Coordinate identification $\mathbb{R}^{\mathcal{A}} \simeq \mathbb{R}^{\psi(\mathcal{A})}$
along an invertible affine transformation $\psi$. -/
def reindexCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)] (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ))
    {A : Finset (Fin n → ℝ)} {R : Type*} (c : ↑A → R) : ↑(A.image ψ) → R :=
  fun b ↦ c ⟨ψ.symm b.1, by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
    rwa [← hab, ψ.symm_apply_apply]⟩

theorem signomialOfNonsigned_reindexCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos Aneg : Finset (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) :
    signomialOfNonsigned (Apos.image ψ) (Aneg.image ψ)
        (fun b ↦ reindexCoeff ψ c ⟨b.1, by rw [Finset.image_union]; exact b.2⟩) =
      transformSignomial ψ (signomialOfNonsigned Apos Aneg c) := by
  ext y
  rw [transformSignomial_apply]
  by_cases hy : ψ.symm y ∈ Apos ∪ Aneg
  · have hy_img : y ∈ Apos.image ψ ∪ Aneg.image ψ := by
      rw [← Finset.image_union]
      exact Finset.mem_image.mpr ⟨ψ.symm y, hy, ψ.apply_symm_apply y⟩
    have h₁ := signomialOfNonsigned_apply_mem (Apos.image ψ) (Aneg.image ψ)
      (fun b ↦ reindexCoeff ψ c ⟨b.1, by rw [Finset.image_union]; exact b.2⟩) ⟨y, hy_img⟩
    have h₂ := signomialOfNonsigned_apply_mem Apos Aneg c ⟨ψ.symm y, hy⟩
    dsimp only at h₁ h₂
    rw [h₁, h₂, reindexCoeff]
    congr 1
    simp only [signVec_def]
    have hmem_iff : y ∈ Apos.image ψ ↔ ψ.symm y ∈ Apos :=
      ⟨fun h ↦ by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h; simpa using ha,
       fun h ↦ Finset.mem_image.mpr ⟨ψ.symm y, h, ψ.apply_symm_apply y⟩⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hmem_iff.mp h1) h2
    · exact absurd (hmem_iff.mpr h2) h1
    · rfl
  · have hy_not : y ∉ Apos.image ψ ∪ Aneg.image ψ := by
      rw [← Finset.image_union, Finset.mem_image]
      rintro ⟨a, ha, rfl⟩
      exact hy (by simpa using ha)
    rw [signomialOfNonsigned_apply_of_notMem _ hy_not, signomialOfNonsigned_apply_of_notMem _ hy]

/-- **Affine invariance of the signed discriminant**: under the natural identification of
$\mathbb{R}^{\mathcal{A}}_{>0}$ with $\mathbb{R}^{\psi(\mathcal{A})}_{>0}$,
$\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-) =
\nabla_{>0}(\psi(\mathcal{A}_+), \psi(\mathcal{A}_-))$. -/
theorem mem_signedDiscriminant_image_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos Aneg : Finset (Fin n → ℝ))
    (c : ↑(Apos ∪ Aneg) → ℝ) :
    (fun b ↦ reindexCoeff ψ c ⟨b.1, by rw [Finset.image_union]; exact b.2⟩) ∈
        signedDiscriminant (Apos.image ψ) (Aneg.image ψ) ↔
      c ∈ signedDiscriminant Apos Aneg := by
  rw [mem_signedDiscriminant_iff, mem_signedDiscriminant_iff,
    signomialOfNonsigned_reindexCoeff, ← posSingSet_transformSignomial_nonempty_iff ψ,
    mem_posCoeffOrthant_iff, mem_posCoeffOrthant_iff]
  refine and_congr_left fun _ ↦ ⟨fun h a ↦ ?_, fun h b ↦ h _⟩
  have hb : ψ a.1 ∈ Apos.image ψ ∪ Aneg.image ψ := by
    rw [← Finset.image_union]; exact Finset.mem_image_of_mem ψ a.2
  simpa [reindexCoeff] using h ⟨ψ a.1, hb⟩

/-- Positive coordinate rescaling $q(w) = f(x_0 \star w)$ of a signomial $f$, multiplying each
coefficient $f(a)$ by $x_0^a$. -/
noncomputable def scaleSignomial {n : ℕ} (x₀ : Fin n → ℝ) (f : RealSignomial n) :
    RealSignomial n := by
  classical exact ∑ a ∈ f.support, Finsupp.single a (f a * Signomial.monomialRpow a x₀)

theorem scaleSignomial_def {n : ℕ} (x₀ : Fin n → ℝ) (f : RealSignomial n) :
    scaleSignomial x₀ f = by
      classical
      exact ∑ a ∈ f.support, Finsupp.single a (f a * Signomial.monomialRpow a x₀) := by rfl

@[simp]
theorem scaleSignomial_apply {n : ℕ} (x₀ : Fin n → ℝ) (f : RealSignomial n) (a : Fin n → ℝ) :
    scaleSignomial x₀ f a = f a * Signomial.monomialRpow a x₀ := by
  classical
  rw [scaleSignomial_def, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases ha : a ∈ f.support
  · simp [ha]
  · simp [ha, Finsupp.notMem_support_iff.mp ha]

theorem scaleSignomial_add {n : ℕ} (x₀ : Fin n → ℝ) (f g : RealSignomial n) :
    scaleSignomial x₀ (f + g) = scaleSignomial x₀ f + scaleSignomial x₀ g := by
  ext a; simp [add_mul]

theorem scaleSignomial_smul {n : ℕ} (x₀ : Fin n → ℝ) (r : ℝ) (f : RealSignomial n) :
    scaleSignomial x₀ (r • f) = r • scaleSignomial x₀ f := by
  ext a; simp [mul_assoc]

theorem scaleSignomial_finset_sum {n : ℕ} {ι : Type*} (x₀ : Fin n → ℝ) (s : Finset ι)
    (q : ι → RealSignomial n) :
    scaleSignomial x₀ (∑ i ∈ s, q i) = ∑ i ∈ s, scaleSignomial x₀ (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a; simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, scaleSignomial_add, ih, Finset.sum_insert hnot]

@[simp]
theorem scaleSignomial_one {n : ℕ} (f : RealSignomial n) : scaleSignomial 1 f = f := by
  ext a; simp

theorem scaleSignomial_mul {n : ℕ} {x₀ y₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) (hy₀ : y₀ ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    scaleSignomial y₀ (scaleSignomial x₀ f) = scaleSignomial (x₀ * y₀) f := by
  ext a; simp [Signomial.monomialRpow_mul_right a hx₀ hy₀, mul_assoc]

theorem scaleSignomial_inv_cancel {n : ℕ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    scaleSignomial x₀⁻¹ (scaleSignomial x₀ f) = f := by
  rw [scaleSignomial_mul hx₀ (Signomial.inv_mem_posOrthant hx₀),
    mul_inv_cancel_of_mem_posOrthant hx₀, scaleSignomial_one]

theorem support_scaleSignomial {n : ℕ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    (scaleSignomial x₀ f).support = f.support := by
  ext a
  simp only [Finsupp.mem_support_iff, scaleSignomial_apply, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Signomial.monomialRpow_pos a hx₀).ne'⟩⟩

theorem evalSignomial_scaleSignomial {n : ℕ} {x₀ x : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) (hx : x ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    evalSignomial (scaleSignomial x₀ f) x = evalSignomial f (x₀ * x) := by
  rw [evalSignomial_eq_sum_support, evalSignomial_eq_sum_support, support_scaleSignomial hx₀]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [scaleSignomial_apply, Signomial.monomialRpow_mul_right a hx₀ hx, mul_assoc]

theorem toricGrad_scaleSignomial {n : ℕ} {x₀ x : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) (hx : x ∈ Signomial.posOrthant n)
    (f : RealSignomial n) (i : Fin n) :
    toricGrad (scaleSignomial x₀ f) x i = toricGrad f (x₀ * x) i := by
  rw [toricGrad_eq_sum_support, toricGrad_eq_sum_support, support_scaleSignomial hx₀]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [scaleSignomial_apply, Signomial.monomialRpow_mul_right a hx₀ hx]; ring

@[simp]
theorem posSupport_scaleSignomial {n : ℕ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    posSupport (scaleSignomial x₀ f) = posSupport f := by
  ext a; simp [mul_pos_iff_of_pos_right (Signomial.monomialRpow_pos a hx₀)]

@[simp]
theorem negSupport_scaleSignomial {n : ℕ} {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n)
    (f : RealSignomial n) :
    negSupport (scaleSignomial x₀ f) = negSupport f := by
  ext a
  simp only [mem_negSupport_iff, scaleSignomial_apply]
  exact ⟨fun h ↦ by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (mul_nonneg hge (Signomial.monomialRpow_pos a hx₀).le) h,
    fun h ↦ mul_neg_of_neg_of_pos h (Signomial.monomialRpow_pos a hx₀)⟩

theorem hasSignedSupport_scaleSignomial_iff {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n}
    {Apos Aneg : Finset (Fin n → ℝ)} :
    HasSignedSupport (scaleSignomial x₀ f) Apos Aneg ↔ HasSignedSupport f Apos Aneg := by
  simp [hasSignedSupport_def, posSupport_scaleSignomial hx₀, negSupport_scaleSignomial hx₀]

theorem isCopositive_scaleSignomial_iff {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n} :
    IsCopositive (scaleSignomial x₀ f) ↔ IsCopositive f := by
  simp only [isCopositive_iff]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · have hxy := Signomial.mul_mem_posOrthant (Signomial.inv_mem_posOrthant hx₀) hy
    have hw := h (x₀⁻¹ * y) hxy
    rwa [evalSignomial_scaleSignomial hx₀ hxy, ← mul_assoc,
      mul_inv_cancel_of_mem_posOrthant hx₀, one_mul] at hw
  · rw [evalSignomial_scaleSignomial hx₀ hw]
    exact h _ (Signomial.mul_mem_posOrthant hx₀ hw)

theorem mem_posSingSet_scaleSignomial_iff {n : ℕ} {x₀ w : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n} :
    w ∈ posSingSet (scaleSignomial x₀ f) ↔
      w ∈ Signomial.posOrthant n ∧ x₀ * w ∈ posSingSet f := by
  refine ⟨fun ⟨hw, heval, hgrad⟩ ↦ ⟨hw, Signomial.mul_mem_posOrthant hx₀ hw,
      by rwa [← evalSignomial_scaleSignomial hx₀ hw],
      fun i ↦ by rw [← toricGrad_scaleSignomial hx₀ hw]; exact hgrad i⟩,
    fun ⟨hw, _, heval, hgrad⟩ ↦ ⟨hw,
      by rwa [evalSignomial_scaleSignomial hx₀ hw],
      fun i ↦ by rw [toricGrad_scaleSignomial hx₀ hw]; exact hgrad i⟩⟩

theorem one_mem_posSingSet_scaleSignomial_iff {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n} :
    (1 : Fin n → ℝ) ∈ posSingSet (scaleSignomial x₀ f) ↔ x₀ ∈ posSingSet f := by
  rw [mem_posSingSet_scaleSignomial_iff hx₀, mul_one]
  exact and_iff_right (Signomial.one_mem_posOrthant n)

/-- **Critical system at $\mathbbm{1}$**: for $f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$
with nonsigned coefficients $c_a = f(a)$ ($a \in \mathcal{A}_+$) and $c_b = -f(b)$
($b \in \mathcal{A}_-$), $\mathbbm{1} \in \mathrm{Sing}_{>0}(f)$ holds if and only if
$\sum_{a \in \mathcal{A}_+} c_a = \sum_{b \in \mathcal{A}_-} c_b$ and
$\sum_{a \in \mathcal{A}_+} c_a a = \sum_{b \in \mathcal{A}_-} c_b b$. -/
theorem one_mem_posSingSet_iff_of_hasSignedSupport {n : ℕ} {f : RealSignomial n}
    {Apos Aneg : Finset (Fin n → ℝ)} (hf : HasSignedSupport f Apos Aneg) :
    (1 : Fin n → ℝ) ∈ posSingSet f ↔
      (∑ a ∈ Apos, f a = ∑ b ∈ Aneg, (-f b)) ∧
        (∑ a ∈ Apos, f a • a = ∑ b ∈ Aneg, (-f b) • b) := by
  classical
  rw [mem_posSingSet_iff, and_iff_right (Signomial.one_mem_posOrthant n),
    evalSignomial_of_hasSignedSupport hf]
  simp only [Signomial.monomialRpow_one, mul_one, sub_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  rw [toricGrad_eq_sum_support, hf.support_eq, Finset.sum_union hf.disjoint]
  simp only [Signomial.monomialRpow_one, mul_one]
  exact ⟨fun h ↦ by
      have hneg : ∑ x ∈ Aneg, -f x * x i = -∑ x ∈ Aneg, f x * x i := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith,
    fun h ↦ by
      have hneg : ∑ x ∈ Aneg, -f x * x i = -∑ x ∈ Aneg, f x * x i := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by ring
      linarith⟩

/-- Bridge from `IsPosSingularZero` to `Signomial.IsPositiveSingularZero` for
`signomialOfNonsigned Apos Aneg c`. -/
theorem isPosSingularZero_signomialOfNonsigned_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ) (x : Fin n → ℝ) :
    IsPosSingularZero (signomialOfNonsigned Apos Aneg c) x ↔
      Signomial.IsPositiveSingularZero (Apos ∪ Aneg) (signedCoeffOfNonsigned Apos Aneg c) x := by
  rw [isPosSingularZero_iff, Signomial.isPositiveSingularZero_iff,
    evalSignomial_signomialOfNonsigned_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [signomialOfNonsigned_def, toricGrad_finset_sum]
  simp only [toricGrad_single, signedCoeffOfNonsigned_apply]

/-- Bridge from `IsPosSingularZero` to `Signomial.IsPositiveSingularZero` for face truncations of
`signomialOfNonsigned Apos Aneg c`. -/
theorem isPosSingularZero_truncation_signomialOfNonsigned_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (Γ : Set (Fin n → ℝ)) (c : ↑(Apos ∪ Aneg) → ℝ)
    (x : Fin n → ℝ) :
    IsPosSingularZero (truncation (signomialOfNonsigned Apos Aneg c) Γ) x ↔
      Signomial.IsPositiveSingularZero (Apos ∪ Aneg)
        (Signomial.signomialTruncCoeff (Apos ∪ Aneg) Γ (signedCoeffOfNonsigned Apos Aneg c))
        x := by
  classical
  rw [isPosSingularZero_iff, Signomial.isPositiveSingularZero_signomialTruncCoeff_iff,
    evalSignomial_truncation_signomialOfNonsigned_eq, Signomial.signomialTruncEval_eq_sum_ite]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hsub : (truncation (signomialOfNonsigned Apos Aneg c) Γ).support ⊆ Apos ∪ Aneg := by
    intro a ha
    have ha0 := Finsupp.mem_support_iff.mp ha
    by_contra hnot
    rw [truncation_def, Finsupp.filter_apply] at ha0
    split_ifs at ha0
    · exact ha0 (signomialOfNonsigned_apply_of_notMem c hnot)
    · exact ha0 rfl
  rw [toricGrad_eq_sum_support, Finset.sum_subset hsub (fun a _ ha ↦ by
      simp [Finsupp.notMem_support_iff.mp ha]),
    ← Finset.sum_attach (Apos ∪ Aneg)
      (fun a ↦ truncation (signomialOfNonsigned Apos Aneg c) Γ a * a i *
        Signomial.monomialRpow a x)]
  have hsum :
      ∑ a ∈ (Apos ∪ Aneg).attach,
        truncation (signomialOfNonsigned Apos Aneg c) Γ a.1 * a.1 i *
          Signomial.monomialRpow a.1 x =
      ∑ a : ↑(Apos ∪ Aneg),
        (if a.1 ∈ Γ then signedCoeffOfNonsigned Apos Aneg c a else 0) * a.1 i *
          Signomial.monomialRpow a.1 x := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases haΓ : a.1 ∈ Γ
    · simp [haΓ]
    · simp [haΓ]
  rw [hsum]

end CriticalSystemsAndInvariance

/-! ### Lower-dimensional affine reduction (Remark 2.8 and Remark 3.8) -/

section LowerDimReduction

/-- Canonical linear zero-padding embedding $\mathbb{R}^d \hookrightarrow \mathbb{R}^n$ for
$d \le n$. -/
def embedFinLE {d n : ℕ} (_hd : d ≤ n) : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := if hi : i.1 < d then y ⟨i.1, hi⟩ else 0
  map_add' y₁ y₂ := by
    ext i
    by_cases hi : i.1 < d <;> simp [hi]
  map_smul' r y := by
    ext i
    by_cases hi : i.1 < d <;> simp [hi]

@[simp]
theorem embedFinLE_apply_lt {d n : ℕ} (hd : d ≤ n) (y : Fin d → ℝ) {i : Fin n} (hi : i.1 < d) :
    embedFinLE hd y i = y ⟨i.1, hi⟩ := by
  change (if h : i.1 < d then y ⟨i.1, h⟩ else 0) = y ⟨i.1, hi⟩
  simp [hi]

@[simp]
theorem embedFinLE_apply_ge {d n : ℕ} (hd : d ≤ n) (y : Fin d → ℝ) {i : Fin n} (hi : d ≤ i.1) :
    embedFinLE hd y i = 0 := by
  change (if h : i.1 < d then y ⟨i.1, h⟩ else 0) = 0
  simp [not_lt_of_ge hi]

/-- Canonical coordinate projection $\mathbb{R}^n \to \mathbb{R}^d$ onto the first $d$
coordinates for $d \le n$. -/
def projFinLE {d n : ℕ} (hd : d ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := x ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem projFinLE_apply {d n : ℕ} (hd : d ≤ n) (x : Fin n → ℝ) (i : Fin d) :
    projFinLE hd x i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ := by rfl

@[simp]
theorem projFinLE_embedFinLE {d n : ℕ} (hd : d ≤ n) (y : Fin d → ℝ) :
    projFinLE hd (embedFinLE hd y) = y := by
  ext i
  rw [projFinLE_apply, embedFinLE_apply_lt hd y i.2]

theorem embedFinLE_injective {d n : ℕ} (hd : d ≤ n) :
    Function.Injective (embedFinLE hd) := fun _ _ h ↦ by
  simpa [projFinLE_embedFinLE] using congrArg (projFinLE hd) h

theorem embedFinLE_projFinLE_of_coord_zero {d n : ℕ} (hd : d ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, d ≤ i.1 → x i = 0) :
    embedFinLE hd (projFinLE hd x) = x := by
  ext i
  by_cases hi : i.1 < d
  · simp [hi]
  · simp [not_lt.mp hi, hx i (not_lt.mp hi)]

theorem projFinLE_mem_posOrthant {d n : ℕ} (hd : d ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    projFinLE hd x ∈ Signomial.posOrthant d :=
  Signomial.mem_posOrthant_iff.mpr fun i ↦
    Signomial.mem_posOrthant_iff.mp hx ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩

/-- Signomial embedded from $\mathbb{R}^d$ to $\mathbb{R}^n$ via zero-padding exponents. -/
noncomputable def embedSignomial {d n : ℕ} (hd : d ≤ n) (g : RealSignomial d) :
    RealSignomial n :=
  g.mapDomain (embedFinLE hd)

/-- Signomial projected from $\mathbb{R}^n$ to $\mathbb{R}^d$ onto the first $d$ exponent
coordinates. -/
noncomputable def projectSignomial {d n : ℕ} (hd : d ≤ n) (f : RealSignomial n) :
    RealSignomial d :=
  f.mapDomain (projFinLE hd)

theorem embedSignomial_projectSignomial {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    embedSignomial hd (projectSignomial hd f) = f := by
  classical
  rw [embedSignomial, projectSignomial, ← Finsupp.mapDomain_comp]
  ext a
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, Function.comp_apply]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single a]
    · simp [embedFinLE_projFinLE_of_coord_zero hd (hf a ha)]
    · intro b hb hne
      have hne' : embedFinLE hd (projFinLE hd b) ≠ a := fun h ↦ by
        rw [embedFinLE_projFinLE_of_coord_zero hd (hf b hb)] at h
        exact hne h
      simp [hne']
    · intro hnot
      exact absurd ha hnot
  · rw [Finsupp.notMem_support_iff.mp ha]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [embedFinLE_projFinLE_of_coord_zero hd (hf b hb)]
    split_ifs with hba
    · exfalso; exact ha (hba ▸ hb)
    · rfl

@[simp]
theorem projectSignomial_apply_of_coord_zero {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) (b : Fin d → ℝ) :
    projectSignomial hd f b = f (embedFinLE hd b) := by
  classical
  rw [projectSignomial, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  by_cases hmem : embedFinLE hd b ∈ f.support
  · rw [Finset.sum_eq_single (embedFinLE hd b)]
    · simp [projFinLE_embedFinLE]
    · intro a ha hne
      have hab : projFinLE hd a ≠ b := fun h ↦ by
        apply hne
        rw [← embedFinLE_projFinLE_of_coord_zero hd (hf a ha), h]
      simp [hab]
    · intro hm
      exact absurd hmem hm
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    split_ifs with hproj
    · exfalso
      apply hmem
      rw [← hproj, embedFinLE_projFinLE_of_coord_zero hd (hf a ha)]
      exact ha
    · rfl

theorem evalSignomial_projectSignomial {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    evalSignomial (projectSignomial hd f) (projFinLE hd x) = evalSignomial f x := by
  rw [evalSignomial_def, projectSignomial,
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    evalSignomial_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  congr 1
  rw [Signomial.monomialRpow_eq_exp_sum_log _ (projFinLE_mem_posOrthant hd hx),
    Signomial.monomialRpow_eq_exp_sum_log _ hx]
  congr 1
  have hsum_split :
      (∑ i : Fin n, a i * Real.log (x i)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < d), a i * Real.log (x i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < d)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < d), a i * Real.log (x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hf a ha i (not_lt.mp (Finset.mem_filter.mp hi).2), zero_mul]
    rw [hz, add_zero]
  rw [hsum_split]
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

theorem toricGrad_projectSignomial {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) (j : Fin d) :
    toricGrad (projectSignomial hd f) (projFinLE hd x) j =
      toricGrad f x ⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩ := by
  rw [toricGrad_def, projectSignomial,
    Finsupp.sum_mapDomain_index (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
    toricGrad_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hmon : Signomial.monomialRpow (projFinLE hd a) (projFinLE hd x) =
      Signomial.monomialRpow a x := by
    rw [Signomial.monomialRpow_eq_exp_sum_log _ (projFinLE_mem_posOrthant hd hx),
      Signomial.monomialRpow_eq_exp_sum_log _ hx]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < d)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < d), a i * Real.log (x i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hf a ha i (not_lt.mp (Finset.mem_filter.mp hi).2), zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_bij
      (fun (i : Fin d) _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ : Fin n))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [projFinLE_apply, hmon]

theorem toricGrad_eq_zero_ge_of_coord_zero {d n : ℕ} {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (x : Fin n → ℝ) {i : Fin n} (hi : d ≤ i.1) :
    toricGrad f x i = 0 := by
  rw [toricGrad_eq_sum_support]
  exact Finset.sum_eq_zero fun a ha ↦ by rw [hf a ha i hi, mul_zero, zero_mul]

/-- Copositivity reduction to full-dimensional ambient dimension $d$ when exponents vanish on
coordinates $\ge d$. -/
theorem isCopositive_projectSignomial_iff {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    IsCopositive (projectSignomial hd f) ↔ IsCopositive f := by
  simp only [isCopositive_iff]
  refine ⟨fun hp x hx ↦ ?_, fun hf0 y hy ↦ ?_⟩
  · rw [← evalSignomial_projectSignomial hd hf hx]
    exact hp _ (projFinLE_mem_posOrthant hd hx)
  · let x : Fin n → ℝ := fun i ↦ if hi : i.1 < d then y ⟨i.1, hi⟩ else 1
    have hx : x ∈ Signomial.posOrthant n := Signomial.mem_posOrthant_iff.mpr fun i ↦ by
      by_cases hi : i.1 < d
      · simp [x, hi, Signomial.mem_posOrthant_iff.mp hy ⟨i.1, hi⟩]
      · simp [x, hi]
    have hproj : projFinLE hd x = y := by
      ext j
      simp [x, j.2]
    rw [← hproj, evalSignomial_projectSignomial hd hf hx]
    exact hf0 x hx

/-- Positive singular zero reduction to ambient dimension $d$ when exponents vanish on coordinates
$\ge d$. -/
theorem posSingSet_projectSignomial_nonempty_iff {d n : ℕ} (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    (posSingSet (projectSignomial hd f)).Nonempty ↔ (posSingSet f).Nonempty := by
  constructor
  · rintro ⟨y, hy, heval, hgrad⟩
    let x : Fin n → ℝ := fun i ↦ if hi : i.1 < d then y ⟨i.1, hi⟩ else 1
    have hx : x ∈ Signomial.posOrthant n := Signomial.mem_posOrthant_iff.mpr fun i ↦ by
      by_cases hi : i.1 < d
      · simp [x, hi, Signomial.mem_posOrthant_iff.mp hy ⟨i.1, hi⟩]
      · simp [x, hi]
    have hproj : projFinLE hd x = y := by
      ext j
      simp [x, j.2]
    refine ⟨x, hx, ?_, fun i ↦ ?_⟩
    · rw [← evalSignomial_projectSignomial hd hf hx, hproj, heval]
    · by_cases hi : i.1 < d
      · have hj := toricGrad_projectSignomial hd hf hx ⟨i.1, hi⟩
        rw [hproj] at hj
        exact hj.symm.trans (hgrad ⟨i.1, hi⟩)
      · exact toricGrad_eq_zero_ge_of_coord_zero hf x (not_lt.mp hi)
  · rintro ⟨x, hx, heval, hgrad⟩
    refine ⟨projFinLE hd x, projFinLE_mem_posOrthant hd hx, ?_, fun j ↦ ?_⟩
    · rw [evalSignomial_projectSignomial hd hf hx, heval]
    · rw [toricGrad_projectSignomial hd hf hx j]
      exact hgrad _

theorem hasSignedSupport_projectSignomial_iff {d n : ℕ} (hd : d ≤ n)
    {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (hpos : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (hneg : ∀ b ∈ Aneg, ∀ i : Fin n, d ≤ i.1 → b i = 0) :
    HasSignedSupport f Apos Aneg ↔
      HasSignedSupport (projectSignomial hd f) (by classical exact Apos.image (projFinLE hd))
        (by classical exact Aneg.image (projFinLE hd)) := by
  classical
  rw [hasSignedSupport_iff, hasSignedSupport_iff]
  constructor
  · rintro ⟨hdisj, hp, hn, hz⟩
    refine ⟨Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_,
        fun y hy1 hy2 ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy2
      have heq := congrArg (embedFinLE hd) hab
      rw [embedFinLE_projFinLE_of_coord_zero hd (hpos a ha),
        embedFinLE_projFinLE_of_coord_zero hd (hneg b hb)] at heq
      exact Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      rw [projectSignomial_apply_of_coord_zero hd hf,
        embedFinLE_projFinLE_of_coord_zero hd (hpos a ha)]
      exact hp a ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      rw [projectSignomial_apply_of_coord_zero hd hf,
        embedFinLE_projFinLE_of_coord_zero hd (hneg b hb)]
      exact hn b hb
    · rw [projectSignomial_apply_of_coord_zero hd hf]
      refine hz _ (fun ha ↦ hy1 ?_) (fun hb ↦ hy2 ?_)
      · exact Finset.mem_image.mpr ⟨embedFinLE hd y, ha, projFinLE_embedFinLE hd y⟩
      · exact Finset.mem_image.mpr ⟨embedFinLE hd y, hb, projFinLE_embedFinLE hd y⟩
  · rintro ⟨hdisj, hp, hn, hz⟩
    refine ⟨Finset.disjoint_left.mpr fun a ha1 ha2 ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ ha1)
          (Finset.mem_image_of_mem _ ha2),
      fun a ha ↦ ?_, fun b hb ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
    · have h := hp (projFinLE hd a) (Finset.mem_image_of_mem _ ha)
      rwa [projectSignomial_apply_of_coord_zero hd hf,
        embedFinLE_projFinLE_of_coord_zero hd (hpos a ha)] at h
    · have h := hn (projFinLE hd b) (Finset.mem_image_of_mem _ hb)
      rwa [projectSignomial_apply_of_coord_zero hd hf,
        embedFinLE_projFinLE_of_coord_zero hd (hneg b hb)] at h
    · by_contra hfx
      have hx_coord := hf x (Finsupp.mem_support_iff.mpr hfx)
      have hpr := hz (projFinLE hd x) ?_ ?_
      · rw [projectSignomial_apply_of_coord_zero hd hf,
          embedFinLE_projFinLE_of_coord_zero hd hx_coord] at hpr
        exact hfx hpr
      · rintro hy
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hy
        have heq := congrArg (embedFinLE hd) hab
        rw [embedFinLE_projFinLE_of_coord_zero hd (hpos a ha),
          embedFinLE_projFinLE_of_coord_zero hd hx_coord] at heq
        exact hx1 (heq ▸ ha)
      · rintro hy
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy
        have heq := congrArg (embedFinLE hd) hab
        rw [embedFinLE_projFinLE_of_coord_zero hd (hneg b hb),
          embedFinLE_projFinLE_of_coord_zero hd hx_coord] at heq
        exact hx2 (heq ▸ hb)

/-- **Remark 2.8 (Affine reduction to full-dimensional support)**: for any finite exponent set
$\mathcal{A} \subseteq \mathbb{R}^n$ of affine dimension $d = \dim(\mathrm{conv}(\mathcal{A}))$,
there exists an invertible affine transformation $\psi \colon \mathbb{R}^n \simeq^{\mathrm{a}}
\mathbb{R}^n$ mapping $\mathcal{A}$ into $\{x \in \mathbb{R}^n \mid x_{d} = \cdots = x_{n-1} = 0\}$
whose coordinate projection onto $\mathbb{R}^d$ is full dimensional. -/
theorem exists_affineEquiv_coord_zero_of_supportDim {n : ℕ} (A : Finset (Fin n → ℝ)) :
    ∃ ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
      (∀ a ∈ A, ∀ i : Fin n, supportDim A ≤ i.1 → ψ a i = 0) ∧
        IsFullDim (A.image fun a ↦ projFinLE (supportDim_le n A) (ψ a)) := by
  classical
  set d := supportDim A
  have hd : d ≤ n := supportDim_le n A
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨AffineEquiv.refl ℝ (Fin n → ℝ), fun _ ha ↦ absurd ha (Finset.notMem_empty _), ?_⟩
    simp [isFullDim_iff, supportDim_eq_affineDim_coe, Convex.affineDim_empty]
  · obtain ⟨a₀, ha₀⟩ := hAne
    let W : Submodule ℝ (Fin n → ℝ) := vectorSpan ℝ (A : Set (Fin n → ℝ))
    have hdW : Module.finrank ℝ W = d := by
      rw [← Convex.affineDim_def, ← supportDim_eq_affineDim_coe]
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    have hdsum : Module.finrank ℝ W + Module.finrank ℝ W' = n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hcomp
    have hdW' : Module.finrank ℝ W' = n - d := by omega
    let bW := Module.finBasisOfFinrankEq ℝ W hdW
    let bW' := Module.finBasisOfFinrankEq ℝ W' hdW'
    let eCoord : ((Fin d → ℝ) × (Fin (n - d) → ℝ)) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun p i ↦ if hi : i.1 < d then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - d, by omega⟩
        map_add' := fun _ _ ↦ by ext i; by_cases hi : i.1 < d <;> simp [hi]
        map_smul' := fun _ _ ↦ by ext i; by_cases hi : i.1 < d <;> simp [hi]
        invFun := fun x ↦ (projFinLE hd x, fun j ↦ x ⟨d + j.1, by omega⟩)
        left_inv := fun (u, v) ↦ by
          ext i
          · simp [projFinLE_apply, i.2]
          · simp [show ¬ d + i.1 < d by omega]
        right_inv := fun x ↦ by
          ext i
          by_cases hi : i.1 < d
          · simp [hi, projFinLE_apply]
          · simp only [hi, ↓reduceDIte]
            exact congrArg x (Fin.ext (Nat.add_sub_of_le (not_lt.mp hi))) }
    let eWW' : (W × W') ≃ₗ[ℝ] ((Fin d → ℝ) × (Fin (n - d) → ℝ)) :=
      bW.equivFun.prodCongr bW'.equivFun
    let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      ((Submodule.prodEquivOfIsCompl W W' hcomp).symm.trans eWW').trans eCoord
    let ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
      (AffineEquiv.constVAdd ℝ (Fin n → ℝ) (-a₀)).trans L.toAffineEquiv
    have hψ_apply (x : Fin n → ℝ) : ψ x = L (x - a₀) := by
      dsimp only [ψ]
      rw [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, LinearEquiv.coe_toAffineEquiv,
        vadd_eq_add, sub_eq_add_neg, add_comm]
    have hψ_zero : ∀ a ∈ A, ∀ i : Fin n, d ≤ i.1 → ψ a i = 0 := by
      intro a ha i hi
      rw [hψ_apply a]
      have haW : a - a₀ ∈ W := vsub_mem_vectorSpan ℝ ha ha₀
      let w : W := ⟨a - a₀, haW⟩
      have hsymm : (Submodule.prodEquivOfIsCompl W W' hcomp).symm (a - a₀) = (w, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left W W' hcomp w
      have hL : L (a - a₀) = eCoord (bW.equivFun w, 0) := by
        dsimp only [L]
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hsymm]
        simp only [eWW', LinearEquiv.prodCongr_apply, map_zero]
      rw [hL]
      change (if hlt : i.1 < d then bW.equivFun w ⟨i.1, hlt⟩ else (0 : ℝ)) = 0
      simp [not_lt_of_ge hi]
    refine ⟨ψ, hψ_zero, ?_⟩
    rw [isFullDim_iff, supportDim_eq_affineDim_coe, Convex.affineDim_def]
    have hspan_img :
        Submodule.map (embedFinLE hd)
            (vectorSpan ℝ ((A.image fun a ↦ projFinLE hd (ψ a)) : Set (Fin d → ℝ))) =
          vectorSpan ℝ (ψ '' (A : Set (Fin n → ℝ))) := by
      have hmap :
          Submodule.map (embedFinLE hd)
              (vectorSpan ℝ ((A.image fun a ↦ projFinLE hd (ψ a)) : Set (Fin d → ℝ))) =
            vectorSpan ℝ ((embedFinLE hd) ''
              ((A.image fun a ↦ projFinLE hd (ψ a)) : Set (Fin d → ℝ))) :=
        AffineMap.map_vectorSpan (embedFinLE hd).toAffineMap
      rw [hmap, Finset.coe_image, Set.image_image]
      change vectorSpan ℝ ((fun a ↦ embedFinLE hd (projFinLE hd (ψ a))) '' (A : Set _)) =
        vectorSpan ℝ (ψ '' (A : Set (Fin n → ℝ)))
      congr 1
      ext z
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, (embedFinLE_projFinLE_of_coord_zero hd (hψ_zero a ha)).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, embedFinLE_projFinLE_of_coord_zero hd (hψ_zero a ha)⟩
    have hfin1 :
        Module.finrank ℝ (vectorSpan ℝ ((A.image fun a ↦ projFinLE hd (ψ a)) : Set (Fin d → ℝ))) =
          Module.finrank ℝ (vectorSpan ℝ (ψ '' (A : Set (Fin n → ℝ)))) := by
      rw [← hspan_img]
      exact (Submodule.equivMapOfInjective (embedFinLE hd) (embedFinLE_injective hd) _).finrank_eq
    have hfin2 : Module.finrank ℝ (vectorSpan ℝ (ψ '' (A : Set (Fin n → ℝ)))) = d := by
      have hmap : vectorSpan ℝ (ψ '' (A : Set (Fin n → ℝ))) =
          Submodule.map ψ.linear.toLinearMap W := by
        simpa [W] using (AffineMap.map_vectorSpan ψ.toAffineMap).symm
      rw [hmap, LinearEquiv.finrank_map_eq, hdW]
    exact hfin1.trans hfin2

end LowerDimReduction

end Papers.arxiv_2512_07373
