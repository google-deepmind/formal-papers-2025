module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L. Telek,
   "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.MainSONCTheorems
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Positive Definite Hessians for Nonseparable Signed Supports (Base)

Formalization of signomial Hessian calculus and Lemma 4.4
from Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`, `main.tex`),
proved completely under standard Lean axioms:

- **Signomial Hessian calculus**: `hessianMatrix_evalSignomial_apply`,
  `isHermitian_hessianMatrix_evalSignomial`, `hessianMatrix_evalSignomial_scaleSignomial_one`,
  `hessianMatrix_evalSignomial_one_of_one_mem_posSingSet`, `hessianMatrix_evalSignomial_add`,
  `hessianMatrix_evalSignomial_finset_sum`,
  `dotProduct_mulVec_hessianMatrix_one_extendedCircuitComponent`.
- **Lemma 4.4(i) (unique positive singular zero)**:
  `ncard_posSingSet_eq_one_of_isNonseparable`, `ncard_posSingSet_eq_one_of_mem_signedDiscriminant`,
  `ncard_posSingSet_laurent_eq_one_of_isNonseparable`.
- **Lemma 4.4(ii) (positive definite Hessian)**:
  `hessianMatrix_posDef_of_isNonseparable_mem_one`,
  `hessianMatrix_posDef_of_isNonseparable_mem_posSingSet`,
  `det_hessianMatrix_pos_of_isNonseparable_mem_posSingSet`,
  `hessianMatrix_laurent_posDef_of_isNonseparable_mem_posSingSet`,
  `det_hessianMatrix_laurent_pos_of_isNonseparable_mem_posSingSet`.
- **Viro critical-system map and Jacobian**: `viroCritMapSignomial`,
  `viroCritJacobianSignomial`, `viroCritMap`, `viroCritJacobian`.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).

- Lemma 4.4(i)–(ii) (`main.tex:2046-2065`).

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Explicit Hessian formula and scaling transformation for signomials -/

section SignomialHessian

private lemma hasFDerivAt_monomialRpow {n : ℕ} (a : Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    HasFDerivAt (Signomial.monomialRpow a)
      (∑ i : Fin n, (a i * (x i)⁻¹ * Signomial.monomialRpow a x) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have h1 := hasFDerivAt_evalSignomial (Finsupp.single a 1) hx
  have heq : evalSignomial (Finsupp.single a (1 : ℝ)) = Signomial.monomialRpow a := by
    ext y; rw [evalSignomial_single, one_mul]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, toricGrad_single, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma fderiv_evalSignomial_single_eq {n : ℕ} (f : RealSignomial n) {y : Fin n → ℝ}
    (hy : y ∈ Signomial.posOrthant n) (j : Fin n) :
    fderiv ℝ (evalSignomial f) y (Pi.single j 1) =
      (y j)⁻¹ * ∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a y := by
  have hyj : y j ≠ 0 := (Signomial.mem_posOrthant_iff.mp hy j).ne'
  have h := congrArg ((y j)⁻¹ * ·) (fderiv_evalSignomial_single_mul f hy j)
  rw [inv_mul_cancel_left₀ hyj, toricGrad_eq_sum_support] at h
  exact h

/-- Explicit second-derivative formula for `hessianMatrix (evalSignomial f) x` on
$\mathbb{R}^n_{>0}$, proved under standard Lean axioms. -/
theorem hessianMatrix_evalSignomial_apply {n : ℕ} (f : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) (i j : Fin n) :
    hessianMatrix (evalSignomial f) x i j =
      (x i * x j)⁻¹ * ((∑ a ∈ f.support, f a * a j * a i * Signomial.monomialRpow a x) -
        if i = j then toricGrad f x j else 0) := by
  classical
  have hx_open : Signomial.posOrthant n ∈ 𝓝 x := (Signomial.isOpen_posOrthant n).mem_nhds hx
  have hev : (fun y : Fin n → ℝ ↦ fderiv ℝ (evalSignomial f) y (Pi.single j 1)) =ᶠ[𝓝 x]
      fun y : Fin n → ℝ ↦
        (y j)⁻¹ * ∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a y :=
    Filter.eventually_of_mem hx_open fun y hy ↦ fderiv_evalSignomial_single_eq f hy j
  have hproj_j : HasFDerivAt (fun y : Fin n → ℝ ↦ y j)
      (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hinv : HasFDerivAt (fun y : Fin n → ℝ ↦ (y j)⁻¹)
      ((-(x j ^ 2)⁻¹) • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    (hasDerivAt_inv (Signomial.mem_posOrthant_iff.mp hx j).ne').comp_hasFDerivAt x hproj_j
  have hterm : ∀ a ∈ f.support, HasFDerivAt
      (fun y : Fin n → ℝ ↦ f a * a j * Signomial.monomialRpow a y)
      ((f a * a j) • ∑ k : Fin n, (a k * (x k)⁻¹ * Signomial.monomialRpow a x) •
        (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    fun a _ ↦ (hasFDerivAt_monomialRpow a hx).const_mul (f a * a j)
  have hsum : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a y)
      (∑ a ∈ f.support, (f a * a j) • ∑ k : Fin n,
        (a k * (x k)⁻¹ * Signomial.monomialRpow a x) •
          (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum hterm
  have hmul := (hinv.mul hsum).congr_of_eventuallyEq hev
  rw [hessianMatrix_apply, hmul.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_apply]
  have hx_i : x i ≠ 0 := (Signomial.mem_posOrthant_iff.mp hx i).ne'
  have hx_j : x j ≠ 0 := (Signomial.mem_posOrthant_iff.mp hx j).ne'
  have h1 : ∑ a ∈ f.support, f a * a j * ∑ k : Fin n,
      a k * (x k)⁻¹ * Signomial.monomialRpow a x * (if k = i then (1 : ℝ) else 0) =
      (x i)⁻¹ * ∑ a ∈ f.support, f a * a j * a i * Signomial.monomialRpow a x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte, mul_one]; ring
  have h2 : (-(x j ^ 2)⁻¹ * (if j = i then (1 : ℝ) else 0)) *
      ∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a x =
      -((x i * x j)⁻¹ * (if i = j then toricGrad f x j else 0)) := by
    rw [toricGrad_eq_sum_support]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]; field_simp
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  rw [h1, mul_comm (∑ a ∈ f.support, f a * a j * Signomial.monomialRpow a x), h2, mul_sub]
  field_simp
  ring

private lemma hessianMatrix_evalSignomial_eq_of_support_subset {n : ℕ} (f : RealSignomial n)
    {S : Finset (Fin n → ℝ)} (hS : f.support ⊆ S) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) (i j : Fin n) :
    hessianMatrix (evalSignomial f) x i j =
      (x i * x j)⁻¹ * ((∑ a ∈ S, f a * a j * a i * Signomial.monomialRpow a x) -
        if i = j then toricGrad f x j else 0) := by
  rw [hessianMatrix_evalSignomial_apply f hx i j]
  congr 2
  exact Finset.sum_subset hS fun a _ ha ↦ by simp [Finsupp.notMem_support_iff.mp ha]

/-- The Hessian matrix `hessianMatrix (evalSignomial f) x` is Hermitian (symmetric) on
$\mathbb{R}^n_{>0}$, proved under standard Lean axioms. -/
theorem isHermitian_hessianMatrix_evalSignomial {n : ℕ} (f : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) : (hessianMatrix (evalSignomial f) x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_evalSignomial_apply f hx j i,
    hessianMatrix_evalSignomial_apply f hx i j, mul_comm (x j) (x i)]
  congr 2
  · exact Finset.sum_congr rfl fun a _ ↦ by ring
  · by_cases hij : j = i
    · subst hij; rfl
    · have hji : i ≠ j := fun h ↦ hij h.symm; simp [hij, hji]

/-- Rescaling $g(w) = f(x_0 \star w)$ conjugates the Hessian at $\mathbbm{1}$ by
$\mathrm{diag}(x_0)$: $\mathrm{Hess}(g)(\mathbbm{1}) =
\mathrm{diag}(x_0)\,\mathrm{Hess}(f)(x_0)\,\mathrm{diag}(x_0)$, proved under standard Lean axioms.
-/
theorem hessianMatrix_evalSignomial_scaleSignomial_one {n : ℕ} (f : RealSignomial n)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n) :
    hessianMatrix (evalSignomial (scaleSignomial x₀ f)) 1 =
      Matrix.diagonal x₀ * hessianMatrix (evalSignomial f) x₀ * Matrix.diagonal x₀ := by
  ext i j
  have h1 : (1 : Fin n → ℝ) ∈ Signomial.posOrthant n := Signomial.one_mem_posOrthant n
  rw [hessianMatrix_evalSignomial_apply (scaleSignomial x₀ f) h1 i j, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, hessianMatrix_evalSignomial_apply f hx₀ i j]
  have hxi : x₀ i ≠ 0 := (Signomial.mem_posOrthant_iff.mp hx₀ i).ne'
  have hxj : x₀ j ≠ 0 := (Signomial.mem_posOrthant_iff.mp hx₀ j).ne'
  rw [support_scaleSignomial hx₀]
  have hsum : ∑ a ∈ f.support, scaleSignomial x₀ f a * a j * a i * Signomial.monomialRpow a 1 =
      ∑ a ∈ f.support, f a * a j * a i * Signomial.monomialRpow a x₀ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [scaleSignomial_apply, Signomial.monomialRpow_one, mul_one]; ring
  have hgrad : toricGrad (scaleSignomial x₀ f) 1 j = toricGrad f x₀ j := by
    rw [toricGrad_scaleSignomial hx₀ h1 f j, mul_one]
  rw [hsum, hgrad]
  simp only [Pi.one_apply, mul_one, inv_one, one_mul]
  field_simp

/-- Explicit formula for `hessianMatrix (evalSignomial q) 1` when $\mathbbm{1} \in
\mathrm{Sing}_{>0}(q)$, proved under standard Lean axioms. -/
theorem hessianMatrix_evalSignomial_one_of_one_mem_posSingSet {n : ℕ} (q : RealSignomial n)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet q) (i j : Fin n) :
    hessianMatrix (evalSignomial q) 1 i j = ∑ a ∈ q.support, q a * a i * a j := by
  rw [hessianMatrix_evalSignomial_apply q (Signomial.one_mem_posOrthant n) i j]
  have hg : toricGrad q 1 j = 0 := (mem_posSingSet_iff.mp h1).2.2 j
  simp only [Pi.one_apply, mul_one, inv_one, one_mul, hg, ite_self, sub_zero,
    Signomial.monomialRpow_one]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Additivity of `hessianMatrix (evalSignomial ·)` at any point of $\mathbb{R}^n_{>0}$, proved
under standard Lean axioms. -/
theorem hessianMatrix_evalSignomial_add {n : ℕ} (f g : RealSignomial n) {x : Fin n → ℝ}
    (hx : x ∈ Signomial.posOrthant n) :
    hessianMatrix (evalSignomial (f + g)) x =
      hessianMatrix (evalSignomial f) x + hessianMatrix (evalSignomial g) x := by
  classical
  ext i j
  let S := f.support ∪ g.support
  have hSfg : (f + g).support ⊆ S := Finsupp.support_add
  rw [Matrix.add_apply,
    hessianMatrix_evalSignomial_eq_of_support_subset (f + g) hSfg hx i j,
    hessianMatrix_evalSignomial_eq_of_support_subset f
      (Finset.subset_union_left (s₂ := g.support)) hx i j,
    hessianMatrix_evalSignomial_eq_of_support_subset g
      (Finset.subset_union_right (s₁ := f.support)) hx i j]
  have hsum : ∑ a ∈ S, (f + g) a * a j * a i * Signomial.monomialRpow a x =
      (∑ a ∈ S, f a * a j * a i * Signomial.monomialRpow a x) +
        ∑ a ∈ S, g a * a j * a i * Signomial.monomialRpow a x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finsupp.add_apply]; ring
  rw [hsum, toricGrad_add]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Finite-sum linearity of `hessianMatrix (evalSignomial ·)` on $\mathbb{R}^n_{>0}$, proved under
standard Lean axioms. -/
theorem hessianMatrix_evalSignomial_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (q : ι → RealSignomial n) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    hessianMatrix (evalSignomial (∑ k ∈ s, q k)) x =
      ∑ k ∈ s, hessianMatrix (evalSignomial (q k)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    rw [Finset.sum_empty, Finset.sum_empty, Matrix.zero_apply,
      hessianMatrix_evalSignomial_apply 0 hx i j]
    simp
  | insert k s hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot,
      hessianMatrix_evalSignomial_add (q k) (∑ m ∈ s, q m) hx, ih]

/-- Explicit positive-semidefinite quadratic form identity for a single circuit component
$q_b = \mathrm{extendedCircuitComponent}\,V\,c_b\,b$ at $\mathbbm{1}$:
$v^\top \mathrm{Hess}(q_b)(\mathbbm{1}) v = c_b \sum_{a \in V} \lambda_a^b
\langle a - b, v\rangle^2$, proved under standard Lean axioms. -/
theorem dotProduct_mulVec_hessianMatrix_one_extendedCircuitComponent {n : ℕ}
    {V : Finset (Fin n → ℝ)} (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)))
    {b : Fin n → ℝ} (hb_hull : b ∈ supportHull V) (hb_not : b ∉ V)
    {cb : ℝ} (hcb : 0 < cb) (v : Fin n → ℝ) :
    star v ⬝ᵥ (hessianMatrix (evalSignomial (extendedCircuitComponent V cb b)) 1 *ᵥ v) =
      cb * ∑ a ∈ V, vertexBarycentricCoord V b a * (∑ i : Fin n, (a i - b i) * v i) ^ 2 := by
  classical
  let q := extendedCircuitComponent V cb b
  have h1 : (1 : Fin n → ℝ) ∈ posSingSet q :=
    one_mem_posSingSet_extendedCircuitComponent hV hb_hull hb_not hcb
  have hsupp_sub : q.support ⊆ insert b V := by
    intro a ha
    have ha0 := Finsupp.mem_support_iff.mp ha
    by_contra hnot
    have h1' : a ≠ b := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
    have h2' : a ∉ V := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inr h))
    exact ha0 (extendedCircuitComponent_apply_of_notMem V h2' h1')
  have hH_entry (i j : Fin n) : hessianMatrix (evalSignomial q) 1 i j =
      cb * ((∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j) - b i * b j) := by
    rw [hessianMatrix_evalSignomial_one_of_one_mem_posSingSet q h1 i j]
    have hsub : ∑ a ∈ q.support, q a * a i * a j = ∑ a ∈ insert b V, q a * a i * a j :=
      Finset.sum_subset hsupp_sub fun a _ ha ↦ by simp [Finsupp.notMem_support_iff.mp ha]
    rw [hsub, Finset.sum_insert hb_not, extendedCircuitComponent_apply_self V hb_not]
    have hV_sum : ∑ a ∈ V, q a * a i * a j =
        cb * ∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [extendedCircuitComponent_apply_of_mem V hb_not ha]; ring
    rw [hV_sum]; ring
  have hhb_aff : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) :=
    affineSpan_convexHull (𝕜 := ℝ) (V : Set (Fin n → ℝ)) ▸
      subset_affineSpan ℝ _ (supportHull_def V ▸ hb_hull)
  have hsum1 := sum_vertexBarycentricCoord hV hhb_aff
  have hcomb := sum_vertexBarycentricCoord_smul hV hhb_aff
  have hcoord (i : Fin n) : ∑ a ∈ V, vertexBarycentricCoord V b a * a i = b i := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb i
  have h_quad :
      (∑ i : Fin n, v i * ∑ j : Fin n,
        ((∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j) - b i * b j) * v j) =
      ∑ a ∈ V, vertexBarycentricCoord V b a * (∑ i : Fin n, (a i - b i) * v i) ^ 2 := by
    have hsq_id (a : Fin n → ℝ) :
        vertexBarycentricCoord V b a * (∑ i : Fin n, (a i - b i) * v i) ^ 2 =
          ∑ i : Fin n, v i * ∑ j : Fin n,
            (vertexBarycentricCoord V b a * (a i - b i) * (a j - b j)) * v j := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ by ring
    simp_rw [hsq_id]
    rw [Finset.sum_comm (s := V) (t := Finset.univ)]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := V) (t := Finset.univ)]
    refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    congr 1
    have hcross : ∑ a ∈ V, vertexBarycentricCoord V b a * (a i - b i) * (a j - b j) =
        (∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j) - b i * b j := by
      have hexp : ∀ a ∈ V, vertexBarycentricCoord V b a * (a i - b i) * (a j - b j) =
          vertexBarycentricCoord V b a * a i * a j -
          b i * (vertexBarycentricCoord V b a * a j) -
          b j * (vertexBarycentricCoord V b a * a i) +
          b i * b j * vertexBarycentricCoord V b a := fun _ _ ↦ by ring
      rw [Finset.sum_congr (M := ℝ) rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcoord j,
        hcoord i, hsum1]
      ring
    exact hcross.symm
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  change (∑ i : Fin n, v i * ∑ j : Fin n, hessianMatrix (evalSignomial q) 1 i j * v j) = _
  simp_rw [hH_entry]
  calc ∑ i : Fin n, v i * ∑ j : Fin n,
          cb * ((∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j) - b i * b j) * v j
      = cb * ∑ i : Fin n, v i * ∑ j : Fin n,
          ((∑ a ∈ V, vertexBarycentricCoord V b a * a i * a j) - b i * b j) * v j := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
        refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ by ring
    _ = cb * ∑ a ∈ V, vertexBarycentricCoord V b a * (∑ i : Fin n, (a i - b i) * v i) ^ 2 := by
        rw [h_quad]

end SignomialHessian

/-! ### 2. Lemma 4.4: Unique singular zero and positive definite Hessian -/

section Lemma44

/-- **Lemma 4.4(i) (unique positive singular zero for signomials)**
(`main.tex:2046-2050`): if $(\mathcal{A}_+, \mathcal{A}_-)$
is full dimensional and nonseparable with $\mathcal{A}_- \subseteq
\mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$,
and $f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ has $\mathrm{Sing}_{>0}(f) \neq \varnothing$,
then $\mathrm{Sing}_{>0}(f)$ is finite and has cardinality $1$,
  proved under standard Lean axioms. -/
theorem ncard_posSingSet_eq_one_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (hnon : (posSingSet f).Nonempty) :
    (posSingSet f).Finite ∧ (posSingSet f).ncard = 1 ∧ ∃! x_star, x_star ∈ posSingSet f := by
  have hsonc : IsSONC f := isSONC_of_isNonseparable_posSingSet_nonempty hns hf hnon
  have hsub : (posSingSet f).Subsingleton :=
    subsingleton_posSingSet_of_isSONC_intrinsicInterior hfull hrelint hf hsonc
  obtain ⟨x_star, hx_star⟩ := hnon
  have heq : posSingSet f = {x_star} := by
    ext y
    exact ⟨fun hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx_star),
      fun hy ↦ Set.mem_singleton_iff.mp hy ▸ hx_star⟩
  refine ⟨by rw [heq]; exact Set.finite_singleton x_star,
    by rw [heq, Set.ncard_singleton],
    ⟨x_star, hx_star, fun y hy ↦ hsub hy hx_star⟩⟩

/-- **Lemma 4.4(i) (signed discriminant form)** (`main.tex:2046-2050`): if
$f = \mathrm{signomialOfNonsigned}\,c$ lies in the signed discriminant
$\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$, then $\mathrm{Sing}_{>0}(f)$ is finite and has
cardinality $1$, proved under standard Lean axioms. -/
theorem ncard_posSingSet_eq_one_of_mem_signedDiscriminant {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ signedDiscriminant Apos Aneg) :
    let f := signomialOfNonsigned Apos Aneg c
    (posSingSet f).Finite ∧ (posSingSet f).ncard = 1 ∧ ∃! x_star, x_star ∈ posSingSet f := by
  obtain ⟨hc_orth, hnon⟩ := mem_signedDiscriminant_iff.mp hc
  have hf : signomialOfNonsigned Apos Aneg c ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr
      (hasSignedSupport_signomialOfNonsigned (isNonseparable_iff.mp hns).1 hc_orth)
  exact ncard_posSingSet_eq_one_of_isNonseparable hfull hns hrelint hf hnon

/-- **Lemma 4.4(i) (Laurent polynomial form)** (`main.tex:2046-2050`),
proved under standard Lean axioms. -/
theorem ncard_posSingSet_laurent_eq_one_of_isNonseparable {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (p : LaurentPoly n ℝ)
    (hfull : IsFullDim (posSupport (laurentToSignomial p) ∪ negSupport (laurentToSignomial p)))
    (hns : IsNonseparable (posSupport (laurentToSignomial p)) (negSupport (laurentToSignomial p)))
    (hrelint : (negSupport (laurentToSignomial p) : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (posSupport (laurentToSignomial p))))
    (hnon : (posSingSet (laurentToSignomial p)).Nonempty) :
    (posSingSet (laurentToSignomial p)).Finite ∧
      (posSingSet (laurentToSignomial p)).ncard = 1 ∧
      ∃! x_star, x_star ∈ posSingSet (laurentToSignomial p) := by
  have hp_supp : laurentToSignomial p ∈
      signomialSet (posSupport (laurentToSignomial p)) (negSupport (laurentToSignomial p)) :=
    mem_signomialSet_iff.mpr (by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩)
  exact ncard_posSingSet_eq_one_of_isNonseparable hfull hns hrelint hp_supp hnon

private lemma affineSpan_supportHull_eq_top {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    (hAne : Apos.Nonempty) (hfull : IsFullDim Apos) :
    affineSpan ℝ (supportHull Apos) = ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hAne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨a₀, subset_affineSpan ℝ _ (subset_supportHull Apos ha₀), AffineSubspace.mem_top _ _ a₀⟩
  rw [direction_affineSpan, AffineSubspace.direction_top]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [← Convex.affineDim_def, ← supportDim_def, isFullDim_iff.mp hfull,
          Module.finrank_fin_fun])

/-- **Lemma 4.4(ii) (rescaled positive definiteness at $\mathbbm{1}$)**
(`main.tex:2046-2065`): if $(\mathcal{A}_+, \mathcal{A}_-)$
is full dimensional and nonseparable with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ has $\mathbbm{1} \in \mathrm{Sing}_{>0}(f)$, then
$\mathrm{Hess}(f)(\mathbbm{1})$ is positive definite, proved under standard Lean axioms. -/
theorem hessianMatrix_posDef_of_isNonseparable_mem_one {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg)
    (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) :
    (hessianMatrix (evalSignomial f) 1).PosDef := by
  classical
  have hdisj := (isNonseparable_iff.mp hns).1
  obtain ⟨_, _, D, hD, hAnegD⟩ := isNonseparable_iff.mp hns
  let 𝒮 := containingSimplices Apos D
  let r := 𝒮.card
  let e : Fin r ≃ ↥𝒮 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒮)).symm
  obtain ⟨δ, hδ_sol⟩ := exists_nonneg_mem_decompSolSet_equiv hns hfull hD hAnegD e hf h1
  have hδ_nn : ∀ k : Fin r, 0 ≤ δ k := nonneg_of_mem_decompSolSet hδ_sol
  let Δ : Fin r → Set (Fin n → ℝ) := fun j ↦ (e j).1
  have hΔ_simp : ∀ j : Fin r, Δ j ∈ dSimplices Apos := fun j ↦
    (mem_containingSimplices_iff.mp (e j).2).1
  have hAneg_Δ : ∀ j : Fin r, (Aneg : Set (Fin n → ℝ)) ⊆ Δ j := fun j ↦
    hns.subset_of_mem_containingSimplices hD hAnegD (e j).2
  obtain ⟨hJne, hfeq, hq_star⟩ := sum_extendedCircuitComponent_eq_of_nonneg_mem_decompSolSet
    hns.apos_nonempty hΔ_simp hAneg_Δ hf h1 hδ_sol
  let c := nonsignedCoeff Apos Aneg f
  let J := Finset.univ.filter fun j : Fin r ↦ 0 < δ j
  have h1_orth : (1 : Fin n → ℝ) ∈ Signomial.posOrthant n := Signomial.one_mem_posOrthant n
  let q : Fin r → ↥Aneg → RealSignomial n := fun j b ↦
    extendedCircuitComponent (polytopeVerticesFinset (Δ j))
      (δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1
  have hH_sum : hessianMatrix (evalSignomial f) 1 =
      ∑ j ∈ J, ∑ b : ↥Aneg, hessianMatrix (evalSignomial (q j b)) 1 := by
    conv_lhs => rw [hfeq]
    rw [hessianMatrix_evalSignomial_finset_sum _ _ h1_orth]
    exact Finset.sum_congr rfl fun j _ ↦ hessianMatrix_evalSignomial_finset_sum _ _ h1_orth
  have hc_pos : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) := mem_posCoeffOrthant_iff.mpr fun a ↦ by
    dsimp [c]; rw [nonsignedCoeff_apply, abs_pos]
    have hs := hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)
    rcases Finset.mem_union.mp a.2 with ha | hb
    · exact (hs.2.1 a.1 ha).ne'
    · exact (hs.2.2.1 a.1 hb).ne
  have hquad_eq (v : Fin n → ℝ) :
      star v ⬝ᵥ (hessianMatrix (evalSignomial f) 1 *ᵥ v) =
        ∑ j ∈ J, ∑ b : ↥Aneg,
          δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
            ∑ a ∈ polytopeVerticesFinset (Δ j),
              simplexBarycentricCoord (Δ j) b.1 a * (∑ i : Fin n, (a i - b.1 i) * v i) ^ 2 := by
    rw [hH_sum]
    simp_rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hδj : 0 < δ j := (Finset.mem_filter.mp hj).2
    have hcb : 0 < δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
      mul_pos hδj (mem_posCoeffOrthant_iff.mp hc_pos _)
    have hVaff := affineIndependent_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j)
    have hbhull : b.1 ∈ supportHull (polytopeVerticesFinset (Δ j)) := by
      rw [supportHull_polytopeVerticesFinset_of_mem_dSimplices (hΔ_simp j)]
      exact hAneg_Δ j b.2
    have hbnot : b.1 ∉ polytopeVerticesFinset (Δ j) := Finset.disjoint_right.mp
      (hdisj.mono_left (polytopeVerticesFinset_subset_of_mem_dSimplices (hΔ_simp j))) b.2
    simpa [q, simplexBarycentricCoord_def] using
      dotProduct_mulVec_hessianMatrix_one_extendedCircuitComponent hVaff hbhull hbnot hcb v
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_hessianMatrix_evalSignomial f h1_orth) fun v hv ↦ ?_
  have hnn : 0 ≤ star v ⬝ᵥ (hessianMatrix (evalSignomial f) 1 *ᵥ v) := by
    rw [hquad_eq v]
    refine Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_pos (Finset.mem_filter.mp hj).2 (mem_posCoeffOrthant_iff.mp hc_pos _)).le
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hq_star j hj b).2.2.2.2 a) (sq_nonneg _))
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have h0' := h0.symm
  rw [hquad_eq v] at h0'
  have hJ_zero : ∀ j ∈ J, ∑ b : ↥Aneg, δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
      ∑ a ∈ polytopeVerticesFinset (Δ j),
        simplexBarycentricCoord (Δ j) b.1 a * (∑ i : Fin n, (a i - b.1 i) * v i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_pos (Finset.mem_filter.mp hj).2 (mem_posCoeffOrthant_iff.mp hc_pos _)).le
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hq_star j hj b).2.2.2.2 a) (sq_nonneg _))).mp h0'
  have hpair_zero : ∀ j ∈ J, ∀ b : ↥Aneg, ∀ a ∈ polytopeVerticesFinset (Δ j),
      0 < simplexBarycentricCoord (Δ j) b.1 a →
        ∑ i : Fin n, a i * v i = ∑ i : Fin n, b.1 i * v i := by
    intro j hj b a ha hlam_pos
    have hb_zero : δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ *
        ∑ u ∈ polytopeVerticesFinset (Δ j),
          simplexBarycentricCoord (Δ j) b.1 u * (∑ i : Fin n, (u i - b.1 i) * v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
        mul_nonneg (mul_pos (Finset.mem_filter.mp hj).2 (mem_posCoeffOrthant_iff.mp hc_pos _)).le
          (Finset.sum_nonneg fun u _ ↦
            mul_nonneg ((hq_star j hj b').2.2.2.2 u) (sq_nonneg _))).mp (hJ_zero j hj)
        b (Finset.mem_univ b)
    have hcb : 0 < δ j * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
      mul_pos (Finset.mem_filter.mp hj).2 (mem_posCoeffOrthant_iff.mp hc_pos _)
    have hsum_u0 : ∑ u ∈ polytopeVerticesFinset (Δ j),
        simplexBarycentricCoord (Δ j) b.1 u * (∑ i : Fin n, (u i - b.1 i) * v i) ^ 2 = 0 :=
      (mul_eq_zero.mp hb_zero).resolve_left hcb.ne'
    have hterm_a0 : simplexBarycentricCoord (Δ j) b.1 a *
        (∑ i : Fin n, (a i - b.1 i) * v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg ((hq_star j hj b).2.2.2.2 u) (sq_nonneg _)).mp hsum_u0 a ha
    have hsq0 : (∑ i : Fin n, (a i - b.1 i) * v i) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm_a0).resolve_left hlam_pos.ne'
    have hdiff0 : ∑ i : Fin n, (a i - b.1 i) * v i = 0 := sq_eq_zero_iff.mp hsq0
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hdiff0
    exact sub_eq_zero.mp hdiff0
  obtain ⟨a_max, ha_max, ha_max_ge⟩ :=
    Finset.exists_max_image Apos (fun a ↦ ∑ i : Fin n, a i * v i) hns.apos_nonempty
  have hca_pos : 0 < c ⟨a_max, Finset.mem_union_left _ ha_max⟩ :=
    mem_posCoeffOrthant_iff.mp hc_pos _
  have hca_eq := (mem_decompSolSet_iff.mp hδ_sol).2 ⟨a_max, ha_max⟩
  dsimp only [c] at hca_pos
  dsimp only at hca_eq
  rw [hca_eq] at hca_pos
  have hex_j : ∃ j : Fin r, 0 < δ j * ∑ b : ↥Aneg,
      simplexBarycentricCoord (Δ j) b.1 a_max * c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    by_contra hall; push Not at hall
    have hle0 : 0 ≤ ∑ k : Fin r, δ k * ∑ b : ↥Aneg,
        simplexBarycentricCoord (Δ k) b.1 a_max * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (hδ_nn k) (Finset.sum_nonneg fun b _ ↦
          mul_nonneg (simplexBarycentricCoord_nonneg (hΔ_simp k) (hAneg_Δ k b.2) a_max)
            (mem_posCoeffOrthant_iff.mp hc_pos _).le)
    have hle0' : ∑ k : Fin r, δ k * ∑ b : ↥Aneg,
        simplexBarycentricCoord (Δ k) b.1 a_max * c ⟨b.1, Finset.mem_union_right _ b.2⟩ ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hall k
    linarith
  obtain ⟨j₁, hj₁_pos⟩ := hex_j
  have hδj₁_pos : 0 < δ j₁ := by
    by_contra hle
    have h0' : δ j₁ = 0 := le_antisymm (not_lt.mp hle) (hδ_nn j₁)
    rw [h0', zero_mul] at hj₁_pos; exact lt_irrefl 0 hj₁_pos
  have hj₁J : j₁ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hδj₁_pos⟩
  have hsum_b_pos : 0 < ∑ b : ↥Aneg,
      simplexBarycentricCoord (Δ j₁) b.1 a_max * c ⟨b.1, Finset.mem_union_right _ b.2⟩ :=
    pos_of_mul_pos_right hj₁_pos (hδ_nn j₁)
  have hex_b : ∃ b : ↥Aneg,
      0 < simplexBarycentricCoord (Δ j₁) b.1 a_max * c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos fun b (_ : b ∈ Finset.univ) ↦ hall b]
  obtain ⟨b₁, hb₁_pos⟩ := hex_b
  have hlam_b₁_pos : 0 < simplexBarycentricCoord (Δ j₁) b₁.1 a_max :=
    pos_of_mul_pos_left hb₁_pos (mem_posCoeffOrthant_iff.mp hc_pos _).le
  have ha_max_V : a_max ∈ polytopeVerticesFinset (Δ j₁) := by
    by_contra hnot
    rw [simplexBarycentricCoord_eq_zero_of_notMem hnot] at hlam_b₁_pos
    exact lt_irrefl 0 hlam_b₁_pos
  have hmax_eq_b₁ : ∑ i : Fin n, a_max i * v i = ∑ i : Fin n, b₁.1 i * v i :=
    hpair_zero j₁ hj₁J b₁ a_max ha_max_V hlam_b₁_pos
  have hfull_pos : IsFullDim Apos := by
    rw [isFullDim_iff, ← supportDim_union_eq_left (hrelint.trans intrinsicInterior_subset)]
    exact isFullDim_iff.mp hfull
  have htop := affineSpan_supportHull_eq_top hns.apos_nonempty hfull_pos
  have hb₁_int := TauCeti.mem_intrinsicInterior_iff_eventually.mp (hrelint b₁.2)
  have htend : Tendsto (fun s : ℝ ↦ b₁.1 + s • v) (𝓝 (0 : ℝ)) (𝓝 b₁.1) := by
    have hc : ContinuousAt (fun s : ℝ ↦ b₁.1 + s • v) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rwa [ContinuousAt, zero_smul, add_zero] at hc
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), b₁.1 + s • v ∈ supportHull Apos :=
    (htend.eventually hb₁_int.2).mono fun s hs ↦ hs (htop ▸ AffineSubspace.mem_top _ _ _)
  obtain ⟨ε, hε_pos, hε_mem⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem_hull : b₁.1 + (ε / 2) • v ∈ convexHull ℝ (Apos : Set (Fin n → ℝ)) := by
    rw [← supportHull_def]
    exact hε_mem (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos)
  obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp hmem_hull
  have hdot_le : (∑ i : Fin n, b₁.1 i * v i) + (ε / 2) * ∑ i : Fin n, v i ^ 2 ≤
      ∑ i : Fin n, a_max i * v i := by
    have hdot1 : (∑ i : Fin n, (b₁.1 + (ε / 2) • v) i * v i) =
        (∑ i : Fin n, b₁.1 i * v i) + (ε / 2) * ∑ i : Fin n, v i ^ 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, mul_assoc, ← sq]
    have hdot2 : (∑ i : Fin n, (∑ a ∈ Apos, w a • a) i * v i) =
        ∑ a ∈ Apos, w a * ∑ i : Fin n, a i * v i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hdot1, ← hw_comb, hdot2]
    calc ∑ a ∈ Apos, w a * ∑ i : Fin n, a i * v i
        ≤ ∑ a ∈ Apos, w a * ∑ i : Fin n, a_max i * v i :=
          Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (ha_max_ge a ha) (hw_nn a ha)
      _ = ∑ i : Fin n, a_max i * v i := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hv_sq_le : ∑ i : Fin n, v i ^ 2 ≤ 0 := by nlinarith [half_pos hε_pos, hmax_eq_b₁]
  have hv_sq0 : ∀ i : Fin n, v i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (v k)).mp
      (le_antisymm hv_sq_le (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k))) i (Finset.mem_univ i)
  ext i; exact sq_eq_zero_iff.mp (hv_sq0 i)

/-- **Lemma 4.4(ii) (positive definite Hessian for signomials)**
(`main.tex:2046-2065`): if $(\mathcal{A}_+, \mathcal{A}_-)$
is full dimensional and nonseparable with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ has $x_* \in \mathrm{Sing}_{>0}(f)$, then
$\mathrm{Hess}(f)(x_*)$ is positive definite, proved under standard Lean axioms. -/
theorem hessianMatrix_posDef_of_isNonseparable_mem_posSingSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) {x_star : Fin n → ℝ}
    (hx : x_star ∈ posSingSet f) :
    (hessianMatrix (evalSignomial f) x_star).PosDef := by
  have hx_orth : x_star ∈ Signomial.posOrthant n := (mem_posSingSet_iff.mp hx).1
  let g := scaleSignomial x_star f
  have hg_supp : g ∈ signomialSet Apos Aneg :=
    mem_signomialSet_iff.mpr ((hasSignedSupport_scaleSignomial_iff hx_orth).mpr
      (mem_signomialSet_iff.mp hf))
  have hg_one : (1 : Fin n → ℝ) ∈ posSingSet g :=
    (one_mem_posSingSet_scaleSignomial_iff hx_orth).mpr hx
  have hg_pd : (hessianMatrix (evalSignomial g) 1).PosDef :=
    hessianMatrix_posDef_of_isNonseparable_mem_one hfull hns hrelint hg_supp hg_one
  rw [show g = scaleSignomial x_star f from rfl,
    hessianMatrix_evalSignomial_scaleSignomial_one f hx_orth] at hg_pd
  have hunit : IsUnit (Matrix.diagonal x_star) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Signomial.mem_posOrthant_iff.mp hx_orth i).ne'
  have hdiag_star : star (Matrix.diagonal x_star) = Matrix.diagonal x_star := by
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  have hg_pd' :
      (star (Matrix.diagonal x_star) * hessianMatrix (evalSignomial f) x_star *
        Matrix.diagonal x_star).PosDef := by
    simpa [hdiag_star] using hg_pd
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mp hg_pd'

/-- **Lemma 4.4(ii) (positive Hessian determinant for signomials)**
(`main.tex:2046-2052`): if $(\mathcal{A}_+, \mathcal{A}_-)$
is full dimensional and nonseparable with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and
$f \in \mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ has $x_* \in \mathrm{Sing}_{>0}(f)$, then
$\det(\mathrm{Hess}(f)(x_*)) > 0$, proved under standard Lean axioms. -/
theorem det_hessianMatrix_pos_of_isNonseparable_mem_posSingSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hns : IsNonseparable Apos Aneg)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) {x_star : Fin n → ℝ}
    (hx : x_star ∈ posSingSet f) :
    0 < (hessianMatrix (evalSignomial f) x_star).det :=
  (hessianMatrix_posDef_of_isNonseparable_mem_posSingSet hfull hns hrelint hf hx).det_pos

/-- **Lemma 4.4(ii) (positive definite Hessian for Laurent polynomials)**
(`main.tex:2046-2052`), proved under standard Lean axioms. -/
theorem hessianMatrix_laurent_posDef_of_isNonseparable_mem_posSingSet {n : ℕ}
    [DecidableEq (Fin n → ℝ)] (p : LaurentPoly n ℝ)
    (hfull : IsFullDim (posSupport (laurentToSignomial p) ∪ negSupport (laurentToSignomial p)))
    (hns : IsNonseparable (posSupport (laurentToSignomial p)) (negSupport (laurentToSignomial p)))
    (hrelint : (negSupport (laurentToSignomial p) : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (posSupport (laurentToSignomial p))))
    {x_star : Fin n → ℝ} (hx : x_star ∈ posSingSet (laurentToSignomial p)) :
    (hessianMatrix (evalLaurent p) x_star).PosDef := by
  have heq : evalLaurent p = evalSignomial (laurentToSignomial p) :=
    funext fun x ↦ (evalSignomial_laurentToSignomial p x).symm
  rw [heq]
  have hp_supp : laurentToSignomial p ∈
      signomialSet (posSupport (laurentToSignomial p)) (negSupport (laurentToSignomial p)) :=
    mem_signomialSet_iff.mpr (by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩)
  exact hessianMatrix_posDef_of_isNonseparable_mem_posSingSet hfull hns hrelint hp_supp hx

/-- **Lemma 4.4(ii) (positive Hessian determinant for Laurent polynomials)**
(`main.tex:2046-2052`): if $p$ has full-dimensional
nonseparable signed support $(\mathcal{A}_+, \mathcal{A}_-)$ with
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$ and
$x_* \in \mathrm{Sing}_{>0}(p)$, then $\det(\mathrm{Hess}(p)(x_*)) > 0$, under standard axioms. -/
theorem det_hessianMatrix_laurent_pos_of_isNonseparable_mem_posSingSet {n : ℕ}
    [DecidableEq (Fin n → ℝ)] (p : LaurentPoly n ℝ)
    (hfull : IsFullDim (posSupport (laurentToSignomial p) ∪ negSupport (laurentToSignomial p)))
    (hns : IsNonseparable (posSupport (laurentToSignomial p)) (negSupport (laurentToSignomial p)))
    (hrelint : (negSupport (laurentToSignomial p) : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (posSupport (laurentToSignomial p))))
    {x_star : Fin n → ℝ} (hx : x_star ∈ posSingSet (laurentToSignomial p)) :
    0 < (hessianMatrix (evalLaurent p) x_star).det :=
  (hessianMatrix_laurent_posDef_of_isNonseparable_mem_posSingSet p hfull hns hrelint hx).det_pos

end Lemma44

/-! ### 3. Viro critical-system map and Jacobian definitions -/

section ViroCritDefs

/-- Viro critical-system map $(t, x) \mapsto F(c \star t^h, x)$ on $\mathbb{R}^{n+1}$
(signomial form, real lifting heights $h \colon \mathcal{A} \to \mathbb{R}$). -/
noncomputable def viroCritMapSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    (tx : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  critSystem Apos Aneg (viroCoeff c h (tx 0)) (Fin.tail tx)

theorem viroCritMapSignomial_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (tx : Fin (n + 1) → ℝ) :
    viroCritMapSignomial Apos Aneg c h tx =
      critSystem Apos Aneg (viroCoeff c h (tx 0)) (Fin.tail tx) := by rfl

/-- Calculus Jacobian matrix $J_F(t, x) \in \mathbb{R}^{(n+1) \times (n+1)}$ of the Viro critical
system $(t, x) \mapsto F(c \star t^h, x)$ (signomial form). -/
noncomputable def viroCritJacobianSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  jacobianMatrix (viroCritMapSignomial Apos Aneg c h) (Fin.cons t x)

theorem viroCritJacobianSignomial_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    viroCritJacobianSignomial Apos Aneg c h t x =
      jacobianMatrix (viroCritMapSignomial Apos Aneg c h) (Fin.cons t x) := by rfl

/-- Viro critical-system map $(t, x) \mapsto F(c \star t^h, x)$ for integer exponents
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$ and real lifting heights $h$. -/
noncomputable def viroCritMap {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    (tx : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  viroCritMapSignomial (castSupport Apos) (castSupport Aneg)
    (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) tx

theorem viroCritMap_def {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (tx : Fin (n + 1) → ℝ) :
    viroCritMap Apos Aneg c h tx = viroCritMapSignomial (castSupport Apos) (castSupport Aneg)
      (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) tx := by rfl

/-- Calculus Jacobian matrix $J_F(t, x)$ for integer exponents
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$ and real lifting heights $h$. -/
noncomputable def viroCritJacobian {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  viroCritJacobianSignomial (castSupport Apos) (castSupport Aneg)
    (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) t x

theorem viroCritJacobian_def {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    viroCritJacobian Apos Aneg c h t x = viroCritJacobianSignomial (castSupport Apos)
      (castSupport Aneg) (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) t x := by rfl

end ViroCritDefs

end Papers.arxiv_2512_07373
