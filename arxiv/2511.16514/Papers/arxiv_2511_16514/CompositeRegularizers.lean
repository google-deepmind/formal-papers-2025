module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.RegularizersBasic
public import Papers.arxiv_2511_16514.SortedL1

import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Composite Polyhedral Regularizers, 1D Total Variation, and Poisson KL Regularization

Formalization of Proposition 4.3, Section 4 Example (iv) (1D total variation semi-norm), and
the Section 5.4 nonnegative $\ell_1$ regularizer and Poisson KL divergence Hessian computations of
Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods with effective
subspaces for polyhedral regularization* (`arXiv:2511.16514`).

## Main declarations

- **Composite polyhedral regularizers**: `effectiveSubspace_comp_of_conjugate_attained`,
  `prop_composite_effectiveSubspace`.
- **1D total variation semi-norm**: `diffOp1D`, `tv1DFun`, `isPolyhedralConvexFun_tv1DFun`,
  `surjective_diffOp1D`, `adjoint_diffOp1D_eq_iff`, `dom_fenchelConjugate_tv1DFun`,
  `effectiveSubspace_tv1DFun`.
- **Nonnegative $\ell_1$ regularizer and Poisson KL Hessian**: `nonnegOrthant`, `nonnegL1Box`,
  `nonnegL1Fun`, `isPolyhedralConvexFun_nonnegL1Fun`, `fenchelConjugate_nonnegL1Fun`,
  `normalCone_nonnegL1Box`, `effectiveSubspace_nonnegL1Fun`, `proximalMap_nonnegL1Fun`,
  `proximalMap_nonnegL1Fun_eq_proj_softThreshold`, `poissonKLFun`, `contDiffAt_poissonKLFun`,
  `gradient_poissonKLFun`, `hessianOp_poissonKLFun`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Proposition 4.3, Section 4, Eqs. (17)–(18): `effectiveSubspace_comp_of_conjugate_attained`,
  `prop_composite_effectiveSubspace`.
- Section 4, Eqs. (21)–(24): `diffOp1D`, `tv1DFun`, `isPolyhedralConvexFun_tv1DFun`,
  `surjective_diffOp1D`, `adjoint_diffOp1D_eq_iff`, `dom_fenchelConjugate_tv1DFun`,
  `effectiveSubspace_tv1DFun`.
- Section 5.4 (Eq. (2) and the nonnegative $\ell_1$ proximal formula): `nonnegOrthant`,
  `nonnegL1Box`, `nonnegL1Fun`, `isPolyhedralConvexFun_nonnegL1Fun`,
  `fenchelConjugate_nonnegL1Fun`, `normalCone_nonnegL1Box`, `effectiveSubspace_nonnegL1Fun`,
  `proximalMap_nonnegL1Fun`, `proximalMap_nonnegL1Fun_eq_proj_softThreshold`, `poissonKLFun`,
  `contDiffAt_poissonKLFun`, `gradient_poissonKLFun`, `hessianOp_poissonKLFun`.

## Formalization notes

1. In `arXiv:2511.16514v3`, Section 5.4, the closed form
   $\max(0, \mathrm{sign}(v) \odot (|v| - \alpha\lambda))$ for the nonnegative $\ell_1$ proximal
   operator omits the positive-part clamp around $|v| - \alpha\lambda$; the exact formula is
   $\max(0, v_i - \alpha\lambda) = \max(0, \mathrm{sign}(v_i) \max(0, |v_i| - \alpha\lambda))$
   for $\alpha > 0$ and $\lambda > 0$.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

/-! ### Private Euclidean inner-product helpers -/

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma ofLp_single {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a).ofLp j = if j = i then a else 0 := by
  rw [PiLp.ofLp_single, Pi.single_apply]

private lemma inner_single_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (a : ℝ) :
    ⟪v, EuclideanSpace.single i a⟫_ℝ = v.ofLp i * a := by
  rw [inner_eq_sum]
  simp

/-! ### 1. Composite Functions (Proposition 4.3) -/

section CompositeFunctions

private lemma vectorSpan_preimage_eq_comap {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {S : Set H₂} (hS_range : S ⊆ Set.range K) (hS_ne : S.Nonempty) :
    vectorSpan ℝ (K ⁻¹' S) = (vectorSpan ℝ S).comap K.toLinearMap := by
  obtain ⟨w₀, hw₀⟩ := hS_ne
  obtain ⟨x₀, hx₀⟩ := hS_range hw₀
  have hx₀_mem : x₀ ∈ K ⁻¹' S := by simpa [Set.mem_preimage, hx₀] using hw₀
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀_mem, vectorSpan_eq_span_vsub_set_right ℝ hw₀]
  let A : Set H₁ := (· -ᵥ x₀) '' (K ⁻¹' S)
  let B : Set H₂ := (· -ᵥ w₀) '' S
  have hB_range : B ⊆ Set.range K := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := hS_range hw
    exact ⟨x - x₀, by simp [vsub_eq_sub, hx₀]⟩
  have hAB : A = K ⁻¹' B := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨K x, hx, by simp [vsub_eq_sub, hx₀]⟩
    · rintro ⟨w, hw, hw_eq⟩
      have hw_eq' : K u = w - w₀ := by simpa [vsub_eq_sub] using hw_eq.symm
      refine ⟨u + x₀, ?_, by simp [vsub_eq_sub]⟩
      change K (u + x₀) ∈ S
      rw [map_add, hw_eq', hx₀, sub_add_cancel]
      exact hw
  have h0B : (0 : H₂) ∈ B := ⟨w₀, hw₀, vsub_self w₀⟩
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro u hu
    change K u ∈ Submodule.span ℝ B
    change u ∈ A at hu
    rw [hAB] at hu
    exact Submodule.subset_span hu
  · intro x hx
    change K x ∈ Submodule.span ℝ B at hx
    have hmap : Submodule.map K.toLinearMap (Submodule.span ℝ A) = Submodule.span ℝ B := by
      rw [Submodule.map_span, hAB]
      congr 1
      exact Set.image_preimage_eq_iff.mpr hB_range
    rw [← hmap, Submodule.mem_map] at hx
    obtain ⟨x', hx'_mem, hx'_eq⟩ := hx
    change K x' = K x at hx'_eq
    have hdiff : x - x' ∈ A := by
      rw [hAB]
      change K (x - x') ∈ B
      rw [map_sub, hx'_eq, sub_self]
      exact h0B
    have hsum : x = (x - x') + x' := by abel
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.subset_span hdiff) hx'_mem

/-- **Remark following Proposition 4.3 (general composite effective subspace).** For any proper
convex lower semicontinuous function `h : H₂ → EReal` and continuous linear map `K : H₁ →L[ℝ] H₂`
between real Hilbert spaces, if `y` satisfies `K† y = z` and `(h ∘ K)*(z) = h*(y)` with
`∂h*(y) ∩ range K` nonempty, then
`effectiveSubspace (h ∘ K) z = (vectorSpan ℝ (∂h*(y) ∩ range K)).comap K`. -/
theorem effectiveSubspace_comp_of_conjugate_attained {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (K : H₁ →L[ℝ] H₂) {h : H₂ → EReal}
    (hh_conv : Convex ℝ {p : H₂ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (hh_bot : ∀ y, h y ≠ ⊥)
    {z : H₁} {y : H₂} (hy_adj : K.adjoint y = z)
    (hy_eq : TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z =
      TauCeti.fenchelConjugate (innerₗ H₂) h y)
    (hne : (TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) y ∩
      Set.range K).Nonempty) :
    effectiveSubspace (h ∘ K) z =
      (vectorSpan ℝ (TauCeti.subdifferential (innerₗ H₂)
        (TauCeti.fenchelConjugate (innerₗ H₂) h) y ∩ Set.range K)).comap K.toLinearMap := by
  have hh_bi : TauCeti.fenchelConjugate (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) = h :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hh_conv hh_lsc hh_bot
  have hg_conv : Convex ℝ {p : H₁ × ℝ | (h ∘ K) p.1 ≤ (p.2 : EReal)} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have h1 : (K p₁.1, p₁.2) ∈ {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := hp₁
    have h2 : (K p₂.1, p₂.2) ∈ {q : H₂ × ℝ | h q.1 ≤ (q.2 : EReal)} := hp₂
    simpa [Function.comp_apply, map_add, map_smul] using hh_conv h1 h2 ha hb hab
  have hg_lsc : LowerSemicontinuous (h ∘ K) := hh_lsc.comp K.continuous
  have hg_bot : ∀ x, (h ∘ K) x ≠ ⊥ := fun x ↦ hh_bot (K x)
  have hg_bi :
      TauCeti.fenchelConjugate (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K)) =
        h ∘ K :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_bot
  have hsub_eq :
      TauCeti.subdifferential (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K)) z =
        K ⁻¹' (TauCeti.subdifferential (innerₗ H₂)
          (TauCeti.fenchelConjugate (innerₗ H₂) h) y ∩ Set.range K) := by
    ext x
    have h1 : x ∈ TauCeti.subdifferential (innerₗ H₁)
        (TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K)) z ↔
        z ∈ TauCeti.subdifferential (innerₗ H₁) (h ∘ K) x := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H₁) (f := h ∘ K)
        (x := x) (y := z) (by rw [flip_innerₗ]; exact congrFun hg_bi x)
      rwa [flip_innerₗ] at hrec
    have h2 : K x ∈ TauCeti.subdifferential (innerₗ H₂)
        (TauCeti.fenchelConjugate (innerₗ H₂) h) y ↔
        y ∈ TauCeti.subdifferential (innerₗ H₂) h (K x) := by
      have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H₂) (f := h)
        (x := K x) (y := y) (by rw [flip_innerₗ]; exact congrFun hh_bi (K x))
      rwa [flip_innerₗ] at hrec
    rw [Set.mem_preimage, Set.mem_inter_iff, and_iff_left (Set.mem_range_self x),
      h1, h2, TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
      TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq]
    simp only [Function.comp_apply, innerₗ_apply_apply]
    rw [hy_eq, ← hy_adj, ContinuousLinearMap.adjoint_inner_right]
  rw [effectiveSubspace_def, hsub_eq]
  exact vectorSpan_preimage_eq_comap K Set.inter_subset_right hne

/-- **Proposition 4.3 (Composite functions, Section 4, Eqs. (17)–(18)).** Let
`K : H₁ →L[ℝ] H₂` be a continuous linear operator between finite-dimensional real inner product
spaces and `h : H₂ → EReal` a polyhedral convex function with `∃ x₀, h (K x₀) ≠ ⊤`. Then for every
`z` in the effective domain of `(h ∘ K)*`:
1. there exists `y : H₂` satisfying `K† y = z` and `(h ∘ K)*(z) = h*(y)`; and
2. for every such `y`,
   `effectiveSubspace (h ∘ K) z = (vectorSpan ℝ (∂h*(y) ∩ Set.range K)).comap K.toLinearMap`. -/
theorem prop_composite_effectiveSubspace {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    (K : H₁ →L[ℝ] H₂) {h : H₂ → EReal} (hh : VariationalAnalysis.IsPolyhedralConvexFun h)
    (hdom : ∃ x₀ : H₁, h (K x₀) ≠ ⊤) {z : H₁}
    (hz : TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z ≠ ⊤) :
    (∃ y : H₂, K.adjoint y = z ∧
      TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z =
        TauCeti.fenchelConjugate (innerₗ H₂) h y) ∧
    ∀ y : H₂, K.adjoint y = z →
      TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K) z =
        TauCeti.fenchelConjugate (innerₗ H₂) h y →
      effectiveSubspace (h ∘ K) z =
        (vectorSpan ℝ (TauCeti.subdifferential (innerₗ H₂)
          (TauCeti.fenchelConjugate (innerₗ H₂) h) y ∩ Set.range K)).comap K.toLinearMap := by
  refine ⟨VariationalAnalysis.exists_adjoint_eq_fenchelConjugate_comp_linear K hh hdom hz,
    fun y hy_adj hy_eq ↦ ?_⟩
  have hhK : VariationalAnalysis.IsPolyhedralConvexFun (h ∘ K) :=
    VariationalAnalysis.isPolyhedralConvexFun_comp_linear K hh hdom
  obtain ⟨x₀, hx₀⟩ := hhK.nonempty_subdifferential_fenchelConjugate hz
  have hz_sub : z ∈ TauCeti.subdifferential (innerₗ H₁) (h ∘ K) x₀ := by
    have hbi : TauCeti.fenchelConjugate (innerₗ H₁).flip
        (TauCeti.fenchelConjugate (innerₗ H₁) (h ∘ K)) x₀ = (h ∘ K) x₀ := by
      rw [flip_innerₗ]
      exact congrFun hhK.fenchelConjugate_fenchelConjugate x₀
    have hrec := (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (B := innerₗ H₁) (f := h ∘ K) (x := x₀) (y := z) hbi).mp
    rw [flip_innerₗ] at hrec
    exact hrec hx₀
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ H₂) h (K x₀) := by
    rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq] at hz_sub ⊢
    simp only [Function.comp_apply, innerₗ_apply_apply] at hz_sub ⊢
    rw [← hy_eq, ← ContinuousLinearMap.adjoint_inner_right, hy_adj]
    exact hz_sub
  have hKx₀ : K x₀ ∈ TauCeti.subdifferential (innerₗ H₂)
      (TauCeti.fenchelConjugate (innerₗ H₂) h) y := by
    have hrec :=
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H₂) hy_sub
    rwa [flip_innerₗ] at hrec
  exact effectiveSubspace_comp_of_conjugate_attained K hh.convex_epigraph hh.lowerSemicontinuous
    hh.isProper.ne_bot hy_adj hy_eq ⟨K x₀, hKx₀, Set.mem_range_self x₀⟩

end CompositeFunctions

/-! ### 2. 1D Total Variation Semi-Norm (Section 4, Example (iv)) -/

section TotalVariation1D

/-- The `m × (m + 1)` 1D finite-difference operator `(D x)_i = x_i - x_{i+1}`
(Section 4, Eq. (21)). -/
noncomputable def diffOp1D (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ x.ofLp i.castSucc - x.ofLp i.succ
      map_add' := fun x y ↦ by
        ext i
        change (x.ofLp i.castSucc + y.ofLp i.castSucc) - (x.ofLp i.succ + y.ofLp i.succ) =
          (x.ofLp i.castSucc - x.ofLp i.succ) + (y.ofLp i.castSucc - y.ofLp i.succ)
        ring
      map_smul' := fun c x ↦ by
        ext i
        change (c * x.ofLp i.castSucc) - (c * x.ofLp i.succ) =
          c * (x.ofLp i.castSucc - x.ofLp i.succ)
        ring }

/-- Definitional unfolding of `diffOp1D`. -/
theorem diffOp1D_def (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    diffOp1D m x = WithLp.toLp 2 fun i : Fin m ↦ x.ofLp i.castSucc - x.ofLp i.succ := by
  rw [diffOp1D]; rfl

/-- Coordinate evaluation of `diffOp1D`. -/
@[simp]
theorem diffOp1D_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (diffOp1D m x).ofLp i = x.ofLp i.castSucc - x.ofLp i.succ := by
  rw [diffOp1D_def]

/-- The 1D total variation semi-norm `g(x) = ‖D x‖₁` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def tv1DFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) : EReal :=
  l1Fun (diffOp1D m x)

/-- Definitional unfolding of `tv1DFun`. -/
theorem tv1DFun_def (m : ℕ) :
    tv1DFun m = fun x ↦ l1Fun (diffOp1D m x) := by
  ext x; rw [tv1DFun]

/-- Pointwise evaluation of `tv1DFun`. -/
theorem tv1DFun_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tv1DFun m x = l1Fun (diffOp1D m x) := by
  rw [tv1DFun]

/-- The 1D total variation semi-norm is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_tv1DFun (m : ℕ) :
    VariationalAnalysis.IsPolyhedralConvexFun (tv1DFun m) := by
  rw [tv1DFun_def]
  exact VariationalAnalysis.isPolyhedralConvexFun_comp_linear (diffOp1D m)
    (isPolyhedralConvexFun_l1Fun m) ⟨0, by simp⟩

/-- The 1D finite-difference operator `diffOp1D m` is surjective. -/
theorem surjective_diffOp1D (m : ℕ) : Function.Surjective (diffOp1D m) := by
  intro w
  let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun j : Fin (m + 1) ↦
    -(∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < j.val), w.ofLp k)
  refine ⟨x, ?_⟩
  ext i
  rw [diffOp1D_apply]
  change -(∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < i.val), w.ofLp k) -
      -(∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < i.val + 1), w.ofLp k) = w.ofLp i
  have hfilt :
      Finset.univ.filter (fun k : Fin m ↦ k.val < i.val + 1) =
        insert i (Finset.univ.filter (fun k : Fin m ↦ k.val < i.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun k : Fin m ↦ k.val < i.val) := by simp
  rw [hfilt, Finset.sum_insert hnotmem]
  ring

private lemma adjoint_diffOp1D_apply (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) (j : Fin (m + 1)) :
    ((diffOp1D m).adjoint y).ofLp j =
      (if h : j.val < m then y.ofLp ⟨j.val, h⟩ else 0) -
        (if h : 0 < j.val then y.ofLp ⟨j.val - 1, by omega⟩ else 0) := by
  have hinner : ((diffOp1D m).adjoint y).ofLp j =
      ⟪(diffOp1D m).adjoint y, EuclideanSpace.single j 1⟫_ℝ := by
    rw [inner_single_right, mul_one]
  rw [hinner, ContinuousLinearMap.adjoint_inner_left, inner_eq_sum]
  have hterm (k : Fin m) :
      y.ofLp k * (diffOp1D m (EuclideanSpace.single j 1)).ofLp k =
        (if k.castSucc = j then y.ofLp k else 0) - (if k.succ = j then y.ofLp k else 0) := by
    rw [diffOp1D_apply, ofLp_single, ofLp_single]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : j.val < m
    · rw [dite_eq_left h]
      rw [Finset.sum_eq_single ⟨j.val, h⟩]
      · simp
      · intro k _ hk
        have hne : k.castSucc ≠ j := by
          intro heq
          apply hk
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.castSucc ≠ j := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc] at hval
        omega
      simp [hne]
  · by_cases h : 0 < j.val
    · rw [dite_eq_left h]
      rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · have heq : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by simp; omega)
        simp [heq]
      · intro k _ hk
        have hne : k.succ ≠ j := by
          intro heq
          apply hk
          apply Fin.ext
          have hval := congrArg Fin.val heq
          simp only [Fin.val_succ] at hval
          dsimp
          omega
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.succ ≠ j := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_succ] at hval
        omega
      simp [hne]

/-- **Adjoint equation for 1D finite differences (Section 4, Eq. (23)).**
`(diffOp1D m).adjoint y = z` iff `∑ i, z i = 0` and `y k = ∑_{j ≤ k} z j` for every `k : Fin m`. -/
theorem adjoint_diffOp1D_eq_iff {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin (m + 1))} :
    (diffOp1D m).adjoint y = z ↔
      (∑ i : Fin (m + 1), z.ofLp i = 0) ∧
      ∀ k : Fin m,
        y.ofLp k = ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), z.ofLp j := by
  constructor
  · rintro rfl
    refine ⟨?_, fun k ↦ ?_⟩
    · let ones : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have hsum : ∑ i : Fin (m + 1), ((diffOp1D m).adjoint y).ofLp i =
          ⟪(diffOp1D m).adjoint y, ones⟫_ℝ := by
        rw [inner_eq_sum]; simp [ones]
      rw [hsum, ContinuousLinearMap.adjoint_inner_left]
      have hD : diffOp1D m ones = 0 := by ext k; simp [ones]
      rw [hD, inner_zero_right]
    · let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun j ↦
        if j.val ≤ k.val then (1 : ℝ) else 0
      have hDu : diffOp1D m u = EuclideanSpace.single k 1 := by
        ext r
        rw [diffOp1D_apply, ofLp_single]
        change (if r.val ≤ k.val then (1 : ℝ) else 0) -
            (if r.val + 1 ≤ k.val then (1 : ℝ) else 0) = if r = k then 1 else 0
        by_cases hrk : r = k
        · subst hrk; simp
        · have hne : r.val ≠ k.val := fun h ↦ hrk (Fin.ext h)
          by_cases hle : r.val ≤ k.val
          · have hlt : r.val + 1 ≤ k.val := by omega
            simp [hle, hlt, hrk]
          · have hgt : ¬ r.val + 1 ≤ k.val := by omega
            simp [hle, hgt, hrk]
      have hinner :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val),
            ((diffOp1D m).adjoint y).ofLp j =
          ⟪(diffOp1D m).adjoint y, u⟫_ℝ := by
        rw [inner_eq_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val ≤ k.val <;> simp [u, hj]
      rw [hinner, ContinuousLinearMap.adjoint_inner_left, hDu, inner_single_right, mul_one]
  · rintro ⟨hsum0, hy⟩
    ext j
    rw [adjoint_diffOp1D_apply]
    by_cases hj0 : 0 < j.val
    · by_cases hjm : j.val < m
      · rw [dite_eq_left hjm, dite_eq_left hj0, hy ⟨j.val, hjm⟩, hy ⟨j.val - 1, by omega⟩]
        have hfilt :
            Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val) =
              insert j (Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val - 1)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : j ∉ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt, Finset.sum_insert hnotmem]; ring
      · rw [dite_eq_right hjm, dite_eq_left hj0, hy ⟨j.val - 1, by omega⟩]
        have hj_eq : j.val = m := by omega
        have hfilt :
            Finset.univ =
              insert j (Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val - 1)) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
            Fin.ext_iff]
          omega
        have hnotmem : j ∉ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hsplit : ∑ r : Fin (m + 1), z.ofLp r =
            z.ofLp j +
              ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val - 1), z.ofLp r := by
          conv_lhs => rw [hfilt]
          exact Finset.sum_insert hnotmem
        linarith
    · have hj_eq : j.val = 0 := by omega
      rw [dite_eq_right hj0]
      by_cases hjm : j.val < m
      · rw [dite_eq_left hjm, hy ⟨j.val, hjm⟩, sub_zero]
        have hfilt : Finset.univ.filter (fun r : Fin (m + 1) ↦ r.val ≤ j.val) = {j} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
      · rw [dite_eq_right hjm, sub_self]
        have hm0 : m = 0 := by omega
        have hfilt : (Finset.univ : Finset (Fin (m + 1))) = {j} := by
          ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton] at hsum0
        exact hsum0.symm

/-- **Effective domain of the Fenchel conjugate of 1D TV.** `z ∈ dom (tv1DFun m)*` iff
`∑ i, z i = 0` and `|∑_{j ≤ k} z j| ≤ 1` for every `k : Fin m`. -/
theorem dom_fenchelConjugate_tv1DFun {m : ℕ} {z : EuclideanSpace ℝ (Fin (m + 1))} :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m + 1)))) (tv1DFun m) z ≠ ⊤ ↔
      (∑ i : Fin (m + 1), z.ofLp i = 0) ∧
      ∀ k : Fin m,
        |∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), z.ofLp j| ≤ 1 := by
  constructor
  · intro hz
    have htv : tv1DFun m = l1Fun ∘ diffOp1D m := tv1DFun_def m
    rw [htv] at hz
    obtain ⟨y, hy_adj, hy_eq⟩ :=
      VariationalAnalysis.exists_adjoint_eq_fenchelConjugate_comp_linear (diffOp1D m)
        (isPolyhedralConvexFun_l1Fun m) ⟨0, by simp⟩ hz
    rw [fenchelConjugate_l1Fun] at hy_eq
    have hy_mem : y ∈ lInfUnitBall m := by
      rw [← VariationalAnalysis.charIndicator_eq_top_iff.not_left]
      rw [← hy_eq]
      exact hz
    obtain ⟨hsum0, hy_val⟩ := adjoint_diffOp1D_eq_iff.mp hy_adj
    refine ⟨hsum0, fun k ↦ ?_⟩
    rw [← hy_val k]
    exact (mem_lInfUnitBall_iff.mp hy_mem) k
  · rintro ⟨hsum0, hbdd⟩
    let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), z.ofLp j
    have hy_adj : (diffOp1D m).adjoint y = z := adjoint_diffOp1D_eq_iff.mpr ⟨hsum0, fun _ ↦ rfl⟩
    have hy_mem : y ∈ lInfUnitBall m := mem_lInfUnitBall_iff.mpr fun k ↦ hbdd k
    have hle : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m + 1)))) (tv1DFun m) z ≤
        0 := by
      have htv : tv1DFun m = l1Fun ∘ diffOp1D m := tv1DFun_def m
      have hy_set : y ∈ {w | (diffOp1D m).adjoint w = z} := hy_adj
      calc
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m + 1)))) (tv1DFun m) z
            = ⨅ w ∈ {w | (diffOp1D m).adjoint w = z},
                TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) l1Fun w := by
          rw [htv, VariationalAnalysis.fenchelConjugate_comp_linear_eq_sInf (diffOp1D m)
            (isPolyhedralConvexFun_l1Fun m) ⟨0, by simp⟩]
        _ ≤ TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) l1Fun y :=
          iInf₂_le (f := fun w (_ : w ∈ {w | (diffOp1D m).adjoint w = z}) ↦
            TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) l1Fun w) y hy_set
        _ = 0 := by rw [fenchelConjugate_l1Fun, VariationalAnalysis.charIndicator_of_mem hy_mem]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top 0) hle

/-- **Effective subspace of the 1D total variation semi-norm (Section 4, Eqs. (22) and (24)).**
For `z ∈ dom (tv1DFun m)*`, `x ∈ effectiveSubspace (tv1DFun m) z` iff
`x_k = x_{k+1}` for every `k : Fin m` with `|∑_{j ≤ k} z j| < 1`. -/
theorem effectiveSubspace_tv1DFun {m : ℕ} {z x : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin (m + 1)))) (tv1DFun m) z ≠ ⊤) :
    x ∈ effectiveSubspace (tv1DFun m) z ↔
      ∀ k : Fin m,
        |∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val ≤ k.val), z.ofLp j| < 1 →
          x.ofLp k.castSucc = x.ofLp k.succ := by
  have htv : tv1DFun m = l1Fun ∘ diffOp1D m := tv1DFun_def m
  rw [htv] at hz ⊢
  obtain ⟨⟨y, hy_adj, hy_eq⟩, hprop⟩ :=
    prop_composite_effectiveSubspace (diffOp1D m) (isPolyhedralConvexFun_l1Fun m) ⟨0, by simp⟩ hz
  have hsub := hprop y hy_adj hy_eq
  rw [hsub, (surjective_diffOp1D m).range_eq, Set.inter_univ, ← effectiveSubspace_def]
  have hy_mem : y ∈ lInfUnitBall m := by
    rw [fenchelConjugate_l1Fun] at hy_eq
    rw [← VariationalAnalysis.charIndicator_eq_top_iff.not_left, ← hy_eq]
    exact hz
  change diffOp1D m x ∈ effectiveSubspace l1Fun y ↔ _
  rw [mem_effectiveSubspace_l1Fun_iff hy_mem]
  have hy_val := (adjoint_diffOp1D_eq_iff.mp hy_adj).2
  refine forall_congr' fun k ↦ ?_
  rw [← hy_val k, diffOp1D_apply, sub_eq_zero]

end TotalVariation1D

/-! ### 3. Nonnegative $\ell_1$ Regularizer and Poisson KL Hessian (Section 5.4) -/

section NonnegL1AndPoissonKL

/-- The nonnegative orthant `{x | ∀ i, 0 ≤ x i}` in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 ≤ x.ofLp i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (n : ℕ) :
    nonnegOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x.ofLp i} := by
  rw [nonnegOrthant]

/-- Membership characterization for `nonnegOrthant`. -/
@[simp]
theorem mem_nonnegOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x.ofLp i := by
  rw [nonnegOrthant]; rfl

/-- The upper-bounded box `(-∞, λ]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def nonnegL1Box (n : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, z.ofLp i ≤ lam}

/-- Definitional unfolding of `nonnegL1Box`. -/
theorem nonnegL1Box_def (n : ℕ) (lam : ℝ) :
    nonnegL1Box n lam = {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z.ofLp i ≤ lam} := by
  rw [nonnegL1Box]

/-- Membership characterization for `nonnegL1Box`. -/
@[simp]
theorem mem_nonnegL1Box_iff {n : ℕ} {lam : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ nonnegL1Box n lam ↔ ∀ i : Fin n, z.ofLp i ≤ lam := by
  rw [nonnegL1Box]; rfl

/-- The nonnegative $\ell_1$ regularizer `g(x) = λ ‖x‖₁ + δ_{ℝ₊ⁿ}(x)` from Section 5.4. -/
noncomputable def nonnegL1Fun {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * ∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (nonnegOrthant n) x

/-- Definitional unfolding of `nonnegL1Fun`. -/
theorem nonnegL1Fun_def (n : ℕ) (lam : ℝ) :
    (nonnegL1Fun (n := n) lam) = fun x ↦
      ((lam * ∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x := by
  ext x; rw [nonnegL1Fun]

/-- Pointwise evaluation of `nonnegL1Fun`. -/
@[simp]
theorem nonnegL1Fun_apply {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonnegL1Fun lam x =
      ((lam * ∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (nonnegOrthant n) x := by
  rw [nonnegL1Fun]

/-- Value of `nonnegL1Fun` on the nonnegative orthant. -/
theorem nonnegL1Fun_of_mem {n : ℕ} (lam : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) :
    nonnegL1Fun lam x = ((lam * ∑ i : Fin n, x.ofLp i : ℝ) : EReal) := by
  rw [nonnegL1Fun_apply, VariationalAnalysis.charIndicator_of_mem hx, add_zero]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- Value of `nonnegL1Fun` outside the nonnegative orthant. -/
theorem nonnegL1Fun_of_notMem {n : ℕ} (lam : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ nonnegOrthant n) :
    nonnegL1Fun lam x = ⊤ := by
  rw [nonnegL1Fun_apply, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- The nonnegative $\ell_1$ regularizer `nonnegL1Fun lam` is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_nonnegL1Fun (n : ℕ) (lam : ℝ) :
    VariationalAnalysis.IsPolyhedralConvexFun (nonnegL1Fun (n := n) lam) := by
  rw [VariationalAnalysis.isPolyhedralConvexFun_iff]
  refine ⟨TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩, ?_⟩
  · by_cases hx : x ∈ nonnegOrthant n
    · rw [nonnegL1Fun_of_mem lam hx]; exact EReal.coe_ne_bot _
    · rw [nonnegL1Fun_of_notMem lam hx]; exact top_ne_bot
  · rw [nonnegL1Fun_of_mem lam (fun _ ↦ le_rfl)]; exact EReal.coe_ne_top _
  · let fCoord : Fin n → (EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ) := fun i ↦
      ((innerSL ℝ (EuclideanSpace.single i (-1 : ℝ))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).toContinuousAffineMap
    let cVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ lam
    let fEpi : EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ :=
      ((innerSL ℝ cVec).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).toContinuousAffineMap
    have hepi : {p : EuclideanSpace ℝ (Fin n) × ℝ | nonnegL1Fun lam p.1 ≤ (p.2 : EReal)} =
        {p | ∀ i : Fin n, fCoord i p ≤ 0} ∩ {p | fEpi p ≤ 0} := by
      ext ⟨x, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, fCoord, fEpi,
        ContinuousLinearMap.coe_toContinuousAffineMap, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, sub_nonpos]
      have hcoord (i : Fin n) : ⟪EuclideanSpace.single i (-1 : ℝ), x⟫_ℝ ≤ 0 ↔ 0 ≤ x.ofLp i := by
        rw [real_inner_comm, inner_single_right]; constructor <;> intro h <;> linarith
      have hc : ⟪cVec, x⟫_ℝ = lam * ∑ i : Fin n, x.ofLp i := by
        rw [inner_eq_sum, Finset.mul_sum]
      simp only [hcoord, hc]
      by_cases hx : x ∈ nonnegOrthant n
      · rw [nonnegL1Fun_of_mem lam hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [nonnegL1Fun_of_notMem lam hx]
        simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_and]
        intro hall
        exact absurd hall hx
    rw [hepi]
    exact (TauCeti.isConvexPolyhedron_setOf_forall fCoord).inter
      (TauCeti.isConvexPolyhedron_setOf_le fEpi)

/-- **Fenchel conjugate of the nonnegative $\ell_1$ regularizer (Section 5.4).**
`(nonnegL1Fun lam)* = charIndicator (nonnegL1Box n lam)`. -/
theorem fenchelConjugate_nonnegL1Fun (n : ℕ) (lam : ℝ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nonnegL1Fun (n := n) lam) =
      VariationalAnalysis.charIndicator (nonnegL1Box n lam) := by
  ext z
  by_cases hz : z ∈ nonnegL1Box n lam
  · rw [VariationalAnalysis.charIndicator_of_mem hz]
    refine le_antisymm ?_ ?_
    · rw [TauCeti.fenchelConjugate_le_iff]
      intro x
      by_cases hx : x ∈ nonnegOrthant n
      · rw [nonnegL1Fun_of_mem lam hx, innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_zero,
          EReal.coe_le_coe_iff, inner_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have h1 : x.ofLp i * z.ofLp i - lam * x.ofLp i = (z.ofLp i - lam) * x.ofLp i := by ring
        rw [h1]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz i)) (hx i)
      · rw [nonnegL1Fun_of_notMem lam hx, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (nonnegL1Fun lam) 0 z
      rw [nonnegL1Fun_of_mem lam (fun _ ↦ le_rfl)] at h0
      simpa using h0
  · rw [VariationalAnalysis.charIndicator_of_notMem hz]
    simp only [mem_nonnegL1Box_iff, not_forall, not_le] at hz
    obtain ⟨i, hi⟩ := hz
    have hgt : ∀ r : ℝ, (r : EReal) <
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nonnegL1Fun lam) z := by
      intro r
      set d : ℝ := z.ofLp i - lam
      have hd : 0 < d := sub_pos.mpr hi
      set t : ℝ := (max r 0 + 1) / d
      have ht : 0 ≤ t := div_nonneg (by linarith [le_max_right r 0]) hd.le
      let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i t
      have hx : x ∈ nonnegOrthant n := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [x] using ht
        · simp [x, hji]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (nonnegL1Fun lam) x z
      rw [nonnegL1Fun_of_mem lam hx, innerₗ_apply_apply, ← EReal.coe_sub] at hle
      have hval : ⟪x, z⟫_ℝ - lam * ∑ j : Fin n, x.ofLp j = max r 0 + 1 := by
        rw [real_inner_comm, inner_single_right]
        have hsum : ∑ j : Fin n, x.ofLp j = t := by simp [x]
        rw [hsum]
        have h1 : z.ofLp i * t - lam * t = d * t := by simp [d]; ring
        rw [h1]
        exact mul_div_cancel₀ _ hd.ne'
      rw [hval] at hle
      have hlt : (r : EReal) < ((max r 0 + 1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])
      exact lt_of_lt_of_le hlt hle
    exact (EReal.eq_top_iff_forall_lt _).mpr hgt

/-- **Normal cone of the box `(-∞, λ]^n` (Section 5.4).** For `z ∈ nonnegL1Box n lam`,
`v ∈ ∂(nonnegL1Fun lam)*(z)` iff `v_i ≥ 0` when `z_i = lam` and `v_i = 0` when `z_i < lam`. -/
theorem normalCone_nonnegL1Box {n : ℕ} {lam : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ nonnegL1Box n lam) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (nonnegL1Fun lam)) z ↔
      ∀ i : Fin n, (z.ofLp i = lam → 0 ≤ v.ofLp i) ∧ (z.ofLp i < lam → v.ofLp i = 0) := by
  rw [fenchelConjugate_nonnegL1Fun, subdifferential_charIndicator_eq_normalCone,
    Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨-, hnorm⟩ i
    refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · let y : EuclideanSpace ℝ (Fin n) := z - EuclideanSpace.single i 1
      have hy : y ∈ nonnegL1Box n lam := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hyj : y.ofLp j = z.ofLp j - 1 := by simp [y]
          linarith [hz j]
        · have hyj : y.ofLp j = z.ofLp j := by simp [y, hji]
          rw [hyj]; exact hz j
      have hle := hnorm y hy
      have hsub : y - z = -(EuclideanSpace.single i (1 : ℝ)) := by simp [y]
      rw [hsub, inner_neg_right, inner_single_right, mul_one] at hle
      linarith
    · set ε : ℝ := (lam - z.ofLp i) / 2 with hε_def
      have hε : 0 < ε := by linarith
      have hstep (σ : ℝ) (hσ : |σ| = 1) : σ * ε * v.ofLp i ≤ 0 := by
        let y : EuclideanSpace ℝ (Fin n) := z + (σ * ε) • EuclideanSpace.single i 1
        have hy : y ∈ nonnegL1Box n lam := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hyj : y.ofLp j = z.ofLp j + σ * ε := by simp [y]
            have hσ_le : σ * ε ≤ ε := by
              have h1 : σ ≤ 1 := (le_abs_self σ).trans hσ.le
              nlinarith
            linarith
          · have hyj : y.ofLp j = z.ofLp j := by simp [y, hji]
            rw [hyj]; exact hz j
        have hle := hnorm y hy
        have hsub : y - z = (σ * ε) • EuclideanSpace.single i 1 := by simp [y]
        rw [hsub, real_inner_smul_right, inner_single_right, mul_one] at hle
        linarith
      nlinarith [hstep 1 (by norm_num), hstep (-1) (by norm_num)]
  · intro hv
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [inner_eq_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    change v.ofLp i * (y.ofLp i - z.ofLp i) ≤ 0
    rcases (hz i).lt_or_eq with hlt | heq
    · rw [(hv i).2 hlt, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos ((hv i).1 heq) (sub_nonpos.mpr (heq ▸ hy i))

/-- **Effective subspace of the nonnegative $\ell_1$ regularizer (Section 5.4).** For
`z ∈ nonnegL1Box n lam`, `v ∈ effectiveSubspace (nonnegL1Fun lam) z` iff `v_i = 0` for every `i`
with `z_i < lam`. -/
theorem effectiveSubspace_nonnegL1Fun {n : ℕ} {lam : ℝ} {z v : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ nonnegL1Box n lam) :
    v ∈ effectiveSubspace (nonnegL1Fun lam) z ↔ ∀ i : Fin n, z.ofLp i < lam → v.ofLp i = 0 := by
  rw [effectiveSubspace_def, fenchelConjugate_nonnegL1Fun,
    subdifferential_charIndicator_eq_normalCone,
    mem_vectorSpan_iff_exists_sub_of_convex_cone (Optimization.zero_mem_normalCone hz)
      (fun u hu w hw ↦ Optimization.add_mem_normalCone hu hw)
      (fun t ht u hu ↦ Optimization.smul_mem_normalCone ht hu)]
  have hnc (w : EuclideanSpace ℝ (Fin n)) :
      w ∈ Optimization.normalCone (nonnegL1Box n lam) z ↔
        ∀ i : Fin n, (z.ofLp i = lam → 0 ≤ w.ofLp i) ∧ (z.ofLp i < lam → w.ofLp i = 0) := by
    have h := normalCone_nonnegL1Box (lam := lam) (v := w) hz
    rwa [fenchelConjugate_nonnegL1Fun, subdifferential_charIndicator_eq_normalCone] at h
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩ i hi
    have hp0 := ((hnc p).mp hp i).2 hi
    have hq0 := ((hnc q).mp hq i).2 hi
    change p.ofLp i - q.ofLp i = 0
    rw [hp0, hq0, sub_self]
  · intro hv
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if z.ofLp i < lam then 0 else max (v.ofLp i) 0
    let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if z.ofLp i < lam then 0 else max (-v.ofLp i) 0
    have hp : p ∈ Optimization.normalCone (nonnegL1Box n lam) z := by
      rw [hnc]
      intro i
      refine ⟨fun heq ↦ by simp [p, heq], fun hlt ↦ by simp [p, hlt]⟩
    have hq : q ∈ Optimization.normalCone (nonnegL1Box n lam) z := by
      rw [hnc]
      intro i
      refine ⟨fun heq ↦ by simp [q, heq], fun hlt ↦ by simp [q, hlt]⟩
    refine ⟨p, hp, q, hq, ?_⟩
    ext i
    change v.ofLp i = p.ofLp i - q.ofLp i
    by_cases hi : z.ofLp i < lam
    · simp [p, q, hi, hv i hi]
    · simp only [p, q, hi, ite_false]
      rcases le_total 0 (v.ofLp i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring

/-- **Proximal operator of the nonnegative $\ell_1$ regularizer (Section 5.4,
nonnegative $\ell_1$ proximal formula; Erratum #1).** For `α > 0`,
`(prox_{α g}(v))_i = max 0 (v_i - α λ)`. -/
theorem proximalMap_nonnegL1Fun {n : ℕ} {lam : ℝ} {α : ℝ≥0} (hα : 0 < α)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (TauCeti.proximalMap (nonnegL1Fun lam) α v).ofLp i = max 0 (v.ofLp i - (α : ℝ) * lam) := by
  let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ max 0 (v.ofLp j - (α : ℝ) * lam)
  have hpoly := isPolyhedralConvexFun_nonnegL1Fun n lam
  have hp_eq : p = TauCeti.proximalMap (nonnegL1Fun lam) α v := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hpoly.isProper hpoly.convex_epigraph
      hpoly.lowerSemicontinuous hα,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hpoly.isProper hpoly.convex_epigraph
        hα,
      TauCeti.mem_subdifferential_iff]
    have hp_mem : p ∈ nonnegOrthant n := fun j ↦ le_max_left _ _
    refine ⟨by rw [nonnegL1Fun_of_mem lam hp_mem]; exact EReal.coe_ne_bot _,
      by rw [nonnegL1Fun_of_mem lam hp_mem]; exact EReal.coe_ne_top _, fun x ↦ ?_⟩
    by_cases hx : x ∈ nonnegOrthant n
    · rw [nonnegL1Fun_of_mem lam hp_mem, nonnegL1Fun_of_mem lam hx, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm, real_inner_smul_left, inner_eq_sum]
      have hα_pos : (0 : ℝ) < (α : ℝ) := hα
      have hsum :
          (α : ℝ)⁻¹ * (∑ j : Fin n, (v - p).ofLp j * (x - p).ofLp j) -
            (lam * ∑ j : Fin n, x.ofLp j - lam * ∑ j : Fin n, p.ofLp j) =
          ∑ j : Fin n, ((α : ℝ)⁻¹ * (v.ofLp j - p.ofLp j) - lam) * (x.ofLp j - p.ofLp j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (α : ℝ)⁻¹ * ((v.ofLp j - p.ofLp j) * (x.ofLp j - p.ofLp j)) -
            (lam * x.ofLp j - lam * p.ofLp j) = _
        ring
      have hnonpos :
          ∑ j : Fin n, ((α : ℝ)⁻¹ * (v.ofLp j - p.ofLp j) - lam) * (x.ofLp j - p.ofLp j) ≤ 0 := by
        refine Finset.sum_nonpos fun j _ ↦ ?_
        rcases le_total 0 (v.ofLp j - (α : ℝ) * lam) with hge | hle
        · have hpj : p.ofLp j = v.ofLp j - (α : ℝ) * lam := max_eq_right hge
          rw [hpj]
          have h0 : (α : ℝ)⁻¹ * (v.ofLp j - (v.ofLp j - (α : ℝ) * lam)) - lam = 0 := by
            have : v.ofLp j - (v.ofLp j - (α : ℝ) * lam) = (α : ℝ) * lam := by ring
            rw [this, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, sub_self]
          rw [h0, zero_mul]
        · have hpj : p.ofLp j = 0 := max_eq_left hle
          rw [hpj, sub_zero, sub_zero]
          have hneg : (α : ℝ)⁻¹ * v.ofLp j - lam ≤ 0 := by
            have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα_pos.le)
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul, mul_zero] at h1
            exact h1
          exact mul_nonpos_of_nonpos_of_nonneg hneg (hx j)
      linarith
    · rw [nonnegL1Fun_of_notMem lam hx]; exact le_top
  rw [← hp_eq]

/-- Equivalence of the nonnegative $\ell_1$ proximal map with the nonnegative projection of the
soft-thresholding operator when `0 ≤ lam`. -/
theorem proximalMap_nonnegL1Fun_eq_proj_softThreshold {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {α : ℝ≥0} (hα : 0 < α) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (TauCeti.proximalMap (nonnegL1Fun lam) α v).ofLp i =
      max 0 (realSign (v.ofLp i) * max 0 (|v.ofLp i| - (α : ℝ) * lam)) := by
  rw [proximalMap_nonnegL1Fun hα v i]
  have hαlam : 0 ≤ (α : ℝ) * lam := mul_nonneg α.coe_nonneg hlam
  rcases lt_trichotomy (v.ofLp i) 0 with hneg | hzero | hpos
  · rw [realSign_neg hneg]
    have h1 : v.ofLp i - (α : ℝ) * lam ≤ 0 := by linarith
    have h2 : (-1 : ℝ) * max 0 (|v.ofLp i| - (α : ℝ) * lam) ≤ 0 := by
      have : 0 ≤ max 0 (|v.ofLp i| - (α : ℝ) * lam) := le_max_left _ _
      linarith
    rw [max_eq_left h1, max_eq_left h2]
  · rw [hzero, realSign_zero, zero_mul, zero_sub]
    rw [max_eq_left (neg_nonpos.mpr hαlam), max_self]
  · rw [realSign_pos hpos, one_mul, abs_of_pos hpos, max_eq_right (le_max_left _ _)]

/-- The Poisson Kullback–Leibler data-fidelity function
`f(x) = ∑ i, (y_i log(y_i / ((A x)_i + b_i)) - y_i + (A x)_i + b_i)` from Section 5.4. -/
noncomputable def poissonKLFun {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, (y.ofLp i * Real.log (y.ofLp i / ((A x).ofLp i + b.ofLp i)) -
    y.ofLp i + (A x).ofLp i + b.ofLp i)

/-- Definitional unfolding of `poissonKLFun`. -/
theorem poissonKLFun_def {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) :
    poissonKLFun A y b = fun x ↦
      ∑ i : Fin m, (y.ofLp i * Real.log (y.ofLp i / ((A x).ofLp i + b.ofLp i)) -
        y.ofLp i + (A x).ofLp i + b.ofLp i) := by
  ext x; rw [poissonKLFun]

/-- Pointwise evaluation of `poissonKLFun`. -/
@[simp]
theorem poissonKLFun_apply {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    poissonKLFun A y b x =
      ∑ i : Fin m, (y.ofLp i * Real.log (y.ofLp i / ((A x).ofLp i + b.ofLp i)) -
        y.ofLp i + (A x).ofLp i + b.ofLp i) := by
  rw [poissonKLFun]

private lemma poissonKLTerm_eq {c t : ℝ} (ht : t ≠ 0) :
    c * Real.log (c / t) - c + t = (c * Real.log c - c) - c * Real.log t + t := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Real.log_div hc ht]; ring

private lemma contDiffAt_poissonKLTerm (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ c * Real.log (c / s) - c + s) t := by
  have hev : (fun s : ℝ ↦ c * Real.log (c / s) - c + s) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ (c * Real.log c - c) - c * Real.log s + s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact poissonKLTerm_eq hs
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact ((contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiffAt_log.mpr ht))).add
    contDiffAt_id)

private lemma hasDerivAt_poissonKLTerm (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c * Real.log (c / s) - c + s) (1 - c / t) t := by
  have hev : (fun s : ℝ ↦ c * Real.log (c / s) - c + s) =ᶠ[𝓝 t]
      (fun s : ℝ ↦ (c * Real.log c - c) - c * Real.log s + s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact poissonKLTerm_eq hs
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun s : ℝ ↦ (c * Real.log c - c) - c * Real.log s + s)
      (0 - c * t⁻¹ + 1) t :=
    ((hasDerivAt_const t (c * Real.log c - c)).sub
      ((Real.hasDerivAt_log ht).const_mul c)).add (hasDerivAt_id t)
  convert h1 using 1
  rw [div_eq_mul_inv]; ring

/-- **Regularity of the Poisson KL divergence (Section 5.4).** On the open domain
`{x | ∀ i, 0 < (A x)_i + b_i}`, `poissonKLFun A y b` is `C²`. -/
theorem contDiffAt_poissonKLFun {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin m, 0 < (A x).ofLp i + b.ofLp i) :
    ContDiffAt ℝ 2 (poissonKLFun A y b) x := by
  rw [poissonKLFun_def]
  refine ContDiffAt.sum fun i _ ↦ ?_
  let aff : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (A u).ofLp i + b.ofLp i
  have haff_c2 : ContDiffAt ℝ 2 aff x := by
    have hlin : ContDiff ℝ 2
        ((PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A) :=
      ((PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A).contDiff
    exact hlin.contDiffAt.add contDiffAt_const
  have hterm := (contDiffAt_poissonKLTerm (y.ofLp i) (hx i).ne').comp x haff_c2
  refine hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [Function.comp_apply, aff]
  ring

/-- **Gradient of the Poisson KL divergence (Section 5.4).** On `{x | ∀ i, 0 < (A x)_i + b_i}`,
`∇ f(x) = A† (1 - y / (A x + b))`. -/
theorem gradient_poissonKLFun {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin m, 0 < (A x).ofLp i + b.ofLp i) :
    gradient (poissonKLFun A y b) x =
      A.adjoint (WithLp.toLp 2 fun i : Fin m ↦ 1 - y.ofLp i / ((A x).ofLp i + b.ofLp i)) := by
  let g : EuclideanSpace ℝ (Fin n) :=
    A.adjoint (WithLp.toLp 2 fun i : Fin m ↦ 1 - y.ofLp i / ((A x).ofLp i + b.ofLp i))
  suffices h : HasGradientAt (poissonKLFun A y b) g x from h.gradient
  rw [hasGradientAt_iff_hasFDerivAt, poissonKLFun_def]
  have hterm (i : Fin m) :
      HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          y.ofLp i * Real.log (y.ofLp i / ((A u).ofLp i + b.ofLp i)) -
            y.ofLp i + (A u).ofLp i + b.ofLp i)
        ((1 - y.ofLp i / ((A x).ofLp i + b.ofLp i)) •
          ((PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A)) x := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A
    have hL : HasFDerivAt (fun u ↦ L u + b.ofLp i) L x :=
      L.hasFDerivAt.add_const (b.ofLp i)
    have hcomp := (hasDerivAt_poissonKLTerm (y.ofLp i) (hx i).ne').comp_hasFDerivAt x hL
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    ring
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  refine hsum.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, smul_eq_mul, g]
  rw [ContinuousLinearMap.adjoint_inner_left, inner_eq_sum]

/-- **Hessian operator of the Poisson KL divergence (Section 5.4).** On
`{x | ∀ i, 0 < (A x)_i + b_i}`,
`∇² f(x) v = A† ((y / (A x + b)²) ⊙ (A v))`. -/
theorem hessianOp_poissonKLFun {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y b : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin m, 0 < (A x).ofLp i + b.ofLp i) (v : EuclideanSpace ℝ (Fin n)) :
    hessianOp (poissonKLFun A y b) x v =
      A.adjoint (WithLp.toLp 2 fun i : Fin m ↦
        (y.ofLp i / ((A x).ofLp i + b.ofLp i) ^ 2) * (A v).ofLp i) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {u | ∀ i : Fin m, 0 < (A u).ofLp i + b.ofLp i}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin m, {u | 0 < (A u).ofLp i + b.ofLp i} := by ext u; simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp A.continuous).add continuous_const
  have hev : gradient (poissonKLFun A y b) =ᶠ[𝓝 x]
      fun u ↦ A.adjoint
        (WithLp.toLp 2 fun i : Fin m ↦ 1 - y.ofLp i / ((A u).ofLp i + b.ofLp i)) := by
    filter_upwards [hU_open.mem_nhds hx] with u hu
    exact gradient_poissonKLFun A y b hu
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv
  let φ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) :=
    fun u i ↦ 1 - y.ofLp i / ((A u).ofLp i + b.ofLp i)
  let dφ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦
      (y.ofLp i / ((A x).ofLp i + b.ofLp i) ^ 2) •
        ((PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A)
  have hφ : HasFDerivAt φ dφ x := by
    rw [hasFDerivAt_pi]
    intro i
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (PiLp.proj (p := 2) (fun _ : Fin m ↦ ℝ) i).comp A
    have hL : HasFDerivAt (fun u ↦ L u + b.ofLp i) L x :=
      L.hasFDerivAt.add_const (b.ofLp i)
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 - y.ofLp i / s)
        (y.ofLp i / ((A x).ofLp i + b.ofLp i) ^ 2) ((A x).ofLp i + b.ofLp i) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - y.ofLp i * s⁻¹)
          (0 - y.ofLp i * -(((A x).ofLp i + b.ofLp i) ^ 2)⁻¹) ((A x).ofLp i + b.ofLp i) :=
        (hasDerivAt_const _ (1 : ℝ)).sub ((hasDerivAt_inv (hx i).ne').const_mul (y.ofLp i))
      convert h1 using 1
      · ext s; rw [div_eq_mul_inv]
      · rw [div_eq_mul_inv]; ring
    have hcomp_i := hinv.comp_hasFDerivAt x hL
    exact hcomp_i.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ rfl)
  have hcomp : HasFDerivAt (fun u ↦ A.adjoint (e (φ u)))
      ((A.adjoint.comp e.toContinuousLinearMap).comp dφ) x :=
    (A.adjoint.comp e.toContinuousLinearMap).hasFDerivAt.comp x hφ
  have hgrad_fd : HasFDerivAt (gradient (poissonKLFun A y b))
      ((A.adjoint.comp e.toContinuousLinearMap).comp dφ) x :=
    hcomp.congr_of_eventuallyEq hev
  rw [hessianOp_def, hgrad_fd.fderiv]
  rfl

end NonnegL1AndPoissonKL

end Papers.arxiv_2511_16514
