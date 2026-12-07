module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_00999.RiemannIntegration

import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# Coordinate Exterior Derivative, Infinitesimal Flux Derivative, and Naturality

This module formalizes the canonical coordinate expansion and formula for the classical exterior
derivative `extDeriv`, the notions of flux-integrability around a point and derivability as an
infinitesimal flux limit, uniqueness and linearity of the flux exterior derivative `fluxExtDeriv`,
and naturality of `fluxExtDeriv` under $C^1$ pullbacks.

## Main declarations

- `coordWedgeForm`, `form_eq_sum_coordWedgeForm`, `differentiableAt_iff_basisFun`,
  `det_coordWedge_cons`, `extDeriv_eq_coord_sum`: elementary coordinate $k$-forms, unique basis
  expansion, coordinatewise differentiability, and standard exterior derivative coordinate formula.
- `IsFluxIntegrableAt`, `HasFluxExtDerivAt`, `IsDerivableAt`, `fluxExtDeriv`: flux-integrability
  around a point, the infinitesimal flux exterior derivative $\mathrm{D}\omega_x$, uniqueness, and
  algebraic closure properties.
- `pullback_comp_eqOn_box`, `hasFluxExtDerivAt_pullback`, `fluxExtDeriv_pullback`: naturality of
  $\mathrm{D}$ under $C^1$ pullbacks between open subsets of Euclidean spaces.

## Source correspondence

Corresponds to `sections/exterior-derivative.tex`:
- Section 3.1 (Definition 9, lines 31–36): `coordWedgeForm`, `form_eq_sum_coordWedgeForm`,
  `differentiableAt_iff_basisFun`, `det_coordWedge_cons`, `extDeriv_eq_coord_sum`.
- Definition 10 (`sections/exterior-derivative.tex:99–101`): `IsFluxIntegrableAt`.
- Definition 11 (`sections/exterior-derivative.tex:166–181`): `HasFluxExtDerivAt`,
  `IsDerivableAt`, `fluxExtDeriv`.
- Lemma 13 (`sections/exterior-derivative.tex:300–302`): `hasFluxExtDerivAt_pullback`,
  `fluxExtDeriv_pullback`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Standard Exterior Derivative in Canonical Coordinates -/

section StandardExteriorDerivative

/-- The elementary coordinate `k`-form `dx^{I_0} ∧ ... ∧ dx^{I_{k-1}}` on
`EuclideanSpace ℝ (Fin n)` associated to a strictly increasing multi-index `I : Fin k ↪o Fin n`,
evaluated via the `k × k` coordinate determinant. -/
def coordWedgeForm {n k : ℕ} (I : Fin k ↪o Fin n) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  let proj : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x s ↦ x (I s)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((Matrix.detRowAlternating : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ).compLinearMap
    proj).mkContinuous (Nat.factorial k : ℝ) fun v ↦ by
    change ‖Matrix.det (Matrix.of fun r s : Fin k ↦ v r (I s))‖ ≤ _
    rw [Matrix.det_apply, Real.norm_eq_abs]; simp only [Matrix.of_apply]
    calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ r : Fin k, v (σ r) (I r)|
        ≤ ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, |v (σ r) (I r)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ ↦ by
            have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [Units.smul_def, zsmul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod])
      _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, ‖v (σ r)‖ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_; gcongr with r
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v (σ r)) (I r)
      _ = (Nat.factorial k : ℝ) * ∏ r : Fin k, ‖v r‖ := by
          rw [Finset.sum_congr rfl fun σ _ ↦ Equiv.prod_comp σ fun r ↦ ‖v r‖]
          simp [Fintype.card_perm]

/-- Pointwise evaluation formula for `coordWedgeForm`. -/
@[simp] theorem coordWedgeForm_apply {n k : ℕ} (I : Fin k ↪o Fin n)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    coordWedgeForm I v = Matrix.det (Matrix.of fun r s : Fin k ↦ v r (I s)) := by rfl

/-- Evaluating `coordWedgeForm I` on the standard basis tuple `(e_{I 0}, ..., e_{I (k-1)})`
yields `1`. -/
theorem coordWedgeForm_basisFun_self {n k : ℕ} (I : Fin k ↪o Fin n) :
    coordWedgeForm I (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r)) = 1 := by
  rw [coordWedgeForm_apply]
  have hmat : Matrix.of (fun r s : Fin k ↦
      (EuclideanSpace.basisFun (Fin n) ℝ (I r)) (I s)) = 1 := by
    ext r s; simp only [Matrix.of_apply, EuclideanSpace.basisFun_apply, Matrix.one_apply,
      PiLp.single_apply, I.injective.eq_iff, eq_comm]
  rw [hmat, Matrix.det_one]

/-- Every alternating `k`-form on `EuclideanSpace ℝ (Fin n)` expands uniquely in the canonical
increasing multi-index basis `coordWedgeForm I`. -/
theorem form_eq_sum_coordWedgeForm {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    η = ∑ I : Fin k ↪o Fin n,
      η (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r)) • coordWedgeForm I := by
  classical
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change η v = ∑ I : Fin k ↪o Fin n, η (fun r ↦ e (I r)) * coordWedgeForm I v
  have hexp : η v = ∑ q : Fin k → Fin n,
      (∏ r : Fin k, v r (q r)) * η (fun r ↦ e (q r)) := by
    have hml := η.toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ : Fin k ↦ e.toBasis) v
    change η.toMultilinearMap v = _; rw [hml]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      smul_eq_mul]; rfl
  rw [hexp]
  have hrhs (I : Fin k ↪o Fin n) :
      coordWedgeForm I v = ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, v r (I (σ r)) := by
    rw [coordWedgeForm_apply, ← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  have hrhs_term (I : Fin k ↪o Fin n) :
      η (fun r ↦ e (I r)) * coordWedgeForm I v = ∑ σ : Equiv.Perm (Fin k),
        (∏ r : Fin k, v r (I (σ r))) * η (fun r ↦ e (I (σ r))) := by
    rw [hrhs I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hperm := η.toAlternatingMap.map_perm (fun r ↦ e (I r)) σ
    change η (fun r ↦ e (I (σ r))) = Equiv.Perm.sign σ • η (fun r ↦ e (I r)) at hperm
    rw [hperm, Units.smul_def, zsmul_eq_mul]; ring
  simp_rw [hrhs_term]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin k → Fin n ↦
    Function.Injective q)]
  have hnoninj : ∑ q ∈ Finset.univ.filter (fun q : Fin k → Fin n ↦ ¬ Function.Injective q),
      (∏ r : Fin k, v r (q r)) * η (fun r ↦ e (q r)) = 0 := by
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨r₁, r₂, hr, hne⟩ := Function.not_injective_iff.mp (Finset.mem_filter.mp hq).2
    have hzero : η (fun r ↦ e (q r)) = 0 :=
      η.map_eq_zero_of_eq (fun r ↦ e (q r)) (by simp [hr]) hne
    rw [hzero, mul_zero]
  rw [hnoninj, add_zero, ← Fintype.sum_prod_type']
  let invPair : ∀ q : Fin k → Fin n, Function.Injective q →
      (Fin k ↪o Fin n) × Equiv.Perm (Fin k) := fun q hq ↦
    let s := Finset.univ.image q
    let hs : s.card = k := by rw [Finset.card_image_of_injective _ hq, Finset.card_fin]
    let I : Fin k ↪o Fin n := s.orderEmbOfFin hs
    let hex : ∀ r : Fin k, ∃ t : Fin k, I t = q r := fun r ↦ by
      have hqmem : q r ∈ s := Finset.mem_image_of_mem q (Finset.mem_univ r)
      have hrng : q r ∈ Set.range I := by
        simpa only [I, Finset.range_orderEmbOfFin] using Finset.mem_coe.mpr hqmem
      exact hrng
    let f : Fin k → Fin k := fun r ↦ (hex r).choose
    have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ hq <| by
      rw [← (hex r₁).choose_spec, ← (hex r₂).choose_spec]
      exact congrArg I h
    (I, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj))
  have hinv_eq (q : Fin k → Fin n) (hq : Function.Injective q) (r : Fin k) :
      (invPair q hq).1 ((invPair q hq).2 r) = q r := by
    dsimp only [invPair, Equiv.ofBijective_apply]
    exact ((Finset.range_orderEmbOfFin (Finset.univ.image q)
      (by rw [Finset.card_image_of_injective _ hq, Finset.card_fin]) ▸
        Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ r))) :
      q r ∈ Set.range _).choose_spec
  refine Finset.sum_bij'
    (fun q hq ↦ invPair q (Finset.mem_filter.mp hq).2)
    (fun p _ r ↦ p.1 (p.2 r)) ?_ ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_univ _
  · intro p _; exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun r₁ r₂ h ↦ p.2.injective (p.1.injective h)⟩
  · intro q hq; funext r; exact hinv_eq q (Finset.mem_filter.mp hq).2 r
  · intro p _
    rcases p with ⟨I, σ⟩
    let q : Fin k → Fin n := fun r ↦ I (σ r)
    have hq : Function.Injective q := fun r₁ r₂ h ↦ σ.injective (I.injective h)
    have hrange : Set.range (invPair q hq).1 = Set.range I := by
      dsimp only [invPair]
      rw [Finset.range_orderEmbOfFin]
      ext y; simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, q]
      constructor
      · rintro ⟨r, rfl⟩; exact ⟨σ r, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨σ.symm t, by simp⟩
    have hI_eq : (invPair q hq).1 = I := by
      have hfun := (StrictMono.range_inj_of_wellFoundedLT
        (invPair q hq).1.strictMono I.strictMono).mp hrange
      exact RelEmbedding.ext fun r ↦ congrFun hfun r
    have hσ_eq : (invPair q hq).2 = σ := by
      refine Equiv.ext fun r ↦ I.injective ?_
      have h1 := hinv_eq q hq r
      rw [hI_eq] at h1
      exact h1
    exact Prod.ext hI_eq hσ_eq
  · intro q hq
    have hr := hinv_eq q (Finset.mem_filter.mp hq).2
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ by rw [hr r])
      (congrArg η (funext fun r ↦ by rw [hr r]))

/-- Coordinatewise characterization of Fréchet differentiability of a `k`-form on
`EuclideanSpace ℝ (Fin n)`. -/
theorem differentiableAt_iff_basisFun {n k : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ ω x ↔ ∀ I : Fin k ↪o Fin n,
      DifferentiableAt ℝ (fun y ↦ ω y (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r))) x := by
  constructor
  · intro hω I
    exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r))).differentiableAt.comp x hω
  · intro hI
    have heq : ω = fun y ↦ ∑ I : Fin k ↪o Fin n,
        ω y (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r)) • coordWedgeForm I :=
      funext fun y ↦ form_eq_sum_coordWedgeForm (ω y)
    rw [heq]
    exact DifferentiableAt.fun_sum fun I _ ↦ (hI I).smul_const (coordWedgeForm I)

/-- Laplace expansion along the first row for the `(k + 1) × (k + 1)` coordinate determinant
associated to `(dx^j ∧ dx^I)(v)`. -/
theorem det_coordWedge_cons {n k : ℕ} (j : Fin n) (I : Fin k ↪o Fin n)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix.det (Matrix.of fun r s : Fin (k + 1) ↦
        Fin.cases (v s j) (fun t ↦ v s (I t)) r) =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.val * v i j * coordWedgeForm I (i.removeNth v) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : (Matrix.of fun r s : Fin (k + 1) ↦
      Fin.cases (v s j) (fun t ↦ v s (I t)) r) 0 i = v i j := by simp
  have hsub : (Matrix.of fun r s : Fin (k + 1) ↦
      Fin.cases (v s j) (fun t ↦ v s (I t)) r).submatrix Fin.succ i.succAbove =
      Matrix.transpose (Matrix.of fun r s : Fin k ↦ v (i.succAbove r) (I s)) := by
    ext r s; simp
  rw [h0, hsub, Matrix.det_transpose, coordWedgeForm_apply]
  rfl

/-- Coordinate formula for the standard exterior derivative `extDeriv ω x` of a `k`-form
differentiable at `x`:
`extDeriv ω x v = ∑ I, ∑ j, ∂_j ω_I(x) * (dx^j ∧ dx^I)(v)`. -/
theorem extDeriv_eq_coord_sum {n k : ℕ}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hω : DifferentiableAt ℝ ω x)
    (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    extDeriv ω x v = ∑ I : Fin k ↪o Fin n, ∑ j : Fin n,
      fderiv ℝ (fun y ↦ ω y (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (I r))) x
          (EuclideanSpace.basisFun (Fin n) ℝ j) *
        Matrix.det (Matrix.of fun r s : Fin (k + 1) ↦
          Fin.cases (v s j) (fun t ↦ v s (I t)) r) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hcomp_diff (I : Fin k ↪o Fin n) :
      DifferentiableAt ℝ (fun y ↦ ω y (fun r ↦ e (I r))) x :=
    (differentiableAt_iff_basisFun.mp hω) I
  have hf_term (I : Fin k ↪o Fin n) (i : Fin (k + 1)) :
      fderiv ℝ (fun y ↦ ω y (fun r ↦ e (I r)) * coordWedgeForm I (i.removeNth v)) x (v i) =
        (∑ j : Fin n, v i j *
          fderiv ℝ (fun y ↦ ω y (fun r ↦ e (I r))) x (e j)) *
          coordWedgeForm I (i.removeNth v) := by
    have hsc : fderiv ℝ (fun y ↦ ω y (fun r ↦ e (I r)) * coordWedgeForm I (i.removeNth v)) x =
        coordWedgeForm I (i.removeNth v) • fderiv ℝ (fun y ↦ ω y (fun r ↦ e (I r))) x :=
      (HasFDerivAt.mul_const (hcomp_diff I).hasFDerivAt _).fderiv
    rw [hsc, smul_apply, smul_eq_mul, mul_comm]
    congr 1
    have hrepr : v i = ∑ j : Fin n, v i j • e j := by
      simpa only [e, EuclideanSpace.basisFun_repr] using (e.sum_repr (v i)).symm
    conv_lhs => rw [hrepr]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [extDeriv_apply hω v]
  have hsum_i (i : Fin (k + 1)) :
      fderiv ℝ (fun y ↦ ω y (i.removeNth v)) x (v i) =
        ∑ I : Fin k ↪o Fin n, (∑ j : Fin n, v i j *
          fderiv ℝ (fun y ↦ ω y (fun r ↦ e (I r))) x (e j)) *
          coordWedgeForm I (i.removeNth v) := by
    have hfun : (fun y ↦ ω y (i.removeNth v)) =
        fun y ↦ ∑ I : Fin k ↪o Fin n, ω y (fun r ↦ e (I r)) * coordWedgeForm I (i.removeNth v) := by
      funext y
      conv_lhs => rw [form_eq_sum_coordWedgeForm (ω y)]
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      rfl
    rw [hfun, fderiv_fun_sum fun I _ ↦ (hcomp_diff I).mul_const _]
    simp only [sum_apply, hf_term]
  simp_rw [hsum_i, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  simp_rw [det_coordWedge_cons]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast; change _ = _ * ((-1 : ℝ) ^ i.val * (v i).ofLp j * coordWedgeForm I (i.removeNth v))
  ring

end StandardExteriorDerivative

/-! ### Flux-Integrability and the Infinitesimal Flux Exterior Derivative -/

section FluxDerivativeDefs

/-- A `k`-form `ω` on `U ⊆ EuclideanSpace ℝ (Fin n)` is **flux-integrable around `x`** if for
every open set `A ⊆ EuclideanSpace ℝ (Fin (k + 1))`, every `C^1` map `φ : A → U`, every `p ∈ A`
with `φ p = x`, and every `(k + 1)`-box `B` contained in `A` with `p ∈ boxIccEuc B`, the pullback
`φ^* ω` is Riemann integrable over `∂B`. -/
def IsFluxIntegrableAt {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (A : Set (EuclideanSpace ℝ (Fin (k + 1)))) (_ : IsOpen A)
    (φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n))
    (_ : ContDiffOn ℝ 1 φ A) (_ : MapsTo φ A U)
    (p : EuclideanSpace ℝ (Fin (k + 1))) (_ : p ∈ A) (_ : φ p = x)
    (B : BoxIntegral.Box (Fin (k + 1))) (_ : boxIccEuc B ⊆ A) (_ : p ∈ boxIccEuc B),
    boundaryBlockIntegrable B (formPullbackWithin A φ ω)

/-- Unfolding equivalence for `IsFluxIntegrableAt`. -/
theorem isFluxIntegrableAt_iff {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsFluxIntegrableAt U ω x ↔
      ∀ (A : Set (EuclideanSpace ℝ (Fin (k + 1)))) (_ : IsOpen A)
        (φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n))
        (_ : ContDiffOn ℝ 1 φ A) (_ : MapsTo φ A U)
        (p : EuclideanSpace ℝ (Fin (k + 1))) (_ : p ∈ A) (_ : φ p = x)
        (B : BoxIntegral.Box (Fin (k + 1))) (_ : boxIccEuc B ⊆ A) (_ : p ∈ boxIccEuc B),
        boundaryBlockIntegrable B (formPullbackWithin A φ ω) := Iff.rfl

/-- Every `0`-form is unconditionally flux-integrable around every point, because boundaries of
`1`-boxes are zero-dimensional. -/
theorem isFluxIntegrableAt_zeroForm {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : IsFluxIntegrableAt U ω x := by
  intro A _ φ _ _ p _ _ B _ _
  rw [boundaryBlockIntegrable_def]; intro i j
  rw [blockFormIntegrable_def]
  have hconst : EqOn (eucTopFormCoeff (formPullback (faceInsertionMap B i j)
      (formPullbackWithin A φ ω)))
      (fun _ ↦ eucTopFormCoeff (formPullback (faceInsertionMap B i j)
        (formPullbackWithin A φ ω)) 0) (BoxIntegral.Box.Icc (B.face i)) :=
    fun t _ ↦ congrArg _ (Subsingleton.elim t 0)
  exact BoxIntegral.integrable_of_continuousOn BoxIntegral.IntegrationParams.Riemann
    (continuousOn_const.congr hconst) volume

/-- Any `k`-form continuous on `U` is flux-integrable around every point of `U`. -/
theorem isFluxIntegrableAt_of_continuousOn {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω : ContinuousOn ω U) (x : EuclideanSpace ℝ (Fin n)) : IsFluxIntegrableAt U ω x := by
  intro A hA φ hφ hφU p _ _ B hBA _
  refine boundaryBlockIntegrable_of_continuousOn ?_
  exact continuousOn_formPullbackWithin hω (hφU.mono_left hBA) (hφ.continuousOn.mono hBA)
    ((IsClassCOn.of_contDiffOn hφ hA hBA).continuousOn_fderivWithin
      (uniqueDiffOn_boxIccEuc B)) |>.congr fun t ht ↦ by
        rw [formPullbackWithin_def, formPullbackWithin_def,
          ((hφ.differentiableOn one_ne_zero t (hBA ht)).differentiableAt
            (hA.mem_nhds (hBA ht))).fderivWithin (hA.uniqueDiffOn t (hBA ht)),
          ((hφ.differentiableOn one_ne_zero t (hBA ht)).differentiableAt
            (hA.mem_nhds (hBA ht))).fderivWithin (uniqueDiffOn_boxIccEuc B t ht)]

/-- Flux-integrability is monotone under shrinking the ambient set `U`. -/
theorem IsFluxIntegrableAt.mono {n k : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hVU : V ⊆ U) (h : IsFluxIntegrableAt U ω x) :
    IsFluxIntegrableAt V ω x :=
  fun A hA φ hφ hφV p hp hpx B hBA hpB ↦
    h A hA φ hφ (hφV.mono_right hVU) p hp hpx B hBA hpB

/-- Flux-integrability is preserved under congruence on `U`. -/
theorem IsFluxIntegrableAt.congr {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hEq : EqOn ω₁ ω₂ U)
    (h : IsFluxIntegrableAt U ω₁ x) : IsFluxIntegrableAt U ω₂ x := by
  intro A hA φ hφ hφU p hp hpx B hBA hpB
  have h1 := h A hA φ hφ hφU p hp hpx B hBA hpB
  refine (boundaryBlockIntegral_congr (B := B) fun t ht ↦ ?_).1.mp h1
  simp only [formPullbackWithin_def, hEq (hφU (hBA ht))]

/-- Sum of two flux-integrable forms is flux-integrable. -/
theorem IsFluxIntegrableAt.add {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsFluxIntegrableAt U ω₁ x) (h₂ : IsFluxIntegrableAt U ω₂ x) :
    IsFluxIntegrableAt U (ω₁ + ω₂) x := by
  intro A hA φ hφ hφU p hp hpx B hBA hpB
  have heq : formPullbackWithin A φ (ω₁ + ω₂) =
      formPullbackWithin A φ ω₁ + formPullbackWithin A φ ω₂ :=
    funext fun y ↦ formPullbackWithin_add A φ ω₁ ω₂ y
  rw [heq]
  exact boundaryBlockIntegrable_add (h₁ A hA φ hφ hφU p hp hpx B hBA hpB)
    (h₂ A hA φ hφ hφU p hp hpx B hBA hpB)

/-- Difference of two flux-integrable forms is flux-integrable. -/
theorem IsFluxIntegrableAt.sub {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsFluxIntegrableAt U ω₁ x) (h₂ : IsFluxIntegrableAt U ω₂ x) :
    IsFluxIntegrableAt U (ω₁ - ω₂) x := by
  intro A hA φ hφ hφU p hp hpx B hBA hpB
  have heq : formPullbackWithin A φ (ω₁ - ω₂) =
      formPullbackWithin A φ ω₁ - formPullbackWithin A φ ω₂ :=
    funext fun y ↦ formPullbackWithin_sub A φ ω₁ ω₂ y
  rw [heq]
  exact boundaryBlockIntegrable_sub (h₁ A hA φ hφ hφU p hp hpx B hBA hpB)
    (h₂ A hA φ hφ hφU p hp hpx B hBA hpB)

/-- Scalar multiple of a flux-integrable form is flux-integrable. -/
theorem IsFluxIntegrableAt.smul {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsFluxIntegrableAt U ω x) :
    IsFluxIntegrableAt U (c • ω) x := by
  intro A hA φ hφ hφU p hp hpx B hBA hpB
  have heq : formPullbackWithin A φ (c • ω) = c • formPullbackWithin A φ ω :=
    funext fun y ↦ formPullbackWithin_smul A φ c ω y
  rw [heq]
  exact boundaryBlockIntegrable_smul c (h A hA φ hφ hφU p hp hpx B hBA hpB)

/-- `HasFluxExtDerivAt U ω L x` holds when `ω` is flux-integrable around `x` in `U` and for every
tuple `v` of `k + 1` directions, every `C^1` local `(k + 1)`-block model `φ : A → U` with
`φ p = x` and `φ'(p) eᵢ = vᵢ`, and every `ε > 0`, `K > 1`, the normalized boundary flux
`(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω)` stays within `ε` of `L v`
on all sufficiently small `B ⊂ A` containing `p` with aspect ratio `L(B) / l(B) < K`. -/
def HasFluxExtDerivAt {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsFluxIntegrableAt U ω x ∧
    ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin (k + 1)))) (_ : IsOpen A)
      (φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n))
      (_ : ContDiffOn ℝ 1 φ A) (_ : MapsTo φ A U)
      (p : EuclideanSpace ℝ (Fin (k + 1))) (_ : p ∈ A) (_ : φ p = x)
      (_ : ∀ i : Fin (k + 1), fderiv ℝ φ p (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) = v i)
      (ε : ℝ) (_ : 0 < ε) (K : ℝ) (_ : 1 < K),
      ∃ δ > 0, ∀ B : BoxIntegral.Box (Fin (k + 1)),
        boxIccEuc B ⊆ A → p ∈ boxIccEuc B → boxMaxSide B < δ →
        boxMaxSide B / boxMinSide B < K →
        |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L v| < ε

/-- `ω` is derivable at `x` on `U` in the infinitesimal flux sense if it admits a flux exterior
derivative `L` at `x`. -/
def IsDerivableAt {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ, HasFluxExtDerivAt U ω L x

/-- The infinitesimal flux exterior derivative `Dω_x` of `ω` at `x` on `U` (defaulting to `0`
when `ω` is not derivable at `x`). -/
def fluxExtDeriv {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ := by
  classical exact if h : IsDerivableAt U ω x then Classical.choose h else 0

/-- Unfolding equivalence for `HasFluxExtDerivAt`. -/
theorem hasFluxExtDerivAt_iff {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFluxExtDerivAt U ω L x ↔
      IsFluxIntegrableAt U ω x ∧
      ∀ (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
        (A : Set (EuclideanSpace ℝ (Fin (k + 1)))) (_ : IsOpen A)
        (φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n))
        (_ : ContDiffOn ℝ 1 φ A) (_ : MapsTo φ A U)
        (p : EuclideanSpace ℝ (Fin (k + 1))) (_ : p ∈ A) (_ : φ p = x)
        (_ : ∀ i : Fin (k + 1), fderiv ℝ φ p (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) = v i)
        (ε : ℝ) (_ : 0 < ε) (K : ℝ) (_ : 1 < K),
        ∃ δ > 0, ∀ B : BoxIntegral.Box (Fin (k + 1)),
          boxIccEuc B ⊆ A → p ∈ boxIccEuc B → boxMaxSide B < δ →
          boxMaxSide B / boxMinSide B < K →
          |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L v| < ε :=
  Iff.rfl

/-- Unfolding equivalence for `IsDerivableAt`. -/
theorem isDerivableAt_iff {n k : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsDerivableAt U ω x ↔ ∃ L, HasFluxExtDerivAt U ω L x := Iff.rfl

/-- Uniqueness of the infinitesimal flux exterior derivative at an interior point `x ∈ U` of an
open set `U`. -/
theorem HasFluxExtDerivAt.unique {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (h₁ : HasFluxExtDerivAt U ω L₁ x) (h₂ : HasFluxExtDerivAt U ω L₂ x) : L₁ = L₂ := by
  ext v
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  let lin : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin (k + 1), (EuclideanSpace.proj i).smulRight (v i)
  let φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n) := fun t ↦ x + lin t
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.add lin.contDiff
  let A : Set (EuclideanSpace ℝ (Fin (k + 1))) := φ ⁻¹' U
  have hA : IsOpen A := hU.preimage hφ_cd.continuous
  have h0A : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ A := by
    change φ 0 ∈ U; simp [φ, hx]
  have hφ0 : φ 0 = x := by simp [φ]
  have hder : ∀ i : Fin (k + 1),
      fderiv ℝ φ 0 (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) = v i := fun i ↦ by
    have hfd : HasFDerivAt φ lin 0 := (lin.hasFDerivAt).const_add x
    rw [hfd.fderiv]
    simp only [lin, sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.basisFun_apply]
    change (∑ x_1 : Fin (k + 1), ((EuclideanSpace.single i (1 : ℝ)).ofLp x_1) • v x_1) = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr; simp [hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨δ₁, hδ₁, hB₁⟩ := h₁.2 v A hA φ hφ_cd.contDiffOn (mapsTo_preimage φ U) 0 h0A hφ0
    hder (ε / 2) (half_pos hε) 2 (by norm_num)
  obtain ⟨δ₂, hδ₂, hB₂⟩ := h₂.2 v A hA φ hφ_cd.contDiffOn (mapsTo_preimage φ U) 0 h0A hφ0
    hder (ε / 2) (half_pos hε) 2 (by norm_num)
  obtain ⟨rA, hrA_pos, hrA⟩ := Metric.isOpen_iff.mp hA 0 h0A
  let s : ℝ := min (min δ₁ δ₂ / 2) (rA / (2 * (Real.sqrt (k + 1) + 1)))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  let B : BoxIntegral.Box (Fin (k + 1)) := ⟨fun _ ↦ 0, fun _ ↦ s, fun _ ↦ hs_pos⟩
  have hB_max : boxMaxSide B = s := by
    rw [boxMaxSide_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [B]) (by simp [B])
  have hB_min : boxMinSide B = s := by
    rw [boxMinSide_def]
    refine le_antisymm (by simp [B]) (Finset.le_inf' _ _ fun i _ ↦ by simp [B])
  have h0B : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∈ boxIccEuc B :=
    mem_boxIccEuc.mpr fun _ ↦ ⟨le_rfl, hs_pos.le⟩
  have hBA : boxIccEuc B ⊆ A := fun t ht ↦ hrA <| by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖t‖ = ‖t - 0‖ := by simp
      _ ≤ Real.sqrt (k + 1) * boxMaxSide B := norm_sub_le_sqrt_mul_boxMaxSide B ht h0B
      _ = Real.sqrt (k + 1) * s := by rw [hB_max]
      _ ≤ Real.sqrt (k + 1) * (rA / (2 * (Real.sqrt (k + 1) + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)
      _ < rA := by
        have hsq : Real.sqrt (k + 1) < Real.sqrt (k + 1) + 1 := lt_add_one _
        calc Real.sqrt (k + 1) * (rA / (2 * (Real.sqrt (k + 1) + 1)))
            ≤ (Real.sqrt (k + 1) + 1) * (rA / (2 * (Real.sqrt (k + 1) + 1))) := by gcongr
          _ = rA / 2 := by field_simp
          _ < rA := half_lt_self hrA_pos
  have hmax₁ : boxMaxSide B < δ₁ := by
    rw [hB_max]
    exact (min_le_left _ _).trans_lt (half_lt_self (lt_min hδ₁ hδ₂) |>.trans_le (min_le_left _ _))
  have hmax₂ : boxMaxSide B < δ₂ := by
    rw [hB_max]
    exact (min_le_left _ _).trans_lt (half_lt_self (lt_min hδ₁ hδ₂) |>.trans_le (min_le_right _ _))
  have hratio : boxMaxSide B / boxMinSide B < 2 := by
    rw [hB_max, hB_min, div_self hs_pos.ne']; norm_num
  have h1 := hB₁ B hBA h0B hmax₁ hratio
  have h2 := hB₂ B hBA h0B hmax₂ hratio
  rw [Real.dist_eq]
  have htri : |L₁ v - L₂ v| ≤
      |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L₁ v| +
      |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L₂ v| := by
    rw [abs_sub_comm _ (L₁ v)]
    exact abs_sub_le (L₁ v) _ (L₂ v)
  linarith

/-- If `ω` has flux exterior derivative `L` at `x ∈ U` (for open `U`), then
`fluxExtDeriv U ω x = L`. -/
theorem HasFluxExtDerivAt.fluxExtDeriv_eq {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (h : HasFluxExtDerivAt U ω L x) :
    fluxExtDeriv U ω x = L := by
  classical
  have hd : IsDerivableAt U ω x := ⟨L, h⟩
  simp only [fluxExtDeriv, dite_eq_left hd]
  exact (Classical.choose_spec hd).unique hU hx h

/-- If `ω` is derivable at `x` on `U`, then `HasFluxExtDerivAt U ω (fluxExtDeriv U ω x) x`. -/
theorem IsDerivableAt.hasFluxExtDerivAt {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsDerivableAt U ω x) :
    HasFluxExtDerivAt U ω (fluxExtDeriv U ω x) x := by
  classical
  simpa only [fluxExtDeriv, dite_eq_left h] using Classical.choose_spec h

/-- Flux derivability is monotone under shrinking the open ambient set `U`. -/
theorem HasFluxExtDerivAt.mono {n k : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hVU : V ⊆ U) (h : HasFluxExtDerivAt U ω L x) :
    HasFluxExtDerivAt V ω L x :=
  ⟨h.1.mono hVU, fun v A hA φ hφ hφV p hp hpx hder ε hε K hK ↦
    h.2 v A hA φ hφ (hφV.mono_right hVU) p hp hpx hder ε hε K hK⟩

/-- Flux derivability is preserved by agreement of forms on `U`. -/
theorem HasFluxExtDerivAt.congr {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hEq : EqOn ω₁ ω₂ U)
    (h : HasFluxExtDerivAt U ω₁ L x) : HasFluxExtDerivAt U ω₂ L x := by
  refine ⟨h.1.congr hEq, fun v A hA φ hφ hφU p hp hpx hder ε hε K hK ↦ ?_⟩
  obtain ⟨δ, hδ, hB⟩ := h.2 v A hA φ hφ hφU p hp hpx hder ε hε K hK
  refine ⟨δ, hδ, fun B hBA hpB hmax hratio ↦ ?_⟩
  have hcongr : boundaryBlockIntegral B (formPullbackWithin A φ ω₂) =
      boundaryBlockIntegral B (formPullbackWithin A φ ω₁) :=
    (boundaryBlockIntegral_congr (B := B) fun t ht ↦ by
      simp only [formPullbackWithin_def, hEq (hφU (hBA ht))]).2
  rw [hcongr]
  exact hB B hBA hpB hmax hratio

/-- Sum rule for `HasFluxExtDerivAt`. -/
theorem HasFluxExtDerivAt.add {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasFluxExtDerivAt U ω₁ L₁ x) (h₂ : HasFluxExtDerivAt U ω₂ L₂ x) :
    HasFluxExtDerivAt U (ω₁ + ω₂) (L₁ + L₂) x := by
  refine ⟨h₁.1.add h₂.1, fun v A hA φ hφ hφU p hp hpx hder ε hε K hK ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hB₁⟩ := h₁.2 v A hA φ hφ hφU p hp hpx hder (ε / 2) (half_pos hε) K hK
  obtain ⟨δ₂, hδ₂, hB₂⟩ := h₂.2 v A hA φ hφ hφU p hp hpx hder (ε / 2) (half_pos hε) K hK
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun B hBA hpB hmax hratio ↦ ?_⟩
  have heq : formPullbackWithin A φ (ω₁ + ω₂) =
      formPullbackWithin A φ ω₁ + formPullbackWithin A φ ω₂ :=
    funext fun y ↦ formPullbackWithin_add A φ ω₁ ω₂ y
  have hi₁ := h₁.1 A hA φ hφ hφU p hp hpx B hBA hpB
  have hi₂ := h₂.1 A hA φ hφ hφU p hp hpx B hBA hpB
  rw [heq, boundaryBlockIntegral_add hi₁ hi₂, mul_add, ContinuousAlternatingMap.add_apply]
  have h1 := hB₁ B hBA hpB (hmax.trans_le (min_le_left _ _)) hratio
  have h2 := hB₂ B hBA hpB (hmax.trans_le (min_le_right _ _)) hratio
  calc |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₁) +
          (boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₂) -
          (L₁ v + L₂ v)|
      = |((boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₁) - L₁ v) +
          ((boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₂) - L₂ v)| := by
          ring_nf
    _ ≤ |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₁) - L₁ v| +
          |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω₂) - L₂ v| :=
          abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Scalar multiplication rule for `HasFluxExtDerivAt`. -/
theorem HasFluxExtDerivAt.smul {n k : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (c : ℝ)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : HasFluxExtDerivAt U ω L x) :
    HasFluxExtDerivAt U (c • ω) (c • L) x := by
  refine ⟨h.1.smul c, fun v A hA φ hφ hφU p hp hpx hder ε hε K hK ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, zero_lt_one, fun B _ _ _ _ ↦ ?_⟩
    have heq : (fun y ↦ formPullbackWithin A φ ((0 : ℝ) • ω) y) =
        ((0 : ℝ) • formPullbackWithin A φ ω) :=
      funext fun y ↦ formPullbackWithin_smul A φ 0 ω y
    change |(boxVolume B)⁻¹ * boundaryBlockIntegral B
        (fun y ↦ formPullbackWithin A φ ((0 : ℝ) • ω) y) - ((0 : ℝ) • L) v| < ε
    rw [heq, boundaryBlockIntegral_smul]
    simpa using hε
  · obtain ⟨δ, hδ, hB⟩ := h.2 v A hA φ hφ hφU p hp hpx hder (ε / |c|)
      (div_pos hε (abs_pos.mpr hc)) K hK
    refine ⟨δ, hδ, fun B hBA hpB hmax hratio ↦ ?_⟩
    have heq : (fun y ↦ formPullbackWithin A φ (c • ω) y) = (c • formPullbackWithin A φ ω) :=
      funext fun y ↦ formPullbackWithin_smul A φ c ω y
    change |(boxVolume B)⁻¹ * boundaryBlockIntegral B
        (fun y ↦ formPullbackWithin A φ (c • ω) y) - (c • L) v| < ε
    rw [heq, boundaryBlockIntegral_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    calc |(boxVolume B)⁻¹ * (c * boundaryBlockIntegral B (formPullbackWithin A φ ω)) - c * L v|
        = |c * ((boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L v)| := by
            ring_nf
      _ = |c| * |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A φ ω) - L v| :=
            abs_mul _ _
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left (hB B hBA hpB hmax hratio) (abs_pos.mpr hc)
      _ = ε := mul_div_cancel₀ ε (abs_pos.mpr hc).ne'

end FluxDerivativeDefs

/-! ### Naturality of the Flux Exterior Derivative under $C^1$ Pullbacks -/

section Naturality

/-- Functoriality of `formPullbackWithin` under composition of `C^1` maps on open sets,
restricted to a closed box `boxIccEuc B ⊆ A`. -/
theorem pullback_comp_eqOn_box {m p n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} (hA : IsOpen A)
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V)
    {ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} (hψ : ContDiffOn ℝ 1 ψ V)
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)} (hφ : ContDiffOn ℝ 1 φ A)
    (hφV : MapsTo φ A V)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    {B : BoxIntegral.Box (Fin m)} (hBA : boxIccEuc B ⊆ A) :
    EqOn (formPullbackWithin A φ (formPullbackWithin V ψ ω))
      (formPullbackWithin A (ψ ∘ φ) ω) (boxIccEuc B) := fun t ht ↦ by
  have htA := hBA ht
  have htV := hφV htA
  have hdiff_φ : DifferentiableAt ℝ φ t :=
    (hφ.differentiableOn one_ne_zero t htA).differentiableAt (hA.mem_nhds htA)
  have hdiff_ψ : DifferentiableAt ℝ ψ (φ t) :=
    (hψ.differentiableOn one_ne_zero (φ t) htV).differentiableAt (hV.mem_nhds htV)
  exact (formPullbackWithin_comp hdiff_ψ.differentiableWithinAt
    hdiff_φ.differentiableWithinAt hφV (hA.uniqueDiffWithinAt htA) ω).symm

/-- **Naturality of `D`**: if `ψ : V → U` is `C^1` between open sets `V ⊆ ℝ^p` and `U ⊆ ℝ^n`
and `ω` has flux exterior derivative `L` at `ψ t` on `U`, then `formPullbackWithin V ψ ω` has
flux exterior derivative `L.compContinuousLinearMap (fderiv ℝ ψ t)` at `t` on `V`. -/
theorem hasFluxExtDerivAt_pullback {p n k : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffOn ℝ 1 ψ V) (hψU : MapsTo ψ V U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    {t : EuclideanSpace ℝ (Fin p)} (hω : HasFluxExtDerivAt U ω L (ψ t)) :
    HasFluxExtDerivAt V (formPullbackWithin V ψ ω)
      (L.compContinuousLinearMap (fderiv ℝ ψ t)) t := by
  refine ⟨?_, ?_⟩
  · intro A hA φ hφ hφV q hq hqt B hBA hqB
    have hcomp_cd : ContDiffOn ℝ 1 (ψ ∘ φ) A := hψ.comp hφ hφV
    have hcomp_U : MapsTo (ψ ∘ φ) A U := hψU.comp hφV
    have hi := hω.1 A hA (ψ ∘ φ) hcomp_cd hcomp_U q hq (by simp [hqt]) B hBA hqB
    exact (boundaryBlockIntegral_congr (pullback_comp_eqOn_box hA hV hψ hφ hφV ω hBA)).1.mpr hi
  · intro v A hA φ hφ hφV q hq hqt hder ε hε K hK
    have hcomp_cd : ContDiffOn ℝ 1 (ψ ∘ φ) A := hψ.comp hφ hφV
    have hcomp_U : MapsTo (ψ ∘ φ) A U := hψU.comp hφV
    have hder' : ∀ i : Fin (k + 1),
        fderiv ℝ (ψ ∘ φ) q (EuclideanSpace.basisFun (Fin (k + 1)) ℝ i) =
          fderiv ℝ ψ t (v i) := fun i ↦ by
      have hdiff_φ : DifferentiableAt ℝ φ q :=
        (hφ.differentiableOn one_ne_zero q hq).differentiableAt (hA.mem_nhds hq)
      have hdiff_ψ : DifferentiableAt ℝ ψ (φ q) :=
        (hψ.differentiableOn one_ne_zero (φ q) (hφV hq)).differentiableAt
          (hV.mem_nhds (hφV hq))
      rw [fderiv_comp q hdiff_ψ hdiff_φ, ContinuousLinearMap.comp_apply, hqt, hder i]
    obtain ⟨δ, hδ, hB⟩ := hω.2 (fun i ↦ fderiv ℝ ψ t (v i)) A hA (ψ ∘ φ) hcomp_cd hcomp_U
      q hq (by simp [hqt]) hder' ε hε K hK
    refine ⟨δ, hδ, fun B hBA hqB hmax hratio ↦ ?_⟩
    have hcongr := (boundaryBlockIntegral_congr
      (pullback_comp_eqOn_box hA hV hψ hφ hφV ω hBA)).2
    rw [hcongr]
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using
      hB B hBA hqB hmax hratio

/-- Equality form of naturality for `fluxExtDeriv` under `C^1` pullbacks. -/
theorem fluxExtDeriv_pullback {p n k : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V)
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffOn ℝ 1 ψ V) (hψU : MapsTo ψ V U)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {t : EuclideanSpace ℝ (Fin p)} (ht : t ∈ V) (hω : IsDerivableAt U ω (ψ t)) :
    IsDerivableAt V (formPullbackWithin V ψ ω) t ∧
      fluxExtDeriv V (formPullbackWithin V ψ ω) t =
        (fluxExtDeriv U ω (ψ t)).compContinuousLinearMap (fderiv ℝ ψ t) := by
  have hhas := hasFluxExtDerivAt_pullback hV hψ hψU hω.hasFluxExtDerivAt
  exact ⟨⟨_, hhas⟩, hhas.fluxExtDeriv_eq hV ht⟩

end Naturality

end Papers.arxiv_2510_00999

end
