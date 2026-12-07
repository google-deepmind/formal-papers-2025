module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.TwistedRealAndClifford
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Pseudo-Riemannian Clifford Bundles, Vielbeins, and Spacelike Reflections

Formalization of Section 3.4 (manifold, Clifford-bundle, vielbein, and fiberwise Krein setup) and
the metric/bundle portion of Section 4.2 (spacelike reflections and reflected Riemannian metrics)
of Gaston Nieuviarts, *Emergence of Lorentz symmetry from an almost-commutative twisted spectral
triple* (`arXiv:2502.18105v3`):

1. **Pseudo-Riemannian Clifford bundles and vielbeins (§3.4)**:
   - Pointwise real and complexified Clifford algebras `CliffordBundlePointwise` and
     `ComplexCliffordBundlePointwise` over a smooth nondegenerate metric
     `TauCeti.Manifold.ContMDiffNondegenerateMetric`, together with canonical tangent embeddings
     (`cliffordVec`, `complexCliffordVec`) and universal algebra lifts (`cliffordAlgHomOfRep`,
     `complexCliffordAlgHomOfRep`).
   - Vielbein coordinate transformation `vielbeinVector` / `vielbeinGamma`,
     induced coordinate anticommutation `vielbeinGamma_anticomm`, and
     preservation of `(γ^μ)† = ρ(γ^μ)` (`star_vielbeinGamma_eq_twist`) and `K`-self-adjointness
     `(γ^μ)^{†_K} = γ^μ` (`twistAdjoint_vielbeinGamma_eq`) under real vielbein transformations.
   - Fiberwise Krein inner product `fiberKreinInner`, sesquilinearity, Hermiticity, adjointness
     with respect to fiberwise `twistAdjoint`, and invariance under fiberwise `K`-unitary maps.
2. **Spacelike reflections and reflected Riemannian metric (§4.2)**:
   - `SpacelikeReflection` on a manifold equipped with a `ContMDiffNondegenerateMetric`, smooth
     hom-bundle construction of the reflected Riemannian metric `reflectedMetric`, Clifford
     anticommutation rewrite, and
     pseudo-orthonormal signature-squaring `reflectedMetric_pseudoOrthonormal`
     (`g_R(e_a, e_b) = δ_{ab}`).
   - Explicit 2D Lorentzian non-vacuity witness `minkowski2Metric` and
     `exists_spacelikeReflection_minkowski2`.

## Main declarations

* `Papers.arxiv_2502_18105.CliffordBundlePointwise`,
  `Papers.arxiv_2502_18105.ComplexCliffordBundlePointwise`,
  `Papers.arxiv_2502_18105.cliffordVec`,
  `Papers.arxiv_2502_18105.complexCliffordVec`,
  `Papers.arxiv_2502_18105.cliffordAlgHomOfRep`,
  `Papers.arxiv_2502_18105.complexCliffordAlgHomOfRep`
* `Papers.arxiv_2502_18105.vielbeinVector`,
  `Papers.arxiv_2502_18105.vielbeinGamma`,
  `Papers.arxiv_2502_18105.vielbeinGamma_anticomm`,
  `Papers.arxiv_2502_18105.star_vielbeinGamma_eq_twist`,
  `Papers.arxiv_2502_18105.twistAdjoint_vielbeinGamma_eq`,
  `Papers.arxiv_2502_18105.fiberKreinInner`,
  `Papers.arxiv_2502_18105.fiberKreinInner_kUnitary_invariant`
* `Papers.arxiv_2502_18105.SpacelikeReflection`,
  `Papers.arxiv_2502_18105.SpacelikeReflection.reflectedMetric`,
  `Papers.arxiv_2502_18105.SpacelikeReflection.reflectedMetric_pseudoOrthonormal`,
  `Papers.arxiv_2502_18105.minkowski2Metric`,
  `Papers.arxiv_2502_18105.exists_spacelikeReflection_minkowski2`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.4 (`L1444–1530`) and
  §4.2 (`L1769–1889`).

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open Bundle FiberBundle Matrix Module
open scoped ContDiff InnerProductSpace Manifold Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Pointwise Real and Complexified Clifford Bundles (§3.4) -/

section CliffordBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise real Clifford algebra over a smooth nondegenerate metric at a point. -/
abbrev CliffordBundlePointwise
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : Type _ :=
  CliffordAlgebra ((g x).toBilinForm.toQuadraticMap)

/-- Pointwise complexified Clifford algebra over a smooth nondegenerate metric at a point. -/
abbrev ComplexCliffordBundlePointwise
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) : Type _ :=
  CliffordAlgebra (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))

/-- Canonical inclusion of a tangent vector into the pointwise real Clifford algebra. -/
@[expose] def cliffordVec
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] CliffordBundlePointwise g x :=
  CliffordAlgebra.ι ((g x).toBilinForm.toQuadraticMap)

/-- Definitional unfolding of `cliffordVec`. -/
theorem cliffordVec_def
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    cliffordVec g x = CliffordAlgebra.ι ((g x).toBilinForm.toQuadraticMap) := rfl

/-- Evaluation of `cliffordVec` on a tangent vector. -/
theorem cliffordVec_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    cliffordVec g x v = CliffordAlgebra.ι ((g x).toBilinForm.toQuadraticMap) v := rfl

/-- Squaring relation for `cliffordVec`: `cl(v)² = g_x(v, v) • 1`. -/
theorem cliffordVec_mul_self
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    cliffordVec g x v * cliffordVec g x v =
      algebraMap ℝ (CliffordBundlePointwise g x) (g x v v) := by
  simp [cliffordVec_def]

private theorem polar_toQuadraticMap_eq
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    QuadraticMap.polar ((g x).toBilinForm.toQuadraticMap) u v = 2 * g x u v := by
  change g x (u + v) (u + v) - g x u u - g x v v = 2 * g x u v
  simp only [map_add, add_apply]
  rw [g.apply_comm x v u]
  ring

/-- Pointwise Clifford anticommutation relation `cl(u) cl(v) + cl(v) cl(u) = 2 g_x(u, v) • 1`. -/
theorem cliffordVec_mul_add_swap
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    cliffordVec g x u * cliffordVec g x v + cliffordVec g x v * cliffordVec g x u =
      algebraMap ℝ (CliffordBundlePointwise g x) (2 * g x u v) := by
  rw [cliffordVec_apply, cliffordVec_apply, ← polar_toQuadraticMap_eq g x u v]
  exact CliffordAlgebra.ι_mul_ι_add_swap u v

/-- Canonical `ℝ`-linear embedding of tangent vectors into the complexified Clifford algebra. -/
@[expose] def complexCliffordVec
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] ComplexCliffordBundlePointwise g x where
  toFun v :=
    CliffordAlgebra.ι (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
      ((1 : ℂ) ⊗ₜ[ℝ] v)
  map_add' u v := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r v := by
    have hsmul : (1 : ℂ) ⊗ₜ[ℝ] (r • v) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v) :=
      (TensorProduct.tmul_smul r (1 : ℂ) v).trans (IsScalarTower.algebraMap_smul ℂ r _).symm
    rw [hsmul, map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℝ ℂ, Complex.coe_algebraMap]

/-- Evaluation of `complexCliffordVec` on a tangent vector. -/
theorem complexCliffordVec_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    complexCliffordVec g x v =
      CliffordAlgebra.ι (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
        ((1 : ℂ) ⊗ₜ[ℝ] v) := rfl

/-- Complexified Clifford squaring relation `cl(v)² = g_x(v, v) • 1`. -/
theorem complexCliffordVec_mul_self
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (v : TangentSpace I x) :
    complexCliffordVec g x v * complexCliffordVec g x v =
      algebraMap ℂ (ComplexCliffordBundlePointwise g x) (g x v v : ℂ) := by
  rw [complexCliffordVec_apply, CliffordAlgebra.ι_sq_scalar, QuadraticForm.baseChange_tmul,
    mul_one, Algebra.smul_def, mul_one, ← IsScalarTower.algebraMap_apply ℝ ℂ]
  rfl

private theorem polar_baseChange_tmul
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (z₁ z₂ : ℂ) (u v : TangentSpace I x) :
    QuadraticMap.polar (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
        (z₁ ⊗ₜ[ℝ] u) (z₂ ⊗ₜ[ℝ] v) = z₁ * z₂ * ((2 * g x u v : ℝ) : ℂ) := by
  have hb := QuadraticForm.polarBilin_baseChange
    (A := ℂ) ((g x).toBilinForm.toQuadraticMap)
  change QuadraticMap.polarBilin (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
      (z₁ ⊗ₜ[ℝ] u) (z₂ ⊗ₜ[ℝ] v) = _
  rw [hb, LinearMap.BilinForm.baseChange_tmul]
  have hp : ((g x).toBilinForm.toQuadraticMap).polarBilin u v = 2 * g x u v :=
    polar_toQuadraticMap_eq g x u v
  rw [hp, Complex.real_smul]
  ring

/-- Complexified Clifford anticommutation relation
`cl(u) cl(v) + cl(v) cl(u) = 2 g_x(u, v) • 1`. -/
theorem complexCliffordVec_mul_add_swap
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    complexCliffordVec g x u * complexCliffordVec g x v +
        complexCliffordVec g x v * complexCliffordVec g x u =
      algebraMap ℂ (ComplexCliffordBundlePointwise g x) ((2 * g x u v : ℝ) : ℂ) := by
  have hpol :
      QuadraticMap.polar (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
          ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v) = ((2 * g x u v : ℝ) : ℂ) := by
    rw [polar_baseChange_tmul, one_mul, one_mul]
  rw [complexCliffordVec_apply, complexCliffordVec_apply, ← hpol]
  exact CliffordAlgebra.ι_mul_ι_add_swap ((1 : ℂ) ⊗ₜ[ℝ] u) ((1 : ℂ) ⊗ₜ[ℝ] v)

/-- Canonical `ℝ`-algebra homomorphism from `CliffordBundlePointwise g x` induced by a linear map
`c` satisfying the Clifford anticommutation relation. -/
def cliffordAlgHomOfRep
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {A : Type*} [Ring A] [Algebra ℝ A] (c : TangentSpace I x →ₗ[ℝ] A)
    (hc : ∀ u v, c u * c v + c v * c u = (2 * g x u v) • (1 : A)) :
    CliffordBundlePointwise g x →ₐ[ℝ] A :=
  CliffordAlgebra.lift ((g x).toBilinForm.toQuadraticMap)
    ⟨c, fun v ↦ by
      have h : (2 : ℝ) • (c v * c v) = (2 : ℝ) • ((g x v v) • (1 : A)) := by
        simpa [two_smul, smul_smul] using hc v v
      have hsq : c v * c v = (g x v v) • (1 : A) := by
        simpa [smul_smul] using congrArg ((2 : ℝ)⁻¹ • ·) h
      simpa [Algebra.algebraMap_eq_smul_one] using hsq⟩

/-- Evaluation of `cliffordAlgHomOfRep` on `cliffordVec`. -/
@[simp] theorem cliffordAlgHomOfRep_cliffordVec
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {A : Type*} [Ring A] [Algebra ℝ A] (c : TangentSpace I x →ₗ[ℝ] A)
    (hc : ∀ u v, c u * c v + c v * c u = (2 * g x u v) • (1 : A)) (v : TangentSpace I x) :
    cliffordAlgHomOfRep g x c hc (cliffordVec g x v) = c v :=
  CliffordAlgebra.lift_ι_apply _ _ v

private theorem liftBaseChange_clifford_cond
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {A : Type*} [Ring A] [Algebra ℂ A] (c : TangentSpace I x →ₗ[ℝ] A)
    (hc : ∀ u v, c u * c v + c v * c u = ((2 * g x u v : ℝ) : ℂ) • (1 : A))
    (m : ℂ ⊗[ℝ] TangentSpace I x) :
    c.liftBaseChange ℂ m * c.liftBaseChange ℂ m =
      algebraMap ℂ A ((QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap)) m) := by
  let Q := QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap)
  have hanticomm : ∀ a b : ℂ ⊗[ℝ] TangentSpace I x,
      c.liftBaseChange ℂ a * c.liftBaseChange ℂ b +
          c.liftBaseChange ℂ b * c.liftBaseChange ℂ a = algebraMap ℂ A (Q.polarBilin a b) := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul z₁ u =>
      induction b using TensorProduct.inductionOn with
      | tmul z₂ v =>
        simp only [LinearMap.liftBaseChange_tmul, smul_mul_smul_comm]
        rw [mul_comm z₂ z₁, ← smul_add, hc u v, smul_smul]
        change (z₁ * z₂ * ((2 * g x u v : ℝ) : ℂ)) • (1 : A) =
          algebraMap ℂ A (QuadraticMap.polar Q (z₁ ⊗ₜ[ℝ] u) (z₂ ⊗ₜ[ℝ] v))
        rw [polar_baseChange_tmul, Algebra.algebraMap_eq_smul_one]
      | add b₁ b₂ hb₁ hb₂ =>
        rw [map_add, mul_add, add_mul, map_add, map_add, ← hb₁, ← hb₂]; abel
    | add a₁ a₂ ha₁ ha₂ =>
      rw [map_add, add_mul, mul_add, map_add, LinearMap.add_apply, map_add, ← ha₁, ← ha₂]; abel
  have h2 : (2 : ℂ) • (c.liftBaseChange ℂ m * c.liftBaseChange ℂ m) =
      (2 : ℂ) • algebraMap ℂ A (Q m) := by
    rw [two_smul, hanticomm m m, two_smul, ← map_add]
    congr 1
    change QuadraticMap.polar Q m m = Q m + Q m
    rw [QuadraticMap.polar_self, two_nsmul]
  simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h2

/-- Canonical `ℂ`-algebra homomorphism from `ComplexCliffordBundlePointwise g x` induced by an
`ℝ`-linear Clifford representation `c` into a `ℂ`-algebra `A`. -/
def complexCliffordAlgHomOfRep
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {A : Type*} [Ring A] [Algebra ℂ A] (c : TangentSpace I x →ₗ[ℝ] A)
    (hc : ∀ u v, c u * c v + c v * c u = ((2 * g x u v : ℝ) : ℂ) • (1 : A)) :
    ComplexCliffordBundlePointwise g x →ₐ[ℂ] A :=
  CliffordAlgebra.lift (QuadraticForm.baseChange ℂ ((g x).toBilinForm.toQuadraticMap))
    ⟨c.liftBaseChange ℂ, liftBaseChange_clifford_cond g x c hc⟩

/-- Evaluation of `complexCliffordAlgHomOfRep` on `complexCliffordVec`. -/
@[simp] theorem complexCliffordAlgHomOfRep_complexCliffordVec
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    {A : Type*} [Ring A] [Algebra ℂ A] (c : TangentSpace I x →ₗ[ℝ] A)
    (hc : ∀ u v, c u * c v + c v * c u = ((2 * g x u v : ℝ) : ℂ) • (1 : A))
    (v : TangentSpace I x) :
    complexCliffordAlgHomOfRep g x c hc (complexCliffordVec g x v) = c v := by
  rw [complexCliffordAlgHomOfRep, complexCliffordVec_apply, CliffordAlgebra.lift_ι_apply]
  exact c.liftBaseChange_one_tmul ℂ v

end CliffordBundle

/-! ### 2. Vielbein Coordinate Transformations and Fiberwise Krein Space -/

section VielbeinAndKrein

/-- Coordinate frame vector `v_μ = ∑ a, vielbein μ a • e a`. -/
@[expose] def vielbeinVector {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → V) (mu : Fin d) : V :=
  ∑ a : Fin d, vielbein mu a • e a

/-- Definitional unfolding of `vielbeinVector`. -/
theorem vielbeinVector_def {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → V) (mu : Fin d) :
    vielbeinVector vielbein e mu = ∑ a : Fin d, vielbein mu a • e a := rfl

/-- Evaluation of `vielbeinVector` at coordinate index `mu`. -/
@[simp] theorem vielbeinVector_apply {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → V) (mu : Fin d) :
    vielbeinVector vielbein e mu = ∑ a : Fin d, vielbein mu a • e a := rfl

/-- Coordinate gamma operator `γ^μ = ∑ a, vielbein μ a • γ^a`. -/
@[expose] def vielbeinGamma {d : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (gamma : Fin d → A) (mu : Fin d) : A :=
  ∑ a : Fin d, vielbein mu a • gamma a

/-- Definitional unfolding of `vielbeinGamma`. -/
theorem vielbeinGamma_def {d : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (gamma : Fin d → A) (mu : Fin d) :
    vielbeinGamma vielbein gamma mu = ∑ a : Fin d, vielbein mu a • gamma a := rfl

/-- Evaluation of `vielbeinGamma` at coordinate index `mu`. -/
@[simp] theorem vielbeinGamma_apply {d : ℕ} {A : Type*} [AddCommGroup A] [Module ℝ A]
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (gamma : Fin d → A) (mu : Fin d) :
    vielbeinGamma vielbein gamma mu = ∑ a : Fin d, vielbein mu a • gamma a := rfl

/-- Any real-linear Clifford map sends `vielbeinVector` to `vielbeinGamma`. -/
theorem map_vielbeinVector {d : ℕ} {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup A] [Module ℝ A] (c : V →ₗ[ℝ] A) (vielbein : Matrix (Fin d) (Fin d) ℝ)
    (e : Fin d → V) (mu : Fin d) :
    c (vielbeinVector vielbein e mu) = vielbeinGamma vielbein (fun a ↦ c (e a)) mu := by
  simp [map_sum, map_smul]

/-- Anticommutation relation for coordinate gamma operators `γ^μ = ∑ a, vielbein μ a • γ^a`
induced by `{γ^a, γ^b} = (2 * gFrame a b) • 1`. -/
theorem vielbeinGamma_anticomm {d : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    (vielbein gFrame : Matrix (Fin d) (Fin d) ℝ) (gamma : Fin d → A)
    (hgamma : ∀ a b : Fin d, gamma a * gamma b + gamma b * gamma a = (2 * gFrame a b) • (1 : A))
    (mu nu : Fin d) :
    vielbeinGamma vielbein gamma mu * vielbeinGamma vielbein gamma nu +
        vielbeinGamma vielbein gamma nu * vielbeinGamma vielbein gamma mu =
      (2 * ∑ a : Fin d, ∑ b : Fin d, vielbein mu a * vielbein nu b * gFrame a b) • (1 : A) := by
  have hexp : ∀ p q : Fin d, vielbeinGamma vielbein gamma p * vielbeinGamma vielbein gamma q =
      ∑ a : Fin d, ∑ b : Fin d, (vielbein p a * vielbein q b) • (gamma a * gamma b) :=
    fun p q ↦ by
      rw [vielbeinGamma_def, vielbeinGamma_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hexp mu nu, hexp nu mu]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, mul_comm (vielbein nu _), ← smul_add, hgamma, smul_smul,
    Finset.mul_sum, ← Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Preservation of `(γ^μ)† = K γ^μ K` under real vielbein transformations. -/
theorem star_vielbeinGamma_eq_twist {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] [CompleteSpace S₀] (K : S₀ →L[ℂ] S₀)
    (vielbein : Matrix (Fin d) (Fin d) ℝ) (gamma : Fin d → S₀ →L[ℂ] S₀)
    (hstar : ∀ a : Fin d, star (gamma a) = K * gamma a * K) (mu : Fin d) :
    star (vielbeinGamma vielbein gamma mu) = K * vielbeinGamma vielbein gamma mu * K := by
  simp only [vielbeinGamma_apply, star_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change star ((vielbein mu a : ℂ) • gamma a) = K * ((vielbein mu a : ℂ) • gamma a) * K
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, hstar a, mul_smul_comm, smul_mul_assoc]

/-- Preservation of `K`-self-adjointness `(γ^μ)^{†_K} = γ^μ` under real vielbein transformations. -/
theorem twistAdjoint_vielbeinGamma_eq {d : ℕ} {S₀ : Type*} [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] [CompleteSpace S₀] {K : S₀ →L[ℂ] S₀}
    (hK : IsFundamentalTwist K) (vielbein : Matrix (Fin d) (Fin d) ℝ)
    (gamma : Fin d → S₀ →L[ℂ] S₀) (hstar : ∀ a : Fin d, star (gamma a) = K * gamma a * K)
    (mu : Fin d) :
    twistAdjoint K (vielbeinGamma vielbein gamma mu) = vielbeinGamma vielbein gamma mu := by
  rw [hK.twistAdjoint_eq, star_vielbeinGamma_eq_twist K vielbein gamma hstar mu]
  simp only [mul_assoc, hK.mul_self, mul_one]
  rw [← mul_assoc, hK.mul_self, one_mul]

section FiberKrein

variable {M : Type*} {S : M → Type*} [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)]

/-- Fiberwise Krein inner product `⟨ψ₁(x), K_x ψ₂(x)⟩_x` on sections of a spinor bundle. -/
@[expose] def fiberKreinInner (K : ∀ x : M, S x →L[ℂ] S x) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) : ℂ :=
  kreinInner (K x) (ψ₁ x) (ψ₂ x)

/-- Definitional unfolding of `fiberKreinInner`. -/
theorem fiberKreinInner_def (K : ∀ x : M, S x →L[ℂ] S x) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ ψ₂ x = kreinInner (K x) (ψ₁ x) (ψ₂ x) := rfl

/-- Pointwise evaluation of `fiberKreinInner` in terms of the fiber Hilbert inner product. -/
theorem fiberKreinInner_apply (K : ∀ x : M, S x →L[ℂ] S x)
    (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ ψ₂ x = ⟪ψ₁ x, K x (ψ₂ x)⟫_ℂ := rfl

/-- Left additivity of `fiberKreinInner`. -/
@[simp] theorem fiberKreinInner_add_left (K : ∀ x : M, S x →L[ℂ] S x)
    (ψ₁ ψ₂ ψ₃ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K (ψ₁ + ψ₂) ψ₃ x =
      fiberKreinInner K ψ₁ ψ₃ x + fiberKreinInner K ψ₂ ψ₃ x :=
  kreinInner_add_left (K x) (ψ₁ x) (ψ₂ x) (ψ₃ x)

/-- Right additivity of `fiberKreinInner`. -/
@[simp] theorem fiberKreinInner_add_right (K : ∀ x : M, S x →L[ℂ] S x)
    (ψ₁ ψ₂ ψ₃ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ (ψ₂ + ψ₃) x =
      fiberKreinInner K ψ₁ ψ₂ x + fiberKreinInner K ψ₁ ψ₃ x :=
  kreinInner_add_right (K x) (ψ₁ x) (ψ₂ x) (ψ₃ x)

/-- Conjugate-linearity of `fiberKreinInner` in its first spinor argument. -/
@[simp] theorem fiberKreinInner_smul_left (K : ∀ x : M, S x →L[ℂ] S x)
    (f : M → ℂ) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K (fun y ↦ f y • ψ₁ y) ψ₂ x =
      starRingEnd ℂ (f x) * fiberKreinInner K ψ₁ ψ₂ x :=
  kreinInner_smul_left (K x) (f x) (ψ₁ x) (ψ₂ x)

/-- Complex-linearity of `fiberKreinInner` in its second spinor argument. -/
@[simp] theorem fiberKreinInner_smul_right (K : ∀ x : M, S x →L[ℂ] S x)
    (f : M → ℂ) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ (fun y ↦ f y • ψ₂ y) x = f x * fiberKreinInner K ψ₁ ψ₂ x :=
  kreinInner_smul_right (K x) (f x) (ψ₁ x) (ψ₂ x)

/-- Fiberwise Hermiticity of `fiberKreinInner` when each `K x` is self-adjoint. -/
theorem fiberKreinInner_conj_symm [∀ x, CompleteSpace (S x)]
    (K : ∀ x : M, S x →L[ℂ] S x) (hK : ∀ x, IsSelfAdjoint (K x))
    (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ ψ₂ x = starRingEnd ℂ (fiberKreinInner K ψ₂ ψ₁ x) :=
  (isHermitian_kreinInner_iff (K x)).mpr (hK x) (ψ₁ x) (ψ₂ x)

/-- Adjoint relation for `fiberKreinInner` with respect to fiberwise `twistAdjoint`. -/
theorem fiberKreinInner_twistAdjoint_right [∀ x, CompleteSpace (S x)]
    (K : ∀ x : M, S x →L[ℂ] S x) (hK : ∀ x, IsFundamentalTwist (K x))
    (O : ∀ x : M, S x →L[ℂ] S x) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K ψ₁ (fun y ↦ O y (ψ₂ y)) x =
      fiberKreinInner K (fun y ↦ twistAdjoint (K y) (O y) (ψ₁ y)) ψ₂ x :=
  kreinInner_apply_right ⟨K x, (hK x).1⟩ (O x) (ψ₁ x) (ψ₂ x)

/-- Invariance of the fiberwise Krein inner product under fiberwise `K`-unitary transformations. -/
theorem fiberKreinInner_kUnitary_invariant [∀ x, CompleteSpace (S x)]
    (K : ∀ x : M, S x →L[ℂ] S x) (hK : ∀ x, IsFundamentalTwist (K x))
    (U : ∀ x : M, S x →L[ℂ] S x) (hU : ∀ x, IsKUnitary (K x) (U x))
    (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K (fun y ↦ U y (ψ₁ y)) (fun y ↦ U y (ψ₂ y)) x =
      fiberKreinInner K ψ₁ ψ₂ x :=
  (preserves_kreinInner_iff (K x) (U x)).mpr
    ((isKUnitary_iff_star_mul_K_mul (hK x) (U x)).mp (hU x)).2 (ψ₁ x) (ψ₂ x)

/-- Equivariance of the fiberwise Krein inner product under `K`-unitary frame actions. -/
theorem fiberKreinInner_conj_kUnitary [∀ x, CompleteSpace (S x)]
    (K : ∀ x : M, S x →L[ℂ] S x) (hK : ∀ x, IsFundamentalTwist (K x))
    (U : ∀ x : M, S x →L[ℂ] S x) (hU : ∀ x, IsKUnitary (K x) (U x))
    (O : ∀ x : M, S x →L[ℂ] S x) (ψ₁ ψ₂ : ∀ x : M, S x) (x : M) :
    fiberKreinInner K (fun y ↦ U y (ψ₁ y))
        (fun y ↦ (U y * O y * twistAdjoint (K y) (U y)) (U y (ψ₂ y))) x =
      fiberKreinInner K ψ₁ (fun y ↦ O y (ψ₂ y)) x :=
  kreinInner_conj_kUnitary (hK x) (hU x) (O x) (ψ₁ x) (ψ₂ x)

end FiberKrein

end VielbeinAndKrein

/-! ### 3. Spacelike Reflections and Reflected Riemannian Metric (`\label{EqmetDef}`, §4.2) -/

section SpacelikeReflectionSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **spacelike reflection** on `(M, g)` is a smooth tangent-bundle involution `r` that
preserves `g` and makes `g_R(u, v) := g(u, r v)` positive definite. -/
structure SpacelikeReflection
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- Smooth endomorphism field `r_x : T_x M →L[ℝ] T_x M`. -/
  reflect :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯
  /-- Involution `r_x² = id`. -/
  reflect_reflect (x : M) (v : TangentSpace I x) : reflect x (reflect x v) = v
  /-- `g`-isometry `g_x(r_x u, r_x v) = g_x(u, v)`. -/
  g_reflect (x : M) (u v : TangentSpace I x) : g x (reflect x u) (reflect x v) = g x u v
  /-- Positive definiteness of `g_R(u, v) = g(u, r v)`. -/
  pos_def (x : M) (u : TangentSpace I x) (hu : u ≠ 0) : 0 < g x u (reflect x u)

namespace SpacelikeReflection

variable {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
  (r : SpacelikeReflection g)

/-- Fiberwise, `r.reflect x` is a reflection for `g x`. -/
theorem isReflection (x : M) :
    IsReflection (fun u v ↦ g x u v) (r.reflect x).toLinearMap :=
  ⟨r.reflect_reflect x, r.g_reflect x⟩

/-- Self-adjointness of `r.reflect x` with respect to `g x`: `g(r u, v) = g(u, r v)`. -/
theorem g_reflect_left (x : M) (u v : TangentSpace I x) :
    g x (r.reflect x u) v = g x u (r.reflect x v) := by
  simpa [r.reflect_reflect] using r.g_reflect x u (r.reflect x v)

/-- Symmetry of the reflected pairing `(u, v) ↦ g_x(u, r_x v)`. -/
theorem g_reflect_symm (x : M) (u v : TangentSpace I x) :
    g x u (r.reflect x v) = g x v (r.reflect x u) := by
  rw [g.apply_comm x u (r.reflect x v), r.g_reflect_left]

/-- The **reflected Riemannian metric** `g_R(x)(u, v) := g_x(u, r_x v)`. -/
def reflectedMetric : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    (g.toContMDiffSection :
      Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯).clmComp r.reflect
  symm x := ⟨fun u v ↦ by
    simp only [ContMDiffSection.clmComp_apply, ContinuousLinearMap.toBilinForm_apply,
      ContinuousLinearMap.comp_apply, r.g_reflect_left]
    exact r.g_reflect_symm x u v⟩
  nondegenerate x := by
    constructor <;>
    · intro v hv; by_contra hv0
      have h0 := hv v
      simp only [ContMDiffSection.clmComp_apply, ContinuousLinearMap.toBilinForm_apply,
        ContinuousLinearMap.comp_apply, r.g_reflect_left] at h0
      exact (r.pos_def x v hv0).ne' h0

/-- Evaluation of `r.reflectedMetric` at `x, u, v`: `g_R(x)(u, v) = g_x(u, r_x v)`. -/
@[simp] theorem reflectedMetric_apply (x : M) (u v : TangentSpace I x) :
    r.reflectedMetric x u v = g x u (r.reflect x v) := by
  change (g.toContMDiffSection.clmComp r.reflect x) u v = _
  rw [ContMDiffSection.clmComp_apply, ContinuousLinearMap.comp_apply]
  exact r.g_reflect_left x u v

/-- Positive definiteness of `r.reflectedMetric` on nonzero tangent vectors. -/
theorem reflectedMetric_pos (x : M) {u : TangentSpace I x} (hu : u ≠ 0) :
    0 < r.reflectedMetric x u u := by
  rw [reflectedMetric_apply]; exact r.pos_def x u hu

/-- `r.reflect x` is also a reflection for `r.reflectedMetric x`. -/
theorem isReflection_reflectedMetric (x : M) :
    IsReflection (fun u v ↦ r.reflectedMetric x u v) (r.reflect x).toLinearMap :=
  ⟨r.reflect_reflect x, fun u v ↦ by
    simp [reflectedMetric_apply, r.reflect_reflect, r.g_reflect_left]⟩

/-- Clifford anticommutation characterization of the reflected metric:
`cl(u) cl(r_x v) + cl(r_x v) cl(u) = 2 g_R(x)(u, v) • 1`. -/
theorem cliffordVec_reflectedMetric (x : M) (u v : TangentSpace I x) :
    cliffordVec g x u * cliffordVec g x (r.reflect x v) +
        cliffordVec g x (r.reflect x v) * cliffordVec g x u =
      algebraMap ℝ (CliffordBundlePointwise g x) (2 * r.reflectedMetric x u v) := by
  rw [reflectedMetric_apply, cliffordVec_mul_add_swap]

/-- A `g`-pseudo-orthonormal basis aligned with `r` (`r_x e_a = sig a • e_a`, `(sig a)² = 1`)
is `g_R`-orthonormal (`g_R(e_a, e_b) = δ_{ab}`). -/
theorem reflectedMetric_pseudoOrthonormal {d : ℕ} (x : M) (e : Fin d → TangentSpace I x)
    (sig : Fin d → ℝ) (hsig : ∀ a, sig a ^ 2 = 1)
    (he : ∀ a b, g x (e a) (e b) = if a = b then sig a else 0)
    (hr : ∀ a, r.reflect x (e a) = sig a • e a) (a b : Fin d) :
    r.reflectedMetric x (e a) (e b) = if a = b then 1 else 0 := by
  rw [reflectedMetric_apply, hr b, map_smul, smul_eq_mul, he a b]
  split_ifs with hab
  · subst hab; simpa [sq] using hsig a
  · simp

end SpacelikeReflection

private def constBilinSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) :
    Cₛ^∞⟮𝓘(ℝ, F); F →L[ℝ] F →L[ℝ] ℝ,
      fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ⟯ :=
  ⟨fun _ ↦ B, by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := F) (V := TangentSpace 𝓘(ℝ, F))
      (F₂ := F →L[ℝ] ℝ) (W := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ)
      (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
    ext u v
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space]
    let L : TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := B u
    change ((trivializationAt (F →L[ℝ] ℝ)
        (fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
    dsimp only; rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
    rfl⟩

private def constEndoSection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : F →L[ℝ] F) :
    Cₛ^∞⟮𝓘(ℝ, F); F →L[ℝ] F,
      fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x⟯ :=
  ⟨fun _ ↦ R, by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := F) (V := TangentSpace 𝓘(ℝ, F))
      (F₂ := F) (W := TangentSpace 𝓘(ℝ, F))
      (c := fun _ ↦ R) fun a x _ _ ↦ ?_
    ext u
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl⟩

/-- Continuous bilinear form `diag(1, -1)` on `ℝ²`. -/
def minkowski2Form : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (PseudoEuclidean.signedBilinForm (![1, -1] : Fin 2 → ℝ)).toContinuousBilinearMap

/-- Evaluation of `minkowski2Form` on two vectors in `ℝ²`. -/
@[simp] theorem minkowski2Form_apply (u v : Fin 2 → ℝ) :
    minkowski2Form u v = u 0 * v 0 - u 1 * v 1 := by
  change PseudoEuclidean.signedBilinForm (![1, -1] : Fin 2 → ℝ) u v = _
  rw [PseudoEuclidean.signedBilinForm_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem isSymm_minkowski2Form : minkowski2Form.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowski2Form_apply]; ring⟩

private theorem nondegenerate_minkowski2Form : minkowski2Form.toBilinForm.Nondegenerate := by
  have hleft : ∀ u : Fin 2 → ℝ, (∀ v : Fin 2 → ℝ, minkowski2Form u v = 0) → u = 0 := by
    intro u hu
    have h0 := hu ![1, 0]
    have h1 := hu ![0, 1]
    simp only [minkowski2Form_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h0 h1
    exact funext fun i ↦ by fin_cases i <;> simp [h0, h1]
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (isSymm_minkowski2Form.eq v u).trans (hv u)⟩

/-- Constant Minkowski metric `diag(1, -1)` on `ℝ²`. -/
def minkowski2Metric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 2 → ℝ)) (M := Fin 2 → ℝ) where
  toContMDiffSection := constBilinSection minkowski2Form
  symm _ := isSymm_minkowski2Form
  nondegenerate _ := nondegenerate_minkowski2Form

/-- Evaluation of `minkowski2Metric` at any base point `x : ℝ²`. -/
@[simp] theorem minkowski2Metric_apply (x u v : Fin 2 → ℝ) :
    minkowski2Metric x u v = u 0 * v 0 - u 1 * v 1 :=
  minkowski2Form_apply u v

private def minkowski2RefCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  cont := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg

private theorem minkowski2RefCLM_apply (v : Fin 2 → ℝ) :
    minkowski2RefCLM v = ![v 0, -v 1] := rfl

private def minkowski2Reflection : SpacelikeReflection minkowski2Metric where
  reflect := constEndoSection minkowski2RefCLM
  reflect_reflect := by
    change ∀ (_ v : Fin 2 → ℝ), minkowski2RefCLM (minkowski2RefCLM v) = v
    intro _ v
    ext i; fin_cases i <;> simp [minkowski2RefCLM_apply]
  g_reflect := by
    change ∀ (_ u v : Fin 2 → ℝ),
      minkowski2Form (minkowski2RefCLM u) (minkowski2RefCLM v) = minkowski2Form u v
    intro _ u v
    rw [minkowski2Form_apply, minkowski2Form_apply, minkowski2RefCLM_apply, minkowski2RefCLM_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  pos_def := by
    change ∀ (_ u : Fin 2 → ℝ), u ≠ 0 → 0 < minkowski2Form u (minkowski2RefCLM u)
    intro _ u hu
    have hsum : minkowski2Form u (minkowski2RefCLM u) = u 0 ^ 2 + u 1 ^ 2 := by
      rw [minkowski2Form_apply, minkowski2RefCLM_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hsum]
    have h01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases h01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Non-vacuity witness: the Lorentzian metric `diag(1, -1)` on `ℝ²` admits an explicit
spacelike reflection `diag(1, -1)` whose reflected metric is positive definite while `g` is
indefinite. -/
theorem exists_spacelikeReflection_minkowski2 :
    ∃ r : SpacelikeReflection minkowski2Metric,
      minkowski2Metric 0 (Pi.single 1 1) (Pi.single 1 1) < 0 ∧
      0 < r.reflectedMetric 0 (Pi.single 1 1) (Pi.single 1 1) := by
  refine ⟨minkowski2Reflection, ?_, minkowski2Reflection.reflectedMetric_pos 0 ?_⟩
  · change minkowski2Form (Pi.single 1 1) (Pi.single 1 1) < 0
    simp
  · change (Pi.single 1 1 : Fin 2 → ℝ) ≠ (0 : Fin 2 → ℝ)
    intro h
    have h1 : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := congrFun h 1
    simp at h1

end SpacelikeReflectionSection

end Papers.arxiv_2502_18105
