module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_2501_01136.Defs
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Pushforward Automorphism and Equivariant Input Extension

Formalization of the pushforward group action on smooth vector fields
and the equivariant input-extension framework from
Section 4 (`files/DynamicalSystemSymmetries.tex:32-48`) and Appendix I (`files/Appendix.tex:45-52`)
of Bousias, Pertigkiozoglou, Daniilidis, and Pappas, *Symmetries-enhanced Multi-Agent Reinforcement
Learning* (`arXiv:2501.01136v2`), proved under standard Lean axioms:

1. **Pushforward linear group action and infinite dimensionality of `𝔛(ℝ)`**:
   `pushforwardAutomorphism`, `pushforwardAutomorphism_apply_eq_mfderiv_inv`, `lemma_push_forward`,
   and `not_finiteDimensional_smoothVectorField_real`.
2. **Equivariant input extension (`Û ⊂ 𝔛(M)`) and extended control dynamics**:
   `extendedInputSubmodule`, `extendedInputSubrep`, `extendedControlSystem`, linearity/affinity,
   finite-sum pushforward, `theorem_equivariant_input_extension`, and torsor inf.-dim.
   `not_finiteDimensional_extendedInputSubmodule_doubleExp` via
   `isLieGroupTorsor_multiplicative_real`, `mfderiv_multiplicativeReal_smul`, and
   `pushforwardAutomorphism_multiplicativeReal_modelSpace`.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2501_01136`:
* `pushforwardAutomorphism`, `pushforwardAutomorphism_def`,
  `pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep`,
  `pushforwardAutomorphism_toLinearMap`, `pushforwardAutomorphism_apply_smul`,
  `pushforwardAutomorphism_apply_eq_mfderiv_inv`, `pushforwardAutomorphism_one`,
  `pushforwardAutomorphism_mul`, `pushforwardAutomorphism_apply_apply`,
  `pushforwardAutomorphism_symm`, `lemma_push_forward`.
* `modelSpaceSmoothVectorField`, `modelSpaceSmoothVectorField_def`,
  `fromTangentSpace_modelSpaceSmoothVectorField`, `polySmoothVectorField`,
  `fromTangentSpace_polySmoothVectorField`, `linearIndependent_polySmoothVectorField`,
  `not_finiteDimensional_smoothVectorField_real`.
* `extendedInputSubmodule`, `extendedInputSubmodule_def`,
  `pushforwardRep_mem_extendedInputSubmodule`, `apply_mem_extendedInputSubmodule`,
  `extendedInputSubrep`, `extendedInputSubrep_toSubmodule`, `extendedInputRepresentation`,
  `instDistribMulActionExtendedInputSubmodule`, `coe_smul_extendedInputSubmodule`,
  `smul_extendedInputSubmodule_eq_representation`, `extendedInputGen`, `coe_extendedInputGen`,
  `smul_extendedInputGen`.
* `extendedControlSystem`, `extendedControlSystem_def`, `extendedControlSystem_apply`,
  `isLinearControlSystem_extendedControlSystem`, `isControlAffineSystem_extendedControlSystem`,
  `pushforwardAutomorphism_extendedControlSystem_sum`, `theorem_equivariant_input_extension`.
* `instMulActionMultiplicativeReal`, `multiplicativeReal_smul_def`,
  `instContMDiffSMulMultiplicativeReal`, `instContMDiffConstSMulMultiplicativeReal`,
  `isLieGroupTorsor_multiplicative_real`, `mfderiv_multiplicativeReal_smul`,
  `pushforwardAutomorphism_multiplicativeReal_modelSpace`, `doubleExpControlSystem`,
  `not_finiteDimensional_extendedInputSubmodule_doubleExp`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/Preliminaries.tex:46`, `files/DynamicalSystemSymmetries.tex:35-38`:
  `pushforwardAutomorphism`, `lemma_push_forward`,
  `pushforwardAutomorphism_apply_eq_mfderiv_inv`, `not_finiteDimensional_smoothVectorField_real`.
* `files/DynamicalSystemSymmetries.tex:42-48`, `files/Appendix.tex:45-52`: `extendedInputSubmodule`,
  `extendedInputSubrep`, `extendedControlSystem`, `isLinearControlSystem_extendedControlSystem`,
  `pushforwardAutomorphism_extendedControlSystem_sum`, `theorem_equivariant_input_extension`,
  `not_finiteDimensional_extendedInputSubmodule_doubleExp`.
-/

public section

namespace Papers.arxiv_2501_01136

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Pushforward Linear Automorphism Action and Infinite Dimensionality of `𝔛(ℝ)` -/

/-- The `ℝ`-linear automorphism of `SmoothVectorField I M` induced by diffeomorphism pushforward
along scalar multiplication `(g • ·) : M → M`. -/
noncomputable def pushforwardAutomorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (g : G) :
    SmoothVectorField I M ≃ₗ[ℝ] SmoothVectorField I M :=
  (Diffeomorph.constSmul I ∞ g).pushforwardSmoothVectorFieldLinearEquiv

theorem pushforwardAutomorphism_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (g : G) :
    pushforwardAutomorphism I G M g =
      (Diffeomorph.constSmul I ∞ g).pushforwardSmoothVectorFieldLinearEquiv := by rfl

/-- `pushforwardAutomorphism I G M g` agrees with the linear representation
`Manifold.vectorFieldPushforwardRep I G M g` on every smooth vector field. -/
theorem pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : G) (V : SmoothVectorField I M) :
    pushforwardAutomorphism I G M g V = Manifold.vectorFieldPushforwardRep I G M g V := by
  rw [pushforwardAutomorphism_def, Diffeomorph.pushforwardSmoothVectorFieldLinearEquiv_apply,
    Manifold.vectorFieldPushforwardRep_def]

theorem pushforwardAutomorphism_toLinearMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (g : G) :
    (pushforwardAutomorphism I G M g).toLinearMap =
      Manifold.vectorFieldPushforwardRep I G M g :=
  LinearMap.ext fun V ↦ pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep I G M g V

@[simp]
theorem pushforwardAutomorphism_apply_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : G) (V : SmoothVectorField I M) (x : M) :
    pushforwardAutomorphism I G M g V (g • x) = mfderiv I I (g • ·) x (V x) := by
  rw [pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep,
    Manifold.vectorFieldPushforwardRep_apply_smul]

/-- Pointwise evaluation formula `(d_*φ_g V)(x) = dφ_g (V (g⁻¹ • x))` for the pushforward
automorphism of smooth vector fields. -/
theorem pushforwardAutomorphism_apply_eq_mfderiv_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g : G) (V : SmoothVectorField I M) (x : M) :
    pushforwardAutomorphism I G M g V x = mfderiv I I (g • ·) (g⁻¹ • x) (V (g⁻¹ • x)) := by
  have hx : x = g • (g⁻¹ • x) := (smul_inv_smul g x).symm
  conv_lhs => rw [hx]
  exact pushforwardAutomorphism_apply_smul I G M g V (g⁻¹ • x)

@[simp]
theorem pushforwardAutomorphism_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] :
    pushforwardAutomorphism I G M 1 = LinearEquiv.refl ℝ (SmoothVectorField I M) := by
  ext V x
  simp [pushforwardAutomorphism_def, Diffeomorph.constSmul_one]

/-- Group multiplication becomes composition of linear automorphisms under
`pushforwardAutomorphism`. -/
theorem pushforwardAutomorphism_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (g h : G) :
    pushforwardAutomorphism I G M (g * h) =
      (pushforwardAutomorphism I G M h).trans (pushforwardAutomorphism I G M g) := by
  ext V x
  simp [pushforwardAutomorphism_def, Diffeomorph.constSmul_mul]

@[simp]
theorem pushforwardAutomorphism_apply_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (g h : G) (V : SmoothVectorField I M) :
    pushforwardAutomorphism I G M g (pushforwardAutomorphism I G M h V) =
      pushforwardAutomorphism I G M (g * h) V := by
  rw [pushforwardAutomorphism_mul, LinearEquiv.trans_apply]

@[simp]
theorem pushforwardAutomorphism_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] (g : G) :
    (pushforwardAutomorphism I G M g).symm = pushforwardAutomorphism I G M g⁻¹ := by
  ext V x
  simp [pushforwardAutomorphism_def, Diffeomorph.constSmul_symm]

/-- Well-definedness and linear group-action properties of the diffeomorphism pushforward map
`pushforwardAutomorphism` on `SmoothVectorField I M`. -/
theorem lemma_push_forward
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] :
    pushforwardAutomorphism I G M 1 = LinearEquiv.refl ℝ (SmoothVectorField I M) ∧
    (∀ g h : G, pushforwardAutomorphism I G M (g * h) =
      (pushforwardAutomorphism I G M h).trans (pushforwardAutomorphism I G M g)) ∧
    IsGroupActionMap (fun (g : G) (V : SmoothVectorField I M) ↦
      pushforwardAutomorphism I G M g V) ∧
    (∀ (g : G) (V : SmoothVectorField I M),
      pushforwardAutomorphism I G M g V = Manifold.vectorFieldPushforwardRep I G M g V) ∧
    (∀ (g : G) (V : SmoothVectorField I M) (x : M),
      pushforwardAutomorphism I G M g V x = mfderiv I I (g • ·) (g⁻¹ • x) (V (g⁻¹ • x))) :=
  ⟨pushforwardAutomorphism_one I G M, pushforwardAutomorphism_mul I G M,
    (isGroupActionMap_iff _).mpr ⟨fun V ↦ by simp, fun g h V ↦ by simp⟩,
    pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep I G M,
    pushforwardAutomorphism_apply_eq_mfderiv_inv I G M⟩

/-- Construct a bundled smooth vector field on a real normed vector space `E` from any smooth map
`v : E → E` via the canonical model-space tangent trivialization. -/
noncomputable def modelSpaceSmoothVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (hv : ContDiff ℝ ∞ v) : SmoothVectorField 𝓘(ℝ, E) E :=
  ⟨fun x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v x), fun x₀ ↦ by
    rw [Bundle.contMDiffAt_section_iff]
    have heq : (fun x ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        ⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v x)⟩).2) = v := by
      funext x
      rw [trivializationAt_model_space_apply]
      exact NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) x (v x)
    rw [heq]
    exact hv.contMDiff.contMDiffAt⟩

theorem modelSpaceSmoothVectorField_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (hv : ContDiff ℝ ∞ v) (x : E) :
    modelSpaceSmoothVectorField v hv x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v x) := by rfl

@[simp]
theorem fromTangentSpace_modelSpaceSmoothVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (hv : ContDiff ℝ ∞ v) (x : E) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (modelSpaceSmoothVectorField v hv x) = v x :=
  ContinuousLinearEquiv.apply_symm_apply _ (v x)

private noncomputable def evalModelVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SmoothVectorField 𝓘(ℝ, E) E →ₗ[ℝ] (E → E) where
  toFun V x := NormedSpace.fromTangentSpace (𝕜 := ℝ) x (V x)
  map_add' V W := by ext x; simp
  map_smul' c V := by ext x; simp

private lemma eq_zero_of_poly_sum_nat_add_two {s : Finset ℕ} {c : ℕ → ℝ} {d : ℕ → ℕ}
    (hd : Function.Injective d)
    (h : ∀ m : ℕ, ∑ k ∈ s, c k * ((m : ℝ) + 2) ^ (d k) = 0) :
    ∀ k ∈ s, c k = 0 := by
  let p : Polynomial ℝ := ∑ k ∈ s, Polynomial.monomial (d k) (c k)
  have hroot : ∀ m : ℕ, Polynomial.IsRoot p ((m : ℝ) + 2) := by
    intro m
    rw [Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_monomial] using h m
  have hinf : Set.Infinite {x : ℝ | Polynomial.IsRoot p x} := by
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ (m : ℝ) + 2) ?_).mono ?_
    · intro m₁ m₂ hm
      exact Nat.cast_injective (R := ℝ) (by linarith)
    · rintro _ ⟨m, rfl⟩
      exact hroot m
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  intro k hk
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (d k)) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa using hcoeff
  · intro j _ hjk
    exact Finsupp.single_eq_of_ne (hd.ne hjk).symm
  · intro hk'
    exact absurd hk hk'

/-- Monomial smooth vector fields `x ↦ x ^ n` on `ℝ`. -/
noncomputable def polySmoothVectorField (n : ℕ) : SmoothVectorField 𝓘(ℝ, ℝ) ℝ :=
  modelSpaceSmoothVectorField (fun x : ℝ ↦ x ^ n) (contDiff_id.pow n)

@[simp]
theorem fromTangentSpace_polySmoothVectorField (n : ℕ) (x : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (polySmoothVectorField n x) = x ^ n :=
  fromTangentSpace_modelSpaceSmoothVectorField _ _ x

/-- The monomial smooth vector fields `n ↦ (x ↦ x ^ n)` are `ℝ`-linearly independent in
`SmoothVectorField 𝓘(ℝ, ℝ) ℝ`. -/
theorem linearIndependent_polySmoothVectorField :
    LinearIndependent ℝ polySmoothVectorField := by
  rw [linearIndependent_iff']
  intro s c hsum k hk
  apply eq_zero_of_poly_sum_nat_add_two (d := id) Function.injective_id _ k hk
  intro m
  have heval := congrArg (fun V ↦ evalModelVectorField V ((m : ℝ) + 2)) hsum
  simpa [evalModelVectorField, map_sum, map_smul] using heval

/-- The real vector space `SmoothVectorField 𝓘(ℝ, ℝ) ℝ` of smooth vector fields on `ℝ` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_smoothVectorField_real :
    ¬ FiniteDimensional ℝ (SmoothVectorField 𝓘(ℝ, ℝ) ℝ) := by
  intro hfin
  have hfin_nat : Finite ℕ :=
    linearIndependent_polySmoothVectorField.finite_of_isNoetherian
  exact Infinite.not_finite hfin_nat

/-! ### 2. Extended Input Subrepresentation `Û` and `G`-Equivariant Extended Dynamics `F` -/

/-- The extended input `ℝ`-submodule `Û = span_ℝ {d_*φ_g f(·, u) | g ∈ G, u ∈ U}` inside
`SmoothVectorField I M`. -/
noncomputable def extendedInputSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) : Submodule ℝ (SmoothVectorField I M) :=
  Submodule.span ℝ {V | ∃ (g : G) (u : U), V = Manifold.vectorFieldPushforwardRep I G M g (f u)}

theorem extendedInputSubmodule_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    extendedInputSubmodule I G f =
      Submodule.span ℝ
        {V | ∃ (g : G) (u : U), V = Manifold.vectorFieldPushforwardRep I G M g (f u)} := by rfl

/-- Every pushforward generator `d_*φ_g f(·, u)` belongs to `extendedInputSubmodule I G f`. -/
theorem pushforwardRep_mem_extendedInputSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) (u : U) :
    Manifold.vectorFieldPushforwardRep I G M g (f u) ∈ extendedInputSubmodule I G f :=
  Submodule.subset_span ⟨g, u, rfl⟩

/-- `extendedInputSubmodule I G f` is invariant under `Manifold.vectorFieldPushforwardRep I G M g`
for every `g : G`. -/
theorem apply_mem_extendedInputSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) {V : SmoothVectorField I M}
    (hV : V ∈ extendedInputSubmodule I G f) :
    Manifold.vectorFieldPushforwardRep I G M g V ∈ extendedInputSubmodule I G f := by
  induction hV using Submodule.span_induction with
  | mem W hW =>
      rcases hW with ⟨h, u, rfl⟩
      rw [← mul_apply_eq_comp, ← map_mul]
      exact pushforwardRep_mem_extendedInputSubmodule I G f (g * h) u
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | add V₁ V₂ _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
  | smul c V₁ _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ih

/-- `extendedInputSubmodule I G f` packaged as a `G`-subrepresentation of
`Manifold.vectorFieldPushforwardRep I G M`. -/
noncomputable def extendedInputSubrep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    Subrepresentation (Manifold.vectorFieldPushforwardRep I G M) where
  toSubmodule := extendedInputSubmodule I G f
  apply_mem_toSubmodule g _ hV := apply_mem_extendedInputSubmodule I G f g hV

@[simp]
theorem extendedInputSubrep_toSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    (extendedInputSubrep I G f).toSubmodule = extendedInputSubmodule I G f := by rfl

/-- Induced `ℝ`-linear `G`-representation on `extendedInputSubmodule I G f`. -/
noncomputable def extendedInputRepresentation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    Representation ℝ G (extendedInputSubmodule I G f) :=
  (extendedInputSubrep I G f).toRepresentation

/-- Scoped `G`-action on `extendedInputSubmodule I G f` via pushforward automorphisms. -/
noncomputable scoped instance instDistribMulActionExtendedInputSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    {f : ControlSystem I M U} :
    DistribMulAction G (extendedInputSubmodule I G f) :=
  DistribMulAction.compHom (extendedInputSubmodule I G f) (extendedInputRepresentation I G f)

@[simp]
theorem coe_smul_extendedInputSubmodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) (û : extendedInputSubmodule I G f) :
    ((g • û : extendedInputSubmodule I G f) : SmoothVectorField I M) =
      Manifold.vectorFieldPushforwardRep I G M g û.1 :=
  ((Subrepresentation.toRepresentation_apply_coe (ρ' := extendedInputSubrep I G f)
    (g := g) (v := û) (w := extendedInputRepresentation I G f g û)).mp rfl).symm

theorem smul_extendedInputSubmodule_eq_representation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) (û : extendedInputSubmodule I G f) :
    g • û = extendedInputRepresentation I G f g û := by rfl

/-- Bundled generator `d_*φ_g f(·, u)` inside `extendedInputSubmodule I G f`. -/
noncomputable def extendedInputGen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) (u : U) : extendedInputSubmodule I G f :=
  ⟨Manifold.vectorFieldPushforwardRep I G M g (f u),
    pushforwardRep_mem_extendedInputSubmodule I G f g u⟩

@[simp]
theorem coe_extendedInputGen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g : G) (u : U) :
    (extendedInputGen I G f g u : SmoothVectorField I M) =
      Manifold.vectorFieldPushforwardRep I G M g (f u) := by rfl

@[simp]
theorem smul_extendedInputGen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (g h : G) (u : U) :
    g • extendedInputGen I G f h u = extendedInputGen I G f (g * h) u := by
  ext x
  rw [coe_smul_extendedInputSubmodule, coe_extendedInputGen, coe_extendedInputGen,
    ← mul_apply_eq_comp, ← map_mul]

/-- Associated extended control system `F : Û → SmoothVectorField I M` evaluating each extended
input `û ∈ extendedInputSubmodule I G f` as its underlying smooth vector field. -/
def extendedControlSystem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) : ControlSystem I M (extendedInputSubmodule I G f) :=
  fun û ↦ û.1

theorem extendedControlSystem_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    extendedControlSystem I G f = fun û ↦ û.1 := by rfl

@[simp]
theorem extendedControlSystem_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (û : extendedInputSubmodule I G f) :
    extendedControlSystem I G f û = û.1 := by rfl

/-- `extendedControlSystem I G f` is `ℝ`-linear in the extended control `û`. -/
theorem isLinearControlSystem_extendedControlSystem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    IsLinearControlSystem I (extendedControlSystem I G f) :=
  (isLinearControlSystem_iff I _).mpr ⟨(extendedInputSubmodule I G f).subtype, fun _ ↦ rfl⟩

/-- `extendedControlSystem I G f` is control-affine in the extended control `û`. -/
theorem isControlAffineSystem_extendedControlSystem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    IsControlAffineSystem I (extendedControlSystem I G f) :=
  (isLinearControlSystem_extendedControlSystem I G f).isControlAffineSystem

/-- Finite-sum pushforward identity: pushing forward `F(∑ α_j d_*φ_{g_j} f(·, u_j))` by `ḡ`
equals `F(∑ α_j d_*φ_{ḡ * g_j} f(·, u_j))`. -/
theorem pushforwardAutomorphism_extendedControlSystem_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U ι : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) (s : Finset ι) (α : ι → ℝ) (g : ι → G) (u : ι → U) (gBar : G) :
    extendedControlSystem I G f (∑ j ∈ s, α j • extendedInputGen I G f (g j) (u j)) =
      ∑ j ∈ s, α j • pushforwardAutomorphism I G M (g j) (f (u j)) ∧
    pushforwardAutomorphism I G M gBar
        (extendedControlSystem I G f (∑ j ∈ s, α j • extendedInputGen I G f (g j) (u j))) =
      extendedControlSystem I G f
        (∑ j ∈ s, α j • extendedInputGen I G f (gBar * g j) (u j)) := by
  constructor
  · simp [pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
  · simp only [extendedControlSystem_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      coe_extendedInputGen, map_sum, map_smul,
      pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_apply_eq_comp, ← map_mul]

/-- The extended control system `extendedControlSystem I G f` on `extendedInputSubmodule I G f` is
`G`-equivariant with respect to `(g • ·)` on `M` and the pushforward `G`-action on `Û`. -/
theorem theorem_equivariant_input_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G : Type*) {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (f : ControlSystem I M U) :
    IsEquivariantDynamics I G (extendedControlSystem I G f) := by
  rw [isEquivariantDynamics_iff_vectorFieldPushforwardRep]
  intro g û
  simp only [extendedControlSystem_apply, coe_smul_extendedInputSubmodule]

/-! #### Smooth Translation Lie Group Torsor `Multiplicative ℝ` on `ℝ` and Infinite-Dim `Û` -/

/-- Scoped translation action `g • x = Multiplicative.toAdd g + x` of `Multiplicative ℝ` on `ℝ`. -/
scoped instance instMulActionMultiplicativeReal : MulAction (Multiplicative ℝ) ℝ where
  smul g x := Multiplicative.toAdd g + x
  one_smul x := by change (0 : ℝ) + x = x; exact zero_add x
  mul_smul g h x := by
    change (Multiplicative.toAdd g + Multiplicative.toAdd h) + x =
      Multiplicative.toAdd g + (Multiplicative.toAdd h + x)
    exact add_assoc _ _ _

@[simp]
theorem multiplicativeReal_smul_def (g : Multiplicative ℝ) (x : ℝ) :
    g • x = Multiplicative.toAdd g + x := by rfl

/-- Joint smoothness of the translation action of `Multiplicative ℝ` on `ℝ`. -/
scoped instance instContMDiffSMulMultiplicativeReal :
    ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) ℝ where
  contMDiff_smul := contMDiff_add (I := 𝓘(ℝ, ℝ)) (n := ∞) (G := ℝ)

/-- Pointwise smoothness of scalar translations by `Multiplicative ℝ` on `ℝ`. -/
scoped instance instContMDiffConstSMulMultiplicativeReal :
    ContMDiffConstSMul 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) ℝ where
  contMDiff_const_smul g := ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, ℝ)) g

/-- `Multiplicative ℝ` acts smoothly, freely, and transitively as a Lie group torsor on `ℝ`. -/
theorem isLieGroupTorsor_multiplicative_real :
    IsLieGroupTorsor 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ := by
  rw [isLieGroupTorsor_iff]
  refine ⟨inferInstance, ?_, ?_, fun x ↦ ⟨{
    toFun := fun g ↦ Multiplicative.toAdd g + x, invFun := fun y ↦ Multiplicative.ofAdd (y - x)
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
    contMDiff_toFun := contMDiff_id.smul contMDiff_const
    contMDiff_invFun := by
      change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ ↦ y - x)
      exact contMDiff_id.sub contMDiff_const }, fun _ ↦ rfl⟩, inferInstance, inferInstance⟩
  · rw [isFreeAction_iff]; intro x g; rw [multiplicativeReal_smul_def, add_eq_right]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective h, fun h ↦ congrArg Multiplicative.toAdd h⟩
  · rw [isTransitiveAction_iff]; intro x y; exact ⟨Multiplicative.ofAdd (y - x), by simp⟩

/-- Under the translation action of `Multiplicative ℝ` on `ℝ`, the differential `mfderiv` of
`(g • ·)` identifies via `NormedSpace.fromTangentSpace` with the identity on `ℝ`. -/
theorem mfderiv_multiplicativeReal_smul (g : Multiplicative ℝ) (x : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (g • x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g • ·) x v) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x v := by
  rw [NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
    TauCeti.mvfderiv_eq_fderiv_apply]
  have hd : HasFDerivAt (fun z : ℝ ↦ Multiplicative.toAdd g + z)
      (ContinuousLinearMap.id ℝ ℝ) x := by
    simpa using (hasFDerivAt_id x).const_add (Multiplicative.toAdd g)
  rw [show (g • · : ℝ → ℝ) = fun z ↦ Multiplicative.toAdd g + z from rfl, hd.fderiv]
  rfl

/-- Pointwise evaluation of the `Multiplicative ℝ`-pushforward of a model-space smooth vector
field on `ℝ` yields the translated field `φ (-Multiplicative.toAdd g + x)`. -/
theorem pushforwardAutomorphism_multiplicativeReal_modelSpace
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (g : Multiplicative ℝ) (x : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ g
          (modelSpaceSmoothVectorField φ hφ) x) =
      φ (-Multiplicative.toAdd g + x) := by
  rw [pushforwardAutomorphism_apply_eq_mfderiv_inv]
  have h := mfderiv_multiplicativeReal_smul g (g⁻¹ • x)
    (modelSpaceSmoothVectorField φ hφ (g⁻¹ • x))
  rw [smul_inv_smul] at h
  rw [fromTangentSpace_modelSpaceSmoothVectorField, multiplicativeReal_smul_def, toAdd_inv] at h
  exact h

/-- Control-linear smooth system `f(x, u) = u * exp(exp x)` on `M = ℝ` with `1`-dimensional
input space `U = ℝ`. -/
noncomputable def doubleExpControlSystem : ControlSystem 𝓘(ℝ, ℝ) ℝ ℝ :=
  fun u ↦ modelSpaceSmoothVectorField (fun x : ℝ ↦ u * Real.exp (Real.exp x))
    (contDiff_const.mul (Real.contDiff_exp.comp Real.contDiff_exp))

/-- Even when `U = ℝ` is `1`-dimensional, `f` is linear (hence control-affine), and the Lie group
`G = Multiplicative ℝ` acts smoothly, freely, and transitively on `M = ℝ`, the extended input
subspace `extendedInputSubmodule` can be infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_extendedInputSubmodule_doubleExp :
    FiniteDimensional ℝ ℝ ∧
    IsLinearControlSystem 𝓘(ℝ, ℝ) doubleExpControlSystem ∧
    IsControlAffineSystem 𝓘(ℝ, ℝ) doubleExpControlSystem ∧
    IsLieGroupTorsor 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ ∧
    ¬ FiniteDimensional ℝ
      (extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) doubleExpControlSystem) := by
  have hlin : IsLinearControlSystem 𝓘(ℝ, ℝ) doubleExpControlSystem :=
    (isLinearControlSystem_iff _ _).mpr
      ⟨{ toFun := doubleExpControlSystem
         map_add' := fun u₁ u₂ ↦ by
           ext x; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
           simp [doubleExpControlSystem, add_mul]
         map_smul' := fun c u ↦ by
           ext x; apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
           simp [doubleExpControlSystem, mul_assoc] }, fun _ ↦ rfl⟩
  refine ⟨inferInstance, hlin, hlin.isControlAffineSystem, isLieGroupTorsor_multiplicative_real,
    fun hfin ↦ ?_⟩
  let fam : ℕ → extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) doubleExpControlSystem :=
    fun k ↦ extendedInputGen 𝓘(ℝ, ℝ) (Multiplicative ℝ) doubleExpControlSystem
      (Multiplicative.ofAdd (-Real.log ((k : ℝ) + 1))) 1
  have hli : LinearIndependent ℝ fam := by
    rw [linearIndependent_iff']; intro s c hsum k hk
    apply eq_zero_of_poly_sum_nat_add_two (d := fun n ↦ n + 1)
      (fun _ _ h ↦ Nat.succ.inj h) _ k hk
    intro m; set w : ℝ := (m : ℝ) + 2
    have hw1 : 1 < w := by dsimp [w]; linarith
    have hw0 : 0 < w := by positivity
    have hlogw : 0 < Real.log w := Real.log_pos hw1
    let x₀ : ℝ := Real.log (Real.log w)
    have hval := congrArg
      (fun û : extendedInputSubmodule 𝓘(ℝ, ℝ) (Multiplicative ℝ) doubleExpControlSystem ↦
        evalModelVectorField û.1 x₀) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, map_sum,
      map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
    have hterm : ∀ j : ℕ, evalModelVectorField (fam j).1 x₀ = w ^ (j + 1) := fun j ↦ by
      have hjpos : 0 < (j : ℝ) + 1 := by positivity
      have hfam : evalModelVectorField (fam j).1 x₀ = NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀
          (pushforwardAutomorphism 𝓘(ℝ, ℝ) (Multiplicative ℝ) ℝ
            (Multiplicative.ofAdd (-Real.log ((j : ℝ) + 1))) (doubleExpControlSystem 1) x₀) := by
        dsimp only [evalModelVectorField, LinearMap.coe_mk, AddHom.coe_mk, fam]
        rw [coe_extendedInputGen, pushforwardAutomorphism_apply_eq_vectorFieldPushforwardRep]
      rw [hfam, doubleExpControlSystem, pushforwardAutomorphism_multiplicativeReal_modelSpace]
      simp only [toAdd_ofAdd, neg_neg, one_mul, x₀]
      rw [Real.exp_add, Real.exp_log hjpos, Real.exp_log hlogw, mul_comm,
        ← Nat.cast_one, ← Nat.cast_add, mul_comm (Real.log w), Real.exp_nat_mul, Real.exp_log hw0]
    simpa [hterm] using hval
  exact Infinite.not_finite hli.finite_of_isNoetherian

end Papers.arxiv_2501_01136
