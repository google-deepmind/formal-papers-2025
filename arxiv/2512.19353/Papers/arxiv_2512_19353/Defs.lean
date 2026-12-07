module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyun Xu, Ming Xu, "Left invariant complex
   Finsler metrics on a complex Lie group", arXiv:2512.19353v2, https://arxiv.org/abs/2512.19353v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Complex.ChernConnection
public import PaperLib.Geometry.Finsler.Complex.Metric
public import PaperLib.Geometry.Lie.EquivariantTangent
public import PaperLib.Geometry.Manifold.HolomorphicCompleteLift
public import PaperLib.Geometry.Manifold.HolomorphicVectorField
public import PaperLib.Geometry.Manifold.RealCompleteLift
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.Geometry.Lie.Tangent.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Definitions and Canonical Invariant Frames for `arXiv:2512.19353`

Shared definitions and API lemmas for $(1,0)$-directional derivatives, left/right-invariant
complex vector fields, left-invariant complex Finsler metrics, invariant frames
`{U_i, V_i, u^i, v^i}`, adjoint transition matrices `adMat` / `adInvMat`, chart transition
matrices `leftFrameMat` / `leftFrameInvMat` / `rightFrameMat` / `rightFrameInvMat`, invariant
frame fiber Hessians `frameMetricTensor` / `frameInvMetricTensor`, and the canonical bi-invariant
spray on a complex Lie group, inside `namespace Papers.arxiv_2512_19353`.

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Set TauCeti Topology
  VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section DirectionalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private noncomputable def toRealTangentVec (V : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace (I.restrictScalars ℝ) x :=
  (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm (tangentSpaceCastModel I x (V x))

private noncomputable def toITangentVec (V : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace (I.restrictScalars ℝ) x :=
  (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
    (tangentSpaceCastModel I x (Complex.I • V x))

/-- The $(1,0)$-directional derivative $V(f)(x) = \frac{1}{2}(V^\circ f - i(JV^\circ)f)(x)$ of a
complex-valued function $f : M \to \mathbb{C}$ along a $(1,0)$-vector field $V$ on a complex
manifold $M$ with model `I`. -/
def holoDirDeriv (V : ∀ x : M, TangentSpace I x) (f : M → ℂ) (x : M) : ℂ :=
  (2 : ℂ)⁻¹ * (mvfderiv (I.restrictScalars ℝ) f x (toRealTangentVec V x) -
    Complex.I * mvfderiv (I.restrictScalars ℝ) f x (toITangentVec V x))

theorem holoDirDeriv_def (V : ∀ x : M, TangentSpace I x) (f : M → ℂ) (x : M) :
    holoDirDeriv V f x =
      (2 : ℂ)⁻¹ * (mvfderiv (I.restrictScalars ℝ) f x
          ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
            (tangentSpaceCastModel I x (V x))) -
        Complex.I * mvfderiv (I.restrictScalars ℝ) f x
          ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
            (tangentSpaceCastModel I x (Complex.I • V x)))) := by
  rfl

@[simp] theorem holoDirDeriv_apply (V : ∀ x : M, TangentSpace I x) (f : M → ℂ) (x : M) :
    holoDirDeriv V f x =
      (2 : ℂ)⁻¹ * (mvfderiv (I.restrictScalars ℝ) f x
          ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
            (tangentSpaceCastModel I x (V x))) -
        Complex.I * mvfderiv (I.restrictScalars ℝ) f x
          ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
            (tangentSpaceCastModel I x (Complex.I • V x)))) := by
  rfl

/-- For a vector field $V$ and real-valued function $g : M \to \mathbb{R}$,
`holoDirDeriv V (fun x ↦ (g x : ℂ))` splits cleanly into real derivatives along $V^\circ$ and
$J(V^\circ)$. -/
theorem holoDirDeriv_ofReal (V : ∀ x : M, TangentSpace I x) (g : M → ℝ) (x : M) :
    holoDirDeriv V (fun y ↦ (g y : ℂ)) x =
      (2 : ℂ)⁻¹ *
        (mvfderiv (I.restrictScalars ℝ) (fun y ↦ (g y : ℂ)) x
            ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
              (tangentSpaceCastModel I x (V x))) -
          Complex.I * mvfderiv (I.restrictScalars ℝ) (fun y ↦ (g y : ℂ)) x
            ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
              (tangentSpaceCastModel I x (Complex.I • V x)))) := by
  rfl

/-- On a holomorphic function $f : M \to \mathbb{C}$, `holoDirDeriv V f x` coincides with the
complex differential `mvfderiv I f x (V x)`. -/
theorem holoDirDeriv_eq_mvfderiv {V : ∀ x : M, TangentSpace I x} {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℂ, ℂ) f x) :
    holoDirDeriv V f x = mvfderiv I f x (V x) := by
  have hfC : DifferentiableAt ℂ (writtenInExtChartAt I 𝓘(ℂ, ℂ) x f) (extChartAt I x x) :=
    hf.differentiableWithinAt_writtenInExtChartAt.differentiableAt
      (by simp [ModelWithCorners.range_eq_univ])
  have hfR : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x := by
    rw [mdifferentiableAt_iff]
    refine ⟨hf.continuousAt, ?_⟩
    simpa [writtenInExtChartAt, ModelWithCorners.range_eq_univ] using
      (hfC.restrictScalars ℝ).differentiableWithinAt
  have hcast (v : TangentSpace I x) :
      mvfderiv (I.restrictScalars ℝ) f x
        ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm (tangentSpaceCastModel I x v)) =
        mvfderiv I f x v := by
    rw [DFunLike.congr_fun hfR.mvfderiv _, DFunLike.congr_fun hf.mvfderiv v]
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hwr : writtenInExtChartAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) x f =
        writtenInExtChartAt I 𝓘(ℂ, ℂ) x f := by
      ext u; simp [writtenInExtChartAt]
    rw [hwr, ModelWithCorners.extChartAt_restrictScalars, hfC.fderiv_restrictScalars ℝ]
    rfl
  rw [holoDirDeriv_apply, hcast (V x), hcast (Complex.I • V x), map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem holoDirDeriv_add (V : ∀ x : M, TangentSpace I x) {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) g x) :
    holoDirDeriv V (fun y ↦ f y + g y) x = holoDirDeriv V f x + holoDirDeriv V g x := by
  simp only [holoDirDeriv_apply]
  have hfg : mvfderiv (I.restrictScalars ℝ) (fun y ↦ f y + g y) x =
      mvfderiv (I.restrictScalars ℝ) f x + mvfderiv (I.restrictScalars ℝ) g x :=
    mvfderiv_add hf hg
  rw [hfg]
  simp only [add_apply]
  ring

theorem holoDirDeriv_sub (V : ∀ x : M, TangentSpace I x) {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) g x) :
    holoDirDeriv V (fun y ↦ f y - g y) x = holoDirDeriv V f x - holoDirDeriv V g x := by
  simp only [holoDirDeriv_apply]
  have hfg : mvfderiv (I.restrictScalars ℝ) (fun y ↦ f y - g y) x =
      mvfderiv (I.restrictScalars ℝ) f x - mvfderiv (I.restrictScalars ℝ) g x :=
    mvfderiv_sub hf hg
  rw [hfg]
  simp only [sub_apply]
  ring

theorem holoDirDeriv_neg (V : ∀ x : M, TangentSpace I x) (f : M → ℂ) (x : M) :
    holoDirDeriv V (fun y ↦ -f y) x = -holoDirDeriv V f x := by
  simp only [holoDirDeriv_apply]
  have hfn : (fun y ↦ -f y) = -f := rfl
  rw [hfn, mvfderiv_neg]
  simp only [neg_apply]
  ring

theorem holoDirDeriv_const (V : ∀ x : M, TangentSpace I x) (c : ℂ) (x : M) :
    holoDirDeriv V (fun _ ↦ c) x = 0 := by
  simp [holoDirDeriv_apply, mvfderiv_const]

theorem holoDirDeriv_mul (V : ∀ x : M, TangentSpace I x) {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) g x) :
    holoDirDeriv V (fun y ↦ f y * g y) x =
      f x * holoDirDeriv V g x + holoDirDeriv V f x * g x := by
  simp only [holoDirDeriv_apply]
  have h1 : HasMFDerivAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) (f * g) x
      (f x • mvfderiv (I.restrictScalars ℝ) g x + g x • mvfderiv (I.restrictScalars ℝ) f x) :=
    hf.hasMFDerivAt.mul hg.hasMFDerivAt
  have hfg : mvfderiv (I.restrictScalars ℝ) (fun y ↦ f y * g y) x =
      f x • mvfderiv (I.restrictScalars ℝ) g x + g x • mvfderiv (I.restrictScalars ℝ) f x :=
    h1.mfderiv
  rw [hfg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem holoDirDeriv_const_smul (V : ∀ x : M, TangentSpace I x) (c : ℂ) {f : M → ℂ} {x : M}
    (hf : MDifferentiableAt (I.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x) :
    holoDirDeriv V (fun y ↦ c * f y) x = c * holoDirDeriv V f x := by
  rw [holoDirDeriv_mul V mdifferentiableAt_const hf, holoDirDeriv_const, zero_mul, add_zero]

theorem holoDirDeriv_congr {V : ∀ x : M, TangentSpace I x} {f₁ f₂ : M → ℂ} {x : M}
    (h : f₁ =ᶠ[𝓝 x] f₂) :
    holoDirDeriv V f₁ x = holoDirDeriv V f₂ x := by
  simp only [holoDirDeriv_apply, h.mvfderiv_eq]

theorem holoDirDeriv_smul_vec (c : ℂ) (V : ∀ x : M, TangentSpace I x) (f : M → ℂ) (x : M) :
    holoDirDeriv (fun y ↦ c • V y) f x = c * holoDirDeriv V f x := by
  rcases c with ⟨a, b⟩
  let L := mvfderiv (I.restrictScalars ℝ) f x
  let vR : TangentSpace (I.restrictScalars ℝ) x :=
    (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm (tangentSpaceCastModel I x (V x))
  let ivR : TangentSpace (I.restrictScalars ℝ) x :=
    (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
      (tangentSpaceCastModel I x (Complex.I • V x))
  have hc1 : (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
      (tangentSpaceCastModel I x (({ re := a, im := b } : ℂ) • V x)) =
      a • vR + b • ivR := by
    apply (tangentSpaceCastModel (I.restrictScalars ℝ) x).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, vR, ivR]
    change ((⟨a, b⟩ : ℂ) • (tangentSpaceCastModel I x (V x))) =
      (a : ℂ) • (tangentSpaceCastModel I x (V x)) +
        (b : ℂ) • (Complex.I • tangentSpaceCastModel I x (V x))
    rw [← smul_assoc, smul_eq_mul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  have hc2 : (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
      (tangentSpaceCastModel I x (Complex.I • ({ re := a, im := b } : ℂ) • V x)) =
      (-b) • vR + a • ivR := by
    apply (tangentSpaceCastModel (I.restrictScalars ℝ) x).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_add, map_smul, vR, ivR]
    change (Complex.I • (⟨a, b⟩ : ℂ) • (tangentSpaceCastModel I x (V x))) =
      ((-b : ℝ) : ℂ) • (tangentSpaceCastModel I x (V x)) +
        (a : ℂ) • (Complex.I • tangentSpaceCastModel I x (V x))
    rw [← smul_assoc, ← smul_assoc, smul_eq_mul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  simp only [holoDirDeriv_apply]
  change (2 : ℂ)⁻¹ * (L ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
      (tangentSpaceCastModel I x (({ re := a, im := b } : ℂ) • V x))) -
    Complex.I * L ((tangentSpaceCastModel (I.restrictScalars ℝ) x).symm
      (tangentSpaceCastModel I x (Complex.I • ({ re := a, im := b } : ℂ) • V x)))) =
    ⟨a, b⟩ * ((2 : ℂ)⁻¹ * (L vR - Complex.I * L ivR))
  rw [hc1, hc2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul]
  have hcab : (⟨a, b⟩ : ℂ) = (a : ℂ) + Complex.I * (b : ℂ) := Complex.ext (by simp) (by simp)
  rw [hcab]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end DirectionalDerivative

section LieGroupDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G]

/-- A complex $(1,0)$-vector field $V$ on a complex Lie group $G$ is **left invariant** if its
real counterpart $V^\circ$ is preserved by the differential of every left translation $L_g$. -/
def IsLeftInvariantVectorField [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) : Prop :=
  ∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (Manifold.realVectorField V) =
    Manifold.realVectorField V

theorem isLeftInvariantVectorField_def [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) :
    IsLeftInvariantVectorField V =
      (∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (Manifold.realVectorField V) =
        Manifold.realVectorField V) := by
  rfl

@[simp] theorem isLeftInvariantVectorField_iff [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) :
    IsLeftInvariantVectorField V ↔
      ∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) (Manifold.realVectorField V) =
        Manifold.realVectorField V :=
  Iff.rfl

/-- A complex $(1,0)$-vector field $V$ on a complex Lie group $G$ is **right invariant** if its
real counterpart $V^\circ$ is preserved by the differential of every right translation $R_g$. -/
def IsRightInvariantVectorField [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) : Prop :=
  ∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) (Manifold.realVectorField V) =
    Manifold.realVectorField V

theorem isRightInvariantVectorField_def [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) :
    IsRightInvariantVectorField V =
      (∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) (Manifold.realVectorField V) =
        Manifold.realVectorField V) := by
  rfl

@[simp] theorem isRightInvariantVectorField_iff [Mul G] (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) :
    IsRightInvariantVectorField V ↔
      ∀ g : G, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) (Manifold.realVectorField V) =
        Manifold.realVectorField V :=
  Iff.rfl

/-- A complex Finsler metric $F : T^{1,0}G \to [0,\infty)$ is **left invariant** if it satisfies
`ComplexFinsler.IsComplexFinslerMetric F` and is preserved by `tangentMap` of every left
translation $(L_g)_*$. -/
def IsLeftInvariantComplexFinsler [Mul G] [IsManifold 𝓘(ℂ, E) ∞ G]
    (F : TangentBundle 𝓘(ℂ, E) G → ℝ) : Prop :=
  ComplexFinsler.IsComplexFinslerMetric F ∧
    ∀ (g : G) (p : TangentBundle 𝓘(ℂ, E) G), F (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) p) = F p

theorem isLeftInvariantComplexFinsler_def [Mul G] [IsManifold 𝓘(ℂ, E) ∞ G]
    (F : TangentBundle 𝓘(ℂ, E) G → ℝ) :
    IsLeftInvariantComplexFinsler F =
      (ComplexFinsler.IsComplexFinslerMetric F ∧
        ∀ (g : G) (p : TangentBundle 𝓘(ℂ, E) G),
          F (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) p) = F p) := by
  rfl

@[simp] theorem isLeftInvariantComplexFinsler_iff [Mul G] [IsManifold 𝓘(ℂ, E) ∞ G]
    (F : TangentBundle 𝓘(ℂ, E) G → ℝ) :
    IsLeftInvariantComplexFinsler F ↔
      ComplexFinsler.IsComplexFinslerMetric F ∧
        ∀ (g : G) (p : TangentBundle 𝓘(ℂ, E) G),
          F (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) p) = F p :=
  Iff.rfl

/-- The left-invariant function on $T^{1,0}G$ induced by a complex Minkowski norm
$F_0 : \mathfrak{g} \to \mathbb{R}$ via left trivialization. -/
def leftInvariantComplexFinsler [Group G] (F₀ : GroupLieAlgebra 𝓘(ℂ, E) G → ℝ)
    (p : TangentBundle 𝓘(ℂ, E) G) : ℝ :=
  F₀ (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2

theorem leftInvariantComplexFinsler_def [Group G] (F₀ : GroupLieAlgebra 𝓘(ℂ, E) G → ℝ) :
    leftInvariantComplexFinsler F₀ =
      fun p ↦ F₀ (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2 := by
  rfl

@[simp] theorem leftInvariantComplexFinsler_apply [Group G] (F₀ : GroupLieAlgebra 𝓘(ℂ, E) G → ℝ)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    leftInvariantComplexFinsler F₀ p =
      F₀ (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2 := by
  rfl

theorem leftInvariantComplexFinsler_one [Group G] [ContMDiffMul 𝓘(ℂ, E) 1 G]
    (F₀ : GroupLieAlgebra 𝓘(ℂ, E) G → ℝ) (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    leftInvariantComplexFinsler F₀ ⟨1, v⟩ = F₀ v := by
  rw [leftInvariantComplexFinsler_apply, TauCeti.leftTrivializationInvMap_one]

theorem leftInvariantComplexFinsler_tangentMap_mul_left [Group G] [ContMDiffMul 𝓘(ℂ, E) 1 G]
    (F₀ : GroupLieAlgebra 𝓘(ℂ, E) G → ℝ) (g : G) (p : TangentBundle 𝓘(ℂ, E) G) :
    leftInvariantComplexFinsler F₀ (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) p) =
      leftInvariantComplexFinsler F₀ p := by
  simp [leftInvariantComplexFinsler_apply, TauCeti.leftTrivializationInvMap_tangentMap_mul_left]

/-- Identification $\cdot^\circ : T_p(T^{1,0}G) \to T_{\Phi(p)}(TG)$ between holomorphic tangent
vectors on $T^{1,0}G$ and real tangent vectors on $TG$. -/
def tangentBundleComplexToReal [IsManifold 𝓘(ℂ, E) ∞ G] (p : TangentBundle 𝓘(ℂ, E) G)
    (v : TangentSpace 𝓘(ℂ, E).tangent p) :
    TangentSpace 𝓘(ℝ, E).tangent (TangentBundle.restrictScalarsHomeomorph ℝ G p) :=
  (tangentSpaceCastModel 𝓘(ℝ, E).tangent
    (TangentBundle.restrictScalarsHomeomorph ℝ G p)).symm
    (tangentSpaceCastModel 𝓘(ℂ, E).tangent p v)

theorem tangentBundleComplexToReal_def [IsManifold 𝓘(ℂ, E) ∞ G] (p : TangentBundle 𝓘(ℂ, E) G)
    (v : TangentSpace 𝓘(ℂ, E).tangent p) :
    tangentBundleComplexToReal p v =
      (tangentSpaceCastModel 𝓘(ℝ, E).tangent
        (TangentBundle.restrictScalarsHomeomorph ℝ G p)).symm
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent p v) := by
  rfl

@[simp] theorem tangentBundleComplexToReal_coe [IsManifold 𝓘(ℂ, E) ∞ G]
    (p : TangentBundle 𝓘(ℂ, E) G) (v : TangentSpace 𝓘(ℂ, E).tangent p) :
    (tangentBundleComplexToReal p v : E × E) = (v : E × E) := by
  rfl

end LieGroupDefs

section CanonicalSpray

/-- The **canonical bi-invariant spray** $\mathbf{G}_0$ on a real Lie group $G$ (Xu 2022,
Theorem A): at $(g, w) \in TG$, it evaluates the real complete lift $\widetilde{U_\xi}$ of the
left-invariant vector field $U_\xi$ matching $w$ at $g$, where $\xi = (L_{g^{-1}})_* w$. -/
def canonicalBiInvariantSpray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (p : TangentBundle 𝓘(ℝ, E) G) : TangentSpace 𝓘(ℝ, E).tangent p :=
  Manifold.completeLiftReal
    (mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
      (TauCeti.leftTrivializationInvMap 𝓘(ℝ, E) G p).2) p

theorem canonicalBiInvariantSpray_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (p : TangentBundle 𝓘(ℝ, E) G) :
    canonicalBiInvariantSpray p =
      Manifold.completeLiftReal
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
          (TauCeti.leftTrivializationInvMap 𝓘(ℝ, E) G p).2) p := by
  rfl

@[simp] theorem canonicalBiInvariantSpray_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (p : TangentBundle 𝓘(ℝ, E) G) :
    canonicalBiInvariantSpray p =
      Manifold.completeLiftReal
        (mulInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
          (TauCeti.leftTrivializationInvMap 𝓘(ℝ, E) G p).2) p := by
  rfl

end CanonicalSpray

section InvariantFrameDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

/-- Left-invariant holomorphic frame vector field $U_i$ induced by basis vector $e_i$. -/
def leftFrameVec (i : Fin n) : ∀ g : G, TangentSpace 𝓘(ℂ, E) g :=
  mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i)

theorem leftFrameVec_def (i : Fin n) :
    leftFrameVec b i = mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i) := by
  rfl

@[simp] theorem leftFrameVec_apply (i : Fin n) (g : G) :
    leftFrameVec b i g = mulInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i) g := by
  rfl

/-- Right-invariant holomorphic frame vector field $V_i$ induced by basis vector $e_i$. -/
def rightFrameVec (i : Fin n) : ∀ g : G, TangentSpace 𝓘(ℂ, E) g :=
  mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i)

theorem rightFrameVec_def (i : Fin n) :
    rightFrameVec b i = mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i) := by
  rfl

@[simp] theorem rightFrameVec_apply (i : Fin n) (g : G) :
    rightFrameVec b i g = mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) (b i) g := by
  rfl

/-- Lie algebra structure constants $c^k_{ij}$ defined by $[e_i, e_j] = \sum_k c^k_{ij} e_k$. -/
def bracketCoeff [Bracket (GroupLieAlgebra 𝓘(ℂ, E) G) (GroupLieAlgebra 𝓘(ℂ, E) G)]
    (i j k : Fin n) : ℂ :=
  b.repr ⁅b i, b j⁆ k

theorem bracketCoeff_def [Bracket (GroupLieAlgebra 𝓘(ℂ, E) G) (GroupLieAlgebra 𝓘(ℂ, E) G)]
    (i j k : Fin n) :
    bracketCoeff b i j k = b.repr ⁅b i, b j⁆ k := by
  rfl

theorem bracketCoeff_apply [Bracket (GroupLieAlgebra 𝓘(ℂ, E) G) (GroupLieAlgebra 𝓘(ℂ, E) G)]
    (i j k : Fin n) :
    bracketCoeff b i j k = b.repr ⁅b i, b j⁆ k := by
  rfl

theorem bracketCoeff_antisymm [LieGroup 𝓘(ℂ, E) ∞ G] (i j k : Fin n) :
    bracketCoeff b j i k = -bracketCoeff b i j k := by
  have _ : CompleteSpace E :=
    let _ : FiniteDimensional ℂ E :=
      (b.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).toLinearEquiv).finiteDimensional_of_finite
    FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rw [bracketCoeff_apply, bracketCoeff_apply, ← lie_skew (b j) (b i), map_neg, Finsupp.neg_apply]

@[simp] theorem bracketCoeff_self [LieGroup 𝓘(ℂ, E) ∞ G] (i k : Fin n) :
    bracketCoeff b i i k = 0 := by
  have _ : CompleteSpace E :=
    let _ : FiniteDimensional ℂ E :=
      (b.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).toLinearEquiv).finiteDimensional_of_finite
    FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  simp [bracketCoeff_apply]

theorem sum_bracketCoeff_smul [Bracket (GroupLieAlgebra 𝓘(ℂ, E) G) (GroupLieAlgebra 𝓘(ℂ, E) G)]
    (i j : Fin n) :
    ∑ k : Fin n, bracketCoeff b i j k • b k = ⁅b i, b j⁆ :=
  b.sum_repr ⁅b i, b j⁆

/-- Global left-invariant fiber coordinate $u^i$ on $T^{1,0}G$. -/
def leftFrameCoord (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) : ℂ :=
  b.repr ((TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2) i

theorem leftFrameCoord_def (i : Fin n) :
    leftFrameCoord b i =
      fun p ↦ b.repr ((TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2) i := by
  rfl

@[simp] theorem leftFrameCoord_apply (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    leftFrameCoord b i p = b.repr ((TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2) i := by
  rfl

/-- Global right-invariant fiber coordinate $v^i$ on $T^{1,0}G$. -/
def rightFrameCoord (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) : ℂ :=
  b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 p.2) i

theorem rightFrameCoord_def (i : Fin n) :
    rightFrameCoord b i =
      fun p ↦ b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 p.2) i := by
  rfl

@[simp] theorem rightFrameCoord_apply (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    rightFrameCoord b i p =
      b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 p.2) i := by
  rfl

/-- Left-invariant vertical frame vector field $\partial_{u^i} = U_i^{\mathrm{vert}}$. -/
def leftFrameVert [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  Manifold.verticalLiftComplex (leftFrameVec b i) p

theorem leftFrameVert_def [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n) :
    leftFrameVert b i = Manifold.verticalLiftComplex (leftFrameVec b i) := by
  rfl

@[simp] theorem leftFrameVert_apply [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    leftFrameVert b i p = Manifold.verticalLiftComplex (leftFrameVec b i) p := by
  rfl

/-- Right-invariant vertical frame vector field $\partial_{v^i} = V_i^{\mathrm{vert}}$. -/
def rightFrameVert [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  Manifold.verticalLiftComplex (rightFrameVec b i) p

theorem rightFrameVert_def [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n) :
    rightFrameVert b i = Manifold.verticalLiftComplex (rightFrameVec b i) := by
  rfl

@[simp] theorem rightFrameVert_apply [IsManifold 𝓘(ℂ, E) ∞ G] (i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    rightFrameVert b i p = Manifold.verticalLiftComplex (rightFrameVec b i) p := by
  rfl

section AdjointAndSprays

variable [LieGroup 𝓘(ℂ, E) ∞ G]

/-- Adjoint matrix $\phi^i_j(g)$ defined by $\mathrm{Ad}(g) e_j = \sum_i \phi^i_j(g) e_i$. -/
def adMat (g : G) (i j : Fin n) : ℂ :=
  b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j)) i

theorem adMat_def (g : G) :
    adMat b g =
      fun i j ↦ b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j)) i := by
  rfl

@[simp] theorem adMat_apply (g : G) (i j : Fin n) :
    adMat b g i j =
      b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g (b j)) i := by
  rfl

/-- Inverse adjoint matrix $\psi^i_j(g) = \phi^i_j(g^{-1})$ defined by
$\mathrm{Ad}(g^{-1}) e_j = \sum_i \psi^i_j(g) e_i$. -/
def adInvMat (g : G) (i j : Fin n) : ℂ :=
  b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g⁻¹ (b j)) i

theorem adInvMat_def (g : G) :
    adInvMat b g =
      fun i j ↦ b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g⁻¹ (b j)) i := by
  rfl

@[simp] theorem adInvMat_apply (g : G) (i j : Fin n) :
    adInvMat b g i j =
      b.repr (TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) g⁻¹ (b j)) i := by
  rfl

theorem adInvMat_eq_adMat_inv (g : G) (i j : Fin n) :
    adInvMat b g i j = adMat b g⁻¹ i j := by
  rfl

/-- Global holomorphic spray $\sum_i u^i \widetilde{U}_i$ in the left-invariant frame. -/
def complexSprayLeft (p : TangentBundle 𝓘(ℂ, E) G) : TangentSpace 𝓘(ℂ, E).tangent p :=
  ∑ i : Fin n, leftFrameCoord b i p • Manifold.completeLift (leftFrameVec b i) p

theorem complexSprayLeft_def :
    complexSprayLeft b =
      fun p ↦ ∑ i : Fin n, leftFrameCoord b i p • Manifold.completeLift (leftFrameVec b i) p := by
  rfl

@[simp] theorem complexSprayLeft_apply (p : TangentBundle 𝓘(ℂ, E) G) :
    complexSprayLeft b p =
      ∑ i : Fin n, leftFrameCoord b i p • Manifold.completeLift (leftFrameVec b i) p := by
  rfl

/-- Global holomorphic spray $\sum_i v^i \widetilde{V}_i$ in the right-invariant frame. -/
def complexSprayRight (p : TangentBundle 𝓘(ℂ, E) G) : TangentSpace 𝓘(ℂ, E).tangent p :=
  ∑ i : Fin n, rightFrameCoord b i p • Manifold.completeLift (rightFrameVec b i) p

theorem complexSprayRight_def :
    complexSprayRight b =
      fun p ↦ ∑ i : Fin n, rightFrameCoord b i p • Manifold.completeLift (rightFrameVec b i) p := by
  rfl

@[simp] theorem complexSprayRight_apply (p : TangentBundle 𝓘(ℂ, E) G) :
    complexSprayRight b p =
      ∑ i : Fin n, rightFrameCoord b i p • Manifold.completeLift (rightFrameVec b i) p := by
  rfl

end AdjointAndSprays

section ChartMatrices

variable (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)

/-- Left-frame coordinate matrix $A^i_j(z)$ in chart `e` and model basis `be`:
$U_j = \sum_i A^i_j \partial_{z^i}$. -/
def leftFrameMat (z : E) (i j : Fin n) : ℂ :=
  be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (leftFrameVec b j) z) i

theorem leftFrameMat_def (z : E) :
    leftFrameMat b e be z =
      fun i j ↦ be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (leftFrameVec b j) z) i := by
  rfl

@[simp] theorem leftFrameMat_apply (z : E) (i j : Fin n) :
    leftFrameMat b e be z i j =
      be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (leftFrameVec b j) z) i := by
  rfl

/-- Inverse left-frame coordinate matrix $B^i_j(z)$ in chart `e` and model basis `be`:
$\partial_{z^j} = \sum_i B^i_j U_i$. -/
def leftFrameInvMat (z : E) (i j : Fin n) : ℂ :=
  b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z)
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i

theorem leftFrameInvMat_def (z : E) :
    leftFrameInvMat b e be z =
      fun i j ↦ b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i := by
  rfl

@[simp] theorem leftFrameInvMat_apply (z : E) (i j : Fin n) :
    leftFrameInvMat b e be z i j =
      b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i := by
  rfl

/-- Right-frame coordinate matrix $C^i_j(z)$ in chart `e` and model basis `be`:
$V_j = \sum_i C^i_j \partial_{z^i}$. -/
def rightFrameMat (z : E) (i j : Fin n) : ℂ :=
  be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (rightFrameVec b j) z) i

theorem rightFrameMat_def (z : E) :
    rightFrameMat b e be z =
      fun i j ↦ be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (rightFrameVec b j) z) i := by
  rfl

@[simp] theorem rightFrameMat_apply (z : E) (i j : Fin n) :
    rightFrameMat b e be z i j =
      be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (rightFrameVec b j) z) i := by
  rfl

/-- Inverse right-frame coordinate matrix $D^i_j(z)$ in chart `e` and model basis `be`:
$\partial_{z^j} = \sum_i D^i_j V_i$. -/
def rightFrameInvMat (z : E) (i j : Fin n) : ℂ :=
  b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z)
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i

theorem rightFrameInvMat_def (z : E) :
    rightFrameInvMat b e be z =
      fun i j ↦ b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i := by
  rfl

@[simp] theorem rightFrameInvMat_apply (z : E) (i j : Fin n) :
    rightFrameInvMat b e be z i j =
      b.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i := by
  rfl

end ChartMatrices

end InvariantFrameDefs

section FrameMetricTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  (F : TangentBundle 𝓘(ℂ, E) G → ℝ)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

/-- Squared norm $\mathrm{G}(g, u) = F(g, \sum_i u^i U_i(g))^2$ in left-invariant frame
coordinates. -/
def frameSqNorm (g : G) (u : Fin n → ℂ) : ℂ :=
  ((F (TauCeti.leftTrivializationMap 𝓘(ℂ, E) G (g, ∑ i : Fin n, u i • b i))) ^ 2 : ℝ)

theorem frameSqNorm_def (g : G) (u : Fin n → ℂ) :
    frameSqNorm F b g u =
      ((F (TauCeti.leftTrivializationMap 𝓘(ℂ, E) G (g, ∑ i : Fin n, u i • b i))) ^ 2 : ℝ) := by
  rfl

@[simp] theorem frameSqNorm_apply (g : G) (u : Fin n → ℂ) :
    frameSqNorm F b g u =
      ((F (TauCeti.leftTrivializationMap 𝓘(ℂ, E) G (g, ∑ i : Fin n, u i • b i))) ^ 2 : ℝ) := by
  rfl

/-- Complex Hessian $\mathcal{G}_{i\overline{j}}(g, u) = \partial_{u^i} \partial_{\overline{u}^j}
\mathrm{G}(g, u)$ in the left-invariant frame. -/
def frameMetricTensor (g : G) (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
    (ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) j (fun _ u' ↦ frameSqNorm F b g u')) 0 u

theorem frameMetricTensor_def (g : G) (u : Fin n → ℂ) :
    frameMetricTensor F b g u =
      Matrix.of fun i j ↦ ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
        (ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) j
          (fun _ u' ↦ frameSqNorm F b g u')) 0 u := by
  rfl

@[simp] theorem frameMetricTensor_apply (g : G) (u : Fin n → ℂ) (i j : Fin n) :
    frameMetricTensor F b g u i j =
      ComplexFinsler.partialW (Pi.basisFun ℂ (Fin n)) i
        (ComplexFinsler.partialWBar (Pi.basisFun ℂ (Fin n)) j
          (fun _ u' ↦ frameSqNorm F b g u')) 0 u := by
  rfl

/-- Inverse metric tensor $\mathcal{G}^{\overline{i}j}(g, u) =
(\mathcal{G}_{i\overline{j}}(g, u))^{-1}$ in the left-invariant frame. -/
def frameInvMetricTensor (g : G) (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (frameMetricTensor F b g u)⁻¹

theorem frameInvMetricTensor_def (g : G) (u : Fin n → ℂ) :
    frameInvMetricTensor F b g u = (frameMetricTensor F b g u)⁻¹ := by
  rfl

@[simp] theorem frameInvMetricTensor_apply (g : G) (u : Fin n → ℂ) (i j : Fin n) :
    frameInvMetricTensor F b g u i j = (frameMetricTensor F b g u)⁻¹ i j := by
  rfl

end FrameMetricTensor

end Papers.arxiv_2512_19353

end
