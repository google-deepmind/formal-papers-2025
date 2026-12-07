module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Family
public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

import PaperLib.Geometry.Manifold.Bivector
import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Multivector Fields, Nambu–Poisson Brackets, and Generalized Poisson Structures

Core definitions for C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable
Poisson Geometry* (`arXiv:2510.08307v1`, Section 2):

1. **Smooth multivector fields (`SmoothMultivector`)**: smooth sections of the `m`-th exterior
   power `⋀[ℝ]^m (TangentSpace I x)` paired against exact differentials `df₁, …, dfₘ` via
   `exteriorPower.pairingDual`, equipped with `C^∞(M, ℝ)`-module structure, exterior wedge product
   `SmoothMultivector.wedge`, and pure multi-vector wedges `SmoothMultivector.wedgeVectorFields`.
2. **Induced `m`-ary brackets, Nambu–Poisson and generalized `m`-Poisson structures**:
   `SmoothMultivector.bracket` (`{f₁, …, fₘ} = 𝒩(df₁, …, dfₘ)`), skew-symmetry, multilinearity,
   Leibniz rule, `SmoothMultivector.IsNambuPoisson` (Takhtajan fundamental identity),
   `SmoothMultivector.IsGeneralizedPoisson` (generalized Jacobi identity of order `m`), and
   equivalence with `LinearMap.IsPoissonBracket` in degree `m = 2`.
3. **Decomposability, interior contraction, and Lie derivative**:
   `SmoothMultivector.IsPointwiseDecomposableAt`, `SmoothMultivector.IsDecomposable`, pointwise
   covector contraction `interiorCovector`, and multivector Lie derivative
   `SmoothMultivector.lieDeriv`.
4. **Hamiltonian and quasi-generalized Hamiltonian vector fields**:
   `SmoothMultivector.hamiltonianVectorFieldOf`, `IsConstantOfMotion`,
   `SmoothMultivector.IsGeneralizedHamiltonian`, and
   `SmoothMultivector.IsQuasiGeneralizedHamiltonian`.

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.wedge`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.wedgeVectorFields`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.ofVectorField`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.bracket`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.IsNambuPoisson`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.IsGeneralizedPoisson`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.isGeneralizedPoisson_two_iff`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.IsPointwiseDecomposableAt`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.IsDecomposable`,
  `Papers.«arxiv-2510.08307».interiorCovector`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.lieDeriv`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.hamiltonianVectorFieldOf`,
  `Papers.«arxiv-2510.08307».IsConstantOfMotion`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.IsGeneralizedHamiltonian`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.IsQuasiGeneralizedHamiltonian`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2):
  - `main.tex:97-123`: Poisson bracket axioms and Hamiltonian dynamics.
  - `main.tex:125-171` (Fundamental Identity, `main.tex:163`): Nambu–Poisson structure,
    `m`-ary bracket, skew-symmetry, multilinearity, and Leibniz rule.
  - `main.tex:173-181` (generalized Jacobi identity, `main.tex:178`): generalized `m`-Poisson
    structure of order `m`.
  - `main.tex:238-244`: decomposable and non-decomposable multivector fields.
  - `main.tex:277-327`: Hamiltonian vector field `X_{f₁,…,f_{m-1}}`, constants of motion,
    generalized Hamiltonian and quasi-generalized Hamiltonian vector fields.
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

/-! ### Pointwise exterior pairing and interior contraction -/

section PointwiseExterior

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Pointwise evaluation of an `m`-multivector `θ ∈ ⋀[R]^m V` on an `m`-tuple of covectors
`α : Fin m → Dual R V` via `exteriorPower.pairingDual`. -/
@[expose]
def multivectorEval (m : ℕ) (θ : ⋀[R]^m V) (α : Fin m → Dual R V) : R :=
  exteriorPower.pairingDual R V m (exteriorPower.ιMulti R m α) θ

/-- Definitional unfolding of `multivectorEval`. -/
theorem multivectorEval_def (m : ℕ) (θ : ⋀[R]^m V) (α : Fin m → Dual R V) :
    multivectorEval m θ α =
      exteriorPower.pairingDual R V m (exteriorPower.ιMulti R m α) θ := by rfl

@[simp, grind =]
theorem multivectorEval_zero (m : ℕ) (α : Fin m → Dual R V) :
    multivectorEval m (0 : ⋀[R]^m V) α = 0 := by
  simp [multivectorEval]

@[simp, grind =]
theorem multivectorEval_add (m : ℕ) (θ₁ θ₂ : ⋀[R]^m V) (α : Fin m → Dual R V) :
    multivectorEval m (θ₁ + θ₂) α = multivectorEval m θ₁ α + multivectorEval m θ₂ α := by
  simp [multivectorEval]

@[simp, grind =]
theorem multivectorEval_neg (m : ℕ) (θ : ⋀[R]^m V) (α : Fin m → Dual R V) :
    multivectorEval m (-θ) α = -multivectorEval m θ α := by
  simp [multivectorEval]

@[simp, grind =]
theorem multivectorEval_sub (m : ℕ) (θ₁ θ₂ : ⋀[R]^m V) (α : Fin m → Dual R V) :
    multivectorEval m (θ₁ - θ₂) α = multivectorEval m θ₁ α - multivectorEval m θ₂ α := by
  simp [multivectorEval]

@[simp, grind =]
theorem multivectorEval_smul (m : ℕ) (r : R) (θ : ⋀[R]^m V) (α : Fin m → Dual R V) :
    multivectorEval m (r • θ) α = r * multivectorEval m θ α := by
  simp [multivectorEval, smul_eq_mul]

/-- Evaluating a pure wedge `v₀ ∧ ⋯ ∧ v_{m-1}` on covectors `α₀, …, α_{m-1}` gives the
determinant `det (α_i (v_j))`. -/
@[simp, grind =]
theorem multivectorEval_ιMulti (m : ℕ) (v : Fin m → V) (α : Fin m → Dual R V) :
    multivectorEval m (exteriorPower.ιMulti R m v) α =
      (Matrix.of fun i j ↦ α i (v j)).det := by
  rw [multivectorEval, exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

/-- Skew-symmetry of `multivectorEval` under permutation of covectors. -/
theorem multivectorEval_comp_perm (m : ℕ) (θ : ⋀[R]^m V) (α : Fin m → Dual R V)
    (σ : Equiv.Perm (Fin m)) :
    multivectorEval m θ (α ∘ σ) = (Equiv.Perm.sign σ : R) * multivectorEval m θ α := by
  simp only [multivectorEval, (exteriorPower.ιMulti R m).map_perm, map_zsmul,
    LinearMap.smul_apply, Units.smul_def, zsmul_eq_mul]

/-- Pointwise interior contraction `i(α) θ ∈ ⋀[R]^r V` of an `(r + 1)`-multivector
`θ ∈ ⋀[R]^(r + 1) V` by a covector `α ∈ Dual R V`, induced by Clifford left contraction with
zero quadratic form (`TauCeti.ExteriorAlgebra.contractLeft_ιMulti`). -/
def interiorCovector {r : ℕ} (α : Dual R V) (θ : ⋀[R]^(r + 1) V) : ⋀[R]^r V :=
  ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) α (θ : ExteriorAlgebra R V), by
    have hθ : θ ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (r + 1))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hθ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [exteriorPower.ιMulti_apply_coe, TauCeti.ExteriorAlgebra.contractLeft_ιMulti]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (exteriorPower.ιMulti R r (i.removeNth v)).2
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Submodule.coe_add, map_add]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [SetLike.val_smul, map_smul]
      exact Submodule.smul_mem _ c hx⟩

@[simp]
theorem coe_interiorCovector {r : ℕ} (α : Dual R V) (θ : ⋀[R]^(r + 1) V) :
    (interiorCovector α θ : ExteriorAlgebra R V) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) α (θ : ExteriorAlgebra R V) := by
  rfl

/-- Contraction of a pure wedge `v₀ ∧ ⋯ ∧ vᵣ` by a covector `α`:
`i(α) (v₀ ∧ ⋯ ∧ vᵣ) = ∑ⱼ (-1)^j α(vⱼ) v₀ ∧ ⋯ ∧ v̂ⱼ ∧ ⋯ ∧ vᵣ`. -/
@[simp, grind =]
theorem interiorCovector_ιMulti {r : ℕ} (α : Dual R V) (v : Fin (r + 1) → V) :
    interiorCovector α (exteriorPower.ιMulti R (r + 1) v) =
      ∑ j : Fin (r + 1),
        ((-1 : R) ^ (j : ℕ) * α (v j)) • exteriorPower.ιMulti R r (j.removeNth v) := by
  apply Subtype.ext
  rw [coe_interiorCovector, exteriorPower.ιMulti_apply_coe,
    TauCeti.ExteriorAlgebra.contractLeft_ιMulti]
  simp only [Submodule.coe_sum, SetLike.val_smul, exteriorPower.ιMulti_apply_coe]

end PointwiseExterior

/-! ### Smooth multivector fields on a manifold -/

section SmoothMultivector

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Differential of a smooth real-valued function `f : C^∞⟮I, M; ℝ⟯` at `x : M` as an algebraic
covector in `Module.Dual ℝ (TangentSpace I x)`. -/
@[expose]
def covectorOfFunction {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    Dual ℝ (TangentSpace I x) :=
  (mvfderiv I f x).toLinearMap

@[simp, grind =]
theorem covectorOfFunction_apply {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    covectorOfFunction f x v = mvfderiv I f x v := by rfl

variable (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth `m`-multivector field `𝒩 ∈ 𝔛^m(M)` on a smooth real manifold `M`: a section of the
`m`-th exterior power of the tangent bundle whose pairing `𝒩(df₁, …, dfₘ)` with differentials of
smooth functions is smooth. -/
@[ext]
structure SmoothMultivector (m : ℕ) where
  /-- The pointwise `m`-multivector `𝒩(x) ∈ ⋀[ℝ]^m (TangentSpace I x)`. -/
  toFun : ∀ x : M, ⋀[ℝ]^m (TangentSpace I x)
  /-- Pairing against differentials of smooth functions yields a smooth function on `M`. -/
  smooth' : ∀ f : Fin m → C^∞⟮I, M; ℝ⟯,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ multivectorEval m (toFun x) (fun i ↦ covectorOfFunction (f i) x))

namespace SmoothMultivector

variable {I} {M}

instance instCoeFun {m : ℕ} :
    CoeFun (SmoothMultivector I M m) (fun _ ↦ ∀ x : M, ⋀[ℝ]^m (TangentSpace I x)) :=
  ⟨SmoothMultivector.toFun⟩

@[simp]
theorem coe_mk {m : ℕ} (toFun : ∀ x : M, ⋀[ℝ]^m (TangentSpace I x)) (h) :
    ((⟨toFun, h⟩ : SmoothMultivector I M m) : ∀ x : M, ⋀[ℝ]^m (TangentSpace I x)) = toFun := rfl

/-- The `m`-ary bracket `{f₁, …, fₘ} = 𝒩(df₁, …, dfₘ) ∈ C^∞(M)` induced by a smooth
`m`-multivector field `𝒩`. -/
@[expose]
def bracket {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ multivectorEval m (𝒩 x) (fun i ↦ covectorOfFunction (f i) x), 𝒩.smooth' f⟩

/-- Pointwise evaluation formula `{f₁, …, fₘ}(x) = 𝒩_x(df₁(x), …, dfₘ(x))`. -/
@[simp, grind =]
theorem bracket_apply {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) (x : M) :
    𝒩.bracket f x = multivectorEval m (𝒩 x) (fun i ↦ covectorOfFunction (f i) x) := by rfl

instance instZero {m : ℕ} : Zero (SmoothMultivector I M m) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ by
    simpa only [Pi.zero_apply, multivectorEval_zero] using (contMDiff_const (c := (0 : ℝ)))⟩

@[simp]
theorem coe_zero {m : ℕ} :
    ((0 : SmoothMultivector I M m) : ∀ x : M, ⋀[ℝ]^m (TangentSpace I x)) = 0 := rfl

@[simp]
theorem coe_zero_apply {m : ℕ} (x : M) :
    (0 : SmoothMultivector I M m) x = 0 := rfl

@[simp]
theorem bracket_zero {m : ℕ} (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (0 : SmoothMultivector I M m).bracket f = 0 := by
  ext x; simp [bracket_apply]

instance instAdd {m : ℕ} : Add (SmoothMultivector I M m) where
  add 𝒩₁ 𝒩₂ := ⟨fun x ↦ 𝒩₁ x + 𝒩₂ x, fun f ↦ by
    convert (𝒩₁.smooth' f).add (𝒩₂.smooth' f) using 1
    ext x; simp⟩

@[simp]
theorem coe_add {m : ℕ} (𝒩₁ 𝒩₂ : SmoothMultivector I M m) (x : M) :
    (𝒩₁ + 𝒩₂) x = 𝒩₁ x + 𝒩₂ x := rfl

@[simp]
theorem bracket_add {m : ℕ} (𝒩₁ 𝒩₂ : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (𝒩₁ + 𝒩₂).bracket f = 𝒩₁.bracket f + 𝒩₂.bracket f := by
  ext x; simp [Pi.add_apply]

instance instNeg {m : ℕ} : Neg (SmoothMultivector I M m) where
  neg 𝒩 := ⟨fun x ↦ -𝒩 x, fun f ↦ by
    convert (𝒩.smooth' f).neg using 1
    ext x; simp⟩

@[simp]
theorem coe_neg {m : ℕ} (𝒩 : SmoothMultivector I M m) (x : M) :
    (-𝒩) x = -𝒩 x := rfl

@[simp]
theorem bracket_neg {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (-𝒩).bracket f = -𝒩.bracket f := by
  ext x; simp [Pi.neg_apply]

instance instSub {m : ℕ} : Sub (SmoothMultivector I M m) where
  sub 𝒩₁ 𝒩₂ := ⟨fun x ↦ 𝒩₁ x - 𝒩₂ x, fun f ↦ by
    convert (𝒩₁.smooth' f).sub (𝒩₂.smooth' f) using 1
    ext x; simp⟩

@[simp]
theorem coe_sub {m : ℕ} (𝒩₁ 𝒩₂ : SmoothMultivector I M m) (x : M) :
    (𝒩₁ - 𝒩₂) x = 𝒩₁ x - 𝒩₂ x := rfl

@[simp]
theorem bracket_sub {m : ℕ} (𝒩₁ 𝒩₂ : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (𝒩₁ - 𝒩₂).bracket f = 𝒩₁.bracket f - 𝒩₂.bracket f := by
  ext x; simp [Pi.sub_apply]

instance instSMulReal {m : ℕ} : SMul ℝ (SmoothMultivector I M m) where
  smul c 𝒩 := ⟨fun x ↦ c • 𝒩 x, fun f ↦ by
    convert (contMDiff_const (c := c)).mul (𝒩.smooth' f) using 1
    ext x; simp⟩

@[simp]
theorem coe_smul_real {m : ℕ} (c : ℝ) (𝒩 : SmoothMultivector I M m) (x : M) :
    (c • 𝒩) x = c • 𝒩 x := rfl

@[simp]
theorem bracket_smul_real {m : ℕ} (c : ℝ) (𝒩 : SmoothMultivector I M m)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (c • 𝒩).bracket f = c • 𝒩.bracket f := by
  ext x; simp

instance instSMulSmooth {m : ℕ} : SMul C^∞⟮I, M; ℝ⟯ (SmoothMultivector I M m) where
  smul g 𝒩 := ⟨fun x ↦ g x • 𝒩 x, fun f ↦ by
    convert g.contMDiff.mul (𝒩.smooth' f) using 1
    ext x; simp⟩

@[simp]
theorem coe_smul_smooth {m : ℕ} (g : C^∞⟮I, M; ℝ⟯) (𝒩 : SmoothMultivector I M m) (x : M) :
    (g • 𝒩) x = g x • 𝒩 x := rfl

@[simp]
theorem bracket_smul_smooth {m : ℕ} (g : C^∞⟮I, M; ℝ⟯) (𝒩 : SmoothMultivector I M m)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (g • 𝒩).bracket f = g * 𝒩.bracket f := by
  ext x; simp

instance instAddCommGroup {m : ℕ} : AddCommGroup (SmoothMultivector I M m) where
  add_assoc a b c := by ext x; exact congrArg Subtype.val (add_assoc (a x) (b x) (c x))
  zero_add a := by ext x; exact congrArg Subtype.val (zero_add (a x))
  add_zero a := by ext x; exact congrArg Subtype.val (add_zero (a x))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact congrArg Subtype.val (neg_add_cancel (a x))
  add_comm a b := by ext x; exact congrArg Subtype.val (add_comm (a x) (b x))
  sub_eq_add_neg a b := by ext x; exact congrArg Subtype.val (sub_eq_add_neg (a x) (b x))

instance instModuleReal {m : ℕ} : Module ℝ (SmoothMultivector I M m) where
  one_smul a := by ext x; exact congrArg Subtype.val (one_smul ℝ (a x))
  mul_smul r s a := by ext x; exact congrArg Subtype.val (mul_smul r s (a x))
  smul_zero r := by ext x; exact congrArg Subtype.val (smul_zero r)
  smul_add r a b := by ext x; exact congrArg Subtype.val (smul_add r (a x) (b x))
  add_smul r s a := by ext x; exact congrArg Subtype.val (add_smul r s (a x))
  zero_smul a := by ext x; exact congrArg Subtype.val (zero_smul ℝ (a x))

instance instModuleSmooth {m : ℕ} : Module C^∞⟮I, M; ℝ⟯ (SmoothMultivector I M m) where
  one_smul a := by ext x; exact congrArg Subtype.val (one_smul ℝ (a x))
  mul_smul g h a := by ext x; exact congrArg Subtype.val (mul_smul (g x) (h x) (a x))
  smul_zero g := by ext x; exact congrArg Subtype.val (smul_zero (g x))
  smul_add g a b := by ext x; exact congrArg Subtype.val (smul_add (g x) (a x) (b x))
  add_smul g h a := by ext x; exact congrArg Subtype.val (add_smul (g x) (h x) (a x))
  zero_smul a := by ext x; exact congrArg Subtype.val (zero_smul ℝ (a x))

section WedgeVectorFields

variable [IsManifold I ∞ M]

/-- Pure wedge product `X₀ ∧ ⋯ ∧ X_{m-1}` of `m` smooth vector fields as a smooth
`m`-multivector field. -/
@[expose]
def wedgeVectorFields {m : ℕ} (X : Fin m → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothMultivector I M m where
  toFun x := exteriorPower.ιMulti ℝ m (fun j ↦ X j x)
  smooth' f := by
    have hdet :
        (fun x ↦ multivectorEval m (exteriorPower.ιMulti ℝ m (fun j ↦ X j x))
          (fun i ↦ covectorOfFunction (f i) x)) =
        ⇑(Matrix.of fun i j : Fin m ↦ vectorFieldDerivation (X j) (f i)).det := by
      ext x
      have hprod : ∀ (s : Finset (Fin m)) (g : Fin m → C^∞⟮I, M; ℝ⟯),
          (∏ i ∈ s, g i) x = ∏ i ∈ s, g i x := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.prod_insert ha, ih]
      rw [multivectorEval_ιMulti]
      conv_lhs => rw [Matrix.det_apply]
      conv_rhs => rw [Matrix.det_apply]
      rw [ContMDiffMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, Units.smul_def]
      conv_rhs =>
        rw [← Int.cast_smul_eq_zsmul ℝ, ContMDiffMap.coe_smul,
          Pi.smul_apply, Int.cast_smul_eq_zsmul, hprod]
      simp only [Matrix.of_apply, ContMDiffSection.vectorFieldDerivation_apply_apply]
      rfl
    rw [hdet]
    exact (Matrix.of fun i j : Fin m ↦ vectorFieldDerivation (X j) (f i)).det.contMDiff

/-- Pointwise value of `wedgeVectorFields X` is `exteriorPower.ιMulti ℝ m (fun j ↦ X j x)`. -/
@[simp, grind =]
theorem wedgeVectorFields_apply {m : ℕ}
    (X : Fin m → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    wedgeVectorFields X x = exteriorPower.ιMulti ℝ m (fun j ↦ X j x) := by rfl

/-- Evaluating `(wedgeVectorFields X).bracket f` at `x` yields the determinant
`det (X_j(f_i)(x))`. -/
@[grind =]
theorem bracket_wedgeVectorFields_apply {m : ℕ}
    (X : Fin m → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) (x : M) :
    (wedgeVectorFields X).bracket f x =
      (Matrix.of fun i j ↦ vectorFieldDerivation (X j) (f i) x).det := by
  simp [bracket_apply]

/-- A single smooth vector field viewed as a smooth `1`-multivector field. -/
@[expose]
def ofVectorField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothMultivector I M 1 :=
  wedgeVectorFields (fun _ ↦ X)

@[simp, grind =]
theorem ofVectorField_apply (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    ofVectorField X x = (exteriorPower.oneEquiv ℝ (TangentSpace I x)).symm (X x) := by
  rw [ofVectorField, wedgeVectorFields_apply, exteriorPower.oneEquiv_symm_apply]

@[simp, grind =]
theorem bracket_ofVectorField (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : Fin 1 → C^∞⟮I, M; ℝ⟯) :
    (ofVectorField X).bracket f = vectorFieldDerivation X (f 0) := by
  ext x
  rw [ofVectorField, bracket_wedgeVectorFields_apply, Matrix.det_fin_one, Matrix.of_apply]

end WedgeVectorFields

/-- Skew-symmetry of the `m`-ary bracket under permutations `σ ∈ S_m`. -/
theorem bracket_comp_perm {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯)
    (σ : Equiv.Perm (Fin m)) :
    𝒩.bracket (f ∘ σ) = (Equiv.Perm.sign σ : ℝ) • 𝒩.bracket f := by
  ext x
  exact multivectorEval_comp_perm m (𝒩 x) (fun i ↦ covectorOfFunction (f i) x) σ

/-- Additivity of the `m`-ary bracket in slot `i`. -/
theorem bracket_update_add {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯)
    (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    𝒩.bracket (Function.update f i (g₁ + g₂)) =
      𝒩.bracket (Function.update f i g₁) + 𝒩.bracket (Function.update f i g₂) := by
  ext x
  simp only [bracket_apply, multivectorEval, ContMDiffMap.coe_add, Pi.add_apply]
  have hcov :
      (fun j ↦ covectorOfFunction (Function.update f i (g₁ + g₂) j) x) =
      Function.update (fun j ↦ covectorOfFunction (f j) x) i
        (covectorOfFunction g₁ x + covectorOfFunction g₂ x) := by
    ext j v
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, covectorOfFunction_apply, LinearMap.add_apply]
      change mvfderiv I (⇑g₁ + ⇑g₂) x v = mvfderiv I g₁ x v + mvfderiv I g₂ x v
      exact congr($(mvfderiv_add
        (g₁.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (g₂.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v)
    · simp only [Function.update_of_ne hj]
  rw [hcov, (exteriorPower.ιMulti ℝ m).map_update_add, map_add, LinearMap.add_apply]
  have h1 : Function.update (fun j ↦ covectorOfFunction (f j) x) i (covectorOfFunction g₁ x) =
      fun j ↦ covectorOfFunction (Function.update f i g₁ j) x := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have h2 : Function.update (fun j ↦ covectorOfFunction (f j) x) i (covectorOfFunction g₂ x) =
      fun j ↦ covectorOfFunction (Function.update f i g₂ j) x := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [h1, h2]

/-- Scalar homogeneity of the `m`-ary bracket in slot `i`. -/
theorem bracket_update_smul {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯)
    (i : Fin m) (c : ℝ) (g : C^∞⟮I, M; ℝ⟯) :
    𝒩.bracket (Function.update f i (c • g)) = c • 𝒩.bracket (Function.update f i g) := by
  ext x
  simp only [bracket_apply, multivectorEval, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hcov :
      (fun j ↦ covectorOfFunction (Function.update f i (c • g) j) x) =
      Function.update (fun j ↦ covectorOfFunction (f j) x) i (c • covectorOfFunction g x) := by
    ext j v
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, covectorOfFunction_apply, LinearMap.smul_apply, smul_eq_mul]
      change mvfderiv I (c • ⇑g) x v = c • mvfderiv I g x v
      exact congr($(mvfderiv_const_smul_field (I := I) (⇑g) x c) v)
    · simp only [Function.update_of_ne hj]
  rw [hcov, (exteriorPower.ιMulti ℝ m).map_update_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  have h1 : Function.update (fun j ↦ covectorOfFunction (f j) x) i (covectorOfFunction g x) =
      fun j ↦ covectorOfFunction (Function.update f i g j) x := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [h1]

/-- Leibniz rule of the `m`-ary bracket in slot `i`:
`{f₁, …, g₁ g₂, …, fₘ} = g₁ {f₁, …, g₂, …, fₘ} + g₂ {f₁, …, g₁, …, fₘ}`. -/
theorem bracket_update_mul {m : ℕ} (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯)
    (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    𝒩.bracket (Function.update f i (g₁ * g₂)) =
      g₁ * 𝒩.bracket (Function.update f i g₂) + g₂ * 𝒩.bracket (Function.update f i g₁) := by
  ext x
  simp only [bracket_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]
  have hcov :
      (fun j ↦ covectorOfFunction (Function.update f i (g₁ * g₂) j) x) =
      Function.update (fun j ↦ covectorOfFunction (f j) x) i
        (g₁ x • covectorOfFunction g₂ x + g₂ x • covectorOfFunction g₁ x) := by
    ext j v
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, covectorOfFunction_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      change mvfderiv I (⇑g₁ * ⇑g₂) x v = g₁ x * mvfderiv I g₂ x v + g₂ x * mvfderiv I g₁ x v
      exact congr($(mvfderiv_mul
        (g₁.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (g₂.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v)
    · simp only [Function.update_of_ne hj]
  rw [multivectorEval, hcov, (exteriorPower.ιMulti ℝ m).map_update_add,
    (exteriorPower.ιMulti ℝ m).map_update_smul, (exteriorPower.ιMulti ℝ m).map_update_smul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have h1 : Function.update (fun j ↦ covectorOfFunction (f j) x) i (covectorOfFunction g₂ x) =
      fun j ↦ covectorOfFunction (Function.update f i g₂ j) x := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have h2 : Function.update (fun j ↦ covectorOfFunction (f j) x) i (covectorOfFunction g₁ x) =
      fun j ↦ covectorOfFunction (Function.update f i g₁ j) x := by
    ext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [h1, h2]; rfl

/-! ### Nambu–Poisson and generalized `m`-Poisson structures -/

/-- A smooth `m`-multivector field `𝒩` is a **Nambu–Poisson tensor** (`main.tex:163`) if its
induced `m`-ary bracket satisfies Takhtajan's Fundamental Identity:
`{f₁, …, f_{m-1}, {g_m, …, g_{2m-1}}} =`
`∑_{j=m}^{2m-1} {g_m, …, {f₁, …, f_{m-1}, g_j}, …, g_{2m-1}}`. -/
@[expose]
def IsNambuPoisson {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1)) : Prop :=
  ∀ (f : Fin r → C^∞⟮I, M; ℝ⟯) (g : Fin (r + 1) → C^∞⟮I, M; ℝ⟯),
    𝒩.bracket (Fin.snoc f (𝒩.bracket g)) =
      ∑ j : Fin (r + 1), 𝒩.bracket (Function.update g j (𝒩.bracket (Fin.snoc f (g j))))

/-- A smooth `m`-multivector field `𝒩` defines a **generalized `m`-Poisson structure**
(`main.tex:178`) if its induced `m`-ary bracket satisfies the generalized Jacobi identity of order
`m`:
`∑_{σ ∈ S_{2m-1}} sgn(σ) {{f_{σ(1)}, …, f_{σ(m)}}, f_{σ(m+1)}, …, f_{σ(2m-1)}} = 0`. -/
@[expose]
def IsGeneralizedPoisson {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1)) : Prop :=
  ∀ f : Fin (r + 1 + r) → C^∞⟮I, M; ℝ⟯,
    ∑ σ : Equiv.Perm (Fin (r + 1 + r)),
      (Equiv.Perm.sign σ : ℝ) •
        𝒩.bracket (Fin.cons
          (𝒩.bracket (fun i : Fin (r + 1) ↦ f (σ (Fin.castAdd r i))))
          (fun j : Fin r ↦ f (σ (Fin.natAdd (r + 1) j)))) = 0

/-- Alternating `ℝ`-biderivation on `C^∞⟮I, M; ℝ⟯` associated with a smooth `2`-multivector
field. -/
def toBiderivation (𝒩 : SmoothMultivector I M 2) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ ℝ (fun f g ↦ 𝒩.bracket ![f, g])
    (fun f₁ f₂ g ↦ by
      have h0 : Function.update ![f₁, g] 0 (f₁ + f₂) = ![f₁ + f₂, g] := by
        ext i; fin_cases i <;> rfl
      have h1 : Function.update ![f₁, g] 0 f₁ = ![f₁, g] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update ![f₁, g] 0 f₂ = ![f₂, g] := by ext i; fin_cases i <;> rfl
      simpa only [h0, h1, h2] using 𝒩.bracket_update_add ![f₁, g] 0 f₁ f₂)
    (fun c f g ↦ by
      have h0 : Function.update ![f, g] 0 (c • f) = ![c • f, g] := by ext i; fin_cases i <;> rfl
      have h1 : Function.update ![f, g] 0 f = ![f, g] := by ext i; fin_cases i <;> rfl
      simpa only [h0, h1] using 𝒩.bracket_update_smul ![f, g] 0 c f)
    (fun f g₁ g₂ ↦ by
      have h0 : Function.update ![f, g₁] 1 (g₁ + g₂) = ![f, g₁ + g₂] := by
        ext i; fin_cases i <;> rfl
      have h1 : Function.update ![f, g₁] 1 g₁ = ![f, g₁] := by ext i; fin_cases i <;> rfl
      have h2 : Function.update ![f, g₁] 1 g₂ = ![f, g₂] := by ext i; fin_cases i <;> rfl
      simpa only [h0, h1, h2] using 𝒩.bracket_update_add ![f, g₁] 1 g₁ g₂)
    (fun c f g ↦ by
      have h0 : Function.update ![f, g] 1 (c • g) = ![f, c • g] := by ext i; fin_cases i <;> rfl
      have h1 : Function.update ![f, g] 1 g = ![f, g] := by ext i; fin_cases i <;> rfl
      simpa only [h0, h1] using 𝒩.bracket_update_smul ![f, g] 1 c g)

@[simp, grind =]
theorem toBiderivation_apply (𝒩 : SmoothMultivector I M 2) (f g : C^∞⟮I, M; ℝ⟯) :
    𝒩.toBiderivation f g = 𝒩.bracket ![f, g] := by rfl

/-- `𝒩.toBiderivation` is an alternating `ℝ`-biderivation in the sense of
`PaperLib.Geometry.Manifold.Bivector`. -/
theorem isAlternatingBiderivation_toBiderivation (𝒩 : SmoothMultivector I M 2) :
    𝒩.toBiderivation.IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_⟩
  · ext x
    simp only [toBiderivation_apply, bracket_apply, multivectorEval, ContMDiffMap.coe_zero,
      Pi.zero_apply]
    have h01 : (fun i : Fin 2 ↦ covectorOfFunction (![f, f] i) x) 0 =
        (fun i : Fin 2 ↦ covectorOfFunction (![f, f] i) x) 1 := rfl
    rw [(exteriorPower.ιMulti ℝ 2).map_eq_zero_of_eq _ h01 (by decide), map_zero,
      LinearMap.zero_apply]
  · have h0 : Function.update ![f, g] 1 (g * h) = ![f, g * h] := by ext i; fin_cases i <;> rfl
    have h1 : Function.update ![f, g] 1 h = ![f, h] := by ext i; fin_cases i <;> rfl
    have h2 : Function.update ![f, g] 1 g = ![f, g] := by ext i; fin_cases i <;> rfl
    have hl := 𝒩.bracket_update_mul ![f, g] 1 g h
    rw [h0, h1, h2] at hl
    simpa only [toBiderivation_apply, add_comm, mul_comm h] using hl

private lemma sum_perm_fin_three {α : Type*} [AddCommGroup α] [Module ℝ α]
    (F : Equiv.Perm (Fin 3) → α) :
    (∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) • F σ) =
      F 1 - F (Equiv.swap 0 1) - F (Equiv.swap 0 2) - F (Equiv.swap 1 2) +
        F (Equiv.swap 0 1 * Equiv.swap 0 2) + F (Equiv.swap 0 2 * Equiv.swap 0 1) := by
  have h_univ : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by decide
  rw [h_univ]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp only [Equiv.Perm.sign_one, hs01, hs02, hs12, map_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, neg_neg, neg_smul, one_smul]
  abel

/-- Helper identity expanding the `S₃` generalized Jacobi sum for a `2`-multivector field into
`(-2) • (B f (B g h) + B g (B h f) + B h (B f g))`. -/
theorem sum_perm_fin_three_bracket (𝒩 : SmoothMultivector I M 2) (f g h : C^∞⟮I, M; ℝ⟯) :
    (∑ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℝ) •
        𝒩.bracket (Fin.cons
          (𝒩.bracket (fun i : Fin 2 ↦ (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯)
            (σ (Fin.castAdd 1 i))))
          (fun j : Fin 1 ↦ (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯)
            (σ (Fin.natAdd 2 j))))) =
      (-2 : ℝ) • (𝒩.toBiderivation f (𝒩.toBiderivation g h) +
        𝒩.toBiderivation g (𝒩.toBiderivation h f) +
        𝒩.toBiderivation h (𝒩.toBiderivation f g)) := by
  have hterm : ∀ a b c : C^∞⟮I, M; ℝ⟯,
      𝒩.bracket (Fin.cons (𝒩.bracket ![a, b]) (fun _ : Fin 1 ↦ c)) =
      -𝒩.toBiderivation c (𝒩.toBiderivation a b) := by
    intro a b c
    have hswap := 𝒩.bracket_comp_perm
      (Fin.cons (𝒩.bracket ![a, b]) (fun _ : Fin 1 ↦ c)) (Equiv.swap 0 1)
    have hperm : (Fin.cons (𝒩.bracket ![a, b]) (fun _ : Fin 1 ↦ c)) ∘ Equiv.swap 0 1 =
        ![c, 𝒩.bracket ![a, b]] := by
      ext i; fin_cases i <;> rfl
    rw [hperm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hswap
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul] at hswap
    rw [toBiderivation_apply]
    exact neg_eq_iff_eq_neg.mp hswap.symm
  have hskew : ∀ a b : C^∞⟮I, M; ℝ⟯, 𝒩.bracket ![b, a] = -𝒩.bracket ![a, b] :=
    fun a b ↦ 𝒩.isAlternatingBiderivation_toBiderivation.skew b a
  have hsplit : ∀ σ : Equiv.Perm (Fin 3),
      (fun i : Fin 2 ↦ (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) (σ (Fin.castAdd 1 i))) =
      ![(![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) (σ 0),
        (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) (σ 1)] := by
    intro σ; ext i; fin_cases i <;> rfl
  simp_rw [hsplit]
  rw [sum_perm_fin_three]
  have h1 : (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) 1 = g := rfl
  have h0 : (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) 0 = f := rfl
  have h2 : (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) 2 = h := rfl
  have hnat : ∀ (σ : Equiv.Perm (Fin 3)),
      (fun j : Fin 1 ↦ (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) (σ (Fin.natAdd 2 j))) =
      fun _ : Fin 1 ↦ (![f, g, h] : Fin 3 → C^∞⟮I, M; ℝ⟯) (σ 2) := by
    intro σ; ext j; fin_cases j; rfl
  simp_rw [hnat]
  have he01_0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have he01_1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have he01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have he02_0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have he02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have he02_2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  have he12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have he12_1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have he12_2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have he012_0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have he012_1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 1 = 0 := by decide
  have he012_2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 2 = 1 := by decide
  have he021_0 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have he021_1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1 = 2 := by decide
  have he021_2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 2 = 0 := by decide
  simp only [Equiv.Perm.coe_one, id_eq,
    he01_0, he01_1, he01_2, he02_0, he02_1, he02_2, he12_0, he12_1, he12_2,
    he012_0, he012_1, he012_2, he021_0, he021_1, he021_2, h0, h1, h2]
  rw [hterm f g h, hterm g f h, hterm h g f, hterm f h g, hterm h f g, hterm g h f]
  simp only [toBiderivation_apply, hskew g f, hskew h g, hskew f h, map_neg]
  module

/-- In degree `m = 2`, a smooth bivector field defines a generalized `2`-Poisson structure if and
only if its induced bracket is a Poisson bracket (`LinearMap.IsPoissonBracket`). -/
theorem isGeneralizedPoisson_two_iff (𝒩 : SmoothMultivector I M 2) :
    𝒩.IsGeneralizedPoisson ↔ 𝒩.toBiderivation.IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨fun hG ↦ ⟨𝒩.isAlternatingBiderivation_toBiderivation, fun f g h ↦ ?_⟩,
    fun ⟨_, hJac⟩ f ↦ ?_⟩
  · have h3 := hG ![f, g, h]
    rw [𝒩.sum_perm_fin_three_bracket f g h, neg_smul, two_smul] at h3
    ext x
    have hx := DFunLike.congr_fun h3 x
    simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_add, ContMDiffMap.coe_zero,
      Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hx ⊢
    linarith
  · have hf : f = ![f 0, f 1, f 2] := by ext i; fin_cases i <;> rfl
    rw [hf, 𝒩.sum_perm_fin_three_bracket (f 0) (f 1) (f 2),
      hJac (f 0) (f 1) (f 2), smul_zero]

/-! ### Decomposability and exterior wedge product of smooth multivector fields -/

/-- A multivector field `𝒩` is **pointwise decomposable** at `x : M` if `𝒩(x)` is a pure exterior
product `v₁ ∧ ⋯ ∧ vₘ` of tangent vectors at `x`. -/
@[expose]
def IsPointwiseDecomposableAt {m : ℕ} (𝒩 : SmoothMultivector I M m) (x : M) : Prop :=
  𝒩 x ∈ Set.range (exteriorPower.ιMulti ℝ m)

section Decomposable

variable [IsManifold I ∞ M]

/-- A smooth `m`-multivector field `𝒩 ∈ 𝔛^m(M)` is **decomposable** (`main.tex:238-244`) if it
can be written globally as the wedge product `X₁ ∧ ⋯ ∧ Xₘ` of `m` smooth vector fields. -/
@[expose]
def IsDecomposable {m : ℕ} (𝒩 : SmoothMultivector I M m) : Prop :=
  ∃ X : Fin m → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, 𝒩 = wedgeVectorFields X

/-- Every globally decomposable multivector field is pointwise decomposable at every point. -/
theorem IsDecomposable.isPointwiseDecomposableAt {m : ℕ} {𝒩 : SmoothMultivector I M m}
    (h : 𝒩.IsDecomposable) (x : M) : 𝒩.IsPointwiseDecomposableAt x := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨fun j ↦ X j x, rfl⟩

/-- If a multivector field fails to be pointwise decomposable at even one point `x : M`, then it is
**non-decomposable**. -/
theorem not_isDecomposable_of_not_isPointwiseDecomposableAt {m : ℕ}
    {𝒩 : SmoothMultivector I M m} {x : M}
    (hx : ¬ 𝒩.IsPointwiseDecomposableAt x) : ¬ 𝒩.IsDecomposable :=
  fun h ↦ hx (h.isPointwiseDecomposableAt x)

end Decomposable

section WedgeProduct

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- Exterior wedge product `P ∧ Q ∈ 𝔛^{k+l}(M)` of smooth multivector fields `P ∈ 𝔛^k(M)` and
`Q ∈ 𝔛^l(M)`. -/
def wedge {k l : ℕ} (P : SmoothMultivector I M k) (Q : SmoothMultivector I M l) :
    SmoothMultivector I M (k + l) where
  toFun x := exteriorPower.wedge ℝ (TangentSpace I x) k l (P x) (Q x)
  smooth' f := by
    intro x₀
    let b := Module.finBasis ℝ E
    let e := trivializationAt E (TangentSpace I) x₀
    obtain ⟨F, hF⟩ := TauCeti.exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
    obtain ⟨V, hV_smooth, hV_eq⟩ :=
      e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x₀)
    let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
    let Vsec (i : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨V i, hV_smooth i⟩
    let coordSum : C^∞⟮I, M; ℝ⟯ :=
      ∑ s : powersetCard (Fin (Module.finrank ℝ E)) k,
        ∑ t : powersetCard (Fin (Module.finrank ℝ E)) l,
          P.bracket (fun r ↦ c (powersetCard.ofFinEmbEquiv.symm s r)) *
            Q.bracket (fun r ↦ c (powersetCard.ofFinEmbEquiv.symm t r)) *
            (wedgeVectorFields (Fin.append
              (fun r ↦ Vsec (powersetCard.ofFinEmbEquiv.symm s r))
              (fun r ↦ Vsec (powersetCard.ofFinEmbEquiv.symm t r)))).bracket f
    have hev :
        (fun x ↦ multivectorEval (k + l)
          (exteriorPower.wedge ℝ (TangentSpace I x) k l (P x) (Q x))
          (fun i ↦ covectorOfFunction (f i) x)) =ᶠ[𝓝 x₀] ⇑coordSum := by
      filter_upwards [hF.eventuallyEq_nhds,
        (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
        e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀),
        Filter.eventually_all.mpr hV_eq] with y hFy hy hye hVy
      let le : TangentSpace I y ≃ₗ[ℝ] E := e.linearEquivAt ℝ y hye
      let by_ : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) := b.map le.symm
      have hby_apply (i : Fin (Module.finrank ℝ E)) : by_ i = Vsec i y := by
        change le.symm (b i) = V i y
        simp [hVy i, Bundle.Trivialization.localFrame, Bundle.Trivialization.basisAt, hye, le]
      have hdual_apply (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
          by_.dualBasis i v = covectorOfFunction (c i) y v := by
        have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
        have hci' : mvfderiv I (φ i ∘ F) y v = b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
          rw [← hFy.mvfderiv_eq, mvfderiv_comp y (φ i).mdifferentiableAt hFd,
            ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (φ i).fderiv,
            ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
            mvfderiv_apply_eq_mfderiv_apply, ContinuousLinearEquiv.coe_coe,
            NormedSpace.fromTangentSpace_apply]
        have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
        have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
        have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
          rw [mvfderiv_apply_eq_mfderiv_apply]; exact ht.trans ht'.symm
        rw [Module.Basis.dualBasis_apply, Module.Basis.map_repr, LinearEquiv.symm_symm,
          LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply, ← ht]
        change b.repr (e.continuousLinearMapAt ℝ y v) i = mvfderiv I (c i) y v
        rw [show (c i : M → ℝ) = φ i ∘ F from rfl, hci', ← htriv, b.coord_apply]
      have hdual (i : Fin (Module.finrank ℝ E)) :
          by_.dualBasis i = covectorOfFunction (c i) y := by
        ext v; exact hdual_apply i v
      have hP : P y = ∑ s : powersetCard (Fin (Module.finrank ℝ E)) k,
          P.bracket (fun r ↦ c (powersetCard.ofFinEmbEquiv.symm s r)) y •
            by_.exteriorPower k s := by
        rw [← (by_.exteriorPower k).sum_repr (P y)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        rw [← Module.Basis.dualBasis_apply (by_.exteriorPower k) s (P y),
          ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
          exteriorPower.basis_apply, exteriorPower.ιMulti_family,
          bracket_apply, multivectorEval]
        congr 3; ext r v; exact hdual_apply _ v
      have hQ : Q y = ∑ t : powersetCard (Fin (Module.finrank ℝ E)) l,
          Q.bracket (fun r ↦ c (powersetCard.ofFinEmbEquiv.symm t r)) y •
            by_.exteriorPower l t := by
        rw [← (by_.exteriorPower l).sum_repr (Q y)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        rw [← Module.Basis.dualBasis_apply (by_.exteriorPower l) t (Q y),
          ← exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
          exteriorPower.basis_apply, exteriorPower.ιMulti_family,
          bracket_apply, multivectorEval]
        congr 3; ext r v; exact hdual_apply _ v
      rw [hP, hQ, multivectorEval]
      simp_rw [map_sum, LinearMap.sum_apply]
      dsimp only [coordSum]
      simp only [ContMDiffMap.coe_sum, Finset.sum_apply]
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr (M := ℝ) rfl fun s _ ↦ ?_
      refine Finset.sum_congr (M := ℝ) rfl fun t _ ↦ ?_
      simp only [map_smul, LinearMap.smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        smul_eq_mul, mul_assoc]
      rw [mul_left_comm]
      congr 2
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, exteriorPower.ιMulti_family,
        exteriorPower.wedge_ιMulti, bracket_apply, wedgeVectorFields_apply, multivectorEval]
      congr 3; ext r; cases r using Fin.addCases <;> simp [hby_apply]
    exact coordSum.contMDiff.contMDiffAt.congr_of_eventuallyEq hev

@[simp, grind =]
theorem wedge_apply {k l : ℕ} (P : SmoothMultivector I M k) (Q : SmoothMultivector I M l)
    (x : M) :
    (P.wedge Q) x = exteriorPower.wedge ℝ (TangentSpace I x) k l (P x) (Q x) := by rfl

end WedgeProduct

/-! ### Hamiltonian and quasi-generalized Hamiltonian vector fields -/

variable [IsManifold I ∞ M] in
/-- A smooth function `f : C^∞⟮I, M; ℝ⟯` is a **constant of motion** (first integral) of a smooth
vector field `X` if `X(f) = 0`. -/
@[expose]
def IsConstantOfMotion
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  vectorFieldDerivation X f = 0

/-- Given `(m - 1)` smooth functions `f₁, …, f_{m-1} ∈ C^∞(M)`, the derivation
`g ↦ {f₁, …, f_{m-1}, g}` induced by an `m`-multivector field `𝒩` (`main.tex:277-280`). -/
def hamiltonianDerivationOf {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (f : Fin r → C^∞⟮I, M; ℝ⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  Derivation.mk'
    { toFun := fun g ↦ 𝒩.bracket (Fin.snoc f g)
      map_add' := fun g₁ g₂ ↦ by
        have h := 𝒩.bracket_update_add (Fin.snoc f g₁) (Fin.last r) g₁ g₂
        simpa only [Fin.update_snoc_last] using h
      map_smul' := fun c g ↦ by
        have h := 𝒩.bracket_update_smul (Fin.snoc f g) (Fin.last r) c g
        simpa only [Fin.update_snoc_last, RingHom.id_apply] using h }
    fun g₁ g₂ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      have h := 𝒩.bracket_update_mul (Fin.snoc f g₁) (Fin.last r) g₁ g₂
      simpa only [Fin.update_snoc_last] using h

@[simp, grind =]
theorem hamiltonianDerivationOf_apply {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (f : Fin r → C^∞⟮I, M; ℝ⟯) (g : C^∞⟮I, M; ℝ⟯) :
    𝒩.hamiltonianDerivationOf f g = 𝒩.bracket (Fin.snoc f g) := by rfl

section Hamiltonian

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- The smooth vector field `X_{f₁, …, f_{m-1}}` associated with `(m - 1)` smooth functions
`f₁, …, f_{m-1}` by a smooth `m`-multivector field `𝒩`, characterized by
`X_{f₁, …, f_{m-1}}(g) = {f₁, …, f_{m-1}, g}` (`main.tex:277-280`). -/
def hamiltonianVectorFieldOf {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (f : Fin r → C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  derivationEquivSmoothVectorField (𝒩.hamiltonianDerivationOf f)

/-- Differentiating `g` along `X_{f₁, …, f_{m-1}}` recovers `{f₁, …, f_{m-1}, g}`. -/
@[simp, grind =]
theorem vectorFieldDerivation_hamiltonianVectorFieldOf {r : ℕ}
    (𝒩 : SmoothMultivector I M (r + 1)) (f : Fin r → C^∞⟮I, M; ℝ⟯) (g : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (𝒩.hamiltonianVectorFieldOf f) g = 𝒩.bracket (Fin.snoc f g) := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, hamiltonianVectorFieldOf,
    Derivation.derivationEquivSmoothVectorField_apply_apply, Derivation.mvfderiv_vectorField,
    hamiltonianDerivationOf_apply]

/-- Pointwise evaluation `df_x (X_{f₁, …, f_{m-1}} x) = {f₁, …, f_{m-1}, g}(x)`. -/
@[grind =]
theorem mvfderiv_hamiltonianVectorFieldOf {r : ℕ}
    (𝒩 : SmoothMultivector I M (r + 1)) (f : Fin r → C^∞⟮I, M; ℝ⟯)
    (g : C^∞⟮I, M; ℝ⟯) (x : M) :
    mvfderiv I g x (𝒩.hamiltonianVectorFieldOf f x) = 𝒩.bracket (Fin.snoc f g) x := by
  have h := DFunLike.congr_fun (𝒩.vectorFieldDerivation_hamiltonianVectorFieldOf f g) x
  simpa only [ContMDiffSection.vectorFieldDerivation_apply_apply] using h

/-- A smooth vector field `Γ` is a **generalized Hamiltonian vector field** with respect to a
generalized `m`-Poisson tensor `𝒩` (`main.tex:319-327`) if there exist constants of motion
`f₁, …, f_{m-1}` of `Γ` such that `Γ = X_{f₁, …, f_{m-1}}`. -/
@[expose]
def IsGeneralizedHamiltonian {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∃ f : Fin r → C^∞⟮I, M; ℝ⟯,
    (∀ i : Fin r, IsConstantOfMotion Γ (f i)) ∧ Γ = 𝒩.hamiltonianVectorFieldOf f

/-- A smooth vector field `Γ` is a **quasi-generalized Hamiltonian vector field** with respect to
a generalized `m`-Poisson tensor `𝒩` (`main.tex:322-327`, `362`) if there exist a smooth multiplier
function `g ∈ C^∞(M)` nonvanishing on an open dense subset of `M` (`g ≠ 0` and
`Dense {x : M | g x ≠ 0}`) and constants of motion `f₁, …, f_{m-1}` of `Γ` such that
`g • Γ = X_{f₁, …, f_{m-1}}`. -/
@[expose]
def IsQuasiGeneralizedHamiltonian {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∃ (g : C^∞⟮I, M; ℝ⟯) (f : Fin r → C^∞⟮I, M; ℝ⟯),
    g ≠ 0 ∧ Dense {x : M | g x ≠ 0} ∧
      (∀ i : Fin r, IsConstantOfMotion Γ (f i)) ∧ g • Γ = 𝒩.hamiltonianVectorFieldOf f

/-- Every generalized Hamiltonian vector field on a nonempty manifold is quasi-generalized
Hamiltonian (with unit multiplier `g = 1`). -/
theorem IsGeneralizedHamiltonian.isQuasiGeneralizedHamiltonian [Nonempty M] {r : ℕ}
    {𝒩 : SmoothMultivector I M (r + 1)} {Γ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : 𝒩.IsGeneralizedHamiltonian Γ) : 𝒩.IsQuasiGeneralizedHamiltonian Γ := by
  obtain ⟨f, hf, hΓ⟩ := h
  refine ⟨1, f, ?_, ?_, hf, by simpa using hΓ⟩
  · intro h0
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hx := DFunLike.congr_fun h0 x₀
    simp at hx
  · simpa only [ContMDiffMap.coe_one, Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true,
      Set.ofPred_true] using dense_univ

end Hamiltonian

end SmoothMultivector

end SmoothMultivector

end

end Papers.arxiv_2510_08307
