module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Shared Definitions for Curve Flows and Solitons on the Minkowski Light-Cone

This module establishes the shared geometric, differential-geometric, and analytic carriers for
curves, geometric flows, and space-periodic solitons on the three-dimensional Minkowski light-cone,
built on canonical pseudo-Euclidean inner products (`PseudoEuclidean.signedInner`), causal vector
classifications (`TauCeti.Manifold.IsSpacelikeVec`, `TauCeti.Manifold.IsTimelikeVec`,
`TauCeti.Manifold.IsNullVec`), Legendre elliptic integrals (`TauCeti.Real.legendreF`,
`TauCeti.Real.legendreK`, `TauCeti.Real.legendrePi`), and Jacobi elliptic functions
(`TauCeti.Real.jacobiSn`, `TauCeti.Real.jacobiAm`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_06035.minkowskiSign`, `Papers.arxiv_2502_06035.lorentzInner`,
  `Papers.arxiv_2502_06035.lorentzMag`: Lorentzian signature `(-, +, ..., +)`, scalar product,
  and vector magnitude in `𝔼₁ⁿ`.
* `Papers.arxiv_2502_06035.minkowski12Sign`, `Papers.arxiv_2502_06035.lorentzInner3`,
  `Papers.arxiv_2502_06035.lorentzCross3`: specialization to three-dimensional Minkowski space
  `𝔼₁³` and its pseudo-vector product.
* `Papers.arxiv_2502_06035.pseudoPlane`, `Papers.arxiv_2502_06035.hyperbolicSpace`,
  `Papers.arxiv_2502_06035.deSitterSpace`, `Papers.arxiv_2502_06035.lightCone`,
  `Papers.arxiv_2502_06035.rightLightCone`: pseudo-planes and quadrics in Minkowski space.
* `Papers.arxiv_2502_06035.lightConePolar`, `Papers.arxiv_2502_06035.polarTangent`,
  `Papers.arxiv_2502_06035.polarNullNormal`, `Papers.arxiv_2502_06035.polarCurvature`:
  spherical-coordinate representation `(ψ, ψ cos θ, ψ sin θ)` of `LC*` and its light-cone Frenet
  frame and curvature `k_g`.
* `Papers.arxiv_2502_06035.timelikeRotMatrix`, `Papers.arxiv_2502_06035.spacelikeRotMatrix`,
  `Papers.arxiv_2502_06035.lightlikeRotMatrix`, `Papers.arxiv_2502_06035.killingTimelike`,
  `Papers.arxiv_2502_06035.killingSpacelike`, `Papers.arxiv_2502_06035.killingLightlike`:
  one-parameter Lorentz rotation matrices and their infinitesimal Killing generators in `𝔼₁³`.
* `Papers.arxiv_2502_06035.IsLightConeCurveFlow`,
  `Papers.arxiv_2502_06035.IsClosedLightConeHeatFlow`,
  `Papers.arxiv_2502_06035.harnackQuantity`,
  `Papers.arxiv_2502_06035.IsThirdOrderCurvatureFlow`: curve evolution equations on `LC*`,
  heat flow and Li-Yau Harnack quantity, and the third-order KdV curvature flow.
* `Papers.arxiv_2502_06035.cubicRoot1`, `Papers.arxiv_2502_06035.cubicRoot2`,
  `Papers.arxiv_2502_06035.cubicRoot3`, `Papers.arxiv_2502_06035.jacobiSolitonCurvature`,
  `Papers.arxiv_2502_06035.solitonPeriod`, `Papers.arxiv_2502_06035.progressionAngle`,
  `Papers.arxiv_2502_06035.SatisfiesSolitonPsiODE`,
  `Papers.arxiv_2502_06035.SatisfiesTransformedUODE`: depressed cubic roots, Jacobi `sn²`
  periodic soliton curvature, progression angle `Λ^Θ`, and associated second-order nonlinear ODEs.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 1 equations (1.1)–(1.5), Section 2 (inner
  product (2.1), cross product (2.2), Minkowski Frenet equations (2.3)–(2.4), light-cone Frenet
  equations (2.5), polar curvature (2.6), and rotation matrices (2.7)), Section 3 (evolution
  equations (3.1)–(3.3)), and Section 4 (progression angle (4.1)).

## Formalization Notes

* In Section 2 (`cfc250204.tex:474`), hyperbolic space is written with ambient dimension `𝔼₁^{n-1}`
  instead of `𝔼₁ⁿ`; `hyperbolicSpace` uses the ambient `n`-dimensional Minkowski space `Fin n → ℝ`
  matching `deSitterSpace` and `lightCone`.
-/

public section

namespace Papers.arxiv_2502_06035

open PseudoEuclidean Real Set TauCeti.Manifold TauCeti.Real
open scoped ContDiff Interval Topology

/-! ### 1. Minkowski space `𝔼₁ⁿ` and `𝔼₁³` -/

/-- Lorentzian sign vector `(-1, 1, ..., 1)` of index `1` on `Fin n → ℝ`. -/
def minkowskiSign (n : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then -1 else 1

theorem minkowskiSign_def (n : ℕ) :
    minkowskiSign n = fun i : Fin n ↦ if (i : ℕ) = 0 then -1 else 1 := by rfl

@[simp, grind =] theorem minkowskiSign_apply (n : ℕ) (i : Fin n) :
    minkowskiSign n i = if (i : ℕ) = 0 then -1 else 1 := by rfl

/-- Causal sign-vector property `(minkowskiSign n i)^2 = 1` for every coordinate `i`. -/
theorem isCausalSignVec_minkowskiSign (n : ℕ) : IsCausalSignVec (minkowskiSign n) := by
  rw [isCausalSignVec_iff]
  intro i
  rw [minkowskiSign_apply]
  split_ifs <;> norm_num

/-- Lorentzian scalar product `⟨u, v⟩_L = -u₀ v₀ + u₁ v₁ + ⋯ + u_{n-1} v_{n-1}` on `Fin n → ℝ`,
built on `PseudoEuclidean.signedInner`. -/
def lorentzInner {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  signedInner (minkowskiSign n) u v

theorem lorentzInner_def {n : ℕ} (u v : Fin n → ℝ) :
    lorentzInner u v = signedInner (minkowskiSign n) u v := by rfl

@[simp, grind =] theorem lorentzInner_apply {n : ℕ} (u v : Fin n → ℝ) :
    lorentzInner u v = ∑ i : Fin n, (if (i : ℕ) = 0 then (-1 : ℝ) else 1) * u i * v i := by
  rw [lorentzInner_def, signedInner_apply]
  simp [minkowskiSign_apply]

/-- Lorentzian bilinear form on `Fin n → ℝ`, built on `PseudoEuclidean.signedBilinForm`. -/
def lorentzBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  signedBilinForm (minkowskiSign n)

theorem lorentzBilin_def (n : ℕ) : lorentzBilin n = signedBilinForm (minkowskiSign n) := by rfl

@[simp, grind =] theorem lorentzBilin_apply {n : ℕ} (u v : Fin n → ℝ) :
    lorentzBilin n u v = lorentzInner u v := by rfl

/-- Magnitude `|v| = √|⟨v, v⟩_L|` of a vector in `𝔼₁ⁿ`, built on `PseudoEuclidean.signedNorm`. -/
noncomputable def lorentzMag {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  signedNorm (minkowskiSign n) v

theorem lorentzMag_def {n : ℕ} (v : Fin n → ℝ) :
    lorentzMag v = signedNorm (minkowskiSign n) v := by rfl

@[simp, grind =] theorem lorentzMag_apply {n : ℕ} (v : Fin n → ℝ) :
    lorentzMag v = √|lorentzInner v v| := by
  rw [lorentzMag_def, signedNorm_def, lorentzInner_def]

/-- Paper convention for space-like vectors in `𝔼₁ⁿ`: `⟨v, v⟩_L > 0` or `v = 0`. -/
def IsSpacelikeMinkowski {n : ℕ} (v : Fin n → ℝ) : Prop :=
  IsSpacelikeVec (lorentzBilin n) v ∨ v = 0

theorem isSpacelikeMinkowski_def {n : ℕ} (v : Fin n → ℝ) :
    IsSpacelikeMinkowski v = (IsSpacelikeVec (lorentzBilin n) v ∨ v = 0) := by rfl

@[simp, grind =] theorem isSpacelikeMinkowski_iff {n : ℕ} {v : Fin n → ℝ} :
    IsSpacelikeMinkowski v ↔ 0 < lorentzInner v v ∨ v = 0 := by
  rw [isSpacelikeMinkowski_def, isSpacelikeVec_iff, lorentzBilin_apply]

/-- Time-like vectors in `𝔼₁ⁿ`: `⟨v, v⟩_L < 0`. -/
def IsTimelikeMinkowski {n : ℕ} (v : Fin n → ℝ) : Prop :=
  IsTimelikeVec (lorentzBilin n) v

theorem isTimelikeMinkowski_def {n : ℕ} (v : Fin n → ℝ) :
    IsTimelikeMinkowski v = IsTimelikeVec (lorentzBilin n) v := by rfl

@[simp, grind =] theorem isTimelikeMinkowski_iff {n : ℕ} {v : Fin n → ℝ} :
    IsTimelikeMinkowski v ↔ lorentzInner v v < 0 := by
  rw [isTimelikeMinkowski_def, isTimelikeVec_iff, lorentzBilin_apply]

/-- Light-like (null) vectors in `𝔼₁ⁿ`: `⟨v, v⟩_L = 0` and `v ≠ 0`. -/
def IsLightlikeMinkowski {n : ℕ} (v : Fin n → ℝ) : Prop :=
  IsNullVec (lorentzBilin n) v ∧ v ≠ 0

theorem isLightlikeMinkowski_def {n : ℕ} (v : Fin n → ℝ) :
    IsLightlikeMinkowski v = (IsNullVec (lorentzBilin n) v ∧ v ≠ 0) := by rfl

@[grind =] theorem isLightlikeMinkowski_iff {n : ℕ} {v : Fin n → ℝ} :
    IsLightlikeMinkowski v ↔ lorentzInner v v = 0 ∧ v ≠ 0 := by
  rw [isLightlikeMinkowski_def, isNullVec_iff, lorentzBilin_apply]

/-- Paper convention for non-null vectors (termed "causal" in Section 2): time-like or
space-like. -/
def IsCausalPaperMinkowski {n : ℕ} (v : Fin n → ℝ) : Prop :=
  IsTimelikeMinkowski v ∨ IsSpacelikeMinkowski v

theorem isCausalPaperMinkowski_def {n : ℕ} (v : Fin n → ℝ) :
    IsCausalPaperMinkowski v = (IsTimelikeMinkowski v ∨ IsSpacelikeMinkowski v) := by rfl

@[simp, grind =] theorem isCausalPaperMinkowski_iff {n : ℕ} {v : Fin n → ℝ} :
    IsCausalPaperMinkowski v ↔ IsTimelikeMinkowski v ∨ IsSpacelikeMinkowski v := Iff.rfl

/-- Pseudo-plane `P(v, c) = {x ∈ 𝔼₁ⁿ | ⟨x, v⟩_L = c}` with pseudo-normal `v`. -/
def pseudoPlane {n : ℕ} (v : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | lorentzInner x v = c}

theorem pseudoPlane_def {n : ℕ} (v : Fin n → ℝ) (c : ℝ) :
    pseudoPlane v c = {x | lorentzInner x v = c} := by rfl

@[simp, grind =] theorem mem_pseudoPlane_iff {n : ℕ} {v x : Fin n → ℝ} {c : ℝ} :
    x ∈ pseudoPlane v c ↔ lorentzInner x v = c := Iff.rfl

/-- Hyperbolic space `H^{n-1}(c) = {x ∈ 𝔼₁ⁿ | ⟨x, x⟩_L = -c²}` in `𝔼₁ⁿ`. -/
def hyperbolicSpace (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  pseudoHyperbolicSphere (minkowskiSign n) 0 c

theorem hyperbolicSpace_def (n : ℕ) (c : ℝ) :
    hyperbolicSpace n c = pseudoHyperbolicSphere (minkowskiSign n) 0 c := by rfl

@[simp, grind =] theorem mem_hyperbolicSpace_iff {n : ℕ} {c : ℝ} {x : Fin n → ℝ} :
    x ∈ hyperbolicSpace n c ↔ lorentzInner x x = -(c ^ 2) := by
  rw [hyperbolicSpace_def, mem_pseudoHyperbolicSphere_iff, sub_zero, lorentzInner_def]

/-- de Sitter space `S^{n-1}_1(c) = {x ∈ 𝔼₁ⁿ | ⟨x, x⟩_L = c²}` in `𝔼₁ⁿ`. -/
def deSitterSpace (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  pseudoSphere (minkowskiSign n) 0 c

theorem deSitterSpace_def (n : ℕ) (c : ℝ) :
    deSitterSpace n c = pseudoSphere (minkowskiSign n) 0 c := by rfl

@[simp, grind =] theorem mem_deSitterSpace_iff {n : ℕ} {c : ℝ} {x : Fin n → ℝ} :
    x ∈ deSitterSpace n c ↔ lorentzInner x x = c ^ 2 := by
  rw [deSitterSpace_def, mem_pseudoSphere_iff, sub_zero, lorentzInner_def]

/-- Punctured light-cone `LC = {x ∈ 𝔼₁ⁿ \ {0} | ⟨x, x⟩_L = 0}` in `𝔼₁ⁿ`. -/
def lightCone (n : ℕ) : Set (Fin n → ℝ) :=
  {x | x ≠ 0 ∧ lorentzInner x x = 0}

theorem lightCone_def (n : ℕ) : lightCone n = {x | x ≠ 0 ∧ lorentzInner x x = 0} := by rfl

@[grind =] theorem mem_lightCone_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ lightCone n ↔ x ≠ 0 ∧ lorentzInner x x = 0 := Iff.rfl

/-- Three-dimensional Lorentzian sign vector `![-1, 1, 1]` on `Fin 3 → ℝ`. -/
def minkowski12Sign : Fin 3 → ℝ :=
  minkowskiSign 3

theorem minkowski12Sign_def : minkowski12Sign = minkowskiSign 3 := by rfl

@[simp, grind =] theorem minkowski12Sign_zero : minkowski12Sign 0 = -1 := by rfl
@[simp, grind =] theorem minkowski12Sign_one : minkowski12Sign 1 = 1 := by rfl
@[simp, grind =] theorem minkowski12Sign_two : minkowski12Sign 2 = 1 := by rfl

/-- Explicit `3`-vector constructor `vec3 x y z = ![x, y, z]` in `𝔼₁³`. -/
def vec3 (x y z : ℝ) : Fin 3 → ℝ :=
  ![x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = ![x, y, z] := by rfl

@[simp, grind =] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl
@[simp, grind =] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl
@[simp, grind =] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

/-- Lorentzian scalar product `-u₀ v₀ + u₁ v₁ + u₂ v₂` on `𝔼₁³ = Fin 3 → ℝ`. -/
def lorentzInner3 (u v : Fin 3 → ℝ) : ℝ :=
  lorentzInner u v

theorem lorentzInner3_def (u v : Fin 3 → ℝ) : lorentzInner3 u v = lorentzInner u v := by rfl

@[simp, grind =] theorem lorentzInner3_apply (u v : Fin 3 → ℝ) :
    lorentzInner3 u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [lorentzInner3_def, lorentzInner_apply, Fin.sum_univ_three]
  norm_num

/-- Pseudo-vector product `u ×_L v = (u₂ v₁ - u₁ v₂, u₂ v₀ - u₀ v₂, u₀ v₁ - u₁ v₀)` in `𝔼₁³`,
matching `PseudoEuclidean.signedCross3 minkowski12Sign v u`. -/
def lorentzCross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  signedCross3 minkowski12Sign v u

theorem lorentzCross3_def (u v : Fin 3 → ℝ) :
    lorentzCross3 u v = signedCross3 minkowski12Sign v u := by rfl

@[simp, grind =] theorem lorentzCross3_zero (u v : Fin 3 → ℝ) :
    lorentzCross3 u v 0 = u 2 * v 1 - u 1 * v 2 := by
  rw [lorentzCross3_def, signedCross3_apply_zero, minkowski12Sign_zero]
  ring

@[simp, grind =] theorem lorentzCross3_one (u v : Fin 3 → ℝ) :
    lorentzCross3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  rw [lorentzCross3_def, signedCross3_apply_one, minkowski12Sign_one]
  ring

@[simp, grind =] theorem lorentzCross3_two (u v : Fin 3 → ℝ) :
    lorentzCross3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  rw [lorentzCross3_def, signedCross3_apply_two, minkowski12Sign_two]
  ring

/-- Right half `LC* = {x ∈ 𝔼₁³ | 0 < x₀ ∧ ⟨x, x⟩_L = 0}` of the three-dimensional light-cone. -/
def rightLightCone : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ lorentzInner3 x x = 0}

theorem rightLightCone_def : rightLightCone = {x | 0 < x 0 ∧ lorentzInner3 x x = 0} := by rfl

@[grind =] theorem mem_rightLightCone_iff {x : Fin 3 → ℝ} :
    x ∈ rightLightCone ↔ 0 < x 0 ∧ lorentzInner3 x x = 0 := Iff.rfl

/-! ### 2. Frenet frames in `𝔼₁³` and spherical coordinates on `LC*` -/

/-- Case 1 Minkowski Frenet equations in `𝔼₁³` for a unit-speed curve `r` with non-null
principal normal (`⟨T_s, T_s⟩_L ≠ 0`) and causal indicators `η₁, η₂, η₃ ∈ {-1, 1}`. -/
structure HasMinkowskiFrenetCase1 (r T N B : ℝ → Fin 3 → ℝ) (κ τ : ℝ → ℝ)
    (η₁ η₂ η₃ : ℝ) : Prop where
  /-- Causal indicator `η₁ ∈ {-1, 1}` of `T`. -/
  sq_eta1 : η₁ ^ 2 = 1
  /-- Causal indicator `η₂ ∈ {-1, 1}` of `N`. -/
  sq_eta2 : η₂ ^ 2 = 1
  /-- Causal indicator `η₃ ∈ {-1, 1}` of `B`. -/
  sq_eta3 : η₃ ^ 2 = 1
  /-- Unit tangent relation `r' = T`. -/
  hasDerivAt_pos : ∀ s, HasDerivAt r (T s) s
  /-- Self-inner product `⟨T, T⟩_L = η₁`. -/
  inner_T_self : ∀ s, lorentzInner3 (T s) (T s) = η₁
  /-- Self-inner product `⟨N, N⟩_L = η₂`. -/
  inner_N_self : ∀ s, lorentzInner3 (N s) (N s) = η₂
  /-- Orthogonality `⟨T, N⟩_L = 0`. -/
  inner_T_N : ∀ s, lorentzInner3 (T s) (N s) = 0
  /-- Binormal definition `B = T ×_L N`. -/
  binormal_eq : ∀ s, B s = lorentzCross3 (T s) (N s)
  /-- Self-inner product `⟨B, B⟩_L = η₃`. -/
  inner_B_self : ∀ s, lorentzInner3 (B s) (B s) = η₃
  /-- First Frenet equation `T_s = κ N`. -/
  hasDerivAt_T : ∀ s, HasDerivAt T (κ s • N s) s
  /-- Second Frenet equation `N_s = (η₃ κ) T + τ B`. -/
  hasDerivAt_N : ∀ s, HasDerivAt N ((η₃ * κ s) • T s + τ s • B s) s
  /-- Third Frenet equation `B_s = (η₁ τ) N`. -/
  hasDerivAt_B : ∀ s, HasDerivAt B ((η₁ * τ s) • N s) s

/-- Case 2 Minkowski Frenet equations in `𝔼₁³` for a unit space-like curve `r` whose
acceleration `N = T_s` is light-like (`⟨T_s, T_s⟩_L = 0`, `N ≠ 0`) with null binormal `B`
satisfying `⟨N, B⟩_L = 1`. -/
structure HasMinkowskiFrenetCase2 (r T N B : ℝ → Fin 3 → ℝ) (τBar : ℝ → ℝ) : Prop where
  /-- Unit tangent relation `r' = T`. -/
  hasDerivAt_pos : ∀ s, HasDerivAt r (T s) s
  /-- Unit space-like tangent `⟨T, T⟩_L = 1`. -/
  inner_T_self : ∀ s, lorentzInner3 (T s) (T s) = 1
  /-- Null principal normal `⟨N, N⟩_L = 0`. -/
  inner_N_self : ∀ s, lorentzInner3 (N s) (N s) = 0
  /-- Null binormal `⟨B, B⟩_L = 0`. -/
  inner_B_self : ∀ s, lorentzInner3 (B s) (B s) = 0
  /-- Orthogonality `⟨T, N⟩_L = 0`. -/
  inner_T_N : ∀ s, lorentzInner3 (T s) (N s) = 0
  /-- Orthogonality `⟨T, B⟩_L = 0`. -/
  inner_T_B : ∀ s, lorentzInner3 (T s) (B s) = 0
  /-- Normalization `⟨N, B⟩_L = 1`. -/
  inner_N_B : ∀ s, lorentzInner3 (N s) (B s) = 1
  /-- First Frenet equation `T_s = N`. -/
  hasDerivAt_T : ∀ s, HasDerivAt T (N s) s
  /-- Second Frenet equation `N_s = τ̄ N`. -/
  hasDerivAt_N : ∀ s, HasDerivAt N (τBar s • N s) s
  /-- Third Frenet equation `B_s = -T - τ̄ B`. -/
  hasDerivAt_B : ∀ s, HasDerivAt B (-T s - τBar s • B s) s

/-- Light-cone Frenet-Serret equations on `LC*` in `𝔼₁³` with unit space-like tangent `T`,
unique complementary null normal `Y`, and light-cone curvature `k_g = ⟨r_{ss}, Y⟩_L`. -/
structure HasLightConeFrenet (r T Y : ℝ → Fin 3 → ℝ) (kg : ℝ → ℝ) : Prop where
  /-- The curve lies on `LC*`. -/
  mem_rightLightCone : ∀ s, r s ∈ rightLightCone
  /-- Unit space-like tangent `⟨T, T⟩_L = 1`. -/
  inner_T_self : ∀ s, lorentzInner3 (T s) (T s) = 1
  /-- Null normal `⟨Y, Y⟩_L = 0`. -/
  inner_Y_self : ∀ s, lorentzInner3 (Y s) (Y s) = 0
  /-- Orthogonality `⟨r, T⟩_L = 0`. -/
  inner_r_T : ∀ s, lorentzInner3 (r s) (T s) = 0
  /-- Orthogonality `⟨T, Y⟩_L = 0`. -/
  inner_T_Y : ∀ s, lorentzInner3 (T s) (Y s) = 0
  /-- Normalization `⟨r, Y⟩_L = 1`. -/
  inner_r_Y : ∀ s, lorentzInner3 (r s) (Y s) = 1
  /-- First light-cone Frenet equation `r_s = T`. -/
  hasDerivAt_r : ∀ s, HasDerivAt r (T s) s
  /-- Second light-cone Frenet equation `T_s = k_g r - Y`. -/
  hasDerivAt_T : ∀ s, HasDerivAt T (kg s • r s - Y s) s
  /-- Third light-cone Frenet equation `Y_s = -k_g T`. -/
  hasDerivAt_Y : ∀ s, HasDerivAt Y ((-kg s) • T s) s

/-- Spherical coordinate parametrization `(ψ, ψ cos θ, ψ sin θ)` of the right light-cone `LC*`. -/
noncomputable def lightConePolar (ψ θ : ℝ) : Fin 3 → ℝ :=
  vec3 ψ (ψ * cos θ) (ψ * sin θ)

theorem lightConePolar_def (ψ θ : ℝ) :
    lightConePolar ψ θ = vec3 ψ (ψ * cos θ) (ψ * sin θ) := by rfl

@[simp, grind =] theorem lightConePolar_zero (ψ θ : ℝ) : lightConePolar ψ θ 0 = ψ := by rfl
@[simp, grind =] theorem lightConePolar_one (ψ θ : ℝ) : lightConePolar ψ θ 1 = ψ * cos θ := by rfl
@[simp, grind =] theorem lightConePolar_two (ψ θ : ℝ) : lightConePolar ψ θ 2 = ψ * sin θ := by rfl

/-- Unit space-like tangent vector `T(θ)` of a polar graph `ψ = ψ(θ)` on `LC*`. -/
noncomputable def polarTangent (ψ : ℝ → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  (ψ θ)⁻¹ • vec3 (deriv ψ θ) (deriv ψ θ * cos θ - ψ θ * sin θ) (deriv ψ θ * sin θ + ψ θ * cos θ)

theorem polarTangent_def (ψ : ℝ → ℝ) (θ : ℝ) :
    polarTangent ψ θ =
      (ψ θ)⁻¹ • vec3 (deriv ψ θ) (deriv ψ θ * cos θ - ψ θ * sin θ)
        (deriv ψ θ * sin θ + ψ θ * cos θ) := by rfl

@[simp, grind =] theorem polarTangent_apply (ψ : ℝ → ℝ) (θ : ℝ) (i : Fin 3) :
    polarTangent ψ θ i =
      (ψ θ)⁻¹ * vec3 (deriv ψ θ) (deriv ψ θ * cos θ - ψ θ * sin θ)
        (deriv ψ θ * sin θ + ψ θ * cos θ) i := by rfl

/-- Null normal vector `Y(θ)` of a polar graph `ψ = ψ(θ)` on `LC*`. -/
noncomputable def polarNullNormal (ψ : ℝ → ℝ) (θ : ℝ) : Fin 3 → ℝ :=
  (2 * ψ θ)⁻¹ • vec3
    (-(1 + deriv ψ θ ^ 2 / ψ θ ^ 2))
    ((1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * cos θ + 2 * deriv ψ θ / ψ θ * sin θ)
    (-(2 * deriv ψ θ / ψ θ) * cos θ + (1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * sin θ)

theorem polarNullNormal_def (ψ : ℝ → ℝ) (θ : ℝ) :
    polarNullNormal ψ θ =
      (2 * ψ θ)⁻¹ • vec3
        (-(1 + deriv ψ θ ^ 2 / ψ θ ^ 2))
        ((1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * cos θ + 2 * deriv ψ θ / ψ θ * sin θ)
        (-(2 * deriv ψ θ / ψ θ) * cos θ + (1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * sin θ) := by rfl

@[simp, grind =] theorem polarNullNormal_apply (ψ : ℝ → ℝ) (θ : ℝ) (i : Fin 3) :
    polarNullNormal ψ θ i =
      (2 * ψ θ)⁻¹ * vec3
        (-(1 + deriv ψ θ ^ 2 / ψ θ ^ 2))
        ((1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * cos θ + 2 * deriv ψ θ / ψ θ * sin θ)
        (-(2 * deriv ψ θ / ψ θ) * cos θ + (1 - deriv ψ θ ^ 2 / ψ θ ^ 2) * sin θ) i := by rfl

/-- Light-cone curvature `k_g(θ) = -(ψ² + 3 ψ_θ² - 2 ψ_{θθ} ψ) / (2 ψ⁴)` of a polar graph
`ψ = ψ(θ)` on `LC*`. -/
noncomputable def polarCurvature (ψ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(ψ θ ^ 2 + 3 * deriv ψ θ ^ 2 - 2 * deriv (deriv ψ) θ * ψ θ) / (2 * ψ θ ^ 4)

theorem polarCurvature_def (ψ : ℝ → ℝ) (θ : ℝ) :
    polarCurvature ψ θ =
      -(ψ θ ^ 2 + 3 * deriv ψ θ ^ 2 - 2 * deriv (deriv ψ) θ * ψ θ) / (2 * ψ θ ^ 4) := by rfl

@[simp, grind =] theorem polarCurvature_apply (ψ : ℝ → ℝ) (θ : ℝ) :
    polarCurvature ψ θ =
      -(ψ θ ^ 2 + 3 * deriv ψ θ ^ 2 - 2 * deriv (deriv ψ) θ * ψ θ) / (2 * ψ θ ^ 4) := by rfl

/-! ### 3. Lorentz rotation matrices and Killing vector fields in `𝔼₁³` -/

/-- Elliptic Lorentz rotation matrix around the time-like `x`-axis `(1, 0, 0)` in `𝔼₁³`. -/
noncomputable def timelikeRotMatrix (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => cos w
    | 1, 2 => -sin w
    | 2, 0 => 0
    | 2, 1 => sin w
    | 2, 2 => cos w

theorem timelikeRotMatrix_def (w : ℝ) :
    timelikeRotMatrix w = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => cos w | 1, 2 => -sin w
      | 2, 0 => 0 | 2, 1 => sin w | 2, 2 => cos w := by rfl

@[simp, grind =] theorem timelikeRotMatrix_mulVec (w : ℝ) (v : Fin 3 → ℝ) :
    (timelikeRotMatrix w).mulVec v =
      vec3 (v 0) (cos w * v 1 - sin w * v 2) (sin w * v 1 + cos w * v 2) := by
  ext i
  fin_cases i <;>
    simp [timelikeRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Hyperbolic Lorentz boost matrix around the space-like `z`-axis `(0, 0, 1)` in `𝔼₁³`. -/
noncomputable def spacelikeRotMatrix (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => cosh w
    | 0, 1 => sinh w
    | 0, 2 => 0
    | 1, 0 => sinh w
    | 1, 1 => cosh w
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1

theorem spacelikeRotMatrix_def (w : ℝ) :
    spacelikeRotMatrix w = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => cosh w | 0, 1 => sinh w | 0, 2 => 0
      | 1, 0 => sinh w | 1, 1 => cosh w | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by rfl

@[simp, grind =] theorem spacelikeRotMatrix_mulVec (w : ℝ) (v : Fin 3 → ℝ) :
    (spacelikeRotMatrix w).mulVec v =
      vec3 (cosh w * v 0 + sinh w * v 1) (sinh w * v 0 + cosh w * v 1) (v 2) := by
  ext i
  fin_cases i <;>
    simp [spacelikeRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Parabolic Lorentz null-rotation matrix around the light-like axis `(1, 1, 0)` in `𝔼₁³`. -/
noncomputable def lightlikeRotMatrix (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + w ^ 2 / 2
    | 0, 1 => -(w ^ 2 / 2)
    | 0, 2 => w
    | 1, 0 => w ^ 2 / 2
    | 1, 1 => 1 - w ^ 2 / 2
    | 1, 2 => w
    | 2, 0 => w
    | 2, 1 => -w
    | 2, 2 => 1

theorem lightlikeRotMatrix_def (w : ℝ) :
    lightlikeRotMatrix w = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 + w ^ 2 / 2 | 0, 1 => -(w ^ 2 / 2) | 0, 2 => w
      | 1, 0 => w ^ 2 / 2 | 1, 1 => 1 - w ^ 2 / 2 | 1, 2 => w
      | 2, 0 => w | 2, 1 => -w | 2, 2 => 1 := by rfl

@[simp, grind =] theorem lightlikeRotMatrix_mulVec (w : ℝ) (v : Fin 3 → ℝ) :
    (lightlikeRotMatrix w).mulVec v =
      vec3 ((1 + w ^ 2 / 2) * v 0 - w ^ 2 / 2 * v 1 + w * v 2)
        (w ^ 2 / 2 * v 0 + (1 - w ^ 2 / 2) * v 1 + w * v 2)
        (w * v 0 - w * v 1 + v 2) := by
  ext i
  fin_cases i <;>
    simp [lightlikeRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Ambient Killing vector field `-z ∂_y + y ∂_z = (0, -p₂, p₁)` generating rotations around the
`x`-axis in `𝔼₁³`. -/
def killingTimelike (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 0 (-p 2) (p 1)

theorem killingTimelike_def (p : Fin 3 → ℝ) :
    killingTimelike p = vec3 0 (-p 2) (p 1) := by rfl

@[simp, grind =] theorem killingTimelike_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    killingTimelike p i = vec3 0 (-p 2) (p 1) i := by rfl

/-- Ambient Killing vector field `y ∂_x + x ∂_y = (p₁, p₀, 0)` generating boosts around the
`z`-axis in `𝔼₁³`. -/
def killingSpacelike (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (p 1) (p 0) 0

theorem killingSpacelike_def (p : Fin 3 → ℝ) :
    killingSpacelike p = vec3 (p 1) (p 0) 0 := by rfl

@[simp, grind =] theorem killingSpacelike_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    killingSpacelike p i = vec3 (p 1) (p 0) 0 i := by rfl

/-- Ambient Killing vector field `z ∂_x + z ∂_y + (x - y) ∂_z = (p₂, p₂, p₀ - p₁)` generating null
rotations around `(1, 1, 0)` in `𝔼₁³`. -/
def killingLightlike (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (p 2) (p 2) (p 0 - p 1)

theorem killingLightlike_def (p : Fin 3 → ℝ) :
    killingLightlike p = vec3 (p 2) (p 2) (p 0 - p 1) := by rfl

@[simp, grind =] theorem killingLightlike_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    killingLightlike p i = vec3 (p 2) (p 2) (p 0 - p 1) i := by rfl

/-- Pushforward `a • ∂_ψ + b • ∂_θ` of a tangent vector on `(0, ∞) × ℝ` under the polar map
`lightConePolar ψ θ = (ψ, ψ cos θ, ψ sin θ)` into `𝔼₁³`. -/
noncomputable def polarCoordVec (ψ θ a b : ℝ) : Fin 3 → ℝ :=
  a • vec3 1 (cos θ) (sin θ) + b • vec3 0 (-ψ * sin θ) (ψ * cos θ)

theorem polarCoordVec_def (ψ θ a b : ℝ) :
    polarCoordVec ψ θ a b =
      a • vec3 1 (cos θ) (sin θ) + b • vec3 0 (-ψ * sin θ) (ψ * cos θ) := by rfl

@[simp, grind =] theorem polarCoordVec_apply (ψ θ a b : ℝ) (i : Fin 3) :
    polarCoordVec ψ θ a b i =
      a * vec3 1 (cos θ) (sin θ) i + b * vec3 0 (-ψ * sin θ) (ψ * cos θ) i := by rfl

/-! ### 4. Evolution of curves, Harnack quantity, and KdV curvature flow on `LC*` -/

/-- Arc-length directional derivative `(∂_s f)(p, t) = (g(p, t))⁻¹ • ∂_p f(p, t)` along a curve
with speed function `g(p, t) > 0`. -/
noncomputable def arcDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ → E) (p t : ℝ) : E :=
  (g p t)⁻¹ • deriv (fun q ↦ f q t) p

theorem arcDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ → E) (p t : ℝ) :
    arcDeriv g f p t = (g p t)⁻¹ • deriv (fun q ↦ f q t) p := by rfl

@[simp, grind =] theorem arcDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ → E) (p t : ℝ) :
    arcDeriv g f p t = (g p t)⁻¹ • deriv (fun q ↦ f q t) p := by rfl

/-- Time-evolving family of smooth immersed space-like curves `r(p, t)` on `LC*` over a parameter
set `I ⊆ ℝ` and time set `J ⊆ ℝ`, evolving by `∂_t r = U r + W T` with speed `g > 0`, Frenet frame
`{r, T, Y}`, and light-cone curvature `k_g`. -/
structure IsLightConeCurveFlow (I J : Set ℝ) (r T Y : ℝ → ℝ → Fin 3 → ℝ)
    (g kg U W : ℝ → ℝ → ℝ) : Prop where
  /-- Smoothness of the position field `r` on `I ×ˢ J`. -/
  contDiffOn_r : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry r) (I ×ˢ J)
  /-- Smoothness of the tangent field `T` on `I ×ˢ J`. -/
  contDiffOn_T : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry T) (I ×ˢ J)
  /-- Smoothness of the null normal field `Y` on `I ×ˢ J`. -/
  contDiffOn_Y : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Y) (I ×ˢ J)
  /-- Smoothness of the speed `g` on `I ×ˢ J`. -/
  contDiffOn_g : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (I ×ˢ J)
  /-- Smoothness of the curvature `kg` on `I ×ˢ J`. -/
  contDiffOn_kg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry kg) (I ×ˢ J)
  /-- Smoothness of the radial potential `U` on `I ×ˢ J`. -/
  contDiffOn_U : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry U) (I ×ˢ J)
  /-- Smoothness of the tangential potential `W` on `I ×ˢ J`. -/
  contDiffOn_W : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry W) (I ×ˢ J)
  /-- The curve lies in `LC*` for `(p, t) ∈ I × J`. -/
  mem_cone : ∀ p ∈ I, ∀ t ∈ J, r p t ∈ rightLightCone
  /-- Strictly positive speed `g(p, t) > 0` (immersed condition). -/
  g_pos : ∀ p ∈ I, ∀ t ∈ J, 0 < g p t
  /-- Unit space-like tangent `⟨T, T⟩_L = 1`. -/
  inner_T_self : ∀ p ∈ I, ∀ t ∈ J, lorentzInner3 (T p t) (T p t) = 1
  /-- Null normal `⟨Y, Y⟩_L = 0`. -/
  inner_Y_self : ∀ p ∈ I, ∀ t ∈ J, lorentzInner3 (Y p t) (Y p t) = 0
  /-- Orthogonality `⟨r, T⟩_L = 0`. -/
  inner_r_T : ∀ p ∈ I, ∀ t ∈ J, lorentzInner3 (r p t) (T p t) = 0
  /-- Orthogonality `⟨T, Y⟩_L = 0`. -/
  inner_T_Y : ∀ p ∈ I, ∀ t ∈ J, lorentzInner3 (T p t) (Y p t) = 0
  /-- Normalization `⟨r, Y⟩_L = 1`. -/
  inner_r_Y : ∀ p ∈ I, ∀ t ∈ J, lorentzInner3 (r p t) (Y p t) = 1
  /-- Spatial derivative `∂_p r = g T`. -/
  deriv_p_r : ∀ p ∈ I, ∀ t ∈ J, deriv (fun q ↦ r q t) p = g p t • T p t
  /-- Spatial Frenet equation `∂_p T = g (k_g r - Y)`. -/
  deriv_p_T : ∀ p ∈ I, ∀ t ∈ J, deriv (fun q ↦ T q t) p = g p t • (kg p t • r p t - Y p t)
  /-- Spatial Frenet equation `∂_p Y = -g k_g T`. -/
  deriv_p_Y : ∀ p ∈ I, ∀ t ∈ J, deriv (fun q ↦ Y q t) p = (-(g p t * kg p t)) • T p t
  /-- Curve flow equation `∂_t r = U r + W T`. -/
  deriv_t_r : ∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ r p τ) t = U p t • r p t + W p t • T p t

/-- Infinitesimal metric and curvature preservation along a curve on `LC*`: a vector field
`J = U r + W T` preserves both arc-length speed (`g_t = 0`) and light-cone curvature
(`(k_g)_t = 0`) along the flow `∂_t r = J`. -/
def PreservesMetricAndCurvature (I J : Set ℝ) (g kg : ℝ → ℝ → ℝ) : Prop :=
  (∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ g p τ) t = 0) ∧
    (∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ kg p τ) t = 0)

theorem preservesMetricAndCurvature_def (I J : Set ℝ) (g kg : ℝ → ℝ → ℝ) :
    PreservesMetricAndCurvature I J g kg =
      ((∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ g p τ) t = 0) ∧
        (∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ kg p τ) t = 0)) := by rfl

@[grind =] theorem preservesMetricAndCurvature_iff {I J : Set ℝ} {g kg : ℝ → ℝ → ℝ} :
    PreservesMetricAndCurvature I J g kg ↔
      (∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ g p τ) t = 0) ∧
        (∀ p ∈ I, ∀ t ∈ J, deriv (fun τ ↦ kg p τ) t = 0) := Iff.rfl

/-- Closed immersed curve solution of the geometric heat flow `∂_t r = k_g r` (`U = k_g`, `W = 0`)
on `LC*`, parameterized periodically on `AddCircle L` (`L > 0`) over `[t₀, T_max)` via its
`L`-periodic
universal-cover lift on `ℝ`. -/
structure IsClosedLightConeHeatFlow (L t₀ T_max : ℝ) (r T Y : ℝ → ℝ → Fin 3 → ℝ)
    (g kg : ℝ → ℝ → ℝ) : Prop where
  /-- Positive spatial period `L > 0` defining `AddCircle L`. -/
  period_pos : 0 < L
  /-- Nonempty time interval `t₀ < T_max`. -/
  time_lt : t₀ < T_max
  /-- Underlying curve flow `∂_t r = k_g r` on `ℝ × [t₀, T_max)`. -/
  flow : IsLightConeCurveFlow univ (Ico t₀ T_max) r T Y g kg kg (fun _ _ ↦ 0)
  /-- Spatial `L`-periodicity of the curve `r(p + L, t) = r(p, t)` (so `r` descends to
  `AddCircle L`). -/
  periodic_r : ∀ t ∈ Ico t₀ T_max, Function.Periodic (fun p ↦ r p t) L
  /-- Spatial `L`-periodicity of the speed `g(p + L, t) = g(p, t)`. -/
  periodic_g : ∀ t ∈ Ico t₀ T_max, Function.Periodic (fun p ↦ g p t) L
  /-- Spatial `L`-periodicity of the curvature `kg(p + L, t) = kg(p, t)`. -/
  periodic_kg : ∀ t ∈ Ico t₀ T_max, Function.Periodic (fun p ↦ kg p t) L

/-- Li-Yau Harnack quantity `Q = k_{ss} / k - k_s² / k² + k` for `k = -k_g` along a curve flow
with speed `g`. -/
noncomputable def harnackQuantity (g k : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  arcDeriv g (arcDeriv g k) p t / k p t - arcDeriv g k p t ^ 2 / k p t ^ 2 + k p t

theorem harnackQuantity_def (g k : ℝ → ℝ → ℝ) (p t : ℝ) :
    harnackQuantity g k p t =
      arcDeriv g (arcDeriv g k) p t / k p t - arcDeriv g k p t ^ 2 / k p t ^ 2 + k p t := by rfl

@[simp, grind =] theorem harnackQuantity_apply (g k : ℝ → ℝ → ℝ) (p t : ℝ) :
    harnackQuantity g k p t =
      arcDeriv g (arcDeriv g k) p t / k p t - arcDeriv g k p t ^ 2 / k p t ^ 2 + k p t := by rfl

/-- Differential Li-Yau Harnack expression `k_t - k_s² / k - k² + k / (2 (t - t₀))` for `k = -k_g`
under the light-cone heat flow. -/
noncomputable def harnackDifferential (g k : ℝ → ℝ → ℝ) (t₀ p t : ℝ) : ℝ :=
  deriv (fun τ ↦ k p τ) t - arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 +
    k p t / (2 * (t - t₀))

theorem harnackDifferential_def (g k : ℝ → ℝ → ℝ) (t₀ p t : ℝ) :
    harnackDifferential g k t₀ p t =
      deriv (fun τ ↦ k p τ) t - arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 +
        k p t / (2 * (t - t₀)) := by rfl

@[simp, grind =] theorem harnackDifferential_apply (g k : ℝ → ℝ → ℝ) (t₀ p t : ℝ) :
    harnackDifferential g k t₀ p t =
      deriv (fun τ ↦ k p τ) t - arcDeriv g k p t ^ 2 / k p t - k p t ^ 2 +
        k p t / (2 * (t - t₀)) := by rfl

/-- Third-order non-stretching centro-affine curvature flow `∂_t r = (k_g)_s r - k_g T` on `LC*`. -/
def IsThirdOrderCurvatureFlow (I J : Set ℝ) (r T Y : ℝ → ℝ → Fin 3 → ℝ)
    (g kg : ℝ → ℝ → ℝ) : Prop :=
  IsLightConeCurveFlow I J r T Y g kg (arcDeriv g kg) (fun p t ↦ -kg p t)

theorem isThirdOrderCurvatureFlow_def (I J : Set ℝ) (r T Y : ℝ → ℝ → Fin 3 → ℝ)
    (g kg : ℝ → ℝ → ℝ) :
    IsThirdOrderCurvatureFlow I J r T Y g kg =
      IsLightConeCurveFlow I J r T Y g kg (arcDeriv g kg) (fun p t ↦ -kg p t) := by rfl

@[simp, grind =] theorem isThirdOrderCurvatureFlow_iff {I J : Set ℝ}
    {r T Y : ℝ → ℝ → Fin 3 → ℝ} {g kg : ℝ → ℝ → ℝ} :
    IsThirdOrderCurvatureFlow I J r T Y g kg ↔
      IsLightConeCurveFlow I J r T Y g kg (arcDeriv g kg) (fun p t ↦ -kg p t) := Iff.rfl

/-! ### 5. Depressed cubic roots, Jacobi `sn²` solitons, progression angle, and nonlinear ODEs -/

/-- Stationary KdV soliton equations `(k_g)_{ss} - (3/2) k_g² + λ/2 = 0` and
`((k_g)_s)² - k_g³ + λ k_g + μ = 0` for the curvature `k_g(s)` of a third-order flow soliton. -/
def SatisfiesSolitonCurvatureODE (kg : ℝ → ℝ) (lam μ : ℝ) : Prop :=
  ContDiff ℝ 2 kg ∧
    (∀ s, deriv (deriv kg) s - (3 / 2 : ℝ) * kg s ^ 2 + lam / 2 = 0) ∧
    (∀ s, deriv kg s ^ 2 - kg s ^ 3 + lam * kg s + μ = 0)

theorem satisfiesSolitonCurvatureODE_def (kg : ℝ → ℝ) (lam μ : ℝ) :
    SatisfiesSolitonCurvatureODE kg lam μ =
      (ContDiff ℝ 2 kg ∧
        (∀ s, deriv (deriv kg) s - (3 / 2 : ℝ) * kg s ^ 2 + lam / 2 = 0) ∧
        (∀ s, deriv kg s ^ 2 - kg s ^ 3 + lam * kg s + μ = 0)) := by rfl

@[grind =] theorem satisfiesSolitonCurvatureODE_iff {kg : ℝ → ℝ} {lam μ : ℝ} :
    SatisfiesSolitonCurvatureODE kg lam μ ↔
      ContDiff ℝ 2 kg ∧
        (∀ s, deriv (deriv kg) s - (3 / 2 : ℝ) * kg s ^ 2 + lam / 2 = 0) ∧
        (∀ s, deriv kg s ^ 2 - kg s ^ 3 + lam * kg s + μ = 0) := Iff.rfl

/-- Strict three-real-root discriminant condition `λ > 3 (μ / 2)^{2/3}`, written canonically via
`(μ / 2)²` as `3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) < λ` so it is well-defined for all `μ ∈ ℝ`
(positive, zero, and negative). -/
def HasThreeRealCubicRoots (lam μ : ℝ) : Prop :=
  3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) < lam

theorem hasThreeRealCubicRoots_def (lam μ : ℝ) :
    HasThreeRealCubicRoots lam μ = (3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) < lam) := by rfl

@[simp, grind =] theorem hasThreeRealCubicRoots_iff {lam μ : ℝ} :
    HasThreeRealCubicRoots lam μ ↔ 3 * ((μ / 2) ^ 2) ^ (1 / 3 : ℝ) < lam := Iff.rfl

/-- Trigonometric angle `θ(λ, μ) = arccos(-(μ / 2) (3 / λ)^{3/2})` parameterizing the three real
roots of `x³ - λ x - μ = 0`. -/
noncomputable def cubicAngle (lam μ : ℝ) : ℝ :=
  arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ))

theorem cubicAngle_def (lam μ : ℝ) :
    cubicAngle lam μ = arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) := by rfl

@[simp, grind =] theorem cubicAngle_apply (lam μ : ℝ) :
    cubicAngle lam μ = arccos (-(μ / 2) * (3 / lam) ^ (3 / 2 : ℝ)) := by rfl

/-- Smallest real root `x₁ = -(2 √(3 λ) / 3) cos(θ / 3)` of `x³ - λ x - μ = 0`. -/
noncomputable def cubicRoot1 (lam μ : ℝ) : ℝ :=
  -(2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3)

theorem cubicRoot1_def (lam μ : ℝ) :
    cubicRoot1 lam μ = -(2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3) := by rfl

@[simp, grind =] theorem cubicRoot1_apply (lam μ : ℝ) :
    cubicRoot1 lam μ = -(2 * √(3 * lam) / 3) * cos (cubicAngle lam μ / 3) := by rfl

/-- Middle real root `x₂ = (2 √(3 λ) / 3) cos((θ + π) / 3)` of `x³ - λ x - μ = 0`. -/
noncomputable def cubicRoot2 (lam μ : ℝ) : ℝ :=
  (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ + π) / 3)

theorem cubicRoot2_def (lam μ : ℝ) :
    cubicRoot2 lam μ = (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ + π) / 3) := by rfl

@[simp, grind =] theorem cubicRoot2_apply (lam μ : ℝ) :
    cubicRoot2 lam μ = (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ + π) / 3) := by rfl

/-- Largest real root `x₃ = (2 √(3 λ) / 3) cos((θ - π) / 3)` of `x³ - λ x - μ = 0`. -/
noncomputable def cubicRoot3 (lam μ : ℝ) : ℝ :=
  (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3)

theorem cubicRoot3_def (lam μ : ℝ) :
    cubicRoot3 lam μ = (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3) := by rfl

@[simp, grind =] theorem cubicRoot3_apply (lam μ : ℝ) :
    cubicRoot3 lam μ = (2 * √(3 * lam) / 3) * cos ((cubicAngle lam μ - π) / 3) := by rfl

/-- Jacobi elliptic sine-squared profile
`f(s) = x₁ + (x₂ - x₁) sn²((√(x₃ - x₁) / 2) s, √((x₂ - x₁) / (x₃ - x₁)))` built on
`TauCeti.Real.jacobiSn` (where `jacobiSn k u` takes modulus `k` first and argument `u`
second). -/
noncomputable def jacobiSolitonCurvature (x₁ x₂ x₃ s : ℝ) : ℝ :=
  x₁ + (x₂ - x₁) * jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) ^ 2

theorem jacobiSolitonCurvature_def (x₁ x₂ x₃ s : ℝ) :
    jacobiSolitonCurvature x₁ x₂ x₃ s =
      x₁ + (x₂ - x₁) * jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) ^ 2 := by rfl

@[simp, grind =] theorem jacobiSolitonCurvature_apply (x₁ x₂ x₃ s : ℝ) :
    jacobiSolitonCurvature x₁ x₂ x₃ s =
      x₁ + (x₂ - x₁) * jacobiSn (√((x₂ - x₁) / (x₃ - x₁))) (√(x₃ - x₁) / 2 * s) ^ 2 := by rfl

/-- Fundamental arc-length period `T = (4 / √(x₃ - x₁)) K(√((x₂ - x₁) / (x₃ - x₁)))` of the
Jacobi `sn²` soliton curvature, built on `TauCeti.Real.legendreK`. -/
noncomputable def solitonPeriod (x₁ x₂ x₃ : ℝ) : ℝ :=
  4 / √(x₃ - x₁) * legendreK (√((x₂ - x₁) / (x₃ - x₁)))

theorem solitonPeriod_def (x₁ x₂ x₃ : ℝ) :
    solitonPeriod x₁ x₂ x₃ = 4 / √(x₃ - x₁) * legendreK (√((x₂ - x₁) / (x₃ - x₁))) := by rfl

@[simp, grind =] theorem solitonPeriod_apply (x₁ x₂ x₃ : ℝ) :
    solitonPeriod x₁ x₂ x₃ = 4 / √(x₃ - x₁) * legendreK (√((x₂ - x₁) / (x₃ - x₁))) := by rfl

/-- Progression angle `Λ^Θ(λ, μ) = -2 √μ ∫_{x₁}^{x₂} (x √(x³ - λ x - μ))⁻¹ dx` over one curvature
period when `μ > 0` and `λ > 3 (μ / 2)^{2/3}`. -/
noncomputable def progressionAngle (lam μ : ℝ) : ℝ :=
  -2 * √μ * ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ,
    1 / (x * √(x ^ 3 - lam * x - μ))

theorem progressionAngle_def (lam μ : ℝ) :
    progressionAngle lam μ =
      -2 * √μ * ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ,
        1 / (x * √(x ^ 3 - lam * x - μ)) := by rfl

@[simp, grind =] theorem progressionAngle_apply (lam μ : ℝ) :
    progressionAngle lam μ =
      -2 * √μ * ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ,
        1 / (x * √(x ^ 3 - lam * x - μ)) := by rfl

/-- Second-order nonlinear soliton profile ODE `ψ_{ss} - (ψ_s² + 1) / (2 ψ) - f(s) ψ = 0` for a
positive `C²` function `ψ : ℝ → ℝ` on `LC*`. -/
def SatisfiesSolitonPsiODE (f ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ (∀ s, 0 < ψ s) ∧
    ∀ s, deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s) - f s * ψ s = 0

theorem satisfiesSolitonPsiODE_def (f ψ : ℝ → ℝ) :
    SatisfiesSolitonPsiODE f ψ =
      (ContDiff ℝ 2 ψ ∧ (∀ s, 0 < ψ s) ∧
        ∀ s, deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s) - f s * ψ s = 0) := by rfl

@[grind =] theorem satisfiesSolitonPsiODE_iff {f ψ : ℝ → ℝ} :
    SatisfiesSolitonPsiODE f ψ ↔
      ContDiff ℝ 2 ψ ∧ (∀ s, 0 < ψ s) ∧
        ∀ s, deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s) - f s * ψ s = 0 := Iff.rfl

/-- Polar-angle second-order nonlinear ODE
`2 ψ_{θθ} ψ - 3 ψ_θ² - 2 ψ⁵ (-c₁ + c₂ cos θ + c₃ sin θ) - ψ² = 0` for `ψ(θ) > 0`. -/
def SatisfiesPolarSolitonODE (c₁ c₂ c₃ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧ (∀ θ, 0 < ψ θ) ∧
    ∀ θ, 2 * deriv (deriv ψ) θ * ψ θ - 3 * deriv ψ θ ^ 2 -
      2 * ψ θ ^ 5 * (-c₁ + c₂ * cos θ + c₃ * sin θ) - ψ θ ^ 2 = 0

theorem satisfiesPolarSolitonODE_def (c₁ c₂ c₃ : ℝ) (ψ : ℝ → ℝ) :
    SatisfiesPolarSolitonODE c₁ c₂ c₃ ψ =
      (ContDiff ℝ 2 ψ ∧ (∀ θ, 0 < ψ θ) ∧
        ∀ θ, 2 * deriv (deriv ψ) θ * ψ θ - 3 * deriv ψ θ ^ 2 -
          2 * ψ θ ^ 5 * (-c₁ + c₂ * cos θ + c₃ * sin θ) - ψ θ ^ 2 = 0) := by rfl

@[grind =] theorem satisfiesPolarSolitonODE_iff {c₁ c₂ c₃ : ℝ} {ψ : ℝ → ℝ} :
    SatisfiesPolarSolitonODE c₁ c₂ c₃ ψ ↔
      ContDiff ℝ 2 ψ ∧ (∀ θ, 0 < ψ θ) ∧
        ∀ θ, 2 * deriv (deriv ψ) θ * ψ θ - 3 * deriv ψ θ ^ 2 -
          2 * ψ θ ^ 5 * (-c₁ + c₂ * cos θ + c₃ * sin θ) - ψ θ ^ 2 = 0 := Iff.rfl

/-- Transformed nonlinear second-order ODE
`u_{θθ} + (2 u⁵)⁻¹ (-c₁ + c₂ cos θ + c₃ sin θ) + u / 4 = 0` obtained via `ψ = u⁻²` for a positive
`C²` function `u : ℝ → ℝ`. -/
def SatisfiesTransformedUODE (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∀ θ, 0 < u θ) ∧
    ∀ θ, deriv (deriv u) θ + (-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5) + u θ / 4 = 0

theorem satisfiesTransformedUODE_def (c₁ c₂ c₃ : ℝ) (u : ℝ → ℝ) :
    SatisfiesTransformedUODE c₁ c₂ c₃ u =
      (ContDiff ℝ 2 u ∧ (∀ θ, 0 < u θ) ∧
        ∀ θ, deriv (deriv u) θ + (-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5) + u θ / 4 = 0) :=
  by rfl

@[grind =] theorem satisfiesTransformedUODE_iff {c₁ c₂ c₃ : ℝ} {u : ℝ → ℝ} :
    SatisfiesTransformedUODE c₁ c₂ c₃ u ↔
      ContDiff ℝ 2 u ∧ (∀ θ, 0 < u θ) ∧
        ∀ θ, deriv (deriv u) θ + (-c₁ + c₂ * cos θ + c₃ * sin θ) / (2 * u θ ^ 5) + u θ / 4 = 0 :=
  Iff.rfl

/-- Unit-speed curve `r : ℝ → Fin 3 → ℝ` on `LC*` that is a soliton of the third-order curvature
flow `∂_t r = (k_g)_s r - k_g T`: it admits a light-cone Frenet frame `{r, T, Y}` with smooth
curvature `k_g` and an ambient Minkowski Killing field `v ×_L ·` (`v ∈ 𝔼₁³`) whose restriction
along `r` equals the soliton velocity `(k_g)_s r - k_g T`. -/
structure IsLightConeSolitonCurve (r T Y : ℝ → Fin 3 → ℝ) (kg : ℝ → ℝ) : Prop where
  /-- Smoothness of `r`. -/
  contDiff_r : ContDiff ℝ (⊤ : ℕ∞) r
  /-- Smoothness of `T`. -/
  contDiff_T : ContDiff ℝ (⊤ : ℕ∞) T
  /-- Smoothness of `Y`. -/
  contDiff_Y : ContDiff ℝ (⊤ : ℕ∞) Y
  /-- Smoothness of `kg`. -/
  contDiff_kg : ContDiff ℝ (⊤ : ℕ∞) kg
  /-- Light-cone Frenet equations along `r`. -/
  frenet : HasLightConeFrenet r T Y kg
  /-- Existence of an ambient Lorentzian Killing generator `v ∈ 𝔼₁³` (`J(x) = v ×_L x`) matching
  the third-order flow velocity `(k_g)_s r - k_g T` along `r` (including `v = 0` for stationary
  constant-curvature planar curves). -/
  exists_axis : ∃ v : Fin 3 → ℝ, ∀ s,
    deriv kg s • r s - kg s • T s = lorentzCross3 v (r s)

/-- Polar representation `(ψ(s), ψ(s) cos θ(s), ψ(s) sin θ(s))` of a unit-speed curve `r` on `LC*`
with positive orientation `dθ/ds = 1 / ψ(s)`. -/
structure HasPolarLift (r : ℝ → Fin 3 → ℝ) (ψ θ : ℝ → ℝ) : Prop where
  /-- Smoothness of radial coordinate `ψ`. -/
  contDiff_ψ : ContDiff ℝ (⊤ : ℕ∞) ψ
  /-- Smoothness of angular coordinate `θ`. -/
  contDiff_θ : ContDiff ℝ (⊤ : ℕ∞) θ
  /-- Positivity `ψ(s) > 0`. -/
  ψ_pos : ∀ s, 0 < ψ s
  /-- Coordinate representation `r(s) = (ψ(s), ψ(s) cos θ(s), ψ(s) sin θ(s))`. -/
  eq_polar : ∀ s, r s = lightConePolar (ψ s) (θ s)
  /-- Positive angular orientation `θ'(s) = (ψ(s))⁻¹`. -/
  hasDerivAt_θ : ∀ s, HasDerivAt θ ((ψ s)⁻¹) s

/-- Closed unit-speed soliton on `LC*`: `r` is `L`-periodic (`L > 0`, descending to `AddCircle L`)
with polar lift `(ψ, θ)`. Its rotation index is the integer `p ≥ 1` such that
`θ(s + L) - θ(s) = 2 π p` over one full traversal `L` of the closed curve. -/
structure IsClosedLightConeSoliton (L : ℝ) (r T Y : ℝ → Fin 3 → ℝ)
    (kg ψ θ : ℝ → ℝ) : Prop where
  /-- Positive total curve length `L > 0`. -/
  length_pos : 0 < L
  /-- Soliton structure on `LC*`. -/
  soliton : IsLightConeSolitonCurve r T Y kg
  /-- Polar coordinate lift `(ψ, θ)` with `θ' = ψ⁻¹`. -/
  polar : HasPolarLift r ψ θ
  /-- Closure of the curve `r(s + L) = r(s)` on `LC*` (descending to `AddCircle L`). -/
  periodic_r : Function.Periodic r L
  /-- Primitivity of `L`: `L` is the minimal positive period of `r`. -/
  minimal_period_r : ∀ L' : ℝ, 0 < L' → Function.Periodic r L' → L ≤ L'

end Papers.arxiv_2502_06035
