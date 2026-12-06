module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The $\mathbb{CP}^{N-1}$ Model: Multiplets, Covariant Derivatives, EOM, and Stress Tensor

This module formalizes the foundational field-theoretic setup of Section 2.1 of Ferko, Galli,
Huang, and Tartaglino-Mazzucchelli
(`arXiv:2509.05081v1`):

1. Two-dimensional Euclidean spacetime `Spacetime2D` and $N$-component complex scalar multiplets
   `Multiplet N`, together with coordinate partial derivatives `coordDeriv` and their
   differentiation rules (linearity, scalar/product rules, inner-product Leibniz rule, and Schwarz
   symmetry `coordDeriv_comm`).
2. The unit constraint `IsUnitMultiplet` ($|\phi|^2 = 1$), normalization `normalizeMultiplet`,
   manifestly Hermitian pseudo-gauge field `pseudoGaugeField`, covariant derivatives `covDeriv` and
   `covDerivAlong`, explicit coupling-$g$ derivative `gaugedDeriv`, and orthogonality
   $\phi^\dagger D_\mu \phi = 0$.
3. The raw and compact $\mathbb{CP}^{N-1}$ Lagrangians (`cpnLagrangianRaw`, `cpnLagrangian`),
   Lagrange-multiplier formulation `cpnConstrainedLagrangian`, derivation of the equation of
   motion `cpnEOM` from `cpnConstrainedEOM` by fixing $\lambda = |D_\mu \phi|^2$, and the
   symmetric traceless stress-energy tensor `cpnStressTensor`.

## Source correspondence

Corresponds to Section 2.1 (lines 780–838) of
`current_draft.tex`.
-/

public section

open Set Complex
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

/-- Two-dimensional Euclidean worldsheet coordinates $(x^0, x^1)$. -/
abbrev Spacetime2D := EuclideanSpace ℝ (Fin 2)

/-- Complex $N$-component scalar multiplet target space $\mathbb{C}^N$. -/
abbrev Multiplet (N : ℕ) := EuclideanSpace ℂ (Fin N)

/-! ### 1. Coordinate derivatives and multiplet calculus -/

section MultipletCalculus

variable {N : ℕ}

/-- Coordinate partial derivative $\partial_\mu f(x)$ in direction $\mu \in \{0, 1\}$. -/
def coordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 2) (f : Spacetime2D → F) (x : Spacetime2D) : F :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

theorem coordDeriv_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 2) (f : Spacetime2D → F) (x : Spacetime2D) :
    coordDeriv μ f x = fderiv ℝ f x (EuclideanSpace.single μ 1) := by rfl

theorem coordDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (μ : Fin 2) (x : Spacetime2D) :
    coordDeriv μ (fun _ ↦ c) x = 0 := by
  simp [coordDeriv_def]

theorem coordDeriv_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ f y + g y) x = coordDeriv μ f x + coordDeriv μ g x := by
  simp only [coordDeriv_def, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply]

theorem coordDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ f y - g y) x = coordDeriv μ f x - coordDeriv μ g x := by
  simp only [coordDeriv_def, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply]

theorem coordDeriv_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime2D → F} {x : Spacetime2D} (μ : Fin 2) :
    coordDeriv μ (fun y ↦ -f y) x = -coordDeriv μ f x := by
  simp only [coordDeriv_def, fderiv_fun_neg, neg_apply]

theorem coordDeriv_const_smul {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] (c : 𝕜) {f : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ c • f y) x = c • coordDeriv μ f x := by
  have h := (hf.hasFDerivAt.const_smul c).fderiv
  change (fderiv ℝ (fun y ↦ c • f y) x) (EuclideanSpace.single μ 1) = _
  rw [show (fun y ↦ c • f y) = (c • f) from rfl, h]
  simp [coordDeriv_def]

theorem coordDeriv_smul_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : Spacetime2D → ℂ} {f : Spacetime2D → F} {x : Spacetime2D}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ c y • f y) x =
      coordDeriv μ c x • f x + c x • coordDeriv μ f x := by
  have h := (hc.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  change (fderiv ℝ (fun y ↦ c y • f y) x) (EuclideanSpace.single μ 1) = _
  rw [show (fun y ↦ c y • f y) = (c • f) from rfl, h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, coordDeriv_def, add_comm]

theorem coordDeriv_smul_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : Spacetime2D → ℝ} {f : Spacetime2D → F} {x : Spacetime2D}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ c y • f y) x =
      coordDeriv μ c x • f x + c x • coordDeriv μ f x := by
  have h := (hc.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  change (fderiv ℝ (fun y ↦ c y • f y) x) (EuclideanSpace.single μ 1) = _
  rw [show (fun y ↦ c y • f y) = (c • f) from rfl, h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, coordDeriv_def, add_comm]

theorem coordDeriv_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {a b : Spacetime2D → 𝕜} {x : Spacetime2D}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ a y * b y) x =
      coordDeriv μ a x * b x + a x * coordDeriv μ b x := by
  have h := (ha.hasFDerivAt.mul hb.hasFDerivAt).fderiv
  change (fderiv ℝ (fun y ↦ a y * b y) x) (EuclideanSpace.single μ 1) = _
  rw [show (fun y ↦ a y * b y) = (a * b) from rfl, h]
  simp [coordDeriv_def, add_comm, mul_comm]

theorem differentiableAt_coordDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime2D → F} {x : Spacetime2D} (hf : ContDiffAt ℝ 2 f x) (μ : Fin 2) :
    DifferentiableAt ℝ (coordDeriv μ f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  exact hfd.clm_apply (differentiableAt_const _)

theorem coordDeriv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime2D → F} {x : Spacetime2D} (hf : ContDiffAt ℝ 2 f x) (μ ν : Fin 2) :
    coordDeriv μ (coordDeriv ν f) x = coordDeriv ν (coordDeriv μ f) x := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h0 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single ν 1) x)).fderiv
  have h1 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single μ 1) x)).fderiv
  change (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single ν 1)) x)
      (EuclideanSpace.single μ 1) =
    (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single μ 1)) x)
      (EuclideanSpace.single ν 1)
  rw [h0, h1]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add]
  exact (hs.eq (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1)).symm

private lemma differentiableAt_multiplet_coord {u : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : DifferentiableAt ℝ u x) (i : Fin N) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp x hu

theorem differentiableAt_multiplet_inner {u v : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ inner ℂ (u y) (v y)) x := by
  have hfun : (fun y ↦ inner ℂ (u y) (v y)) =
      fun y ↦ ∑ i : Fin N, star (u y i) * v y i := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply (𝕜 := ℂ), Complex.star_def]
    ring
  rw [hfun]
  refine DifferentiableAt.fun_sum fun i _ ↦ ?_
  have hui := differentiableAt_multiplet_coord hu i
  have hvi := differentiableAt_multiplet_coord hv i
  exact (Complex.conjCLE.differentiableAt.comp x hui).mul hvi

theorem coordDeriv_multiplet_inner {u v : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (μ : Fin 2) :
    coordDeriv μ (fun y ↦ inner ℂ (u y) (v y)) x =
      inner ℂ (coordDeriv μ u x) (v x) + inner ℂ (u x) (coordDeriv μ v x) := by
  have hfun : (fun y ↦ inner ℂ (u y) (v y)) =
      fun y ↦ ∑ i : Fin N, star (u y i) * v y i := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply (𝕜 := ℂ), Complex.star_def]
    ring
  have hdterm : ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ star (u y i) * v y i) x := fun i ↦
    (Complex.conjCLE.differentiableAt.comp x (differentiableAt_multiplet_coord hu i)).mul
      (differentiableAt_multiplet_coord hv i)
  have hsum : coordDeriv μ (fun y ↦ ∑ i : Fin N, star (u y i) * v y i) x =
      ∑ i : Fin N, coordDeriv μ (fun y ↦ star (u y i) * v y i) x := by
    simp only [coordDeriv_def, fderiv_fun_sum fun i _ ↦ hdterm i, sum_apply]
  rw [hfun, hsum, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hui := differentiableAt_multiplet_coord hu i
  have hvi := differentiableAt_multiplet_coord hv i
  have hcu : DifferentiableAt ℝ (fun y ↦ star (u y i)) x :=
    Complex.conjCLE.differentiableAt.comp x hui
  rw [coordDeriv_mul hcu hvi μ]
  have hp : ∀ w : Spacetime2D → Multiplet N, DifferentiableAt ℝ w x →
      coordDeriv μ (fun y ↦ w y i) x = coordDeriv μ w x i := by
    intro w hw
    have hcomp : HasFDerivAt (fun y ↦ w y i)
        (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp (fderiv ℝ w x)) x :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp x hw.hasFDerivAt
    rw [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have hcp : coordDeriv μ (fun y ↦ star (u y i)) x = star (coordDeriv μ u x i) := by
    have hcomp : HasFDerivAt (fun y ↦ star (u y i))
        (Complex.conjCLE.toContinuousLinearMap.comp
          (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp (fderiv ℝ u x))) x :=
      Complex.conjCLE.hasFDerivAt.comp x
        (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp x hu.hasFDerivAt)
    rw [coordDeriv_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [hp v hv, hcp]
  simp only [RCLike.inner_apply]
  change (starRingEnd ℂ) (coordDeriv μ u x i) * v x i +
      (starRingEnd ℂ) (u x i) * coordDeriv μ v x i =
    v x i * (starRingEnd ℂ) (coordDeriv μ u x i) +
      coordDeriv μ v x i * (starRingEnd ℂ) (u x i)
  ring

theorem inner_multiplet_self {N : ℕ} (v : Multiplet N) :
    inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

end MultipletCalculus

/-! ### 2. Unit multiplets, pseudo-gauge field, covariant derivatives, and EOM -/

section MultipletModel

variable {N : ℕ}

/-- Unit constraint $|\phi(x)|^2 = 1$ on $U \subseteq \mathbb{R}^2$. -/
def IsUnitMultiplet (φ : Spacetime2D → Multiplet N) (U : Set Spacetime2D) : Prop :=
  ∀ x ∈ U, ‖φ x‖ ^ 2 = 1

theorem isUnitMultiplet_iff (φ : Spacetime2D → Multiplet N) (U : Set Spacetime2D) :
    IsUnitMultiplet φ U ↔ ∀ x ∈ U, ‖φ x‖ ^ 2 = 1 := Iff.rfl

/-- Normalization map $\phi = f / |f|$ producing a unit multiplet where $f \neq 0$. -/
def normalizeMultiplet (f : Spacetime2D → Multiplet N) (x : Spacetime2D) : Multiplet N :=
  (‖f x‖⁻¹ : ℂ) • f x

theorem normalizeMultiplet_def (f : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    normalizeMultiplet f x = (‖f x‖⁻¹ : ℂ) • f x := by rfl

/-- Normalized multiplets have unit squared norm wherever $f(x) \neq 0$. -/
theorem norm_sq_normalizeMultiplet {f : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hf : f x ≠ 0) : ‖normalizeMultiplet f x‖ ^ 2 = 1 := by
  rw [normalizeMultiplet_def, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf), one_pow]

/-- Pseudo-gauge field $A_\mu = \frac{i}{2g}((\partial_\mu \phi^\dagger)\phi -
\phi^\dagger(\partial_\mu \phi))$. -/
def pseudoGaugeField (g : ℝ) (μ : Fin 2) (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) : ℂ :=
  (Complex.I / (2 * (g : ℂ))) *
    (inner ℂ (coordDeriv μ φ x) (φ x) - inner ℂ (φ x) (coordDeriv μ φ x))

theorem pseudoGaugeField_def (g : ℝ) (μ : Fin 2) (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    pseudoGaugeField g μ φ x =
      (Complex.I / (2 * (g : ℂ))) *
        (inner ℂ (coordDeriv μ φ x) (φ x) - inner ℂ (φ x) (coordDeriv μ φ x)) := by rfl

/-- Gauge covariant derivative $D_\mu \phi = \partial_\mu \phi - (\phi^\dagger \partial_\mu \phi)
\phi$. -/
def covDeriv (μ : Fin 2) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Multiplet N :=
  coordDeriv μ φ x - inner ℂ (φ x) (coordDeriv μ φ x) • φ x

theorem covDeriv_def (μ : Fin 2) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDeriv μ φ x = coordDeriv μ φ x - inner ℂ (φ x) (coordDeriv μ φ x) • φ x := by rfl

/-- Gauge covariant derivative $D_\mu \psi = \partial_\mu \psi - (\phi^\dagger \partial_\mu \phi)
\psi$ of a general multiplet $\psi$ along $\phi$. -/
def covDerivAlong (φ : Spacetime2D → Multiplet N) (μ : Fin 2)
    (ψ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Multiplet N :=
  coordDeriv μ ψ x - inner ℂ (φ x) (coordDeriv μ φ x) • ψ x

theorem covDerivAlong_def (φ : Spacetime2D → Multiplet N) (μ : Fin 2)
    (ψ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivAlong φ μ ψ x = coordDeriv μ ψ x - inner ℂ (φ x) (coordDeriv μ φ x) • ψ x := by
  rfl

/-- Explicit coupling-$g$ gauge covariant derivative $\partial_\mu \psi - i g A_\mu(\phi)\psi$. -/
def gaugedDeriv (g : ℝ) (μ : Fin 2) (φ ψ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) : Multiplet N :=
  coordDeriv μ ψ x - (Complex.I * (g : ℂ) * pseudoGaugeField g μ φ x) • ψ x

theorem gaugedDeriv_def (g : ℝ) (μ : Fin 2) (φ ψ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    gaugedDeriv g μ φ ψ x =
      coordDeriv μ ψ x - (Complex.I * (g : ℂ) * pseudoGaugeField g μ φ x) • ψ x := by rfl

/-- Differentiating $|\phi|^2 = 1$ shows $\mathrm{Re}(\phi^\dagger \partial_\mu \phi) = 0$. -/
theorem re_inner_multiplet_coordDeriv_eq_zero {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    (inner ℂ (φ x) (coordDeriv μ φ x)).re = 0 := by
  have hev : ∀ᶠ y in 𝓝 x, inner ℂ (φ y) (φ y) = (1 : ℂ) :=
    hunit.mono fun y hy ↦ by rw [inner_multiplet_self, hy, Complex.ofReal_one]
  have hdz : coordDeriv μ (fun y ↦ inner ℂ (φ y) (φ y)) x = 0 := by
    rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hev]
    simp [(hasFDerivAt_const (1 : ℂ) x).fderiv]
  rw [coordDeriv_multiplet_inner hφ hφ μ, ← inner_conj_symm (coordDeriv μ φ x) (φ x)] at hdz
  have hre := congrArg Complex.re hdz
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- On a unit multiplet, $(\partial_\mu \phi^\dagger)\phi = -\phi^\dagger(\partial_\mu \phi)$. -/
theorem inner_coordDeriv_multiplet_eq_neg {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (μ : Fin 2) :
    inner ℂ (coordDeriv μ φ x) (φ x) = -inner ℂ (φ x) (coordDeriv μ φ x) := by
  have hre := re_inner_multiplet_coordDeriv_eq_zero hφ hunit μ
  rw [← inner_conj_symm (coordDeriv μ φ x) (φ x)]
  apply Complex.ext
  · rw [Complex.conj_re, Complex.neg_re, hre, neg_zero]
  · rw [Complex.conj_im, Complex.neg_im]

/-- For any coupling $g \neq 0$ on a unit multiplet, `gaugedDeriv` agrees with `covDerivAlong`. -/
theorem gaugedDeriv_eq_covDerivAlong {g : ℝ} (hg : g ≠ 0) {φ ψ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (μ : Fin 2) :
    gaugedDeriv g μ φ ψ x = covDerivAlong φ μ ψ x := by
  rw [gaugedDeriv_def, covDerivAlong_def, pseudoGaugeField_def,
    inner_coordDeriv_multiplet_eq_neg hφ hunit μ]
  have hg' : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  congr 2
  calc
    Complex.I * (g : ℂ) * ((Complex.I / (2 * (g : ℂ))) *
        (-inner ℂ (φ x) (coordDeriv μ φ x) - inner ℂ (φ x) (coordDeriv μ φ x)))
      = -(Complex.I ^ 2) * ((g : ℂ) / (g : ℂ)) * inner ℂ (φ x) (coordDeriv μ φ x) := by ring
    _ = inner ℂ (φ x) (coordDeriv μ φ x) := by
        rw [Complex.I_sq, div_self hg']; ring

/-- Orthogonality $\phi^\dagger (D_\mu \phi) = 0$ (Eq. (2.8)). -/
theorem inner_multiplet_covDeriv {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hunit : ‖φ x‖ ^ 2 = 1) (μ : Fin 2) :
    inner ℂ (φ x) (covDeriv μ φ x) = 0 := by
  rw [covDeriv_def, inner_sub_right, inner_smul_right, inner_multiplet_self, hunit,
    Complex.ofReal_one, mul_one, sub_self]

/-- Symmetrized orthogonality $(D_\mu \phi)^\dagger \phi = 0$ (Eq. (2.8)). -/
theorem inner_covDeriv_multiplet {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hunit : ‖φ x‖ ^ 2 = 1) (μ : Fin 2) :
    inner ℂ (covDeriv μ φ x) (φ x) = 0 := by
  rw [← inner_conj_symm, inner_multiplet_covDeriv hunit μ, map_zero]

/-- Raw $\mathbb{CP}^{N-1}$ Lagrangian $\mathcal{L} = (\partial^\mu \phi^\dagger)(\partial_\mu \phi)
+ \phi^\dagger(\partial^\mu \phi)\phi^\dagger(\partial_\mu \phi)$ (Eq. (2.1)). -/
def cpnLagrangianRaw (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℝ :=
  ∑ μ : Fin 2, (‖coordDeriv μ φ x‖ ^ 2 + (inner ℂ (φ x) (coordDeriv μ φ x) ^ 2).re)

theorem cpnLagrangianRaw_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLagrangianRaw φ x =
      ∑ μ : Fin 2, (‖coordDeriv μ φ x‖ ^ 2 + (inner ℂ (φ x) (coordDeriv μ φ x) ^ 2).re) := by
  rfl

/-- Compact $\mathbb{CP}^{N-1}$ Lagrangian $\mathcal{L} = |D_\mu \phi|^2$ (Eq. (2.7)). -/
def cpnLagrangian (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℝ :=
  ∑ μ : Fin 2, ‖covDeriv μ φ x‖ ^ 2

theorem cpnLagrangian_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLagrangian φ x = ∑ μ : Fin 2, ‖covDeriv μ φ x‖ ^ 2 := by rfl

/-- Constrained $\mathbb{CP}^{N-1}$ Lagrangian with Lagrange multiplier $\lambda$ (Eq. (2.9)). -/
def cpnConstrainedLagrangian (φ : Spacetime2D → Multiplet N) (lam : Spacetime2D → ℝ)
    (x : Spacetime2D) : ℝ :=
  cpnLagrangian φ x - lam x * (‖φ x‖ ^ 2 - 1)

theorem cpnConstrainedLagrangian_def (φ : Spacetime2D → Multiplet N) (lam : Spacetime2D → ℝ)
    (x : Spacetime2D) :
    cpnConstrainedLagrangian φ lam x = cpnLagrangian φ x - lam x * (‖φ x‖ ^ 2 - 1) := by rfl

/-- Equivalence of Eqs. (2.1) and (2.7) on unit multiplets: `cpnLagrangianRaw = cpnLagrangian`. -/
theorem cpnLagrangianRaw_eq_cpnLagrangian {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnLagrangianRaw φ x = cpnLagrangian φ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [cpnLagrangianRaw_def, cpnLagrangian_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [covDeriv_def]
  set c := inner ℂ (φ x) (coordDeriv μ φ x)
  have hnsq : ((‖coordDeriv μ φ x - c • φ x‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (coordDeriv μ φ x - c • φ x) (coordDeriv μ φ x - c • φ x) :=
    (inner_multiplet_self _).symm
  have hexp : inner ℂ (coordDeriv μ φ x - c • φ x) (coordDeriv μ φ x - c • φ x) =
      ((‖coordDeriv μ φ x‖ ^ 2 : ℝ) : ℂ) + c ^ 2 := by
    have hconj : starRingEnd ℂ c = -c := by
      rw [inner_conj_symm]
      exact inner_coordDeriv_multiplet_eq_neg hφ hunit μ
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_multiplet_self, inner_multiplet_self, hx,
      Complex.ofReal_one, inner_coordDeriv_multiplet_eq_neg hφ hunit μ]
    have hcdef : inner ℂ (φ x) (coordDeriv μ φ x) = c := rfl
    rw [hcdef, hconj]
    ring
  have hre_eq := congrArg Complex.re (hnsq.trans hexp)
  simp only [Complex.ofReal_re, Complex.add_re] at hre_eq
  linarith

/-- Constrained Euler-Lagrange equation $D^2 \phi + \lambda \phi = 0$ prior to solving for
$\lambda$. -/
def cpnConstrainedEOM (φ : Spacetime2D → Multiplet N) (lam : Spacetime2D → ℝ)
    (x : Spacetime2D) : Prop :=
  ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (lam x : ℂ) • φ x = 0

theorem cpnConstrainedEOM_def (φ : Spacetime2D → Multiplet N) (lam : Spacetime2D → ℝ)
    (x : Spacetime2D) :
    cpnConstrainedEOM φ lam x ↔
      ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (lam x : ℂ) • φ x = 0 := Iff.rfl

/-- Equation of motion $D^2 \phi + |D_\mu \phi|^2 \phi = 0$ of the $\mathbb{CP}^{N-1}$ model
(Eq. (2.10)). -/
def cpnEOM (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Prop :=
  ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (cpnLagrangian φ x : ℂ) • φ x = 0

theorem cpnEOM_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnEOM φ x ↔
      ∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x + (cpnLagrangian φ x : ℂ) • φ x = 0 :=
  Iff.rfl

/-- Inner product identity $\phi^\dagger (D^2 \phi) = -|D_\mu \phi|^2$ on unit multiplets. -/
theorem inner_multiplet_covDerivSq {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    inner ℂ (φ x) (∑ μ : Fin 2, covDerivAlong φ μ (covDeriv μ φ) x) =
      -(cpnLagrangian φ x : ℂ) := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hd2 : ∀ μ : Fin 2, DifferentiableAt ℝ (covDeriv μ φ) x := fun μ ↦
    (differentiableAt_coordDeriv hφ μ).sub
      ((differentiableAt_multiplet_inner hφx (differentiableAt_coordDeriv hφ μ)).smul hφx)
  rw [inner_sum, cpnLagrangian_def]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hzero_ev : ∀ᶠ y in 𝓝 x, inner ℂ (φ y) (covDeriv μ φ y) = 0 :=
    hunit.mono fun y hy ↦ inner_multiplet_covDeriv hy μ
  have hdz : coordDeriv μ (fun y ↦ inner ℂ (φ y) (covDeriv μ φ y)) x = 0 := by
    rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hzero_ev]
    simp [(hasFDerivAt_const (0 : ℂ) x).fderiv]
  rw [coordDeriv_multiplet_inner hφx (hd2 μ) μ] at hdz
  have h1 : inner ℂ (φ x) (covDerivAlong φ μ (covDeriv μ φ) x) =
      inner ℂ (φ x) (coordDeriv μ (covDeriv μ φ) x) := by
    rw [covDerivAlong_def, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx μ, mul_zero, sub_zero]
  have h2 : inner ℂ (coordDeriv μ φ x) (covDeriv μ φ x) = (‖covDeriv μ φ x‖ : ℂ) ^ 2 := by
    have hc : coordDeriv μ φ x = covDeriv μ φ x + inner ℂ (φ x) (coordDeriv μ φ x) • φ x := by
      rw [covDeriv_def]; abel
    rw [hc, inner_add_left, inner_smul_left, inner_multiplet_covDeriv hx μ, mul_zero, add_zero]
    exact inner_self_eq_norm_sq_to_K _
  rw [h2] at hdz
  rw [h1]
  exact eq_neg_of_add_eq_zero_right hdz

/-- Under the unit constraint, `cpnConstrainedEOM` uniquely fixes the Lagrange multiplier
$\lambda = \mathcal{L} = |D_\mu \phi|^2$ and reduces to `cpnEOM` (Eqs. (2.9)–(2.10)). -/
theorem cpnConstrainedEOM_iff_cpnEOM {φ : Spacetime2D → Multiplet N} {lam : Spacetime2D → ℝ}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnConstrainedEOM φ lam x ↔ lam x = cpnLagrangian φ x ∧ cpnEOM φ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  constructor
  · intro h
    have hin := congrArg (inner ℂ (φ x)) h
    rw [inner_zero_right, inner_add_right, inner_smul_right, inner_multiplet_covDerivSq hφ hunit,
      inner_multiplet_self, hx, Complex.ofReal_one, mul_one] at hin
    have hlam : lam x = cpnLagrangian φ x := by
      have hre := congrArg Complex.re hin
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    refine ⟨hlam, ?_⟩
    rw [cpnEOM_def, ← hlam]
    exact h
  · rintro ⟨hlam, heom⟩
    rw [cpnConstrainedEOM_def, hlam]
    exact heom

/-- Energy-momentum tensor $T_{\mu\nu} = (D_\mu \phi)^\dagger (D_\nu \phi) +
(D_\nu \phi)^\dagger (D_\mu \phi) - \delta_{\mu\nu} |D_\alpha \phi|^2$ (Eq. (2.11)). -/
def cpnStressTensor (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) (μ ν : Fin 2) : ℝ :=
  2 * (inner ℂ (covDeriv μ φ x) (covDeriv ν φ x)).re -
    if μ = ν then cpnLagrangian φ x else 0

theorem cpnStressTensor_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) (μ ν : Fin 2) :
    cpnStressTensor φ x μ ν =
      2 * (inner ℂ (covDeriv μ φ x) (covDeriv ν φ x)).re -
        if μ = ν then cpnLagrangian φ x else 0 := by rfl

theorem cpnStressTensor_symm (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) (μ ν : Fin 2) :
    cpnStressTensor φ x μ ν = cpnStressTensor φ x ν μ := by
  simp only [cpnStressTensor_def, eq_comm]
  congr 1
  rw [← inner_conj_symm (covDeriv ν φ x) (covDeriv μ φ x), Complex.conj_re]

theorem cpnStressTensor_trace (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensor φ x 0 0 + cpnStressTensor φ x 1 1 = 0 := by
  simp only [cpnStressTensor_def, ↓reduceIte, inner_multiplet_self, Complex.ofReal_re,
    cpnLagrangian_def, Fin.sum_univ_two]
  ring

end MultipletModel

end

end Papers.arxiv_2509_05081
