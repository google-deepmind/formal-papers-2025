module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kreider, Peter J. Thomas, Yao Li,
   "Artificial neural network solver for Fokker-Planck and Koopman eigenfunctions",
   arXiv:2508.20339 (v1), https://arxiv.org/abs/2508.20339. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Diffusion Covariance, Coordinate Derivatives, and Fokker–Planck / SKO Operators

Formalizes the differential operators and ellipticity hypotheses for smooth Itô diffusions on
$\Omega \subseteq \mathbb{R}^n$ (`arXiv:2508.20339v1`, `sub1.tex` `\label{sec: ml : math prelim}`):
`diffusionCov`, `IsSmoothItoSystem`, `coordDeriv`, `coordDerivC`, `forwardOp`, `backwardOp`,
`forwardOpC`, and `backwardOpC`, including $C^k$/$C^r$ regularity, bridge to
`ProbabilityTheory.multivariateDiffusionGenerator`, real/imaginary splits, conjugation, and
linearity (expanding the vector shorthand $-\sum_i \partial_{x_i}[\mathbf{f}\rho]$ of
`\eqref{eq: math prelims : forward_equation}` componentwise as $-\sum_i \partial_{x_i}[f_i \rho]$).

## Formalization Notes

None for the differential operator definitions in Section 2 (`sub1.tex`, lines 130–163).
-/

public section

namespace Papers.arxiv_2508_20339

open Matrix Set Filter Topology
open scoped ContDiff

section DiffusionTensorAndSmoothItoSystem
variable {n m : ℕ}

section DiffusionCov
variable (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)

/-- Diffusion covariance matrix $g(x) g(x)^T \in \mathbb{R}^{n \times n}$ at $x$. -/
noncomputable def diffusionCov (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  g x * (g x)ᵀ

/-- Function-level definitional equation for `diffusionCov`. -/
lemma diffusionCov_def : diffusionCov g = fun x ↦ g x * (g x)ᵀ := by rfl

/-- Pointwise evaluation of `diffusionCov`. -/
@[simp, grind =] lemma diffusionCov_apply (x : EuclideanSpace ℝ (Fin n)) :
    diffusionCov g x = g x * (g x)ᵀ := by rfl

/-- Symmetry of the diffusion covariance matrix `diffusionCov g x`. -/
lemma isSymm_diffusionCov (x : EuclideanSpace ℝ (Fin n)) : (diffusionCov g x).IsSymm := by
  rw [diffusionCov_apply, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `diffusionCov g x`. -/
lemma posSemidef_diffusionCov (x : EuclideanSpace ℝ (Fin n)) : (diffusionCov g x).PosSemidef := by
  rw [diffusionCov_apply]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (g x)

/-- Nonsingularity of `diffusionCov g x` is equivalent to positive definiteness. -/
theorem isUnit_diffusionCov_iff_posDef (x : EuclideanSpace ℝ (Fin n)) :
    IsUnit (diffusionCov g x) ↔ (diffusionCov g x).PosDef :=
  (posSemidef_diffusionCov g x).posDef_iff_isUnit.symm

/-- Nonsingularity of `diffusionCov g x` is equivalent to injectivity of `(g x)ᵀ.mulVec`. -/
theorem isUnit_diffusionCov_iff_injective_transpose (x : EuclideanSpace ℝ (Fin n)) :
    IsUnit (diffusionCov g x) ↔ Function.Injective (g x)ᵀ.mulVec := by
  refine ⟨fun h v₁ v₂ hv ↦ ?_, fun h ↦ (isUnit_diffusionCov_iff_posDef g x).mpr ?_⟩
  · apply Matrix.mulVec_injective_iff_isUnit.mpr h
    rw [diffusionCov_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv]
  · simpa [diffusionCov_apply, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (g x)ᵀ h
end DiffusionCov

private lemma diffusionCov_entry_eq
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    (fun y ↦ diffusionCov g y i j) = fun y ↦ ∑ k : Fin m, g y i k * g y j k :=
  funext fun y ↦ by simp [diffusionCov_apply, Matrix.mul_apply]

/-- Entrywise $C^r$ regularity at $x$ of `diffusionCov g`. -/
theorem contDiffAt_diffusionCov_entry {r : ℕ∞ω}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, ContDiffAt ℝ r (fun y ↦ g y i j) x) (i j : Fin n) :
    ContDiffAt ℝ r (fun y ↦ diffusionCov g y i j) x := by
  rw [diffusionCov_entry_eq]; exact ContDiffAt.sum fun k _ ↦ (hg i k).mul (hg j k)

/-- Entrywise $C^r$ regularity on $\Omega$ of `diffusionCov g`. -/
theorem contDiffOn_diffusionCov_entry {r : ℕ∞ω}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hg : ∀ i j, ContDiffOn ℝ r (fun y ↦ g y i j) Ω) (i j : Fin n) :
    ContDiffOn ℝ r (fun y ↦ diffusionCov g y i j) Ω := by
  rw [diffusionCov_entry_eq]; exact ContDiffOn.sum fun k _ ↦ (hg i k).mul (hg j k)

section SmoothItoSystem
variable (Ω : Set (EuclideanSpace ℝ (Fin n)))
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)

/-- Elliptic $C^2$ Itô SDE system on $\Omega \subseteq \mathbb{R}^n$: drift $f$ and entries
$g_{ij}$ are $C^2$ on $\Omega$, and `diffusionCov g x` is nonsingular for all $x \in \Omega$. -/
def IsSmoothItoSystem : Prop :=
  ContDiffOn ℝ 2 f Ω ∧ (∀ i j, ContDiffOn ℝ 2 (fun x ↦ g x i j) Ω) ∧
    ∀ x ∈ Ω, IsUnit (diffusionCov g x)

/-- Definitional expansion of `IsSmoothItoSystem`. -/
lemma isSmoothItoSystem_def : IsSmoothItoSystem Ω f g = (ContDiffOn ℝ 2 f Ω ∧
    (∀ i j, ContDiffOn ℝ 2 (fun x ↦ g x i j) Ω) ∧ ∀ x ∈ Ω, IsUnit (diffusionCov g x)) := by rfl

/-- Characterization of `IsSmoothItoSystem`. -/
@[simp, grind =] lemma isSmoothItoSystem_iff : IsSmoothItoSystem Ω f g ↔ ContDiffOn ℝ 2 f Ω ∧
    (∀ i j, ContDiffOn ℝ 2 (fun x ↦ g x i j) Ω) ∧ ∀ x ∈ Ω, IsUnit (diffusionCov g x) := Iff.rfl
end SmoothItoSystem

/-- Positive definiteness of `diffusionCov g x` at $x \in \Omega$ for `IsSmoothItoSystem`. -/
lemma IsSmoothItoSystem.posDef {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    (h : IsSmoothItoSystem Ω f g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (diffusionCov g x).PosDef :=
  (isUnit_diffusionCov_iff_posDef g x).mp (((isSmoothItoSystem_iff Ω f g).mp h).2.2 x hx)

/-- Positive `Fin 2` witness: constant identity diffusion `g = 1` and linear restoring drift on
`Set.univ` satisfy `IsSmoothItoSystem`. -/
theorem isSmoothItoSystem_finTwo_id :
    IsSmoothItoSystem (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ -x) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isSmoothItoSystem_iff]
  exact ⟨contDiff_neg.contDiffOn, fun _ _ ↦ contDiff_const.contDiffOn, fun x _ ↦ by
    simp [diffusionCov_apply]⟩

/-- Negative `Fin 2` witness: rank-1 diagonal diffusion fails `IsSmoothItoSystem` on any
nonempty domain $\Omega$. -/
theorem not_isSmoothItoSystem_finTwo_rankOne {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω.Nonempty) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    ¬ IsSmoothItoSystem Ω f (fun _ ↦ Matrix.diagonal ![1, (0 : ℝ)]) := by
  rw [isSmoothItoSystem_iff]; rintro ⟨_, _, hu⟩; obtain ⟨x, hx⟩ := hΩ; have hunit := hu x hx
  have hcov : diffusionCov (fun _ ↦ Matrix.diagonal ![1, (0 : ℝ)]) x =
      Matrix.diagonal ![1, (0 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diffusionCov_apply, Matrix.mul_apply]
  rw [hcov, Matrix.isUnit_iff_isUnit_det] at hunit
  simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero] at hunit
  exact not_isUnit_zero hunit
end DiffusionTensorAndSmoothItoSystem

section CoordinateDerivatives
variable {n : ℕ}

/-- Real coordinate partial derivative $(\partial_i u)(x) = D u(x)(e_i)$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordDeriv (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Function-level definitional equation for `coordDeriv`. -/
lemma coordDeriv_def (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    coordDeriv i u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- Pointwise evaluation of `coordDeriv`. -/
@[simp, grind =] lemma coordDeriv_apply (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- Complex coordinate partial derivative $(\partial_i u)(x)$ via real and imaginary parts. -/
noncomputable def coordDerivC (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (coordDeriv i (fun y ↦ (u y).re) x : ℂ) +
    Complex.I * (coordDeriv i (fun y ↦ (u y).im) x : ℂ)

/-- Function-level definitional equation for `coordDerivC`. -/
lemma coordDerivC_def (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    coordDerivC i u = fun x ↦ (coordDeriv i (fun y ↦ (u y).re) x : ℂ) +
      Complex.I * (coordDeriv i (fun y ↦ (u y).im) x : ℂ) := by rfl

/-- Pointwise evaluation of `coordDerivC`. -/
@[simp, grind =] lemma coordDerivC_apply (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivC i u x = (coordDeriv i (fun y ↦ (u y).re) x : ℂ) +
      Complex.I * (coordDeriv i (fun y ↦ (u y).im) x : ℂ) := by rfl

/-- Real and imaginary decomposition of `coordDerivC`. -/
theorem coordDerivC_of_re_im (i : Fin n) (uR uI : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivC i (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) x =
      (coordDeriv i uR x : ℂ) + Complex.I * (coordDeriv i uI x : ℂ) := by
  rw [coordDerivC_apply,
    show (fun y ↦ ((uR y : ℂ) + Complex.I * (uI y : ℂ)).re) = uR from funext fun _ ↦ by simp,
    show (fun y ↦ ((uR y : ℂ) + Complex.I * (uI y : ℂ)).im) = uI from funext fun _ ↦ by simp]

/-- Compatibility of `coordDerivC` with real-valued functions embedded in `ℂ`. -/
lemma coordDerivC_ofReal (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivC i (fun y ↦ (u y : ℂ)) x = (coordDeriv i u x : ℂ) := by
  simp [coordDerivC_apply, coordDeriv_apply]

/-- Conjugate equivariance of `coordDerivC`. -/
lemma coordDerivC_conj (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivC i (star ∘ u) x = star (coordDerivC i u x) := by
  apply Complex.ext
  · simp [coordDerivC_apply]
  · simp only [coordDerivC_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.star_def, Complex.conj_im]
    rw [show (fun y ↦ ((starRingEnd ℂ ∘ u) y).im) = -(fun y ↦ (u y).im) from rfl]
    simp [coordDeriv_apply, fderiv_neg]

/-- Agreement of `coordDerivC` with `fderiv ℝ u x (EuclideanSpace.single i 1)` at any
`ℝ`-differentiable point $x$. -/
theorem coordDerivC_eq_fderiv (i : Fin n) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) :
    coordDerivC i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have hre : HasFDerivAt (fun y ↦ (u y).re) (Complex.reCLM.comp (fderiv ℝ u x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt
  have him : HasFDerivAt (fun y ↦ (u y).im) (Complex.imCLM.comp (fderiv ℝ u x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt
  apply Complex.ext <;> simp [coordDerivC_apply, coordDeriv_apply, hre.fderiv, him.fderiv]

/-- Additivity of `coordDerivC` at a point of `ℝ`-differentiability. -/
theorem coordDerivC_add (i : Fin n) {u v : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordDerivC i (u + v) x = coordDerivC i u x + coordDerivC i v x := by
  rw [coordDerivC_eq_fderiv i (hu.add hv), coordDerivC_eq_fderiv i hu,
    coordDerivC_eq_fderiv i hv, fderiv_add hu hv, add_apply]

/-- Complex scalar homogeneity of `coordDerivC` at a point of `ℝ`-differentiability. -/
theorem coordDerivC_smul (i : Fin n) (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ u x) :
    coordDerivC i (c • u) x = c * coordDerivC i u x := by
  have hsm := hu.hasFDerivAt.const_smul c
  rw [coordDerivC_eq_fderiv i hsm.differentiableAt, coordDerivC_eq_fderiv i hu, hsm.fderiv,
    smul_apply, smul_eq_mul]

/-- $C^k$ regularity at $x$ of `coordDerivC i u` when $u$ is $C^{k+1}$ at $x$. -/
theorem contDiffAt_coordDerivC {k : ℕ} (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) u x) :
    ContDiffAt ℝ (k : ℕ) (coordDerivC i u) x := by
  have hloc : coordDerivC i u =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact coordDerivC_eq_fderiv i (hy.differentiableAt (by simp))
  exact ((hu.fderiv_right (m := (k : ℕ)) le_rfl).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hloc

/-- $C^k$ regularity on an open set $\Omega$ of `coordDerivC i u` when $u$ is $C^{k+1}$ on
$\Omega$. -/
theorem contDiffOn_coordDerivC {k : ℕ} (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ (k + 1 : ℕ) u Ω) :
    ContDiffOn ℝ (k : ℕ) (coordDerivC i u) Ω :=
  fun _ hx ↦ (contDiffAt_coordDerivC i (hu.contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt
end CoordinateDerivatives

section ForwardAndBackwardOperators
variable {n m : ℕ}

private lemma contDiffAt_ofReal_comp {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 2 (fun y ↦ (u y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hu

private lemma differentiableAt_drift_mul
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hp : ContDiffAt ℝ 2 p x) (i : Fin n) :
    DifferentiableAt ℝ (fun y ↦ (f y i : ℂ) * p y) x :=
  (Complex.ofRealCLM.differentiableAt.comp x
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
      (hf.differentiableAt one_ne_zero))).mul (hp.differentiableAt (by decide))

private lemma mul_add_fn (a : EuclideanSpace ℝ (Fin n) → ℝ) (p q : EuclideanSpace ℝ (Fin n) → ℂ) :
    (fun y ↦ (a y : ℂ) * (p + q) y) =
      (fun y ↦ (a y : ℂ) * p y) + (fun y ↦ (a y : ℂ) * q y) :=
  funext fun y ↦ by simp [mul_add]

private lemma mul_smul_fn (a : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℂ)
    (p : EuclideanSpace ℝ (Fin n) → ℂ) :
    (fun y ↦ (a y : ℂ) * (c • p) y) = c • (fun y ↦ (a y : ℂ) * p y) :=
  funext fun y ↦ by simp [mul_left_comm]

private lemma ofReal_add_fn (u v : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun y ↦ ((u + v) y : ℂ)) = (fun y ↦ (u y : ℂ)) + (fun y ↦ (v y : ℂ)) :=
  funext fun y ↦ by simp

private lemma ofReal_smul_fn (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    (fun y ↦ ((c • u) y : ℂ)) = (c : ℂ) • (fun y ↦ (u y : ℂ)) :=
  funext fun y ↦ by simp [smul_eq_mul]

private lemma coordDerivC_coordDerivC_add (i j : Fin n)
    {u v : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    coordDerivC i (coordDerivC j (u + v)) x =
      coordDerivC i (coordDerivC j u) x + coordDerivC i (coordDerivC j v) x := by
  have hloc : coordDerivC j (u + v) =ᶠ[𝓝 x] coordDerivC j u + coordDerivC j v := by
    filter_upwards [(hu.eventually (by decide)).and (hv.eventually (by decide))] with y ⟨hu', hv'⟩
    exact coordDerivC_add j (hu'.differentiableAt (by decide)) (hv'.differentiableAt (by decide))
  have hcd_u := (contDiffAt_coordDerivC (k := 1) j hu).differentiableAt one_ne_zero
  have hcd_v := (contDiffAt_coordDerivC (k := 1) j hv).differentiableAt one_ne_zero
  rw [coordDerivC_eq_fderiv i ((hcd_u.add hcd_v).congr_of_eventuallyEq hloc), hloc.fderiv_eq,
    ← coordDerivC_eq_fderiv i (hcd_u.add hcd_v), coordDerivC_add i hcd_u hcd_v]

private lemma coordDerivC_coordDerivC_smul (i j : Fin n) (c : ℂ)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) :
    coordDerivC i (coordDerivC j (c • u)) x = c * coordDerivC i (coordDerivC j u) x := by
  have hloc : coordDerivC j (c • u) =ᶠ[𝓝 x] c • coordDerivC j u := by
    filter_upwards [hu.eventually (by decide)] with y hy
    exact coordDerivC_smul j c (hy.differentiableAt (by decide))
  have hcd_u := (contDiffAt_coordDerivC (k := 1) j hu).differentiableAt one_ne_zero
  rw [coordDerivC_eq_fderiv i ((hcd_u.const_smul c).congr_of_eventuallyEq hloc), hloc.fderiv_eq,
    ← coordDerivC_eq_fderiv i (hcd_u.const_smul c), coordDerivC_smul i c hcd_u]

section ExplicitCoefficients
variable (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
variable (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)

/-- Real Fokker–Planck forward operator $\mathcal{L}\rho$:
$-\sum_i \partial_i(f_i \rho) +
\frac{1}{2} \sum_{i,j} \partial_i \partial_j ((gg^T)_{ij}\rho)$. -/
noncomputable def forwardOp (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i, coordDeriv i (fun y ↦ f y i * ρ y) x +
    (1 / 2 : ℝ) * ∑ i, ∑ j, coordDeriv i (coordDeriv j (fun y ↦ diffusionCov g y i j * ρ y)) x

/-- Function-level definitional equation for `forwardOp`. -/
lemma forwardOp_def (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    forwardOp f g ρ = fun x ↦ -∑ i, coordDeriv i (fun y ↦ f y i * ρ y) x + (1 / 2 : ℝ) *
      ∑ i, ∑ j, coordDeriv i (coordDeriv j (fun y ↦ diffusionCov g y i j * ρ y)) x := by rfl

/-- Pointwise evaluation of `forwardOp`. -/
@[simp, grind =] lemma forwardOp_apply (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    forwardOp f g ρ x = -∑ i, coordDeriv i (fun y ↦ f y i * ρ y) x + (1 / 2 : ℝ) *
      ∑ i, ∑ j, coordDeriv i (coordDeriv j (fun y ↦ diffusionCov g y i j * ρ y)) x := by rfl

/-- Real backward stochastic Koopman generator $\mathcal{L}^\dagger u$:
$\sum_i f_i \partial_i u + \frac{1}{2} \sum_{i,j} (gg^T)_{ij} \partial_i \partial_j u$. -/
noncomputable def backwardOp (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, f x i * coordDeriv i u x +
    (1 / 2 : ℝ) * ∑ i, ∑ j, diffusionCov g x i j * coordDeriv i (coordDeriv j u) x

/-- Function-level definitional equation for `backwardOp`. -/
lemma backwardOp_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    backwardOp f g u = fun x ↦ ∑ i, f x i * coordDeriv i u x +
      (1 / 2 : ℝ) * ∑ i, ∑ j, diffusionCov g x i j * coordDeriv i (coordDeriv j u) x := by rfl

/-- Pointwise evaluation of `backwardOp`. -/
@[simp, grind =] lemma backwardOp_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    backwardOp f g u x = ∑ i, f x i * coordDeriv i u x +
      (1 / 2 : ℝ) * ∑ i, ∑ j, diffusionCov g x i j * coordDeriv i (coordDeriv j u) x := by rfl

/-- Complex-valued Fokker–Planck forward operator $\mathcal{L}$. -/
noncomputable def forwardOpC (p : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  -∑ i, coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x + (1 / 2 : ℂ) *
    ∑ i, ∑ j, coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x

/-- Function-level definitional equation for `forwardOpC`. -/
lemma forwardOpC_def (p : EuclideanSpace ℝ (Fin n) → ℂ) :
    forwardOpC f g p = fun x ↦ -∑ i, coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x + (1 / 2 : ℂ) *
      ∑ i, ∑ j, coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x := by
  rfl

/-- Pointwise evaluation of `forwardOpC`. -/
@[simp, grind =] lemma forwardOpC_apply (p : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    forwardOpC f g p x = -∑ i, coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x + (1 / 2 : ℂ) *
      ∑ i, ∑ j, coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x := by
  rfl

/-- Complex-valued backward stochastic Koopman generator $\mathcal{L}^\dagger$. -/
noncomputable def backwardOpC (q : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i, (f x i : ℂ) * coordDerivC i q x +
    (1 / 2 : ℂ) * ∑ i, ∑ j, (diffusionCov g x i j : ℂ) * coordDerivC i (coordDerivC j q) x

/-- Function-level definitional equation for `backwardOpC`. -/
lemma backwardOpC_def (q : EuclideanSpace ℝ (Fin n) → ℂ) :
    backwardOpC f g q = fun x ↦ ∑ i, (f x i : ℂ) * coordDerivC i q x +
      (1 / 2 : ℂ) * ∑ i, ∑ j, (diffusionCov g x i j : ℂ) * coordDerivC i (coordDerivC j q) x := by
  rfl

/-- Pointwise evaluation of `backwardOpC`. -/
@[simp, grind =] lemma backwardOpC_apply (q : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    backwardOpC f g q x = ∑ i, (f x i : ℂ) * coordDerivC i q x +
      (1 / 2 : ℂ) * ∑ i, ∑ j, (diffusionCov g x i j : ℂ) * coordDerivC i (coordDerivC j q) x := by
  rfl

private lemma coordDeriv_eq_coordPartial (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : Fin n → ℝ}
    (hu : DifferentiableAt ℝ u (WithLp.toLp 2 y)) :
    coordDeriv i u (WithLp.toLp 2 y) =
      ProbabilityTheory.coordPartial i (fun z ↦ u (WithLp.toLp 2 z)) y := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z ↦ u (WithLp.toLp 2 z))
      ((fderiv ℝ u (WithLp.toLp 2 y)).comp e) y :=
    hu.hasFDerivAt.comp y (PiLp.hasFDerivAt_toLp 2 y)
  have hsingle : e (Pi.single i 1) = EuclideanSpace.single i 1 := by
    ext j; simp [e, EuclideanSpace.equiv, PiLp.single_apply]
  rw [ProbabilityTheory.coordPartial_apply, hcomp.differentiableAt.lineDeriv_eq_fderiv,
    hcomp.fderiv, ContinuousLinearMap.comp_apply, hsingle, coordDeriv_apply]

/-- Exact bridge between `backwardOp` and `ProbabilityTheory.multivariateDiffusionGenerator` at
any $C^2$ point $x$. -/
theorem backwardOp_eq_multivariateDiffusionGenerator {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    backwardOp f g u x =
      ProbabilityTheory.multivariateDiffusionGenerator
        (fun y i ↦ f (WithLp.toLp 2 y) i) (fun y ↦ diffusionCov g (WithLp.toLp 2 y))
        (fun y ↦ u (WithLp.toLp 2 y)) x.ofLp := by
  have h_diff_ev : ∀ᶠ y in 𝓝 x.ofLp, DifferentiableAt ℝ u (WithLp.toLp 2 y) := by
    have ht : Tendsto (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) (𝓝 x.ofLp)
        (𝓝 x) := (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.continuousAt
    filter_upwards [ht.eventually (hu.eventually (by decide))] with y hy
    exact hy.differentiableAt (by decide)
  have h1_eq : ∀ i, coordDeriv i u x =
      ProbabilityTheory.coordPartial i (fun z ↦ u (WithLp.toLp 2 z)) x.ofLp := fun i ↦ by
    simpa using coordDeriv_eq_coordPartial i (hu.differentiableAt (by decide))
  have h2_eq : ∀ i j, coordDeriv i (coordDeriv j u) x =
      ProbabilityTheory.coordPartial i
        (ProbabilityTheory.coordPartial j (fun z ↦ u (WithLp.toLp 2 z))) x.ofLp := fun i j ↦ by
    have hloc : ProbabilityTheory.coordPartial j (fun z ↦ u (WithLp.toLp 2 z)) =ᶠ[𝓝 x.ofLp]
        fun z ↦ coordDeriv j u (WithLp.toLp 2 z) := by
      filter_upwards [h_diff_ev] with y hy; exact (coordDeriv_eq_coordPartial j hy).symm
    have hdiff_cd : DifferentiableAt ℝ (coordDeriv j u) x := by
      rw [coordDeriv_def]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp _
        ((hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
    rw [ProbabilityTheory.coordPartial_apply, hloc.lineDeriv_eq,
      ← ProbabilityTheory.coordPartial_apply]
    simpa using coordDeriv_eq_coordPartial i hdiff_cd
  rw [backwardOp_apply, ProbabilityTheory.multivariateDiffusionGenerator_apply]
  simp only [WithLp.toLp_ofLp, h1_eq, h2_eq]

/-- `backwardOp` annihilates constant functions. -/
lemma backwardOp_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardOp f g (fun _ ↦ c) x = 0 := by
  simp [backwardOp_apply, show ∀ j : Fin n, coordDeriv j (fun _ ↦ c) = 0 from
    fun _ ↦ funext fun _ ↦ by simp [coordDeriv_apply]]

/-- `backwardOpC` annihilates complex constant functions. -/
lemma backwardOpC_const (c : ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardOpC f g (fun _ ↦ c) x = 0 := by
  simp [backwardOpC_apply, show ∀ j : Fin n, coordDerivC j (fun _ ↦ c) = 0 from
    fun _ ↦ funext fun _ ↦ by simp [coordDerivC_apply]]

private lemma coordDerivC_mul_of_re_im (i : Fin n)
    (a uR uI : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordDerivC i (fun y ↦ (a y : ℂ) * ((uR y : ℂ) + Complex.I * (uI y : ℂ))) x =
      (coordDeriv i (fun y ↦ a y * uR y) x : ℂ) +
        Complex.I * (coordDeriv i (fun y ↦ a y * uI y) x : ℂ) := by
  rw [show (fun y ↦ (a y : ℂ) * ((uR y : ℂ) + Complex.I * (uI y : ℂ))) =
      fun y ↦ ((a y * uR y : ℝ) : ℂ) + Complex.I * ((a y * uI y : ℝ) : ℂ) by
    ext y; push_cast; ring, coordDerivC_of_re_im]

/-- Real and imaginary decomposition of `forwardOpC`. -/
theorem forwardOpC_of_re_im (uR uI : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    forwardOpC f g (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) x =
      (forwardOp f g uR x : ℂ) + Complex.I * (forwardOp f g uI x : ℂ) := by
  rw [forwardOpC_apply, forwardOp_apply, forwardOp_apply]
  simp_rw [fun i ↦ coordDerivC_mul_of_re_im i (fun y ↦ f y i) uR uI x,
    fun i j ↦ show coordDerivC i (coordDerivC j
        (fun y ↦ (diffusionCov g y i j : ℂ) * ((uR y : ℂ) + Complex.I * (uI y : ℂ)))) x =
      (coordDeriv i (coordDeriv j (fun y ↦ diffusionCov g y i j * uR y)) x : ℂ) + Complex.I *
        (coordDeriv i (coordDeriv j (fun y ↦ diffusionCov g y i j * uI y)) x : ℂ) by
      rw [show coordDerivC j
            (fun y ↦ (diffusionCov g y i j : ℂ) * ((uR y : ℂ) + Complex.I * (uI y : ℂ))) =
          fun y ↦ (coordDeriv j (fun z ↦ diffusionCov g z i j * uR z) y : ℂ) +
            Complex.I * (coordDeriv j (fun z ↦ diffusionCov g z i j * uI z) y : ℂ) from
        funext fun y ↦ coordDerivC_mul_of_re_im j (fun z ↦ diffusionCov g z i j) uR uI y,
        coordDerivC_of_re_im],
    Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; ring

/-- Real and imaginary decomposition of `backwardOpC`. -/
theorem backwardOpC_of_re_im (uR uI : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    backwardOpC f g (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) x =
      (backwardOp f g uR x : ℂ) + Complex.I * (backwardOp f g uI x : ℂ) := by
  rw [backwardOpC_apply, backwardOp_apply, backwardOp_apply]
  simp_rw [fun i ↦ coordDerivC_of_re_im i uR uI x,
    fun i j ↦ show coordDerivC i (coordDerivC j
        (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ))) x =
      (coordDeriv i (coordDeriv j uR) x : ℂ) +
        Complex.I * (coordDeriv i (coordDeriv j uI) x : ℂ) by
      rw [show coordDerivC j (fun y ↦ (uR y : ℂ) + Complex.I * (uI y : ℂ)) =
          fun y ↦ (coordDeriv j uR y : ℂ) + Complex.I * (coordDeriv j uI y : ℂ) from
        funext fun y ↦ coordDerivC_of_re_im j uR uI y, coordDerivC_of_re_im],
    mul_add, Finset.sum_add_distrib, mul_left_comm _ Complex.I _, ← Finset.mul_sum]
  push_cast; ring

/-- Compatibility of `forwardOpC` with real-valued functions embedded in `ℂ`. -/
theorem forwardOpC_ofReal (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    forwardOpC f g (fun y ↦ (u y : ℂ)) x = (forwardOp f g u x : ℂ) := by
  have hcd0 : ∀ k : Fin n,
      coordDeriv k (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    fun _ ↦ funext fun _ ↦ by simp [coordDeriv_apply]
  have h0 : forwardOp f g (fun _ ↦ 0) x = 0 := by
    simp [forwardOp_apply, mul_zero, hcd0]
  rw [show (fun y ↦ (u y : ℂ)) =
      fun y ↦ (u y : ℂ) + Complex.I * ((0 : ℝ) : ℂ) by ext; simp,
    forwardOpC_of_re_im f g u (fun _ ↦ 0) x, h0]
  simp

/-- Compatibility of `backwardOpC` with real-valued functions embedded in `ℂ`. -/
theorem backwardOpC_ofReal (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardOpC f g (fun y ↦ (u y : ℂ)) x = (backwardOp f g u x : ℂ) := by
  rw [show (fun y ↦ (u y : ℂ)) =
      fun y ↦ (u y : ℂ) + Complex.I * ((0 : ℝ) : ℂ) by ext; simp,
    backwardOpC_of_re_im f g u (fun _ ↦ 0) x, backwardOp_const f g 0 x]
  simp

/-- Complex conjugation equivariance of `forwardOpC`. -/
theorem forwardOpC_conj (p : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    forwardOpC f g (star ∘ p) x = star (forwardOpC f g p x) := by
  have hmul : ∀ (a : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n) → ℂ),
      (fun y ↦ (a y : ℂ) * (star ∘ q) y) = star ∘ fun y ↦ (a y : ℂ) * q y :=
    fun _ _ ↦ funext fun _ ↦ by simp [mul_comm]
  rw [forwardOpC_apply, forwardOpC_apply]
  simp_rw [fun i ↦ show coordDerivC i (fun y ↦ (f y i : ℂ) * (star ∘ p) y) x =
      star (coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x) by
      rw [hmul (fun y ↦ f y i) p, coordDerivC_conj],
    fun i j ↦ show coordDerivC i
        (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * (star ∘ p) y)) x =
      star (coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x) by
      rw [show coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * (star ∘ p) y) =
          star ∘ coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y) from
        funext fun y ↦ by rw [hmul (fun z ↦ diffusionCov g z i j) p, coordDerivC_conj]; rfl,
        coordDerivC_conj]]; simp

/-- Complex conjugation equivariance of `backwardOpC`. -/
theorem backwardOpC_conj (q : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    backwardOpC f g (star ∘ q) x = star (backwardOpC f g q x) := by
  rw [backwardOpC_apply, backwardOpC_apply]
  simp_rw [coordDerivC_conj, fun i j ↦ show coordDerivC i (coordDerivC j (star ∘ q)) x =
      star (coordDerivC i (coordDerivC j q) x) by
      rw [show coordDerivC j (star ∘ q) = star ∘ coordDerivC j q from
        funext fun y ↦ coordDerivC_conj j q y, coordDerivC_conj]]; simp

/-- Additivity of `backwardOpC` on $C^2$ observables at $x$. -/
theorem backwardOpC_add {u v : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    backwardOpC f g (u + v) x = backwardOpC f g u x + backwardOpC f g v x := by
  rw [backwardOpC_apply, backwardOpC_apply, backwardOpC_apply]
  simp_rw [fun i ↦ coordDerivC_add i (hu.differentiableAt (by decide))
    (hv.differentiableAt (by decide)), fun i j ↦ coordDerivC_coordDerivC_add i j hu hv,
    mul_add, Finset.sum_add_distrib]; ring

/-- Complex scalar homogeneity of `backwardOpC` on $C^2$ observables at $x$. -/
theorem backwardOpC_smul (c : ℂ) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    backwardOpC f g (c • u) x = c * backwardOpC f g u x := by
  rw [backwardOpC_apply, backwardOpC_apply]
  simp_rw [fun i ↦ coordDerivC_smul i c (hu.differentiableAt (by decide)),
    fun i j ↦ coordDerivC_coordDerivC_smul i j c hu, mul_left_comm _ c _, ← Finset.mul_sum]; ring

/-- Additivity of `backwardOp` on $C^2$ real observables at $x$. -/
theorem backwardOp_add {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    backwardOp f g (u + v) x = backwardOp f g u x + backwardOp f g v x := by
  apply Complex.ofReal_injective
  rw [← backwardOpC_ofReal, ofReal_add_fn, backwardOpC_add f g (contDiffAt_ofReal_comp hu)
    (contDiffAt_ofReal_comp hv), backwardOpC_ofReal, backwardOpC_ofReal, Complex.ofReal_add]

/-- Real scalar homogeneity of `backwardOp` on $C^2$ real observables at $x$. -/
theorem backwardOp_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    backwardOp f g (c • u) x = c * backwardOp f g u x := by
  apply Complex.ofReal_injective
  rw [← backwardOpC_ofReal, ofReal_smul_fn, backwardOpC_smul f g (c : ℂ)
    (contDiffAt_ofReal_comp hu), backwardOpC_ofReal, Complex.ofReal_mul]
end ExplicitCoefficients

section ImplicitCoefficients
variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}

/-- Additivity of `forwardOpC` at $x$ when $f$ is $C^1$, $g$ has $C^2$ entries, and $p, q$ are
$C^2$. -/
theorem forwardOpC_add {p q : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    forwardOpC f g (p + q) x = forwardOpC f g p x + forwardOpC f g q x := by
  rw [forwardOpC_apply, forwardOpC_apply, forwardOpC_apply]
  simp_rw [fun i ↦ show coordDerivC i (fun y ↦ (f y i : ℂ) * (p + q) y) x =
      coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x +
        coordDerivC i (fun y ↦ (f y i : ℂ) * q y) x by
      rw [mul_add_fn, coordDerivC_add i
        (differentiableAt_drift_mul hf hp i) (differentiableAt_drift_mul hf hq i)],
    fun i j ↦ show
        coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * (p + q) y)) x =
          coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x +
            coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * q y)) x by
      have hc := contDiffAt_ofReal_comp (contDiffAt_diffusionCov_entry hg i j)
      rw [mul_add_fn]
      exact coordDerivC_coordDerivC_add i j (hc.mul hp) (hc.mul hq),
    Finset.sum_add_distrib]; ring

/-- Complex scalar homogeneity of `forwardOpC` at $x$ when $f$ is $C^1$, $g$ has $C^2$ entries,
and $p$ is $C^2$. -/
theorem forwardOpC_smul (c : ℂ) {p : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hp : ContDiffAt ℝ 2 p x) :
    forwardOpC f g (c • p) x = c * forwardOpC f g p x := by
  rw [forwardOpC_apply, forwardOpC_apply]
  simp_rw [fun i ↦ show coordDerivC i (fun y ↦ (f y i : ℂ) * (c • p) y) x =
      c * coordDerivC i (fun y ↦ (f y i : ℂ) * p y) x by
      rw [mul_smul_fn, coordDerivC_smul i c (differentiableAt_drift_mul hf hp i)],
    fun i j ↦ show
        coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * (c • p) y)) x =
          c * coordDerivC i (coordDerivC j (fun y ↦ (diffusionCov g y i j : ℂ) * p y)) x by
      have hc := contDiffAt_ofReal_comp (contDiffAt_diffusionCov_entry hg i j)
      rw [mul_smul_fn]
      exact coordDerivC_coordDerivC_smul i j c (hc.mul hp),
    ← Finset.mul_sum]; ring

/-- Additivity of `forwardOp` at $x$ when $f$ is $C^1$, $g$ has $C^2$ entries, and $p, q$ are
$C^2$ real functions. -/
theorem forwardOp_add {p q : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    forwardOp f g (p + q) x = forwardOp f g p x + forwardOp f g q x := by
  apply Complex.ofReal_injective
  rw [← forwardOpC_ofReal, ofReal_add_fn, forwardOpC_add hf hg (contDiffAt_ofReal_comp hp)
    (contDiffAt_ofReal_comp hq), forwardOpC_ofReal, forwardOpC_ofReal, Complex.ofReal_add]

/-- Real scalar homogeneity of `forwardOp` at $x$ when $f$ is $C^1$, $g$ has $C^2$ entries, and
$p$ is a $C^2$ real function. -/
theorem forwardOp_smul (c : ℝ) {p : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) x)
    (hp : ContDiffAt ℝ 2 p x) :
    forwardOp f g (c • p) x = c * forwardOp f g p x := by
  apply Complex.ofReal_injective
  rw [← forwardOpC_ofReal, ofReal_smul_fn, forwardOpC_smul (c : ℂ) hf hg
    (contDiffAt_ofReal_comp hp), forwardOpC_ofReal, Complex.ofReal_mul]
end ImplicitCoefficients
end ForwardAndBackwardOperators

end Papers.arxiv_2508_20339
