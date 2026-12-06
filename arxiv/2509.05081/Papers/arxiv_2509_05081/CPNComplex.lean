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

public import Papers.arxiv_2509_05081.CPNInstantons

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Complexified Coordinates, Chiral Covariant Derivatives, and Stress Tensor

This module formalizes the complexified worldsheet coordinate calculus of Section 2.1 of Ferko,
Galli, Huang, and Tartaglino-Mazzucchelli
(`arXiv:2509.05081v1`):

1. Complexified worldsheet coordinates $x^\pm = x^0 \pm i x^1$ (`complexCoordPlus`,
   `complexCoordMinus`), holomorphic/antiholomorphic derivatives $\partial_\pm$ (`coordDerivPlus`,
   `coordDerivMinus`), and complex covariant derivatives $D_\pm$ (`covDerivPlus`,
   `covDerivMinus`, `covDerivPlusAlong`, `covDerivMinusAlong`).
2. The commutator identity $[D_+, D_-]\psi = \pi\rho\,\psi$ and norm identity
   $|D_+\phi|^2 - |D_-\phi|^2 = \pi\rho$ (Eq. (2.35)).
3. The counterexample witness `erratum_eq_963_bpst_counterexample` for Eq. (2.36) on the $N=2$
   BPST instanton together with the true gauge-covariant identity `coordDerivPM_covDerivPM_add_eq`.
4. The complexified Lagrangian $\mathcal{L} = 2(|D_+\phi|^2 + |D_-\phi|^2)$ (Eq. (2.37)),
   anticommutator EOM $\{D_+, D_-\}\phi + \frac{1}{2}\mathcal{L}\phi = 0$ (Eq. (2.38)), chiral
   instanton equivalence $D_\mp \phi = 0$ (Eq. (2.39)), and complex stress-tensor components
   $T_{\pm\pm} = 2(D_\mp \phi)^\dagger (D_\pm \phi)$ and $T_{+-} = 0$.

## Source correspondence

Corresponds to Section 2.1 (lines 943–980) of
`current_draft.tex`.
-/

public section

open Set Complex
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

variable {N : ℕ}

/-! ### 1. Complexified coordinates and derivatives -/

section ComplexCoords

/-- Complexified coordinate $x^+ = x^0 + i x^1$ (Eq. (2.32)). -/
def complexCoordPlus (x : Spacetime2D) : ℂ :=
  (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

/-- Complexified coordinate $x^- = x^0 - i x^1$ (Eq. (2.32)). -/
def complexCoordMinus (x : Spacetime2D) : ℂ :=
  (x 0 : ℂ) - Complex.I * (x 1 : ℂ)

theorem complexCoordPlus_def (x : Spacetime2D) :
    complexCoordPlus x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by rfl

theorem complexCoordMinus_def (x : Spacetime2D) :
    complexCoordMinus x = (x 0 : ℂ) - Complex.I * (x 1 : ℂ) := by rfl

/-- Holomorphic complex derivative $\partial_+ = \frac{1}{2}(\partial_0 - i \partial_1)$. -/
def coordDerivPlus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Spacetime2D → F) (x : Spacetime2D) : F :=
  (1 / 2 : ℂ) • (coordDeriv 0 f x - Complex.I • coordDeriv 1 f x)

/-- Antiholomorphic complex derivative $\partial_- = \frac{1}{2}(\partial_0 + i \partial_1)$. -/
def coordDerivMinus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Spacetime2D → F) (x : Spacetime2D) : F :=
  (1 / 2 : ℂ) • (coordDeriv 0 f x + Complex.I • coordDeriv 1 f x)

theorem coordDerivPlus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Spacetime2D → F) (x : Spacetime2D) :
    coordDerivPlus f x = (1 / 2 : ℂ) • (coordDeriv 0 f x - Complex.I • coordDeriv 1 f x) := by rfl

theorem coordDerivMinus_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : Spacetime2D → F) (x : Spacetime2D) :
    coordDerivMinus f x = (1 / 2 : ℂ) • (coordDeriv 0 f x + Complex.I • coordDeriv 1 f x) := by rfl

private lemma differentiableAt_spacetime_coord (μ : Fin 2) (x : Spacetime2D) :
    DifferentiableAt ℝ (fun y : Spacetime2D ↦ (y μ : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) μ).differentiableAt

private lemma coordDeriv_spacetime_coord (μ ν : Fin 2) (x : Spacetime2D) :
    coordDeriv μ (fun y : Spacetime2D ↦ (y ν : ℂ)) x = if μ = ν then 1 else 0 := by
  let pν := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) ν
  have hfd : HasFDerivAt (fun y : Spacetime2D ↦ (y ν : ℂ))
      (Complex.ofRealCLM.comp pν) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x pν.hasFDerivAt
  rw [coordDeriv_def, hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  change ((EuclideanSpace.single μ (1 : ℝ) ν : ℝ) : ℂ) = _
  fin_cases μ <;> fin_cases ν <;> simp

private lemma coordDeriv_linear_complexCoord (c : ℂ) (μ : Fin 2) (x : Spacetime2D) :
    coordDeriv μ (fun y ↦ (y 0 : ℂ) + c * (y 1 : ℂ)) x =
      if μ = 0 then 1 else c := by
  have h0 := differentiableAt_spacetime_coord 0 x
  have h1 : DifferentiableAt ℝ (fun y : Spacetime2D ↦ c • (y 1 : ℂ)) x :=
    (differentiableAt_spacetime_coord 1 x).const_smul c
  have hf : (fun y : Spacetime2D ↦ (y 0 : ℂ) + c * (y 1 : ℂ)) =
      fun y ↦ (y 0 : ℂ) + c • (y 1 : ℂ) := by rfl
  rw [hf, coordDeriv_add h0 h1 μ, coordDeriv_const_smul c (differentiableAt_spacetime_coord 1 x) μ,
    coordDeriv_spacetime_coord, coordDeriv_spacetime_coord]
  fin_cases μ <;> simp

@[simp]
theorem coordDerivPlus_complexCoordPlus (x : Spacetime2D) :
    coordDerivPlus complexCoordPlus x = 1 := by
  have hf : complexCoordPlus = fun y ↦ (y 0 : ℂ) + Complex.I * (y 1 : ℂ) := rfl
  rw [coordDerivPlus_def, hf, coordDeriv_linear_complexCoord Complex.I 0 x,
    coordDeriv_linear_complexCoord Complex.I 1 x]
  simp [smul_eq_mul]; ring

@[simp]
theorem coordDerivPlus_complexCoordMinus (x : Spacetime2D) :
    coordDerivPlus complexCoordMinus x = 0 := by
  have hf : complexCoordMinus = fun y ↦ (y 0 : ℂ) + (-Complex.I) * (y 1 : ℂ) :=
    funext fun y ↦ by rw [complexCoordMinus_def]; ring
  rw [coordDerivPlus_def, hf, coordDeriv_linear_complexCoord (-Complex.I) 0 x,
    coordDeriv_linear_complexCoord (-Complex.I) 1 x]
  simp [smul_eq_mul]

@[simp]
theorem coordDerivMinus_complexCoordPlus (x : Spacetime2D) :
    coordDerivMinus complexCoordPlus x = 0 := by
  have hf : complexCoordPlus = fun y ↦ (y 0 : ℂ) + Complex.I * (y 1 : ℂ) := rfl
  rw [coordDerivMinus_def, hf, coordDeriv_linear_complexCoord Complex.I 0 x,
    coordDeriv_linear_complexCoord Complex.I 1 x]
  simp [smul_eq_mul]

@[simp]
theorem coordDerivMinus_complexCoordMinus (x : Spacetime2D) :
    coordDerivMinus complexCoordMinus x = 1 := by
  have hf : complexCoordMinus = fun y ↦ (y 0 : ℂ) + (-Complex.I) * (y 1 : ℂ) :=
    funext fun y ↦ by rw [complexCoordMinus_def]; ring
  rw [coordDerivMinus_def, hf, coordDeriv_linear_complexCoord (-Complex.I) 0 x,
    coordDeriv_linear_complexCoord (-Complex.I) 1 x]
  simp [smul_eq_mul]; ring

theorem coordDerivPlus_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDerivPlus (fun y ↦ f y + g y) x = coordDerivPlus f x + coordDerivPlus g x := by
  rw [coordDerivPlus_def, coordDerivPlus_def, coordDerivPlus_def,
    coordDeriv_add hf hg 0, coordDeriv_add hf hg 1]
  module

theorem coordDerivMinus_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDerivMinus (fun y ↦ f y + g y) x = coordDerivMinus f x + coordDerivMinus g x := by
  rw [coordDerivMinus_def, coordDerivMinus_def, coordDerivMinus_def,
    coordDeriv_add hf hg 0, coordDeriv_add hf hg 1]
  module

theorem coordDerivPlus_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDerivPlus (fun y ↦ f y - g y) x = coordDerivPlus f x - coordDerivPlus g x := by
  rw [coordDerivPlus_def, coordDerivPlus_def, coordDerivPlus_def,
    coordDeriv_sub hf hg 0, coordDeriv_sub hf hg 1]
  module

theorem coordDerivMinus_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Spacetime2D → F} {x : Spacetime2D}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDerivMinus (fun y ↦ f y - g y) x = coordDerivMinus f x - coordDerivMinus g x := by
  rw [coordDerivMinus_def, coordDerivMinus_def, coordDerivMinus_def,
    coordDeriv_sub hf hg 0, coordDeriv_sub hf hg 1]
  module

theorem coordDerivPlus_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) {f : Spacetime2D → F} {x : Spacetime2D} (hf : DifferentiableAt ℝ f x) :
    coordDerivPlus (fun y ↦ c • f y) x = c • coordDerivPlus f x := by
  rw [coordDerivPlus_def, coordDerivPlus_def,
    coordDeriv_const_smul c hf 0, coordDeriv_const_smul c hf 1]
  module

theorem coordDerivMinus_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℂ) {f : Spacetime2D → F} {x : Spacetime2D} (hf : DifferentiableAt ℝ f x) :
    coordDerivMinus (fun y ↦ c • f y) x = c • coordDerivMinus f x := by
  rw [coordDerivMinus_def, coordDerivMinus_def,
    coordDeriv_const_smul c hf 0, coordDeriv_const_smul c hf 1]
  module

theorem coordDerivPlus_comm_coordDerivMinus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : Spacetime2D → F} {x : Spacetime2D} (hf : ContDiffAt ℝ 2 f x) :
    coordDerivPlus (coordDerivMinus f) x = coordDerivMinus (coordDerivPlus f) x := by
  have hd : ∀ μ : Fin 2, DifferentiableAt ℝ (coordDeriv μ f) x :=
    fun μ ↦ differentiableAt_coordDeriv hf μ
  have hfm : coordDerivMinus f =
      fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y + Complex.I • coordDeriv 1 f y) :=
    funext fun y ↦ coordDerivMinus_def f y
  have hfp : coordDerivPlus f =
      fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y - Complex.I • coordDeriv 1 f y) :=
    funext fun y ↦ coordDerivPlus_def f y
  have hstep : ∀ (a : ℂ) (μ : Fin 2),
      coordDeriv μ (fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y + a • coordDeriv 1 f y)) x =
        (1 / 2 : ℂ) • (coordDeriv μ (coordDeriv 0 f) x + a • coordDeriv μ (coordDeriv 1 f) x) :=
    fun a μ ↦ by
      have ha : DifferentiableAt ℝ (fun y ↦ a • coordDeriv 1 f y) x := (hd 1).const_smul a
      have hsum : DifferentiableAt ℝ (fun y ↦ coordDeriv 0 f y + a • coordDeriv 1 f y) x :=
        (hd 0).add ha
      rw [coordDeriv_const_smul _ hsum μ, coordDeriv_add (hd 0) ha μ,
        coordDeriv_const_smul a (hd 1) μ]
  have hm0 := hstep Complex.I 0
  have hm1 := hstep Complex.I 1
  have hp0 : coordDeriv 0 (coordDerivPlus f) x =
      (1 / 2 : ℂ) • (coordDeriv 0 (coordDeriv 0 f) x +
        (-Complex.I) • coordDeriv 0 (coordDeriv 1 f) x) := by
    rw [hfp, show (fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y - Complex.I • coordDeriv 1 f y)) =
        fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y + (-Complex.I) • coordDeriv 1 f y) from
      funext fun y ↦ by rw [neg_smul, sub_eq_add_neg], hstep (-Complex.I) 0]
  have hp1 : coordDeriv 1 (coordDerivPlus f) x =
      (1 / 2 : ℂ) • (coordDeriv 1 (coordDeriv 0 f) x +
        (-Complex.I) • coordDeriv 1 (coordDeriv 1 f) x) := by
    rw [hfp, show (fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y - Complex.I • coordDeriv 1 f y)) =
        fun y ↦ (1 / 2 : ℂ) • (coordDeriv 0 f y + (-Complex.I) • coordDeriv 1 f y) from
      funext fun y ↦ by rw [neg_smul, sub_eq_add_neg], hstep (-Complex.I) 1]
  rw [coordDerivPlus_def, coordDerivMinus_def, hfm, hm0, hm1, hp0, hp1, coordDeriv_comm hf 0 1]
  simp only [neg_smul, smul_add, smul_sub, smul_neg, smul_smul]
  module

/-- Complexified covariant derivative $D_+ \psi = \frac{1}{2}(D_0 \psi - i D_1 \psi)$ along
$\phi$. -/
def covDerivPlusAlong (φ : Spacetime2D → Multiplet N) (ψ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) : Multiplet N :=
  (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ x - Complex.I • covDerivAlong φ 1 ψ x)

/-- Complexified covariant derivative $D_- \psi = \frac{1}{2}(D_0 \psi + i D_1 \psi)$ along
$\phi$. -/
def covDerivMinusAlong (φ : Spacetime2D → Multiplet N) (ψ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) : Multiplet N :=
  (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ x + Complex.I • covDerivAlong φ 1 ψ x)

/-- Chiral covariant derivative $D_+ \phi = \frac{1}{2}(D_0 \phi - i D_1 \phi)$. -/
def covDerivPlus (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Multiplet N :=
  (1 / 2 : ℂ) • (covDeriv 0 φ x - Complex.I • covDeriv 1 φ x)

/-- Chiral covariant derivative $D_- \phi = \frac{1}{2}(D_0 \phi + i D_1 \phi)$. -/
def covDerivMinus (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : Multiplet N :=
  (1 / 2 : ℂ) • (covDeriv 0 φ x + Complex.I • covDeriv 1 φ x)

theorem covDerivPlusAlong_def (φ ψ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivPlusAlong φ ψ x =
      (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ x - Complex.I • covDerivAlong φ 1 ψ x) := by rfl

theorem covDerivMinusAlong_def (φ ψ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivMinusAlong φ ψ x =
      (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ x + Complex.I • covDerivAlong φ 1 ψ x) := by rfl

theorem covDerivPlus_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivPlus φ x = (1 / 2 : ℂ) • (covDeriv 0 φ x - Complex.I • covDeriv 1 φ x) := by rfl

theorem covDerivMinus_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivMinus φ x = (1 / 2 : ℂ) • (covDeriv 0 φ x + Complex.I • covDeriv 1 φ x) := by rfl

theorem covDerivPlusAlong_self (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivPlusAlong φ φ x = covDerivPlus φ x := by
  rw [covDerivPlusAlong_def, covDerivPlus_def, covDerivAlong_def, covDerivAlong_def,
    covDeriv_def, covDeriv_def]

theorem covDerivMinusAlong_self (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    covDerivMinusAlong φ φ x = covDerivMinus φ x := by
  rw [covDerivMinusAlong_def, covDerivMinus_def, covDerivAlong_def, covDerivAlong_def,
    covDeriv_def, covDeriv_def]

private lemma covDerivAlong_commutator {φ ψ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    covDerivAlong φ 0 (covDerivAlong φ 1 ψ) x - covDerivAlong φ 1 (covDerivAlong φ 0 ψ) x =
      (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) -
        inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) • ψ x := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hψx : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hexp : ∀ μ ν : Fin 2, covDerivAlong φ μ (covDerivAlong φ ν ψ) x =
      coordDeriv μ (coordDeriv ν ψ) x -
        coordDeriv μ (fun y ↦ inner ℂ (φ y) (coordDeriv ν φ y)) x • ψ x -
        inner ℂ (φ x) (coordDeriv ν φ x) • coordDeriv μ ψ x -
        inner ℂ (φ x) (coordDeriv μ φ x) • coordDeriv ν ψ x +
        (inner ℂ (φ x) (coordDeriv μ φ x) * inner ℂ (φ x) (coordDeriv ν φ x)) • ψ x := by
    intro μ ν
    have hfn : covDerivAlong φ ν ψ = fun y ↦
        coordDeriv ν ψ y - inner ℂ (φ y) (coordDeriv ν φ y) • ψ y :=
      funext fun y ↦ covDerivAlong_def φ ν ψ y
    have hterm : DifferentiableAt ℝ (fun y ↦ inner ℂ (φ y) (coordDeriv ν φ y) • ψ y) x :=
      ((differentiableAt_multiplet_inner hφx
        (differentiableAt_coordDeriv hφ ν)).hasFDerivAt.smul hψx.hasFDerivAt).differentiableAt
    rw [covDerivAlong_def, covDerivAlong_def, hfn,
      coordDeriv_sub (differentiableAt_coordDeriv hψ ν) hterm μ,
      coordDeriv_smul_complex (differentiableAt_multiplet_inner hφx
        (differentiableAt_coordDeriv hφ ν)) hψx μ, smul_sub, smul_smul]
    abel
  have hcov : ∀ μ ν : Fin 2,
      inner ℂ (covDeriv μ φ x) (covDeriv ν φ x) =
        inner ℂ (coordDeriv μ φ x) (coordDeriv ν φ x) +
          inner ℂ (φ x) (coordDeriv μ φ x) * inner ℂ (φ x) (coordDeriv ν φ x) := by
    intro μ ν
    rw [covDeriv_def, covDeriv_def, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_multiplet_self, hx, Complex.ofReal_one,
      inner_coordDeriv_multiplet_eq_neg hφx hunit μ]
    have hconj : starRingEnd ℂ (inner ℂ (φ x) (coordDeriv μ φ x)) =
        -inner ℂ (φ x) (coordDeriv μ φ x) := by
      rw [inner_conj_symm]; exact inner_coordDeriv_multiplet_eq_neg hφx hunit μ
    rw [hconj]; ring
  rw [hexp 0 1, hexp 1 0,
    coordDeriv_multiplet_inner hφx (differentiableAt_coordDeriv hφ 1) 0,
    coordDeriv_multiplet_inner hφx (differentiableAt_coordDeriv hφ 0) 1,
    coordDeriv_comm hψ 0 1, coordDeriv_comm hφ 0 1, hcov 1 0, hcov 0 1]
  simp only [sub_smul, add_smul]
  module

private lemma covariant_comm_factor_eq_pi_rho {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (Complex.I / 2 : ℂ) * (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) -
      inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) =
      ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) := by
  rw [topoChargeDensity_eq_covDeriv hφ hunit]
  simp only [Fin.sum_univ_two, eps2_zero_zero, eps2_zero_one, eps2_one_zero, eps2_one_one,
    zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  set z := inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)
  have h10 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) = starRingEnd ℂ z :=
    (inner_conj_symm _ _).symm
  have him : (Complex.I * z).re = -z.im := by simp [Complex.mul_re]
  have him' : (Complex.I * starRingEnd ℂ z).re = z.im := by simp [Complex.mul_re]
  rw [h10, him, him']
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im]
    field_simp [hpi]
    ring
  · simp [Complex.mul_re, Complex.mul_im]

private lemma covDerivAlong_differentiableAt {φ ψ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) (μ : Fin 2) :
    DifferentiableAt ℝ (covDerivAlong φ μ ψ) x := by
  have hfun : covDerivAlong φ μ ψ =
      fun y ↦ coordDeriv μ ψ y - inner ℂ (φ y) (coordDeriv μ φ y) • ψ y :=
    funext fun y ↦ covDerivAlong_def φ μ ψ y
  rw [hfun]
  exact (differentiableAt_coordDeriv hψ μ).sub
    (((differentiableAt_multiplet_inner (hφ.differentiableAt (by simp))
      (differentiableAt_coordDeriv hφ μ)).hasFDerivAt.smul
      (hψ.differentiableAt (by simp)).hasFDerivAt).differentiableAt)

private lemma covDerivAlong_linear_expand {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (_hφ : ContDiffAt ℝ 2 φ x) (f₀ f₁ : Spacetime2D → Multiplet N)
    (hf₀ : DifferentiableAt ℝ f₀ x) (hf₁ : DifferentiableAt ℝ f₁ x)
    (c : ℂ) (μ : Fin 2) :
    covDerivAlong φ μ (fun y ↦ (1 / 2 : ℂ) • (f₀ y + c • f₁ y)) x =
      (1 / 2 : ℂ) • (covDerivAlong φ μ f₀ x + c • covDerivAlong φ μ f₁ x) := by
  have h1 : DifferentiableAt ℝ (fun y ↦ c • f₁ y) x :=
    (hf₁.hasFDerivAt.const_smul c).differentiableAt
  have h2 : DifferentiableAt ℝ (fun y ↦ f₀ y + c • f₁ y) x := hf₀.add h1
  rw [covDerivAlong_def, covDerivAlong_def, covDerivAlong_def,
    coordDeriv_const_smul (1 / 2 : ℂ) h2 μ, coordDeriv_add hf₀ h1 μ,
    coordDeriv_const_smul c hf₁ μ]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Commutator identity $[D_+, D_-]\psi = \pi\rho\,\psi$ in complex coordinates (Eq. (2.35)). -/
theorem covDerivPlus_covDerivMinus_commutator {φ ψ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    covDerivPlusAlong φ (covDerivMinusAlong φ ψ) x -
      covDerivMinusAlong φ (covDerivPlusAlong φ ψ) x =
      ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) • ψ x := by
  have hd0 := covDerivAlong_differentiableAt hφ hψ 0
  have hd1 := covDerivAlong_differentiableAt hφ hψ 1
  have hfm : covDerivMinusAlong φ ψ =
      fun y ↦ (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ y + Complex.I • covDerivAlong φ 1 ψ y) :=
    funext fun y ↦ covDerivMinusAlong_def φ ψ y
  have hfp : covDerivPlusAlong φ ψ =
      fun y ↦ (1 / 2 : ℂ) • (covDerivAlong φ 0 ψ y + (-Complex.I) • covDerivAlong φ 1 ψ y) :=
    funext fun y ↦ by rw [covDerivPlusAlong_def, neg_smul, sub_eq_add_neg]
  have hm0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 0
  have hm1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 1
  have hp0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 0
  have hp1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 1
  rw [covDerivPlusAlong_def, covDerivMinusAlong_def, hfm, hm0, hm1, hfp, hp0, hp1]
  have halg : (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (covDerivAlong φ 0 (covDerivAlong φ 0 ψ) x +
        Complex.I • covDerivAlong φ 0 (covDerivAlong φ 1 ψ) x) -
      Complex.I • ((1 / 2 : ℂ) • (covDerivAlong φ 1 (covDerivAlong φ 0 ψ) x +
        Complex.I • covDerivAlong φ 1 (covDerivAlong φ 1 ψ) x))) -
    (1 / 2 : ℂ) • ((1 / 2 : ℂ) • (covDerivAlong φ 0 (covDerivAlong φ 0 ψ) x +
        (-Complex.I) • covDerivAlong φ 0 (covDerivAlong φ 1 ψ) x) +
      Complex.I • ((1 / 2 : ℂ) • (covDerivAlong φ 1 (covDerivAlong φ 0 ψ) x +
        (-Complex.I) • covDerivAlong φ 1 (covDerivAlong φ 1 ψ) x))) =
      (Complex.I / 2 : ℂ) • (covDerivAlong φ 0 (covDerivAlong φ 1 ψ) x -
        covDerivAlong φ 1 (covDerivAlong φ 0 ψ) x) := by
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [halg, covDerivAlong_commutator hφ hψ hunit, smul_smul,
    covariant_comm_factor_eq_pi_rho hφ hunit]

/-- Norm difference identity $|D_+ \phi|^2 - |D_- \phi|^2 = \pi \rho$ (Eq. (2.35)). -/
theorem norm_sq_covDerivPlus_sub_covDerivMinus {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 = Real.pi * topoChargeDensity φ x := by
  have hnorm : ∀ v : Multiplet N, (‖v‖ : ℂ) ^ 2 = inner ℂ v v := fun v ↦ by
    rw [inner_multiplet_self]; push_cast; rfl
  have hcomplex : ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) =
      (Complex.I / 2 : ℂ) * (inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) -
        inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)) := by
    push_cast
    rw [hnorm, hnorm, covDerivPlus_def, covDerivMinus_def]
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hconj2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
    have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    simp only [map_div₀, map_one, hconj2, hconjI]
    ring
  rw [covariant_comm_factor_eq_pi_rho hφ hunit] at hcomplex
  exact Complex.ofReal_inj.mp hcomplex

/-- Complexified $\mathbb{CP}^{N-1}$ Lagrangian $\mathcal{L} = 2(|D_+\phi|^2 + |D_-\phi|^2)$
(Eq. (2.37)). -/
theorem cpnLagrangian_eq_covDerivPlus_add_covDerivMinus (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    cpnLagrangian φ x = 2 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) := by
  have hnorm : ∀ v : Multiplet N, (‖v‖ : ℂ) ^ 2 = inner ℂ v v := fun v ↦ by
    rw [inner_multiplet_self]; push_cast; rfl
  have hcomplex : ((2 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) : ℝ) : ℂ) =
      ((cpnLagrangian φ x : ℝ) : ℂ) := by
    push_cast
    rw [hnorm, hnorm, covDerivPlus_def, covDerivMinus_def, cpnLagrangian_def, Fin.sum_univ_two]
    push_cast
    rw [hnorm, hnorm]
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have hconj2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
    have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    simp only [map_div₀, map_one, hconj2, hconjI]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact (Complex.ofReal_inj.mp hcomplex).symm

/-- Anticommutator form of the $\mathbb{CP}^{N-1}$ EOM:
$\{D_+, D_-\}\phi + \frac{1}{2}\mathcal{L}\phi = 0 \iff \text{cpnEOM } \phi\, x$ (Eq. (2.38)). -/
theorem anticommutator_covDerivPM_add_half_lagrangian_iff_cpnEOM
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) :
    covDerivPlusAlong φ (covDerivMinus φ) x + covDerivMinusAlong φ (covDerivPlus φ) x +
      (((1 / 2 : ℝ) * cpnLagrangian φ x : ℝ) : ℂ) • φ x = 0 ↔ cpnEOM φ x := by
  have hcov0 : covDeriv 0 φ = covDerivAlong φ 0 φ :=
    funext fun y ↦ by rw [covDeriv_def, covDerivAlong_def]
  have hcov1 : covDeriv 1 φ = covDerivAlong φ 1 φ :=
    funext fun y ↦ by rw [covDeriv_def, covDerivAlong_def]
  have hd0 : DifferentiableAt ℝ (covDeriv 0 φ) x :=
    hcov0 ▸ covDerivAlong_differentiableAt hφ hφ 0
  have hd1 : DifferentiableAt ℝ (covDeriv 1 φ) x :=
    hcov1 ▸ covDerivAlong_differentiableAt hφ hφ 1
  have hfm : covDerivMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (covDeriv 0 φ y + Complex.I • covDeriv 1 φ y) :=
    funext fun y ↦ covDerivMinus_def φ y
  have hfp : covDerivPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (covDeriv 0 φ y + (-Complex.I) • covDeriv 1 φ y) :=
    funext fun y ↦ by rw [covDerivPlus_def, neg_smul, sub_eq_add_neg]
  have hm0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 0
  have hm1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 1
  have hp0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 0
  have hp1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 1
  have hsum : covDerivPlusAlong φ (covDerivMinus φ) x + covDerivMinusAlong φ (covDerivPlus φ) x =
      (1 / 2 : ℂ) • (covDerivAlong φ 0 (covDeriv 0 φ) x +
        covDerivAlong φ 1 (covDeriv 1 φ) x) := by
    rw [covDerivPlusAlong_def, covDerivMinusAlong_def, hfm, hm0, hm1, hfp, hp0, hp1]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum, cpnEOM_def, Fin.sum_univ_two]
  have hhalf : (((1 / 2 : ℝ) * cpnLagrangian φ x : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (cpnLagrangian φ x : ℂ) := by push_cast; ring
  rw [hhalf, ← smul_smul, ← smul_add]
  constructor
  · intro h
    have h2 := congrArg ((2 : ℂ) • ·) h
    simpa [smul_smul] using h2
  · intro h
    rw [h, smul_zero]

/-- Chiral instanton equivalence: `IsInstantonAt 1 φ x ↔ covDerivMinus φ x = 0` (Eq. (2.39)). -/
theorem isInstantonAt_one_iff_covDerivMinus_eq_zero (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    IsInstantonAt 1 φ x ↔ covDerivMinus φ x = 0 := by
  have hII : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  constructor
  · intro h
    have hd := covDeriv_one_of_isInstantonAt (Or.inl rfl) h
    rw [covDerivMinus_def, hd, Complex.ofReal_one, one_mul, smul_smul, hII,
      neg_one_smul, add_neg_cancel, smul_zero]
  · intro h
    apply isInstantonAt_of_covDeriv_one (Or.inl rfl)
    rw [covDerivMinus_def] at h
    have h0 : covDeriv 0 φ x + Complex.I • covDeriv 1 φ x = 0 := by
      have h2 := congrArg ((2 : ℂ) • ·) h
      simpa [smul_smul] using h2
    have h1 : Complex.I • covDeriv 1 φ x = -covDeriv 0 φ x := eq_neg_of_add_eq_zero_right h0
    have h2 := congrArg ((-Complex.I) • ·) h1
    rw [smul_smul, neg_mul, hII, neg_neg, one_smul, smul_neg] at h2
    simpa [Complex.ofReal_one] using h2

/-- Anti-instanton equivalence: `IsInstantonAt (-1) φ x ↔ covDerivPlus φ x = 0` (Eq. (2.39)). -/
theorem isInstantonAt_neg_one_iff_covDerivPlus_eq_zero (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    IsInstantonAt (-1) φ x ↔ covDerivPlus φ x = 0 := by
  have hII : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  constructor
  · intro h
    have hd := covDeriv_one_of_isInstantonAt (Or.inr rfl) h
    rw [covDerivPlus_def, hd, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul,
      smul_neg, smul_smul, hII, neg_one_smul, neg_neg, sub_self, smul_zero]
  · intro h
    apply isInstantonAt_of_covDeriv_one (Or.inr rfl)
    rw [covDerivPlus_def] at h
    have h0 : covDeriv 0 φ x - Complex.I • covDeriv 1 φ x = 0 := by
      have h2 := congrArg ((2 : ℂ) • ·) h
      simpa [smul_smul] using h2
    have h1 : Complex.I • covDeriv 1 φ x = covDeriv 0 φ x := (sub_eq_zero.mp h0).symm
    have h2 := congrArg ((-Complex.I) • ·) h1
    rw [smul_smul, neg_mul, hII, neg_neg, one_smul] at h2
    simpa [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, neg_smul] using h2

/-- True gauge-covariant identity correcting Eq. (2.36): expanding
$\partial_- D_+ \phi + \partial_+ D_- \phi$ produces $\{D_+, D_-\}\phi$ plus gauge-connection terms
$(\phi^\dagger \partial_0 \phi) D_0 \phi + (\phi^\dagger \partial_1 \phi) D_1 \phi$. -/
theorem coordDerivPM_covDerivPM_add_eq (φ : Spacetime2D → Multiplet N) (x : Spacetime2D)
    (hφ : ContDiffAt ℝ 2 φ x) :
    coordDerivMinus (covDerivPlus φ) x + coordDerivPlus (covDerivMinus φ) x =
      covDerivMinusAlong φ (covDerivPlus φ) x + covDerivPlusAlong φ (covDerivMinus φ) x +
        (1 / 2 : ℂ) • (inner ℂ (φ x) (coordDeriv 0 φ x) • covDeriv 0 φ x +
          inner ℂ (φ x) (coordDeriv 1 φ x) • covDeriv 1 φ x) := by
  have hcov_diff : ∀ μ : Fin 2, DifferentiableAt ℝ (covDeriv μ φ) x := fun μ ↦ by
    have hfn : covDeriv μ φ = fun y ↦ covDerivAlong φ μ φ y :=
      funext fun y ↦ by rw [covDeriv_def, covDerivAlong_def]
    rw [hfn]
    exact covDerivAlong_differentiableAt hφ hφ μ
  have hd0 := hcov_diff 0
  have hd1 := hcov_diff 1
  have hdm : covDerivMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (covDeriv 0 φ y + Complex.I • covDeriv 1 φ y) :=
    funext fun y ↦ covDerivMinus_def φ y
  have hfp' : covDerivPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (covDeriv 0 φ y + (-Complex.I) • covDeriv 1 φ y) :=
    funext fun y ↦ by rw [covDerivPlus_def, neg_smul, sub_eq_add_neg]
  have hlin_cd : ∀ (a b : Spacetime2D → Multiplet N) (c : ℂ) (μ : Fin 2),
      DifferentiableAt ℝ a x → DifferentiableAt ℝ b x →
      coordDeriv μ (fun y ↦ (1 / 2 : ℂ) • (a y + c • b y)) x =
        (1 / 2 : ℂ) • (coordDeriv μ a x + c • coordDeriv μ b x) := by
    intro a b c μ ha hb
    have hbc : DifferentiableAt ℝ (fun y ↦ c • b y) x :=
      (hb.hasFDerivAt.const_smul c).differentiableAt
    have hsum : DifferentiableAt ℝ (fun y ↦ a y + c • b y) x := ha.add hbc
    rw [coordDeriv_const_smul (1 / 2 : ℂ) hsum μ, coordDeriv_add ha hbc μ,
      coordDeriv_const_smul c hb μ]
  have hcd_m : coordDerivMinus (covDerivPlus φ) x =
      (1 / 4 : ℂ) • (coordDeriv 0 (covDeriv 0 φ) x +
        (-Complex.I) • coordDeriv 0 (covDeriv 1 φ) x +
        Complex.I • (coordDeriv 1 (covDeriv 0 φ) x +
          (-Complex.I) • coordDeriv 1 (covDeriv 1 φ) x)) := by
    rw [coordDerivMinus_def, hfp', hlin_cd _ _ (-Complex.I) 0 hd0 hd1,
      hlin_cd _ _ (-Complex.I) 1 hd0 hd1]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcd_p : coordDerivPlus (covDerivMinus φ) x =
      (1 / 4 : ℂ) • (coordDeriv 0 (covDeriv 0 φ) x +
        Complex.I • coordDeriv 0 (covDeriv 1 φ) x -
        Complex.I • (coordDeriv 1 (covDeriv 0 φ) x +
          Complex.I • coordDeriv 1 (covDeriv 1 φ) x)) := by
    rw [coordDerivPlus_def, hdm, hlin_cd _ _ Complex.I 0 hd0 hd1,
      hlin_cd _ _ Complex.I 1 hd0 hd1]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcd_sum : coordDerivMinus (covDerivPlus φ) x + coordDerivPlus (covDerivMinus φ) x =
      (1 / 2 : ℂ) • (coordDeriv 0 (covDeriv 0 φ) x + coordDeriv 1 (covDeriv 1 φ) x) := by
    rw [hcd_m, hcd_p]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hm0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 0
  have hm1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 Complex.I 1
  have hp0 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 0
  have hp1 := covDerivAlong_linear_expand hφ _ _ hd0 hd1 (-Complex.I) 1
  have hcov_sum : covDerivMinusAlong φ (covDerivPlus φ) x +
      covDerivPlusAlong φ (covDerivMinus φ) x =
      (1 / 2 : ℂ) • (covDerivAlong φ 0 (covDeriv 0 φ) x +
        covDerivAlong φ 1 (covDeriv 1 φ) x) := by
    rw [covDerivMinusAlong_def, covDerivPlusAlong_def, hdm, hm0, hm1, hfp', hp0, hp1]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcd_sum, hcov_sum, covDerivAlong_def, covDerivAlong_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Counterexample witness for Eq. (2.36) (`current_draft.tex`, line 963): evaluating
$\partial_- D_+ \phi + \partial_+ D_- \phi + \pi\rho\,\phi$ on the $N=2$ BPST instanton ($s=1$,
$a=0$, $\Omega=1$) at $x = (1, 0)$ does **not** vanish. -/
theorem erratum_eq_963_bpst_counterexample :
    let u : Multiplet 2 := EuclideanSpace.single 0 1
    let v : Multiplet 2 := EuclideanSpace.single 1 1
    let φ := bpstInstanton 1 u v 0 1
    let x : Spacetime2D := WithLp.toLp 2 ![1, 0]
    coordDerivMinus (covDerivPlus φ) x + coordDerivPlus (covDerivMinus φ) x +
      ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) • φ x ≠ 0 := by
  intro u v φ x
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have huv : inner ℂ u v = 0 := by
    rw [PiLp.inner_apply]; simp [u, v]
  have hΩ : (0 : ℝ) < 1 := one_pos
  have hinst : ∀ y, IsInstantonAt 1 φ y :=
    fun y ↦ isInstantonAt_bpstInstanton (Or.inl rfl) hu hv huv 0 hΩ y
  have hunit : ∀ y, ‖φ y‖ ^ 2 = 1 := fun y ↦
    (isUnitMultiplet_iff _ _).mp (isUnitMultiplet_bpstInstanton (Or.inl rfl) hu hv huv 0 hΩ) y
      (mem_univ y)
  have hφ : ContDiffAt ℝ 2 φ x := contDiffAt_bpstInstanton (Or.inl rfl) hu hv huv 0 hΩ x
  have hdm_zero : ∀ y, covDerivMinus φ y = 0 := fun y ↦
    (isInstantonAt_one_iff_covDerivMinus_eq_zero φ y).mp (hinst y)
  have hdm_fun0 : covDerivMinus φ = fun _ ↦ (0 : Multiplet 2) := funext hdm_zero
  have hpd_dm : coordDerivPlus (covDerivMinus φ) x = 0 := by
    rw [hdm_fun0, coordDerivPlus_def, coordDeriv_const, coordDeriv_const]
    simp
  have heom : cpnEOM φ x := cpnEOM_bpstInstanton (Or.inl rfl) hu hv huv 0 hΩ x
  have hanti := (anticommutator_covDerivPM_add_half_lagrangian_iff_cpnEOM hφ).mpr heom
  have hcda0 : covDerivPlusAlong φ (covDerivMinus φ) x = 0 := by
    rw [hdm_fun0, covDerivPlusAlong_def, covDerivAlong_def, covDerivAlong_def, coordDeriv_const,
      coordDeriv_const]
    simp
  rw [hcda0, zero_add] at hanti
  have hL : cpnLagrangian φ x = 2 * Real.pi * topoChargeDensity φ x := by
    have hs := (isInstantonAt_iff_bogomolnyi_eq (Or.inl rfl) hφ
      (Filter.Eventually.of_forall hunit)).mp (hinst x)
    linarith
  have hhalfL : (1 / 2 : ℝ) * cpnLagrangian φ x = Real.pi * topoChargeDensity φ x := by
    rw [hL]; ring
  rw [hhalfL] at hanti
  have hcorr := coordDerivPM_covDerivPM_add_eq φ x hφ
  have hmain : coordDerivMinus (covDerivPlus φ) x + coordDerivPlus (covDerivMinus φ) x +
      ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) • φ x =
      (1 / 2 : ℂ) • (inner ℂ (φ x) (coordDeriv 0 φ x) • covDeriv 0 φ x +
        inner ℂ (φ x) (coordDeriv 1 φ x) • covDeriv 1 φ x) := by
    rw [hcorr, hcda0, add_zero]
    calc
      covDerivMinusAlong φ (covDerivPlus φ) x +
          (1 / 2 : ℂ) • (inner ℂ (φ x) (coordDeriv 0 φ x) • covDeriv 0 φ x +
            inner ℂ (φ x) (coordDeriv 1 φ x) • covDeriv 1 φ x) +
          ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) • φ x
        = (covDerivMinusAlong φ (covDerivPlus φ) x +
            ((Real.pi * topoChargeDensity φ x : ℝ) : ℂ) • φ x) +
          (1 / 2 : ℂ) • (inner ℂ (φ x) (coordDeriv 0 φ x) • covDeriv 0 φ x +
            inner ℂ (φ x) (coordDeriv 1 φ x) • covDeriv 1 φ x) := by module
      _ = _ := by rw [hanti, zero_add]
  rw [hmain]
  have hinner_gauge : ∀ μ : Fin 2, inner ℂ (φ x) (coordDeriv μ φ x) =
      Complex.I * ((bpstGaugeField (-1) 1 0 1 x μ : ℝ) : ℂ) := by
    intro μ
    have hpg := pseudoGaugeField_bpstInstanton_eq (Or.inl rfl) one_ne_zero hu hv huv 0 hΩ x μ
    rw [pseudoGaugeField_def, inner_coordDeriv_multiplet_eq_neg
      (hφ.differentiableAt (by simp)) (Filter.Eventually.of_forall hunit) μ] at hpg
    have heq := congrArg (Complex.I * ·) hpg
    have hlhs : Complex.I * ((Complex.I / (2 * ((1 : ℝ) : ℂ))) *
        (-inner ℂ (φ x) (coordDeriv μ φ x) - inner ℂ (φ x) (coordDeriv μ φ x))) =
        inner ℂ (φ x) (coordDeriv μ φ x) := by
      calc Complex.I * ((Complex.I / (2 * ((1 : ℝ) : ℂ))) *
            (-inner ℂ (φ x) (coordDeriv μ φ x) - inner ℂ (φ x) (coordDeriv μ φ x)))
          = -(Complex.I ^ 2) * inner ℂ (φ x) (coordDeriv μ φ x) := by
            rw [Complex.ofReal_one, mul_one]; ring
        _ = inner ℂ (φ x) (coordDeriv μ φ x) := by rw [Complex.I_sq]; ring
    exact hlhs.symm.trans heq
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hxn : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hx0, hx1]
  have ha0 : inner ℂ (φ x) (coordDeriv 0 φ x) = 0 := by
    rw [hinner_gauge 0, bpstGaugeField_def]
    simp [Fin.sum_univ_two, hx1]
  have ha1 : inner ℂ (φ x) (coordDeriv 1 φ x) = Complex.I / 2 := by
    rw [hinner_gauge 1, bpstGaugeField_def]
    simp [Fin.sum_univ_two, hx0, hxn]; norm_num; ring
  have hd1 : covDeriv 1 φ x = Complex.I • covDeriv 0 φ x := by
    simpa using covDeriv_one_of_isInstantonAt (Or.inl rfl) (hinst x)
  rw [ha0, zero_smul, zero_add, ha1, hd1, smul_smul, smul_smul]
  have hscal : (1 / 2 : ℂ) * (Complex.I / 2) * Complex.I = -(1 / 4 : ℂ) := by
    calc (1 / 2 : ℂ) * (Complex.I / 2) * Complex.I = (Complex.I ^ 2) / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_sq]; ring
  rw [hscal]
  intro hz
  have hd0z : covDeriv 0 φ x = 0 := by
    have hc := congrArg ((-4 : ℂ) • ·) hz
    simpa [smul_smul] using hc
  have hcd0 : coordDeriv 0 φ x = 0 := by
    rw [covDeriv_def, ha0, zero_smul, sub_zero] at hd0z
    exact hd0z
  let L0 : Multiplet 2 →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin 2 ↦ ℂ) 0).restrictScalars ℝ)
  have hfd_φ := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hLφ : HasFDerivAt (fun y ↦ L0 (φ y)) (L0.comp (fderiv ℝ φ x)) x :=
    L0.hasFDerivAt.comp x hfd_φ
  have hfd_g1 : HasFDerivAt (fun y ↦ L0 (φ y) * L0 (φ y))
      (L0 (φ x) • (L0.comp (fderiv ℝ φ x)) + L0 (φ x) • (L0.comp (fderiv ℝ φ x))) x :=
    hLφ.mul hLφ
  have hg1_zero : coordDeriv 0 (fun y ↦ L0 (φ y) * L0 (φ y)) x = 0 := by
    rw [coordDeriv_def, hfd_g1.fderiv]
    simp [← coordDeriv_def, hcd0]
  have hg_eq : (fun y ↦ L0 (φ y) * L0 (φ y)) = fun y ↦ (y 0 * y 0 + y 1 * y 1 + 1)⁻¹ := by
    funext y
    have hL0 : L0 (φ y) = ‖bpstOmega 1 u v 0 1 y‖⁻¹ := by
      have hom : (bpstOmega 1 u v 0 1 y) 0 = 1 := by
        rw [bpstOmega_def]
        simp [u, v]
      have hφ0 : (φ y) 0 = ((‖bpstOmega 1 u v 0 1 y‖⁻¹ : ℝ) : ℂ) := by
        simp [φ, bpstInstanton_def, normalizeMultiplet_def, hom]
      simp [L0, hφ0]
    have hnsq := norm_sq_bpstOmega (Or.inl rfl) hu hv huv 0 1 y
    have hyn : ‖y - 0‖ ^ 2 + 1 ^ 2 = y 0 * y 0 + y 1 * y 1 + 1 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, one_pow]
      ring
    rw [hL0, ← sq, inv_pow, hnsq, hyn]
  let p0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hden_ne : x 0 * x 0 + x 1 * x 1 + 1 ≠ 0 := by positivity
  have h0m : HasFDerivAt (fun y : Spacetime2D ↦ y 0 * y 0) ((2 * x 0) • p0) x := by
    have h := (p0.hasFDerivAt (x := x)).mul (p0.hasFDerivAt (x := x))
    rwa [show p0 x • p0 + p0 x • p0 = (2 * x 0) • p0 by ext v; simp [p0]; ring] at h
  have h1m : HasFDerivAt (fun y : Spacetime2D ↦ y 1 * y 1) ((2 * x 1) • p1) x := by
    have h := (p1.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    rwa [show p1 x • p1 + p1 x • p1 = (2 * x 1) • p1 by ext v; simp [p1]; ring] at h
  have hsum : HasFDerivAt (fun y : Spacetime2D ↦ y 0 * y 0 + y 1 * y 1 + 1)
      ((2 * x 0) • p0 + (2 * x 1) • p1) x :=
    (h0m.add h1m).add_const (1 : ℝ)
  have hinv' : HasFDerivAt (fun y : Spacetime2D ↦ (y 0 * y 0 + y 1 * y 1 + 1)⁻¹)
      (-((x 0 * x 0 + x 1 * x 1 + 1) ^ 2)⁻¹ • ((2 * x 0) • p0 + (2 * x 1) • p1)) x :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt x hsum
  have hg2_val : coordDeriv 0 (fun y : Spacetime2D ↦ (y 0 * y 0 + y 1 * y 1 + 1)⁻¹) x =
      -(1 / 2 : ℝ) := by
    rw [coordDeriv_def, hinv'.fderiv]
    simp [p0, p1, hx0, hx1]
    norm_num
  rw [hg_eq, hg2_val] at hg1_zero
  norm_num at hg1_zero

end ComplexCoords

/-! ### 2. Complex stress tensor components -/

section ComplexStressTensor

/-- Complex stress tensor component $T_{++} = \frac{1}{4}(T_{00} - T_{11} - 2i T_{01})$. -/
def cpnStressTensorPP (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) - (cpnStressTensor φ x 1 1 : ℂ) -
    2 * Complex.I * (cpnStressTensor φ x 0 1 : ℂ))

/-- Complex stress tensor component $T_{--} = \frac{1}{4}(T_{00} - T_{11} + 2i T_{01})$. -/
def cpnStressTensorMM (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) - (cpnStressTensor φ x 1 1 : ℂ) +
    2 * Complex.I * (cpnStressTensor φ x 0 1 : ℂ))

/-- Complex stress tensor component $T_{+-} = \frac{1}{4}(T_{00} + T_{11}) = 0$. -/
def cpnStressTensorPM (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) + (cpnStressTensor φ x 1 1 : ℂ))

theorem cpnStressTensorPP_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorPP φ x =
      (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) - (cpnStressTensor φ x 1 1 : ℂ) -
        2 * Complex.I * (cpnStressTensor φ x 0 1 : ℂ)) := by rfl

theorem cpnStressTensorMM_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorMM φ x =
      (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) - (cpnStressTensor φ x 1 1 : ℂ) +
        2 * Complex.I * (cpnStressTensor φ x 0 1 : ℂ)) := by rfl

theorem cpnStressTensorPM_def (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorPM φ x =
      (1 / 4 : ℂ) * ((cpnStressTensor φ x 0 0 : ℂ) + (cpnStressTensor φ x 1 1 : ℂ)) := by rfl

theorem cpnStressTensorPP_eq_inner (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorPP φ x = 2 * inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) := by
  rw [cpnStressTensorPP_def]
  simp only [cpnStressTensor_def, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
    inner_multiplet_self, Complex.ofReal_re, cpnLagrangian_def, Fin.sum_univ_two]
  rw [covDerivMinus_def, covDerivPlus_def, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_multiplet_self, inner_multiplet_self]
  set z := inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)
  have hz10 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) = starRingEnd ℂ z :=
    (inner_conj_symm _ _).symm
  have hconj2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
  have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  have hre : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
    apply Complex.ext <;> simp
  rw [hz10]
  simp only [map_div₀, map_one, hconj2, hconjI]
  push_cast
  rw [hre]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cpnStressTensorMM_eq_inner (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorMM φ x = 2 * inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) := by
  rw [cpnStressTensorMM_def]
  simp only [cpnStressTensor_def, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
    inner_multiplet_self, Complex.ofReal_re, cpnLagrangian_def, Fin.sum_univ_two]
  rw [covDerivPlus_def, covDerivMinus_def, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_multiplet_self, inner_multiplet_self]
  set z := inner ℂ (covDeriv 0 φ x) (covDeriv 1 φ x)
  have hz10 : inner ℂ (covDeriv 1 φ x) (covDeriv 0 φ x) = starRingEnd ℂ z :=
    (inner_conj_symm _ _).symm
  have hconj2 : starRingEnd ℂ (2 : ℂ) = (2 : ℂ) := map_ofNat _ 2
  have hconjI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  have hre : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
    apply Complex.ext <;> simp
  rw [hz10]
  simp only [map_div₀, map_one, hconj2, hconjI]
  push_cast
  rw [hre]
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp]
theorem cpnStressTensorPM_eq_zero (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnStressTensorPM φ x = 0 := by
  rw [cpnStressTensorPM_def]
  have htr : ((cpnStressTensor φ x 0 0 + cpnStressTensor φ x 1 1 : ℝ) : ℂ) = 0 := by
    rw [cpnStressTensor_trace]; simp
  push_cast at htr
  rw [htr, mul_zero]

end ComplexStressTensor

end

end Papers.arxiv_2509_05081
