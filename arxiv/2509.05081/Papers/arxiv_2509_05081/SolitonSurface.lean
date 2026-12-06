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

public import Papers.arxiv_2509_05081.CPNLax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# General Sym-Tafel Soliton Surfaces and $\mathbb{CP}^{N-1}$ Surface Geometry

This module formalizes the general Sym-Tafel immersion construction (Section 2.2) and the
$\mathbb{CP}^{N-1}$ soliton surface metric and area element (Section 2.3) of Ferko, Galli,
Huang, and Tartaglino-Mazzucchelli (`arXiv:2509.05081v1`):

1. Lax curvature conventions (`laxCurvature`, `laxCurvatureAlt`) and sign-flip equivalence
   (Eqs. (2.58)–(2.60)).
2. Entrywise spectral derivative `matDerivZ`, Sym-Tafel immersion
   $r(x, z) = \Phi(x, z)^{-1} \partial_z \Phi(x, z)$ (`symTafelImmersion`), tangent identity
   $r_\mu = \Phi^{-1} (\partial_z L_\mu) \Phi$ (`symTafelTangent_eq`), pullback metric
   $g_{\mu\nu} = -\mathrm{tr}((\partial_z L_\mu)(\partial_z L_\nu))$, mixed-partial commutator
   identity $r_{\mu\nu} - r_{\nu\mu} = \Phi^{-1} \partial_z (\text{curvature}) \Phi$, and the
   monodromy period identity $\int_0^L \Phi^{-1} (\partial_z L_\sigma) \Phi\, d\sigma =
   M(z)^{-1} \partial_z M(z)$ (Eqs. (2.61)–(2.74)).
3. Complexified $\mathbb{CP}^{N-1}$ soliton surface metric (`cpnSolitonMetricPP`,
   `cpnSolitonMetricMM`, `cpnSolitonMetricPM`), real $\mathfrak{su}(N)$ Lax pair at $z = i\lambda$,
   complex and real determinant/area formulas, and Cauchy-Schwarz non-negativity
   (Eqs. (2.75)–(2.85)).

## Source correspondence

Corresponds to Sections 2.2 and 2.3
(lines 1073–1267) of `current_draft.tex`.
-/

public section

open Matrix Set Complex intervalIntegral
open scoped Topology

namespace Papers.arxiv_2509_05081

noncomputable section

variable {N : ℕ}

/-! ### 1. Lax curvature conventions and complex spectral derivative -/

section SymTafelCalculus

/-- Curvature $\partial_\mu L_\nu - \partial_\nu L_\mu - [L_\mu, L_\nu]$ of a 2D Lax connection
in the paper's sign convention (Eq. (2.58)). -/
def laxCurvature (L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  matCoordDeriv μ (fun y ↦ L ν y z) x - matCoordDeriv ν (fun y ↦ L μ y z) x -
    ⁅L μ x z, L ν x z⁆

/-- Curvature $\partial_\mu \mathfrak{L}_\nu - \partial_\nu \mathfrak{L}_\mu +
[\mathfrak{L}_\mu, \mathfrak{L}_\nu]$ in the opposite sign convention (Eq. (2.59)). -/
def laxCurvatureAlt (L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  matCoordDeriv μ (fun y ↦ L ν y z) x - matCoordDeriv ν (fun y ↦ L μ y z) x +
    ⁅L μ x z, L ν x z⁆

theorem laxCurvature_def (L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) :
    laxCurvature L μ ν x z =
      matCoordDeriv μ (fun y ↦ L ν y z) x - matCoordDeriv ν (fun y ↦ L μ y z) x -
        ⁅L μ x z, L ν x z⁆ := by rfl

theorem laxCurvatureAlt_def (L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) :
    laxCurvatureAlt L μ ν x z =
      matCoordDeriv μ (fun y ↦ L ν y z) x - matCoordDeriv ν (fun y ↦ L μ y z) x +
        ⁅L μ x z, L ν x z⁆ := by rfl

/-- Sign-flip dictionary $\mathfrak{L}_\mu = -L_\mu$ between the two Lax curvature conventions
(Eqs. (2.58)–(2.59)). -/
theorem laxCurvatureAlt_neg {L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {μ ν : Fin 2} {x : Spacetime2D} {z : ℂ}
    (hLμ : MatDifferentiableAt (fun y ↦ L μ y z) x)
    (hLν : MatDifferentiableAt (fun y ↦ L ν y z) x) :
    laxCurvatureAlt (fun α y w ↦ -L α y w) μ ν x z = -laxCurvature L μ ν x z := by
  rw [laxCurvatureAlt_def, laxCurvature_def]
  have hneg : ∀ (α : Fin 2) (M : Spacetime2D → Matrix (Fin N) (Fin N) ℂ),
      MatDifferentiableAt M x →
      matCoordDeriv α (fun y ↦ -M y) x = -matCoordDeriv α M x := by
    intro α M hM
    have hfn : (fun y ↦ -M y) = fun y ↦ (-1 : ℂ) • M y := funext fun y ↦ by simp
    rw [hfn, matCoordDeriv_const_smul (-1 : ℂ) hM α]
    simp
  rw [hneg μ _ hLν, hneg ν _ hLμ]
  have hlie : ⁅-L μ x z, -L ν x z⁆ = ⁅L μ x z, L ν x z⁆ := by
    rw [Ring.lie_def, Ring.lie_def]; simp
  rw [hlie]
  abel

/-- Entrywise derivative $\partial_z F(z)$ with respect to the complex spectral parameter. -/
def matDerivZ (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ deriv (fun w ↦ F w i j) z

theorem matDerivZ_def (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    matDerivZ F z = Matrix.of fun i j ↦ deriv (fun w ↦ F w i j) z := by rfl

theorem matDerivZ_apply (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) :
    matDerivZ F z i j = deriv (fun w ↦ F w i j) z := by rfl

/-- Entrywise complex differentiability of a matrix-valued function of $z$. -/
def MatCDifferentiableAt (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Prop :=
  ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ F w i j) z

theorem matCDifferentiableAt_iff (F : ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    MatCDifferentiableAt F z ↔ ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ F w i j) z :=
  Iff.rfl

theorem matCDifferentiableAt_add {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    MatCDifferentiableAt (fun w ↦ A w + B w) z :=
  fun i j ↦ (hA i j).add (hB i j)

theorem matCDifferentiableAt_sub {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    MatCDifferentiableAt (fun w ↦ A w - B w) z :=
  fun i j ↦ (hA i j).sub (hB i j)

theorem matCDifferentiableAt_mul {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    MatCDifferentiableAt (fun w ↦ A w * B w) z := by
  intro i j
  have hfn : (fun w ↦ (A w * B w) i j) = fun w ↦ ∑ k : Fin N, A w i k * B w k j :=
    funext fun w ↦ by simp [Matrix.mul_apply]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)

theorem matCDifferentiableAt_commutator {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    MatCDifferentiableAt (fun w ↦ ⁅A w, B w⁆) z := by
  have hfn : (fun w ↦ ⁅A w, B w⁆) = fun w ↦ A w * B w - B w * A w :=
    funext fun w ↦ Ring.lie_def _ _
  rw [hfn]
  exact matCDifferentiableAt_sub (matCDifferentiableAt_mul hA hB) (matCDifferentiableAt_mul hB hA)

theorem matDerivZ_add {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    matDerivZ (fun w ↦ A w + B w) z = matDerivZ A z + matDerivZ B z := by
  ext i j
  simp only [matDerivZ_apply, Matrix.add_apply]
  exact deriv_add (hA i j) (hB i j)

theorem matDerivZ_sub {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    matDerivZ (fun w ↦ A w - B w) z = matDerivZ A z - matDerivZ B z := by
  ext i j
  simp only [matDerivZ_apply, Matrix.sub_apply]
  exact deriv_sub (hA i j) (hB i j)

theorem matDerivZ_const_smul (c : ℂ) {F : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hF : MatCDifferentiableAt F z) :
    matDerivZ (fun w ↦ c • F w) z = c • matDerivZ F z := by
  ext i j
  simp only [matDerivZ_apply, Matrix.smul_apply, smul_eq_mul]
  exact deriv_const_mul c (hF i j)

theorem matDerivZ_mul {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    matDerivZ (fun w ↦ A w * B w) z = matDerivZ A z * B z + A z * matDerivZ B z := by
  ext i j
  simp only [matDerivZ_apply, Matrix.mul_apply, Matrix.add_apply]
  have hd : ∀ k : Fin N, DifferentiableAt ℂ (fun w ↦ A w i k * B w k j) z :=
    fun k ↦ (hA i k).mul (hB k j)
  have hsum : deriv (fun w ↦ ∑ k : Fin N, A w i k * B w k j) z =
      ∑ k : Fin N, deriv (fun w ↦ A w i k * B w k j) z :=
    deriv_fun_sum fun k _ ↦ hd k
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact deriv_mul (hA i k) (hB k j)

theorem matDerivZ_commutator {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hB : MatCDifferentiableAt B z) :
    matDerivZ (fun w ↦ ⁅A w, B w⁆) z = ⁅matDerivZ A z, B z⁆ + ⁅A z, matDerivZ B z⁆ := by
  have hfn : (fun w ↦ ⁅A w, B w⁆) = fun w ↦ A w * B w - B w * A w :=
    funext fun w ↦ Ring.lie_def _ _
  rw [hfn, matDerivZ_sub (matCDifferentiableAt_mul hA hB) (matCDifferentiableAt_mul hB hA),
    matDerivZ_mul hA hB, matDerivZ_mul hB hA, Ring.lie_def, Ring.lie_def]
  abel

private lemma differentiableAt_finset_prod {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAlgebra 𝕜 ℂ]
    {s : Finset ι} {f : ι → E → ℂ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    DifferentiableAt 𝕜 (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const (1 : ℂ)
  | insert a s ha ih =>
    have hfn : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma matDifferentiableAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Matrix (Fin N) (Fin N) ℂ) (x : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
  have hfn : (fun y ↦ (A y).det) = fun y ↦
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, A y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod fun i _ ↦ hA (σ i) i).const_mul _

private lemma matCDifferentiableAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → Matrix (Fin N) (Fin N) ℂ) (x : E)
    (hA : ∀ i j, DifferentiableAt ℂ (fun y ↦ A y i j) x) :
    DifferentiableAt ℂ (fun y ↦ (A y).det) x := by
  have hfn : (fun y ↦ (A y).det) = fun y ↦
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, A y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_finset_prod fun i _ ↦ hA (σ i) i).const_mul _

private lemma matDifferentiableAt_adjugate_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E → Matrix (Fin N) (Fin N) ℂ) (x : E)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) (i j : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (A y).adjugate i j) x := by
  have hfn : (fun y ↦ (A y).adjugate i j) =
      fun y ↦ ((A y).updateRow j (Pi.single i (1 : ℂ))).det :=
    funext fun y ↦ Matrix.adjugate_apply (A y) i j
  rw [hfn]
  refine matDifferentiableAt_det _ x fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr
    simp [Matrix.updateRow_self]
  · have heq : (fun y ↦ (A y).updateRow j (Pi.single i (1 : ℂ)) r s) = fun y ↦ A y r s :=
      funext fun y ↦ congrFun (Matrix.updateRow_ne hr) s
    rw [heq]
    exact hA r s

theorem matDifferentiableAt_inv {A : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hdet : IsUnit (A x).det) :
    MatDifferentiableAt (fun y ↦ (A y)⁻¹) x := by
  rw [matDifferentiableAt_iff]
  intro i j
  have hinv_eq : (fun y ↦ (A y)⁻¹ i j) = fun y ↦ (A y).det⁻¹ * (A y).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [hinv_eq]
  have hd_det : DifferentiableAt ℝ (fun y ↦ (A y).det) x :=
    matDifferentiableAt_det A x fun r s ↦ (matDifferentiableAt_iff A x).mp hA r s
  have hd_adj : DifferentiableAt ℝ (fun y ↦ (A y).adjugate i j) x :=
    matDifferentiableAt_adjugate_apply A x ((matDifferentiableAt_iff A x).mp hA) i j
  exact (hd_det.inv hdet.ne_zero).mul hd_adj

theorem matCDifferentiableAt_inv {A : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hdet : IsUnit (A z).det) :
    MatCDifferentiableAt (fun w ↦ (A w)⁻¹) z := by
  rw [matCDifferentiableAt_iff]
  intro i j
  have hinv_eq : (fun w ↦ (A w)⁻¹ i j) = fun w ↦ (A w).det⁻¹ * (A w).adjugate i j := by
    funext w
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [hinv_eq]
  have hd_det : DifferentiableAt ℂ (fun w ↦ (A w).det) z :=
    matCDifferentiableAt_det A z fun r s ↦ (matCDifferentiableAt_iff A z).mp hA r s
  have hd_adj : DifferentiableAt ℂ (fun w ↦ (A w).adjugate i j) z :=
    Matrix.differentiableAt_adjugate_apply A z ((matCDifferentiableAt_iff A z).mp hA) i j
  exact (hd_det.inv hdet.ne_zero).mul hd_adj

theorem matCoordDeriv_inv {A : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (hdet : IsUnit (A x).det) (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ (A y)⁻¹) x = -(A x)⁻¹ * matCoordDeriv μ A x * (A x)⁻¹ := by
  have hd_det : DifferentiableAt ℝ (fun y ↦ (A y).det) x :=
    matDifferentiableAt_det A x ((matDifferentiableAt_iff A x).mp hA)
  have hev : ∀ᶠ y in 𝓝 x, A y * (A y)⁻¹ = 1 :=
    (hd_det.continuousAt.eventually_ne hdet.ne_zero).mono fun y hy ↦
      Matrix.mul_nonsing_inv (A y) hy.isUnit
  have hconst : matCoordDeriv μ (fun y ↦ A y * (A y)⁻¹) x = 0 := by
    ext i j
    have hij : (fun y ↦ (A y * (A y)⁻¹) i j) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) i j :=
      hev.mono fun y hy ↦ congrFun (congrFun hy i) j
    rw [matCoordDeriv_apply, coordDeriv_def, Filter.EventuallyEq.fderiv_eq hij]
    simp [(hasFDerivAt_const ((1 : Matrix (Fin N) (Fin N) ℂ) i j) x).fderiv]
  have hprod := matCoordDeriv_mul hA (matDifferentiableAt_inv hA hdet) μ
  rw [hconst] at hprod
  have hmul_left := congrArg (fun M ↦ (A x)⁻¹ * M) hprod.symm
  rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc (A x)⁻¹ (A x),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hmul_left
  have hsolve := eq_neg_of_add_eq_zero_right hmul_left
  rw [hsolve]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

theorem matDerivZ_inv {A : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hA : MatCDifferentiableAt A z) (hdet : IsUnit (A z).det) :
    matDerivZ (fun w ↦ (A w)⁻¹) z = -(A z)⁻¹ * matDerivZ A z * (A z)⁻¹ := by
  have hd_det : DifferentiableAt ℂ (fun w ↦ (A w).det) z :=
    matCDifferentiableAt_det A z ((matCDifferentiableAt_iff A z).mp hA)
  have hev : ∀ᶠ w in 𝓝 z, A w * (A w)⁻¹ = 1 :=
    (hd_det.continuousAt.eventually_ne hdet.ne_zero).mono fun w hw ↦
      Matrix.mul_nonsing_inv (A w) hw.isUnit
  have hconst : matDerivZ (fun w ↦ A w * (A w)⁻¹) z = 0 := by
    ext i j
    have hij : (fun w ↦ (A w * (A w)⁻¹) i j) =ᶠ[𝓝 z]
        fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) i j :=
      hev.mono fun w hw ↦ congrFun (congrFun hw i) j
    rw [matDerivZ_apply, Filter.EventuallyEq.deriv_eq hij]
    simp
  have hprod := matDerivZ_mul hA (matCDifferentiableAt_inv hA hdet)
  rw [hconst] at hprod
  have hmul_left := congrArg (fun M ↦ (A z)⁻¹ * M) hprod.symm
  rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc (A z)⁻¹ (A z),
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul] at hmul_left
  have hsolve := eq_neg_of_add_eq_zero_right hmul_left
  rw [hsolve]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]

private lemma contDiffAt_hasFDerivAt_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E × ℂ → ℂ} {p : E × ℂ}
    (hG : ContDiffAt ℝ 2 G p) (v : E × ℂ) :
    HasFDerivAt (fun q ↦ fderiv ℝ G q v) ((fderiv ℝ (fderiv ℝ G) p).flip v) p := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) p :=
    hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd := (h1.differentiableAt (by simp)).hasFDerivAt
  simpa using hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v p)

private lemma scalar_derivZ_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℂ → ℂ} {x : E} {z : ℂ}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, z))
    (hhol : ∀ᶠ p : E × ℂ in 𝓝 (x, z), DifferentiableAt ℂ (g p.1) p.2) :
    DifferentiableAt ℝ (fun y ↦ deriv (g y) z) x := by
  let G : E × ℂ → ℂ := Function.uncurry g
  let v2 : E × ℂ := ((0 : E), (1 : ℂ))
  have hG_ev : ∀ᶠ p in 𝓝 (x, z), DifferentiableAt ℝ G p :=
    (hg.eventually (by decide)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have heq : (fun y ↦ deriv (g y) z) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ G (y, z) v2 := by
    have hp1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (g y) z :=
      (continuousAt_id.prodMk continuousAt_const).eventually hhol
    have hp2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (y, z) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hG_ev
    refine (hp1.and hp2).mono fun y ⟨hyℂ, hyℝ⟩ ↦ ?_
    have hfℝ := hyℂ.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have h1 : fderiv ℝ (g y) z (1 : ℂ) = deriv (g y) z := by
      rw [hfℝ.fderiv]
      simp [ContinuousLinearMap.coe_restrictScalars']
    have hc := hyℝ.hasFDerivAt.comp (𝕜 := ℝ) z
      ((hasFDerivAt_const (𝕜 := ℝ) y z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    have h2 := congrArg (fun M : ℂ →L[ℝ] ℂ ↦ M (1 : ℂ)) hc.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.coe_id', id_eq] at h2
    dsimp only
    rw [← h1]
    exact h2
  have hd_rhs : DifferentiableAt ℝ (fun y ↦ fderiv ℝ G (y, z) v2) x := by
    simpa [Function.comp_def] using
      ((contDiffAt_hasFDerivAt_fderiv_apply hg v2).comp (𝕜 := ℝ) x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x))).differentiableAt
  exact hd_rhs.congr_of_eventuallyEq heq

private lemma scalar_dirDeriv_derivZ_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ → ℂ} {x : E} {z : ℂ} (e : E)
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (x, z))
    (hhol : ∀ᶠ p : E × ℂ in 𝓝 (x, z), DifferentiableAt ℂ (g p.1) p.2) :
    let G := Function.uncurry g
    fderiv ℝ (fun y ↦ deriv (g y) z) x e = fderiv ℝ (fderiv ℝ G) (x, z) (e, 0) (0, 1) ∧
      HasDerivAt (fun w ↦ fderiv ℝ (fun y ↦ g y w) x e)
        (fderiv ℝ (fderiv ℝ G) (x, z) (e, 0) (0, 1)) z := by
  intro G
  let v1 : E × ℂ := (e, (0 : ℂ))
  let v2 : E × ℂ := ((0 : E), (1 : ℂ))
  have hG_ev : ∀ᶠ p in 𝓝 (x, z), DifferentiableAt ℝ G p :=
    (hg.eventually (by decide)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hG_slice_w : ∀ p : E × ℂ, DifferentiableAt ℝ G p →
      ∀ u : ℂ, fderiv ℝ (g p.1) p.2 u = fderiv ℝ G p ((0 : E), u) := by
    intro p hp u
    have hc := hp.hasFDerivAt.comp (𝕜 := ℝ) p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    have hfd : fderiv ℝ (g p.1) p.2 =
        fderiv ℝ G p ∘SL ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℂ) := hc.fderiv
    rw [hfd]
    simp
  have hG_slice_y : ∀ p : E × ℂ, DifferentiableAt ℝ G p →
      fderiv ℝ (fun y ↦ g y p.2) p.1 e = fderiv ℝ G p v1 := by
    intro p hp
    have hc := hp.hasFDerivAt.comp (𝕜 := ℝ) p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
    have hfd : fderiv ℝ (fun y ↦ g y p.2) p.1 =
        fderiv ℝ G p ∘SL (ContinuousLinearMap.id ℝ E).prod 0 := hc.fderiv
    rw [hfd]
    simp [v1]
  have h_eq1 : ∀ᶠ y in 𝓝 x, deriv (g y) z = fderiv ℝ G (y, z) v2 := by
    have hp1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (g y) z :=
      (continuousAt_id.prodMk continuousAt_const).eventually hhol
    have hp2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (y, z) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hG_ev
    refine (hp1.and hp2).mono fun y ⟨hyℂ, hyℝ⟩ ↦ ?_
    have hd : HasDerivAt (g y) (deriv (g y) z) z := hyℂ.hasDerivAt
    have hfℝ : HasFDerivAt (g y)
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (g y) z)).restrictScalars ℝ) z :=
      hd.hasFDerivAt.restrictScalars ℝ
    have h1 := congrArg (fun M : ℂ →L[ℝ] ℂ ↦ M (1 : ℂ)) hfℝ.fderiv
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_id', id_eq, one_smul] at h1
    rw [← h1, hG_slice_w (y, z) hyℝ 1]
  have h_eq2 : ∀ᶠ w in 𝓝 z, fderiv ℝ (fun y ↦ g y w) x e = fderiv ℝ G (x, w) v1 := by
    have hp : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ G (x, w) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hG_ev
    exact hp.mono fun w hw ↦ hG_slice_y (x, w) hw
  have hL1 : HasFDerivAt (fun y ↦ fderiv ℝ G (y, z) v2)
      (((fderiv ℝ (fderiv ℝ G) (x, z)).flip v2).comp
        ((ContinuousLinearMap.id ℝ E).prod 0)) x := by
    simpa [Function.comp_def] using
      (contDiffAt_hasFDerivAt_fderiv_apply hg v2).comp (𝕜 := ℝ) x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x))
  have hsymm : IsSymmSndFDerivAt ℝ G (x, z) := hg.isSymmSndFDerivAt (by simp)
  have hlhs : fderiv ℝ (fun y ↦ deriv (g y) z) x e = fderiv ℝ (fderiv ℝ G) (x, z) v1 v2 := by
    rw [Filter.EventuallyEq.fderiv_eq h_eq1, hL1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, zero_apply, ContinuousLinearMap.flip_apply]
    rfl
  let ψ : ℂ → ℂ := fun w ↦ fderiv ℝ (fun y ↦ g y w) x e
  let D2 : (E × ℂ) →L[ℝ] (E × ℂ) →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ G) (x, z)
  let Lψ : ℂ →L[ℝ] ℂ := (D2.flip v1).comp ((0 : ℂ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℂ))
  have hLψ : HasFDerivAt ψ Lψ z := by
    have hL2 : HasFDerivAt (fun w ↦ fderiv ℝ G (x, w) v1) Lψ z := by
      simpa [Function.comp_def] using
        (contDiffAt_hasFDerivAt_fderiv_apply hg v1).comp (𝕜 := ℝ) z
          ((hasFDerivAt_const (𝕜 := ℝ) x z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact hL2.congr_of_eventuallyEq h_eq2
  have hCR : ∀ u : ℂ, Lψ (Complex.I * u) = Complex.I * Lψ u := by
    intro u
    have hcr_y : ∀ᶠ y in 𝓝 x,
        fderiv ℝ G (y, z) ((0 : E), Complex.I * u) =
          Complex.I * fderiv ℝ G (y, z) ((0 : E), u) := by
      have hp1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (g y) z :=
        (continuousAt_id.prodMk continuousAt_const).eventually hhol
      have hp2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (y, z) :=
        (continuousAt_id.prodMk continuousAt_const).eventually hG_ev
      refine (hp1.and hp2).mono fun y ⟨hyℂ, hyℝ⟩ ↦ ?_
      rw [← hG_slice_w (y, z) hyℝ (Complex.I * u), ← hG_slice_w (y, z) hyℝ u]
      have hfℝ : fderiv ℝ (g y) z = (fderiv ℂ (g y) z).restrictScalars ℝ :=
        (hyℂ.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfℝ]
      simp only [ContinuousLinearMap.coe_restrictScalars']
      have hmap := (fderiv ℂ (g y) z).map_smul Complex.I u
      simpa only [smul_eq_mul] using hmap
    have hA : HasFDerivAt (fun y ↦ fderiv ℝ G (y, z) ((0 : E), Complex.I * u))
        ((D2.flip ((0 : E), Complex.I * u)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) x := by
      simpa [Function.comp_def] using
        (contDiffAt_hasFDerivAt_fderiv_apply hg ((0 : E), Complex.I * u)).comp (𝕜 := ℝ) x
          ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x))
    have hB := (Complex.I • (ContinuousLinearMap.id ℝ ℂ)).hasFDerivAt.comp (𝕜 := ℝ) x
      ((contDiffAt_hasFDerivAt_fderiv_apply hg ((0 : E), u)).comp (𝕜 := ℝ) x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x)))
    have hB' : HasFDerivAt (fun y ↦ Complex.I * fderiv ℝ G (y, z) ((0 : E), u))
        ((Complex.I • (ContinuousLinearMap.id ℝ ℂ)).comp
          (((D2.flip ((0 : E), u)).comp ((ContinuousLinearMap.id ℝ E).prod 0)))) x := by
      simpa [Function.comp_def, smul_eq_mul] using hB
    have heq_fd := congrArg (fun M : E →L[ℝ] ℂ ↦ M e)
      (hA.unique (hB'.congr_of_eventuallyEq hcr_y))
    simp only [Lψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, zero_apply,
      smul_apply, smul_eq_mul] at heq_fd ⊢
    rw [hsymm.eq v1 ((0 : E), Complex.I * u), hsymm.eq v1 ((0 : E), u)] at heq_fd
    exact heq_fd
  have hLψ_lin : ∀ w : ℂ, Lψ w = w * Lψ 1 := by
    intro w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
    have hI : Lψ Complex.I = Complex.I * Lψ 1 := by simpa using hCR 1
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    rw [Lψ.map_add, Lψ.map_smul, Lψ.map_smul, hI]
    simp only [Complex.real_smul]
    ring
  have hψ_deriv : HasDerivAt ψ (Lψ 1) z := by
    rw [hasDerivAt_iff_isLittleO]
    have heq : (fun w ↦ ψ w - ψ z - (w - z) • Lψ 1) = fun w ↦ ψ w - ψ z - Lψ (w - z) := by
      funext w
      rw [smul_eq_mul, hLψ_lin (w - z)]
    exact heq ▸ hLψ.isLittleO
  have hL1_val : Lψ 1 = D2 v1 v2 := by
    simp only [Lψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.flip_apply]
    change D2 v2 v1 = D2 v1 v2
    exact hsymm.eq v2 v1
  exact ⟨hlhs, hL1_val ▸ hψ_deriv⟩

theorem matCDifferentiableAt_matCoordDeriv {F : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} {z : ℂ}
    (hreg : ∀ i j : Fin N, ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ F y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ F p.1 w i j) p.2)
    (μ : Fin 2) :
    MatCDifferentiableAt (fun w ↦ matCoordDeriv μ (fun y ↦ F y w) x) z := by
  rw [matCDifferentiableAt_iff]
  intro i j
  have hh := (scalar_dirDeriv_derivZ_comm (EuclideanSpace.single μ 1) (hreg i j)
    (hhol.mono fun p hp ↦ hp i j)).2
  have hfn : (fun w ↦ matCoordDeriv μ (fun y ↦ F y w) x i j) =
      fun w ↦ fderiv ℝ (fun y ↦ F y w i j) x (EuclideanSpace.single μ 1) :=
    funext fun w ↦ by rw [matCoordDeriv_apply, coordDeriv_def]
  rw [hfn]
  exact hh.differentiableAt

/-- Schwarz symmetry between real spacetime coordinate derivative $\partial_\mu$ and complex
spectral derivative $\partial_z$ for $C^2$-in-$(x,z)$ holomorphic-in-$z$ maps. -/
theorem matCoordDeriv_matDerivZ_comm {F : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} {z : ℂ}
    (hreg : ∀ i j : Fin N,
      ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ F y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ F p.1 w i j) p.2)
    (μ : Fin 2) :
    matCoordDeriv μ (fun y ↦ matDerivZ (F y) z) x =
      matDerivZ (fun w ↦ matCoordDeriv μ (fun y ↦ F y w) x) z := by
  ext i j
  have hboth := scalar_dirDeriv_derivZ_comm (EuclideanSpace.single μ 1) (hreg i j)
    (hhol.mono fun p hp ↦ hp i j)
  rw [matCoordDeriv_apply, matDerivZ_apply, coordDeriv_def]
  simp_rw [matDerivZ_apply]
  rw [hboth.1]
  have hfn : (fun w ↦ matCoordDeriv μ (fun y ↦ F y w) x i j) =
      fun w ↦ fderiv ℝ (fun y ↦ F y w i j) x (EuclideanSpace.single μ 1) :=
    funext fun w ↦ by rw [matCoordDeriv_apply, coordDeriv_def]
  rw [hfn, hboth.2.deriv]

end SymTafelCalculus

/-! ### 2. Sym-Tafel immersion, tangent identity, structure compatibility, and monodromy -/

section SymTafelSurface

/-- Sym-Tafel immersion map $r(x, z) = \Phi(x, z)^{-1} \partial_z \Phi(x, z)$ (Eq. (2.61)). -/
def symTafelImmersion (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Φ x z)⁻¹ * matDerivZ (Φ x) z

theorem symTafelImmersion_def (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (z : ℂ) :
    symTafelImmersion Φ x z = (Φ x z)⁻¹ * matDerivZ (Φ x) z := by rfl

/-- Coordinate tangent vector $r_\mu = \partial_\mu r$ to the Sym-Tafel surface (Eq. (2.62)). -/
def symTafelTangent (μ : Fin 2) (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  matCoordDeriv μ (fun y ↦ symTafelImmersion Φ y z) x

theorem symTafelTangent_def (μ : Fin 2) (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (x : Spacetime2D) (z : ℂ) :
    symTafelTangent μ Φ x z = matCoordDeriv μ (fun y ↦ symTafelImmersion Φ y z) x := by rfl

/-- Pullback bilinear metric $g_{\mu\nu} = -\mathrm{tr}(r_\mu r_\nu)$ (Eq. (2.64)). -/
def symTafelMetric (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) : ℂ :=
  -(symTafelTangent μ Φ x z * symTafelTangent ν Φ x z).trace

theorem symTafelMetric_def (Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin 2) (x : Spacetime2D) (z : ℂ) :
    symTafelMetric Φ μ ν x z =
      -(symTafelTangent μ Φ x z * symTafelTangent ν Φ x z).trace := by rfl

/-- Tangent formula $r_\mu = \Phi^{-1} (\partial_z L_\mu) \Phi$ (Eq. (2.63)). -/
theorem symTafelTangent_eq {Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {μ : Fin 2} {x : Spacetime2D} {z : ℂ}
    (hdet : IsUnit (Φ x z).det)
    (hreg : ∀ i j : Fin N, ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ Φ y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Φ p.1 w i j) p.2)
    (hlin : ∀ᶠ w in 𝓝 z, matCoordDeriv μ (fun y ↦ Φ y w) x = L μ x w * Φ x w)
    (hL_diff : MatCDifferentiableAt (L μ x) z) :
    symTafelTangent μ Φ x z = (Φ x z)⁻¹ * matDerivZ (L μ x) z * Φ x z := by
  have hΦ_diff : MatDifferentiableAt (fun y ↦ Φ y z) x := by
    rw [matDifferentiableAt_iff]
    intro i j
    exact ((hreg i j).differentiableAt (by simp)).comp (𝕜 := ℝ) x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x)).differentiableAt
  have hdΦz_diff : MatDifferentiableAt (fun y ↦ matDerivZ (Φ y) z) x := by
    rw [matDifferentiableAt_iff]
    intro i j
    exact scalar_derivZ_differentiableAt (hreg i j) (hhol.mono fun p hp ↦ hp i j)
  have hΦw_diff : MatCDifferentiableAt (Φ x) z :=
    (matCDifferentiableAt_iff _ _).mpr hhol.self_of_nhds
  have hfn : (fun y ↦ symTafelImmersion Φ y z) = fun y ↦ (Φ y z)⁻¹ * matDerivZ (Φ y) z :=
    funext fun y ↦ symTafelImmersion_def Φ y z
  rw [symTafelTangent_def, hfn,
    matCoordDeriv_mul (matDifferentiableAt_inv hΦ_diff hdet) hdΦz_diff μ,
    matCoordDeriv_inv hΦ_diff hdet μ,
    matCoordDeriv_matDerivZ_comm hreg hhol μ]
  have hlin_deriv : matDerivZ (fun w ↦ matCoordDeriv μ (fun y ↦ Φ y w) x) z =
      matDerivZ (fun w ↦ L μ x w * Φ x w) z := by
    ext i j
    rw [matDerivZ_apply, matDerivZ_apply]
    exact Filter.EventuallyEq.deriv_eq (hlin.mono fun w hw ↦ congrFun (congrFun hw i) j)
  rw [hlin_deriv, matDerivZ_mul hL_diff hΦw_diff, hlin.self_of_nhds]
  simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hid : (Φ x z)⁻¹ * (L μ x z * (Φ x z * ((Φ x z)⁻¹ * matDerivZ (Φ x) z))) =
      (Φ x z)⁻¹ * (L μ x z * matDerivZ (Φ x) z) := by
    rw [← Matrix.mul_assoc (Φ x z), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hid]
  abel

/-- Pullback metric invariance $g_{\mu\nu} = -\mathrm{tr}((\partial_z L_\mu)(\partial_z L_\nu))$
(Eq. (2.64)). -/
theorem symTafelMetric_eq {Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {μ ν : Fin 2} {x : Spacetime2D} {z : ℂ}
    (hdet : IsUnit (Φ x z).det)
    (hreg : ∀ i j : Fin N, ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ Φ y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Φ p.1 w i j) p.2)
    (hlinμ : ∀ᶠ w in 𝓝 z, matCoordDeriv μ (fun y ↦ Φ y w) x = L μ x w * Φ x w)
    (hlinν : ∀ᶠ w in 𝓝 z, matCoordDeriv ν (fun y ↦ Φ y w) x = L ν x w * Φ x w)
    (hLμ_diff : MatCDifferentiableAt (L μ x) z)
    (hLν_diff : MatCDifferentiableAt (L ν x) z) :
    symTafelMetric Φ μ ν x z = -(matDerivZ (L μ x) z * matDerivZ (L ν x) z).trace := by
  rw [symTafelMetric_def, symTafelTangent_eq hdet hreg hhol hlinμ hLμ_diff,
    symTafelTangent_eq hdet hreg hhol hlinν hLν_diff]
  have hmul : ((Φ x z)⁻¹ * matDerivZ (L μ x) z * Φ x z) *
      ((Φ x z)⁻¹ * matDerivZ (L ν x) z * Φ x z) =
      (Φ x z)⁻¹ * (matDerivZ (L μ x) z * matDerivZ (L ν x) z) * Φ x z := by
    calc ((Φ x z)⁻¹ * matDerivZ (L μ x) z * Φ x z) *
          ((Φ x z)⁻¹ * matDerivZ (L ν x) z * Φ x z)
        = (Φ x z)⁻¹ * (matDerivZ (L μ x) z * (Φ x z * (Φ x z)⁻¹) *
            matDerivZ (L ν x) z) * Φ x z := by simp only [Matrix.mul_assoc]
      _ = (Φ x z)⁻¹ * (matDerivZ (L μ x) z * matDerivZ (L ν x) z) * Φ x z := by
            rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Adjoint derivative identity $\partial_\mu(\Phi^{-1} A \Phi) =
\Phi^{-1}(\partial_\mu A + [A, L_\mu])\Phi$ (Eq. (2.68)). -/
theorem matCoordDeriv_conj_inv_mul {Φ : Spacetime2D → Matrix (Fin N) (Fin N) ℂ}
    {A : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {Lμ : Matrix (Fin N) (Fin N) ℂ}
    {x : Spacetime2D} (μ : Fin 2)
    (hΦ : MatDifferentiableAt Φ x) (hdet : IsUnit (Φ x).det)
    (hA : MatDifferentiableAt A x) (hlin : matCoordDeriv μ Φ x = Lμ * Φ x) :
    matCoordDeriv μ (fun y ↦ (Φ y)⁻¹ * A y * Φ y) x =
      (Φ x)⁻¹ * (matCoordDeriv μ A x + ⁅A x, Lμ⁆) * Φ x := by
  have hΦinv : MatDifferentiableAt (fun y ↦ (Φ y)⁻¹) x := matDifferentiableAt_inv hΦ hdet
  have hmul_diff : MatDifferentiableAt (fun y ↦ (Φ y)⁻¹ * A y) x := by
    rw [matDifferentiableAt_iff]
    intro i j
    have hfn : (fun y ↦ ((Φ y)⁻¹ * A y) i j) = fun y ↦ ∑ k : Fin N, (Φ y)⁻¹ i k * A y k j :=
      funext fun y ↦ by simp [Matrix.mul_apply]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((matDifferentiableAt_iff _ _).mp hΦinv i k).mul ((matDifferentiableAt_iff _ _).mp hA k j)
  rw [matCoordDeriv_mul hmul_diff hΦ μ, matCoordDeriv_mul hΦinv hA μ,
    matCoordDeriv_inv hΦ hdet μ, hlin]
  simp only [Ring.lie_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  have hid : (Φ x)⁻¹ * (Lμ * (Φ x * ((Φ x)⁻¹ * (A x * Φ x)))) =
      (Φ x)⁻¹ * (Lμ * (A x * Φ x)) := by
    rw [← Matrix.mul_assoc (Φ x), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  rw [hid]
  abel

/-- Mixed-partial commutator and spectral derivative of Lax curvature (Eq. (2.71)):
$\partial_\mu r_\nu - \partial_\nu r_\mu = \Phi^{-1} (\partial_z F_{\mu\nu}) \Phi$. -/
theorem symTafelSecondDeriv_sub_comm_eq {Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {μ ν : Fin 2} {x : Spacetime2D} {z : ℂ}
    (hdet : IsUnit (Φ x z).det)
    (hreg : ∀ i j : Fin N, ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ Φ y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Φ p.1 w i j) p.2)
    (hlin : ∀ α : Fin 2, ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      matCoordDeriv α (fun y ↦ Φ y p.2) p.1 = L α p.1 p.2 * Φ p.1 p.2)
    (hL_reg : ∀ α : Fin 2, ∀ i j : Fin N,
      ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ L α y w i j) (x, z))
    (hL_hol : ∀ α : Fin 2, ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ L α p.1 w i j) p.2) :
    matCoordDeriv μ (fun y ↦ symTafelTangent ν Φ y z) x -
        matCoordDeriv ν (fun y ↦ symTafelTangent μ Φ y z) x =
      (Φ x z)⁻¹ * matDerivZ (laxCurvature L μ ν x) z * Φ x z := by
  have hΦ_diff : MatDifferentiableAt (fun y ↦ Φ y z) x := by
    rw [matDifferentiableAt_iff]
    intro i j
    exact ((hreg i j).differentiableAt (by simp)).comp (𝕜 := ℝ) x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) z x)).differentiableAt
  have hd_det : DifferentiableAt ℝ (fun y ↦ (Φ y z).det) x :=
    matDifferentiableAt_det (fun y ↦ Φ y z) x ((matDifferentiableAt_iff _ _).mp hΦ_diff)
  have htan_ev : ∀ α : Fin 2, ∀ᶠ y in 𝓝 x,
      symTafelTangent α Φ y z = (Φ y z)⁻¹ * matDerivZ (L α y) z * Φ y z := by
    intro α
    have h1 : ∀ᶠ y in 𝓝 x, IsUnit (Φ y z).det :=
      (hd_det.continuousAt.eventually_ne hdet.ne_zero).mono fun y hy ↦ hy.isUnit
    have h2 : ∀ᶠ y in 𝓝 x, ∀ i j : Fin N,
        ContDiffAt ℝ 2 (Function.uncurry fun y' w ↦ Φ y' w i j) (y, z) := by
      have hev : ∀ i j : Fin N, ∀ᶠ y in 𝓝 x,
          ContDiffAt ℝ 2 (Function.uncurry fun y' w ↦ Φ y' w i j) (y, z) := fun i j ↦
        (continuousAt_id.prodMk continuousAt_const).eventually ((hreg i j).eventually (by decide))
      exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev i j
    have h3 : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 (y, z),
        ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Φ p.1 w i j) p.2 :=
      (continuousAt_id.prodMk continuousAt_const).eventually (eventually_nhds_iff.mpr (by
        obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp hhol
        exact ⟨s, fun p hp ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hp⟩, hs_open, hx_s⟩))
    have h4 : ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 z,
        matCoordDeriv α (fun y' ↦ Φ y' w) y = L α y w * Φ y w := by
      have hp : ∀ᶠ p in 𝓝 (x, z), ∀ᶠ q in 𝓝 p,
          matCoordDeriv α (fun y' ↦ Φ y' q.2) q.1 = L α q.1 q.2 * Φ q.1 q.2 :=
        eventually_nhds_iff.mpr (by
          obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp (hlin α)
          exact ⟨s, fun p hp ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hp⟩, hs_open, hx_s⟩)
      have hy := (continuousAt_id.prodMk continuousAt_const).eventually hp
      exact hy.mono fun y hy' ↦ (continuousAt_const.prodMk continuousAt_id).eventually hy'
    have h5 : ∀ᶠ y in 𝓝 x, MatCDifferentiableAt (L α y) z :=
      ((continuousAt_id.prodMk continuousAt_const).eventually (hL_hol α)).mono fun y hy ↦
        (matCDifferentiableAt_iff _ _).mpr hy
    refine (h1.and (h2.and (h3.and (h4.and h5)))).mono fun y ⟨hy1, hy2, hy3, hy4, hy5⟩ ↦ ?_
    exact symTafelTangent_eq hy1 hy2 hy3 hy4 hy5
  have hdL_diff : ∀ α : Fin 2, MatDifferentiableAt (fun y ↦ matDerivZ (L α y) z) x := by
    intro α
    rw [matDifferentiableAt_iff]
    intro i j
    exact scalar_derivZ_differentiableAt (hL_reg α i j) ((hL_hol α).mono fun p hp ↦ hp i j)
  have hrew : ∀ (α β : Fin 2),
      matCoordDeriv α (fun y ↦ symTafelTangent β Φ y z) x =
        (Φ x z)⁻¹ * (matCoordDeriv α (fun y ↦ matDerivZ (L β y) z) x +
          ⁅matDerivZ (L β x) z, L α x z⁆) * Φ x z := by
    intro α β
    have heq_coord : matCoordDeriv α (fun y ↦ symTafelTangent β Φ y z) x =
        matCoordDeriv α (fun y ↦ (Φ y z)⁻¹ * matDerivZ (L β y) z * Φ y z) x := by
      ext i j
      rw [matCoordDeriv_apply, matCoordDeriv_apply, coordDeriv_def,
        Filter.EventuallyEq.fderiv_eq ((htan_ev β).mono fun y hy ↦ congrFun (congrFun hy i) j),
        ← coordDeriv_def]
    rw [heq_coord]
    have hlin_pt : matCoordDeriv α (fun y ↦ Φ y z) x = L α x z * Φ x z :=
      (hlin α).self_of_nhds
    exact matCoordDeriv_conj_inv_mul α hΦ_diff hdet (hdL_diff β) hlin_pt
  have hcurv_eq : laxCurvature L μ ν x =
      fun w ↦ matCoordDeriv μ (fun y ↦ L ν y w) x - matCoordDeriv ν (fun y ↦ L μ y w) x -
        ⁅L μ x w, L ν x w⁆ := funext fun w ↦ laxCurvature_def L μ ν x w
  have hdL_w1 : MatCDifferentiableAt (fun w ↦ matCoordDeriv μ (fun y ↦ L ν y w) x) z :=
    matCDifferentiableAt_matCoordDeriv (hL_reg ν) (hL_hol ν) μ
  have hdL_w2 : MatCDifferentiableAt (fun w ↦ matCoordDeriv ν (fun y ↦ L μ y w) x) z :=
    matCDifferentiableAt_matCoordDeriv (hL_reg μ) (hL_hol μ) ν
  have hL_w1 : MatCDifferentiableAt (L μ x) z :=
    (matCDifferentiableAt_iff _ _).mpr (hL_hol μ).self_of_nhds
  have hL_w2 : MatCDifferentiableAt (L ν x) z :=
    (matCDifferentiableAt_iff _ _).mpr (hL_hol ν).self_of_nhds
  rw [hrew μ ν, hrew ν μ, hcurv_eq,
    matDerivZ_sub (matCDifferentiableAt_sub hdL_w1 hdL_w2)
      (matCDifferentiableAt_commutator hL_w1 hL_w2),
    matDerivZ_sub hdL_w1 hdL_w2, matDerivZ_commutator hL_w1 hL_w2,
    ← matCoordDeriv_matDerivZ_comm (hL_reg ν) (hL_hol ν) μ,
    ← matCoordDeriv_matDerivZ_comm (hL_reg μ) (hL_hol μ) ν]
  simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  abel

/-- On-shell flatness implies commutativity of Sym-Tafel mixed partial derivatives (Eq. (2.71)). -/
theorem symTafelSecondDeriv_comm_of_flat {Φ : Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {L : Fin 2 → Spacetime2D → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {μ ν : Fin 2} {x : Spacetime2D} {z : ℂ}
    (hdet : IsUnit (Φ x z).det)
    (hreg : ∀ i j : Fin N, ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ Φ y w i j) (x, z))
    (hhol : ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Φ p.1 w i j) p.2)
    (hlin : ∀ α : Fin 2, ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      matCoordDeriv α (fun y ↦ Φ y p.2) p.1 = L α p.1 p.2 * Φ p.1 p.2)
    (hL_reg : ∀ α : Fin 2, ∀ i j : Fin N,
      ContDiffAt ℝ 2 (Function.uncurry fun y w ↦ L α y w i j) (x, z))
    (hL_hol : ∀ α : Fin 2, ∀ᶠ p : Spacetime2D × ℂ in 𝓝 (x, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ L α p.1 w i j) p.2)
    (hflat : ∀ᶠ w in 𝓝 z, laxCurvature L μ ν x w = 0) :
    matCoordDeriv μ (fun y ↦ symTafelTangent ν Φ y z) x =
      matCoordDeriv ν (fun y ↦ symTafelTangent μ Φ y z) x := by
  have hz : matDerivZ (laxCurvature L μ ν x) z = 0 := by
    ext i j
    rw [matDerivZ_apply, Matrix.zero_apply]
    exact (Filter.EventuallyEq.deriv_eq (hflat.mono fun w hw ↦ congrFun (congrFun hw i) j)).trans
      (by simp)
  have hsub := symTafelSecondDeriv_sub_comm_eq (μ := μ) (ν := ν) hdet hreg hhol hlin hL_reg hL_hol
  rw [hz, Matrix.mul_zero, Matrix.zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- Monodromy period identity (Eq. (2.74)):
$\int_0^\ell Y(\sigma,z)^{-1}(\partial_z L_\sigma(\sigma,z)) Y(\sigma,z)\, d\sigma =
M(z)^{-1}\partial_z M(z)$ where $M(z) = Y(\ell, z)$ solves $\partial_\sigma Y = L_\sigma Y$
with $Y(0, z) = 1$. -/
theorem symTafelPeriod_eq_monodromy {Y L_σ : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    {l : ℝ} {z : ℂ}
    (hY0 : ∀ᶠ w in 𝓝 z, Y 0 w = 1)
    (hdet : ∀ σ ∈ uIcc 0 l, IsUnit (Y σ z).det)
    (hreg : ∀ σ ∈ uIcc 0 l, ∀ i j : Fin N,
      ContDiffAt ℝ 2 (Function.uncurry fun s w ↦ Y s w i j) (σ, z))
    (hhol : ∀ σ ∈ uIcc 0 l, ∀ᶠ p : ℝ × ℂ in 𝓝 (σ, z),
      ∀ i j : Fin N, DifferentiableAt ℂ (fun w ↦ Y p.1 w i j) p.2)
    (hode : ∀ σ ∈ uIcc 0 l, ∀ᶠ w in 𝓝 z,
      ∀ i j : Fin N, HasDerivAt (fun s ↦ Y s w i j) ((L_σ σ w * Y σ w) i j) σ)
    (hL_diff : ∀ σ ∈ uIcc 0 l, MatCDifferentiableAt (L_σ σ) z)
    (hint : ∀ i j : Fin N,
      IntervalIntegrable (fun σ ↦ ((Y σ z)⁻¹ * matDerivZ (L_σ σ) z * Y σ z) i j)
        MeasureTheory.volume 0 l) :
    ∀ i j : Fin N,
      (∫ σ in (0 : ℝ)..l, ((Y σ z)⁻¹ * matDerivZ (L_σ σ) z * Y σ z) i j) =
        ((Y l z)⁻¹ * matDerivZ (Y l) z) i j := by
  intro i j
  let r : ℝ → Matrix (Fin N) (Fin N) ℂ := fun σ ↦ (Y σ z)⁻¹ * matDerivZ (Y σ) z
  have hr0 : r 0 = 0 := by
    have hdz0 : matDerivZ (Y 0) z = 0 := by
      ext a b
      rw [matDerivZ_apply, Matrix.zero_apply]
      exact (Filter.EventuallyEq.deriv_eq
        (hY0.mono fun w hw ↦ congrFun (congrFun hw a) b)).trans (by simp)
    simp [r, hdz0]
  have hderiv : ∀ σ ∈ uIcc 0 l,
      HasDerivAt (fun s ↦ (r s) i j) (((Y σ z)⁻¹ * matDerivZ (L_σ σ) z * Y σ z) i j) σ := by
    intro σ hσ
    have hY_diff : ∀ a b : Fin N, DifferentiableAt ℝ (fun s ↦ Y s z a b) σ := fun a b ↦ by
      simpa [Function.comp_def] using
        ((hreg σ hσ a b).differentiableAt (by simp)).comp (𝕜 := ℝ) σ
          ((hasFDerivAt_id (𝕜 := ℝ) σ).prodMk (hasFDerivAt_const (𝕜 := ℝ) z σ)).differentiableAt
    have hd_det : DifferentiableAt ℝ (fun s ↦ (Y s z).det) σ :=
      matDifferentiableAt_det (fun s ↦ Y s z) σ hY_diff
    have hYinv_entry : ∀ a b : Fin N, DifferentiableAt ℝ (fun s ↦ (Y s z)⁻¹ a b) σ := by
      intro a b
      have hinv_eq : (fun s ↦ (Y s z)⁻¹ a b) = fun s ↦ (Y s z).det⁻¹ * (Y s z).adjugate a b := by
        funext s; rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
      rw [hinv_eq]
      exact (hd_det.inv (hdet σ hσ).ne_zero).mul
        (matDifferentiableAt_adjugate_apply (fun s ↦ Y s z) σ hY_diff a b)
    have hYinv_deriv : ∀ a b : Fin N,
        HasDerivAt (fun s ↦ (Y s z)⁻¹ a b)
          ((-(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹) a b) σ := by
      intro a b
      have hev : ∀ᶠ s in 𝓝 σ, Y s z * (Y s z)⁻¹ = 1 :=
        (hd_det.continuousAt.eventually_ne (hdet σ hσ).ne_zero).mono fun s hs ↦
          Matrix.mul_nonsing_inv (Y s z) hs.isUnit
      have hzero : (L_σ σ z * Y σ z) * (Y σ z)⁻¹ +
          Y σ z * Matrix.of (fun r s ↦ deriv (fun u ↦ (Y u z)⁻¹ r s) σ) = 0 := by
        ext r s
        have hconst_rs : deriv (fun u ↦ ∑ k : Fin N, Y u z r k * (Y u z)⁻¹ k s) σ = 0 := by
          have hij : (fun u ↦ ∑ k : Fin N, Y u z r k * (Y u z)⁻¹ k s) =ᶠ[𝓝 σ]
              fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) r s :=
            hev.mono fun u hu ↦ congrFun (congrFun hu r) s
          exact (Filter.EventuallyEq.deriv_eq hij).trans (by simp)
        have hsum_rs : HasDerivAt (fun u ↦ ∑ k : Fin N, Y u z r k * (Y u z)⁻¹ k s)
            (∑ k : Fin N, ((L_σ σ z * Y σ z) r k * (Y σ z)⁻¹ k s +
              Y σ z r k * deriv (fun u ↦ (Y u z)⁻¹ k s) σ)) σ :=
          HasDerivAt.fun_sum fun k _ ↦
            ((hode σ hσ).self_of_nhds r k).mul (hYinv_entry k s).hasDerivAt
        have hsum_val := hsum_rs.deriv
        rw [hconst_rs] at hsum_val
        simpa only [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Finset.sum_add_distrib] using hsum_val.symm
      have hmul_left := congrArg (fun M ↦ (Y σ z)⁻¹ * M) hzero
      rw [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc (Y σ z)⁻¹ (Y σ z),
        Matrix.nonsing_inv_mul _ (hdet σ hσ), Matrix.one_mul] at hmul_left
      have hmat : Matrix.of (fun r s ↦ deriv (fun u ↦ (Y u z)⁻¹ r s) σ) =
          -(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹ := by
        rw [eq_neg_of_add_eq_zero_right hmul_left]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      have hda := congrFun (congrFun hmat a) b
      simpa only [Matrix.of_apply] using hda ▸ (hYinv_entry a b).hasDerivAt
    have hdYz_deriv : ∀ a b : Fin N,
        HasDerivAt (fun s ↦ matDerivZ (Y s) z a b)
          ((matDerivZ (L_σ σ) z * Y σ z + L_σ σ z * matDerivZ (Y σ) z) a b) σ := by
      intro a b
      have hboth := scalar_dirDeriv_derivZ_comm (1 : ℝ) (hreg σ hσ a b)
        ((hhol σ hσ).mono fun p hp ↦ hp a b)
      have hL1 : HasDerivAt (fun s ↦ deriv (fun w ↦ Y s w a b) z)
          (fderiv ℝ (fun s ↦ deriv (fun w ↦ Y s w a b) z) σ 1) σ :=
        (scalar_derivZ_differentiableAt (hreg σ hσ a b)
          ((hhol σ hσ).mono fun p hp ↦ hp a b)).hasDerivAt
      have hcomm : fderiv ℝ (fun s ↦ deriv (fun w ↦ Y s w a b) z) σ 1 =
          deriv (fun w ↦ (L_σ σ w * Y σ w) a b) z := by
        rw [hboth.1, ← hboth.2.deriv]
        have heqw : (fun w ↦ fderiv ℝ (fun s ↦ Y s w a b) σ 1) =ᶠ[𝓝 z]
            fun w ↦ (L_σ σ w * Y σ w) a b := by
          refine (hode σ hσ).mono fun w hw ↦ ?_
          have hdw := (hw a b).hasFDerivAt
          have := congrArg (fun M : ℝ →L[ℝ] ℂ ↦ M (1 : ℝ)) hdw.fderiv
          simpa using this
        exact Filter.EventuallyEq.deriv_eq heqw
      have hYw_diff : MatCDifferentiableAt (Y σ) z :=
        (matCDifferentiableAt_iff _ _).mpr ((hhol σ hσ).self_of_nhds)
      have hmul_z := congrFun (congrFun (matDerivZ_mul (hL_diff σ hσ) hYw_diff) a) b
      simp only [matDerivZ_apply] at hmul_z
      rw [hcomm] at hL1
      rwa [hmul_z] at hL1
    have hr_sum : HasDerivAt (fun s ↦ ∑ k : Fin N, (Y s z)⁻¹ i k * matDerivZ (Y s) z k j)
        (∑ k : Fin N, (((-(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹) i k) * matDerivZ (Y σ) z k j +
          (Y σ z)⁻¹ i k * ((matDerivZ (L_σ σ) z * Y σ z + L_σ σ z * matDerivZ (Y σ) z) k j))) σ :=
      HasDerivAt.fun_sum fun k _ ↦ (hYinv_deriv i k).mul (hdYz_deriv k j)
    have hval_eq : (∑ k : Fin N,
          ((-(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹) i k * matDerivZ (Y σ) z k j +
            (Y σ z)⁻¹ i k * (matDerivZ (L_σ σ) z * Y σ z + L_σ σ z * matDerivZ (Y σ) z) k j)) =
        ((Y σ z)⁻¹ * matDerivZ (L_σ σ) z * Y σ z) i j := by
      have hmat : (-(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹) * matDerivZ (Y σ) z +
          (Y σ z)⁻¹ * (matDerivZ (L_σ σ) z * Y σ z + L_σ σ z * matDerivZ (Y σ) z) =
          (Y σ z)⁻¹ * matDerivZ (L_σ σ) z * Y σ z := by
        have hid : -(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹ * matDerivZ (Y σ) z =
            -(Y σ z)⁻¹ * (L_σ σ z * matDerivZ (Y σ) z) := by
          calc -(Y σ z)⁻¹ * (L_σ σ z * Y σ z) * (Y σ z)⁻¹ * matDerivZ (Y σ) z
              = -(Y σ z)⁻¹ * L_σ σ z * (Y σ z * (Y σ z)⁻¹) * matDerivZ (Y σ) z := by
                  simp only [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(Y σ z)⁻¹ * (L_σ σ z * matDerivZ (Y σ) z) := by
                  rw [Matrix.mul_nonsing_inv _ (hdet σ hσ), Matrix.mul_one, Matrix.mul_assoc]
        rw [hid, Matrix.mul_add]
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
        abel
      have hmat_ij := congrFun (congrFun hmat i) j
      simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hmat_ij
    exact hval_eq ▸ hr_sum
  have hintegral := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint i j)
  rw [hintegral]
  simp [r, hr0]

end SymTafelSurface

/-! ### 3. $\mathbb{CP}^{N-1}$ soliton surface metric, real $\mathfrak{su}(N)$ Lax pair, and area -/

section CPNSolitonSurface

theorem matDerivZ_cpnLaxPlus {z : ℂ} (hzp : 1 + z ≠ 0) (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    matDerivZ (fun w ↦ cpnLaxPlus w φ x) z =
      -(2 / (1 + z) ^ 2) • projCurrentPlus φ x := by
  ext i j
  rw [matDerivZ_apply]
  have hfn : (fun w ↦ cpnLaxPlus w φ x i j) =
      fun w ↦ (2 * (1 + w)⁻¹) * projCurrentPlus φ x i j := by
    funext w; simp [cpnLaxPlus_def, div_eq_mul_inv]
  rw [hfn]
  have hd : HasDerivAt (fun w : ℂ ↦ (2 * (1 + w)⁻¹) * projCurrentPlus φ x i j)
      (-(2 / (1 + z) ^ 2) * projCurrentPlus φ x i j) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add 1
    have h2 := h1.inv hzp
    have h3 := (h2.const_mul (2 : ℂ)).mul_const (projCurrentPlus φ x i j)
    convert h3 using 1
    ring
  rw [hd.deriv]
  simp [smul_eq_mul]

theorem matDerivZ_cpnLaxMinus {z : ℂ} (hzm : 1 - z ≠ 0) (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    matDerivZ (fun w ↦ cpnLaxMinus w φ x) z =
      (2 / (1 - z) ^ 2) • projCurrentMinus φ x := by
  ext i j
  rw [matDerivZ_apply]
  have hfn : (fun w ↦ cpnLaxMinus w φ x i j) =
      fun w ↦ (2 * (1 - w)⁻¹) * projCurrentMinus φ x i j := by
    funext w; simp [cpnLaxMinus_def, div_eq_mul_inv]
  rw [hfn]
  have hd : HasDerivAt (fun w : ℂ ↦ (2 * (1 - w)⁻¹) * projCurrentMinus φ x i j)
      ((2 / (1 - z) ^ 2) * projCurrentMinus φ x i j) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    have h2 := h1.inv hzm
    have h3 := (h2.const_mul (2 : ℂ)).mul_const (projCurrentMinus φ x i j)
    convert h3 using 1
    ring
  rw [hd.deriv]
  simp [smul_eq_mul]

/-- Complexified soliton surface metric component
$g_{+-} = -\mathrm{tr}((\partial_z L_+)(\partial_z L_-))$ (Eq. (2.75)). -/
def cpnSolitonMetricPM (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  -(matDerivZ (fun w ↦ cpnLaxPlus w φ x) z * matDerivZ (fun w ↦ cpnLaxMinus w φ x) z).trace

/-- Complexified soliton surface metric component
$g_{++} = -\mathrm{tr}((\partial_z L_+)^2)$ (Eq. (2.75)). -/
def cpnSolitonMetricPP (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  -(matDerivZ (fun w ↦ cpnLaxPlus w φ x) z * matDerivZ (fun w ↦ cpnLaxPlus w φ x) z).trace

/-- Complexified soliton surface metric component
$g_{--} = -\mathrm{tr}((\partial_z L_-)^2)$ (Eq. (2.75)). -/
def cpnSolitonMetricMM (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) : ℂ :=
  -(matDerivZ (fun w ↦ cpnLaxMinus w φ x) z * matDerivZ (fun w ↦ cpnLaxMinus w φ x) z).trace

theorem cpnSolitonMetricPM_def (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnSolitonMetricPM z φ x =
      -(matDerivZ (fun w ↦ cpnLaxPlus w φ x) z *
        matDerivZ (fun w ↦ cpnLaxMinus w φ x) z).trace := by rfl

theorem cpnSolitonMetricPP_def (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnSolitonMetricPP z φ x =
      -(matDerivZ (fun w ↦ cpnLaxPlus w φ x) z *
        matDerivZ (fun w ↦ cpnLaxPlus w φ x) z).trace := by rfl

theorem cpnSolitonMetricMM_def (z : ℂ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnSolitonMetricMM z φ x =
      -(matDerivZ (fun w ↦ cpnLaxMinus w φ x) z *
        matDerivZ (fun w ↦ cpnLaxMinus w φ x) z).trace := by rfl

/-- Soliton surface metric encodes the Lagrangian:
$g_{+-} = \frac{4}{(1-z^2)^2}\mathrm{tr}(K_+ K_-) = -\frac{2}{(1-z^2)^2}\mathcal{L}$ (Eq. (2.76)).
-/
theorem cpnSolitonMetricPM_eq_lagrangian {z : ℂ} (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnSolitonMetricPM z φ x = -(2 / (1 - z ^ 2) ^ 2) * (cpnLagrangian φ x : ℂ) := by
  rw [cpnSolitonMetricPM_def, matDerivZ_cpnLaxPlus hzp, matDerivZ_cpnLaxMinus hzm,
    cpnLagrangian_eq_neg_two_trace_projCurrentPM hφ hunit]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hz2 : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [hz2]
  field_simp [hzp, hzm]

/-- Soliton surface metric encodes $T_{++}$:
$g_{++} = \frac{4}{(1+z)^4} T_{++}$ (Eq. (2.76)). -/
theorem cpnSolitonMetricPP_eq_stress {z : ℂ} (hzp : 1 + z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnSolitonMetricPP z φ x = (4 / (1 + z) ^ 4) * cpnStressTensorPP φ x := by
  rw [cpnSolitonMetricPP_def, matDerivZ_cpnLaxPlus hzp, cpnStressTensorPP_eq_neg_trace hφ hunit]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hzp]
  ring

/-- Soliton surface metric encodes $T_{--}$:
$g_{--} = \frac{4}{(1-z)^4} T_{--}$ (Eq. (2.76)). -/
theorem cpnSolitonMetricMM_eq_stress {z : ℂ} (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnSolitonMetricMM z φ x = (4 / (1 - z) ^ 4) * cpnStressTensorMM φ x := by
  rw [cpnSolitonMetricMM_def, matDerivZ_cpnLaxMinus hzm, cpnStressTensorMM_eq_neg_trace hφ hunit]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hzm]
  ring

/-- Real-coordinate Lax component $L_0(x, i\lambda) = \frac{2}{1+\lambda^2}(K_0 - \lambda K_1)$
at $z = i\lambda$ ($\lambda \in \mathbb{R}$). -/
def cpnLaxReal0 (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((2 / (1 + lam ^ 2) : ℝ) : ℂ) • (projCurrent 0 φ x - (lam : ℂ) • projCurrent 1 φ x)

/-- Real-coordinate Lax component $L_1(x, i\lambda) = \frac{2}{1+\lambda^2}(K_1 + \lambda K_0)$
at $z = i\lambda$ ($\lambda \in \mathbb{R}$). -/
def cpnLaxReal1 (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((2 / (1 + lam ^ 2) : ℝ) : ℂ) • (projCurrent 1 φ x + (lam : ℂ) • projCurrent 0 φ x)

theorem cpnLaxReal0_def (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxReal0 lam φ x =
      ((2 / (1 + lam ^ 2) : ℝ) : ℂ) • (projCurrent 0 φ x - (lam : ℂ) • projCurrent 1 φ x) :=
  by rfl

theorem cpnLaxReal1_def (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxReal1 lam φ x =
      ((2 / (1 + lam ^ 2) : ℝ) : ℂ) • (projCurrent 1 φ x + (lam : ℂ) • projCurrent 0 φ x) :=
  by rfl

private lemma one_add_I_mul_ne_zero (lam : ℝ) : (1 : ℂ) + Complex.I * (lam : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma one_sub_I_mul_ne_zero (lam : ℝ) : (1 : ℂ) - Complex.I * (lam : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

theorem cpnLaxReal0_eq_cpnLaxPM (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxReal0 lam φ x =
      cpnLaxPlus (Complex.I * lam) φ x + cpnLaxMinus (Complex.I * lam) φ x := by
  rw [cpnLaxReal0_def, cpnLaxPlus_def, cpnLaxMinus_def, projCurrentPlus_def, projCurrentMinus_def]
  have hp : (1 : ℂ) + Complex.I * (lam : ℂ) ≠ 0 := one_add_I_mul_ne_zero lam
  have hm : (1 : ℂ) - Complex.I * (lam : ℂ) ≠ 0 := one_sub_I_mul_ne_zero lam
  ext i j
  set a := projCurrent 0 φ x i j
  set b := projCurrent 1 φ x i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  change ((2 / (1 + lam ^ 2) : ℝ) : ℂ) * (a - (lam : ℂ) * b) =
    2 / (1 + Complex.I * (lam : ℂ)) * ((1 / 2 : ℂ) * (a - Complex.I * b)) +
      2 / (1 - Complex.I * (lam : ℂ)) * ((1 / 2 : ℂ) * (a + Complex.I * b))
  push_cast
  have hden : (1 + Complex.I * (lam : ℂ)) * (1 - Complex.I * (lam : ℂ)) = 1 + (lam : ℂ) ^ 2 := by
    calc (1 + Complex.I * (lam : ℂ)) * (1 - Complex.I * (lam : ℂ))
        = 1 - Complex.I ^ 2 * (lam : ℂ) ^ 2 := by ring
      _ = 1 + (lam : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hden]
  field_simp [hp, hm]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cpnLaxReal1_eq_cpnLaxPM (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    cpnLaxReal1 lam φ x =
      Complex.I • (cpnLaxPlus (Complex.I * lam) φ x - cpnLaxMinus (Complex.I * lam) φ x) := by
  rw [cpnLaxReal1_def, cpnLaxPlus_def, cpnLaxMinus_def, projCurrentPlus_def, projCurrentMinus_def]
  have hp : (1 : ℂ) + Complex.I * (lam : ℂ) ≠ 0 := one_add_I_mul_ne_zero lam
  have hm : (1 : ℂ) - Complex.I * (lam : ℂ) ≠ 0 := one_sub_I_mul_ne_zero lam
  ext i j
  set a := projCurrent 0 φ x i j
  set b := projCurrent 1 φ x i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  change ((2 / (1 + lam ^ 2) : ℝ) : ℂ) * (b + (lam : ℂ) * a) =
    Complex.I * (2 / (1 + Complex.I * (lam : ℂ)) * ((1 / 2 : ℂ) * (a - Complex.I * b)) -
      2 / (1 - Complex.I * (lam : ℂ)) * ((1 / 2 : ℂ) * (a + Complex.I * b)))
  push_cast
  have hden : (1 + Complex.I * (lam : ℂ)) * (1 - Complex.I * (lam : ℂ)) = 1 + (lam : ℂ) ^ 2 := by
    calc (1 + Complex.I * (lam : ℂ)) * (1 - Complex.I * (lam : ℂ))
        = 1 - Complex.I ^ 2 * (lam : ℂ) ^ 2 := by ring
      _ = 1 + (lam : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hden]
  field_simp [hp, hm]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cpnLaxReal0_mem_skewAdjoint (lam : ℝ) {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnLaxReal0 lam φ x ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ) := by
  change (cpnLaxReal0 lam φ x)ᴴ = -cpnLaxReal0 lam φ x
  rw [cpnLaxReal0_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, projCurrent_conjTranspose hφ hunit 0,
    projCurrent_conjTranspose hφ hunit 1, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem cpnLaxReal1_mem_skewAdjoint (lam : ℝ) {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnLaxReal1 lam φ x ∈ skewAdjoint (Matrix (Fin N) (Fin N) ℂ) := by
  change (cpnLaxReal1 lam φ x)ᴴ = -cpnLaxReal1 lam φ x
  rw [cpnLaxReal1_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, projCurrent_conjTranspose hφ hunit 1,
    projCurrent_conjTranspose hφ hunit 0, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_ofReal]
  simp [smul_add, add_comm]

@[simp]
theorem trace_cpnLaxReal0 (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    (cpnLaxReal0 lam φ x).trace = 0 := by
  rw [cpnLaxReal0_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    trace_projCurrent, trace_projCurrent]
  simp

@[simp]
theorem trace_cpnLaxReal1 (lam : ℝ) (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    (cpnLaxReal1 lam φ x).trace = 0 := by
  rw [cpnLaxReal1_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_projCurrent, trace_projCurrent]
  simp

/-- Soliton surface metric determinant and area integrand identity (Eq. (2.85)):
$g_{++} g_{--} - g_{+-}^2 = \frac{16}{(1-z^2)^4}(T_{++} T_{--} - \frac{1}{4}\mathcal{L}^2)$. -/
theorem cpnSolitonAreaDet_eq {z : ℂ} (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    cpnSolitonMetricPP z φ x * cpnSolitonMetricMM z φ x - cpnSolitonMetricPM z φ x ^ 2 =
      (16 / (1 - z ^ 2) ^ 4) *
        (cpnStressTensorPP φ x * cpnStressTensorMM φ x - (cpnLagrangian φ x : ℂ) ^ 2 / 4) := by
  rw [cpnSolitonMetricPP_eq_stress hzp hφ hunit, cpnSolitonMetricMM_eq_stress hzm hφ hunit,
    cpnSolitonMetricPM_eq_lagrangian hzp hzm hφ hunit]
  have hz2 : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [hz2]
  field_simp [hzp, hzm]
  ring

/-- Positivity of the real-coordinate area determinant factor
$\frac{1}{4}\mathcal{L}^2 - T_{++} T_{--} \ge (|D_+\phi|^2 - |D_-\phi|^2)^2 \ge 0$ by
Cauchy-Schwarz. -/
theorem cpnSolitonRealAreaIntegrand_nonneg (φ : Spacetime2D → Multiplet N) (x : Spacetime2D) :
    0 ≤ (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 ∧
      (‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2) ^ 2 ≤
        (cpnLagrangian φ x) ^ 2 / 4 -
          (cpnStressTensorPP φ x * cpnStressTensorMM φ x).re := by
  refine ⟨sq_nonneg _, ?_⟩
  have hL : cpnLagrangian φ x = 2 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) :=
    cpnLagrangian_eq_covDerivPlus_add_covDerivMinus φ x
  have hT : (cpnStressTensorPP φ x * cpnStressTensorMM φ x).re =
      4 * ‖inner ℂ (covDerivMinus φ x) (covDerivPlus φ x)‖ ^ 2 := by
    rw [cpnStressTensorPP_eq_inner, cpnStressTensorMM_eq_inner]
    set w : ℂ := inner ℂ (covDerivMinus φ x) (covDerivPlus φ x)
    have hconj : inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) = starRingEnd ℂ w :=
      (inner_conj_symm (𝕜 := ℂ) (covDerivPlus φ x) (covDerivMinus φ x)).symm
    have hmul : (2 * w) * (2 * starRingEnd ℂ w) = ((4 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hw : w * starRingEnd ℂ w = (Complex.normSq w : ℂ) := Complex.mul_conj w
      rw [Complex.normSq_eq_norm_sq] at hw
      calc (2 * w) * (2 * starRingEnd ℂ w) = 4 * (w * starRingEnd ℂ w) := by ring
        _ = 4 * ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [hw]
        _ = ((4 * ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hconj, hmul, Complex.ofReal_re]
  have hcs : ‖inner ℂ (covDerivMinus φ x) (covDerivPlus φ x)‖ ^ 2 ≤
      ‖covDerivMinus φ x‖ ^ 2 * ‖covDerivPlus φ x‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (covDerivMinus φ x) (covDerivPlus φ x)
    nlinarith [norm_nonneg (inner ℂ (covDerivMinus φ x) (covDerivPlus φ x)),
      norm_nonneg (covDerivMinus φ x), norm_nonneg (covDerivPlus φ x)]
  rw [hL, hT]
  nlinarith

end CPNSolitonSurface

end

end Papers.arxiv_2509_05081
