module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingye Li, Alex Bespalov, Jinglai Li,
   "Nemytskii neural operator: a nonlinear model reduction method for parametrized partial
   differential equations", arXiv:2511.07684v2, https://arxiv.org/abs/2511.07684. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Parametrized Steady-State PDEs, Reduced Basis Methods, and Variational PINNs

This module formalizes the background mathematical framework of Section 2 (`sec:background`) of
Li, Bespalov, and Li (`arXiv:2511.07684v2`), covering:

* weak formulations of parametrized steady-state partial differential equations on a real Hilbert
  space `V`,
* finite-dimensional Galerkin subspace projection and basis testing equivalence,
* standard and non-intrusive reduced basis (RB) solution manifolds, Galerkin reduced systems, and
  supervised regression losses, and
* nonlinear reduced-order modeling (ROM) latent manifolds and weak-form physics-informed neural
  network (PINN) residual losses.

## Main declarations

* `Papers.«arxiv-2511.07684».IsWeakSolution`: weak formulation of a parametrized PDE operator
  `𝒩 : V → Y → StrongDual ℝ V`.
* `Papers.«arxiv-2511.07684».galerkinAnsatz`: finite-dimensional linear expansion in basis
  functions `η : Fin n → V`.
* `Papers.«arxiv-2511.07684».galerkin_iff_basis_test`: equivalence between testing against all
  elements of `Submodule.span ℝ (Set.range η)` and testing against the basis `η`.
* `Papers.«arxiv-2511.07684».solutionManifold`: the parameter-to-solution manifold `ℳ ⊂ V`.
* `Papers.«arxiv-2511.07684».nonIntrusiveRbLoss`: supervised least-squares loss for non-intrusive
  reduced basis coefficient regression.
* `Papers.«arxiv-2511.07684».nonlinearRomManifold`: latent generative manifold `ℳ_G ⊂ V`.
* `Papers.«arxiv-2511.07684».weakPinnLoss`: variational PINN residual plus boundary penalty loss.

## Source correspondence

* `Chaptermodel.tex`, Section 2.1 (`sec:setup`), Eqs. `(2.1)`–`(2.5)`.
* `Chaptermodel.tex`, Section 2.2 (`cha:RB sec`), Eqs. `(2.6)`–`(2.13)`.
* `Chaptermodel.tex`, Section 2.3 (Non-intrusive RB methods), `L_{\text{RB}}`.
* `Chaptermodel.tex`, Section 2.4 (`sec:rom`), Eq. `(2.14)`.
* `Chaptermodel.tex`, Section 2.5 (`cha:PINN`), Eq. `(2.15)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_07684

open scoped BigOperators
open MeasureTheory

section WeakPDE

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Weak formulation of the parametrized steady-state PDE `𝒩(u(·, μ), μ) = 0` in `V'`,
requiring `⟨𝒩(u, μ), v⟩_{V', V} = 0` for every test function `v ∈ V` (`non_pde_sol2`). -/
def IsWeakSolution (𝒩 : V → Y → StrongDual ℝ V) (μ : Y) (u : V) : Prop :=
  ∀ v : V, 𝒩 u μ v = 0

@[simp]
theorem isWeakSolution_iff {𝒩 : V → Y → StrongDual ℝ V} {μ : Y} {u : V} :
    IsWeakSolution 𝒩 μ u ↔ ∀ v : V, 𝒩 u μ v = 0 := by
  unfold IsWeakSolution
  rfl

/-- Finite-dimensional Galerkin approximation `u_h(x, μ) = ∑_{j=1}^n ũ_j η_j(x)` spanned by
basis functions `η : Fin n → V` (`high_fide_sol_fix`). -/
def galerkinAnsatz {n : ℕ} (η : Fin n → V) (c : Fin n → ℝ) : V :=
  ∑ j : Fin n, c j • η j

theorem galerkinAnsatz_def {n : ℕ} (η : Fin n → V) (c : Fin n → ℝ) :
    galerkinAnsatz η c = ∑ j : Fin n, c j • η j := by
  unfold galerkinAnsatz
  rfl

@[simp]
theorem galerkinAnsatz_zero {n : ℕ} (η : Fin n → V) :
    galerkinAnsatz η 0 = 0 := by
  simp [galerkinAnsatz]

theorem galerkinAnsatz_add {n : ℕ} (η : Fin n → V) (c₁ c₂ : Fin n → ℝ) :
    galerkinAnsatz η (c₁ + c₂) = galerkinAnsatz η c₁ + galerkinAnsatz η c₂ := by
  simp [galerkinAnsatz, add_smul, Finset.sum_add_distrib]

theorem galerkinAnsatz_smul {n : ℕ} (η : Fin n → V) (a : ℝ) (c : Fin n → ℝ) :
    galerkinAnsatz η (a • c) = a • galerkinAnsatz η c := by
  simp [galerkinAnsatz, mul_smul, Finset.smul_sum]

/-- Every Galerkin ansatz belongs to the finite-dimensional subspace `span {η_1, ..., η_n}`. -/
theorem galerkinAnsatz_mem_span {n : ℕ} (η : Fin n → V) (c : Fin n → ℝ) :
    galerkinAnsatz η c ∈ Submodule.span ℝ (Set.range η) := by
  unfold galerkinAnsatz
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Galerkin orthogonality against the entire subspace `V_n = span {η_1, ..., η_n}` holds if and
only if the residual vanishes on each basis function `η_j` (`non pde sol fem 1`). -/
theorem galerkin_iff_basis_test {n : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (η : Fin n → V)
    (μ : Y) (u_h : V) :
    (∀ v ∈ Submodule.span ℝ (Set.range η), 𝒩 u_h μ v = 0) ↔
      ∀ j : Fin n, 𝒩 u_h μ (η j) = 0 := by
  constructor
  · intro h j
    exact h (η j) (Submodule.subset_span ⟨j, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      exact h j
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]

end WeakPDE

section ReducedBasis

variable {V Y Θ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The solution manifold `ℳ = { u ∈ V | ∃ μ ∈ Y, IsWeakSolution 𝒩 μ u }` of a parametrized PDE
over parameter domain `Y` (`cha:RB sec`). -/
def solutionManifold (𝒩 : V → Y → StrongDual ℝ V) (Y_set : Set Y) : Set V :=
  { u : V | ∃ μ ∈ Y_set, IsWeakSolution 𝒩 μ u }

@[simp]
theorem mem_solutionManifold_iff {𝒩 : V → Y → StrongDual ℝ V} {Y_set : Set Y} {u : V} :
    u ∈ solutionManifold 𝒩 Y_set ↔ ∃ μ ∈ Y_set, IsWeakSolution 𝒩 μ u := by
  unfold solutionManifold
  rfl

/-- Snapshot matrix `S = [ũ_h(μ^(1)) ... ũ_h(μ^(N_s))] ∈ ℝ^{n × N_s}` assembled from `N_s`
high-fidelity finite-element coefficient vectors (`Chaptermodel.tex`, Eq. `(2.8)`). -/
def snapshotMatrix {n N_s : ℕ} (u_tilde : Fin N_s → Fin n → ℝ) : Matrix (Fin n) (Fin N_s) ℝ :=
  Matrix.of fun j i => u_tilde i j

@[simp]
theorem snapshotMatrix_apply {n N_s : ℕ} (u_tilde : Fin N_s → Fin n → ℝ)
    (j : Fin n) (i : Fin N_s) :
    snapshotMatrix u_tilde j i = u_tilde i j := by
  unfold snapshotMatrix
  rfl

/-- Proper orthogonal decomposition (POD) reduced basis functions
`ψ_i(x) = ∑_{j=1}^n B_{j,i} η_j(x)` formed from the left singular vectors `B` of the snapshot
matrix (`Chaptermodel.tex`, Eq. `(2.10)`). -/
def podBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → V) (i : Fin n) : V :=
  ∑ j : Fin n, B j i • η j

theorem podBasis_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → V) (i : Fin n) :
    podBasis B η i = ∑ j : Fin n, B j i • η j := by
  unfold podBasis
  rfl

/-- Every POD reduced basis function belongs to the high-fidelity finite-element space
`span {η_1, ..., η_n}`. -/
theorem podBasis_mem_span {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → V) (i : Fin n) :
    podBasis B η i ∈ Submodule.span ℝ (Set.range η) := by
  unfold podBasis
  exact galerkinAnsatz_mem_span η (fun j => B j i)

/-- Reduced basis approximation `u_rb(x, μ^*) = ∑_{j=1}^r ũ_j(μ^*) ψ_j(x)` in the reduced
subspace `𝒱_r = span {ψ_1, ..., ψ_r}` (`e:rb_sol`). -/
def rbAnsatz {r : ℕ} (ψ : Fin r → V) (c : Fin r → ℝ) : V :=
  galerkinAnsatz ψ c

theorem rbAnsatz_def {r : ℕ} (ψ : Fin r → V) (c : Fin r → ℝ) :
    rbAnsatz ψ c = ∑ j : Fin r, c j • ψ j := by
  unfold rbAnsatz galerkinAnsatz
  rfl

/-- Intrusive reduced basis Galerkin projection system `⟨𝒩(u_rb(·, μ^*), μ^*), ψ_j⟩ = 0` for
`j = 1, ..., r` (`e:projection_rb`). -/
def IsRbGalerkinSolution {r : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (ψ : Fin r → V)
    (μ : Y) (c : Fin r → ℝ) : Prop :=
  ∀ j : Fin r, 𝒩 (rbAnsatz ψ c) μ (ψ j) = 0

/-- Equivalence between the `r × r` reduced Galerkin system and weak orthogonality against the
entire reduced basis subspace `𝒱_r = span {ψ_1, ..., ψ_r}`. -/
theorem isRbGalerkinSolution_iff_span {r : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (ψ : Fin r → V)
    (μ : Y) (c : Fin r → ℝ) :
    IsRbGalerkinSolution 𝒩 ψ μ c ↔
      ∀ v ∈ Submodule.span ℝ (Set.range ψ), 𝒩 (rbAnsatz ψ c) μ v = 0 := by
  unfold IsRbGalerkinSolution
  exact (galerkin_iff_basis_test 𝒩 ψ μ (rbAnsatz ψ c)).symm

/-- Supervised training loss `L_RB(θ_f) = ∑_{i=1}^N ‖ũ^{(i)} - f(μ^{(i)}; θ_f)‖_2^2` for
non-intrusive reduced basis coefficient regression (Section 2.3). -/
def nonIntrusiveRbLoss {N r : ℕ} (μ_train : Fin N → Y) (u_coeff : Fin N → Fin r → ℝ)
    (f : Y → Θ → Fin r → ℝ) (θ_f : Θ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin r, (u_coeff i j - f (μ_train i) θ_f j) ^ 2

theorem nonIntrusiveRbLoss_def {N r : ℕ} (μ_train : Fin N → Y) (u_coeff : Fin N → Fin r → ℝ)
    (f : Y → Θ → Fin r → ℝ) (θ_f : Θ) :
    nonIntrusiveRbLoss μ_train u_coeff f θ_f =
      ∑ i : Fin N, ∑ j : Fin r, (u_coeff i j - f (μ_train i) θ_f j) ^ 2 := by
  unfold nonIntrusiveRbLoss
  rfl

theorem nonIntrusiveRbLoss_nonneg {N r : ℕ} (μ_train : Fin N → Y) (u_coeff : Fin N → Fin r → ℝ)
    (f : Y → Θ → Fin r → ℝ) (θ_f : Θ) :
    0 ≤ nonIntrusiveRbLoss μ_train u_coeff f θ_f := by
  unfold nonIntrusiveRbLoss
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem nonIntrusiveRbLoss_eq_zero_iff {N r : ℕ} (μ_train : Fin N → Y)
    (u_coeff : Fin N → Fin r → ℝ) (f : Y → Θ → Fin r → ℝ) (θ_f : Θ) :
    nonIntrusiveRbLoss μ_train u_coeff f θ_f = 0 ↔
      ∀ (i : Fin N) (j : Fin r), f (μ_train i) θ_f j = u_coeff i j := by
  unfold nonIntrusiveRbLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h i j
    have hi := h i
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at hi
    have hij := hi j (Finset.mem_univ j)
    rw [sq_eq_zero_iff, sub_eq_zero] at hij
    exact hij.symm
  · intro h i
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h i j, sub_self, sq, zero_mul]

end ReducedBasis

section LatentManifold

/-- Nonlinear reduced-order modeling latent manifold `ℳ_G := { G(z) | z ∈ Z }` (`e:MG`). -/
def nonlinearRomManifold {Z V : Type*} (G : Z → V) (Z_set : Set Z) : Set V :=
  G '' Z_set

@[simp]
theorem mem_nonlinearRomManifold_iff {Z V : Type*} {G : Z → V} {Z_set : Set Z} {u : V} :
    u ∈ nonlinearRomManifold G Z_set ↔ ∃ z ∈ Z_set, G z = u := by
  unfold nonlinearRomManifold
  rfl

end LatentManifold

section VariationalPINN

variable {V Y Θ X_bdry : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace X_bdry]

/-- Weak-form PDE residual `R(θ; v_i) = ⟨𝒩(u_NN(·; θ), μ), v_i⟩_{V', V}` evaluated against a
test function `v_i ∈ V` (`cha:PINN`). -/
def weakPinnResidual (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V) (μ : Y)
    (θ : Θ) (v : V) : ℝ :=
  𝒩 (u_NN θ) μ v

theorem weakPinnResidual_def (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V) (μ : Y)
    (θ : Θ) (v : V) :
    weakPinnResidual 𝒩 u_NN μ θ v = 𝒩 (u_NN θ) μ v := by
  unfold weakPinnResidual
  rfl

/-- Variational PINN objective `L_PINN(θ) = ∑_{i=1}^k R(θ; v_i)^2 + λ_BC ‖u_NN - b‖_{L^2(∂Ω)}^2`
combining squared weak residuals and the `L^2(∂Ω)` Dirichlet boundary penalty (`e:loss_pinn`). -/
noncomputable def weakPinnLoss {k : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V)
    (evalBdry : Θ → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) (lam_BC : ℝ) (μ : Y) (θ : Θ) : ℝ :=
  (∑ i : Fin k, (weakPinnResidual 𝒩 u_NN μ θ (v_test i)) ^ 2) +
    lam_BC * ∫ x : X_bdry, (evalBdry θ x - b x μ) ^ 2 ∂σ

theorem weakPinnLoss_def {k : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V)
    (evalBdry : Θ → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) (lam_BC : ℝ) (μ : Y) (θ : Θ) :
    weakPinnLoss 𝒩 u_NN evalBdry b σ v_test lam_BC μ θ =
      (∑ i : Fin k, (weakPinnResidual 𝒩 u_NN μ θ (v_test i)) ^ 2) +
        lam_BC * ∫ x : X_bdry, (evalBdry θ x - b x μ) ^ 2 ∂σ := by
  unfold weakPinnLoss
  rfl

theorem weakPinnLoss_nonneg {k : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V)
    (evalBdry : Θ → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) {lam_BC : ℝ} (hlam : 0 ≤ lam_BC) (μ : Y) (θ : Θ) :
    0 ≤ weakPinnLoss 𝒩 u_NN evalBdry b σ v_test lam_BC μ θ := by
  unfold weakPinnLoss
  refine add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
  refine mul_nonneg hlam ?_
  exact integral_nonneg fun x => sq_nonneg _

/-- Under a positive boundary penalty `lam_BC > 0` and integrable squared boundary error,
`L_PINN(θ) = 0` holds if and only if every weak residual vanishes and `u_NN(·; θ) = b(·, μ)`
holds `σ`-almost everywhere on `∂Ω`. -/
theorem weakPinnLoss_eq_zero_iff {k : ℕ} (𝒩 : V → Y → StrongDual ℝ V) (u_NN : Θ → V)
    (evalBdry : Θ → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) {lam_BC : ℝ} (hlam : 0 < lam_BC) (μ : Y) (θ : Θ)
    (hint : Integrable (fun x : X_bdry => (evalBdry θ x - b x μ) ^ 2) σ) :
    weakPinnLoss 𝒩 u_NN evalBdry b σ v_test lam_BC μ θ = 0 ↔
      (∀ i : Fin k, weakPinnResidual 𝒩 u_NN μ θ (v_test i) = 0) ∧
        (∀ᵐ x ∂σ, evalBdry θ x = b x μ) := by
  unfold weakPinnLoss
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, (weakPinnResidual 𝒩 u_NN μ θ (v_test i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hint_nonneg : 0 ≤ ∫ x : X_bdry, (evalBdry θ x - b x μ) ^ 2 ∂σ :=
    integral_nonneg fun x => sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg hsum_nonneg (mul_nonneg hlam.le hint_nonneg)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  rw [mul_eq_zero, or_iff_right hlam.ne']
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint]
  simp only [Finset.mem_univ, forall_true_left, Filter.EventuallyEq, Pi.zero_apply,
    sq_eq_zero_iff, sub_eq_zero]

end VariationalPINN

section NonVacuity

/-- Joint non-vacuity witness for the variational PINN loss (`weakPinnLoss_eq_zero_iff`) with
strictly positive boundary penalty `λ_BC = 1 > 0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem weakPinnLoss_nonvacuous :
    let V := EuclideanSpace ℝ (Fin 2)
    let 𝒩 : V → Unit → StrongDual ℝ V := fun u _ => innerSL ℝ u
    let v_test : Fin 2 → V := ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    weakPinnLoss 𝒩 (fun θ : V => θ) (fun (θ : V) (i : Fin 2) => θ i)
      (fun (_ : Fin 2) (_ : Unit) => (0 : ℝ)) Measure.count v_test 1 () 0 = 0 := by
  intro V 𝒩 v_test
  have hint : Integrable (fun x : Fin 2 => ((0 : V) x - (0 : ℝ)) ^ 2) Measure.count := by
    simp
  rw [weakPinnLoss_eq_zero_iff 𝒩 (fun θ : V => θ) (fun (θ : V) (i : Fin 2) => θ i)
    (fun (_ : Fin 2) (_ : Unit) => (0 : ℝ)) Measure.count v_test zero_lt_one () 0 hint]
  refine ⟨fun i => ?_, Filter.Eventually.of_forall fun _ => rfl⟩
  simp [weakPinnResidual, 𝒩]

end NonVacuity

end Papers.arxiv_2511_07684
