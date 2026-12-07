module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Definitions for Metriplectic Hartree-Fock Flow and Ideal Chern Band Relaxation

This module defines the core mathematical objects of Bruno Mera and Tomoki Ozawa,
*Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath* (`arXiv:2511.11394v2`):

1. **Slater projectors and Grassmannian tangent projection**: matrix commutator $[A, B]$,
   double-commutator tangent projection $\Pi_P(X) = [P, [P, X]]$, complementary projector
   $Q = 1 - P$, Hermitian idempotent Slater density matrices $P \in \mathrm{Gr}$, and the
   Grassmannian tangent space $T_P\mathrm{Gr} = \{Y^\dagger = Y \mid PY + YP = Y\}$.
2. **Hartree-Fock mean-field dynamics and Ohmic bath**: two-body interaction symmetries,
   mean-field potential $V_{ik}(P) = \sum_{j,l} (v_{ijkl} - v_{ijlk}) P_{lj}$, Hartree-Fock energy
   $H_S(P) = \mathrm{tr}[(T + \frac{1}{2} V(P)) P]$, Hartree-Fock single-particle Hamiltonian
   $\frac{\partial H_S}{\partial P} = T + V(P)$, Ohmic spectral density
   $J(\omega) = \eta \omega e^{-\omega/\omega_c}$, dissipation rate $\gamma = \lambda^2 \eta$,
   Hamiltonian and metriplectic flow vector fields, and the Hartree-Fock critical set
   $[P, \frac{\partial H_S}{\partial P}] = 0$.
3. **Brillouin-zone calculus, quantum geometry, and Dirichlet energy**: $2\pi$-periodic functions
   and genuine coordinate partial derivatives $\partial_i P$, $\partial_i \partial_j P$ on
   $\mathrm{BZ}^2 = [0, 2\pi]^2$, interaction form factor
   $\mathrm{tr}[P(\mathbf{k}) P(\mathbf{k} - \mathbf{q})]$, Dirichlet coupling
   $\lambda_{\mathrm{D}} = \frac{1}{4\pi} \int_0^Q v(q) q^3\, dq$, positive-definite symmetric
   anisotropic metrics $h$ with inverse $h^{-1}$, quantum metric $g_{ij}(\mathbf{k})$, Berry
   curvature $F_{12}(\mathbf{k})$, Dirichlet energy functional $E_{\mathrm{D}}(P)$, Chern number
   functional $\mathcal{C}(P)$, exact and small-$\mathbf{q}$ lattice Hartree-Fock functionals,
   anisotropic Laplacian $\Delta_h P$, functional derivative $\frac{\delta H_S}{\delta P}$,
   generalized Landau level (harmonic band) predicates, and ideal Chern band predicates.
4. **Massive Dirac model, Bloch sphere, and Landau-Lifshitz-Gilbert reduction**: two-band Bloch
   projector $P(\vec{n}) = \frac{1}{2}(I + \vec{n} \cdot \vec{\sigma})$ via `TauCeti.pauli`,
   massive Dirac Bloch vector $\vec{d}(\mathbf{k}) = (\sin k_x, \sin k_y, M - \cos k_x - \cos k_y)$,
   effective magnetic field $\vec{h}$, Landau-Lifshitz-Gilbert (LLG) vector field
   $-\vec{n} \times \vec{h} + \gamma \vec{n} \times (\vec{n} \times \vec{h})$, and extended Hubbard
   interaction potential $v(\mathbf{q}) = U + 2V(\cos q_x + \cos q_y)$.

## Source correspondence

- `arxiv_v2.tex:79-96` (`eq:tdHF`, `eq:hamflow`): `IsSlaterProjector`, `meanFieldPotential`,
  `hartreeFockEnergy`, `hartreeFockHamiltonian`, `hamiltonianFlowRHS`.
- `arxiv_v2.tex:100-134` (`eq: metriplectic`, `eq: Lyapunov`): `ohmicSpectralDensity`,
  `ohmicSpectralSuperoperator`, `dissipationRate`, `grassmannianProj`, `grassmannianTangentSpace`,
  `metriplecticFlowRHS`, `hartreeFockCriticalSet`.
- `arxiv_v2.tex:136-216` (`eq: metriplectic-flow-Chern`, `eq:HS`, `eq:hsapprox`, `eq:hij`):
  `bzIntegral`, `partialDeriv`, `partialDeriv2`, `formFactor`, `dirichletCoupling`,
  `IsPosDefMetric2`, `quantumMetricEntry`, `anisotropicMetricTrace`, `berryCurvatureDensity`,
  `bzDirichletEnergy`, `bzChernNumber`, `bzKineticEnergy`, `bzExactHartreeFockEnergy`,
  `bzApproxHartreeFockEnergy`, `bzAnisotropicLaplacian`, `bzApproxFunctionalDeriv`,
  `IsBZHarmonicBand`, `IsBZIdealChernBand`.
- `arxiv_v2.tex:219-272` (`eq: LLG equation`): `blochProjector`, `massiveDiracVec`,
  `massiveDiracHamiltonian`, `massiveDiracInitialVec`, `vecLaplacian`, `llgEffectiveField`,
  `bzLLGEffectiveField`, `llgRHS`, `extendedHubbardPotential`, `extendedHubbardIsotropicProfile`.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory

/-! ### 1. Matrix Commutator, Grassmannian Tangent Projection, and Slater Projectors -/

section MatrixAlgebra

variable {n R : Type*} [Fintype n] [Ring R]

/-- The matrix commutator $[A, B] = A B - B A$. -/
def matrixComm (A B : Matrix n n R) : Matrix n n R :=
  A * B - B * A

@[simp]
theorem matrixComm_apply (A B : Matrix n n R) (i j : n) :
    matrixComm A B i j = (A * B) i j - (B * A) i j := by
  rfl

theorem matrixComm_def (A B : Matrix n n R) :
    matrixComm A B = A * B - B * A := by
  rfl

@[simp]
theorem matrixComm_self (A : Matrix n n R) :
    matrixComm A A = 0 := by
  exact sub_self (A * A)

@[simp]
theorem matrixComm_zero_right (A : Matrix n n R) :
    matrixComm A 0 = 0 := by
  simp [matrixComm]

@[simp]
theorem matrixComm_zero_left (A : Matrix n n R) :
    matrixComm 0 A = 0 := by
  simp [matrixComm]

@[simp]
theorem matrixComm_one_right [DecidableEq n] (A : Matrix n n R) :
    matrixComm A 1 = 0 := by
  simp [matrixComm]

@[simp]
theorem matrixComm_one_left [DecidableEq n] (A : Matrix n n R) :
    matrixComm 1 A = 0 := by
  simp [matrixComm]

theorem matrixComm_skew (A B : Matrix n n R) :
    matrixComm A B = -matrixComm B A := by
  simp [matrixComm, neg_sub]

/-- The Grassmannian tangent space orthogonal projection superoperator
$\Pi_P(X) = [P, [P, X]]$ (`arxiv_v2.tex:122`). -/
def grassmannianProj (P X : Matrix n n R) : Matrix n n R :=
  matrixComm P (matrixComm P X)

theorem grassmannianProj_def (P X : Matrix n n R) :
    grassmannianProj P X = matrixComm P (matrixComm P X) := by
  rfl

@[simp]
theorem grassmannianProj_zero (P : Matrix n n R) :
    grassmannianProj P 0 = 0 := by
  simp [grassmannianProj]

@[simp]
theorem grassmannianProj_self (P : Matrix n n R) :
    grassmannianProj P P = 0 := by
  simp [grassmannianProj]

end MatrixAlgebra

section ComplProjector

variable {n R : Type*} [DecidableEq n] [Ring R]

/-- The complementary projector $Q = 1 - P$ associated with a matrix $P$. -/
def complProjector (P : Matrix n n R) : Matrix n n R :=
  1 - P

theorem complProjector_def (P : Matrix n n R) :
    complProjector P = 1 - P := by
  rfl

@[simp]
theorem complProjector_apply (P : Matrix n n R) (i j : n) :
    complProjector P i j = (1 : Matrix n n R) i j - P i j := by
  rfl

@[simp]
theorem add_complProjector (P : Matrix n n R) :
    P + complProjector P = 1 := by
  exact add_sub_cancel P 1

@[simp]
theorem complProjector_add (P : Matrix n n R) :
    complProjector P + P = 1 := by
  exact sub_add_cancel 1 P

end ComplProjector

section SlaterProjector

variable {n : Type*}

/-- A single-particle density matrix $P \in M_n(\mathbb{C})$ represents a Slater-determinant
state (a point on the Grassmannian manifold $\mathrm{Gr}$) when it is an orthogonal projector,
i.e., Hermitian ($P^\dagger = P$) and idempotent ($P^2 = P$) (`arxiv_v2.tex:79-80, 151-152`). -/
def IsSlaterProjector [Fintype n] (P : Matrix n n ℂ) : Prop :=
  P.IsHermitian ∧ IsIdempotentElem P

@[simp]
theorem isSlaterProjector_iff [Fintype n] (P : Matrix n n ℂ) :
    IsSlaterProjector P ↔ P.IsHermitian ∧ IsIdempotentElem P := by
  rfl

theorem IsSlaterProjector.isHermitian [Fintype n] {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) : P.IsHermitian :=
  hP.1

theorem IsSlaterProjector.isIdempotentElem [Fintype n] {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) : IsIdempotentElem P :=
  hP.2

theorem IsSlaterProjector.mul_self [Fintype n] {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) : P * P = P :=
  hP.2

/-- A Slater-determinant projector $P \in M_n(\mathbb{C})$ of fixed particle number (rank) $r$,
characterized by $P^\dagger = P$, $P^2 = P$, and $\mathrm{tr}(P) = r$ (`arxiv_v2.tex:79-80`). -/
def IsRankSlaterProjector [Fintype n] (r : ℕ) (P : Matrix n n ℂ) : Prop :=
  IsSlaterProjector P ∧ P.trace = (r : ℂ)

@[simp]
theorem isRankSlaterProjector_iff [Fintype n] (r : ℕ) (P : Matrix n n ℂ) :
    IsRankSlaterProjector r P ↔ IsSlaterProjector P ∧ P.trace = (r : ℂ) := by
  rfl

/-- The Grassmannian tangent space $T_P\mathrm{Gr} = \{Y \in M_n(\mathbb{C}) \mid Y^\dagger = Y
\text{ and } P Y + Y P = Y\}$ at a Slater projector $P$ (`arxiv_v2.tex:122-125`). -/
def grassmannianTangentSpace [Fintype n] (P : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {Y | Y.IsHermitian ∧ P * Y + Y * P = Y}

@[simp]
theorem mem_grassmannianTangentSpace_iff [Fintype n] (P Y : Matrix n n ℂ) :
    Y ∈ grassmannianTangentSpace P ↔ Y.IsHermitian ∧ P * Y + Y * P = Y := by
  rfl

/-! ### 2. Single-Site Hartree-Fock Energy, Ohmic Bath, and Metriplectic Flow -/

/-- Two-body exchange symmetry $v_{ijkl} = v_{jilk}$ of the fermionic interaction matrix elements
in $\frac{1}{2} \sum_{i,j,k,l} v_{ijkl} c_i^\dagger c_j^\dagger c_l c_k$
(`arxiv_v2.tex:60-61`). -/
def IsExchangeSymmetric (v : n → n → n → n → ℂ) : Prop :=
  ∀ i j k l, v i j k l = v j i l k

@[simp]
theorem isExchangeSymmetric_iff (v : n → n → n → n → ℂ) :
    IsExchangeSymmetric v ↔ ∀ i j k l, v i j k l = v j i l k := by
  rfl

/-- Hermiticity condition $\overline{v_{ijkl}} = v_{klij}$ of the two-body interaction tensor in
$\frac{1}{2} \sum_{i,j,k,l} v_{ijkl} c_i^\dagger c_j^\dagger c_l c_k$ (`arxiv_v2.tex:60-61`). -/
def IsHermitianInteraction (v : n → n → n → n → ℂ) : Prop :=
  ∀ i j k l, star (v i j k l) = v k l i j

@[simp]
theorem isHermitianInteraction_iff (v : n → n → n → n → ℂ) :
    IsHermitianInteraction v ↔ ∀ i j k l, star (v i j k l) = v k l i j := by
  rfl

/-- The Hartree-Fock mean-field interaction potential $V(P) = [V_{ik}(P)]$ given by
$V_{ik}(P) = \sum_{j,l} (v_{ijkl} - v_{ijlk}) P_{lj}$ (`arxiv_v2.tex:85, 89`, `eq:tdHF`). -/
def meanFieldPotential [Fintype n] (v : n → n → n → n → ℂ) (P : Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i k ↦ ∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P l j

@[simp]
theorem meanFieldPotential_apply [Fintype n] (v : n → n → n → n → ℂ) (P : Matrix n n ℂ)
    (i k : n) :
    meanFieldPotential v P i k = ∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P l j := by
  rfl

theorem meanFieldPotential_def [Fintype n] (v : n → n → n → n → ℂ) (P : Matrix n n ℂ) :
    meanFieldPotential v P =
      Matrix.of fun i k ↦ ∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P l j := by
  rfl

/-- The inline formula $V_{ij}(P) = \sum_{k,l} (v_{ikjl} - v_{iklj}) P_{lk}$ in
`arxiv_v2.tex:89` coincides entrywise with `meanFieldPotential` in `eq:tdHF` (`arxiv_v2.tex:85`)
by renaming the dummy summation index $j \leftrightarrow k$. -/
theorem meanFieldPotential_apply_alt [Fintype n] (v : n → n → n → n → ℂ) (P : Matrix n n ℂ)
    (i j : n) :
    meanFieldPotential v P i j = ∑ k : n, ∑ l : n, (v i k j l - v i k l j) * P l k := by
  rfl

/-- The expectation value of the system Hamiltonian on a Slater determinant,
$H_S(P) = \mathrm{tr}[(T + \frac{1}{2} V(P)) P]$ (`arxiv_v2.tex:94`). -/
noncomputable def hartreeFockEnergy [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) : ℂ :=
  ((T + (2⁻¹ : ℂ) • meanFieldPotential v P) * P).trace

theorem hartreeFockEnergy_def [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) :
    hartreeFockEnergy T v P = ((T + (2⁻¹ : ℂ) • meanFieldPotential v P) * P).trace := by
  rfl

/-- The real-valued Hartree-Fock energy $\mathrm{Re}\,H_S(P)$. -/
noncomputable def hartreeFockEnergyReal [Fintype n] (T : Matrix n n ℂ)
    (v : n → n → n → n → ℂ) (P : Matrix n n ℂ) : ℝ :=
  (hartreeFockEnergy T v P).re

theorem hartreeFockEnergyReal_def [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) :
    hartreeFockEnergyReal T v P = (hartreeFockEnergy T v P).re := by
  rfl

/-- The single-particle Hartree-Fock Hamiltonian $\frac{\partial H_S}{\partial P} = T + V(P)$
(`arxiv_v2.tex:95`). -/
def hartreeFockHamiltonian [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) : Matrix n n ℂ :=
  T + meanFieldPotential v P

theorem hartreeFockHamiltonian_def [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) :
    hartreeFockHamiltonian T v P = T + meanFieldPotential v P := by
  rfl

@[simp]
theorem hartreeFockHamiltonian_apply [Fintype n] (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P : Matrix n n ℂ) (i j : n) :
    hartreeFockHamiltonian T v P i j = T i j + meanFieldPotential v P i j := by
  rfl

/-- The scalar Ohmic bath spectral density profile $J(\omega) = \eta \omega e^{-\omega/\omega_c}$
multiplying the identity superoperator $\mathbb{I}$ (`arxiv_v2.tex:107`). -/
noncomputable def ohmicSpectralDensity (η ωc ω : ℝ) : ℝ :=
  η * ω * Real.exp (-ω / ωc)

theorem ohmicSpectralDensity_def (η ωc ω : ℝ) :
    ohmicSpectralDensity η ωc ω = η * ω * Real.exp (-ω / ωc) := by
  rfl

/-- The Ohmic bath spectral superoperator $J(\omega)(X) = \eta \omega e^{-\omega/\omega_c} X$
acting on the space of single-particle matrices (`arxiv_v2.tex:107`). -/
noncomputable def ohmicSpectralSuperoperator (η ωc ω : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (ohmicSpectralDensity η ωc ω : ℂ) • LinearMap.id

@[simp]
theorem ohmicSpectralSuperoperator_apply (η ωc ω : ℝ) (X : Matrix n n ℂ) :
    ohmicSpectralSuperoperator η ωc ω X = (ohmicSpectralDensity η ωc ω : ℂ) • X := by
  rfl

/-- The effective Markovian dissipation rate $\gamma = \lambda^2 \eta$ (`arxiv_v2.tex:115`,
`eq: metriplectic`). -/
def dissipationRate (coupling η : ℝ) : ℝ :=
  coupling ^ 2 * η

@[simp]
theorem dissipationRate_def (coupling η : ℝ) :
    dissipationRate coupling η = coupling ^ 2 * η := by
  rfl

theorem dissipationRate_pos {coupling η : ℝ} (hc : coupling ≠ 0) (hη : 0 < η) :
    0 < dissipationRate coupling η :=
  mul_pos (sq_pos_of_ne_zero hc) hη

/-- The conservative Hamiltonian flow right-hand side
$i [P, H]$ for $H = \frac{\partial H_S}{\partial P}$ (`arxiv_v2.tex:92`, `eq:hamflow`). -/
def hamiltonianFlowRHS [Fintype n] (H P : Matrix n n ℂ) : Matrix n n ℂ :=
  I • matrixComm P H

theorem hamiltonianFlowRHS_def [Fintype n] (H P : Matrix n n ℂ) :
    hamiltonianFlowRHS H P = I • matrixComm P H := by
  rfl

/-- The metriplectic flow right-hand side
$i [P, H] - \gamma [P, [P, H]]$ on the Grassmannian (`arxiv_v2.tex:111-116`,
`eq: metriplectic` and `eq: metriplectic-flow-Chern`). -/
def metriplecticFlowRHS [Fintype n] (γ : ℝ) (H P : Matrix n n ℂ) : Matrix n n ℂ :=
  I • matrixComm P H - (γ : ℂ) • grassmannianProj P H

theorem metriplecticFlowRHS_def [Fintype n] (γ : ℝ) (H P : Matrix n n ℂ) :
    metriplecticFlowRHS γ H P = I • matrixComm P H - (γ : ℂ) • grassmannianProj P H := by
  rfl

@[simp]
theorem metriplecticFlowRHS_zero_dissipation [Fintype n] (H P : Matrix n n ℂ) :
    metriplecticFlowRHS 0 H P = hamiltonianFlowRHS H P := by
  simp [metriplecticFlowRHS, hamiltonianFlowRHS]

/-- The Hartree-Fock critical set consisting of Slater projectors $P$ satisfying
$[P, H(P)] = 0$, where $H(P) = \frac{\partial H_S}{\partial P}$ (`arxiv_v2.tex:133`). -/
def hartreeFockCriticalSet [Fintype n] (H : Matrix n n ℂ → Matrix n n ℂ) :
    Set (Matrix n n ℂ) :=
  {P | IsSlaterProjector P ∧ matrixComm P (H P) = 0}

@[simp]
theorem mem_hartreeFockCriticalSet_iff [Fintype n] (H : Matrix n n ℂ → Matrix n n ℂ)
    (P : Matrix n n ℂ) :
    P ∈ hartreeFockCriticalSet H ↔ IsSlaterProjector P ∧ matrixComm P (H P) = 0 := by
  rfl

end SlaterProjector

/-! ### 3. Two-Dimensional Brillouin Zone, Partial Derivatives, and Quantum Geometry -/

section BrillouinZoneCalculus

/-- The fundamental two-dimensional Brillouin zone domain $\mathrm{BZ}^2 = [0, 2\pi]^2 \subset
\mathbb{R}^2$ (`arxiv_v2.tex:164-188`). -/
def bzSet : Set (Fin 2 → ℝ) :=
  {k | k 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ k 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}

@[simp]
theorem mem_bzSet_iff (k : Fin 2 → ℝ) :
    k ∈ bzSet ↔
      k 0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ k 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  rfl

/-- Iterated integral over the two-dimensional Brillouin zone
$\int_{\mathrm{BZ}^2} f(\mathbf{k})\,d^2\mathbf{k} =
\int_0^{2\pi} \int_0^{2\pi} f(k_0, k_1)\,dk_1\,dk_0$. -/
noncomputable def bzIntegral (f : (Fin 2 → ℝ) → ℝ) : ℝ :=
  ∫ k₀ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁]

theorem bzIntegral_def (f : (Fin 2 → ℝ) → ℝ) :
    bzIntegral f =
      ∫ k₀ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁] := by
  rfl

/-- A function on $\mathbb{R}^2$ is $2\pi$-periodic on the Brillouin zone torus
$\mathrm{BZ}^2 = \mathbb{R}^2 / (2\pi\mathbb{Z})^2$. -/
def IsBZPeriodic {α : Type*} (f : (Fin 2 → ℝ) → α) : Prop :=
  (∀ k : Fin 2 → ℝ, f ![k 0 + 2 * Real.pi, k 1] = f k) ∧
    (∀ k : Fin 2 → ℝ, f ![k 0, k 1 + 2 * Real.pi] = f k)

@[simp]
theorem isBZPeriodic_iff {α : Type*} (f : (Fin 2 → ℝ) → α) :
    IsBZPeriodic f ↔
      (∀ k : Fin 2 → ℝ, f ![k 0 + 2 * Real.pi, k 1] = f k) ∧
        (∀ k : Fin 2 → ℝ, f ![k 0, k 1 + 2 * Real.pi] = f k) := by
  rfl

/-- Coordinate partial derivative $\frac{\partial f}{\partial k^i}(\mathbf{k})$ of a function
$f : \mathbb{R}^2 \to E$ into a real normed space $E$. -/
noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : (Fin 2 → ℝ) → E) (k : Fin 2 → ℝ) : E :=
  deriv (fun s : ℝ ↦ f (Function.update k i s)) (k i)

theorem partialDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (f : (Fin 2 → ℝ) → E) (k : Fin 2 → ℝ) :
    partialDeriv i f k = deriv (fun s : ℝ ↦ f (Function.update k i s)) (k i) := by
  rfl

/-- Second coordinate partial derivative
$\frac{\partial^2 f}{\partial k^i \partial k^j}(\mathbf{k})$ of a function
$f : \mathbb{R}^2 \to E$. -/
noncomputable def partialDeriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 2) (f : (Fin 2 → ℝ) → E) (k : Fin 2 → ℝ) : E :=
  partialDeriv i (partialDeriv j f) k

theorem partialDeriv2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 2) (f : (Fin 2 → ℝ) → E) (k : Fin 2 → ℝ) :
    partialDeriv2 i j f k = partialDeriv i (partialDeriv j f) k := by
  rfl

/-- Entrywise coordinate partial derivative $\frac{\partial P}{\partial k^i}(\mathbf{k})$ of a
matrix-valued Bloch band $P : \mathbb{R}^2 \to M_n(\mathbb{C})$. -/
noncomputable def matrixPartialDeriv {n : Type*} (i : Fin 2) (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  Matrix.of fun a b ↦ partialDeriv i (fun x ↦ P x a b) k

@[simp]
theorem matrixPartialDeriv_apply {n : Type*} (i : Fin 2) (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) (a b : n) :
    matrixPartialDeriv i P k a b = partialDeriv i (fun x ↦ P x a b) k := by
  rfl

/-- Entrywise second coordinate partial derivative
$\frac{\partial^2 P}{\partial k^i \partial k^j}(\mathbf{k})$ of a matrix-valued Bloch band
$P : \mathbb{R}^2 \to M_n(\mathbb{C})$. -/
noncomputable def matrixPartialDeriv2 {n : Type*} (i j : Fin 2) (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  matrixPartialDeriv i (matrixPartialDeriv j P) k

@[simp]
theorem matrixPartialDeriv2_apply {n : Type*} (i j : Fin 2) (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) (a b : n) :
    matrixPartialDeriv2 i j P k a b = partialDeriv2 i j (fun x ↦ P x a b) k := by
  rfl

/-- A $2 \times 2$ real matrix $h$ is a symmetric positive-definite metric tensor on
$\mathrm{BZ}^2$ (`arxiv_v2.tex:184-194`). -/
def IsPosDefMetric2 (h : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  h.IsSymm ∧ 0 < h 0 0 ∧ 0 < h.det

@[simp]
theorem isPosDefMetric2_iff (h : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPosDefMetric2 h ↔ h.IsSymm ∧ 0 < h 0 0 ∧ 0 < h.det := by
  rfl

/-- The identity metric $h = I_2$ is a symmetric positive-definite unimodular metric on
$\mathrm{BZ}^2$. -/
theorem isPosDefMetric2_one : IsPosDefMetric2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isPosDefMetric2_iff]
  exact ⟨Matrix.isSymm_one, by simp, by simp⟩

end BrillouinZoneCalculus

section LatticeBandGeometry

variable {n : Type*}

/-- The momentum-space projector overlap form factor
$\mathrm{tr}[P(\mathbf{k}) P(\mathbf{k} - \mathbf{q})]$ (`arxiv_v2.tex:170, 173`). -/
def formFactor [Fintype n] {K : Type*} [Sub K] (P : K → Matrix n n ℂ) (k q : K) : ℂ :=
  (P k * P (k - q)).trace

@[simp]
theorem formFactor_apply [Fintype n] {K : Type*} [Sub K] (P : K → Matrix n n ℂ) (k q : K) :
    formFactor P k q = (P k * P (k - q)).trace := by
  rfl

/-- The Dirichlet coupling constant
$\lambda_{\mathrm{D}} \equiv \frac{1}{4\pi} \int_0^Q v(q) q^3\, dq$ (`arxiv_v2.tex:181`). -/
noncomputable def dirichletCoupling (v : ℝ → ℝ) (Q : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ q in (0 : ℝ)..Q, v q * q ^ 3

theorem dirichletCoupling_def (v : ℝ → ℝ) (Q : ℝ) :
    dirichletCoupling v Q = (4 * Real.pi)⁻¹ * ∫ q in (0 : ℝ)..Q, v q * q ^ 3 := by
  rfl

/-- Pointwise $(i, j)$ entry of the projector quantum metric tensor in the convention of
`arxiv_v2.tex:184, 201`, given by
$g_{ij} = \mathrm{Re}\,\mathrm{tr}(\partial_i P \, \partial_j P)$. -/
def quantumMetricEntry [Fintype n] (dP : Fin 2 → Matrix n n ℂ) (i j : Fin 2) : ℝ :=
  ((dP i * dP j).trace).re

@[simp]
theorem quantumMetricEntry_apply [Fintype n] (dP : Fin 2 → Matrix n n ℂ) (i j : Fin 2) :
    quantumMetricEntry dP i j = ((dP i * dP j).trace).re := by
  rfl

/-- The $2 \times 2$ quantum metric matrix
$g_{ij} = \mathrm{Re}\,\mathrm{tr}(\partial_i P \, \partial_j P)$. -/
def quantumMetricMatrix [Fintype n] (dP : Fin 2 → Matrix n n ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (quantumMetricEntry dP)

@[simp]
theorem quantumMetricMatrix_apply [Fintype n] (dP : Fin 2 → Matrix n n ℂ) (i j : Fin 2) :
    quantumMetricMatrix dP i j = quantumMetricEntry dP i j := by
  rfl

/-- The anisotropic metric trace
$\mathrm{tr}_h(g) = \sqrt{\det h} \sum_{i,j} (h^{-1})_{ij} g_{ij}$ (`arxiv_v2.tex:184, 201`). -/
noncomputable def anisotropicMetricTrace [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (dP : Fin 2 → Matrix n n ℂ) : ℝ :=
  Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * quantumMetricEntry dP i j

theorem anisotropicMetricTrace_def [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (dP : Fin 2 → Matrix n n ℂ) :
    anisotropicMetricTrace h dP =
      Real.sqrt h.det * ∑ i : Fin 2, ∑ j : Fin 2, h⁻¹ i j * quantumMetricEntry dP i j := by
  rfl

/-- Pointwise Dirichlet energy integrand
$\frac{1}{4} \sqrt{\det h} \, h^{ij} \, \mathrm{tr}(\partial_i P \, \partial_j P) =
\frac{1}{4} \mathrm{tr}_h(g)$ (`arxiv_v2.tex:183-188, 201`). -/
noncomputable def dirichletEnergyDensity [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (dP : Fin 2 → Matrix n n ℂ) : ℝ :=
  (4 : ℝ)⁻¹ * anisotropicMetricTrace h dP

theorem dirichletEnergyDensity_def [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (dP : Fin 2 → Matrix n n ℂ) :
    dirichletEnergyDensity h dP = (4 : ℝ)⁻¹ * anisotropicMetricTrace h dP := by
  rfl

/-- Pointwise Berry curvature density
$F_{12} = \mathrm{Re}(2i\,\mathrm{tr}(P [\partial_0 P, \partial_1 P]))
= -2\,\mathrm{Im}\,\mathrm{tr}(P [\partial_0 P, \partial_1 P])$ normalized so that
$\mathrm{tr}_h(g) \ge |F_{12}|$ and
$\mathcal{C} = \frac{1}{4\pi} \int_{\mathrm{BZ}^2} F_{12}\,d^2\mathbf{k}$
(`arxiv_v2.tex:201`). -/
def berryCurvatureDensity [Fintype n] (P : Matrix n n ℂ)
    (dP : Fin 2 → Matrix n n ℂ) : ℝ :=
  -2 * ((P * matrixComm (dP 0) (dP 1)).trace).im

@[simp]
theorem berryCurvatureDensity_apply [Fintype n] (P : Matrix n n ℂ)
    (dP : Fin 2 → Matrix n n ℂ) :
    berryCurvatureDensity P dP = -2 * ((P * matrixComm (dP 0) (dP 1)).trace).im := by
  rfl

/-- Pointwise anisotropic Laplacian
$\Delta_h P = \sum_{i,j} (h^{-1})_{ij} \partial_i \partial_j P$ (`arxiv_v2.tex:197-198`). -/
noncomputable def anisotropicLaplacian (h : Matrix (Fin 2) (Fin 2) ℝ)
    (d2P : Fin 2 → Fin 2 → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, (h⁻¹ i j : ℂ) • d2P i j

theorem anisotropicLaplacian_def (h : Matrix (Fin 2) (Fin 2) ℝ)
    (d2P : Fin 2 → Fin 2 → Matrix n n ℂ) :
    anisotropicLaplacian h d2P = ∑ i : Fin 2, ∑ j : Fin 2, (h⁻¹ i j : ℂ) • d2P i j := by
  rfl

/-- The generalized Landau level (harmonic map) condition in the form $Q (\Delta_h P) P = 0$,
where $Q = 1 - P$ (`arxiv_v2.tex:204-205`). -/
def IsHarmonicProjectorQPP [Fintype n] [DecidableEq n] (P ΔP : Matrix n n ℂ) : Prop :=
  complProjector P * ΔP * P = 0

@[simp]
theorem isHarmonicProjectorQPP_iff [Fintype n] [DecidableEq n] (P ΔP : Matrix n n ℂ) :
    IsHarmonicProjectorQPP P ΔP ↔ complProjector P * ΔP * P = 0 := by
  rfl

/-- The generalized Landau level (harmonic map) condition in the commutator form
$[P, \Delta_h P] = 0$ (`arxiv_v2.tex:204-205`). -/
def IsHarmonicProjectorComm [Fintype n] (P ΔP : Matrix n n ℂ) : Prop :=
  matrixComm P ΔP = 0

@[simp]
theorem isHarmonicProjectorComm_iff [Fintype n] (P ΔP : Matrix n n ℂ) :
    IsHarmonicProjectorComm P ΔP ↔ matrixComm P ΔP = 0 := by
  rfl

/-- The quantum metric tensor
$g_{ij}(\mathbf{k}) = \mathrm{Re}\,\mathrm{tr}(\partial_i P(\mathbf{k}) \partial_j P(\mathbf{k}))$
of a momentum-space band $P : \mathbb{R}^2 \to M_n(\mathbb{C})$ (`arxiv_v2.tex:184, 192`). -/
noncomputable def bzQuantumMetric [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  quantumMetricMatrix (fun i ↦ matrixPartialDeriv i P k)

@[simp]
theorem bzQuantumMetric_apply [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ)
    (i j : Fin 2) :
    bzQuantumMetric P k i j =
      ((matrixPartialDeriv i P k * matrixPartialDeriv j P k).trace).re := by
  rfl

/-- The Berry curvature $F_{12}(\mathbf{k})$ of a momentum-space band
$P : \mathbb{R}^2 \to M_n(\mathbb{C})$ (`arxiv_v2.tex:201`). -/
noncomputable def bzBerryCurvature [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : ℝ :=
  berryCurvatureDensity (P k) (fun i ↦ matrixPartialDeriv i P k)

theorem bzBerryCurvature_def [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzBerryCurvature P k = berryCurvatureDensity (P k) (fun i ↦ matrixPartialDeriv i P k) := by
  rfl

/-- The Dirichlet energy functional
$E_{\mathrm{D}}(P) = \frac{1}{4} \int_{\mathrm{BZ}^2} d^2\mathbf{k}\, \sqrt{\det h}\, h^{ij}\,
\mathrm{tr}(\partial_i P \, \partial_j P)$ computed from the actual coordinate partial derivatives
of $P : \mathbb{R}^2 \to M_n(\mathbb{C})$ (`arxiv_v2.tex:183-188`). -/
noncomputable def bzDirichletEnergy [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) : ℝ :=
  bzIntegral fun k ↦ dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k)

theorem bzDirichletEnergy_def [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzDirichletEnergy h P =
      bzIntegral fun k ↦ dirichletEnergyDensity h (fun i ↦ matrixPartialDeriv i P k) := by
  rfl

/-- The Chern number functional
$\mathcal{C}(P) = \frac{1}{4\pi} \int_{\mathrm{BZ}^2} F_{12}(\mathbf{k})\,d^2\mathbf{k}$
computed from the actual coordinate partial derivatives of $P : \mathbb{R}^2 \to M_n(\mathbb{C})$
(`arxiv_v2.tex:52, 201, 207`). -/
noncomputable def bzChernNumber [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ) : ℝ :=
  (4 * Real.pi)⁻¹ * bzIntegral (bzBerryCurvature P)

theorem bzChernNumber_def [Fintype n] (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzChernNumber P = (4 * Real.pi)⁻¹ * bzIntegral (bzBerryCurvature P) := by
  rfl

/-- The kinetic (hopping) energy functional
$E_T(P) = \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2}
\mathrm{Re}\,\mathrm{tr}[T(\mathbf{k}) P(\mathbf{k})]$
(`arxiv_v2.tex:164-165, 178-179, 239`). -/
noncomputable def bzKineticEnergy [Fintype n] (T P : (Fin 2 → ℝ) → Matrix n n ℂ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral fun k ↦ ((T k * P k).trace).re

theorem bzKineticEnergy_def [Fintype n] (T P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzKineticEnergy T P =
      ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral fun k ↦ ((T k * P k).trace).re := by
  rfl

/-- The exact momentum-space Hartree-Fock energy functional
$H_S[P] = \lambda_T \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2}
\mathrm{tr}[T(\mathbf{k})P(\mathbf{k})]
- \int_{\mathrm{BZ}^2}\int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}\,d^2\mathbf{q}}{(2\pi)^4}
v(\mathbf{q})\,\mathrm{tr}[P(\mathbf{k})P(\mathbf{k}-\mathbf{q})]$
(`arxiv_v2.tex:163-171`, `eq:HS`). -/
noncomputable def bzExactHartreeFockEnergy [Fintype n] (lamT : ℝ)
    (T : (Fin 2 → ℝ) → Matrix n n ℂ) (v : (Fin 2 → ℝ) → ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) : ℝ :=
  lamT * bzKineticEnergy T P -
    ((2 * Real.pi) ^ 4)⁻¹ * bzIntegral fun k ↦ bzIntegral fun q ↦ v q * (formFactor P k q).re

theorem bzExactHartreeFockEnergy_def [Fintype n] (lamT : ℝ)
    (T : (Fin 2 → ℝ) → Matrix n n ℂ) (v : (Fin 2 → ℝ) → ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzExactHartreeFockEnergy lamT T v P =
      lamT * bzKineticEnergy T P -
        ((2 * Real.pi) ^ 4)⁻¹ *
          bzIntegral fun k ↦ bzIntegral fun q ↦ v q * (formFactor P k q).re := by
  rfl

/-- The small-$\mathbf{q}$ approximate Hartree-Fock energy functional
$H_S^{\mathrm{approx}}[P] = \lambda_T E_T(P) +
\frac{2\lambda_{\mathrm{D}}}{(2\pi)^2} E_{\mathrm{D}}(P)$
(`arxiv_v2.tex:177-180`, `eq:hsapprox`). -/
noncomputable def bzApproxHartreeFockEnergy [Fintype n] (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ) : ℝ :=
  lamT * bzKineticEnergy T P + 2 * lamD / (2 * Real.pi) ^ 2 * bzDirichletEnergy h P

theorem bzApproxHartreeFockEnergy_def [Fintype n] (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    bzApproxHartreeFockEnergy lamT lamD h T P =
      lamT * bzKineticEnergy T P + 2 * lamD / (2 * Real.pi) ^ 2 * bzDirichletEnergy h P := by
  rfl

/-- The anisotropic Laplacian
$\Delta_h P(\mathbf{k}) = \sum_{i,j} (h^{-1})_{ij} \frac{\partial^2 P}{\partial k^i \partial k^j}
(\mathbf{k})$ computed from actual second partial derivatives of $P$ (`arxiv_v2.tex:197-198`). -/
noncomputable def bzAnisotropicLaplacian (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  anisotropicLaplacian h (fun i j ↦ matrixPartialDeriv2 i j P k)

theorem bzAnisotropicLaplacian_def (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzAnisotropicLaplacian h P k =
      anisotropicLaplacian h (fun i j ↦ matrixPartialDeriv2 i j P k) := by
  rfl

/-- The rescaled functional derivative
$(2\pi)^2 \frac{\delta H_S}{\delta P(\mathbf{k})} =
\lambda_T T(\mathbf{k}) - \lambda_{\mathrm{D}} \Delta_h P(\mathbf{k})$
(`arxiv_v2.tex:196`). -/
noncomputable def bzRescaledApproxFunctionalDeriv (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  (lamT : ℂ) • T k - (lamD : ℂ) • bzAnisotropicLaplacian h P k

theorem bzRescaledApproxFunctionalDeriv_def (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) :
    bzRescaledApproxFunctionalDeriv lamT lamD h T P k =
      (lamT : ℂ) • T k - (lamD : ℂ) • bzAnisotropicLaplacian h P k := by
  rfl

/-- The functional derivative $\frac{\delta H_S}{\delta P(\mathbf{k})} =
(2\pi)^{-2} (\lambda_T T(\mathbf{k}) - \lambda_{\mathrm{D}} \Delta_h P(\mathbf{k}))$
(`arxiv_v2.tex:196`). -/
noncomputable def bzApproxFunctionalDeriv (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) • bzRescaledApproxFunctionalDeriv lamT lamD h T P k

theorem bzApproxFunctionalDeriv_def (lamT lamD : ℝ)
    (h : Matrix (Fin 2) (Fin 2) ℝ) (T P : (Fin 2 → ℝ) → Matrix n n ℂ)
    (k : Fin 2 → ℝ) :
    bzApproxFunctionalDeriv lamT lamD h T P k =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) • bzRescaledApproxFunctionalDeriv lamT lamD h T P k := by
  rfl

/-- A band $P : \mathbb{R}^2 \to M_n(\mathbb{C})$ is a harmonic band (generalized Landau level
candidate) with respect to $h$ when $Q(\mathbf{k}) (\Delta_h P(\mathbf{k})) P(\mathbf{k}) = 0$
at every $\mathbf{k} \in \mathrm{BZ}^2$ (`arxiv_v2.tex:204-205`). -/
def IsBZHarmonicBand [Fintype n] [DecidableEq n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) : Prop :=
  ∀ k ∈ bzSet, IsHarmonicProjectorQPP (P k) (bzAnisotropicLaplacian h P k)

@[simp]
theorem isBZHarmonicBand_iff [Fintype n] [DecidableEq n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    IsBZHarmonicBand h P ↔
      ∀ k ∈ bzSet, IsHarmonicProjectorQPP (P k) (bzAnisotropicLaplacian h P k) := by
  rfl

/-- A band $P : \mathbb{R}^2 \to M_n(\mathbb{C})$ is an ideal Chern band with respect to $h$ if
it saturates the global topological bound $E_{\mathrm{D}}(P) = \pi |\mathcal{C}(P)|$
(`arxiv_v2.tex:206-209`). -/
def IsBZIdealChernBand [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) : Prop :=
  bzDirichletEnergy h P = Real.pi * |bzChernNumber P|

@[simp]
theorem isBZIdealChernBand_iff [Fintype n] (h : Matrix (Fin 2) (Fin 2) ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) :
    IsBZIdealChernBand h P ↔ bzDirichletEnergy h P = Real.pi * |bzChernNumber P| := by
  rfl

end LatticeBandGeometry

/-! ### 4. Two-Band Massive Dirac Model, Bloch Sphere, and Landau-Lifshitz-Gilbert Flow -/

section MassiveDiracLLG

/-- The two-band Bloch-sphere projector parametrization
$P(\vec{n}) = \frac{1}{2}(I + \vec{n} \cdot \vec{\sigma})$ built on `TauCeti.pauli`
(`arxiv_v2.tex:222`). -/
noncomputable def blochProjector (nVec : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • (1 + TauCeti.pauli nVec)

theorem blochProjector_def (nVec : Fin 3 → ℝ) :
    blochProjector nVec = (2⁻¹ : ℂ) • (1 + TauCeti.pauli nVec) := by
  rfl

/-- The Bloch vector $\vec{d}(\mathbf{k}) = (\sin k_x, \sin k_y, M - \cos k_x - \cos k_y)$ of the
two-band massive Dirac model (`arxiv_v2.tex:221-222`). -/
noncomputable def massiveDiracVec (M : ℝ) (k : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.sin (k 0), Real.sin (k 1), M - Real.cos (k 0) - Real.cos (k 1)]

theorem massiveDiracVec_def (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k =
      ![Real.sin (k 0), Real.sin (k 1), M - Real.cos (k 0) - Real.cos (k 1)] := by
  rfl

@[simp]
theorem massiveDiracVec_zero (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k 0 = Real.sin (k 0) := by
  rfl

@[simp]
theorem massiveDiracVec_one (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k 1 = Real.sin (k 1) := by
  rfl

@[simp]
theorem massiveDiracVec_two (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k 2 = M - Real.cos (k 0) - Real.cos (k 1) := by
  rfl

/-- The two-band massive Dirac hopping Hamiltonian
$T(\mathbf{k}) = \vec{d}(\mathbf{k}) \cdot \vec{\sigma}$ (`arxiv_v2.tex:221`). -/
noncomputable def massiveDiracHamiltonian (M : ℝ) (k : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (massiveDiracVec M k)

theorem massiveDiracHamiltonian_def (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracHamiltonian M k = TauCeti.pauli (massiveDiracVec M k) := by
  rfl

/-- The lower-band initial Bloch vector
$\vec{n}(t = 0, \mathbf{k}) = -\vec{d}(\mathbf{k}) / |\vec{d}(\mathbf{k})|$ (`arxiv_v2.tex:229`). -/
noncomputable def massiveDiracInitialVec (M : ℝ) (k : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (-(Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k))⁻¹) • massiveDiracVec M k

theorem massiveDiracInitialVec_def (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracInitialVec M k =
      (-(Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k))⁻¹) • massiveDiracVec M k := by
  rfl

/-- The Euclidean 2D Laplacian $\nabla^2 \vec{n}(\mathbf{k}) =
\partial_0^2 \vec{n}(\mathbf{k}) + \partial_1^2 \vec{n}(\mathbf{k})$ of a Bloch-vector field
(`arxiv_v2.tex:226`). -/
noncomputable def vecLaplacian (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ) : Fin 3 → ℝ :=
  partialDeriv2 0 0 nField k + partialDeriv2 1 1 nField k

theorem vecLaplacian_def (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ) :
    vecLaplacian nField k = partialDeriv2 0 0 nField k + partialDeriv2 1 1 nField k := by
  rfl

/-- The rescaled Landau-Lifshitz-Gilbert effective field
$(2\pi)^2 \vec{h} = 2\lambda_T \vec{d} - \lambda_{\mathrm{D}} \nabla^2 \vec{n}$
(`arxiv_v2.tex:226`, `eq: LLG equation`). -/
def rescaledLLGEffectiveField (lamT lamD : ℝ) (dVec lapN : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 * lamT) • dVec - lamD • lapN

theorem rescaledLLGEffectiveField_def (lamT lamD : ℝ) (dVec lapN : Fin 3 → ℝ) :
    rescaledLLGEffectiveField lamT lamD dVec lapN = (2 * lamT) • dVec - lamD • lapN := by
  rfl

/-- The pointwise Landau-Lifshitz-Gilbert effective field
$\vec{h} = (2\pi)^{-2} (2\lambda_T \vec{d} - \lambda_{\mathrm{D}} \nabla^2 \vec{n})$
(`arxiv_v2.tex:226`, `eq: LLG equation`). -/
noncomputable def llgEffectiveField (lamT lamD : ℝ) (dVec lapN : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ • rescaledLLGEffectiveField lamT lamD dVec lapN

theorem llgEffectiveField_def (lamT lamD : ℝ) (dVec lapN : Fin 3 → ℝ) :
    llgEffectiveField lamT lamD dVec lapN =
      ((2 * Real.pi) ^ 2)⁻¹ • rescaledLLGEffectiveField lamT lamD dVec lapN := by
  rfl

/-- The Brillouin-zone Landau-Lifshitz-Gilbert effective field
$\vec{h}(\mathbf{k}) = (2\pi)^{-2} (2\lambda_T \vec{d}(\mathbf{k}) -
\lambda_{\mathrm{D}} \nabla^2 \vec{n}(\mathbf{k}))$ computed from actual second partial
derivatives of $\vec{n}$ (`arxiv_v2.tex:226`, `eq: LLG equation`). -/
noncomputable def bzLLGEffectiveField (lamT lamD : ℝ)
    (dField nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ) : Fin 3 → ℝ :=
  llgEffectiveField lamT lamD (dField k) (vecLaplacian nField k)

theorem bzLLGEffectiveField_def (lamT lamD : ℝ)
    (dField nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ) :
    bzLLGEffectiveField lamT lamD dField nField k =
      llgEffectiveField lamT lamD (dField k) (vecLaplacian nField k) := by
  rfl

/-- The Landau-Lifshitz-Gilbert (LLG) right-hand side
$-\vec{n} \times \vec{h} + \gamma\, \vec{n} \times (\vec{n} \times \vec{h})$
(`arxiv_v2.tex:224-226`, `eq: LLG equation`). -/
def llgRHS (γ : ℝ) (nVec hVec : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -(nVec ⨯₃ hVec) + γ • (nVec ⨯₃ (nVec ⨯₃ hVec))

theorem llgRHS_def (γ : ℝ) (nVec hVec : Fin 3 → ℝ) :
    llgRHS γ nVec hVec = -(nVec ⨯₃ hVec) + γ • (nVec ⨯₃ (nVec ⨯₃ hVec)) := by
  rfl

/-- The momentum-space extended Hubbard interaction potential
$v(\mathbf{q}) = U + 2V (\cos q_x + \cos q_y)$ (`arxiv_v2.tex:246`). -/
noncomputable def extendedHubbardPotential (U V : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  U + 2 * V * (Real.cos (q 0) + Real.cos (q 1))

theorem extendedHubbardPotential_def (U V : ℝ) (q : Fin 2 → ℝ) :
    extendedHubbardPotential U V q = U + 2 * V * (Real.cos (q 0) + Real.cos (q 1)) := by
  rfl

/-- The isotropic small-$q$ quadratic radial profile
$v_{\mathrm{iso}}(q) = U + 4V - V q^2$ of the extended Hubbard interaction
$U + 2V(\cos q_x + \cos q_y) = U + 4V - V(q_x^2 + q_y^2) + O(q^4)$
(`arxiv_v2.tex:181, 246, 253`). -/
def extendedHubbardIsotropicProfile (U V q : ℝ) : ℝ :=
  U + 4 * V - V * q ^ 2

theorem extendedHubbardIsotropicProfile_def (U V q : ℝ) :
    extendedHubbardIsotropicProfile U V q = U + 4 * V - V * q ^ 2 := by
  rfl

end MassiveDiracLLG

end Papers.arxiv_2511_11394
