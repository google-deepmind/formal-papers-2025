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

public import PaperLib.LinearAlgebra.QuantumInformation.FermionicFock
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_11394.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Metriplectic Hartree-Fock Flow, Grassmannian Geometry, and Lyapunov Energy Dissipation

This module formalizes the analytical derivations of Paragraphs 2, 3, and 4 of Bruno Mera and
Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath*
(`arXiv:2511.11394v2`, lines 56–134):

1. **Grassmannian tangent projection $\Pi_P(X) = [P, [P, X]]$**: expansion in terms of $P$ and
   $Q = 1 - P$ (`eq: metriplectic`, `arxiv_v2.tex:122`), idempotence $\Pi_P^2 = \Pi_P$,
   tangency $P \Pi_P(X) + \Pi_P(X) P = \Pi_P(X)$ to the Grassmannian manifold $P^2 = P$,
   Hermiticity preservation, orthogonal projection onto $T_P\mathrm{Gr}$ ($\Pi_P(X) \in
   T_P\mathrm{Gr}$, $\Pi_P(Y) = Y$ for $Y \in T_P\mathrm{Gr}$, and Hilbert-Schmidt orthogonality
   $\mathrm{tr}((X - \Pi_P(X)) Y) = 0$), trace-zero conservation of particle number,
   Hilbert-Schmidt self-adjointness
   $\mathrm{tr}(X \Pi_P(Y)) = -\mathrm{tr}([P, X][P, Y]) = \mathrm{tr}(\Pi_P(X) Y)$,
   and $\mathrm{tr}(X \Pi_P(X)) = \mathrm{tr}(\Pi_P(X)^2)$.
2. **Ohmic bath spectral density Markovian cutoff limit**: positivity of
   $J(\omega) = \eta \omega e^{-\omega/\omega_c}$ for $\eta, \omega > 0$ and the
   $\omega_c \to \infty$ Markovian limit $J(\omega) \to \eta \omega$ both for the scalar density
   and entrywise for the superoperator $J(\omega)(X) = \eta \omega e^{-\omega/\omega_c} X$
   (`arxiv_v2.tex:107-109`).
3. **Hartree-Fock mean-field potential, energy, and gradient**: trace symmetry
   $\mathrm{tr}(V(P) Q) = \mathrm{tr}(V(Q) P)$ under fermionic exchange symmetry
   $v_{ijkl} = v_{jilk}$, Hermiticity of $V(P)$ and $\frac{\partial H_S}{\partial P} = T + V(P)$,
   reality of the Hartree-Fock energy $H_S(P)$, rigorous time-derivative formula
   $\frac{d}{dt} H_S(P(t)) = \mathrm{tr}\big[\frac{\partial H_S}{\partial P} \frac{dP}{dt}\big]$
   and directional derivative $\left.\frac{d}{ds}\right|_{s=0} H_S(P + sX) =
   \mathrm{tr}[(T + V(P)) X]$, and equivalence of time-dependent Hartree-Fock (`eq:tdHF`) with
   Hamiltonian flow (`eq:hamflow`).
4. **Metriplectic flow conservation laws, tangency, and Lyapunov monotonic dissipation**:
   Hermiticity and Grassmannian tangency of the metriplectic vector field
   $i[P, H] - \gamma [P, [P, H]]$, instantaneous and global particle-number conservation
   $\frac{d}{dt}\mathrm{tr}(P(t)) = 0$ and $\mathrm{tr}(P(b)) = \mathrm{tr}(P(a))$,
   instantaneous preservation of idempotency $\frac{d}{dt}(P(t)^2 - P(t)) = 0$, conservative
   Hamiltonian energy conservation $\mathrm{tr}(H \cdot i[P, H]) = 0$, the Lyapunov dissipation
   identity $\frac{dH_S}{dt} = -\gamma \mathrm{tr}\big(\Pi_P(\frac{\partial H_S}{\partial P})^2
   \big) \le 0$ (`eq: Lyapunov`, `arxiv_v2.tex:127-130`), global monotonicity (`AntitoneOn`) of
   $H_S(P(t))$ along metriplectic trajectories, and characterization of the Hartree-Fock critical
   set $\Pi_P(H) = 0 \iff [P, H] = 0$ (`arxiv_v2.tex:132-134`).
5. **Second-quantized Fock-space link**: microscopic fermionic Hamiltonian $\widehat{H}_S$
   (`eq: microscopic model`, `arxiv_v2.tex:60-61`), equivalence between rank-$r$ Slater
   projectors and single-particle density matrices $P_{ij} = \langle c_j^\dagger c_i \rangle$ of
   Slater determinants (`arxiv_v2.tex:79-80`), and exact identity
   $\langle \Psi, \widehat{H}_S \Psi \rangle = H_S(P)$ via Wick's theorem (`arxiv_v2.tex:94`).

## Main declarations

- `Papers.«arxiv-2511.11394».grassmannianProj_eq_complProjector_mul_add`:
  $\Pi_P(X) = (1 - P) X P + P X (1 - P)$ for idempotent $P$.
- `Papers.«arxiv-2511.11394».grassmannianProj_idem`: $\Pi_P(\Pi_P(X)) = \Pi_P(X)$.
- `Papers.«arxiv-2511.11394».grassmannianProj_mem_tangentSpace`,
  `Papers.«arxiv-2511.11394».grassmannianProj_eq_self_of_mem_tangentSpace`,
  `Papers.«arxiv-2511.11394».trace_sub_grassmannianProj_mul_eq_zero`:
  $\Pi_P$ is the Hilbert-Schmidt orthogonal projection onto $T_P\mathrm{Gr}$.
- `Papers.«arxiv-2511.11394».tendsto_ohmicSpectralDensity_atTop`,
  `Papers.«arxiv-2511.11394».tendsto_ohmicSpectralSuperoperator_apply_atTop`:
  Markovian limit $\omega_c \to \infty$ of the Ohmic bath spectral density.
- `Papers.«arxiv-2511.11394».trace_mul_grassmannianProj_eq_trace_sq`:
  $\mathrm{tr}(X \Pi_P(X)) = \mathrm{tr}(\Pi_P(X)^2)$.
- `Papers.«arxiv-2511.11394».hasDerivAt_hartreeFockEnergy`,
  `Papers.«arxiv-2511.11394».hasDerivAt_hartreeFockEnergy_line`:
  $\frac{d}{dt} H_S(P(t)) = \mathrm{tr}[(T + V(P(t))) \dot{P}(t)]$ and directional derivative.
- `Papers.«arxiv-2511.11394».tdhf_iff_hamiltonianFlow`:
  equivalence between $i\dot{P} = [T + V(P), P]$ (`eq:tdHF`) and
  $\dot{P} = i[P, \frac{\partial H_S}{\partial P}]$ (`eq:hamflow`).
- `Papers.«arxiv-2511.11394».trace_const_along_metriplecticFlow`,
  `Papers.«arxiv-2511.11394».hasDerivAt_sq_sub_self_along_metriplecticFlow`:
  particle-number conservation and Slater idempotency tangency along trajectories.
- `Papers.«arxiv-2511.11394».hasDerivAt_hartreeFockEnergyReal_along_metriplecticFlow`,
  `Papers.«arxiv-2511.11394».antitoneOn_hartreeFockEnergyReal_along_metriplecticFlow`:
  instantaneous and global (`AntitoneOn`) Lyapunov energy dissipation (`eq: Lyapunov`).
- `Papers.«arxiv-2511.11394».grassmannianProj_eq_zero_iff_matrixComm_eq_zero`:
  $\Pi_P(X) = 0 \iff [P, X] = 0$ for idempotent $P$.
- `Papers.«arxiv-2511.11394».dissipation_eq_zero_iff_mem_hartreeFockCriticalSet`:
  vanishing dissipation characterizes the Hartree-Fock critical set $[P, H(P)] = 0$.
- `Papers.«arxiv-2511.11394».secondQuantizedSystemHamiltonian`,
  `Papers.«arxiv-2511.11394».isRankSlaterProjector_iff_exists_slaterDet`,
  `Papers.«arxiv-2511.11394».expectation_secondQuantizedSystemHamiltonian_slaterDet`:
  second-quantized Fock-space Hamiltonian and Slater-determinant Hartree-Fock energy identity.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex Finset

/-! ### 1. Grassmannian Tangent Space Projection $\Pi_P(X) = [P, [P, X]]$ -/

section GrassmannianProjectionRing

variable {n R : Type*} [Fintype n] [Ring R]

/-- Algebraic expansion of the double commutator:
$\Pi_P(X) = [P, [P, X]] = P^2 X + X P^2 - 2 P X P$. -/
theorem grassmannianProj_eq_mul_add_sub (P X : Matrix n n R) :
    grassmannianProj P X = P * P * X + X * (P * P) - P * X * P - P * X * P := by
  rw [grassmannianProj_def, matrixComm_def, matrixComm_def]
  noncomm_ring

theorem matrixComm_add_right (A B C : Matrix n n R) :
    matrixComm A (B + C) = matrixComm A B + matrixComm A C := by
  rw [matrixComm_def, matrixComm_def, matrixComm_def]
  noncomm_ring

theorem matrixComm_sub_right (A B C : Matrix n n R) :
    matrixComm A (B - C) = matrixComm A B - matrixComm A C := by
  rw [matrixComm_def, matrixComm_def, matrixComm_def]
  noncomm_ring

theorem grassmannianProj_add (P X Y : Matrix n n R) :
    grassmannianProj P (X + Y) = grassmannianProj P X + grassmannianProj P Y := by
  rw [grassmannianProj_def, grassmannianProj_def, grassmannianProj_def,
    matrixComm_add_right, matrixComm_add_right]

theorem grassmannianProj_sub (P X Y : Matrix n n R) :
    grassmannianProj P (X - Y) = grassmannianProj P X - grassmannianProj P Y := by
  rw [grassmannianProj_def, grassmannianProj_def, grassmannianProj_def,
    matrixComm_sub_right, matrixComm_sub_right]

theorem matrixComm_neg_right (A B : Matrix n n R) :
    matrixComm A (-B) = -matrixComm A B := by
  rw [matrixComm_def, matrixComm_def]
  noncomm_ring

theorem matrixComm_smul_right {S : Type*} [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] [SMulCommClass S R R] (c : S) (A B : Matrix n n R) :
    matrixComm A (c • B) = c • matrixComm A B := by
  rw [matrixComm_def, matrixComm_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem grassmannianProj_neg_right (P X : Matrix n n R) :
    grassmannianProj P (-X) = -grassmannianProj P X := by
  rw [grassmannianProj_def, grassmannianProj_def, matrixComm_neg_right, matrixComm_neg_right]

theorem grassmannianProj_smul_right {S : Type*} [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] [SMulCommClass S R R] (c : S) (P X : Matrix n n R) :
    grassmannianProj P (c • X) = c • grassmannianProj P X := by
  rw [grassmannianProj_def, grassmannianProj_def, matrixComm_smul_right, matrixComm_smul_right]

/-- For an idempotent matrix $P^2 = P$, $\Pi_P(X) = P X + X P - 2 P X P$. -/
theorem grassmannianProj_eq_of_isIdempotentElem {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    grassmannianProj P X = P * X + X * P - P * X * P - P * X * P := by
  rw [grassmannianProj_eq_mul_add_sub, hP.eq]

/-- For an idempotent matrix $P^2 = P$, the Grassmannian tangent projection decomposes into
off-diagonal blocks as $\Pi_P(X) = (1 - P) X P + P X (1 - P)$ (`arxiv_v2.tex:122`). -/
theorem grassmannianProj_eq_complProjector_mul_add [DecidableEq n] {P : Matrix n n R}
    (hP : IsIdempotentElem P) (X : Matrix n n R) :
    grassmannianProj P X = complProjector P * X * P + P * X * complProjector P := by
  rw [grassmannianProj_eq_of_isIdempotentElem hP, complProjector_def]
  noncomm_ring

/-- For an idempotent matrix $P^2 = P$, $P(1 - P) = 0$. -/
theorem mul_complProjector_of_isIdempotentElem [DecidableEq n] {P : Matrix n n R}
    (hP : IsIdempotentElem P) :
    P * complProjector P = 0 := by
  rw [complProjector_def, mul_sub, mul_one, hP.eq, sub_self]

/-- For an idempotent matrix $P^2 = P$, $(1 - P)P = 0$. -/
theorem complProjector_mul_of_isIdempotentElem [DecidableEq n] {P : Matrix n n R}
    (hP : IsIdempotentElem P) :
    complProjector P * P = 0 := by
  rw [complProjector_def, sub_mul, one_mul, hP.eq, sub_self]

/-- If $P$ is idempotent ($P^2 = P$), then its complementary projector $Q = 1 - P$ is also
idempotent ($Q^2 = Q$) and orthogonal to $P$ (`arxiv_v2.tex:122`). -/
theorem isIdempotentElem_complProjector [DecidableEq n] {P : Matrix n n R}
    (hP : IsIdempotentElem P) :
    IsIdempotentElem (complProjector P) ∧
      P * complProjector P = 0 ∧ complProjector P * P = 0 := by
  refine ⟨?_, mul_complProjector_of_isIdempotentElem hP,
    complProjector_mul_of_isIdempotentElem hP⟩
  change complProjector P * complProjector P = complProjector P
  rw [complProjector_def, sub_mul, one_mul, mul_sub, mul_one, hP.eq, sub_self, sub_zero]

/-- For an idempotent matrix $P$, $P [P, X] P = 0$. -/
theorem mul_matrixComm_mul_of_isIdempotentElem {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    P * matrixComm P X * P = 0 := by
  calc
    P * matrixComm P X * P = (P * P) * X * P - P * X * (P * P) := by
      rw [matrixComm_def]
      noncomm_ring
    _ = 0 := by
      rw [hP.eq, sub_self]

/-- Tangency of a commutator $[P, X]$ to the Grassmannian at an idempotent $P$:
$P [P, X] + [P, X] P = [P, X]$. -/
theorem mul_matrixComm_add_matrixComm_mul {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    P * matrixComm P X + matrixComm P X * P = matrixComm P X := by
  calc
    P * matrixComm P X + matrixComm P X * P = (P * P) * X - X * (P * P) := by
      rw [matrixComm_def]
      noncomm_ring
    _ = matrixComm P X := by
      rw [hP.eq, matrixComm_def]

/-- For an idempotent matrix $P$, $[P, \Pi_P(X)] = [P, X]$. -/
theorem matrixComm_grassmannianProj {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    matrixComm P (grassmannianProj P X) = matrixComm P X := by
  calc
    matrixComm P (grassmannianProj P X)
      = (P * P) * X + P * X * P - (P * P) * X * P - (P * P) * X * P -
          P * X * P - X * (P * P) + P * X * (P * P) + P * X * (P * P) := by
      rw [grassmannianProj_eq_of_isIdempotentElem hP, matrixComm_def]
      noncomm_ring
    _ = matrixComm P X := by
      rw [hP.eq, matrixComm_def]
      noncomm_ring

/-- The Grassmannian tangent projection $\Pi_P(X) = [P, [P, X]]$ is idempotent as a
superoperator: $\Pi_P(\Pi_P(X)) = \Pi_P(X)$ (`arxiv_v2.tex:122-125`). -/
theorem grassmannianProj_idem {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    grassmannianProj P (grassmannianProj P X) = grassmannianProj P X := by
  rw [grassmannianProj_def P (grassmannianProj P X), matrixComm_grassmannianProj hP,
    ← grassmannianProj_def]

/-- For an idempotent matrix $P$, $\Pi_P(X)$ satisfies the linearized idempotency (Grassmannian
tangent space) equation $P \Pi_P(X) + \Pi_P(X) P = \Pi_P(X)$ (`arxiv_v2.tex:122-125`). -/
theorem mul_grassmannianProj_add_grassmannianProj_mul {P : Matrix n n R}
    (hP : IsIdempotentElem P) (X : Matrix n n R) :
    P * grassmannianProj P X + grassmannianProj P X * P = grassmannianProj P X := by
  rw [grassmannianProj_def]
  exact mul_matrixComm_add_matrixComm_mul hP (matrixComm P X)

/-- If $P$ is idempotent ($P^2 = P$) and $Y$ satisfies the linearized Grassmannian tangent
equation $P Y + Y P = Y$, then its diagonal block vanishes: $P Y P = 0$. -/
theorem mul_mul_eq_zero_of_mul_add_mul_eq {P Y : Matrix n n R} (hP : IsIdempotentElem P)
    (hY : P * Y + Y * P = Y) :
    P * Y * P = 0 := by
  have h1 : P * (P * Y + Y * P) = P * Y := congr_arg (P * ·) hY
  rw [mul_add, ← mul_assoc, ← mul_assoc, hP.eq] at h1
  exact add_left_cancel (h1.trans (add_zero (P * Y)).symm)

/-- For an idempotent matrix $P$, the Grassmannian projection $\Pi_P$ acts as the identity on
every matrix satisfying the tangent equation $P Y + Y P = Y$. -/
theorem grassmannianProj_eq_self_of_mul_add_mul_eq {P Y : Matrix n n R} (hP : IsIdempotentElem P)
    (hY : P * Y + Y * P = Y) :
    grassmannianProj P Y = Y := by
  rw [grassmannianProj_eq_of_isIdempotentElem hP, hY,
    mul_mul_eq_zero_of_mul_add_mul_eq hP hY, sub_zero, sub_zero]

/-- For an idempotent matrix $P$, $\Pi_P(X) = 0$ if and only if $[P, X] = 0$
(`arxiv_v2.tex:133`). -/
theorem grassmannianProj_eq_zero_iff_matrixComm_eq_zero {P : Matrix n n R}
    (hP : IsIdempotentElem P) (X : Matrix n n R) :
    grassmannianProj P X = 0 ↔ matrixComm P X = 0 := by
  constructor
  · intro h
    rw [← matrixComm_grassmannianProj hP X, h, matrixComm_zero_right]
  · intro h
    rw [grassmannianProj_def, h, matrixComm_zero_right]

end GrassmannianProjectionRing

section GrassmannianProjectionTrace

variable {n R : Type*} [Fintype n] [CommRing R]

/-- The trace of any matrix commutator vanishes: $\mathrm{tr}([A, B]) = 0$. -/
@[simp]
theorem trace_matrixComm (A B : Matrix n n R) :
    (matrixComm A B).trace = 0 := by
  rw [matrixComm_def, trace_sub, trace_mul_comm A B, sub_self]

/-- The trace of the Grassmannian tangent projection vanishes: $\mathrm{tr}(\Pi_P(X)) = 0$. -/
@[simp]
theorem trace_grassmannianProj (P X : Matrix n n R) :
    (grassmannianProj P X).trace = 0 := by
  rw [grassmannianProj_def, trace_matrixComm]

/-- For any matrices $A, B$, $\mathrm{tr}(A [B, A]) = 0$. -/
@[simp]
theorem trace_mul_matrixComm_self (A B : Matrix n n R) :
    (A * matrixComm B A).trace = 0 := by
  rw [matrixComm_def, mul_sub, trace_sub, ← mul_assoc, trace_mul_comm (A * B) A, sub_self]

/-- Integration-by-parts identity for matrix commutators under the trace:
$\mathrm{tr}(X [P, Y]) = -\mathrm{tr}([P, X] Y)$. -/
theorem trace_mul_matrixComm (P X Y : Matrix n n R) :
    (X * matrixComm P Y).trace = -(matrixComm P X * Y).trace := by
  rw [matrixComm_def, matrixComm_def, mul_sub, sub_mul, trace_sub, trace_sub,
    ← mul_assoc X P Y, ← mul_assoc X Y P, trace_mul_comm (X * Y) P, ← mul_assoc P X Y, neg_sub]

/-- The trace pairing $\mathrm{tr}(X \Pi_P(Y))$ equals $-\mathrm{tr}([P, X][P, Y])$. -/
theorem trace_mul_grassmannianProj_eq_neg_trace_matrixComm_mul (P X Y : Matrix n n R) :
    (X * grassmannianProj P Y).trace = -(matrixComm P X * matrixComm P Y).trace := by
  rw [grassmannianProj_def, trace_mul_matrixComm]

/-- Hilbert-Schmidt symmetry of the Grassmannian tangent projection:
$\mathrm{tr}(X \Pi_P(Y)) = \mathrm{tr}(\Pi_P(X) Y)$. -/
theorem trace_mul_grassmannianProj_comm (P X Y : Matrix n n R) :
    (X * grassmannianProj P Y).trace = (grassmannianProj P X * Y).trace := by
  rw [trace_mul_grassmannianProj_eq_neg_trace_matrixComm_mul,
    trace_mul_comm (grassmannianProj P X) Y,
    trace_mul_grassmannianProj_eq_neg_trace_matrixComm_mul,
    trace_mul_comm (matrixComm P Y) (matrixComm P X)]

/-- Key Lyapunov trace identity (`arxiv_v2.tex:128-130`, `eq: Lyapunov`): for an idempotent
matrix $P$, $\mathrm{tr}(X \Pi_P(X)) = \mathrm{tr}(\Pi_P(X)^2)$. -/
theorem trace_mul_grassmannianProj_eq_trace_sq {P : Matrix n n R} (hP : IsIdempotentElem P)
    (X : Matrix n n R) :
    (X * grassmannianProj P X).trace = (grassmannianProj P X * grassmannianProj P X).trace := by
  rw [trace_mul_grassmannianProj_comm P (grassmannianProj P X) X,
    grassmannianProj_idem hP, trace_mul_comm]

/-- Hilbert-Schmidt orthogonality of the projection residual $X - \Pi_P(X)$ to every matrix
satisfying the Grassmannian tangent equation $P Y + Y P = Y$:
$\mathrm{tr}((X - \Pi_P(X)) Y) = 0$. -/
theorem trace_sub_grassmannianProj_mul_eq_zero {P Y : Matrix n n R} (hP : IsIdempotentElem P)
    (hY : P * Y + Y * P = Y) (X : Matrix n n R) :
    ((X - grassmannianProj P X) * Y).trace = 0 := by
  rw [sub_mul, trace_sub, ← trace_mul_grassmannianProj_comm,
    grassmannianProj_eq_self_of_mul_add_mul_eq hP hY, sub_self]

end GrassmannianProjectionTrace

section GrassmannianProjectionComplex

variable {n : Type*} [Fintype n]

/-- If $P$ is a Slater projector, then its complementary projector $Q = 1 - P$ is also a
Slater projector (`arxiv_v2.tex:122`). -/
theorem isSlaterProjector_complProjector [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) :
    IsSlaterProjector (complProjector P) := by
  rw [isSlaterProjector_iff] at hP ⊢
  refine ⟨?_, (isIdempotentElem_complProjector hP.2).1⟩
  rw [IsHermitian, complProjector_def, conjTranspose_sub, conjTranspose_one, hP.1.eq]

/-- Conjugate transpose of a matrix commutator: $([A, B])^\dagger = -[A^\dagger, B^\dagger]$. -/
theorem conjTranspose_matrixComm (A B : Matrix n n ℂ) :
    (matrixComm A B)ᴴ = -matrixComm Aᴴ Bᴴ := by
  rw [matrixComm_def, matrixComm_def, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, neg_sub]

/-- Conjugate transpose of the Grassmannian tangent projection:
$(\Pi_P(X))^\dagger = \Pi_{P^\dagger}(X^\dagger)$. -/
theorem conjTranspose_grassmannianProj (P X : Matrix n n ℂ) :
    (grassmannianProj P X)ᴴ = grassmannianProj Pᴴ Xᴴ := by
  rw [grassmannianProj_def, grassmannianProj_def, matrixComm_def, matrixComm_def,
    matrixComm_def, matrixComm_def]
  simp only [conjTranspose_sub, conjTranspose_mul]
  noncomm_ring

/-- If $P$ and $X$ are Hermitian, then $\Pi_P(X) = [P, [P, X]]$ is Hermitian. -/
theorem isHermitian_grassmannianProj {P X : Matrix n n ℂ} (hP : P.IsHermitian)
    (hX : X.IsHermitian) :
    (grassmannianProj P X).IsHermitian := by
  rw [IsHermitian, conjTranspose_grassmannianProj, hP.eq, hX.eq]

/-- For a Slater projector $P$ and a Hermitian operator $X$, the projection $\Pi_P(X)$ belongs
to the Grassmannian tangent space $T_P\mathrm{Gr}$. -/
theorem grassmannianProj_mem_tangentSpace {P X : Matrix n n ℂ} (hP : IsSlaterProjector P)
    (hX : X.IsHermitian) :
    grassmannianProj P X ∈ grassmannianTangentSpace P := by
  rw [mem_grassmannianTangentSpace_iff]
  exact ⟨isHermitian_grassmannianProj hP.isHermitian hX,
    mul_grassmannianProj_add_grassmannianProj_mul hP.isIdempotentElem X⟩

/-- For an idempotent matrix $P$, $\Pi_P$ fixes every tangent vector $Y \in T_P\mathrm{Gr}$. -/
theorem grassmannianProj_eq_self_of_mem_tangentSpace {P Y : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (hY : Y ∈ grassmannianTangentSpace P) :
    grassmannianProj P Y = Y :=
  grassmannianProj_eq_self_of_mul_add_mul_eq hP ((mem_grassmannianTangentSpace_iff P Y).mp hY).2

/-- For an idempotent matrix $P$, the projection residual $X - \Pi_P(X)$ is Hilbert-Schmidt
orthogonal to every tangent vector $Y \in T_P\mathrm{Gr}$. -/
theorem trace_sub_grassmannianProj_mul_eq_zero_of_mem_tangentSpace {P Y : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (hY : Y ∈ grassmannianTangentSpace P) (X : Matrix n n ℂ) :
    ((X - grassmannianProj P X) * Y).trace = 0 :=
  trace_sub_grassmannianProj_mul_eq_zero hP ((mem_grassmannianTangentSpace_iff P Y).mp hY).2 X

/-- If $P$ and $H$ are Hermitian, then the Hamiltonian flow vector field $i[P, H]$ is
Hermitian. -/
theorem isHermitian_hamiltonianFlowRHS {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : P.IsHermitian) :
    (hamiltonianFlowRHS H P).IsHermitian := by
  rw [IsHermitian, hamiltonianFlowRHS_def, conjTranspose_smul, conjTranspose_matrixComm,
    hP.eq, hH.eq, star_def, conj_I, neg_smul, smul_neg, neg_neg]

/-- If $P$ and $H$ are Hermitian, then the metriplectic flow vector field
$i[P, H] - \gamma [P, [P, H]]$ is Hermitian (`arxiv_v2.tex:122-125`). -/
theorem isHermitian_metriplecticFlowRHS (γ : ℝ) {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : P.IsHermitian) :
    (metriplecticFlowRHS γ H P).IsHermitian := by
  rw [IsHermitian, metriplecticFlowRHS_def, conjTranspose_sub, ← hamiltonianFlowRHS_def,
    (isHermitian_hamiltonianFlowRHS hH hP).eq, conjTranspose_smul,
    (isHermitian_grassmannianProj hP hH).eq, star_def, conj_ofReal]

/-- The conservative Hamiltonian flow preserves particle number: $\mathrm{tr}(i[P, H]) = 0$. -/
@[simp]
theorem trace_hamiltonianFlowRHS (H P : Matrix n n ℂ) :
    (hamiltonianFlowRHS H P).trace = 0 := by
  rw [hamiltonianFlowRHS_def, trace_smul, trace_matrixComm, smul_zero]

/-- The metriplectic flow preserves particle number:
$\mathrm{tr}(i[P, H] - \gamma [P, [P, H]]) = 0$ (`arxiv_v2.tex:124-125`). -/
@[simp]
theorem trace_metriplecticFlowRHS (γ : ℝ) (H P : Matrix n n ℂ) :
    (metriplecticFlowRHS γ H P).trace = 0 := by
  rw [metriplecticFlowRHS_def, trace_sub, trace_smul, trace_matrixComm,
    trace_smul, trace_grassmannianProj, smul_zero, smul_zero, sub_self]

end GrassmannianProjectionComplex

/-! ### 2. Ohmic Bath Spectral Density and Markovian Cutoff Limit -/

section OhmicBathLimit

/-- For positive dissipation strength $\eta > 0$ and frequency $\omega > 0$, the Ohmic bath
spectral density $J(\omega) = \eta \omega e^{-\omega/\omega_c}$ is strictly positive. -/
theorem ohmicSpectralDensity_pos {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) (ωc : ℝ) :
    0 < ohmicSpectralDensity η ωc ω := by
  rw [ohmicSpectralDensity_def]
  exact mul_pos (mul_pos hη hω) (Real.exp_pos _)

/-- In the Markovian cutoff limit $\omega_c \to \infty$, the Ohmic bath spectral density
$J(\omega) = \eta \omega e^{-\omega/\omega_c}$ converges to the linear Ohmic profile
$\eta \omega$. -/
theorem tendsto_ohmicSpectralDensity_atTop (η ω : ℝ) :
    Filter.Tendsto (fun ωc ↦ ohmicSpectralDensity η ωc ω) Filter.atTop (nhds (η * ω)) := by
  have hdiv : Filter.Tendsto (fun ωc : ℝ ↦ -ω / ωc) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hexp : Filter.Tendsto (fun ωc : ℝ ↦ Real.exp (-ω / ωc)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
  simpa [ohmicSpectralDensity_def] using hexp.const_mul (η * ω)

/-- Entrywise Markovian cutoff limit of the Ohmic bath spectral superoperator: as
$\omega_c \to \infty$, $J(\omega)(X)_{ij} = \eta \omega e^{-\omega/\omega_c} X_{ij}$ converges
to $\eta \omega X_{ij}$. -/
theorem tendsto_ohmicSpectralSuperoperator_apply_atTop {n : Type*} (η ω : ℝ)
    (X : Matrix n n ℂ) (i j : n) :
    Filter.Tendsto (fun ωc ↦ ohmicSpectralSuperoperator η ωc ω X i j)
      Filter.atTop (nhds (((η * ω : ℝ) : ℂ) * X i j)) := by
  have h1 :
      Filter.Tendsto (fun ωc : ℝ ↦ (ohmicSpectralDensity η ωc ω : ℂ))
        Filter.atTop (nhds ((η * ω : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (η * ω)).comp (tendsto_ohmicSpectralDensity_atTop η ω)
  simpa [ohmicSpectralSuperoperator_apply, Matrix.smul_apply, smul_eq_mul] using
    h1.mul_const (X i j)

end OhmicBathLimit

/-! ### 3. Hartree-Fock Mean-Field Potential, Energy, and Gradient -/

section HartreeFockGradient

variable {n : Type*} [Fintype n]

private theorem trace_eq_sum {R : Type*} [AddCommMonoid R] (A : Matrix n n R) :
    A.trace = ∑ i : n, A i i :=
  rfl

private theorem trace_mul_eq_sum {R : Type*} [NonUnitalNonAssocSemiring R]
    (A B : Matrix n n R) :
    (A * B).trace = ∑ i : n, ∑ j : n, A i j * B j i := by
  rw [trace_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_apply

/-- Linearity of the Hartree-Fock mean-field potential $V(P)$ in $P$: addition. -/
theorem meanFieldPotential_add (v : n → n → n → n → ℂ) (P Q : Matrix n n ℂ) :
    meanFieldPotential v (P + Q) = meanFieldPotential v P + meanFieldPotential v Q := by
  ext i k
  simp [meanFieldPotential_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of the Hartree-Fock mean-field potential $V(P)$ in $P$: scalar multiplication. -/
theorem meanFieldPotential_smul (v : n → n → n → n → ℂ) (c : ℂ) (P : Matrix n n ℂ) :
    meanFieldPotential v (c • P) = c • meanFieldPotential v P := by
  ext i k
  change meanFieldPotential v (c • P) i k = c * meanFieldPotential v P i k
  rw [meanFieldPotential_apply, meanFieldPotential_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change (v i j k l - v i j l k) * (c * P l j) = c * ((v i j k l - v i j l k) * P l j)
  ring

/-- Under two-body exchange symmetry $v_{ijkl} = v_{jilk}$, the mean-field potential $V$ is
symmetric with respect to the trace pairing: $\mathrm{tr}(V(P) Q) = \mathrm{tr}(V(Q) P)$. -/
theorem trace_meanFieldPotential_mul_comm {v : n → n → n → n → ℂ}
    (hv : IsExchangeSymmetric v) (P Q : Matrix n n ℂ) :
    (meanFieldPotential v P * Q).trace = (meanFieldPotential v Q * P).trace := by
  rw [isExchangeSymmetric_iff] at hv
  have h_expand (A B : Matrix n n ℂ) :
      (meanFieldPotential v A * B).trace =
        ∑ i : n, ∑ k : n, ∑ j : n, ∑ l : n,
          (v i j k l - v i j l k) * A l j * B k i := by
    rw [trace_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [meanFieldPotential_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
  rw [h_expand P Q, h_expand Q P]
  have h1 :
      (∑ i : n, ∑ k : n, ∑ j : n, ∑ l : n,
        (v i j k l - v i j l k) * P l j * Q k i) =
      ∑ i : n, ∑ j : n, ∑ l : n, ∑ k : n,
        (v i j k l - v i j l k) * P l j * Q k i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hv i j k l, hv i j l k]
  ring

/-- Under two-body exchange symmetry $v_{ijkl} = v_{jilk}$ and Hermiticity
$\overline{v_{ijkl}} = v_{klij}$, the mean-field potential $V(P)$ is Hermitian whenever $P$ is
Hermitian (`arxiv_v2.tex:85-89`). -/
theorem isHermitian_meanFieldPotential {v : n → n → n → n → ℂ}
    (hv_ex : IsExchangeSymmetric v) (hv_herm : IsHermitianInteraction v)
    {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (meanFieldPotential v P).IsHermitian := by
  rw [isExchangeSymmetric_iff] at hv_ex
  rw [isHermitianInteraction_iff] at hv_herm
  ext i k
  change star (meanFieldPotential v P k i) = meanFieldPotential v P i k
  rw [meanFieldPotential_apply, meanFieldPotential_apply, star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hPjl : star (P j l) = P l j := by
    simpa [conjTranspose_apply] using congr_fun (congr_fun hP.eq l) j
  rw [star_mul', star_sub, hv_herm k l i j, hv_herm k l j i, hv_ex j i k l, hPjl]

/-- The single-particle Hartree-Fock Hamiltonian $\frac{\partial H_S}{\partial P} = T + V(P)$ is
Hermitian whenever $T$ and $P$ are Hermitian and $v$ satisfies exchange symmetry and
Hermiticity (`arxiv_v2.tex:95`). -/
theorem isHermitian_hartreeFockHamiltonian {T : Matrix n n ℂ} (hT : T.IsHermitian)
    {v : n → n → n → n → ℂ} (hv_ex : IsExchangeSymmetric v)
    (hv_herm : IsHermitianInteraction v) {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (hartreeFockHamiltonian T v P).IsHermitian := by
  rw [hartreeFockHamiltonian_def]
  exact hT.add (isHermitian_meanFieldPotential hv_ex hv_herm hP)

/-- The trace of the product of two Hermitian matrices has zero imaginary part. -/
theorem im_trace_mul_of_isHermitian {A B : Matrix n n ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ((A * B).trace).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  calc
    (starRingEnd ℂ) (A * B).trace = (A * B)ᴴ.trace := (trace_conjTranspose (A * B)).symm
    _ = (Bᴴ * Aᴴ).trace := by rw [conjTranspose_mul]
    _ = (B * A).trace := by rw [hA.eq, hB.eq]
    _ = (A * B).trace := trace_mul_comm B A

/-- Under two-body exchange symmetry and Hermiticity, the Hartree-Fock energy $H_S(P)$ of a
Hermitian matrix $P$ is real ($\mathrm{Im}\,H_S(P) = 0$). -/
theorem im_hartreeFockEnergy_eq_zero {T : Matrix n n ℂ} (hT : T.IsHermitian)
    {v : n → n → n → n → ℂ} (hv_ex : IsExchangeSymmetric v)
    (hv_herm : IsHermitianInteraction v) {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    (hartreeFockEnergy T v P).im = 0 := by
  rw [hartreeFockEnergy_def]
  have hV : ((2⁻¹ : ℂ) • meanFieldPotential v P).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_meanFieldPotential hv_ex hv_herm hP).eq]
    simp
  exact im_trace_mul_of_isHermitian (hT.add hV) hP

/-- Under exchange symmetry $v_{ijkl} = v_{jilk}$, the time derivative of the Hartree-Fock
energy $H_S(P(t)) = \mathrm{tr}[(T + \frac{1}{2}V(P(t))) P(t)]$ along any differentiable matrix
trajectory $P : \mathbb{R} \to M_n(\mathbb{C})$ with derivative $\dot{P}(t) = P'$ is
$\mathrm{tr}\big[(T + V(P(t))) \dot{P}(t)\big] =
\mathrm{tr}\big[\frac{\partial H_S}{\partial P} \frac{dP}{dt}\big]$
(`arxiv_v2.tex:94-95, 127-129`, `eq: Lyapunov`). -/
theorem hasDerivAt_hartreeFockEnergy (T : Matrix n n ℂ) {v : n → n → n → n → ℂ}
    (hv : IsExchangeSymmetric v) (P : ℝ → Matrix n n ℂ) (P' : Matrix n n ℂ) (t : ℝ)
    (hP' : ∀ i j, HasDerivAt (fun s ↦ P s i j) (P' i j) t) :
    HasDerivAt (fun s ↦ hartreeFockEnergy T v (P s))
      ((hartreeFockHamiltonian T v (P t) * P').trace) t := by
  have hT_deriv :
      HasDerivAt (fun s ↦ (T * P s).trace) ((T * P').trace) t := by
    simp only [trace_mul_eq_sum]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hP' k i).const_mul (T i k)
  have hV_deriv :
      HasDerivAt (fun s ↦ (meanFieldPotential v (P s) * P s).trace)
        ((meanFieldPotential v P' * P t).trace +
          (meanFieldPotential v (P t) * P').trace) t := by
    simp only [trace_mul_eq_sum, meanFieldPotential_apply]
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hV_entry :
        HasDerivAt (fun s ↦ ∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P s l j)
          (∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P' l j) t :=
      HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun l _ ↦
        (hP' l j).const_mul (v i j k l - v i j l k)
    exact hV_entry.mul (hP' k i)
  have h_eq :
      (fun s ↦ hartreeFockEnergy T v (P s)) =
        fun s ↦ (T * P s).trace + (2⁻¹ : ℂ) * (meanFieldPotential v (P s) * P s).trace := by
    ext s
    rw [hartreeFockEnergy_def, add_mul, trace_add, smul_mul_assoc, trace_smul, smul_eq_mul]
  rw [h_eq]
  have h_comb := hT_deriv.add (hV_deriv.const_mul (2⁻¹ : ℂ))
  convert h_comb using 1
  rw [trace_meanFieldPotential_mul_comm hv P' (P t), hartreeFockHamiltonian_def,
    add_mul, trace_add]
  ring

/-- Directional derivative (trace-pairing gradient) of the Hartree-Fock energy along a linear
perturbation $s \mapsto P + s X$: under exchange symmetry $v_{ijkl} = v_{jilk}$,
$\left.\frac{d}{ds}\right|_{s=0} H_S(P + s X) = \mathrm{tr}\big[(T + V(P)) X\big]$. -/
theorem hasDerivAt_hartreeFockEnergy_line (T : Matrix n n ℂ) {v : n → n → n → n → ℂ}
    (hv : IsExchangeSymmetric v) (P X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ ↦ hartreeFockEnergy T v (P + (s : ℂ) • X))
      ((hartreeFockHamiltonian T v P * X).trace) 0 := by
  have hline : ∀ i j, HasDerivAt (fun s : ℝ ↦ (P + (s : ℂ) • X) i j) (X i j) 0 := fun i j ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * X i j) (X i j) (0 : ℝ) := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (X i j)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hmul.const_add (P i j)
  simpa using hasDerivAt_hartreeFockEnergy T hv (fun s : ℝ ↦ P + (s : ℂ) • X) X 0 hline

/-- Equivalence between the time-dependent Hartree-Fock equation
$i \dot{P} = [T + V(P), P]$ (`eq:tdHF`, `arxiv_v2.tex:84`) and the Hamiltonian flow equation
$\dot{P} = i \big[P, \frac{\partial H_S}{\partial P}\big]$ (`eq:hamflow`,
`arxiv_v2.tex:92`). -/
theorem tdhf_iff_hamiltonianFlow (T : Matrix n n ℂ) (v : n → n → n → n → ℂ)
    (P P' : Matrix n n ℂ) :
    I • P' = matrixComm (hartreeFockHamiltonian T v P) P ↔
      P' = hamiltonianFlowRHS (hartreeFockHamiltonian T v P) P := by
  rw [hamiltonianFlowRHS_def, matrixComm_skew (hartreeFockHamiltonian T v P) P]
  constructor
  · intro h
    calc
      P' = (-I * I) • P' := by simp
      _ = (-I) • (I • P') := mul_smul (-I) I P'
      _ = (-I) • (-matrixComm P (hartreeFockHamiltonian T v P)) := by rw [h]
      _ = I • matrixComm P (hartreeFockHamiltonian T v P) := by
        rw [smul_neg, neg_smul, neg_neg]
  · intro h
    rw [h, smul_smul, I_mul_I, neg_one_smul]

end HartreeFockGradient

/-! ### 4. Metriplectic Flow Conservation Laws, Tangency, and Lyapunov Dissipation -/

section MetriplecticLyapunov

variable {n : Type*} [Fintype n]

/-- Tangency of the conservative Hamiltonian flow vector field $i[P, H]$ to the Grassmannian
manifold $P^2 = P$. -/
theorem mul_hamiltonianFlowRHS_add_mul_eq {P : Matrix n n ℂ} (hP : IsIdempotentElem P)
    (H : Matrix n n ℂ) :
    P * hamiltonianFlowRHS H P + hamiltonianFlowRHS H P * P = hamiltonianFlowRHS H P := by
  rw [hamiltonianFlowRHS_def, mul_smul_comm, smul_mul_assoc, ← smul_add,
    mul_matrixComm_add_matrixComm_mul hP]

/-- Tangency of the metriplectic flow vector field $i[P, H] - \gamma [P, [P, H]]$ to the
Grassmannian manifold $P^2 = P$: if $P^2 = P$ and
$\dot{P} = \text{metriplecticFlowRHS }\gamma\ H\ P$,
then $\frac{d}{dt}(P^2 - P) = P \dot{P} + \dot{P} P - \dot{P} = 0$
(`arxiv_v2.tex:122-125`). -/
theorem mul_metriplecticFlowRHS_add_mul_eq (γ : ℝ) {P : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (H : Matrix n n ℂ) :
    P * metriplecticFlowRHS γ H P + metriplecticFlowRHS γ H P * P =
      metriplecticFlowRHS γ H P := by
  rw [metriplecticFlowRHS_def, ← hamiltonianFlowRHS_def, mul_sub, sub_mul,
    sub_add_sub_comm, mul_hamiltonianFlowRHS_add_mul_eq hP,
    mul_smul_comm, smul_mul_assoc, ← smul_add,
    mul_grassmannianProj_add_grassmannianProj_mul hP]

/-- The conservative Hamiltonian term $i[P, H]$ conserves energy along the flow:
$\mathrm{tr}(H \cdot i[P, H]) = 0$ (`arxiv_v2.tex:128-129`, `eq: Lyapunov`). -/
@[simp]
theorem trace_mul_hamiltonianFlowRHS (H P : Matrix n n ℂ) :
    (H * hamiltonianFlowRHS H P).trace = 0 := by
  rw [hamiltonianFlowRHS_def, mul_smul_comm, trace_smul, trace_mul_matrixComm_self, smul_zero]

/-- Fundamental Lyapunov trace identity (`arxiv_v2.tex:127-130`, `eq: Lyapunov`): for an
idempotent projector $P^2 = P$,
$\mathrm{tr}\big(H \cdot (i[P, H] - \gamma [P, [P, H]])\big) =
-\gamma\,\mathrm{tr}(\Pi_P(H)^2)$. -/
theorem trace_mul_metriplecticFlowRHS (γ : ℝ) {P : Matrix n n ℂ} (hP : IsIdempotentElem P)
    (H : Matrix n n ℂ) :
    (H * metriplecticFlowRHS γ H P).trace =
      -(γ : ℂ) * (grassmannianProj P H * grassmannianProj P H).trace := by
  rw [metriplecticFlowRHS_def, ← hamiltonianFlowRHS_def, mul_sub, trace_sub,
    trace_mul_hamiltonianFlowRHS, zero_sub, mul_smul_comm, trace_smul,
    trace_mul_grassmannianProj_eq_trace_sq hP, smul_eq_mul, neg_mul]

/-- For a Hermitian matrix $A \in M_n(\mathbb{C})$, $\mathrm{Re}\,\mathrm{tr}(A^2)$ equals the
Frobenius norm squared $\sum_{i,j} |A_{ij}|^2$. -/
theorem re_trace_mul_self_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A * A).trace).re = ∑ i : n, ∑ j : n, Complex.normSq (A i j) := by
  rw [trace_mul_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : A j i = star (A i j) := by
    simpa [conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
  rw [hji, ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re]

/-- For a Hermitian matrix $A \in M_n(\mathbb{C})$, $\mathrm{Im}\,\mathrm{tr}(A^2) = 0$. -/
theorem im_trace_mul_self_eq_zero_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((A * A).trace).im = 0 :=
  im_trace_mul_of_isHermitian hA hA

/-- For a Hermitian matrix $A \in M_n(\mathbb{C})$, $\mathrm{Re}\,\mathrm{tr}(A^2) \ge 0$. -/
theorem re_trace_mul_self_nonneg_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    0 ≤ ((A * A).trace).re := by
  rw [re_trace_mul_self_of_isHermitian hA]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)

/-- For a Hermitian matrix $A \in M_n(\mathbb{C})$, $\mathrm{Re}\,\mathrm{tr}(A^2) = 0$ if and
only if $A = 0$. -/
theorem re_trace_mul_self_eq_zero_iff_of_isHermitian {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    ((A * A).trace).re = 0 ↔ A = 0 := by
  rw [re_trace_mul_self_of_isHermitian hA,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j))]
  simp only [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg _),
    Complex.normSq_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩

/-- For an idempotent matrix $P$, the real part of the metriplectic trace pairing is
$\mathrm{Re}\,\mathrm{tr}(H \cdot \text{metriplecticFlowRHS }\gamma\ H\ P) =
-\gamma\,\mathrm{Re}\,\mathrm{tr}(\Pi_P(H)^2)$. -/
theorem re_trace_mul_metriplecticFlowRHS_eq (γ : ℝ) {P : Matrix n n ℂ}
    (hP : IsIdempotentElem P) (H : Matrix n n ℂ) :
    ((H * metriplecticFlowRHS γ H P).trace).re =
      -γ * ((grassmannianProj P H * grassmannianProj P H).trace).re := by
  rw [trace_mul_metriplecticFlowRHS γ hP H, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]

/-- Monotonic dissipation inequality (`arxiv_v2.tex:130`, `eq: Lyapunov`): for a Slater
projector $P$, a Hermitian matrix $H$, and dissipation rate $\gamma \ge 0$,
$\mathrm{Re}\,\mathrm{tr}(H \cdot \text{metriplecticFlowRHS }\gamma\ H\ P) \le 0$. -/
theorem re_trace_mul_metriplecticFlowRHS_nonpos {γ : ℝ} (hγ : 0 ≤ γ) {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    ((H * metriplecticFlowRHS γ H P).trace).re ≤ 0 := by
  rw [re_trace_mul_metriplecticFlowRHS_eq γ hP.isIdempotentElem H]
  have h_nonneg : 0 ≤ ((grassmannianProj P H * grassmannianProj P H).trace).re :=
    re_trace_mul_self_nonneg_of_isHermitian (isHermitian_grassmannianProj hP.isHermitian hH)
  linarith [mul_nonneg hγ h_nonneg]

/-- Lyapunov monotonic energy dissipation theorem (`arxiv_v2.tex:127-130`, `eq: Lyapunov`):
along any differentiable trajectory $P : \mathbb{R} \to M_n(\mathbb{C})$ satisfying the
metriplectic Hartree-Fock equation
$\dot{P}(t) = i[P(t), H(P(t))] - \gamma [P(t), [P(t), H(P(t))]]$ with
$H(P) = \frac{\partial H_S}{\partial P} = T + V(P)$, if $P(t)$ is a Slater projector and
$\gamma \ge 0$, then the real Hartree-Fock energy $H_S(P(t))$ has time derivative
$-\gamma\,\mathrm{Re}\,\mathrm{tr}\big(\Pi_{P(t)}(H(P(t)))^2\big) \le 0$. -/
theorem hasDerivAt_hartreeFockEnergyReal_along_metriplecticFlow
    {γ : ℝ} (hγ : 0 ≤ γ) {T : Matrix n n ℂ} (hT : T.IsHermitian)
    {v : n → n → n → n → ℂ} (hv_ex : IsExchangeSymmetric v)
    (hv_herm : IsHermitianInteraction v) (P : ℝ → Matrix n n ℂ) (t : ℝ)
    (hSlater : IsSlaterProjector (P t))
    (hFlow : ∀ i j, HasDerivAt (fun s ↦ P s i j)
      (metriplecticFlowRHS γ (hartreeFockHamiltonian T v (P t)) (P t) i j) t) :
    HasDerivAt (fun s ↦ hartreeFockEnergyReal T v (P s))
      (-γ * ((grassmannianProj (P t) (hartreeFockHamiltonian T v (P t)) *
        grassmannianProj (P t) (hartreeFockHamiltonian T v (P t))).trace).re) t ∧
      -γ * ((grassmannianProj (P t) (hartreeFockHamiltonian T v (P t)) *
        grassmannianProj (P t) (hartreeFockHamiltonian T v (P t))).trace).re ≤ 0 := by
  have h_c := hasDerivAt_hartreeFockEnergy T hv_ex P
    (metriplecticFlowRHS γ (hartreeFockHamiltonian T v (P t)) (P t)) t hFlow
  have h_re_raw := HasFDerivAt.comp_hasDerivAt t Complex.reCLM.hasFDerivAt h_c
  have h_re :
      HasDerivAt (fun s ↦ hartreeFockEnergyReal T v (P s))
        (((hartreeFockHamiltonian T v (P t) *
          metriplecticFlowRHS γ (hartreeFockHamiltonian T v (P t)) (P t)).trace).re) t := by
    simp only [hartreeFockEnergyReal_def]
    exact h_re_raw
  rw [re_trace_mul_metriplecticFlowRHS_eq γ hSlater.isIdempotentElem] at h_re
  refine ⟨h_re, ?_⟩
  rw [← re_trace_mul_metriplecticFlowRHS_eq γ hSlater.isIdempotentElem]
  exact re_trace_mul_metriplecticFlowRHS_nonpos hγ hSlater
    (isHermitian_hartreeFockHamiltonian hT hv_ex hv_herm hSlater.isHermitian)

/-- Instantaneous conservation of particle number (trace) along the metriplectic flow: if $P(t)$
satisfies $\dot{P}(t) = i[P(t), H] - \gamma [P(t), [P(t), H]]$ at $t$, then
$\frac{d}{dt}\,\mathrm{tr}(P(t)) = 0$. -/
theorem hasDerivAt_trace_along_metriplecticFlow (γ : ℝ) (H : Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (t : ℝ)
    (hFlow : ∀ i j, HasDerivAt (fun s ↦ P s i j) (metriplecticFlowRHS γ H (P t) i j) t) :
    HasDerivAt (fun s ↦ (P s).trace) 0 t := by
  have hsum : HasDerivAt (fun s ↦ (P s).trace) (metriplecticFlowRHS γ H (P t)).trace t :=
    HasDerivAt.fun_sum fun i _ ↦ hFlow i i
  rwa [trace_metriplecticFlowRHS] at hsum

private theorem const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    f b = f a := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) :=
    fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun t ht ↦ by
      rw [(hf t (interior_subset ht)).deriv]
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun t ht ↦ by
      rw [(hf t (interior_subset ht)).deriv]
  exact le_antisymm
    (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
    (hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)

/-- Global conservation of particle number (trace) along a metriplectic flow trajectory on
$[a, b]$: $\mathrm{tr}(P(b)) = \mathrm{tr}(P(a))$. -/
theorem trace_const_along_metriplecticFlow (γ : ℝ) (H : ℝ → Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) {a b : ℝ} (hab : a ≤ b)
    (hFlow : ∀ t ∈ Set.Icc a b,
      ∀ i j, HasDerivAt (fun s ↦ P s i j) (metriplecticFlowRHS γ (H t) (P t) i j) t) :
    (P b).trace = (P a).trace := by
  have htr : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ (P s).trace) 0 t :=
    fun t ht ↦ hasDerivAt_trace_along_metriplecticFlow γ (H t) P t (hFlow t ht)
  have hre : ((P b).trace).re = ((P a).trace).re :=
    const_on_Icc_of_hasDerivAt_zero hab fun t ht ↦ by
      simpa using HasFDerivAt.comp_hasDerivAt t Complex.reCLM.hasFDerivAt (htr t ht)
  have him : ((P b).trace).im = ((P a).trace).im :=
    const_on_Icc_of_hasDerivAt_zero hab fun t ht ↦ by
      simpa using HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt (htr t ht)
  exact Complex.ext hre him

/-- Instantaneous preservation of the Slater idempotency constraint $P^2 = P$ along the
metriplectic flow: if $P(t)$ is idempotent and satisfies
$\dot{P}(t) = i[P(t), H] - \gamma [P(t), [P(t), H]]$ at $t$, then
$\frac{d}{dt}(P(t)^2 - P(t)) = 0$ entrywise. -/
theorem hasDerivAt_sq_sub_self_along_metriplecticFlow (γ : ℝ) (H : Matrix n n ℂ)
    (P : ℝ → Matrix n n ℂ) (t : ℝ) (hP : IsIdempotentElem (P t))
    (hFlow : ∀ i j, HasDerivAt (fun s ↦ P s i j) (metriplecticFlowRHS γ H (P t) i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (P s * P s - P s) i j) 0 t := by
  intro i j
  set P' : Matrix n n ℂ := metriplecticFlowRHS γ H (P t)
  have hsq : HasDerivAt (fun s ↦ (P s * P s) i j) ((P' * P t + P t * P') i j) t := by
    have hsum :
        HasDerivAt (fun s ↦ ∑ k : n, P s i k * P s k j)
          (∑ k : n, (P' i k * P t k j + P t i k * P' k j)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hFlow i k).mul (hFlow k j)
    simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum
  have hsub :
      HasDerivAt (fun s ↦ (P s * P s - P s) i j) ((P' * P t + P t * P') i j - P' i j) t :=
    hsq.fun_sub (hFlow i j)
  have htan : (P' * P t + P t * P') i j - P' i j = 0 := by
    have h := congr_fun (congr_fun (mul_metriplecticFlowRHS_add_mul_eq γ hP H) i) j
    rw [Matrix.add_apply] at h ⊢
    rw [add_comm, h, sub_self]
  rwa [htan] at hsub

/-- Global Lyapunov monotonicity along metriplectic trajectories: if $\gamma \ge 0$, $T$ is
Hermitian, $v$ is exchange-symmetric and Hermitian, and $P : \mathbb{R} \to M_n(\mathbb{C})$
is a Slater-projector trajectory solving the metriplectic Hartree-Fock flow on $[a, b]$, then
the real Hartree-Fock energy $t \mapsto H_S(P(t))$ is antitone (nonincreasing) on $[a, b]$. -/
theorem antitoneOn_hartreeFockEnergyReal_along_metriplecticFlow
    {γ : ℝ} (hγ : 0 ≤ γ) {T : Matrix n n ℂ} (hT : T.IsHermitian)
    {v : n → n → n → n → ℂ} (hv_ex : IsExchangeSymmetric v)
    (hv_herm : IsHermitianInteraction v) (P : ℝ → Matrix n n ℂ) (a b : ℝ)
    (hSlater : ∀ t ∈ Set.Icc a b, IsSlaterProjector (P t))
    (hFlow : ∀ t ∈ Set.Icc a b,
      ∀ i j, HasDerivAt (fun s ↦ P s i j)
        (metriplecticFlowRHS γ (hartreeFockHamiltonian T v (P t)) (P t) i j) t) :
    AntitoneOn (fun s ↦ hartreeFockEnergyReal T v (P s)) (Set.Icc a b) := by
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_hartreeFockEnergyReal_along_metriplecticFlow hγ hT hv_ex hv_herm P t
      (hSlater t ht) (hFlow t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hderiv t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [(hderiv t (interior_subset ht)).1.deriv]
  exact (hderiv t (interior_subset ht)).2

/-! ### 5. Characterization of the Hartree-Fock Critical Set -/

/-- For $\gamma > 0$, a Slater projector $P$, and a Hermitian effective Hamiltonian $H(P)$,
the instantaneous energy dissipation vanishes if and only if $P$ belongs to the Hartree-Fock
critical set $\{P \in \mathrm{Gr} \mid [P, H(P)] = 0\}$ (`arxiv_v2.tex:132-134`). -/
theorem dissipation_eq_zero_iff_mem_hartreeFockCriticalSet {γ : ℝ} (hγ : 0 < γ)
    {H : Matrix n n ℂ → Matrix n n ℂ} {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) (hH : (H P).IsHermitian) :
    ((H P * metriplecticFlowRHS γ (H P) P).trace).re = 0 ↔
      P ∈ hartreeFockCriticalSet H := by
  rw [re_trace_mul_metriplecticFlowRHS_eq γ hP.isIdempotentElem (H P),
    mul_eq_zero, neg_eq_zero,
    re_trace_mul_self_eq_zero_iff_of_isHermitian
      (isHermitian_grassmannianProj hP.isHermitian hH),
    grassmannianProj_eq_zero_iff_matrixComm_eq_zero hP.isIdempotentElem,
    mem_hartreeFockCriticalSet_iff]
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  tauto

/-- For $\gamma > 0$, a Slater projector $P$, and a Hermitian effective Hamiltonian $H(P)$,
$P$ is a stationary point of the metriplectic flow
($\text{metriplecticFlowRHS }\gamma\ (H(P))\ P = 0$)
if and only if $P$ belongs to the Hartree-Fock critical set
$\{P \in \mathrm{Gr} \mid [P, H(P)] = 0\}$ (`arxiv_v2.tex:132-134`). -/
theorem metriplecticFlowRHS_eq_zero_iff_mem_hartreeFockCriticalSet {γ : ℝ} (hγ : 0 < γ)
    {H : Matrix n n ℂ → Matrix n n ℂ} {P : Matrix n n ℂ}
    (hP : IsSlaterProjector P) (hH : (H P).IsHermitian) :
    metriplecticFlowRHS γ (H P) P = 0 ↔ P ∈ hartreeFockCriticalSet H := by
  constructor
  · intro h_zero
    rw [← dissipation_eq_zero_iff_mem_hartreeFockCriticalSet hγ hP hH, h_zero,
      mul_zero, trace_zero, Complex.zero_re]
  · intro h_mem
    rw [mem_hartreeFockCriticalSet_iff] at h_mem
    rw [metriplecticFlowRHS_def, grassmannianProj_def, h_mem.2,
      matrixComm_zero_right, smul_zero, smul_zero, sub_self]

end MetriplecticLyapunov

/-! ### 6. Concrete Non-Vacuity Witnesses on $M_2(\mathbb{C})$ -/

section NonVacuity

/-- The rank-1 diagonal projector $P_0 = \mathrm{diag}(1, 0) \in M_2(\mathbb{C})$ is a Slater
projector in the Hartree-Fock critical set of the diagonal Hamiltonian
$H_{\mathrm{diag}} = \mathrm{diag}(1, -1)$, whereas for the off-diagonal Hermitian Hamiltonian
$H_{\mathrm{off}} = \sigma_x$ it is not in the critical set and exhibits strictly negative
Lyapunov energy dissipation $-2 < 0$. -/
theorem slaterProjector_critical_and_strict_dissipation_witness :
    let P₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let H_diag : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ !![1, 0; 0, -1]
    let H_off : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    IsRankSlaterProjector 1 P₀ ∧
      P₀ ∈ hartreeFockCriticalSet H_diag ∧
      metriplecticFlowRHS 1 (H_diag P₀) P₀ = 0 ∧
      H_off.IsHermitian ∧
      P₀ ∉ hartreeFockCriticalSet (fun _ ↦ H_off) ∧
      ((H_off * metriplecticFlowRHS 1 H_off P₀).trace).re = -2 := by
  dsimp only
  have hSlater : IsSlaterProjector (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSlaterProjector_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · change (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = !![1, 0; 0, 0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hCrit :
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        hartreeFockCriticalSet (fun _ ↦ !![1, 0; 0, -1]) := by
    rw [mem_hartreeFockCriticalSet_iff]
    refine ⟨hSlater, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixComm_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hHermOff : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, hCrit, ?_, hHermOff, ?_, ?_⟩
  · rw [isRankSlaterProjector_iff]
    refine ⟨hSlater, ?_⟩
    rw [trace_eq_sum, Fin.sum_univ_two]
    simp
  · exact (metriplecticFlowRHS_eq_zero_iff_mem_hartreeFockCriticalSet zero_lt_one hSlater
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)).mpr hCrit
  · rw [mem_hartreeFockCriticalSet_iff, not_and]
    intro _ h_comm
    have h01 := congr_fun (congr_fun h_comm 0) 1
    revert h01
    simp [matrixComm_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [re_trace_mul_metriplecticFlowRHS_eq 1 hSlater.isIdempotentElem,
      re_trace_mul_self_of_isHermitian
        (isHermitian_grassmannianProj hSlater.isHermitian hHermOff)]
    simp [Fin.sum_univ_two, grassmannianProj_def, matrixComm_apply, Matrix.mul_apply]
    norm_num

end NonVacuity

/-! ### 7. Second-Quantized Fock-Space System Hamiltonian and Slater Determinants -/

section SecondQuantizedFockLink

open QuantumInformation
open scoped InnerProductSpace

variable {n : Type*}

/-- The second-quantized fermionic system Hamiltonian
$\widehat{H}_S = \sum_{i,j} t_{ij}\, c_i^\dagger c_j +
\frac{1}{2} \sum_{i,j,k,l} v_{ijkl}\, c_i^\dagger c_j^\dagger c_l c_k$
on the fermionic Fock space $\mathcal{F}(\mathbb{C}^n)$ (`eq: microscopic model`,
`arxiv_v2.tex:60-61`). -/
noncomputable def secondQuantizedSystemHamiltonian [Fintype n] [LinearOrder n]
    (T : Matrix n n ℂ) (v : n → n → n → n → ℂ) :
    FermionicFock n →ₗ[ℂ] FermionicFock n :=
  (∑ i : n, ∑ j : n, T i j • (fermionCreate i ∘ₗ fermionAnnihilate j)) +
    (2⁻¹ : ℂ) • ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
      v i j k l •
        (fermionCreate i ∘ₗ fermionCreate j ∘ₗ fermionAnnihilate l ∘ₗ fermionAnnihilate k)

theorem secondQuantizedSystemHamiltonian_def [Fintype n] [LinearOrder n]
    (T : Matrix n n ℂ) (v : n → n → n → n → ℂ) :
    secondQuantizedSystemHamiltonian T v =
      (∑ i : n, ∑ j : n, T i j • (fermionCreate i ∘ₗ fermionAnnihilate j)) +
        (2⁻¹ : ℂ) • ∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
          v i j k l •
            (fermionCreate i ∘ₗ fermionCreate j ∘ₗ fermionAnnihilate l ∘ₗ fermionAnnihilate k) := by
  rfl

/-- Rank-$r$ Slater projectors ($P^\dagger = P$, $P^2 = P$, $\mathrm{tr}(P) = r$) are precisely
the single-particle density matrices $P_{ij} = \langle \Psi | c_j^\dagger c_i | \Psi \rangle$ of
$r$-particle orthonormal Slater determinants $\Psi$ (`arxiv_v2.tex:79-80`). -/
theorem isRankSlaterProjector_iff_exists_slaterDet [Fintype n] [LinearOrder n]
    (r : ℕ) (P : Matrix n n ℂ) :
    IsRankSlaterProjector r P ↔
      ∃ u : Fin r → EuclideanSpace ℂ n,
        Orthonormal ℂ u ∧ oneRDM (slaterDet u) = P := by
  rw [isRankSlaterProjector_iff, isSlaterProjector_iff]
  constructor
  · rintro ⟨⟨hHerm, hIdem⟩, htr⟩
    exact exists_slaterDet_oneRDM_eq hHerm hIdem htr
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨oneRDM_isHermitian _, oneRDM_slaterDet_mul_self hu⟩, trace_oneRDM_slaterDet hu⟩

/-- Expectation value of the second-quantized system Hamiltonian $\widehat{H}_S$ on an
orthonormal Slater determinant $\Psi = \mathrm{slaterDet}(u)$ equals the Hartree-Fock energy
$H_S(P) = \mathrm{tr}[(T + \frac{1}{2} V(P)) P]$ evaluated at its single-particle density
matrix $P_{ij} = \langle \Psi | c_j^\dagger c_i | \Psi \rangle$ (`arxiv_v2.tex:60-61, 79, 94`). -/
theorem expectation_secondQuantizedSystemHamiltonian_slaterDet [Fintype n] [LinearOrder n]
    (T : Matrix n n ℂ) (v : n → n → n → n → ℂ) {r : ℕ}
    (u : Fin r → EuclideanSpace ℂ n) (hu : Orthonormal ℂ u) :
    ⟪slaterDet u, secondQuantizedSystemHamiltonian T v (slaterDet u)⟫_ℂ =
      hartreeFockEnergy T v (oneRDM (slaterDet u)) := by
  let ψ : FermionicFock n := slaterDet u
  let P : Matrix n n ℂ := oneRDM ψ
  have h1 :
      ⟪ψ, (∑ i : n, ∑ j : n, T i j • (fermionCreate i ∘ₗ fermionAnnihilate j)) ψ⟫_ℂ =
        (T * P).trace := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right,
      ← oneRDM_apply ψ, trace_mul_eq_sum]
    rfl
  have h2 :
      ⟪ψ, (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n,
        v i j k l • (fermionCreate i ∘ₗ fermionCreate j ∘ₗ
          fermionAnnihilate l ∘ₗ fermionAnnihilate k)) ψ⟫_ℂ =
        (meanFieldPotential v P * P).trace := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    have hwick : ∀ i j k l : n,
        ⟪ψ, (fermionCreate i ∘ₗ fermionCreate j ∘ₗ
          fermionAnnihilate l ∘ₗ fermionAnnihilate k) ψ⟫_ℂ =
          P k i * P l j - P l i * P k j := fun i j k l ↦ wick_slaterDet hu i j l k
    simp_rw [hwick]
    rw [trace_mul_eq_sum]
    simp_rw [meanFieldPotential_apply, Finset.sum_mul]
    have hlhs :
        (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, v i j k l * (P k i * P l j - P l i * P k j)) =
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, v i j k l * P k i * P l j) -
            (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, v i j k l * P l i * P k j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      refine congr_arg₂ (· - ·) ?_ ?_ <;>
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hrhs :
        (∑ i : n, ∑ k : n, ∑ j : n, ∑ l : n, (v i j k l - v i j l k) * P l j * P k i) =
          (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, v i j k l * P k i * P l j) -
            (∑ i : n, ∑ j : n, ∑ k : n, ∑ l : n, v i j k l * P l i * P k j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      refine congr_arg₂ (· - ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hlhs, hrhs]
  rw [secondQuantizedSystemHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, h1, h2, hartreeFockEnergy_def, add_mul, trace_add,
    smul_mul_assoc, trace_smul, smul_eq_mul]

end SecondQuantizedFockLink

end Papers.arxiv_2511_11394
