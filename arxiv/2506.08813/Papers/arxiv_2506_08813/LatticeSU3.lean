module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.NumericalAnalysis.TimeIntegration.ForceGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Geometry.Lie.Exponential.OneParameter

/-!
# Lattice $\mathrm{SU}(3)$ Hamiltonian Dynamics and Splitting Methods

Under standard Lean axioms, this module formalizes the lattice $\mathrm{SU}(3)$ Hamiltonian
framework, equations of motion, exact subsystem flows, and multi-stage splitting methods of
Appendix A (`Appendix.tex`, lines 1–63) of
Schäfers, Finkenrath, Günther, and Knechtli (`arXiv:2506.08813v2`) on genuine $\mathrm{SU}(3)$
link configurations `Matrix.specialUnitaryGroup (Fin 3) ℂ` and $\mathfrak{su}(3)$ Lie-algebra
momenta `LieAlgebra.Unitary.su (Fin 3)`:

1. **Lattice $\mathrm{SU}(3)$ carriers and kinetic energy sign analysis (lines 1–13)**:
   `AmbientLinks`, `LatticeLinks`, `LatticeMomenta`, `Lattice4DLinks`, positive-definite kinetic
   energy `su3KineticEnergy` vs literal negative-definite `su3KineticEnergyPaper`, and
   `su3Hamiltonian` vs `su3HamiltonianPaper`.
2. **Anti-Hermitian Gell-Mann basis, left-invariant derivations, and Hamilton equations
   (Eqs. (A.1)–(A.2), lines 6–22)**: `Su3OrthonormalBasis`, `gellMannAntiHermitianBasis`,
   `lieDerivLink`, `su3Force`, canonical basis independence `su3Force_indep_basis`,
   `IsSu3HamiltonianTrajectory`, exact conservation `hasDerivAt_su3Hamiltonian_eq_zero`, and the
   analytic soliton trajectory witness `solitonTrajectory_hamiltonianPaper_not_conserved`.
3. **Exact subsystem flows and multi-stage splitting methods (Eq. (A.3) and lines 58–63)**:
   `su3ExpLink`, `su3LinkUpdate`, `su3MomentumUpdate`, subsystem ODEs and one-parameter group laws,
   `su3SplittingMethod`, and exact time-reversibility under `IsSelfAdjointStages`.

Force-gradient commutators, exact force-gradient integrators, and Hessian-free force-gradient
variants (Appendix A, lines 64–104) are formalized in
`Papers.arxiv_2506_08813.LatticeSU3ForceGradient`.

## Main declarations

- `Papers.arxiv_2506_08813.AmbientLinks`, `Papers.arxiv_2506_08813.LatticeLinks`,
  `Papers.arxiv_2506_08813.LatticeMomenta`, `Papers.arxiv_2506_08813.Lattice4DLinks`,
  `Papers.arxiv_2506_08813.su3KineticEnergy`, `Papers.arxiv_2506_08813.su3Hamiltonian`.
- `Papers.arxiv_2506_08813.Su3OrthonormalBasis`,
  `Papers.arxiv_2506_08813.gellMannAntiHermitianBasis`,
  `Papers.arxiv_2506_08813.lieDerivLink`, `Papers.arxiv_2506_08813.su3Force`,
  `Papers.arxiv_2506_08813.su3Force_indep_basis`,
  `Papers.arxiv_2506_08813.IsSu3HamiltonianTrajectory`,
  `Papers.arxiv_2506_08813.hasDerivAt_su3Hamiltonian_eq_zero`,
  `Papers.arxiv_2506_08813.solitonTrajectory_hamiltonianPaper_not_conserved`.
- `Papers.arxiv_2506_08813.su3ExpLink`, `Papers.arxiv_2506_08813.su3LinkUpdate`,
  `Papers.arxiv_2506_08813.su3MomentumUpdate`, `Papers.arxiv_2506_08813.su3SplittingMethod`,
  `Papers.arxiv_2506_08813.su3SplittingMethod_neg_cancel_of_isSelfAdjoint`.

## Source correspondence

- `Appendix.tex` (`arXiv:2506.08813v2`, Appendix A, lines 1–63):
  - Lines 2–13 (HMC Hamiltonian, generators, and Eq. `\label{eq:Hamiltonian_vectorfields_SU3}`):
    `LatticeLinks`, `LatticeMomenta`, `Lattice4DLinks`, `su3KineticEnergy`, `su3Hamiltonian`,
    `Su3OrthonormalBasis`, `gellMannAntiHermitianBasis`, `lieDerivLink`.
  - Lines 14–22 (Eq. `\label{eq:equations_of_motion_SU3}`): `su3Force`, `su3Force_indep_basis`,
    `IsSu3HamiltonianTrajectory`, `hasDerivAt_su3Hamiltonian_eq_zero`,
    `su3Hamiltonian_eq_of_trajectory`.
  - Lines 23–56 (Eqs. `\label{eq:flows_subsystems_SU3}`): `su3ExpLink`, `su3LinkUpdate`,
    `hasDerivAt_su3LinkUpdate`,
    `su3LinkUpdate_add`, `su3MomentumUpdate`, `hasDerivAt_su3MomentumUpdate`,
    `su3MomentumUpdate_add`.
  - Lines 58–63 (Splitting methods): `su3SplittingMethod`,
    `su3SplittingMethod_neg_cancel_of_isSelfAdjoint`,
    `su3SplittingMethod_cancel_neg_of_isSelfAdjoint`.

## Formalization Notes

- `Appendix.tex`, line 4 (`arXiv:2506.08813v2`):
  With momenta $P_{x,\mu} \in \mathfrak{su}(3)$ defined as traceless anti-Hermitian matrices
  ($P^\dagger = -P$), $\mathrm{tr}(P_{x,\mu}^2) = -\mathrm{tr}(P_{x,\mu}^\dagger P_{x,\mu}) \le 0$,
  so the printed kinetic energy $+\frac{1}{2}\sum_{x,\mu} \mathrm{tr}(P_{x,\mu}^2)$
  (`su3KineticEnergyPaper`) is strictly negative on every nonzero momentum configuration
  (`su3KineticEnergyPaper_neg_of_ne_zero`) and fails to be conserved along the printed equations of
  motion Eq., as shown on an explicit global analytic
  trajectory in `solitonTrajectory_hamiltonianPaper_not_conserved`. Using the positive-definite
  kinetic energy $-\frac{1}{2}\sum_{x,\mu} \mathrm{Re}\,\mathrm{tr}(P_{x,\mu}^2)$
  (`su3KineticEnergy`) restores exact energy conservation (`hasDerivAt_su3Hamiltonian_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08813

open Matrix NormedSpace NumericalAnalysis Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Normed additive commutative group structure on $\mathfrak{su}(3)$ induced by the ambient
operator norm on $M_3(\mathbb{C})$. -/
local instance instNormedAddCommGroupSu3 :
    NormedAddCommGroup (LieAlgebra.Unitary.su (Fin 3)) :=
  NormedAddCommGroup.induced (LieAlgebra.Unitary.su (Fin 3)) (Matrix (Fin 3) (Fin 3) ℂ)
    (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap.toAddMonoidHom Subtype.val_injective

/-- Real normed vector space structure on $\mathfrak{su}(3)$ induced from $M_3(\mathbb{C})$. -/
local instance instNormedSpaceSu3 : NormedSpace ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  NormedSpace.induced ℝ (LieAlgebra.Unitary.su (Fin 3)) (Matrix (Fin 3) (Fin 3) ℂ)
    (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap

/-! ### 1. Lattice $\mathrm{SU}(3)$ Carriers and Kinetic Energy Sign Analysis -/

/-- Ambient matrix link space $\Lambda \to M_3(\mathbb{C})$ in which $\mathrm{SU}(3)^\Lambda$ sits,
providing the normed vector space domain for smooth gauge actions. -/
abbrev AmbientLinks (Λ : Type*) : Type _ := Λ → Matrix (Fin 3) (Fin 3) ℂ

/-- Lattice gauge link configuration space $\Lambda \to \mathrm{SU}(3)$. -/
abbrev LatticeLinks (Λ : Type*) : Type _ := Λ → Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- Lattice Lie-algebra momentum space $\Lambda \to \mathfrak{su}(3)$. -/
abbrev LatticeMomenta (Λ : Type*) : Type _ := Λ → LieAlgebra.Unitary.su (Fin 3)

/-- Four-dimensional periodic spacetime lattice link index set
$(\mathrm{Fin}\,T \times (\mathrm{Fin}\,L)^3) \times \mathrm{Fin}\,4$. -/
abbrev Lattice4DLinks (T L : ℕ) : Type := (Fin T × Fin L × Fin L × Fin L) × Fin 4

/-- Inclusion of an $\mathrm{SU}(3)$ lattice link configuration into the ambient matrix space. -/
def coeLinks {Λ : Type*} (U : LatticeLinks Λ) : AmbientLinks Λ := fun x ↦ (U x : Matrix _ _ ℂ)
lemma coeLinks_def {Λ : Type*} (U : LatticeLinks Λ) :
    coeLinks U = fun x ↦ (U x : Matrix (Fin 3) (Fin 3) ℂ) := by rfl
@[simp, grind =] lemma coeLinks_apply {Λ : Type*} (U : LatticeLinks Λ) (x : Λ) :
    coeLinks U x = (U x : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Inclusion of an $\mathfrak{su}(3)$ lattice momentum field into the ambient matrix space. -/
def coeMomenta {Λ : Type*} (P : LatticeMomenta Λ) : AmbientLinks Λ := fun x ↦ (P x : Matrix _ _ ℂ)
lemma coeMomenta_def {Λ : Type*} (P : LatticeMomenta Λ) :
    coeMomenta P = fun x ↦ (P x : Matrix (Fin 3) (Fin 3) ℂ) := by rfl
@[simp, grind =] lemma coeMomenta_apply {Λ : Type*} (P : LatticeMomenta Λ) (x : Λ) :
    coeMomenta P x = (P x : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

private lemma trace_sq_re_eq_neg_traceBilinForm (X : LieAlgebra.Unitary.su (Fin 3)) :
    (Matrix.trace ((X : Matrix (Fin 3) (Fin 3) ℂ) ^ 2)).re =
      -LieAlgebra.Unitary.traceBilinForm (Fin 3) (X : Matrix _ _ ℂ) (X : Matrix _ _ ℂ) := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su X.2,
    sq, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]

/-- Literal kinetic energy formula $+\frac{1}{2}\sum_x \mathrm{Re}\,\mathrm{tr}(P_x^2)$ with
anti-Hermitian momenta $P_x \in \mathfrak{su}(3)$, which is negative-definite. -/
def su3KineticEnergyPaper {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Λ, (Matrix.trace ((P x : Matrix (Fin 3) (Fin 3) ℂ) ^ 2)).re
lemma su3KineticEnergyPaper_def {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) :
    su3KineticEnergyPaper P =
      (1 / 2 : ℝ) * ∑ x : Λ, (Matrix.trace ((P x : Matrix (Fin 3) (Fin 3) ℂ) ^ 2)).re := by rfl

/-- Positive-definite HMC kinetic energy $-\frac{1}{2}\sum_x \mathrm{Re}\,\mathrm{tr}(P_x^2)$ on
anti-Hermitian momenta $P_x \in \mathfrak{su}(3)$. -/
def su3KineticEnergy {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ x : Λ, (Matrix.trace ((P x : Matrix (Fin 3) (Fin 3) ℂ) ^ 2)).re
lemma su3KineticEnergy_def {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) :
    su3KineticEnergy P =
      -(1 / 2 : ℝ) * ∑ x : Λ, (Matrix.trace ((P x : Matrix (Fin 3) (Fin 3) ℂ) ^ 2)).re := by rfl

/-- The positive-definite kinetic energy equals $\frac{1}{2}\sum_x \langle P_x, P_x\rangle$ for the
canonical trace inner product on $\mathfrak{su}(3)$. -/
theorem su3KineticEnergy_eq_sum_traceBilinForm {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) :
    su3KineticEnergy P = (1 / 2 : ℝ) * ∑ x : Λ, LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (P x : Matrix (Fin 3) (Fin 3) ℂ) (P x : Matrix (Fin 3) (Fin 3) ℂ) := by
  simp_rw [su3KineticEnergy_def, trace_sq_re_eq_neg_traceBilinForm, Finset.sum_neg_distrib]; ring

/-- The literal kinetic energy formula is the exact negative of `su3KineticEnergy`. -/
theorem su3KineticEnergyPaper_eq_neg_su3KineticEnergy {Λ : Type*} [Fintype Λ]
    (P : LatticeMomenta Λ) : su3KineticEnergyPaper P = -su3KineticEnergy P := by
  rw [su3KineticEnergyPaper_def, su3KineticEnergy_def]; ring

/-- Nonnegativity of `su3KineticEnergy` on $\mathfrak{su}(3)^\Lambda$. -/
theorem su3KineticEnergy_nonneg {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) :
    0 ≤ su3KineticEnergy P := by
  rw [su3KineticEnergy_eq_sum_traceBilinForm]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ LieAlgebra.Unitary.traceBilinForm_self_nonneg _)

/-- `su3KineticEnergy` vanishes if and only if the momentum configuration is identically zero. -/
@[simp] theorem su3KineticEnergy_eq_zero_iff {Λ : Type*} [Fintype Λ] (P : LatticeMomenta Λ) :
    su3KineticEnergy P = 0 ↔ P = 0 := by
  rw [su3KineticEnergy_eq_sum_traceBilinForm]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    LieAlgebra.Unitary.traceBilinForm_self_nonneg _).mp (by linarith)
  ext x : 1
  exact Subtype.ext ((LieAlgebra.Unitary.traceBilinForm_self_eq_zero_iff _).mp
    (hall x (Finset.mem_univ x)))

/-- Strict positivity of `su3KineticEnergy` for every nonzero momentum configuration. -/
theorem su3KineticEnergy_pos_of_ne_zero {Λ : Type*} [Fintype Λ] {P : LatticeMomenta Λ}
    (hP : P ≠ 0) : 0 < su3KineticEnergy P :=
  lt_of_le_of_ne (su3KineticEnergy_nonneg P) fun h ↦ hP ((su3KineticEnergy_eq_zero_iff P).mp h.symm)

/-- Strict negativity of the literal kinetic energy `su3KineticEnergyPaper` for every nonzero
anti-Hermitian momentum configuration $P \in \mathfrak{su}(3)^\Lambda$. -/
theorem su3KineticEnergyPaper_neg_of_ne_zero {Λ : Type*} [Fintype Λ] {P : LatticeMomenta Λ}
    (hP : P ≠ 0) : su3KineticEnergyPaper P < 0 := by
  rw [su3KineticEnergyPaper_eq_neg_su3KineticEnergy]; linarith [su3KineticEnergy_pos_of_ne_zero hP]

/-- Repaired lattice QCD HMC Hamiltonian $\mathcal{H}(U, P) = \mathcal{T}(P) + \mathcal{S}(U)$. -/
def su3Hamiltonian {Λ : Type*} [Fintype Λ] (S : AmbientLinks Λ → ℝ)
    (U : LatticeLinks Λ) (P : LatticeMomenta Λ) : ℝ := su3KineticEnergy P + S (coeLinks U)
lemma su3Hamiltonian_def {Λ : Type*} [Fintype Λ] (S : AmbientLinks Λ → ℝ)
    (U : LatticeLinks Λ) (P : LatticeMomenta Λ) :
    su3Hamiltonian S U P = su3KineticEnergy P + S (coeLinks U) := by rfl

/-- Literal Hamiltonian using `su3KineticEnergyPaper`. -/
def su3HamiltonianPaper {Λ : Type*} [Fintype Λ] (S : AmbientLinks Λ → ℝ)
    (U : LatticeLinks Λ) (P : LatticeMomenta Λ) : ℝ := su3KineticEnergyPaper P + S (coeLinks U)
lemma su3HamiltonianPaper_def {Λ : Type*} [Fintype Λ] (S : AmbientLinks Λ → ℝ)
    (U : LatticeLinks Λ) (P : LatticeMomenta Λ) :
    su3HamiltonianPaper S U P = su3KineticEnergyPaper P + S (coeLinks U) := by rfl

/-! ### 2. Anti-Hermitian Gell-Mann Basis, Left-Invariant Derivations, and Equations of Motion -/

/-- An orthonormal generator basis $T_0, \dots, T_7 \in \mathfrak{su}(3)$ with respect to the
positive-definite trace inner product $-\mathrm{Re}\,\mathrm{tr}(T_i T_j) = \delta_{ij}$. -/
structure Su3OrthonormalBasis where
  /-- Eight Lie-algebra generators $T_0, \dots, T_7 \in \mathfrak{su}(3)$. -/
  T : Fin 8 → LieAlgebra.Unitary.su (Fin 3)
  /-- Orthonormality $-\mathrm{Re}\,\mathrm{tr}(T_i T_j) = \delta_{ij}$. -/
  orthonormal : ∀ i j : Fin 8,
    -(Matrix.trace ((T i : Matrix (Fin 3) (Fin 3) ℂ) *
      (T j : Matrix (Fin 3) (Fin 3) ℂ))).re = if i = j then 1 else 0
  /-- Completeness of the eight generators as a real spanning basis of $\mathfrak{su}(3)$. -/
  sum_repr : ∀ X : LieAlgebra.Unitary.su (Fin 3),
    ∑ i : Fin 8, LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (X : Matrix (Fin 3) (Fin 3) ℂ) (T i : Matrix (Fin 3) (Fin 3) ℂ) • T i = X

/-- Orthonormality of `B.T` in simp-normal conjugate-transpose trace form. -/
@[simp] theorem Su3OrthonormalBasis.re_trace_conjTranspose_T_mul_T
    (B : Su3OrthonormalBasis) (i j : Fin 8) :
    (Matrix.trace ((B.T i : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
      (B.T j : Matrix (Fin 3) (Fin 3) ℂ))).re = if i = j then 1 else 0 := by
  rw [LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su (B.T i).2, Matrix.neg_mul, Matrix.trace_neg,
    Complex.neg_re, B.orthonormal i j]

/-- Orthonormality of `B.T` expressed directly via `LieAlgebra.Unitary.traceBilinForm`. -/
theorem Su3OrthonormalBasis.traceBilinForm_T (B : Su3OrthonormalBasis) (i j : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (B.T i : Matrix (Fin 3) (Fin 3) ℂ) (B.T j : Matrix (Fin 3) (Fin 3) ℂ) =
      if i = j then 1 else 0 := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, B.re_trace_conjTranspose_T_mul_T]

/-- Coordinate extraction $p^i = \langle X, T_i\rangle = -\mathrm{Re}\,\mathrm{tr}(T_i X)$ of an
element $X \in \mathfrak{su}(3)$ in an orthonormal basis `B`. -/
def su3Coord (B : Su3OrthonormalBasis) (X : LieAlgebra.Unitary.su (Fin 3)) (i : Fin 8) : ℝ :=
  LieAlgebra.Unitary.traceBilinForm (Fin 3) (X : Matrix _ _ ℂ) (B.T i : Matrix _ _ ℂ)
lemma su3Coord_def (B : Su3OrthonormalBasis) (X : LieAlgebra.Unitary.su (Fin 3)) (i : Fin 8) :
    su3Coord B X i = LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (X : Matrix (Fin 3) (Fin 3) ℂ) (B.T i : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

@[simp, grind =] theorem su3Coord_zero (B : Su3OrthonormalBasis) (i : Fin 8) :
    su3Coord B 0 i = 0 := by simp [su3Coord_def]

@[simp, grind =] theorem su3Coord_smul (B : Su3OrthonormalBasis) (r : ℝ)
    (X : LieAlgebra.Unitary.su (Fin 3)) (i : Fin 8) :
    su3Coord B (r • X) i = r * su3Coord B X i := by
  simp [su3Coord_def]

@[simp, grind =] theorem su3Coord_T (B : Su3OrthonormalBasis) (j i : Fin 8) :
    su3Coord B (B.T j) i = if j = i then 1 else 0 := by
  rw [su3Coord_def, B.traceBilinForm_T]

/-- Basis expansion $X = \sum_{i=0}^7 p^i T_i$ in `LieAlgebra.Unitary.su (Fin 3)`. -/
theorem su3_sum_coord_smul (B : Su3OrthonormalBasis) (X : LieAlgebra.Unitary.su (Fin 3)) :
    ∑ i : Fin 8, su3Coord B X i • B.T i = X := B.sum_repr X

/-- Ambient matrix expansion $(X : M_3(\mathbb{C})) = \sum_{i=0}^7 p^i T_i$. -/
theorem su3_coe_eq_sum_coord_smul (B : Su3OrthonormalBasis) (X : LieAlgebra.Unitary.su (Fin 3)) :
    (X : Matrix (Fin 3) (Fin 3) ℂ) =
      ∑ i : Fin 8, su3Coord B X i • (B.T i : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := congrArg Subtype.val (su3_sum_coord_smul B X); push_cast at h; exact h.symm

/-- Parseval identity $\langle X, Y\rangle = \sum_{i=0}^7 p^i q^i$ on $\mathfrak{su}(3)$. -/
theorem su3_traceBilinForm_eq_sum_coord (B : Su3OrthonormalBasis)
    (X Y : LieAlgebra.Unitary.su (Fin 3)) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (X : Matrix _ _ ℂ) (Y : Matrix _ _ ℂ) =
      ∑ i : Fin 8, su3Coord B X i * su3Coord B Y i := by
  conv_lhs => rw [su3_coe_eq_sum_coord_smul B X, su3_coe_eq_sum_coord_smul B Y]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    B.traceBilinForm_T, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j] <;>
    [simp [mul_comm]; (intro i _ hij; simp [hij]); (intro hj; exact absurd (Finset.mem_univ j) hj)]

private def gellMannEmbedMat (v : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s2 : ℝ := Real.sqrt 2 / 2; let s6 : ℝ := Real.sqrt 6 / 6
  ![![((v 6 * s2 + v 7 * s6 : ℝ) : ℂ) * Complex.I,
      ((v 0 * s2 : ℝ) : ℂ) + ((v 1 * s2 : ℝ) : ℂ) * Complex.I,
      ((v 2 * s2 : ℝ) : ℂ) + ((v 3 * s2 : ℝ) : ℂ) * Complex.I],
    ![((-v 0 * s2 : ℝ) : ℂ) + ((v 1 * s2 : ℝ) : ℂ) * Complex.I,
      ((-v 6 * s2 + v 7 * s6 : ℝ) : ℂ) * Complex.I,
      ((v 4 * s2 : ℝ) : ℂ) + ((v 5 * s2 : ℝ) : ℂ) * Complex.I],
    ![((-v 2 * s2 : ℝ) : ℂ) + ((v 3 * s2 : ℝ) : ℂ) * Complex.I,
      ((-v 4 * s2 : ℝ) : ℂ) + ((v 5 * s2 : ℝ) : ℂ) * Complex.I,
      ((-2 * v 7 * s6 : ℝ) : ℂ) * Complex.I]]

private lemma gellMannEmbedMat_mem_su (v : Fin 8 → ℝ) :
    gellMannEmbedMat v ∈ LieAlgebra.Unitary.su (Fin 3) := by
  rw [LieAlgebra.Unitary.mem_su]
  refine ⟨Matrix.ext fun r c ↦ ?_, ?_⟩
  · rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    fin_cases r <;> fin_cases c <;> simp [gellMannEmbedMat, Complex.ext_iff]
  · rw [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.diag_apply, Matrix.diag_apply]
    simp [gellMannEmbedMat, Complex.ext_iff]; ring

private lemma traceBilinForm_fin3_eq_re_im (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) X Y =
      ∑ r : Fin 3, ∑ c : Fin 3, ((X r c).re * (Y r c).re + (X r c).im * (Y r c).im) := by
  rw [LieAlgebra.Unitary.traceBilinForm_apply, Matrix.trace, Complex.re_sum]
  refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans Finset.sum_comm
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.conjTranspose_apply, Complex.mul_re]

private lemma traceBilinForm_gellMannEmbedMat (u v : Fin 8 → ℝ) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (gellMannEmbedMat u) (gellMannEmbedMat v) =
      ∑ i : Fin 8, u i * v i := by
  rw [traceBilinForm_fin3_eq_re_im]
  simp only [Fin.sum_univ_three, Fin.sum_univ_eight, gellMannEmbedMat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  ring

private lemma gellMannEmbedMat_sum_single (v : Fin 8 → ℝ) :
    (∑ i : Fin 8, v i • gellMannEmbedMat (Pi.single i 1)) = gellMannEmbedMat v := by
  refine Matrix.ext fun r c ↦ Complex.ext ?_ ?_ <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.re_sum, Complex.im_sum,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] <;>
    fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_eight, gellMannEmbedMat]
  ring

private lemma traceBilinForm_gellMannSingle (X : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 8) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3) X (gellMannEmbedMat (Pi.single i 1)) =
      match i with
      | 0 => ((X 0 1).re - (X 1 0).re) * (Real.sqrt 2 / 2)
      | 1 => ((X 0 1).im + (X 1 0).im) * (Real.sqrt 2 / 2)
      | 2 => ((X 0 2).re - (X 2 0).re) * (Real.sqrt 2 / 2)
      | 3 => ((X 0 2).im + (X 2 0).im) * (Real.sqrt 2 / 2)
      | 4 => ((X 1 2).re - (X 2 1).re) * (Real.sqrt 2 / 2)
      | 5 => ((X 1 2).im + (X 2 1).im) * (Real.sqrt 2 / 2)
      | 6 => ((X 0 0).im - (X 1 1).im) * (Real.sqrt 2 / 2)
      | 7 => ((X 0 0).im + (X 1 1).im - 2 * (X 2 2).im) * (Real.sqrt 6 / 6) := by
  rw [traceBilinForm_fin3_eq_re_im]
  fin_cases i <;> simp [Fin.sum_univ_three, gellMannEmbedMat] <;> ring

/-- Concrete normalized anti-Hermitian Gell-Mann generator basis of $\mathfrak{su}(3)$:
$\frac{1}{\sqrt{2}}(E_{ab} - E_{ba})$ and $\frac{i}{\sqrt{2}}(E_{ab} + E_{ba})$ for $a < b$,
together with $\frac{i}{\sqrt{2}}\mathrm{diag}(1, -1, 0)$ and
$\frac{i}{\sqrt{6}}\mathrm{diag}(1, 1, -2)$. -/
def gellMannAntiHermitianBasis : Su3OrthonormalBasis where
  T i := ⟨gellMannEmbedMat (Pi.single i 1), gellMannEmbedMat_mem_su (Pi.single i 1)⟩
  orthonormal i j := by
    have hskew := LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su
      (gellMannEmbedMat_mem_su (Pi.single i 1))
    rw [show -(Matrix.trace (gellMannEmbedMat (Pi.single i 1) *
        gellMannEmbedMat (Pi.single j 1))).re = LieAlgebra.Unitary.traceBilinForm (Fin 3)
          (gellMannEmbedMat (Pi.single i 1)) (gellMannEmbedMat (Pi.single j 1)) by
      rw [LieAlgebra.Unitary.traceBilinForm_apply, hskew, Matrix.neg_mul, Matrix.trace_neg,
        Complex.neg_re], traceBilinForm_gellMannEmbedMat]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, Finset.sum_eq_zero]; intro k _
      by_cases hki : k = i <;> [ (subst hki; simp [Ne.symm hij]); simp [Pi.single_apply, hki] ]
  sum_repr X := by
    apply Subtype.ext
    change ∑ i : Fin 8, LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (X : Matrix (Fin 3) (Fin 3) ℂ) (gellMannEmbedMat (Pi.single i 1)) •
      gellMannEmbedMat (Pi.single i 1) = (X : Matrix (Fin 3) (Fin 3) ℂ)
    rw [gellMannEmbedMat_sum_single]
    have hskew := LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u (Fin 3) X.2)
    have htr_im : ((X : Matrix (Fin 3) (Fin 3) ℂ) 0 0).im +
        ((X : Matrix (Fin 3) (Fin 3) ℂ) 1 1).im + ((X : Matrix (Fin 3) (Fin 3) ℂ) 2 2).im = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using
        congrArg Complex.im (LieAlgebra.Unitary.trace_eq_zero_of_mem_su X.2)
    have hd0 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ X.2) 0
    have hd1 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ X.2) 1
    have hd2 := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ X.2) 2
    have h01 := hskew 1 0; have h02 := hskew 2 0; have h12 := hskew 2 1
    simp only [Complex.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im] at h01 h02 h12
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp_rw [traceBilinForm_gellMannSingle]; ext r c
    fin_cases r <;> fin_cases c <;> simp [gellMannEmbedMat, Complex.ext_iff] <;>
      constructor <;> ring_nf <;> (try rw [hs2]) <;> (try rw [hs6]) <;>
      linarith [hd0, hd1, hd2, htr_im, h01.1, h01.2, h02.1, h02.2, h12.1, h12.2]

/-- Explicit single-link nonzero momentum witness confirming negative-definiteness of
`su3KineticEnergyPaper` on `Unit`. -/
theorem su3KineticEnergyPaper_unit_witness_neg :
    su3KineticEnergyPaper (fun _ : Unit ↦ gellMannAntiHermitianBasis.T 0) = -(1 / 2 : ℝ) ∧
      su3KineticEnergyPaper (fun _ : Unit ↦ gellMannAntiHermitianBasis.T 0) < 0 := by
  have hval : su3KineticEnergyPaper (fun _ : Unit ↦ gellMannAntiHermitianBasis.T 0) =
      -(1 / 2 : ℝ) := by
    rw [su3KineticEnergyPaper_eq_neg_su3KineticEnergy, su3KineticEnergy_eq_sum_traceBilinForm,
      Fintype.sum_unique, gellMannAntiHermitianBasis.traceBilinForm_T]; norm_num
  exact ⟨hval, by linarith⟩

private lemma hasDerivAt_pi_apply {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ℝ → ∀ i, F i} {φ' : ∀ i, F i} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ φ s i) (φ' i) t) : HasDerivAt φ φ' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  exact (hasFDerivAt_pi.mpr fun i ↦ hasDerivAt_iff_hasFDerivAt.mp (h i)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by simp)

private def su3InclCLM : LieAlgebra.Unitary.su (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.mkContinuous (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap 1 fun _ ↦
    (one_mul _).symm.le

private lemma su3InclCLM_apply (X : LieAlgebra.Unitary.su (Fin 3)) :
    su3InclCLM X = (X : Matrix (Fin 3) (Fin 3) ℂ) := rfl

private def evalMatEntryCLM (r c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M r c, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm M r c

private lemma evalMatEntryCLM_apply (r c : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    evalMatEntryCLM r c M = M r c := rfl

private def evalLinkEntryCLM {Λ : Type*} (x : Λ) (r c : Fin 3) : AmbientLinks Λ →L[ℝ] ℂ :=
  (evalMatEntryCLM r c).comp (ContinuousLinearMap.proj x)

private lemma evalLinkEntryCLM_apply {Λ : Type*} (x : Λ) (r c : Fin 3) (U : AmbientLinks Λ) :
    evalLinkEntryCLM x r c U = U x r c := rfl

private def su3CoordCLM (B : Su3OrthonormalBasis) (i : Fin 8) :
    LieAlgebra.Unitary.su (Fin 3) →L[ℝ] ℝ :=
  ∑ r : Fin 3, ∑ c : Fin 3,
    (((B.T i : Matrix (Fin 3) (Fin 3) ℂ) r c).re •
      (Complex.reCLM.comp ((evalMatEntryCLM r c).comp su3InclCLM)) +
    ((B.T i : Matrix (Fin 3) (Fin 3) ℂ) r c).im •
      (Complex.imCLM.comp ((evalMatEntryCLM r c).comp su3InclCLM)))

private lemma su3CoordCLM_apply (B : Su3OrthonormalBasis) (i : Fin 8)
    (X : LieAlgebra.Unitary.su (Fin 3)) : su3CoordCLM B i X = su3Coord B X i := by
  rw [su3Coord_def, traceBilinForm_fin3_eq_re_im]
  simp only [su3CoordCLM, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, evalMatEntryCLM_apply, su3InclCLM_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left-invariant Lie derivative $\boldsymbol{e}_{x,i}(f)(U)$ of a smooth observable
$f : \mathrm{AmbientLinks}\,\Lambda \to \mathbb{R}$ at link $x$ along $-\boldsymbol{T}_i U_x$. -/
def lieDerivLink {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (f : AmbientLinks Λ → ℝ) (U : AmbientLinks Λ) (x : Λ) (i : Fin 8) : ℝ :=
  fderiv ℝ f U (Function.update 0 x (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x))
lemma lieDerivLink_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (f : AmbientLinks Λ → ℝ) (U : AmbientLinks Λ) (x : Λ) (i : Fin 8) :
    lieDerivLink B f U x i =
      fderiv ℝ f U (Function.update 0 x (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x)) := by rfl

private lemma hasDerivAt_exp_neg_smul_mul (A M : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * M)
      (-A * (NormedSpace.exp ((-t) • A) * M)) t :=
  (((hasDerivAt_exp_smul_const' A (-t)).scomp t (hasDerivAt_id t).fun_neg).mul_const M).congr_deriv
    (by simp [mul_assoc])

/-- Curve derivative characterization
$\left.\frac{d}{dt}\right|_{t=0} f(U[x \mapsto \exp(-t T_i) U_x]) = \boldsymbol{e}_{x,i}(f)(U)$. -/
theorem hasDerivAt_exp_update_lieDerivLink {Λ : Type*} [Finite Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {f : AmbientLinks Λ → ℝ} {U : AmbientLinks Λ}
    (hf : DifferentiableAt ℝ f U) (x : Λ) (i : Fin 8) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update U x
      (NormedSpace.exp ((-t) • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)) * U x)))
      (lieDerivLink B f U x i) 0 := by
  let _ : Fintype Λ := Fintype.ofFinite Λ
  have hmul : HasDerivAt
      (fun t : ℝ ↦ NormedSpace.exp ((-t) • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)) * U x)
      (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x) 0 :=
    (hasDerivAt_exp_neg_smul_mul (B.T i : Matrix _ _ ℂ) (U x) 0).congr_deriv
      (by simp [NormedSpace.exp_zero])
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update U x
      (NormedSpace.exp ((-t) • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)) * U x))
      (Function.update 0 x (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x)) 0 := by
    refine hasDerivAt_pi_apply fun y ↦ ?_
    by_cases hy : y = x
    · subst hy; simpa only [Function.update_self] using hmul
    · simpa only [Function.update_of_ne hy, Pi.zero_apply] using hasDerivAt_const (0 : ℝ) (U y)
  have hf' : HasFDerivAt f (fderiv ℝ f U) (Function.update U x
      (NormedSpace.exp ((-(0 : ℝ)) • (B.T i : Matrix (Fin 3) (Fin 3) ℂ)) * U x)) := by
    rw [show Function.update U x (NormedSpace.exp ((-(0 : ℝ)) • (B.T i : Matrix _ _ ℂ)) * U x) = U
      by simp [NormedSpace.exp_zero]]
    exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hupd

/-- Complex matrix-entry action $\boldsymbol{e}_{x,i}(U_{x,rc}) = (-T_i U_x)_{rc}$. -/
theorem fderiv_entry_lieDerivDir {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (U : AmbientLinks Λ) (x : Λ) (i : Fin 8) (r c : Fin 3) :
    fderiv ℝ (fun V : AmbientLinks Λ ↦ V x r c) U
      (Function.update 0 x (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x)) =
      (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x) r c := by
  change fderiv ℝ ⇑(evalLinkEntryCLM x r c) U _ = _
  rw [(evalLinkEntryCLM x r c).fderiv, evalLinkEntryCLM_apply, Function.update_self]

/-- Real-part matrix-entry action $\boldsymbol{e}_{x,i}(\mathrm{Re}\,U_{x,rc}) =
\mathrm{Re}((-T_i U_x)_{rc})$. -/
@[simp] theorem lieDerivLink_entry_re {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (U : AmbientLinks Λ) (x : Λ) (i : Fin 8) (r c : Fin 3) :
    lieDerivLink B (fun V : AmbientLinks Λ ↦ (V x r c).re) U x i =
      ((-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x) r c).re := by
  rw [lieDerivLink_def]; change fderiv ℝ ⇑(Complex.reCLM.comp (evalLinkEntryCLM x r c)) U _ = _
  rw [(Complex.reCLM.comp (evalLinkEntryCLM x r c)).fderiv, ContinuousLinearMap.comp_apply,
    evalLinkEntryCLM_apply, Complex.reCLM_apply, Function.update_self]

/-- Imaginary-part matrix-entry action $\boldsymbol{e}_{x,i}(\mathrm{Im}\,U_{x,rc}) =
\mathrm{Im}((-T_i U_x)_{rc})$. -/
@[simp] theorem lieDerivLink_entry_im {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (U : AmbientLinks Λ) (x : Λ) (i : Fin 8) (r c : Fin 3) :
    lieDerivLink B (fun V : AmbientLinks Λ ↦ (V x r c).im) U x i =
      ((-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * U x) r c).im := by
  rw [lieDerivLink_def]; change fderiv ℝ ⇑(Complex.imCLM.comp (evalLinkEntryCLM x r c)) U _ = _
  rw [(Complex.imCLM.comp (evalLinkEntryCLM x r c)).fderiv, ContinuousLinearMap.comp_apply,
    evalLinkEntryCLM_apply, Complex.imCLM_apply, Function.update_self]

/-- $\mathfrak{su}(3)$-valued action force $\sum_{i=0}^7 \boldsymbol{e}_{x,i}(\mathcal{S})(U)\,T_i$
at each lattice link $x \in \Lambda$. -/
def su3Force {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) : LatticeMomenta Λ :=
  fun x ↦ ∑ i : Fin 8, lieDerivLink B S (coeLinks U) x i • B.T i
lemma su3Force_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) :
    su3Force B S U = fun x ↦ ∑ i : Fin 8, lieDerivLink B S (coeLinks U) x i • B.T i := by rfl
@[simp, grind =] lemma su3Force_apply {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) (x : Λ) :
    su3Force B S U x = ∑ i : Fin 8, lieDerivLink B S (coeLinks U) x i • B.T i := by rfl

/-- Basis-free inner-product characterization of `su3Force`:
$\langle \mathrm{su3Force}_x(U), Q\rangle = D\mathcal{S}(U)(\mathrm{update}\ 0\ x\ (-Q U_x))$ for
every $Q \in \mathfrak{su}(3)$. -/
theorem traceBilinForm_su3Force {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ)
    (x : Λ) (Q : LieAlgebra.Unitary.su (Fin 3)) :
    LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (su3Force B S U x : Matrix (Fin 3) (Fin 3) ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) =
      fderiv ℝ S (coeLinks U) (Function.update 0 x
        (-(Q : Matrix (Fin 3) (Fin 3) ℂ) * (U x : Matrix (Fin 3) (Fin 3) ℂ))) := by
  have hQ_upd : Function.update (0 : AmbientLinks Λ) x
      (-(Q : Matrix _ _ ℂ) * (U x : Matrix _ _ ℂ)) =
      ∑ i : Fin 8, su3Coord B Q i • Function.update (0 : AmbientLinks Λ) x
        (-(B.T i : Matrix (Fin 3) (Fin 3) ℂ) * (U x : Matrix (Fin 3) (Fin 3) ℂ)) := by
    ext y : 1; rw [Finset.sum_apply]; by_cases hy : y = x
    · subst hy; simp only [Function.update_self, Pi.smul_apply]
      conv_lhs => rw [su3_coe_eq_sum_coord_smul B Q]
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← smul_neg, smul_mul_assoc]
    · simp [Function.update_of_ne hy]
  rw [hQ_upd, map_sum, show (su3Force B S U x : Matrix (Fin 3) (Fin 3) ℂ) =
    ∑ i : Fin 8, lieDerivLink B S (coeLinks U) x i • (B.T i : Matrix _ _ ℂ) by
      rw [su3Force_apply]; push_cast; rfl, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, LieAlgebra.Unitary.traceBilinForm_comm,
    ← su3Coord_def, map_smul, smul_eq_mul, lieDerivLink_def, coeLinks_apply, mul_comm]

/-- `su3Force` is canonically independent of the chosen orthonormal basis `B` of
$\mathfrak{su}(3)$. -/
theorem su3Force_indep_basis {Λ : Type*} [DecidableEq Λ]
    (B₁ B₂ : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (U : LatticeLinks Λ) :
    su3Force B₁ S U = su3Force B₂ S U := by
  ext x : 1
  let D : LieAlgebra.Unitary.su (Fin 3) := su3Force B₁ S U x - su3Force B₂ S U x
  have hD : LieAlgebra.Unitary.traceBilinForm (Fin 3)
      (D : Matrix _ _ ℂ) (D : Matrix _ _ ℂ) = 0 := by
    change LieAlgebra.Unitary.traceBilinForm (Fin 3)
      ((su3Force B₁ S U x : Matrix _ _ ℂ) - (su3Force B₂ S U x : Matrix _ _ ℂ)) _ = 0
    rw [map_sub, LinearMap.sub_apply, traceBilinForm_su3Force B₁, traceBilinForm_su3Force B₂,
      sub_self]
  exact sub_eq_zero.mp (Subtype.ext ((LieAlgebra.Unitary.traceBilinForm_self_eq_zero_iff _).mp hD))

/-- Predicate stating that $(U(t), P(t))$ satisfies the $\mathrm{SU}(3)$ Hamilton equations of
motion $\dot{U}_x = -P_x U_x$ and $\dot{P}_x = -\mathrm{su3Force}_x(U)$. -/
def IsSu3HamiltonianTrajectory {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ)
    (U : ℝ → LatticeLinks Λ) (P : ℝ → LatticeMomenta Λ) : Prop :=
  ∀ t : ℝ,
    (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ (U s x : Matrix (Fin 3) (Fin 3) ℂ))
      (-(P t x : Matrix (Fin 3) (Fin 3) ℂ) * (U t x : Matrix (Fin 3) (Fin 3) ℂ)) t) ∧
    (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ P s x) (-su3Force B S (U t) x) t)
lemma isSu3HamiltonianTrajectory_def {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ)
    (U : ℝ → LatticeLinks Λ) (P : ℝ → LatticeMomenta Λ) :
    IsSu3HamiltonianTrajectory B S U P = ∀ t : ℝ,
      (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ (U s x : Matrix (Fin 3) (Fin 3) ℂ))
        (-(P t x : Matrix (Fin 3) (Fin 3) ℂ) * (U t x : Matrix (Fin 3) (Fin 3) ℂ)) t) ∧
      (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ P s x) (-su3Force B S (U t) x) t) := by rfl
@[simp, grind =] lemma isSu3HamiltonianTrajectory_iff {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ)
    (U : ℝ → LatticeLinks Λ) (P : ℝ → LatticeMomenta Λ) :
    IsSu3HamiltonianTrajectory B S U P ↔ ∀ t : ℝ,
      (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ (U s x : Matrix (Fin 3) (Fin 3) ℂ))
        (-(P t x : Matrix (Fin 3) (Fin 3) ℂ) * (U t x : Matrix (Fin 3) (Fin 3) ℂ)) t) ∧
      (∀ x : Λ, HasDerivAt (fun s : ℝ ↦ P s x) (-su3Force B S (U t) x) t) := Iff.rfl

private lemma hasDerivAt_su3KineticEnergy {Λ : Type*} [Fintype Λ] (B : Su3OrthonormalBasis)
    {P : ℝ → LatticeMomenta Λ} {P' : LatticeMomenta Λ} {t : ℝ}
    (hP : ∀ x : Λ, HasDerivAt (fun s : ℝ ↦ P s x) (P' x) t) :
    HasDerivAt (fun s : ℝ ↦ su3KineticEnergy (P s))
      (∑ x : Λ, LieAlgebra.Unitary.traceBilinForm (Fin 3)
        (P t x : Matrix (Fin 3) (Fin 3) ℂ) (P' x : Matrix (Fin 3) (Fin 3) ℂ)) t := by
  rw [show (fun s : ℝ ↦ su3KineticEnergy (P s)) = fun s : ℝ ↦ (1 / 2 : ℝ) *
      ∑ x : Λ, ∑ i : Fin 8, su3Coord B (P s x) i * su3Coord B (P s x) i by
    ext s; rw [su3KineticEnergy_eq_sum_traceBilinForm]; congr 1
    exact Finset.sum_congr rfl fun x _ ↦ su3_traceBilinForm_eq_sum_coord B (P s x) (P s x)]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ x : Λ, ∑ i : Fin 8, su3Coord B (P s x) i * su3Coord B (P s x) i)
      (∑ x : Λ, ∑ i : Fin 8, 2 * (su3Coord B (P t x) i * su3Coord B (P' x) i)) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun i _ ↦ ?_
    have hc : HasDerivAt (fun s : ℝ ↦ su3CoordCLM B i (P s x)) (su3CoordCLM B i (P' x)) t :=
      (su3CoordCLM B i).hasFDerivAt.comp_hasDerivAt t (hP x)
    simp_rw [su3CoordCLM_apply] at hc; exact (hc.mul hc).congr_deriv (by ring)
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [su3_traceBilinForm_eq_sum_coord B (P t x) (P' x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma ambient_eq_sum_update {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (V : AmbientLinks Λ) :
    V = ∑ x : Λ, Function.update (0 : AmbientLinks Λ) x (V x) := by
  ext y : 1; rw [Finset.sum_apply, Finset.sum_eq_single y] <;>
    [simp; (intro x _ hxy; simp [Function.update_of_ne (Ne.symm hxy)]);
      (intro hy; exact absurd (Finset.mem_univ y) hy)]

/-- Exact energy conservation $\frac{d}{dt}\mathcal{H}(U(t), P(t)) = 0$ along the $\mathrm{SU}(3)$
equations of motion for the repaired positive-definite Hamiltonian `su3Hamiltonian`. -/
theorem hasDerivAt_su3Hamiltonian_eq_zero {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ}
    {U : ℝ → LatticeLinks Λ} {P : ℝ → LatticeMomenta Λ}
    (htraj : IsSu3HamiltonianTrajectory B S U P) {t : ℝ}
    (hS : DifferentiableAt ℝ S (coeLinks (U t))) :
    HasDerivAt (fun s : ℝ ↦ su3Hamiltonian S (U s) (P s)) 0 t := by
  obtain ⟨hU, hP⟩ := (isSu3HamiltonianTrajectory_iff B S U P).mp htraj t
  refine ((hasDerivAt_su3KineticEnergy B hP).add
    (hS.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi_apply hU))).congr_deriv ?_
  conv_lhs =>
    arg 2
    rw [ambient_eq_sum_update
      (fun x : Λ ↦ -(P t x : Matrix (Fin 3) (Fin 3) ℂ) * (U t x : Matrix (Fin 3) (Fin 3) ℂ)),
      map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [← traceBilinForm_su3Force B S (U t) x (P t x)]
  change LieAlgebra.Unitary.traceBilinForm (Fin 3) (P t x : Matrix _ _ ℂ)
      (-(su3Force B S (U t) x : Matrix _ _ ℂ)) + _ = 0
  rw [map_neg, LieAlgebra.Unitary.traceBilinForm_comm, neg_add_cancel]

/-- Global constancy $\mathcal{H}(U(t), P(t)) = \mathcal{H}(U(0), P(0))$ along any differentiable
trajectory solving the $\mathrm{SU}(3)$ Hamilton equations of motion. -/
theorem su3Hamiltonian_eq_of_trajectory {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (B : Su3OrthonormalBasis) {S : AmbientLinks Λ → ℝ} (hS : Differentiable ℝ S)
    {U : ℝ → LatticeLinks Λ} {P : ℝ → LatticeMomenta Λ}
    (htraj : IsSu3HamiltonianTrajectory B S U P) (t : ℝ) :
    su3Hamiltonian S (U t) (P t) = su3Hamiltonian S (U 0) (P 0) := by
  have hd := fun s ↦ hasDerivAt_su3Hamiltonian_eq_zero B htraj (hS (coeLinks (U s)))
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Planar $\mathrm{SO}(2) \subset \mathrm{SU}(3)$ rotation matrix embedding in the upper-left
$2 \times 2$ block for $c^2 + s^2 = 1$. -/
def su2RotMat (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(c : ℂ), -(s : ℂ), 0], ![(s : ℂ), (c : ℂ), 0], ![0, 0, 1]]
lemma su2RotMat_def (c s : ℝ) :
    su2RotMat c s = ![![(c : ℂ), -(s : ℂ), 0], ![(s : ℂ), (c : ℂ), 0], ![0, 0, 1]] := by rfl

/-- `su2RotMat c s` belongs to $\mathrm{SU}(3)$ whenever $c^2 + s^2 = 1$. -/
theorem su2RotMat_mem_specialUnitaryGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    su2RotMat c s ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, ?_⟩
  · rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    refine ⟨Matrix.ext fun r col ↦ ?_, Matrix.ext fun r col ↦ ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.one_apply]
      fin_cases r <;> fin_cases col <;> simp [su2RotMat, Complex.ext_iff] <;> nlinarith [hcs]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, Matrix.one_apply]
      fin_cases r <;> fin_cases col <;> simp [su2RotMat, Complex.ext_iff] <;> nlinarith [hcs]
  · rw [Matrix.det_fin_three]; simp [su2RotMat, Complex.ext_iff]; nlinarith [hcs]

/-- Element of $\mathrm{SU}(3)$ defined by `su2RotMat c s` for $c^2 + s^2 = 1$. -/
def su2RotLink (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨su2RotMat c s, su2RotMat_mem_specialUnitaryGroup hcs⟩
lemma su2RotLink_def (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    su2RotLink c s hcs = ⟨su2RotMat c s, su2RotMat_mem_specialUnitaryGroup hcs⟩ := by rfl
@[simp, grind =] lemma su2RotLink_coe (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (su2RotLink c s hcs : Matrix (Fin 3) (Fin 3) ℂ) = su2RotMat c s := by rfl

/-- Real trace $\mathrm{Re}\,\mathrm{tr}(T_i\,R(c, s))$ of the $i$-th anti-Hermitian Gell-Mann
generator against `su2RotMat c s`. -/
theorem re_trace_gellMannT_mul_su2RotMat (c s : ℝ) (i : Fin 8) :
    (Matrix.trace ((gellMannAntiHermitianBasis.T i : Matrix (Fin 3) (Fin 3) ℂ) *
      su2RotMat c s)).re = if i = 0 then Real.sqrt 2 * s else 0 := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]; ring

/-- Second-order real trace $-\mathrm{Re}\,\mathrm{tr}(T_i (T_0\,R(c, s)))$ of anti-Hermitian
Gell-Mann generators against `su2RotMat c s`. -/
theorem re_trace_gellMannT_mul_gellMannT_zero_mul_su2RotMat (c s : ℝ) (i : Fin 8) :
    -(Matrix.trace ((gellMannAntiHermitianBasis.T i : Matrix (Fin 3) (Fin 3) ℂ) *
      ((gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * su2RotMat c s))).re =
      if i = 0 then c else 0 := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]; ring_nf; rw [hs2]; ring
  all_goals simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]

/-- Real $(0, 0)$-entry of `-T_j * R(c, s)` for `gellMannAntiHermitianBasis` and `su2RotMat`. -/
theorem re_neg_gellMannT_mul_su2RotMat_zero_zero (c s : ℝ) (j : Fin 8) :
    ((-(gellMannAntiHermitianBasis.T j : Matrix (Fin 3) (Fin 3) ℂ) * su2RotMat c s) 0 0).re =
      if j = 0 then -(Real.sqrt 2 / 2 * s) else 0 := by
  rw [Matrix.neg_mul, Matrix.neg_apply, Complex.neg_re, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]

/-- Real $(0, 0)$-entry of `(-T_0) * ((-T_0) * R(c, s))` for `gellMannAntiHermitianBasis` and
`su2RotMat`. -/
theorem re_neg_gellMannT_zero_sq_mul_su2RotMat_zero_zero (c s : ℝ) :
    ((-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) *
      (-(gellMannAntiHermitianBasis.T 0 : Matrix (Fin 3) (Fin 3) ℂ) * su2RotMat c s)) 0 0).re =
      -(c / 2) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]
  ring_nf; rw [hs2]; ring

/-- Single-link real Wilson-type action $\mathcal{S}(U) = -2\,\mathrm{Re}(U_{00})$ on `Unit`. -/
def solitonAction (U : AmbientLinks Unit) : ℝ := -2 * (U () 0 0).re
lemma solitonAction_def (U : AmbientLinks Unit) : solitonAction U = -2 * (U () 0 0).re := by rfl

private def solitonActionCLM : AmbientLinks Unit →L[ℝ] ℝ :=
  (-2 : ℝ) • (Complex.reCLM.comp (evalLinkEntryCLM () 0 0))

private def solC (t : ℝ) : ℝ := (1 - Real.sinh t ^ 2) / Real.cosh t ^ 2
private def solS (t : ℝ) : ℝ := 2 * Real.sinh t / Real.cosh t ^ 2

/-- Pythagorean identity for the hyperbolic soliton rotation coordinates. -/
theorem solitonCos_sq_add_solitonSin_sq (t : ℝ) :
    ((1 - Real.sinh t ^ 2) / Real.cosh t ^ 2) ^ 2 +
      (2 * Real.sinh t / Real.cosh t ^ 2) ^ 2 = 1 := by
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  field_simp; nlinarith [Real.cosh_sq_sub_sinh_sq t]

/-- Exact global analytic $\mathrm{SU}(3)$ link trajectory on `Unit` driven by `solitonAction`. -/
def solitonLinks (t : ℝ) : LatticeLinks Unit :=
  fun _ ↦ su2RotLink ((1 - Real.sinh t ^ 2) / Real.cosh t ^ 2)
    (2 * Real.sinh t / Real.cosh t ^ 2) (solitonCos_sq_add_solitonSin_sq t)
lemma solitonLinks_def (t : ℝ) :
    solitonLinks t = fun _ ↦ su2RotLink ((1 - Real.sinh t ^ 2) / Real.cosh t ^ 2)
      (2 * Real.sinh t / Real.cosh t ^ 2) (solitonCos_sq_add_solitonSin_sq t) := by rfl
@[simp, grind =] lemma solitonLinks_apply_coe (t : ℝ) (x : Unit) :
    (solitonLinks t x : Matrix (Fin 3) (Fin 3) ℂ) =
      su2RotMat ((1 - Real.sinh t ^ 2) / Real.cosh t ^ 2)
        (2 * Real.sinh t / Real.cosh t ^ 2) := by rfl

/-- Exact global analytic $\mathfrak{su}(3)$ momentum trajectory on `Unit` driven by
`solitonAction`. -/
def solitonMomenta (t : ℝ) : LatticeMomenta Unit :=
  fun _ ↦ (2 * Real.sqrt 2 / Real.cosh t) • gellMannAntiHermitianBasis.T 0
lemma solitonMomenta_def (t : ℝ) :
    solitonMomenta t =
      fun _ ↦ (2 * Real.sqrt 2 / Real.cosh t) • gellMannAntiHermitianBasis.T 0 := by rfl
@[simp, grind =] lemma solitonMomenta_apply (t : ℝ) (x : Unit) :
    solitonMomenta t x =
      (2 * Real.sqrt 2 / Real.cosh t) • gellMannAntiHermitianBasis.T 0 := by rfl

private lemma su3Force_solitonLinks (t : ℝ) :
    su3Force gellMannAntiHermitianBasis solitonAction (solitonLinks t) () =
      (2 * Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2) • gellMannAntiHermitianBasis.T 0 := by
  have hderiv : ∀ i : Fin 8,
      lieDerivLink gellMannAntiHermitianBasis solitonAction (coeLinks (solitonLinks t)) () i =
        if i = 0 then 2 * Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2 else 0 := fun i ↦ by
    rw [lieDerivLink_def, show solitonAction = ⇑solitonActionCLM from rfl, solitonActionCLM.fderiv]
    change -2 * (((-(gellMannAntiHermitianBasis.T i : Matrix (Fin 3) (Fin 3) ℂ) *
      su2RotMat (solC t) (solS t)) 0 0).re) = _
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · simp only [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat, Pi.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.neg_re,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.zero_re, Complex.zero_im, Fin.isValue]; dsimp [solS]; ring
    all_goals simp [gellMannAntiHermitianBasis, gellMannEmbedMat, su2RotMat]
  rw [su3Force_apply]; simp_rw [hderiv]; rw [Finset.sum_eq_single 0] <;>
    [simp; (intro i _ hi; simp [hi]); (intro h0; exact absurd (Finset.mem_univ 0) h0)]

/-- `(solitonLinks, solitonMomenta)` solves the exact $\mathrm{SU}(3)$ Hamilton equations of motion
on all of $\mathbb{R}$, conserves `su3Hamiltonian`, and strictly violates conservation of
`su3HamiltonianPaper`. -/
theorem solitonTrajectory_hamiltonianPaper_not_conserved :
    ContDiff ℝ 3 solitonAction ∧
      IsSu3HamiltonianTrajectory gellMannAntiHermitianBasis solitonAction
        solitonLinks solitonMomenta ∧
      (∀ t : ℝ, su3Hamiltonian solitonAction (solitonLinks t) (solitonMomenta t) = 2) ∧
      su3HamiltonianPaper solitonAction (solitonLinks 1) (solitonMomenta 1) ≠
        su3HamiltonianPaper solitonAction (solitonLinks 0) (solitonMomenta 0) := by
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htraj : IsSu3HamiltonianTrajectory gellMannAntiHermitianBasis solitonAction
      solitonLinks solitonMomenta := by
    rw [isSu3HamiltonianTrajectory_iff]; intro t
    have hc_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hc2_ne : Real.cosh t ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
    have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hd_cosh2 : HasDerivAt (fun s : ℝ ↦ Real.cosh s ^ 2)
        (2 * Real.cosh t * Real.sinh t) t :=
      ((Real.hasDerivAt_cosh t).fun_pow 2).congr_deriv (by ring)
    let dc : ℝ := -(4 * Real.sinh t / Real.cosh t ^ 3)
    let ds : ℝ := 2 * (1 - Real.sinh t ^ 2) / Real.cosh t ^ 3
    let pm : ℝ := 2 * Real.sqrt 2 / Real.cosh t
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - Real.sinh s ^ 2)
        (-(2 * Real.sinh t * Real.cosh t)) t :=
      (((Real.hasDerivAt_sinh t).fun_pow 2).const_sub 1).congr_deriv (by ring)
    have hd_c : HasDerivAt solC dc t := (hnum.div hd_cosh2 hc2_ne).congr_deriv
      (by dsimp [dc]; field_simp; linear_combination -2 * Real.sinh t * hid)
    have hd_s : HasDerivAt solS ds t :=
      (((Real.hasDerivAt_sinh t).const_mul 2).div hd_cosh2 hc2_ne).congr_deriv
        (by dsimp [ds]; field_simp; linear_combination hid)
    have hd_cC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_c
    have hd_sC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_s
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · cases x; refine hasDerivAt_pi_apply fun r ↦ hasDerivAt_pi_apply fun c ↦ ?_
      change HasDerivAt (fun s : ℝ ↦ su2RotMat (solC s) (solS s) r c)
        ((-(pm • gellMannEmbedMat (Pi.single 0 1)) * su2RotMat (solC t) (solS t)) r c) t
      rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.smul_apply]
      fin_cases r <;> fin_cases c
      · exact hd_cC.congr_deriv (by
          simp [gellMannEmbedMat, su2RotMat, Complex.ext_iff]
          dsimp [dc, pm, solS]; field_simp; ring_nf; rw [hs2]; ring)
      · exact hd_sC.fun_neg.congr_deriv (by
          simp [gellMannEmbedMat, su2RotMat, Complex.ext_iff]
          dsimp [ds, pm, solC]; field_simp; ring_nf; rw [hs2]; ring)
      · simpa [su2RotMat, gellMannEmbedMat] using hasDerivAt_const t (0 : ℂ)
      · exact hd_sC.congr_deriv (by
          simp [gellMannEmbedMat, su2RotMat, Complex.ext_iff]
          dsimp [ds, pm, solC]; field_simp; ring_nf; rw [hs2]; ring)
      · exact hd_cC.congr_deriv (by
          simp [gellMannEmbedMat, su2RotMat, Complex.ext_iff]
          dsimp [dc, pm, solS]; field_simp; ring_nf; rw [hs2]; ring)
      all_goals simpa [su2RotMat, gellMannEmbedMat] using hasDerivAt_const t _
    · cases x; rw [su3Force_solitonLinks]
      have hd_div : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt 2 / Real.cosh s)
          (-(2 * Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2)) t := by
        simpa only [div_eq_mul_inv] using
          (((Real.hasDerivAt_cosh t).fun_inv hc_ne).const_mul (2 * Real.sqrt 2)).congr_deriv
            (by field_simp)
      exact (hd_div.smul_const (gellMannAntiHermitianBasis.T 0)).congr_deriv (by rw [neg_smul])
  have hnorm_P : ∀ t : ℝ, su3KineticEnergy (solitonMomenta t) = 4 / Real.cosh t ^ 2 := fun t ↦ by
    rw [su3KineticEnergy_eq_sum_traceBilinForm, Fintype.sum_unique]
    change (1 / 2 : ℝ) * LieAlgebra.Unitary.traceBilinForm (Fin 3)
      ((2 * Real.sqrt 2 / Real.cosh t) • (gellMannAntiHermitianBasis.T 0 : Matrix _ _ ℂ))
      ((2 * Real.sqrt 2 / Real.cosh t) • (gellMannAntiHermitianBasis.T 0 : Matrix _ _ ℂ)) = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      gellMannAntiHermitianBasis.traceBilinForm_T]; simp only [↓reduceIte, mul_one]
    field_simp [(Real.cosh_pos t).ne']; ring_nf; rw [hs2]; ring
  have hS_val : ∀ t : ℝ, solitonAction (coeLinks (solitonLinks t)) = -2 * solC t := fun t ↦ by
    rw [solitonAction_def, coeLinks_apply, solitonLinks_apply_coe, su2RotMat_def]
    simp only [Matrix.cons_val_zero, Complex.ofReal_re, solC]
  have hH0 : su3Hamiltonian solitonAction (solitonLinks 0) (solitonMomenta 0) = 2 := by
    rw [su3Hamiltonian_def, hnorm_P 0, hS_val 0]; simp [solC]; norm_num
  refine ⟨solitonActionCLM.contDiff, htraj,
    fun t ↦ (su3Hamiltonian_eq_of_trajectory gellMannAntiHermitianBasis
      solitonActionCLM.differentiable htraj t).trans hH0, ?_⟩
  rw [su3HamiltonianPaper_def, su3HamiltonianPaper_def,
    su3KineticEnergyPaper_eq_neg_su3KineticEnergy, su3KineticEnergyPaper_eq_neg_su3KineticEnergy,
    hnorm_P 1, hnorm_P 0, hS_val 1, hS_val 0]; dsimp [solC]
  simp only [Real.cosh_zero, Real.sinh_zero]
  have hs1 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_pos (Real.sinh_pos_iff.mpr zero_lt_one)
  have hc2_ne : Real.cosh 1 ^ 2 ≠ 0 := by positivity
  intro heq; field_simp at heq; nlinarith [hs1, Real.cosh_sq_sub_sinh_sq 1, heq]

/-! ### 3. Exact Subsystem Flows and Multi-Stage Splitting Methods on $\mathrm{SU}(3)^\Lambda$ -/

/-- Exact exponential left-translation $\exp(-t P)\,U \in \mathrm{SU}(3)$ of a single link
$U \in \mathrm{SU}(3)$ by a momentum $P \in \mathfrak{su}(3)$. -/
def su3ExpLink (t : ℝ) (P : LieAlgebra.Unitary.su (Fin 3))
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) : Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨NormedSpace.exp ((-t) • (P : Matrix (Fin 3) (Fin 3) ℂ)) * (U : Matrix (Fin 3) (Fin 3) ℂ),
    Submonoid.mul_mem _
      ((Matrix.forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero
        (P : Matrix (Fin 3) (Fin 3) ℂ)).mpr
        ⟨LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su P.2,
          LieAlgebra.Unitary.trace_eq_zero_of_mem_su P.2⟩ (-t)) U.2⟩
lemma su3ExpLink_def (t : ℝ) (P : LieAlgebra.Unitary.su (Fin 3))
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    (su3ExpLink t P U : Matrix (Fin 3) (Fin 3) ℂ) =
      NormedSpace.exp ((-t) • (P : Matrix (Fin 3) (Fin 3) ℂ)) *
        (U : Matrix (Fin 3) (Fin 3) ℂ) := by rfl
@[simp, grind =] lemma su3ExpLink_coe (t : ℝ) (P : LieAlgebra.Unitary.su (Fin 3))
    (U : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    (su3ExpLink t P U : Matrix (Fin 3) (Fin 3) ℂ) =
      NormedSpace.exp ((-t) • (P : Matrix (Fin 3) (Fin 3) ℂ)) *
        (U : Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Exact kinetic link update $e^{t \hat{\mathcal{T}}}(U_0, P_0) = (\exp(-t P_0) U_0, P_0)$ on
$\mathrm{SU}(3)^\Lambda \times \mathfrak{su}(3)^\Lambda$. -/
def su3LinkUpdate {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  (fun x ↦ su3ExpLink t (z.2 x) (z.1 x), z.2)
lemma su3LinkUpdate_def {Λ : Type*} (t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3LinkUpdate t z = (fun x ↦ su3ExpLink t (z.2 x) (z.1 x), z.2) := by rfl
lemma su3LinkUpdate_fst_apply {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) (x : Λ) :
    (su3LinkUpdate t z).1 x = su3ExpLink t (z.2 x) (z.1 x) := by rfl
@[simp, grind =] lemma su3LinkUpdate_fst_coe {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) (x : Λ) :
    ((su3LinkUpdate t z).1 x : Matrix (Fin 3) (Fin 3) ℂ) =
      NormedSpace.exp ((-t) • (z.2 x : Matrix (Fin 3) (Fin 3) ℂ)) *
        (z.1 x : Matrix (Fin 3) (Fin 3) ℂ) := by rfl
@[simp, grind =] lemma su3LinkUpdate_snd {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : (su3LinkUpdate t z).2 = z.2 := by rfl

@[simp, grind =] theorem su3LinkUpdate_zero {Λ : Type*} (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3LinkUpdate 0 z = z := by
  rcases z with ⟨U, P⟩; rw [su3LinkUpdate_def]
  ext x : 2 <;> [ (apply Subtype.ext; simp [NormedSpace.exp_zero]); rfl ]

/-- One-parameter flow group law for `su3LinkUpdate`. -/
theorem su3LinkUpdate_add {Λ : Type*} (s t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3LinkUpdate s (su3LinkUpdate t z) = su3LinkUpdate (s + t) z := by
  rcases z with ⟨U, P⟩; ext x : 2
  · apply Subtype.ext; simp only [su3LinkUpdate_fst_coe, su3LinkUpdate_snd]
    rw [← mul_assoc, ← NormedSpace.exp_add_smul (P x : Matrix (Fin 3) (Fin 3) ℂ) (-s) (-t),
      show (-s + -t : ℝ) = -(s + t) by ring]
  · rfl

@[simp, grind =] theorem su3LinkUpdate_neg_cancel {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3LinkUpdate (-t) (su3LinkUpdate t z) = z := by
  rw [su3LinkUpdate_add, neg_add_cancel, su3LinkUpdate_zero]

@[simp, grind =] theorem su3LinkUpdate_cancel_neg {Λ : Type*} (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3LinkUpdate t (su3LinkUpdate (-t) z) = z := by
  rw [su3LinkUpdate_add, add_neg_cancel, su3LinkUpdate_zero]

/-- Exact subsystem ODE $\frac{d}{dt} U_x(t) = -(P_{0,x})\,U_x(t)$ solved by `su3LinkUpdate`. -/
theorem hasDerivAt_su3LinkUpdate {Λ : Type*} (t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ)
    (x : Λ) :
    HasDerivAt (fun s : ℝ ↦ ((su3LinkUpdate s z).1 x : Matrix (Fin 3) (Fin 3) ℂ))
      (-(z.2 x : Matrix (Fin 3) (Fin 3) ℂ) *
        ((su3LinkUpdate t z).1 x : Matrix (Fin 3) (Fin 3) ℂ)) t := by
  simp only [su3LinkUpdate_fst_coe]
  exact hasDerivAt_exp_neg_smul_mul (z.2 x : Matrix _ _ ℂ) (z.1 x : Matrix _ _ ℂ) t

/-- Exact action momentum update
$e^{t \hat{\mathcal{S}}}(U_0, P_0) = (U_0, P_0 - t\,\mathrm{su3Force}(U_0))$ on
$\mathrm{SU}(3)^\Lambda \times \mathfrak{su}(3)^\Lambda$. -/
def su3MomentumUpdate {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  (z.1, z.2 - t • su3Force B S z.1)
lemma su3MomentumUpdate_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3MomentumUpdate B S t z = (z.1, z.2 - t • su3Force B S z.1) := by rfl
@[simp, grind =] lemma su3MomentumUpdate_fst {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (su3MomentumUpdate B S t z).1 = z.1 := by rfl
@[simp, grind =] lemma su3MomentumUpdate_snd {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    (su3MomentumUpdate B S t z).2 = z.2 - t • su3Force B S z.1 := by rfl

@[simp, grind =] theorem su3MomentumUpdate_zero {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3MomentumUpdate B S 0 z = z := by ext <;> simp [su3MomentumUpdate_def]

/-- One-parameter flow group law for `su3MomentumUpdate`. -/
theorem su3MomentumUpdate_add {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (s t : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3MomentumUpdate B S s (su3MomentumUpdate B S t z) = su3MomentumUpdate B S (s + t) z := by
  ext <;> simp [su3MomentumUpdate_def, add_smul, sub_eq_add_neg, add_assoc]

@[simp, grind =] theorem su3MomentumUpdate_neg_cancel {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3MomentumUpdate B S (-t) (su3MomentumUpdate B S t z) = z := by
  rw [su3MomentumUpdate_add, neg_add_cancel, su3MomentumUpdate_zero]

@[simp, grind =] theorem su3MomentumUpdate_cancel_neg {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3MomentumUpdate B S t (su3MomentumUpdate B S (-t) z) = z := by
  rw [su3MomentumUpdate_add, add_neg_cancel, su3MomentumUpdate_zero]

/-- Exact subsystem ODE $\frac{d}{dt} P_x(t) = -\mathrm{su3Force}_x(U_0)$ solved by
`su3MomentumUpdate`. -/
theorem hasDerivAt_su3MomentumUpdate {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (t : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) (x : Λ) :
    HasDerivAt (fun s : ℝ ↦ (su3MomentumUpdate B S s z).2 x)
      (-su3Force B S (su3MomentumUpdate B S t z).1 x) t := by
  simp only [su3MomentumUpdate_snd, su3MomentumUpdate_fst, Pi.sub_apply, Pi.smul_apply]
  exact (((hasDerivAt_id t).smul_const (su3Force B S z.1 x)).const_sub (z.2 x)).congr_deriv
    (by simp)

/-- Multi-stage $\mathrm{SU}(3)$ splitting method composing link updates `su3LinkUpdate` and
momentum updates `su3MomentumUpdate` left-to-right across stage weights $(a_\ell, b_\ell)$. -/
def su3SplittingMethod {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List (ℝ × ℝ)) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : LatticeLinks Λ × LatticeMomenta Λ :=
  stages.foldl (fun w ab ↦ su3MomentumUpdate B S (ab.2 * h) (su3LinkUpdate (ab.1 * h) w)) z
lemma su3SplittingMethod_def {Λ : Type*} [DecidableEq Λ] (B : Su3OrthonormalBasis)
    (S : AmbientLinks Λ → ℝ) (stages : List (ℝ × ℝ)) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3SplittingMethod B S stages h z = stages.foldl
      (fun w ab ↦ su3MomentumUpdate B S (ab.2 * h) (su3LinkUpdate (ab.1 * h) w)) z := by rfl
@[simp, grind =] lemma su3SplittingMethod_nil {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3SplittingMethod B S [] h z = z := by rfl
@[simp, grind =] lemma su3SplittingMethod_cons {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (ab : ℝ × ℝ) (stages : List (ℝ × ℝ))
    (h : ℝ) (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3SplittingMethod B S (ab :: stages) h z = su3SplittingMethod B S stages h
      (su3MomentumUpdate B S (ab.2 * h) (su3LinkUpdate (ab.1 * h) z)) := by rfl
@[simp, grind =] theorem su3SplittingMethod_zero_step {Λ : Type*} [DecidableEq Λ]
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (stages : List (ℝ × ℝ))
    (z : LatticeLinks Λ × LatticeMomenta Λ) : su3SplittingMethod B S stages 0 z = z := by
  induction stages generalizing z with | nil => rfl | cons _ _ ih => simp [ih]

private def elemFGList (stages : List ForceGradientStage) : List (ℝ ⊕ (ℝ × ℝ)) :=
  stages.flatMap fun st ↦ [Sum.inl st.a, Sum.inr (st.b, st.c)]

private lemma elemFGList_length (stages : List ForceGradientStage) :
    (elemFGList stages).length = 2 * stages.length := by
  induction stages with | nil => rfl | cons _ _ ih => simp only [elemFGList] at ih ⊢; simp; omega

private lemma elemFGList_getElem_even (stages : List ForceGradientStage) (i : ℕ)
    (hi : i < stages.length) :
    (elemFGList stages)[2 * i]'(by rw [elemFGList_length]; omega) = Sum.inl (stages[i]'hi).a := by
  induction stages generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private lemma elemFGList_getElem_odd (stages : List ForceGradientStage) (i : ℕ)
    (hi : i < stages.length) :
    (elemFGList stages)[2 * i + 1]'(by rw [elemFGList_length]; omega) =
      Sum.inr ((stages[i]'hi).b, (stages[i]'hi).c) := by
  induction stages generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private def evalElem {α : Type*} (stepA : ℝ → α → α) (stepB : ℝ → ℝ → ℝ → α → α)
    (ws : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : α) : α :=
  ws.foldl (fun w st ↦ match st with
    | Sum.inl a => stepA (a * h) w | Sum.inr (b, c) => stepB b c h w) z

private lemma evalElem_append {α : Type*} (stepA : ℝ → α → α) (stepB : ℝ → ℝ → ℝ → α → α)
    (w₁ w₂ : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : α) :
    evalElem stepA stepB (w₁ ++ w₂) h z =
      evalElem stepA stepB w₂ h (evalElem stepA stepB w₁ h z) := by
  simp [evalElem, List.foldl_append]

private lemma foldl_eq_evalElem {α : Type*} (stepA : ℝ → α → α) (stepB : ℝ → ℝ → ℝ → α → α)
    (stages : List ForceGradientStage) (h : ℝ) (z : α) :
    stages.foldl (fun w st ↦ stepB st.b st.c h (stepA (st.a * h) w)) z =
      evalElem stepA stepB (elemFGList stages) h z := by
  induction stages generalizing z with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.foldl_cons, elemFGList, List.flatMap_cons, List.cons_append,
      List.nil_append, evalElem]; exact ih _

private lemma evalElem_reverse_neg {α : Type*} (stepA : ℝ → α → α) (stepB : ℝ → ℝ → ℝ → α → α)
    (hA_neg : ∀ t z, stepA (-t) (stepA t z) = z)
    (hB_neg : ∀ b c h z, stepB b c (-h) (stepB b c h z) = z)
    (ws : List (ℝ ⊕ (ℝ × ℝ))) (h : ℝ) (z : α) :
    evalElem stepA stepB ws.reverse (-h) (evalElem stepA stepB ws h z) = z := by
  induction ws generalizing z with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.reverse_cons, evalElem_append]
    change evalElem stepA stepB [st] (-h) (evalElem stepA stepB rest.reverse (-h)
      (evalElem stepA stepB rest h (evalElem stepA stepB [st] h z))) = z
    rw [ih]; cases st with
    | inl a => simp only [evalElem, List.foldl_cons, List.foldl_nil, mul_neg]; exact hA_neg _ z
    | inr bc => exact hB_neg bc.1 bc.2 h z

private lemma list_reverse_eq_of_even_odd {α : Type*} (l : List α) (m : ℕ)
    (hlen : l.length = 2 * m + 1)
    (heven : ∀ (i : ℕ) (h1 : 2 * i < l.length) (h2 : 2 * (m - i) < l.length),
      l[2 * i]'h1 = l[2 * (m - i)]'h2)
    (hodd : ∀ (i : ℕ) (h1 : 2 * i + 1 < l.length) (h2 : 2 * (m - 1 - i) + 1 < l.length),
      l[2 * i + 1]'h1 = l[2 * (m - 1 - i) + 1]'h2) : l.reverse = l := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [List.getElem_reverse]; have hk : k < 2 * m + 1 := hlen ▸ hk₂
  rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
  · have h := heven (k / 2) (by omega) (by omega)
    simp only [show 2 * (k / 2) = k by omega,
      show 2 * (m - k / 2) = l.length - 1 - k by omega] at h; exact h.symm
  · have h := hodd (k / 2) (by omega) (by omega)
    simp only [show 2 * (k / 2) + 1 = k by omega,
      show 2 * (m - 1 - k / 2) + 1 = l.length - 1 - k by omega] at h; exact h.symm

private lemma velocitySymmetric_core_reverse {st₀ : ForceGradientStage}
    {rest : List ForceGradientStage} (hsym : IsVelocitySymmetric (st₀ :: rest)) :
    (Sum.inr (st₀.b, st₀.c) :: elemFGList rest).reverse =
      Sum.inr (st₀.b, st₀.c) :: elemFGList rest := by
  have hlen_ef := elemFGList_length rest
  have heven_val : ∀ (i : ℕ) (hi : i < (st₀ :: rest).length)
      (hk : 2 * i < (Sum.inr (st₀.b, st₀.c) :: elemFGList rest).length),
      (Sum.inr (st₀.b, st₀.c) :: elemFGList rest)[2 * i]'hk =
        Sum.inr (((st₀ :: rest)[i]'hi).b, ((st₀ :: rest)[i]'hi).c) := fun i hi hk ↦ by
    cases i with
    | zero => rfl
    | succ j => exact elemFGList_getElem_odd rest j (Nat.lt_of_succ_lt_succ hi)
  refine list_reverse_eq_of_even_odd _ rest.length (by rw [List.length_cons, hlen_ef])
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_)
  · have hi : i < (st₀ :: rest).length := by simp [hlen_ef] at h1; simp; omega
    rw [heven_val i hi h1, heven_val (rest.length - i) (by simp) h2]
    obtain ⟨hb, hc⟩ := hsym.2.2 ⟨i, hi⟩
    simp only [Fin.getElem_fin, List.length_cons, Nat.add_sub_cancel] at hb hc; rw [hb, hc]
  · have hi : i + 1 < (st₀ :: rest).length := by simp [hlen_ef] at h1; simp; omega
    have hlt : i < rest.length := by rw [List.length_cons] at hi; omega
    change (elemFGList rest)[2 * i]'(by omega) =
      (elemFGList rest)[2 * (rest.length - 1 - i)]'(by omega)
    rw [elemFGList_getElem_even rest i hlt,
      elemFGList_getElem_even rest (rest.length - 1 - i) (by omega)]
    have ha := hsym.2.1 i hi
    simp only [show (st₀ :: rest).length - 1 - i = (rest.length - 1 - i) + 1 by
      rw [List.length_cons]; omega] at ha; exact congrArg Sum.inl ha

private lemma positionSymmetric_core_reverse {front : List ForceGradientStage}
    {stLast : ForceGradientStage} (hsym : IsPositionSymmetric (front ++ [stLast])) :
    (elemFGList front ++ [Sum.inl stLast.a]).reverse = elemFGList front ++ [Sum.inl stLast.a] := by
  have hlen_ef := elemFGList_length front
  have heven_val : ∀ (i : ℕ) (hi : i < (front ++ [stLast]).length)
      (hk : 2 * i < (elemFGList front ++ [Sum.inl stLast.a]).length),
      (elemFGList front ++ [Sum.inl stLast.a])[2 * i]'hk =
        Sum.inl ((front ++ [stLast])[i]'hi).a := fun i hi hk ↦ by
    by_cases hlt : i < front.length
    · rw [List.getElem_append_left (by omega), elemFGList_getElem_even front i hlt,
        List.getElem_append_left hlt]
    · obtain rfl : i = front.length := by simp at hi; omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl front.length)]
      simp [show 2 * front.length - (elemFGList front).length = 0 by omega]
  refine list_reverse_eq_of_even_odd _ front.length
    (by rw [List.length_append, List.length_singleton, hlen_ef])
    (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_)
  · have hi : i < (front ++ [stLast]).length := by simp [hlen_ef] at h1; simp; omega
    rw [heven_val i hi h1, heven_val (front.length - i) (by simp) h2]
    have ha := hsym.2.1 ⟨i, hi⟩
    simp only [Fin.getElem_fin, List.length_append, List.length_singleton,
      Nat.add_sub_cancel] at ha; rw [ha]
  · have hi : i + 1 < (front ++ [stLast]).length := by simp [hlen_ef] at h1; simp; omega
    have hlt : i < front.length := by simp at hi; omega
    have hlt' : front.length - 1 - i < front.length := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      elemFGList_getElem_odd front i hlt, elemFGList_getElem_odd front (front.length - 1 - i) hlt']
    obtain ⟨hb, hc⟩ := hsym.2.2 i hi
    simp only [List.getElem_append_left hlt, List.getElem_append_left hlt',
      show (front ++ [stLast]).length - 2 - i = front.length - 1 - i by simp] at hb hc
    rw [hb, hc]

/-- General time-reversibility of a multi-stage fold over `stages : List ForceGradientStage`
under `IsSelfAdjointStages` whenever the elementary `A`-step and `B`-step satisfy zero-identity
and sign-cancellation laws. -/
theorem selfAdjointStages_foldl_neg_cancel {α : Type*} (stepA : ℝ → α → α)
    (stepB : ℝ → ℝ → ℝ → α → α)
    (hA_zero : ∀ z, stepA 0 z = z) (hA_neg : ∀ t z, stepA (-t) (stepA t z) = z)
    (hB_zero : ∀ h z, stepB 0 0 h z = z)
    (hB_neg : ∀ b c h z, stepB b c (-h) (stepB b c h z) = z)
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages) (h : ℝ) (z : α) :
    stages.foldl (fun w st ↦ stepB st.b st.c (-h) (stepA (st.a * -h) w))
      (stages.foldl (fun w st ↦ stepB st.b st.c h (stepA (st.a * h) w)) z) = z := by
  rw [foldl_eq_evalElem, foldl_eq_evalElem]
  rcases hsym with hvel | hpos
  · cases stages with
    | nil => rfl
    | cons st₀ rest =>
      have ha0 : st₀.a = 0 := hvel.1 (by simp)
      have hstep : ∀ (t : ℝ) (w : α), evalElem stepA stepB (elemFGList (st₀ :: rest)) t w =
          evalElem stepA stepB (Sum.inr (st₀.b, st₀.c) :: elemFGList rest) t w :=
        fun t w ↦ by simp [elemFGList, evalElem, ha0, hA_zero]
      rw [hstep h z, hstep (-h)]
      conv_lhs => arg 3; rw [← velocitySymmetric_core_reverse hvel]
      exact evalElem_reverse_neg stepA stepB hA_neg hB_neg _ h z
  · rcases List.eq_nil_or_concat stages with rfl | ⟨front, stLast, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hpos ⊢
      have hlast : stLast.b = 0 ∧ stLast.c = 0 := by simpa using hpos.1 (by simp)
      have hstep : ∀ (t : ℝ) (w : α),
          evalElem stepA stepB (elemFGList (front ++ [stLast])) t w =
            evalElem stepA stepB (elemFGList front ++ [Sum.inl stLast.a]) t w := fun t w ↦ by
        simp only [elemFGList, List.flatMap_append, evalElem_append]
        simp [evalElem, hlast.1, hlast.2, hB_zero]
      rw [hstep h z, hstep (-h)]
      conv_lhs => arg 3; rw [← positionSymmetric_core_reverse hpos]
      exact evalElem_reverse_neg stepA stepB hA_neg hB_neg _ h z

/-- Exact time-reversibility of `su3SplittingMethod` for any self-adjoint stage list. -/
theorem su3SplittingMethod_neg_cancel_of_isSelfAdjoint {Λ : Type*} [DecidableEq Λ]
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) (-h)
      (su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) h z) = z := by
  simp only [su3SplittingMethod_def, List.foldl_map]
  exact selfAdjointStages_foldl_neg_cancel su3LinkUpdate
    (fun b _ t w ↦ su3MomentumUpdate B S (b * t) w)
    su3LinkUpdate_zero su3LinkUpdate_neg_cancel
    (fun _ w ↦ by simp) (fun _ _ _ w ↦ by simp [mul_neg]) hsym h z

/-- Reverse-order time-reversibility of `su3SplittingMethod` for any self-adjoint stage list. -/
theorem su3SplittingMethod_cancel_neg_of_isSelfAdjoint {Λ : Type*} [DecidableEq Λ]
    {stages : List ForceGradientStage} (hsym : IsSelfAdjointStages stages)
    (B : Su3OrthonormalBasis) (S : AmbientLinks Λ → ℝ) (h : ℝ)
    (z : LatticeLinks Λ × LatticeMomenta Λ) :
    su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) h
      (su3SplittingMethod B S (stages.map fun st ↦ (st.a, st.b)) (-h) z) = z := by
  simpa using su3SplittingMethod_neg_cancel_of_isSelfAdjoint hsym B S (-h) z

end Papers.arxiv_2506_08813
