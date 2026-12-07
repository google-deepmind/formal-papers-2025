module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349v1,
   https://arxiv.org/abs/2502.08349v1. Original paper copyright (c) 2025 Christian Kuehn,
   Pascal Sedlmeier, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Order.IntermediateValue

/-!
# Barkley Pipe-Flow Model, Equilibria, Slow-Fast Geometry, and Equilibria Classification

This module formalizes in Lean with standard axioms Sections 1, 2, and 3.1 (`(R1)`–`(R4)`) of
Christian Kuehn and Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions in the
Barkley model"*, `arXiv:2502.08349v1`:

1. **Model and traveling-wave reduction**: `pipeReynoldsNumber`, `barkleyF`, `barkleyG`,
   `barkleyMu`, `IsBarkleyPDESolution`, `IsBarkleyComovingPDESolution`, `barkleyODEVecField`,
   `barkleyFastVecField`, `barkleyRescaledVecField`, `IsBarkleyODESolution`,
   `IsBarkleySlowSolution`, and critical manifold decomposition $M_0 = M_1 \cup M_2$.
2. **Equilibria, bistability, slow/fast geometry, and Formalization Note 1**: `barkleyX1`,
   `barkleyRFromU`, `barkleyUb`, `barkleyQbPlus`, `barkleyQbMinus`, `barkleyQfPlus`,
   `barkleyQfMinus`, `barkleyX2`, homogeneous Hurwitz bistability, slow-subsystem sink criterion
   `c < barkleyUb r`, fast-layer saddles, stable/unstable orbit sets, and the outer-square witness
   `barkleyFLiteralOuterSq`.

## Main declarations

* `Papers.arxiv_2502_08349.pipeReynoldsNumber`, `Papers.arxiv_2502_08349.barkleyF`,
  `Papers.arxiv_2502_08349.barkleyFLiteralOuterSq`, `Papers.arxiv_2502_08349.barkleyG`,
  `Papers.arxiv_2502_08349.barkleyMu`, `Papers.arxiv_2502_08349.IsBarkleyPDESolution`,
  `Papers.arxiv_2502_08349.IsBarkleyComovingPDESolution`,
  `Papers.arxiv_2502_08349.barkleyODEVecField`, `Papers.arxiv_2502_08349.barkleyFastVecField`,
  `Papers.arxiv_2502_08349.barkleyRescaledVecField`.
* `Papers.arxiv_2502_08349.barkleyM0`, `Papers.arxiv_2502_08349.barkleyM1`,
  `Papers.arxiv_2502_08349.barkleyM2`, `Papers.arxiv_2502_08349.barkleyH0`,
  `Papers.arxiv_2502_08349.barkleyX1`, `Papers.arxiv_2502_08349.barkleyRFromU`,
  `Papers.arxiv_2502_08349.barkleyUb`, `Papers.arxiv_2502_08349.barkleyQbPlus`,
  `Papers.arxiv_2502_08349.barkleyQbMinus`, `Papers.arxiv_2502_08349.barkleyQfPlus`,
  `Papers.arxiv_2502_08349.barkleyQfMinus`, `Papers.arxiv_2502_08349.barkleyX2`.

## Source correspondence

* Section 1, Eq. (1): `pipeReynoldsNumber`.
* Section 2, Eqs. (2)–(7): `barkleyF`, `barkleyFLiteralOuterSq`, `barkleyG`, `barkleyMu`,
  `IsBarkleyPDESolution`, `IsBarkleyComovingPDESolution`, `barkleyODEVecField`,
  `IsBarkleyODESolution.isBarkleyPDESolution_travelingWave`.
* Section 3.1, `(R1)`–`(R4)`: `barkleyM0`, `barkleyM1`,
  `barkleyM2`, `barkleyH0`, `barkleyX1`, `barkleyRFromU`, `barkleyUb`, `barkleyX2`,
  `barkleyHomogeneous_bistable`, `deriv_barkleySlow_neg_iff`, `barkleyFastLayer_saddles`.

## Formalization notes

* In Section 2, Eq. (3) (line 116 of `main.tex`), $f(q, u; r)$ is printed with an outer exponent as
  $q(r + u - 2 - (r + 0.1)(q - 1))^2$, whereas Eq. (12) (line 190), Eq. (93) (line 857), and lines
  1806, 1862, 1878, 1882 use the cubic $q(r + u - 2 - (r + 0.1)(q - 1)^2)$. Formalized in
  `barkleyFLiteralOuterSq_qfPlus_ne_zero` and `det_barkleyFastLiteralJacobian_pos`: at $r = 7/10$,
  `barkleyFLiteralOuterSq` is nonzero at $(q_{f,+}(r), 2)$ and gives positive fast-layer Jacobian
  determinant $(2r + 1/10)^2 / D > 0$ at $(0, 0)$ in $u = 2$ (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_08349

open Filter Matrix Polynomial Set
open scoped Topology

/-- Componentwise Fréchet derivative of a `PiLp 2` vector field equals the Euclidean matrix
operator induced by the rowwise partial derivatives. -/
lemma hasFDerivAt_euclideanSpace {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {X : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i, HasFDerivAt (fun Y ↦ f Y i)
      (∑ j, M i j • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) X) :
    HasFDerivAt f (Matrix.toEuclideanLin M).toContinuousLinearMap X := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  rw [hasFDerivWithinAt_univ]
  exact (hf i).congr_fderiv (by ext v; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct])

/-- Fréchet derivative of dividing a scalar-valued map by a constant $D$. -/
lemma hasFDerivAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (D : ℝ) :
    HasFDerivAt (fun z ↦ f z / D) (D⁻¹ • f') x :=
  (hf.const_mul D⁻¹).congr_of_eventuallyEq
    (EventuallyEq.of_eq (funext fun z ↦ div_eq_inv_mul (f z) D))

/-! ### 1. Pipe Reynolds Number, Reaction Kinetics, and Traveling-Wave PDE/ODE Reduction -/

/-- Pipe-flow Reynolds number $\mathrm{Re} = U D / \nu$. -/
noncomputable def pipeReynoldsNumber (U D ν : ℝ) : ℝ := U * D / ν

theorem pipeReynoldsNumber_def (U D ν : ℝ) : pipeReynoldsNumber U D ν = U * D / ν := by rfl

/-- Under physical positivity $U > 0$, $D > 0$, and $\nu > 0$, `pipeReynoldsNumber` is positive. -/
theorem pipeReynoldsNumber_pos {U D ν : ℝ} (hU : 0 < U) (hD : 0 < D) (hν : 0 < ν) :
    0 < pipeReynoldsNumber U D ν := div_pos (mul_pos hU hD) hν

/-- Guarded identity $\nu \cdot \mathrm{Re} = U D$ for $\nu > 0$. -/
theorem mul_pipeReynoldsNumber {U D ν : ℝ} (hν : 0 < ν) :
    ν * pipeReynoldsNumber U D ν = U * D := mul_div_cancel₀ (U * D) hν.ne'

/-- For fixed $D > 0$ and $\nu > 0$, `pipeReynoldsNumber` is strictly increasing in $U$. -/
theorem pipeReynoldsNumber_strictMono_velocity {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    StrictMono fun U ↦ pipeReynoldsNumber U D ν := fun _ _ h₁₂ ↦
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h₁₂ hD) hν

/-- Cubic Barkley turbulence reaction term $f(q, u; r) = q (r + u - 2 - (r + 1/10)(q - 1)^2)$. -/
@[expose]
noncomputable def barkleyF (q u r : ℝ) : ℝ := q * (r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2)

theorem barkleyF_def (q u r : ℝ) :
    barkleyF q u r = q * (r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2) := by rfl

@[simp, grind =]
theorem barkleyF_zero_left (u r : ℝ) : barkleyF 0 u r = 0 := by simp [barkleyF]

/-- Literal outer-squared expression $q (r + u - 2 - (r + 1/10)(q - 1))^2$. -/
noncomputable def barkleyFLiteralOuterSq (q u r : ℝ) : ℝ :=
  q * (r + u - 2 - (r + 1 / 10) * (q - 1)) ^ 2

theorem barkleyFLiteralOuterSq_def (q u r : ℝ) :
    barkleyFLiteralOuterSq q u r = q * (r + u - 2 - (r + 1 / 10) * (q - 1)) ^ 2 := by rfl

/-- Barkley centerline-velocity reaction term $g(q, u) = 2 - u + 2 q (1 - u)$. -/
@[expose]
noncomputable def barkleyG (q u : ℝ) : ℝ := 2 - u + 2 * q * (1 - u)

theorem barkleyG_def (q u : ℝ) : barkleyG q u = 2 - u + 2 * q * (1 - u) := by rfl

@[simp, grind =]
theorem barkleyG_zero_two : barkleyG 0 2 = 0 := by norm_num [barkleyG]

/-- Relative advection parameter $\mu = -(\zeta + c)$. -/
@[expose]
noncomputable def barkleyMu (ζ c : ℝ) : ℝ := -(ζ + c)

theorem barkleyMu_def (ζ c : ℝ) : barkleyMu ζ c = -(ζ + c) := by rfl

/-- Classical pointwise solution predicate for the Barkley pipe-flow PDE system
$q_t = D q_{xx} + (\zeta - u) q_x + f(q, u; r)$ and $u_t = -u u_x + \varepsilon g(q, u)$ on
$\mathbb{R} \times \mathbb{R}$, bundling pointwise differentiability guards on all partial
derivatives. -/
@[expose]
def IsBarkleyPDESolution (D ζ r ε : ℝ) (q u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun τ ↦ q x τ) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
    DifferentiableAt ℝ (deriv fun y ↦ q y t) x ∧
    DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    deriv (fun τ ↦ q x τ) t =
      D * deriv (deriv fun y ↦ q y t) x + (ζ - u x t) * deriv (fun y ↦ q y t) x +
        barkleyF (q x t) (u x t) r ∧
    deriv (fun τ ↦ u x τ) t = -u x t * deriv (fun y ↦ u y t) x + ε * barkleyG (q x t) (u x t)

@[simp, grind =]
theorem isBarkleyPDESolution_iff {D ζ r ε : ℝ} {q u : ℝ → ℝ → ℝ} :
    IsBarkleyPDESolution D ζ r ε q u ↔ ∀ x t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ q x τ) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) x ∧
      DifferentiableAt ℝ (deriv fun y ↦ q y t) x ∧
      DifferentiableAt ℝ (fun τ ↦ u x τ) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      deriv (fun τ ↦ q x τ) t =
        D * deriv (deriv fun y ↦ q y t) x + (ζ - u x t) * deriv (fun y ↦ q y t) x +
          barkleyF (q x t) (u x t) r ∧
      deriv (fun τ ↦ u x τ) t =
        -u x t * deriv (fun y ↦ u y t) x + ε * barkleyG (q x t) (u x t) := by exact Iff.rfl

/-- Classical pointwise solution predicate for the Barkley PDE in the co-moving frame
$(\xi, t) = (x - c t, t)$. -/
@[expose]
def IsBarkleyComovingPDESolution (D ζ c r ε : ℝ) (q u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ t : ℝ,
    DifferentiableAt ℝ (fun τ ↦ q ξ τ) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) ξ ∧
    DifferentiableAt ℝ (deriv fun y ↦ q y t) ξ ∧
    DifferentiableAt ℝ (fun τ ↦ u ξ τ) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) ξ ∧
    deriv (fun τ ↦ q ξ τ) t =
      D * deriv (deriv fun y ↦ q y t) ξ + c * deriv (fun y ↦ q y t) ξ +
        (ζ - u ξ t) * deriv (fun y ↦ q y t) ξ + barkleyF (q ξ t) (u ξ t) r ∧
    deriv (fun τ ↦ u ξ τ) t =
      -u ξ t * deriv (fun y ↦ u y t) ξ + c * deriv (fun y ↦ u y t) ξ +
        ε * barkleyG (q ξ t) (u ξ t)

@[simp, grind =]
theorem isBarkleyComovingPDESolution_iff {D ζ c r ε : ℝ} {q u : ℝ → ℝ → ℝ} :
    IsBarkleyComovingPDESolution D ζ c r ε q u ↔ ∀ ξ t : ℝ,
      DifferentiableAt ℝ (fun τ ↦ q ξ τ) t ∧ DifferentiableAt ℝ (fun y ↦ q y t) ξ ∧
      DifferentiableAt ℝ (deriv fun y ↦ q y t) ξ ∧
      DifferentiableAt ℝ (fun τ ↦ u ξ τ) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) ξ ∧
      deriv (fun τ ↦ q ξ τ) t =
        D * deriv (deriv fun y ↦ q y t) ξ + c * deriv (fun y ↦ q y t) ξ +
          (ζ - u ξ t) * deriv (fun y ↦ q y t) ξ + barkleyF (q ξ t) (u ξ t) r ∧
      deriv (fun τ ↦ u ξ τ) t =
        -u ξ t * deriv (fun y ↦ u y t) ξ + c * deriv (fun y ↦ u y t) ξ +
          ε * barkleyG (q ξ t) (u ξ t) := by exact Iff.rfl

/-- Three-dimensional traveling-wave ODE vector field on $(q, s, u) \in \mathbb{R}^3$. -/
@[expose]
noncomputable def barkleyODEVecField (D μ r ε c : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[X 1, ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / D,
    (ε / (X 2 - c)) * barkleyG (X 0) (X 2)]

theorem barkleyODEVecField_def (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r ε c X =
      !₂[X 1, ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / D,
        (ε / (X 2 - c)) * barkleyG (X 0) (X 2)] := by rfl

@[simp, grind =]
theorem barkleyODEVecField_apply_zero (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r ε c X 0 = X 1 := by rfl

@[simp, grind =]
theorem barkleyODEVecField_apply_one (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r ε c X 1 = ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / D := by rfl

@[simp, grind =]
theorem barkleyODEVecField_apply_two (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r ε c X 2 = (ε / (X 2 - c)) * barkleyG (X 0) (X 2) := by rfl

/-- Fast-subsystem vector field obtained by setting $\varepsilon = 0$ in `barkleyODEVecField`. -/
@[expose]
noncomputable def barkleyFastVecField (D μ r : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[X 1, ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / D, 0]

/-- Setting $\varepsilon = 0$ in `barkleyODEVecField` recovers `barkleyFastVecField`. -/
@[simp, grind =]
theorem barkleyODEVecField_zero_eps (D μ r c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r 0 c X = barkleyFastVecField D μ r X := by
  ext i; fin_cases i <;> simp [barkleyODEVecField, barkleyFastVecField]

/-- Rescaled slow-time vector field in stretched spatial coordinate
$\widehat{\xi} = \varepsilon\xi$. -/
@[expose]
noncomputable def barkleyRescaledVecField (D μ r ε c : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[X 1 / ε, ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / (ε * D),
    barkleyG (X 0) (X 2) / (X 2 - c)]

theorem barkleyRescaledVecField_def (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyRescaledVecField D μ r ε c X =
      !₂[X 1 / ε, ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / (ε * D),
        barkleyG (X 0) (X 2) / (X 2 - c)] := by rfl

/-- For $\varepsilon \neq 0$, `barkleyRescaledVecField` equals $\varepsilon^{-1}$ times
`barkleyODEVecField`. -/
theorem barkleyRescaledVecField_eq_inv_smul (D μ r : ℝ) {ε : ℝ} (hε : ε ≠ 0) (c : ℝ) :
    barkleyRescaledVecField D μ r ε c = fun X ↦ ε⁻¹ • barkleyODEVecField D μ r ε c X := by
  funext X; ext i; fin_cases i
  · simp [barkleyRescaledVecField, barkleyODEVecField, div_eq_inv_mul]
  · change ((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / (ε * D) =
      ε⁻¹ * (((X 2 + μ) * X 1 - barkleyF (X 0) (X 2) r) / D); ring
  · change barkleyG (X 0) (X 2) / (X 2 - c) = ε⁻¹ * ((ε / (X 2 - c)) * barkleyG (X 0) (X 2))
    field_simp [hε]

/-- Global classical solution predicate for the Barkley traveling-wave ODE away from $u = c$. -/
@[expose]
def IsBarkleyODESolution (D μ r ε c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ ξ, γ ξ 2 ≠ c) ∧ ∀ ξ, HasDerivAt γ (barkleyODEVecField D μ r ε c (γ ξ)) ξ

@[simp, grind =]
theorem isBarkleyODESolution_iff {D μ r ε c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsBarkleyODESolution D μ r ε c γ ↔
      (∀ ξ, γ ξ 2 ≠ c) ∧ ∀ ξ, HasDerivAt γ (barkleyODEVecField D μ r ε c (γ ξ)) ξ := by
  exact Iff.rfl

/-- Differential-algebraic slow-subsystem solution predicate. -/
@[expose]
def IsBarkleySlowSolution (D μ r c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ ξ, γ ξ 1 = 0) ∧
  (∀ ξ, ((γ ξ 2 + μ) * γ ξ 1 - barkleyF (γ ξ 0) (γ ξ 2) r) / D = 0) ∧
  (∀ ξ, DifferentiableAt ℝ (fun τ ↦ γ τ 2) ξ) ∧
  ∀ ξ, (γ ξ 2 - c) * deriv (fun τ ↦ γ τ 2) ξ = barkleyG (γ ξ 0) (γ ξ 2)

@[simp, grind =]
theorem isBarkleySlowSolution_iff {D μ r c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsBarkleySlowSolution D μ r c γ ↔
      (∀ ξ, γ ξ 1 = 0) ∧
      (∀ ξ, ((γ ξ 2 + μ) * γ ξ 1 - barkleyF (γ ξ 0) (γ ξ 2) r) / D = 0) ∧
      (∀ ξ, DifferentiableAt ℝ (fun τ ↦ γ τ 2) ξ) ∧
      ∀ ξ, (γ ξ 2 - c) * deriv (fun τ ↦ γ τ 2) ξ = barkleyG (γ ξ 0) (γ ξ 2) := by exact Iff.rfl

private lemma hasDerivAt_coord_of_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {ξ : ℝ} (hγ : HasDerivAt γ v ξ) (i : Fin 3) :
    HasDerivAt (fun τ ↦ γ τ i) (v i) ξ := by
  let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact p.hasFDerivAt.comp_hasDerivAt ξ hγ

/-- Every solution $\gamma$ of the Barkley traveling-wave ODE with $D \neq 0$ and
$\mu = \mathrm{barkleyMu}\,\zeta\,c$ defines a stationary solution of the co-moving Barkley PDE. -/
theorem IsBarkleyODESolution.isBarkleyComovingPDESolution
    {D ζ c r ε : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hD : D ≠ 0)
    (hγ : IsBarkleyODESolution D (barkleyMu ζ c) r ε c γ) :
    IsBarkleyComovingPDESolution D ζ c r ε (fun ξ _ ↦ γ ξ 0) (fun ξ _ ↦ γ ξ 2) := by
  intro ξ t
  have h0 : ∀ y, HasDerivAt (fun τ ↦ γ τ 0) (γ y 1) y := fun y ↦
    hasDerivAt_coord_of_hasDerivAt (hγ.2 y) 0
  have h1 := hasDerivAt_coord_of_hasDerivAt (hγ.2 ξ) 1
  have h2 := hasDerivAt_coord_of_hasDerivAt (hγ.2 ξ) 2
  have hd0_eq : (deriv fun y ↦ γ y 0) = fun y ↦ γ y 1 := funext fun y ↦ (h0 y).deriv
  have huc : γ ξ 2 - c ≠ 0 := sub_ne_zero.mpr (hγ.1 ξ)
  refine ⟨differentiableAt_const _, (h0 ξ).differentiableAt, hd0_eq ▸ h1.differentiableAt,
    differentiableAt_const _, h2.differentiableAt, ?_, ?_⟩
  · rw [deriv_const, hd0_eq, h1.deriv, barkleyODEVecField_apply_one, barkleyMu_def]
    field_simp [hD]; ring
  · rw [deriv_const, h2.deriv, barkleyODEVecField_apply_two]
    field_simp [huc]; ring

/-- **Traveling-wave PDE correspondence.** If $\gamma : \mathbb{R} \to \mathbb{R}^3$ solves the
Barkley traveling-wave ODE with $D \neq 0$, $\gamma(\xi)_2 \neq c$ everywhere, and
$\mu = -(\zeta + c)$, then $(x, t) \mapsto (\gamma(x - c t)_0, \gamma(x - c t)_2)$ solves the
primary Barkley pipe-flow PDE. -/
theorem IsBarkleyODESolution.isBarkleyPDESolution_travelingWave
    {D ζ c r ε : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hD : D ≠ 0)
    (hγ : IsBarkleyODESolution D (barkleyMu ζ c) r ε c γ) :
    IsBarkleyPDESolution D ζ r ε
      (fun x t ↦ γ (x - c * t) 0) (fun x t ↦ γ (x - c * t) 2) := by
  intro x t
  have hsub_t : HasDerivAt (fun τ ↦ x - c * τ) (-c) t := by
    convert (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul c) using 1; ring
  have hsub_x : ∀ y, HasDerivAt (fun z ↦ z - c * t) 1 y := fun y ↦
    (hasDerivAt_id' y).sub_const (c * t)
  have h0 : ∀ w, HasDerivAt (fun s ↦ γ s 0) (γ w 1) w := fun w ↦
    hasDerivAt_coord_of_hasDerivAt (hγ.2 w) 0
  have h1 := hasDerivAt_coord_of_hasDerivAt (hγ.2 (x - c * t)) 1
  have h2 := hasDerivAt_coord_of_hasDerivAt (hγ.2 (x - c * t)) 2
  have hqt : HasDerivAt (fun τ ↦ γ (x - c * τ) 0) (γ (x - c * t) 1 * (-c)) t := by
    change HasDerivAt ((fun s ↦ γ s 0) ∘ fun τ ↦ x - c * τ) _ t
    exact (h0 (x - c * t)).comp t hsub_t
  have hqx : ∀ y, HasDerivAt (fun z ↦ γ (z - c * t) 0) (γ (y - c * t) 1) y := fun y ↦ by
    simpa only [Function.comp_def, mul_one] using HasDerivAt.comp y (h0 (y - c * t)) (hsub_x y)
  have hdqx_eq : (deriv fun z ↦ γ (z - c * t) 0) = fun y ↦ γ (y - c * t) 1 :=
    funext fun y ↦ (hqx y).deriv
  have hqxx : HasDerivAt (fun y ↦ γ (y - c * t) 1)
      (barkleyODEVecField D (barkleyMu ζ c) r ε c (γ (x - c * t)) 1) x := by
    simpa only [Function.comp_def, mul_one] using HasDerivAt.comp x h1 (hsub_x x)
  have hut : HasDerivAt (fun τ ↦ γ (x - c * τ) 2)
      (barkleyODEVecField D (barkleyMu ζ c) r ε c (γ (x - c * t)) 2 * (-c)) t := by
    change HasDerivAt ((fun s ↦ γ s 2) ∘ fun τ ↦ x - c * τ) _ t
    exact h2.comp t hsub_t
  have hux : HasDerivAt (fun z ↦ γ (z - c * t) 2)
      (barkleyODEVecField D (barkleyMu ζ c) r ε c (γ (x - c * t)) 2) x := by
    simpa only [Function.comp_def, mul_one] using HasDerivAt.comp x h2 (hsub_x x)
  have huc : γ (x - c * t) 2 - c ≠ 0 := sub_ne_zero.mpr (hγ.1 (x - c * t))
  refine ⟨hqt.differentiableAt, (hqx x).differentiableAt, hdqx_eq ▸ hqxx.differentiableAt,
    hut.differentiableAt, hux.differentiableAt, ?_, ?_⟩
  · rw [hqt.deriv, hdqx_eq, hqxx.deriv, barkleyODEVecField_apply_one, barkleyMu_def]
    field_simp [hD]; ring
  · rw [hut.deriv, hux.deriv, barkleyODEVecField_apply_two]
    field_simp [huc]; ring

/-! ### Critical Manifold $M_0 = M_1 \cup M_2$ and Slow Nullcline $H_0$ -/

/-- Critical manifold $M_0(r) = \{(q, 0, u) \in \mathbb{R}^3 : f(q, u; r) = 0\}$. -/
@[expose]
def barkleyM0 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | X 1 = 0 ∧ barkleyF (X 0) (X 2) r = 0}

@[simp, grind =]
theorem mem_barkleyM0_iff {r : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyM0 r ↔ X 1 = 0 ∧ barkleyF (X 0) (X 2) r = 0 := by exact Iff.rfl

/-- Laminar line component $M_1 = \{(0, 0, u) : u \in \mathbb{R}\}$ of the critical manifold. -/
@[expose]
def barkleyM1 : Set (EuclideanSpace ℝ (Fin 3)) := {X | X 0 = 0 ∧ X 1 = 0}

@[simp, grind =]
theorem mem_barkleyM1_iff {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyM1 ↔ X 0 = 0 ∧ X 1 = 0 := by exact Iff.rfl

/-- Turbulent parabola component
$M_2(r) = \{(q, 0, 2 - r + (r + 1/10)(q - 1)^2) : q \in \mathbb{R}\}$. -/
@[expose]
def barkleyM2 (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | X 1 = 0 ∧ X 2 = 2 - r + (r + 1 / 10) * (X 0 - 1) ^ 2}

@[simp, grind =]
theorem mem_barkleyM2_iff {r : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyM2 r ↔ X 1 = 0 ∧ X 2 = 2 - r + (r + 1 / 10) * (X 0 - 1) ^ 2 := by exact Iff.rfl

/-- Slow velocity nullcline $H_0 = \{(q, 0, u) \in \mathbb{R}^3 : g(q, u) = 0\}$. -/
@[expose]
def barkleyH0 : Set (EuclideanSpace ℝ (Fin 3)) := {X | X 1 = 0 ∧ barkleyG (X 0) (X 2) = 0}

@[simp, grind =]
theorem mem_barkleyH0_iff {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyH0 ↔ X 1 = 0 ∧ barkleyG (X 0) (X 2) = 0 := by exact Iff.rfl

/-- Critical manifold decomposition $M_0(r) = M_1 \cup M_2(r)$. -/
theorem barkleyM0_eq_union (r : ℝ) : barkleyM0 r = barkleyM1 ∪ barkleyM2 r := by
  ext X
  simp only [mem_barkleyM0_iff, Set.mem_union, mem_barkleyM1_iff, mem_barkleyM2_iff, barkleyF_def,
    mul_eq_zero]
  exact ⟨fun ⟨h1, h⟩ ↦ h.elim (fun h0 ↦ .inl ⟨h0, h1⟩) (fun hp ↦ .inr ⟨h1, by linarith⟩),
    fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h1, .inl h0⟩) (fun ⟨h1, hp⟩ ↦ ⟨h1, .inr (by linarith)⟩)⟩

/-- For $r \ge -1/10$, $M_2(r)$ contains $(1, 0, 2 - r)$ and attains its minimum $u$-value $2 - r$
there. -/
theorem barkleyM2_min_at_vertex {r : ℝ} (hr : -1 / 10 ≤ r) :
    (!₂[1, 0, 2 - r] : EuclideanSpace ℝ (Fin 3)) ∈ barkleyM2 r ∧
      ∀ X ∈ barkleyM2 r, 2 - r ≤ X 2 :=
  ⟨by simp [mem_barkleyM2_iff], fun X hX ↦ by
    rw [mem_barkleyM2_iff] at hX; nlinarith [hX.2, sq_nonneg (X 0 - 1)]⟩

/-- For $D \neq 0$, slow-subsystem trajectories lie on the critical manifold $M_0(r)$. -/
theorem isBarkleySlowSolution_iff_mem_barkleyM0 {D μ r c : ℝ} (hD : D ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsBarkleySlowSolution D μ r c γ ↔
      (∀ ξ, γ ξ ∈ barkleyM0 r) ∧ (∀ ξ, DifferentiableAt ℝ (fun τ ↦ γ τ 2) ξ) ∧
      ∀ ξ, (γ ξ 2 - c) * deriv (fun τ ↦ γ τ 2) ξ = barkleyG (γ ξ 0) (γ ξ 2) := by
  rw [isBarkleySlowSolution_iff]
  refine ⟨fun ⟨h1, h2, hd, hu⟩ ↦ ⟨fun ξ ↦ ⟨h1 ξ, ?_⟩, hd, hu⟩,
    fun ⟨hm, hd, hu⟩ ↦ ⟨fun ξ ↦ (hm ξ).1, fun ξ ↦ by rw [(hm ξ).1, (hm ξ).2]; simp, hd, hu⟩⟩
  have hmul := congrArg (· * D) (h2 ξ)
  rw [div_mul_cancel₀ _ hD, zero_mul, h1 ξ, mul_zero, zero_sub, neg_eq_zero] at hmul
  exact hmul

/-- Away from $u = c$, for $D \neq 0$ and $\varepsilon \neq 0$, the equilibria of
`barkleyODEVecField` are precisely $M_0(r) \cap H_0$. -/
theorem barkleyODEVecField_eq_zero_iff {D μ r ε c : ℝ} (hD : D ≠ 0) (hε : ε ≠ 0)
    {X : EuclideanSpace ℝ (Fin 3)} (hc : X 2 ≠ c) :
    barkleyODEVecField D μ r ε c X = 0 ↔ X ∈ barkleyM0 r ∩ barkleyH0 := by
  have hcoef : ε / (X 2 - c) ≠ 0 := div_ne_zero hε (sub_ne_zero.mpr hc)
  refine ⟨fun h0 ↦ ?_, fun ⟨⟨hX1, hF⟩, ⟨_, hG⟩⟩ ↦ by
    ext i; fin_cases i <;> simp [barkleyODEVecField, hX1, hF, hG]⟩
  have hX1 : X 1 = 0 := by simpa using congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0) h0
  have hF : barkleyF (X 0) (X 2) r = 0 := by
    simpa [barkleyODEVecField_apply_one, hX1, hD] using
      congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 1) h0
  have hG : barkleyG (X 0) (X 2) = 0 := by
    simpa [barkleyODEVecField_apply_two, hcoef] using
      congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) h0
  exact ⟨⟨hX1, hF⟩, ⟨hX1, hG⟩⟩

/-! ### 2. Laminar and Turbulent Equilibria, Slow/Fast Subsystems, and Erratum 1 -/

/-- Parabolic laminar-flow equilibrium $X_1 = (0, 0, 2)$. -/
@[expose]
noncomputable def barkleyX1 : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]

@[simp, grind =] theorem barkleyX1_zero : barkleyX1 0 = 0 := by rfl
@[simp, grind =] theorem barkleyX1_one : barkleyX1 1 = 0 := by rfl
@[simp, grind =] theorem barkleyX1_two : barkleyX1 2 = 2 := by rfl

/-- `barkleyX1` lies in $M_1 \cap H_0$. -/
theorem barkleyX1_mem_barkleyM1_inter_barkleyH0 : barkleyX1 ∈ barkleyM1 ∩ barkleyH0 := by
  simp [mem_barkleyM1_iff, mem_barkleyH0_iff]

/-- `barkleyX1` is an equilibrium of `barkleyODEVecField` for all parameters. -/
@[simp, grind =]
theorem barkleyODEVecField_barkleyX1 (D μ r ε c : ℝ) :
    barkleyODEVecField D μ r ε c barkleyX1 = 0 := by
  ext i; fin_cases i <;> simp [barkleyODEVecField, barkleyX1]

/-- Exact rational inverse expressing $r$ in terms of $u \in (6/5, 4/3)$ along $M_2(r) \cap H_0$. -/
noncomputable def barkleyRFromU (u : ℝ) : ℝ :=
  ((1 / 10) * (4 - 3 * u) ^ 2 + 4 * (2 - u) * (u - 1) ^ 2) / ((5 * u - 6) * (2 - u))

theorem barkleyRFromU_def (u : ℝ) :
    barkleyRFromU u =
      ((1 / 10) * (4 - 3 * u) ^ 2 + 4 * (2 - u) * (u - 1) ^ 2) / ((5 * u - 6) * (2 - u)) := by rfl

/-- Partial-fraction decomposition of `barkleyRFromU`. -/
theorem barkleyRFromU_eq_add_terms {u : ℝ} (h1 : 5 * u - 6 ≠ 0) (h2 : 2 - u ≠ 0) :
    barkleyRFromU u =
      4 * (u - 1) ^ 2 / (5 * u - 6) + (4 - 3 * u) ^ 2 / (10 * (5 * u - 6) * (2 - u)) := by
  rw [barkleyRFromU_def]
  have hprod : (5 * u - 6) * (2 - u) ≠ 0 := mul_ne_zero h1 h2
  field_simp [h1, h2, hprod]; ring

@[simp, grind =]
theorem barkleyRFromU_four_thirds : barkleyRFromU (4 / 3) = 2 / 3 := by norm_num [barkleyRFromU]

/-- `barkleyRFromU` is $C^\infty$-smooth wherever $(5u - 6)(2 - u) \neq 0$. -/
theorem contDiffAt_barkleyRFromU {u : ℝ} (hu : (5 * u - 6) * (2 - u) ≠ 0) :
    ContDiffAt ℝ ⊤ barkleyRFromU u := by
  unfold barkleyRFromU; fun_prop (disch := exact hu)

/-- `barkleyRFromU` is $C^\infty$-smooth on $(6/5, 4/3)$. -/
theorem contDiffOn_barkleyRFromU : ContDiffOn ℝ ⊤ barkleyRFromU (Ioo (6 / 5) (4 / 3)) :=
  fun _ hu ↦ (contDiffAt_barkleyRFromU (by nlinarith [hu.1, hu.2])).contDiffWithinAt

/-- Strict negativity of the derivative of `barkleyRFromU` on $(6/5, 4/3)$. -/
theorem deriv_barkleyRFromU_neg {u : ℝ} (hu : u ∈ Ioo (6 / 5) (4 / 3)) :
    deriv barkleyRFromU u < 0 := by
  have h56 : 0 < 5 * u - 6 := by linarith [hu.1]
  have h2u : 0 < 2 - u := by linarith [hu.2]
  have h43 : 0 < 4 - 3 * u := by linarith [hu.2]
  let g1 : ℝ → ℝ := fun x ↦ 4 * (x - 1) ^ 2 / (5 * x - 6)
  let g2 : ℝ → ℝ := fun x ↦ (4 - 3 * x) ^ 2 / (10 * (5 * x - 6) * (2 - x))
  have hcongr : barkleyRFromU =ᶠ[𝓝 u] fun x ↦ g1 x + g2 x := by
    have hopen : IsOpen {x : ℝ | 5 * x - 6 ≠ 0 ∧ 2 - x ≠ 0} :=
      (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))
    filter_upwards [hopen.mem_nhds ⟨h56.ne', h2u.ne'⟩] with x hx
    exact barkleyRFromU_eq_add_terms hx.1 hx.2
  have hg1 : HasDerivAt g1
      ((4 * (2 * (u - 1)) * (5 * u - 6) - 4 * (u - 1) ^ 2 * 5) / (5 * u - 6) ^ 2) u :=
    (((((hasDerivAt_id' u).sub_const 1).fun_pow 2).const_mul 4).div
      (((hasDerivAt_id' u).const_mul 5).sub_const 6) h56.ne').congr_deriv (by ring)
  have hg2 : HasDerivAt g2
      ((2 * (4 - 3 * u) * (-3) * (10 * (5 * u - 6) * (2 - u)) -
        (4 - 3 * u) ^ 2 * (50 * (2 - u) - 10 * (5 * u - 6))) /
        (10 * (5 * u - 6) * (2 - u)) ^ 2) u := by
    have hn := ((hasDerivAt_const u (4 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul 3)).fun_pow 2
    have hd := ((((hasDerivAt_id' u).const_mul 5).sub_const 6).const_mul 10).fun_mul
      ((hasDerivAt_const u (2 : ℝ)).fun_sub (hasDerivAt_id' u))
    exact (hn.div hd (by positivity)).congr_deriv (by ring)
  rw [((hg1.fun_add hg2).congr_of_eventuallyEq hcongr).deriv]
  have ht1 : (4 * (2 * (u - 1)) * (5 * u - 6) - 4 * (u - 1) ^ 2 * 5) / (5 * u - 6) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [hu.1, hu.2]) (by positivity)
  have ht2 :
      (2 * (4 - 3 * u) * (-3) * (10 * (5 * u - 6) * (2 - u)) -
        (4 - 3 * u) ^ 2 * (50 * (2 - u) - 10 * (5 * u - 6))) /
        (10 * (5 * u - 6) * (2 - u)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [hu.2, sq_pos_of_pos h43]) (by positivity)
  linarith

/-- `barkleyRFromU` is strictly decreasing on $(6/5, 4/3]$. -/
theorem strictAntiOn_barkleyRFromU_Ioc : StrictAntiOn barkleyRFromU (Ioc (6 / 5) (4 / 3)) := by
  have hcont : ContinuousOn barkleyRFromU (Ioc (6 / 5) (4 / 3)) := fun u hu ↦
    ((contDiffAt_barkleyRFromU (by nlinarith [hu.1, hu.2])).continuousAt).continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ioc (6 / 5) (4 / 3)) hcont
  rw [interior_Ioc]; exact fun _ hu ↦ deriv_barkleyRFromU_neg hu

/-- `barkleyRFromU` is strictly decreasing on $(6/5, 4/3)$. -/
theorem strictAntiOn_barkleyRFromU : StrictAntiOn barkleyRFromU (Ioo (6 / 5) (4 / 3)) :=
  strictAntiOn_barkleyRFromU_Ioc.mono Ioo_subset_Ioc_self

/-- Left-hand limit $\lim_{u \to (4/3)^-} \mathrm{barkleyRFromU}(u) = 2/3$. -/
theorem tendsto_barkleyRFromU_nhdsLT : Tendsto barkleyRFromU (𝓝[<] (4 / 3)) (𝓝 (2 / 3)) := by
  rw [← barkleyRFromU_four_thirds]
  exact ((contDiffAt_barkleyRFromU (by norm_num)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit $\lim_{u \to (6/5)^+} \mathrm{barkleyRFromU}(u) = +\infty$. -/
theorem tendsto_barkleyRFromU_nhdsGT : Tendsto barkleyRFromU (𝓝[>] (6 / 5)) atTop := by
  have hsub : Tendsto (fun u : ℝ ↦ 5 * u - 6) (𝓝[>] (6 / 5)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun u : ℝ ↦ 5 * u - 6 := by fun_prop
      have h0 : (0 : ℝ) = 5 * (6 / 5) - 6 := by norm_num
      rw [h0]; exact (hc.tendsto (6 / 5)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (6 / 5 : ℝ) < u at hu; change 0 < 5 * u - 6; linarith
  have hinv : Tendsto (fun u : ℝ ↦ (4 / 25 : ℝ) * (5 * u - 6)⁻¹) (𝓝[>] (6 / 5)) atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hsub)
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (6 / 5 : ℝ) < 4 / 3)] with u hu
  have h56 : 0 < 5 * u - 6 := by linarith [hu.1]
  have h2u : 0 < 2 - u := by linarith [hu.2]
  rw [barkleyRFromU_eq_add_terms h56.ne' h2u.ne']
  have hnonneg : 0 ≤ (4 - 3 * u) ^ 2 / (10 * (5 * u - 6) * (2 - u)) := by positivity
  have hge : (4 / 25 : ℝ) * (5 * u - 6)⁻¹ ≤ 4 * (u - 1) ^ 2 / (5 * u - 6) := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by nlinarith [hu.1]) h56.le
  linarith

/-- `barkleyRFromU` restricts to a bijection from $(6/5, 4/3)$ onto $(2/3, +\infty)$. -/
theorem bijOn_barkleyRFromU : BijOn barkleyRFromU (Ioo (6 / 5) (4 / 3)) (Ioi (2 / 3)) := by
  refine ⟨fun u hu ↦ ?_, strictAntiOn_barkleyRFromU.injOn, fun r hr ↦ ?_⟩
  · change 2 / 3 < barkleyRFromU u; rw [← barkleyRFromU_four_thirds]
    exact strictAntiOn_barkleyRFromU_Ioc ⟨hu.1, hu.2.le⟩ ⟨by norm_num, le_rfl⟩ hu.2
  · change 2 / 3 < r at hr
    have hIoo : ∀ᶠ u in 𝓝[>] (6 / 5 : ℝ), u ∈ Ioo (6 / 5 : ℝ) (4 / 3) :=
      Ioo_mem_nhdsGT (by norm_num)
    have hev := hIoo.and (tendsto_barkleyRFromU_nhdsGT.eventually_gt_atTop r)
    obtain ⟨u₁, ⟨hu₁_Ioo, hr_lt⟩, _⟩ := (hev.and self_mem_nhdsWithin).exists
    have hcont : ContinuousOn barkleyRFromU (Icc u₁ (4 / 3)) := fun u hu ↦
      ((contDiffAt_barkleyRFromU (by nlinarith [hu₁_Ioo.1, hu.1, hu.2])).continuousAt)
        |>.continuousWithinAt
    rcases intermediate_value_Icc' hu₁_Ioo.2.le hcont
      ⟨by rw [barkleyRFromU_four_thirds]; exact hr.le, hr_lt.le⟩ with ⟨u, hu_Icc, hru⟩
    have hu_ne_right : u ≠ 4 / 3 := fun h ↦ by
      subst h; rw [barkleyRFromU_four_thirds] at hru; linarith
    exact ⟨u, ⟨lt_of_lt_of_le hu₁_Ioo.1 hu_Icc.1, lt_of_le_of_ne hu_Icc.2 hu_ne_right⟩, hru⟩

/-- Turbulent equilibrium centerline velocity $u_b(r) \in (6/5, 4/3)$ for $r > 2/3$. -/
noncomputable def barkleyUb (r : ℝ) : ℝ :=
  if hr : 2 / 3 < r then Classical.choose (bijOn_barkleyRFromU.surjOn hr) else 4 / 3

theorem barkleyUb_def (r : ℝ) :
    barkleyUb r =
      if hr : 2 / 3 < r then Classical.choose (bijOn_barkleyRFromU.surjOn hr) else 4 / 3 := by rfl

/-- For every $r > 2/3$, $u_b(r) \in (6/5, 4/3)$ and $\mathrm{barkleyRFromU}(u_b(r)) = r$. -/
theorem barkleyUb_spec {r : ℝ} (hr : 2 / 3 < r) :
    barkleyUb r ∈ Ioo (6 / 5) (4 / 3) ∧ barkleyRFromU (barkleyUb r) = r := by
  rw [barkleyUb_def]; split_ifs; exact Classical.choose_spec (bijOn_barkleyRFromU.surjOn hr)

theorem barkleyUb_mem_Ioo {r : ℝ} (hr : 2 / 3 < r) : barkleyUb r ∈ Ioo (6 / 5) (4 / 3) :=
  (barkleyUb_spec hr).1

@[simp, grind =]
theorem barkleyRFromU_barkleyUb {r : ℝ} (hr : 2 / 3 < r) : barkleyRFromU (barkleyUb r) = r :=
  (barkleyUb_spec hr).2

@[simp, grind =]
theorem barkleyUb_barkleyRFromU {u : ℝ} (hu : u ∈ Ioo (6 / 5) (4 / 3)) :
    barkleyUb (barkleyRFromU u) = u := by
  have hr : 2 / 3 < barkleyRFromU u := bijOn_barkleyRFromU.mapsTo hu
  exact bijOn_barkleyRFromU.injOn (barkleyUb_mem_Ioo hr) hu (barkleyRFromU_barkleyUb hr)

theorem eq_barkleyUb_iff {r u : ℝ} (hr : 2 / 3 < r) (hu : u ∈ Ioo (6 / 5) (4 / 3)) :
    u = barkleyUb r ↔ barkleyRFromU u = r :=
  ⟨fun h ↦ h ▸ barkleyRFromU_barkleyUb hr, fun h ↦ by rw [← h, barkleyUb_barkleyRFromU hu]⟩

/-- `barkleyUb` is strictly decreasing on $(2/3, +\infty)$. -/
theorem strictAntiOn_barkleyUb : StrictAntiOn barkleyUb (Ioi (2 / 3)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hnot; push Not at hnot
  rcases eq_or_lt_of_le hnot with heq | hgt
  · have := congrArg barkleyRFromU heq
    rw [barkleyRFromU_barkleyUb hr₁, barkleyRFromU_barkleyUb hr₂] at this; linarith
  · have := strictAntiOn_barkleyRFromU (barkleyUb_mem_Ioo hr₁) (barkleyUb_mem_Ioo hr₂) hgt
    rw [barkleyRFromU_barkleyUb hr₁, barkleyRFromU_barkleyUb hr₂] at this; linarith

/-- `barkleyUb` is $C^\infty$-smooth at every $r > 2/3$. -/
theorem contDiffAt_barkleyUb {r : ℝ} (hr : 2 / 3 < r) : ContDiffAt ℝ ⊤ barkleyUb r := by
  set a := barkleyUb r
  have ha : a ∈ Ioo (6 / 5 : ℝ) (4 / 3) := barkleyUb_mem_Ioo hr
  have hfa : barkleyRFromU a = r := barkleyRFromU_barkleyUb hr
  have hf : ContDiffAt ℝ ⊤ barkleyRFromU a := contDiffAt_barkleyRFromU (by nlinarith [ha.1, ha.2])
  have hdf_neg : deriv barkleyRFromU a < 0 := deriv_barkleyRFromU_neg ha
  have hsd : HasStrictDerivAt barkleyRFromU (deriv barkleyRFromU a) a :=
    hf.hasStrictDerivAt_deriv (by simp)
  let eL : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv barkleyRFromU a) hdf_neg.ne)
  have hf' : HasFDerivAt barkleyRFromU (eL : ℝ →L[ℝ] ℝ) a :=
    (hsd.hasStrictFDerivAt_equiv hdf_neg.ne).hasFDerivAt
  have hloc : ContDiffAt ℝ ⊤ (hf.localInverse hf' (by simp)) (barkleyRFromU a) :=
    hf.to_localInverse hf' (by simp)
  rw [hfa] at hloc
  refine hloc.congr_of_eventuallyEq ?_
  have hloc_r : hf.localInverse hf' (by simp) r = a := by
    rw [← hfa]; exact hf.localInverse_apply_image hf' (by simp)
  have hright : ∀ᶠ y in 𝓝 r, barkleyRFromU (hf.localInverse hf' (by simp) y) = y := by
    rw [← hfa]; exact (hsd.hasStrictFDerivAt_equiv hdf_neg.ne).eventually_right_inverse
  have hin_Ioo : ∀ᶠ y in 𝓝 r, hf.localInverse hf' (by simp) y ∈ Ioo (6 / 5 : ℝ) (4 / 3) :=
    hloc.continuousAt.eventually (hloc_r.symm ▸ Ioo_mem_nhds ha.1 ha.2)
  filter_upwards [Ioi_mem_nhds hr, hright, hin_Ioo] with y hy_gt hy_eq hy_mem
  exact ((eq_barkleyUb_iff hy_gt hy_mem).mpr hy_eq).symm

/-- `barkleyUb` is $C^\infty$-smooth on $(2/3, +\infty)$. -/
theorem contDiffOn_barkleyUb : ContDiffOn ℝ ⊤ barkleyUb (Ioi (2 / 3)) := fun _ hr ↦
  (contDiffAt_barkleyUb hr).contDiffWithinAt

/-- Right-hand limit $\lim_{r \to (2/3)^+} u_b(r) = 4/3$. -/
theorem tendsto_barkleyUb_nhdsGT : Tendsto barkleyUb (𝓝[>] (2 / 3)) (𝓝 (4 / 3)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set η : ℝ := min δ (4 / 3 - 6 / 5) / 2
  have hη : 0 < η := by positivity
  have huη : 4 / 3 - η ∈ Ioo (6 / 5 : ℝ) (4 / 3) :=
    ⟨by dsimp [η]; linarith [min_le_right δ (4 / 3 - 6 / 5)], by linarith⟩
  have hrη : 2 / 3 < barkleyRFromU (4 / 3 - η) := bijOn_barkleyRFromU.mapsTo huη
  filter_upwards [Ioo_mem_nhdsGT hrη] with r hr
  have hub_Ioo := barkleyUb_mem_Ioo hr.1
  have hub_gt : 4 / 3 - η < barkleyUb r := by
    have := strictAntiOn_barkleyUb hr.1 hrη hr.2; rwa [barkleyUb_barkleyRFromU huη] at this
  rw [Real.dist_eq, abs_lt]
  have hηδ : η < δ := by dsimp [η]; linarith [min_le_left δ (4 / 3 - 6 / 5)]
  exact ⟨by linarith [hub_Ioo.2], by linarith [hub_Ioo.2]⟩

/-- Asymptotic limit $\lim_{r \to +\infty} u_b(r) = 6/5$. -/
theorem tendsto_barkleyUb_atTop : Tendsto barkleyUb atTop (𝓝 (6 / 5)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set η : ℝ := min δ (4 / 3 - 6 / 5) / 2
  have hη : 0 < η := by positivity
  have huη : 6 / 5 + η ∈ Ioo (6 / 5 : ℝ) (4 / 3) :=
    ⟨by linarith, by dsimp [η]; linarith [min_le_right δ (4 / 3 - 6 / 5)]⟩
  have hrη : 2 / 3 < barkleyRFromU (6 / 5 + η) := bijOn_barkleyRFromU.mapsTo huη
  filter_upwards [eventually_gt_atTop (barkleyRFromU (6 / 5 + η))] with r hr
  have hub_Ioo := barkleyUb_mem_Ioo (lt_trans hrη hr)
  have hub_lt : barkleyUb r < 6 / 5 + η := by
    have := strictAntiOn_barkleyUb hrη (lt_trans hrη hr) hr
    rwa [barkleyUb_barkleyRFromU huη] at this
  rw [Real.dist_eq, abs_lt]
  have hηδ : η < δ := by dsimp [η]; linarith [min_le_left δ (4 / 3 - 6 / 5)]
  exact ⟨by linarith [hub_Ioo.1], by linarith [hub_Ioo.1]⟩

/-! ### Turbulent Equilibrium $X_2$, Homogeneous Bistability, Slow/Fast Geometry, and Erratum 1 -/

/-- Upper turbulence coordinate $q_{b,+}(r) = 1 + \sqrt{(r + u_b(r) - 2) / (r + 1/10)}$ of $X_2$. -/
@[expose]
noncomputable def barkleyQbPlus (r : ℝ) : ℝ :=
  1 + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10))

theorem barkleyQbPlus_def (r : ℝ) :
    barkleyQbPlus r = 1 + Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) := by rfl

/-- Lower fast-layer coordinate $q_{b,-}(r) = 1 - \sqrt{(r + u_b(r) - 2) / (r + 1/10)}$. -/
@[expose]
noncomputable def barkleyQbMinus (r : ℝ) : ℝ :=
  1 - Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10))

theorem barkleyQbMinus_def (r : ℝ) :
    barkleyQbMinus r = 1 - Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) := by rfl

/-- Upper fast-layer coordinate $q_{f,+}(r) = 1 + \sqrt{r / (r + 1/10)}$ in layer $u = 2$. -/
@[expose]
noncomputable def barkleyQfPlus (r : ℝ) : ℝ := 1 + Real.sqrt (r / (r + 1 / 10))

theorem barkleyQfPlus_def (r : ℝ) : barkleyQfPlus r = 1 + Real.sqrt (r / (r + 1 / 10)) := by rfl

/-- Lower fast-layer coordinate $q_{f,-}(r) = 1 - \sqrt{r / (r + 1/10)}$ in layer $u = 2$. -/
@[expose]
noncomputable def barkleyQfMinus (r : ℝ) : ℝ := 1 - Real.sqrt (r / (r + 1 / 10))

theorem barkleyQfMinus_def (r : ℝ) : barkleyQfMinus r = 1 - Real.sqrt (r / (r + 1 / 10)) := by rfl

/-- Turbulent steady-state equilibrium $X_2(r) = (q_{b,+}(r), 0, u_b(r))$. -/
@[expose]
noncomputable def barkleyX2 (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[barkleyQbPlus r, 0, barkleyUb r]

@[simp, grind =] theorem barkleyX2_zero (r : ℝ) : barkleyX2 r 0 = barkleyQbPlus r := by rfl
@[simp, grind =] theorem barkleyX2_one (r : ℝ) : barkleyX2 r 1 = 0 := by rfl
@[simp, grind =] theorem barkleyX2_two (r : ℝ) : barkleyX2 r 2 = barkleyUb r := by rfl

private lemma barkleyUb_quad_rel {r : ℝ} (hr : 2 / 3 < r) :
    4 * (barkleyUb r - 1) ^ 2 * (r + barkleyUb r - 2) =
      (r + 1 / 10) * (4 - 3 * barkleyUb r) ^ 2 := by
  set u := barkleyUb r
  have hu := barkleyUb_mem_Ioo hr
  have hru := barkleyRFromU_barkleyUb hr
  rw [barkleyRFromU_def, div_eq_iff (by nlinarith [hu.1, hu.2])] at hru
  linear_combination -hru

/-- For $r > 2/3$, $r + u_b(r) - 2 > 0$. -/
theorem barkleyUb_shift_pos {r : ℝ} (hr : 2 / 3 < r) : 0 < r + barkleyUb r - 2 := by
  have hu := barkleyUb_mem_Ioo hr
  have hrel := barkleyUb_quad_rel hr
  have h1 : 0 < 4 * (barkleyUb r - 1) ^ 2 := by nlinarith [hu.1]
  have h2 : 0 < (r + 1 / 10) * (4 - 3 * barkleyUb r) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos (by linarith [hu.2]))
  nlinarith

/-- Rational formula $q_{b,+}(r) - 1 = (4 - 3 u_b(r)) / (2 (u_b(r) - 1))$ for $r > 2/3$. -/
theorem barkleyQbPlus_sub_one_eq {r : ℝ} (hr : 2 / 3 < r) :
    barkleyQbPlus r - 1 = (4 - 3 * barkleyUb r) / (2 * (barkleyUb r - 1)) := by
  set u := barkleyUb r
  have hu := barkleyUb_mem_Ioo hr
  have hsq : (r + u - 2) / (r + 1 / 10) = ((4 - 3 * u) / (2 * (u - 1))) ^ 2 := by
    rw [div_pow, div_eq_div_iff (by linarith) (pow_ne_zero 2 (by linarith [hu.1]))]
    linear_combination barkleyUb_quad_rel hr
  rw [barkleyQbPlus_def, add_sub_cancel_left, hsq,
    Real.sqrt_sq (div_nonneg (by linarith [hu.2]) (by linarith [hu.1]))]

/-- For $r > 2/3$, $1 < q_{b,+}(r) < q_{f,+}(r) < 2$. -/
theorem barkleyQbPlus_bounds {r : ℝ} (hr : 2 / 3 < r) :
    1 < barkleyQbPlus r ∧ barkleyQbPlus r < barkleyQfPlus r ∧ barkleyQfPlus r < 2 := by
  have hu := barkleyUb_mem_Ioo hr
  have hpos := barkleyUb_shift_pos hr
  have hqb : 0 < barkleyQbPlus r - 1 := by
    rw [barkleyQbPlus_sub_one_eq hr]; exact div_pos (by linarith [hu.2]) (by linarith [hu.1])
  have hlt_frac : (r + barkleyUb r - 2) / (r + 1 / 10) < r / (r + 1 / 10) :=
    div_lt_div_of_pos_right (by linarith [hu.2]) (by linarith)
  have hlt_one : r / (r + 1 / 10) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [barkleyQbPlus_def, barkleyQfPlus_def]
    linarith [Real.sqrt_lt_sqrt (by positivity) hlt_frac]
  · rw [barkleyQfPlus_def]
    have := Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ r / (r + 1 / 10)) hlt_one
    rw [Real.sqrt_one] at this; linarith

/-- For $r > 2/3$, `barkleyX2 r` belongs to $M_2(r) \cap H_0$. -/
theorem barkleyX2_mem_barkleyM2_inter_barkleyH0 {r : ℝ} (hr : 2 / 3 < r) :
    barkleyX2 r ∈ barkleyM2 r ∩ barkleyH0 := by
  have hu := barkleyUb_mem_Ioo hr
  have hpos := barkleyUb_shift_pos hr
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · change barkleyUb r = 2 - r + (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2
    rw [barkleyQbPlus_def, add_sub_cancel_left, Real.sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by linarith)]; ring
  · change barkleyG (barkleyQbPlus r) (barkleyUb r) = 0
    have hq : barkleyQbPlus r = 1 + (4 - 3 * barkleyUb r) / (2 * (barkleyUb r - 1)) := by
      linarith [barkleyQbPlus_sub_one_eq hr]
    have hu1 : barkleyUb r - 1 ≠ 0 := by linarith [hu.1]
    rw [barkleyG_def, hq]; field_simp [hu1]; ring

/-- For $r > 2/3$, `barkleyX2 r` is an equilibrium of `barkleyODEVecField`. -/
@[simp, grind =]
theorem barkleyODEVecField_barkleyX2 {r : ℝ} (hr : 2 / 3 < r) (D μ ε c : ℝ) :
    barkleyODEVecField D μ r ε c (barkleyX2 r) = 0 := by
  obtain ⟨hM2, hH0⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
  have hM0 : barkleyX2 r ∈ barkleyM0 r := by rw [barkleyM0_eq_union]; exact Or.inr hM2
  have hf : barkleyF (barkleyQbPlus r) (barkleyUb r) r = 0 := hM0.2
  have hg : barkleyG (barkleyQbPlus r) (barkleyUb r) = 0 := hH0.2
  ext i; fin_cases i <;> simp [barkleyODEVecField, barkleyX2, hf, hg]

/-- **Uniqueness of the turbulent equilibrium on the right branch of $M_2(r)$.** For $r > 2/3$,
`barkleyX2 r` is the unique point $X \in M_2(r) \cap H_0$ with $X_0 > 1$. -/
theorem eq_barkleyX2_of_mem_barkleyM2_inter_barkleyH0 {r : ℝ} (hr : 2 / 3 < r)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ barkleyM2 r ∩ barkleyH0) (hq : 1 < X 0) :
    X = barkleyX2 r := by
  rcases hX with ⟨⟨hX1, hM2⟩, ⟨_, hG⟩⟩
  rw [barkleyG_def] at hG
  have hu_gt1 : 1 < X 2 := by nlinarith
  have hu_lt43 : X 2 < 4 / 3 := by nlinarith
  have hqm1 : X 0 - 1 = (4 - 3 * X 2) / (2 * (X 2 - 1)) := by
    rw [eq_div_iff (by linarith)]; linarith
  have hrel : r * ((5 * X 2 - 6) * (2 - X 2)) =
      (1 / 10) * (4 - 3 * X 2) ^ 2 + 4 * (2 - X 2) * (X 2 - 1) ^ 2 := by
    have hu1_sq : (2 * (X 2 - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hclear : X 2 * (2 * (X 2 - 1)) ^ 2 =
        (2 - r) * (2 * (X 2 - 1)) ^ 2 + (r + 1 / 10) * (4 - 3 * X 2) ^ 2 := by
      calc X 2 * (2 * (X 2 - 1)) ^ 2
          = (2 - r + (r + 1 / 10) * ((4 - 3 * X 2) / (2 * (X 2 - 1))) ^ 2) *
              (2 * (X 2 - 1)) ^ 2 := by rw [← hqm1, ← hM2]
        _ = (2 - r) * (2 * (X 2 - 1)) ^ 2 +
              (r + 1 / 10) * (((4 - 3 * X 2) ^ 2 / (2 * (X 2 - 1)) ^ 2) *
                (2 * (X 2 - 1)) ^ 2) := by rw [div_pow]; ring
        _ = (2 - r) * (2 * (X 2 - 1)) ^ 2 + (r + 1 / 10) * (4 - 3 * X 2) ^ 2 := by
            rw [div_mul_cancel₀ _ hu1_sq]
    linear_combination hclear
  have hrhs_pos : 0 < (1 / 10) * (4 - 3 * X 2) ^ 2 + 4 * (2 - X 2) * (X 2 - 1) ^ 2 := by
    have : 0 < 4 - 3 * X 2 := by linarith
    have : 0 < 2 - X 2 := by linarith
    have : 0 < X 2 - 1 := by linarith
    positivity
  have h56_pos : 0 < 5 * X 2 - 6 := by
    have h2u : 0 < 2 - X 2 := by linarith
    have hprod_pos : 0 < (5 * X 2 - 6) * (2 - X 2) := by nlinarith
    nlinarith
  have hu_Ioo : X 2 ∈ Ioo (6 / 5 : ℝ) (4 / 3) := ⟨by linarith, hu_lt43⟩
  have hX2_eq : X 2 = barkleyUb r := by
    rw [eq_barkleyUb_iff hr hu_Ioo, barkleyRFromU_def, div_eq_iff (by nlinarith)]
    exact hrel.symm
  have hX0_eq : X 0 = barkleyQbPlus r := by
    have h1 := hqm1; rw [hX2_eq, ← barkleyQbPlus_sub_one_eq hr] at h1; linarith
  ext i; fin_cases i <;> simp [barkleyX2, hX0_eq, hX1, hX2_eq]

/-- Additional equilibria of the fast subsystem in layers $u = 2$ and $u = u_b(r)$ for $r > 2/3$. -/
theorem barkleyFastVecField_layer_equilibria {r : ℝ} (hr : 2 / 3 < r) (D μ : ℝ) :
    barkleyFastVecField D μ r !₂[barkleyQfPlus r, 0, 2] = 0 ∧
    barkleyFastVecField D μ r !₂[barkleyQfMinus r, 0, 2] = 0 ∧
    barkleyFastVecField D μ r !₂[0, 0, barkleyUb r] = 0 ∧
    barkleyFastVecField D μ r !₂[barkleyQbMinus r, 0, barkleyUb r] = 0 := by
  have hpos := barkleyUb_shift_pos hr
  have hqf_pos : 0 ≤ r / (r + 1 / 10) := div_nonneg (by linarith) (by linarith)
  have hqb_pos : 0 ≤ (r + barkleyUb r - 2) / (r + 1 / 10) := div_nonneg hpos.le (by linarith)
  have hf1 : barkleyF (barkleyQfPlus r) 2 r = 0 := by
    rw [barkleyF_def, barkleyQfPlus_def, add_sub_cancel_left, Real.sq_sqrt hqf_pos,
      mul_div_cancel₀ _ (by linarith)]; ring
  have hf2 : barkleyF (barkleyQfMinus r) 2 r = 0 := by
    rw [barkleyF_def, barkleyQfMinus_def]
    have hsub : 1 - Real.sqrt (r / (r + 1 / 10)) - 1 = -Real.sqrt (r / (r + 1 / 10)) := by ring
    rw [hsub, neg_sq, Real.sq_sqrt hqf_pos, mul_div_cancel₀ _ (by linarith)]; ring
  have hb2 : barkleyF (barkleyQbMinus r) (barkleyUb r) r = 0 := by
    rw [barkleyF_def, barkleyQbMinus_def]
    have hsub : 1 - Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) - 1 =
        -Real.sqrt ((r + barkleyUb r - 2) / (r + 1 / 10)) := by ring
    rw [hsub, neg_sq, Real.sq_sqrt hqb_pos, mul_div_cancel₀ _ (by linarith)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [barkleyFastVecField, hf1]
  · ext i; fin_cases i <;> simp [barkleyFastVecField, hf2]
  · ext i; fin_cases i <;> simp [barkleyFastVecField]
  · ext i; fin_cases i <;> simp [barkleyFastVecField, hb2]

/-- Spatially homogeneous Barkley kinetics $(q, u) \mapsto (f(q, u; r), \varepsilon g(q, u))$. -/
noncomputable def barkleyHomogeneousVecField (r ε : ℝ)
    (Y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[barkleyF (Y 0) (Y 1) r, ε * barkleyG (Y 0) (Y 1)]

/-- Jacobian matrix of `barkleyHomogeneousVecField` at $(q, u)$. -/
noncomputable def barkleyHomogeneousJac (r ε q u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)
    | 0, 1 => q
    | 1, 0 => 2 * ε * (1 - u)
    | 1, 1 => -ε * (1 + 2 * q)

/-- Chain-rule Fréchet derivative of `barkleyF (qf Z) (uf Z) r`. -/
lemma hasFDerivAt_barkleyF_gen {n : ℕ} {qf uf : EuclideanSpace ℝ (Fin n) → ℝ}
    {qf' uf' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {Y : EuclideanSpace ℝ (Fin n)} (r : ℝ)
    (hq : HasFDerivAt qf qf' Y) (hu : HasFDerivAt uf uf' Y) :
    HasFDerivAt (fun Z ↦ barkleyF (qf Z) (uf Z) r)
      ((r + uf Y - 2 - (r + 1 / 10) * (qf Y - 1) ^ 2 -
          2 * (r + 1 / 10) * qf Y * (qf Y - 1)) • qf' + qf Y • uf') Y := by
  have hqm1 := hq.sub_const 1
  have hsq : HasFDerivAt (fun Z ↦ (qf Z - 1) ^ 2) ((2 * (qf Y - 1)) • qf') Y := by
    simp_rw [sq]
    exact (hqm1.fun_mul hqm1).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hinner := ((hu.const_add r).sub_const 2).fun_sub (hsq.const_mul (r + 1 / 10))
  exact (hq.fun_mul hinner).congr_fderiv (by
    ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring)

/-- Chain-rule Fréchet derivative of `barkleyG (qf Z) (uf Z)`. -/
lemma hasFDerivAt_barkleyG_gen {n : ℕ} {qf uf : EuclideanSpace ℝ (Fin n) → ℝ}
    {qf' uf' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {Y : EuclideanSpace ℝ (Fin n)}
    (hq : HasFDerivAt qf qf' Y) (hu : HasFDerivAt uf uf' Y) :
    HasFDerivAt (fun Z ↦ barkleyG (qf Z) (uf Z))
      ((2 * (1 - uf Y)) • qf' + (-(1 + 2 * qf Y)) • uf') Y := by
  have h1 := (hasFDerivAt_const (2 : ℝ) Y).fun_sub hu
  have h2 := hq.const_mul 2
  have h3 := (hasFDerivAt_const (1 : ℝ) Y).fun_sub hu
  exact (h1.fun_add (h2.fun_mul h3)).congr_fderiv (by
    ext v; simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]; ring)

/-- Fréchet derivative of `barkleyHomogeneousVecField` at every point $Y \in \mathbb{R}^2$. -/
theorem hasFDerivAt_barkleyHomogeneousVecField (r ε : ℝ) (Y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (barkleyHomogeneousVecField r ε)
      (Matrix.toEuclideanLin (barkleyHomogeneousJac r ε (Y 0) (Y 1))).toContinuousLinearMap Y := by
  apply hasFDerivAt_euclideanSpace; intro i
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  fin_cases i
  · exact (hasFDerivAt_barkleyF_gen r (p0.hasFDerivAt (x := Y)) (p1.hasFDerivAt (x := Y)))
      |>.congr_fderiv (by
        ext v; simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
        dsimp [barkleyHomogeneousJac, p0, p1])
  · exact ((hasFDerivAt_barkleyG_gen (p0.hasFDerivAt (x := Y)) (p1.hasFDerivAt (x := Y)))
      |>.const_mul ε).congr_fderiv (by
        ext v; simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
        dsimp [barkleyHomogeneousJac, p0, p1]; ring)

/-- **Homogeneous steady-state Hurwitz bistability.** For $r > 2/3$ and $\varepsilon > 0$, both
$(0, 2)$ and $(q_{b,+}(r), u_b(r))$ have Hurwitz-stable Jacobians and are hyperbolic singularities
of `barkleyHomogeneousVecField`. -/
theorem barkleyHomogeneous_bistable {r ε : ℝ} (hr : 2 / 3 < r) (hε : 0 < ε) :
    (barkleyHomogeneousJac r ε 0 2).IsHurwitzStable ∧
    (barkleyHomogeneousJac r ε (barkleyQbPlus r) (barkleyUb r)).IsHurwitzStable ∧
    Dynamics.IsHyperbolicSingularity (barkleyHomogeneousVecField r ε) !₂[0, 2] ∧
    Dynamics.IsHyperbolicSingularity (barkleyHomogeneousVecField r ε)
      !₂[barkleyQbPlus r, barkleyUb r] := by
  have hu := barkleyUb_mem_Ioo hr
  have hqb := (barkleyQbPlus_bounds hr).1
  obtain ⟨hM2, hH0⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
  have hM2_eq : barkleyUb r = 2 - r + (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 := hM2.2
  have hpar : r + barkleyUb r - 2 - (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 = 0 := by
    linarith [hM2_eq]
  have hH1 : (barkleyHomogeneousJac r ε 0 2).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp [barkleyHomogeneousJac]; exact ⟨by linarith, by nlinarith⟩
  have hH2 : (barkleyHomogeneousJac r ε (barkleyQbPlus r) (barkleyUb r)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp [barkleyHomogeneousJac]; rw [hpar, zero_sub]
    have hA_neg : -2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) < 0 := by
      have : 0 < barkleyQbPlus r * (barkleyQbPlus r - 1) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hD_neg : -ε * (1 + 2 * barkleyQbPlus r) < 0 := by
      linarith [mul_pos hε (by linarith : 0 < 1 + 2 * barkleyQbPlus r)]
    have hBC_neg : barkleyQbPlus r * (2 * ε * (1 - barkleyUb r)) < 0 := by
      nlinarith [mul_pos hε (by linarith [hu.1] : 0 < barkleyUb r - 1)]
    exact ⟨by linarith, by linarith [mul_pos_of_neg_of_neg hA_neg hD_neg]⟩
  have hhyp : ∀ (Y : EuclideanSpace ℝ (Fin 2)), barkleyHomogeneousVecField r ε Y = 0 →
      (barkleyHomogeneousJac r ε (Y 0) (Y 1)).IsHurwitzStable →
      Dynamics.IsHyperbolicSingularity (barkleyHomogeneousVecField r ε) Y := fun Y hY0 hHur ↦ by
    have hfd := hasFDerivAt_barkleyHomogeneousVecField r ε Y
    refine ⟨hfd.differentiableAt, hY0, fun z hz ↦ ?_⟩
    rw [hfd.fderiv, Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly] at hz
    change aeval z (Matrix.toEuclideanLin _).charpoly = 0 at hz
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin] at hz
    exact (Matrix.isHurwitzStable_iff.mp hHur z hz).ne
  refine ⟨hH1, hH2, hhyp !₂[0, 2] (by ext i; fin_cases i <;> simp [barkleyHomogeneousVecField]) hH1,
    hhyp !₂[barkleyQbPlus r, barkleyUb r] ?_ hH2⟩
  have hM0 : barkleyX2 r ∈ barkleyM0 r := by rw [barkleyM0_eq_union]; exact Or.inr hM2
  have hf : barkleyF (barkleyQbPlus r) (barkleyUb r) r = 0 := hM0.2
  have hg : barkleyG (barkleyQbPlus r) (barkleyUb r) = 0 := hH0.2
  ext i; fin_cases i <;> simp [barkleyHomogeneousVecField, hf, hg]

/-- Reduced slow-subsystem vector field $u \mapsto g(0, u) / (u - c)$ on $M_1$. -/
@[expose]
noncomputable def barkleySlowM1 (c u : ℝ) : ℝ := barkleyG 0 u / (u - c)

/-- Right branch $q_2(u) = 1 + \sqrt{(r + u - 2) / (r + 1/10)}$ of $M_2(r)$. -/
@[expose]
noncomputable def barkleyRightBranchQ (r u : ℝ) : ℝ :=
  1 + Real.sqrt ((r + u - 2) / (r + 1 / 10))

/-- Reduced slow-subsystem vector field on the right branch of $M_2(r)$. -/
@[expose]
noncomputable def barkleySlowM2Right (r c u : ℝ) : ℝ :=
  barkleyG (barkleyRightBranchQ r u) u / (u - c)

/-- Derivative of `barkleySlowM1 c` at $u = 2$ for $c \neq 2$. -/
theorem hasDerivAt_barkleySlowM1 {c : ℝ} (hc : c ≠ 2) :
    HasDerivAt (barkleySlowM1 c) (-1 / (2 - c)) 2 := by
  have hg : HasDerivAt (fun u ↦ barkleyG 0 u) (-1) 2 := by
    have : (fun u ↦ barkleyG 0 u) = fun u ↦ 2 - u := funext fun u ↦ by simp [barkleyG]
    rw [this]
    exact ((hasDerivAt_const (2 : ℝ) (2 : ℝ)).fun_sub (hasDerivAt_id' 2)).congr_deriv (by ring)
  have huc : (2 : ℝ) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  exact (hg.div ((hasDerivAt_id' 2).sub_const c) huc).congr_deriv (by
    rw [barkleyG_zero_two]; field_simp [huc]; ring)

/-- Derivative of `barkleySlowM2Right r c` at $u = u_b(r)$ for $r > 2/3$ and $c \neq u_b(r)$. -/
theorem hasDerivAt_barkleySlowM2Right {r c : ℝ} (hr : 2 / 3 < r) (hc : c ≠ barkleyUb r) :
    HasDerivAt (barkleySlowM2Right r c)
      (-(1 + 2 * barkleyQbPlus r +
          (barkleyUb r - 1) / ((r + 1 / 10) * (barkleyQbPlus r - 1))) /
        (barkleyUb r - c)) (barkleyUb r) := by
  set u₀ := barkleyUb r
  have hpos := barkleyUb_shift_pos hr
  have hqb_gt := (barkleyQbPlus_bounds hr).1
  have hr10 : 0 < r + 1 / 10 := by linarith
  have harg_pos : 0 < (r + u₀ - 2) / (r + 1 / 10) := div_pos hpos hr10
  have hsqrt_eq : Real.sqrt ((r + u₀ - 2) / (r + 1 / 10)) = barkleyQbPlus r - 1 := by
    rw [barkleyQbPlus_def]; ring
  have hlin : HasDerivAt (fun u ↦ (r + u - 2) / (r + 1 / 10)) (1 / (r + 1 / 10)) u₀ :=
    ((((hasDerivAt_id' u₀).const_add r).sub_const 2).div_const (r + 1 / 10)).congr_deriv (by ring)
  have hq : HasDerivAt (barkleyRightBranchQ r)
      (1 / (2 * (r + 1 / 10) * (barkleyQbPlus r - 1))) u₀ :=
    ((hlin.sqrt harg_pos.ne').const_add 1).congr_deriv (by
      rw [hsqrt_eq]; field_simp [hr10.ne', (sub_pos.mpr hqb_gt).ne'])
  have hnum : HasDerivAt (fun u ↦ barkleyG (barkleyRightBranchQ r u) u)
      (-(1 + 2 * barkleyQbPlus r + (u₀ - 1) / ((r + 1 / 10) * (barkleyQbPlus r - 1)))) u₀ := by
    have hq_u₀ : barkleyRightBranchQ r u₀ = barkleyQbPlus r := rfl
    exact (((hasDerivAt_const u₀ (2 : ℝ)).fun_sub (hasDerivAt_id' u₀)).fun_add
      ((hq.const_mul 2).fun_mul
        ((hasDerivAt_const u₀ (1 : ℝ)).fun_sub (hasDerivAt_id' u₀)))).congr_deriv (by
      rw [hq_u₀]; field_simp [hr10.ne', (sub_pos.mpr hqb_gt).ne']; ring)
  have hG0 : barkleyG (barkleyRightBranchQ r u₀) u₀ = 0 :=
    (barkleyX2_mem_barkleyM2_inter_barkleyH0 hr).2.2
  have huc : u₀ - c ≠ 0 := sub_ne_zero.mpr hc.symm
  exact (hnum.div ((hasDerivAt_id' u₀).sub_const c) huc).congr_deriv (by
    rw [hG0]; field_simp [huc]; ring)

/-- **Slow-subsystem sink criterion.** For $r > 2/3$, $c \neq 2$, and $c \neq u_b(r)$, the slow
flows on $M_1$ at $u = 2$ and on the right branch of $M_2(r)$ at $u = u_b(r)$ both have strictly
negative derivatives if and only if $c < u_b(r)$. -/
theorem deriv_barkleySlow_neg_iff {r c : ℝ} (hr : 2 / 3 < r) (hc2 : c ≠ 2)
    (hcub : c ≠ barkleyUb r) :
    deriv (barkleySlowM1 c) 2 < 0 ∧ deriv (barkleySlowM2Right r c) (barkleyUb r) < 0 ↔
      c < barkleyUb r := by
  have hu := barkleyUb_mem_Ioo hr
  have hqb_gt := (barkleyQbPlus_bounds hr).1
  rw [(hasDerivAt_barkleySlowM1 hc2).deriv, (hasDerivAt_barkleySlowM2Right hr hcub).deriv]
  set N := 1 + 2 * barkleyQbPlus r +
    (barkleyUb r - 1) / ((r + 1 / 10) * (barkleyQbPlus r - 1))
  have hN_pos : 0 < N := by
    have : 0 < barkleyUb r - 1 := by linarith [hu.1]
    have : 0 < r + 1 / 10 := by linarith
    have : 0 < barkleyQbPlus r - 1 := by linarith
    positivity
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun hlt ↦ ⟨div_neg_of_neg_of_pos (by norm_num) (by linarith [hu.2]),
    div_neg_of_neg_of_pos (by linarith) (by linarith)⟩⟩
  by_contra hge; push Not at hge
  have hlt : barkleyUb r - c < 0 := by linarith [lt_of_le_of_ne hge hcub.symm]
  linarith [div_pos_of_neg_of_neg (by linarith : -N < 0) hlt]

/-- Sufficient condition $c < \max(2 - r, 6/5) \implies c < u_b(r)$ for $r > 2/3$. -/
theorem lt_barkleyUb_of_lt_max {r c : ℝ} (hr : 2 / 3 < r) (hc : c < max (2 - r) (6 / 5)) :
    c < barkleyUb r :=
  lt_trans hc (max_lt (by linarith [barkleyUb_shift_pos hr]) (barkleyUb_mem_Ioo hr).1)

/-- Planar fast-subsystem vector field $(q, s) \mapsto (s, ((u + \mu) s - f(q, u; r)) / D)$. -/
@[expose]
noncomputable def barkleyFastLayerVecField (D μ r u : ℝ)
    (Y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Y 1, ((u + μ) * Y 1 - barkleyF (Y 0) u r) / D]

/-- Jacobian matrix of `barkleyFastLayerVecField` at $(q, s)$. -/
noncomputable def barkleyFastLayerJac (D μ r q u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -(r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)) / D
    | 1, 1 => (u + μ) / D

/-- Fréchet derivative of `barkleyFastLayerVecField` at $(q, s)$. -/
theorem hasFDerivAt_barkleyFastLayerVecField (D μ r u : ℝ) (Y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (barkleyFastLayerVecField D μ r u)
      (Matrix.toEuclideanLin (barkleyFastLayerJac D μ r (Y 0) u)).toContinuousLinearMap Y := by
  apply hasFDerivAt_euclideanSpace; intro i
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  fin_cases i
  · exact (p1.hasFDerivAt (x := Y)).congr_fderiv (by
      ext v; simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
      dsimp [barkleyFastLayerJac, p0, p1]; ring)
  · have hF := hasFDerivAt_barkleyF_gen r (p0.hasFDerivAt (x := Y)) (hasFDerivAt_const u Y)
    have hnum := ((p1.hasFDerivAt (x := Y)).const_mul (u + μ)).fun_sub hF
    exact (hasFDerivAt_div_const hnum D).congr_fderiv (by
      ext v
      simp only [Fin.sum_univ_two, add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul]
      dsimp [barkleyFastLayerJac, p0, p1]; ring)

/-- Companion `2 × 2` matrix `[[0, 1], [a, b]]` representing planar second-order ODE Jacobians. -/
def barkleyCompanionTwo (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => a | 1, 1 => b

private lemma saddle_spectrum_of_companion_two {a b : ℝ} (ha : 0 < a) :
    ∃ lam1 lam2 : ℝ, lam1 < 0 ∧ 0 < lam2 ∧
      Dynamics.complexifiedSpectrum (Matrix.toEuclideanLin (barkleyCompanionTwo a b)) =
        {(lam1 : ℂ), (lam2 : ℂ)} := by
  set s := Real.sqrt (b ^ 2 + 4 * a)
  have hs_sq : s ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt (by positivity)
  have hs_gt : |b| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  refine ⟨(b - s) / 2, (b + s) / 2, by linarith [le_abs_self b],
    by linarith [neg_le_abs b], ?_⟩
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  dsimp [barkleyCompanionTwo]
  simp only [zero_add, zero_mul, one_mul, zero_sub, map_add, map_sub, map_mul, map_pow, map_neg,
    aeval_X, aeval_C, Set.mem_insert_iff, Set.mem_singleton_iff]
  change z ^ 2 - (b : ℂ) * z + -(a : ℂ) = 0 ↔ _
  have hfac : z ^ 2 - (b : ℂ) * z + -(a : ℂ) =
      (z - (((b - s) / 2 : ℝ) : ℂ)) * (z - (((b + s) / 2 : ℝ) : ℂ)) := by
    have hreal : (a : ℝ) = -(((b - s) / 2) * ((b + s) / 2)) := by
      linear_combination -(1 / 4 : ℝ) * hs_sq
    push_cast [hreal]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Fast-subsystem hyperbolic saddle theorem.** For $D > 0$ and $r > 2/3$, the fast-layer
Jacobians at $(0, 0)$ (in $u = 2$) and $(q_{b,+}(r), 0)$ (in $u = u_b(r)$) have strictly negative
determinants and both equilibria are hyperbolic saddles with opposite-sign real eigenvalues. -/
theorem barkleyFastLayer_saddles {D μ r : ℝ} (hD : 0 < D) (hr : 2 / 3 < r) :
    (barkleyFastLayerJac D μ r 0 2).det = -1 / (10 * D) ∧
    -1 / (10 * D) < 0 ∧
    (barkleyFastLayerJac D μ r (barkleyQbPlus r) (barkleyUb r)).det =
      -2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D ∧
    -2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D < 0 ∧
    Dynamics.IsHyperbolicSingularity (barkleyFastLayerVecField D μ r 2) !₂[0, 0] ∧
    Dynamics.IsHyperbolicSingularity
      (barkleyFastLayerVecField D μ r (barkleyUb r)) !₂[barkleyQbPlus r, 0] ∧
    (∃ lam1 lam2 : ℝ, lam1 < 0 ∧ 0 < lam2 ∧
      Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyFastLayerVecField D μ r 2) !₂[0, 0]).toLinearMap =
        {(lam1 : ℂ), (lam2 : ℂ)}) ∧
    (∃ lam1 lam2 : ℝ, lam1 < 0 ∧ 0 < lam2 ∧
      Dynamics.complexifiedSpectrum (fderiv ℝ
        (barkleyFastLayerVecField D μ r (barkleyUb r)) !₂[barkleyQbPlus r, 0]).toLinearMap =
        {(lam1 : ℂ), (lam2 : ℂ)}) := by
  have hqb := (barkleyQbPlus_bounds hr).1
  obtain ⟨hM2, _⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
  have hM2_eq : barkleyUb r = 2 - r + (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 := hM2.2
  have hpar : r + barkleyUb r - 2 - (r + 1 / 10) * (barkleyQbPlus r - 1) ^ 2 = 0 := by
    linarith [hM2_eq]
  have hdet1 : (barkleyFastLayerJac D μ r 0 2).det = -1 / (10 * D) := by
    rw [Matrix.det_fin_two]; dsimp [barkleyFastLayerJac]; field_simp [hD.ne']; ring
  have hdet2 : (barkleyFastLayerJac D μ r (barkleyQbPlus r) (barkleyUb r)).det =
      -2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D := by
    rw [Matrix.det_fin_two]; dsimp [barkleyFastLayerJac]; rw [hpar]; ring
  have hq_prod_pos : 0 < barkleyQbPlus r * (barkleyQbPlus r - 1) :=
    mul_pos (by linarith) (by linarith)
  have hd2_neg : -2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) hD
  have hfd1 := hasFDerivAt_barkleyFastLayerVecField D μ r 2 !₂[0, 0]
  have hfd2 := hasFDerivAt_barkleyFastLayerVecField D μ r (barkleyUb r) !₂[barkleyQbPlus r, 0]
  have hJ1 : barkleyFastLayerJac D μ r 0 2 = barkleyCompanionTwo (1 / (10 * D)) ((2 + μ) / D) := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [barkleyFastLayerJac, barkleyCompanionTwo]
    ring
  have hJ2 : barkleyFastLayerJac D μ r (barkleyQbPlus r) (barkleyUb r) =
      barkleyCompanionTwo (2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D)
        ((barkleyUb r + μ) / D) := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [barkleyFastLayerJac, barkleyCompanionTwo]
    rw [hpar]; ring
  obtain ⟨l1, l2, hl1, hl2, hsp1⟩ :=
    saddle_spectrum_of_companion_two (a := 1 / (10 * D)) (b := (2 + μ) / D) (by positivity)
  have ha2_pos : 0 < 2 * (r + 1 / 10) * barkleyQbPlus r * (barkleyQbPlus r - 1) / D :=
    div_pos (by nlinarith) hD
  obtain ⟨m1, m2, hm1, hm2, hsp2⟩ :=
    saddle_spectrum_of_companion_two (b := (barkleyUb r + μ) / D) ha2_pos
  have hspec1 : Dynamics.complexifiedSpectrum
      (fderiv ℝ (barkleyFastLayerVecField D μ r 2) !₂[0, 0]).toLinearMap =
      {(l1 : ℂ), (l2 : ℂ)} := by rw [hfd1.fderiv]; simpa [hJ1] using hsp1
  have hspec2 : Dynamics.complexifiedSpectrum (fderiv ℝ
      (barkleyFastLayerVecField D μ r (barkleyUb r)) !₂[barkleyQbPlus r, 0]).toLinearMap =
      {(m1 : ℂ), (m2 : ℂ)} := by rw [hfd2.fderiv]; simpa [hJ2] using hsp2
  refine ⟨hdet1, div_neg_of_neg_of_pos (by norm_num) (by positivity), hdet2, hd2_neg,
    ⟨hfd1.differentiableAt, ?_, ?_⟩, ⟨hfd2.differentiableAt, ?_, ?_⟩,
    ⟨l1, l2, hl1, hl2, hspec1⟩, ⟨m1, m2, hm1, hm2, hspec2⟩⟩
  · ext i; fin_cases i <;> simp [barkleyFastLayerVecField]
  · intro z hz; rw [hspec1] at hz; rcases hz with rfl | rfl <;> simp [hl1.ne, hl2.ne']
  · have hM0 : barkleyX2 r ∈ barkleyM0 r := by rw [barkleyM0_eq_union]; exact Or.inr hM2
    have hf : barkleyF (barkleyQbPlus r) (barkleyUb r) r = 0 := hM0.2
    ext i; fin_cases i <;> simp [barkleyFastLayerVecField, hf]
  · intro z hz; rw [hspec2] at hz; rcases hz with rfl | rfl <;> simp [hm1.ne, hm2.ne']

/-- Stable orbit set $W_{\alpha}^s(X)$ of states on global solutions converging to $X$ as
$\xi \to +\infty$. -/
def barkleyStableOrbitSet (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    IsBarkleyODESolution D μ r ε c γ ∧ γ 0 = p ∧ Tendsto γ atTop (𝓝 X)}

/-- Unstable orbit set $W_{\alpha}^u(X)$ of states on global solutions converging to $X$ as
$\xi \to -\infty$. -/
def barkleyUnstableOrbitSet (D μ r ε c : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    IsBarkleyODESolution D μ r ε c γ ∧ γ 0 = p ∧ Tendsto γ atBot (𝓝 X)}

/-- Orbits in $W_{\alpha}^s(X)$ yield traveling-wave solutions of the Barkley PDE whose profiles
converge to $(X_0, X_2)$ as $\xi = x - c t \to +\infty$. -/
theorem mem_barkleyStableOrbitSet_travelingWave
    {D ζ c r ε : ℝ} {X p : EuclideanSpace ℝ (Fin 3)} (hD : D ≠ 0)
    (hp : p ∈ barkleyStableOrbitSet D (barkleyMu ζ c) r ε c X) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), γ 0 = p ∧
      IsBarkleyPDESolution D ζ r ε
        (fun x t ↦ γ (x - c * t) 0) (fun x t ↦ γ (x - c * t) 2) ∧
      Tendsto (fun ξ ↦ (γ ξ 0, γ ξ 2)) atTop (𝓝 (X 0, X 2)) := by
  rcases hp with ⟨γ, hγ, h0, htend⟩
  refine ⟨γ, h0, hγ.isBarkleyPDESolution_travelingWave hD, ?_⟩
  have hc0 : Continuous fun Y : EuclideanSpace ℝ (Fin 3) ↦ (Y 0, Y 2) := by fun_prop
  exact (hc0.tendsto X).comp htend

/-! ### Erratum 1 Witness on the Outer-Squared Reaction Formula -/

/-- Planar fast-layer vector field using `barkleyFLiteralOuterSq`. -/
noncomputable def barkleyFastLayerLiteralVecField (D μ r u : ℝ)
    (Y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Y 1, ((u + μ) * Y 1 - barkleyFLiteralOuterSq (Y 0) u r) / D]

/-- At $r = 7/10 > 2/3$, `barkleyFLiteralOuterSq (barkleyQfPlus (7/10)) 2 (7/10) ≠ 0`. -/
theorem barkleyFLiteralOuterSq_qfPlus_ne_zero :
    barkleyFLiteralOuterSq (barkleyQfPlus (7 / 10)) 2 (7 / 10) ≠ 0 := by
  rw [barkleyFLiteralOuterSq_def, barkleyQfPlus_def]
  have hsqrt_pos : 0 < Real.sqrt ((7 / 10 : ℝ) / (7 / 10 + 1 / 10)) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hq_pos : 0 < 1 + Real.sqrt ((7 / 10 : ℝ) / (7 / 10 + 1 / 10)) := by linarith
  have hne : (7 / 10 : ℝ) + 2 - 2 -
      (7 / 10 + 1 / 10) * (1 + Real.sqrt ((7 / 10 : ℝ) / (7 / 10 + 1 / 10)) - 1) ≠ 0 := by
    intro h0
    have h1 : (4 / 5 : ℝ) * Real.sqrt (7 / 8) = 7 / 10 := by
      have : (7 / 10 : ℝ) / (7 / 10 + 1 / 10) = 7 / 8 := by norm_num
      rw [this] at h0; linarith
    have hsq := congrArg (· ^ 2) h1
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  exact mul_ne_zero hq_pos.ne' (pow_ne_zero 2 hne)

/-- At $r = 7/10 > 2/3$ and $D > 0$, the fast-layer linearization of
`barkleyFastLayerLiteralVecField` at $(0, 0)$ in layer $u = 2$ has determinant
$(2 \cdot \frac{7}{10} + \frac{1}{10})^2 / D > 0$, precluding opposite-sign real eigenvalues. -/
theorem det_barkleyFastLiteralJacobian_pos {D μ : ℝ} (hD : 0 < D) :
    let J := barkleyCompanionTwo (-((2 * (7 / 10 : ℝ) + 1 / 10) ^ 2) / D) ((2 + μ) / D)
    HasFDerivAt (barkleyFastLayerLiteralVecField D μ (7 / 10) 2)
      (Matrix.toEuclideanLin J).toContinuousLinearMap !₂[0, 0] ∧
    J.det = (2 * (7 / 10 : ℝ) + 1 / 10) ^ 2 / D ∧
    0 < J.det ∧
    ¬ ∃ (lam1 lam2 : ℝ), lam1 < 0 ∧ 0 < lam2 ∧
      (lam1 : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyFastLayerLiteralVecField D μ (7 / 10) 2) !₂[0, 0]).toLinearMap ∧
      (lam2 : ℂ) ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ (barkleyFastLayerLiteralVecField D μ (7 / 10) 2) !₂[0, 0]).toLinearMap := by
  intro J
  have hfd : HasFDerivAt (barkleyFastLayerLiteralVecField D μ (7 / 10) 2)
      (Matrix.toEuclideanLin J).toContinuousLinearMap !₂[0, 0] := by
    apply hasFDerivAt_euclideanSpace; intro i
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    fin_cases i
    · exact (p1.hasFDerivAt (x := !₂[0, 0])).congr_fderiv (by
        ext v; simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul]
        dsimp [J, barkleyCompanionTwo, p0, p1]; ring)
    · have hlin := (hasFDerivAt_const ((7 / 10 : ℝ) + 2 - 2) !₂[0, 0]).fun_sub
        (((p0.hasFDerivAt (x := !₂[0, 0])).sub_const 1).const_mul (7 / 10 + 1 / 10))
      have hsq : HasFDerivAt (𝕜 := ℝ)
          (fun Z ↦ ((7 / 10 : ℝ) + 2 - 2 - (7 / 10 + 1 / 10) * (p0 Z - 1)) ^ 2)
          ((-(12 / 5 : ℝ)) • p0) !₂[0, 0] := by
        simp_rw [sq]; exact hlin.fun_mul hlin |>.congr_fderiv (by
          ext v
          have hp0 : p0 !₂[0, 0] = 0 := rfl
          simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, hp0]; ring)
      have hnum := ((p1.hasFDerivAt (x := !₂[0, 0])).const_mul (2 + μ)).fun_sub
        ((p0.hasFDerivAt (x := !₂[0, 0])).fun_mul hsq)
      exact ((hasFDerivAt_div_const hnum D).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun Z ↦ by
          change ((2 + μ) * p1 Z - p0 Z * _) / D =
            ((2 + μ) * p1 Z - barkleyFLiteralOuterSq (p0 Z) 2 (7 / 10)) / D
          rw [barkleyFLiteralOuterSq_def]; rfl))).congr_fderiv (by
        ext v
        simp only [Fin.sum_univ_two, add_apply, sub_apply, smul_apply, smul_eq_mul]
        dsimp [J, barkleyCompanionTwo, p0, p1]; ring)
  have hdet : J.det = (2 * (7 / 10 : ℝ) + 1 / 10) ^ 2 / D := by
    rw [Matrix.det_fin_two]; dsimp [J, barkleyCompanionTwo]; ring
  have hdet_pos : 0 < J.det := by rw [hdet]; positivity
  refine ⟨hfd, hdet, hdet_pos, ?_⟩
  rintro ⟨lam1, lam2, h1, h2, hm1, hm2⟩
  rw [hfd.fderiv] at hm1 hm2
  have hroot : ∀ r₀ : ℝ,
      (r₀ : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toEuclideanLin J) →
      J.charpoly.IsRoot r₀ := fun r₀ hr₀ ↦ by
    rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin] at hr₀
    change aeval (algebraMap ℝ ℂ r₀) J.charpoly = 0 at hr₀
    rw [Polynomial.aeval_algebraMap_apply, map_eq_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at hr₀
    exact hr₀
  have hr1 := hroot lam1 hm1
  have hr2 := hroot lam2 hm2
  rw [Matrix.charpoly_fin_two, Polynomial.IsRoot.def] at hr1 hr2
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] at hr1 hr2
  have htr : J.trace = lam1 + lam2 :=
    mul_right_cancel₀ (by linarith : lam1 - lam2 ≠ 0) (by linear_combination -(hr1 - hr2))
  have hd_eq : J.det = lam1 * lam2 := by linear_combination hr1 + lam1 * htr
  linarith [hd_eq ▸ mul_neg_of_neg_of_pos h1 h2]

end Papers.arxiv_2502_08349
