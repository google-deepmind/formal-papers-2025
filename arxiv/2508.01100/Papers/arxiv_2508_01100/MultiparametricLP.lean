module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01100.OptiGraphAndBenders
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Topology.PL.Map

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# Multiparametric Linear Programming and Critical-Region Partitions (`arXiv:2508.01100`, Sec. 2.3)

Formalization of general multiparametric optimization (Eq. (5)), multiparametric linear
programs (Eq. (6)), KKT optimality characterization bridged to
`Optimization.NonlinearProgram` and `LinearProgramming.IsUnrestrictedIneqDualFeasible`, and
explicit piecewise-affine critical-region partitions (Eq. (7)) on `TauCeti.IsConvexPolyhedron`
and `TauCeti.IsPiecewiseAffineOn`.

## Main declarations

- `GeneralMPProblem`, `GeneralMPProblem.IsFeasible`, `GeneralMPProblem.optVal`: general
  multiparametric program (Eq. (5)).
- `MPLPProblem`, `MPLPProblem.paramSet`, `MPLPProblem.isConvexPolyhedron_paramSet`,
  `MPLPProblem.IsPrimalFeasible`, `MPLPProblem.obj`, `MPLPProblem.IsPrimalOptimal`,
  `MPLPProblem.optVal`: multiparametric linear program (Eq. (6)) and polyhedrality of
  `Θ`.
- `MPLPProblem.IsKKTPoint`, `MPLPProblem.toNonlinearProgram`,
  `MPLPProblem.isKKTPoint_iff_nonlinearProgram`, `MPLPProblem.weak_duality`,
  `MPLPProblem.isPrimalOptimal_of_isKKTPoint`,
  `MPLPProblem.exists_isKKTPoint_of_isPrimalOptimal`: mp-LP weak duality, KKT sufficiency and
  necessity, and canonical `Optimization.NonlinearProgram` bridge.
- `CriticalRegionPiece`, `CriticalRegionPiece.region`,
  `CriticalRegionPiece.isConvexPolyhedron_region`, `CriticalRegionPiece.affineMap`,
  `IsCriticalRegionPartition`, `isPiecewiseAffineOn_of_criticalPartition`,
  `optVal_eq_eval_on_criticalRegion`: critical-region polytopes, `TauCeti.IsPiecewiseAffineOn`
  explicit policy representation (Eq. (7)), and value evaluation.

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 2.3 (Eq. (5), Eq. (6), Eq. (7)).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

/-! ### 1. General Multiparametric Programming (Eq. (5)) -/

section GeneralMP

/-- General multiparametric optimization problem (Eq. (5)):
`J^*(θ) = min { f x θ | g k x θ ≤ 0 ∀ k, θ ∈ Θ }`. -/
structure GeneralMPProblem (ιx ιθ ιg : Type*) where
  /-- Parametric objective `f(x, θ)`. -/
  f : (ιx → ℝ) → (ιθ → ℝ) → ℝ
  /-- Parametric inequality constraints `g_k(x, θ) ≤ 0`. -/
  g : ιg → (ιx → ℝ) → (ιθ → ℝ) → ℝ
  /-- Bounded parameter polytope `Θ`. -/
  Theta : Set (ιθ → ℝ)

namespace GeneralMPProblem

variable {ιx ιθ ιg : Type*}

/-- Feasibility of `(θ, x)` for `GeneralMPProblem`. -/
@[expose] def IsFeasible (P : GeneralMPProblem ιx ιθ ιg) (θ : ιθ → ℝ) (x : ιx → ℝ) : Prop :=
  θ ∈ P.Theta ∧ ∀ k : ιg, P.g k x θ ≤ 0

lemma isFeasible_def (P : GeneralMPProblem ιx ιθ ιg) (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.IsFeasible θ x = (θ ∈ P.Theta ∧ ∀ k : ιg, P.g k x θ ≤ 0) := rfl

@[simp, grind =]
theorem isFeasible_iff {P : GeneralMPProblem ιx ιθ ιg} {θ : ιθ → ℝ} {x : ιx → ℝ} :
    P.IsFeasible θ x ↔ θ ∈ P.Theta ∧ ∀ k : ιg, P.g k x θ ≤ 0 := Iff.rfl

/-- Parametric optimal value function `J^*(θ)`. -/
@[expose] noncomputable def optVal (P : GeneralMPProblem ιx ιθ ιg) (θ : ιθ → ℝ) : ℝ :=
  sInf ((fun x ↦ P.f x θ) '' {x | P.IsFeasible θ x})

lemma optVal_def (P : GeneralMPProblem ιx ιθ ιg) (θ : ιθ → ℝ) :
    P.optVal θ = sInf ((fun x ↦ P.f x θ) '' {x | P.IsFeasible θ x}) := rfl

end GeneralMPProblem

end GeneralMP

/-! ### 2. Multiparametric Linear Programming (Eq. (6)) -/

section MPLP

/-- Multiparametric linear program (Eq. (6)):
`min { cᵀ x + θᵀ Hᵀ x | A x ≤ b + F θ, A_eq x = b_eq + F_eq θ, A_θ θ ≤ b_θ }`. -/
structure MPLPProblem (ιx ιθ m s r : Type*) where
  /-- Linear cost vector `c`. -/
  c : ιx → ℝ
  /-- Bilinear parameter-decision objective coupling `H`. -/
  H : Matrix ιx ιθ ℝ
  /-- Inequality constraint matrix `A`. -/
  A : Matrix m ιx ℝ
  /-- Inequality base right-hand side `b`. -/
  b : m → ℝ
  /-- Inequality parameter matrix `F`. -/
  F : Matrix m ιθ ℝ
  /-- Equality constraint matrix `A_eq`. -/
  Aeq : Matrix s ιx ℝ
  /-- Equality base right-hand side `b_eq`. -/
  beq : s → ℝ
  /-- Equality parameter matrix `F_eq`. -/
  Feq : Matrix s ιθ ℝ
  /-- Parameter space inequality matrix `A_θ`. -/
  Aθ : Matrix r ιθ ℝ
  /-- Parameter space right-hand side `b_θ`. -/
  bθ : r → ℝ

namespace MPLPProblem

variable {ιx ιθ m s r : Type*}

/-- Parameter polytope `Θ = {θ | A_θ θ ≤ b_θ}` (Eq. (6)). -/
@[expose] def paramSet [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) : Set (ιθ → ℝ) :=
  {θ | ∀ k : r, (P.Aθ *ᵥ θ) k ≤ P.bθ k}

lemma paramSet_def [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) :
    P.paramSet = {θ | ∀ k : r, (P.Aθ *ᵥ θ) k ≤ P.bθ k} := rfl

@[simp, grind =]
theorem mem_paramSet_iff [Fintype ιθ] {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} :
    θ ∈ P.paramSet ↔ ∀ k : r, (P.Aθ *ᵥ θ) k ≤ P.bθ k := Iff.rfl

private noncomputable def affineHalfspaceFun {ιθ κ : Type*} [Fintype ιθ]
    (M : Matrix κ ιθ ℝ) (rhs : κ → ℝ) (k : κ) : (ιθ → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ j : ιθ, M k j • ContinuousLinearMap.proj j).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (ιθ → ℝ) (rhs k)

private lemma affineHalfspaceFun_apply {ιθ κ : Type*} [Fintype ιθ]
    (M : Matrix κ ιθ ℝ) (rhs : κ → ℝ) (k : κ) (θ : ιθ → ℝ) :
    affineHalfspaceFun M rhs k θ = (M *ᵥ θ) k - rhs k := by
  simp [affineHalfspaceFun, mulVec, dotProduct]

/-- The parameter space `P.paramSet` is a `TauCeti.IsConvexPolyhedron` whenever `r` is finite. -/
theorem isConvexPolyhedron_paramSet [Fintype ιθ] [Finite r] (P : MPLPProblem ιx ιθ m s r) :
    TauCeti.IsConvexPolyhedron P.paramSet := by
  have hEq : P.paramSet = {θ : ιθ → ℝ | ∀ k : r, affineHalfspaceFun P.Aθ P.bθ k θ ≤ 0} := by
    ext θ
    simp only [mem_paramSet_iff, Set.mem_ofPred_eq, affineHalfspaceFun_apply, sub_nonpos]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (affineHalfspaceFun P.Aθ P.bθ)

/-- Constraint-only feasibility of `x` at parameter `θ` (without checking `θ ∈ P.paramSet`). -/
@[expose] def IsConstraintsFeasible [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) : Prop :=
  (∀ i : m, (P.A *ᵥ x) i ≤ P.b i + (P.F *ᵥ θ) i) ∧
    (∀ j : s, (P.Aeq *ᵥ x) j = P.beq j + (P.Feq *ᵥ θ) j)

lemma isConstraintsFeasible_def [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.IsConstraintsFeasible θ x =
      ((∀ i : m, (P.A *ᵥ x) i ≤ P.b i + (P.F *ᵥ θ) i) ∧
        (∀ j : s, (P.Aeq *ᵥ x) j = P.beq j + (P.Feq *ᵥ θ) j)) := rfl

@[simp, grind =]
theorem isConstraintsFeasible_iff [Fintype ιx] [Fintype ιθ] {P : MPLPProblem ιx ιθ m s r}
    {θ : ιθ → ℝ} {x : ιx → ℝ} :
    P.IsConstraintsFeasible θ x ↔
      (∀ i : m, (P.A *ᵥ x) i ≤ P.b i + (P.F *ᵥ θ) i) ∧
        (∀ j : s, (P.Aeq *ᵥ x) j = P.beq j + (P.Feq *ᵥ θ) j) := Iff.rfl

/-- Full primal feasibility of `(θ, x)` for `MPLPProblem` (`θ ∈ Θ` and linear constraints hold). -/
@[expose] def IsPrimalFeasible [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) : Prop :=
  θ ∈ P.paramSet ∧ P.IsConstraintsFeasible θ x

lemma isPrimalFeasible_def [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.IsPrimalFeasible θ x = (θ ∈ P.paramSet ∧ P.IsConstraintsFeasible θ x) := rfl

@[simp, grind =]
theorem isPrimalFeasible_iff [Fintype ιx] [Fintype ιθ] {P : MPLPProblem ιx ιθ m s r}
    {θ : ιθ → ℝ} {x : ιx → ℝ} :
    P.IsPrimalFeasible θ x ↔ θ ∈ P.paramSet ∧ P.IsConstraintsFeasible θ x := Iff.rfl

/-- Parametric objective `cᵀ x + θᵀ Hᵀ x` of `MPLPProblem`. -/
@[expose] def obj [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) : ℝ :=
  P.c ⬝ᵥ x + θ ⬝ᵥ (P.Hᵀ *ᵥ x)

lemma obj_def [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.obj θ x = P.c ⬝ᵥ x + θ ⬝ᵥ (P.Hᵀ *ᵥ x) := rfl

@[simp, grind =]
theorem obj_apply [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.obj θ x = P.c ⬝ᵥ x + θ ⬝ᵥ (P.Hᵀ *ᵥ x) := rfl

/-- Equivalent linear-in-`x` form `P.obj θ x = (P.c + P.H *ᵥ θ) ⬝ᵥ x`. -/
theorem obj_eq_dotProduct [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.obj θ x = (P.c + P.H *ᵥ θ) ⬝ᵥ x := by
  have hswap : θ ⬝ᵥ (P.Hᵀ *ᵥ x) = (P.H *ᵥ θ) ⬝ᵥ x := by
    rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [obj_apply, hswap, add_dotProduct]

/-- Primal optimality of `x` at parameter `θ` for `MPLPProblem`. -/
@[expose] def IsPrimalOptimal [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) : Prop :=
  P.IsPrimalFeasible θ x ∧ ∀ x', P.IsPrimalFeasible θ x' → P.obj θ x ≤ P.obj θ x'

lemma isPrimalOptimal_def [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.IsPrimalOptimal θ x =
      (P.IsPrimalFeasible θ x ∧ ∀ x', P.IsPrimalFeasible θ x' → P.obj θ x ≤ P.obj θ x') := rfl

@[simp, grind =]
theorem isPrimalOptimal_iff [Fintype ιx] [Fintype ιθ] {P : MPLPProblem ιx ιθ m s r}
    {θ : ιθ → ℝ} {x : ιx → ℝ} :
    P.IsPrimalOptimal θ x ↔
      P.IsPrimalFeasible θ x ∧ ∀ x', P.IsPrimalFeasible θ x' → P.obj θ x ≤ P.obj θ x' := Iff.rfl

/-- Parametric optimal value function `z(θ)` of `MPLPProblem`. -/
@[expose] noncomputable def optVal [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) : ℝ :=
  sInf ((P.obj θ ·) '' {x | P.IsPrimalFeasible θ x})

lemma optVal_def [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) :
    P.optVal θ = sInf ((P.obj θ ·) '' {x | P.IsPrimalFeasible θ x}) := rfl

theorem IsPrimalOptimal.optVal_eq [Fintype ιx] [Fintype ιθ] {P : MPLPProblem ιx ιθ m s r}
    {θ : ιθ → ℝ} {x : ιx → ℝ} (hopt : P.IsPrimalOptimal θ x) :
    P.optVal θ = P.obj θ x := by
  rw [optVal_def]
  refine le_antisymm ?_ (le_csInf ⟨P.obj θ x, x, hopt.left, rfl⟩ ?_)
  · have hBdd : BddBelow ((P.obj θ ·) '' {x' | P.IsPrimalFeasible θ x'}) :=
      ⟨P.obj θ x, by rintro _ ⟨x', hx', rfl⟩; exact hopt.right x' hx'⟩
    exact csInf_le hBdd ⟨x, hopt.left, rfl⟩
  · rintro _ ⟨x', hx', rfl⟩
    exact hopt.right x' hx'

/-- Embed `MPLPProblem` into `GeneralMPProblem` with inequality family `m ⊕ s ⊕ s`. -/
@[expose] def toGeneralMPProblem [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) :
    GeneralMPProblem ιx ιθ (m ⊕ s ⊕ s) where
  f x θ := P.obj θ x
  g
    | .inl i => fun x θ ↦ (P.A *ᵥ x) i - (P.b i + (P.F *ᵥ θ) i)
    | .inr (.inl j) => fun x θ ↦ (P.Aeq *ᵥ x) j - (P.beq j + (P.Feq *ᵥ θ) j)
    | .inr (.inr j) => fun x θ ↦ (P.beq j + (P.Feq *ᵥ θ) j) - (P.Aeq *ᵥ x) j
  Theta := P.paramSet

theorem toGeneralMPProblem_isFeasible_iff [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (x : ιx → ℝ) :
    P.toGeneralMPProblem.IsFeasible θ x ↔ P.IsPrimalFeasible θ x := by
  simp only [GeneralMPProblem.isFeasible_iff, isPrimalFeasible_iff, isConstraintsFeasible_iff,
    Sum.forall, toGeneralMPProblem, sub_nonpos]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hle, hge⟩ j
    exact le_antisymm (hle j) (hge j)
  · intro heq
    exact ⟨fun j ↦ (heq j).le, fun j ↦ (heq j).ge⟩

theorem toGeneralMPProblem_optVal_eq [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) :
    P.toGeneralMPProblem.optVal θ = P.optVal θ := by
  rw [GeneralMPProblem.optVal_def, optVal_def]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, toGeneralMPProblem_isFeasible_iff]
  rfl

/-! ### 3. KKT Conditions, Dual Bridge, and `NonlinearProgram` Equivalence -/

/-- Dual feasibility for `MPLPProblem` at `θ`: `0 ≤ μIneq` and Lagrangian stationarity
`c + H θ + Aᵀ μIneq + A_eqᵀ μEq = 0`. -/
@[expose] def IsDualFeasible [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ) : Prop :=
  (∀ i : m, 0 ≤ μIneq i) ∧ P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq = 0

lemma isDualFeasible_def [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ) :
    P.IsDualFeasible θ μIneq μEq =
      ((∀ i : m, 0 ≤ μIneq i) ∧ P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq = 0) := rfl

@[simp, grind =]
theorem isDualFeasible_iff [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} {μIneq : m → ℝ} {μEq : s → ℝ} :
    P.IsDualFeasible θ μIneq μEq ↔
      (∀ i : m, 0 ≤ μIneq i) ∧ P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq = 0 := Iff.rfl

/-- Dual objective value `-(μIneq ⬝ᵥ (b + F θ) + μEq ⬝ᵥ (b_eq + F_eq θ))` at `θ`. -/
@[expose] def dualObj [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ) : ℝ :=
  -(μIneq ⬝ᵥ (P.b + P.F *ᵥ θ) + μEq ⬝ᵥ (P.beq + P.Feq *ᵥ θ))

lemma dualObj_def [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ) :
    P.dualObj θ μIneq μEq =
      -(μIneq ⬝ᵥ (P.b + P.F *ᵥ θ) + μEq ⬝ᵥ (P.beq + P.Feq *ᵥ θ)) := rfl

@[simp, grind =]
theorem dualObj_apply [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ) :
    P.dualObj θ μIneq μEq =
      -(μIneq ⬝ᵥ (P.b + P.F *ᵥ θ) + μEq ⬝ᵥ (P.beq + P.Feq *ᵥ θ)) := rfl

private lemma dotProduct_transpose_mulVec_lp {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Exact primal-dual gap identity for `MPLPProblem`. -/
theorem primalObj_sub_dualObj_eq [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (x : ιx → ℝ) (μIneq : m → ℝ) (μEq : s → ℝ)
    (hstat : P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq = 0) :
    P.obj θ x - P.dualObj θ μIneq μEq =
      μIneq ⬝ᵥ (P.b + P.F *ᵥ θ - P.A *ᵥ x) + μEq ⬝ᵥ (P.beq + P.Feq *ᵥ θ - P.Aeq *ᵥ x) := by
  have hdot : (P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq) ⬝ᵥ x = 0 := by
    rw [hstat, zero_dotProduct]
  rw [add_dotProduct, add_dotProduct, dotProduct_transpose_mulVec_lp,
    dotProduct_transpose_mulVec_lp, ← obj_eq_dotProduct] at hdot
  rw [dualObj_apply, dotProduct_sub, dotProduct_sub]
  linarith

/-- Weak LP duality for `MPLPProblem`. -/
theorem weak_duality [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} {x : ιx → ℝ} {μIneq : m → ℝ} {μEq : s → ℝ}
    (hp : P.IsConstraintsFeasible θ x) (hd : P.IsDualFeasible θ μIneq μEq) :
    P.dualObj θ μIneq μEq ≤ P.obj θ x := by
  have hgap := P.primalObj_sub_dualObj_eq θ x μIneq μEq hd.right
  have hEq : P.beq + P.Feq *ᵥ θ - P.Aeq *ᵥ x = 0 := by
    ext j
    simp [hp.right j]
  have hIneq : 0 ≤ μIneq ⬝ᵥ (P.b + P.F *ᵥ θ - P.A *ᵥ x) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd.left i) ?_
    simp [hp.left i]
  rw [hEq, dotProduct_zero, add_zero] at hgap
  linarith

/-- Karush–Kuhn–Tucker optimality conditions `(x, μIneq, μEq)` for `MPLPProblem` at `θ`. -/
@[expose] def IsKKTPoint [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (x : ιx → ℝ)
    (μIneq : m → ℝ) (μEq : s → ℝ) : Prop :=
  P.IsPrimalFeasible θ x ∧ P.IsDualFeasible θ μIneq μEq ∧
    ∀ i : m, μIneq i * ((P.b + P.F *ᵥ θ) i - (P.A *ᵥ x) i) = 0

lemma isKKTPoint_def [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (x : ιx → ℝ)
    (μIneq : m → ℝ) (μEq : s → ℝ) :
    P.IsKKTPoint θ x μIneq μEq =
      (P.IsPrimalFeasible θ x ∧ P.IsDualFeasible θ μIneq μEq ∧
        ∀ i : m, μIneq i * ((P.b + P.F *ᵥ θ) i - (P.A *ᵥ x) i) = 0) := rfl

@[simp, grind =]
theorem isKKTPoint_iff [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} {x : ιx → ℝ}
    {μIneq : m → ℝ} {μEq : s → ℝ} :
    P.IsKKTPoint θ x μIneq μEq ↔
      P.IsPrimalFeasible θ x ∧ P.IsDualFeasible θ μIneq μEq ∧
        ∀ i : m, μIneq i * ((P.b + P.F *ᵥ θ) i - (P.A *ᵥ x) i) = 0 := Iff.rfl

/-- Canonical `Optimization.NonlinearProgram` (`PaperLib.Optimization.NonlinearProgramming`)
representing `P` at fixed parameter `θ`. -/
@[expose] def toNonlinearProgram [Fintype ιx] [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r)
    (θ : ιθ → ℝ) : Optimization.NonlinearProgram (ιx → ℝ) s m where
  obj x := P.obj θ x
  eqCon j x := (P.Aeq *ᵥ x) j - (P.beq j + (P.Feq *ᵥ θ) j)
  ineqCon i x := (P.b i + (P.F *ᵥ θ) i) - (P.A *ᵥ x) i

theorem toNonlinearProgram_isFeasible_iff [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (θ : ιθ → ℝ) (x : ιx → ℝ) :
    (P.toNonlinearProgram θ).IsFeasible x ↔ P.IsConstraintsFeasible θ x := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, isConstraintsFeasible_iff,
    toNonlinearProgram, sub_eq_zero, sub_nonneg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩

private noncomputable def linearFunctional {ιx : Type*} [Fintype ιx] (v : ιx → ℝ) :
    StrongDual ℝ (ιx → ℝ) :=
  ∑ j : ιx, v j • ContinuousLinearMap.proj j

private lemma linearFunctional_apply {ιx : Type*} [Fintype ιx] (v x : ιx → ℝ) :
    linearFunctional v x = v ⬝ᵥ x := by
  simp [linearFunctional, dotProduct]

private lemma linearFunctional_injective {ιx : Type*} [Fintype ιx] :
    Function.Injective (linearFunctional (ιx := ιx)) := by
  classical
  intro u v h
  ext j
  have := congrArg (fun φ : StrongDual ℝ (ιx → ℝ) ↦ φ (Pi.single j 1)) h
  simpa [linearFunctional_apply, dotProduct_single] using this

private lemma linearFunctional_add {ιx : Type*} [Fintype ιx] (u v : ιx → ℝ) :
    linearFunctional (u + v) = linearFunctional u + linearFunctional v := by
  ext x
  simp [linearFunctional_apply, add_dotProduct]

private lemma linearFunctional_smul {ιx : Type*} [Fintype ιx] (a : ℝ) (v : ιx → ℝ) :
    linearFunctional (a • v) = a • linearFunctional v := by
  ext x
  simp [linearFunctional_apply, smul_dotProduct]

private lemma linearFunctional_zero {ιx : Type*} [Fintype ιx] :
    linearFunctional (0 : ιx → ℝ) = 0 := by
  ext x
  simp [linearFunctional_apply]

/-- Equivalence between `P.IsKKTPoint θ x μIneq μEq` (for `θ ∈ P.paramSet`) and
`Optimization.NonlinearProgram.IsKKTPoint (P.toNonlinearProgram θ) x (-μEq) μIneq`. -/
theorem isKKTPoint_iff_nonlinearProgram [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} (hθ : θ ∈ P.paramSet) (x : ιx → ℝ)
    (μIneq : m → ℝ) (μEq : s → ℝ) :
    P.IsKKTPoint θ x μIneq μEq ↔
      (P.toNonlinearProgram θ).IsKKTPoint x (-μEq) μIneq := by
  have hf : fderiv ℝ (P.toNonlinearProgram θ).obj x = linearFunctional (P.c + P.H *ᵥ θ) := by
    have hfun : (P.toNonlinearProgram θ).obj = ⇑(linearFunctional (P.c + P.H *ᵥ θ)) := by
      ext y
      rw [linearFunctional_apply, ← P.obj_eq_dotProduct]
      rfl
    rw [hfun]
    exact ContinuousLinearMap.fderiv _
  have hEqDeriv : ∀ j : s,
      fderiv ℝ ((P.toNonlinearProgram θ).eqCon j) x = linearFunctional (P.Aeq j) := by
    intro j
    have hfun : (P.toNonlinearProgram θ).eqCon j = fun y ↦
        (linearFunctional (P.Aeq j) : (ιx → ℝ) → ℝ) y + (-(P.beq j + (P.Feq *ᵥ θ) j)) := by
      ext y
      simp [toNonlinearProgram, linearFunctional_apply, mulVec, sub_eq_add_neg]
    rw [hfun, fderiv_add_const]
    exact ContinuousLinearMap.fderiv _
  have hIneqDeriv : ∀ i : m,
      fderiv ℝ ((P.toNonlinearProgram θ).ineqCon i) x = linearFunctional (-(P.A i)) := by
    intro i
    have hfun : (P.toNonlinearProgram θ).ineqCon i = fun y ↦
        (linearFunctional (-(P.A i)) : (ιx → ℝ) → ℝ) y + (P.b i + (P.F *ᵥ θ) i) := by
      ext y
      simp [toNonlinearProgram, linearFunctional_apply, mulVec, neg_dotProduct]
      ring
    rw [hfun, fderiv_add_const]
    exact ContinuousLinearMap.fderiv _
  have hStation :
      fderiv ℝ (P.toNonlinearProgram θ).obj x -
          (∑ j : s, (-μEq j) • fderiv ℝ ((P.toNonlinearProgram θ).eqCon j) x) -
          (∑ i : m, μIneq i • fderiv ℝ ((P.toNonlinearProgram θ).ineqCon i) x) =
        linearFunctional (P.c + P.H *ᵥ θ + P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq) := by
    rw [hf]
    have hsumEq : (∑ j : s, (-μEq j) • fderiv ℝ ((P.toNonlinearProgram θ).eqCon j) x) =
        linearFunctional (-(P.Aeqᵀ *ᵥ μEq)) := by
      ext y
      simp only [hEqDeriv, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, linearFunctional_apply,
        neg_dotProduct]
      have hT : (P.Aeqᵀ *ᵥ μEq) ⬝ᵥ y = ∑ j : s, μEq j * (P.Aeq j ⬝ᵥ y) := by
        rw [dotProduct_transpose_mulVec_lp, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [mulVec, mul_comm]
      rw [hT, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsumIneq : (∑ i : m, μIneq i • fderiv ℝ ((P.toNonlinearProgram θ).ineqCon i) x) =
        linearFunctional (-(P.Aᵀ *ᵥ μIneq)) := by
      ext y
      simp only [hIneqDeriv, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, linearFunctional_apply,
        neg_dotProduct]
      have hT : (P.Aᵀ *ᵥ μIneq) ⬝ᵥ y = ∑ i : m, μIneq i * (P.A i ⬝ᵥ y) := by
        rw [dotProduct_transpose_mulVec_lp, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [mulVec, mul_comm]
      rw [hT, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsumEq, hsumIneq]
    ext y
    simp [linearFunctional_apply, add_dotProduct]
    ring
  rw [isKKTPoint_iff, Optimization.NonlinearProgram.isKKTPoint_iff, isPrimalFeasible_iff,
    isDualFeasible_iff, P.toNonlinearProgram_isFeasible_iff]
  simp only [Pi.neg_apply]
  rw [hStation, ← linearFunctional_zero (ιx := ιx), linearFunctional_injective.eq_iff]
  simp only [hθ, true_and, toNonlinearProgram, Pi.add_apply]
  tauto

/-- **KKT sufficiency for `MPLPProblem`**: any KKT point `(x, μIneq, μEq)` at `θ` is primal
optimal and achieves zero duality gap. -/
theorem isPrimalOptimal_of_isKKTPoint [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} {x : ιx → ℝ}
    {μIneq : m → ℝ} {μEq : s → ℝ}
    (hkkt : P.IsKKTPoint θ x μIneq μEq) :
    P.IsPrimalOptimal θ x ∧ P.obj θ x = P.dualObj θ μIneq μEq := by
  rcases hkkt with ⟨hp, hd, hcs⟩
  have hgap := P.primalObj_sub_dualObj_eq θ x μIneq μEq hd.right
  have hIneqZero : μIneq ⬝ᵥ (P.b + P.F *ᵥ θ - P.A *ᵥ x) = 0 := by
    rw [dotProduct]
    exact Finset.sum_eq_zero fun i _ ↦ hcs i
  have hEqZero : P.beq + P.Feq *ᵥ θ - P.Aeq *ᵥ x = 0 := by
    ext j
    simp [hp.right.right j]
  rw [hIneqZero, hEqZero, dotProduct_zero, add_zero, sub_eq_zero] at hgap
  refine ⟨⟨hp, fun x' hx' ↦ ?_⟩, hgap⟩
  rw [hgap]
  exact P.weak_duality hx'.right hd

/-- **KKT necessity for `MPLPProblem`**: over `ℝ`, every primal optimal point `x` at `θ` admits
KKT multipliers `(μIneq, μEq)` via `LinearProgramming.UnrestrictedDual`. -/
theorem exists_isKKTPoint_of_isPrimalOptimal [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    {P : MPLPProblem ιx ιθ m s r} {θ : ιθ → ℝ} {x : ιx → ℝ}
    (hopt : P.IsPrimalOptimal θ x) :
    ∃ μIneq : m → ℝ, ∃ μEq : s → ℝ, P.IsKKTPoint θ x μIneq μEq := by
  let M : Matrix (m ⊕ s ⊕ s) ιx ℝ :=
    Matrix.fromRows (-P.A) (Matrix.fromRows P.Aeq (-P.Aeq))
  let rhs : m ⊕ s ⊕ s → ℝ :=
    Sum.elim (-(P.b + P.F *ᵥ θ)) (Sum.elim (P.beq + P.Feq *ᵥ θ) (-(P.beq + P.Feq *ᵥ θ)))
  have hM : ∀ y : ιx → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible M rhs y ↔
      P.IsConstraintsFeasible θ y := by
    intro y
    rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isConstraintsFeasible_iff]
    simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
    constructor
    · rintro ⟨hA, hE1, hE2⟩
      exact ⟨hA, fun j ↦ le_antisymm (hE2 j) (hE1 j)⟩
    · rintro ⟨hA, hE⟩
      exact ⟨hA, fun j ↦ (hE j).ge, fun j ↦ (hE j).le⟩
  have hUnrOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal M rhs (P.c + P.H *ᵥ θ) x := by
    refine ⟨(hM x).mpr hopt.left.right, fun x' hx' ↦ ?_⟩
    rw [← P.obj_eq_dotProduct, ← P.obj_eq_dotProduct]
    exact hopt.right x' ⟨hopt.left.left, (hM x').mp hx'⟩
  obtain ⟨y, hyDual, hGapEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      hUnrOpt
  let μIneq : m → ℝ := fun i ↦ y (.inl i)
  let μEq : s → ℝ := fun j ↦ y (.inr (.inr j)) - y (.inr (.inl j))
  have hyDecomp : y = Sum.elim μIneq (Sum.elim (fun j ↦ y (.inr (.inl j)))
      (fun j ↦ y (.inr (.inr j)))) := by
    ext (i | j | j) <;> rfl
  have hyDual' := hyDual
  rw [hyDecomp, LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff] at hyDual
  rcases hyDual with ⟨hMatEq, hμIneq_nn, hyRest⟩
  rw [Sum.forall] at hyRest
  rw [LinearProgramming.fromRows_transpose_mulVec] at hMatEq
  have hDual : P.IsDualFeasible θ μIneq μEq := by
    refine ⟨hμIneq_nn, ?_⟩
    ext k
    have hk := congrFun hMatEq k
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply] at hk ⊢
    have hEqMul : (P.Aeqᵀ *ᵥ μEq) k =
        (P.Aeqᵀ *ᵥ fun j ↦ y (.inr (.inr j))) k - (P.Aeqᵀ *ᵥ fun j ↦ y (.inr (.inl j))) k := by
      have hsplit : μEq = (fun j ↦ y (.inr (.inr j))) - (fun j ↦ y (.inr (.inl j))) := rfl
      rw [hsplit, Matrix.mulVec_sub, Pi.sub_apply]
    rw [hEqMul]
    linarith
  have hCs : ∀ i : m, μIneq i * ((P.b + P.F *ᵥ θ) i - (P.A *ᵥ x) i) = 0 := by
    have hcsAll := (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
      ((hM x).mpr hopt.left.right) hyDual').mp hGapEq.symm
    intro i
    have hi := hcsAll (.inl i)
    simp only [M, rhs, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Sum.elim_inl,
      Pi.neg_apply] at hi
    linarith
  exact ⟨μIneq, μEq, hopt.left, hDual, hCs⟩

end MPLPProblem

end MPLP

/-! ### 4. Explicit Critical-Region Solution Map (Eq. (7)) -/

section CriticalRegionPartition

/-- Explicit critical-region affine solution piece (Eq. (7)): polyhedral critical region
`CR^v = {θ | E^v θ ≤ f^v}` and affine primal decision map `x*(θ) = A^v θ + b^v`. -/
structure CriticalRegionPiece (ιx ιθ mCR : Type*) where
  /-- Critical region inequality matrix `E^v`. -/
  E : Matrix mCR ιθ ℝ
  /-- Critical region right-hand side `f^v`. -/
  f : mCR → ℝ
  /-- Affine primal sensitivity matrix `A^v`. -/
  A : Matrix ιx ιθ ℝ
  /-- Affine primal intercept `b^v`. -/
  b : ιx → ℝ

namespace CriticalRegionPiece

variable {ιx ιθ mCR : Type*}

/-- Polyhedral critical region `CR^v = {θ | E^v θ ≤ f^v}`. -/
@[expose] def region [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) : Set (ιθ → ℝ) :=
  {θ | ∀ i : mCR, (piece.E *ᵥ θ) i ≤ piece.f i}

lemma region_def [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) :
    piece.region = {θ | ∀ i : mCR, (piece.E *ᵥ θ) i ≤ piece.f i} := rfl

@[simp, grind =]
theorem mem_region_iff [Fintype ιθ] {piece : CriticalRegionPiece ιx ιθ mCR} {θ : ιθ → ℝ} :
    θ ∈ piece.region ↔ ∀ i : mCR, (piece.E *ᵥ θ) i ≤ piece.f i := Iff.rfl

private noncomputable def regionInequality {ιθ mCR : Type*} [Fintype ιθ]
    (E : Matrix mCR ιθ ℝ) (f : mCR → ℝ) (i : mCR) : (ιθ → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ j : ιθ, E i j • ContinuousLinearMap.proj j).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (ιθ → ℝ) (f i)

private lemma regionInequality_apply {ιθ mCR : Type*} [Fintype ιθ]
    (E : Matrix mCR ιθ ℝ) (f : mCR → ℝ) (i : mCR) (θ : ιθ → ℝ) :
    regionInequality E f i θ = (E *ᵥ θ) i - f i := by
  simp [regionInequality, mulVec, dotProduct]

/-- Every critical region `piece.region` is a `TauCeti.IsConvexPolyhedron` whenever `mCR` is
finite. -/
theorem isConvexPolyhedron_region [Fintype ιθ] [Finite mCR]
    (piece : CriticalRegionPiece ιx ιθ mCR) :
    TauCeti.IsConvexPolyhedron piece.region := by
  have hEq : piece.region = {θ : ιθ → ℝ | ∀ i : mCR, regionInequality piece.E piece.f i θ ≤ 0} := by
    ext θ
    simp only [mem_region_iff, Set.mem_ofPred_eq, regionInequality_apply, sub_nonpos]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (regionInequality piece.E piece.f)

/-- Affine primal decision map `x*(θ) = A^v θ + b^v`. -/
@[expose] def eval [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) (θ : ιθ → ℝ) : ιx → ℝ :=
  piece.A *ᵥ θ + piece.b

lemma eval_def [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) (θ : ιθ → ℝ) :
    piece.eval θ = piece.A *ᵥ θ + piece.b := rfl

@[simp, grind =]
theorem eval_apply [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) (θ : ιθ → ℝ) :
    piece.eval θ = piece.A *ᵥ θ + piece.b := rfl

/-- Bundled continuous affine map realizing `piece.eval`. -/
@[expose] noncomputable def affineMap [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) :
    (ιθ → ℝ) →ᴬ[ℝ] (ιx → ℝ) :=
  (ContinuousLinearMap.pi fun i ↦
    ∑ j : ιθ, piece.A i j • ContinuousLinearMap.proj j).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ιθ → ℝ) piece.b

@[simp, grind =]
theorem affineMap_apply [Fintype ιθ] (piece : CriticalRegionPiece ιx ιθ mCR) (θ : ιθ → ℝ) :
    piece.affineMap θ = piece.eval θ := by
  ext i
  simp [affineMap, eval_apply, mulVec, dotProduct]

end CriticalRegionPiece

/-- Explicit critical-region partition (Eq. (7)) of `P.paramSet`: `pieces v` cover
`P.paramSet`, and on each `P.paramSet ∩ (pieces v).region`, `pol θ` agrees with
`(pieces v).eval θ` and solves `P` optimally. -/
@[expose] def IsCriticalRegionPartition {ιx ιθ m s r V mCR : Type*} [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (pieces : V → CriticalRegionPiece ιx ιθ mCR)
    (pol : (ιθ → ℝ) → (ιx → ℝ)) : Prop :=
  P.paramSet ⊆ (⋃ v : V, (pieces v).region) ∧
    ∀ v : V, ∀ θ ∈ P.paramSet ∩ (pieces v).region,
      pol θ = (pieces v).eval θ ∧ P.IsPrimalOptimal θ ((pieces v).eval θ)

lemma isCriticalRegionPartition_def {ιx ιθ m s r V mCR : Type*} [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (pieces : V → CriticalRegionPiece ιx ιθ mCR)
    (pol : (ιθ → ℝ) → (ιx → ℝ)) :
    IsCriticalRegionPartition P pieces pol =
      (P.paramSet ⊆ (⋃ v : V, (pieces v).region) ∧
        ∀ v : V, ∀ θ ∈ P.paramSet ∩ (pieces v).region,
          pol θ = (pieces v).eval θ ∧ P.IsPrimalOptimal θ ((pieces v).eval θ)) := rfl

/-- Any policy realizing a finite critical-region partition is `TauCeti.IsPiecewiseAffineOn`
on `P.paramSet`. -/
theorem isPiecewiseAffineOn_of_criticalPartition {ιx ιθ m s r V mCR : Type*}
    [Fintype ιx] [Fintype ιθ] [Finite V] [Finite mCR]
    {P : MPLPProblem ιx ιθ m s r} {pieces : V → CriticalRegionPiece ιx ιθ mCR}
    {pol : (ιθ → ℝ) → (ιx → ℝ)} (hpart : IsCriticalRegionPartition P pieces pol) :
    TauCeti.IsPiecewiseAffineOn pol P.paramSet := by
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (A := fun v ↦ (pieces v).affineMap)
    (fun v ↦ (pieces v).isConvexPolyhedron_region) hpart.left fun v θ hθ ↦ ?_
  rw [CriticalRegionPiece.affineMap_apply]
  exact (hpart.right v θ hθ).left

/-- On any critical region `v`, `P.optVal θ = (P.c + P.H θ) ⬝ᵥ (A^v θ + b^v)`. -/
theorem optVal_eq_eval_on_criticalRegion {ιx ιθ m s r V mCR : Type*}
    [Fintype ιx] [Fintype ιθ]
    {P : MPLPProblem ιx ιθ m s r} {pieces : V → CriticalRegionPiece ιx ιθ mCR}
    {pol : (ιθ → ℝ) → (ιx → ℝ)} (hpart : IsCriticalRegionPartition P pieces pol)
    {v : V} {θ : ιθ → ℝ} (hθ : θ ∈ P.paramSet ∩ (pieces v).region) :
    P.optVal θ = (P.c + P.H *ᵥ θ) ⬝ᵥ ((pieces v).A *ᵥ θ + (pieces v).b) := by
  rw [(hpart.right v θ hθ).right.optVal_eq, P.obj_eq_dotProduct, CriticalRegionPiece.eval_apply]

end CriticalRegionPartition

attribute [nolint defsWithUnderscore]
  GeneralMPProblem.f GeneralMPProblem.g GeneralMPProblem.Theta GeneralMPProblem.IsFeasible
  GeneralMPProblem.optVal MPLPProblem.c MPLPProblem.H MPLPProblem.A MPLPProblem.b MPLPProblem.F
  MPLPProblem.Aeq MPLPProblem.beq MPLPProblem.Feq MPLPProblem.Aθ MPLPProblem.bθ
  MPLPProblem.paramSet MPLPProblem.IsConstraintsFeasible MPLPProblem.IsPrimalFeasible
  MPLPProblem.obj MPLPProblem.IsPrimalOptimal MPLPProblem.optVal MPLPProblem.toGeneralMPProblem
  MPLPProblem.IsDualFeasible MPLPProblem.dualObj MPLPProblem.IsKKTPoint
  MPLPProblem.toNonlinearProgram CriticalRegionPiece.E CriticalRegionPiece.f CriticalRegionPiece.A
  CriticalRegionPiece.b CriticalRegionPiece.region CriticalRegionPiece.eval
  CriticalRegionPiece.affineMap IsCriticalRegionPartition

end Papers.arxiv_2508_01100
