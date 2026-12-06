module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.HurwitzDeterminant
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Feasible–Stable Lotka–Volterra Ecologies and Semialgebraic Strata

This module formalizes Sections 1 and 2 of `arXiv:2509.00165` (`main_update.tex`: Equations
(1)–(8), Theorem 2.1 `thm:Routh`, Definitions 2.2–2.3 `def:FSstratum`/`def:stratification`,
Problem 2.4 `prob:feasible_ecology`, Example 1.1 `ex:n2`, and Example 2.5 `ex:n_3`) together with
the diagonal rescaling and species permutation symmetries from Section 6.

## Main declarations

- `lvVectorField`, `steadyState`, `IsFeasible`, `jacobian`, `hasFDerivAt_lvVectorField`:
  the generalized Lotka–Volterra vector field `diag(x)(a - B x)`, unique interior steady state
  `x_* = B⁻¹ a`, feasibility, and exact Jacobian `J_{a,B}(x_*) = -diag(x_*) B` (Equations (1)–(4)).
- `adjSteadyState`, `adjJacobian`, `feasibleStable_iff_adj`:
  adjugate normalization `x̃_* = adj(B) a` and `J̃_{a,B} = -diag(x̃_*) B` (Equation (5)), showing
  equivalence between the rational and polynomial formulations of feasibility and Hurwitz stability.
- `routhHurwitz_criterion`:
  Theorem 2.1 (`thm:Routh`, Equations (6)–(7), Routh–Hurwitz criterion) for arbitrary dimension `n`.
- `EcologySignPattern`, `HasSignPattern`, `feasibleStableStratum`, `coexistenceLocus`,
  `IsImpossibleEcology`:
  Definitions 2.2–2.3 (Equation (8)) and Problem 2.4, with proofs that every stratum `S_n(σ)` is an
  open basic semialgebraic set (`isOpen_feasibleStableStratum`,
  `isSemialgebraic_feasibleStableStratum`) and that `{S_n(σ)}_σ` forms a pairwise disjoint locally
  closed partition of the coexistence locus.
- `mem_feasibleStableStratum_mul_diagonal_iff`, `exists_diag_one_of_mem_feasibleStableStratum`,
  `mem_feasibleStableStratum_perm_iff`:
  diagonal column rescaling invariance (Section 6) and species permutation symmetry.
- `feasibleStable_fin_two_iff`, `obligateMutualism2_impossible`, `obligateMutualism3_impossible`:
  the `n = 2` feasibility–stability characterization (Example 1.1, with repaired trace sign) and
  the impossibility of obligate mutualism for `n = 2` and `n = 3` (Example 2.5).
-/

public section

namespace Papers.arxiv_2509_00165

open Matrix Polynomial

/-! ### 1. Generalized Lotka–Volterra System, Steady States, and Jacobians -/

section LotkaVolterra

variable {n : ℕ}

/-- The generalized Lotka–Volterra vector field `x ↦ diag(x) (a - B x)`, in components
`i ↦ x_i (a_i - ∑_j b_{ij} x_j)`. -/
def lvVectorField (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i * (a i - B.mulVec x i)

/-- Matrix form of the Lotka–Volterra vector field: `diag(x) (a - B x)`. -/
theorem lvVectorField_eq_diagonal_mulVec (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    lvVectorField a B x = (Matrix.diagonal x).mulVec (a - B.mulVec x) := by
  ext i
  simp [lvVectorField, Matrix.mulVec_diagonal]

/-- The interior steady state `x_* = B⁻¹ a` of the Lotka–Volterra system. -/
noncomputable def steadyState (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  B⁻¹.mulVec a

/-- Feasibility (strict positivity of all species abundances): `x_i > 0` for all `i`. -/
@[expose] def IsFeasible (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < x i

/-- When `B` is nonsingular, `x_* = B⁻¹ a` is an equilibrium of the Lotka–Volterra system. -/
theorem lvVectorField_steadyState (a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    lvVectorField a B (steadyState a B) = 0 := by
  ext i
  have hBx : B.mulVec (steadyState a B) = a := by
    rw [steadyState, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  simp [lvVectorField, hBx]

/-- When `B` is nonsingular, `x_* = B⁻¹ a` is the unique feasible steady state of coexistence. -/
theorem eq_steadyState_of_lvVectorField_eq_zero_of_isFeasible {a : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) {x : Fin n → ℝ}
    (hx : IsFeasible x) (h0 : lvVectorField a B x = 0) :
    x = steadyState a B := by
  have hBx : B.mulVec x = a := by
    ext i
    have hi := congrFun h0 i
    simp only [lvVectorField, Pi.zero_apply, mul_eq_zero] at hi
    rcases hi with hxi | hsub
    · exact absurd hxi (hx i).ne'
    · exact (sub_eq_zero.mp hsub).symm
  rw [steadyState, ← hBx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]

/-- The Lotka–Volterra Jacobian matrix `J(x) = -diag(x) B` at an interior equilibrium `x`. -/
def jacobian (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Matrix.diagonal x * B)

@[simp]
theorem jacobian_apply (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    jacobian B x i j = -(x i * B i j) := by
  simp [jacobian]

/-- At any equilibrium `x` satisfying `B x = a`, the Fréchet derivative of the Lotka–Volterra
vector field `lvVectorField a B` is the linear map given by `jacobian B x`. -/
theorem hasFDerivAt_lvVectorField (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : B.mulVec x = a) :
    HasFDerivAt (lvVectorField a B) (Matrix.toLin' (jacobian B x)).toContinuousLinearMap x := by
  have hcomp : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ lvVectorField a B y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (Matrix.toLin' (jacobian B x)).toContinuousLinearMap) x := by
    intro i
    have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ y i) (ContinuousLinearMap.proj i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    have hB : HasFDerivAt (fun y : Fin n → ℝ ↦ B.mulVec y i)
        ((ContinuousLinearMap.proj i).comp (Matrix.toLin' B).toContinuousLinearMap) x :=
      ((ContinuousLinearMap.proj i).comp (Matrix.toLin' B).toContinuousLinearMap).hasFDerivAt
    have hlin := (hasFDerivAt_const (a i) x).sub hB
    have hmul := hproj.mul hlin
    have hzero : a i - B.mulVec x i = 0 := by rw [hx, sub_self]
    convert hmul using 1
    · ext y; rfl
    · ext v
      change (jacobian B x *ᵥ v) i =
        x i * (0 - (B *ᵥ v) i) + (a i - (B *ᵥ x) i) * v i
      rw [hzero, zero_mul, add_zero, zero_sub, jacobian, Matrix.neg_mulVec, Pi.neg_apply,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      ring
  have hpi := hasFDerivAt_pi.mpr hcomp
  convert hpi using 1
  ext v i
  simp

/-- The adjugate-normalized steady state `x̃_* = adj(B) a`. -/
def adjSteadyState (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  B.adjugate.mulVec a

theorem adjSteadyState_def (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    adjSteadyState a B = B.adjugate.mulVec a := by rfl

/-- The adjugate-normalized Jacobian `J̃_{a,B} = -diag(adj(B) a) B`. -/
def adjJacobian (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  jacobian B (adjSteadyState a B)

/-- Relation `x̃_* = det(B) • x_*` for nonsingular `B`. -/
theorem adjSteadyState_eq_det_smul_steadyState (a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    adjSteadyState a B = B.det • steadyState a B := by
  have hinv : B.det • B⁻¹ = B.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hB, one_smul]
  rw [adjSteadyState, steadyState, ← hinv, Matrix.smul_mulVec]

/-- Relation `J̃_{a,B} = det(B) • J_{a,B}(x_*)` for nonsingular `B`. -/
theorem adjJacobian_eq_det_smul_jacobian (a : Fin n → ℝ) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    adjJacobian a B = B.det • jacobian B (steadyState a B) := by
  ext i j
  simp [adjJacobian, jacobian, adjSteadyState_eq_det_smul_steadyState a hB]

/-- Necessary positivity of `det(B)`: for any strictly positive vector `x`, if `-diag(x) B` is
Hurwitz stable then `det(B) > 0`. -/
theorem det_pos_of_jacobian_isHurwitzStable {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : IsFeasible x) (hS : (jacobian B x).IsHurwitzStable) :
    0 < B.det := by
  have hdet := hS.neg_one_pow_mul_det_pos
  rw [Fintype.card_fin, jacobian, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_diagonal] at hdet
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ((∏ i : Fin n, x i) * B.det)) =
      (∏ i : Fin n, x i) * B.det := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hsign] at hdet
  have hprod : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ ↦ hx i
  exact pos_of_mul_pos_right hdet hprod.le

/-- Equivalence between rational feasibility–stability `(det B ≠ 0, x_* > 0, J(x_*) Hurwitz)`
and polynomial adjugate feasibility–stability `(x̃_* > 0, J̃ Hurwitz)`. -/
theorem feasibleStable_iff_adj (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (IsUnit B.det ∧ IsFeasible (steadyState a B) ∧ (jacobian B (steadyState a B)).IsHurwitzStable) ↔
      (IsFeasible (adjSteadyState a B) ∧ (adjJacobian a B).IsHurwitzStable) := by
  constructor
  · rintro ⟨hB, hx, hS⟩
    have hdet : 0 < B.det := det_pos_of_jacobian_isHurwitzStable hx hS
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [adjSteadyState_eq_det_smul_steadyState a hB, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hdet (hx i)
    · rw [adjJacobian_eq_det_smul_jacobian a hB]
      exact (Matrix.isHurwitzStable_smul_iff hdet _).mpr hS
  · rintro ⟨hx, hS⟩
    have hdet : 0 < B.det := det_pos_of_jacobian_isHurwitzStable hx hS
    have hB : IsUnit B.det := hdet.ne'.isUnit
    refine ⟨hB, fun i ↦ ?_, ?_⟩
    · have hi := hx i
      rw [adjSteadyState_eq_det_smul_steadyState a hB, Pi.smul_apply, smul_eq_mul] at hi
      exact pos_of_mul_pos_right hi hdet.le
    · rw [adjJacobian_eq_det_smul_jacobian a hB] at hS
      exact (Matrix.isHurwitzStable_smul_iff hdet _).mp hS

end LotkaVolterra

/-! ### 2. Routh–Hurwitz Criterion -/

section RouthHurwitz

/-- Routh–Hurwitz criterion: an `n × n` real matrix `M` has all eigenvalues in the open left
half-plane (`M.IsHurwitzStable`) if and only if all `n` Hurwitz determinants of its characteristic
polynomial are strictly positive. -/
theorem routhHurwitz_criterion {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsHurwitzStable ↔ ∀ k : Fin n, 0 < M.charpoly.hurwitzDet n (k.val + 1) := by
  rw [Matrix.isHurwitzStable_iff_forall_hurwitzDet_pos, Fintype.card_fin]
  constructor
  · intro h k
    exact h (k.val + 1) (Nat.succ_pos _) k.isLt
  · intro h k hk1 hkn
    have hlt : k - 1 < n := by omega
    simpa [Nat.sub_add_cancel hk1] using h ⟨k - 1, hlt⟩

/-- Every coefficient of the characteristic polynomial of a Hurwitz-stable `n × n` real matrix is
strictly positive. -/
theorem charpoly_coeff_pos_of_isHurwitzStable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHurwitzStable) {i : ℕ} (hi : i ≤ n) :
    0 < M.charpoly.coeff i :=
  hM.charpoly_coeff_pos (by simpa using hi)

end RouthHurwitz

/-! ### 3. Sign Patterns, Feasible–Stable Strata, and Semialgebraicity -/

section Strata

/-- Ordered strict sign pattern `σ = (σ_a, σ_B) ∈ {±}^n × {±}^{n×n}` for the Lotka–Volterra
parameters `(a, B)`, represented canonically via units `ℤˣ = {±1}`. -/
@[ext]
structure EcologySignPattern (n : ℕ) where
  /-- Signs of the intrinsic growth rates `a_i`. -/
  a : Fin n → ℤˣ
  /-- Signs of the interaction matrix entries `b_{ij}`. -/
  B : Matrix (Fin n) (Fin n) ℤˣ

/-- Exposed decidable equality helper for `EcologySignPattern n`. -/
@[expose] def decEqEcologySignPattern {n : ℕ} (σ₁ σ₂ : EcologySignPattern n) :
    Decidable (σ₁ = σ₂) :=
  if ha : σ₁.a = σ₂.a then
    if hB : σ₁.B = σ₂.B then
      isTrue (by cases σ₁; cases σ₂; cases ha; cases hB; rfl)
    else isFalse (by intro h; cases h; exact hB rfl)
  else isFalse (by intro h; cases h; exact ha rfl)

instance instDecidableEqEcologySignPattern (n : ℕ) : DecidableEq (EcologySignPattern n) :=
  decEqEcologySignPattern

/-- Finite enumeration instance for `EcologySignPattern n` (cardinality `2^(n + n^2)`). -/
instance instFintypeEcologySignPattern (n : ℕ) : Fintype (EcologySignPattern n) :=
  Fintype.ofEquiv ((Fin n → ℤˣ) × Matrix (Fin n) (Fin n) ℤˣ)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun σ ↦ (σ.a, σ.B)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Coercion of a strict sign `s : ℤˣ` to `SignType` (`1 ↦ pos`, `-1 ↦ neg`). -/
@[expose] def unitToSignType (s : ℤˣ) : SignType :=
  SignType.sign (s : ℤ)

@[simp]
theorem unitToSignType_one : unitToSignType 1 = SignType.pos := rfl

@[simp]
theorem unitToSignType_neg_one : unitToSignType (-1) = SignType.neg := rfl

theorem unitToSignType_mul (s t : ℤˣ) :
    unitToSignType (s * t) = unitToSignType s * unitToSignType t := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> rfl

theorem sign_eq_unitToSignType_iff (s : ℤˣ) (r : ℝ) :
    SignType.sign r = unitToSignType s ↔ 0 < ((s : ℤ) : ℝ) * r := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [sign_eq_one_iff]
  · simp [sign_eq_neg_one_iff]

/-- Predicate asserting that parameters `(a, B)` realize the strict sign pattern `σ`. -/
@[expose] def HasSignPattern {n : ℕ} (σ : EcologySignPattern n) (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, SignType.sign (a i) = unitToSignType (σ.a i)) ∧
    (∀ i j : Fin n, SignType.sign (B i j) = unitToSignType (σ.B i j))

/-- Polynomial positivity characterization of `HasSignPattern`. -/
theorem hasSignPattern_iff_mul_pos {n : ℕ} (σ : EcologySignPattern n) (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    HasSignPattern σ a B ↔
      (∀ i : Fin n, 0 < ((σ.a i : ℤ) : ℝ) * a i) ∧
        (∀ i j : Fin n, 0 < ((σ.B i j : ℤ) : ℝ) * B i j) := by
  simp only [HasSignPattern, sign_eq_unitToSignType_iff]

/-- The feasible–stable stratum `S_n(σ)` is the set of parameters `(a, B) ∈ ℝ^n × ℝ^{n×n}` having
sign pattern `σ`, positive adjugate steady state `adj(B) a > 0`, and all `n` Hurwitz determinants
of `J̃_{a,B}` strictly positive. -/
def feasibleStableStratum {n : ℕ} (σ : EcologySignPattern n) :
    Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | HasSignPattern σ p.1 p.2 ∧
       IsFeasible (adjSteadyState p.1 p.2) ∧
       ∀ k : Fin n, 0 < (adjJacobian p.1 p.2).charpoly.hurwitzDet n (k.val + 1)}

/-- Membership in `feasibleStableStratum σ` via Hurwitz stability of `J̃_{a,B}`. -/
theorem mem_feasibleStableStratum_iff_hurwitzStable {n : ℕ} (σ : EcologySignPattern n)
    (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (a, B) ∈ feasibleStableStratum σ ↔
      HasSignPattern σ a B ∧ IsFeasible (adjSteadyState a B) ∧
        (adjJacobian a B).IsHurwitzStable := by
  simp only [feasibleStableStratum, Set.mem_ofPred_eq, routhHurwitz_criterion]

/-- Membership in `feasibleStableStratum σ` via the rational steady state `x_* = B⁻¹ a` and
Jacobian `J_{a,B}(x_*)`. -/
theorem mem_feasibleStableStratum_iff_steadyState {n : ℕ} (σ : EcologySignPattern n)
    (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (a, B) ∈ feasibleStableStratum σ ↔
      HasSignPattern σ a B ∧ IsUnit B.det ∧ IsFeasible (steadyState a B) ∧
        (jacobian B (steadyState a B)).IsHurwitzStable := by
  rw [mem_feasibleStableStratum_iff_hurwitzStable, ← feasibleStable_iff_adj]

/-- Every point `(a, B) ∈ S_n(σ)` satisfies `det(B) > 0`. -/
theorem mem_feasibleStableStratum_det_pos {n : ℕ} {σ : EcologySignPattern n}
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ} (h : (a, B) ∈ feasibleStableStratum σ) :
    0 < B.det := by
  rw [mem_feasibleStableStratum_iff_hurwitzStable] at h
  exact det_pos_of_jacobian_isHurwitzStable h.2.1 h.2.2

/-- The coexistence locus in `ℝ^n × ℝ^{n×n}` is the union of all feasible–stable strata
`⋃_σ S_n(σ)`. -/
def coexistenceLocus (n : ℕ) : Set ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) :=
  ⋃ σ : EcologySignPattern n, feasibleStableStratum σ

/-- A sign pattern `σ` is an *impossible ecology* if its feasible–stable stratum `S_n(σ)` is
empty. -/
def IsImpossibleEcology {n : ℕ} (σ : EcologySignPattern n) : Prop :=
  feasibleStableStratum σ = ∅

theorem isImpossibleEcology_iff {n : ℕ} (σ : EcologySignPattern n) :
    IsImpossibleEcology σ ↔ feasibleStableStratum σ = ∅ := Iff.rfl

/-- Distinct sign patterns yield pairwise disjoint feasible–stable strata. -/
theorem pairwise_disjoint_feasibleStableStratum (n : ℕ) :
    Pairwise fun σ₁ σ₂ : EcologySignPattern n ↦
      Disjoint (feasibleStableStratum σ₁) (feasibleStableStratum σ₂) := by
  intro σ₁ σ₂ hne
  rw [Set.disjoint_left]
  intro ⟨a, B⟩ h1 h2
  apply hne
  ext i j
  · have ha1 := h1.1.1 i
    have ha2 := h2.1.1 i
    have heq : unitToSignType (σ₁.a i) = unitToSignType (σ₂.a i) := ha1.symm.trans ha2
    rcases Int.units_eq_one_or (σ₁.a i) with h1i | h1i <;>
      rcases Int.units_eq_one_or (σ₂.a i) with h2i | h2i <;> simp_all
  · have hB1 := h1.1.2 i j
    have hB2 := h2.1.2 i j
    have heq : unitToSignType (σ₁.B i j) = unitToSignType (σ₂.B i j) := hB1.symm.trans hB2
    rcases Int.units_eq_one_or (σ₁.B i j) with h1ij | h1ij <;>
      rcases Int.units_eq_one_or (σ₂.B i j) with h2ij | h2ij <;> simp_all

/-- Membership in `coexistenceLocus n`: nonvanishing entries of `(a, B)` together with feasibility
and Hurwitz stability. -/
theorem mem_coexistenceLocus_iff {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (a, B) ∈ coexistenceLocus n ↔
      (∀ i, a i ≠ 0) ∧ (∀ i j, B i j ≠ 0) ∧
        IsFeasible (adjSteadyState a B) ∧ (adjJacobian a B).IsHurwitzStable := by
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, hmem⟩
    rw [mem_feasibleStableStratum_iff_hurwitzStable] at hmem
    refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_, hmem.2.1, hmem.2.2⟩
    · have := hmem.1.1 i
      rw [hi, sign_zero] at this
      rcases Int.units_eq_one_or (σ.a i) with h | h <;> simp [h] at this
    · have := hmem.1.2 i j
      rw [hij, sign_zero] at this
      rcases Int.units_eq_one_or (σ.B i j) with h | h <;> simp [h] at this
  · rintro ⟨ha, hB, hfeas, hstab⟩
    let σ : EcologySignPattern n :=
      ⟨fun i ↦ if 0 < a i then 1 else -1, fun i j ↦ if 0 < B i j then 1 else -1⟩
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos]
    refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, hfeas, hstab⟩
    · dsimp [σ]
      split_ifs with h
      · simpa using h
      · have hlt : a i < 0 := lt_of_le_of_ne (le_of_not_gt h) (ha i)
        simp; linarith
    · dsimp [σ]
      split_ifs with h
      · simpa using h
      · have hlt : B i j < 0 := lt_of_le_of_ne (le_of_not_gt h) (hB i j)
        simp; linarith

/-! #### Explicit Polynomial Realization, Semialgebraicity, and Openness -/

/-- Parameter coordinate index set `Fin n ⊕ (Fin n × Fin n)` for `(a, B) ∈ ℝ^n × ℝ^{n×n}`. -/
abbrev ParamIdx (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

/-- Canonical homeomorphism identifying `ℝ^n × ℝ^{n×n}` with the coordinate space
`ParamIdx n → ℝ`. -/
def paramHomeomorph (n : ℕ) :
    ((Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) ≃ₜ (ParamIdx n → ℝ) where
  toFun p := Sum.elim p.1 (fun ij ↦ p.2 ij.1 ij.2)
  invFun x := (fun i ↦ x (Sum.inl i), Matrix.of fun i j ↦ x (Sum.inr (i, j)))
  left_inv p := by
    rcases p with ⟨a, B⟩
    ext i <;> rfl
  right_inv x := by
    ext idx
    cases idx <;> rfl
  continuous_toFun := by
    refine continuous_pi fun idx ↦ ?_
    cases idx with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr ij => exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun i ↦ continuous_apply (Sum.inl i)) ?_
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (Sum.inr (i, j))

@[simp]
theorem paramHomeomorph_apply_inl {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    paramHomeomorph n (a, B) (Sum.inl i) = a i := by rfl

@[simp]
theorem paramHomeomorph_apply_inr {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    paramHomeomorph n (a, B) (Sum.inr (i, j)) = B i j := by rfl

private lemma continuous_mvPolynomial_eval {σ : Type*} (f : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply s)

/-- Universal growth-rate polynomial vector `a_i` over `MvPolynomial (ParamIdx n) ℝ`. -/
noncomputable def aPoly (n : ℕ) : Fin n → MvPolynomial (ParamIdx n) ℝ :=
  fun i ↦ MvPolynomial.X (Sum.inl i)

theorem aPoly_apply (n : ℕ) (i : Fin n) :
    aPoly n i = MvPolynomial.X (Sum.inl i) := by rfl

/-- Universal interaction matrix `B_{ij}` over `MvPolynomial (ParamIdx n) ℝ`. -/
noncomputable def BPoly (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))

theorem BPoly_apply (n : ℕ) (i j : Fin n) :
    BPoly n i j = MvPolynomial.X (Sum.inr (i, j)) := by rfl

/-- Universal adjugate steady-state polynomial `(adj(B) a)_i`. -/
noncomputable def adjSteadyPoly (n : ℕ) : Fin n → MvPolynomial (ParamIdx n) ℝ :=
  (BPoly n).adjugate.mulVec (aPoly n)

/-- Universal adjugate Jacobian matrix `-diag(adj(B) a) B` over `MvPolynomial (ParamIdx n) ℝ`. -/
noncomputable def adjJacPoly (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (ParamIdx n) ℝ) :=
  -(Matrix.diagonal (adjSteadyPoly n) * BPoly n)

/-- Universal `k`-th Hurwitz determinant polynomial of `J̃_{a,B}`. -/
noncomputable def hurwitzDetPoly (n : ℕ) (k : Fin n) : MvPolynomial (ParamIdx n) ℝ :=
  (adjJacPoly n).charpoly.hurwitzDet n (k.val + 1)

private lemma eval_BPoly {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (BPoly n).map (MvPolynomial.eval (paramHomeomorph n (a, B))) = B := by
  ext i j; simp [BPoly]

private lemma eval_adjSteadyPoly {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    MvPolynomial.eval (paramHomeomorph n (a, B)) (adjSteadyPoly n i) = adjSteadyState a B i := by
  simp only [adjSteadyPoly, adjSteadyState, Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : MvPolynomial.eval (paramHomeomorph n (a, B)) ((BPoly n).adjugate i j) =
      B.adjugate i j := by
    have h := congrFun (congrFun ((MvPolynomial.eval (paramHomeomorph n (a, B))).map_adjugate
      (BPoly n)) i) j
    simpa [RingHom.mapMatrix_apply, eval_BPoly] using h
  rw [hadj]
  simp [aPoly]

private lemma eval_adjJacPoly {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (adjJacPoly n).map (MvPolynomial.eval (paramHomeomorph n (a, B))) = adjJacobian a B := by
  ext i j
  simp only [adjJacPoly, adjJacobian, jacobian, Matrix.map_apply, Matrix.neg_apply,
    Matrix.diagonal_mul, map_neg, map_mul, eval_adjSteadyPoly, BPoly, Matrix.of_apply,
    MvPolynomial.eval_X, paramHomeomorph_apply_inr]

/-- Evaluating the universal Hurwitz determinant polynomial at `(a, B)` recovers the exact
Hurwitz determinant of `J̃_{a,B}`. -/
theorem eval_hurwitzDetPoly {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    MvPolynomial.eval (paramHomeomorph n (a, B)) (hurwitzDetPoly n k) =
      (adjJacobian a B).charpoly.hurwitzDet n (k.val + 1) := by
  rw [hurwitzDetPoly, ← Polynomial.hurwitzDet_map, ← Matrix.charpoly_map, eval_adjJacPoly]

/-- Every feasible–stable stratum `S_n(σ)` is a semialgebraic subset of parameter space
(`TauCeti.IsSemialgebraic`). -/
theorem isSemialgebraic_feasibleStableStratum {n : ℕ} (σ : EcologySignPattern n) :
    TauCeti.IsSemialgebraic (paramHomeomorph n '' feasibleStableStratum σ) := by
  have heq : paramHomeomorph n '' feasibleStableStratum σ =
      (⋂ i : Fin n, {x : ParamIdx n → ℝ |
        0 < MvPolynomial.eval x (MvPolynomial.C ((σ.a i : ℤ) : ℝ) * aPoly n i)}) ∩
      (⋂ ij : Fin n × Fin n, {x : ParamIdx n → ℝ |
        0 < MvPolynomial.eval x (MvPolynomial.C ((σ.B ij.1 ij.2 : ℤ) : ℝ) *
          BPoly n ij.1 ij.2)}) ∩
      (⋂ i : Fin n, {x : ParamIdx n → ℝ | 0 < MvPolynomial.eval x (adjSteadyPoly n i)}) ∩
      (⋂ k : Fin n, {x : ParamIdx n → ℝ | 0 < MvPolynomial.eval x (hurwitzDetPoly n k)}) := by
    ext x
    have hmem_img : x ∈ paramHomeomorph n '' feasibleStableStratum σ ↔
        (paramHomeomorph n).symm x ∈ feasibleStableStratum σ := by
      constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro h; exact ⟨(paramHomeomorph n).symm x, h, (paramHomeomorph n).apply_symm_apply x⟩
    rw [hmem_img]
    rcases hp : (paramHomeomorph n).symm x with ⟨a, B⟩
    have hx : paramHomeomorph n (a, B) = x := by
      rw [← hp, (paramHomeomorph n).apply_symm_apply]
    simp only [feasibleStableStratum, Set.mem_ofPred_eq, hasSignPattern_iff_mul_pos, IsFeasible,
      Set.mem_inter_iff, Set.mem_iInter, Prod.forall, ← hx, map_mul, MvPolynomial.eval_C,
      eval_adjSteadyPoly, eval_hurwitzDetPoly, aPoly, BPoly, MvPolynomial.eval_X, Matrix.of_apply,
      paramHomeomorph_apply_inl, paramHomeomorph_apply_inr]
    tauto
  rw [heq]
  refine (((TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_pos _).inter
    (TauCeti.IsSemialgebraic.iInter fun ij ↦ TauCeti.isSemialgebraic_eval_pos _)).inter
    (TauCeti.IsSemialgebraic.iInter fun i ↦ TauCeti.isSemialgebraic_eval_pos _)).inter
    (TauCeti.IsSemialgebraic.iInter fun k ↦ TauCeti.isSemialgebraic_eval_pos _)

/-- Every feasible–stable stratum `S_n(σ)` is an open subset of `ℝ^n × ℝ^{n×n}`. -/
theorem isOpen_feasibleStableStratum {n : ℕ} (σ : EcologySignPattern n) :
    IsOpen (feasibleStableStratum σ) := by
  have heq : feasibleStableStratum σ =
      (⋂ i : Fin n, {p | 0 < MvPolynomial.eval (paramHomeomorph n p)
        (MvPolynomial.C ((σ.a i : ℤ) : ℝ) * aPoly n i)}) ∩
      (⋂ ij : Fin n × Fin n, {p | 0 < MvPolynomial.eval (paramHomeomorph n p)
        (MvPolynomial.C ((σ.B ij.1 ij.2 : ℤ) : ℝ) * BPoly n ij.1 ij.2)}) ∩
      (⋂ i : Fin n, {p | 0 < MvPolynomial.eval (paramHomeomorph n p) (adjSteadyPoly n i)}) ∩
      (⋂ k : Fin n, {p | 0 < MvPolynomial.eval (paramHomeomorph n p) (hurwitzDetPoly n k)}) := by
    ext ⟨a, B⟩
    simp only [feasibleStableStratum, Set.mem_ofPred_eq, hasSignPattern_iff_mul_pos, IsFeasible,
      Set.mem_inter_iff, Set.mem_iInter, Prod.forall, map_mul, MvPolynomial.eval_C,
      eval_adjSteadyPoly, eval_hurwitzDetPoly, aPoly, BPoly, MvPolynomial.eval_X, Matrix.of_apply,
      paramHomeomorph_apply_inl, paramHomeomorph_apply_inr]
    tauto
  rw [heq]
  have hopen : ∀ f : MvPolynomial (ParamIdx n) ℝ,
      IsOpen {p | 0 < MvPolynomial.eval (paramHomeomorph n p) f} := fun f ↦
    isOpen_lt continuous_const
      ((continuous_mvPolynomial_eval f).comp (paramHomeomorph n).continuous)
  exact (((isOpen_iInter_of_finite fun i ↦ hopen _).inter
    (isOpen_iInter_of_finite fun ij ↦ hopen _)).inter
    (isOpen_iInter_of_finite fun i ↦ hopen _)).inter
    (isOpen_iInter_of_finite fun k ↦ hopen _)

/-- Every feasible–stable stratum is locally closed. -/
theorem isLocallyClosed_feasibleStableStratum {n : ℕ} (σ : EcologySignPattern n) :
    IsLocallyClosed (feasibleStableStratum σ) :=
  (isOpen_feasibleStableStratum σ).isLocallyClosed

/-- The coexistence locus is both open and semialgebraic. -/
theorem isOpen_coexistenceLocus (n : ℕ) : IsOpen (coexistenceLocus n) :=
  isOpen_iUnion fun σ ↦ isOpen_feasibleStableStratum σ

theorem isSemialgebraic_coexistenceLocus (n : ℕ) :
    TauCeti.IsSemialgebraic (paramHomeomorph n '' coexistenceLocus n) := by
  rw [coexistenceLocus, Set.image_iUnion]
  exact TauCeti.IsSemialgebraic.iUnion fun σ ↦ isSemialgebraic_feasibleStableStratum σ

end Strata

/-! ### 4. Diagonal Rescaling and Species Permutation Symmetries -/

section Symmetries

variable {n : ℕ}

/-- Right column rescaling `B ↦ B * diag(d)` by a positive vector `d > 0` preserves membership in
`S_n(σ)`, justifying normalization to unit diagonal `b_{ii} = 1` when `b_{ii} > 0`. -/
theorem mem_feasibleStableStratum_mul_diagonal_iff (σ : EcologySignPattern n) (a : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (a, B * Matrix.diagonal d) ∈ feasibleStableStratum σ ↔
      (a, B) ∈ feasibleStableStratum σ := by
  have hd_unit : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun i _ ↦ hd i).ne'.isUnit
  have hD_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    by_cases h : i = j
    · subst h; simp [(hd i).ne']
    · simp [Matrix.mul_diagonal, h]
  have hsign : HasSignPattern σ a (B * Matrix.diagonal d) ↔ HasSignPattern σ a B := by
    simp only [hasSignPattern_iff_mul_pos, Matrix.mul_diagonal]
    constructor
    · rintro ⟨ha, hB⟩
      refine ⟨ha, fun i j ↦ ?_⟩
      have := hB i j
      rw [← mul_assoc] at this
      exact pos_of_mul_pos_left this (hd j).le
    · rintro ⟨ha, hB⟩
      refine ⟨ha, fun i j ↦ ?_⟩
      rw [← mul_assoc]
      exact mul_pos (hB i j) (hd j)
  have hdet_iff : IsUnit (B * Matrix.diagonal d).det ↔ IsUnit B.det := by
    rw [Matrix.det_mul, IsUnit.mul_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hd_unit⟩⟩
  have hstep : ∀ (hB : IsUnit B.det),
      (IsFeasible (steadyState a (B * Matrix.diagonal d)) ∧
        (jacobian (B * Matrix.diagonal d)
          (steadyState a (B * Matrix.diagonal d))).IsHurwitzStable) ↔
      (IsFeasible (steadyState a B) ∧ (jacobian B (steadyState a B)).IsHurwitzStable) := by
    intro hB
    have hBD_inv : (B * Matrix.diagonal d)⁻¹ = (Matrix.diagonal d)⁻¹ * B⁻¹ :=
      Matrix.mul_inv_rev B (Matrix.diagonal d)
    have hx_eq : steadyState a (B * Matrix.diagonal d) = fun i ↦ (d i)⁻¹ * steadyState a B i := by
      ext i
      rw [steadyState, hBD_inv, ← Matrix.mulVec_mulVec, hD_inv, Matrix.mulVec_diagonal]
      rfl
    have hfeas : IsFeasible (steadyState a (B * Matrix.diagonal d)) ↔
        IsFeasible (steadyState a B) := by
      simp only [IsFeasible, hx_eq]
      constructor
      · intro h i; exact pos_of_mul_pos_right (h i) (inv_pos.mpr (hd i)).le
      · intro h i; exact mul_pos (inv_pos.mpr (hd i)) (h i)
    have hjac_conj : jacobian (B * Matrix.diagonal d) (steadyState a (B * Matrix.diagonal d)) =
        (Matrix.diagonal d)⁻¹ * jacobian B (steadyState a B) * Matrix.diagonal d := by
      ext i j
      simp only [jacobian, hD_inv, hx_eq, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    have hchar : (jacobian (B * Matrix.diagonal d)
        (steadyState a (B * Matrix.diagonal d))).charpoly =
        (jacobian B (steadyState a B)).charpoly := by
      rw [hjac_conj]
      have hU : IsUnit (Matrix.diagonal d) := (Matrix.isUnit_iff_isUnit_det _).mpr hd_unit
      let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := hU.unit
      have hu : (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := hU.unit_spec
      have hu_inv : (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℝ) = (Matrix.diagonal d)⁻¹ := by
        rw [← hu, Matrix.coe_units_inv]
      rw [← hu_inv, ← hu, mul_assoc]
      exact (Matrix.charpoly_mul_comm _ _).trans (by simp)
    have hstab : (jacobian (B * Matrix.diagonal d)
        (steadyState a (B * Matrix.diagonal d))).IsHurwitzStable ↔
        (jacobian B (steadyState a B)).IsHurwitzStable := by
      simp only [routhHurwitz_criterion, hchar]
    exact and_congr hfeas hstab
  rw [mem_feasibleStableStratum_iff_steadyState, mem_feasibleStableStratum_iff_steadyState,
    hsign, hdet_iff]
  constructor
  · rintro ⟨hs, hB, hf, hS⟩; exact ⟨hs, hB, (hstep hB).mp ⟨hf, hS⟩⟩
  · rintro ⟨hs, hB, hf, hS⟩; exact ⟨hs, hB, (hstep hB).mpr ⟨hf, hS⟩⟩

/-- Reduction to unit diagonal `b_{ii} = 1`: if `σ` has positive diagonal signs `σ.B i i = 1`,
then `S_n(σ)` contains a point with `b_{ii} = 1` whenever it contains `(a, B)`. -/
theorem exists_diag_one_of_mem_feasibleStableStratum {σ : EcologySignPattern n}
    (hdiag : ∀ i, σ.B i i = 1) {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hmem : (a, B) ∈ feasibleStableStratum σ) :
    ∃ B' : Matrix (Fin n) (Fin n) ℝ, (∀ i, B' i i = 1) ∧ (a, B') ∈ feasibleStableStratum σ := by
  have hpos : ∀ i, 0 < B i i := fun i ↦ by
    have hi := ((hasSignPattern_iff_mul_pos σ a B).mp hmem.1).2 i i
    simpa [hdiag i] using hi
  refine ⟨B * Matrix.diagonal (fun i ↦ (B i i)⁻¹), fun i ↦ ?_, ?_⟩
  · simp [Matrix.mul_diagonal, (hpos i).ne']
  · exact (mem_feasibleStableStratum_mul_diagonal_iff σ a B (fun i ↦ inv_pos.mpr (hpos i))).mpr
      hmem

/-- Relabeling species by a permutation `π : Equiv.Perm (Fin n)` acts on sign patterns. -/
@[expose] def permSignPattern (π : Equiv.Perm (Fin n)) (σ : EcologySignPattern n) :
    EcologySignPattern n where
  a i := σ.a (π i)
  B i j := σ.B (π i) (π j)

/-- Relabeling species by `π` preserves membership in the feasible–stable stratum. -/
theorem mem_feasibleStableStratum_perm_iff (π : Equiv.Perm (Fin n)) (σ : EcologySignPattern n)
    (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (a ∘ π, B.submatrix π π) ∈ feasibleStableStratum (permSignPattern π σ) ↔
      (a, B) ∈ feasibleStableStratum σ := by
  rw [mem_feasibleStableStratum_iff_hurwitzStable, mem_feasibleStableStratum_iff_hurwitzStable]
  have hsign : HasSignPattern (permSignPattern π σ) (a ∘ π) (B.submatrix π π) ↔
      HasSignPattern σ a B := by
    simp only [HasSignPattern, permSignPattern, Function.comp_apply, Matrix.submatrix_apply]
    constructor
    · rintro ⟨ha, hB⟩
      refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
      · simpa using ha (π.symm i)
      · simpa using hB (π.symm i) (π.symm j)
    · rintro ⟨ha, hB⟩
      exact ⟨fun i ↦ ha (π i), fun i j ↦ hB (π i) (π j)⟩
  have hadj : adjSteadyState (a ∘ π) (B.submatrix π π) = adjSteadyState a B ∘ π := by
    have hre : B.submatrix π π = Matrix.reindex π.symm π.symm B := rfl
    have hadj_re : (Matrix.reindex π.symm π.symm B).adjugate =
        Matrix.reindex π.symm π.symm B.adjugate :=
      Matrix.adjugate_reindex π.symm B
    ext i
    rw [adjSteadyState, hre, hadj_re]
    change ∑ j : Fin n, B.adjugate (π i) (π j) * a (π j) = ∑ j : Fin n, B.adjugate (π i) j * a j
    exact Equiv.sum_comp π fun j ↦ B.adjugate (π i) j * a j
  have hfeas : IsFeasible (adjSteadyState (a ∘ π) (B.submatrix π π)) ↔
      IsFeasible (adjSteadyState a B) := by
    rw [hadj]
    constructor
    · intro h i; simpa using h (π.symm i)
    · intro h i; exact h (π i)
  have hjac : adjJacobian (a ∘ π) (B.submatrix π π) =
      Matrix.reindex π.symm π.symm (adjJacobian a B) := by
    ext i j
    simp [adjJacobian, jacobian, hadj]
  have hstab : (adjJacobian (a ∘ π) (B.submatrix π π)).IsHurwitzStable ↔
      (adjJacobian a B).IsHurwitzStable := by
    rw [hjac]
    exact Matrix.isHurwitzStable_reindex_iff π.symm (adjJacobian a B)
  exact and_congr hsign (and_congr hfeas hstab)

end Symmetries

/-! ### 5. Low-Dimensional Examples (`n = 2` and `n = 3` Obligate Mutualism) -/

section Examples

/-- Explicit `n = 2` feasibility and stability characterization, with trace inequality
`tr(diag(x̃_*) B) > 0` (equivalently `tr(J̃_{a,B}) < 0`). -/
theorem feasibleStable_fin_two_iff (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (IsFeasible (adjSteadyState a B) ∧ (adjJacobian a B).IsHurwitzStable) ↔
      0 < B 1 1 * a 0 - B 0 1 * a 1 ∧
      0 < -B 1 0 * a 0 + B 0 0 * a 1 ∧
      0 < (B 1 1 * a 0 - B 0 1 * a 1) * B 0 0 + (-B 1 0 * a 0 + B 0 0 * a 1) * B 1 1 ∧
      0 < B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  have hx0 : adjSteadyState a B 0 = B 1 1 * a 0 - B 0 1 * a 1 := by
    simp [adjSteadyState, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hx1 : adjSteadyState a B 1 = -B 1 0 * a 0 + B 0 0 * a 1 := by
    simp [adjSteadyState, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htr : (adjJacobian a B).trace =
      -((B 1 1 * a 0 - B 0 1 * a 1) * B 0 0 + (-B 1 0 * a 0 + B 0 0 * a 1) * B 1 1) := by
    simp [Matrix.trace, Fin.sum_univ_two, adjJacobian, hx0, hx1]
  have hdet : (adjJacobian a B).det =
      (B 1 1 * a 0 - B 0 1 * a 1) * (-B 1 0 * a 0 + B 0 0 * a 1) *
        (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    simp [Matrix.det_fin_two, adjJacobian, hx0, hx1]
    ring
  rw [Matrix.isHurwitzStable_fin_two_iff, IsFeasible, Fin.forall_fin_two, hx0, hx1, htr, hdet]
  constructor
  · rintro ⟨⟨h0, h1⟩, ht, hd⟩
    exact ⟨h0, h1, by linarith, pos_of_mul_pos_right hd (mul_pos h0 h1).le⟩
  · rintro ⟨h0, h1, ht, hd⟩
    exact ⟨⟨h0, h1⟩, by linarith, mul_pos (mul_pos h0 h1) hd⟩

/-- The `n = 2` obligate mutualism sign pattern: `a_i < 0`, `b_{ii} > 0`, `b_{ij} < 0` (`i ≠ j`). -/
@[expose] def obligateMutualism2 : EcologySignPattern 2 where
  a _ := -1
  B i j := if i = j then 1 else -1

/-- Two-species obligate mutualism is an impossible ecology. -/
theorem obligateMutualism2_impossible : IsImpossibleEcology obligateMutualism2 := by
  rw [IsImpossibleEcology, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, B⟩ hmem
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    feasibleStable_fin_two_iff] at hmem
  rcases hmem with ⟨⟨ha, hB⟩, hx0, hx1, _, hdet⟩
  have ha0 : a 0 < 0 := by simpa [obligateMutualism2] using ha 0
  have ha1 : a 1 < 0 := by simpa [obligateMutualism2] using ha 1
  have h00 : 0 < B 0 0 := by simpa [obligateMutualism2] using hB 0 0
  have h11 : 0 < B 1 1 := by simpa [obligateMutualism2] using hB 1 1
  have h01 : B 0 1 < 0 := by simpa [obligateMutualism2] using hB 0 1
  have h10 : B 1 0 < 0 := by simpa [obligateMutualism2] using hB 1 0
  have h1 : B 1 1 * a 0 < 0 := mul_neg_of_pos_of_neg h11 ha0
  have h2 : 0 < B 0 1 * a 1 := mul_pos_of_neg_of_neg h01 ha1
  linarith

/-- The `n = 3` obligate mutualism sign pattern: `a_i < 0`, `b_{ii} > 0`, `b_{ij} < 0` (`i ≠ j`). -/
@[expose] def obligateMutualism3 : EcologySignPattern 3 where
  a _ := -1
  B i j := if i = j then 1 else -1

/-- Three-species obligate mutualism is an impossible ecology: feasibility forces all three
`2 × 2` principal minors of `B` to be negative, contradicting the Hurwitz condition `c_1 > 0`. -/
theorem obligateMutualism3_impossible : IsImpossibleEcology obligateMutualism3 := by
  rw [IsImpossibleEcology, Set.eq_empty_iff_forall_notMem]
  rintro ⟨a, B⟩ hmem
  rw [mem_feasibleStableStratum_iff_hurwitzStable, hasSignPattern_iff_mul_pos,
    Matrix.isHurwitzStable_fin_three_iff] at hmem
  rcases hmem with ⟨⟨ha, hB⟩, hfeas, _, hc1, _, _⟩
  have ha0 : a 0 < 0 := by simpa [obligateMutualism3] using ha 0
  have ha1 : a 1 < 0 := by simpa [obligateMutualism3] using ha 1
  have ha2 : a 2 < 0 := by simpa [obligateMutualism3] using ha 2
  have h00 : 0 < B 0 0 := by simpa [obligateMutualism3] using hB 0 0
  have h11 : 0 < B 1 1 := by simpa [obligateMutualism3] using hB 1 1
  have h22 : 0 < B 2 2 := by simpa [obligateMutualism3] using hB 2 2
  have h01 : B 0 1 < 0 := by simpa [obligateMutualism3] using hB 0 1
  have h02 : B 0 2 < 0 := by simpa [obligateMutualism3] using hB 0 2
  have h10 : B 1 0 < 0 := by simpa [obligateMutualism3] using hB 1 0
  have h12 : B 1 2 < 0 := by simpa [obligateMutualism3] using hB 1 2
  have h20 : B 2 0 < 0 := by simpa [obligateMutualism3] using hB 2 0
  have h21 : B 2 1 < 0 := by simpa [obligateMutualism3] using hB 2 1
  have hx0 : 0 < adjSteadyState a B 0 := hfeas 0
  have hx1 : 0 < adjSteadyState a B 1 := hfeas 1
  have hx2 : 0 < adjSteadyState a B 2 := hfeas 2
  have hex0 : adjSteadyState a B 0 =
      (B 1 1 * B 2 2 - B 1 2 * B 2 1) * a 0 +
      (B 0 2 * B 2 1 - B 0 1 * B 2 2) * a 1 +
      (B 0 1 * B 1 2 - B 0 2 * B 1 1) * a 2 := by
    simp only [adjSteadyState, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hex1 : adjSteadyState a B 1 =
      (B 1 2 * B 2 0 - B 1 0 * B 2 2) * a 0 +
      (B 0 0 * B 2 2 - B 0 2 * B 2 0) * a 1 +
      (B 0 2 * B 1 0 - B 0 0 * B 1 2) * a 2 := by
    simp only [adjSteadyState, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hex2 : adjSteadyState a B 2 =
      (B 1 0 * B 2 1 - B 1 1 * B 2 0) * a 0 +
      (B 0 1 * B 2 0 - B 0 0 * B 2 1) * a 1 +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0) * a 2 := by
    simp only [adjSteadyState, Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hm12 : B 1 1 * B 2 2 - B 1 2 * B 2 1 < 0 := by
    have h1 : (B 0 2 * B 2 1 - B 0 1 * B 2 2) * a 1 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h02 h21, mul_neg_of_neg_of_pos h01 h22]) ha1
    have h2 : (B 0 1 * B 1 2 - B 0 2 * B 1 1) * a 2 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h01 h12, mul_neg_of_neg_of_pos h02 h11]) ha2
    exact neg_of_mul_pos_left (by linarith [hex0, hx0]) ha0.le
  have hm02 : B 0 0 * B 2 2 - B 0 2 * B 2 0 < 0 := by
    have h0 : (B 1 2 * B 2 0 - B 1 0 * B 2 2) * a 0 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h12 h20, mul_neg_of_neg_of_pos h10 h22]) ha0
    have h2 : (B 0 2 * B 1 0 - B 0 0 * B 1 2) * a 2 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h02 h10, mul_neg_of_pos_of_neg h00 h12]) ha2
    exact neg_of_mul_pos_left (by linarith [hex1, hx1]) ha1.le
  have hm01 : B 0 0 * B 1 1 - B 0 1 * B 1 0 < 0 := by
    have h0 : (B 1 0 * B 2 1 - B 1 1 * B 2 0) * a 0 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h10 h21, mul_neg_of_pos_of_neg h11 h20]) ha0
    have h1 : (B 0 1 * B 2 0 - B 0 0 * B 2 1) * a 1 < 0 :=
      mul_neg_of_pos_of_neg
        (by linarith [mul_pos_of_neg_of_neg h01 h20, mul_neg_of_pos_of_neg h00 h21]) ha1
    exact neg_of_mul_pos_left (by linarith [hex2, hx2]) ha2.le
  rw [Matrix.principalMinorSum_two_fin_three] at hc1
  simp only [adjJacobian, jacobian_apply] at hc1
  have hc1_eq :
      (-(adjSteadyState a B 0 * B 0 0) * -(adjSteadyState a B 1 * B 1 1) -
        -(adjSteadyState a B 0 * B 0 1) * -(adjSteadyState a B 1 * B 1 0)) +
      (-(adjSteadyState a B 0 * B 0 0) * -(adjSteadyState a B 2 * B 2 2) -
        -(adjSteadyState a B 0 * B 0 2) * -(adjSteadyState a B 2 * B 2 0)) +
      (-(adjSteadyState a B 1 * B 1 1) * -(adjSteadyState a B 2 * B 2 2) -
        -(adjSteadyState a B 1 * B 1 2) * -(adjSteadyState a B 2 * B 2 1)) =
      adjSteadyState a B 0 * adjSteadyState a B 1 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) +
      adjSteadyState a B 0 * adjSteadyState a B 2 * (B 0 0 * B 2 2 - B 0 2 * B 2 0) +
      adjSteadyState a B 1 * adjSteadyState a B 2 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) := by ring
  rw [hc1_eq] at hc1
  have t01 : adjSteadyState a B 0 * adjSteadyState a B 1 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx0 hx1) hm01
  have t02 : adjSteadyState a B 0 * adjSteadyState a B 2 * (B 0 0 * B 2 2 - B 0 2 * B 2 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx0 hx2) hm02
  have t12 : adjSteadyState a B 1 * adjSteadyState a B 2 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx1 hx2) hm12
  linarith

end Examples

end Papers.arxiv_2509_00165
