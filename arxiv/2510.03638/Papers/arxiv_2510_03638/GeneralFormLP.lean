module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2510_03638.ParametricLP
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# General-Form Linear Programming Carriers, Slack Reduction, and KKT Formulation

This module formalizes the general-form linear programming problem (`eq:lp`), its exact shift/slack
reduction to standard form, and its parametric NLP KKT representation from Section 3.3 and
Appendix E of Jialin Liu, Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit
Models: Rich Equilibria and Test-Time Scaling"* (`arXiv:2510.03638v4`), under standard Lean axioms:

1. **General-form LP carriers (`RelOp`, `GenLPParam`, `IsGenLPFeasible`, `IsGenLPOptimal`,
   `genLPFeasibleBoundedSet`, `genLPSolutionMap`)**: Euclidean parameter representation of
   `min cᵀ y` subject to `A y ∘ b`, `l ≤ y ≤ u` with `∘ ∈ {=, ≤}^m`, boundedness below on finite
   boxes (`genLP_bddBelow`), and canonical solution operator `ℱ₃`.
2. **Exact slack and variable-shift reduction to standard form (`isGenLPFeasible_iff_stdLP`,
   `isGenLPOptimal_iff_stdLP`)**: equivalence with `(Ã, b̃, c̃)` on shifted/slack variables
   `ỹ = (y - l, b_q - A_q y, u - y)`.
3. **Parametric KKT representation (`genLPConstraint`, `genLPToTheta`, `genLPRegularSet`)**:
   smooth constraint gradients, KKT optimality characterization, and definition of the regular locus
   `𝒳_sub ⊆ 𝒳`.

## Source correspondence

* Section 3.3 (`eq:lp`): `RelOp`, `GenLPParam`, `IsGenLPFeasible`, `IsGenLPOptimal`,
  `genLPFeasibleBoundedSet`, `genLPSolutionMap`.
* Appendix E (`sec:app-lp`, proof of Theorem 3.8): `genLPStdMatrix`, `genLPStdRhs`, `genLPStdCost`,
  `isGenLPFeasible_iff_stdLP`, `isGenLPOptimal_iff_stdLP`, `genLPConstraint`, `genLPToTheta`,
  `genLPRegularSet`.
-/

@[expose] public section

namespace Papers.arxiv_2510_03638

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

section GeneralFormLP

/-- Component-wise constraint relation symbol `∘_i ∈ {=, ≤}` in a general-form LP. -/
inductive RelOp
  | eq
  | le
  deriving DecidableEq, Repr

instance instFintypeRelOp : Fintype RelOp where
  elems := {.eq, .le}
  complete x := by cases x <;> simp

/-- Flat sum index for the five continuous components `(A, b, c, l, u)` of `GenLPParam m n`. -/
abbrev GenLPIdx (m n : ℕ) :=
  (Fin m × Fin n) ⊕ Fin m ⊕ Fin n ⊕ Fin n ⊕ Fin n

/-- Canonical computable bijection between `GenLPIdx m n` and `Fin (m * n + m + 3 * n)`. -/
def genLPIdxEquiv (m n : ℕ) : GenLPIdx m n ≃ Fin (m * n + m + 3 * n) :=
  (((finProdFinEquiv.sumCongr
      ((Equiv.refl (Fin m)).sumCongr
        ((Equiv.refl (Fin n)).sumCongr finSumFinEquiv))).trans
    ((Equiv.refl (Fin (m * n))).sumCongr
      ((Equiv.refl (Fin m)).sumCongr finSumFinEquiv))).trans
    ((Equiv.refl (Fin (m * n))).sumCongr finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Euclidean parameter space `ℝ^{m n + m + 3 n}` for continuous general-form LP inputs
`(A, b, c, l, u)`. -/
abbrev GenLPParam (m n : ℕ) := EuclideanSpace ℝ (Fin (m * n + m + 3 * n))

/-- Constraint matrix `A ∈ ℝ^{m × n}` of a general-form LP instance. -/
def genLPMatrix {m n : ℕ} (x : GenLPParam m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x (genLPIdxEquiv m n (Sum.inl (i, j)))

/-- Right-hand side vector `b ∈ ℝ^m` of a general-form LP instance. -/
def genLPRhs {m n : ℕ} (x : GenLPParam m n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ x (genLPIdxEquiv m n (Sum.inr (Sum.inl i)))

/-- Objective cost vector `c ∈ ℝ^n` of a general-form LP instance. -/
def genLPCost {m n : ℕ} (x : GenLPParam m n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ x (genLPIdxEquiv m n (Sum.inr (Sum.inr (Sum.inl j))))

/-- Lower box bound `l ∈ ℝ^n` of a general-form LP instance. -/
def genLPLower {m n : ℕ} (x : GenLPParam m n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ x (genLPIdxEquiv m n (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))

/-- Upper box bound `u ∈ ℝ^n` of a general-form LP instance. -/
def genLPUpper {m n : ℕ} (x : GenLPParam m n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ x (genLPIdxEquiv m n (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))

/-- Assemble a general-form LP parameter vector `x ∈ GenLPParam m n` from `(A, b, c, l, u)`. -/
def mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (c l u : EuclideanSpace ℝ (Fin n)) : GenLPParam m n :=
  WithLp.toLp 2 fun k ↦ match (genLPIdxEquiv m n).symm k with
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl i) => b i
    | Sum.inr (Sum.inr (Sum.inl j)) => c j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => l j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => u j

@[simp] lemma genLPMatrix_mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c l u : EuclideanSpace ℝ (Fin n)) :
    genLPMatrix (mkGenLPParam A b c l u) = A := by ext i j; simp [genLPMatrix, mkGenLPParam]

@[simp] lemma genLPRhs_mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c l u : EuclideanSpace ℝ (Fin n)) :
    genLPRhs (mkGenLPParam A b c l u) = b := by
  apply WithLp.ofLp_injective 2; ext i; simp [genLPRhs, mkGenLPParam]

@[simp] lemma genLPCost_mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c l u : EuclideanSpace ℝ (Fin n)) :
    genLPCost (mkGenLPParam A b c l u) = c := by
  apply WithLp.ofLp_injective 2; ext j; simp [genLPCost, mkGenLPParam]

@[simp] lemma genLPLower_mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c l u : EuclideanSpace ℝ (Fin n)) :
    genLPLower (mkGenLPParam A b c l u) = l := by
  apply WithLp.ofLp_injective 2; ext j; simp [genLPLower, mkGenLPParam]

@[simp] lemma genLPUpper_mkGenLPParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c l u : EuclideanSpace ℝ (Fin n)) :
    genLPUpper (mkGenLPParam A b c l u) = u := by
  apply WithLp.ofLp_injective 2; ext j; simp [genLPUpper, mkGenLPParam]

private lemma norm_sq_genLPParam_sub {m n : ℕ} (x₁ x₂ : GenLPParam m n) :
    ‖x₁ - x₂‖ ^ 2 =
      ‖(WithLp.toLp 2 fun p : Fin m × Fin n ↦
          genLPMatrix x₁ p.1 p.2 - genLPMatrix x₂ p.1 p.2 :
          EuclideanSpace ℝ (Fin m × Fin n))‖ ^ 2 +
      ‖genLPRhs x₁ - genLPRhs x₂‖ ^ 2 + ‖genLPCost x₁ - genLPCost x₂‖ ^ 2 +
      ‖genLPLower x₁ - genLPLower x₂‖ ^ 2 + ‖genLPUpper x₁ - genLPUpper x₂‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [← (genLPIdxEquiv m n).sum_comp]
  simp only [Fintype.sum_sum_type, genLPMatrix, Matrix.of_apply, genLPRhs, genLPCost, genLPLower,
    genLPUpper]
  ring

/-- Primal feasibility `A y ∘ b` and `l ≤ y ≤ u` for a general-form LP. -/
def IsGenLPFeasible {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (l u y : Fin n → ℝ) : Prop :=
  (∀ i : Fin m, match rel i with | .eq => (A *ᵥ y) i = b i | .le => (A *ᵥ y) i ≤ b i) ∧
    (∀ j : Fin n, l j ≤ y j ∧ y j ≤ u j)

/-- Primal optimality for a general-form LP minimizing `c ⬝ᵥ y`. -/
def IsGenLPOptimal {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c l u y : Fin n → ℝ) : Prop :=
  IsGenLPFeasible rel A b l u y ∧
    ∀ y' : Fin n → ℝ, IsGenLPFeasible rel A b l u y' → c ⬝ᵥ y ≤ c ⬝ᵥ y'

/-- Domain of feasible and bounded general-form LP parameter instances. -/
def genLPFeasibleBoundedSet {m n : ℕ} (rel : Fin m → RelOp) : Set (GenLPParam m n) :=
  {x | (∃ y : Fin n → ℝ, IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x)
          (genLPLower x) (genLPUpper x) y) ∧
    BddBelow (((genLPCost x).ofLp ⬝ᵥ ·) ''
      {y : Fin n → ℝ | IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x)
        (genLPLower x) (genLPUpper x) y})}

/-- Every general-form LP with finite box bounds `l ≤ y ≤ u` has objective bounded below. -/
lemma genLP_bddBelow {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c l u : Fin n → ℝ) :
    BddBelow ((c ⬝ᵥ ·) '' {y | IsGenLPFeasible rel A b l u y}) := by
  refine ⟨∑ j : Fin n, min (c j * l j) (c j * u j), fun _ ⟨y, hy, hcy⟩ ↦ hcy ▸ ?_⟩
  exact Finset.sum_le_sum fun j _ ↦ by
    by_cases hc : 0 ≤ c j
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hy.2 j).1 hc)
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonpos_left (hy.2 j).2 (le_of_lt (not_le.mp hc)))

/-- Canonical optimal solution mapping `x ↦ y_*` for general-form LP instances. -/
noncomputable def genLPSolutionMap {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Classical.epsilon fun y : Fin n → ℝ ↦
    IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
      (genLPLower x) (genLPUpper x) y)

/-- Index set `{i | rel i = .eq}` of equality constraints. -/
def eqFinset {m : ℕ} (rel : Fin m → RelOp) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ rel i = .eq

/-- Index set `{i | rel i = .le}` of inequality constraints. -/
def leFinset {m : ℕ} (rel : Fin m → RelOp) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ rel i = .le

/-- Standard-form constraint matrix `Ã` for shift and slack variables
`ỹ = (y - l, b_q - A_q y, u - y) ∈ ℝ^{n + (q + n)}`. -/
noncomputable def genLPStdMatrix {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m + n)) (Fin (n + ((leFinset rel).card + n))) ℝ :=
  let eLe := (leFinset rel).equivFin.symm
  Matrix.of <| Fin.addCases
    (fun i : Fin m ↦ Fin.addCases (fun j : Fin n ↦ A i j)
      (Fin.addCases (fun k : Fin (leFinset rel).card ↦ if (eLe k).1 = i then 1 else 0)
        (fun _ : Fin n ↦ 0)))
    (fun j : Fin n ↦ Fin.addCases (fun j' : Fin n ↦ if j' = j then 1 else 0)
      (Fin.addCases (fun _ : Fin (leFinset rel).card ↦ 0)
        (fun j' : Fin n ↦ if j' = j then 1 else 0)))

/-- Standard-form right-hand side `b̃ = (b - A l, u - l)`. -/
def genLPStdRhs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (l u : Fin n → ℝ) :
    Fin (m + n) → ℝ :=
  Fin.addCases (fun i : Fin m ↦ b i - (A *ᵥ l) i) (fun j : Fin n ↦ u j - l j)

/-- Standard-form cost vector `c̃ = (c, 0, 0)`. -/
def genLPStdCost {m n : ℕ} (rel : Fin m → RelOp) (c : Fin n → ℝ) :
    Fin (n + ((leFinset rel).card + n)) → ℝ :=
  Fin.addCases c (Fin.addCases (fun _ ↦ 0) (fun _ ↦ 0))

/-- Forward primal variable map `y ↦ ỹ = (y - l, b_q - A_q y, u - y)`. -/
noncomputable def genLPToStdPrimal {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (l u y : Fin n → ℝ) : Fin (n + ((leFinset rel).card + n)) → ℝ :=
  let eLe := (leFinset rel).equivFin.symm
  Fin.addCases (fun j ↦ y j - l j)
    (Fin.addCases (fun k ↦ b (eLe k).1 - (A *ᵥ y) (eLe k).1) (fun j ↦ u j - y j))

/-- Inverse primal variable map `ỹ ↦ y = ŷ + l`. -/
def stdPrimalToGenLP {q n : ℕ} (l : Fin n → ℝ) (yTilde : Fin (n + (q + n)) → ℝ) : Fin n → ℝ :=
  fun j ↦ yTilde (Fin.castAdd (q + n) j) + l j

private lemma sum_ite_leFinset {m : ℕ} (rel : Fin m → RelOp)
    (f : Fin (leFinset rel).card → ℝ) (i : Fin m) :
    (∑ k : Fin (leFinset rel).card,
      (if ((leFinset rel).equivFin.symm k).1 = i then (1 : ℝ) else 0) * f k) =
      if hi : i ∈ leFinset rel then f ((leFinset rel).equivFin ⟨i, hi⟩) else 0 := by
  let eLe := (leFinset rel).equivFin.symm
  split_ifs with hi
  · rw [Finset.sum_eq_single (eLe.symm ⟨i, hi⟩)]
    · simp [eLe]
    · intro k _ hk
      have hne : (eLe k).1 ≠ i := fun heq ↦ hk <| eLe.injective <| Subtype.ext <|
        heq.trans (congrArg Subtype.val (eLe.apply_symm_apply ⟨i, hi⟩)).symm
      simp [eLe, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun k _ ↦ by
      have hne : (eLe k).1 ≠ i := fun hk ↦ hi (hk ▸ (eLe k).2)
      simp [eLe, hne]

private lemma genLPStdCost_dot_any {m n : ℕ} (rel : Fin m → RelOp) (c l : Fin n → ℝ)
    (yTilde : Fin (n + ((leFinset rel).card + n)) → ℝ) :
    genLPStdCost rel c ⬝ᵥ yTilde = c ⬝ᵥ stdPrimalToGenLP l yTilde - c ⬝ᵥ l := by
  simp only [dotProduct, Fin.sum_univ_add, genLPStdCost, stdPrimalToGenLP, Fin.addCases_left,
    Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma isPrimalFeasible_stdLP_to_genLP {m n : ℕ} (rel : Fin m → RelOp)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {yTilde : Fin (n + ((leFinset rel).card + n)) → ℝ}
    (h : LinearProgramming.IsPrimalFeasible (genLPStdMatrix rel A) (genLPStdRhs A b l u) yTilde) :
    IsGenLPFeasible rel A b l u (stdPrimalToGenLP l yTilde) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := congrFun h.1 (Fin.castAdd n i)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
      Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
      add_zero, sum_ite_leFinset] at hi
    have hAy : (A *ᵥ stdPrimalToGenLP l yTilde) i =
        (∑ j : Fin n, A i j * yTilde (Fin.castAdd ((leFinset rel).card + n) j)) +
          ∑ j : Fin n, A i j * l j := by
      simp only [Matrix.mulVec, dotProduct, stdPrimalToGenLP, mul_add, Finset.sum_add_distrib]
    cases hrel : rel i
    · have hnot : i ∉ leFinset rel := by simp [leFinset, hrel]
      simp only [hnot, ↓reduceDIte, add_zero] at hi; linarith
    · have hmem : i ∈ leFinset rel := by simp [leFinset, hrel]
      simp only [hmem, ↓reduceDIte] at hi
      linarith [h.2 (Fin.natAdd n (Fin.castAdd n ((leFinset rel).equivFin ⟨i, hmem⟩)))]
  · have hj := congrFun h.1 (Fin.natAdd m j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
      Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    dsimp [stdPrimalToGenLP]
    constructor <;> [linarith [h.2 (Fin.castAdd ((leFinset rel).card + n) j)];
      linarith [h.2 (Fin.natAdd n (Fin.natAdd (leFinset rel).card j))]]

/-- Equivalence between general-form LP feasibility and standard-form LP feasibility under shift
and slack variables. -/
theorem isGenLPFeasible_iff_stdLP {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (l u y : Fin n → ℝ) :
    IsGenLPFeasible rel A b l u y ↔
      LinearProgramming.IsPrimalFeasible (genLPStdMatrix rel A) (genLPStdRhs A b l u)
        (genLPToStdPrimal rel A b l u y) := by
  let eLe := (leFinset rel).equivFin.symm
  constructor
  · intro hy
    refine ⟨?_, Fin.addCases (fun j ↦ ?_) (Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_))⟩
    · ext idx; refine idx.addCases (fun i ↦ ?_) (fun j ↦ ?_)
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
          genLPToStdPrimal, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
          Finset.sum_const_zero, add_zero, sum_ite_leFinset]
        have hsub : ∑ j : Fin n, A i j * (y j - l j) =
            (∑ j : Fin n, A i j * y j) - ∑ j : Fin n, A i j * l j := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hsub]; have hi := hy.1 i
        simp only [Matrix.mulVec, dotProduct] at hi
        cases hrel : rel i
        · have hnot : i ∉ leFinset rel := by simp [leFinset, hrel]
          rw [hrel] at hi; simp [hnot, hi]
        · have hmem : i ∈ leFinset rel := by simp [leFinset, hrel]
          simp only [hmem, ↓reduceDIte]
          have hk₀ : (eLe ((leFinset rel).equivFin ⟨i, hmem⟩)).1 = i :=
            congrArg Subtype.val (eLe.apply_symm_apply ⟨i, hmem⟩)
          dsimp only [eLe] at hk₀ ⊢; rw [hk₀]; ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
          genLPToStdPrimal, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul,
          Finset.sum_const_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]; ring
    · simp only [genLPToStdPrimal, Fin.addCases_left]; linarith [(hy.2 j).1]
    · simp only [genLPToStdPrimal, Fin.addCases_right, Fin.addCases_left]
      have hk := hy.1 (eLe k).1
      rw [(Finset.mem_filter.mp (eLe k).2).2] at hk; linarith
    · simp only [genLPToStdPrimal, Fin.addCases_right]; linarith [(hy.2 j).2]
  · intro hstd
    have h := isPrimalFeasible_stdLP_to_genLP rel hstd
    have hid : stdPrimalToGenLP l (genLPToStdPrimal rel A b l u y) = y := by
      ext j; simp [stdPrimalToGenLP, genLPToStdPrimal]
    rwa [hid] at h

/-- Equivalence between general-form LP optimality and standard-form LP optimality under shift and
slack variables. -/
theorem isGenLPOptimal_iff_stdLP {m n : ℕ} (rel : Fin m → RelOp) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c l u y : Fin n → ℝ) :
    IsGenLPOptimal rel A b c l u y ↔
      LinearProgramming.IsPrimalOptimal (genLPStdMatrix rel A) (genLPStdRhs A b l u)
        (genLPStdCost rel c) (genLPToStdPrimal rel A b l u y) := by
  have hid : ∀ v : Fin n → ℝ, stdPrimalToGenLP l (genLPToStdPrimal rel A b l u v) = v := fun v ↦ by
    ext j; simp [stdPrimalToGenLP, genLPToStdPrimal]
  constructor
  · rintro ⟨hy, hopt⟩
    refine ⟨(isGenLPFeasible_iff_stdLP rel A b l u y).mp hy, fun yTilde hyTilde ↦ ?_⟩
    rw [genLPStdCost_dot_any _ _ l, hid y, genLPStdCost_dot_any _ _ l]
    exact sub_le_sub_right (hopt _ (isPrimalFeasible_stdLP_to_genLP rel hyTilde)) _
  · rintro ⟨hstd, hopt⟩
    refine ⟨(isGenLPFeasible_iff_stdLP rel A b l u y).mpr hstd, fun y' hy' ↦ ?_⟩
    have hle := hopt _ ((isGenLPFeasible_iff_stdLP rel A b l u y').mp hy')
    rw [genLPStdCost_dot_any _ _ l, hid y, genLPStdCost_dot_any _ _ l, hid y'] at hle
    linarith

/-- Total NLP constraint count `p + (q + 2 n)` for general-form LP. -/
abbrev genLPConDim {m : ℕ} (rel : Fin m → RelOp) (n : ℕ) : ℕ :=
  (eqFinset rel).card + ((leFinset rel).card + (n + n))

lemma eqFinset_disjoint_leFinset {m : ℕ} (rel : Fin m → RelOp) :
    Disjoint (eqFinset rel) (leFinset rel) :=
  Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [eqFinset, leFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2

private lemma eqFinset_union_leFinset {m : ℕ} (rel : Fin m → RelOp) :
    eqFinset rel ∪ leFinset rel = Finset.univ := by
  ext i; simp only [Finset.mem_union, eqFinset, leFinset, Finset.mem_filter, Finset.mem_univ,
    true_and, iff_true]
  cases rel i <;> simp

private lemma sum_eqFinset_add_leFinset {m : ℕ} (rel : Fin m → RelOp) (f : Fin m → ℝ) :
    (∑ k : Fin (eqFinset rel).card, f ((eqFinset rel).equivFin.symm k).1) +
      (∑ k : Fin (leFinset rel).card, f ((leFinset rel).equivFin.symm k).1) =
      ∑ i : Fin m, f i := by
  rw [sum_equiv_finset (eqFinset rel).equivFin.symm,
    sum_equiv_finset (leFinset rel).equivFin.symm,
    ← Finset.sum_union (eqFinset_disjoint_leFinset rel), eqFinset_union_leFinset]

/-- Gradient vector `∇_y g_idx` of the `idx`-th general-form LP constraint. -/
noncomputable def genLPGradVec {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) :
    Fin (genLPConDim rel n) → EuclideanSpace ℝ (Fin n) :=
  let eEq := (eqFinset rel).equivFin.symm
  let eLe := (leFinset rel).equivFin.symm
  Fin.addCases (fun k ↦ WithLp.toLp 2 fun j ↦ w ((eEq k).1, j))
    (Fin.addCases (fun k ↦ WithLp.toLp 2 fun j ↦ w ((eLe k).1, j))
      (Fin.addCases (fun j₀ ↦ WithLp.toLp 2 fun j ↦ if j = j₀ then (-1 : ℝ) else 0)
        (fun j₀ ↦ WithLp.toLp 2 fun j ↦ if j = j₀ then (1 : ℝ) else 0)))

/-- Scalar constraint `g_idx(w, y) = ⟪genLPGradVec rel w idx, y⟫` for general-form LP. -/
noncomputable def genLPConstraint {m : ℕ} (rel : Fin m → RelOp) (n : ℕ)
    (idx : Fin (genLPConDim rel n))
    (p : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪genLPGradVec rel p.1 idx, p.2⟫_ℝ

private lemma contDiff_genLPGradVec {m n : ℕ} (rel : Fin m → RelOp)
    (idx : Fin (genLPConDim rel n)) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin m × Fin n) ↦ genLPGradVec rel w idx) := by
  refine idx.addCases (fun k ↦ ?_) (Fin.addCases (fun k ↦ ?_)
    (Fin.addCases (fun j₀ ↦ ?_) (fun j₀ ↦ ?_)))
  · simpa [genLPGradVec] using contDiff_rowProj (n := n) ((eqFinset rel).equivFin.symm k).1
  · simpa [genLPGradVec] using contDiff_rowProj (n := n) ((leFinset rel).equivFin.symm k).1
  · simpa [genLPGradVec] using (contDiff_const : ContDiff ℝ 2 _)
  · simpa [genLPGradVec] using (contDiff_const : ContDiff ℝ 2 _)

lemma contDiff_genLPConstraint {m : ℕ} (rel : Fin m → RelOp) (n : ℕ)
    (idx : Fin (genLPConDim rel n)) :
    ContDiff ℝ 2 (genLPConstraint rel n idx) :=
  contDiff_inner_fst (contDiff_genLPGradVec rel idx)

lemma nlpGradY_genLPConstraint {m n : ℕ} (rel : Fin m → RelOp)
    (idx : Fin (genLPConDim rel n))
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    nlpGradY (genLPConstraint rel n idx) w y = genLPGradVec rel w idx :=
  nlpGradY_inner_fst (contDiff_genLPGradVec rel idx) w y

/-- Stacked right-hand side vector `(b_eq, b_le, -l, u)` for general-form LP constraints. -/
noncomputable def genLPRhsVec {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (genLPConDim rel n)) :=
  let eEq := (eqFinset rel).equivFin.symm
  let eLe := (leFinset rel).equivFin.symm
  WithLp.toLp 2 <| Fin.addCases (fun k ↦ b (eEq k).1)
    (Fin.addCases (fun k ↦ b (eLe k).1)
      (Fin.addCases (fun j ↦ -l j) (fun j ↦ u j)))

private lemma norm_sq_genLPRhsVec_sub {m n : ℕ} (rel : Fin m → RelOp)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) (l₁ l₂ u₁ u₂ : EuclideanSpace ℝ (Fin n)) :
    ‖genLPRhsVec rel b₁ l₁ u₁ - genLPRhsVec rel b₂ l₂ u₂‖ ^ 2 =
      ‖b₁ - b₂‖ ^ 2 + ‖l₁ - l₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
    Fin.sum_univ_add, genLPRhsVec, Fin.addCases_left, Fin.addCases_right]
  have hb := sum_eqFinset_add_leFinset rel fun i ↦ (b₁ i - b₂ i) ^ 2
  have hl : ∑ j : Fin n, (-l₁ j - -l₂ j) ^ 2 = ∑ j : Fin n, (l₁ j - l₂ j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hl]; linarith

/-- Parameter embedding `x ↦ (c, w, uVec)` from `GenLPParam m n` into the parametric NLP
parameter space. -/
noncomputable def genLPToTheta {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m × Fin n) ×
      EuclideanSpace ℝ (Fin (genLPConDim rel n)) :=
  (genLPCost x, WithLp.toLp 2 fun p ↦ genLPMatrix x p.1 p.2,
    genLPRhsVec rel (genLPRhs x) (genLPLower x) (genLPUpper x))

lemma dist_genLPToTheta_le {m n : ℕ} (rel : Fin m → RelOp) (x₁ x₂ : GenLPParam m n) :
    dist (genLPToTheta rel x₁) (genLPToTheta rel x₂) ≤ dist x₁ x₂ := by
  have hsq := norm_sq_genLPParam_sub x₁ x₂
  have h1 : dist (genLPToTheta rel x₁).1 (genLPToTheta rel x₂).1 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]; dsimp only [genLPToTheta]
    nlinarith [norm_nonneg (genLPCost x₁ - genLPCost x₂), norm_nonneg (x₁ - x₂),
      sq_nonneg ‖(WithLp.toLp 2 fun p : Fin m × Fin n ↦
        genLPMatrix x₁ p.1 p.2 - genLPMatrix x₂ p.1 p.2 : EuclideanSpace ℝ (Fin m × Fin n))‖,
      sq_nonneg ‖genLPRhs x₁ - genLPRhs x₂‖, sq_nonneg ‖genLPLower x₁ - genLPLower x₂‖,
      sq_nonneg ‖genLPUpper x₁ - genLPUpper x₂‖]
  have h2 : dist (genLPToTheta rel x₁).2.1 (genLPToTheta rel x₂).2.1 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have heq : (genLPToTheta rel x₁).2.1 - (genLPToTheta rel x₂).2.1 =
        WithLp.toLp 2 fun p : Fin m × Fin n ↦ genLPMatrix x₁ p.1 p.2 - genLPMatrix x₂ p.1 p.2 :=
      rfl
    rw [heq]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : Fin m × Fin n ↦
        genLPMatrix x₁ p.1 p.2 - genLPMatrix x₂ p.1 p.2 : EuclideanSpace ℝ (Fin m × Fin n)),
      norm_nonneg (x₁ - x₂), sq_nonneg ‖genLPRhs x₁ - genLPRhs x₂‖,
      sq_nonneg ‖genLPCost x₁ - genLPCost x₂‖, sq_nonneg ‖genLPLower x₁ - genLPLower x₂‖,
      sq_nonneg ‖genLPUpper x₁ - genLPUpper x₂‖]
  have h3 : dist (genLPToTheta rel x₁).2.2 (genLPToTheta rel x₂).2.2 ≤ dist x₁ x₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hr := norm_sq_genLPRhsVec_sub rel (genLPRhs x₁) (genLPRhs x₂)
      (genLPLower x₁) (genLPLower x₂) (genLPUpper x₁) (genLPUpper x₂)
    dsimp only [genLPToTheta]
    nlinarith [norm_nonneg (genLPRhsVec rel (genLPRhs x₁) (genLPLower x₁) (genLPUpper x₁) -
        genLPRhsVec rel (genLPRhs x₂) (genLPLower x₂) (genLPUpper x₂)),
      norm_nonneg (x₁ - x₂),
      sq_nonneg ‖(WithLp.toLp 2 fun p : Fin m × Fin n ↦
        genLPMatrix x₁ p.1 p.2 - genLPMatrix x₂ p.1 p.2 : EuclideanSpace ℝ (Fin m × Fin n))‖,
      sq_nonneg ‖genLPCost x₁ - genLPCost x₂‖]
  exact max_le h1 (max_le h2 h3)

lemma isGenLPFeasible_iff_constraints {m n : ℕ} (rel : Fin m → RelOp)
    (x : GenLPParam m n) (y : EuclideanSpace ℝ (Fin n)) :
    let θ := genLPToTheta rel x
    IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x) (genLPLower x) (genLPUpper x) y.ofLp ↔
      (∀ idx : Fin (genLPConDim rel n), idx.val < (eqFinset rel).card →
        genLPConstraint rel n idx (θ.2.1, y) = θ.2.2 idx) ∧
      (∀ idx : Fin (genLPConDim rel n), (eqFinset rel).card ≤ idx.val →
        genLPConstraint rel n idx (θ.2.1, y) ≤ θ.2.2 idx) := by
  dsimp only
  set θ := genLPToTheta rel x
  let eEq := (eqFinset rel).equivFin.symm
  let eLe := (leFinset rel).equivFin.symm
  have hrow : ∀ i : Fin m, ⟪(WithLp.toLp 2 fun j : Fin n ↦ genLPMatrix x i j), y⟫_ℝ =
      (genLPMatrix x *ᵥ y.ofLp) i := fun i ↦ by
    simp [PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hej : ∀ (j₀ : Fin n) (a : ℝ),
      ⟪(WithLp.toLp 2 fun j : Fin n ↦ if j = j₀ then a else 0), y⟫_ℝ = a * y j₀ := fun j₀ a ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single j₀]
    · simp [mul_comm]
    · intro j _ hj; simp [hj]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro hy
    refine ⟨Fin.addCases (fun k _ ↦ ?_) (fun s hs ↦ by simp at hs),
      Fin.addCases (fun k hk ↦ absurd k.isLt (not_lt_of_ge (by simpa using hk)))
        (Fin.addCases (fun k _ ↦ ?_) (Fin.addCases (fun j _ ↦ ?_) (fun j _ ↦ ?_)))⟩
    · simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_left]
      rw [hrow]; have hk := hy.1 (eEq k).1
      rw [(Finset.mem_filter.mp (eEq k).2).2] at hk; exact hk
    · simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        Fin.addCases_left]
      rw [hrow]; have hk := hy.1 (eLe k).1
      rw [(Finset.mem_filter.mp (eLe k).2).2] at hk; exact hk
    · simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        Fin.addCases_left, hej]
      linarith [(hy.2 j).1]
    · simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        hej]
      linarith [(hy.2 j).2]
  · rintro ⟨heq_c, hle_c⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · cases hrel : rel i
      · have hmem : i ∈ eqFinset rel := by simp [eqFinset, hrel]
        let k := (eqFinset rel).equivFin ⟨i, hmem⟩
        have h1 := heq_c (Fin.castAdd _ k) k.isLt
        simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec,
          Fin.addCases_left] at h1
        rw [hrow] at h1
        have hk : (eEq k).1 = i := congrArg Subtype.val (eEq.apply_symm_apply ⟨i, hmem⟩)
        dsimp only [eEq] at hk; rw [hk] at h1; exact h1
      · have hmem : i ∈ leFinset rel := by simp [leFinset, hrel]
        let k := (leFinset rel).equivFin ⟨i, hmem⟩
        have h1 := hle_c (Fin.natAdd _ (Fin.castAdd _ k)) (Nat.le_add_right _ _)
        simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_right,
          Fin.addCases_left] at h1
        rw [hrow] at h1
        have hk : (eLe k).1 = i := congrArg Subtype.val (eLe.apply_symm_apply ⟨i, hmem⟩)
        dsimp only [eLe] at hk; rw [hk] at h1; exact h1
    · have hlow := hle_c (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd n j))) (Nat.le_add_right _ _)
      have hup := hle_c (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd n j))) (Nat.le_add_right _ _)
      simp only [genLPConstraint, genLPGradVec, θ, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        Fin.addCases_left, hej] at hlow hup
      constructor <;> linarith

private lemma eq_genLPToStdPrimal_of_isPrimalFeasible {m n : ℕ} (rel : Fin m → RelOp)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {yTilde : Fin (n + ((leFinset rel).card + n)) → ℝ}
    (h : LinearProgramming.IsPrimalFeasible (genLPStdMatrix rel A) (genLPStdRhs A b l u) yTilde) :
    yTilde = genLPToStdPrimal rel A b l u (stdPrimalToGenLP l yTilde) := by
  let eLe := (leFinset rel).equivFin.symm
  ext col
  refine col.addCases (fun j ↦ by simp [genLPToStdPrimal, stdPrimalToGenLP])
    (Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_))
  · have hi := congrFun h.1 (Fin.castAdd n (eLe k).1)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
      Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
      add_zero, sum_ite_leFinset, (eLe k).2, ↓reduceDIte] at hi
    have hk : (leFinset rel).equivFin ⟨(eLe k).1, (eLe k).2⟩ = k := eLe.symm_apply_apply k
    rw [hk] at hi
    simp only [genLPToStdPrimal, Fin.addCases_right, Fin.addCases_left, Matrix.mulVec, dotProduct,
      stdPrimalToGenLP, mul_add, Finset.sum_add_distrib]
    dsimp only [eLe] at hi ⊢; linarith
  · have hj := congrFun h.1 (Fin.natAdd m j)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, genLPStdMatrix, genLPStdRhs,
      Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    simp only [genLPToStdPrimal, Fin.addCases_right, stdPrimalToGenLP]; linarith

lemma exists_genLP_kkt_of_feasible {m n : ℕ} (rel : Fin m → RelOp) {x : GenLPParam m n}
    (hfeas : ∃ y : Fin n → ℝ, IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x)
      (genLPLower x) (genLPUpper x) y) :
    ∃ (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin (genLPConDim rel n))),
      IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel n)
        (genLPToTheta rel x).1 (genLPToTheta rel x).2.1 (genLPToTheta rel x).2.2 y lam := by
  set A := genLPMatrix x; set b := genLPRhs x; set c := genLPCost x
  set l := genLPLower x; set u := genLPUpper x
  obtain ⟨y₀, hy₀⟩ := hfeas
  have hstd_feas : ∃ yT, LinearProgramming.IsPrimalFeasible
      (genLPStdMatrix rel A) (genLPStdRhs A b l u) yT :=
    ⟨_, (isGenLPFeasible_iff_stdLP rel A b l u y₀).mp hy₀⟩
  obtain ⟨LB, hLB⟩ := genLP_bddBelow rel A b c l u
  have hstd_bdd : BddBelow ((genLPStdCost rel c ⬝ᵥ ·) ''
      {yT | LinearProgramming.IsPrimalFeasible (genLPStdMatrix rel A) (genLPStdRhs A b l u) yT}) :=
    ⟨LB - c.ofLp ⬝ᵥ l.ofLp, by
      rintro _ ⟨yT, hyT, rfl⟩; dsimp only; rw [genLPStdCost_dot_any _ _ l]
      exact sub_le_sub_right (hLB ⟨_, isPrimalFeasible_stdLP_to_genLP rel hyT, rfl⟩) _⟩
  obtain ⟨yT, zT, hyT_opt, hzT_opt, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hstd_feas hstd_bdd
  let yStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (stdPrimalToGenLP l yT)
  have hyStar_feas : IsGenLPFeasible rel A b l u yStar.ofLp :=
    isPrimalFeasible_stdLP_to_genLP rel hyT_opt.1
  have hyT_eq : yT = genLPToStdPrimal rel A b l u yStar.ofLp :=
    eq_genLPToStdPrimal_of_isPrimalFeasible rel hyT_opt.1
  let sT := LinearProgramming.dualSlack (genLPStdMatrix rel A) (genLPStdCost rel c) zT
  have hsT_nn : ∀ col, 0 ≤ sT col := fun col ↦ hzT_opt.1.dualSlack_nonneg col
  have hcs : ∀ col, sT col * yT col = 0 :=
    (LinearProgramming.complementary_slackness_iff hyT_opt.1 hzT_opt.1).mp hEq
  let zA : Fin m → ℝ := fun i ↦ zT (Fin.castAdd n i)
  let zu : Fin n → ℝ := fun j ↦ zT (Fin.natAdd m j)
  let eEq := (eqFinset rel).equivFin.symm
  let eLe := (leFinset rel).equivFin.symm
  have hsT_1 : ∀ j : Fin n, sT (Fin.castAdd ((leFinset rel).card + n) j) =
      c j - (Aᵀ *ᵥ zA) j - zu j := fun j ↦ by
    simp only [sT, LinearProgramming.dualSlack_apply, genLPStdCost, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_add, genLPStdMatrix, Matrix.of_apply, Fin.addCases_left,
      Fin.addCases_right, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]; ring
  have hsT_2 : ∀ k : Fin (leFinset rel).card,
      sT (Fin.natAdd n (Fin.castAdd n k)) = -zA (eLe k).1 := fun k ↦ by
    simp only [sT, LinearProgramming.dualSlack_apply, genLPStdCost, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_add, genLPStdMatrix, Matrix.of_apply, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero, zero_sub]
    congr 1; rw [Finset.sum_eq_single (eLe k).1]
    · dsimp only [eLe]; simp [zA]
    · intro i _ hi; have hne : (eLe k).1 ≠ i := hi.symm; dsimp only [eLe] at hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsT_3 : ∀ j : Fin n, sT (Fin.natAdd n (Fin.natAdd (leFinset rel).card j)) = -zu j :=
    fun j ↦ by
      simp only [sT, LinearProgramming.dualSlack_apply, genLPStdCost, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_add, genLPStdMatrix, Matrix.of_apply,
        Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add,
        zero_sub, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, zu]
  let lam : EuclideanSpace ℝ (Fin (genLPConDim rel n)) := WithLp.toLp 2 <|
    Fin.addCases (fun k ↦ -zA (eEq k).1)
      (Fin.addCases (fun k ↦ -zA (eLe k).1)
        (Fin.addCases (fun j ↦ sT (Fin.castAdd ((leFinset rel).card + n) j))
          (fun j ↦ -zu j)))
  obtain ⟨hcon_eq, hcon_le⟩ := (isGenLPFeasible_iff_constraints rel x yStar).mp hyStar_feas
  refine ⟨yStar, lam, ?_, hcon_eq, ?_⟩
  · apply WithLp.ofLp_injective 2; ext j
    rw [nlpGradY_zero, add_zero]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply,
      nlpGradY_genLPConstraint, Fin.sum_univ_add, lam, genLPGradVec, genLPToTheta,
      Fin.addCases_left, Fin.addCases_right, mul_ite, mul_neg, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsumA : (∑ k : Fin (eqFinset rel).card, -zA (eEq k).1 * A (eEq k).1 j) +
        (∑ k : Fin (leFinset rel).card, -zA (eLe k).1 * A (eLe k).1 j) = -((Aᵀ *ᵥ zA) j) := by
      have h := sum_eqFinset_add_leFinset rel fun i ↦ -zA i * A i j
      dsimp only [eEq, eLe]
      rw [h, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    dsimp only [eEq, eLe, A, c] at hsumA hsT_1 ⊢
    linarith [hsT_1 j]
  · refine Fin.addCases (fun k hk ↦ absurd k.isLt (not_lt_of_ge (by simpa using hk)))
      (Fin.addCases (fun k hk ↦ ⟨hcon_le _ hk, ?_, ?_⟩)
        (Fin.addCases (fun j hj ↦ ⟨hcon_le _ hj, ?_, ?_⟩)
          (fun j hj ↦ ⟨hcon_le _ hj, ?_, ?_⟩)))
    · simp only [lam, Fin.addCases_right, Fin.addCases_left, ← hsT_2 k]; exact hsT_nn _
    · have hc2 := hcs (Fin.natAdd n (Fin.castAdd n k))
      rw [hyT_eq, hsT_2 k] at hc2
      simp only [genLPToStdPrimal, Fin.addCases_right, Fin.addCases_left] at hc2
      simp only [lam, genLPConstraint, genLPGradVec, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        Fin.addCases_left, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
      have hAy : ∑ j : Fin n, yStar j * A (eLe k).1 j = (A *ᵥ yStar.ofLp) (eLe k).1 := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hAy]; dsimp only [eLe, A, b] at hc2 ⊢; linarith
    · simp only [lam, Fin.addCases_right, Fin.addCases_left]; exact hsT_nn _
    · have hc1 := hcs (Fin.castAdd ((leFinset rel).card + n) j)
      rw [hyT_eq] at hc1; simp only [genLPToStdPrimal, Fin.addCases_left] at hc1
      simp only [lam, genLPConstraint, genLPGradVec, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        Fin.addCases_left, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_ite,
        mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [l] at hc1 ⊢; linarith
    · simp only [lam, Fin.addCases_right, ← hsT_3 j]; exact hsT_nn _
    · have hc3 := hcs (Fin.natAdd n (Fin.natAdd (leFinset rel).card j))
      rw [hyT_eq, hsT_3 j] at hc3; simp only [genLPToStdPrimal, Fin.addCases_right] at hc3
      simp only [lam, genLPConstraint, genLPGradVec, genLPToTheta, genLPRhsVec, Fin.addCases_right,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [u] at hc3 ⊢; linarith

lemma isGenLPOptimal_of_isNLPKKTPoint {m n : ℕ} (rel : Fin m → RelOp) {x : GenLPParam m n}
    {y : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin (genLPConDim rel n))}
    (hk : IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel n)
      (genLPToTheta rel x).1 (genLPToTheta rel x).2.1 (genLPToTheta rel x).2.2 y lam) :
    IsGenLPOptimal rel (genLPMatrix x) (genLPRhs x) (genLPCost x)
      (genLPLower x) (genLPUpper x) y.ofLp ∧
    ∀ y' : EuclideanSpace ℝ (Fin n),
      IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x) (genLPLower x) (genLPUpper x) y'.ofLp →
      ∀ idx : Fin (genLPConDim rel n),
        lam idx * ⟪genLPGradVec rel (genLPToTheta rel x).2.1 idx, y' - y⟫_ℝ ≤ 0 := by
  set θ := genLPToTheta rel x
  have hy_feas : IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x)
      (genLPLower x) (genLPUpper x) y.ofLp :=
    (isGenLPFeasible_iff_constraints rel x y).mpr
      ⟨hk.2.1, fun idx hge ↦ (hk.2.2 idx hge).1⟩
  have hterm_le : ∀ y' : EuclideanSpace ℝ (Fin n),
      IsGenLPFeasible rel (genLPMatrix x) (genLPRhs x) (genLPLower x) (genLPUpper x) y'.ofLp →
      ∀ idx : Fin (genLPConDim rel n),
        lam idx * ⟪genLPGradVec rel θ.2.1 idx, y' - y⟫_ℝ ≤ 0 := by
    intro y' hy' idx
    obtain ⟨hy'_eq, hy'_le⟩ := (isGenLPFeasible_iff_constraints rel x y').mp hy'
    rw [inner_sub_right]
    by_cases hlt : idx.val < (eqFinset rel).card
    · have h1 := hy'_eq idx hlt; have h2 := hk.2.1 idx hlt
      simp only [genLPConstraint] at h1 h2; rw [h1, h2, sub_self, mul_zero]
    · obtain ⟨_, hlam_nn, hcs⟩ := hk.2.2 idx (not_lt.mp hlt)
      have h1 := hy'_le idx (not_lt.mp hlt)
      simp only [genLPConstraint] at h1 hcs; nlinarith
  refine ⟨⟨hy_feas, fun y' hy' ↦ ?_⟩, hterm_le⟩
  let y'E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y'
  have hst := congrArg (fun u ↦ ⟪u, y'E - y⟫_ℝ) hk.1
  rw [nlpGradY_zero, add_zero, inner_zero_left, inner_add_left, sum_inner] at hst
  have hsum_le : ∑ idx : Fin (genLPConDim rel n),
      ⟪lam idx • nlpGradY (genLPConstraint rel n idx) θ.2.1 y, y'E - y⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun idx _ ↦ by
      rw [real_inner_smul_left, nlpGradY_genLPConstraint]
      exact hterm_le y'E hy' idx
  have hc_ge : 0 ≤ ⟪θ.1, y'E - y⟫_ℝ := by linarith
  rw [inner_sub_right] at hc_ge
  have hdot : ∀ v : EuclideanSpace ℝ (Fin n), ⟪θ.1, v⟫_ℝ = (genLPCost x).ofLp ⬝ᵥ v.ofLp :=
    fun v ↦ by simp [θ, genLPToTheta, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hdot, hdot] at hc_ge; linarith

/-- Regular subset `X_sub ⊆ genLPFeasibleBoundedSet rel` for general-form LP: when
`n ≤ |eqFinset rel|`, full column rank `n` of the equality submatrix; when `|eqFinset rel| < n`,
existence of a nondegenerate strictly complementary KKT point with `n` linearly independent
strongly active constraint gradients. -/
def genLPRegularSet {m n : ℕ} (rel : Fin m → RelOp) : Set (GenLPParam m n) :=
  if n ≤ (eqFinset rel).card then
    {x ∈ genLPFeasibleBoundedSet rel |
      LinearIndependent ℝ (fun j : Fin n ↦ fun k : ↥(eqFinset rel) ↦ genLPMatrix x k.1 j)}
  else
    {x ∈ genLPFeasibleBoundedSet rel |
      ∃ (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin (genLPConDim rel n))),
        let θ := genLPToTheta rel x
        IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel n)
          θ.1 θ.2.1 θ.2.2 y lam ∧
        nlpActiveI2 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam = ∅ ∧
        (nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam).card = n ∧
        LinearIndependent ℝ
          (fun i : ↥(nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n)
              θ.2.1 θ.2.2 y lam) ↦ genLPGradVec rel θ.2.1 i.1)}

lemma continuous_mkGenLPParam {m n : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mkGenLPParam (Matrix.of fun i j ↦ q.1 (i, j)) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let L : (EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      GenLPParam m n :=
    { toFun := fun q ↦ mkGenLPParam (Matrix.of fun i j ↦ q.1 (i, j))
        q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
      map_add' := fun q₁ q₂ ↦ by
        apply WithLp.ofLp_injective 2; ext k; simp only [mkGenLPParam, PiLp.add_apply]
        rcases (genLPIdxEquiv m n).symm k with ⟨i, j⟩ | i | j | j | j <;> simp
      map_smul' := fun r q ↦ by
        apply WithLp.ofLp_injective 2; ext k
        simp only [mkGenLPParam, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rcases (genLPIdxEquiv m n).symm k with ⟨i, j⟩ | i | j | j | j <;> simp }
  exact L.toContinuousLinearMap.continuous

lemma mkGenLPParam_self {m n : ℕ} (x : GenLPParam m n) :
    mkGenLPParam (genLPMatrix x) (genLPRhs x) (genLPCost x) (genLPLower x) (genLPUpper x) =
      x := by
  apply WithLp.ofLp_injective 2; ext k
  simp only [mkGenLPParam, genLPMatrix, Matrix.of_apply, genLPRhs, genLPCost, genLPLower,
    genLPUpper]
  generalize h : (genLPIdxEquiv m n).symm k = idx
  have hk : genLPIdxEquiv m n idx = k :=
    (congrArg (genLPIdxEquiv m n) h.symm).trans ((genLPIdxEquiv m n).apply_symm_apply k)
  rcases idx with ⟨i, j⟩ | i | j | j | j <;> simp [hk]

lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {k : ℕ}
    {f : Fin k → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin k, f i x) := by
  suffices ∀ s : Finset (Fin k), Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

lemma mem_leFinset_of_notMem_eqFinset {m : ℕ} {rel : Fin m → RelOp} {i : Fin m}
    (hi : i ∉ eqFinset rel) : i ∈ leFinset rel := by
  cases hrel : rel i <;> simp [eqFinset, leFinset, hrel] at hi ⊢


lemma genLPMatrix_apply {m n : ℕ} (x : GenLPParam m n) (i : Fin m) (j : Fin n) :
    genLPMatrix x i j = x (genLPIdxEquiv m n (Sum.inl (i, j))) := rfl

@[simp]
lemma mem_eqFinset_iff {m : ℕ} {rel : Fin m → RelOp} {i : Fin m} :
    i ∈ eqFinset rel ↔ rel i = .eq := by simp [eqFinset]

@[simp]
lemma mem_leFinset_iff {m : ℕ} {rel : Fin m → RelOp} {i : Fin m} :
    i ∈ leFinset rel ↔ rel i = .le := by simp [leFinset]

@[simp]
lemma genLPGradVec_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (k : Fin (eqFinset rel).card) :
    genLPGradVec rel w (Fin.castAdd ((leFinset rel).card + (n + n)) k) =
      WithLp.toLp 2 fun j ↦ w (((eqFinset rel).equivFin.symm k).1, j) := by
  simp [genLPGradVec]

@[simp]
lemma genLPGradVec_natAdd_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (k : Fin (leFinset rel).card) :
    genLPGradVec rel w (Fin.natAdd (eqFinset rel).card (Fin.castAdd (n + n) k)) =
      WithLp.toLp 2 fun j ↦ w (((leFinset rel).equivFin.symm k).1, j) := by
  simp [genLPGradVec]

@[simp]
lemma genLPGradVec_natAdd_natAdd_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (j₀ : Fin n) :
    genLPGradVec rel w
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.castAdd n j₀))) =
      WithLp.toLp 2 fun j ↦ if j = j₀ then (-1 : ℝ) else 0 := by
  simp [genLPGradVec]

lemma genLPGradVec_natAdd_natAdd_natAdd {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (j₀ : Fin n) :
    genLPGradVec rel w
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.natAdd n j₀))) =
      WithLp.toLp 2 fun j ↦ if j = j₀ then (1 : ℝ) else 0 := by
  simp only [genLPGradVec, Fin.addCases_right]

@[simp]
lemma genLPGradVec_natAdd_natAdd_addNat {m n : ℕ} (rel : Fin m → RelOp)
    (w : EuclideanSpace ℝ (Fin m × Fin n)) (j₀ : Fin n) :
    genLPGradVec rel w
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (j₀.addNat n))) =
      WithLp.toLp 2 fun j ↦ if j = j₀ then (1 : ℝ) else 0 := by
  rw [← Fin.natAdd_eq_addNat, genLPGradVec_natAdd_natAdd_natAdd]

lemma genLPGradVec_congr_of_ge {m n : ℕ} (rel : Fin m → RelOp)
    {w₁ w₂ : EuclideanSpace ℝ (Fin m × Fin n)} {idx : Fin (genLPConDim rel n)}
    (hge : (eqFinset rel).card ≤ idx.val)
    (hw : ∀ i ∉ eqFinset rel, ∀ j : Fin n, w₁ (i, j) = w₂ (i, j)) :
    genLPGradVec rel w₁ idx = genLPGradVec rel w₂ idx := by
  revert hge
  refine idx.addCases (fun k hk ↦ absurd k.isLt (not_lt_of_ge (by simpa using hk)))
    (Fin.addCases (fun k _ ↦ ?_) (Fin.addCases (fun _ _ ↦ ?_) (fun _ _ ↦ ?_)))
  · simp only [genLPGradVec_natAdd_castAdd]
    apply WithLp.ofLp_injective 2; ext j
    exact hw _ (Finset.disjoint_right.mp (eqFinset_disjoint_leFinset rel)
      ((leFinset rel).equivFin.symm k).2) j
  · simp only [genLPGradVec_natAdd_natAdd_castAdd]
  · simp only [genLPGradVec_natAdd_natAdd_natAdd]

@[simp]
lemma genLPConstraint_apply {m : ℕ} (rel : Fin m → RelOp) (n : ℕ)
    (idx : Fin (genLPConDim rel n))
    (p : EuclideanSpace ℝ (Fin m × Fin n) × EuclideanSpace ℝ (Fin n)) :
    genLPConstraint rel n idx p = ⟪genLPGradVec rel p.1 idx, p.2⟫_ℝ := rfl

@[simp]
lemma genLPRhsVec_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n))
    (k : Fin (eqFinset rel).card) :
    genLPRhsVec rel b l u (Fin.castAdd ((leFinset rel).card + (n + n)) k) =
      b ((eqFinset rel).equivFin.symm k).1 := by
  simp [genLPRhsVec]

@[simp]
lemma genLPRhsVec_natAdd_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n))
    (k : Fin (leFinset rel).card) :
    genLPRhsVec rel b l u (Fin.natAdd (eqFinset rel).card (Fin.castAdd (n + n) k)) =
      b ((leFinset rel).equivFin.symm k).1 := by
  simp [genLPRhsVec]

@[simp]
lemma genLPRhsVec_natAdd_natAdd_castAdd {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    genLPRhsVec rel b l u
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.castAdd n j))) =
      -l j := by
  simp [genLPRhsVec]

lemma genLPRhsVec_natAdd_natAdd_natAdd {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    genLPRhsVec rel b l u
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (Fin.natAdd n j))) =
      u j := by
  simp only [genLPRhsVec, Fin.addCases_right]

@[simp]
lemma genLPRhsVec_natAdd_natAdd_addNat {m n : ℕ} (rel : Fin m → RelOp)
    (b : EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    genLPRhsVec rel b l u
        (Fin.natAdd (eqFinset rel).card (Fin.natAdd (leFinset rel).card (j.addNat n))) =
      u j := by
  rw [← Fin.natAdd_eq_addNat, genLPRhsVec_natAdd_natAdd_natAdd]

@[simp]
lemma genLPToTheta_fst {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) :
    (genLPToTheta rel x).1 = genLPCost x := rfl

@[simp]
lemma genLPToTheta_snd_fst {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) :
    (genLPToTheta rel x).2.1 = WithLp.toLp 2 fun p ↦ genLPMatrix x p.1 p.2 := rfl

@[simp]
lemma genLPToTheta_snd_snd {m n : ℕ} (rel : Fin m → RelOp) (x : GenLPParam m n) :
    (genLPToTheta rel x).2.2 = genLPRhsVec rel (genLPRhs x) (genLPLower x) (genLPUpper x) := rfl

lemma genLPRegularSet_eq_of_le {m n : ℕ} (rel : Fin m → RelOp)
    (h : n ≤ (eqFinset rel).card) :
    genLPRegularSet (m := m) (n := n) rel =
      {x ∈ genLPFeasibleBoundedSet rel |
        LinearIndependent ℝ (fun j : Fin n ↦ fun k : ↥(eqFinset rel) ↦ genLPMatrix x k.1 j)} :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'

lemma genLPRegularSet_eq_of_not_le {m n : ℕ} (rel : Fin m → RelOp)
    (h : ¬ n ≤ (eqFinset rel).card) :
    genLPRegularSet (m := m) (n := n) rel =
      {x ∈ genLPFeasibleBoundedSet rel |
        ∃ (y : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin (genLPConDim rel n))),
          let θ := genLPToTheta rel x
          IsNLPKKTPoint (eqFinset rel).card (fun _ ↦ 0) (genLPConstraint rel n)
            θ.1 θ.2.1 θ.2.2 y lam ∧
          nlpActiveI2 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam = ∅ ∧
          (nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n) θ.2.1 θ.2.2 y lam).card = n ∧
          LinearIndependent ℝ
            (fun i : ↥(nlpActiveI1 (eqFinset rel).card (genLPConstraint rel n)
                θ.2.1 θ.2.2 y lam) ↦ genLPGradVec rel θ.2.1 i.1)} :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h' h

end GeneralFormLP

end Papers.arxiv_2510_03638
