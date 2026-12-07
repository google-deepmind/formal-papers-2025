module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Çördük, Piotr Sielski,
   Alice Boucher, and Kumar Aatish, "GPU-Accelerated Primal Heuristics for Mixed
   Integer Programming", arXiv:2510.20499 (v2), https://arxiv.org/abs/2510.20499v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Mixed-Integer Linear Programs, Constraint Activities, and Primal Gap

This module formalizes the foundational mathematical objects, polyhedral bridges, constraint
activity bounds, evaluation metrics, and a concrete mixed-integer benchmark instance for
GPU-accelerated primal heuristics in mixed-integer linear programming:

- Canonical mixed-integer linear programs (`MixedIntegerLinearProgram`) separating integer
  variables `x : ι₁ → ℝ` and continuous variables `y : ι₂ → ℝ`, together with linear objective
  evaluation, constraint left-hand sides, LP relaxation feasibility and convexity, absolute
  feasibility tolerances, mixed-integer feasibility, combined `(ι₁ ⊕ ι₂)` matrix/polyhedron
  presentations, branch-and-cut dual-bound fathoming, and continuous LP polishing.
- Minimal and maximal linear constraint activities (`minActivity`, `maxActivity`) over coordinate
  boxes `Set.Icc l u`, positive/negative coefficient decompositions, matrix-negation dualities,
  single-coordinate residual bounds for bound propagation, explicit box-attaining vectors
  (`minActivityAttainer`, `maxActivityAttainer`), sub-box monotonicity, early infeasibility
  certificates, and constraint redundancy criteria.
- The MIPLIB2017 primal gap metric (`primalGap`) in `[0, 1]`, sharpness of the opposite-sign guard
  `zObj * zOpt < 0`, zero characterization, symmetry, nonzero scale invariance, and monotonicity
  along objective improvements.
- A concrete 3-integer, 2-continuous, 3-constraint problem (`benchmarkMILP`) with verified
  all-zero, suboptimal, and globally optimal mixed-integer solutions, exact LP relaxation optimum
  exhibiting a strict integrality gap, and primal gap progression from `1` to `1 / 9` to `0`.

## Main declarations

- `Optimization.MixedIntegerLinearProgram`: canonical MILP problem data with integer block `A`,
  continuous block `B`, objective vectors `c`, `d`, right-hand side `g`, and variable boxes
  `[lInt, uInt]`, `[lCont, uCont]`.
- `Optimization.MixedIntegerLinearProgram.obj`,
  `Optimization.MixedIntegerLinearProgram.constraintLHS`,
  `Optimization.MixedIntegerLinearProgram.IsLPFeasible`,
  `Optimization.MixedIntegerLinearProgram.lpFeasibleSet`,
  `Optimization.MixedIntegerLinearProgram.IsToleranceFeasible`,
  `Optimization.MixedIntegerLinearProgram.IsMILPFeasible`,
  `Optimization.MixedIntegerLinearProgram.milpFeasibleSet`: objective, constraint evaluation,
  convex LP relaxation, tolerance-relaxed feasibility, and mixed-integer feasibility.
- `Optimization.MixedIntegerLinearProgram.combinedMatrix`,
  `Optimization.MixedIntegerLinearProgram.isLPFeasible_iff_mem_halfspacePolyhedron`,
  `Optimization.MixedIntegerLinearProgram.isMILPFeasible_iff_mem_mixedIntPoints`: bridges to
  `Matrix.halfspacePolyhedron` and `mixedIntPoints` on `ι₁ ⊕ ι₂ → ℝ`.
- `Optimization.MixedIntegerLinearProgram.lpLowerBound_le_of_isMILPFeasible`,
  `Optimization.MixedIntegerLinearProgram.fathom_branch_of_dualBound_ge_incumbent`,
  `Optimization.MixedIntegerLinearProgram.isMILPFeasible_of_lpPolish`: LP relaxation lower bounds,
  branch-and-cut dual-bound fathoming, and continuous LP polishing.
- `Optimization.minActivity`, `Optimization.maxActivity`, `Optimization.minActivityAttainer`,
  `Optimization.maxActivityAttainer`: minimal and maximal constraint activities over boxes, their
  exact box attainers, coordinate residual inequalities, monotonicity, infeasibility, and
  redundancy certificates.
- `Optimization.primalGap`: MIPLIB2017 primal gap metric and its range, zero, symmetry, scaling,
  and monotonicity properties.
- `Optimization.benchmarkMILP`: concrete mixed-integer benchmark instance with proved global MILP
  optimum `-9`, exact LP relaxation optimum `-19 / 2`, and primal gap progression.

## Source correspondence

Formalizes foundational definitions and evaluation metrics from
`main.tex` (`arXiv:2510.20499v2`):

- Section 1, lines 109–120 (MILP formulation and branch-and-cut fathoming):
  `Optimization.MixedIntegerLinearProgram`, `Optimization.MixedIntegerLinearProgram.obj`,
  `Optimization.MixedIntegerLinearProgram.constraintLHS`,
  `Optimization.MixedIntegerLinearProgram.IsLPFeasible`,
  `Optimization.MixedIntegerLinearProgram.IsMILPFeasible`,
  `Optimization.MixedIntegerLinearProgram.lpLowerBound_le_of_isMILPFeasible`,
  `Optimization.MixedIntegerLinearProgram.fathom_branch_of_dualBound_ge_incumbent`.
- Section 2.1, lines 132–138 (minimal and maximal constraint activities on variable boxes):
  `Optimization.minActivity`, `Optimization.maxActivity`,
  `Optimization.minActivity_eq_sum_pos_add_sum_neg`,
  `Optimization.maxActivity_eq_sum_pos_add_sum_neg`,
  `Optimization.minActivity_sub_term_le_sum_erase`,
  `Optimization.mul_le_sub_minActivity_add_of_pos`,
  `Optimization.mul_le_sub_minActivity_add_of_neg`,
  `Optimization.minActivity_le_mulVec`, `Optimization.mulVec_le_maxActivity`,
  `Optimization.not_exists_mem_Icc_mulVec_le_of_lt_minActivity`.
- Section 2.3 & Appendix, lines 177, 319 (LP
  polishing for continuous variables):
  `Optimization.MixedIntegerLinearProgram.isMILPFeasible_of_lpPolish`.
- Section 3, lines 232–241 (absolute feasibility tolerance and
  MIPLIB2017 primal gap):
  `Optimization.MixedIntegerLinearProgram.IsToleranceFeasible`, `Optimization.primalGap`,
  `Optimization.primalGap_nonneg`, `Optimization.primalGap_le_one`,
  `Optimization.one_lt_abs_sub_div_max_of_mul_neg`, `Optimization.primalGap_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### Canonical mixed-integer linear programming formulation -/

/-- Canonical mixed-integer linear programming (MILP) problem
$$\min \; c^\top x + d^\top y \quad \text{s.t.} \quad A x + B y \le g,\;
  x \in [l_{\mathrm{int}}, u_{\mathrm{int}}] \cap \mathbb{Z}^{\iota_1},\;
  y \in [l_{\mathrm{cont}}, u_{\mathrm{cont}}],$$
indexed by constraint rows `κ`, integer variable coordinates `ι₁`, and continuous variable
coordinates `ι₂`. -/
@[ext]
structure MixedIntegerLinearProgram (κ ι₁ ι₂ : Type*) where
  /-- Objective cost vector on the integer variables `x : ι₁ → ℝ`. -/
  c : ι₁ → ℝ
  /-- Objective cost vector on the continuous variables `y : ι₂ → ℝ`. -/
  d : ι₂ → ℝ
  /-- Constraint matrix block multiplying the integer variables `x : ι₁ → ℝ`. -/
  A : Matrix κ ι₁ ℝ
  /-- Constraint matrix block multiplying the continuous variables `y : ι₂ → ℝ`. -/
  B : Matrix κ ι₂ ℝ
  /-- Constraint right-hand side vector `g : κ → ℝ`. -/
  g : κ → ℝ
  /-- Lower bound vector on the integer variables `x : ι₁ → ℝ`. -/
  lInt : ι₁ → ℝ
  /-- Upper bound vector on the integer variables `x : ι₁ → ℝ`. -/
  uInt : ι₁ → ℝ
  /-- Lower bound vector on the continuous variables `y : ι₂ → ℝ`. -/
  lCont : ι₂ → ℝ
  /-- Upper bound vector on the continuous variables `y : ι₂ → ℝ`. -/
  uCont : ι₂ → ℝ

namespace MixedIntegerLinearProgram

section Basic

variable {κ ι₁ ι₂ : Type*}

/-- Combined constraint matrix `[A | B] : Matrix κ (ι₁ ⊕ ι₂) ℝ` acting on `ι₁ ⊕ ι₂ → ℝ`. -/
def combinedMatrix (P : MixedIntegerLinearProgram κ ι₁ ι₂) : Matrix κ (ι₁ ⊕ ι₂) ℝ :=
  Matrix.of fun k s ↦ Sum.elim (P.A k) (P.B k) s

/-- Definitional equality for `MixedIntegerLinearProgram.combinedMatrix`. -/
lemma combinedMatrix_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.combinedMatrix = Matrix.of fun k s ↦ Sum.elim (P.A k) (P.B k) s := rfl

/-- Evaluating `P.combinedMatrix` on an integer-variable column `Sum.inl i` yields `P.A k i`. -/
@[simp, grind =]
lemma combinedMatrix_inl (P : MixedIntegerLinearProgram κ ι₁ ι₂) (k : κ) (i : ι₁) :
    P.combinedMatrix k (Sum.inl i) = P.A k i := rfl

/-- Evaluating `P.combinedMatrix` on a continuous-variable column `Sum.inr j` yields `P.B k j`. -/
@[simp, grind =]
lemma combinedMatrix_inr (P : MixedIntegerLinearProgram κ ι₁ ι₂) (k : κ) (j : ι₂) :
    P.combinedMatrix k (Sum.inr j) = P.B k j := rfl

/-- Combined lower bound vector `Sum.elim P.lInt P.lCont : ι₁ ⊕ ι₂ → ℝ`. -/
def combinedLower (P : MixedIntegerLinearProgram κ ι₁ ι₂) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim P.lInt P.lCont

/-- Definitional equality for `MixedIntegerLinearProgram.combinedLower`. -/
lemma combinedLower_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.combinedLower = Sum.elim P.lInt P.lCont := rfl

/-- Evaluating `P.combinedLower` on `Sum.inl i` yields `P.lInt i`. -/
@[simp, grind =]
lemma combinedLower_inl (P : MixedIntegerLinearProgram κ ι₁ ι₂) (i : ι₁) :
    P.combinedLower (Sum.inl i) = P.lInt i := rfl

/-- Evaluating `P.combinedLower` on `Sum.inr j` yields `P.lCont j`. -/
@[simp, grind =]
lemma combinedLower_inr (P : MixedIntegerLinearProgram κ ι₁ ι₂) (j : ι₂) :
    P.combinedLower (Sum.inr j) = P.lCont j := rfl

/-- Combined upper bound vector `Sum.elim P.uInt P.uCont : ι₁ ⊕ ι₂ → ℝ`. -/
def combinedUpper (P : MixedIntegerLinearProgram κ ι₁ ι₂) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim P.uInt P.uCont

/-- Definitional equality for `MixedIntegerLinearProgram.combinedUpper`. -/
lemma combinedUpper_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.combinedUpper = Sum.elim P.uInt P.uCont := rfl

/-- Evaluating `P.combinedUpper` on `Sum.inl i` yields `P.uInt i`. -/
@[simp, grind =]
lemma combinedUpper_inl (P : MixedIntegerLinearProgram κ ι₁ ι₂) (i : ι₁) :
    P.combinedUpper (Sum.inl i) = P.uInt i := rfl

/-- Evaluating `P.combinedUpper` on `Sum.inr j` yields `P.uCont j`. -/
@[simp, grind =]
lemma combinedUpper_inr (P : MixedIntegerLinearProgram κ ι₁ ι₂) (j : ι₂) :
    P.combinedUpper (Sum.inr j) = P.uCont j := rfl

/-- Combined objective cost vector `Sum.elim P.c P.d : ι₁ ⊕ ι₂ → ℝ`. -/
def combinedObj (P : MixedIntegerLinearProgram κ ι₁ ι₂) : ι₁ ⊕ ι₂ → ℝ :=
  Sum.elim P.c P.d

/-- Definitional equality for `MixedIntegerLinearProgram.combinedObj`. -/
lemma combinedObj_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.combinedObj = Sum.elim P.c P.d := rfl

/-- Evaluating `P.combinedObj` on `Sum.inl i` yields `P.c i`. -/
@[simp, grind =]
lemma combinedObj_inl (P : MixedIntegerLinearProgram κ ι₁ ι₂) (i : ι₁) :
    P.combinedObj (Sum.inl i) = P.c i := rfl

/-- Evaluating `P.combinedObj` on `Sum.inr j` yields `P.d j`. -/
@[simp, grind =]
lemma combinedObj_inr (P : MixedIntegerLinearProgram κ ι₁ ι₂) (j : ι₂) :
    P.combinedObj (Sum.inr j) = P.d j := rfl

end Basic

section FiniteVars

variable {κ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Linear objective functional `c ⬝ᵥ x + d ⬝ᵥ y` of a mixed-integer linear program `P`. -/
def obj (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  P.c ⬝ᵥ x + P.d ⬝ᵥ y

/-- Definitional equality for `MixedIntegerLinearProgram.obj`. -/
lemma obj_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.obj = fun x y ↦ P.c ⬝ᵥ x + P.d ⬝ᵥ y := rfl

/-- Evaluating `P.obj x y` computes `P.c ⬝ᵥ x + P.d ⬝ᵥ y`. -/
@[simp, grind =]
lemma obj_apply (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.obj x y = P.c ⬝ᵥ x + P.d ⬝ᵥ y := rfl

/-- The linear objective vanishes at `(0, 0)`. -/
lemma obj_zero (P : MixedIntegerLinearProgram κ ι₁ ι₂) : P.obj 0 0 = 0 := by simp

/-- Additivity of `P.obj` across pairs of integer and continuous variable vectors. -/
lemma obj_add (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x₁ x₂ : ι₁ → ℝ) (y₁ y₂ : ι₂ → ℝ) :
    P.obj (x₁ + x₂) (y₁ + y₂) = P.obj x₁ y₁ + P.obj x₂ y₂ := by
  simp only [obj_apply, dotProduct_add]; ring

/-- Compatibility of `P.obj` with vector subtraction. -/
lemma obj_sub (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x₁ x₂ : ι₁ → ℝ) (y₁ y₂ : ι₂ → ℝ) :
    P.obj (x₁ - x₂) (y₁ - y₂) = P.obj x₁ y₁ - P.obj x₂ y₂ := by
  simp only [obj_apply, dotProduct_sub]; ring

/-- Homogeneity of `P.obj` under scalar multiplication. -/
lemma obj_smul (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (r : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.obj (r • x) (r • y) = r * P.obj x y := by
  simp only [obj_apply, dotProduct_smul, smul_eq_mul]; ring

/-- Constraint left-hand side vector `A *ᵥ x + B *ᵥ y : κ → ℝ` of `P`. -/
def constraintLHS (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : κ → ℝ :=
  P.A *ᵥ x + P.B *ᵥ y

/-- Definitional equality for `MixedIntegerLinearProgram.constraintLHS`. -/
lemma constraintLHS_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.constraintLHS x y = P.A *ᵥ x + P.B *ᵥ y := rfl

/-- Coordinatewise evaluation of `P.constraintLHS x y` at constraint row `k`. -/
@[simp, grind =]
lemma constraintLHS_apply (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (k : κ) :
    P.constraintLHS x y k = (P.A *ᵥ x) k + (P.B *ᵥ y) k := rfl

/-- Linear-programming relaxation feasibility: box membership `x ∈ [lInt, uInt]`,
`y ∈ [lCont, uCont]` together with linear constraints `A *ᵥ x + B *ᵥ y ≤ g`. -/
def IsLPFeasible (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Prop :=
  x ∈ Set.Icc P.lInt P.uInt ∧ y ∈ Set.Icc P.lCont P.uCont ∧ P.constraintLHS x y ≤ P.g

/-- Definitional equality for `MixedIntegerLinearProgram.IsLPFeasible`. -/
lemma isLPFeasible_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.IsLPFeasible x y =
      (x ∈ Set.Icc P.lInt P.uInt ∧ y ∈ Set.Icc P.lCont P.uCont ∧ P.constraintLHS x y ≤ P.g) := rfl

/-- Characterization of `P.IsLPFeasible x y` by variable box bounds and linear inequalities. -/
@[simp, grind =]
lemma isLPFeasible_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂} {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsLPFeasible x y ↔
      x ∈ Set.Icc P.lInt P.uInt ∧ y ∈ Set.Icc P.lCont P.uCont ∧ P.constraintLHS x y ≤ P.g :=
  Iff.rfl

/-- The LP relaxation feasible region of `P` as a subset of `(ι₁ → ℝ) × (ι₂ → ℝ)`. -/
def lpFeasibleSet (P : MixedIntegerLinearProgram κ ι₁ ι₂) : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
  {p | P.IsLPFeasible p.1 p.2}

/-- Definitional equality for `MixedIntegerLinearProgram.lpFeasibleSet`. -/
lemma lpFeasibleSet_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.lpFeasibleSet = {p | P.IsLPFeasible p.1 p.2} := rfl

/-- Membership in `P.lpFeasibleSet` holds if and only if `(p.1, p.2)` is LP-feasible. -/
@[simp, grind =]
lemma mem_lpFeasibleSet_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {p : (ι₁ → ℝ) × (ι₂ → ℝ)} :
    p ∈ P.lpFeasibleSet ↔ P.IsLPFeasible p.1 p.2 := Iff.rfl

/-- The LP relaxation feasible set `P.lpFeasibleSet` is convex over `ℝ`. -/
theorem convex_lpFeasibleSet (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    Convex ℝ P.lpFeasibleSet := by
  intro p hp q hq a b ha hb hab
  simp only [mem_lpFeasibleSet_iff, isLPFeasible_iff] at hp hq ⊢
  refine ⟨convex_Icc P.lInt P.uInt hp.1 hq.1 ha hb hab,
    convex_Icc P.lCont P.uCont hp.2.1 hq.2.1 ha hb hab, fun k ↦ ?_⟩
  have hpk := hp.2.2 k
  have hqk := hq.2.2 k
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, constraintLHS_apply,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpk hqk ⊢
  calc
    a * (P.A *ᵥ p.1) k + b * (P.A *ᵥ q.1) k + (a * (P.B *ᵥ p.2) k + b * (P.B *ᵥ q.2) k)
      = a * ((P.A *ᵥ p.1) k + (P.B *ᵥ p.2) k) + b * ((P.A *ᵥ q.1) k + (P.B *ᵥ q.2) k) := by ring
    _ ≤ a * P.g k + b * P.g k :=
      add_le_add (mul_le_mul_of_nonneg_left hpk ha) (mul_le_mul_of_nonneg_left hqk hb)
    _ = (a + b) * P.g k := by ring
    _ = P.g k := by rw [hab, one_mul]

/-- Absolute-tolerance LP feasibility allowing violation at most `tol` on every variable box bound
and every linear inequality row. -/
def IsToleranceFeasible (P : MixedIntegerLinearProgram κ ι₁ ι₂) (tol : ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Prop :=
  (∀ i, P.lInt i - tol ≤ x i ∧ x i ≤ P.uInt i + tol) ∧
    (∀ j, P.lCont j - tol ≤ y j ∧ y j ≤ P.uCont j + tol) ∧
    ∀ k, P.constraintLHS x y k ≤ P.g k + tol

/-- Definitional equality for `MixedIntegerLinearProgram.IsToleranceFeasible`. -/
lemma isToleranceFeasible_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) (tol : ℝ)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.IsToleranceFeasible tol x y =
      ((∀ i, P.lInt i - tol ≤ x i ∧ x i ≤ P.uInt i + tol) ∧
        (∀ j, P.lCont j - tol ≤ y j ∧ y j ≤ P.uCont j + tol) ∧
        ∀ k, P.constraintLHS x y k ≤ P.g k + tol) := rfl

/-- Unfolding characterization of `P.IsToleranceFeasible tol x y`. -/
@[simp, grind =]
lemma isToleranceFeasible_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂} {tol : ℝ}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsToleranceFeasible tol x y ↔
      (∀ i, P.lInt i - tol ≤ x i ∧ x i ≤ P.uInt i + tol) ∧
        (∀ j, P.lCont j - tol ≤ y j ∧ y j ≤ P.uCont j + tol) ∧
        ∀ k, P.constraintLHS x y k ≤ P.g k + tol := Iff.rfl

/-- Tolerance feasibility at `tol = 0` coincides with exact LP feasibility `P.IsLPFeasible x y`. -/
theorem isToleranceFeasible_zero_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsToleranceFeasible 0 x y ↔ P.IsLPFeasible x y := by
  simp only [isToleranceFeasible_iff, sub_zero, add_zero, isLPFeasible_iff, Set.mem_Icc,
    Pi.le_def, forall_and]

/-- Increasing the feasibility tolerance from `tol₁` to `tol₂` preserves
`P.IsToleranceFeasible`. -/
theorem IsToleranceFeasible.mono {P : MixedIntegerLinearProgram κ ι₁ ι₂} {tol₁ tol₂ : ℝ}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (htol : tol₁ ≤ tol₂) (h : P.IsToleranceFeasible tol₁ x y) :
    P.IsToleranceFeasible tol₂ x y := by
  rcases h with ⟨hx, hy, hg⟩
  refine ⟨fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
    fun j ↦ ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩,
    fun k ↦ by linarith [hg k]⟩

/-- Exact LP feasibility implies tolerance feasibility for every nonnegative tolerance `tol`. -/
theorem IsLPFeasible.isToleranceFeasible {P : MixedIntegerLinearProgram κ ι₁ ι₂} {tol : ℝ}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (htol : 0 ≤ tol) (h : P.IsLPFeasible x y) :
    P.IsToleranceFeasible tol x y :=
  (isToleranceFeasible_zero_iff.mpr h).mono htol

/-- Mixed-integer feasibility of `(x, y)` for `P`: `x` has integer coordinates `x ∈ intPoints ι₁`
and `(x, y)` satisfies the LP relaxation constraints. -/
def IsMILPFeasible (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : Prop :=
  x ∈ intPoints ι₁ ∧ P.IsLPFeasible x y

/-- Definitional equality for `MixedIntegerLinearProgram.IsMILPFeasible`. -/
lemma isMILPFeasible_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.IsMILPFeasible x y = (x ∈ intPoints ι₁ ∧ P.IsLPFeasible x y) := rfl

/-- Characterization of `P.IsMILPFeasible x y` as integrality of `x` plus LP feasibility. -/
@[simp, grind =]
lemma isMILPFeasible_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂} {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsMILPFeasible x y ↔ x ∈ intPoints ι₁ ∧ P.IsLPFeasible x y := Iff.rfl

/-- Every MILP-feasible solution has integer coordinates on `ι₁`. -/
lemma IsMILPFeasible.mem_intPoints {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (h : P.IsMILPFeasible x y) : x ∈ intPoints ι₁ := h.1

/-- Every MILP-feasible solution is feasible for the LP relaxation. -/
lemma IsMILPFeasible.isLPFeasible {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (h : P.IsMILPFeasible x y) : P.IsLPFeasible x y := h.2

/-- The mixed-integer feasible set of `P` as a subset of `(ι₁ → ℝ) × (ι₂ → ℝ)`. -/
def milpFeasibleSet (P : MixedIntegerLinearProgram κ ι₁ ι₂) : Set ((ι₁ → ℝ) × (ι₂ → ℝ)) :=
  {p | P.IsMILPFeasible p.1 p.2}

/-- Definitional equality for `MixedIntegerLinearProgram.milpFeasibleSet`. -/
lemma milpFeasibleSet_def (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.milpFeasibleSet = {p | P.IsMILPFeasible p.1 p.2} := rfl

/-- Membership in `P.milpFeasibleSet` holds if and only if `(p.1, p.2)` is MILP-feasible. -/
@[simp, grind =]
lemma mem_milpFeasibleSet_iff {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {p : (ι₁ → ℝ) × (ι₂ → ℝ)} :
    p ∈ P.milpFeasibleSet ↔ P.IsMILPFeasible p.1 p.2 := Iff.rfl

/-- The mixed-integer feasible set is contained in the LP relaxation feasible set. -/
theorem milpFeasibleSet_subset_lpFeasibleSet (P : MixedIntegerLinearProgram κ ι₁ ι₂) :
    P.milpFeasibleSet ⊆ P.lpFeasibleSet := fun _ hp ↦ hp.isLPFeasible

/-- Multiplying `P.combinedMatrix` by `Sum.elim x y` recovers `P.constraintLHS x y`. -/
@[simp, grind =]
theorem combinedMatrix_mulVec_elim (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.combinedMatrix *ᵥ Sum.elim x y = P.constraintLHS x y := by
  ext k
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Taking the dot product of `P.combinedObj` with `Sum.elim x y` recovers `P.obj x y`. -/
@[simp, grind =]
theorem combinedObj_dotProduct_elim (P : MixedIntegerLinearProgram κ ι₁ ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    P.combinedObj ⬝ᵥ Sum.elim x y = P.obj x y := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- LP feasibility of `(x, y)` is equivalent to membership of `Sum.elim x y` in the intersection of
the combined variable box and the half-space polyhedron `P.combinedMatrix.halfspacePolyhedron P.g`.
-/
theorem isLPFeasible_iff_mem_halfspacePolyhedron {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsLPFeasible x y ↔
      Sum.elim x y ∈
        Set.Icc P.combinedLower P.combinedUpper ∩ P.combinedMatrix.halfspacePolyhedron P.g := by
  simp only [isLPFeasible_iff, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, combinedLower_inl, combinedLower_inr, combinedUpper_inl,
    combinedUpper_inr, Matrix.mem_halfspacePolyhedron_iff, combinedMatrix_mulVec_elim]
  tauto

/-- MILP feasibility of `(x, y)` is equivalent to membership of `Sum.elim x y` in the intersection
of `mixedIntPoints (Set.range Sum.inl)` with the combined box and half-space polyhedron. -/
theorem isMILPFeasible_iff_mem_mixedIntPoints {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} :
    P.IsMILPFeasible x y ↔
      Sum.elim x y ∈ mixedIntPoints (Set.range Sum.inl) ∩
        (Set.Icc P.combinedLower P.combinedUpper ∩ P.combinedMatrix.halfspacePolyhedron P.g) := by
  rw [isMILPFeasible_iff, isLPFeasible_iff_mem_halfspacePolyhedron, Set.mem_inter_iff]
  refine and_congr_left' ?_
  simp [mem_mixedIntPoints_iff, mem_intPoints_iff]

/-- Any lower bound `lb` valid over the LP relaxation feasible region lower-bounds the objective of
every MILP-feasible solution. -/
theorem lpLowerBound_le_of_isMILPFeasible {P : MixedIntegerLinearProgram κ ι₁ ι₂} {lb : ℝ}
    (hlb : ∀ x y, P.IsLPFeasible x y → lb ≤ P.obj x y)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hfeas : P.IsMILPFeasible x y) :
    lb ≤ P.obj x y :=
  hlb x y hfeas.isLPFeasible

/-- **Branch-and-cut dual-bound fathoming.** If `dualBound` lower-bounds `P.obj x y` across all
LP-feasible points in a branch sub-box `Set.Icc l₁' u₁' × Set.Icc l₂' u₂'` and an incumbent
`(xInc, yInc)` satisfies `P.obj xInc yInc ≤ dualBound`, then that branch contains no MILP-feasible
solution strictly improving upon `(xInc, yInc)`. -/
theorem fathom_branch_of_dualBound_ge_incumbent {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {l₁' u₁' : ι₁ → ℝ} {l₂' u₂' : ι₂ → ℝ} {dualBound : ℝ}
    {xInc : ι₁ → ℝ} {yInc : ι₂ → ℝ}
    (hdual : ∀ x y, P.IsLPFeasible x y →
      x ∈ Set.Icc l₁' u₁' → y ∈ Set.Icc l₂' u₂' → dualBound ≤ P.obj x y)
    (hfathom : P.obj xInc yInc ≤ dualBound) :
    ¬ ∃ x y, P.IsMILPFeasible x y ∧ x ∈ Set.Icc l₁' u₁' ∧ y ∈ Set.Icc l₂' u₂' ∧
      P.obj x y < P.obj xInc yInc := by
  rintro ⟨x, y, hmilp, hx, hy, hlt⟩
  exact not_lt_of_ge (hfathom.trans (hdual x y hmilp.isLPFeasible hx hy)) hlt

/-- **Continuous LP polishing.** Once integer variables `x ∈ intPoints ι₁ ∩ Set.Icc P.lInt P.uInt`
are fixed, any continuous vector `y ∈ Set.Icc P.lCont P.uCont` satisfying the residual linear
system `P.B *ᵥ y ≤ P.g - P.A *ᵥ x` completes `x` to a MILP-feasible solution `(x, y)`. -/
theorem isMILPFeasible_of_lpPolish {P : MixedIntegerLinearProgram κ ι₁ ι₂}
    {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hxInt : x ∈ intPoints ι₁) (hxBox : x ∈ Set.Icc P.lInt P.uInt)
    (hyBox : y ∈ Set.Icc P.lCont P.uCont) (hyLP : P.B *ᵥ y ≤ P.g - P.A *ᵥ x) :
    P.IsMILPFeasible x y := by
  refine ⟨hxInt, hxBox, hyBox, fun k ↦ ?_⟩
  have hk := hyLP k
  simp only [constraintLHS_apply, Pi.sub_apply] at hk ⊢
  linarith

end FiniteVars

end MixedIntegerLinearProgram

/-! ### Minimal and maximal linear constraint activities -/

section ConstraintActivities

variable {κ ι : Type*}

/-- Coordinate vector attaining the minimal linear activity of row `k` of `M` over `Set.Icc l u`
when `l ≤ u`, choosing `l i` where `0 < M k i` and `u i` otherwise. -/
noncomputable def minActivityAttainer (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) : ι → ℝ :=
  fun i ↦ if 0 < M k i then l i else u i

/-- Definitional equality for `minActivityAttainer`. -/
lemma minActivityAttainer_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    minActivityAttainer M l u k = fun i ↦ if 0 < M k i then l i else u i := rfl

/-- Coordinatewise evaluation of `minActivityAttainer M l u k`. -/
@[simp, grind =]
lemma minActivityAttainer_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (i : ι) :
    minActivityAttainer M l u k i = if 0 < M k i then l i else u i := rfl

/-- Whenever `l ≤ u`, `minActivityAttainer M l u k` belongs to the box `Set.Icc l u`. -/
theorem minActivityAttainer_mem_Icc (M : Matrix κ ι ℝ) {l u : ι → ℝ} (hlu : l ≤ u) (k : κ) :
    minActivityAttainer M l u k ∈ Set.Icc l u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [minActivityAttainer_apply]
  · split_ifs
    · exact le_rfl
    · exact hlu i
  · split_ifs
    · exact hlu i
    · exact le_rfl

/-- Coordinate vector attaining the maximal linear activity of row `k` of `M` over `Set.Icc l u`
when `l ≤ u`, choosing `u i` where `0 < M k i` and `l i` otherwise. -/
noncomputable def maxActivityAttainer (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) : ι → ℝ :=
  fun i ↦ if 0 < M k i then u i else l i

/-- Definitional equality for `maxActivityAttainer`. -/
lemma maxActivityAttainer_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    maxActivityAttainer M l u k = fun i ↦ if 0 < M k i then u i else l i := rfl

/-- Coordinatewise evaluation of `maxActivityAttainer M l u k`. -/
@[simp, grind =]
lemma maxActivityAttainer_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) (i : ι) :
    maxActivityAttainer M l u k i = if 0 < M k i then u i else l i := rfl

/-- Whenever `l ≤ u`, `maxActivityAttainer M l u k` belongs to the box `Set.Icc l u`. -/
theorem maxActivityAttainer_mem_Icc (M : Matrix κ ι ℝ) {l u : ι → ℝ} (hlu : l ≤ u) (k : κ) :
    maxActivityAttainer M l u k ∈ Set.Icc l u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [maxActivityAttainer_apply]
  · split_ifs
    · exact hlu i
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact hlu i

private lemma minActivityTerm_le_mul (M : Matrix κ ι ℝ) {l u z : ι → ℝ} (hz : z ∈ Set.Icc l u)
    (k : κ) (j : ι) :
    (if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0) ≤
      M k j * z j := by
  split_ifs with hpos hneg
  · exact mul_le_mul_of_nonneg_left (hz.1 j) hpos.le
  · exact mul_le_mul_of_nonpos_left (hz.2 j) hneg.le
  · simp [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]

section FintypeCols

variable [Fintype ι]

/-- Minimal activity $L^k_{\min} = \sum_{M_{ki} > 0} M_{ki} l_i + \sum_{M_{ki} < 0} M_{ki} u_i$ of
constraint row `k` of `M` over the variable box `Set.Icc l u`. -/
noncomputable def minActivity (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0

/-- Definitional equality for `minActivity`. -/
lemma minActivity_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) :
    minActivity M l u =
      fun k ↦ ∑ i, if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0 := rfl

/-- Evaluating `minActivity M l u` at constraint row `k`. -/
@[simp, grind =]
lemma minActivity_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    minActivity M l u k =
      ∑ i, if 0 < M k i then M k i * l i else if M k i < 0 then M k i * u i else 0 := rfl

/-- Maximal activity $L^k_{\max} = \sum_{M_{ki} > 0} M_{ki} u_i + \sum_{M_{ki} < 0} M_{ki} l_i$ of
constraint row `k` of `M` over the variable box `Set.Icc l u`. -/
noncomputable def maxActivity (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, if 0 < M k i then M k i * u i else if M k i < 0 then M k i * l i else 0

/-- Definitional equality for `maxActivity`. -/
lemma maxActivity_def (M : Matrix κ ι ℝ) (l u : ι → ℝ) :
    maxActivity M l u =
      fun k ↦ ∑ i, if 0 < M k i then M k i * u i else if M k i < 0 then M k i * l i else 0 := rfl

/-- Evaluating `maxActivity M l u` at constraint row `k`. -/
@[simp, grind =]
lemma maxActivity_apply (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    maxActivity M l u k =
      ∑ i, if 0 < M k i then M k i * u i else if M k i < 0 then M k i * l i else 0 := rfl

/-- Swapping lower and upper bound vectors converts `maxActivity` into `minActivity`. -/
lemma maxActivity_eq_minActivity_swap (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    maxActivity M l u k = minActivity M u l k := rfl

/-- Decomposition of `minActivity M l u k` into sums over strictly positive and strictly negative
row coefficients. -/
theorem minActivity_eq_sum_pos_add_sum_neg (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    minActivity M l u k =
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < M k i), M k i * l i) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ M k i < 0), M k i * u i) := by
  simp only [minActivity_apply, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hpos hneg
  · exact False.elim (lt_asymm hpos hneg)
  · ring
  · ring
  · ring

/-- Decomposition of `maxActivity M l u k` into sums over strictly positive and strictly negative
row coefficients. -/
theorem maxActivity_eq_sum_pos_add_sum_neg (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    maxActivity M l u k =
      (∑ i ∈ Finset.univ.filter (fun i ↦ 0 < M k i), M k i * u i) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ M k i < 0), M k i * l i) :=
  minActivity_eq_sum_pos_add_sum_neg M u l k

/-- Negating the constraint matrix transforms minimal activity into negated maximal activity. -/
theorem minActivity_neg_matrix (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    minActivity (-M) l u k = -maxActivity M l u k := by
  simp only [minActivity_apply, maxActivity_apply, Matrix.neg_apply, neg_pos, neg_lt_zero,
    neg_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hneg hpos
  · exact False.elim (lt_asymm hpos hneg)
  · rfl
  · rfl
  · ring

/-- Negating the constraint matrix transforms maximal activity into negated minimal activity. -/
theorem maxActivity_neg_matrix (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    maxActivity (-M) l u k = -minActivity M l u k :=
  minActivity_neg_matrix M u l k

/-- **Single-coordinate residual lower bound.** For any `z ∈ Set.Icc l u` and coordinate `i`,
removing the `i`-th contribution from `minActivity M l u k` lower-bounds `(M *ᵥ z) k - M k i * z i`.
-/
theorem minActivity_sub_term_le_sum_erase (M : Matrix κ ι ℝ) {l u z : ι → ℝ}
    (k : κ) (i : ι) (hz : z ∈ Set.Icc l u) :
    (if 0 < M k i then minActivity M l u k - M k i * l i
      else if M k i < 0 then minActivity M l u k - M k i * u i
      else minActivity M l u k) ≤ (M *ᵥ z) k - M k i * z i := by
  classical
  let term : ι → ℝ := fun j ↦
    if 0 < M k j then M k j * l j else if M k j < 0 then M k j * u j else 0
  have hsplit_min : minActivity M l u k - term i = ∑ j ∈ Finset.univ.erase i, term j :=
    (eq_sub_iff_add_eq'.mpr (Finset.add_sum_erase Finset.univ term (Finset.mem_univ i))).symm
  have hsplit_mv : (M *ᵥ z) k - M k i * z i = ∑ j ∈ Finset.univ.erase i, M k j * z j := by
    simp only [Matrix.mulVec, dotProduct]
    exact (eq_sub_iff_add_eq'.mpr
      (Finset.add_sum_erase Finset.univ (fun j ↦ M k j * z j) (Finset.mem_univ i))).symm
  have hle : minActivity M l u k - term i ≤ (M *ᵥ z) k - M k i * z i := by
    rw [hsplit_min, hsplit_mv]
    exact Finset.sum_le_sum fun j _ ↦ minActivityTerm_le_mul M hz k j
  have hlhs : (if 0 < M k i then minActivity M l u k - M k i * l i
      else if M k i < 0 then minActivity M l u k - M k i * u i
      else minActivity M l u k) = minActivity M l u k - term i := by
    dsimp only [term]
    split_ifs <;> ring
  exact hlhs ▸ hle

/-- Bound-propagation product upper bound for a positive coefficient `0 < M k i`: if
`z ∈ Set.Icc l u` satisfies `(M *ᵥ z) k ≤ g k`, then
`M k i * z i ≤ g k - minActivity M l u k + M k i * l i`. -/
theorem mul_le_sub_minActivity_add_of_pos {M : Matrix κ ι ℝ} {l u z : ι → ℝ} {g : κ → ℝ}
    {k : κ} {i : ι} (hpos : 0 < M k i) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    M k i * z i ≤ g k - minActivity M l u k + M k i * l i := by
  have hres := minActivity_sub_term_le_sum_erase M k i hz
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hpos)] at hres
  linarith

/-- Bound-propagation product inequality for a negative coefficient `M k i < 0`: if
`z ∈ Set.Icc l u` satisfies `(M *ᵥ z) k ≤ g k`, then
`M k i * z i ≤ g k - minActivity M l u k + M k i * u i`. -/
theorem mul_le_sub_minActivity_add_of_neg {M : Matrix κ ι ℝ} {l u z : ι → ℝ} {g : κ → ℝ}
    {k : κ} {i : ι} (hneg : M k i < 0) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    M k i * z i ≤ g k - minActivity M l u k + M k i * u i := by
  have hres := minActivity_sub_term_le_sum_erase M k i hz
  simp only [not_lt_of_gt hneg, ↓reduceIte, hneg] at hres
  linarith

/-- Bound-propagation coordinate upper bound for `0 < M k i`: any `z ∈ Set.Icc l u` with
`(M *ᵥ z) k ≤ g k` satisfies `z i ≤ (g k - minActivity M l u k + M k i * l i) / M k i`. -/
theorem le_div_sub_minActivity_add_of_pos {M : Matrix κ ι ℝ} {l u z : ι → ℝ} {g : κ → ℝ}
    {k : κ} {i : ι} (hpos : 0 < M k i) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    z i ≤ (g k - minActivity M l u k + M k i * l i) / M k i := by
  rw [le_div_iff₀ hpos, mul_comm]
  exact mul_le_sub_minActivity_add_of_pos hpos hz hgz

/-- Bound-propagation coordinate lower bound for `M k i < 0`: any `z ∈ Set.Icc l u` with
`(M *ᵥ z) k ≤ g k` satisfies `(g k - minActivity M l u k + M k i * u i) / M k i ≤ z i`. -/
theorem div_sub_minActivity_add_le_of_neg {M : Matrix κ ι ℝ} {l u z : ι → ℝ} {g : κ → ℝ}
    {k : κ} {i : ι} (hneg : M k i < 0) (hz : z ∈ Set.Icc l u) (hgz : (M *ᵥ z) k ≤ g k) :
    (g k - minActivity M l u k + M k i * u i) / M k i ≤ z i := by
  rw [div_le_iff_of_neg hneg, mul_comm]
  exact mul_le_sub_minActivity_add_of_neg hneg hz hgz

/-- `minActivity M l u k` lower-bounds `(M *ᵥ z) k` for every `z ∈ Set.Icc l u`. -/
theorem minActivity_le_mulVec (M : Matrix κ ι ℝ) {l u z : ι → ℝ} (hz : z ∈ Set.Icc l u) (k : κ) :
    minActivity M l u k ≤ (M *ᵥ z) k := by
  simp only [minActivity_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ minActivityTerm_le_mul M hz k j

/-- `maxActivity M l u k` upper-bounds `(M *ᵥ z) k` for every `z ∈ Set.Icc l u`. -/
theorem mulVec_le_maxActivity (M : Matrix κ ι ℝ) {l u z : ι → ℝ} (hz : z ∈ Set.Icc l u) (k : κ) :
    (M *ᵥ z) k ≤ maxActivity M l u k := by
  have h := minActivity_le_mulVec (-M) hz k
  rw [minActivity_neg_matrix, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-- Whenever `l ≤ u`, minimal activity does not exceed maximal activity on every row `k`. -/
theorem minActivity_le_maxActivity (M : Matrix κ ι ℝ) {l u : ι → ℝ} (hlu : l ≤ u) (k : κ) :
    minActivity M l u k ≤ maxActivity M l u k :=
  (minActivity_le_mulVec M ⟨le_rfl, hlu⟩ k).trans (mulVec_le_maxActivity M ⟨le_rfl, hlu⟩ k)

/-- Evaluating row `k` of `M` at `minActivityAttainer M l u k` attains `minActivity M l u k`. -/
@[simp, grind =]
theorem mulVec_minActivityAttainer (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    (M *ᵥ minActivityAttainer M l u k) k = minActivity M l u k := by
  simp only [Matrix.mulVec, dotProduct, minActivityAttainer_apply, minActivity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hpos hneg
  · rfl
  · rfl
  · have hzero : M k i = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp [hzero]

/-- Evaluating row `k` of `M` at `maxActivityAttainer M l u k` attains `maxActivity M l u k`. -/
@[simp, grind =]
theorem mulVec_maxActivityAttainer (M : Matrix κ ι ℝ) (l u : ι → ℝ) (k : κ) :
    (M *ᵥ maxActivityAttainer M l u k) k = maxActivity M l u k :=
  mulVec_minActivityAttainer M u l k

/-- Tightening a box from `Set.Icc l₁ u₁` to a sub-box `Set.Icc l₂ u₂` (`l₁ ≤ l₂`, `u₂ ≤ u₁`)
monotonically increases `minActivity`. -/
theorem minActivity_mono (M : Matrix κ ι ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (k : κ) :
    minActivity M l₁ u₁ k ≤ minActivity M l₂ u₂ k := by
  simp only [minActivity_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hpos hneg
  · exact mul_le_mul_of_nonneg_left (hl i) hpos.le
  · exact mul_le_mul_of_nonpos_left (hu i) hneg.le
  · exact le_rfl

/-- Tightening a box from `Set.Icc l₁ u₁` to a sub-box `Set.Icc l₂ u₂` (`l₁ ≤ l₂`, `u₂ ≤ u₁`)
monotonically decreases `maxActivity`. -/
theorem maxActivity_anti (M : Matrix κ ι ℝ) {l₁ u₁ l₂ u₂ : ι → ℝ}
    (hl : l₁ ≤ l₂) (hu : u₂ ≤ u₁) (k : κ) :
    maxActivity M l₂ u₂ k ≤ maxActivity M l₁ u₁ k :=
  minActivity_mono M hu hl k

/-- **Early infeasibility certificate.** If `g k < minActivity M l u k` for some constraint `k`,
then no vector `z ∈ Set.Icc l u` satisfies `M *ᵥ z ≤ g`. -/
theorem not_exists_mem_Icc_mulVec_le_of_lt_minActivity {M : Matrix κ ι ℝ} {l u : ι → ℝ}
    {g : κ → ℝ} {k : κ} (hlt : g k < minActivity M l u k) :
    ¬ ∃ z ∈ Set.Icc l u, M *ᵥ z ≤ g := by
  rintro ⟨z, hz, hMz⟩
  exact not_lt_of_ge ((minActivity_le_mulVec M hz k).trans (hMz k)) hlt

/-- **Constraint redundancy certificate.** If `maxActivity M l u k ≤ g k`, then row `k` of
`M *ᵥ z ≤ g` holds automatically for every `z ∈ Set.Icc l u`. -/
theorem mulVec_le_of_maxActivity_le {M : Matrix κ ι ℝ} {l u z : ι → ℝ} {g : κ → ℝ} {k : κ}
    (hmax : maxActivity M l u k ≤ g k) (hz : z ∈ Set.Icc l u) :
    (M *ᵥ z) k ≤ g k :=
  (mulVec_le_maxActivity M hz k).trans hmax

end FintypeCols

end ConstraintActivities

/-! ### MIPLIB2017 primal gap metric -/

section PrimalGap

/-- MIPLIB2017 primal gap metric comparing a heuristic objective value `zObj` (with feasibility flag
`feasible`) against an optimal reference value `zOpt`: returns `1` when infeasible or when `zObj`
and `zOpt` have strictly opposite signs, `0` when both equal `0`, and
`|zObj - zOpt| / max |zObj| |zOpt|` otherwise. -/
noncomputable def primalGap (feasible : Bool) (zObj zOpt : ℝ) : ℝ :=
  if !feasible ∨ zObj * zOpt < 0 then 1
  else if zObj = 0 ∧ zOpt = 0 then 0
  else |zObj - zOpt| / max |zObj| |zOpt|

/-- Definitional equality for `primalGap`. -/
lemma primalGap_def (feasible : Bool) (zObj zOpt : ℝ) :
    primalGap feasible zObj zOpt =
      if !feasible ∨ zObj * zOpt < 0 then 1
      else if zObj = 0 ∧ zOpt = 0 then 0
      else |zObj - zOpt| / max |zObj| |zOpt| := rfl

/-- An infeasible candidate always receives primal gap `1`. -/
@[simp, grind =]
lemma primalGap_false (zObj zOpt : ℝ) : primalGap false zObj zOpt = 1 := by simp [primalGap]

/-- Whenever `zObj * zOpt < 0`, `primalGap feasible zObj zOpt` equals `1`. -/
lemma primalGap_of_mul_neg (feasible : Bool) {zObj zOpt : ℝ} (h : zObj * zOpt < 0) :
    primalGap feasible zObj zOpt = 1 := by simp [primalGap, h]

/-- At `(0, 0)`, a feasible solution has primal gap `0`. -/
lemma primalGap_zero_zero : primalGap true 0 0 = 0 := by simp [primalGap]

/-- Every feasible solution matching `zOpt` has primal gap `0`. -/
@[simp, grind =]
lemma primalGap_self (z : ℝ) : primalGap true z z = 0 := by
  rw [primalGap_def]
  have hcond : ¬ (!true ∨ z * z < 0) := by simp [not_lt_of_ge (mul_self_nonneg z)]
  simp only [hcond, ↓reduceIte]
  split_ifs <;> simp

/-- Two-branch form of `primalGap` matching the printed MIPLIB2017 display formula. -/
theorem primalGap_eq_two_branch (feasible : Bool) (zObj zOpt : ℝ) :
    primalGap feasible zObj zOpt =
      if !feasible ∨ zObj * zOpt < 0 then 1
      else |zObj - zOpt| / max |zObj| |zOpt| := by
  rw [primalGap_def]
  split_ifs with h1 h2
  · rfl
  · rcases h2 with ⟨rfl, rfl⟩
    simp
  · rfl

/-- When `feasible = true` and `0 ≤ zObj * zOpt`, `primalGap true zObj zOpt` equals
`|zObj - zOpt| / max |zObj| |zOpt|`. -/
theorem primalGap_of_nonneg_mul {zObj zOpt : ℝ} (hmul : 0 ≤ zObj * zOpt) :
    primalGap true zObj zOpt = |zObj - zOpt| / max |zObj| |zOpt| := by
  rw [primalGap_eq_two_branch]
  have hcond : ¬ (!true ∨ zObj * zOpt < 0) := by
    simp [not_lt_of_ge hmul]
  simp only [hcond, ↓reduceIte]

/-- The primal gap is always nonnegative. -/
theorem primalGap_nonneg (feasible : Bool) (zObj zOpt : ℝ) :
    0 ≤ primalGap feasible zObj zOpt := by
  rw [primalGap_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) ((abs_nonneg zObj).trans (le_max_left _ _))

/-- The primal gap never exceeds `1`. -/
theorem primalGap_le_one (feasible : Bool) (zObj zOpt : ℝ) :
    primalGap feasible zObj zOpt ≤ 1 := by
  rw [primalGap_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact zero_le_one
  · push Not at h1
    have hmul : 0 ≤ zObj * zOpt := h1.2
    have hmax_pos : 0 < max |zObj| |zOpt| := by
      by_cases hz : zObj = 0
      · have hzOpt : zOpt ≠ 0 := fun h0 ↦ h2 ⟨hz, h0⟩
        exact (abs_pos.mpr hzOpt).trans_le (le_max_right _ _)
      · exact (abs_pos.mpr hz).trans_le (le_max_left _ _)
    rw [div_le_one hmax_pos]
    rcases mul_nonneg_iff.mp hmul with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_le]
      exact ⟨by linarith [le_max_right zObj zOpt], by linarith [le_max_left zObj zOpt]⟩
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_le]
      exact ⟨by linarith [le_max_left (-zObj) (-zOpt)],
        by linarith [le_max_right (-zObj) (-zOpt)]⟩

/-- **Sharpness of the opposite-sign guard.** Whenever `zObj * zOpt < 0`, the unguarded ratio
`|zObj - zOpt| / max |zObj| |zOpt|` strictly exceeds `1`. -/
theorem one_lt_abs_sub_div_max_of_mul_neg {zObj zOpt : ℝ} (h : zObj * zOpt < 0) :
    1 < |zObj - zOpt| / max |zObj| |zOpt| := by
  rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hmax_pos : 0 < max |zObj| |zOpt| := (abs_pos.mpr ha.ne').trans_le (le_max_left _ _)
    rw [one_lt_div hmax_pos, abs_of_pos ha, abs_of_neg hb, abs_of_pos (by linarith)]
    exact max_lt (by linarith) (by linarith)
  · have hmax_pos : 0 < max |zObj| |zOpt| := (abs_pos.mpr ha.ne).trans_le (le_max_left _ _)
    rw [one_lt_div hmax_pos, abs_of_neg ha, abs_of_pos hb, abs_of_neg (by linarith)]
    simpa only [neg_sub] using max_lt (by linarith) (by linarith)

/-- `primalGap feasible zObj zOpt = 0` holds if and only if `feasible = true` and `zObj = zOpt`. -/
theorem primalGap_eq_zero_iff {feasible : Bool} {zObj zOpt : ℝ} :
    primalGap feasible zObj zOpt = 0 ↔ feasible = true ∧ zObj = zOpt := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, heq⟩ ↦ hf ▸ heq ▸ primalGap_self zOpt⟩
  rw [primalGap_def] at h
  split_ifs at h with h1 h2
  · exact False.elim (one_ne_zero h)
  · push Not at h1
    exact ⟨Bool.eq_true_of_not_eq_false (by simpa using h1.1), h2.1.trans h2.2.symm⟩
  · push Not at h1
    have hmax_ne : max |zObj| |zOpt| ≠ 0 := by
      intro h0
      have hle0 : max |zObj| |zOpt| ≤ 0 := h0.le
      exact h2 ⟨abs_nonpos_iff.mp ((le_max_left _ _).trans hle0),
        abs_nonpos_iff.mp ((le_max_right _ _).trans hle0)⟩
    rcases div_eq_zero_iff.mp h with habs | hmax
    · exact ⟨Bool.eq_true_of_not_eq_false (by simpa using h1.1),
        sub_eq_zero.mp (abs_eq_zero.mp habs)⟩
    · exact False.elim (hmax_ne hmax)

/-- Symmetry of `primalGap` in `(zObj, zOpt)`. -/
theorem primalGap_comm (feasible : Bool) (zObj zOpt : ℝ) :
    primalGap feasible zObj zOpt = primalGap feasible zOpt zObj := by
  simp only [primalGap_def, mul_comm zObj zOpt, and_comm (a := zObj = 0),
    abs_sub_comm zObj zOpt, max_comm |zObj| |zOpt|]

/-- Nonzero scalar multiplication invariance of `primalGap` (for both positive rescalings and
sign-flip maximization-to-minimization conversions). -/
theorem primalGap_mul_left (feasible : Bool) (zObj zOpt : ℝ) {c : ℝ} (hc : c ≠ 0) :
    primalGap feasible (c * zObj) (c * zOpt) = primalGap feasible zObj zOpt := by
  have hmul_sign : (c * zObj) * (c * zOpt) < 0 ↔ zObj * zOpt < 0 := by
    have hpos : 0 < c * c := mul_self_pos.mpr hc
    have hrewrite : (c * zObj) * (c * zOpt) = (c * c) * (zObj * zOpt) := by ring
    rw [hrewrite]
    exact ⟨fun h ↦ pos_iff_neg_of_mul_neg h |>.mp hpos, fun h ↦ mul_neg_of_pos_of_neg hpos h⟩
  have hzero_iff : (c * zObj = 0 ∧ c * zOpt = 0) ↔ (zObj = 0 ∧ zOpt = 0) := by
    simp [hc]
  have hratio : |(c * zObj) - (c * zOpt)| / max |c * zObj| |c * zOpt| =
      |zObj - zOpt| / max |zObj| |zOpt| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg c),
      mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
  simp only [primalGap_def, hmul_sign, hzero_iff, hratio]

/-- On the nonnegative minimization regime `0 ≤ zOpt ≤ z₁ ≤ z₂`, improving the objective from `z₂`
to `z₁` monotonically decreases `primalGap`. -/
theorem primalGap_mono_of_nonneg {zOpt z₁ z₂ : ℝ}
    (hzOpt : 0 ≤ zOpt) (hz₁ : zOpt ≤ z₁) (hz₁₂ : z₁ ≤ z₂) :
    primalGap true z₁ zOpt ≤ primalGap true z₂ zOpt := by
  have hz₁_nn : 0 ≤ z₁ := hzOpt.trans hz₁
  have hz₂_nn : 0 ≤ z₂ := hz₁_nn.trans hz₁₂
  by_cases hz₁0 : z₁ = 0
  · have hzOpt0 : zOpt = 0 := le_antisymm (hz₁0 ▸ hz₁) hzOpt
    rw [hz₁0, hzOpt0, primalGap_zero_zero]
    exact primalGap_nonneg true z₂ 0
  · have hz₁_pos : 0 < z₁ := lt_of_le_of_ne hz₁_nn (Ne.symm hz₁0)
    have hz₂_pos : 0 < z₂ := hz₁_pos.trans_le hz₁₂
    rw [primalGap_of_nonneg_mul (mul_nonneg hz₁_nn hzOpt),
      primalGap_of_nonneg_mul (mul_nonneg hz₂_nn hzOpt),
      abs_of_nonneg (sub_nonneg.mpr hz₁), abs_of_nonneg (sub_nonneg.mpr (hz₁.trans hz₁₂)),
      abs_of_pos hz₁_pos, abs_of_pos hz₂_pos, abs_of_nonneg hzOpt,
      max_eq_left hz₁, max_eq_left (hz₁.trans hz₁₂), sub_div, sub_div,
      div_self hz₁_pos.ne', div_self hz₂_pos.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_left hzOpt hz₁_pos hz₁₂) 1

/-- For a strictly positive optimal value `0 < zOpt ≤ z₁ < z₂`, improving the objective from `z₂`
to `z₁` strictly decreases `primalGap`. -/
theorem primalGap_strictMono_of_pos {zOpt z₁ z₂ : ℝ}
    (hzOpt : 0 < zOpt) (hz₁ : zOpt ≤ z₁) (hz₁₂ : z₁ < z₂) :
    primalGap true z₁ zOpt < primalGap true z₂ zOpt := by
  have hz₁_pos : 0 < z₁ := hzOpt.trans_le hz₁
  have hz₂_pos : 0 < z₂ := hz₁_pos.trans hz₁₂
  rw [primalGap_of_nonneg_mul (mul_nonneg hz₁_pos.le hzOpt.le),
    primalGap_of_nonneg_mul (mul_nonneg hz₂_pos.le hzOpt.le),
    abs_of_nonneg (sub_nonneg.mpr hz₁), abs_of_nonneg (sub_nonneg.mpr (hz₁.trans hz₁₂.le)),
    abs_of_pos hz₁_pos, abs_of_pos hz₂_pos, abs_of_pos hzOpt,
    max_eq_left hz₁, max_eq_left (hz₁.trans hz₁₂.le), sub_div, sub_div,
    div_self hz₁_pos.ne', div_self hz₂_pos.ne']
  exact sub_lt_sub_left (div_lt_div_of_pos_left hzOpt hz₁_pos hz₁₂) 1

/-- On the nonpositive minimization regime `zOpt ≤ z₁ ≤ z₂ ≤ 0`, improving the objective from `z₂`
to `z₁` monotonically decreases `primalGap`. -/
theorem primalGap_mono_of_nonpos {zOpt z₁ z₂ : ℝ}
    (hz₁ : zOpt ≤ z₁) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 0) :
    primalGap true z₁ zOpt ≤ primalGap true z₂ zOpt := by
  by_cases hzOpt0 : zOpt = 0
  · have hz₁0 : z₁ = 0 := le_antisymm (hz₁₂.trans hz₂) (hzOpt0 ▸ hz₁)
    have hz₂0 : z₂ = 0 := le_antisymm hz₂ (hz₁0 ▸ hz₁₂)
    simp [hzOpt0, hz₁0, hz₂0]
  · have hzOpt_neg : zOpt < 0 := lt_of_le_of_ne ((hz₁.trans hz₁₂).trans hz₂) hzOpt0
    have hz₁_np : z₁ ≤ 0 := hz₁₂.trans hz₂
    rw [primalGap_of_nonneg_mul (mul_nonneg_of_nonpos_of_nonpos hz₁_np hzOpt_neg.le),
      primalGap_of_nonneg_mul (mul_nonneg_of_nonpos_of_nonpos hz₂ hzOpt_neg.le),
      abs_of_nonneg (sub_nonneg.mpr hz₁), abs_of_nonneg (sub_nonneg.mpr (hz₁.trans hz₁₂)),
      abs_of_nonpos hz₁_np, abs_of_nonpos hz₂, abs_of_neg hzOpt_neg,
      max_eq_right (neg_le_neg hz₁), max_eq_right (neg_le_neg (hz₁.trans hz₁₂))]
    exact div_le_div_of_nonneg_right (by linarith) (neg_pos.mpr hzOpt_neg).le

/-- On the nonpositive minimization regime `zOpt ≤ z₁ < z₂ ≤ 0`, strictly improving the objective
from `z₂` to `z₁` strictly decreases `primalGap`. -/
theorem primalGap_strictMono_of_nonpos {zOpt z₁ z₂ : ℝ}
    (hz₁ : zOpt ≤ z₁) (hz₁₂ : z₁ < z₂) (hz₂ : z₂ ≤ 0) :
    primalGap true z₁ zOpt < primalGap true z₂ zOpt := by
  have hzOpt_neg : zOpt < 0 := (hz₁.trans_lt hz₁₂).trans_le hz₂
  have hz₁_np : z₁ ≤ 0 := hz₁₂.le.trans hz₂
  rw [primalGap_of_nonneg_mul (mul_nonneg_of_nonpos_of_nonpos hz₁_np hzOpt_neg.le),
    primalGap_of_nonneg_mul (mul_nonneg_of_nonpos_of_nonpos hz₂ hzOpt_neg.le),
    abs_of_nonneg (sub_nonneg.mpr hz₁), abs_of_nonneg (sub_nonneg.mpr (hz₁.trans hz₁₂.le)),
    abs_of_nonpos hz₁_np, abs_of_nonpos hz₂, abs_of_neg hzOpt_neg,
    max_eq_right (neg_le_neg hz₁), max_eq_right (neg_le_neg (hz₁.trans hz₁₂.le))]
  exact div_lt_div_of_pos_right (by linarith) (neg_pos.mpr hzOpt_neg)

end PrimalGap

/-! ### Concrete mixed-integer linear programming benchmark instance -/

section BenchmarkMILP

/-- Concrete 3-integer, 2-continuous, 3-constraint mixed-integer linear program
$$\min \; -3 x_0 - 4 x_1 - x_2 + 3 y_0 + y_1$$
subject to $2 x_0 + 2 x_1 + x_2 - y_0 \le 5$, $-2 x_0 + x_1 + 2 x_2 \le 5$, $y_1 \le 2$, with
$x \in ([0, 1] \times [0, 2] \times [0, 4]) \cap \mathbb{Z}^3$ and $y \in [0, 3]^2$. -/
def benchmarkMILP : MixedIntegerLinearProgram (Fin 3) (Fin 3) (Fin 2) where
  c := ![-3, -4, -1]
  d := ![3, 1]
  A := Matrix.of ![![2, 2, 1], ![-2, 1, 2], ![0, 0, 0]]
  B := Matrix.of ![![-1, 0], ![0, 0], ![0, 1]]
  g := ![5, 5, 2]
  lInt := ![0, 0, 0]
  uInt := ![1, 2, 4]
  lCont := ![0, 0]
  uCont := ![3, 3]

/-- Explicit expansion of `benchmarkMILP.obj x y` in coordinates. -/
lemma benchmarkMILP_obj_eq (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    benchmarkMILP.obj x y = -3 * x 0 - 4 * x 1 - x 2 + 3 * y 0 + y 1 := by
  simp only [MixedIntegerLinearProgram.obj_apply, benchmarkMILP, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit coordinatewise characterization of `benchmarkMILP.IsLPFeasible x y`. -/
lemma benchmarkMILP_isLPFeasible_iff {x : Fin 3 → ℝ} {y : Fin 2 → ℝ} :
    benchmarkMILP.IsLPFeasible x y ↔
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ 4 ∧
        0 ≤ y 0 ∧ y 0 ≤ 3 ∧ 0 ≤ y 1 ∧ y 1 ≤ 3 ∧
        2 * x 0 + 2 * x 1 + x 2 - y 0 ≤ 5 ∧
        -2 * x 0 + x 1 + 2 * x 2 ≤ 5 ∧
        y 1 ≤ 2 := by
  have hfin3 (P : Fin 3 → Prop) : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have hfin2 (Q : Fin 2 → Prop) : (∀ j, Q j) ↔ Q 0 ∧ Q 1 :=
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩
  simp only [MixedIntegerLinearProgram.isLPFeasible_iff, Set.mem_Icc, Pi.le_def, hfin3, hfin2,
    MixedIntegerLinearProgram.constraintLHS_apply, benchmarkMILP, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨⟨⟨hx0l, hx1l, hx2l⟩, hx0u, hx1u, hx2u⟩, ⟨⟨hy0l, hy1l⟩, hy0u, hy1u⟩, hc0, hc1, hc2⟩
    exact ⟨hx0l, hx0u, hx1l, hx1u, hx2l, hx2u, hy0l, hy0u, hy1l, hy1u,
      by linarith, by linarith, by linarith⟩
  · rintro ⟨hx0l, hx0u, hx1l, hx1u, hx2l, hx2u, hy0l, hy0u, hy1l, hy1u, hc0, hc1, hc2⟩
    exact ⟨⟨⟨hx0l, hx1l, hx2l⟩, hx0u, hx1u, hx2u⟩, ⟨⟨hy0l, hy1l⟩, hy0u, hy1u⟩,
      by linarith, by linarith, by linarith⟩

/-- The all-zero point `(0, 0)` is MILP-feasible for `benchmarkMILP`. -/
theorem benchmarkMILP_isMILPFeasible_zero :
    benchmarkMILP.IsMILPFeasible 0 0 := by
  refine ⟨zero_mem_intPoints, benchmarkMILP_isLPFeasible_iff.mpr ?_⟩
  norm_num

/-- Objective value of the all-zero solution `(0, 0)` on `benchmarkMILP`. -/
lemma benchmarkMILP_obj_zero : benchmarkMILP.obj 0 0 = 0 := benchmarkMILP.obj_zero

/-- The suboptimal incumbent `(![1, 1, 1], ![0, 0])` is MILP-feasible for `benchmarkMILP`. -/
theorem benchmarkMILP_isMILPFeasible_subopt :
    benchmarkMILP.IsMILPFeasible ![1, 1, 1] ![0, 0] := by
  refine ⟨⟨![1, 1, 1], by ext i; fin_cases i <;> norm_num⟩,
    benchmarkMILP_isLPFeasible_iff.mpr ?_⟩
  norm_num

/-- Objective value `-8` of the suboptimal incumbent `(![1, 1, 1], ![0, 0])` on `benchmarkMILP`. -/
lemma benchmarkMILP_obj_subopt : benchmarkMILP.obj ![1, 1, 1] ![0, 0] = -8 := by
  rw [benchmarkMILP_obj_eq]; norm_num

/-- The point `(![0, 2, 1], ![0, 0])` is MILP-feasible for `benchmarkMILP`. -/
theorem benchmarkMILP_isMILPFeasible_opt :
    benchmarkMILP.IsMILPFeasible ![0, 2, 1] ![0, 0] := by
  refine ⟨⟨![0, 2, 1], by ext i; fin_cases i <;> norm_num⟩,
    benchmarkMILP_isLPFeasible_iff.mpr ?_⟩
  norm_num

/-- Objective value `-9` of the optimal solution `(![0, 2, 1], ![0, 0])` on `benchmarkMILP`. -/
lemma benchmarkMILP_obj_opt : benchmarkMILP.obj ![0, 2, 1] ![0, 0] = -9 := by
  rw [benchmarkMILP_obj_eq]; norm_num

/-- **Global MILP optimality on `benchmarkMILP`.** Every MILP-feasible solution `(x, y)` of
`benchmarkMILP` has objective value at least `-9`. -/
theorem benchmarkMILP_milp_obj_ge {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hfeas : benchmarkMILP.IsMILPFeasible x y) :
    -9 ≤ benchmarkMILP.obj x y := by
  rcases hfeas with ⟨hxInt, hlp⟩
  obtain ⟨z₀, hz₀⟩ := mem_intPoints_iff.mp hxInt 0
  obtain ⟨z₁, hz₁⟩ := mem_intPoints_iff.mp hxInt 1
  rcases benchmarkMILP_isLPFeasible_iff.mp hlp with
    ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi, hx2_lo, -, hy0_lo, -, hy1_lo, -, hrow0, -, -⟩
  have hz₀_lo : 0 ≤ z₀ := by exact_mod_cast hz₀.trans_ge hx0_lo
  have hz₀_hi : z₀ ≤ 1 := by exact_mod_cast hz₀.trans_le hx0_hi
  have hz₁_lo : 0 ≤ z₁ := by exact_mod_cast hz₁.trans_ge hx1_lo
  have hz₁_hi : z₁ ≤ 2 := by exact_mod_cast hz₁.trans_le hx1_hi
  rw [benchmarkMILP_obj_eq]
  have hcases : z₀ + 2 * z₁ ≤ 4 ∨ z₀ = 1 ∧ z₁ = 2 := by omega
  rcases hcases with hle | ⟨rfl, rfl⟩
  · have hlin : x 0 + 2 * x 1 ≤ 4 := by
      have hcast : ((z₀ + 2 * z₁ : ℤ) : ℝ) ≤ 4 := by exact_mod_cast hle
      push_cast at hcast
      linarith [hz₀, hz₁]
    linarith
  · simp only [Int.cast_one, Int.cast_ofNat] at hz₀ hz₁
    linarith

/-- The fractional point `(![1 / 2, 2, 0], ![0, 0])` is feasible for the LP relaxation of
`benchmarkMILP`. -/
theorem benchmarkMILP_isLPFeasible_lpOpt :
    benchmarkMILP.IsLPFeasible ![1 / 2, 2, 0] ![0, 0] := by
  rw [benchmarkMILP_isLPFeasible_iff]; norm_num

/-- The LP relaxation point `(![1 / 2, 2, 0], ![0, 0])` achieves objective `-19 / 2` (`< -9`),
witnessing a strict integrality gap on `benchmarkMILP`. -/
lemma benchmarkMILP_obj_lpOpt : benchmarkMILP.obj ![1 / 2, 2, 0] ![0, 0] = -19 / 2 := by
  rw [benchmarkMILP_obj_eq]; norm_num

/-- Global LP relaxation lower bound `-19 / 2` across all LP-feasible points of `benchmarkMILP`. -/
theorem benchmarkMILP_lp_obj_ge {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hfeas : benchmarkMILP.IsLPFeasible x y) :
    -19 / 2 ≤ benchmarkMILP.obj x y := by
  rcases benchmarkMILP_isLPFeasible_iff.mp hfeas with
    ⟨-, -, -, hx1_hi, hx2_lo, -, hy0_lo, -, hy1_lo, -, hrow0, -, -⟩
  rw [benchmarkMILP_obj_eq]
  linarith

/-- Primal gap `1` of the initial all-zero feasible candidate (`zObj = 0`) relative to the MILP
optimum (`zOpt = -9`) on `benchmarkMILP`. -/
theorem benchmarkMILP_primalGap_zero : primalGap true 0 (-9) = 1 := by
  rw [primalGap_of_nonneg_mul (by norm_num)]; norm_num

/-- Primal gap `1 / 9` of the suboptimal MILP incumbent (`zObj = -8`) relative to the MILP optimum
(`zOpt = -9`) on `benchmarkMILP`. -/
theorem benchmarkMILP_primalGap_subopt : primalGap true (-8) (-9) = 1 / 9 := by
  rw [primalGap_of_nonneg_mul (by norm_num)]; norm_num

/-- Primal gap `0` at the global MILP optimum (`zObj = -9`, `zOpt = -9`) on `benchmarkMILP`. -/
theorem benchmarkMILP_primalGap_opt : primalGap true (-9) (-9) = 0 :=
  primalGap_self (-9)

end BenchmarkMILP

end Optimization
