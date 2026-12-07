module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Min-max relations for tuples
   of operators in terms of component spaces", arXiv:2503.10128v2,
   https://arxiv.org/abs/2503.10128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.CompactOperatorExtreme
public import PaperLib.Analysis.Normed.SingerExtreme
public import PaperLib.Analysis.NormedSpace.PiLpDual

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Shared Definitions for Operator Tuples in $\ell_p^d$-Sums

This file defines the canonical operator-tuple carriers and $d$-dimensional parameter subspaces
used throughout the formalization of Arpita Mal, *"Min-max relations for tuples of operators in
terms of component spaces"* (`arXiv:2503.10128v2`):

* `tupleOp`: associates to a finite family `T : ∀ i : ι, X →L[𝕜] Y i` the bounded linear
  operator `x ↦ WithLp.toLp p (fun i ↦ T i x)` into `PiLp p Y` (`1 ≤ p ≤ ∞`).
* `compactTupleOp`: restricts `tupleOp` to compact operators
  `T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)`, landing in
  `compactOperator (RingHom.id 𝕜) X (PiLp p Y)`.
* `scalarTuple`: coordinatewise scalar multiplication `z • S := fun i ↦ z i • S i` (`𝐳𝒮`).
* `tupleSpan`, `tupleOpSpan`, `compactTupleOpSpan`: the $d$-dimensional parameter subspaces
  `𝔽^d 𝒮 = {𝐳𝒮 : 𝐳 ∈ 𝔽^d}` in tuple space, bounded operator space, and compact operator space.
* `compactFunctionalTupleOp`, `compactFunctionalTupleOfOp`: canonical identification of compact
  operators into `PiLp p (fun _ : ι ↦ 𝕜)` with tuples of continuous linear functionals in
  `StrongDual 𝕜 X`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2503_10128

section TupleOperators

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

private lemma norm_piLp_le_sum (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : PiLp p Y) :
    ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  classical
  have hv : v = ∑ i : ι, PiLp.single p i (v i) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [PiLp.ofLp_single, Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  calc
    ‖v‖ = ‖∑ i : ι, PiLp.single p i (v i)‖ := by conv_lhs => rw [hv]
    _ ≤ ∑ i : ι, ‖PiLp.single p i (v i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.norm_single]

/-- The bounded linear operator `x ↦ (T i x)_{i : ι} : X →L[𝕜] PiLp p Y` induced by a finite
family `T : ∀ i : ι, X →L[𝕜] Y i`. -/
noncomputable def tupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i : ι, X →L[𝕜] Y i) :
    X →L[𝕜] PiLp p Y :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp p (fun i ↦ T i x)
      map_add' := fun x₁ x₂ ↦ by
        ext i
        simp
      map_smul' := fun c x ↦ by
        ext i
        simp }
    (∑ i : ι, ‖T i‖)
    (fun x ↦ by
      calc
        ‖WithLp.toLp p (fun i ↦ T i x)‖ ≤ ∑ i : ι, ‖T i x‖ :=
          norm_piLp_le_sum p (WithLp.toLp p (fun i ↦ T i x))
        _ ≤ ∑ i : ι, ‖T i‖ * ‖x‖ := Finset.sum_le_sum fun i _ ↦ (T i).le_opNorm x
        _ = (∑ i : ι, ‖T i‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm)

/-- Definitional evaluation formula for `tupleOp`. -/
theorem tupleOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i : ι, X →L[𝕜] Y i) (x : X) :
    tupleOp p T x = WithLp.toLp p (fun i ↦ T i x) := by
  rfl

/-- Coordinatewise evaluation of `tupleOp`. -/
@[simp, grind =]
theorem tupleOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i : ι, X →L[𝕜] Y i) (x : X) (i : ι) :
    (tupleOp p T x) i = T i x := by
  rfl

/-- `tupleOp` sends the zero tuple to the zero operator. -/
@[simp]
theorem tupleOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    tupleOp p (0 : ∀ i : ι, X →L[𝕜] Y i) = 0 := by
  ext x i
  simp

/-- `tupleOp` preserves addition of operator tuples. -/
@[simp]
theorem tupleOp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (T S : ∀ i : ι, X →L[𝕜] Y i) :
    tupleOp p (T + S) = tupleOp p T + tupleOp p S := by
  ext x i
  simp

/-- `tupleOp` preserves subtraction of operator tuples. -/
@[simp]
theorem tupleOp_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (T S : ∀ i : ι, X →L[𝕜] Y i) :
    tupleOp p (T - S) = tupleOp p T - tupleOp p S := by
  ext x i
  simp

/-- `tupleOp` preserves negation of operator tuples. -/
@[simp]
theorem tupleOp_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ∀ i : ι, X →L[𝕜] Y i) :
    tupleOp p (-T) = -tupleOp p T := by
  ext x i
  simp

/-- `tupleOp` preserves scalar multiplication of operator tuples. -/
@[simp]
theorem tupleOp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : 𝕜) (T : ∀ i : ι, X →L[𝕜] Y i) :
    tupleOp p (c • T) = c • tupleOp p T := by
  ext x i
  simp

variable (𝕜 X Y) in
/-- `tupleOp` as a `𝕜`-linear map from tuples `(∀ i : ι, X →L[𝕜] Y i)` to `X →L[𝕜] PiLp p Y`. -/
noncomputable def tupleOpLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ i : ι, X →L[𝕜] Y i) →ₗ[𝕜] (X →L[𝕜] PiLp p Y) where
  toFun := tupleOp p
  map_add' := tupleOp_add p
  map_smul' := tupleOp_smul p

/-- Componentwise norm bound `‖T i x‖ ≤ ‖tupleOp p T x‖`. -/
theorem norm_apply_le_norm_tupleOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, X →L[𝕜] Y i) (x : X) (i : ι) :
    ‖T i x‖ ≤ ‖tupleOp p T x‖ :=
  PiLp.norm_apply_le (tupleOp p T x) i

/-- Componentwise operator norm bound `‖T i‖ ≤ ‖tupleOp p T‖`. -/
theorem norm_le_norm_tupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, X →L[𝕜] Y i) (i : ι) :
    ‖T i‖ ≤ ‖tupleOp p T‖ := by
  refine (T i).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  exact (norm_apply_le_norm_tupleOp_apply p T x i).trans ((tupleOp p T).le_opNorm x)

/-- If every component operator `T i` is compact, then `tupleOp p T` is a compact operator. -/
theorem isCompactOperator_tupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {T : ∀ i : ι, X →L[𝕜] Y i} (hT : ∀ i : ι, IsCompactOperator (T i)) :
    IsCompactOperator (tupleOp p T) := by
  classical
  have hdecomp : (tupleOp p T : X → PiLp p Y) =
      fun x ↦ ∑ i : ι, PiLp.single p i (T i x) := by
    ext x j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [PiLp.ofLp_single, Pi.single_eq_of_ne hij.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hsum_comp : ∀ u : Finset ι,
      IsCompactOperator (fun x : X ↦ ∑ i ∈ u, PiLp.single p i (T i x)) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact isCompactOperator_zero
    | @insert a u' ha ih =>
        have hstep : (fun x : X ↦ ∑ i ∈ insert a u', PiLp.single p i (T i x)) =
            (fun x : X ↦ PiLp.single p a (T a x)) +
              (fun x : X ↦ ∑ i ∈ u', PiLp.single p i (T i x)) := by
          funext x
          exact Finset.sum_insert ha
        rw [hstep]
        refine IsCompactOperator.add ?_ ih
        have hsingle_cont : Continuous (fun v : Y a ↦ (PiLp.single p a v : PiLp p Y)) :=
          (PiLp.continuousLinearEquiv p 𝕜 Y).symm.continuous.comp
            (continuous_pi fun j ↦ by
              by_cases hj : j = a
              · subst hj
                simp only [Pi.single_eq_same]
                exact continuous_id
              · simp [hj, continuous_const])
        exact (hT a).continuous_comp hsingle_cont
  rw [hdecomp]
  exact hsum_comp Finset.univ

/-- The compact operator `compactOperator (RingHom.id 𝕜) X (PiLp p Y)` induced by a finite tuple
of compact operators `T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)`. -/
noncomputable def compactTupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    compactOperator (RingHom.id 𝕜) X (PiLp p Y) :=
  ⟨tupleOp p (fun i ↦ (T i : X →L[𝕜] Y i)),
    isCompactOperator_tupleOp p (fun i ↦ (T i).2)⟩

/-- Coercion of `compactTupleOp p T` to `X →L[𝕜] PiLp p Y`. -/
@[simp]
theorem coe_compactTupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    (compactTupleOp p T : X →L[𝕜] PiLp p Y) = tupleOp p (fun i ↦ (T i : X →L[𝕜] Y i)) := by
  rfl

/-- Coordinatewise evaluation of `compactTupleOp p T`. -/
@[grind =]
theorem compactTupleOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) (x : X) (i : ι) :
    ((compactTupleOp p T : X →L[𝕜] PiLp p Y) x) i = (T i : X →L[𝕜] Y i) x := by
  rfl

/-- `compactTupleOp` preserves zero. -/
@[simp]
theorem compactTupleOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    compactTupleOp p (0 : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) = 0 := by
  ext x i
  simp

/-- `compactTupleOp` preserves addition. -/
@[simp]
theorem compactTupleOp_add (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    compactTupleOp p (T + S) = compactTupleOp p T + compactTupleOp p S := by
  ext x i
  simp

/-- `compactTupleOp` preserves subtraction. -/
@[simp]
theorem compactTupleOp_sub (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    compactTupleOp p (T - S) = compactTupleOp p T - compactTupleOp p S := by
  ext x i
  simp

/-- `compactTupleOp` preserves negation. -/
@[simp]
theorem compactTupleOp_neg (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    compactTupleOp p (-T) = -compactTupleOp p T := by
  ext x i
  simp

/-- `compactTupleOp` preserves scalar multiplication. -/
@[simp]
theorem compactTupleOp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : 𝕜)
    (T : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    compactTupleOp p (c • T) = c • compactTupleOp p T := by
  ext x i
  simp

variable (𝕜 X Y) in
/-- `compactTupleOp` as a `𝕜`-linear map on tuples of compact operators. -/
noncomputable def compactTupleOpLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) →ₗ[𝕜]
      compactOperator (RingHom.id 𝕜) X (PiLp p Y) where
  toFun := compactTupleOp p
  map_add' := compactTupleOp_add p
  map_smul' := compactTupleOp_smul p

end TupleOperators

/-! ### Coordinatewise scalar action and $d$-dimensional subspaces $\mathbb{F}^d \mathcal{S}$ -/

section TupleSubspaces

variable {𝕜 ι : Type*} [Semiring 𝕜] {E : ι → Type*}
  [∀ i, AddCommMonoid (E i)] [∀ i, Module 𝕜 (E i)]

/-- Coordinatewise scaling `𝐳𝒮 := (z i • S i)_{i : ι}` of a tuple `S` by `z : ι → 𝕜`. -/
def scalarTuple (z : ι → 𝕜) (S : ∀ i : ι, E i) : ∀ i : ι, E i :=
  fun i ↦ z i • S i

/-- Coordinatewise evaluation of `scalarTuple`. -/
@[simp, grind =]
theorem scalarTuple_apply (z : ι → 𝕜) (S : ∀ i : ι, E i) (i : ι) :
    scalarTuple z S i = z i • S i := by
  rfl

/-- `scalarTuple` with zero coefficients vanishes. -/
@[simp]
theorem scalarTuple_zero_left (S : ∀ i : ι, E i) :
    scalarTuple (0 : ι → 𝕜) S = 0 := by
  ext i
  simp

/-- `scalarTuple` of the zero tuple vanishes. -/
@[simp]
theorem scalarTuple_zero_right (z : ι → 𝕜) :
    scalarTuple z (0 : ∀ i : ι, E i) = 0 := by
  ext i
  simp

/-- `scalarTuple` is additive in the scalar tuple `z`. -/
@[simp]
theorem scalarTuple_add_left (z₁ z₂ : ι → 𝕜) (S : ∀ i : ι, E i) :
    scalarTuple (z₁ + z₂) S = scalarTuple z₁ S + scalarTuple z₂ S := by
  ext i
  simp [add_smul]

/-- `scalarTuple` is homogeneous in the scalar tuple `z`. -/
@[simp]
theorem scalarTuple_smul_left (c : 𝕜) (z : ι → 𝕜) (S : ∀ i : ι, E i) :
    scalarTuple (c • z) S = c • scalarTuple z S := by
  ext i
  simp [mul_smul]

variable (𝕜) in
/-- The `𝕜`-linear parameterization `z ↦ scalarTuple z S` spanning `𝔽^d 𝒮`. -/
def scalarTupleLinearMap (S : ∀ i : ι, E i) : (ι → 𝕜) →ₗ[𝕜] (∀ i : ι, E i) where
  toFun z := scalarTuple z S
  map_add' z₁ z₂ := scalarTuple_add_left z₁ z₂ S
  map_smul' c z := scalarTuple_smul_left c z S

variable (𝕜) in
/-- The $d$-dimensional parameter subspace `𝔽^d 𝒮 := {𝐳𝒮 : 𝐳 ∈ 𝔽^d}` inside `∀ i : ι, E i`. -/
def tupleSpan (S : ∀ i : ι, E i) : Submodule 𝕜 (∀ i : ι, E i) :=
  LinearMap.range (scalarTupleLinearMap 𝕜 S)

/-- Membership characterization for `tupleSpan 𝕜 S`. -/
@[simp, grind =]
theorem mem_tupleSpan_iff (S : ∀ i : ι, E i) (U : ∀ i : ι, E i) :
    U ∈ tupleSpan 𝕜 S ↔ ∃ z : ι → 𝕜, U = scalarTuple z S := by
  simp only [tupleSpan, LinearMap.mem_range, scalarTupleLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, eq_comm]

end TupleSubspaces

section OperatorTupleSubspaces

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

variable (𝕜) in
/-- The $d$-dimensional parameter subspace `{tupleOp p (scalarTuple z S) : z : ι → 𝕜}` inside
`X →L[𝕜] PiLp p Y`. -/
noncomputable def tupleOpSpan (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : ∀ i : ι, X →L[𝕜] Y i) :
    Submodule 𝕜 (X →L[𝕜] PiLp p Y) :=
  LinearMap.range ((tupleOpLinearMap 𝕜 X Y p).comp (scalarTupleLinearMap 𝕜 S))

/-- Membership characterization for `tupleOpSpan 𝕜 p S`. -/
@[simp, grind =]
theorem mem_tupleOpSpan_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : ∀ i : ι, X →L[𝕜] Y i)
    (U : X →L[𝕜] PiLp p Y) :
    U ∈ tupleOpSpan 𝕜 p S ↔ ∃ z : ι → 𝕜, U = tupleOp p (scalarTuple z S) := by
  simp only [tupleOpSpan, LinearMap.mem_range, LinearMap.comp_apply, tupleOpLinearMap,
    scalarTupleLinearMap, LinearMap.coe_mk, AddHom.coe_mk, eq_comm]

/-- `tupleOpSpan 𝕜 p S` is finite-dimensional over `𝕜`. -/
instance finiteDimensional_tupleOpSpan (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : ∀ i : ι, X →L[𝕜] Y i) :
    FiniteDimensional 𝕜 (tupleOpSpan 𝕜 p S) :=
  LinearMap.finiteDimensional_range _

variable (𝕜) in
/-- The $d$-dimensional parameter subspace `{compactTupleOp p (scalarTuple z S) : z : ι → 𝕜}`
inside `compactOperator (RingHom.id 𝕜) X (PiLp p Y)`. -/
noncomputable def compactTupleOpSpan (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    Submodule 𝕜 (compactOperator (RingHom.id 𝕜) X (PiLp p Y)) :=
  LinearMap.range ((compactTupleOpLinearMap 𝕜 X Y p).comp (scalarTupleLinearMap 𝕜 S))

/-- Membership characterization for `compactTupleOpSpan 𝕜 p S`. -/
@[simp, grind =]
theorem mem_compactTupleOpSpan_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i))
    (U : compactOperator (RingHom.id 𝕜) X (PiLp p Y)) :
    U ∈ compactTupleOpSpan 𝕜 p S ↔ ∃ z : ι → 𝕜, U = compactTupleOp p (scalarTuple z S) := by
  simp only [compactTupleOpSpan, LinearMap.mem_range, LinearMap.comp_apply,
    compactTupleOpLinearMap, scalarTupleLinearMap, LinearMap.coe_mk, AddHom.coe_mk, eq_comm]

/-- `compactTupleOpSpan 𝕜 p S` is finite-dimensional over `𝕜`. -/
instance finiteDimensional_compactTupleOpSpan (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (S : ∀ i : ι, compactOperator (RingHom.id 𝕜) X (Y i)) :
    FiniteDimensional 𝕜 (compactTupleOpSpan 𝕜 p S) :=
  LinearMap.finiteDimensional_range _

end OperatorTupleSubspaces

/-! ### Identification of $\mathcal{K}(\mathcal{X}, \ell_p^d)$ with tuples of functionals -/

section FunctionalTuples

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every continuous linear functional `f : StrongDual 𝕜 X` as a rank-one compact operator in
`compactOperator (RingHom.id 𝕜) X 𝕜`. -/
noncomputable def strongDualToCompact (f : StrongDual 𝕜 X) :
    compactOperator (RingHom.id 𝕜) X 𝕜 :=
  ⟨f, by
    have heq : f = (ContinuousLinearMap.rankOneCompact f (1 : 𝕜) : X →L[𝕜] 𝕜) := by
      ext x; simp
    rw [heq]
    exact (ContinuousLinearMap.rankOneCompact f (1 : 𝕜)).2⟩

/-- Coercion of `strongDualToCompact f` to `StrongDual 𝕜 X`. -/
@[simp]
theorem coe_strongDualToCompact (f : StrongDual 𝕜 X) :
    (strongDualToCompact f : StrongDual 𝕜 X) = f := by
  rfl

/-- `strongDualToCompact` preserves scalar multiplication. -/
@[simp]
theorem strongDualToCompact_smul (c : 𝕜) (f : StrongDual 𝕜 X) :
    strongDualToCompact (c • f) = c • strongDualToCompact f := by
  rfl

/-- A tuple of functionals `f : ι → StrongDual 𝕜 X` viewed as a compact operator in
`compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))`. -/
noncomputable def compactFunctionalTupleOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ι → StrongDual 𝕜 X) :
    compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜)) :=
  compactTupleOp p (fun i ↦ strongDualToCompact (f i))

/-- Coordinatewise evaluation of `compactFunctionalTupleOp`. -/
@[simp, grind =]
theorem compactFunctionalTupleOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ι → StrongDual 𝕜 X) (x : X) (i : ι) :
    ((compactFunctionalTupleOp p f : X →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜)) x) i = f i x := by
  rfl

/-- The coordinate functionals `(f_1, ..., f_d)` extracted from a compact operator
`T : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))`. -/
noncomputable def compactFunctionalTupleOfOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))) (i : ι) :
    StrongDual 𝕜 X :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ 𝕜) i).comp
    ((PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).toContinuousLinearMap.comp T.1)

/-- Coordinatewise evaluation of `compactFunctionalTupleOfOp`. -/
@[simp, grind =]
theorem compactFunctionalTupleOfOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))) (i : ι) (x : X) :
    compactFunctionalTupleOfOp p T i x = (T.1 x) i := by
  rfl

/-- Every `T : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))` is realized by its
coordinate functional tuple `compactFunctionalTupleOfOp p T`. -/
@[simp]
theorem compactFunctionalTupleOp_compactFunctionalTupleOfOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (T : compactOperator (RingHom.id 𝕜) X (PiLp p (fun _ : ι ↦ 𝕜))) :
    compactFunctionalTupleOp p (compactFunctionalTupleOfOp p T) = T := by
  ext x i
  rfl

/-- The parameter subspace `compactTupleOpSpan 𝕜 p (fun i ↦ strongDualToCompact (g i))` coincides
with `compactTupleOpSpan 𝕜 p` on `compactFunctionalTupleOfOp p S`. -/
theorem compactFunctionalTupleSpan_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : ι → StrongDual 𝕜 X) :
    compactTupleOpSpan 𝕜 p (fun i ↦ strongDualToCompact (g i)) =
      LinearMap.range
        ((compactTupleOpLinearMap 𝕜 X (fun _ : ι ↦ 𝕜) p).comp
          (scalarTupleLinearMap 𝕜 (fun i ↦ strongDualToCompact (g i)))) := by
  rfl

end FunctionalTuples

end Papers.arxiv_2503_10128
