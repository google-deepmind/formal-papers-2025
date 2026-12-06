module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.AugmentedLagrangian
public import Papers.arxiv_2507_20386.DualPenaltyAndScaling
public import Papers.arxiv_2507_20386.StoppingAndMultiBlock

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stalling Counterexample for the Augmented Mixing Method

Formalization of the two-block $1\times 1$ stalling counterexample from Section 4.5 (`sec:fail`,
`eq:counter_example_multi_block`) of Brosch, Schwiddessen, and Wiegele (`arXiv:2507.20386`,
DOI `10.1080/10556788.2026.2683647`) under standard Lean axioms:

1. **Multi-block data and canonical embedding**: `scalarSymm`, `counterExampleMultiSdp`,
   `counterExampleMixedSdp`, `twoColFactor`, `scalarPairFactor`, and `multiScalarFactor`.
2. **Standing assumptions and optimality**: linear independence, primal and dual Slater strict
   feasibility (`counterExampleMultiSdp_slater_and_linearIndep`), and KKT optimality with unique
   optimal value `1` (`counterExampleMultiSdp_kkt_and_unique_optimal`).
3. **Augmented Lagrangian analysis and stalling**: closed-form `augLag` evaluations
   (`augLag_counterExample_twoColFactor`, `augLag_counterExample_scalar`,
   `augLag_counterExample_at_sqrt_three_halves`, `augLag_counterExample_zero_v2`), the printed
   constant discrepancy (`counterExample_line584_discrepancy`), strict local maximality at
   $v_1 = 0$, global minimality at $v_2 = \sqrt{3/2}$, vanishing `augLagGrad` at a
   primal-infeasible point, and unbounded $(+1, -1)^\top$ dual drift under any positive penalty
   schedule (`counterExample_stalling_for_any_penalty_schedule`).

## Main declarations

- `Papers.arxiv_2507_20386.scalarSymm`, `Papers.arxiv_2507_20386.counterExampleMultiSdp`,
  `Papers.arxiv_2507_20386.counterExampleMixedSdp`, `Papers.arxiv_2507_20386.twoColFactor`,
  `Papers.arxiv_2507_20386.scalarPairFactor`, `Papers.arxiv_2507_20386.multiScalarFactor`,
  `Papers.arxiv_2507_20386.counterExampleMultiSdp_slater_and_linearIndep`,
  `Papers.arxiv_2507_20386.counterExampleMultiSdp_kkt_and_unique_optimal`,
  `Papers.arxiv_2507_20386.augLag_counterExample_twoColFactor`,
  `Papers.arxiv_2507_20386.augLag_counterExample_scalar`,
  `Papers.arxiv_2507_20386.augLag_counterExample_at_sqrt_three_halves`,
  `Papers.arxiv_2507_20386.augLag_counterExample_zero_v2`,
  `Papers.arxiv_2507_20386.counterExample_line584_discrepancy`,
  `Papers.arxiv_2507_20386.augLag_counterExample_isLocalMax_u1`,
  `Papers.arxiv_2507_20386.augLag_counterExample_isMinOn_u2`,
  `Papers.arxiv_2507_20386.augLagGrad_counterExample_eq_zero`,
  `Papers.arxiv_2507_20386.dualEqUpdate_counterExample_drift`,
  `Papers.arxiv_2507_20386.counterExample_stalling_for_any_penalty_schedule`.

## Source correspondence

- Section 4.5 (`sec:fail`, `eq:counter_example_multi_block`, `main.tex:565-589`).

## Formalization Notes

- In `arXiv:2507.20386` (`main.tex` line 584), the displayed evaluation of
  $\mathcal{L}(0, v_2, y; \mu)$ at $y = (2, -2)^\top$ prints `1` for the constant term in
  `1 + (\mu/2)(2 - v_2^2)^2 + (\mu/2)(1 - v_2^2)^2`. Evaluating
  $y_1(2 - v_2^2) + y_2(1 - v_2^2)$ at $y = (2, -2)^\top$ gives $2(2 - v_2^2) - 2(1 - v_2^2) = 2$
  (matching line 582 at $v_1 = 0, v_2 = \sqrt{3/2}$); formalized in
  `counterExample_line584_discrepancy`.
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### Private algebraic, block-diagonal, and dual-slack utilities -/

private lemma blockDiag_11_entry
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![1, 1] : Fin 2 → ℕ) r)))
    {i j r₁ r₂ : Fin 2} {k₁ : Fin ((![1, 1] : Fin 2 → ℕ) r₁)}
    {k₂ : Fin ((![1, 1] : Fin 2 → ℕ) r₂)}
    (hi : i.1 = (finSigmaFinEquiv ⟨r₁, k₁⟩).1) (hj : j.1 = (finSigmaFinEquiv ⟨r₂, k₂⟩).1) :
    ((blockDiagSymm A).toMatrix : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (blockDiagSymm A).toMatrix (finSigmaFinEquiv ⟨r₁, k₁⟩) (finSigmaFinEquiv ⟨r₂, k₂⟩) :=
  congrArg₂ (blockDiagSymm A).toMatrix (Fin.ext hi) (Fin.ext hj)

private lemma blockDiag_11_apply
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![1, 1] : Fin 2 → ℕ) r))) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := (blockDiagSymm A).toMatrix
    M 0 0 = (A 0).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = (A 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  ⟨(blockDiag_11_entry A (r₁ := 0) (r₂ := 0) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨0, by decide⟩)
      (by simp) (by simp)).trans
      (toMatrix_blockDiagSymm_apply_eq A 0 ⟨0, by decide⟩ ⟨0, by decide⟩),
   (blockDiag_11_entry A (r₁ := 0) (r₂ := 1) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨0, by decide⟩)
      (by simp) (by simp)).trans
      (toMatrix_blockDiagSymm_apply_ne A (r₁ := 0) (r₂ := 1) (by decide)
        ⟨0, by decide⟩ ⟨0, by decide⟩),
   (blockDiag_11_entry A (r₁ := 1) (r₂ := 0) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨0, by decide⟩)
      (by simp) (by simp)).trans
      (toMatrix_blockDiagSymm_apply_ne A (r₁ := 1) (r₂ := 0) (by decide)
        ⟨0, by decide⟩ ⟨0, by decide⟩),
   (blockDiag_11_entry A (r₁ := 1) (r₂ := 1) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨0, by decide⟩)
      (by simp) (by simp)).trans
      (toMatrix_blockDiagSymm_apply_eq A 1 ⟨0, by decide⟩ ⟨0, by decide⟩)⟩

private lemma toMatrix_multiDualSlack_mb0 {q : ℕ} {n : Fin q → ℕ} {mₐ : ℕ}
    (M : MultiBlockSdp n mₐ 0) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin 0)) (r : Fin q) :
    (M.dualSlack yₐ y_b r).toMatrix =
      (M.C r).toMatrix - ∑ i : Fin mₐ, yₐ.ofLp i • (M.A i r).toMatrix := by
  rw [MultiBlockSdp.dualSlack_apply, Subsingleton.elim y_b 0, MultiBlockSdp.ineqAdjoint_def,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, map_sub, MultiBlockSdp.eqAdjoint_def]
  simp

/-! ### 1. Multi-block data, canonical embedding, Slater, and KKT optimality -/

section CounterExampleOneSetup

/-- Symmetric $1\times 1$ matrix in `Matrix.SymmFrobenius (Fin 1)` with sole entry `a`. -/
@[expose] def scalarSymm (a : ℝ) : Matrix.SymmFrobenius (Fin 1) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ : Fin 1 ↦ a) (by ext; rfl)

lemma scalarSymm_def (a : ℝ) :
    scalarSymm a = Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ : Fin 1 ↦ a) (by ext; rfl) :=
  rfl
@[simp, grind =] lemma toMatrix_scalarSymm (a : ℝ) :
    (scalarSymm a).toMatrix = Matrix.of fun _ _ : Fin 1 ↦ a := rfl
/-- The zero $1\times 1$ symmetric matrix equals `scalarSymm 0`. -/
lemma scalarSymm_zero : scalarSymm 0 = 0 := by ext i j; fin_cases i; fin_cases j; simp
/-- The $1\times 1$ identity symmetric matrix equals `scalarSymm 1`. -/
lemma scalarSymm_one : scalarSymm 1 =
    Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.isSymm_one := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Trace inner product on the left with `scalarSymm a`. -/
lemma inner_scalarSymm_left (a : ℝ) (X : Matrix.SymmFrobenius (Fin 1)) :
    inner ℝ (scalarSymm a) X = a * X.toMatrix 0 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
    toMatrix_scalarSymm, Matrix.of_apply]

/-- Two-block $1\times 1$ SDP counterexample: minimize $x_1$ subject to $x_1 + x_2 = 2$,
$x_2 = 1$, and $x_1, x_2 \in \mathcal{S}_+^1$. -/
@[expose] def counterExampleMultiSdp : MultiBlockSdp ![1, 1] 2 0 where
  C r := match r with | 0 => scalarSymm 1 | 1 => 0
  A i r := match i, r with
    | 0, 0 => scalarSymm 1 | 0, 1 => scalarSymm 1 | 1, 0 => 0 | 1, 1 => scalarSymm 1
  B := Fin.elim0
  a := ![2, 1]
  b := Fin.elim0

@[simp, grind =] lemma counterExampleMultiSdp_C_zero :
    counterExampleMultiSdp.C 0 = scalarSymm 1 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_C_one : counterExampleMultiSdp.C 1 = 0 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_A_zero_zero :
    counterExampleMultiSdp.A 0 0 = scalarSymm 1 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_A_zero_one :
    counterExampleMultiSdp.A 0 1 = scalarSymm 1 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_A_one_zero : counterExampleMultiSdp.A 1 0 = 0 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_A_one_one :
    counterExampleMultiSdp.A 1 1 = scalarSymm 1 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_a_zero : counterExampleMultiSdp.a 0 = 2 := rfl
@[simp, grind =] lemma counterExampleMultiSdp_a_one : counterExampleMultiSdp.a 1 = 1 := rfl

/-- Canonical $2\times 2$ single-block embedding of `counterExampleMultiSdp` via
`MultiBlockSdp.toMixedSdp`. -/
abbrev counterExampleMixedSdp : MixedSdp 2 2 0 := counterExampleMultiSdp.toMixedSdp

/-- Explicit matrix entries of `counterExampleMixedSdp.C`, `A 0`, and `A 1`. -/
lemma counterExampleMixedSdp_entries :
    (counterExampleMixedSdp.C.toMatrix 0 0 = 1 ∧ counterExampleMixedSdp.C.toMatrix 0 1 = 0 ∧
      counterExampleMixedSdp.C.toMatrix 1 0 = 0 ∧ counterExampleMixedSdp.C.toMatrix 1 1 = 0) ∧
    ((counterExampleMixedSdp.A 0).toMatrix 0 0 = 1 ∧
      (counterExampleMixedSdp.A 0).toMatrix 0 1 = 0 ∧
      (counterExampleMixedSdp.A 0).toMatrix 1 0 = 0 ∧
      (counterExampleMixedSdp.A 0).toMatrix 1 1 = 1) ∧
    ((counterExampleMixedSdp.A 1).toMatrix 0 0 = 0 ∧
      (counterExampleMixedSdp.A 1).toMatrix 0 1 = 0 ∧
      (counterExampleMixedSdp.A 1).toMatrix 1 0 = 0 ∧
      (counterExampleMixedSdp.A 1).toMatrix 1 1 = 1) := by
  obtain ⟨hc00, hc01, hc10, hc11⟩ := blockDiag_11_apply counterExampleMultiSdp.C
  obtain ⟨ha00, ha01, ha10, ha11⟩ := blockDiag_11_apply (counterExampleMultiSdp.A 0)
  obtain ⟨hb00, hb01, hb10, hb11⟩ := blockDiag_11_apply (counterExampleMultiSdp.A 1)
  exact ⟨⟨hc00.trans rfl, hc01, hc10, hc11.trans rfl⟩,
    ⟨ha00.trans rfl, ha01, ha10, ha11.trans rfl⟩,
    ⟨hb00.trans rfl, hb01, hb10, hb11.trans rfl⟩⟩

/-- Burer–Monteiro $k \times 2$ factor matrix `(u₁ | u₂)` with columns
`u₁, u₂ : EuclideanSpace ℝ (Fin k)`. -/
@[expose] def twoColFactor {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin 2) ℝ :=
  Matrix.of fun q j ↦ if j = 0 then u₁.ofLp q else u₂.ofLp q

lemma twoColFactor_def {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    twoColFactor u₁ u₂ = Matrix.of fun q j ↦ if j = 0 then u₁.ofLp q else u₂.ofLp q := rfl
@[simp, grind =] lemma twoColFactor_apply_zero {k : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin k)) (q : Fin k) : twoColFactor u₁ u₂ q 0 = u₁.ofLp q := rfl
@[simp, grind =] lemma twoColFactor_apply_one {k : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin k)) (q : Fin k) : twoColFactor u₁ u₂ q 1 = u₂.ofLp q := rfl

/-- Specialization of `twoColFactor` to rank `k = 1` scalar entries `(v₁, v₂)`. -/
@[expose] def scalarPairFactor (v₁ v₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  twoColFactor (WithLp.toLp 2 fun _ ↦ v₁) (WithLp.toLp 2 fun _ ↦ v₂)

lemma scalarPairFactor_def (v₁ v₂ : ℝ) : scalarPairFactor v₁ v₂ =
    twoColFactor (WithLp.toLp 2 fun _ ↦ v₁) (WithLp.toLp 2 fun _ ↦ v₂) := rfl
@[simp, grind =] lemma scalarPairFactor_apply_zero (v₁ v₂ : ℝ) :
    scalarPairFactor v₁ v₂ 0 0 = v₁ := rfl
@[simp, grind =] lemma scalarPairFactor_apply_one (v₁ v₂ : ℝ) :
    scalarPairFactor v₁ v₂ 0 1 = v₂ := rfl

/-- Multi-block rank-`1` Burer–Monteiro factors `(v₁, v₂)` for `MultiBlockSdp ![1, 1]`. -/
@[expose] def multiScalarFactor (v₁ v₂ : ℝ) :
    ∀ r : Fin 2, Matrix (Fin 1) (Fin ((![1, 1] : Fin 2 → ℕ) r)) ℝ
  | 0 => Matrix.of fun _ _ ↦ v₁
  | 1 => Matrix.of fun _ _ ↦ v₂

lemma multiScalarFactor_def (v₁ v₂ : ℝ) (r : Fin 2) : multiScalarFactor v₁ v₂ r =
    match r with | 0 => Matrix.of fun _ _ ↦ v₁ | 1 => Matrix.of fun _ _ ↦ v₂ := rfl

/-- Entries of `bmFactor (twoColFactor u₁ u₂)` in terms of `‖u₁‖ ^ 2`, `‖u₂‖ ^ 2`, and
`inner ℝ u₁ u₂`. -/
lemma toMatrix_bmFactor_twoColFactor {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    (bmFactor (twoColFactor u₁ u₂)).toMatrix 0 0 = ‖u₁‖ ^ 2 ∧
      (bmFactor (twoColFactor u₁ u₂)).toMatrix 1 1 = ‖u₂‖ ^ 2 ∧
      (bmFactor (twoColFactor u₁ u₂)).toMatrix 0 1 = inner ℝ u₁ u₂ ∧
      (bmFactor (twoColFactor u₁ u₂)).toMatrix 1 0 = inner ℝ u₁ u₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toMatrix_bmFactor_apply, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [Real.norm_eq_abs, sq]
  · rw [toMatrix_bmFactor_apply, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [Real.norm_eq_abs, sq]
  · rw [toMatrix_bmFactor_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
  · rw [toMatrix_bmFactor_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Trace inner product with `counterExampleMixedSdp.C`. -/
lemma inner_counterExampleMixed_C (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ counterExampleMixedSdp.C X = X.toMatrix 0 0 := by
  obtain ⟨⟨h00, h01, h10, h11⟩, _, _⟩ := counterExampleMixedSdp_entries
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, h10, h11]; ring

/-- Trace inner product with `counterExampleMixedSdp.A 0`. -/
lemma inner_counterExampleMixed_A0 (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ (counterExampleMixedSdp.A 0) X = X.toMatrix 0 0 + X.toMatrix 1 1 := by
  obtain ⟨_, ⟨h00, h01, h10, h11⟩, _⟩ := counterExampleMixedSdp_entries
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, h10, h11]; ring

/-- Trace inner product with `counterExampleMixedSdp.A 1`. -/
lemma inner_counterExampleMixed_A1 (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ (counterExampleMixedSdp.A 1) X = X.toMatrix 1 1 := by
  obtain ⟨_, _, ⟨h00, h01, h10, h11⟩⟩ := counterExampleMixedSdp_entries
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    h00, h01, h10, h11]; ring

private lemma eqOp_counterExampleMixed_twoColFactor {k : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    (counterExampleMixedSdp.eqOp (bmFactor (twoColFactor u₁ u₂))).ofLp 0 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ∧
      (counterExampleMixedSdp.eqOp (bmFactor (twoColFactor u₁ u₂))).ofLp 1 = ‖u₂‖ ^ 2 := by
  obtain ⟨h00, h11, _, _⟩ := toMatrix_bmFactor_twoColFactor u₁ u₂
  exact ⟨by rw [MixedSdp.eqOp_apply, inner_counterExampleMixed_A0, h00, h11],
    by rw [MixedSdp.eqOp_apply, inner_counterExampleMixed_A1, h11]⟩

/-- Verification of all standing paper assumptions for `counterExampleMultiSdp` and
`counterExampleMixedSdp`: linear independence, primal and dual Slater strict feasibility, and
Barvinok–Pataki ranks `multiBlockRank ![1, 1] 2 0 = ![1, 1]` and `barvinokPatakiRank 2 2 0 = 2`. -/
theorem counterExampleMultiSdp_slater_and_linearIndep :
    LinearIndependent ℝ counterExampleMultiSdp.A ∧
      LinearIndependent ℝ counterExampleMixedSdp.A ∧
      counterExampleMultiSdp.IsPrimalSlater ∧ counterExampleMultiSdp.IsDualSlater ∧
      counterExampleMixedSdp.IsPrimalSlater ∧ counterExampleMixedSdp.IsDualSlater ∧
      (∀ r : Fin 2, multiBlockRank ![1, 1] 2 0 r = 1) ∧ barvinokPatakiRank 2 2 0 = 2 := by
  have hli_multi : LinearIndependent ℝ counterExampleMultiSdp.A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h0' := congrArg (fun f : ∀ r : Fin 2,
      Matrix.SymmFrobenius (Fin ((![1, 1] : Fin 2 → ℕ) r)) ↦
        (f 0).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩) hc
    have h1' := congrArg (fun f : ∀ r : Fin 2,
      Matrix.SymmFrobenius (Fin ((![1, 1] : Fin 2 → ℕ) r)) ↦
        (f 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩) hc
    change c 0 * (1 : ℝ) + c 1 * (0 : ℝ) = 0 at h0'
    change c 0 * (1 : ℝ) + c 1 * (1 : ℝ) = 0 at h1'
    fin_cases i <;> dsimp <;> linarith
  have hli_mix : LinearIndependent ℝ counterExampleMixedSdp.A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    obtain ⟨_, ⟨ha00, _, _, ha11⟩, ⟨hb00, _, _, hb11⟩⟩ := counterExampleMixedSdp_entries
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 0) hc
    have h11 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 1 1) hc
    rw [map_add, map_smul, map_smul, map_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, ha00, hb00] at h00
    rw [map_add, map_smul, map_smul, map_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, ha11, hb11] at h11
    fin_cases i <;> dsimp <;> linarith
  have hP_slater : counterExampleMultiSdp.IsPrimalSlater := by
    rw [MultiBlockSdp.isPrimalSlater_iff]
    refine ⟨fun r ↦ match r with | 0 => scalarSymm 1 | 1 => scalarSymm 1, fun r ↦ ?_,
      ?_, fun j ↦ Fin.elim0 j⟩
    · rw [ProperCone.mem_interior_psdCone_iff]
      fin_cases r
      · change (scalarSymm 1).toMatrix.PosDef
        rw [scalarSymm_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
      · change (scalarSymm 1).toMatrix.PosDef
        rw [scalarSymm_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
    · ext i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two]; fin_cases i
      · change inner ℝ (scalarSymm 1) (scalarSymm 1) + inner ℝ (scalarSymm 1) (scalarSymm 1) = 2
        rw [inner_scalarSymm_left]; simp; norm_num
      · change inner ℝ (0 : Matrix.SymmFrobenius (Fin 1)) (scalarSymm 1) +
          inner ℝ (scalarSymm 1) (scalarSymm 1) = 1
        rw [inner_zero_left, inner_scalarSymm_left]; simp
  have hD_slater : counterExampleMultiSdp.IsDualSlater := by
    rw [MultiBlockSdp.isDualSlater_iff]
    refine ⟨WithLp.toLp 2 ![0, -1], 0, fun j ↦ Fin.elim0 j, fun r ↦ ?_⟩
    rw [ProperCone.mem_interior_psdCone_iff]; fin_cases r
    · change ((counterExampleMultiSdp.dualSlack (WithLp.toLp 2 ![0, -1]) 0 0).toMatrix :
          Matrix (Fin 1) (Fin 1) ℝ).PosDef
      have hZ : (counterExampleMultiSdp.dualSlack (WithLp.toLp 2 ![0, -1]) 0 0).toMatrix =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [toMatrix_multiDualSlack_mb0, Fin.sum_univ_two]; ext a b
        rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
        change (1 : ℝ) - (0 * 1 + (-1) * 0) = 1; norm_num
      rw [hZ]; exact Matrix.PosDef.one
    · change ((counterExampleMultiSdp.dualSlack (WithLp.toLp 2 ![0, -1]) 0 1).toMatrix :
          Matrix (Fin 1) (Fin 1) ℝ).PosDef
      have hZ : (counterExampleMultiSdp.dualSlack (WithLp.toLp 2 ![0, -1]) 0 1).toMatrix =
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [toMatrix_multiDualSlack_mb0, Fin.sum_univ_two]; ext a b
        rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
        change (0 : ℝ) - (0 * 1 + (-1) * 1) = 1; norm_num
      rw [hZ]; exact Matrix.PosDef.one
  have hsq3 : Nat.sqrt (2 * (2 + 0) - 1) = 1 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  exact ⟨hli_multi, hli_mix, hP_slater, hD_slater,
    counterExampleMultiSdp.isPrimalSlater_toMixedSdp_iff.mpr hP_slater,
    counterExampleMultiSdp.isDualSlater_toMixedSdp_iff.mpr hD_slater,
    fun r ↦ by rw [multiBlockRank_def, barvinokPatakiRank_def]; fin_cases r <;> norm_num [hsq3],
    by rw [barvinokPatakiRank_def]; norm_num [hsq3]⟩

/-- KKT optimality, optimal value `1`, and uniqueness of the primal-dual optimal solution for
`counterExampleMultiSdp` and `counterExampleMixedSdp`. -/
theorem counterExampleMultiSdp_kkt_and_unique_optimal :
    let Xopt : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![1, 1] : Fin 2 → ℕ) r)) :=
      fun r ↦ match r with | 0 => scalarSymm 1 | 1 => scalarSymm 1
    let yopt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    counterExampleMultiSdp.IsKktTriple Xopt yopt 0 ∧
      counterExampleMixedSdp.IsKktTriple (blockDiagSymm Xopt) yopt 0 ∧
      counterExampleMultiSdp.primalObj Xopt = 1 ∧ counterExampleMultiSdp.dualObj yopt 0 = 1 ∧
      (∀ X, counterExampleMultiSdp.IsPrimalFeasible X → X = Xopt) ∧
      (∀ X, counterExampleMixedSdp.IsPrimalFeasible X → counterExampleMixedSdp.primalObj X = 1) ∧
      (∀ yₐ y_b, counterExampleMultiSdp.IsDualFeasible yₐ y_b →
        counterExampleMultiSdp.dualObj yₐ y_b = 1 → yₐ = yopt) ∧
      (∀ yₐ y_b, counterExampleMixedSdp.IsDualFeasible yₐ y_b →
        counterExampleMixedSdp.dualObj yₐ y_b = 1 → yₐ = yopt) := by
  intro Xopt yopt
  have hP_opt : counterExampleMultiSdp.IsPrimalFeasible Xopt := by
    rw [MultiBlockSdp.isPrimalFeasible_iff]
    refine ⟨fun r ↦ ProperCone.mem_psdCone_iff.mpr ?_, ?_, fun j ↦ Fin.elim0 j⟩
    · fin_cases r
      · change (scalarSymm 1).toMatrix.PosSemidef
        rw [scalarSymm_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosSemidef.one
      · change (scalarSymm 1).toMatrix.PosSemidef
        rw [scalarSymm_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosSemidef.one
    · ext i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two]; fin_cases i
      · change inner ℝ (scalarSymm 1) (scalarSymm 1) + inner ℝ (scalarSymm 1) (scalarSymm 1) = 2
        rw [inner_scalarSymm_left]; simp; norm_num
      · change inner ℝ (0 : Matrix.SymmFrobenius (Fin 1)) (scalarSymm 1) +
          inner ℝ (scalarSymm 1) (scalarSymm 1) = 1
        rw [inner_zero_left, inner_scalarSymm_left]; simp
  have hD_opt : counterExampleMultiSdp.IsDualFeasible yopt 0 := by
    rw [MultiBlockSdp.isDualFeasible_iff]
    refine ⟨fun j ↦ Fin.elim0 j, fun r ↦ ProperCone.mem_psdCone_iff.mpr ?_⟩
    fin_cases r
    · have h0 : (counterExampleMultiSdp.dualSlack yopt 0 0).toMatrix =
          (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [toMatrix_multiDualSlack_mb0, Fin.sum_univ_two]; ext i j
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
        change (1 : ℝ) - (yopt.ofLp 0 * 1 + yopt.ofLp 1 * 0) = 0; simp [yopt]
      change (counterExampleMultiSdp.dualSlack yopt 0 0).toMatrix.PosSemidef
      rw [h0]; exact Matrix.PosSemidef.zero
    · have h0 : (counterExampleMultiSdp.dualSlack yopt 0 1).toMatrix =
          (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [toMatrix_multiDualSlack_mb0, Fin.sum_univ_two]; ext i j
        rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
        change (0 : ℝ) - (yopt.ofLp 0 * 1 + yopt.ofLp 1 * 1) = 0; simp [yopt]
      change (counterExampleMultiSdp.dualSlack yopt 0 1).toMatrix.PosSemidef
      rw [h0]; exact Matrix.PosSemidef.zero
  have hp_val : counterExampleMultiSdp.primalObj Xopt = 1 := by
    rw [MultiBlockSdp.primalObj_apply, Fin.sum_univ_two]
    change inner ℝ (scalarSymm 1) (scalarSymm 1) +
      inner ℝ (0 : Matrix.SymmFrobenius (Fin 1)) (scalarSymm 1) = 1
    rw [inner_scalarSymm_left, inner_zero_left, add_zero]; simp
  have hd_val : counterExampleMultiSdp.dualObj yopt 0 = 1 := by
    rw [MultiBlockSdp.dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp [yopt]; norm_num
  obtain ⟨hkkt, _, _⟩ :=
    counterExampleMultiSdp.optimal_of_zero_gap hP_opt hD_opt (hp_val.trans hd_val.symm)
  have huniq_P : ∀ X, counterExampleMultiSdp.IsPrimalFeasible X → X = Xopt := fun X hX ↦ by
    have heq := (counterExampleMultiSdp.isPrimalFeasible_iff X).mp hX |>.2.1
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    let X₀ : Matrix.SymmFrobenius (Fin 1) := X 0
    let X₁ : Matrix.SymmFrobenius (Fin 1) := X 1
    rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two] at h0 h1
    change inner ℝ (scalarSymm 1) X₀ + inner ℝ (scalarSymm 1) X₁ = 2 at h0
    change inner ℝ (0 : Matrix.SymmFrobenius (Fin 1)) X₀ + inner ℝ (scalarSymm 1) X₁ = 1 at h1
    rw [inner_zero_left, zero_add, inner_scalarSymm_left, one_mul] at h1
    rw [inner_scalarSymm_left, inner_scalarSymm_left, one_mul, one_mul] at h0
    funext r; fin_cases r
    · ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      change X₀.toMatrix 0 0 = 1; linarith
    · ext i j; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      change X₁.toMatrix 0 0 = 1; exact h1
  have hmix_P : ∀ X, counterExampleMixedSdp.IsPrimalFeasible X →
      counterExampleMixedSdp.primalObj X = 1 := fun X hX ↦ by
    have heq := (counterExampleMixedSdp.isPrimalFeasible_iff X).mp hX |>.2.1
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    rw [MixedSdp.eqOp_apply, inner_counterExampleMixed_A0] at h0
    rw [MixedSdp.eqOp_apply, inner_counterExampleMixed_A1] at h1
    simp only [MultiBlockSdp.toMixedSdp_a, counterExampleMultiSdp_a_zero,
      counterExampleMultiSdp_a_one] at h0 h1
    rw [MixedSdp.primalObj_apply, inner_counterExampleMixed_C]; linarith
  have huniq_D : ∀ yₐ y_b, counterExampleMultiSdp.IsDualFeasible yₐ y_b →
      counterExampleMultiSdp.dualObj yₐ y_b = 1 → yₐ = yopt := fun yₐ y_b hY hval ↦ by
    have hZ := (counterExampleMultiSdp.isDualFeasible_iff yₐ y_b).mp hY |>.2
    let Z₀ : Matrix (Fin 1) (Fin 1) ℝ := (counterExampleMultiSdp.dualSlack yₐ y_b 0).toMatrix
    let Z₁ : Matrix (Fin 1) (Fin 1) ℝ := (counterExampleMultiSdp.dualSlack yₐ y_b 1).toMatrix
    have hZ0 := (ProperCone.mem_psdCone_iff.mp (hZ 0) :
      Z₀.PosSemidef).dotProduct_mulVec_nonneg (fun _ ↦ 1)
    have hZ1 := (ProperCone.mem_psdCone_iff.mp (hZ 1) :
      Z₁.PosSemidef).dotProduct_mulVec_nonneg (fun _ ↦ 1)
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_one, one_mul, mul_one] at hZ0 hZ1
    have hS0 := toMatrix_multiDualSlack_mb0 counterExampleMultiSdp yₐ y_b 0
    have hS1 := toMatrix_multiDualSlack_mb0 counterExampleMultiSdp yₐ y_b 1
    rw [Fin.sum_univ_two] at hS0 hS1
    have hE0 := congrArg (fun M ↦ M ⟨0, by decide⟩ ⟨0, by decide⟩) hS0
    have hE1 := congrArg (fun M ↦ M ⟨0, by decide⟩ ⟨0, by decide⟩) hS1
    change Z₀ 0 0 = (1 : ℝ) - (yₐ.ofLp 0 * 1 + yₐ.ofLp 1 * 0) at hE0
    change Z₁ 0 0 = (0 : ℝ) - (yₐ.ofLp 0 * 1 + yₐ.ofLp 1 * 1) at hE1
    change 0 ≤ Z₀ 0 0 at hZ0; change 0 ≤ Z₁ 0 0 at hZ1
    rw [hE0] at hZ0; rw [hE1] at hZ1
    rw [MultiBlockSdp.dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hval
    simp only [RCLike.inner_apply, conj_trivial, counterExampleMultiSdp_a_zero,
      counterExampleMultiSdp_a_one] at hval
    ext i; fin_cases i <;> dsimp [yopt] <;> linarith
  exact ⟨hkkt, (counterExampleMultiSdp.isKktTriple_toMixedSdp_blockDiagSymm Xopt yopt 0).mpr hkkt,
    hp_val, hd_val, huniq_P, hmix_P, huniq_D, fun yₐ y_b hY hval ↦ huniq_D yₐ y_b
      ((counterExampleMultiSdp.isDualFeasible_toMixedSdp_iff yₐ y_b).mp hY)
      ((counterExampleMultiSdp.dualObj_toMixedSdp_eq yₐ y_b).symm.trans hval)⟩

end CounterExampleOneSetup

/-! ### 2. Augmented Lagrangian formulas, local max, drift, and stalling -/

section CounterExampleOneAnalysis

/-- Closed-form Rockafellar Augmented Lagrangian on `counterExampleMixedSdp` at any factor rank `k`
for `twoColFactor u₁ u₂`. -/
theorem augLag_counterExample_twoColFactor {k : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin k))
    (y₁ y₂ μ : ℝ) :
    augLag counterExampleMixedSdp (twoColFactor u₁ u₂) (WithLp.toLp 2 ![y₁, y₂]) 0 μ =
      ‖u₁‖ ^ 2 + y₁ * (2 - ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) + y₂ * (1 - ‖u₂‖ ^ 2) +
        (μ / 2) * (2 - ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 + (μ / 2) * (1 - ‖u₂‖ ^ 2) ^ 2 := by
  obtain ⟨h00, _, _, _⟩ := toMatrix_bmFactor_twoColFactor u₁ u₂
  obtain ⟨heq0, heq1⟩ := eqOp_counterExampleMixed_twoColFactor u₁ u₂
  have hbm : counterExampleMixedSdp.bmObj (twoColFactor u₁ u₂) = ‖u₁‖ ^ 2 := by
    rw [MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, inner_counterExampleMixed_C, h00]
  rw [augLag_def, hbm]
  simp only [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_zero,
    WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs, heq0, heq1, MultiBlockSdp.toMixedSdp_a,
    counterExampleMultiSdp_a_zero, counterExampleMultiSdp_a_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, sub_zero]
  ring

/-- Scalar (`k = 1`) closed-form Augmented Lagrangian matching `eq:counter_example_multi_block`. -/
theorem augLag_counterExample_scalar (v₁ v₂ y₁ y₂ μ : ℝ) :
    augLag counterExampleMixedSdp (scalarPairFactor v₁ v₂) (WithLp.toLp 2 ![y₁, y₂]) 0 μ =
      v₁ ^ 2 + y₁ * (2 - v₁ ^ 2 - v₂ ^ 2) + y₂ * (1 - v₂ ^ 2) +
        (μ / 2) * (2 - v₁ ^ 2 - v₂ ^ 2) ^ 2 + (μ / 2) * (1 - v₂ ^ 2) ^ 2 := by
  have hn1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ v₁)‖ ^ 2 = v₁ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
  have hn2 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ v₂)‖ ^ 2 = v₂ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
  rw [scalarPairFactor_def, augLag_counterExample_twoColFactor, hn1, hn2]

/-- Exact evaluation of $\mathcal{L}(v_1, \sqrt{3/2}, (2, -2)^\top; \mu)$. -/
theorem augLag_counterExample_at_sqrt_three_halves (v₁ μ : ℝ) :
    augLag counterExampleMixedSdp (scalarPairFactor v₁ (Real.sqrt (3 / 2)))
        (WithLp.toLp 2 ![2, -2]) 0 μ =
      2 - v₁ ^ 2 + (μ / 2) * (1 / 2 - v₁ ^ 2) ^ 2 + (μ / 2) * (1 / 2) ^ 2 := by
  rw [augLag_counterExample_scalar, Real.sq_sqrt (by norm_num)]; ring

/-- Exact evaluation of $\mathcal{L}(0, v_2, (2, -2)^\top; \mu)$, showing the constant term `2`. -/
theorem augLag_counterExample_zero_v2 (v₂ μ : ℝ) :
    augLag counterExampleMixedSdp (scalarPairFactor 0 v₂) (WithLp.toLp 2 ![2, -2]) 0 μ =
      2 + (μ / 2) * (2 - v₂ ^ 2) ^ 2 + (μ / 2) * (1 - v₂ ^ 2) ^ 2 := by
  rw [augLag_counterExample_scalar]; ring

/-- Discrepancy witness for `main.tex` line 584: evaluating
$\mathcal{L}(0, v_2, (2, -2)^\top; \mu)$ yields constant term `2` rather than `1` for every
`v₂` and `μ`. -/
theorem counterExample_line584_discrepancy :
    (∀ v₂ μ : ℝ,
      augLag counterExampleMixedSdp (scalarPairFactor 0 v₂) (WithLp.toLp 2 ![2, -2]) 0 μ ≠
        1 + (μ / 2) * (2 - v₂ ^ 2) ^ 2 + (μ / 2) * (1 - v₂ ^ 2) ^ 2) ∧
    (∀ μ : ℝ,
      augLag counterExampleMixedSdp (scalarPairFactor 0 0) (WithLp.toLp 2 ![2, -2]) 0 μ =
        2 + (5 / 2) * μ) :=
  ⟨fun _ _ h ↦ by rw [augLag_counterExample_zero_v2] at h; linarith,
   fun _ ↦ by rw [augLag_counterExample_zero_v2]; ring⟩

/-- Exact difference identity along `u₁` at drifted multipliers `y(t) = (2 + t, -2 - t)ᵀ`
whenever `‖u₂‖ ^ 2 = 3 / 2`. -/
theorem augLag_counterExample_drift_u1_sub {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) (u₁ : EuclideanSpace ℝ (Fin k)) (t μ : ℝ) :
    augLag counterExampleMixedSdp (twoColFactor u₁ u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ -
        augLag counterExampleMixedSdp (twoColFactor 0 u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ =
      ‖u₁‖ ^ 2 * ((μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2)) := by
  rw [augLag_counterExample_twoColFactor, augLag_counterExample_twoColFactor, hu₂]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring

/-- Strict decrease away from `u₁ = 0` inside `‖u₁‖ ^ 2 < 1 + 2 * (1 + t) / μ` whenever
`0 < μ` and `‖u₂‖ ^ 2 = 3 / 2`. -/
theorem augLag_counterExample_strict_local_max_u1 {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) {u₁ : EuclideanSpace ℝ (Fin k)} (hu₁_ne : u₁ ≠ 0)
    {t μ : ℝ} (hμ : 0 < μ) (hbound : ‖u₁‖ ^ 2 < 1 + 2 * (1 + t) / μ) :
    augLag counterExampleMixedSdp (twoColFactor u₁ u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ <
      augLag counterExampleMixedSdp (twoColFactor 0 u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ := by
  have hdiff := augLag_counterExample_drift_u1_sub hu₂ u₁ t μ
  have hn_pos : 0 < ‖u₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu₁_ne)
  have hcancel : (μ / 2) * (1 + 2 * (1 + t) / μ) = 1 + t + μ / 2 := by
    field_simp [hμ.ne']; ring
  have hfac : (μ / 2) * ‖u₁‖ ^ 2 - (1 + t + μ / 2) < 0 := by
    linarith [mul_lt_mul_of_pos_left hbound (half_pos hμ)]
  linarith [mul_neg_of_pos_of_neg hn_pos hfac]

/-- Local maximality at `u₁ = 0` for arbitrary rank `k` and drifted dual `(2 + t, -2 - t)ᵀ`
for all `0 < μ`, `0 ≤ t`, and `‖u₂‖ ^ 2 = 3 / 2`. -/
theorem augLag_counterExample_isLocalMax_u1 {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) {t μ : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    IsLocalMax (fun u₁ : EuclideanSpace ℝ (Fin k) ↦
      augLag counterExampleMixedSdp (twoColFactor u₁ u₂)
        (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ) 0 := by
  refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin k)) one_pos)
    fun u₁ hu₁ ↦ ?_
  by_cases h0 : u₁ = 0
  · subst h0; exact le_rfl
  · rw [dist_zero_right] at hu₁
    have hsq : ‖u₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg u₁]
    exact (augLag_counterExample_strict_local_max_u1 hu₂ h0 hμ
      (by linarith [show 0 ≤ 2 * (1 + t) / μ by positivity])).le

/-- Scalar (`k = 1`) local maximality at `v₁ = 0` for `v₂ = √(3/2)` and `(2 + t, -2 - t)ᵀ`. -/
theorem augLag_counterExample_isLocalMax_scalar {t μ : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    IsLocalMax (fun v₁ : ℝ ↦
      augLag counterExampleMixedSdp (scalarPairFactor v₁ (Real.sqrt (3 / 2)))
        (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ) 0 := by
  refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos) fun v₁ hv₁ ↦ ?_
  rw [Real.dist_eq, sub_zero] at hv₁
  have hsq : v₁ ^ 2 < 1 := by nlinarith [abs_lt.mp hv₁]
  have h1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (3 / 2))‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; exact Real.sq_sqrt (by norm_num)
  have hn : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ v₁)‖ ^ 2 = v₁ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp
  have hd := augLag_counterExample_drift_u1_sub h1 (WithLp.toLp 2 fun _ : Fin 1 ↦ v₁) t μ
  change augLag counterExampleMixedSdp (scalarPairFactor v₁ (Real.sqrt (3 / 2))) _ 0 μ -
      augLag counterExampleMixedSdp (scalarPairFactor 0 (Real.sqrt (3 / 2))) _ 0 μ = _ at hd
  rw [hn] at hd
  have hneg : (μ / 2) * v₁ ^ 2 - (1 + t + μ / 2) ≤ 0 := by nlinarith
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v₁) hneg]

/-- Closed-form completion-of-squares formula along `u₂` at `u₁ = 0` and `(2 + t, -2 - t)ᵀ`. -/
theorem augLag_counterExample_drift_u2_eq {k : ℕ} (u₂ : EuclideanSpace ℝ (Fin k)) (t μ : ℝ) :
    augLag counterExampleMixedSdp (twoColFactor 0 u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ =
      (2 + t) + μ / 4 + μ * (‖u₂‖ ^ 2 - 3 / 2) ^ 2 := by
  rw [augLag_counterExample_twoColFactor]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring

/-- Global minimality of `u₂` (`‖u₂‖ ^ 2 = 3 / 2`) with uniqueness of `‖w‖ ^ 2 = 3 / 2`. -/
theorem augLag_counterExample_isMinOn_u2 {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsMinOn (fun w : EuclideanSpace ℝ (Fin k) ↦
      augLag counterExampleMixedSdp (twoColFactor 0 w)
        (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ) Set.univ u₂ ∧
    (∀ w : EuclideanSpace ℝ (Fin k),
      augLag counterExampleMixedSdp (twoColFactor 0 w) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ ≤
        augLag counterExampleMixedSdp (twoColFactor 0 u₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ →
      ‖w‖ ^ 2 = 3 / 2) := by
  refine ⟨fun w _ ↦ ?_, fun w hw ↦ ?_⟩
  · change augLag counterExampleMixedSdp (twoColFactor 0 u₂) _ 0 μ ≤
      augLag counterExampleMixedSdp (twoColFactor 0 w) _ 0 μ
    rw [augLag_counterExample_drift_u2_eq, augLag_counterExample_drift_u2_eq, hu₂]
    nlinarith [sq_nonneg (‖w‖ ^ 2 - 3 / 2)]
  · rw [augLag_counterExample_drift_u2_eq, augLag_counterExample_drift_u2_eq, hu₂] at hw
    have hzero : (‖w‖ ^ 2 - 3 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hzero]

/-- Scalar (`k = 1`) global minimality of `v₂ = √(3/2)` with uniqueness up to sign `±√(3/2)`. -/
theorem augLag_counterExample_isMinOn_scalar (t : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsMinOn (fun v₂ : ℝ ↦
      augLag counterExampleMixedSdp (scalarPairFactor 0 v₂)
        (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ) Set.univ (Real.sqrt (3 / 2)) ∧
    (∀ v₂ : ℝ,
      augLag counterExampleMixedSdp (scalarPairFactor 0 v₂) (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ ≤
        augLag counterExampleMixedSdp (scalarPairFactor 0 (Real.sqrt (3 / 2)))
          (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ →
      v₂ = Real.sqrt (3 / 2) ∨ v₂ = -Real.sqrt (3 / 2)) := by
  have h1 : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sqrt (3 / 2))‖ ^ 2 = 3 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; exact Real.sq_sqrt (by norm_num)
  obtain ⟨hmin, huniq⟩ := augLag_counterExample_isMinOn_u2 h1 t hμ
  refine ⟨fun v₂ _ ↦ hmin (Set.mem_univ (WithLp.toLp 2 fun _ : Fin 1 ↦ v₂)), fun v₂ hv₂ ↦ ?_⟩
  have hsq := huniq (WithLp.toLp 2 fun _ : Fin 1 ↦ v₂) hv₂
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  rcases mul_eq_zero.mp (show (v₂ - Real.sqrt (3 / 2)) * (v₂ + Real.sqrt (3 / 2)) = 0 by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)]) with h | h <;>
    [left; right] <;> linarith

/-- At `V = twoColFactor 0 u₂` with `‖u₂‖ ^ 2 = 3 / 2`, `V` is primal infeasible yet an exact
first-order critical point (`augLagGrad = 0`) for every `y = (2 + t, -2 - t)ᵀ` and every `μ`. -/
theorem augLagGrad_counterExample_eq_zero {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) (t μ : ℝ) :
    augLagGrad counterExampleMixedSdp (twoColFactor 0 u₂)
        (WithLp.toLp 2 ![2 + t, -2 - t]) 0 μ = 0 ∧
      ¬ counterExampleMixedSdp.IsBmPrimalFeasible (twoColFactor 0 u₂) := by
  obtain ⟨heq0, heq1⟩ := eqOp_counterExampleMixed_twoColFactor (0 : EuclideanSpace ℝ (Fin k)) u₂
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by simp
  rw [hn0, hu₂, zero_add] at heq0; rw [hu₂] at heq1
  obtain ⟨⟨hc00, hc01, hc10, hc11⟩, ⟨ha00, ha01, ha10, ha11⟩, ⟨hb00, hb01, hb10, hb11⟩⟩ :=
    counterExampleMixedSdp_entries
  refine ⟨?_, fun hf ↦ ?_⟩
  · rw [augLagGrad_def]
    have hact_empty : activeIneqFinset counterExampleMixedSdp (twoColFactor 0 u₂) 0 μ = ∅ :=
      Finset.eq_empty_of_isEmpty _
    rw [hact_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_two, heq0, heq1]
    ext q j; rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    fin_cases j
    · dsimp; simp only [zero_mul, zero_add]
      change 2 * (u₂.ofLp q * (counterExampleMixedSdp.C.toMatrix 1 0 -
        ((2 + t + μ * (2 - 3 / 2)) * (counterExampleMixedSdp.A 0).toMatrix 1 0 +
          (-2 - t + μ * (1 - 3 / 2)) * (counterExampleMixedSdp.A 1).toMatrix 1 0))) = 0
      rw [hc10, ha10, hb10]; ring
    · dsimp; simp only [zero_mul, zero_add]
      change 2 * (u₂.ofLp q * (counterExampleMixedSdp.C.toMatrix 1 1 -
        ((2 + t + μ * (2 - 3 / 2)) * (counterExampleMixedSdp.A 0).toMatrix 1 1 +
          (-2 - t + μ * (1 - 3 / 2)) * (counterExampleMixedSdp.A 1).toMatrix 1 1))) = 0
      rw [hc11, ha11, hb11]; ring
  · have h1 := congrFun (congrArg WithLp.ofLp
      ((counterExampleMixedSdp.isBmPrimalFeasible_iff _).mp hf).1) 1
    rw [heq1, WithLp.ofLp_toLp, MultiBlockSdp.toMixedSdp_a, counterExampleMultiSdp_a_one] at h1
    norm_num at h1

/-- Also in the explicit two-block formulation, `(0, √(3/2))` fails Burer–Monteiro primal
feasibility. -/
theorem not_isBmPrimalFeasible_multiScalar :
    ¬ counterExampleMultiSdp.IsBmPrimalFeasible (multiScalarFactor 0 (Real.sqrt (3 / 2))) := by
  intro hfeas
  have h1 := congrFun (congrArg WithLp.ofLp ((counterExampleMultiSdp.isBmPrimalFeasible_iff _).mp
    hfeas).1) 1
  let V₁ : Matrix (Fin 1) (Fin 1) ℝ := multiScalarFactor 0 (Real.sqrt (3 / 2)) 1
  let X₁ : Matrix.SymmFrobenius (Fin 1) := bmFactor V₁
  rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two] at h1
  change inner ℝ (0 : Matrix.SymmFrobenius (Fin 1))
      (bmFactor (multiScalarFactor 0 (Real.sqrt (3 / 2)) 0)) +
    inner ℝ (scalarSymm 1) X₁ = 1 at h1
  rw [inner_zero_left, zero_add, inner_scalarSymm_left, one_mul] at h1
  dsimp [X₁] at h1
  rw [toMatrix_bmFactor_apply, Fin.sum_univ_one] at h1
  change V₁ 0 0 * V₁ 0 0 = 1 at h1
  have hV : V₁ 0 0 = Real.sqrt (3 / 2) := rfl
  rw [hV, Real.mul_self_sqrt (by norm_num)] at h1
  norm_num at h1

/-- Exact `(+1, -1)ᵀ` drift of `dualEqUpdate` at `(0, u₂)` (`‖u₂‖ ^ 2 = 3 / 2`). -/
theorem dualEqUpdate_counterExample_drift {k : ℕ} {u₂ : EuclideanSpace ℝ (Fin k)}
    (hu₂ : ‖u₂‖ ^ 2 = 3 / 2) (t p μ : ℝ) :
    dualEqUpdate counterExampleMixedSdp (WithLp.toLp 2 ![2 + t, -2 - t]) p μ
        (twoColFactor 0 u₂) =
      WithLp.toLp 2 ![2 + (t + p * μ / 2), -2 - (t + p * μ / 2)] := by
  obtain ⟨heq0, heq1⟩ := eqOp_counterExampleMixed_twoColFactor (0 : EuclideanSpace ℝ (Fin k)) u₂
  have hn0 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by simp
  rw [hn0, hu₂, zero_add] at heq0; rw [hu₂] at heq1
  ext i; fin_cases i
  · change (dualEqUpdate counterExampleMixedSdp _ p μ _).ofLp 0 = _; rw [dualEqUpdate_apply, heq0]
    simp [MultiBlockSdp.toMixedSdp_a]; ring
  · change (dualEqUpdate counterExampleMixedSdp _ p μ _).ofLp 1 = _; rw [dualEqUpdate_apply, heq1]
    simp [MultiBlockSdp.toMixedSdp_a]; ring

/-- Dual multiplier trajectory generated by `dualEqUpdate` from `y₀ = (2, -2)ᵀ` at
`twoColFactor 0 u₂` under an arbitrary penalty schedule `μ : ℕ → ℝ` and step sizes `p : ℕ → ℝ`. -/
@[expose] noncomputable def counterExampleDriftSeq {k : ℕ} (u₂ : EuclideanSpace ℝ (Fin k))
    (μ p : ℕ → ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![2, -2]
  | m + 1 => dualEqUpdate counterExampleMixedSdp (counterExampleDriftSeq u₂ μ p m) (p m) (μ m)
      (twoColFactor 0 u₂)

lemma counterExampleDriftSeq_zero {k : ℕ} (u₂ : EuclideanSpace ℝ (Fin k)) (μ p : ℕ → ℝ) :
    counterExampleDriftSeq u₂ μ p 0 = WithLp.toLp 2 ![2, -2] := rfl
lemma counterExampleDriftSeq_succ {k : ℕ} (u₂ : EuclideanSpace ℝ (Fin k)) (μ p : ℕ → ℝ)
    (m : ℕ) : counterExampleDriftSeq u₂ μ p (m + 1) =
    dualEqUpdate counterExampleMixedSdp (counterExampleDriftSeq u₂ μ p m) (p m) (μ m)
      (twoColFactor 0 u₂) := rfl

/-- Cumulative `(+1, -1)ᵀ` drift scalar along `counterExampleDriftSeq`. -/
@[expose] noncomputable def counterExampleDriftParam (μ p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => counterExampleDriftParam μ p m + p m * μ m / 2

lemma counterExampleDriftParam_zero (μ p : ℕ → ℝ) : counterExampleDriftParam μ p 0 = 0 := rfl
lemma counterExampleDriftParam_succ (μ p : ℕ → ℝ) (m : ℕ) :
    counterExampleDriftParam μ p (m + 1) = counterExampleDriftParam μ p m + p m * μ m / 2 := rfl

/-- **Failure under arbitrary penalty schedules**: for every sequence of positive penalty
parameters `μ : ℕ → ℝ` and nonnegative dual step sizes `p : ℕ → ℝ`, starting from `(0, u₂)`
(`‖u₂‖ ^ 2 = 3 / 2`) and `y₀ = (2, -2)ᵀ`, at every iteration `m` the dual iterate drifts along
`(+1, -1)ᵀ`, `augLagGrad = 0`, `u₁ = 0` stays a local max, `u₂` stays a global min, `V` stays
infeasible, `penaltyDenSq = 0`, and `penaltyNumSq = 1 / 2`. -/
theorem counterExample_stalling_for_any_penalty_schedule {k : ℕ}
    {u₂ : EuclideanSpace ℝ (Fin k)} (hu₂ : ‖u₂‖ ^ 2 = 3 / 2)
    (μ p : ℕ → ℝ) (hμ : ∀ m, 0 < μ m) (hp : ∀ m, 0 ≤ p m) :
    (∀ m : ℕ, 0 ≤ counterExampleDriftParam μ p m ∧
      counterExampleDriftSeq u₂ μ p m = WithLp.toLp 2
        ![2 + counterExampleDriftParam μ p m, -2 - counterExampleDriftParam μ p m] ∧
      augLagGrad counterExampleMixedSdp (twoColFactor 0 u₂)
        (counterExampleDriftSeq u₂ μ p m) 0 (μ m) = 0 ∧
      IsLocalMax (fun u₁ : EuclideanSpace ℝ (Fin k) ↦
        augLag counterExampleMixedSdp (twoColFactor u₁ u₂)
          (counterExampleDriftSeq u₂ μ p m) 0 (μ m)) 0 ∧
      IsMinOn (fun w : EuclideanSpace ℝ (Fin k) ↦
        augLag counterExampleMixedSdp (twoColFactor 0 w)
          (counterExampleDriftSeq u₂ μ p m) 0 (μ m)) Set.univ u₂ ∧
      ¬ counterExampleMixedSdp.IsBmPrimalFeasible (twoColFactor 0 u₂)) ∧
    penaltyDenSq counterExampleMixedSdp (twoColFactor 0 u₂) (twoColFactor 0 u₂) 0 = 0 ∧
    penaltyNumSq counterExampleMixedSdp (twoColFactor 0 u₂) 0 = 1 / 2 := by
  have hseq : ∀ m : ℕ, 0 ≤ counterExampleDriftParam μ p m ∧
      counterExampleDriftSeq u₂ μ p m = WithLp.toLp 2
        ![2 + counterExampleDriftParam μ p m, -2 - counterExampleDriftParam μ p m] := by
    intro m; induction m with
    | zero =>
      refine ⟨le_rfl, ?_⟩; rw [counterExampleDriftSeq_zero, counterExampleDriftParam_zero]
      ext i; fin_cases i <;> simp
    | succ m ih =>
      refine ⟨add_nonneg ih.1 (div_nonneg (mul_nonneg (hp m) (hμ m).le) two_pos.le), ?_⟩
      rw [counterExampleDriftSeq_succ, ih.2, dualEqUpdate_counterExample_drift hu₂,
        counterExampleDriftParam_succ]
  refine ⟨fun m ↦ ?_, by simp [penaltyDenSq_apply], ?_⟩
  · obtain ⟨ht_nn, hy_eq⟩ := hseq m; rw [hy_eq]
    exact ⟨ht_nn, rfl, (augLagGrad_counterExample_eq_zero hu₂ _ (μ m)).1,
      augLag_counterExample_isLocalMax_u1 hu₂ (hμ m) ht_nn,
      (augLag_counterExample_isMinOn_u2 hu₂ _ (hμ m)).1,
      (augLagGrad_counterExample_eq_zero hu₂ 0 (μ m)).2⟩
  · obtain ⟨heq0, heq1⟩ := eqOp_counterExampleMixed_twoColFactor (0 : EuclideanSpace ℝ (Fin k)) u₂
    have hn0 : ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 = 0 := by simp
    rw [hn0, hu₂, zero_add] at heq0; rw [hu₂] at heq1
    rw [penaltyNumSq_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_sq_projActive,
      Finset.eq_empty_of_isEmpty (activeDualIneqSet counterExampleMixedSdp (twoColFactor 0 u₂) 0),
      Finset.sum_empty, add_zero]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, heq0,
      heq1, MultiBlockSdp.toMixedSdp_a, counterExampleMultiSdp_a_zero, counterExampleMultiSdp_a_one]
    norm_num

end CounterExampleOneAnalysis

attribute [nolint defsWithUnderscore] scalarSymm counterExampleMultiSdp counterExampleMixedSdp
  twoColFactor scalarPairFactor multiScalarFactor counterExampleDriftSeq counterExampleDriftParam

end Papers.arxiv_2507_20386
