module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.MixedForm
public import Mathlib.Data.EReal.Operations

import Mathlib.Tactic.Linarith

/-!
# MILP Standard Form, LP Relaxations, and Strong Branching

This module formalizes Definitions 1–4 and Lemmas 1–3 of Zhou, Wang, and Li
(`arXiv:2512.09355v1`, Section 2):

1. **Standard-form MILP and LP relaxation**: `StandardMILP`, `StandardMILP.lpRelax`,
   `StandardMILP.IsLPFeasible`, `StandardMILP.lpFeasibleSet`, `StandardMILP.IsMILPFeasible`,
   `StandardMILP.milpFeasibleSet`, convexity and closedness of `lpFeasibleSet`, `EReal`-valued
   optimal values `lpOptVal` and `milpOptVal`, and optimal LP solution attainment via
   `LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow`.
2. **Branching and strong branching**: `StandardMILP.upBranchLP`, `StandardMILP.downBranchLP`,
   the three branching-bound lemmas (`lemma_relax`, `lemma_branching_milp_le`,
   `lemma_lp_le_branching`), `StandardMILP.HasFiniteStrongBranchingGains`,
   `StandardMILP.sbGainPlus`, `StandardMILP.sbGainMinus`, `StandardMILP.sbScore`,
   `sbWeightedMinMaxScore`, and `sbProductScore`.

## Source correspondence

From `main.tex` (`arXiv:2512.09355v1`):
- Definition 1 (Equation (5), `main.tex:101-115`): `StandardMILP`,
  `StandardMILP.IsMILPFeasible`, `StandardMILP.milpOptVal`.
- Definition 2 (Equation (9), `main.tex:121-132`): `StandardMILP.lpRelax`,
  `StandardMILP.IsLPFeasible`, `StandardMILP.lpOptVal`.
- Lemma 1 (`main.tex:137-139`): `lemma_relax`.
- Definition 3 (Equations (14) and (19), `main.tex:148-169`):
  `StandardMILP.upBranchLP`, `StandardMILP.downBranchLP`.
- Lemma 2 (`main.tex:175-177`): `lemma_branching_milp_le`.
- Lemma 3 (`main.tex:179-181`): `lemma_lp_le_branching`.
- Definition 4 (Equation (20), `main.tex:200-214`):
  `StandardMILP.HasFiniteStrongBranchingGains`, `StandardMILP.sbGainPlus`,
  `StandardMILP.sbGainMinus`, `StandardMILP.sbScore`, `sbWeightedMinMaxScore`, `sbProductScore`.

## Formalization notes

None in Definitions 1–4 or Lemmas 1–3; notes for Lemma 4, Theorem 3, and Theorem 1 are
documented in `README.md`.
-/

public section

namespace Papers.arxiv_2512_09355

open scoped Matrix

/-! ### Standard-Form MILP and LP Relaxation -/

/-- Standard-form Mixed-Integer Linear Program (`eq:def-milp`):
`min c ⬝ᵥ x` subject to `A *ᵥ x ≤ b`, `l ≤ x ≤ u`, and `x j ∈ ℤ` for `j < r`. -/
@[ext]
structure StandardMILP (m n : ℕ) where
  /-- Objective cost vector `c ∈ ℝ^n`. -/
  c : Fin n → ℝ
  /-- Constraint coefficient matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Constraint right-hand side vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Variable lower bounds `l ∈ ({-∞} ∪ ℝ)^n`. -/
  l : Fin n → WithBot ℝ
  /-- Variable upper bounds `u ∈ (ℝ ∪ {+∞})^n`. -/
  u : Fin n → WithTop ℝ
  /-- Number of integral variables `r ≤ n` (first `r` coordinates). -/
  r : ℕ
  /-- Bound ensuring `r ≤ n`. -/
  hr : r ≤ n

namespace StandardMILP

/-- LP relaxation of a `StandardMILP` obtained by removing all integrality constraints (`r = 0`). -/
def lpRelax {m n : ℕ} (P : StandardMILP m n) : StandardMILP m n :=
  { P with r := 0, hr := Nat.zero_le n }

lemma lpRelax_def {m n : ℕ} (P : StandardMILP m n) :
    P.lpRelax = { P with r := 0, hr := Nat.zero_le n } := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_c {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.c = P.c := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_A {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.A = P.A := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_b {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.b = P.b := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_l {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.l = P.l := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_u {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.u = P.u := by
  unfold lpRelax; rfl

@[simp, grind =]
lemma lpRelax_r {m n : ℕ} (P : StandardMILP m n) : P.lpRelax.r = 0 := by
  unfold lpRelax; rfl

/-- LP-relaxation feasibility predicate `A *ᵥ x ≤ b` and `l ≤ x ≤ u`. -/
def IsLPFeasible {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) : Prop :=
  x ∈ P.A.halfspacePolyhedron P.b ∧
    ∀ j : Fin n, P.l j ≤ (x j : WithBot ℝ) ∧ (x j : WithTop ℝ) ≤ P.u j

lemma isLPFeasible_def {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.IsLPFeasible x =
      (x ∈ P.A.halfspacePolyhedron P.b ∧
        ∀ j : Fin n, P.l j ≤ (x j : WithBot ℝ) ∧ (x j : WithTop ℝ) ≤ P.u j) := by
  unfold IsLPFeasible; rfl

@[simp, grind =]
lemma isLPFeasible_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.IsLPFeasible x ↔
      P.A *ᵥ x ≤ P.b ∧ ∀ j : Fin n, P.l j ≤ (x j : WithBot ℝ) ∧ (x j : WithTop ℝ) ≤ P.u j := by
  simp [isLPFeasible_def, Matrix.mem_halfspacePolyhedron_iff]

lemma isLPFeasible_lpRelax_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.lpRelax.IsLPFeasible x ↔ P.IsLPFeasible x := by
  unfold IsLPFeasible lpRelax; rfl

/-- Set of LP-feasible vectors of `P`. -/
def lpFeasibleSet {m n : ℕ} (P : StandardMILP m n) : Set (Fin n → ℝ) :=
  {x | P.IsLPFeasible x}

lemma lpFeasibleSet_def {m n : ℕ} (P : StandardMILP m n) :
    P.lpFeasibleSet = {x | P.IsLPFeasible x} := by
  unfold lpFeasibleSet; rfl

@[simp, grind =]
lemma mem_lpFeasibleSet_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    x ∈ P.lpFeasibleSet ↔ P.IsLPFeasible x := by
  unfold lpFeasibleSet; rfl

@[simp, grind =]
lemma lpFeasibleSet_lpRelax {m n : ℕ} (P : StandardMILP m n) :
    P.lpRelax.lpFeasibleSet = P.lpFeasibleSet := by
  unfold lpFeasibleSet; simp

/-- MILP feasibility predicate: LP-feasible plus integrality on the first `r` coordinates. -/
def IsMILPFeasible {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) : Prop :=
  P.IsLPFeasible x ∧ x ∈ mixedIntPoints {j : Fin n | j.val < P.r}

lemma isMILPFeasible_def {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.IsMILPFeasible x =
      (P.IsLPFeasible x ∧ x ∈ mixedIntPoints {j : Fin n | j.val < P.r}) := by
  unfold IsMILPFeasible; rfl

@[simp, grind =]
lemma isMILPFeasible_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.IsMILPFeasible x ↔
      P.IsLPFeasible x ∧ ∀ j : Fin n, j.val < P.r → ∃ z : ℤ, (z : ℝ) = x j := by
  simp [isMILPFeasible_def, mem_mixedIntPoints_iff]

/-- Set of MILP-feasible vectors of `P`. -/
def milpFeasibleSet {m n : ℕ} (P : StandardMILP m n) : Set (Fin n → ℝ) :=
  {x | P.IsMILPFeasible x}

lemma milpFeasibleSet_def {m n : ℕ} (P : StandardMILP m n) :
    P.milpFeasibleSet = {x | P.IsMILPFeasible x} := by
  unfold milpFeasibleSet; rfl

@[simp, grind =]
lemma mem_milpFeasibleSet_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    x ∈ P.milpFeasibleSet ↔ P.IsMILPFeasible x := by
  unfold milpFeasibleSet; rfl

lemma milpFeasibleSet_subset_lpFeasibleSet {m n : ℕ} (P : StandardMILP m n) :
    P.milpFeasibleSet ⊆ P.lpFeasibleSet := by
  intro x hx
  rw [mem_milpFeasibleSet_iff, isMILPFeasible_def] at hx
  exact hx.1

@[simp, grind =]
lemma milpFeasibleSet_lpRelax {m n : ℕ} (P : StandardMILP m n) :
    P.lpRelax.milpFeasibleSet = P.lpFeasibleSet := by
  ext x
  simp

/-- The LP feasible set `P.lpFeasibleSet` is convex. -/
theorem convex_lpFeasibleSet {m n : ℕ} (P : StandardMILP m n) : Convex ℝ P.lpFeasibleSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpFeasibleSet_iff, isLPFeasible_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hA : P.A *ᵥ (a • x + b • y) = a • (P.A *ᵥ x) + b • (P.A *ᵥ y) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rw [hA, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      a * (P.A *ᵥ x) i + b * (P.A *ᵥ y) i
          ≤ a * P.b i + b * P.b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha)
          (mul_le_mul_of_nonneg_left (hy.1 i) hb)
      _ = (a + b) * P.b i := by ring
      _ = P.b i := by rw [hab, one_mul]
  · constructor
    · cases hlj : P.l j with
      | bot => exact bot_le
      | coe r =>
        rw [WithBot.coe_le_coe]
        have hx' := (hx.2 j).1
        have hy' := (hy.2 j).1
        rw [hlj, WithBot.coe_le_coe] at hx' hy'
        change r ≤ a * x j + b * y j
        calc
          r = (a + b) * r := by rw [hab, one_mul]
          _ = a * r + b * r := by ring
          _ ≤ a * x j + b * y j :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha)
              (mul_le_mul_of_nonneg_left hy' hb)
    · cases huj : P.u j with
      | top => exact le_top
      | coe r =>
        rw [WithTop.coe_le_coe]
        have hx' := (hx.2 j).2
        have hy' := (hy.2 j).2
        rw [huj, WithTop.coe_le_coe] at hx' hy'
        change a * x j + b * y j ≤ r
        calc
          a * x j + b * y j
              ≤ a * r + b * r :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha)
              (mul_le_mul_of_nonneg_left hy' hb)
          _ = (a + b) * r := by ring
          _ = r := by rw [hab, one_mul]

/-- The LP feasible set `P.lpFeasibleSet` is closed in `Fin n → ℝ`. -/
theorem isClosed_lpFeasibleSet {m n : ℕ} (P : StandardMILP m n) : IsClosed P.lpFeasibleSet := by
  have heq : P.lpFeasibleSet =
      P.A.halfspacePolyhedron P.b ∩
        ⋂ j : Fin n, ({x : Fin n → ℝ | P.l j ≤ (x j : WithBot ℝ)} ∩
          {x : Fin n → ℝ | (x j : WithTop ℝ) ≤ P.u j}) := by
    ext x
    simp [Matrix.mem_halfspacePolyhedron_iff]
  rw [heq]
  refine (Matrix.isClosed_halfspacePolyhedron P.A P.b).inter (isClosed_iInter fun j ↦ ?_)
  refine IsClosed.inter ?_ ?_
  · cases hlj : P.l j with
    | bot =>
      simp only [bot_le, Set.ofPred_true, isClosed_univ]
    | coe r =>
      simpa only [WithBot.coe_le_coe] using isClosed_le continuous_const (continuous_apply j)
  · cases huj : P.u j with
    | top =>
      simp only [le_top, Set.ofPred_true, isClosed_univ]
    | coe r =>
      simpa only [WithTop.coe_le_coe] using isClosed_le (continuous_apply j) continuous_const

end StandardMILP

/-- Optimal objective value in `EReal` of a subset `S ⊆ ℝ^n` under linear cost `c`:
`+∞` when `S = ∅`, `-∞` when unbounded below, and the real infimum otherwise. -/
noncomputable def subsetOptVal {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ)) : EReal :=
  sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S)

lemma subsetOptVal_def {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    subsetOptVal c S = sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S) := by
  unfold subsetOptVal; rfl

lemma subsetOptVal_anti {n : ℕ} (c : Fin n → ℝ) {S T : Set (Fin n → ℝ)} (h : S ⊆ T) :
    subsetOptVal c T ≤ subsetOptVal c S := by
  rw [subsetOptVal_def, subsetOptVal_def]
  exact sInf_le_sInf (Set.image_mono h)

lemma subsetOptVal_eq_top_iff {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    subsetOptVal c S = ⊤ ↔ S = ∅ := by
  rw [subsetOptVal_def]
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : sInf ((fun x ↦ ((c ⬝ᵥ x : ℝ) : EReal)) '' S) ≤ ((c ⬝ᵥ x : ℝ) : EReal) :=
      sInf_le ⟨x, hx, rfl⟩
    rw [h] at hle
    exact (EReal.coe_lt_top (c ⬝ᵥ x)).not_ge hle
  · rintro rfl
    simp

lemma subsetOptVal_eq_bot_iff {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    subsetOptVal c S = ⊥ ↔ S.Nonempty ∧ ¬ BddBelow ((c ⬝ᵥ ·) '' S) := by
  constructor
  · intro h
    constructor
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have htop := (subsetOptVal_eq_top_iff c S).mpr hne
      rw [h] at htop
      simp at htop
    · rintro ⟨M, hM⟩
      have hle : ((M : ℝ) : EReal) ≤ subsetOptVal c S := by
        rw [subsetOptVal_def]
        refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hM ⟨x, hx, rfl⟩)
      rw [h] at hle
      exact (EReal.bot_lt_coe M).not_ge hle
  · rintro ⟨_, hnb⟩
    have hle : ∀ r : ℝ, subsetOptVal c S ≤ (r : EReal) := by
      intro r
      have hnot : ¬ ∀ x ∈ S, r ≤ c ⬝ᵥ x := by
        intro hbound
        exact hnb ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx⟩
      push Not at hnot
      obtain ⟨x, hx, hxr⟩ := hnot
      have h1 : subsetOptVal c S ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
        rw [subsetOptVal_def]
        exact sInf_le ⟨x, hx, rfl⟩
      exact h1.trans (EReal.coe_le_coe_iff.mpr hxr.le)
    cases hval : subsetOptVal c S with
    | bot => rfl
    | top =>
      have h0 := hle 0
      rw [hval] at h0
      exact ((EReal.coe_lt_top 0).not_ge h0).elim
    | coe a =>
      have hlt := hle (a - 1)
      rw [hval, EReal.coe_le_coe_iff] at hlt
      linarith

lemma subsetOptVal_finite_iff {n : ℕ} (c : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    (subsetOptVal c S ≠ ⊤ ∧ subsetOptVal c S ≠ ⊥) ↔
      S.Nonempty ∧ BddBelow ((c ⬝ᵥ ·) '' S) := by
  rw [ne_eq, ne_eq, subsetOptVal_eq_top_iff, subsetOptVal_eq_bot_iff,
    Set.nonempty_iff_ne_empty]
  tauto

namespace StandardMILP

/-- Optimal objective value in `EReal` of the LP relaxation of `P`. -/
noncomputable def lpOptVal {m n : ℕ} (P : StandardMILP m n) : EReal :=
  subsetOptVal P.c P.lpFeasibleSet

/-- Optimal objective value in `EReal` of the MILP `P`. -/
noncomputable def milpOptVal {m n : ℕ} (P : StandardMILP m n) : EReal :=
  subsetOptVal P.c P.milpFeasibleSet

lemma lpOptVal_def {m n : ℕ} (P : StandardMILP m n) :
    P.lpOptVal = subsetOptVal P.c P.lpFeasibleSet := by
  unfold lpOptVal; rfl

lemma milpOptVal_def {m n : ℕ} (P : StandardMILP m n) :
    P.milpOptVal = subsetOptVal P.c P.milpFeasibleSet := by
  unfold milpOptVal; rfl

@[simp, grind =]
lemma lpOptVal_lpRelax {m n : ℕ} (P : StandardMILP m n) :
    P.lpRelax.lpOptVal = P.lpOptVal := by
  simp [lpOptVal_def]

@[simp, grind =]
lemma milpOptVal_lpRelax {m n : ℕ} (P : StandardMILP m n) :
    P.lpRelax.milpOptVal = P.lpOptVal := by
  simp [milpOptVal_def, lpOptVal_def]

/-- Predicate asserting that `x` is an optimal solution to the LP relaxation of `P`. -/
def IsLPOptimal {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) : Prop :=
  P.IsLPFeasible x ∧ ∀ x' : Fin n → ℝ, P.IsLPFeasible x' → P.c ⬝ᵥ x ≤ P.c ⬝ᵥ x'

lemma isLPOptimal_def {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.IsLPOptimal x =
      (P.IsLPFeasible x ∧ ∀ x' : Fin n → ℝ, P.IsLPFeasible x' → P.c ⬝ᵥ x ≤ P.c ⬝ᵥ x') := by
  unfold IsLPOptimal; rfl

@[simp, grind =]
lemma isLPOptimal_lpRelax_iff {m n : ℕ} (P : StandardMILP m n) (x : Fin n → ℝ) :
    P.lpRelax.IsLPOptimal x ↔ P.IsLPOptimal x := by
  unfold IsLPOptimal; simp

lemma lpOptVal_finite_iff {m n : ℕ} (P : StandardMILP m n) :
    (P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) ↔
      P.lpFeasibleSet.Nonempty ∧ BddBelow ((P.c ⬝ᵥ ·) '' P.lpFeasibleSet) := by
  rw [lpOptVal_def, subsetOptVal_finite_iff]

lemma lpOptVal_eq_coe_of_isLPOptimal {m n : ℕ} {P : StandardMILP m n} {x : Fin n → ℝ}
    (hx : P.IsLPOptimal x) : P.lpOptVal = ((P.c ⬝ᵥ x : ℝ) : EReal) := by
  rw [lpOptVal_def, subsetOptVal_def]
  refine le_antisymm (sInf_le ⟨x, hx.1, rfl⟩) (le_sInf ?_)
  rintro _ ⟨x', hx', rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hx.2 x' hx')

private noncomputable def mixedLPMatrix {m n : ℕ} (P : StandardMILP m n) :
    Matrix (Fin m ⊕ Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun r k ↦ match r with
    | .inl i => -(P.A i k)
    | .inr (.inl j) =>
      match P.l j with
      | ⊥ => 0
      | (_ : ℝ) => if k = j then 1 else 0
    | .inr (.inr j) =>
      match P.u j with
      | ⊤ => 0
      | (_ : ℝ) => if k = j then -1 else 0

private noncomputable def mixedLPRhs {m n : ℕ} (P : StandardMILP m n) :
    Fin m ⊕ Fin n ⊕ Fin n → ℝ
  | .inl i => -(P.b i)
  | .inr (.inl j) =>
    match P.l j with
    | ⊥ => 0
    | (r : ℝ) => r
  | .inr (.inr j) =>
    match P.u j with
    | ⊤ => 0
    | (r : ℝ) => -r

private lemma isMixedLPPrimalFeasible_iff_isLPFeasible {m n : ℕ} (P : StandardMILP m n)
    (x : Fin n → ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible (0 : Matrix Empty (Fin n) ℝ) 0
        (mixedLPMatrix P) (mixedLPRhs P) x ↔
      P.IsLPFeasible x := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff, isLPFeasible_iff]
  have heq0 : (0 : Matrix Empty (Fin n) ℝ) *ᵥ x = (0 : Empty → ℝ) := by
    ext e; exact Empty.elim e
  simp only [heq0, true_and]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · have hi := h (Sum.inl i)
      simp only [mixedLPRhs, Matrix.mulVec, dotProduct, mixedLPMatrix, Matrix.of_apply,
        neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hi
      exact hi
    · have hj := h (Sum.inr (Sum.inl j))
      cases hlj : P.l j with
      | bot => exact bot_le
      | coe r =>
        simp only [mixedLPRhs, hlj, Matrix.mulVec, dotProduct, mixedLPMatrix, Matrix.of_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
        exact WithBot.coe_le_coe.mpr hj
    · have hj := h (Sum.inr (Sum.inr j))
      cases huj : P.u j with
      | top => exact le_top
      | coe r =>
        simp only [mixedLPRhs, huj, Matrix.mulVec, dotProduct, mixedLPMatrix, Matrix.of_apply,
          ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          neg_le_neg_iff] at hj
        exact WithTop.coe_le_coe.mpr hj
  · rintro ⟨hA, hlu⟩ r
    rcases r with i | (j | j)
    · have hi := hA i
      simp only [mixedLPRhs, Matrix.mulVec, dotProduct, mixedLPMatrix, Matrix.of_apply,
        neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      exact hi
    · have hj := (hlu j).1
      cases hlj : P.l j with
      | bot => simp [mixedLPRhs, mixedLPMatrix, Matrix.mulVec, dotProduct, hlj]
      | coe r =>
        rw [hlj, WithBot.coe_le_coe] at hj
        simpa [mixedLPRhs, mixedLPMatrix, Matrix.mulVec, dotProduct, hlj] using hj
    · have hj := (hlu j).2
      cases huj : P.u j with
      | top => simp [mixedLPRhs, mixedLPMatrix, Matrix.mulVec, dotProduct, huj]
      | coe r =>
        rw [huj, WithTop.coe_le_coe] at hj
        simpa [mixedLPRhs, mixedLPMatrix, Matrix.mulVec, dotProduct, huj] using hj

/-- Whenever the LP relaxation of `P` has a finite optimal objective value, there exists an
optimal LP solution `x : Fin n → ℝ`. -/
theorem exists_isLPOptimal_of_finite_lpOptVal {m n : ℕ} {P : StandardMILP m n}
    (hfin : P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) :
    ∃ x : Fin n → ℝ, P.IsLPOptimal x := by
  obtain ⟨hfeas, hbdd⟩ := (lpOptVal_finite_iff P).mp hfin
  have hP : ∃ x, LinearProgramming.IsMixedLPPrimalFeasible (0 : Matrix Empty (Fin n) ℝ) 0
      (mixedLPMatrix P) (mixedLPRhs P) x := by
    obtain ⟨x, hx⟩ := hfeas
    exact ⟨x, (isMixedLPPrimalFeasible_iff_isLPFeasible P x).mpr hx⟩
  have hB : BddBelow ((P.c ⬝ᵥ ·) ''
      {x | LinearProgramming.IsMixedLPPrimalFeasible (0 : Matrix Empty (Fin n) ℝ) 0
        (mixedLPMatrix P) (mixedLPRhs P) x}) := by
    convert hbdd using 2
    ext x
    exact isMixedLPPrimalFeasible_iff_isLPFeasible P x
  obtain ⟨x, _, _, hx, _, _⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hP hB
  refine ⟨x, (isMixedLPPrimalFeasible_iff_isLPFeasible P x).mp hx.isMixedLPPrimalFeasible,
    fun x' hx' ↦ hx.le_dotProduct ((isMixedLPPrimalFeasible_iff_isLPFeasible P x').mpr hx')⟩

theorem isLPOptimal_iff_dotProduct_eq_lpOptVal {m n : ℕ} {P : StandardMILP m n}
    {x : Fin n → ℝ} :
    P.IsLPOptimal x ↔ P.IsLPFeasible x ∧ ((P.c ⬝ᵥ x : ℝ) : EReal) = P.lpOptVal := by
  constructor
  · intro hx
    exact ⟨hx.1, (lpOptVal_eq_coe_of_isLPOptimal hx).symm⟩
  · rintro ⟨hx, heq⟩
    refine ⟨hx, fun x' hx' ↦ ?_⟩
    rw [lpOptVal_def, subsetOptVal_def] at heq
    have hle : sInf ((fun x ↦ ((P.c ⬝ᵥ x : ℝ) : EReal)) '' P.lpFeasibleSet) ≤
        ((P.c ⬝ᵥ x' : ℝ) : EReal) := sInf_le ⟨x', hx', rfl⟩
    rw [← heq, EReal.coe_le_coe_iff] at hle
    exact hle

/-! ### Branching Subproblems and Lemmas 1–3 -/

/-- Up-branch LP (`eq:up-round`): LP relaxation of `P` with lower bound `x j ≥ ⌈val⌉`. -/
noncomputable def upBranchLP {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    StandardMILP m n :=
  { P with
    r := 0
    hr := Nat.zero_le n
    l := Function.update P.l j (max (P.l j) (((⌈val⌉ : ℤ) : ℝ) : WithBot ℝ)) }

/-- Down-branch LP (`eq:below-round`): LP relaxation of `P` with upper bound `x j ≤ ⌊val⌋`. -/
noncomputable def downBranchLP {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    StandardMILP m n :=
  { P with
    r := 0
    hr := Nat.zero_le n
    u := Function.update P.u j (min (P.u j) (((⌊val⌋ : ℤ) : ℝ) : WithTop ℝ)) }

lemma upBranchLP_def {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    P.upBranchLP j val =
      { P with
        r := 0
        hr := Nat.zero_le n
        l := Function.update P.l j (max (P.l j) (((⌈val⌉ : ℤ) : ℝ) : WithBot ℝ)) } := by
  unfold upBranchLP; rfl

lemma downBranchLP_def {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    P.downBranchLP j val =
      { P with
        r := 0
        hr := Nat.zero_le n
        u := Function.update P.u j (min (P.u j) (((⌊val⌋ : ℤ) : ℝ) : WithTop ℝ)) } := by
  unfold downBranchLP; rfl

@[simp, grind =] lemma upBranchLP_c {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.upBranchLP j val).c = P.c := by unfold upBranchLP; rfl

@[simp, grind =] lemma upBranchLP_A {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.upBranchLP j val).A = P.A := by unfold upBranchLP; rfl

@[simp, grind =] lemma upBranchLP_b {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.upBranchLP j val).b = P.b := by unfold upBranchLP; rfl

@[simp, grind =] lemma upBranchLP_u {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.upBranchLP j val).u = P.u := by unfold upBranchLP; rfl

@[simp, grind =] lemma upBranchLP_r {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.upBranchLP j val).r = 0 := by unfold upBranchLP; rfl

@[simp, grind =] lemma downBranchLP_c {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.downBranchLP j val).c = P.c := by unfold downBranchLP; rfl

@[simp, grind =] lemma downBranchLP_A {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.downBranchLP j val).A = P.A := by unfold downBranchLP; rfl

@[simp, grind =] lemma downBranchLP_b {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.downBranchLP j val).b = P.b := by unfold downBranchLP; rfl

@[simp, grind =] lemma downBranchLP_l {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.downBranchLP j val).l = P.l := by unfold downBranchLP; rfl

@[simp, grind =] lemma downBranchLP_r {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    (P.downBranchLP j val).r = 0 := by unfold downBranchLP; rfl

lemma mem_lpFeasibleSet_upBranchLP_iff {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ)
    (x : Fin n → ℝ) :
    x ∈ (P.upBranchLP j val).lpFeasibleSet ↔
      P.IsLPFeasible x ∧ ((⌈val⌉ : ℤ) : ℝ) ≤ x j := by
  rw [mem_lpFeasibleSet_iff, isLPFeasible_iff, isLPFeasible_iff]
  constructor
  · rintro ⟨hA, hlu⟩
    refine ⟨⟨hA, fun k ↦ ?_⟩, ?_⟩
    · have hk := hlu k
      by_cases hkj : k = j
      · subst hkj
        simp only [upBranchLP_def, Function.update_self, max_le_iff] at hk
        exact ⟨hk.1.1, hk.2⟩
      · simpa [upBranchLP_def, Function.update_of_ne hkj] using hk
    · have hj := (hlu j).1
      simp only [upBranchLP_def, Function.update_self, max_le_iff, WithBot.coe_le_coe] at hj
      exact hj.2
  · rintro ⟨⟨hA, hlu⟩, hceil⟩
    refine ⟨hA, fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj
      simp only [upBranchLP_def, Function.update_self, max_le_iff,
        WithBot.coe_le_coe]
      exact ⟨⟨(hlu k).1, hceil⟩, (hlu k).2⟩
    · simpa [upBranchLP_def, Function.update_of_ne hkj] using hlu k

lemma mem_lpFeasibleSet_downBranchLP_iff {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ)
    (x : Fin n → ℝ) :
    x ∈ (P.downBranchLP j val).lpFeasibleSet ↔
      P.IsLPFeasible x ∧ x j ≤ ((⌊val⌋ : ℤ) : ℝ) := by
  rw [mem_lpFeasibleSet_iff, isLPFeasible_iff, isLPFeasible_iff]
  constructor
  · rintro ⟨hA, hlu⟩
    refine ⟨⟨hA, fun k ↦ ?_⟩, ?_⟩
    · have hk := hlu k
      by_cases hkj : k = j
      · subst hkj
        simp only [downBranchLP_def, Function.update_self, le_min_iff] at hk
        exact ⟨hk.1, hk.2.1⟩
      · simpa [downBranchLP_def, Function.update_of_ne hkj] using hk
    · have hj := (hlu j).2
      simp only [downBranchLP_def, Function.update_self, le_min_iff, WithTop.coe_le_coe] at hj
      exact hj.2
  · rintro ⟨⟨hA, hlu⟩, hfloor⟩
    refine ⟨hA, fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj
      simp only [downBranchLP_def, Function.update_self, le_min_iff,
        WithTop.coe_le_coe]
      exact ⟨(hlu k).1, ⟨(hlu k).2, hfloor⟩⟩
    · simpa [downBranchLP_def, Function.update_of_ne hkj] using hlu k

end StandardMILP

/-- **Lemma 1** (`main.tex:137-139`):
the optimal objective value of the LP relaxation is never greater than that of the MILP. -/
theorem lemma_relax {m n : ℕ} (P : StandardMILP m n) :
    P.lpOptVal ≤ P.milpOptVal := by
  rw [StandardMILP.lpOptVal_def, StandardMILP.milpOptVal_def]
  exact subsetOptVal_anti P.c (StandardMILP.milpFeasibleSet_subset_lpFeasibleSet P)

private lemma ceil_le_or_le_floor_of_int (z : ℤ) (val : ℝ) :
    ((⌈val⌉ : ℤ) : ℝ) ≤ (z : ℝ) ∨ (z : ℝ) ≤ ((⌊val⌋ : ℤ) : ℝ) := by
  by_cases h : val ≤ (z : ℝ)
  · left
    exact_mod_cast Int.ceil_le.mpr h
  · right
    have hz : (z : ℝ) < val := lt_of_not_ge h
    exact_mod_cast (Int.le_floor.mpr hz.le)

/-- **Lemma 2** (`main.tex:175-177`):
for any integral variable `j` (`j.val < P.r`) and threshold `val`, the optimal objective value of
at least one of the up-branch and down-branch LPs is never greater than that of the MILP. -/
theorem lemma_branching_milp_le {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (hj : j.val < P.r)
    (val : ℝ) :
    (P.upBranchLP j val).lpOptVal ≤ P.milpOptVal ∨
      (P.downBranchLP j val).lpOptVal ≤ P.milpOptVal := by
  have hsub :
      P.milpFeasibleSet ⊆
        (P.upBranchLP j val).lpFeasibleSet ∪ (P.downBranchLP j val).lpFeasibleSet := by
    intro x hx
    rw [StandardMILP.mem_milpFeasibleSet_iff, StandardMILP.isMILPFeasible_iff] at hx
    obtain ⟨z, hz⟩ := hx.2 j hj
    rcases ceil_le_or_le_floor_of_int z val with hup | hdown
    · left
      rw [StandardMILP.mem_lpFeasibleSet_upBranchLP_iff]
      exact ⟨hx.1, hz ▸ hup⟩
    · right
      rw [StandardMILP.mem_lpFeasibleSet_downBranchLP_iff]
      exact ⟨hx.1, hz ▸ hdown⟩
  have hle :
      min (P.upBranchLP j val).lpOptVal (P.downBranchLP j val).lpOptVal ≤ P.milpOptVal := by
    rw [StandardMILP.milpOptVal_def]
    refine le_trans ?_ (subsetOptVal_anti P.c hsub)
    rw [StandardMILP.lpOptVal_def, StandardMILP.lpOptVal_def,
      StandardMILP.upBranchLP_c, StandardMILP.downBranchLP_c,
      subsetOptVal_def, subsetOptVal_def, subsetOptVal_def, Set.image_union, sInf_union]
  exact min_le_iff.mp hle

/-- **Lemma 3** (`main.tex:179-181`):
the optimal objective value of the LP relaxation is never greater than that of either branch LP. -/
theorem lemma_lp_le_branching {m n : ℕ} (P : StandardMILP m n) (j : Fin n) (val : ℝ) :
    P.lpOptVal ≤ (P.upBranchLP j val).lpOptVal ∧
      P.lpOptVal ≤ (P.downBranchLP j val).lpOptVal := by
  rw [StandardMILP.lpOptVal_def, StandardMILP.lpOptVal_def, StandardMILP.lpOptVal_def,
    StandardMILP.upBranchLP_c, StandardMILP.downBranchLP_c]
  constructor
  · refine subsetOptVal_anti P.c fun x hx ↦ ?_
    rw [StandardMILP.mem_lpFeasibleSet_upBranchLP_iff] at hx
    exact hx.1
  · refine subsetOptVal_anti P.c fun x hx ↦ ?_
    rw [StandardMILP.mem_lpFeasibleSet_downBranchLP_iff] at hx
    exact hx.1

/-! ### Strong Branching Gains and Scores -/

namespace StandardMILP

/-- Predicate asserting that the LP relaxation and both branch LPs at `xStar j` have finite
optimal objective values (`≠ ⊤` and `≠ ⊥`). -/
def HasFiniteStrongBranchingGains {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) : Prop :=
  (P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) ∧
    ((P.upBranchLP j (xStar j)).lpOptVal ≠ ⊤ ∧ (P.upBranchLP j (xStar j)).lpOptVal ≠ ⊥) ∧
    ((P.downBranchLP j (xStar j)).lpOptVal ≠ ⊤ ∧ (P.downBranchLP j (xStar j)).lpOptVal ≠ ⊥)

lemma hasFiniteStrongBranchingGains_def {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) :
    P.HasFiniteStrongBranchingGains xStar j =
      ((P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) ∧
        ((P.upBranchLP j (xStar j)).lpOptVal ≠ ⊤ ∧ (P.upBranchLP j (xStar j)).lpOptVal ≠ ⊥) ∧
        ((P.downBranchLP j (xStar j)).lpOptVal ≠ ⊤ ∧
          (P.downBranchLP j (xStar j)).lpOptVal ≠ ⊥)) := by
  unfold HasFiniteStrongBranchingGains; rfl

/-- Up-branch objective gain `Δ_j^+ = opt(up) - opt(LP)` in `ℝ`. -/
noncomputable def sbGainPlus {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  (P.upBranchLP j (xStar j)).lpOptVal.toReal - P.lpOptVal.toReal

/-- Down-branch objective gain `Δ_j^- = opt(down) - opt(LP)` in `ℝ`. -/
noncomputable def sbGainMinus {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  (P.downBranchLP j (xStar j)).lpOptVal.toReal - P.lpOptVal.toReal

lemma sbGainPlus_def {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ) (j : Fin n) :
    P.sbGainPlus xStar j = (P.upBranchLP j (xStar j)).lpOptVal.toReal - P.lpOptVal.toReal := by
  unfold sbGainPlus; rfl

lemma sbGainMinus_def {m n : ℕ} (P : StandardMILP m n) (xStar : Fin n → ℝ) (j : Fin n) :
    P.sbGainMinus xStar j = (P.downBranchLP j (xStar j)).lpOptVal.toReal - P.lpOptVal.toReal := by
  unfold sbGainMinus; rfl

lemma sbGainPlus_nonneg {m n : ℕ} {P : StandardMILP m n} {xStar : Fin n → ℝ} {j : Fin n}
    (hfin : P.HasFiniteStrongBranchingGains xStar j) : 0 ≤ P.sbGainPlus xStar j := by
  rw [hasFiniteStrongBranchingGains_def] at hfin
  have hle := (lemma_lp_le_branching P j (xStar j)).1
  have h1 := EReal.toReal_le_toReal hle hfin.1.2 hfin.2.1.1
  rw [sbGainPlus_def]
  linarith

lemma sbGainMinus_nonneg {m n : ℕ} {P : StandardMILP m n} {xStar : Fin n → ℝ} {j : Fin n}
    (hfin : P.HasFiniteStrongBranchingGains xStar j) : 0 ≤ P.sbGainMinus xStar j := by
  rw [hasFiniteStrongBranchingGains_def] at hfin
  have hle := (lemma_lp_le_branching P j (xStar j)).2
  have h1 := EReal.toReal_le_toReal hle hfin.1.2 hfin.2.2.1
  rw [sbGainMinus_def]
  linarith

/-- Strong branching score `score(j) = f(Δ_j^+, Δ_j^-)` (`eq:sb-score`). -/
noncomputable def sbScore {m n : ℕ} (f : ℝ → ℝ → ℝ) (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) : ℝ :=
  f (P.sbGainPlus xStar j) (P.sbGainMinus xStar j)

lemma sbScore_def {m n : ℕ} (f : ℝ → ℝ → ℝ) (P : StandardMILP m n) (xStar : Fin n → ℝ)
    (j : Fin n) :
    P.sbScore f xStar j = f (P.sbGainPlus xStar j) (P.sbGainMinus xStar j) := by
  unfold sbScore; rfl

end StandardMILP

/-- Weighted min/max strong branching score `(1 - μ) * min a b + μ * max a b`. -/
def sbWeightedMinMaxScore (μ a b : ℝ) : ℝ :=
  (1 - μ) * min a b + μ * max a b

lemma sbWeightedMinMaxScore_def (μ a b : ℝ) :
    sbWeightedMinMaxScore μ a b = (1 - μ) * min a b + μ * max a b := by
  unfold sbWeightedMinMaxScore; rfl

/-- Product strong branching score `max a ε * max b ε`. -/
def sbProductScore (ε a b : ℝ) : ℝ :=
  max a ε * max b ε

lemma sbProductScore_def (ε a b : ℝ) :
    sbProductScore ε a b = max a ε * max b ε := by
  unfold sbProductScore; rfl

theorem continuous_sbWeightedMinMaxScore (μ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ sbWeightedMinMaxScore μ p.1 p.2) := by
  unfold sbWeightedMinMaxScore
  fun_prop

theorem sbWeightedMinMaxScore_symm (μ a b : ℝ) :
    sbWeightedMinMaxScore μ a b = sbWeightedMinMaxScore μ b a := by
  simp [sbWeightedMinMaxScore_def, min_comm, max_comm]

theorem continuous_sbProductScore (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ sbProductScore ε p.1 p.2) := by
  unfold sbProductScore
  fun_prop

theorem sbProductScore_symm (ε a b : ℝ) :
    sbProductScore ε a b = sbProductScore ε b a := by
  simp [sbProductScore_def, mul_comm]

end Papers.arxiv_2512_09355
