/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Papers.arxiv_2506_21483.Jacobians

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Relaxed Index-Reduced DAE Algebraic Jacobian and Regularity

Algebraic coordinate ordering, algebraic residual map, upper-triangular Jacobian structure,
diagonal block formulas, and necessary and sufficient index-1 regularity criterion for the
slack-variable relaxation of the index-reduced batch distillation DAE system.

## Main declarations

* `Papers.arxiv_2506_21483.RelaxAlgIdx`, `Papers.arxiv_2506_21483.relaxAlgKey`,
  `Papers.arxiv_2506_21483.relaxAlgKey_injective`, `Papers.arxiv_2506_21483.relaxAlgEquiv`,
  `Papers.arxiv_2506_21483.instFintypeRelaxAlgIdx`,
  `Papers.arxiv_2506_21483.instLinearOrderRelaxAlgIdx`:
  ordered index type `(V^S..V^1, s^1..s^S, y^1..y^S, T^1..T^S, x_C^1..x_C^S, L^1..L^{S-1})` for
  the `(5 + C)S - 1` algebraic variables and equations of the relaxed system.
* `Papers.arxiv_2506_21483.relaxAlgMap`, `Papers.arxiv_2506_21483.relaxAlgOfTraj`,
  `Papers.arxiv_2506_21483.relaxAlgMap_relaxAlgOfTraj_eq_zero`: algebraic residual map
  `(aux_0^S..aux_0^1, slack^1..slack^S, ydef, edef, xsum, hold)`, trajectory embedding, and
  residual vanishing along solutions of `SolvesRelaxed` (`(512)`).
* `Papers.arxiv_2506_21483.relax_jacobian_isUpperTriangular`: upper-triangularity of
  `D_{(η,s)} g(ζ)` under the block ordering `RelaxAlgIdx`.
* `Papers.arxiv_2506_21483.relax_jacobian_diag_vapor`,
  `Papers.arxiv_2506_21483.relax_jacobian_diag_slack`,
  `Papers.arxiv_2506_21483.relax_jacobian_diag_yMole`,
  `Papers.arxiv_2506_21483.relax_jacobian_yMole_offDiag`,
  `Papers.arxiv_2506_21483.relax_jacobian_diag_temp`,
  `Papers.arxiv_2506_21483.relax_jacobian_diag_xLast`,
  `Papers.arxiv_2506_21483.relax_jacobian_diag_liquid`: exact diagonal entries and diagonal-block
  entries of `D_{(η,s)} g(ζ)`.
* `Papers.arxiv_2506_21483.regularity_of_relaxed_system_at`,
  `Papers.arxiv_2506_21483.regularity_of_relaxed_system`: pointwise and interval-wide necessary
  and sufficient regularity characterization `IsUnit (D_{(η,s)} g(ζ(t))) ↔ ∀ j, s^j(t) ≠ 0`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.3.2
  (`sec:slack-variable-approach`, eqs. `(507)-(517)`), and Appendix A.5.2
  (`app:relaxation-approach`, `lm:Jacobian-upper-triangular,relaxed`,
  `prop:regularity-of-relaxed-system`, eqs. `(1551)-(1609)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators Matrix

section RelaxedJacobian

/-! ### 1. Algebraic Coordinate Indexing and Residual Map (`(1551)`, `(1563)`) -/

/-- Algebraic variable and equation index for the relaxed index-reduced DAE system (`L1551`,
`L1563`): `(V^S..V^1, s^1..s^S, y^1..y^S, T^1..T^S, x_C^1..x_C^S, L^1..L^{S-1})`. -/
inductive RelaxAlgIdx (S C : ℕ) : Type
  | vaporRev (r : Fin S)
  | slack (j : Fin S)
  | yMole (j : Fin S) (i : Fin C)
  | temp (j : Fin S)
  | xLast (j : Fin S)
  | liquid (j : Fin (S - 1))

/-- Lexicographic ordering key for `RelaxAlgIdx`. -/
@[expose] def relaxAlgKey {S C : ℕ} : RelaxAlgIdx S C → ℕ ×ₗ ℕ ×ₗ ℕ
  | .vaporRev r => toLex (0, toLex (r.val, 0))
  | .slack j => toLex (1, toLex (j.val, 0))
  | .yMole j i => toLex (2, toLex (j.val, i.val))
  | .temp j => toLex (3, toLex (j.val, 0))
  | .xLast j => toLex (4, toLex (j.val, 0))
  | .liquid j => toLex (5, toLex (j.val, 0))

/-- Injectivity of `relaxAlgKey`. -/
lemma relaxAlgKey_injective {S C : ℕ} :
    Function.Injective (relaxAlgKey (S := S) (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [relaxAlgKey, toLex.injective.eq_iff, Prod.mk.injEq,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, false_and] at h
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1
  · congr 1 <;> exact Fin.ext (by first | exact h.2.1 | exact h.2.2)
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1

/-- Equivalence between `RelaxAlgIdx S C` and finite sum of `Fin` index types. -/
@[expose] def relaxAlgEquiv (S C : ℕ) :
    RelaxAlgIdx S C ≃ Fin S ⊕ Fin S ⊕ (Fin S × Fin C) ⊕ Fin S ⊕ Fin S ⊕ Fin (S - 1) where
  toFun
    | .vaporRev r => .inl r
    | .slack j => .inr (.inl j)
    | .yMole j i => .inr (.inr (.inl (j, i)))
    | .temp j => .inr (.inr (.inr (.inl j)))
    | .xLast j => .inr (.inr (.inr (.inr (.inl j))))
    | .liquid j => .inr (.inr (.inr (.inr (.inr j))))
  invFun
    | .inl r => .vaporRev r
    | .inr (.inl j) => .slack j
    | .inr (.inr (.inl (j, i))) => .yMole j i
    | .inr (.inr (.inr (.inl j))) => .temp j
    | .inr (.inr (.inr (.inr (.inl j)))) => .xLast j
    | .inr (.inr (.inr (.inr (.inr j)))) => .liquid j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with r | j | ⟨⟨j, i⟩⟩ | j | j | j <;> rfl

/-- `Fintype` instance on `RelaxAlgIdx S C`. -/
instance instFintypeRelaxAlgIdx (S C : ℕ) : Fintype (RelaxAlgIdx S C) :=
  Fintype.ofEquiv _ (relaxAlgEquiv S C).symm

/-- Upper-triangular block linear order on `RelaxAlgIdx S C`
(`(V^S..V^1, s^1..s^S, y, T, x_C, L)`). -/
instance instLinearOrderRelaxAlgIdx (S C : ℕ) : LinearOrder (RelaxAlgIdx S C) :=
  LinearOrder.lift' (relaxAlgKey (S := S) (C := C)) relaxAlgKey_injective

private lemma relaxAlgIdx_lt_iff {S C : ℕ} (a b : RelaxAlgIdx S C) :
    a < b ↔ relaxAlgKey a < relaxAlgKey b := Iff.rfl

private lemma relaxAlgIdx_lt_vaporRev_iff {S C : ℕ} {col : RelaxAlgIdx S C} {r : Fin S} :
    col < .vaporRev r ↔ ∃ r' : Fin S, col = .vaporRev r' ∧ r' < r := by
  rw [relaxAlgIdx_lt_iff]
  cases col with
  | vaporRev r' =>
    simp only [relaxAlgKey, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and,
      and_false, or_false]
    constructor
    · intro h; exact ⟨r', rfl, Fin.lt_def.mpr h⟩
    · rintro ⟨s, h, hs⟩; cases h; exact hs
  | slack _ | yMole _ _ | temp _ | xLast _ | liquid _ =>
    simp [relaxAlgKey, Prod.Lex.toLex_lt_toLex]

/-- Algebraic residual map `g(ξ, η, s, u)` of the relaxed index-reduced DAE system (`(1563)`):
`(aux_0^S..aux_0^1, slack^1..slack^S, ydef, edef, xsum, hold)`. -/
@[expose] noncomputable def relaxAlgMap {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) : RelaxAlgIdx S C → ℝ
  | .vaporRev r =>
    auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
      (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) 0 n (revFin r)
  | .slack j => (∑ i : Fin C, η (.yMole j i)) - 1 - η (.slack j)
  | .yMole j i =>
    η (.yMole j i) -
      laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .temp j =>
    H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
  | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j))

lemma relaxAlgMap_def {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) :
    relaxAlgMap laws eps P n xHat H η = fun r ↦ match r with
      | .vaporRev r =>
        auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
          (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) 0 n (revFin r)
      | .slack j => (∑ i : Fin C, η (.yMole j i)) - 1 - η (.slack j)
      | .yMole j i =>
        η (.yMole j i) -
          laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .temp j =>
        H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
      | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := by
  funext r; exact relaxAlgMap.eq_def laws eps P n xHat H η r

@[simp, grind =] lemma relaxAlgMap_vaporRev {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (r : Fin S) :
    relaxAlgMap laws eps P n xHat H η (.vaporRev r) =
      auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
        (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) 0 n (revFin r) := rfl

@[simp, grind =] lemma relaxAlgMap_slack {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (j : Fin S) :
    relaxAlgMap laws eps P n xHat H η (.slack j) =
      (∑ i : Fin C, η (.yMole j i)) - 1 - η (.slack j) := rfl

@[simp, grind =] lemma relaxAlgMap_yMole {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (j : Fin S) (i : Fin C) :
    relaxAlgMap laws eps P n xHat H η (.yMole j i) =
      η (.yMole j i) -
        laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := rfl

@[simp, grind =] lemma relaxAlgMap_temp {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (j : Fin S) :
    relaxAlgMap laws eps P n xHat H η (.temp j) =
      H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := rfl

@[simp, grind =] lemma relaxAlgMap_xLast {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (j : Fin S) :
    relaxAlgMap laws eps P n xHat H η (.xLast j) =
      (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1 := rfl

@[simp, grind =] lemma relaxAlgMap_liquid {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) (j : Fin (S - 1)) :
    relaxAlgMap laws eps P n xHat H η (.liquid j) =
      n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := rfl

/-- Package the algebraic variables `(η, s)` (`(1551)`) from a trajectory `traj` and slack
variables `slack` at time `t`. -/
@[expose] def relaxAlgOfTraj {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C)
    (slack : Fin S → ℝ → ℝ) (t : ℝ) : RelaxAlgIdx S C → ℝ
  | .vaporRev r => traj.V (revFin r) t
  | .slack j => slack j t
  | .yMole j i => traj.y j i t
  | .temp j => traj.T j t
  | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
  | .liquid j => traj.L j t

lemma relaxAlgOfTraj_def {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C)
    (slack : Fin S → ℝ → ℝ) (t : ℝ) :
    relaxAlgOfTraj hC traj slack t = fun r ↦ match r with
      | .vaporRev r => traj.V (revFin r) t
      | .slack j => slack j t
      | .yMole j i => traj.y j i t
      | .temp j => traj.T j t
      | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
      | .liquid j => traj.L j t := by
  ext r; cases r <;> rfl

@[simp, grind =] lemma relaxAlgOfTraj_vaporRev {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (r : Fin S) :
    relaxAlgOfTraj hC traj slack t (.vaporRev r) = traj.V (revFin r) t := rfl

@[simp, grind =] lemma relaxAlgOfTraj_slack {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (j : Fin S) :
    relaxAlgOfTraj hC traj slack t (.slack j) = slack j t := rfl

@[simp, grind =] lemma relaxAlgOfTraj_yMole {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (j : Fin S) (i : Fin C) :
    relaxAlgOfTraj hC traj slack t (.yMole j i) = traj.y j i t := rfl

@[simp, grind =] lemma relaxAlgOfTraj_temp {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (j : Fin S) :
    relaxAlgOfTraj hC traj slack t (.temp j) = traj.T j t := rfl

@[simp, grind =] lemma relaxAlgOfTraj_xLast {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (j : Fin S) :
    relaxAlgOfTraj hC traj slack t (.xLast j) =
      traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := rfl

@[simp, grind =] lemma relaxAlgOfTraj_liquid {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (j : Fin (S - 1)) :
    relaxAlgOfTraj hC traj slack t (.liquid j) = traj.L j t := rfl

/-! ### 2. Differentiability, Upper Triangularity, and Diagonal Formulas (`(1568)-(1581)`) -/

private lemma differentiableAt_relaxAlgMap {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (row : RelaxAlgIdx S C) :
    DifferentiableAt ℝ (fun η' ↦ relaxAlgMap laws eps P n xHat H η' row) η := by
  cases row with
  | vaporRev r =>
    exact differentiableAt_auxVal_assembled eps xHat 0 n .liquid (fun m ↦ .vaporRev (revFin m))
      .yMole .xLast (revFin r) η
  | slack j =>
    have hsum : DifferentiableAt ℝ (fun η' : RelaxAlgIdx S C → ℝ ↦
        ∑ i : Fin C, η' (.yMole j i)) η :=
      DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_proj (.yMole j i) η
    exact (hsum.sub (differentiableAt_const 1)).sub (differentiableAt_proj (.slack j) η)
  | yMole j i =>
    exact (differentiableAt_proj (.yMole j i) η).sub
      (differentiableAt_fvle_assembled hc1 (hmemVle j) i)
  | temp j =>
    exact (differentiableAt_const (H j)).sub
      ((differentiableAt_const (n j)).mul (differentiableAt_fhl_assembled hc1 (hmemHl j)))
  | xLast j =>
    exact ((differentiableAt_const _).add (differentiableAt_proj (.xLast j) η)).sub
      (differentiableAt_const 1)
  | liquid j =>
    exact (differentiableAt_const _).sub
      ((differentiableAt_fhold_of_mem hc1 (hmemHold j)).comp η
        (differentiableAt_proj (.liquid j) η))

private lemma relaxAlgMap_yMole_add_single_of_ne {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    (η : RelaxAlgIdx S C → ℝ) {col : RelaxAlgIdx S C} {j : Fin S} {i : Fin C}
    (hY : col ≠ .yMole j i) (hT : col ≠ .temp j) (hX : ∀ m, col ≠ .xLast m) (s : ℝ) :
    relaxAlgMap laws eps P n xHat H (η + s • Pi.single col (1 : ℝ)) (.yMole j i) =
      relaxAlgMap laws eps P n xHat H η (.yMole j i) := by
  have hx : ∀ m, (Pi.single col (1 : ℝ) : RelaxAlgIdx S C → ℝ) (.xLast m) = 0 :=
    fun m ↦ Pi.single_eq_of_ne (hX m).symm 1
  simp only [relaxAlgMap_yMole, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne hY.symm 1, Pi.single_eq_of_ne hT.symm 1, hx, smul_eq_mul, mul_zero,
    add_zero]

/-- Upper triangularity of the relaxed DAE Jacobian `D_{(η,s)} g(ζ)`
(`lm:Jacobian-upper-triangular,relaxed`, `L1568`). -/
theorem relax_jacobian_isUpperTriangular {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) :
    (coordJacobian (relaxAlgMap laws eps P n xHat H) η).IsUpperTriangular := by
  intro row col hlt
  change col < row at hlt
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  apply dirJacobian_eq_zero_of_const
  intro s
  cases row with
  | vaporRev r =>
    obtain ⟨r', rfl, hr'⟩ := relaxAlgIdx_lt_vaporRev_iff.mp hlt
    rw [relaxAlgMap_vaporRev, relaxAlgMap_vaporRev]
    exact auxVal_vaporRev_single_lt hS eps xHat 0 n
      (fun m ↦ RelaxAlgIdx.liquid m) (fun m ↦ RelaxAlgIdx.vaporRev m)
      (fun m c ↦ RelaxAlgIdx.yMole m c) (fun m ↦ RelaxAlgIdx.xLast m)
      (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
      (fun _ _ h ↦ by cases h; rfl) hr' η s
  | slack j =>
    have hneS : col ≠ .slack j := hlt.ne
    have hneY : ∀ i : Fin C, (Pi.single col (1 : ℝ) : RelaxAlgIdx S C → ℝ) (.yMole j i) = 0 := by
      intro i
      refine Pi.single_eq_of_ne (fun hcol ↦ ?_) 1
      rw [← hcol] at hlt
      have hk : relaxAlgKey (.yMole j i : RelaxAlgIdx S C) < relaxAlgKey (.slack j) := hlt
      simp [relaxAlgKey, Prod.Lex.toLex_lt_toLex] at hk
    simp only [relaxAlgMap_slack, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hneS.symm 1,
      hneY, smul_eq_mul, mul_zero, add_zero]
  | yMole j i =>
    have hneY : col ≠ .yMole j i := hlt.ne
    have hneT : col ≠ .temp j := by
      intro hcol
      subst hcol
      have hk : relaxAlgKey (.temp j : RelaxAlgIdx S C) < relaxAlgKey (.yMole j i) := hlt
      simp [relaxAlgKey, Prod.Lex.toLex_lt_toLex] at hk
    have hneX : ∀ m, col ≠ .xLast m := by
      intro m hcol
      subst hcol
      have hk : relaxAlgKey (.xLast m : RelaxAlgIdx S C) < relaxAlgKey (.yMole j i) := hlt
      simp [relaxAlgKey, Prod.Lex.toLex_lt_toLex] at hk
    exact relaxAlgMap_yMole_add_single_of_ne laws eps P n xHat H η hneY hneT hneX s
  | temp j =>
    have hneT : col ≠ .temp j := hlt.ne
    have hneX : ∀ m, (Pi.single col (1 : ℝ) : RelaxAlgIdx S C → ℝ) (.xLast m) = 0 := by
      intro m
      refine Pi.single_eq_of_ne (fun hcol ↦ ?_) 1
      rw [← hcol] at hlt
      have hk : relaxAlgKey (.xLast m : RelaxAlgIdx S C) < relaxAlgKey (.temp j) := hlt
      simp [relaxAlgKey, Prod.Lex.toLex_lt_toLex] at hk
    simp only [relaxAlgMap_temp, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hneT.symm 1,
      hneX, smul_eq_mul, mul_zero, add_zero]
  | xLast j =>
    simp only [relaxAlgMap_xLast, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hlt.ne.symm 1, smul_eq_mul, mul_zero, add_zero]
  | liquid j =>
    simp only [relaxAlgMap_liquid, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne hlt.ne.symm 1, smul_eq_mul, mul_zero, add_zero]

/-- Vapor-stream diagonal entries of `D_{(η,s)} g(ζ)` (`(1575)-(1576)`). -/
lemma relax_jacobian_diag_vapor {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (r : Fin S) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.vaporRev r) (.vaporRev r) =
      (if (revFin r).val + 1 = S then
        -eps * ∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i)
      else -∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i)) /
        n (revFin r) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  have hres := dirJacobian_eq_of_affine
    (F := relaxAlgMap laws eps P n xHat H) (η := η) (row := .vaporRev r) (col := .vaporRev r)
    (a := auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
      (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) 0 n (revFin r))
    (b := (if (revFin r).val + 1 = S then
        -eps * ∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i - 0)
      else -∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i - 0)) /
        n (revFin r))
    fun s ↦ by
      rw [relaxAlgMap_vaporRev]
      exact auxVal_vaporRev_single_self hS eps xHat 0 n
        (fun m ↦ RelaxAlgIdx.liquid m) (fun m ↦ RelaxAlgIdx.vaporRev m)
        (fun m c ↦ RelaxAlgIdx.yMole m c) (fun m ↦ RelaxAlgIdx.xLast m)
        (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
        (fun _ _ h ↦ by cases h; rfl) r η s
  simpa only [sub_zero] using hres

/-- Slack-variable diagonal entries of `D_{(η,s)} g(ζ)` (`(1577)`): `∂_{s^j} slack^j(ζ) = -1`. -/
lemma relax_jacobian_diag_slack {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.slack j) (.slack j) = -1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine (a := (∑ i : Fin C, η (.yMole j i)) - 1 - η (.slack j))
    (b := -1) fun s ↦ ?_
  simp only [relaxAlgMap_slack, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, mul_one]
  ring

/-- Diagonal entries of the vapor-equilibrium block `D_{y^j} ydef^j(ζ)` (`(1578)`). -/
lemma relax_jacobian_diag_yMole {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) (i : Fin C) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.yMole j i) (.yMole j i) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine (a := η (.yMole j i) -
    laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) (b := 1) fun s ↦ ?_
  simp only [relaxAlgMap_yMole, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- Off-diagonal entries between vapor-equilibrium rows and vapor-fraction columns vanish
(`D_{y^{j'}} ydef^j(ζ) = 0` for `j ≠ j'` and off-diagonal entries of `(1578)` vanish). -/
lemma relax_jacobian_yMole_offDiag {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    {j j' : Fin S} {i i' : Fin C} (hne : (j, i) ≠ (j', i')) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.yMole j i) (.yMole j' i') = 0 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  apply dirJacobian_eq_zero_of_const
  intro s
  have hneY : (RelaxAlgIdx.yMole j' i' : RelaxAlgIdx S C) ≠ .yMole j i := by
    intro h; cases h; exact hne rfl
  exact relaxAlgMap_yMole_add_single_of_ne laws eps P n xHat H η
    hneY (by intro h; cases h) (fun m h ↦ by cases h) s

/-- Temperature diagonal entries of `D_{(η,s)} g(ζ)` (`(1579)`):
`∂_{T^j} edef^j(ζ) = -n^j ∂_T f_{hl}(T^j, x^j)`. -/
lemma relax_jacobian_diag_temp {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.temp j) (.temp j) =
      -n j * partialThl laws (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ relaxAlgMap laws eps P n xHat H
      (η + s • Pi.single (.temp j) (1 : ℝ)) (.temp j)) =
      fun s : ℝ ↦ H j - n j * laws.fhl (η (.temp j) + s)
        (assembledX xHat (fun m ↦ η (.xLast m)) j) := by
    ext s
    simp only [relaxAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [hfun]
  exact deriv_sub_mul_fhl_shift hc1 (hmemHl j)

/-- Tail liquid mole-fraction diagonal entries of `D_{(η,s)} g(ζ)` (`(1580)`):
`∂_{x_C^j} xsum^j(ζ) = 1`. -/
lemma relax_jacobian_diag_xLast {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.xLast j) (.xLast j) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine (a := (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1)
    (b := 1) fun s ↦ ?_
  simp only [relaxAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one]
  ring

/-- Liquid-flowrate diagonal entries of `D_{(η,s)} g(ζ)` (`(1581)`):
`∂_{L^j} hold^{j+1}(ζ) = -f_{holdup}'(L^j)`. -/
lemma relax_jacobian_diag_liquid {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (H : Fin S → ℝ)
    {η : RelaxAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin (S - 1)) :
    coordJacobian (relaxAlgMap laws eps P n xHat H) η (.liquid j) (.liquid j) =
      -derivHold laws (η (.liquid j)) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_relaxAlgMap hc1 eps P n xHat H hmemVle hmemHl hmemHold), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ relaxAlgMap laws eps P n xHat H
      (η + s • Pi.single (.liquid j) (1 : ℝ)) (.liquid j)) =
      fun s : ℝ ↦ n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j) + s) := by
    ext s
    simp only [relaxAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  rw [hfun]
  exact deriv_sub_fhold_shift hc1 (hmemHold j)

/-! ### 3. Regularity of the Relaxed System (`prop:regularity-of-relaxed-system`) -/

private lemma assembledX_relaxAlgOfTraj {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (slack : Fin S → ℝ → ℝ) (t : ℝ) (k : Fin S) :
    assembledX (diffXHat traj t) (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) k =
      traj.xVec k t := by
  have hxLast : (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) = trajXLast hC traj t := by
    ext m
    rw [relaxAlgOfTraj_xLast, trajXLast_apply]
  rw [hxLast, assembledX_traj hC]

private lemma sum_yMole_sub_x_relaxAlgOfTraj {S C : ℕ} (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    {slack : Fin S → ℝ → ℝ} (hsol : SolvesRelaxed laws ctrl traj slack I)
    {t : ℝ} (ht : t ∈ I) (j : Fin S) :
    (∑ i : Fin C, (relaxAlgOfTraj hC traj slack t (.yMole j i) -
      assembledX (diffXHat traj t) (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) j i)) =
      slack j t := by
  simp_rw [relaxAlgOfTraj_yMole, assembledX_relaxAlgOfTraj hC, ColumnTrajectory.xVec_apply,
    Finset.sum_sub_distrib, hsol.slackEq j t ht, hsol.unpert.xsum j t ht]
  ring

/-- Along any solution of `SolvesRelaxed`, the trajectory embedding `relaxAlgOfTraj` is a zero
of the algebraic residual map `relaxAlgMap` (`(507)-(513)`). -/
theorem relaxAlgMap_relaxAlgOfTraj_eq_zero {S C : ℕ} (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    {slack : Fin S → ℝ → ℝ} (hsol : SolvesRelaxed laws ctrl traj slack I)
    {t : ℝ} (ht : t ∈ I) :
    relaxAlgMap laws (ctrl.eps t) (ctrl.P t) (fun k ↦ traj.n k t)
      (diffXHat traj t) (fun k ↦ traj.H k t) (relaxAlgOfTraj hC traj slack t) = 0 := by
  ext idx
  rw [Pi.zero_apply]
  cases idx with
  | vaporRev r =>
    rw [relaxAlgMap_vaporRev]
    have hx : assembledX (diffXHat traj t)
        (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) = fun k i ↦ traj.x k i t := by
      ext k i
      rw [assembledX_relaxAlgOfTraj hC, ColumnTrajectory.xVec_apply]
    have hV : (fun m ↦ relaxAlgOfTraj hC traj slack t (.vaporRev (revFin m))) =
        fun m ↦ traj.V m t := by
      ext m; rw [relaxAlgOfTraj_vaporRev, revFin_revFin]
    have hL : (fun m ↦ relaxAlgOfTraj hC traj slack t (.liquid m)) = fun m ↦ traj.L m t := rfl
    have hY : (fun m c ↦ relaxAlgOfTraj hC traj slack t (.yMole m c)) =
        fun m c ↦ traj.y m c t := rfl
    rw [hL, hV, hx, hY]
    exact hsol.unpert.auxZero (revFin r) t ht
  | slack j =>
    rw [relaxAlgMap_slack, relaxAlgOfTraj_slack]
    simp_rw [relaxAlgOfTraj_yMole, hsol.slackEq j t ht]
    ring
  | yMole j i =>
    rw [relaxAlgMap_yMole, relaxAlgOfTraj_yMole, relaxAlgOfTraj_temp,
      assembledX_relaxAlgOfTraj hC, hsol.unpert.ydef j i t ht, sub_self]
  | temp j =>
    rw [relaxAlgMap_temp, relaxAlgOfTraj_temp, assembledX_relaxAlgOfTraj hC,
      hsol.unpert.edef j t ht, sub_self]
  | xLast j =>
    rw [relaxAlgMap_xLast, relaxAlgOfTraj_xLast]
    have hlast := (last_eq_one_sub_sum_iff hC (fun i ↦ traj.x j i t)).mpr
      (hsol.unpert.xsum j t ht)
    simp_rw [diffXHat_apply]
    linarith
  | liquid j =>
    rw [relaxAlgMap_liquid, relaxAlgOfTraj_liquid, hsol.unpert.holdup j t ht, sub_self]

/-- Pointwise index-1 regularity of the relaxed DAE system at a time `t ∈ I`
(`prop:regularity-of-relaxed-system`, `L1594-1605`): under nonvanishing `ε(t)`, `n^j(t)`,
`f_{holdup}'(L^j(t))`, and `∂_T f_{hl}(T^j(t), x^j(t))`, the algebraic Jacobian
`D_{(η,s)} g(ζ(t))` is invertible if and only if every slack variable `s^j(t)` is nonzero. -/
theorem regularity_of_relaxed_system_at {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} {slack : Fin S → ℝ → ℝ}
    (hsol : SolvesRelaxed laws ctrl traj slack I) {t : ℝ} (ht : t ∈ I)
    (hmemVle : ∀ j, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), traj.L j t ∈ Ufhold)
    (heps : ctrl.eps t ≠ 0) (hn : ∀ j, traj.n j t ≠ 0)
    (hhold : ∀ j : Fin (S - 1), derivHold laws (traj.L j t) ≠ 0)
    (hThl : ∀ j, partialThl laws (traj.T j t) (traj.xVec j t) ≠ 0) :
    IsUnit (coordJacobian (relaxAlgMap laws (ctrl.eps t) (ctrl.P t)
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
      (relaxAlgOfTraj hC traj slack t)) ↔
      ∀ j : Fin S, slack j t ≠ 0 := by
  have hmv : ∀ k, (ctrl.P t, relaxAlgOfTraj hC traj slack t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) k) ∈
      Ufvle := by
    intro k
    rw [relaxAlgOfTraj_temp, assembledX_relaxAlgOfTraj hC]
    exact hmemVle k
  have hmh : ∀ k, (relaxAlgOfTraj hC traj slack t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ relaxAlgOfTraj hC traj slack t (.xLast m)) k) ∈
      Ufhl := by
    intro k
    rw [relaxAlgOfTraj_temp, assembledX_relaxAlgOfTraj hC]
    exact hmemHl k
  have hmhold : ∀ k : Fin (S - 1), relaxAlgOfTraj hC traj slack t (.liquid k) ∈ Ufhold :=
    fun k ↦ hmemHold k
  have hut := relax_jacobian_isUpperTriangular hS hc1 (ctrl.eps t) (ctrl.P t)
    (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hut,
    Finset.prod_ne_zero_iff]
  constructor
  · intro hprod j
    have hj := hprod (.vaporRev (revFin j)) (Finset.mem_univ _)
    rw [relax_jacobian_diag_vapor hS hc1 (ctrl.eps t) (ctrl.P t)
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold
      (revFin j), revFin_revFin, sum_yMole_sub_x_relaxAlgOfTraj hC hsol ht j] at hj
    intro hs0
    apply hj
    rw [hs0]
    split_ifs <;> simp
  · intro hslack idx _
    cases idx with
    | vaporRev r =>
      rw [relax_jacobian_diag_vapor hS hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold r,
        sum_yMole_sub_x_relaxAlgOfTraj hC hsol ht (revFin r)]
      refine div_ne_zero ?_ (hn (revFin r))
      split_ifs
      · exact mul_ne_zero (neg_ne_zero.mpr heps) (hslack (revFin r))
      · exact neg_ne_zero.mpr (hslack (revFin r))
    | slack j =>
      rw [relax_jacobian_diag_slack hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j]
      exact neg_ne_zero.mpr one_ne_zero
    | yMole j i =>
      rw [relax_jacobian_diag_yMole hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j i]
      exact one_ne_zero
    | temp j =>
      rw [relax_jacobian_diag_temp hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j,
        relaxAlgOfTraj_temp, assembledX_relaxAlgOfTraj hC]
      exact mul_ne_zero (neg_ne_zero.mpr (hn j)) (hThl j)
    | xLast j =>
      rw [relax_jacobian_diag_xLast hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j]
      exact one_ne_zero
    | liquid j =>
      rw [relax_jacobian_diag_liquid hc1 (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j,
        relaxAlgOfTraj_liquid]
      exact neg_ne_zero.mpr (hhold j)

/-- Index-1 regularity of the relaxed DAE system (`prop:regularity-of-relaxed-system`,
`L1594-1605`): along any solution of `SolvesRelaxed` satisfying nonvanishing `ε(t)`, `n^j(t)`,
`f_{holdup}'(L^j(t))`, and `∂_T f_{hl}(T^j(t), x^j(t))` on `I`, the algebraic Jacobian
`D_{(η,s)} g(ζ(t))` is invertible for every `t ∈ I` if and only if `s^j(t) ≠ 0` for every
`j` and every `t ∈ I` (`(515)-(517)`). -/
theorem regularity_of_relaxed_system {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} {slack : Fin S → ℝ → ℝ}
    (hsol : SolvesRelaxed laws ctrl traj slack I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hhold : ∀ j : Fin (S - 1), ∀ t ∈ I, derivHold laws (traj.L j t) ≠ 0)
    (hThl : ∀ j, ∀ t ∈ I, partialThl laws (traj.T j t) (traj.xVec j t) ≠ 0) :
    (∀ t ∈ I,
      IsUnit (coordJacobian (relaxAlgMap laws (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
        (relaxAlgOfTraj hC traj slack t))) ↔
      ∀ j : Fin S, ∀ t ∈ I, slack j t ≠ 0 := by
  have hpt : ∀ t ∈ I,
      IsUnit (coordJacobian (relaxAlgMap laws (ctrl.eps t) (ctrl.P t)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
        (relaxAlgOfTraj hC traj slack t)) ↔
        ∀ j : Fin S, slack j t ≠ 0 :=
    fun t ht ↦ regularity_of_relaxed_system_at hS hC hc1 hsol ht
      (fun j ↦ hmemVle j t ht) (fun j ↦ hmemHl j t ht) (fun j ↦ hmemHold j t ht)
      (heps t ht) (fun j ↦ hn j t ht) (fun j ↦ hhold j t ht) (fun j ↦ hThl j t ht)
  constructor
  · intro hunit j t ht
    exact (hpt t ht).mp (hunit t ht) j
  · intro hslack t ht
    exact (hpt t ht).mpr fun j ↦ hslack j t ht

end RelaxedJacobian

end Papers.arxiv_2506_21483
