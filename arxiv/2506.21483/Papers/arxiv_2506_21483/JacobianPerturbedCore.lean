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
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2506_21483.JacobianHelpers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Perturbed DAE Algebraic Ordering, Residual Map, and Jacobian Blocks

Algebraic coordinate ordering, algebraic residual map, upper-triangular Jacobian structure, and
diagonal and off-diagonal block formulas for the perturbed index-reduced batch distillation DAE
system.

## Main declarations

* `Papers.arxiv_2506_21483.PertAlgIdx`, `Papers.arxiv_2506_21483.pertAlgKey`,
  `Papers.arxiv_2506_21483.pertAlgKey_injective`,
  `Papers.arxiv_2506_21483.pertAlgEquiv`, `Papers.arxiv_2506_21483.instFintypePertAlgIdx`,
  `Papers.arxiv_2506_21483.instLinearOrderPertAlgIdx`: ordered index type
  `(V^S..V^1, y^1..y^S, T^1..T^S, x_C^1..x_C^S, L^1..L^{S-1})`.
* `Papers.arxiv_2506_21483.pertAlgMap`, `Papers.arxiv_2506_21483.pertAlgOfTraj`: algebraic
  residual map `g_δ` and trajectory embedding.
* `Papers.arxiv_2506_21483.pert_jacobian_isUpperTriangular`,
  `Papers.arxiv_2506_21483.pert_jacobian_diag_vapor`,
  `Papers.arxiv_2506_21483.pert_jacobian_diag_yMole`,
  `Papers.arxiv_2506_21483.pert_jacobian_yMole_offDiag`,
  `Papers.arxiv_2506_21483.pert_jacobian_diag_temp`,
  `Papers.arxiv_2506_21483.pert_jacobian_diag_xLast`,
  `Papers.arxiv_2506_21483.pert_jacobian_diag_liquid`: upper triangularity and block entries of
  `D_η g_δ`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.3.1 (`(494)`), and Appendix A.5.1
  (`lm:Jacobian-upper-triangular`, eqs. `(1430)-(1459)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators Matrix

/-! ### Perturbed Algebraic Indexing, Map, Upper Triangularity, and Diagonals -/

section PerturbedJacobianCore

/-- Algebraic variable and equation index for the perturbed index-reduced DAE system (`L1431`,
`L1443`): `(V^S..V^1, y^1..y^S, T^1..T^S, x_C^1..x_C^S, L^1..L^{S-1})`. -/
inductive PertAlgIdx (S C : ℕ) : Type
  | vaporRev (r : Fin S)
  | yMole (j : Fin S) (i : Fin C)
  | temp (j : Fin S)
  | xLast (j : Fin S)
  | liquid (j : Fin (S - 1))

/-- Lexicographic ordering key for `PertAlgIdx`. -/
@[expose] def pertAlgKey {S C : ℕ} : PertAlgIdx S C → ℕ ×ₗ ℕ ×ₗ ℕ
  | .vaporRev r => toLex (0, toLex (r.val, 0))
  | .yMole j i => toLex (1, toLex (j.val, i.val))
  | .temp j => toLex (2, toLex (j.val, 0))
  | .xLast j => toLex (3, toLex (j.val, 0))
  | .liquid j => toLex (4, toLex (j.val, 0))

lemma pertAlgKey_injective {S C : ℕ} :
    Function.Injective (pertAlgKey (S := S) (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [pertAlgKey, toLex.injective.eq_iff, Prod.mk.injEq,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, false_and] at h
  · congr 1; exact Fin.ext h.2.1
  · congr 1 <;> exact Fin.ext (by first | exact h.2.1 | exact h.2.2)
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1

/-- Equivalence between `PertAlgIdx S C` and finite sum of `Fin` index types. -/
@[expose] def pertAlgEquiv (S C : ℕ) :
    PertAlgIdx S C ≃ Fin S ⊕ (Fin S × Fin C) ⊕ Fin S ⊕ Fin S ⊕ Fin (S - 1) where
  toFun
    | .vaporRev r => .inl r
    | .yMole j i => .inr (.inl (j, i))
    | .temp j => .inr (.inr (.inl j))
    | .xLast j => .inr (.inr (.inr (.inl j)))
    | .liquid j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl r => .vaporRev r
    | .inr (.inl (j, i)) => .yMole j i
    | .inr (.inr (.inl j)) => .temp j
    | .inr (.inr (.inr (.inl j))) => .xLast j
    | .inr (.inr (.inr (.inr j))) => .liquid j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with r | ⟨⟨j, i⟩⟩ | j | j | j <;> rfl

/-- `Fintype` instance on `PertAlgIdx S C`. -/
instance instFintypePertAlgIdx (S C : ℕ) : Fintype (PertAlgIdx S C) :=
  Fintype.ofEquiv _ (pertAlgEquiv S C).symm

/-- Upper-triangular block linear order on `PertAlgIdx S C` (`(V^S..V^1, y, T, x_C, L)`). -/
instance instLinearOrderPertAlgIdx (S C : ℕ) : LinearOrder (PertAlgIdx S C) :=
  LinearOrder.lift' (pertAlgKey (S := S) (C := C)) pertAlgKey_injective

private lemma pertAlgIdx_lt_iff {S C : ℕ} (a b : PertAlgIdx S C) :
    a < b ↔ pertAlgKey a < pertAlgKey b := Iff.rfl

private lemma pertAlgIdx_lt_vaporRev_iff {S C : ℕ} {col : PertAlgIdx S C} {r : Fin S} :
    col < .vaporRev r ↔ ∃ r' : Fin S, col = .vaporRev r' ∧ r' < r := by
  rw [pertAlgIdx_lt_iff]
  cases col with
  | vaporRev r' =>
    simp only [pertAlgKey, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and,
      and_false, or_false]
    constructor
    · intro h; exact ⟨r', rfl, Fin.lt_def.mpr h⟩
    · rintro ⟨s, h, hs⟩; cases h; exact hs
  | yMole _ _ | temp _ | xLast _ | liquid _ =>
    simp [pertAlgKey, Prod.Lex.toLex_lt_toLex]

private lemma pertAlgIdx_lt_yMole_iff {S C : ℕ} {col : PertAlgIdx S C} {j : Fin S} {i : Fin C} :
    col < .yMole j i ↔
      (∃ r' : Fin S, col = .vaporRev r') ∨
        ∃ j' i', col = .yMole j' i' ∧ (j'.val < j.val ∨ j'.val = j.val ∧ i'.val < i.val) := by
  rw [pertAlgIdx_lt_iff]
  cases col <;> simp [pertAlgKey, Prod.Lex.toLex_lt_toLex]

private lemma pertAlgIdx_lt_temp_iff {S C : ℕ} {col : PertAlgIdx S C} {j : Fin S} :
    col < .temp j ↔
      (∃ r' : Fin S, col = .vaporRev r') ∨ (∃ j' i', col = .yMole j' i') ∨
        ∃ j' : Fin S, col = .temp j' ∧ j'.val < j.val := by
  rw [pertAlgIdx_lt_iff]
  cases col <;> simp [pertAlgKey, Prod.Lex.toLex_lt_toLex]

private lemma pertAlgIdx_lt_xLast_iff {S C : ℕ} {col : PertAlgIdx S C} {j : Fin S} :
    col < .xLast j ↔
      (∃ r' : Fin S, col = .vaporRev r') ∨ (∃ j' i', col = .yMole j' i') ∨
        (∃ j' : Fin S, col = .temp j') ∨ ∃ j' : Fin S, col = .xLast j' ∧ j'.val < j.val := by
  rw [pertAlgIdx_lt_iff]
  cases col <;> simp [pertAlgKey, Prod.Lex.toLex_lt_toLex]

private lemma pertAlgIdx_lt_liquid_iff {S C : ℕ} {col : PertAlgIdx S C} {j : Fin (S - 1)} :
    col < .liquid j ↔
      (∃ r' : Fin S, col = .vaporRev r') ∨ (∃ j' i', col = .yMole j' i') ∨
        (∃ j' : Fin S, col = .temp j') ∨ (∃ j' : Fin S, col = .xLast j') ∨
        ∃ j' : Fin (S - 1), col = .liquid j' ∧ j'.val < j.val := by
  rw [pertAlgIdx_lt_iff]
  cases col <;> simp [pertAlgKey, Prod.Lex.toLex_lt_toLex]

/-- Algebraic residual map `g_δ(ξ, η, u)` of the perturbed system (`(1443)`):
`(aux_δ^S..aux_δ^1, ydef, edef, xsum, hold)`. -/
@[expose] noncomputable def pertAlgMap {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) : PertAlgIdx S C → ℝ
  | .vaporRev r =>
    auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
      (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) δ n (revFin r)
  | .yMole j i =>
    η (.yMole j i) -
      laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .temp j =>
    H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
  | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j))

lemma pertAlgMap_def {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) :
    pertAlgMap laws eps P δ n xHat H η = fun r ↦ match r with
      | .vaporRev r =>
        auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
          (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) δ n (revFin r)
      | .yMole j i =>
        η (.yMole j i) -
          laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .temp j =>
        H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
      | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := by
  funext r; exact pertAlgMap.eq_def laws eps P δ n xHat H η r

@[simp, grind =] lemma pertAlgMap_vaporRev {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) (r : Fin S) :
    pertAlgMap laws eps P δ n xHat H η (.vaporRev r) =
      auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
        (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) δ n (revFin r) :=
  rfl

@[simp, grind =] lemma pertAlgMap_yMole {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) (j : Fin S) (i : Fin C) :
    pertAlgMap laws eps P δ n xHat H η (.yMole j i) =
      η (.yMole j i) -
        laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) :=
  rfl

@[simp, grind =] lemma pertAlgMap_temp {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) (j : Fin S) :
    pertAlgMap laws eps P δ n xHat H η (.temp j) =
      H j - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) :=
  rfl

@[simp, grind =] lemma pertAlgMap_xLast {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) (j : Fin S) :
    pertAlgMap laws eps P δ n xHat H η (.xLast j) =
      (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1 :=
  rfl

@[simp, grind =] lemma pertAlgMap_liquid {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) (j : Fin (S - 1)) :
    pertAlgMap laws eps P δ n xHat H η (.liquid j) =
      n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) :=
  rfl

/-- Package the algebraic variables `η` (`(1431)`) from a trajectory `traj` at time `t`. -/
@[expose] def pertAlgOfTraj {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    PertAlgIdx S C → ℝ
  | .vaporRev r => traj.V (revFin r) t
  | .yMole j i => traj.y j i t
  | .temp j => traj.T j t
  | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
  | .liquid j => traj.L j t

lemma pertAlgOfTraj_def {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    pertAlgOfTraj hC traj t = fun r ↦ match r with
      | .vaporRev r => traj.V (revFin r) t
      | .yMole j i => traj.y j i t
      | .temp j => traj.T j t
      | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
      | .liquid j => traj.L j t := by
  ext r; cases r <;> rfl

@[simp, grind =] lemma pertAlgOfTraj_vaporRev {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (r : Fin S) :
    pertAlgOfTraj hC traj t (.vaporRev r) = traj.V (revFin r) t := rfl

@[simp, grind =] lemma pertAlgOfTraj_yMole {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) (i : Fin C) :
    pertAlgOfTraj hC traj t (.yMole j i) = traj.y j i t := rfl

@[simp, grind =] lemma pertAlgOfTraj_temp {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    pertAlgOfTraj hC traj t (.temp j) = traj.T j t := rfl

@[simp, grind =] lemma pertAlgOfTraj_xLast {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    pertAlgOfTraj hC traj t (.xLast j) =
      traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := rfl

@[simp, grind =] lemma pertAlgOfTraj_liquid {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin (S - 1)) :
    pertAlgOfTraj hC traj t (.liquid j) = traj.L j t := rfl

private lemma differentiableAt_pertAlgMap {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (row : PertAlgIdx S C) :
    DifferentiableAt ℝ (fun η' ↦ pertAlgMap laws eps P δ n xHat H η' row) η := by
  cases row with
  | vaporRev r =>
    exact differentiableAt_auxVal_assembled eps xHat δ n .liquid (fun m ↦ .vaporRev (revFin m))
      .yMole .xLast (revFin r) η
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

private lemma pertAlgMap_yMole_add_single_of_ne {S C : ℕ} (laws : ColumnLaws C) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) (η : PertAlgIdx S C → ℝ) {col : PertAlgIdx S C} {j : Fin S} {i : Fin C}
    (hY : col ≠ .yMole j i) (hT : col ≠ .temp j) (hX : ∀ m, col ≠ .xLast m) (s : ℝ) :
    pertAlgMap laws eps P δ n xHat H (η + s • Pi.single col (1 : ℝ)) (.yMole j i) =
      pertAlgMap laws eps P δ n xHat H η (.yMole j i) := by
  have hx : ∀ m, (Pi.single col (1 : ℝ) : PertAlgIdx S C → ℝ) (.xLast m) = 0 :=
    fun m ↦ Pi.single_eq_of_ne (hX m).symm 1
  simp only [pertAlgMap_yMole, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne hY.symm 1, Pi.single_eq_of_ne hT.symm 1, hx, smul_eq_mul, mul_zero,
    add_zero]

/-- Upper triangularity of the perturbed DAE Jacobian `D_η g_δ(ζ)` (`lm:Jacobian-upper-triangular`,
`L1447`). -/
theorem pert_jacobian_isUpperTriangular {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) :
    (coordJacobian (pertAlgMap laws eps P δ n xHat H) η).IsUpperTriangular := by
  intro row col hlt
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold)]
  apply dirJacobian_eq_zero_of_const
  intro s
  cases row with
  | vaporRev r =>
    obtain ⟨r', rfl, hr'⟩ := pertAlgIdx_lt_vaporRev_iff.mp hlt
    rw [pertAlgMap_vaporRev, pertAlgMap_vaporRev]
    exact auxVal_vaporRev_single_lt hS eps xHat δ n
      (fun m ↦ PertAlgIdx.liquid m) (fun m ↦ PertAlgIdx.vaporRev m)
      (fun m c ↦ PertAlgIdx.yMole m c) (fun m ↦ PertAlgIdx.xLast m)
      (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
      (fun _ _ h ↦ by cases h; rfl) hr' η s
  | yMole j i =>
    rcases pertAlgIdx_lt_yMole_iff.mp hlt with ⟨r', rfl⟩ | ⟨j', i', rfl, hord⟩
    · exact pertAlgMap_yMole_add_single_of_ne laws eps P δ n xHat H η
        (by intro h; cases h) (by intro h; cases h) (fun _ h ↦ by cases h) s
    · have hneY : PertAlgIdx.yMole j' i' ≠ .yMole j i := by
        intro h; cases h; omega
      exact pertAlgMap_yMole_add_single_of_ne laws eps P δ n xHat H η
        hneY (by intro h; cases h) (fun _ h ↦ by cases h) s
  | temp j =>
    rcases pertAlgIdx_lt_temp_iff.mp hlt with ⟨r', rfl⟩ | ⟨j', i', rfl⟩ | ⟨j', rfl, hj'⟩
    · simp only [pertAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · have hneT : (PertAlgIdx.temp j : PertAlgIdx S C) ≠ .temp j' := fun h ↦ by cases h; omega
      simp only [pertAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        hneT, reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  | xLast j =>
    rcases pertAlgIdx_lt_xLast_iff.mp hlt with
      ⟨r', rfl⟩ | ⟨j', i', rfl⟩ | ⟨j', rfl⟩ | ⟨j', rfl, hj'⟩
    · simp only [pertAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · have hneX : (PertAlgIdx.xLast j : PertAlgIdx S C) ≠ .xLast j' := fun h ↦ by cases h; omega
      simp only [pertAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hneX, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero]
  | liquid j =>
    rcases pertAlgIdx_lt_liquid_iff.mp hlt with
      ⟨r', rfl⟩ | ⟨j', i', rfl⟩ | ⟨j', rfl⟩ | ⟨j', rfl⟩ | ⟨j', rfl, hj'⟩
    · simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
    · have hneL : (PertAlgIdx.liquid j : PertAlgIdx S C) ≠ .liquid j' := fun h ↦ by
        cases h; omega
      simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hneL, ↓reduceIte,
        smul_eq_mul, mul_zero, add_zero]

/-- Vapor-stream diagonal entries of `D_η g_δ(ζ)` (`(1454)-(1455)`). -/
lemma pert_jacobian_diag_vapor {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (r : Fin S) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.vaporRev r) (.vaporRev r) =
      (if (revFin r).val + 1 = S then
        -eps * ∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i - δ (revFin r) i)
      else -∑ i : Fin C, (η (.yMole (revFin r) i) -
          assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i - δ (revFin r) i)) /
        n (revFin r) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine
    (a := auxVal eps (fun m ↦ η (.liquid m)) (fun m ↦ η (.vaporRev (revFin m)))
      (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c)) δ n (revFin r))
    fun s ↦ ?_
  rw [pertAlgMap_vaporRev]
  exact auxVal_vaporRev_single_self hS eps xHat δ n
    (fun m ↦ PertAlgIdx.liquid m) (fun m ↦ PertAlgIdx.vaporRev m)
    (fun m c ↦ PertAlgIdx.yMole m c) (fun m ↦ PertAlgIdx.xLast m)
    (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h; rfl) r η s

/-- Diagonal entries of the vapor-equilibrium block `D_{y^j} ydef^j(ζ)` (`(1456)`). -/
lemma pert_jacobian_diag_yMole {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) (i : Fin C) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.yMole j i) (.yMole j i) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine (a := η (.yMole j i) -
    laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) (b := 1) fun s ↦ ?_
  simp only [pertAlgMap_yMole, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- Off-diagonal entries in the `(y, y)` block vanish (`D_{y^{j'}} ydef^j(ζ) = 0` for `j ≠ j'`
and off-diagonal entries of `(1456)` vanish). -/
lemma pert_jacobian_yMole_offDiag {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    {j j' : Fin S} {i i' : Fin C} (hne : (j, i) ≠ (j', i')) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.yMole j i) (.yMole j' i') = 0 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold)]
  apply dirJacobian_eq_zero_of_const
  intro s
  have hneY : (PertAlgIdx.yMole j' i' : PertAlgIdx S C) ≠ .yMole j i := by
    intro h; cases h; exact hne rfl
  exact pertAlgMap_yMole_add_single_of_ne laws eps P δ n xHat H η
    hneY (by intro h; cases h) (fun _ h ↦ by cases h) s

/-- Temperature diagonal entries of `D_η g_δ(ζ)` (`(1457)`). -/
lemma pert_jacobian_diag_temp {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.temp j) (.temp j) =
      -n j * partialThl laws (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ pertAlgMap laws eps P δ n xHat H
      (η + s • Pi.single (.temp j) (1 : ℝ)) (.temp j)) =
      fun s : ℝ ↦ H j - n j * laws.fhl (η (.temp j) + s)
        (assembledX xHat (fun m ↦ η (.xLast m)) j) := by
    ext s
    simp only [pertAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [hfun]
  exact deriv_sub_mul_fhl_shift hc1 (hmemHl j)

/-- Liquid tail composition diagonal entries of `D_η g_δ(ζ)` (`(1458)`). -/
lemma pert_jacobian_diag_xLast {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin S) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.xLast j) (.xLast j) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold)]
  refine dirJacobian_eq_of_affine (a := (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1) (b := 1)
    fun s ↦ ?_
  simp only [pertAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

/-- Liquid holdup diagonal entries of `D_η g_δ(ζ)` (`(1459)`). -/
lemma pert_jacobian_diag_liquid {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) (eps P : ℝ)
    (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (H : Fin S → ℝ) {η : PertAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold) (j : Fin (S - 1)) :
    coordJacobian (pertAlgMap laws eps P δ n xHat H) η (.liquid j) (.liquid j) =
      -derivHold laws (η (.liquid j)) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_pertAlgMap hc1 eps P δ n xHat H hmemVle hmemHl hmemHold), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ pertAlgMap laws eps P δ n xHat H
      (η + s • Pi.single (.liquid j) (1 : ℝ)) (.liquid j)) =
      fun s : ℝ ↦ n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j) + s) := by
    ext s
    simp only [pertAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  rw [hfun]
  exact deriv_sub_fhold_shift hc1 (hmemHold j)

end PerturbedJacobianCore

end Papers.arxiv_2506_21483
