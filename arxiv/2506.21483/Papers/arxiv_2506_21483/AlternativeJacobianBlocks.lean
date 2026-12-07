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
public import Papers.arxiv_2506_21483.SubmodelC2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Alternative Index-Reduced System Jacobian Blocks

Algebraic residual map, index ordering, Jacobian upper-triangularity, and block diagonal entry
formulas for the traditional vapor-summation index-reduced batch distillation DAE system
(`SolvesAlternative`).

## Main declarations

* `Papers.arxiv_2506_21483.AltAlgIdx`, `Papers.arxiv_2506_21483.altAlgKey`,
  `Papers.arxiv_2506_21483.altAlgKey_injective`, `Papers.arxiv_2506_21483.altAlgEquiv`,
  `Papers.arxiv_2506_21483.instFintypeAltAlgIdx`,
  `Papers.arxiv_2506_21483.instLinearOrderAltAlgIdx`:
  ordered algebraic variable and equation index `(V^S..V^1, y^1..y^S, H^1..H^S, T^1..T^S,
  x_C^1..x_C^S, L^1..L^{S-1})`.
* `Papers.arxiv_2506_21483.altAlgMap`, `Papers.arxiv_2506_21483.altAlgOfTraj`:
  algebraic residual map `(aebal^S..aebal^1, ydef, edef, ysum, xsum, hold)` and trajectory
  embedding.
* `Papers.arxiv_2506_21483.alt_jacobian_isUpperTriangular`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_vapor_head`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_vapor_stage`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_yMole`,
  `Papers.arxiv_2506_21483.alt_jacobian_yMole_offDiag`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_enth`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_temp`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_xLast`,
  `Papers.arxiv_2506_21483.alt_jacobian_diag_liquid`:
  upper-triangularity of `D_η g(ζ)` and exact diagonal entry and block formulas.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Appendix A.2 (`(1231)-(1273)`) and Appendix A.5.3
  (`lm:Jacobian-upper-triangular,y-sum-differentiation`, eqs. `(1619)-(1663)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators

/-! ### 1. Alternative System Indexing, Map, Upper Triangularity, and Diagonals -/

section AlternativeJacobian

/-- Algebraic variable and equation index for the alternative vapor-summation DAE system (`L1619`,
`L1632`): `(V^S..V^1, y^1..y^S, H^1..H^S, T^1..T^S, x_C^1..x_C^S, L^1..L^{S-1})`. -/
inductive AltAlgIdx (S C : ℕ) : Type
  | vaporRev (r : Fin S)
  | yMole (j : Fin S) (i : Fin C)
  | enth (j : Fin S)
  | temp (j : Fin S)
  | xLast (j : Fin S)
  | liquid (j : Fin (S - 1))

/-- Lexicographic ordering key for `AltAlgIdx`. -/
@[expose] def altAlgKey {S C : ℕ} : AltAlgIdx S C → ℕ ×ₗ ℕ ×ₗ ℕ
  | .vaporRev r => toLex (0, toLex (r.val, 0))
  | .yMole j i => toLex (1, toLex (j.val, i.val))
  | .enth j => toLex (2, toLex (j.val, 0))
  | .temp j => toLex (3, toLex (j.val, 0))
  | .xLast j => toLex (4, toLex (j.val, 0))
  | .liquid j => toLex (5, toLex (j.val, 0))

/-- Injectivity of `altAlgKey`. -/
lemma altAlgKey_injective {S C : ℕ} :
    Function.Injective (altAlgKey (S := S) (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [altAlgKey, toLex.injective.eq_iff, Prod.mk.injEq,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, false_and] at h
  · congr 1; exact Fin.ext h.2.1
  · congr 1 <;> exact Fin.ext (by first | exact h.2.1 | exact h.2.2)
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1

/-- Equivalence between `AltAlgIdx S C` and finite sum of `Fin` index types. -/
@[expose] def altAlgEquiv (S C : ℕ) :
    AltAlgIdx S C ≃ Fin S ⊕ (Fin S × Fin C) ⊕ Fin S ⊕ Fin S ⊕ Fin S ⊕ Fin (S - 1) where
  toFun
    | .vaporRev r => .inl r
    | .yMole j i => .inr (.inl (j, i))
    | .enth j => .inr (.inr (.inl j))
    | .temp j => .inr (.inr (.inr (.inl j)))
    | .xLast j => .inr (.inr (.inr (.inr (.inl j))))
    | .liquid j => .inr (.inr (.inr (.inr (.inr j))))
  invFun
    | .inl r => .vaporRev r
    | .inr (.inl (j, i)) => .yMole j i
    | .inr (.inr (.inl j)) => .enth j
    | .inr (.inr (.inr (.inl j))) => .temp j
    | .inr (.inr (.inr (.inr (.inl j)))) => .xLast j
    | .inr (.inr (.inr (.inr (.inr j)))) => .liquid j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with r | ⟨⟨j, i⟩⟩ | j | j | j | j <;> rfl

/-- `Fintype` instance on `AltAlgIdx S C`. -/
instance instFintypeAltAlgIdx (S C : ℕ) : Fintype (AltAlgIdx S C) :=
  Fintype.ofEquiv _ (altAlgEquiv S C).symm

/-- Upper-triangular block linear order on `AltAlgIdx S C` (`(V^S..V^1, y, H, T, x_C, L)`). -/
instance instLinearOrderAltAlgIdx (S C : ℕ) : LinearOrder (AltAlgIdx S C) :=
  LinearOrder.lift' (altAlgKey (S := S) (C := C)) altAlgKey_injective

private lemma altAlgIdx_lt_iff {S C : ℕ} (a b : AltAlgIdx S C) :
    a < b ↔ altAlgKey a < altAlgKey b := Iff.rfl

private lemma altAlgIdx_lt_vaporRev_iff {S C : ℕ} {col : AltAlgIdx S C} {r : Fin S} :
    col < .vaporRev r ↔ ∃ r' : Fin S, col = .vaporRev r' ∧ r' < r := by
  rw [altAlgIdx_lt_iff]
  cases col with
  | vaporRev r' =>
    simp only [altAlgKey, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and,
      and_false, or_false]
    constructor
    · intro h; exact ⟨r', rfl, Fin.lt_def.mpr h⟩
    · rintro ⟨s, h, hs⟩; cases h; exact hs
  | yMole _ _ | enth _ | temp _ | xLast _ | liquid _ =>
    simp [altAlgKey, Prod.Lex.toLex_lt_toLex]

/-- Algebraic residual map `g(ξ, η, u)` of the alternative vapor-summation system (`(1632)`):
`(aebal^S..aebal^1, ydef, edef, ysum, xsum, hold)`. -/
@[expose] noncomputable def altAlgMap {S C : ℕ} (laws : ColumnLaws C) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) : AltAlgIdx S C → ℝ
  | .vaporRev r =>
    aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η (.liquid m))
      (fun m ↦ η (.vaporRev (revFin m)))
      (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c))
      (fun m ↦ η (.temp m)) (revFin r)
  | .yMole j i =>
    η (.yMole j i) -
      laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .enth j =>
    η (.enth j) - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
  | .temp j =>
    (∑ i : Fin C, laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) - 1
  | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
  | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j))

lemma altAlgMap_def {S C : ℕ} (laws : ColumnLaws C) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η = fun r ↦ match r with
      | .vaporRev r =>
        aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η (.liquid m))
          (fun m ↦ η (.vaporRev (revFin m)))
          (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c))
          (fun m ↦ η (.temp m)) (revFin r)
      | .yMole j i =>
        η (.yMole j i) -
          laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .enth j =>
        η (.enth j) - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)
      | .temp j =>
        (∑ i : Fin C, laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) - 1
      | .xLast j => (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1
      | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := by
  funext r; exact altAlgMap.eq_def laws eps P Q Tcond Pdot n xHat η r

@[simp, grind =] lemma altAlgMap_vaporRev {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (r : Fin S) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.vaporRev r) =
      aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η (.liquid m))
        (fun m ↦ η (.vaporRev (revFin m)))
        (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c))
        (fun m ↦ η (.temp m)) (revFin r) := rfl

@[simp, grind =] lemma altAlgMap_yMole {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (j : Fin S) (i : Fin C) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.yMole j i) =
      η (.yMole j i) -
        laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := rfl

@[simp, grind =] lemma altAlgMap_enth {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (j : Fin S) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.enth j) =
      η (.enth j) - n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j) := rfl

@[simp, grind =] lemma altAlgMap_temp {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (j : Fin S) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.temp j) =
      (∑ i : Fin C, laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) - 1 :=
  rfl

@[simp, grind =] lemma altAlgMap_xLast {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (j : Fin S) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.xLast j) =
      (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1 := rfl

@[simp, grind =] lemma altAlgMap_liquid {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (η : AltAlgIdx S C → ℝ) (j : Fin (S - 1)) :
    altAlgMap laws eps P Q Tcond Pdot n xHat η (.liquid j) =
      n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := rfl

/-- Package the algebraic variables `η` (`(1619)`) from a trajectory `traj` at time `t`. -/
@[expose] def altAlgOfTraj {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    AltAlgIdx S C → ℝ
  | .vaporRev r => traj.V (revFin r) t
  | .yMole j i => traj.y j i t
  | .enth j => traj.H j t
  | .temp j => traj.T j t
  | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
  | .liquid j => traj.L j t

lemma altAlgOfTraj_def {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    altAlgOfTraj hC traj t = fun r ↦ match r with
      | .vaporRev r => traj.V (revFin r) t
      | .yMole j i => traj.y j i t
      | .enth j => traj.H j t
      | .temp j => traj.T j t
      | .xLast j => traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t
      | .liquid j => traj.L j t := by
  ext r; cases r <;> rfl

@[simp, grind =] lemma altAlgOfTraj_vaporRev {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (r : Fin S) :
    altAlgOfTraj hC traj t (.vaporRev r) = traj.V (revFin r) t := rfl

@[simp, grind =] lemma altAlgOfTraj_yMole {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) (i : Fin C) :
    altAlgOfTraj hC traj t (.yMole j i) = traj.y j i t := rfl

@[simp, grind =] lemma altAlgOfTraj_enth {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    altAlgOfTraj hC traj t (.enth j) = traj.H j t := rfl

@[simp, grind =] lemma altAlgOfTraj_temp {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    altAlgOfTraj hC traj t (.temp j) = traj.T j t := rfl

@[simp, grind =] lemma altAlgOfTraj_xLast {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    altAlgOfTraj hC traj t (.xLast j) = traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := rfl

@[simp, grind =] lemma altAlgOfTraj_liquid {S C : ℕ} (hC : 1 ≤ C)
    (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin (S - 1)) :
    altAlgOfTraj hC traj t (.liquid j) = traj.L j t := rfl

private lemma differentiableAt_altAlgMap {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0)
    (row : AltAlgIdx S C) :
    DifferentiableAt ℝ (fun η' ↦ altAlgMap laws eps P Q Tcond Pdot n xHat η' row) η := by
  have hc1 := hc2.toLawsC1On
  cases row with
  | vaporRev r =>
    have hcond : ∀ k : Fin S, k.val ≠ 0 → ¬ k.val + 1 < S →
        (Tcond, fun i ↦ η (.yMole k i)) ∈ Ufhl := by
      intro k hk0 hkS
      have hk : k = ⟨S - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; have := k.isLt; omega
      rw [hk]
      exact hmemCond
    simp_rw [altAlgMap_vaporRev]
    have h := differentiableAt_aebalVal_assembled hc2 eps P Q Tcond Pdot n xHat
      .liquid (fun m ↦ .vaporRev (revFin m)) .yMole .temp .xLast η (revFin r)
      (hmemVle (revFin r)) hmemHl hmemHv hcond (hTvle (revFin r))
    exact h
  | yMole j i =>
    simp_rw [altAlgMap_yMole]
    exact (differentiableAt_proj (.yMole j i) η).sub
      (differentiableAt_fvle_assembled hc1 (hmemVle j) i)
  | enth j =>
    simp_rw [altAlgMap_enth]
    exact (differentiableAt_proj (.enth j) η).sub
      ((differentiableAt_const (n j)).mul (differentiableAt_fhl_assembled hc1 (hmemHl j)))
  | temp j =>
    simp_rw [altAlgMap_temp]
    have hsum : DifferentiableAt ℝ
        (fun η' : AltAlgIdx S C → ℝ ↦
          ∑ i : Fin C, laws.fvle i P (η' (.temp j)) (assembledX xHat (fun m ↦ η' (.xLast m)) j))
        η :=
      DifferentiableAt.fun_sum fun i _ ↦ differentiableAt_fvle_assembled hc1 (hmemVle j) i
    exact hsum.sub (differentiableAt_const 1)
  | xLast j =>
    simp_rw [altAlgMap_xLast]
    exact ((differentiableAt_const _).add (differentiableAt_proj (.xLast j) η)).sub
      (differentiableAt_const 1)
  | liquid j =>
    simp_rw [altAlgMap_liquid]
    exact (differentiableAt_const _).sub
      ((differentiableAt_fhold_of_mem hc1 (hmemHold j)).comp η
        (differentiableAt_proj (.liquid j) η))

private lemma altAlgMap_vaporRev_shift_vaporRev {S C : ℕ} (laws : ColumnLaws C)
    (eps P Q Tcond Pdot : ℝ) (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ)
    (r r' : Fin S) (η : AltAlgIdx S C → ℝ) (s : ℝ) :
    altAlgMap laws eps P Q Tcond Pdot n xHat
        (η + s • Pi.single (.vaporRev r') (1 : ℝ)) (.vaporRev r) =
      aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η (.liquid m))
        ((fun m ↦ η (.vaporRev (revFin m))) + s • Pi.single (revFin r') (1 : ℝ))
        (assembledX xHat (fun m ↦ η (.xLast m))) (fun m c ↦ η (.yMole m c))
        (fun m ↦ η (.temp m)) (revFin r) := by
  have hL : (fun m ↦ (η + s • (Pi.single (AltAlgIdx.vaporRev r') (1 : ℝ) : AltAlgIdx S C → ℝ))
        (.liquid m)) =
      fun m ↦ η (.liquid m) := funext fun m ↦ by simp
  have hV : (fun m ↦ (η + s • (Pi.single (AltAlgIdx.vaporRev r') (1 : ℝ) : AltAlgIdx S C → ℝ))
        (.vaporRev (revFin m))) =
      (fun m ↦ η (.vaporRev (revFin m))) + s • Pi.single (revFin r') (1 : ℝ) := by
    ext m
    by_cases hm : m = revFin r'
    · subst hm; simp
    · have hne : (AltAlgIdx.vaporRev (revFin m) : AltAlgIdx S C) ≠ .vaporRev r' := by
        intro h; apply hm; cases h; rw [revFin_revFin]
      simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hne]
  have hX : (fun m ↦ (η + s • (Pi.single (AltAlgIdx.vaporRev r') (1 : ℝ) : AltAlgIdx S C → ℝ))
        (.xLast m)) =
      fun m ↦ η (.xLast m) := funext fun m ↦ by simp
  have hY : (fun m c ↦ (η + s • (Pi.single (AltAlgIdx.vaporRev r') (1 : ℝ) : AltAlgIdx S C → ℝ))
        (.yMole m c)) =
      fun m c ↦ η (.yMole m c) := by
    ext m c; simp
  have hT : (fun m ↦ (η + s • (Pi.single (AltAlgIdx.vaporRev r') (1 : ℝ) : AltAlgIdx S C → ℝ))
        (.temp m)) =
      fun m ↦ η (.temp m) := funext fun m ↦ by simp
  rw [altAlgMap_vaporRev, hL, hV, hX, hY, hT]

/-- Upper triangularity of the alternative system algebraic Jacobian `D_η g(ζ)`
(`lm:Jacobian-upper-triangular,y-sum-differentiation`, `L1637`). -/
theorem alt_jacobian_isUpperTriangular {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) :
    (coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η).IsUpperTriangular := by
  intro row col hlt
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  apply dirJacobian_eq_zero_of_const
  intro s
  cases row with
  | vaporRev r =>
    obtain ⟨r', rfl, hr'⟩ := altAlgIdx_lt_vaporRev_iff.mp hlt
    have hgt : revFin r < revFin r' := (revFin_lt_iff r' r).mp hr'
    rw [altAlgMap_vaporRev_shift_vaporRev, altAlgMap_vaporRev]
    exact aebalVal_update_gt hS laws eps P Q Tcond Pdot n _ _ _ _ _ hgt s
  | yMole j i =>
    have hneY : (AltAlgIdx.yMole j i : AltAlgIdx S C) ≠ col := hlt.ne.symm
    have hneT : ∀ k : Fin S, (AltAlgIdx.temp k : AltAlgIdx S C) ≠ col := by
      intro k h; rw [← h, altAlgIdx_lt_iff] at hlt
      simp [altAlgKey, Prod.Lex.toLex_lt_toLex] at hlt
    have hneX : ∀ m : Fin S, (AltAlgIdx.xLast m : AltAlgIdx S C) ≠ col := by
      intro m h; rw [← h, altAlgIdx_lt_iff] at hlt
      simp [altAlgKey, Prod.Lex.toLex_lt_toLex] at hlt
    simp only [altAlgMap_yMole, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      hneY, hneT, hneX, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  | enth j =>
    have hneE : (AltAlgIdx.enth j : AltAlgIdx S C) ≠ col := hlt.ne.symm
    have hneT : ∀ k : Fin S, (AltAlgIdx.temp k : AltAlgIdx S C) ≠ col := by
      intro k h; rw [← h, altAlgIdx_lt_iff] at hlt
      simp [altAlgKey, Prod.Lex.toLex_lt_toLex] at hlt
    have hneX : ∀ m : Fin S, (AltAlgIdx.xLast m : AltAlgIdx S C) ≠ col := by
      intro m h; rw [← h, altAlgIdx_lt_iff] at hlt
      simp [altAlgKey, Prod.Lex.toLex_lt_toLex] at hlt
    simp only [altAlgMap_enth, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      hneE, hneT, hneX, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  | temp j =>
    have hneT : (AltAlgIdx.temp j : AltAlgIdx S C) ≠ col := hlt.ne.symm
    have hneX : ∀ m : Fin S, (AltAlgIdx.xLast m : AltAlgIdx S C) ≠ col := by
      intro m h; rw [← h, altAlgIdx_lt_iff] at hlt
      simp [altAlgKey, Prod.Lex.toLex_lt_toLex] at hlt
    simp only [altAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      hneT, hneX, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  | xLast j =>
    have hneX : (AltAlgIdx.xLast j : AltAlgIdx S C) ≠ col := hlt.ne.symm
    simp only [altAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hneX, ↓reduceIte,
      smul_eq_mul, mul_zero, add_zero]
  | liquid j =>
    have hneL : (AltAlgIdx.liquid j : AltAlgIdx S C) ≠ col := hlt.ne.symm
    simp only [altAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_apply, hneL, ↓reduceIte,
      smul_eq_mul, mul_zero, add_zero]

private lemma alt_jacobian_diag_vapor_aux {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (r : Fin S) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.vaporRev r) (.vaporRev r) =
      if (revFin r).val + 1 = S then
        -eps * laws.fhl (η (.temp (revFin r)))
          (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) -
          eps * (∑ i : Fin C, aVec laws P (η (.temp (revFin r)))
            (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) i *
            (η (.yMole (revFin r) i) -
              assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i)) -
          (1 - eps) * laws.fhl Tcond (fun i ↦ η (.yMole (revFin r) i)) +
          laws.fhv (η (.temp (revFin r))) (fun i ↦ η (.yMole (revFin r) i))
      else
        -laws.fhl (η (.temp (revFin r)))
          (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) -
          (∑ i : Fin C, aVec laws P (η (.temp (revFin r)))
            (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) i *
            (η (.yMole (revFin r) i) -
              assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i)) +
          laws.fhv (η (.temp (revFin r))) (fun i ↦ η (.yMole (revFin r) i)) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  refine dirJacobian_eq_of_affine
    (a := aebalVal laws eps P Q Tcond Pdot n (fun m ↦ η (.liquid m))
      (fun m ↦ η (.vaporRev (revFin m))) (assembledX xHat (fun m ↦ η (.xLast m)))
      (fun m c ↦ η (.yMole m c)) (fun m ↦ η (.temp m)) (revFin r))
    fun s ↦ ?_
  rw [altAlgMap_vaporRev_shift_vaporRev]
  exact aebalVal_add_single_vapor hS laws eps P Q Tcond Pdot n _ _ _ _ _ (revFin r) s

/-- Head-stage vapor diagonal entry `\partial_{V^S} \mathrm{aebal}^S(\zeta)` (`(1644)`). -/
lemma alt_jacobian_diag_vapor_head {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η
        (.vaporRev ⟨0, by omega⟩) (.vaporRev ⟨0, by omega⟩) =
      -eps * laws.fhl (η (.temp ⟨S - 1, by omega⟩))
        (assembledX xHat (fun m ↦ η (.xLast m)) ⟨S - 1, by omega⟩) -
        eps * (∑ i : Fin C, aVec laws P (η (.temp ⟨S - 1, by omega⟩))
          (assembledX xHat (fun m ↦ η (.xLast m)) ⟨S - 1, by omega⟩) i *
          (η (.yMole ⟨S - 1, by omega⟩ i) -
            assembledX xHat (fun m ↦ η (.xLast m)) ⟨S - 1, by omega⟩ i)) -
        (1 - eps) * laws.fhl Tcond (fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) +
        laws.fhv (η (.temp ⟨S - 1, by omega⟩)) (fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) := by
  rw [alt_jacobian_diag_vapor_aux hS hc2 eps P Q Tcond Pdot n xHat
    hmemVle hmemHl hmemHv hmemCond hmemHold hTvle ⟨0, by omega⟩, revFin_head (by omega)]
  have hS_eq : (⟨S - 1, by omega⟩ : Fin S).val + 1 = S := by dsimp only; omega
  simp only [hS_eq, ↓reduceIte]

/-- Non-head vapor diagonal entry `\partial_{V^j} \mathrm{aebal}^j(\zeta)` for `j < S`
(`(1646)`). -/
lemma alt_jacobian_diag_vapor_stage {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0)
    {r : Fin S} (hr : (revFin r).val + 1 < S) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.vaporRev r) (.vaporRev r) =
      -laws.fhl (η (.temp (revFin r))) (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) -
        (∑ i : Fin C, aVec laws P (η (.temp (revFin r)))
          (assembledX xHat (fun m ↦ η (.xLast m)) (revFin r)) i *
          (η (.yMole (revFin r) i) -
            assembledX xHat (fun m ↦ η (.xLast m)) (revFin r) i)) +
        laws.fhv (η (.temp (revFin r))) (fun i ↦ η (.yMole (revFin r) i)) := by
  rw [alt_jacobian_diag_vapor_aux hS hc2 eps P Q Tcond Pdot n xHat
    hmemVle hmemHl hmemHv hmemCond hmemHold hTvle r]
  simp only [Nat.ne_of_lt hr, ↓reduceIte]

/-- Vapor mole-fraction diagonal entry `\partial_{y_i^j} \mathrm{ydef}_i^j(\zeta) = 1`
(`(1647)`). -/
lemma alt_jacobian_diag_yMole {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (j : Fin S) (i : Fin C) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.yMole j i) (.yMole j i) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  refine dirJacobian_eq_of_affine (a := η (.yMole j i) -
    laws.fvle i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) (b := 1) fun s ↦ ?_
  simp only [altAlgMap_yMole, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- Off-diagonal entries in the `(y, y)` block vanish (`(1647)`). -/
lemma alt_jacobian_yMole_offDiag {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0)
    {j j' : Fin S} {i i' : Fin C} (hne : (j, i) ≠ (j', i')) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η
      (.yMole j i) (.yMole j' i') = 0 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  apply dirJacobian_eq_zero_of_const
  intro s
  have hne' : (AltAlgIdx.yMole j i : AltAlgIdx S C) ≠ .yMole j' i' := by
    intro h; apply hne; cases h; rfl
  simp only [altAlgMap_yMole, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    hne', reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]

/-- Enthalpy-defining diagonal entry `\partial_{H^j} \mathrm{enthdef}^j(\zeta) = 1`
(`(1648)`). -/
lemma alt_jacobian_diag_enth {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (j : Fin S) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.enth j) (.enth j) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  refine dirJacobian_eq_of_affine (a := η (.enth j) -
    n j * laws.fhl (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) (b := 1) fun s ↦ ?_
  simp only [altAlgMap_enth, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- Equilibrium summation diagonal entry
`\partial_{T^j} \mathrm{ysum}^j(\zeta) = \sum_{i=1}^C \partial_T f_{vle,i}(P, T^j, x^j)`. -/
lemma alt_jacobian_diag_temp {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (j : Fin S) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.temp j) (.temp j) =
      ∑ i : Fin C, partialTvle laws i P (η (.temp j))
        (assembledX xHat (fun m ↦ η (.xLast m)) j) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ altAlgMap laws eps P Q Tcond Pdot n xHat
      (η + s • Pi.single (.temp j) (1 : ℝ)) (.temp j)) =
      fun s : ℝ ↦ (∑ i : Fin C, laws.fvle i P (η (.temp j) + s)
        (assembledX xHat (fun m ↦ η (.xLast m)) j)) - 1 := by
    ext s
    simp only [altAlgMap_temp, assembledX_def, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
  rw [hfun]
  have hs : HasDerivAt (fun s : ℝ ↦ η (.temp j) + s) (1 : ℝ) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add (η (.temp j))
  have hc1 := hc2.toLawsC1On
  have hterm : ∀ i : Fin C, HasDerivAt
      (fun s : ℝ ↦ laws.fvle i P (η (.temp j) + s) (assembledX xHat (fun m ↦ η (.xLast m)) j))
      (partialTvle laws i P (η (.temp j)) (assembledX xHat (fun m ↦ η (.xLast m)) j)) 0 := by
    intro i
    have hd := ((hasDerivAt_fvle_shiftT hc1 (hmemVle j) i).comp_of_eq (0 : ℝ) hs
      (add_zero (η (.temp j))).symm)
    simpa only [Function.comp_def, mul_one] using hd
  exact ((HasDerivAt.fun_sum fun i _ ↦ hterm i).sub_const 1).deriv

/-- Liquid summation diagonal entry `\partial_{x_C^j} \mathrm{xsum}^j(\zeta) = 1`
(`(1649)`). -/
lemma alt_jacobian_diag_xLast {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (j : Fin S) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.xLast j) (.xLast j) = 1 := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle)]
  refine dirJacobian_eq_of_affine (a := (∑ i : Fin (C - 1), xHat j i) + η (.xLast j) - 1) (b := 1)
    fun s ↦ ?_
  simp only [altAlgMap_xLast, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  ring

/-- Stage holdup diagonal entry `\partial_{L^j} \mathrm{hold}^{j+1}(\zeta) = -f_{holdup}'(L^j)`
(`(1650)`). -/
lemma alt_jacobian_diag_liquid {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) (eps P Q Tcond Pdot : ℝ)
    (n : Fin S → ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) {η : AltAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), assembledX xHat (fun m ↦ η (.xLast m)) k) ∈ Ufhl)
    (hmemHv : ∀ k, (η (.temp k), fun i ↦ η (.yMole k i)) ∈ Ufhv)
    (hmemCond : (Tcond, fun i ↦ η (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (hTvle : ∀ k, (∑ i : Fin C, partialTvle laws i P (η (.temp k))
      (assembledX xHat (fun m ↦ η (.xLast m)) k)) ≠ 0) (j : Fin (S - 1)) :
    coordJacobian (altAlgMap laws eps P Q Tcond Pdot n xHat) η (.liquid j) (.liquid j) =
      -derivHold laws (η (.liquid j)) := by
  rw [coordJacobian_eq_dirJacobian
    (differentiableAt_altAlgMap hS hc2 eps P Q Tcond Pdot n xHat
      hmemVle hmemHl hmemHv hmemCond hmemHold hTvle), dirJacobian_apply]
  have hfun : (fun s : ℝ ↦ altAlgMap laws eps P Q Tcond Pdot n xHat
      (η + s • Pi.single (.liquid j) (1 : ℝ)) (.liquid j)) =
      fun s : ℝ ↦ n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j) + s) := by
    ext s
    simp only [altAlgMap_liquid, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
  rw [hfun]
  exact deriv_sub_fhold_shift hc2.toLawsC1On (hmemHold j)

end AlternativeJacobian

end Papers.arxiv_2506_21483
