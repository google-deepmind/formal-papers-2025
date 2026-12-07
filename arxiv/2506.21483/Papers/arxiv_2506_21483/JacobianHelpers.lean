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
public import Papers.arxiv_2506_21483.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Algebraic Jacobian Helpers and Index-2 Singularity of the Modified Basic DAE System

Shared coordinate-assembly helpers (`revFin`, `assembledX`, `diffXHat`, `trajXLast`), directional
coordinate Jacobians (`dirJacobian`), differentiability and vapor-shift lemmas, and the index-2
singularity theorem for the unreduced modified basic batch distillation DAE system.

## Main declarations

* `Papers.arxiv_2506_21483.revFin`, `Papers.arxiv_2506_21483.assembledX`,
  `Papers.arxiv_2506_21483.diffXHat`, `Papers.arxiv_2506_21483.trajXLast`,
  `Papers.arxiv_2506_21483.assembledX_traj`: stage reversal and liquid-composition assembly
  between `xHat` and `xLast`.
* `Papers.arxiv_2506_21483.dirJacobian`,
  `Papers.arxiv_2506_21483.coordJacobian_eq_dirJacobian`,
  `Papers.arxiv_2506_21483.differentiableAt_auxVal_assembled`,
  `Papers.arxiv_2506_21483.auxVal_vaporRev_single_lt`,
  `Papers.arxiv_2506_21483.auxVal_vaporRev_single_self`: directional Jacobian calculus and
  vapor-stream perturbation lemmas.
* `Papers.arxiv_2506_21483.ModBasicAlgIdx`, `Papers.arxiv_2506_21483.modBasicAlgMap`,
  `Papers.arxiv_2506_21483.modBasic_jacobian_row_vapor_eq_zero`,
  `Papers.arxiv_2506_21483.modBasic_jacobian_col_vapor_eq_zero`,
  `Papers.arxiv_2506_21483.modBasic_jacobian_det_eq_zero`,
  `Papers.arxiv_2506_21483.modBasic_jacobian_not_isUnit`: index-2 singularity of the modified
  basic algebraic equations (`S` zero rows and `S` zero columns).

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.2 (`sec:system-equations`, eqs. `(346)-(353)`,
  eqs. `(383)-(405)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators Matrix

/-! ### 1. Coordinate Assembly, Stage Reversal, and Directional Jacobians -/

section AssemblyHelpers

/-- Reverse stage index `r ↦ S - 1 - r` mapping reverse-ordered vapor coordinates
`(V^S, ..., V^1)` back to stage indices `0, ..., S - 1`. -/
@[expose] def revFin {S : ℕ} (r : Fin S) : Fin S :=
  ⟨S - 1 - r.val, by omega⟩

lemma revFin_def {S : ℕ} (r : Fin S) : revFin r = ⟨S - 1 - r.val, by omega⟩ := rfl

@[simp] lemma revFin_revFin {S : ℕ} (r : Fin S) : revFin (revFin r) = r := by
  ext; dsimp only [revFin]; omega

lemma revFin_lt_iff {S : ℕ} (r₁ r₂ : Fin S) : r₁ < r₂ ↔ revFin r₂ < revFin r₁ := by
  rw [Fin.lt_def, Fin.lt_def]
  dsimp only [revFin]
  omega

lemma revFin_injective {S : ℕ} : Function.Injective (revFin (S := S)) :=
  fun r₁ r₂ h ↦ by rw [← revFin_revFin r₁, ← revFin_revFin r₂, h]

/-- Reconstruct full stage liquid composition vectors from the differential slice
`xHat : Fin S → Fin (C - 1) → ℝ` and algebraic tail mole fractions `xLast : Fin S → ℝ`. -/
@[expose] def assembledX {S C : ℕ} (xHat : Fin S → Fin (C - 1) → ℝ) (xLast : Fin S → ℝ) :
    Fin S → Fin C → ℝ :=
  fun j i ↦ if h : i.val < C - 1 then xHat j ⟨i.val, h⟩ else xLast j

lemma assembledX_def {S C : ℕ} (xHat : Fin S → Fin (C - 1) → ℝ) (xLast : Fin S → ℝ) :
    assembledX xHat xLast =
      fun j i ↦ if h : i.val < C - 1 then xHat j ⟨i.val, h⟩ else xLast j := rfl

@[simp, grind =] lemma assembledX_apply {S C : ℕ} (xHat : Fin S → Fin (C - 1) → ℝ)
    (xLast : Fin S → ℝ) (j : Fin S) (i : Fin C) :
    assembledX xHat xLast j i =
      if h : i.val < C - 1 then xHat j ⟨i.val, h⟩ else xLast j := rfl

lemma assembledX_eq_xVec {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ)
    (j : Fin S) :
    assembledX (fun k (i : Fin (C - 1)) ↦
        traj.x k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t)
      (fun k ↦ traj.x k ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t) j =
      traj.xVec j t := by
  ext i
  rw [assembledX_apply, ColumnTrajectory.xVec_apply]
  split_ifs with hi
  · rfl
  · have hilast : i.val = C - 1 := by have := i.isLt; omega
    congr 1; exact Fin.ext hilast.symm

/-- First `C - 1` differential liquid mole fractions extracted from `traj` at time `t`. -/
@[expose] def diffXHat {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) :
    Fin S → Fin (C - 1) → ℝ :=
  fun k i ↦ traj.x k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t

lemma diffXHat_def {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ) :
    diffXHat traj t = fun k i ↦ traj.x k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t :=
  rfl

@[simp, grind =] lemma diffXHat_apply {S C : ℕ} (traj : ColumnTrajectory S C) (t : ℝ)
    (k : Fin S) (i : Fin (C - 1)) :
    diffXHat traj t k i = traj.x k ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t :=
  rfl

/-- Algebraic tail liquid mole fractions `x_C^j(t)` extracted from `traj` at time `t`. -/
@[expose] def trajXLast {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    Fin S → ℝ :=
  fun k ↦ traj.x k ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t

lemma trajXLast_def {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) :
    trajXLast hC traj t = fun k ↦ traj.x k ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := rfl

@[simp, grind =] lemma trajXLast_apply {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C)
    (t : ℝ) (k : Fin S) :
    trajXLast hC traj t k = traj.x k ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := rfl

lemma assembledX_traj {S C : ℕ} (hC : 1 ≤ C) (traj : ColumnTrajectory S C) (t : ℝ) (j : Fin S) :
    assembledX (diffXHat traj t) (trajXLast hC traj t) j = traj.xVec j t :=
  assembledX_eq_xVec hC traj t j

/-- Directional coordinate Jacobian evaluating axis-wise derivatives
`deriv (fun s ↦ F (η + s • Pi.single col 1) row) 0`. Coincides with `coordJacobian` whenever
every component of `F` is Fréchet differentiable at `η`. -/
@[expose] noncomputable def dirJacobian {ι κ : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (η : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun row col ↦ deriv (fun s : ℝ ↦ F (η + s • Pi.single col (1 : ℝ)) row) 0

lemma dirJacobian_def {ι κ : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (η : ι → ℝ) :
    dirJacobian F η =
      Matrix.of fun row col ↦ deriv (fun s : ℝ ↦ F (η + s • Pi.single col (1 : ℝ)) row) 0 := rfl

@[simp, grind =] lemma dirJacobian_apply {ι κ : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (κ → ℝ)) (η : ι → ℝ) (row : κ) (col : ι) :
    dirJacobian F η row col = deriv (fun s : ℝ ↦ F (η + s • Pi.single col (1 : ℝ)) row) 0 := rfl

lemma coordJacobian_eq_dirJacobian {ι κ : Type*} [Finite ι] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {η : ι → ℝ}
    (hdiff : ∀ row : κ, DifferentiableAt ℝ (fun η' ↦ F η' row) η) :
    coordJacobian F η = dirJacobian F η := by
  cases nonempty_fintype ι
  ext row col
  rw [coordJacobian_apply, dirJacobian_apply]
  have hline : HasDerivAt (fun s : ℝ ↦ η + s • (Pi.single col (1 : ℝ) : ι → ℝ))
      (Pi.single col (1 : ℝ)) 0 := by
    have hs := (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single col (1 : ℝ) : ι → ℝ)
    simpa only [one_smul] using hs.const_add η
  have hf : HasFDerivAt (fun η' ↦ F η' row) (fderiv ℝ (fun η' ↦ F η' row) η)
      (η + (0 : ℝ) • (Pi.single col (1 : ℝ) : ι → ℝ)) := by
    simpa only [zero_smul, add_zero] using (hdiff row).hasFDerivAt
  exact (HasFDerivAt.comp_hasDerivAt 0 hf hline).deriv.symm

lemma dirJacobian_eq_zero_of_const {ι κ : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {η : ι → ℝ} {row : κ} {col : ι}
    (hconst : ∀ s : ℝ, F (η + s • Pi.single col (1 : ℝ)) row = F η row) :
    dirJacobian F η row col = 0 := by
  rw [dirJacobian_apply]
  have heq : (fun s : ℝ ↦ F (η + s • Pi.single col (1 : ℝ)) row) = fun _ ↦ F η row :=
    funext hconst
  rw [heq]
  exact deriv_const 0 (F η row)

lemma dirJacobian_eq_of_affine {ι κ : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {η : ι → ℝ} {row : κ} {col : ι} {a b : ℝ}
    (haff : ∀ s : ℝ, F (η + s • Pi.single col (1 : ℝ)) row = a + b * s) :
    dirJacobian F η row col = b := by
  rw [dirJacobian_apply]
  have heq : (fun s : ℝ ↦ F (η + s • Pi.single col (1 : ℝ)) row) = fun s ↦ a + b * s :=
    funext haff
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ a + b * s) (b * 1) 0 := by
    simpa only [zero_add] using ((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add a
  simpa only [mul_one] using hd.deriv

lemma differentiableAt_proj {ι : Type*} [Finite ι] (k : ι) (η : ι → ℝ) :
    DifferentiableAt ℝ (fun η' : ι → ℝ ↦ η' k) η := by
  cases nonempty_fintype ι
  exact differentiableAt_pi.mp differentiableAt_id k

lemma differentiableAt_assembledX_coord {S C : ℕ} {ι : Type*} [Finite ι]
    (xHat : Fin S → Fin (C - 1) → ℝ) (xLastIdx : Fin S → ι) (j : Fin S) (i : Fin C)
    (η : ι → ℝ) :
    DifferentiableAt ℝ (fun η' : ι → ℝ ↦ assembledX xHat (fun k ↦ η' (xLastIdx k)) j i) η := by
  cases nonempty_fintype ι
  simp only [assembledX_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact differentiableAt_proj (xLastIdx j) η

lemma differentiableAt_assembledX {S C : ℕ} {ι : Type*} [Finite ι]
    (xHat : Fin S → Fin (C - 1) → ℝ) (xLastIdx : Fin S → ι) (j : Fin S) (η : ι → ℝ) :
    DifferentiableAt ℝ (fun η' : ι → ℝ ↦ assembledX xHat (fun k ↦ η' (xLastIdx k)) j) η := by
  cases nonempty_fintype ι
  exact differentiableAt_pi.mpr fun i ↦ differentiableAt_assembledX_coord xHat xLastIdx j i η

lemma differentiableAt_fvle_assembled {C : ℕ} {ι : Type*} [Finite ι] {S : ℕ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P : ℝ}
    {xHat : Fin S → Fin (C - 1) → ℝ} {tempIdx xLastIdx : Fin S → ι} {η : ι → ℝ} {j : Fin S}
    (hmem : (P, η (tempIdx j), assembledX xHat (fun k ↦ η (xLastIdx k)) j) ∈ Ufvle)
    (i : Fin C) :
    DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦
        laws.fvle i P (η' (tempIdx j)) (assembledX xHat (fun k ↦ η' (xLastIdx k)) j))
      η := by
  cases nonempty_fintype ι
  have h1 : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ (P, η' (tempIdx j),
      assembledX xHat (fun k ↦ η' (xLastIdx k)) j)) η :=
    (differentiableAt_const P).prodMk
      ((differentiableAt_proj (tempIdx j) η).prodMk
        (differentiableAt_assembledX xHat xLastIdx j η))
  exact (differentiableAt_fvle_of_mem hc1 hmem i).comp η h1

lemma differentiableAt_fhl_assembled {C : ℕ} {ι : Type*} [Finite ι] {S : ℕ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {xHat : Fin S → Fin (C - 1) → ℝ} {tempIdx xLastIdx : Fin S → ι} {η : ι → ℝ} {j : Fin S}
    (hmem : (η (tempIdx j), assembledX xHat (fun k ↦ η (xLastIdx k)) j) ∈ Ufhl) :
    DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦
        laws.fhl (η' (tempIdx j)) (assembledX xHat (fun k ↦ η' (xLastIdx k)) j))
      η := by
  cases nonempty_fintype ι
  have h1 : DifferentiableAt ℝ (fun η' : ι → ℝ ↦ (η' (tempIdx j),
      assembledX xHat (fun k ↦ η' (xLastIdx k)) j)) η :=
    (differentiableAt_proj (tempIdx j) η).prodMk (differentiableAt_assembledX xHat xLastIdx j η)
  exact (differentiableAt_fhl_of_mem hc1 hmem).comp η h1

lemma differentiableAt_compNumVal_assembled {S C : ℕ} {ι : Type*} [Finite ι]
    (eps : ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (δ : Fin S → Fin C → ℝ)
    (liquidIdx : Fin (S - 1) → ι) (vaporIdx : Fin S → ι)
    (yMoleIdx : Fin S → Fin C → ι) (xLastIdx : Fin S → ι)
    (j : Fin S) (i : Fin C) (η : ι → ℝ) :
    DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦
        compNumVal eps (fun m ↦ η' (liquidIdx m)) (fun m ↦ η' (vaporIdx m))
          (assembledX xHat (fun m ↦ η' (xLastIdx m)))
          (fun m c ↦ η' (yMoleIdx m c)) δ j i)
      η := by
  cases nonempty_fintype ι
  simp only [compNumVal_def]
  have hx : ∀ m, DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦ assembledX xHat (fun k ↦ η' (xLastIdx k)) m i) η :=
    fun m ↦ differentiableAt_assembledX_coord xHat xLastIdx m i η
  split_ifs
  · refine ((differentiableAt_proj (liquidIdx _) η).mul
      (((hx _).sub (hx _)).sub (differentiableAt_const _))).sub ?_
    exact (differentiableAt_proj (vaporIdx _) η).mul
      (((differentiableAt_proj (yMoleIdx _ _) η).sub (hx _)).sub (differentiableAt_const _))
  · exact (differentiableAt_const (0 : ℝ)).sub
      ((differentiableAt_proj (vaporIdx _) η).mul
        (((differentiableAt_proj (yMoleIdx _ _) η).sub (hx _)).sub (differentiableAt_const _)))
  · refine (((differentiableAt_proj (liquidIdx _) η).mul
      (((hx _).sub (hx _)).sub (differentiableAt_const _))).sub
      ((differentiableAt_proj (vaporIdx _) η).mul
        (((differentiableAt_proj (yMoleIdx _ _) η).sub (hx _)).sub
          (differentiableAt_const _)))).add ?_
    exact (differentiableAt_proj (vaporIdx _) η).mul
      (((differentiableAt_proj (yMoleIdx _ _) η).sub (hx _)).sub (differentiableAt_const _))
  · refine DifferentiableAt.add ?_ ?_
    · refine ((differentiableAt_const eps).mul (differentiableAt_proj (vaporIdx _) η)).mul ?_
      exact ((hx _).add (differentiableAt_const _)).sub (differentiableAt_proj (yMoleIdx _ _) η)
    · exact (differentiableAt_proj (vaporIdx _) η).mul
        (((differentiableAt_proj (yMoleIdx _ _) η).sub (hx _)).sub (differentiableAt_const _))

lemma differentiableAt_auxVal_assembled {S C : ℕ} {ι : Type*} [Finite ι]
    (eps : ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (δ : Fin S → Fin C → ℝ) (n : Fin S → ℝ)
    (liquidIdx : Fin (S - 1) → ι) (vaporIdx : Fin S → ι)
    (yMoleIdx : Fin S → Fin C → ι) (xLastIdx : Fin S → ι)
    (j : Fin S) (η : ι → ℝ) :
    DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦
        auxVal eps (fun m ↦ η' (liquidIdx m)) (fun m ↦ η' (vaporIdx m))
          (assembledX xHat (fun m ↦ η' (xLastIdx m)))
          (fun m c ↦ η' (yMoleIdx m c)) δ n j)
      η := by
  cases nonempty_fintype ι
  simp only [auxVal_def, div_eq_mul_inv]
  have hsum : DifferentiableAt ℝ
      (fun η' : ι → ℝ ↦ ∑ i : Fin C,
        compNumVal eps (fun m ↦ η' (liquidIdx m)) (fun m ↦ η' (vaporIdx m))
          (assembledX xHat (fun m ↦ η' (xLastIdx m)))
          (fun m c ↦ η' (yMoleIdx m c)) δ j i) η :=
    DifferentiableAt.fun_sum fun i _ ↦
      differentiableAt_compNumVal_assembled eps xHat δ liquidIdx vaporIdx yMoleIdx xLastIdx j i η
  exact hsum.mul (differentiableAt_const (n j)⁻¹)

lemma compNumVal_add_single_vapor {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ) (k : Fin S) (i : Fin C) (s : ℝ) :
    compNumVal eps L (V + s • Pi.single k (1 : ℝ)) x y δ k i =
      compNumVal eps L V x y δ k i +
        (if k.val + 1 = S then -eps * (y k i - x k i - δ k i)
         else -(y k i - x k i - δ k i)) * s := by
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk : k = ⟨0, Nat.lt_of_lt_of_le (by decide) hS⟩ := Fin.ext hk0
    have h1S : (⟨0, Nat.lt_of_lt_of_le (by decide) hS⟩ : Fin S).val + 1 ≠ S := by
      dsimp only; omega
    rw [hk, compNumVal_pot hS, compNumVal_pot hS]
    simp only [h1S, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    ring
  · by_cases hkS : k.val + 1 < S
    · rw [compNumVal_mid hkpos hkS, compNumVal_mid hkpos hkS]
      have hprev : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ k := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      have hne : k.val + 1 ≠ S := by omega
      simp only [hne, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring
    · have hk : k = ⟨S - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hS) Nat.zero_lt_one⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; have := k.isLt; omega
      have hkeq : (⟨S - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hS)
          Nat.zero_lt_one⟩ : Fin S).val + 1 = S := by
        dsimp only; omega
      have hprev : (⟨S - 2, by omega⟩ : Fin S) ≠
          ⟨S - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hS) Nat.zero_lt_one⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      rw [hk, compNumVal_head hS, compNumVal_head hS]
      simp only [hkeq, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hprev, smul_eq_mul, mul_one, mul_zero, add_zero]
      ring

lemma compNumVal_update_gt {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ) (L : Fin (S - 1) → ℝ)
    (V : Fin S → ℝ) (x y δ : Fin S → Fin C → ℝ) {k m : Fin S} (hkm : k < m)
    (i : Fin C) (s : ℝ) :
    compNumVal eps L (V + s • Pi.single m (1 : ℝ)) x y δ k i = compNumVal eps L V x y δ k i := by
  have hkval : k.val < m.val := hkm
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk : k = ⟨0, Nat.lt_of_lt_of_le (by decide) hS⟩ := Fin.ext hk0
    rw [hk, compNumVal_pot hS, compNumVal_pot hS]
    have hne : (⟨0, Nat.lt_of_lt_of_le (by decide) hS⟩ : Fin S) ≠ m := by
      intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
    simp [Pi.single_eq_of_ne hne]
  · by_cases hkS : k.val + 1 < S
    · rw [compNumVal_mid hkpos hkS, compNumVal_mid hkpos hkS]
      have hne1 : k ≠ m := hkm.ne
      have hne2 : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin S) ≠ m := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · exfalso; have := m.isLt; omega

lemma auxVal_vaporRev_single_lt {S C : ℕ} {ι : Type*} [DecidableEq ι]
    (hS : 2 ≤ S) (eps : ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (δ : Fin S → Fin C → ℝ)
    (n : Fin S → ℝ) (liquidIdx : Fin (S - 1) → ι) (vaporRevIdx : Fin S → ι)
    (yMoleIdx : Fin S → Fin C → ι) (xLastIdx : Fin S → ι)
    (hLV : ∀ m r, liquidIdx m ≠ vaporRevIdx r)
    (hXV : ∀ m r, xLastIdx m ≠ vaporRevIdx r)
    (hYV : ∀ m c r, yMoleIdx m c ≠ vaporRevIdx r)
    (hVV : ∀ m r, vaporRevIdx m = vaporRevIdx r → m = r)
    {r r' : Fin S} (hr' : r' < r) (η : ι → ℝ) (s : ℝ) :
    auxVal eps
      (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (liquidIdx m))
      (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (vaporRevIdx (revFin m)))
      (assembledX xHat
        (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (xLastIdx m)))
      (fun m c ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (yMoleIdx m c))
      δ n (revFin r) =
    auxVal eps (fun m ↦ η (liquidIdx m)) (fun m ↦ η (vaporRevIdx (revFin m)))
      (assembledX xHat (fun m ↦ η (xLastIdx m)))
      (fun m c ↦ η (yMoleIdx m c)) δ n (revFin r) := by
  have hgt : revFin r < revFin r' := (revFin_lt_iff r' r).mp hr'
  have hV : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ))
        (vaporRevIdx (revFin m))) =
      (fun m ↦ η (vaporRevIdx (revFin m))) + s • (Pi.single (revFin r') (1 : ℝ) : Fin S → ℝ) := by
    ext m
    by_cases hm : m = revFin r'
    · subst hm; simp
    · have hne : vaporRevIdx (revFin m) ≠ vaporRevIdx r' := by
        intro h
        apply hm
        simpa only [revFin_revFin] using congr_arg revFin (hVV _ _ h)
      simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hne]
  have hL : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (liquidIdx m)) =
      fun m ↦ η (liquidIdx m) := funext fun m ↦ by simp [Pi.single_eq_of_ne (hLV m r')]
  have hX : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (xLastIdx m)) =
      fun m ↦ η (xLastIdx m) := funext fun m ↦ by simp [Pi.single_eq_of_ne (hXV m r')]
  have hY : (fun m c ↦ (η + s • (Pi.single (vaporRevIdx r') (1 : ℝ) : ι → ℝ)) (yMoleIdx m c)) =
      fun m c ↦ η (yMoleIdx m c) := by
    ext m c; simp [Pi.single_eq_of_ne (hYV m c r')]
  simp only [auxVal_def]
  rw [hL, hX, hY, hV]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ compNumVal_update_gt hS eps _ _ _ _ δ hgt i s

lemma auxVal_vaporRev_single_self {S C : ℕ} {ι : Type*} [DecidableEq ι]
    (hS : 2 ≤ S) (eps : ℝ) (xHat : Fin S → Fin (C - 1) → ℝ) (δ : Fin S → Fin C → ℝ)
    (n : Fin S → ℝ) (liquidIdx : Fin (S - 1) → ι) (vaporRevIdx : Fin S → ι)
    (yMoleIdx : Fin S → Fin C → ι) (xLastIdx : Fin S → ι)
    (hLV : ∀ m r, liquidIdx m ≠ vaporRevIdx r)
    (hXV : ∀ m r, xLastIdx m ≠ vaporRevIdx r)
    (hYV : ∀ m c r, yMoleIdx m c ≠ vaporRevIdx r)
    (hVV : ∀ m r, vaporRevIdx m = vaporRevIdx r → m = r)
    (r : Fin S) (η : ι → ℝ) (s : ℝ) :
    auxVal eps
      (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (liquidIdx m))
      (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (vaporRevIdx (revFin m)))
      (assembledX xHat
        (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (xLastIdx m)))
      (fun m c ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (yMoleIdx m c))
      δ n (revFin r) =
    auxVal eps (fun m ↦ η (liquidIdx m)) (fun m ↦ η (vaporRevIdx (revFin m)))
      (assembledX xHat (fun m ↦ η (xLastIdx m)))
      (fun m c ↦ η (yMoleIdx m c)) δ n (revFin r) +
      ((if (revFin r).val + 1 = S then
          -eps * ∑ i : Fin C, (η (yMoleIdx (revFin r) i) -
            assembledX xHat (fun m ↦ η (xLastIdx m)) (revFin r) i - δ (revFin r) i)
        else -∑ i : Fin C, (η (yMoleIdx (revFin r) i) -
            assembledX xHat (fun m ↦ η (xLastIdx m)) (revFin r) i - δ (revFin r) i)) /
        n (revFin r)) * s := by
  have hV : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ))
        (vaporRevIdx (revFin m))) =
      (fun m ↦ η (vaporRevIdx (revFin m))) + s • (Pi.single (revFin r) (1 : ℝ) : Fin S → ℝ) := by
    ext m
    by_cases hm : m = revFin r
    · subst hm; simp
    · have hne : vaporRevIdx (revFin m) ≠ vaporRevIdx r := by
        intro h
        apply hm
        simpa only [revFin_revFin] using congr_arg revFin (hVV _ _ h)
      simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hne]
  have hL : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (liquidIdx m)) =
      fun m ↦ η (liquidIdx m) := funext fun m ↦ by simp [Pi.single_eq_of_ne (hLV m r)]
  have hX : (fun m ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (xLastIdx m)) =
      fun m ↦ η (xLastIdx m) := funext fun m ↦ by simp [Pi.single_eq_of_ne (hXV m r)]
  have hY : (fun m c ↦ (η + s • (Pi.single (vaporRevIdx r) (1 : ℝ) : ι → ℝ)) (yMoleIdx m c)) =
      fun m c ↦ η (yMoleIdx m c) := by
    ext m c; simp [Pi.single_eq_of_ne (hYV m c r)]
  simp only [auxVal_def]
  rw [hL, hX, hY, hV]
  simp_rw [compNumVal_add_single_vapor hS]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div, div_mul_eq_mul_div]
  congr 2
  split_ifs <;> simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]

lemma deriv_sub_mul_fhl_shift {C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {Hval nval Tval : ℝ} {xvec : Fin C → ℝ}
    (hmem : (Tval, xvec) ∈ Ufhl) :
    deriv (fun s : ℝ ↦ Hval - nval * laws.fhl (Tval + s) xvec) 0 =
      -nval * partialThl laws Tval xvec := by
  have hs : HasDerivAt (fun s : ℝ ↦ Tval + s) (1 : ℝ) 0 := (hasDerivAt_id' (0 : ℝ)).const_add Tval
  have htot := (((hasDerivAt_fhl_shiftT hc1 hmem).comp_of_eq (0 : ℝ) hs
    (add_zero Tval).symm).const_mul nval).const_sub Hval
  simpa only [Function.comp_def, mul_one, neg_mul] using htot.deriv

lemma deriv_sub_fhold_shift {C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {nval Lval : ℝ} (hmem : Lval ∈ Ufhold) :
    deriv (fun s : ℝ ↦ nval - laws.fhold (Lval + s)) 0 = -derivHold laws Lval := by
  have hs : HasDerivAt (fun s : ℝ ↦ Lval + s) (1 : ℝ) 0 := (hasDerivAt_id' (0 : ℝ)).const_add Lval
  have htot := ((hasDerivAt_fhold_shift hc1 hmem).comp_of_eq (0 : ℝ) hs
    (add_zero Lval).symm).const_sub nval
  simpa only [Function.comp_def, mul_one] using htot.deriv

end AssemblyHelpers

/-! ### 2. Index-2 Singularity of the Modified Basic DAE System (`sec:system-equations`) -/

section ModBasicJacobian

/-- Algebraic variable and equation index for the unreduced modified basic DAE system
`(V^1..V^S, y^1..y^S, T^1..T^S, L^1..L^{S-1})` (`sec:system-equations`, `L383-L404`). -/
inductive ModBasicAlgIdx (S C : ℕ) : Type
  | vapor (j : Fin S)
  | yMole (j : Fin S) (i : Fin C)
  | temp (j : Fin S)
  | liquid (j : Fin (S - 1))

/-- Lexicographic ordering key for `ModBasicAlgIdx`. -/
@[expose] def modBasicAlgKey {S C : ℕ} : ModBasicAlgIdx S C → ℕ ×ₗ ℕ ×ₗ ℕ
  | .vapor j => toLex (0, toLex (j.val, 0))
  | .yMole j i => toLex (1, toLex (j.val, i.val))
  | .temp j => toLex (2, toLex (j.val, 0))
  | .liquid j => toLex (3, toLex (j.val, 0))

lemma modBasicAlgKey_injective {S C : ℕ} :
    Function.Injective (modBasicAlgKey (S := S) (C := C)) := by
  intro a b h
  cases a <;> cases b <;> simp only [modBasicAlgKey, toLex.injective.eq_iff, Prod.mk.injEq,
    OfNat.ofNat_ne_zero, Nat.reduceEqDiff, false_and] at h
  · congr 1; exact Fin.ext h.2.1
  · congr 1 <;> exact Fin.ext (by first | exact h.2.1 | exact h.2.2)
  · congr 1; exact Fin.ext h.2.1
  · congr 1; exact Fin.ext h.2.1

/-- Equivalence between `ModBasicAlgIdx S C` and finite sum of `Fin` index types. -/
@[expose] def modBasicAlgEquiv (S C : ℕ) :
    ModBasicAlgIdx S C ≃ Fin S ⊕ (Fin S × Fin C) ⊕ Fin S ⊕ Fin (S - 1) where
  toFun
    | .vapor j => .inl j
    | .yMole j i => .inr (.inl (j, i))
    | .temp j => .inr (.inr (.inl j))
    | .liquid j => .inr (.inr (.inr j))
  invFun
    | .inl j => .vapor j
    | .inr (.inl (j, i)) => .yMole j i
    | .inr (.inr (.inl j)) => .temp j
    | .inr (.inr (.inr j)) => .liquid j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with j | ⟨⟨j, i⟩⟩ | j | j <;> rfl

/-- `Fintype` instance on `ModBasicAlgIdx S C`. -/
instance instFintypeModBasicAlgIdx (S C : ℕ) : Fintype (ModBasicAlgIdx S C) :=
  Fintype.ofEquiv _ (modBasicAlgEquiv S C).symm

/-- Linear order on `ModBasicAlgIdx S C` induced by `(V, y, T, L)` block ordering. -/
instance instLinearOrderModBasicAlgIdx (S C : ℕ) : LinearOrder (ModBasicAlgIdx S C) :=
  LinearOrder.lift' (modBasicAlgKey (S := S) (C := C)) modBasicAlgKey_injective

/-- Algebraic residual map `g(ξ, η, u)` of the unreduced modified basic DAE system
(`(346)-(353)`, ordered `(xsum, ydef, edef, hold)` matching `(V, y, T, L)`). -/
@[expose] noncomputable def modBasicAlgMap {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) : ModBasicAlgIdx S C → ℝ
  | .vapor j => (∑ i : Fin C, x j i) - 1
  | .yMole j i => η (.yMole j i) - laws.fvle i P (η (.temp j)) (x j)
  | .temp j => H j - n j * laws.fhl (η (.temp j)) (x j)
  | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j))

lemma modBasicAlgMap_def {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) :
    modBasicAlgMap laws P n x H η = fun r ↦ match r with
      | .vapor j => (∑ i : Fin C, x j i) - 1
      | .yMole j i => η (.yMole j i) - laws.fvle i P (η (.temp j)) (x j)
      | .temp j => H j - n j * laws.fhl (η (.temp j)) (x j)
      | .liquid j => n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := by
  funext r; exact modBasicAlgMap.eq_def laws P n x H η r

@[simp, grind =] lemma modBasicAlgMap_vapor {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) (j : Fin S) :
    modBasicAlgMap laws P n x H η (.vapor j) = (∑ i : Fin C, x j i) - 1 := rfl

@[simp, grind =] lemma modBasicAlgMap_yMole {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) (j : Fin S) (i : Fin C) :
    modBasicAlgMap laws P n x H η (.yMole j i) =
      η (.yMole j i) - laws.fvle i P (η (.temp j)) (x j) := rfl

@[simp, grind =] lemma modBasicAlgMap_temp {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) (j : Fin S) :
    modBasicAlgMap laws P n x H η (.temp j) = H j - n j * laws.fhl (η (.temp j)) (x j) := rfl

@[simp, grind =] lemma modBasicAlgMap_liquid {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) (j : Fin (S - 1)) :
    modBasicAlgMap laws P n x H η (.liquid j) =
      n ⟨j.val + 1, by omega⟩ - laws.fhold (η (.liquid j)) := rfl

/-- Every `xsum^j` row (`ModBasicAlgIdx.vapor j`) of the unreduced modified basic algebraic
Jacobian is identically zero (`L402`), because liquid summation does not depend on algebraic
variables. -/
theorem modBasic_jacobian_row_vapor_eq_zero {S C : ℕ} (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) (j : Fin S) (col : ModBasicAlgIdx S C) :
    coordJacobian (modBasicAlgMap laws P n x H) η (.vapor j) col = 0 := by
  rw [coordJacobian_apply]
  have hconst : (fun η' ↦ modBasicAlgMap laws P n x H η' (.vapor j)) =
      Function.const _ ((∑ i : Fin C, x j i) - 1) := rfl
  rw [hconst, fderiv_const]
  rfl

/-- Every vapor-stream column `V^j` (`ModBasicAlgIdx.vapor j`) of the unreduced modified basic
algebraic Jacobian is identically zero (`L403`), because `V^1, ..., V^S` never enter the
algebraic equations `(346)-(353)`. -/
theorem modBasic_jacobian_col_vapor_eq_zero {S C : ℕ} {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {P : ℝ}
    {n : Fin S → ℝ} {x : Fin S → Fin C → ℝ} {H : Fin S → ℝ}
    {η : ModBasicAlgIdx S C → ℝ}
    (hmemVle : ∀ k, (P, η (.temp k), x k) ∈ Ufvle)
    (hmemHl : ∀ k, (η (.temp k), x k) ∈ Ufhl)
    (hmemHold : ∀ k : Fin (S - 1), η (.liquid k) ∈ Ufhold)
    (row : ModBasicAlgIdx S C) (j : Fin S) :
    coordJacobian (modBasicAlgMap laws P n x H) η row (.vapor j) = 0 := by
  have hdiff : ∀ r : ModBasicAlgIdx S C,
      DifferentiableAt ℝ (fun η' ↦ modBasicAlgMap laws P n x H η' r) η := by
    intro r
    cases r with
    | vapor k => exact differentiableAt_const _
    | yMole k i =>
      have harg : DifferentiableAt ℝ (fun η' : ModBasicAlgIdx S C → ℝ ↦
          (P, η' (.temp k), x k)) η :=
        (differentiableAt_const P).prodMk
          ((differentiableAt_proj (.temp k) η).prodMk (differentiableAt_const (x k)))
      have hvle : DifferentiableAt ℝ
          ((fun q : ℝ × ℝ × (Fin C → ℝ) ↦ laws.fvle i q.1 q.2.1 q.2.2) ∘
            fun η' : ModBasicAlgIdx S C → ℝ ↦ (P, η' (.temp k), x k)) η :=
        (differentiableAt_fvle_of_mem hc1 (hmemVle k) i).comp η harg
      exact (differentiableAt_proj (.yMole k i) η).sub hvle
    | temp k =>
      have harg : DifferentiableAt ℝ (fun η' : ModBasicAlgIdx S C → ℝ ↦
          (η' (.temp k), x k)) η :=
        (differentiableAt_proj (.temp k) η).prodMk (differentiableAt_const (x k))
      have hhl : DifferentiableAt ℝ
          ((fun q : ℝ × (Fin C → ℝ) ↦ laws.fhl q.1 q.2) ∘
            fun η' : ModBasicAlgIdx S C → ℝ ↦ (η' (.temp k), x k)) η :=
        (differentiableAt_fhl_of_mem hc1 (hmemHl k)).comp η harg
      exact (differentiableAt_const (H k)).sub ((differentiableAt_const (n k)).mul hhl)
    | liquid k =>
      have hhold : DifferentiableAt ℝ
          (laws.fhold ∘ fun η' : ModBasicAlgIdx S C → ℝ ↦ η' (.liquid k)) η :=
        (differentiableAt_fhold_of_mem hc1 (hmemHold k)).comp η
          (differentiableAt_proj (.liquid k) η)
      exact (differentiableAt_const _).sub hhold
  rw [coordJacobian_eq_dirJacobian hdiff]
  apply dirJacobian_eq_zero_of_const
  intro s
  cases row with
  | vapor k => rfl
  | yMole k i | temp k | liquid k => simp [modBasicAlgMap]

/-- Determinant of the modified basic algebraic Jacobian vanishes (`L400-L405`), proving index ≥ 2
whenever `1 ≤ S` (in particular for `2 ≤ S`). -/
theorem modBasic_jacobian_det_eq_zero {S C : ℕ} (hS : 1 ≤ S) (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) :
    (coordJacobian (modBasicAlgMap laws P n x H) η).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (.vapor ⟨0, hS⟩) fun col ↦
    modBasic_jacobian_row_vapor_eq_zero laws P n x H η ⟨0, hS⟩ col

/-- The modified basic algebraic Jacobian is never invertible (`¬ IsUnit ...`). -/
theorem modBasic_jacobian_not_isUnit {S C : ℕ} (hS : 1 ≤ S) (laws : ColumnLaws C) (P : ℝ)
    (n : Fin S → ℝ) (x : Fin S → Fin C → ℝ) (H : Fin S → ℝ)
    (η : ModBasicAlgIdx S C → ℝ) :
    ¬ IsUnit (coordJacobian (modBasicAlgMap laws P n x H) η) := by
  rw [Matrix.isUnit_iff_isUnit_det, modBasic_jacobian_det_eq_zero hS laws]
  exact not_isUnit_zero

end ModBasicJacobian

end Papers.arxiv_2506_21483
