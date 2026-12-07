module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoidRun
public import Papers.arxiv_2509_06360.SdpPsdOracle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

/-!
# Polynomial-Time Separation Oracle and Ball Bounds for Eq. (11)

This module implements the generalized separation oracle `sdpCutSep` for the sublevel sets of
the semidefinite relaxation Eq. (11) (`eq:sdr`) of `arXiv:2509.06360` in `ℝ^{d⁴}`, proves that
it is unconditionally `ComputableInPolyTime`, and establishes both outer-ball containment and
inner Slater/cutoff balls:

* `SdpCutParam`, `encSdpCutParam`: parameter bundle for an Eq. (11) objective-cutoff instance.
* `diagCutVec`, `superposCutVec`, `normCutVec`: exact rational dual hyperplane vectors.
* `sdpCutSep`, `sdpCutSep_computableInPolyTime`, `sdpCutSep_spec`: polynomial-time generalized
  separation oracle for `sdpSublevelSet`.
* `sdpFeasibleSet_subset_ball`, `slaterBall_subset`, `cutBall_subset`: explicit polynomial-radius
  outer ball and Slater/cutoff inner balls for the rational ellipsoid runner.
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix Finset
open Cslib.LinearAlgebra
open PaperLib.Optimization.RationalEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime

open scoped ComplexOrder

/-! ### 1. Parameters, target set, and rational constraint cut vectors -/

/-- Parameter record for the Eq. (11) feasibility and objective-cutoff separation oracle. -/
@[ext]
structure SdpCutParam where
  /-- Subspace dimension `d ≥ 1`. -/
  dim : ℕ
  /-- Rational diagonal lower bounds `F_0, ..., F_{d-1}`. -/
  fDiag : List ℚ
  /-- Rational superposition lower bounds `F_1^+, ..., F_{d-1}^+` (indexed by `β`). -/
  fSup : List ℚ
  /-- Dual coordinate representation of the objective matrix `C` in `ℚ^{d⁴}`. -/
  objVec : List ℚ
  /-- Objective upper-bound threshold `t`. -/
  thresh : ℚ
  deriving DecidableEq

/-- Binary Turing-machine encoding of `SdpCutParam` with unary dimension `dim`. -/
enc_structure encSdpCutParam : SdpCutParam where
  dim : encUnary,
  fDiag : (encList encRat),
  fSup : (encList encRat),
  objVec : (encList encRat),
  thresh : encRat

/-- Sublevel set of Eq. (11) primal-feasible points in `ℝ^{d⁴}` with objective `≤ thresh`. -/
def sdpSublevelSet (p : SdpCutParam) (hd : 0 < p.dim) : Set (Fin (sdpRealDim p.dim) → ℝ) :=
  { x | IsSdpFeasible hd (fun α => (p.fDiag.getD α.val 0 : ℝ))
          (fun β => (p.fSup.getD β.val 0 : ℝ)) (hermOfVec p.dim x) ∧
        toVec (sdpRealDim p.dim) p.objVec ⬝ᵥ x ≤ (p.thresh : ℝ) }

theorem mem_sdpSublevelSet_iff {p : SdpCutParam} {hd : 0 < p.dim}
    {x : Fin (sdpRealDim p.dim) → ℝ} :
    x ∈ sdpSublevelSet p hd ↔
      IsSdpFeasible hd (fun α => (p.fDiag.getD α.val 0 : ℝ))
        (fun β => (p.fSup.getD β.val 0 : ℝ)) (hermOfVec p.dim x) ∧
      toVec (sdpRealDim p.dim) p.objVec ⬝ᵥ x ≤ (p.thresh : ℝ) := by
  rfl

/-- Scaled dual vector for diagonal constraint `C_α` in `ℚ^{d⁴}`. -/
@[expose] def diagCutVec (d α : ℕ) (s : ℚ) : List ℚ :=
  let N := d * d
  let a₀ := α * d + α
  (List.range (N * N)).map fun k => if k = a₀ * N + a₀ then s else 0

/-- Scaled dual vector for superposition constraint `C_β^+` in `ℚ^{d⁴}`. -/
@[expose] def superposCutVec (d β : ℕ) (s : ℚ) : List ℚ :=
  let N := d * d
  let inS (u : ℕ) : Bool := u = 0 || u = β || u = β * d || u = β * d + β
  (List.range (N * N)).map fun k =>
    let a := k / N
    let b := k % N
    if inS a && inS b then
      if a = b then s * (1 / 4 : ℚ)
      else if a < b then s * (1 / 2 : ℚ)
      else 0
    else 0

/-- Scaled dual vector for normalization constraint `C_γ^{Nor}` in `ℚ^{d⁴}`. -/
@[expose] def normCutVec (d γ : ℕ) (s : ℚ) : List ℚ :=
  let N := d * d
  (List.range (N * N)).map fun k =>
    let a := k / N
    let b := k % N
    if a = b && a % d = γ then s else 0

private theorem getD_map_range_cut {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ}
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_diagCutVec (d α : ℕ) (s : ℚ) {k : ℕ} (hk : k < d * d * (d * d)) :
    (diagCutVec d α s).getD k 0 =
      if k = (α * d + α) * (d * d) + (α * d + α) then s else 0 := by
  simp [diagCutVec, List.getD_eq_getElem?_getD, hk]

theorem toVec_diagCutVec_dotProduct {d : ℕ} (α : Fin d) (s : ℚ) (x : Fin (sdpRealDim d) → ℝ) :
    toVec (sdpRealDim d) (diagCutVec d α.val s) ⬝ᵥ x =
      (s : ℝ) * hermInner (hermOfVec d x) (diagConstraintMatrix α) := by
  let N := d * d
  let a₀ : Fin N := flatPair (α, α)
  let k₀ : Fin (sdpRealDim d) := flatMat a₀ a₀
  have hre : hermInner (hermOfVec d x) (diagConstraintMatrix α) = x k₀ := by
    rw [hermInner_diagConstraintMatrix, hermOfVec_apply_diag, Complex.ofReal_re]
  rw [hre, dotProduct]
  have hk₀_val : k₀.val = (α.val * d + α.val) * (d * d) + (α.val * d + α.val) := by
    simp [k₀, a₀, flatMat_val, flatPair_val]
  rw [Finset.sum_eq_single k₀]
  · rw [toVec_apply, getD_diagCutVec _ _ _ k₀.isLt]
    simp only [hk₀_val, ↓reduceIte]
  · intro k _ hk
    rw [toVec_apply, getD_diagCutVec _ _ _ k.isLt]
    have hne : k.val ≠ (α.val * d + α.val) * (d * d) + (α.val * d + α.val) := fun h =>
      hk (Fin.ext (h.trans hk₀_val.symm))
    simp only [hne, ↓reduceIte, Rat.cast_zero, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))

private theorem unflatPair_mem_superpos_iff {d : ℕ} (hd : 0 < d) (β : Fin d)
    (a : Fin (d * d)) :
    let u := a.val
    (u = 0 || u = β.val || u = β.val * d || u = β.val * d + β.val) = true ↔
      ((unflatPair a).1 = ⟨0, hd⟩ ∨ (unflatPair a).1 = β) ∧
      ((unflatPair a).2 = ⟨0, hd⟩ ∨ (unflatPair a).2 = β) := by
  let p := unflatPair a
  have ha : a.val = p.1.val * d + p.2.val := by
    have hfp := congrArg Fin.val (flatPair_unflatPair a)
    rw [flatPair_val] at hfp
    exact hfp.symm
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  constructor
  · intro hu
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hu
    have hdiv : p.1.val = a.val / d := unflatPair_fst_val a
    have hmod : p.2.val = a.val % d := unflatPair_snd_val a
    rcases hu with ((hu | hu) | hu) | hu
    · have h1 : p.1.val = 0 := by rw [hdiv, hu]; simp
      have h2 : p.2.val = 0 := by rw [hmod, hu]; simp
      exact ⟨Or.inl (Fin.ext h1), Or.inl (Fin.ext h2)⟩
    · have h1 : p.1.val = 0 := by rw [hdiv, hu]; exact Nat.div_eq_of_lt β.isLt
      have h2 : p.2.val = β.val := by rw [hmod, hu]; exact Nat.mod_eq_of_lt β.isLt
      exact ⟨Or.inl (Fin.ext h1), Or.inr (Fin.ext h2)⟩
    · have h1 : p.1.val = β.val := by
        rw [hdiv, hu, Nat.mul_div_cancel _ hd]
      have h2 : p.2.val = 0 := by rw [hmod, hu, Nat.mul_mod_left]
      exact ⟨Or.inr (Fin.ext h1), Or.inl (Fin.ext h2)⟩
    · have h1 : p.1.val = β.val := by
        rw [hdiv, hu, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt β.isLt, zero_add]
      have h2 : p.2.val = β.val := by
        rw [hmod, hu, Nat.mul_comm β.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt β.isLt]
      exact ⟨Or.inr (Fin.ext h1), Or.inr (Fin.ext h2)⟩
  · rintro ⟨h1, h2⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; left; left
      have h1v : p.1.val = 0 := congrArg Fin.val h1
      have h2v : p.2.val = 0 := congrArg Fin.val h2
      simp [ha, h1v, h2v]
    · left; left; right
      have h1v : p.1.val = 0 := congrArg Fin.val h1
      have h2v : p.2.val = β.val := congrArg Fin.val h2
      simp [ha, h1v, h2v]
    · left; right
      have h1v : p.1.val = β.val := congrArg Fin.val h1
      have h2v : p.2.val = 0 := congrArg Fin.val h2
      simp [ha, h1v, h2v]
    · right
      have h1v : p.1.val = β.val := congrArg Fin.val h1
      have h2v : p.2.val = β.val := congrArg Fin.val h2
      simp [ha, h1v, h2v]

theorem toVec_superposCutVec_dotProduct {d : ℕ} (hd : 0 < d) (β : Fin d) (s : ℚ)
    (x : Fin (sdpRealDim d) → ℝ) :
    toVec (sdpRealDim d) (superposCutVec d β.val s) ⬝ᵥ x =
      (s : ℝ) * hermInner (hermOfVec d x) (superposConstraintMatrix hd β) := by
  rw [hermInner_hermOfVec_eq_dotProduct d x (superposConstraintMatrix_isHermitian hd β)]
  rw [dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_comm (x k)]
  congr 1
  rw [toVec_apply]
  set ab := unflatMat k
  have hk_div : k.val / (d * d) = ab.1.val := (unflatMat_fst_val k).symm
  have hk_mod : k.val % (d * d) = ab.2.val := (unflatMat_snd_val k).symm
  have hmem1 := unflatPair_mem_superpos_iff hd β ab.1
  have hmem2 := unflatPair_mem_superpos_iff hd β ab.2
  simp only [superposCutVec, getD_map_range_cut _ _ _ k.isLt, hk_div, hk_mod]
  rw [dualVecOfHerm_apply]
  dsimp only
  have hab : unflatMat k = ab := rfl
  simp_rw [hab]
  set cond1 := (ab.1.val = 0 || ab.1.val = β.val || ab.1.val = β.val * d ||
    ab.1.val = β.val * d + β.val)
  set cond2 := (ab.2.val = 0 || ab.2.val = β.val || ab.2.val = β.val * d ||
    ab.2.val = β.val * d + β.val)
  by_cases hc : cond1 = true ∧ cond2 = true
  · have hc' : (cond1 && cond2) = true := Bool.and_eq_true _ _ |>.mpr hc
    have hp := hmem1.mp hc.1
    have hq := hmem2.mp hc.2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]
    by_cases heq : ab.1 = ab.2
    · have heqv : ab.1.val = ab.2.val := congrArg Fin.val heq
      rw [ite_eq_left_of_eq_true _ _ (eq_true heqv), ite_eq_left_of_eq_true _ _ (eq_true heq),
        superposConstraintMatrix_apply]
      split_ifs with h <;>
        [ (push_cast; norm_num); exact False.elim (h ⟨hp.1, hp.2, hp.1, hp.2⟩) ]
    · have hnev : ab.1.val ≠ ab.2.val := fun h => heq (Fin.ext h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnev), ite_eq_right_of_eq_false _ _ (eq_false heq)]
      by_cases hlt : ab.1 < ab.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (show ab.1.val < ab.2.val from hlt)),
          ite_eq_left_of_eq_true _ _ (eq_true hlt), superposConstraintMatrix_apply]
        split_ifs with h <;>
          [ (push_cast; norm_num); exact False.elim (h ⟨hp.1, hp.2, hq.1, hq.2⟩) ]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ab.1.val < ab.2.val from hlt)),
          ite_eq_right_of_eq_false _ _ (eq_false hlt), superposConstraintMatrix_apply]
        split_ifs with h <;> [ simp; exact False.elim (h ⟨hq.1, hq.2, hp.1, hp.2⟩) ]
  · have hc' : (cond1 && cond2) ≠ true := fun h => hc (Bool.and_eq_true _ _ |>.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), Rat.cast_zero]
    by_cases heq : ab.1 = ab.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), superposConstraintMatrix_apply]
      split_ifs with h
      · exact False.elim (hc ⟨hmem1.mpr ⟨h.1, h.2.1⟩, hmem2.mpr ⟨heq ▸ h.2.2.1, heq ▸ h.2.2.2⟩⟩)
      · simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      by_cases hlt : ab.1 < ab.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), superposConstraintMatrix_apply]
        split_ifs with h
        · exact False.elim (hc ⟨hmem1.mpr ⟨h.1, h.2.1⟩, hmem2.mpr ⟨h.2.2.1, h.2.2.2⟩⟩)
        · simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), superposConstraintMatrix_apply]
        split_ifs with h
        · exact False.elim (hc ⟨hmem1.mpr ⟨h.2.2.1, h.2.2.2⟩, hmem2.mpr ⟨h.1, h.2.1⟩⟩)
        · simp

theorem toVec_normCutVec_dotProduct {d : ℕ} (γ : Fin d) (s : ℚ) (x : Fin (sdpRealDim d) → ℝ) :
    toVec (sdpRealDim d) (normCutVec d γ.val s) ⬝ᵥ x =
      (s : ℝ) * hermInner (hermOfVec d x) (normConstraintMatrix γ) := by
  rw [hermInner_hermOfVec_eq_dotProduct d x (normConstraintMatrix_isHermitian γ),
    dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_comm (x k)]
  congr 1
  rw [toVec_apply]
  set ab := unflatMat k
  have hk_div : k.val / (d * d) = ab.1.val := (unflatMat_fst_val k).symm
  have hk_mod : k.val % (d * d) = ab.2.val := (unflatMat_snd_val k).symm
  simp only [normCutVec, getD_map_range_cut _ _ _ k.isLt, hk_div, hk_mod]
  rw [dualVecOfHerm_apply]
  dsimp only
  have hab : unflatMat k = ab := rfl
  simp_rw [hab]
  by_cases heq : ab.1 = ab.2
  · have heqv : ab.1.val = ab.2.val := congrArg Fin.val heq
    have hcond : (decide (ab.1.val = ab.2.val) && decide (ab.1.val % d = γ.val)) =
        decide (ab.1.val % d = γ.val) := by simp [heqv]
    have hmod : ab.1.val % d = γ.val ↔ (unflatPair ab.1).2 = γ := by
      simp [Fin.ext_iff, unflatPair_snd_val]
    rw [hcond, ite_eq_left_of_eq_true _ _ (eq_true heq), normConstraintMatrix_apply]
    by_cases hg : ab.1.val % d = γ.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hg))]
      split_ifs with h <;> [ simp; exact False.elim (h ⟨rfl, hmod.mp hg⟩) ]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hg]))]
      split_ifs with h <;> [ exact False.elim (hg (hmod.mpr h.2)); simp ]
  · have hnev : ab.1.val ≠ ab.2.val := fun h => heq (Fin.ext h)
    have hcond : (decide (ab.1.val = ab.2.val) && decide (ab.1.val % d = γ.val)) = false := by
      simp [hnev]
    have hneq_p : unflatPair ab.1 ≠ unflatPair ab.2 := fun h => by
      have h' := congrArg flatPair h
      rw [flatPair_unflatPair, flatPair_unflatPair] at h'
      exact heq h'
    rw [hcond, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, Rat.cast_zero,
      ite_eq_right_of_eq_false _ _ (eq_false heq)]
    by_cases hlt : ab.1 < ab.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), normConstraintMatrix_apply]
      split_ifs with h <;> [ exact False.elim (hneq_p h.1); simp ]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), normConstraintMatrix_apply]
      split_ifs with h <;> [ exact False.elim (hneq_p h.1.symm); simp ]

/-! ### 2. Polynomial-time generalized separation oracle `sdpCutSep` -/

/-- Tail separation stage checking PSD feasibility and the objective cutoff `cᵀ x ≤ thresh`. -/
@[expose] def sdpCutStage6 (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let D := sdpRealDim d
  match psdSep (realifyOfRatList d z) with
  | some u => some (psdCutVec d u)
  | none =>
      if p.thresh < qDot D p.objVec z then
        some ((List.range D).map fun k => p.objVec.getD k 0)
      else
        none

/-- Separation stage checking normalization upper bounds and `sdpCutStage6`. -/
@[expose] def sdpCutStage5 (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let D := sdpRealDim d
  match (List.range d).find? fun γ =>
      decide (1 < qDot D (normCutVec d γ 1) z) with
  | some γ => some (normCutVec d γ 1)
  | none => sdpCutStage6 p z

/-- Separation stage checking superposition upper bounds and `sdpCutStage5`. -/
@[expose] def sdpCutStage4 (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let D := sdpRealDim d
  match (List.range d).find? fun β =>
      decide (0 < β ∧ 1 < qDot D (superposCutVec d β 1) z) with
  | some β => some (superposCutVec d β 1)
  | none => sdpCutStage5 p z

/-- Separation stage checking superposition lower bounds and `sdpCutStage4`. -/
@[expose] def sdpCutStage3 (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let D := sdpRealDim d
  match (List.range d).find? fun β =>
      decide (0 < β ∧ qDot D (superposCutVec d β 1) z < p.fSup.getD β 0) with
  | some β => some (superposCutVec d β (-1))
  | none => sdpCutStage4 p z

/-- Separation stage checking diagonal upper bounds and `sdpCutStage3`. -/
@[expose] def sdpCutStage2 (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let N := d * d
  match (List.range d).find? fun α =>
      decide (1 < z.getD ((α * d + α) * N + (α * d + α)) 0) with
  | some α => some (diagCutVec d α 1)
  | none => sdpCutStage3 p z

/-- Generalized separation oracle for Eq. (11) feasibility and objective cutoff `cᵀ x ≤ thresh`. -/
@[expose] def sdpCutSep (p : SdpCutParam) (z : List ℚ) : Option (List ℚ) :=
  let d := p.dim
  let N := d * d
  match (List.range d).find? fun α =>
      decide (z.getD ((α * d + α) * N + (α * d + α)) 0 < p.fDiag.getD α 0) with
  | some α => some (diagCutVec d α (-1))
  | none => sdpCutStage2 p z

section PolyTimeCutSep

attribute [local irreducible] encRat encSdpCutParam RatTable.enc

private abbrev cutPairEncIn := encPair (encPair encUnary encUnary) encRat

private theorem cutPair_d_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.1) cutPairEncIn encUnary :=
  (fst _ _).fst'

private theorem cutPair_idx_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.2) cutPairEncIn encUnary :=
  (fst _ _).snd'

private theorem cutPair_s_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.2) cutPairEncIn encRat :=
  snd _ _

private theorem cutPair_N_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => p.1.1 * p.1.1) cutPairEncIn encUnary :=
  unary_mul' cutPair_d_poly cutPair_d_poly

private theorem cutPair_D_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => (p.1.1 * p.1.1) * (p.1.1 * p.1.1))
      cutPairEncIn encUnary :=
  unary_mul' cutPair_N_poly cutPair_N_poly

private theorem diagCutVec_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => diagCutVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRat) (encList encRat) := by
  refine (mapWithInput (range.comp cutPair_D_poly) ?_).of_enc_eq fun _ => rfl
  let encK := encPair cutPairEncIn encUnary
  have hp := fst cutPairEncIn encUnary
  have hk := snd cutPairEncIn encUnary
  have ha0 : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2 * q.1.1.1 + q.1.1.2) encK encUnary :=
    unary_add' (unary_mul' (cutPair_idx_poly.comp hp) (cutPair_d_poly.comp hp))
      (cutPair_idx_poly.comp hp)
  have hidx : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ =>
        (q.1.1.2 * q.1.1.1 + q.1.1.2) * (q.1.1.1 * q.1.1.1) + (q.1.1.2 * q.1.1.1 + q.1.1.2))
      encK encUnary :=
    unary_add' (unary_mul' ha0 (cutPair_N_poly.comp hp)) ha0
  have heq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ =>
        decide (q.2 = (q.1.1.2 * q.1.1.1 + q.1.1.2) * (q.1.1.1 * q.1.1.1) +
          (q.1.1.2 * q.1.1.1 + q.1.1.2)))
      encK encBool :=
    (unary_beq hk hidx).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  exact (heq.ite' (cutPair_s_poly.comp hp) (const 0)).of_enc_eq fun _ => congrArg encRat (by simp)

private theorem superposCutVec_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => superposCutVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRat) (encList encRat) := by
  refine (mapWithInput (range.comp cutPair_D_poly) ?_).of_enc_eq fun _ => rfl
  let encK := encPair cutPairEncIn encUnary
  have hp := fst cutPairEncIn encUnary
  have hk := snd cutPairEncIn encUnary
  have hNK := cutPair_N_poly.comp hp
  have hdK := cutPair_d_poly.comp hp
  have hβK := cutPair_idx_poly.comp hp
  have ha := unary_div' hk hNK
  have hb := unary_mod' hk hNK
  have hβd := unary_mul' hβK hdK
  have hβdβ := unary_add' hβd hβK
  have mkInS : ∀ u : ((ℕ × ℕ) × ℚ) × ℕ → ℕ,
      ComputableInPolyTime u encK encUnary →
      ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℚ) × ℕ =>
          u q = 0 || u q = q.1.1.2 || u q = q.1.1.2 * q.1.1.1 ||
            u q = q.1.1.2 * q.1.1.1 + q.1.1.2)
        encK encBool := fun u hu =>
    let e0 := (unary_beq hu (const 0)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    let e1 := (unary_beq hu hβK).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    let e2 := (unary_beq hu hβd).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    let e3 := (unary_beq hu hβdβ).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    bool_or' (bool_or' (bool_or' e0 e1) e2) e3
  have hcond := bool_and' (mkInS _ ha) (mkInS _ hb)
  have heq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ =>
        decide (q.2 / (q.1.1.1 * q.1.1.1) = q.2 % (q.1.1.1 * q.1.1.1))) encK encBool :=
    (unary_beq ha hb).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hlt := unary_lt' ha hb
  have hv1 := rat_mul' (cutPair_s_poly.comp hp) (const (1 / 4 : ℚ))
  have hv2 := rat_mul' (cutPair_s_poly.comp hp) (const (1 / 2 : ℚ))
  exact (hcond.ite' (heq.ite' hv1 (hlt.ite' hv2 (const 0))) (const 0)).of_enc_eq fun _ =>
    congrArg encRat (by simp)

private theorem normCutVec_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ => normCutVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encRat) (encList encRat) := by
  refine (mapWithInput (range.comp cutPair_D_poly) ?_).of_enc_eq fun _ => rfl
  let encK := encPair cutPairEncIn encUnary
  have hp := fst cutPairEncIn encUnary
  have hk := snd cutPairEncIn encUnary
  have hNK := cutPair_N_poly.comp hp
  have hdK := cutPair_d_poly.comp hp
  have ha := unary_div' hk hNK
  have hb := unary_mod' hk hNK
  have heq1 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ =>
        decide (q.2 / (q.1.1.1 * q.1.1.1) = q.2 % (q.1.1.1 * q.1.1.1))) encK encBool :=
    (unary_beq ha hb).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have heq2 : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℚ) × ℕ => decide ((q.2 / (q.1.1.1 * q.1.1.1)) % q.1.1.1 = q.1.1.2))
      encK encBool :=
    (unary_beq (unary_mod' ha hdK) (cutPair_idx_poly.comp hp)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  exact ((bool_and' heq1 heq2).ite' (cutPair_s_poly.comp hp) (const 0)).of_enc_eq fun _ =>
    congrArg encRat (by simp)

attribute [local irreducible]
  diagCutVec superposCutVec normCutVec psdCutVec realifyOfRatList qDot psdSep

private abbrev cutEncIn := encPair encSdpCutParam (encList encRat)

private theorem cutDim_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.dim) cutEncIn encUnary :=
  (by fun_prop : ComputableInPolyTime SdpCutParam.dim encSdpCutParam encUnary).comp (fst _ _)

private theorem cutN_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.dim * q.1.dim) cutEncIn encUnary :=
  unary_mul' cutDim_poly cutDim_poly

private theorem cutD_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ =>
      (q.1.dim * q.1.dim) * (q.1.dim * q.1.dim)) cutEncIn encUnary :=
  unary_mul' cutN_poly cutN_poly

private theorem sdpCutStage6_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutStage6 q.1 q.2)
      cutEncIn (encOption (encList encRat)) := by
  have hp := fst encSdpCutParam (encList encRat)
  have hz := snd encSdpCutParam (encList encRat)
  have hobj : ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.objVec)
      cutEncIn (encList encRat) :=
    (by fun_prop : ComputableInPolyTime SdpCutParam.objVec encSdpCutParam _).comp hp
  have hthresh : ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.thresh)
      cutEncIn encRat :=
    (by fun_prop : ComputableInPolyTime SdpCutParam.thresh encSdpCutParam _).comp hp
  have hPsd : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ => psdSep (realifyOfRatList q.1.dim q.2))
      cutEncIn (encOption (encList encRat)) :=
    psdSep_computableInPolyTime.comp
      (realifyOfRatList_computableInPolyTime.comp (cutDim_poly.prod hz))
  have hObjStage : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        if q.1.thresh < qDot ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim)) q.1.objVec q.2 then
          some ((List.range ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim))).map fun k =>
            q.1.objVec.getD k 0)
        else none)
      cutEncIn (encOption (encList encRat)) := by
    have hlt := rat_lt' hthresh (computableInPolyTime_qDot cutD_poly hobj hz)
    have hpad : ComputableInPolyTime
        (fun q : SdpCutParam × List ℚ =>
          (List.range ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim))).map fun k =>
            q.1.objVec.getD k 0)
        cutEncIn (encList encRat) := by
      refine mapWithInput (range.comp cutD_poly) ?_
      exact listGetDWithInput (hobj.comp (fst _ _)) (snd _ _) 0
    exact (hlt.ite' ((optionSome (encList encRat)).comp hpad) (const none)).of_enc_eq fun _ =>
      congrArg (encOption (encList encRat)) (by simp)
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (u : List ℚ) => some (psdCutVec q.1.dim u))
    hPsd hObjStage
    ((optionSome (encList encRat)).comp
      (psdCutVec_computableInPolyTime.comp ((cutDim_poly.comp (fst _ _)).prod (snd _ _))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutStage6]
    cases psdSep (realifyOfRatList q.1.dim q.2) <;> rfl)

attribute [local irreducible] sdpCutStage6

private theorem sdpCutStage5_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutStage5 q.1 q.2)
      cutEncIn (encOption (encList encRat)) := by
  have hz := snd encSdpCutParam (encList encRat)
  have hqIdx := fst cutEncIn encUnary
  have hiIdx := snd cutEncIn encUnary
  have hNorm1Dot : ComputableInPolyTime
      (fun r : (SdpCutParam × List ℚ) × ℕ =>
        qDot ((r.1.1.dim * r.1.1.dim) * (r.1.1.dim * r.1.1.dim))
          (normCutVec r.1.1.dim r.2 1) r.1.2)
      (encPair cutEncIn encUnary) encRat :=
    computableInPolyTime_qDot (cutD_poly.comp hqIdx)
      (normCutVec_poly.comp (((cutDim_poly.comp hqIdx).prod hiIdx).prod (const 1)))
      (hz.comp hqIdx)
  have hFindNU : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        (List.range q.1.dim).find? fun γ =>
          decide (1 < qDot ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim))
            (normCutVec q.1.dim γ 1) q.2))
      cutEncIn (encOption encUnary) :=
    findWithInput (range.comp cutDim_poly) (rat_lt' (const 1) hNorm1Dot)
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (γ : ℕ) => some (normCutVec q.1.dim γ 1))
    hFindNU sdpCutStage6_poly
    ((optionSome (encList encRat)).comp
      (normCutVec_poly.comp (((cutDim_poly.comp (fst _ _)).prod (snd _ _)).prod (const 1))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutStage5]
    cases List.find? _ (List.range q.1.dim) <;> rfl)

attribute [local irreducible] sdpCutStage5

private theorem sdpCutStage4_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutStage4 q.1 q.2)
      cutEncIn (encOption (encList encRat)) := by
  have hz := snd encSdpCutParam (encList encRat)
  have hqIdx := fst cutEncIn encUnary
  have hiIdx := snd cutEncIn encUnary
  have hSup1Dot : ComputableInPolyTime
      (fun r : (SdpCutParam × List ℚ) × ℕ =>
        qDot ((r.1.1.dim * r.1.1.dim) * (r.1.1.dim * r.1.1.dim))
          (superposCutVec r.1.1.dim r.2 1) r.1.2)
      (encPair cutEncIn encUnary) encRat :=
    computableInPolyTime_qDot (cutD_poly.comp hqIdx)
      (superposCutVec_poly.comp (((cutDim_poly.comp hqIdx).prod hiIdx).prod (const 1)))
      (hz.comp hqIdx)
  have hFindSU : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        (List.range q.1.dim).find? fun β =>
          decide (0 < β ∧ 1 < qDot ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim))
            (superposCutVec q.1.dim β 1) q.2))
      cutEncIn (encOption encUnary) := by
    refine findWithInput (range.comp cutDim_poly) ?_
    exact (bool_and' (unary_lt' (const 0) hiIdx) (rat_lt' (const 1) hSup1Dot)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (β : ℕ) => some (superposCutVec q.1.dim β 1))
    hFindSU sdpCutStage5_poly
    ((optionSome (encList encRat)).comp
      (superposCutVec_poly.comp (((cutDim_poly.comp (fst _ _)).prod (snd _ _)).prod (const 1))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutStage4]
    cases List.find? _ (List.range q.1.dim) <;> rfl)

attribute [local irreducible] sdpCutStage4

private theorem sdpCutStage3_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutStage3 q.1 q.2)
      cutEncIn (encOption (encList encRat)) := by
  have hz := snd encSdpCutParam (encList encRat)
  have hfSup : ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.fSup)
      cutEncIn (encList encRat) :=
    (by fun_prop : ComputableInPolyTime SdpCutParam.fSup encSdpCutParam _).comp (fst _ _)
  have hqIdx := fst cutEncIn encUnary
  have hiIdx := snd cutEncIn encUnary
  have hSup1Dot : ComputableInPolyTime
      (fun r : (SdpCutParam × List ℚ) × ℕ =>
        qDot ((r.1.1.dim * r.1.1.dim) * (r.1.1.dim * r.1.1.dim))
          (superposCutVec r.1.1.dim r.2 1) r.1.2)
      (encPair cutEncIn encUnary) encRat :=
    computableInPolyTime_qDot (cutD_poly.comp hqIdx)
      (superposCutVec_poly.comp (((cutDim_poly.comp hqIdx).prod hiIdx).prod (const 1)))
      (hz.comp hqIdx)
  have hFindSL : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        (List.range q.1.dim).find? fun β =>
          decide (0 < β ∧ qDot ((q.1.dim * q.1.dim) * (q.1.dim * q.1.dim))
            (superposCutVec q.1.dim β 1) q.2 < q.1.fSup.getD β 0))
      cutEncIn (encOption encUnary) := by
    refine findWithInput (range.comp cutDim_poly) ?_
    have hpos := unary_lt' (const 0) hiIdx
    have hlt := rat_lt' hSup1Dot (listGetDWithInput (hfSup.comp hqIdx) hiIdx 0)
    exact (bool_and' hpos hlt).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (β : ℕ) => some (superposCutVec q.1.dim β (-1)))
    hFindSL sdpCutStage4_poly
    ((optionSome (encList encRat)).comp
      (superposCutVec_poly.comp (((cutDim_poly.comp (fst _ _)).prod (snd _ _)).prod (const (-1)))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutStage3]
    cases List.find? _ (List.range q.1.dim) <;> rfl)

attribute [local irreducible] sdpCutStage3

private theorem sdpCutStage2_poly :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutStage2 q.1 q.2)
      cutEncIn (encOption (encList encRat)) := by
  have hz := snd encSdpCutParam (encList encRat)
  have hqIdx := fst cutEncIn encUnary
  have hiIdx := snd cutEncIn encUnary
  have hFindDU : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        (List.range q.1.dim).find? fun α =>
          decide (1 < q.2.getD ((α * q.1.dim + α) * (q.1.dim * q.1.dim) +
            (α * q.1.dim + α)) 0))
      cutEncIn (encOption encUnary) := by
    refine findWithInput (range.comp cutDim_poly) ?_
    have ha0 := unary_add' (unary_mul' hiIdx (cutDim_poly.comp hqIdx)) hiIdx
    have hidx := unary_add' (unary_mul' ha0 (cutN_poly.comp hqIdx)) ha0
    exact rat_lt' (const 1) (listGetDWithInput (hz.comp hqIdx) hidx 0)
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (α : ℕ) => some (diagCutVec q.1.dim α 1))
    hFindDU sdpCutStage3_poly
    ((optionSome (encList encRat)).comp
      (diagCutVec_poly.comp (((cutDim_poly.comp (fst _ _)).prod (snd _ _)).prod (const 1))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutStage2]
    cases List.find? _ (List.range q.1.dim) <;> rfl)

attribute [local irreducible] sdpCutStage2

/-- `sdpCutSep` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem sdpCutSep_computableInPolyTime :
    ComputableInPolyTime (fun q : SdpCutParam × List ℚ => sdpCutSep q.1 q.2)
      (encPair encSdpCutParam (encList encRat)) (encOption (encList encRat)) := by
  have hz := snd encSdpCutParam (encList encRat)
  have hfDiag : ComputableInPolyTime (fun q : SdpCutParam × List ℚ => q.1.fDiag)
      cutEncIn (encList encRat) :=
    (by fun_prop : ComputableInPolyTime SdpCutParam.fDiag encSdpCutParam _).comp (fst _ _)
  have hqIdx := fst cutEncIn encUnary
  have hiIdx := snd cutEncIn encUnary
  have hFindDL : ComputableInPolyTime
      (fun q : SdpCutParam × List ℚ =>
        (List.range q.1.dim).find? fun α =>
          decide (q.2.getD ((α * q.1.dim + α) * (q.1.dim * q.1.dim) +
            (α * q.1.dim + α)) 0 < q.1.fDiag.getD α 0))
      cutEncIn (encOption encUnary) := by
    refine findWithInput (range.comp cutDim_poly) ?_
    have ha0 := unary_add' (unary_mul' hiIdx (cutDim_poly.comp hqIdx)) hiIdx
    have hidx := unary_add' (unary_mul' ha0 (cutN_poly.comp hqIdx)) ha0
    exact rat_lt' (listGetDWithInput (hz.comp hqIdx) hidx 0)
      (listGetDWithInput (hfDiag.comp hqIdx) hiIdx 0)
  have helim := optionElimWithInput
    (body := fun (q : SdpCutParam × List ℚ) (α : ℕ) => some (diagCutVec q.1.dim α (-1)))
    hFindDL sdpCutStage2_poly
    ((optionSome (encList encRat)).comp
      (diagCutVec_poly.comp (((cutDim_poly.comp (fst _ _)).prod (snd _ _)).prod (const (-1)))))
  exact helim.of_enc_eq fun q => congrArg (encOption (encList encRat)) (by
    dsimp only [sdpCutSep]
    cases List.find? _ (List.range q.1.dim) <;> rfl)

end PolyTimeCutSep

private theorem getD_superposCutVec (d β : ℕ) (s : ℚ) {k : ℕ} (hk : k < d * d * (d * d)) :
    (superposCutVec d β s).getD k 0 =
      let N := d * d
      let inS (u : ℕ) : Bool := u = 0 || u = β || u = β * d || u = β * d + β
      let a := k / N
      let b := k % N
      if inS a && inS b then
        if a = b then s * (1 / 4 : ℚ) else if a < b then s * (1 / 2 : ℚ) else 0
      else 0 := by
  simp [superposCutVec, List.getD_eq_getElem?_getD, hk]

private theorem getD_normCutVec (d γ : ℕ) (s : ℚ) {k : ℕ} (hk : k < d * d * (d * d)) :
    (normCutVec d γ s).getD k 0 =
      let N := d * d
      let a := k / N
      let b := k % N
      if a = b && a % d = γ then s else 0 := by
  simp [normCutVec, List.getD_eq_getElem?_getD, hk]

private theorem toVec_padded_objVec {d : ℕ} (v : List ℚ) :
    toVec (sdpRealDim d) ((List.range (sdpRealDim d)).map fun k => v.getD k 0) =
      toVec (sdpRealDim d) v := by
  ext i
  rw [toVec_apply, toVec_apply, getD_map_range_cut _ _ _ i.isLt]

/-- Soundness and completeness of `sdpCutSep` as a generalized separation oracle for
`sdpSublevelSet p hd`. -/
theorem sdpCutSep_spec (p : SdpCutParam) (hd : 0 < p.dim) :
    IsGeneralizedSepOracle (sdpRealDim p.dim) (sdpSublevelSet p hd) (sdpCutSep p) ∧
    ∀ z : List ℚ, sdpCutSep p z = none → toVec (sdpRealDim p.dim) z ∈ sdpSublevelSet p hd := by
  let d := p.dim
  let D := sdpRealDim d
  let Fdiag : Fin d → ℝ := fun α => (p.fDiag.getD α.val 0 : ℝ)
  let Fsup : Fin d → ℝ := fun β => (p.fSup.getD β.val 0 : ℝ)
  have hdiag_val : ∀ (α : Fin d) (z : List ℚ),
      (z.getD ((α.val * d + α.val) * (d * d) + (α.val * d + α.val)) 0 : ℝ) =
        hermInner (hermOfRatList d z) (diagConstraintMatrix α) := by
    intro α z
    have h1 := toVec_diagCutVec_dotProduct α 1 (toVec D z)
    rw [Rat.cast_one, one_mul] at h1
    have h2 : toVec D (diagCutVec d α.val 1) ⬝ᵥ toVec D z =
        (z.getD ((α.val * d + α.val) * (d * d) + (α.val * d + α.val)) 0 : ℝ) := by
      let a₀ : Fin (d * d) := flatPair (α, α)
      let k₀ : Fin D := flatMat a₀ a₀
      have hk₀ : k₀.val = (α.val * d + α.val) * (d * d) + (α.val * d + α.val) := by
        simp [k₀, a₀, flatMat_val, flatPair_val]
      rw [dotProduct, Finset.sum_eq_single k₀]
      · rw [toVec_apply, toVec_apply, getD_diagCutVec _ _ _ k₀.isLt]
        simp only [hk₀, ↓reduceIte, Rat.cast_one, one_mul]
      · intro k _ hk
        rw [toVec_apply, getD_diagCutVec _ _ _ k.isLt]
        have hne : k.val ≠ (α.val * d + α.val) * (d * d) + (α.val * d + α.val) := fun h =>
          hk (Fin.ext (h.trans hk₀.symm))
        simp only [hne, ↓reduceIte, Rat.cast_zero, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
    rw [hermOfRatList_eq]
    exact h2.symm.trans h1
  have hsup_val : ∀ (β : Fin d) (z : List ℚ),
      (qDot D (superposCutVec d β.val 1) z : ℝ) =
        hermInner (hermOfRatList d z) (superposConstraintMatrix hd β) := by
    intro β z
    rw [toVec_qDot, toVec_superposCutVec_dotProduct hd β 1 (toVec D z), Rat.cast_one, one_mul,
      hermOfRatList_eq]
  have hnorm_val : ∀ (γ : Fin d) (z : List ℚ),
      (qDot D (normCutVec d γ.val 1) z : ℝ) =
        hermInner (hermOfRatList d z) (normConstraintMatrix γ) := by
    intro γ z
    rw [toVec_qDot, toVec_normCutVec_dotProduct γ 1 (toVec D z), Rat.cast_one, one_mul,
      hermOfRatList_eq]
  refine ⟨isGeneralizedSepOracle_iff.mpr fun z a ha => ?_, fun z hnone => ?_⟩
  · dsimp only [sdpCutSep, sdpCutStage2, sdpCutStage3, sdpCutStage4, sdpCutStage5,
      sdpCutStage6] at ha
    cases hf1 : (List.range p.dim).find? (fun α =>
        decide (z.getD ((α * p.dim + α) * (p.dim * p.dim) + (α * p.dim + α)) 0 <
          p.fDiag.getD α 0)) with
    | some α =>
        rw [hf1] at ha
        obtain rfl := Option.some.inj ha
        have hmem := List.mem_of_find?_eq_some hf1
        have hpred := List.find?_some hf1
        rw [List.mem_range] at hmem
        simp only [decide_eq_true_eq] at hpred
        let αFin : Fin p.dim := ⟨α, hmem⟩
        have hne : toVec (sdpRealDim p.dim) (diagCutVec p.dim α (-1)) ≠ 0 := by
          intro h0
          let k₀ : Fin (sdpRealDim p.dim) :=
            flatMat (flatPair (αFin, αFin)) (flatPair (αFin, αFin))
          have hk0 := congrFun h0 k₀
          rw [Pi.zero_apply, toVec_apply, getD_diagCutVec _ _ _ k₀.isLt] at hk0
          simp [k₀, flatMat_val, flatPair_val, αFin] at hk0
        refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
        rw [toVec_diagCutVec_dotProduct αFin (-1) x,
          toVec_diagCutVec_dotProduct αFin (-1) (toVec (sdpRealDim p.dim) z)]
        have hdv := hdiag_val αFin z
        dsimp only [d, D] at hdv
        rw [← hermOfRatList_eq p.dim z, ← hdv]
        have hfx := hx.1.diag_lower αFin
        have hz_lt : (z.getD ((α * p.dim + α) * (p.dim * p.dim) +
            (α * p.dim + α)) 0 : ℝ) < (p.fDiag.getD αFin.val 0 : ℝ) := by
          exact_mod_cast hpred
        push_cast
        linarith
    | none =>
        rw [hf1] at ha
        cases hf2 : (List.range p.dim).find? (fun α =>
            decide (1 < z.getD ((α * p.dim + α) * (p.dim * p.dim) +
              (α * p.dim + α)) 0)) with
        | some α =>
            rw [hf2] at ha
            obtain rfl := Option.some.inj ha
            have hmem := List.mem_of_find?_eq_some hf2
            have hpred := List.find?_some hf2
            rw [List.mem_range] at hmem
            simp only [decide_eq_true_eq] at hpred
            let αFin : Fin p.dim := ⟨α, hmem⟩
            have hne : toVec (sdpRealDim p.dim) (diagCutVec p.dim α 1) ≠ 0 := by
              intro h0
              let k₀ : Fin (sdpRealDim p.dim) :=
                flatMat (flatPair (αFin, αFin)) (flatPair (αFin, αFin))
              have hk0 := congrFun h0 k₀
              rw [Pi.zero_apply, toVec_apply, getD_diagCutVec _ _ _ k₀.isLt] at hk0
              simp [k₀, flatMat_val, flatPair_val, αFin] at hk0
            refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
            rw [toVec_diagCutVec_dotProduct αFin 1 x,
              toVec_diagCutVec_dotProduct αFin 1 (toVec (sdpRealDim p.dim) z)]
            have hdv := hdiag_val αFin z
            dsimp only [d, D] at hdv
            rw [← hermOfRatList_eq p.dim z, ← hdv]
            have hfx := hx.1.diag_upper αFin
            have hz_gt : (1 : ℝ) < (z.getD ((α * p.dim + α) * (p.dim * p.dim) +
                (α * p.dim + α)) 0 : ℝ) := by
              exact_mod_cast hpred
            push_cast
            linarith
        | none =>
            rw [hf2] at ha
            cases hf3 : (List.range p.dim).find? (fun β =>
                decide (0 < β ∧ qDot (sdpRealDim p.dim) (superposCutVec p.dim β 1) z <
                  p.fSup.getD β 0)) with
            | some β =>
                rw [hf3] at ha
                obtain rfl := Option.some.inj ha
                have hmem := List.mem_of_find?_eq_some hf3
                have hpred := List.find?_some hf3
                rw [List.mem_range] at hmem
                simp only [decide_eq_true_eq] at hpred
                let βFin : Fin p.dim := ⟨β, hmem⟩
                have hne : toVec (sdpRealDim p.dim) (superposCutVec p.dim β (-1)) ≠ 0 := by
                  intro h0
                  let k₀ : Fin (sdpRealDim p.dim) :=
                    flatMat ⟨0, Nat.mul_pos hd hd⟩ ⟨0, Nat.mul_pos hd hd⟩
                  have hk0 := congrFun h0 k₀
                  rw [Pi.zero_apply, toVec_apply, getD_superposCutVec _ _ _ k₀.isLt] at hk0
                  simp [k₀, flatMat_val] at hk0
                refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
                rw [toVec_superposCutVec_dotProduct hd βFin (-1) x,
                  toVec_superposCutVec_dotProduct hd βFin (-1) (toVec (sdpRealDim p.dim) z)]
                have hfx := hx.1.sup_lower βFin hpred.1.ne'
                have hz_lt : hermInner (hermOfVec p.dim (toVec (sdpRealDim p.dim) z))
                    (superposConstraintMatrix hd βFin) < (p.fSup.getD βFin.val 0 : ℝ) := by
                  have hsv := hsup_val βFin z
                  dsimp only [d, D] at hsv
                  rw [← hermOfRatList_eq p.dim z, ← hsv]
                  exact_mod_cast hpred.2
                push_cast
                linarith
            | none =>
                rw [hf3] at ha
                cases hf4 : (List.range p.dim).find? (fun β =>
                    decide (0 < β ∧ 1 < qDot (sdpRealDim p.dim)
                      (superposCutVec p.dim β 1) z)) with
                | some β =>
                    rw [hf4] at ha
                    obtain rfl := Option.some.inj ha
                    have hmem := List.mem_of_find?_eq_some hf4
                    have hpred := List.find?_some hf4
                    rw [List.mem_range] at hmem
                    simp only [decide_eq_true_eq] at hpred
                    let βFin : Fin p.dim := ⟨β, hmem⟩
                    have hne : toVec (sdpRealDim p.dim) (superposCutVec p.dim β 1) ≠ 0 := by
                      intro h0
                      let k₀ : Fin (sdpRealDim p.dim) :=
                        flatMat ⟨0, Nat.mul_pos hd hd⟩ ⟨0, Nat.mul_pos hd hd⟩
                      have hk0 := congrFun h0 k₀
                      rw [Pi.zero_apply, toVec_apply, getD_superposCutVec _ _ _ k₀.isLt] at hk0
                      simp [k₀, flatMat_val] at hk0
                    refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
                    rw [toVec_superposCutVec_dotProduct hd βFin 1 x,
                      toVec_superposCutVec_dotProduct hd βFin 1 (toVec (sdpRealDim p.dim) z)]
                    have hfx := hx.1.sup_upper βFin hpred.1.ne'
                    have hz_gt : (1 : ℝ) < hermInner (hermOfVec p.dim (toVec (sdpRealDim p.dim) z))
                        (superposConstraintMatrix hd βFin) := by
                      have hsv := hsup_val βFin z
                      dsimp only [d, D] at hsv
                      rw [← hermOfRatList_eq p.dim z, ← hsv]
                      exact_mod_cast hpred.2
                    push_cast
                    linarith
                | none =>
                    rw [hf4] at ha
                    cases hf5 : (List.range p.dim).find? (fun γ =>
                        decide (1 < qDot (sdpRealDim p.dim) (normCutVec p.dim γ 1) z)) with
                    | some γ =>
                        rw [hf5] at ha
                        obtain rfl := Option.some.inj ha
                        have hmem := List.mem_of_find?_eq_some hf5
                        have hpred := List.find?_some hf5
                        rw [List.mem_range] at hmem
                        simp only [decide_eq_true_eq] at hpred
                        let γFin : Fin p.dim := ⟨γ, hmem⟩
                        have hne : toVec (sdpRealDim p.dim) (normCutVec p.dim γ 1) ≠ 0 := by
                          intro h0
                          let k₀ : Fin (sdpRealDim p.dim) := flatMat ⟨γ, Nat.lt_of_lt_of_le hmem
                            (Nat.le_mul_of_pos_right p.dim hd)⟩ ⟨γ, Nat.lt_of_lt_of_le hmem
                            (Nat.le_mul_of_pos_right p.dim hd)⟩
                          have hk0 := congrFun h0 k₀
                          rw [Pi.zero_apply, toVec_apply, getD_normCutVec _ _ _ k₀.isLt] at hk0
                          have hltN : γ < p.dim * p.dim :=
                            Nat.lt_of_lt_of_le hmem (Nat.le_mul_of_pos_right p.dim hd)
                          have hdiv : (γ * (p.dim * p.dim) + γ) / (p.dim * p.dim) = γ := by
                            rw [Nat.mul_comm, Nat.mul_add_div (Nat.mul_pos hd hd),
                              Nat.div_eq_of_lt hltN, add_zero]
                          have hmodN : (γ * (p.dim * p.dim) + γ) % (p.dim * p.dim) = γ := by
                            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltN]
                          have hmod : γ % p.dim = γ := Nat.mod_eq_of_lt hmem
                          simp [k₀, flatMat_val, hdiv, hmodN, hmod] at hk0
                        refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
                        rw [toVec_normCutVec_dotProduct γFin 1 x,
                          toVec_normCutVec_dotProduct γFin 1 (toVec (sdpRealDim p.dim) z)]
                        have hfx := hx.1.norm_upper γFin
                        have hz_gt : (1 : ℝ) < hermInner
                            (hermOfVec p.dim (toVec (sdpRealDim p.dim) z))
                            (normConstraintMatrix γFin) := by
                          have hnv := hnorm_val γFin z
                          dsimp only [d, D] at hnv
                          rw [← hermOfRatList_eq p.dim z, ← hnv]
                          exact_mod_cast hpred
                        push_cast
                        linarith
                    | none =>
                        rw [hf5] at ha
                        cases hf6 : psdSep (realifyOfRatList p.dim z) with
                        | some u =>
                            rw [hf6] at ha
                            obtain rfl := Option.some.inj ha
                            have hpos := (psdSep_realifyOfRatList_spec p.dim z).2 u hf6
                            have hne : toVec (sdpRealDim p.dim) (psdCutVec p.dim u) ≠ 0 := by
                              intro h0
                              rw [h0, zero_dotProduct] at hpos
                              exact lt_irrefl 0 hpos
                            refine ⟨fun h => absurd h hne, fun _ x hx => ?_⟩
                            have hnonpos :=
                              toVec_psdCutVec_nonpos_of_posSemidef p.dim u hx.1.posSemidef
                            linarith
                        | none =>
                            rw [hf6] at ha
                            dsimp only at ha
                            by_cases hobj : p.thresh < qDot (sdpRealDim p.dim) p.objVec z
                            · simp only [hobj, ↓reduceIte] at ha
                              obtain rfl := Option.some.inj ha
                              have hlt : (p.thresh : ℝ) <
                                  toVec (sdpRealDim p.dim) p.objVec ⬝ᵥ
                                    toVec (sdpRealDim p.dim) z := by
                                rw [← toVec_qDot]
                                exact_mod_cast hobj
                              refine ⟨fun h0 => ?_, fun _ x hx => ?_⟩
                              · rw [toVec_padded_objVec] at h0
                                rw [Set.eq_empty_iff_forall_notMem]
                                intro x hx
                                have hle := hx.2
                                rw [h0, zero_dotProduct] at hle
                                rw [h0, zero_dotProduct] at hlt
                                linarith
                              · rw [toVec_padded_objVec]
                                exact lt_of_le_of_lt hx.2 hlt
                            · simp only [hobj, ↓reduceIte] at ha
                              exact absurd ha (by simp)
  · dsimp only [sdpCutSep, sdpCutStage2, sdpCutStage3, sdpCutStage4, sdpCutStage5,
      sdpCutStage6] at hnone
    cases hf1 : (List.range p.dim).find? (fun α =>
        decide (z.getD ((α * p.dim + α) * (p.dim * p.dim) + (α * p.dim + α)) 0 <
          p.fDiag.getD α 0)) with
    | some _ => rw [hf1] at hnone; exact absurd hnone (by simp)
    | none =>
        rw [hf1] at hnone
        cases hf2 : (List.range p.dim).find? (fun α =>
            decide (1 < z.getD ((α * p.dim + α) * (p.dim * p.dim) +
              (α * p.dim + α)) 0)) with
        | some _ => rw [hf2] at hnone; exact absurd hnone (by simp)
        | none =>
            rw [hf2] at hnone
            cases hf3 : (List.range p.dim).find? (fun β =>
                decide (0 < β ∧ qDot (sdpRealDim p.dim) (superposCutVec p.dim β 1) z <
                  p.fSup.getD β 0)) with
            | some _ => rw [hf3] at hnone; exact absurd hnone (by simp)
            | none =>
                rw [hf3] at hnone
                cases hf4 : (List.range p.dim).find? (fun β =>
                    decide (0 < β ∧ 1 < qDot (sdpRealDim p.dim)
                      (superposCutVec p.dim β 1) z)) with
                | some _ => rw [hf4] at hnone; exact absurd hnone (by simp)
                | none =>
                    rw [hf4] at hnone
                    cases hf5 : (List.range p.dim).find? (fun γ =>
                        decide (1 < qDot (sdpRealDim p.dim) (normCutVec p.dim γ 1) z)) with
                    | some _ => rw [hf5] at hnone; exact absurd hnone (by simp)
                    | none =>
                        rw [hf5] at hnone
                        cases hf6 : psdSep (realifyOfRatList p.dim z) with
                        | some _ => rw [hf6] at hnone; exact absurd hnone (by simp)
                        | none =>
                            rw [hf6] at hnone
                            dsimp only at hnone
                            by_cases hobj : p.thresh < qDot (sdpRealDim p.dim) p.objVec z
                            · simp only [hobj, ↓reduceIte] at hnone
                              exact absurd hnone (by simp)
                            · have hpsd := (psdSep_realifyOfRatList_spec p.dim z).1.mp hf6
                              rw [hermOfRatList_eq p.dim z] at hpsd
                              have h1 := List.find?_eq_none.mp hf1
                              have h2 := List.find?_eq_none.mp hf2
                              have h3 := List.find?_eq_none.mp hf3
                              have h4 := List.find?_eq_none.mp hf4
                              have h5 := List.find?_eq_none.mp hf5
                              refine ⟨⟨hpsd, fun α => ?_, fun α => ?_, fun β hβ => ?_,
                                fun β hβ => ?_, fun γ => ?_⟩, ?_⟩
                              · have hm := h1 α.val (List.mem_range.mpr α.isLt)
                                simp only [decide_eq_true_eq, not_lt] at hm
                                have hdv := hdiag_val α z
                                dsimp only [d, D] at hdv
                                rw [← hermOfRatList_eq p.dim z, ← hdv]
                                exact_mod_cast hm
                              · have hm := h2 α.val (List.mem_range.mpr α.isLt)
                                simp only [decide_eq_true_eq, not_lt] at hm
                                have hdv := hdiag_val α z
                                dsimp only [d, D] at hdv
                                rw [← hermOfRatList_eq p.dim z, ← hdv]
                                exact_mod_cast hm
                              · have hm := h3 β.val (List.mem_range.mpr β.isLt)
                                simp only [decide_eq_true_eq, not_and, not_lt] at hm
                                have hsv := hsup_val β z
                                dsimp only [d, D] at hsv
                                rw [← hermOfRatList_eq p.dim z, ← hsv]
                                exact_mod_cast hm (Nat.pos_of_ne_zero hβ)
                              · have hm := h4 β.val (List.mem_range.mpr β.isLt)
                                simp only [decide_eq_true_eq, not_and, not_lt] at hm
                                have hsv := hsup_val β z
                                dsimp only [d, D] at hsv
                                rw [← hermOfRatList_eq p.dim z, ← hsv]
                                exact_mod_cast hm (Nat.pos_of_ne_zero hβ)
                              · have hm := h5 γ.val (List.mem_range.mpr γ.isLt)
                                simp only [decide_eq_true_eq, not_lt] at hm
                                have hnv := hnorm_val γ z
                                dsimp only [d, D] at hnv
                                rw [← hermOfRatList_eq p.dim z, ← hnv]
                                exact_mod_cast hm
                              · rw [← toVec_qDot]
                                exact_mod_cast (not_lt.mp hobj)

/-! ### 3. Outer ball containment, convexity, Slater ball, and cutoff ball -/

/-- Every Eq. (11) primal-feasible point `x ∈ ℝ^{d⁴}` lies inside the origin-centered Euclidean
ball of radius `d² + 1`. -/
theorem sdpFeasibleSet_subset_ball {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    {x : Fin (sdpRealDim d) → ℝ} (hx : IsSdpFeasible hd Fdiag Fsup (hermOfVec d x)) :
    (x - toVec (sdpRealDim d) []) ⬝ᵥ (x - toVec (sdpRealDim d) []) ≤
      ((((d * d + 1 : ℕ) : ℚ) : ℝ)) ^ 2 := by
  rw [toVec_nil, sub_zero]
  have hvec : vecOfHerm d (hermOfVec d x) = x := vecOfHerm_hermOfVec d x
  have hbd : ∀ p q, ‖hermOfVec d x p q‖ ≤ 1 := fun p q =>
    norm_entry_le_one_of_isSdpFeasible hx p q
  have hle := dotProduct_vecOfHerm_le_one hbd (hermOfVec_isHermitian d x)
  rw [hvec] at hle
  have hsq : ((sdpRealDim d : ℕ) : ℝ) ≤ ((((d * d + 1 : ℕ) : ℚ) : ℝ)) ^ 2 := by
    have hnat : sdpRealDim d ≤ (d * d + 1) ^ 2 := by
      rw [sdpRealDim_eq]
      nlinarith
    exact_mod_cast hnat
  exact hle.trans hsq

/-- Convexity of Eq. (11) primal feasibility in real coordinate space `ℝ^{d⁴}`. -/
theorem isSdpFeasible_convex {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ}
    {x y : Fin (sdpRealDim d) → ℝ}
    (hx : IsSdpFeasible hd Fdiag Fsup (hermOfVec d x))
    (hy : IsSdpFeasible hd Fdiag Fsup (hermOfVec d y))
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    IsSdpFeasible hd Fdiag Fsup (hermOfVec d ((1 - θ) • x + θ • y)) := by
  have hF : hermOfVec d ((1 - θ) • x + θ • y) =
      ((1 - θ : ℝ) : ℂ) • hermOfVec d x + ((θ : ℝ) : ℂ) • hermOfVec d y := by
    rw [hermOfVec_add, hermOfVec_smul, hermOfVec_smul]
  have hlin : ∀ (G : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      hermInner (hermOfVec d ((1 - θ) • x + θ • y)) G =
        (1 - θ) * hermInner (hermOfVec d x) G + θ * hermInner (hermOfVec d y) G := by
    intro G
    rw [hF, hermInner_add_left, hermInner_smul_real_left, hermInner_smul_real_left]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]
    have hHerm : (((1 - θ : ℝ) : ℂ) • hermOfVec d x +
        ((θ : ℝ) : ℂ) • hermOfVec d y).IsHermitian := by
      ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.star_def]
      have hxH := congrFun (congrFun (hermOfVec_isHermitian d x).eq p) q
      have hyH := congrFun (congrFun (hermOfVec_isHermitian d y).eq p) q
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hxH hyH
      rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, hxH, hyH]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun v => ?_⟩
    have hx_nn := hx.posSemidef.dotProduct_mulVec_nonneg v
    have hy_nn := hy.posSemidef.dotProduct_mulVec_nonneg v
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have hmul_nonneg : ∀ (r : ℝ) (z : ℂ), 0 ≤ r → 0 ≤ z → 0 ≤ ((r : ℂ) * z) := by
      intro r z hr hz
      have : (0 : ℂ) ≤ (r : ℂ) := by exact_mod_cast hr
      exact mul_nonneg this hz
    exact add_nonneg (hmul_nonneg _ _ h1θ hx_nn) (hmul_nonneg _ _ h0 hy_nn)
  · intro α
    rw [hlin]
    nlinarith [hx.diag_lower α, hy.diag_lower α]
  · intro α
    rw [hlin]
    nlinarith [hx.diag_upper α, hy.diag_upper α]
  · intro β hβ
    rw [hlin]
    nlinarith [hx.sup_lower β hβ, hy.sup_lower β hβ]
  · intro β hβ
    rw [hlin]
    nlinarith [hx.sup_upper β hβ, hy.sup_upper β hβ]
  · intro γ
    rw [hlin]
    nlinarith [hx.norm_upper γ, hy.norm_upper γ]

private theorem slaterMatrix_isHermitian {d : ℕ} (M₀ ε : ℝ) :
    (slaterMatrix (d := d) M₀ ε).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, slaterMatrix_apply]
  by_cases hpq : p = q
  · subst hpq; split_ifs <;> simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte, and_comm]
    split_ifs <;> simp

private theorem norm_entry_le_sqrt_two_mul {d : ℕ} (Δ : Fin (sdpRealDim d) → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hΔ : Δ ⬝ᵥ Δ ≤ r ^ 2) (p q : Fin d × Fin d) :
    ‖hermOfVec d Δ p q‖ ≤ Real.sqrt 2 * r := by
  have hsum := norm_hermOfVec_sq_le d Δ
  have hsingle : ‖hermOfVec d Δ p q‖ ^ 2 ≤
      ∑ p' : Fin d × Fin d, ∑ q' : Fin d × Fin d, ‖hermOfVec d Δ p' q'‖ ^ 2 := by
    have h1 : ‖hermOfVec d Δ p q‖ ^ 2 ≤ ∑ q' : Fin d × Fin d, ‖hermOfVec d Δ p q'‖ ^ 2 :=
      Finset.single_le_sum (fun q' _ => sq_nonneg ‖hermOfVec d Δ p q'‖) (Finset.mem_univ q)
    have h2 : (∑ q' : Fin d × Fin d, ‖hermOfVec d Δ p q'‖ ^ 2) ≤
        ∑ p' : Fin d × Fin d, ∑ q' : Fin d × Fin d, ‖hermOfVec d Δ p' q'‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun p' : Fin d × Fin d => ∑ q' : Fin d × Fin d, ‖hermOfVec d Δ p' q'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    exact h1.trans h2
  have hsq : ‖hermOfVec d Δ p q‖ ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact (hsingle.trans hsum).trans (by nlinarith)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hr)

/-- Explicit inner Euclidean ball contained in the Eq. (11) primal feasible set whenever all
lower bounds are uniformly bounded above by `M_max < 1`. -/
theorem slaterBall_subset {d : ℕ} (hd : 0 < d) {Fdiag Fsup : Fin d → ℝ} {Mmax : ℝ}
    (hM0 : 0 ≤ Mmax) (hM1 : Mmax < 1)
    (hdiag : ∀ α : Fin d, Fdiag α ≤ Mmax)
    (hsup : ∀ β : Fin d, β.val ≠ 0 → Fsup β ≤ Mmax) :
    let M₀ := (1 + Mmax) / 2
    let ε := min (M₀ / 2) ((1 - M₀) / (2 * (d : ℝ)))
    let r₀ := min (ε / 2) ((1 - M₀) / (16 * (d : ℝ)))
    let x₀ := vecOfHerm d (slaterMatrix M₀ ε)
    0 < r₀ ∧
    ∀ x : Fin (sdpRealDim d) → ℝ,
      (x - x₀) ⬝ᵥ (x - x₀) ≤ r₀ ^ 2 →
        IsSdpFeasible hd Fdiag Fsup (hermOfVec d x) := by
  intro M₀ ε r₀ x₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM₀_gt : Mmax < M₀ := by dsimp [M₀]; linarith
  have hM₀_lt : M₀ < 1 := by dsimp [M₀]; linarith
  have hM₀_pos : 0 < M₀ := lt_of_le_of_lt hM0 hM₀_gt
  have h1M₀_pos : 0 < 1 - M₀ := sub_pos.mpr hM₀_lt
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hε_le_M₀ : ε ≤ M₀ / 2 := min_le_left _ _
  have hε_le_d : ε ≤ (1 - M₀) / (2 * (d : ℝ)) := min_le_right _ _
  have hr₀_le_ε : r₀ ≤ ε / 2 := min_le_left _ _
  have hr₀_le_d : r₀ ≤ (1 - M₀) / (16 * (d : ℝ)) := min_le_right _ _
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2r₀ : Real.sqrt 2 * r₀ ≤ 2 * r₀ := mul_le_mul_of_nonneg_right hsq2_le hr₀_pos.le
  refine ⟨hr₀_pos, fun x hx => ?_⟩
  set Δ := x - x₀
  set E := hermOfVec d Δ
  have hx_eq : x = x₀ + Δ := by simp [Δ]
  have hF_eq : hermOfVec d x = slaterMatrix M₀ ε + E := by
    rw [hx_eq, hermOfVec_add, hermOfVec_vecOfHerm d (slaterMatrix_isHermitian M₀ ε)]
  have hnorm_E : ∀ p q, ‖E p q‖ ≤ Real.sqrt 2 * r₀ :=
    norm_entry_le_sqrt_two_mul Δ hr₀_pos.le hx
  have hE_re : ∀ p q, |(E p q).re| ≤ 2 * r₀ := fun p q =>
    (Complex.abs_re_le_norm (E p q)).trans ((hnorm_E p q).trans h2r₀)
  have hr₀_8d : (16 : ℝ) * (d : ℝ) * r₀ ≤ 1 - M₀ := by
    have := mul_le_mul_of_nonneg_left hr₀_le_d (by positivity : (0 : ℝ) ≤ 16 * (d : ℝ))
    have hne : (16 : ℝ) * (d : ℝ) ≠ 0 := by positivity
    rwa [mul_div_cancel₀ _ hne] at this
  have hd_ε : (d : ℝ) * ε ≤ (1 - M₀) / 2 := by
    have := mul_le_mul_of_nonneg_left hε_le_d hd_pos.le
    calc (d : ℝ) * ε ≤ (d : ℝ) * ((1 - M₀) / (2 * (d : ℝ))) := this
      _ = (1 - M₀) / 2 := by field_simp [hd_pos.ne']
  have hE_sup : ∀ β : Fin d, |hermInner E (superposConstraintMatrix hd β)| ≤ 8 * r₀ := by
    intro β
    let S : Finset (Fin d × Fin d) :=
      {(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)}
    rw [hermInner_eq_trace_re, trace_mul_superposConstraintMatrix]
    have hre : ((1 / 4 : ℂ) * ∑ p ∈ S, ∑ q ∈ S, E p q).re =
        (1 / 4 : ℝ) * ∑ p ∈ S, ∑ q ∈ S, (E p q).re := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero]
    rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hcard : S.card ≤ 4 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))
    have hsum : |∑ p ∈ S, ∑ q ∈ S, (E p q).re| ≤ 32 * r₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hinner : ∀ p ∈ S, |∑ q ∈ S, (E p q).re| ≤ 8 * r₀ := fun p _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ q ∈ S, |(E p q).re| ≤ ∑ _q ∈ S, (2 * r₀) :=
              Finset.sum_le_sum fun q _ => hE_re p q
          _ = (S.card : ℝ) * (2 * r₀) := by simp
          _ ≤ 4 * (2 * r₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = 8 * r₀ := by ring
      calc ∑ p ∈ S, |∑ q ∈ S, (E p q).re| ≤ ∑ _p ∈ S, (8 * r₀) := Finset.sum_le_sum hinner
        _ = (S.card : ℝ) * (8 * r₀) := by simp
        _ ≤ 4 * (8 * r₀) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 32 * r₀ := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(slaterMatrix_isHermitian M₀ ε).add (hermOfVec_isHermitian d Δ), fun v => ?_⟩
    have hHermF : (slaterMatrix (d := d) M₀ ε + E).IsHermitian :=
      (slaterMatrix_isHermitian M₀ ε).add (hermOfVec_isHermitian d Δ)
    have hconj : starRingEnd ℂ (star v ⬝ᵥ ((slaterMatrix (d := d) M₀ ε + E) *ᵥ v)) =
        star v ⬝ᵥ ((slaterMatrix (d := d) M₀ ε + E) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        Finset.mul_sum, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      have hqp := congrFun (congrFun hHermF.eq q) p
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hqp
      rw [hqp]
      ring
    have him : (star v ⬝ᵥ ((slaterMatrix (d := d) M₀ ε + E) *ᵥ v)).im = 0 :=
      Complex.conj_eq_iff_im.mp hconj
    rw [← Complex.re_add_im (star v ⬝ᵥ _), him, Complex.ofReal_zero, zero_mul, add_zero]
    have hreal_nonneg : 0 ≤ (star v ⬝ᵥ ((slaterMatrix (d := d) M₀ ε + E) *ᵥ v)).re := by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have hS_ge : ε * (∑ p : Fin d × Fin d, ‖v p‖ ^ 2) ≤
          (star v ⬝ᵥ (slaterMatrix (d := d) M₀ ε *ᵥ v)).re := by
        have hpsdS := (slaterMatrix_sub_smul_one_posSemidef (d := d)
          (by linarith : ε ≤ M₀)).dotProduct_mulVec_nonneg v
        have hre_nn : 0 ≤ (star v ⬝ᵥ ((slaterMatrix (d := d) M₀ ε - (ε : ℂ) • 1) *ᵥ v)).re :=
          (Complex.le_def.mp hpsdS).1
        have hvv : (star v ⬝ᵥ (((ε : ℂ) •
            (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *ᵥ v)).re =
            ε * (∑ p : Fin d × Fin d, ‖v p‖ ^ 2) := by
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
            Complex.re_ofReal_mul]
          congr 1
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hvv] at hre_nn
        linarith
      have hE_abs : |(star v ⬝ᵥ (E *ᵥ v)).re| ≤
          ε * (∑ p : Fin d × Fin d, ‖v p‖ ^ 2) := by
        have hcs1 : ‖star v ⬝ᵥ (E *ᵥ v)‖ ≤
            ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖v p‖ * ‖E p q‖ * ‖v q‖ := by
          rw [dotProduct]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [Pi.star_apply, norm_mul, norm_star, Matrix.mulVec, dotProduct]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          rw [norm_mul, ← mul_assoc]
        have hFrob : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖E p q‖ ^ 2 ≤ ε ^ 2 := by
          have h1 := norm_hermOfVec_sq_le d Δ
          have h2 : 2 * (Δ ⬝ᵥ Δ) ≤ ε ^ 2 := by nlinarith
          exact h1.trans h2
        have hE_norm : ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖v p‖ * ‖E p q‖ * ‖v q‖ ≤
            ε * (∑ p : Fin d × Fin d, ‖v p‖ ^ 2) := by
          have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset ((Fin d × Fin d) × (Fin d × Fin d)))
            (fun pq => ‖E pq.1 pq.2‖) (fun pq => ‖v pq.1‖ * ‖v pq.2‖)
          have hsum_v : (∑ pq : (Fin d × Fin d) × (Fin d × Fin d),
              (‖v pq.1‖ * ‖v pq.2‖) ^ 2) =
              (∑ p : Fin d × Fin d, ‖v p‖ ^ 2) ^ 2 := by
            rw [Fintype.sum_prod_type, sq]
            simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
          have hsum_E : (∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖E pq.1 pq.2‖ ^ 2) ≤ ε ^ 2 := by
            rwa [Fintype.sum_prod_type]
          have hprod_sq : (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
              ‖v p‖ * ‖E p q‖ * ‖v q‖) ^ 2 ≤
              (ε * ∑ p : Fin d × Fin d, ‖v p‖ ^ 2) ^ 2 := by
            have hLHS : (∑ pq : (Fin d × Fin d) × (Fin d × Fin d),
                ‖E pq.1 pq.2‖ * (‖v pq.1‖ * ‖v pq.2‖)) =
                ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, ‖v p‖ * ‖E p q‖ * ‖v q‖ := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [← hLHS, mul_pow]
            refine hcs2.trans ?_
            rw [hsum_v]
            exact mul_le_mul_of_nonneg_right hsum_E (sq_nonneg _)
          exact le_of_sq_le_sq hprod_sq (mul_nonneg hε_pos.le (Finset.sum_nonneg fun _ _ =>
            sq_nonneg _))
        exact (Complex.abs_re_le_norm _).trans (hcs1.trans hE_norm)
      have hE_ge := neg_le_of_abs_le hE_abs
      linarith
    exact_mod_cast hreal_nonneg
  · intro α
    rw [hF_eq, hermInner_add_left, slaterMatrix_hermInner_diag, hermInner_diagConstraintMatrix]
    have h1 := (abs_le.mp (hE_re (α, α) (α, α))).1
    have h2 : Mmax < M₀ := hM₀_gt
    have hM_diff : M₀ - Mmax = 1 - M₀ := by dsimp [M₀]; ring
    have h3 : (16 : ℝ) * r₀ ≤ (16 : ℝ) * (d : ℝ) * r₀ := by nlinarith [hr₀_pos]
    nlinarith [hdiag α]
  · intro α
    rw [hF_eq, hermInner_add_left, slaterMatrix_hermInner_diag, hermInner_diagConstraintMatrix]
    have h1 := (abs_le.mp (hE_re (α, α) (α, α))).2
    have h3 : (16 : ℝ) * r₀ ≤ (16 : ℝ) * (d : ℝ) * r₀ := by nlinarith [hr₀_pos]
    nlinarith
  · intro β hβ
    rw [hF_eq, hermInner_add_left, slaterMatrix_hermInner_superpos hd M₀ ε hβ]
    have hM_diff : M₀ - Mmax = 1 - M₀ := by dsimp [M₀]; ring
    have h3 : (16 : ℝ) * r₀ ≤ (16 : ℝ) * (d : ℝ) * r₀ := by nlinarith [hr₀_pos]
    have h1 := (abs_le.mp (hE_sup β)).1
    nlinarith [hsup β hβ]
  · intro β hβ
    rw [hF_eq, hermInner_add_left, slaterMatrix_hermInner_superpos hd M₀ ε hβ]
    have h3 : (16 : ℝ) * r₀ ≤ (16 : ℝ) * (d : ℝ) * r₀ := by nlinarith [hr₀_pos]
    have h2 := (abs_le.mp (hE_sup β)).2
    nlinarith
  · intro γ
    rw [hF_eq, hermInner_add_left, slaterMatrix_hermInner_norm M₀ ε γ,
      hermInner_normConstraintMatrix]
    have hE_norm : |∑ i : Fin d, (E (i, γ) (i, γ)).re| ≤ 2 * (d : ℝ) * r₀ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin d, |(E (i, γ) (i, γ)).re|
          ≤ ∑ _i : Fin d, (2 * r₀) := Finset.sum_le_sum fun i _ => hE_re (i, γ) (i, γ)
        _ = (d : ℝ) * (2 * r₀) := by simp
        _ = 2 * (d : ℝ) * r₀ := by ring
    have h2 := (abs_le.mp hE_norm).2
    nlinarith

private theorem abs_dotProduct_le_mul_normSq_add_one {D : ℕ} (c w : Fin D → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hw : w ⬝ᵥ w ≤ r ^ 2) :
    |c ⬝ᵥ w| ≤ (c ⬝ᵥ c + 1) * r := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) c w
  have hcc : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hcc_sq : c ⬝ᵥ c ≤ (c ⬝ᵥ c + 1) ^ 2 := by nlinarith
  have hsq : (c ⬝ᵥ w) ^ 2 ≤ ((c ⬝ᵥ c + 1) * r) ^ 2 := by
    rw [mul_pow]
    calc (c ⬝ᵥ w) ^ 2 ≤ (c ⬝ᵥ c) * (w ⬝ᵥ w) := by simpa [dotProduct, sq] using hcs
      _ ≤ (c ⬝ᵥ c + 1) ^ 2 * r ^ 2 := mul_le_mul hcc_sq hw hww (by positivity)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (by positivity) hr))

/-- Whenever there exists an Eq. (11) primal-feasible point `x_opt` with objective
`cᵀ x_opt ≤ thresh - δ` (`δ > 0`) and `F_α, F_β⁺ ≤ M_max < 1`, an explicit convex
combination with the Slater center `x₀` supports an inner Euclidean ball of polynomial radius
`r_t > 0` inside `sdpSublevelSet p hd`. -/
theorem cutBall_subset (p : SdpCutParam) (hd : 0 < p.dim) {Mmax : ℝ}
    (hM0 : 0 ≤ Mmax) (hM1 : Mmax < 1)
    (hdiag : ∀ α : Fin p.dim, (p.fDiag.getD α.val 0 : ℝ) ≤ Mmax)
    (hsup : ∀ β : Fin p.dim, β.val ≠ 0 → (p.fSup.getD β.val 0 : ℝ) ≤ Mmax)
    {x_opt : Fin (sdpRealDim p.dim) → ℝ}
    (hopt_feas : IsSdpFeasible hd (fun α => (p.fDiag.getD α.val 0 : ℝ))
      (fun β => (p.fSup.getD β.val 0 : ℝ)) (hermOfVec p.dim x_opt))
    {δ : ℝ} (hδ : 0 < δ)
    (hopt_val : toVec (sdpRealDim p.dim) p.objVec ⬝ᵥ x_opt ≤ (p.thresh : ℝ) - δ) :
    let d := p.dim
    let D := sdpRealDim d
    let c := toVec D p.objVec
    let M₀ := (1 + Mmax) / 2
    let ε := min (M₀ / 2) ((1 - M₀) / (2 * (d : ℝ)))
    let r₀ := min (ε / 2) ((1 - M₀) / (16 * (d : ℝ)))
    let x₀ := vecOfHerm d (slaterMatrix M₀ ε)
    let Rout : ℝ := (d * d + 1 : ℕ)
    let Cbd : ℝ := c ⬝ᵥ c + 1
    let θ := min (1 / 2 : ℝ) (δ / (4 * Rout * Cbd))
    let r_t := min (θ * r₀) (δ / (4 * Cbd))
    let x_mid := (1 - θ) • x_opt + θ • x₀
    0 < r_t ∧
    (∀ x : Fin D → ℝ, (x - x_mid) ⬝ᵥ (x - x_mid) ≤ r_t ^ 2 → x ∈ sdpSublevelSet p hd) := by
  intro d D c M₀ ε r₀ x₀ Rout Cbd θ r_t x_mid
  obtain ⟨hr₀_pos, hSlater⟩ := slaterBall_subset hd hM0 hM1 hdiag hsup
  have hRout_pos : 0 < Rout := by dsimp [Rout]; positivity
  have hCbd_pos : 0 < Cbd := by
    have : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    dsimp [Cbd]
    linarith
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_le1 : θ ≤ 1 := hθ_le_half.trans (by norm_num)
  have hθ_le_δ : θ ≤ δ / (4 * Rout * Cbd) := min_le_right _ _
  have hr_t_pos : 0 < r_t := lt_min (mul_pos hθ_pos hr₀_pos) (by positivity)
  have hr_t_θ : r_t ≤ θ * r₀ := min_le_left _ _
  have hr_t_δ : r_t ≤ δ / (4 * Cbd) := min_le_right _ _
  have hx₀_ball := sdpFeasibleSet_subset_ball hd
    (hSlater x₀ (by rw [sub_self, zero_dotProduct]; exact sq_nonneg _))
  have hxopt_ball := sdpFeasibleSet_subset_ball hd hopt_feas
  rw [toVec_nil, sub_zero] at hx₀_ball hxopt_ball
  have hdiff_ball : (x₀ - x_opt) ⬝ᵥ (x₀ - x_opt) ≤ (2 * Rout) ^ 2 := by
    have h1 : (x₀ - x_opt) ⬝ᵥ (x₀ - x_opt) ≤ 2 * (x₀ ⬝ᵥ x₀ + x_opt ⬝ᵥ x_opt) := by
      have : ∀ i, (x₀ i - x_opt i) ^ 2 ≤ 2 * (x₀ i ^ 2 + x_opt i ^ 2) := fun i => by
        linarith [sq_nonneg (x₀ i + x_opt i)]
      simp only [dotProduct]
      calc ∑ i : Fin D, (x₀ i - x_opt i) * (x₀ i - x_opt i)
          = ∑ i : Fin D, (x₀ i - x_opt i) ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
        _ ≤ ∑ i : Fin D, 2 * (x₀ i ^ 2 + x_opt i ^ 2) := Finset.sum_le_sum fun i _ => this i
        _ = 2 * (∑ i : Fin D, x₀ i * x₀ i + ∑ i : Fin D, x_opt i * x_opt i) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
    have hRout_eq : ((((d * d + 1 : ℕ) : ℚ) : ℝ)) = Rout := by dsimp [Rout]; norm_cast
    rw [hRout_eq] at hx₀_ball hxopt_ball
    nlinarith
  have hdiff_obj : |c ⬝ᵥ (x₀ - x_opt)| ≤ 2 * Rout * Cbd := by
    simpa [Cbd, mul_comm, mul_assoc, mul_left_comm] using
      abs_dotProduct_le_mul_normSq_add_one c (x₀ - x_opt) (by positivity) hdiff_ball
  have hxmid_obj : c ⬝ᵥ x_mid ≤ (p.thresh : ℝ) - δ / 2 := by
    have hsplit : c ⬝ᵥ x_mid = c ⬝ᵥ x_opt + θ * (c ⬝ᵥ (x₀ - x_opt)) := by
      simp only [x_mid, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      ring
    have hprod : θ * |c ⬝ᵥ (x₀ - x_opt)| ≤ δ / 2 := by
      have h1 : θ * |c ⬝ᵥ (x₀ - x_opt)| ≤ (δ / (4 * Rout * Cbd)) * (2 * Rout * Cbd) :=
        mul_le_mul hθ_le_δ hdiff_obj (abs_nonneg _) (by positivity)
      have h2 : (δ / (4 * Rout * Cbd)) * (2 * Rout * Cbd) = δ / 2 := by
        field_simp [hRout_pos.ne', hCbd_pos.ne']
        ring
      linarith
    have hpos_val : θ * (c ⬝ᵥ (x₀ - x_opt)) ≤ θ * |c ⬝ᵥ (x₀ - x_opt)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hθ_pos.le
    linarith
  refine ⟨hr_t_pos, fun x hx => ⟨?_, ?_⟩⟩
  · let y := x₀ + θ⁻¹ • (x - x_mid)
    have hy_ball : (y - x₀) ⬝ᵥ (y - x₀) ≤ r₀ ^ 2 := by
      have hyx : y - x₀ = θ⁻¹ • (x - x_mid) := by simp [y]
      rw [hyx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hθinv_sq : θ⁻¹ * (θ⁻¹ * ((x - x_mid) ⬝ᵥ (x - x_mid))) ≤ θ⁻¹ * (θ⁻¹ * r_t ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
      have hrt_sq : θ⁻¹ * (θ⁻¹ * r_t ^ 2) ≤ r₀ ^ 2 := by
        have : θ⁻¹ * r_t ≤ r₀ := by
          calc θ⁻¹ * r_t ≤ θ⁻¹ * (θ * r₀) := mul_le_mul_of_nonneg_left hr_t_θ (by positivity)
            _ = r₀ := by field_simp [hθ_pos.ne']
        have h1 : 0 ≤ θ⁻¹ * r_t := by positivity
        nlinarith [mul_self_le_mul_self h1 this]
      exact hθinv_sq.trans hrt_sq
    have hy_feas := hSlater y hy_ball
    have hx_comb : x = (1 - θ) • x_opt + θ • y := by
      simp only [y, x_mid, smul_add]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hθ_pos.ne']
      ring
    rw [hx_comb]
    exact isSdpFeasible_convex hd hopt_feas hy_feas hθ_pos.le hθ_le1
  · have hδ_obj := abs_dotProduct_le_mul_normSq_add_one c (x - x_mid) hr_t_pos.le hx
    have hprod : Cbd * r_t ≤ δ / 4 := by
      calc Cbd * r_t ≤ Cbd * (δ / (4 * Cbd)) := mul_le_mul_of_nonneg_left hr_t_δ hCbd_pos.le
        _ = δ / 4 := by field_simp [hCbd_pos.ne']
    have hdiff_le : c ⬝ᵥ x - c ⬝ᵥ x_mid ≤ |c ⬝ᵥ (x - x_mid)| := by
      rw [dotProduct_sub]
      exact le_abs_self _
    linarith

end Papers.arxiv_2509_06360

