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

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import PaperLib.Optimization.LinearProgramming.RationalEllipsoid
public import Papers.arxiv_2509_06360.SdpRealification

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.LinearProgramming.EllipsoidPolyTime

/-!
# Polynomial-Time Rational PSD Separation Oracle

This module implements and certifies a deterministic multi-tape Turing-machine polynomial-time
positive-semidefinite (PSD) separation oracle for symmetric rational matrices and the Hermitian
realification `realifyOfRatList d z`:

* `realifyOfRatList_computableInPolyTime`, `psdCutVec_computableInPolyTime`: polynomial-time
  realification and separating-hyperplane lifting.
* `psdSep` and `psdSep_computableInPolyTime`: exact polynomial-time (`ComputableInPolyTime`)
  PSD test and negative-curvature direction finder for symmetric rational `RatTable`s via
  iterative Schur-complement elimination (`Cslib.LinearAlgebra.ratSolve`).
* `psdSep_spec` and `psdSep_realifyOfRatList_spec`: soundness and completeness of `psdSep`.
-/

public section

namespace Papers.arxiv_2509_06360

open Matrix Finset
open Cslib.LinearAlgebra
open PaperLib.Optimization.RationalEllipsoid
open Turing.MultiTapeTM ComputableInPolyTime

open scoped ComplexOrder RatTable LinearSystemInput LinearSolveResult

/-! ### 1. Polynomial-time realification and hyperplane lifting -/

section PolyTimeSection

attribute [local irreducible] encRat RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

private theorem ratTable_entry_poly {α : Type} {encIn : α ↪ List Bool}
    {M : α → RatTable} {i j : α → ℕ}
    (hM : ComputableInPolyTime M encIn RatTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => (M x).entry (i x) (j x)) encIn encRat := by
  have hrows : ComputableInPolyTime (fun x => (M x).rows) encIn (encList (encList encRat)) :=
    (by fun_prop : ComputableInPolyTime Cslib.RowTable.rows RatTable.enc _).comp hM
  have h := listGetDWithInput (listGetDWithInput hrows hi []) hj 0
  exact h.of_enc_eq fun _ => rfl

/-- `realifyOfRatList` is computable in polynomial time under `(d, z)`. -/
@[fun_prop]
theorem realifyOfRatList_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => realifyOfRatList p.1 p.2)
      (encPair encUnary (encList encRat)) RatTable.enc := by
  let encIn := encPair encUnary (encList encRat)
  have hd : ComputableInPolyTime (fun p : ℕ × List ℚ => p.1) encIn encUnary := fst _ _
  have hz : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2) encIn (encList encRat) := snd _ _
  have hN : ComputableInPolyTime (fun p : ℕ × List ℚ => p.1 * p.1) encIn encUnary :=
    unary_mul' hd hd
  have h2N : ComputableInPolyTime (fun p : ℕ × List ℚ => 2 * (p.1 * p.1)) encIn encUnary :=
    unary_mul' (const 2) hN
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List ℚ =>
        (List.range (2 * (p.1 * p.1))).map fun i =>
          (List.range (2 * (p.1 * p.1))).map fun j =>
            let N := p.1 * p.1
            let a := if i < N then i else i - N
            let b := if j < N then j else j - N
            if (i < N ∧ j < N) ∨ (N ≤ i ∧ N ≤ j) then
              if a = b then p.2.getD (a * N + a) 0
              else if a < b then p.2.getD (a * N + b) 0
              else p.2.getD (b * N + a) 0
            else if i < N then
              if a = b then 0
              else if a < b then -(p.2.getD (b * N + a) 0)
              else p.2.getD (a * N + b) 0
            else
              if a = b then 0
              else if a < b then p.2.getD (b * N + a) 0
              else -(p.2.getD (a * N + b) 0))
      encIn (encList (encList encRat)) := by
    refine mapWithInput (range.comp h2N) ?_
    refine mapWithInput (range.comp (h2N.comp (fst _ _))) ?_
    let encIJ := encPair (encPair encIn encUnary) encUnary
    have hp : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => q.1.1) encIJ encIn :=
      (fst _ _).comp (fst _ _)
    have hi : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => q.1.2) encIJ encUnary :=
      (snd _ _).comp (fst _ _)
    have hj : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => q.2) encIJ encUnary :=
      snd _ _
    have hNIJ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => q.1.1.1 * q.1.1.1)
        encIJ encUnary := hN.comp hp
    have hzIJ : ComputableInPolyTime (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => q.1.1.2)
        encIJ (encList encRat) := hz.comp hp
    have hi_lt : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (q.1.2 < q.1.1.1 * q.1.1.1))
        encIJ encBool := unary_lt' hi hNIJ
    have hj_lt : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (q.2 < q.1.1.1 * q.1.1.1))
        encIJ encBool := unary_lt' hj hNIJ
    have hi_ge : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (q.1.1.1 * q.1.1.1 ≤ q.1.2))
        encIJ encBool := (bool_not.comp hi_lt).of_enc_eq fun q =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have hj_ge : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (q.1.1.1 * q.1.1.1 ≤ q.2))
        encIJ encBool := (bool_not.comp hj_lt).of_enc_eq fun q =>
          congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have ha : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ =>
          if q.1.2 < q.1.1.1 * q.1.1.1 then q.1.2 else q.1.2 - q.1.1.1 * q.1.1.1)
        encIJ encUnary :=
      (hi_lt.ite' hi (unary_sub' hi hNIJ)).of_enc_eq fun _ => by simp
    have hb : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ =>
          if q.2 < q.1.1.1 * q.1.1.1 then q.2 else q.2 - q.1.1.1 * q.1.1.1)
        encIJ encUnary :=
      (hj_lt.ite' hj (unary_sub' hj hNIJ)).of_enc_eq fun _ => by simp
    have hab_eq : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (
          (if q.1.2 < q.1.1.1 * q.1.1.1 then q.1.2 else q.1.2 - q.1.1.1 * q.1.1.1) =
          (if q.2 < q.1.1.1 * q.1.1.1 then q.2 else q.2 - q.1.1.1 * q.1.1.1)))
        encIJ encBool :=
      (unary_beq ha hb).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have hab_lt : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ => decide (
          (if q.1.2 < q.1.1.1 * q.1.1.1 then q.1.2 else q.1.2 - q.1.1.1 * q.1.1.1) <
          (if q.2 < q.1.1.1 * q.1.1.1 then q.2 else q.2 - q.1.1.1 * q.1.1.1)))
        encIJ encBool := unary_lt' ha hb
    have hzaa := listGetDWithInput hzIJ (unary_add' (unary_mul' ha hNIJ) ha) 0
    have hzab := listGetDWithInput hzIJ (unary_add' (unary_mul' ha hNIJ) hb) 0
    have hzba := listGetDWithInput hzIJ (unary_add' (unary_mul' hb hNIJ) ha) 0
    have hdiag := hab_eq.ite' hzaa (hab_lt.ite' hzab hzba)
    have hoff1 := hab_eq.ite' (const 0) (hab_lt.ite' (rat_neg' hzba) hzab)
    have hoff2 := hab_eq.ite' (const 0) (hab_lt.ite' hzba (rat_neg' hzab))
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × List ℚ) × ℕ) × ℕ =>
          decide ((q.1.2 < q.1.1.1 * q.1.1.1 ∧ q.2 < q.1.1.1 * q.1.1.1) ∨
            (q.1.1.1 * q.1.1.1 ≤ q.1.2 ∧ q.1.1.1 * q.1.1.1 ≤ q.2)))
        encIJ encBool :=
      (bool_or' (bool_and' hi_lt hj_lt) (bool_and' hi_ge hj_ge)).of_enc_eq fun q =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp))
    have hinner := hi_lt.ite' hoff1 hoff2
    exact (hcond.ite' hdiag hinner).of_enc_eq fun q => congrArg encRat (by simp)
  have hmk : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℚ) => Cslib.RowTable.mk q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by
    fun_prop
  exact (hmk.comp ((h2N.prod h2N).prod hrows)).of_enc_eq fun p => rfl

/-- `psdCutVec` is computable in polynomial time under `(d, u)`. -/
@[fun_prop]
theorem psdCutVec_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => psdCutVec p.1 p.2)
      (encPair encUnary (encList encRat)) (encList encRat) := by
  let encIn := encPair encUnary (encList encRat)
  have hd : ComputableInPolyTime (fun p : ℕ × List ℚ => p.1) encIn encUnary := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2) encIn (encList encRat) := snd _ _
  have hN : ComputableInPolyTime (fun p : ℕ × List ℚ => p.1 * p.1) encIn encUnary :=
    unary_mul' hd hd
  have hN2 : ComputableInPolyTime (fun p : ℕ × List ℚ => (p.1 * p.1) * (p.1 * p.1))
      encIn encUnary := unary_mul' hN hN
  refine (mapWithInput (range.comp hN2) ?_).of_enc_eq fun _ => rfl
  let encK := encPair encIn encUnary
  have hp := fst encIn encUnary
  have hk := snd encIn encUnary
  have hNK := hN.comp hp
  have huK := hu.comp hp
  have ha := unary_div' hk hNK
  have hb := unary_mod' hk hNK
  have hxa := listGetDWithInput huK ha 0
  have hya := listGetDWithInput huK (unary_add' hNK ha) 0
  have hxb := listGetDWithInput huK hb 0
  have hyb := listGetDWithInput huK (unary_add' hNK hb) 0
  have heq : ComputableInPolyTime
      (fun q : (ℕ × List ℚ) × ℕ =>
        decide (q.2 / (q.1.1 * q.1.1) = q.2 % (q.1.1 * q.1.1))) encK encBool :=
    (unary_beq ha hb).of_enc_eq fun _ => congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hlt := unary_lt' ha hb
  have hd1 := rat_neg' (rat_add' (rat_mul' hxa hxa) (rat_mul' hya hya))
  have hd2 := rat_mul' (const (-2 : ℚ)) (rat_add' (rat_mul' hxa hxb) (rat_mul' hya hyb))
  have hd3 := rat_mul' (const (-2 : ℚ)) (rat_sub' (rat_mul' hyb hxa) (rat_mul' hxb hya))
  exact (heq.ite' hd1 (hlt.ite' hd2 hd3)).of_enc_eq fun _ => congrArg encRat (by simp)

end PolyTimeSection

/-! ### 2. Polynomial-time rational PSD separation oracle via `ratSolve` -/

/-- Helper computing the principal minor system solution `wOpt` in `psdSepStep`. -/
@[expose] def psdSepWOpt (M : RatTable) (P : List ℕ) (k : ℕ) : Option (List ℚ) :=
  if P.isEmpty then some []
  else
    let AP : RatTable :=
      ⟨P.length, P.length, P.map fun p => P.map fun q => M.entry p q⟩
    let bP : List ℚ := P.map fun p => M.entry p k
    (ratSolve ⟨AP, bP⟩).solution

/-- Helper constructing the Schur-complement test vector `u` in `psdSepStep`. -/
@[expose] def psdSepVecU (m k : ℕ) (P : List ℕ) (w : List ℚ) : List ℚ :=
  (List.range m).map fun i =>
    if i = k then (1 : ℚ)
    else
      match (List.range P.length).find? fun r => decide (P.getD r 0 = i) with
      | some r => -(w.getD r 0)
      | none => 0

/-- Helper handling the singular diagonal case `uᵀ M u = 0` in `psdSepStep`. -/
@[expose] def psdSepZeroBranch (M : RatTable) (P : List ℕ) (k : ℕ) (u Mu : List ℚ) :
    List ℕ × Option (List ℚ) :=
  match (List.range M.numRows).find? fun j => decide (k < j ∧ Mu.getD j 0 ≠ 0) with
  | some j =>
      let rj := Mu.getD j 0
      let α := -(M.entry j j + 1) / (2 * rj)
      let v := (List.range M.numRows).map fun i =>
        α * u.getD i 0 + (if i = j then (1 : ℚ) else 0)
      (P, some v)
  | none => (P, none)

/-- Helper handling the `wOpt = some w` branch in `psdSepStep`. -/
@[expose] def psdSepWBranch (M : RatTable) (P : List ℕ) (k : ℕ) (w : List ℚ) :
    List ℕ × Option (List ℚ) :=
  let u := psdSepVecU M.numRows k P w
  let Mu := qMulVec M.numRows M.rows u
  let s := Mu.getD k 0
  if s < 0 then
    (P, some u)
  else if 0 < s then
    (P ++ [k], none)
  else
    psdSepZeroBranch M P k u Mu

/-- One pivot step of exact symmetric Schur-complement elimination on `M : RatTable`. -/
@[expose] def psdSepStep (M : RatTable) (st : List ℕ × Option (List ℚ)) (k : ℕ) :
    List ℕ × Option (List ℚ) :=
  match st.2 with
  | some v => (st.1, some v)
  | none =>
      match psdSepWOpt M st.1 k with
      | none => (st.1, none)
      | some w => psdSepWBranch M st.1 k w

/-- Exact polynomial-time PSD separation oracle for a symmetric rational `RatTable` `M`.
Returns `none` iff `M` is positive semidefinite, and `some v` with `vᵀ M v < 0` otherwise. -/
@[expose] def psdSep (M : RatTable) : Option (List ℚ) :=
  ((List.range M.numRows).foldl (psdSepStep M) ([], none)).2

/-! #### Polynomial-time certificate for `psdSep` -/

section PolyTimePsdSep

attribute [local irreducible] encRat RatTable.enc LinearSystemInput.enc LinearSolveResult.enc

private theorem psdSepWOpt_poly :
    ComputableInPolyTime
      (fun p : (RatTable × List ℕ) × ℕ => psdSepWOpt p.1.1 p.1.2 p.2)
      (encPair (encPair RatTable.enc (encList encUnary)) encUnary)
      (encOption (encList encRat)) := by
  let encIn := encPair (encPair RatTable.enc (encList encUnary)) encUnary
  have hM : ComputableInPolyTime (fun p : (RatTable × List ℕ) × ℕ => p.1.1)
      encIn RatTable.enc := (fst _ _).fst'
  have hP : ComputableInPolyTime (fun p : (RatTable × List ℕ) × ℕ => p.1.2)
      encIn (encList encUnary) := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : (RatTable × List ℕ) × ℕ => p.2)
      encIn encUnary := snd _ _
  have hPlen : ComputableInPolyTime (fun p : (RatTable × List ℕ) × ℕ => p.1.2.length)
      encIn encUnary := (length encUnary).comp hP
  have hPempty : ComputableInPolyTime (fun p : (RatTable × List ℕ) × ℕ => p.1.2.isEmpty)
      encIn encBool := (listIsEmpty' encUnary).comp hP
  have hAP : ComputableInPolyTime
      (fun p : (RatTable × List ℕ) × ℕ =>
        (⟨p.1.2.length, p.1.2.length,
          p.1.2.map fun a => p.1.2.map fun b => p.1.1.entry a b⟩ : RatTable))
      encIn RatTable.enc := by
    have hmat : ComputableInPolyTime
        (fun p : (RatTable × List ℕ) × ℕ =>
          p.1.2.map fun a => p.1.2.map fun b => p.1.1.entry a b)
        encIn (encList (encList encRat)) := by
      refine mapWithInput hP ?_
      refine mapWithInput (hP.comp (fst _ _)) ?_
      exact ratTable_entry_poly ((hM.comp (fst _ _)).comp (fst _ _))
        ((snd _ _).comp (fst _ _)) (snd _ _)
    have hmk : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List (List ℚ) => (Cslib.RowTable.mk q.1.1 q.1.2 q.2 : RatTable))
        (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by
      fun_prop
    exact (hmk.comp ((hPlen.prod hPlen).prod hmat)).of_enc_eq fun _ => rfl
  have hbP : ComputableInPolyTime
      (fun p : (RatTable × List ℕ) × ℕ => p.1.2.map fun a => p.1.1.entry a p.2)
      encIn (encList encRat) := by
    refine mapWithInput hP ?_
    exact ratTable_entry_poly (hM.comp (fst _ _)) (snd _ _) (hk.comp (fst _ _))
  have hsys : ComputableInPolyTime
      (fun p : (RatTable × List ℕ) × ℕ =>
        LinearSystemInput.mk
          ⟨p.1.2.length, p.1.2.length,
            p.1.2.map fun a => p.1.2.map fun b => p.1.1.entry a b⟩
          (p.1.2.map fun a => p.1.1.entry a p.2))
      encIn LinearSystemInput.enc := by
    have hmk : ComputableInPolyTime
        (fun q : RatTable × List ℚ => LinearSystemInput.mk q.1 q.2)
        (encPair RatTable.enc (encList encRat)) LinearSystemInput.enc := by fun_prop
    exact (hmk.comp (hAP.prod hbP)).of_enc_eq fun _ => rfl
  have hsolve : ComputableInPolyTime
      (fun p : (RatTable × List ℕ) × ℕ =>
        (ratSolve ⟨⟨p.1.2.length, p.1.2.length,
          p.1.2.map fun a => p.1.2.map fun b => p.1.1.entry a b⟩,
          p.1.2.map fun a => p.1.1.entry a p.2⟩).solution)
      encIn (encOption (encList encRat)) := by
    have hsol : ComputableInPolyTime LinearSolveResult.solution
        LinearSolveResult.enc (encOption (encList encRat)) := by fun_prop
    exact (hsol.comp (ratSolve_computableInPolyTime.comp hsys)).of_enc_eq fun _ => rfl
  exact (hPempty.ite' (const (some ([] : List ℚ))) hsolve).of_enc_eq fun p =>
    congrArg (encOption (encList encRat)) (by simp [psdSepWOpt])

private theorem psdSepVecU_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => psdSepVecU p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encRat))
      (encList encRat) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encRat)
  have hm : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => p.1.1.1)
      encIn encUnary := ((fst _ _).fst').fst'
  have hk : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => p.1.1.2)
      encIn encUnary := ((fst _ _).fst').snd'
  have hP : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => p.1.2)
      encIn (encList encUnary) := (fst _ _).snd'
  have hw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => p.2)
      encIn (encList encRat) := snd _ _
  have hPlen : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × List ℚ => p.1.2.length)
      encIn encUnary := (length encUnary).comp hP
  refine (mapWithInput (range.comp hm) ?_).of_enc_eq fun _ => rfl
  let encInI := encPair encIn encUnary
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  have heq : ComputableInPolyTime (fun z : (((ℕ × ℕ) × List ℕ) × List ℚ) × ℕ =>
      decide (z.2 = z.1.1.1.2)) encInI encBool :=
    (unary_beq hi (hk.comp hp)).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hfind : ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℚ) × ℕ =>
        (List.range z.1.1.2.length).find? fun r => decide (z.1.1.2.getD r 0 = z.2))
      encInI (encOption encUnary) := by
    refine findWithInput (range.comp (hPlen.comp hp)) ?_
    exact (unary_beq (listGetDWithInput ((hP.comp hp).comp (fst _ _)) (snd _ _) 0)
      (hi.comp (fst _ _))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hmatch : ComputableInPolyTime
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℚ) × ℕ =>
        match (List.range z.1.1.2.length).find? fun r => decide (z.1.1.2.getD r 0 = z.2) with
        | some r => -(z.1.2.getD r 0)
        | none => (0 : ℚ))
      encInI encRat := by
    have helim := optionElimWithInput
      (body := fun z r => -(z.1.2.getD r 0))
      hfind (const (0 : ℚ))
      (rat_neg' (listGetDWithInput ((hw.comp hp).comp (fst _ _)) (snd _ _) 0))
    exact helim.of_enc_eq fun z => by
      cases (List.range z.1.1.2.length).find? _ <;> rfl
  exact (heq.ite' (const (1 : ℚ)) hmatch).of_enc_eq fun _ => congrArg encRat (by simp)

private theorem psdSepZeroBranch_poly :
    ComputableInPolyTime
      (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
        psdSepZeroBranch p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair RatTable.enc (encList encUnary)) encUnary)
        (encList encRat)) (encList encRat))
      (encPair (encList encUnary) (encOption (encList encRat))) := by
  let encSt := encPair (encList encUnary) (encOption (encList encRat))
  let encIn := encPair (encPair (encPair (encPair RatTable.enc (encList encUnary)) encUnary)
    (encList encRat)) (encList encRat)
  have hM : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.1.1.1.1) encIn RatTable.enc := (((fst _ _).fst').fst').fst'
  have hP : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.1.1.1.2) encIn (encList encUnary) := (((fst _ _).fst').fst').snd'
  have hk : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.1.1.2) encIn encUnary := ((fst _ _).fst').snd'
  have hu : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.1.2) encIn (encList encRat) := (fst _ _).snd'
  have hMu : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.2) encIn (encList encRat) := snd _ _
  have hm : ComputableInPolyTime (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
      p.1.1.1.1.numRows) encIn encUnary :=
    (by fun_prop : ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary).comp hM
  have hfindJ : ComputableInPolyTime
      (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
        (List.range p.1.1.1.1.numRows).find? fun j =>
          decide (p.1.1.2 < j ∧ p.2.getD j 0 ≠ 0))
      encIn (encOption encUnary) := by
    refine findWithInput (range.comp hm) ?_
    have hlt := unary_lt' (hk.comp (fst _ _)) (snd _ _)
    have hne := decide_ne (listGetDWithInput (hMu.comp (fst _ _)) (snd _ _) 0) (const (0 : ℚ))
    exact (bool_and' hlt hne).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.2 (by simp))
  have hsomeJ : ComputableInPolyTime
      (fun r : ((((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ) × ℕ =>
        (r.1.1.1.1.2, some ((List.range r.1.1.1.1.1.numRows).map fun i =>
          (-(r.1.1.1.1.1.entry r.2 r.2 + 1) / (2 * r.1.2.getD r.2 0)) *
            r.1.1.2.getD i 0 + (if i = r.2 then (1 : ℚ) else 0))))
      (encPair encIn encUnary) encSt := by
    have hα : ComputableInPolyTime
        (fun r : ((((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ) × ℕ =>
          -(r.1.1.1.1.1.entry r.2 r.2 + 1) / (2 * r.1.2.getD r.2 0))
        (encPair encIn encUnary) encRat := by
      have hMjj := ratTable_entry_poly (hM.comp (fst _ _)) (snd _ _) (snd _ _)
      have hrj := listGetDWithInput (hMu.comp (fst _ _)) (snd _ _) 0
      exact rat_div' (rat_neg' (rat_add' hMjj (const 1))) (rat_mul' (const 2) hrj)
    have hv : ComputableInPolyTime
        (fun r : ((((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ) × ℕ =>
          (List.range r.1.1.1.1.1.numRows).map fun i =>
            (-(r.1.1.1.1.1.entry r.2 r.2 + 1) / (2 * r.1.2.getD r.2 0)) *
              r.1.1.2.getD i 0 + (if i = r.2 then (1 : ℚ) else 0))
        (encPair encIn encUnary) (encList encRat) := by
      refine mapWithInput (range.comp (hm.comp (fst encIn encUnary))) ?_
      let encPairIn := encPair encIn encUnary
      have hui := listGetDWithInput ((hu.comp (fst encIn encUnary)).comp (fst encPairIn encUnary))
        (snd encPairIn encUnary) 0
      have heq : ComputableInPolyTime (fun z : (_ × ℕ) × ℕ => decide (z.2 = z.1.2))
          (encPair encPairIn encUnary) encBool :=
        (unary_beq (snd encPairIn encUnary)
          ((snd encIn encUnary).comp (fst encPairIn encUnary))).of_enc_eq fun _ =>
            congrArg encBool (Bool.eq_iff_iff.2 (by simp))
      have hif : ComputableInPolyTime
          (fun z : (_ × ℕ) × ℕ => if z.2 = z.1.2 then (1 : ℚ) else 0)
          (encPair encPairIn encUnary) encRat :=
        (heq.ite' (const 1) (const 0)).of_enc_eq fun _ => congrArg encRat (by simp)
      exact rat_add' (rat_mul' (hα.comp (fst encPairIn encUnary)) hui) hif
    exact (hP.comp (fst _ _)).prod ((optionSome (encList encRat)).comp hv)
  have hnoneJ : ComputableInPolyTime
      (fun p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ =>
        (p.1.1.1.2, (none : Option (List ℚ))))
      encIn encSt :=
    hP.prod (const (none : Option (List ℚ)))
  have helim := optionElimWithInput
    (body := fun (p : (((RatTable × List ℕ) × ℕ) × List ℚ) × List ℚ) (j : ℕ) =>
      (p.1.1.1.2, some ((List.range p.1.1.1.1.numRows).map fun i =>
        (-(p.1.1.1.1.entry j j + 1) / (2 * p.2.getD j 0)) *
          p.1.2.getD i 0 + (if i = j then (1 : ℚ) else 0))))
    hfindJ hnoneJ hsomeJ
  exact helim.of_enc_eq fun p => by
    dsimp only [psdSepZeroBranch]
    cases (List.range p.1.1.1.1.numRows).find? _ <;> rfl

private theorem psdSepWBranch_poly :
    ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ =>
        psdSepWBranch p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair RatTable.enc (encList encUnary)) encUnary) (encList encRat))
      (encPair (encList encUnary) (encOption (encList encRat))) := by
  let encSt := encPair (encList encUnary) (encOption (encList encRat))
  let encIn := encPair (encPair (encPair RatTable.enc (encList encUnary)) encUnary) (encList encRat)
  have hM : ComputableInPolyTime (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.1.1.1)
      encIn RatTable.enc := ((fst _ _).fst').fst'
  have hP : ComputableInPolyTime (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.1.1.2)
      encIn (encList encUnary) := ((fst _ _).fst').snd'
  have hk : ComputableInPolyTime (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.1.2)
      encIn encUnary := (fst _ _).snd'
  have hw : ComputableInPolyTime (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.2)
      encIn (encList encRat) := snd _ _
  have hm : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.1.1.1.numRows) encIn encUnary :=
    (by fun_prop : ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary).comp hM
  have hrows : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => p.1.1.1.rows)
      encIn (encList (encList encRat)) :=
    (by fun_prop : ComputableInPolyTime Cslib.RowTable.rows RatTable.enc _).comp hM
  have hu : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ =>
        psdSepVecU p.1.1.1.numRows p.1.2 p.1.1.2 p.2)
      encIn (encList encRat) :=
    psdSepVecU_poly.comp ((((hm.prod hk).prod hP).prod hw))
  have hMu : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ =>
        qMulVec p.1.1.1.numRows p.1.1.1.rows (psdSepVecU p.1.1.1.numRows p.1.2 p.1.1.2 p.2))
      encIn (encList encRat) :=
    computableInPolyTime_qMulVec hm hrows hu
  have hs : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ =>
        (qMulVec p.1.1.1.numRows p.1.1.1.rows
          (psdSepVecU p.1.1.1.numRows p.1.2 p.1.1.2 p.2)).getD p.1.2 0)
      encIn encRat :=
    listGetDWithInput hMu hk 0
  have hlt0 := rat_lt' hs (const 0)
  have hgt0 := rat_lt' (const 0) hs
  have hzero := psdSepZeroBranch_poly.comp (((((hM.prod hP).prod hk).prod hu).prod hMu))
  have hPapp : ComputableInPolyTime
      (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ =>
        (p.1.1.2 ++ [p.1.2], (none : Option (List ℚ))))
      encIn encSt := by
    have hsing : ComputableInPolyTime
        (fun p : ((RatTable × List ℕ) × ℕ) × List ℚ => [p.1.2]) encIn (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp (hk.prod (const []))
    exact ((listAppend encUnary).comp (hP.prod hsing)).prod (const (none : Option (List ℚ)))
  have hneg_u := hP.prod ((optionSome (encList encRat)).comp hu)
  exact (hlt0.ite' hneg_u (hgt0.ite' hPapp hzero)).of_enc_eq fun p =>
    congrArg encSt (by simp [psdSepWBranch])

section
attribute [local irreducible] psdSepWOpt psdSepWBranch

private theorem psdSepStep_poly :
    ComputableInPolyTime
      (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ =>
        psdSepStep p.1.1 p.1.2 p.2)
      (encPair (encPair RatTable.enc (encPair (encList encUnary) (encOption (encList encRat))))
        encUnary)
      (encPair (encList encUnary) (encOption (encList encRat))) := by
  let encSt := encPair (encList encUnary) (encOption (encList encRat))
  let encIn := encPair (encPair RatTable.enc encSt) encUnary
  have hM : ComputableInPolyTime (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => p.1.1)
      encIn RatTable.enc := (fst _ _).fst'
  have hst : ComputableInPolyTime (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => p.1.2)
      encIn encSt := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => p.2)
      encIn encUnary := snd _ _
  have hP : ComputableInPolyTime (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => p.1.2.1)
      encIn (encList encUnary) := hst.fst'
  have hfound : ComputableInPolyTime
      (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => p.1.2.2)
      encIn (encOption (encList encRat)) := hst.snd'
  have hwOpt : ComputableInPolyTime
      (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ => psdSepWOpt p.1.1 p.1.2.1 p.2)
      encIn (encOption (encList encRat)) :=
    psdSepWOpt_poly.comp ((hM.prod hP).prod hk)
  have hnoneW : ComputableInPolyTime
      (fun p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ =>
        (p.1.2.1, (none : Option (List ℚ))))
      encIn encSt :=
    hP.prod (const (none : Option (List ℚ)))
  have hsomeW : ComputableInPolyTime
      (fun r : ((RatTable × (List ℕ × Option (List ℚ))) × ℕ) × List ℚ =>
        psdSepWBranch r.1.1.1 r.1.1.2.1 r.1.2 r.2)
      (encPair encIn (encList encRat)) encSt :=
    psdSepWBranch_poly.comp
      ((((hM.comp (fst encIn (encList encRat))).prod
          (hP.comp (fst encIn (encList encRat)))).prod
        (hk.comp (fst encIn (encList encRat)))).prod (snd encIn (encList encRat)))
  have hbranchNone := optionElimWithInput
    (body := fun (p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ) (w : List ℚ) =>
      psdSepWBranch p.1.1 p.1.2.1 p.2 w)
    hwOpt hnoneW hsomeW
  have hsomeSt : ComputableInPolyTime
      (fun r : ((RatTable × (List ℕ × Option (List ℚ))) × ℕ) × List ℚ =>
        (r.1.1.2.1, some r.2))
      (encPair encIn (encList encRat)) encSt :=
    (hP.comp (fst encIn (encList encRat))).prod
      ((optionSome (encList encRat)).comp (snd encIn (encList encRat)))
  have houter := optionElimWithInput
    (body := fun (p : (RatTable × (List ℕ × Option (List ℚ))) × ℕ) (v : List ℚ) =>
      (p.1.2.1, some v))
    hfound hbranchNone hsomeSt
  exact houter.of_enc_eq fun p => congrArg encSt (by
    dsimp only [psdSepStep]
    cases p.1.2.2 <;> simp only [] <;> cases psdSepWOpt p.1.1 p.1.2.1 p.2 <;> rfl)

end

private theorem psdSepStep_fst_sub (M : RatTable) (st : List ℕ × Option (List ℚ)) (k : ℕ)
    (hnone : st.2 = none) {p : ℕ} (hp : p ∈ (psdSepStep M st k).1) :
    p ∈ st.1 ∨ p = k := by
  dsimp only [psdSepStep, psdSepWBranch, psdSepZeroBranch] at hp
  rw [hnone] at hp
  dsimp only at hp
  cases h1 : psdSepWOpt M st.1 k with
  | none =>
      rw [h1] at hp
      exact Or.inl hp
  | some w =>
      rw [h1] at hp
      dsimp only at hp
      split_ifs at hp
      · exact Or.inl hp
      · rw [List.mem_append, List.mem_singleton] at hp
        exact hp
      · cases h2 : (List.range M.numRows).find? _ <;> rw [h2] at hp
        · exact Or.inl hp
        · exact Or.inl hp

private theorem psdSepStep_fst_length_le (M : RatTable) (st : List ℕ × Option (List ℚ)) (k : ℕ)
    (hnone : st.2 = none) :
    (psdSepStep M st k).1.length ≤ st.1.length + 1 := by
  dsimp only [psdSepStep, psdSepWBranch, psdSepZeroBranch]
  rw [hnone]
  dsimp only
  cases psdSepWOpt M st.1 k with
  | none => exact Nat.le_succ _
  | some w =>
      dsimp only
      split_ifs
      · exact Nat.le_succ _
      · rw [List.length_append, List.length_singleton]
      · cases (List.range M.numRows).find? _ <;> exact Nat.le_succ _

private theorem psdSepStep_state_inv (M : RatTable) :
    ∀ i ≤ M.numRows,
      let st := ((List.range M.numRows).take i).foldl (psdSepStep M) ([], none)
      (∀ p ∈ st.1, p < M.numRows) ∧ st.1.length ≤ i ∧
      (st.2 = none ∨
        ∃ j < i,
          let stJ := ((List.range M.numRows).take j).foldl (psdSepStep M) ([], none)
          stJ.2 = none ∧ st = psdSepStep M stJ j) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
      have hi' : i ≤ M.numRows := Nat.le_of_succ_le hi
      obtain ⟨hmem, hlen, hdisj⟩ := ih hi'
      have htake : (List.range M.numRows).take (i + 1) =
          (List.range M.numRows).take i ++ [i] := by
        rw [List.take_add_one, List.getElem?_range hi, Option.toList_some]
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set stI := ((List.range M.numRows).take i).foldl (psdSepStep M) ([], none)
      by_cases hnone : stI.2 = none
      · refine ⟨fun p hp => ?_, ?_, ?_⟩
        · rcases psdSepStep_fst_sub M stI i hnone hp with hp' | rfl
          · exact hmem p hp'
          · exact hi
        · exact (psdSepStep_fst_length_le M stI i hnone).trans (Nat.add_le_add_right hlen 1)
        · by_cases h2 : (psdSepStep M stI i).2 = none
          · exact Or.inl h2
          · exact Or.inr ⟨i, Nat.lt_succ_self i, hnone, rfl⟩
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hnone
        have hstep_eq : psdSepStep M stI i = stI := by
          simp only [psdSepStep, hv]
          exact Prod.ext rfl hv.symm
        rw [hstep_eq]
        rcases hdisj with hbad | ⟨j, hj, hj_none, hj_eq⟩
        · exact False.elim (hnone hbad)
        · refine ⟨hmem, le_trans hlen (Nat.le_succ i), Or.inr ⟨j, Nat.lt_succ_of_lt hj,
            hj_none, hj_eq⟩⟩

/-- `psdSep` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem psdSep_computableInPolyTime :
    ComputableInPolyTime psdSep RatTable.enc (encOption (encList encRat)) := by
  have hm : ComputableInPolyTime Cslib.RowTable.numRows RatTable.enc encUnary := by fun_prop
  have hlist : ComputableInPolyTime (fun M : RatTable => List.range M.numRows)
      RatTable.enc (encList encUnary) := range.comp hm
  have hinit : ComputableInPolyTime
      (fun _ : RatTable => (([] : List ℕ), (none : Option (List ℚ))))
      RatTable.enc (encPair (encList encUnary) (encOption (encList encRat))) :=
    const _
  let encSt := encPair (encList encUnary) (encOption (encList encRat))
  let encStepIn := encPair (encPair RatTable.enc encSt) encUnary
  obtain ⟨cStep, dStep, hcStep⟩ := psdSepStep_poly.polyBounded_length.exists_le
  let P0 (M : RatTable) : ℕ :=
    2 * (M.numRows * (2 * M.numRows + 1)) + 1
  let B (M : RatTable) : ℕ :=
    P0 M + cStep * (2 * (2 * (RatTable.enc M).length + 1 + P0 M) + 1 + M.numRows + 1) ^ dStep
  have hm_le : PolyBounded (fun M : RatTable => (RatTable.enc M).length)
      Cslib.RowTable.numRows := hm.polyBounded
  have hP0_pb : PolyBounded (fun M : RatTable => (RatTable.enc M).length) P0 := by
    have hmul : PolyBounded (fun M : RatTable => (RatTable.enc M).length)
        (fun M => M.numRows * (2 * M.numRows + 1)) :=
      hm_le.mul ((PolyBounded.const 2 |>.mul hm_le).add (PolyBounded.const 1))
    exact (PolyBounded.const 2 |>.mul hmul).add (PolyBounded.const 1)
  have hB_pb : PolyBounded (fun M : RatTable => (RatTable.enc M).length) B := by
    have harg : PolyBounded (fun M : RatTable => (RatTable.enc M).length)
        (fun M => 2 * (2 * (RatTable.enc M).length + 1 + P0 M) + 1 + M.numRows + 1) :=
      (((PolyBounded.const 2 |>.mul
        (((PolyBounded.const 2 |>.mul PolyBounded.self).add (PolyBounded.const 1)).add
          hP0_pb)).add (PolyBounded.const 1)).add hm_le).add (PolyBounded.const 1)
    exact hP0_pb.add ((PolyBounded.const cStep).mul (harg.pow dStep))
  have hbound_none : ∀ (M : RatTable) (P : List ℕ),
      (∀ p ∈ P, p < M.numRows) → P.length ≤ M.numRows →
      (encSt (P, none)).length ≤ P0 M := by
    intro M P hp_lt hlen
    have hP_len : (encList encUnary P).length ≤ M.numRows * (2 * M.numRows + 1) := by
      have h1 := length_encList_le encUnary P (b := M.numRows) fun p hp => by
        simp only [encUnary_apply, List.length_replicate]
        exact (hp_lt p hp).le
      exact le_trans h1 (Nat.mul_le_mul_right _ hlen)
    rw [length_encPair, encOption_none, List.length_nil, add_zero]
    dsimp only [P0]
    omega
  have hfold : ComputableInPolyTime
      (fun M : RatTable => (List.range M.numRows).foldl (psdSepStep M) ([], none))
      RatTable.enc encSt := by
    refine foldlWith id' hlist hinit psdSepStep_poly hB_pb ?_
    intro M i hi
    have hi' : i ≤ M.numRows := by simpa only [List.length_range] using hi
    obtain ⟨hmem, hlen, hdisj⟩ := psdSepStep_state_inv M i hi'
    set st := ((List.range M.numRows).take i).foldl (psdSepStep M) ([], none)
    rcases hdisj with hnone | ⟨j, hj, hj_none, hj_eq⟩
    · have hst_eq : st = (st.1, none) := Prod.ext rfl hnone
      rw [hst_eq]
      exact le_trans (hbound_none M st.1 hmem (le_trans hlen hi')) (Nat.le_add_right _ _)
    · have hj_le : j ≤ M.numRows := le_trans hj.le hi'
      obtain ⟨hmemJ, hlenJ, _⟩ := psdSepStep_state_inv M j hj_le
      set stJ := ((List.range M.numRows).take j).foldl (psdSepStep M) ([], none)
      have hstJ_eq : stJ = (stJ.1, none) := Prod.ext rfl hj_none
      have hstJ_len : (encSt stJ).length ≤ P0 M := by
        rw [hstJ_eq]
        exact hbound_none M stJ.1 hmemJ (le_trans hlenJ hj_le)
      have hin_len : (encStepIn ((M, stJ), j)).length ≤
          2 * (2 * (RatTable.enc M).length + 1 + P0 M) + 1 + M.numRows := by
        dsimp only [encStepIn]
        rw [length_encPair, length_encPair]
        simp only [encUnary_apply, List.length_replicate]
        have hj_lt : j < M.numRows := lt_of_lt_of_le hj hi'
        omega
      have hstep_bd := hcStep ((M, stJ), j)
      have hmono : cStep * ((encStepIn ((M, stJ), j)).length + 1) ^ dStep ≤
          cStep * (2 * (2 * (RatTable.enc M).length + 1 + P0 M) + 1 + M.numRows + 1) ^ dStep :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin_len 1) _)
      rw [hj_eq]
      exact le_trans hstep_bd (le_trans hmono (Nat.le_add_left _ _))
  exact ((snd (encList encUnary) (encOption (encList encRat))).comp hfold).of_enc_eq fun _ => rfl

end PolyTimePsdSep

/-! #### Soundness and completeness of `psdSep` -/

/-- Real matrix view of a `RatTable` over `Fin M.numRows × Fin M.numRows`. -/
noncomputable def tableMatR (M : RatTable) : Matrix (Fin M.numRows) (Fin M.numRows) ℝ :=
  Matrix.of fun i j => (M.entry i.val j.val : ℝ)

private theorem tableMatR_isHermitian (M : RatTable)
    (hsym : ∀ i j : Fin M.numRows, M.entry i.val j.val = M.entry j.val i.val) :
    (tableMatR M).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, tableMatR, Matrix.of_apply, star_trivial, hsym j i]

private theorem dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have hT : Aᵀ = A := by
    ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hA.eq i) j
  calc x ⬝ᵥ (A *ᵥ y)
      = (x ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec x A y
    _ = (Aᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (A *ᵥ x) ⬝ᵥ y := by rw [hT]
    _ = y ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _

private theorem getD_map_range_oracle {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ}
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem toVec_qMulVec_tableMatR (M : RatTable) (u : List ℚ) :
    toVec M.numRows (qMulVec M.numRows M.rows u) = tableMatR M *ᵥ toVec M.numRows u := by
  ext i
  rw [toVec_apply, qMulVec, getD_map_range_oracle _ _ _ i.isLt, toVec_qDot]
  simp only [Matrix.mulVec, dotProduct, tableMatR, Matrix.of_apply, Cslib.RowTable.entry]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toVec_apply]

private theorem exists_ratSolve_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hPD : (A.map ((↑) : ℚ → ℝ)).PosDef) (b : Fin n → ℚ) :
    ∃ w : Fin n → ℚ, A *ᵥ w = b := by
  have hdet_pos : 0 < (A.map ((↑) : ℚ → ℝ)).det := hPD.det_pos
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hmap : (A.map ((↑) : ℚ → ℝ)).det = ((A.det : ℚ) : ℝ) := by
      simpa using ((Rat.castHom ℝ).map_det A).symm
    rw [hmap, h0, Rat.cast_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  refine ⟨A⁻¹ *ᵥ b, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet_ne), Matrix.one_mulVec]

private theorem toVec_psdSepU_apply {m k : ℕ} (hk : k < m) (P : List ℕ) (hP : P.Nodup)
    (hP_lt : ∀ p ∈ P, p < k) (w : List ℚ) :
    let u : List ℚ := (List.range m).map fun i =>
      if i = k then (1 : ℚ)
      else
        match (List.range P.length).find? fun r => decide (P.getD r 0 = i) with
        | some r => -(w.getD r 0)
        | none => 0
    u.length = m ∧
    toVec m u ⟨k, hk⟩ = 1 ∧
    (∀ (r : Fin P.length) (hr : P[r.val] < m),
      toVec m u ⟨P[r.val], hr⟩ = -(w.getD r.val 0 : ℝ)) ∧
    (∀ i : Fin m, i.val ≠ k → i.val ∉ P → toVec m u i = 0) := by
  intro u
  have hu_len : u.length = m := by simp [u]
  refine ⟨hu_len, ?_, ?_, ?_⟩
  · rw [toVec_apply]
    simp only [u, getD_map_range_oracle _ _ _ hk, ↓reduceIte, Rat.cast_one]
  · intro r hr
    have hne : P[r.val] ≠ k := (hP_lt _ (List.getElem_mem r.isLt)).ne
    have hfind : (List.range P.length).find? (fun s => decide (P.getD s 0 = P[r.val])) =
        some r.val := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by simp [List.getD_eq_getElem?_getD, r.isLt],
        List.range r.val, (List.range P.length).drop (r.val + 1), ?_, ?_⟩
      · have htake : (List.range P.length).take r.val = List.range r.val := by
          rw [List.take_range, min_eq_left r.isLt.le]
        have hdrop : (List.range P.length).drop r.val =
            r.val :: (List.range P.length).drop (r.val + 1) := by
          have hr_len : r.val < (List.range P.length).length := by simp [r.isLt]
          simpa using List.drop_eq_getElem_cons hr_len
        rw [← htake, ← hdrop, List.take_append_drop]
      · intro s hs
        rw [List.mem_range] at hs
        have hs_lt : s < P.length := lt_trans hs r.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt, Option.getD_some,
          Bool.not_eq_true', decide_eq_false_iff_not]
        intro hcontr
        have heq := (List.nodup_iff_injective_getElem.mp hP)
          (a₁ := ⟨s, hs_lt⟩) (a₂ := r) hcontr
        exact absurd (congrArg Fin.val heq) hs.ne
    rw [toVec_apply]
    simp only [u, getD_map_range_oracle _ _ _ hr, hne, ↓reduceIte, hfind, Rat.cast_neg]
  · intro i hne hnot
    have hfind : (List.range P.length).find? (fun s => decide (P.getD s 0 = i.val)) = none := by
      rw [List.find?_eq_none]
      intro s hs
      rw [List.mem_range] at hs
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some,
        decide_eq_true_eq]
      intro heq
      exact hnot (heq ▸ List.getElem_mem hs)
    rw [toVec_apply]
    simp only [u, getD_map_range_oracle _ _ _ i.isLt, hne, ↓reduceIte, hfind, Rat.cast_zero]

private def PsdSepInv (M : RatTable) (k : ℕ) (st : List ℕ × Option (List ℚ)) : Prop :=
  let m := M.numRows
  let MR := tableMatR M
  match st.2 with
  | some v =>
      v.length = m ∧ toVec m v ⬝ᵥ (MR *ᵥ toVec m v) < 0
  | none =>
      st.1.Nodup ∧ (∀ p ∈ st.1, p < k) ∧
      (∀ hp : ∀ p ∈ st.1, p < m,
        let idxP : Fin st.1.length → Fin m := fun r =>
          ⟨st.1[r.val], hp _ (List.getElem_mem r.isLt)⟩
        (MR.submatrix idxP idxP).PosDef) ∧
      (∀ i : Fin m, i.val < k → ∃ y z : Fin m → ℝ,
        Pi.single i (1 : ℝ) = y + z ∧ (∀ j : Fin m, j.val ∉ st.1 → y j = 0) ∧
        MR *ᵥ z = 0)

private theorem psdSepStep_inv (M : RatTable)
    (hsym : ∀ i j : Fin M.numRows, M.entry i.val j.val = M.entry j.val i.val) :
    ∀ k < M.numRows, ∀ st, PsdSepInv M k st → PsdSepInv M (k + 1) (psdSepStep M st k) := by
  intro k hk st hinv
  set m := M.numRows
  set MR := tableMatR M
  have hMR_herm : MR.IsHermitian := tableMatR_isHermitian M hsym
  cases hst2 : st.2 with
  | some v =>
      simp only [PsdSepInv, hst2] at hinv
      simp only [psdSepStep, hst2, PsdSepInv]
      exact hinv
  | none =>
      simp only [PsdSepInv, hst2] at hinv
      obtain ⟨hP_nodup, hP_lt_k, hP_pd_all, hspan⟩ := hinv
      set P := st.1
      have hP_lt_m : ∀ p ∈ P, p < m := fun p hp => lt_trans (hP_lt_k p hp) hk
      let idxP : Fin P.length → Fin m := fun r => ⟨P[r.val], hP_lt_m _ (List.getElem_mem r.isLt)⟩
      have hP_pd : (MR.submatrix idxP idxP).PosDef := hP_pd_all hP_lt_m
      let AP : RatTable := ⟨P.length, P.length, P.map fun p => P.map fun q => M.entry p q⟩
      let bP : List ℚ := P.map fun p => M.entry p k
      have hAP_eq : AP.toMatrix.map ((↑) : ℚ → ℝ) = MR.submatrix idxP idxP := by
        ext r s
        dsimp only [Matrix.map_apply, Matrix.submatrix_apply, Cslib.RowTable.toMatrix_apply,
          tableMatR, Matrix.of_apply, idxP]
        congr 1
        dsimp only [Cslib.RowTable.entry, AP]
        simp [List.getD_eq_getElem?_getD]
      have hw_some : ∃ w : List ℚ,
          psdSepWOpt M P k = some w ∧
          w.length = P.length ∧
          ∀ r : Fin P.length,
            ∑ s : Fin P.length, MR (idxP r) (idxP s) * (w.getD s.val 0 : ℝ) =
              MR (idxP r) ⟨k, hk⟩ := by
        by_cases hPemp : P.isEmpty
        · refine ⟨[], by simp [psdSepWOpt, hPemp], by simp [List.isEmpty_iff.mp hPemp],
            fun r => ?_⟩
          have : P.length = 0 := by simp [List.isEmpty_iff.mp hPemp]
          exact Fin.elim0 (this ▸ r)
        · have hPD_AP : (AP.toMatrix.map ((↑) : ℚ → ℝ)).PosDef := hAP_eq ▸ hP_pd
          obtain ⟨wVec, hwVec⟩ := exists_ratSolve_of_posDef hPD_AP (fun r => bP.getD r.val 0)
          have hspec := ratSolve_spec ⟨AP, bP⟩
          cases hsol : (ratSolve ⟨AP, bP⟩).solution with
          | none =>
              have hno := hspec.2.mp hsol
              exact False.elim (hno ⟨wVec, hwVec⟩)
          | some w =>
              obtain ⟨hwlen, hweq⟩ := hspec.1 w hsol
              refine ⟨w, ?_, hwlen, fun r => ?_⟩
              · simp only [psdSepWOpt, hPemp, Bool.false_eq_true, ↓reduceIte]
                exact hsol
              have hcon := congrFun hweq r
              have hcast := congrArg ((↑) : ℚ → ℝ) hcon
              simp only [Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul] at hcast
              have hLHS : (∑ s : Fin P.length, (AP.toMatrix r s : ℝ) * (w.getD s.val 0 : ℝ)) =
                  ∑ s : Fin P.length, MR (idxP r) (idxP s) * (w.getD s.val 0 : ℝ) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have := congrFun (congrFun hAP_eq r) s
                simp only [Matrix.map_apply, Matrix.submatrix_apply] at this
                rw [this]
              have hRHS : (bP.getD r.val 0 : ℝ) = MR (idxP r) ⟨k, hk⟩ := by
                simp only [bP, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem r.isLt, Option.map_some, Option.getD_some]
                rfl
              linarith
      obtain ⟨w, hw_opt, _, hw_lin⟩ := hw_some
      let u : List ℚ := psdSepVecU m k P w
      obtain ⟨hu_len, hu_k, hu_P, hu_out⟩ := toVec_psdSepU_apply hk P hP_nodup hP_lt_k w
      set uVec : Fin m → ℝ := toVec m u
      have hinj_idxP : Function.Injective idxP := fun r s hrs =>
        (List.nodup_iff_injective_getElem.mp hP_nodup) (congrArg Fin.val hrs)
      have h_uVec : uVec =
          Pi.single ⟨k, hk⟩ (1 : ℝ) -
            ∑ r : Fin P.length, (w.getD r.val 0 : ℝ) • Pi.single (idxP r) (1 : ℝ) := by
        ext j
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj_eq
          have hneq : ∀ r : Fin P.length, (⟨k, hk⟩ : Fin m) ≠ idxP r := fun r h =>
            (hP_lt_k _ (List.getElem_mem r.isLt)).ne (congrArg Fin.val h).symm
          have hu_k' : uVec ⟨k, hk⟩ = 1 := hu_k
          simp [hu_k', hneq]
        · have hj_ne : j ≠ ⟨k, hk⟩ := fun h => hjk (congrArg Fin.val h)
          by_cases hjP : j.val ∈ P
          · obtain ⟨r, hr1, hr2⟩ := List.mem_iff_getElem.mp hjP
            let rFin : Fin P.length := ⟨r, hr1⟩
            have hj_eq : idxP rFin = j := Fin.ext hr2
            have hsum : (∑ s : Fin P.length,
                (w.getD s.val 0 : ℝ) * (if j = idxP s then (1 : ℝ) else 0)) =
                (w.getD rFin.val 0 : ℝ) := by
              rw [Finset.sum_eq_single rFin]
              · simp [hj_eq]
              · intro s _ hsr
                have hne : j ≠ idxP s := fun h => hsr (hinj_idxP (hj_eq.trans h)).symm
                simp [hne]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ rFin))
            have hu_r : uVec j = -(w.getD rFin.val 0 : ℝ) := by
              rw [← hj_eq]
              exact hu_P rFin (hP_lt_m _ (List.getElem_mem rFin.isLt))
            rw [hu_r, hsum, ite_eq_right_iff.mpr (fun h => absurd h hj_ne), zero_sub]
          · have hneq : ∀ r : Fin P.length, j ≠ idxP r := fun r h =>
              hjP (h ▸ List.getElem_mem r.isLt)
            have hu_j' : uVec j = 0 := hu_out j hjk hjP
            simp [hu_j', hj_ne, hneq]
      have h_dot_u : ∀ f : Fin m → ℝ, f ⬝ᵥ uVec =
          f ⟨k, hk⟩ - ∑ s : Fin P.length, (w.getD s.val 0 : ℝ) * f (idxP s) := by
        intro f
        rw [h_uVec, dotProduct_sub, dotProduct_sum]
        simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      set Mu : List ℚ := qMulVec m M.rows u
      have hMu_eq : toVec m Mu = MR *ᵥ uVec := toVec_qMulVec_tableMatR M u
      have hMu_P : ∀ r : Fin P.length, (MR *ᵥ uVec) (idxP r) = 0 := by
        intro r
        change MR (idxP r) ⬝ᵥ uVec = 0
        rw [h_dot_u (MR (idxP r))]
        have hsum : (∑ s : Fin P.length, (w.getD s.val 0 : ℝ) * MR (idxP r) (idxP s)) =
            MR (idxP r) ⟨k, hk⟩ := by
          simpa [mul_comm] using hw_lin r
        linarith
      have h_uMu : uVec ⬝ᵥ (MR *ᵥ uVec) = (Mu.getD k 0 : ℝ) := by
        rw [dotProduct_comm, h_dot_u (MR *ᵥ uVec)]
        have hzero : (∑ s : Fin P.length, (w.getD s.val 0 : ℝ) * (MR *ᵥ uVec) (idxP s)) = 0 :=
          Finset.sum_eq_zero fun s _ => by rw [hMu_P s, mul_zero]
        have hMk : (MR *ᵥ uVec) ⟨k, hk⟩ = (Mu.getD k 0 : ℝ) := by
          rw [← hMu_eq, toVec_apply]
        linarith
      have hstep_eq : psdSepStep M st k =
          let s := Mu.getD k 0
          if s < 0 then (P, some u)
          else if 0 < s then (P ++ [k], none)
          else
            match (List.range m).find? fun j => decide (k < j ∧ Mu.getD j 0 ≠ 0) with
            | some j =>
                let rj := Mu.getD j 0
                let α := -(M.entry j j + 1) / (2 * rj)
                let v := (List.range m).map fun i =>
                  α * u.getD i 0 + (if i = j then (1 : ℚ) else 0)
                (P, some v)
            | none => (P, none) := by
        dsimp only [psdSepStep]
        rw [hst2]
        dsimp only
        rw [hw_opt]
        rfl
      rw [hstep_eq]
      dsimp only
      set s := Mu.getD k 0
      by_cases hs_lt : s < 0
      · simp only [hs_lt, ↓reduceIte, PsdSepInv]
        exact ⟨hu_len, by rw [h_uMu]; exact_mod_cast hs_lt⟩
      · have hs_ge : 0 ≤ s := not_lt.mp hs_lt
        by_cases hs_gt : 0 < s
        · have hbranch :
              (if s < 0 then (P, some u)
               else if 0 < s then (P ++ [k], none)
               else psdSepZeroBranch M P k u Mu) = (P ++ [k], none) := by
            simp only [hs_lt, hs_gt, ↓reduceIte]
          change PsdSepInv M (k + 1)
            (if s < 0 then (P, some u)
             else if 0 < s then (P ++ [k], none)
             else psdSepZeroBranch M P k u Mu)
          rw [hbranch]
          dsimp only [PsdSepInv]
          let P' := P ++ [k]
          have hP'_nodup : P'.Nodup :=
            List.nodup_append.mpr ⟨hP_nodup, List.nodup_singleton k, fun p hp q hq => by
              simp only [List.mem_singleton] at hq
              subst hq
              exact (hP_lt_k p hp).ne⟩
          have hP'_lt : ∀ p ∈ P', p < k + 1 := fun p hp => by
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact Nat.lt_succ_of_lt (hP_lt_k p hp)
            · exact Nat.lt_succ_self _
          refine ⟨hP'_nodup, hP'_lt, ?_, ?_⟩
          · intro hp'
            let idxP' : Fin P'.length → Fin m := fun r =>
              ⟨P'[r.val], hp' _ (List.getElem_mem r.isLt)⟩
            refine Matrix.posDef_iff_dotProduct_mulVec.mpr
              ⟨hMR_herm.submatrix idxP', fun c hc => ?_⟩
            have hlenP' : P'.length = P.length + 1 := by simp [P']
            let eLen : Fin P'.length ≃ Fin (P.length + 1) := finCongr hlenP'
            let ck : ℝ := c (eLen.symm (Fin.last P.length))
            let d : Fin P.length → ℝ := fun r =>
              c (eLen.symm r.castSucc) + ck * (w.getD r.val 0 : ℝ)
            let ξ : Fin m → ℝ := ∑ r : Fin P'.length, c r • Pi.single (idxP' r) (1 : ℝ)
            let η : Fin m → ℝ := ∑ r : Fin P.length, d r • Pi.single (idxP r) (1 : ℝ)
            have hidx_cast : ∀ r : Fin P.length, idxP' (eLen.symm r.castSucc) = idxP r := by
              intro r
              ext
              simp [idxP', idxP, eLen, P']
            have hidx_last : idxP' (eLen.symm (Fin.last P.length)) = ⟨k, hk⟩ := by
              ext
              simp [idxP', eLen, P']
            have hquad_gen : ∀ {k' : ℕ} (idx : Fin k' → Fin m) (a : Fin k' → ℝ),
                a ⬝ᵥ ((MR.submatrix idx idx) *ᵥ a) =
                  (∑ r : Fin k', a r • Pi.single (idx r) (1 : ℝ)) ⬝ᵥ
                    (MR *ᵥ ∑ t : Fin k', a t • Pi.single (idx t) (1 : ℝ)) := by
              intro k' idx a
              have hdot_sum : ∀ (v : Fin m → ℝ),
                  (∑ r : Fin k', a r • Pi.single (idx r) (1 : ℝ)) ⬝ᵥ v =
                    ∑ r : Fin k', a r * v (idx r) := by
                intro v
                rw [sum_dotProduct]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
              rw [hdot_sum]
              simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              rw [show (∑ x : Fin m, MR (idx r) x *
                  (∑ t : Fin k', a t • Pi.single (idx t) (1 : ℝ)) x) =
                  (∑ t : Fin k', a t • Pi.single (idx t) (1 : ℝ)) ⬝ᵥ MR (idx r) from
                Finset.sum_congr rfl fun _ _ => mul_comm _ _]
              rw [hdot_sum]
              refine Finset.sum_congr rfl fun t _ => mul_comm _ _
            have hξ_quad : c ⬝ᵥ ((MR.submatrix idxP' idxP') *ᵥ c) = ξ ⬝ᵥ (MR *ᵥ ξ) :=
              hquad_gen idxP' c
            have hη_quad : d ⬝ᵥ ((MR.submatrix idxP idxP) *ᵥ d) = η ⬝ᵥ (MR *ᵥ η) :=
              hquad_gen idxP d
            have hξ_split : ξ = η + ck • uVec := by
              have hξ' : ξ = (∑ r : Fin P.length, c (eLen.symm r.castSucc) •
                  Pi.single (idxP r) (1 : ℝ)) + ck • Pi.single ⟨k, hk⟩ (1 : ℝ) := by
                dsimp only [ξ]
                rw [← eLen.symm.sum_comp, Fin.sum_univ_castSucc]
                simp only [hidx_cast, hidx_last, ck]
              rw [hξ', h_uVec]
              simp only [smul_sub, smul_sum, smul_smul, η, d, add_smul, Finset.sum_add_distrib]
              abel
            have hη_u : η ⬝ᵥ (MR *ᵥ uVec) = 0 := by
              simp only [η, sum_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
              exact Finset.sum_eq_zero fun r _ => by rw [hMu_P r, mul_zero, mul_zero]
            have hu_η : uVec ⬝ᵥ (MR *ᵥ η) = 0 := by
              rw [dotProduct_mulVec_symm hMR_herm, hη_u]
            have hquad_eq : ξ ⬝ᵥ (MR *ᵥ ξ) =
                η ⬝ᵥ (MR *ᵥ η) + ck ^ 2 * (uVec ⬝ᵥ (MR *ᵥ uVec)) := by
              simp only [hξ_split, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
                Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hη_u, hu_η]
              ring
            simp only [star_trivial]
            rw [hξ_quad, hquad_eq, ← hη_quad, h_uMu]
            by_cases hck : ck = 0
            · have hd_ne : d ≠ 0 := by
                intro hd0
                apply hc
                ext r
                have hcast : eLen r = Fin.last P.length ∨ ∃ s : Fin P.length, eLen r = s.castSucc :=
                  Fin.lastCases (Or.inl rfl) (fun s => Or.inr ⟨s, rfl⟩) (eLen r)
                rcases hcast with hlast | ⟨s, hs⟩
                · have hr_eq : r = eLen.symm (Fin.last P.length) := eLen.eq_symm_apply.2 hlast
                  rw [hr_eq]; exact hck
                · have hr_eq : r = eLen.symm s.castSucc := eLen.eq_symm_apply.2 hs
                  have hds := congrFun hd0 s
                  dsimp only [d, Pi.zero_apply] at hds
                  rw [hck, zero_mul, add_zero] at hds
                  rw [hr_eq]; exact hds
              have h1 := hP_pd.dotProduct_mulVec_pos hd_ne
              rw [hck, zero_pow (by norm_num), zero_mul, add_zero]
              exact h1
            · have h1 : 0 ≤ d ⬝ᵥ ((MR.submatrix idxP idxP) *ᵥ d) :=
                hP_pd.posSemidef.dotProduct_mulVec_nonneg d
              have h2 : 0 < ck ^ 2 * (s : ℝ) :=
                mul_pos (sq_pos_of_ne_zero hck) (by exact_mod_cast hs_gt)
              linarith
          · intro i hi
            by_cases hik : i.val < k
            · obtain ⟨y, z, hyz, hsupp, hker⟩ := hspan i hik
              refine ⟨y, z, hyz, fun j hj => hsupp j fun hmem =>
                hj (List.mem_append_left _ hmem), hker⟩
            · have hik_eq : i.val = k := Nat.eq_of_le_of_lt_succ (not_lt.mp hik) hi
              refine ⟨Pi.single i (1 : ℝ), 0, by simp, fun j hj => ?_, by simp⟩
              have hne : j ≠ i := fun h => by
                apply hj
                rw [h, hik_eq]
                exact List.mem_append_right _ (List.mem_singleton_self k)
              simp [hne]
        · have hs0 : s = 0 := le_antisymm (not_lt.mp hs_gt) hs_ge
          simp only [hs_lt, hs_gt, ↓reduceIte]
          cases hfind : (List.range m).find? fun j => decide (k < j ∧ Mu.getD j 0 ≠ 0) with
          | some j =>
              simp only [PsdSepInv]
              have hmem := List.mem_of_find?_eq_some hfind
              have hpred := List.find?_some hfind
              rw [List.mem_range] at hmem
              simp only [decide_eq_true_eq] at hpred
              obtain ⟨hkj, hrj_ne⟩ := hpred
              set rj : ℚ := Mu.getD j 0
              set α : ℚ := -(M.entry j j + 1) / (2 * rj)
              let v : List ℚ := (List.range m).map fun i =>
                α * u.getD i 0 + (if i = j then (1 : ℚ) else 0)
              have hv_len : v.length = m := by simp [v]
              refine ⟨hv_len, ?_⟩
              let jFin : Fin m := ⟨j, hmem⟩
              have hv_eq : toVec m v = (α : ℝ) • uVec + Pi.single jFin (1 : ℝ) := by
                ext i
                rw [toVec_apply]
                simp only [v, getD_map_range_oracle _ _ _ i.isLt, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Pi.single_apply]
                by_cases hij : i = jFin
                · subst hij
                  simp [jFin, uVec, toVec_apply]
                · have hij' : i.val ≠ j := fun h => hij (Fin.ext h)
                  simp [hij, hij', uVec, toVec_apply]
              have hu_j : (MR *ᵥ uVec) jFin = (rj : ℝ) := by
                rw [← hMu_eq, toVec_apply]
              have h_ej_u : Pi.single jFin (1 : ℝ) ⬝ᵥ (MR *ᵥ uVec) = (rj : ℝ) := by
                simp [single_dotProduct, hu_j]
              have h_u_ej : uVec ⬝ᵥ (MR *ᵥ Pi.single jFin (1 : ℝ)) = (rj : ℝ) := by
                rw [dotProduct_mulVec_symm hMR_herm, h_ej_u]
              have h_ej_ej : Pi.single jFin (1 : ℝ) ⬝ᵥ (MR *ᵥ Pi.single jFin (1 : ℝ)) =
                  (M.entry j j : ℝ) := by
                simp [single_dotProduct, Matrix.mulVec_single, Matrix.col_apply, jFin]
                rfl
              have hu_s0 : uVec ⬝ᵥ (MR *ᵥ uVec) = 0 := by
                rw [h_uMu, hs0, Rat.cast_zero]
              have hquad_v : toVec m v ⬝ᵥ (MR *ᵥ toVec m v) = -1 := by
                rw [hv_eq]
                simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add,
                  Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
                  hu_s0, h_u_ej, h_ej_u, h_ej_ej]
                have h2rj : (2 : ℝ) * (rj : ℝ) ≠ 0 :=
                  mul_ne_zero two_ne_zero (by exact_mod_cast hrj_ne)
                have hα_real : (α : ℝ) = -((M.entry j j : ℝ) + 1) / (2 * (rj : ℝ)) := by
                  dsimp only [α]
                  push_cast
                  rfl
                rw [hα_real]
                field_simp [h2rj]
                ring
              rw [hquad_v]
              norm_num
          | none =>
              simp only [PsdSepInv]
              have hMu_zero : MR *ᵥ uVec = 0 := by
                ext i
                rw [Pi.zero_apply]
                rcases lt_trichotomy i.val k with hik | hik | hki
                · obtain ⟨y, z, hyz, hsupp, hker⟩ := hspan i hik
                  have h1 : (MR *ᵥ uVec) i = Pi.single i (1 : ℝ) ⬝ᵥ (MR *ᵥ uVec) := by
                    simp [single_dotProduct]
                  rw [h1, hyz, add_dotProduct]
                  have hy_zero : y ⬝ᵥ (MR *ᵥ uVec) = 0 := by
                    rw [dotProduct]
                    refine Finset.sum_eq_zero fun t _ => ?_
                    by_cases htP : t.val ∈ P
                    · obtain ⟨r, hr1, hr2⟩ := List.mem_iff_getElem.mp htP
                      have ht_eq : idxP ⟨r, hr1⟩ = t := Fin.ext hr2
                      rw [← ht_eq, hMu_P ⟨r, hr1⟩, mul_zero]
                    · rw [hsupp t htP, zero_mul]
                  have hz_zero : z ⬝ᵥ (MR *ᵥ uVec) = 0 := by
                    rw [dotProduct_mulVec_symm hMR_herm, hker, dotProduct_zero]
                  rw [hy_zero, hz_zero, add_zero]
                · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik
                  rw [hi_eq, ← hMu_eq, toVec_apply]
                  exact_mod_cast hs0
                · have hnone := List.find?_eq_none.mp hfind i.val (List.mem_range.mpr i.isLt)
                  simp only [decide_eq_true_eq, not_and, Classical.not_not] at hnone
                  have hMu_i : Mu.getD i.val 0 = 0 := hnone hki
                  rw [← hMu_eq, toVec_apply]
                  exact_mod_cast hMu_i
              refine ⟨hP_nodup, fun p hp => Nat.lt_succ_of_lt (hP_lt_k p hp), hP_pd_all,
                fun i hi => ?_⟩
              by_cases hik : i.val < k
              · exact hspan i hik
              · have hi_eq : i = ⟨k, hk⟩ :=
                  Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hik) hi)
                refine ⟨Pi.single ⟨k, hk⟩ (1 : ℝ) - uVec, uVec, by rw [hi_eq]; ring,
                  fun j hj => ?_, hMu_zero⟩
                have hneq : ∀ r : Fin P.length, j ≠ idxP r := fun r h =>
                  hj (h ▸ List.getElem_mem r.isLt)
                simp [h_uVec, hneq]

/-- Soundness and completeness of `psdSep` on any symmetric square `RatTable` `M`. -/
theorem psdSep_spec (M : RatTable)
    (hsym : ∀ i j : Fin M.numRows, M.entry i.val j.val = M.entry j.val i.val) :
    (psdSep M = none ↔ (tableMatR M).PosSemidef) ∧
    (∀ v : List ℚ, psdSep M = some v →
      v.length = M.numRows ∧
      toVec M.numRows v ⬝ᵥ (tableMatR M *ᵥ toVec M.numRows v) < 0) := by
  set m := M.numRows
  set MR := tableMatR M
  have hMR_herm : MR.IsHermitian := tableMatR_isHermitian M hsym
  have hinv_k : ∀ k ≤ m,
      PsdSepInv M k (((List.range m).take k).foldl (psdSepStep M) ([], none)) := by
    intro k hk
    induction k with
    | zero =>
        simp only [List.take_zero, List.foldl_nil, PsdSepInv, List.nodup_nil,
          List.not_mem_nil, false_implies, forall_const, true_and]
        refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        intro _
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hMR_herm.submatrix _, fun x hx => ?_⟩
        exact False.elim (hx (funext fun r => Fin.elim0 r))
    | succ k ih =>
        have hk_lt : k < m := hk
        have htake : (List.range m).take (k + 1) = (List.range m).take k ++ [k] := by
          rw [List.take_add_one, List.getElem?_range hk_lt, Option.toList_some]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact psdSepStep_inv M hsym k hk_lt _ (ih hk_lt.le)
  have hinv_m := hinv_k m le_rfl
  rw [show (List.range m).take m = List.range m by simp] at hinv_m
  set st := (List.range m).foldl (psdSepStep M) ([], none)
  have hsome : ∀ v : List ℚ, psdSep M = some v →
      v.length = m ∧ toVec m v ⬝ᵥ (MR *ᵥ toVec m v) < 0 := by
    intro v hv
    have hst2 : st.2 = some v := hv
    simpa only [PsdSepInv, hst2] using hinv_m
  have hnone_iff : psdSep M = none ↔ MR.PosSemidef := by
    constructor
    · intro hnone
      have hst2 : st.2 = none := hnone
      simp only [PsdSepInv, hst2] at hinv_m
      obtain ⟨hP_nodup, hP_lt, hP_pd_all, hspan⟩ := hinv_m
      let idxP : Fin st.1.length → Fin m := fun r =>
        ⟨st.1[r.val], hP_lt _ (List.getElem_mem r.isLt)⟩
      have hP_pd : (MR.submatrix idxP idxP).PosDef := hP_pd_all hP_lt
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hMR_herm, fun x => ?_⟩
      choose y z hyz hsupp hker using fun i : Fin m => hspan i i.isLt
      let Y : Fin m → ℝ := ∑ i : Fin m, x i • y i
      let Z : Fin m → ℝ := ∑ i : Fin m, x i • z i
      have hx_eq : x = Y + Z := by
        calc x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
              ext j; simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ i : Fin m, x i • (y i + z i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hyz i]
          _ = Y + Z := by
              simp only [Y, Z, smul_add, Finset.sum_add_distrib]
      have hMZ : MR *ᵥ Z = 0 := by
        simp only [Z, Matrix.mulVec_sum, Matrix.mulVec_smul]
        exact Finset.sum_eq_zero fun i _ => by rw [hker i, smul_zero]
      have hY_supp : ∀ j : Fin m, j.val ∉ st.1 → Y j = 0 := by
        intro j hj
        simp only [Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ => by rw [hsupp i j hj, mul_zero]
      have hY_quad : x ⬝ᵥ (MR *ᵥ x) = Y ⬝ᵥ (MR *ᵥ Y) := by
        have hZY : Z ⬝ᵥ (MR *ᵥ Y) = 0 := by
          rw [dotProduct_mulVec_symm hMR_herm, hMZ, dotProduct_zero]
        rw [hx_eq, add_dotProduct, Matrix.mulVec_add, dotProduct_add, dotProduct_add]
        simp only [hMZ, dotProduct_zero, hZY, add_zero]
      let cP : Fin st.1.length → ℝ := fun r => Y (idxP r)
      have hY_eq : Y ⬝ᵥ (MR *ᵥ Y) = cP ⬝ᵥ ((MR.submatrix idxP idxP) *ᵥ cP) := by
        have hinj : Function.Injective idxP := fun r s hrs =>
          (List.nodup_iff_injective_getElem.mp hP_nodup) (congrArg Fin.val hrs)
        have hY_sum : ∀ f : Fin m → ℝ, Y ⬝ᵥ f = ∑ r : Fin st.1.length, cP r * f (idxP r) := by
          intro f
          rw [dotProduct]
          have hsub : Finset.univ.image idxP ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
          · intro j _ hj
            have hj_not : j.val ∉ st.1 := by
              intro hmem
              obtain ⟨r, hr1, hr2⟩ := List.mem_iff_getElem.mp hmem
              exact hj (Finset.mem_image.mpr ⟨⟨r, hr1⟩, Finset.mem_univ _, Fin.ext hr2⟩)
            rw [hY_supp j hj_not, zero_mul]
        rw [hY_sum (MR *ᵥ Y)]
        simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        change MR (idxP r) ⬝ᵥ Y = _
        rw [dotProduct_comm, hY_sum (MR (idxP r))]
        refine Finset.sum_congr rfl fun s _ => mul_comm _ _
      simp only [star_trivial]
      rw [hY_quad, hY_eq]
      exact hP_pd.posSemidef.dotProduct_mulVec_nonneg cP
    · intro hpsd
      cases hres : psdSep M with
      | none => rfl
      | some v =>
          have hneg := (hsome v hres).2
          have hnn := hpsd.dotProduct_mulVec_nonneg (toVec m v)
          simp only [star_trivial] at hnn
          linarith
  exact ⟨hnone_iff, hsome⟩

/-- Specialization of `psdSep_spec` to `realifyOfRatList d z` and
`(hermOfRatList d z).PosSemidef`. -/
theorem psdSep_realifyOfRatList_spec (d : ℕ) (z : List ℚ) :
    (psdSep (realifyOfRatList d z) = none ↔ (hermOfRatList d z).PosSemidef) ∧
    (∀ u : List ℚ, psdSep (realifyOfRatList d z) = some u →
      0 < toVec (sdpRealDim d) (psdCutVec d u) ⬝ᵥ toVec (sdpRealDim d) z) := by
  have hsym : ∀ i j : Fin (realifyOfRatList d z).numRows,
      (realifyOfRatList d z).entry i.val j.val =
        (realifyOfRatList d z).entry j.val i.val := by
    intro i j
    exact congrFun (congrFun (realifyOfRatList_isSymm d z) j) i
  obtain ⟨hnone, hsome⟩ := psdSep_spec (realifyOfRatList d z) hsym
  have hmat : tableMatR (realifyOfRatList d z) =
      (realifyOfRatList d z).toMatrix.map ((↑) : ℚ → ℝ) := by
    ext i j
    rfl
  rw [hmat, posSemidef_realifyOfRatList_iff] at hnone
  refine ⟨hnone, fun u hu => ?_⟩
  have hneg := (hsome u hu).2
  rw [hmat] at hneg
  exact toVec_psdCutVec_pos_of_neg_realify d z u hneg

end Papers.arxiv_2509_06360
