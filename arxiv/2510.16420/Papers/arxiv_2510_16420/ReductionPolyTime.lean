module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.ReductionCircuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Polynomial-Time Computability of the Pure `{H, TOF}` Reduction Circuit

This module proves `computableInPolyTime_reductionCircuitHTOF`: the map
`φ ↦ reductionCircuitHTOF φ` from CNF formulas (`encCNF`) to pure `{H, TOF}` circuits
(`HTOFCircuit.enc`) is computable in deterministic polynomial time.
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

private theorem poly_htof_h {γ : Type} {encIn : γ ↪ List Bool} {t : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun c => HTOFGate.h (t c)) encIn HTOFGate.enc := by
  change ComputableInPolyTime
    (fun c => ((true, 0, 0, t c) : Bool × ℕ × ℕ × ℕ)) encIn
    (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
  fun_prop

private theorem poly_htof_tof {γ : Type} {encIn : γ ↪ List Bool} {c₁ c₂ t : γ → ℕ}
    (h1 : ComputableInPolyTime c₁ encIn encUnary)
    (h2 : ComputableInPolyTime c₂ encIn encUnary)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun c => HTOFGate.tof (c₁ c) (c₂ c) (t c)) encIn HTOFGate.enc := by
  change ComputableInPolyTime
    (fun c => ((false, c₁ c, c₂ c, t c) : Bool × ℕ × ℕ × ℕ)) encIn
    (encPair encBool (encPair encUnary (encPair encUnary encUnary)))
  fun_prop

private theorem poly_htofCircuit_mk {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → ℕ} {gs : γ → List HTOFGate}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hgs : ComputableInPolyTime gs encIn (encList HTOFGate.enc)) :
    ComputableInPolyTime (fun c => HTOFCircuit.mk (w c) (gs c)) encIn HTOFCircuit.enc := by
  change ComputableInPolyTime (fun c => (w c, gs c)) encIn
    (encPair encUnary (encList HTOFGate.enc))
  exact hw.prod hgs

private theorem poly_list_append {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l₁ l₂ : γ → List α}
    (h1 : ComputableInPolyTime l₁ encIn (encList encA))
    (h2 : ComputableInPolyTime l₂ encIn (encList encA)) :
    ComputableInPolyTime (fun c => l₁ c ++ l₂ c) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (h1.prod h2)

private theorem poly_singleton {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun c => [f c]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod (ComputableInPolyTime.const []))

private theorem poly_ite_prop {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {P : γ → Prop} [DecidablePred P] {f g : γ → α}
    (hP : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encA)
    (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x => if P x then f x else g x) encIn encA := by
  have h := ComputableInPolyTime.ite hP hf hg
  have hEq : (fun x => if decide (P x) = true then f x else g x) =
      (fun x => if P x then f x else g x) := by
    funext x; simp
  rwa [hEq] at h

private theorem poly_vDown {γ : Type} {encIn : γ ↪ List Bool} {cs anc : γ → List ℕ}
    (hcs : ComputableInPolyTime cs encIn (encList encUnary))
    (hanc : ComputableInPolyTime anc encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => vDown (cs x) (anc x)) encIn (encList HTOFGate.enc) := by
  simp_rw [vDown_def]
  have hlen : ComputableInPolyTime (fun x => (cs x).length - 3) encIn encUnary := by
    have h1 := (ComputableInPolyTime.length_list encUnary).comp hcs
    fun_prop
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hcs' := hcs.comp (ComputableInPolyTime.fst encIn encUnary)
  have hanc' := hanc.comp (ComputableInPolyTime.fst encIn encUnary)
  have hj := ComputableInPolyTime.snd encIn encUnary
  refine poly_htof_tof
    (ComputableInPolyTime.listGetDWithInput hcs'
      (by fun_prop : ComputableInPolyTime (fun p : γ × ℕ => p.2 + 2) (encPair encIn encUnary)
        encUnary) 0)
    (ComputableInPolyTime.listGetDWithInput hanc' hj 0)
    (ComputableInPolyTime.listGetDWithInput hanc'
      (by fun_prop : ComputableInPolyTime (fun p : γ × ℕ => p.2 + 1) (encPair encIn encUnary)
        encUnary) 0)

private theorem poly_vHalf {γ : Type} {encIn : γ ↪ List Bool} {cs anc : γ → List ℕ}
    (hcs : ComputableInPolyTime cs encIn (encList encUnary))
    (hanc : ComputableInPolyTime anc encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => vHalf (cs x) (anc x)) encIn (encList HTOFGate.enc) := by
  simp_rw [vHalf_def]
  have hd := poly_vDown hcs hanc
  have hbot : ComputableInPolyTime
      (fun x => HTOFGate.tof ((cs x).getD 0 0) ((cs x).getD 1 0) ((anc x).getD 0 0))
      encIn HTOFGate.enc :=
    poly_htof_tof
      (ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) 0)
      (ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 1) 0)
      (ComputableInPolyTime.listGetDWithInput hanc (ComputableInPolyTime.const 0) 0)
  exact poly_list_append
    (poly_list_append ((ComputableInPolyTime.listReverse HTOFGate.enc).comp hd)
      (poly_singleton hbot))
    hd

private theorem poly_mcxDirty {γ : Type} {encIn : γ ↪ List Bool}
    {cs anc : γ → List ℕ} {t : γ → ℕ}
    (hcs : ComputableInPolyTime cs encIn (encList encUnary))
    (ht : ComputableInPolyTime t encIn encUnary)
    (hanc : ComputableInPolyTime anc encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => mcxDirty (cs x) (t x) (anc x)) encIn (encList HTOFGate.enc) := by
  simp_rw [mcxDirty_def]
  have hlen : ComputableInPolyTime (fun x => (cs x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hcs
  have hcond2 : ComputableInPolyTime (fun x => decide ((cs x).length = 2)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 2)
  have hcond3 : ComputableInPolyTime (fun x => decide (3 ≤ (cs x).length)) encIn encBool := by
    have hsub : ComputableInPolyTime (fun x => 3 - (cs x).length) encIn encUnary := by fun_prop
    have h0 := ComputableInPolyTime.decide_eq' hsub (ComputableInPolyTime.const 0)
    have hEq : (fun x => decide (3 - (cs x).length = 0)) =
        (fun x => decide (3 ≤ (cs x).length)) := by
      funext x; rw [Bool.eq_iff_iff]; simp; omega
    rwa [hEq] at h0
  have hb2 : ComputableInPolyTime
      (fun x => [HTOFGate.tof ((cs x).getD 0 0) ((cs x).getD 1 0) (t x)])
      encIn (encList HTOFGate.enc) :=
    poly_singleton (poly_htof_tof
      (ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 0) 0)
      (ComputableInPolyTime.listGetDWithInput hcs (ComputableInPolyTime.const 1) 0) ht)
  have htop : ComputableInPolyTime
      (fun x => [HTOFGate.tof ((cs x).getD ((cs x).length - 1) 0)
        ((anc x).getD ((cs x).length - 3) 0) (t x)]) encIn (encList HTOFGate.enc) :=
    poly_singleton (poly_htof_tof
      (ComputableInPolyTime.listGetDWithInput hcs
        (by fun_prop : ComputableInPolyTime (fun x => (cs x).length - 1) encIn encUnary) 0)
      (ComputableInPolyTime.listGetDWithInput hanc
        (by fun_prop : ComputableInPolyTime (fun x => (cs x).length - 3) encIn encUnary) 0) ht)
  have hvh := poly_vHalf hcs hanc
  have hb3 := poly_list_append (poly_list_append (poly_list_append htop hvh) htop) hvh
  exact poly_ite_prop hcond2 hb2 (poly_ite_prop hcond3 hb3 (ComputableInPolyTime.const []))

private theorem poly_monoPhaseOracle {γ : Type} {encIn : γ ↪ List Bool}
    {ws anc : γ → List ℕ}
    (hws : ComputableInPolyTime ws encIn (encList encUnary))
    (hanc : ComputableInPolyTime anc encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => monoPhaseOracle (ws x) (anc x)) encIn
      (encList HTOFGate.enc) := by
  have hEq : (fun x => monoPhaseOracle (ws x) (anc x)) =
      (fun x => if (ws x).isEmpty then []
        else [HTOFGate.h ((ws x).getD 0 0)] ++
          mcxDirty (ws x).tail ((ws x).getD 0 0) (anc x) ++ [HTOFGate.h ((ws x).getD 0 0)]) := by
    funext x; cases h : ws x <;> simp [monoPhaseOracle_nil, monoPhaseOracle_cons]
  rw [hEq]
  have hempty := (ComputableInPolyTime.listIsEmpty' encUnary).comp hws
  have hhd := ComputableInPolyTime.listGetDWithInput hws (ComputableInPolyTime.const 0) 0
  have htl := (ComputableInPolyTime.listTail encUnary).comp hws
  have hh := poly_singleton (poly_htof_h hhd)
  refine ComputableInPolyTime.ite hempty (ComputableInPolyTime.const [])
    (poly_list_append (poly_list_append hh (poly_mcxDirty htl hhd hanc)) hh)

private theorem poly_balPolyPhaseOracle {γ : Type} {encIn : γ ↪ List Bool}
    {o : γ → ℕ} {anc : γ → List ℕ}
    (ho : ComputableInPolyTime o encIn encUnary)
    (hanc : ComputableInPolyTime anc encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => balPolyPhaseOracle (o x) (anc x))
      encIn (encList HTOFGate.enc) := by
  simp_rw [balPolyPhaseOracle_def]
  refine ComputableInPolyTime.flatMapConst balPolyMonomials fun S _ => ?_
  have hws : ComputableInPolyTime (fun x => S.map (o x + ·)) encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapConst S fun i _ => ?_
    have hi : ComputableInPolyTime (fun _ : γ => i) encIn encUnary :=
      ComputableInPolyTime.const i
    fun_prop
  exact poly_monoPhaseOracle hws hanc

private theorem poly_isTautClause {γ : Type} {encIn : γ ↪ List Bool} {c : γ → Clause ℕ}
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => isTautClause (c x)) encIn encBool := by
  simp_rw [isTautClause_def]
  refine ComputableInPolyTime.anyWithInput hc ?_
  refine ComputableInPolyTime.anyWithInput
    (hc.comp (ComputableInPolyTime.fst encIn (encPair encNat encBool))) ?_
  let encP := encPair (encPair encIn (encPair encNat encBool)) (encPair encNat encBool)
  have h1 : ComputableInPolyTime (fun p : (γ × Literal ℕ) × Literal ℕ => p.1.2)
      encP (encPair encNat encBool) :=
    (ComputableInPolyTime.snd encIn (encPair encNat encBool)).comp
      (ComputableInPolyTime.fst (encPair encIn (encPair encNat encBool)) (encPair encNat encBool))
  have h2 : ComputableInPolyTime (fun p : (γ × Literal ℕ) × Literal ℕ => p.2)
      encP (encPair encNat encBool) :=
    ComputableInPolyTime.snd (encPair encIn (encPair encNat encBool)) (encPair encNat encBool)
  have hl1 := (ComputableInPolyTime.fst encNat encBool).comp h1
  have hl2 := (ComputableInPolyTime.snd encNat encBool).comp h1
  have hr1 := (ComputableInPolyTime.fst encNat encBool).comp h2
  have hr2 := (ComputableInPolyTime.snd encNat encBool).comp h2
  have hvar := ComputableInPolyTime.decide_eq' hl1 hr1
  have hpol := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hl2 hr2)
  have h := ComputableInPolyTime.bool_and' hvar hpol
  dsimp only [Function.comp_def] at h
  have hEq : (fun p : (γ × Literal ℕ) × Literal ℕ =>
      decide (p.1.2.1 = p.2.1) && !decide (p.1.2.2 = p.2.2)) =
      (fun p : (γ × Literal ℕ) × Literal ℕ => (p.1.2.1 == p.2.1) && (p.1.2.2 != p.2.2)) := by
    funext p
    rw [Bool.eq_iff_iff]
    simp [bne]
  rwa [hEq] at h

private theorem poly_dedupClause {γ : Type} {encIn : γ ↪ List Bool} {c : γ → Clause ℕ}
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun x => dedupClause (c x)) encIn
      (encList (encPair encNat encBool)) := by
  simp_rw [dedupClause_def]
  have hlen : ComputableInPolyTime (fun x => (c x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hc
  have hvars : ComputableInPolyTime (fun x => (c x).map Prod.fst) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput hc ((ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.snd encIn (encPair encNat encBool)))
  have hfilt : ComputableInPolyTime (fun x => (List.range (c x).length).filter fun i =>
      ((c x).map Prod.fst).idxOf ((c x).getD i (0, false)).1 == i) encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hlen) ?_
    have hget := ComputableInPolyTime.listGetDWithInput (fallback := (0, false))
      (hc.comp (ComputableInPolyTime.fst encIn encUnary)) (ComputableInPolyTime.snd encIn encUnary)
    have hv : ComputableInPolyTime (fun p : γ × ℕ => ((c p.1).getD p.2 (0, false)).1)
        (encPair encIn encUnary) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp hget
    have hidx : ComputableInPolyTime
        (fun p : γ × ℕ => ((c p.1).map Prod.fst).idxOf ((c p.1).getD p.2 (0, false)).1)
        (encPair encIn encUnary) encUnary :=
      (ComputableInPolyTime.idxOf encNat).comp
        ((hvars.comp (ComputableInPolyTime.fst encIn encUnary)).prod hv)
    exact ComputableInPolyTime.unary_beq' hidx (ComputableInPolyTime.snd encIn encUnary)
  exact ComputableInPolyTime.mapWithInput hfilt
    (ComputableInPolyTime.listGetDWithInput (fallback := (0, false))
      (hc.comp (ComputableInPolyTime.fst encIn encUnary)) (ComputableInPolyTime.snd encIn encUnary))

private theorem poly_clauseToggle {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {o t : γ → ℕ} {mcxAnc : γ → List ℕ} {c : γ → Clause ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (ho : ComputableInPolyTime o encIn encUnary)
    (hanc : ComputableInPolyTime mcxAnc encIn (encList encUnary))
    (hc : ComputableInPolyTime c encIn (encList (encPair encNat encBool)))
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => clauseToggle (φ x) (o x) (mcxAnc x) (c x) (t x))
      encIn (encList HTOFGate.enc) := by
  simp_rw [clauseToggle_def]
  have hvars : ComputableInPolyTime (fun x => (φ x).vars) encIn (encList encNat) :=
    (CNF.computableInPolyTime_vars encNat).comp hφ
  have hdc := poly_dedupClause hc
  have hdclen := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp hdc
  have hidxOf {δ : Type} {encD : δ ↪ List Bool} {f : δ → γ} {v : δ → ℕ}
      (hf : ComputableInPolyTime f encD encIn) (hv : ComputableInPolyTime v encD encNat) :
      ComputableInPolyTime (fun d => (φ (f d)).vars.idxOf (v d)) encD encUnary :=
    (ComputableInPolyTime.idxOf encNat).comp ((hvars.comp hf).prod hv)
  have htaut := poly_isTautClause hc
  have hb_taut : ComputableInPolyTime (fun x => [HTOFGate.tof (o x) (o x + 1) (t x)])
      encIn (encList HTOFGate.enc) :=
    poly_singleton (poly_htof_tof ho (by fun_prop) ht)
  have hlen0 : ComputableInPolyTime (fun x => decide ((dedupClause (c x)).length = 0))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' hdclen (ComputableInPolyTime.const 0)
  have hlen1 : ComputableInPolyTime (fun x => decide ((dedupClause (c x)).length = 1))
      encIn encBool :=
    ComputableInPolyTime.decide_eq' hdclen (ComputableInPolyTime.const 1)
  have hl0 := ComputableInPolyTime.listGetDWithInput (fallback := (0, false)) hdc
    (ComputableInPolyTime.const 0)
  have hw0 : ComputableInPolyTime
      (fun x => o x + 6 + (φ x).vars.idxOf ((dedupClause (c x)).getD 0 (0, false)).1)
      encIn encUnary := by
    have h1 := hidxOf ComputableInPolyTime.id'
      ((ComputableInPolyTime.fst encNat encBool).comp hl0)
    fun_prop
  have hl0_pol : ComputableInPolyTime (fun x => ((dedupClause (c x)).getD 0 (0, false)).2)
      encIn encBool := (ComputableInPolyTime.snd encNat encBool).comp hl0
  have hb1 : ComputableInPolyTime (fun x =>
      let l := (dedupClause (c x)).getD 0 (0, false)
      let w := o x + 6 + (φ x).vars.idxOf l.1
      if l.2 then [HTOFGate.tof (o x) w (t x)]
      else [HTOFGate.tof (o x) w (t x), HTOFGate.tof (o x) (o x + 1) (t x)])
      encIn (encList HTOFGate.enc) :=
    ComputableInPolyTime.ite hl0_pol
      (poly_singleton (poly_htof_tof ho hw0 ht))
      (poly_list_append (poly_singleton (poly_htof_tof ho hw0 ht)) hb_taut)
  have hflips : ComputableInPolyTime
      (fun x => ((dedupClause (c x)).filter (·.2)).map fun l =>
        HTOFGate.tof (o x) (o x + 1) (o x + 6 + (φ x).vars.idxOf l.1))
      encIn (encList HTOFGate.enc) := by
    have hpred : ComputableInPolyTime (fun p : γ × Literal ℕ => p.2.2)
        (encPair encIn (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.snd encNat encBool).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encBool))
    have hpos : ComputableInPolyTime (fun x => (dedupClause (c x)).filter (·.2))
        encIn (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.filterWithInput hdc hpred
    have ho' := ho.comp (ComputableInPolyTime.fst encIn (encPair encNat encBool))
    have hix := hidxOf (ComputableInPolyTime.fst encIn (encPair encNat encBool))
      ((ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encBool)))
    refine ComputableInPolyTime.mapWithInput hpos (poly_htof_tof ho'
      (by fun_prop : ComputableInPolyTime (fun p : γ × Literal ℕ => o p.1 + 1)
        (encPair encIn (encPair encNat encBool)) encUnary)
      (by fun_prop : ComputableInPolyTime
        (fun p : γ × Literal ℕ => o p.1 + 6 + (φ p.1).vars.idxOf p.2.1)
        (encPair encIn (encPair encNat encBool)) encUnary))
  have hws : ComputableInPolyTime
      (fun x => (dedupClause (c x)).map fun l => o x + 6 + (φ x).vars.idxOf l.1)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput hdc ?_
    have ho' := ho.comp (ComputableInPolyTime.fst encIn (encPair encNat encBool))
    have hix := hidxOf (ComputableInPolyTime.fst encIn (encPair encNat encBool))
      ((ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encBool)))
    fun_prop
  have hb2 := poly_list_append
    (poly_list_append (poly_list_append hflips (poly_mcxDirty hws ht hanc)) hflips) hb_taut
  exact ComputableInPolyTime.ite htaut hb_taut
    (poly_ite_prop hlen0 (ComputableInPolyTime.const [])
      (poly_ite_prop hlen1 hb1 hb2))

private theorem poly_ceilLog2 {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => ceilLog2 (m x)) encIn encUnary := by
  simp_rw [ceilLog2_def]
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hpow : ComputableInPolyTime (fun p : γ × ℕ => 2 ^ p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd _ _)
  have hm_bin : ComputableInPolyTime (fun p : γ × ℕ => m p.1) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hm.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.binary_lt' hpow hm_bin

private theorem poly_pow2Unary {γ : Type} {encIn : γ ↪ List Bool} {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => pow2Unary (m x)) encIn encUnary := by
  simp_rw [pow2Unary_def]
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hpow : ComputableInPolyTime (fun p : γ × ℕ => 2 ^ ceilLog2 (m p.1))
      (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      ((poly_ceilLog2 hm).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.binary_lt' hj hpow

private theorem poly_pow4Unary {γ : Type} {encIn : γ ↪ List Bool} {p2 r : γ → ℕ}
    (hp2 : ComputableInPolyTime p2 encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => pow4Unary (p2 x) (r x)) encIn encUnary := by
  simp_rw [pow4Unary_def]
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have h2r : ComputableInPolyTime (fun p : γ × ℕ => 2 * r p.1)
      (encPair encIn encUnary) encUnary := by
    have := hr.comp (ComputableInPolyTime.fst encIn encUnary); fun_prop
  have hpow : ComputableInPolyTime (fun p : γ × ℕ => 2 ^ (2 * r p.1))
      (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp h2r
  exact ComputableInPolyTime.binary_lt' hj hpow

private theorem poly_pow2OfKUnary {γ : Type} {encIn : γ ↪ List Bool} {p2 k : γ → ℕ}
    (hp2 : ComputableInPolyTime p2 encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => pow2OfKUnary (p2 x) (k x)) encIn encUnary := by
  simp_rw [pow2OfKUnary_def]
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hpow : ComputableInPolyTime (fun p : γ × ℕ => 2 ^ k p.1)
      (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (hk.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.binary_lt' hj hpow

private theorem poly_leafAtUnary {γ : Type} {encIn : γ ↪ List Bool} {s p2 d k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp2 : ComputableInPolyTime p2 encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => leafAtUnary (s x) (p2 x) (d x) (k x)) encIn encUnary := by
  have hbin : ComputableInPolyTime (fun x => leafAtBin (s x) (p2 x) (d x) (k x)) encIn encNat := by
    simp_rw [leafAtBin_def]
    refine ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_)
    have hs' := hs.comp (ComputableInPolyTime.fst encIn encUnary)
    have hp2' := hp2.comp (ComputableInPolyTime.fst encIn encUnary)
    have hd' := hd.comp (ComputableInPolyTime.fst encIn encUnary)
    have hk' := hk.comp (ComputableInPolyTime.fst encIn encUnary)
    have hj' := ComputableInPolyTime.snd encIn encUnary
    have hpow4 := poly_pow4Unary hp2' (by fun_prop : ComputableInPolyTime
      (fun p : γ × ℕ => d p.1 - 1 - p.2) (encPair encIn encUnary) encUnary)
    have hbit_u : ComputableInPolyTime
        (fun p : γ × ℕ => (s p.1 / pow4Unary (p2 p.1) (d p.1 - 1 - p.2)) % 2)
        (encPair encIn encUnary) encUnary := by fun_prop
    have hbit_b := ComputableInPolyTime.unary_to_binary.comp hbit_u
    have hpow2_b := ComputableInPolyTime.binary_two_pow.comp
      (by fun_prop : ComputableInPolyTime (fun p : γ × ℕ => k p.1 - 1 - p.2)
        (encPair encIn encUnary) encUnary)
    exact ComputableInPolyTime.binary_mul.comp (hbit_b.prod hpow2_b)
  simp_rw [leafAtUnary_def]
  have hbound : ComputableInPolyTime (fun x => 2 * p2 x + 1) encIn encUnary := by fun_prop
  refine ComputableInPolyTime.countPWithInput (ComputableInPolyTime.range.comp hbound) ?_
  have hj := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
  exact ComputableInPolyTime.binary_lt' hj (hbin.comp (ComputableInPolyTime.fst encIn encUnary))

private theorem poly_nodeAtUnary {γ : Type} {encIn : γ ↪ List Bool} {s p2 d k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp2 : ComputableInPolyTime p2 encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => nodeAtUnary (s x) (p2 x) (d x) (k x)) encIn encUnary := by
  simp_rw [nodeAtUnary_def]
  have h1 := poly_pow2OfKUnary hp2 hk
  have h2 := poly_leafAtUnary hs hp2 hd hk
  fun_prop

private theorem poly_cnfToggleFlat {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {o ancStart : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (ho : ComputableInPolyTime o encIn encUnary)
    (hanc : ComputableInPolyTime ancStart encIn encUnary) :
    ComputableInPolyTime (fun x => cnfToggleFlat (φ x) (o x) (ancStart x))
      encIn (encList HTOFGate.enc) := by
  change ComputableInPolyTime (fun x =>
    treeFlat (fun i tgt =>
      if i < (φ x).length then clauseToggle (φ x) (o x) (oracleMcxAnc (φ x) (ancStart x))
        ((φ x).getD i []) tgt
      else [HTOFGate.tof (o x) (o x + 1) tgt])
      (oracleTreeBase (φ x) (ancStart x)) (ceilLog2 (φ x).length) (pow2Unary (φ x).length))
    encIn (encList HTOFGate.enc)
  simp_rw [treeFlat_def]
  have hlen : ComputableInPolyTime (fun x => (φ x).length) encIn encUnary :=
    CNF.computableInPolyTime_length hφ
  have hvlen : ComputableInPolyTime (fun x => (φ x).vars.length) encIn encUnary :=
    CNF.computableInPolyTime_vars_length hφ
  have hd := poly_ceilLog2 hlen
  have hp2 := poly_pow2Unary hlen
  have htb : ComputableInPolyTime (fun x => oracleTreeBase (φ x) (ancStart x)) encIn encUnary := by
    change ComputableInPolyTime (fun x => ancStart x + (φ x).vars.length) encIn encUnary; fun_prop
  have hmcxAnc : ComputableInPolyTime (fun x => oracleMcxAnc (φ x) (ancStart x))
      encIn (encList encUnary) := by
    change ComputableInPolyTime (fun x => (List.range (φ x).vars.length).map (ancStart x + ·))
      encIn (encList encUnary)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hvlen) ?_
    have h1 := hanc.comp (ComputableInPolyTime.fst encIn encUnary)
    have h2 := ComputableInPolyTime.snd encIn encUnary
    fun_prop
  have hsteps : ComputableInPolyTime (fun x => pow2Unary (φ x).length * pow2Unary (φ x).length)
      encIn encUnary := by fun_prop
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hsteps) ?_
  have hφ' := hφ.comp (ComputableInPolyTime.fst encIn encUnary)
  have ho' := ho.comp (ComputableInPolyTime.fst encIn encUnary)
  have hmcxAnc' := hmcxAnc.comp (ComputableInPolyTime.fst encIn encUnary)
  have htb' := htb.comp (ComputableInPolyTime.fst encIn encUnary)
  have hd' := hd.comp (ComputableInPolyTime.fst encIn encUnary)
  have hp2' := hp2.comp (ComputableInPolyTime.fst encIn encUnary)
  have hlen' := hlen.comp (ComputableInPolyTime.fst encIn encUnary)
  have hs' := ComputableInPolyTime.snd encIn encUnary
  have hpart1 : ComputableInPolyTime (fun p : γ × ℕ =>
      (List.range (ceilLog2 (φ p.1).length)).flatMap fun k =>
        let r := ceilLog2 (φ p.1).length - 1 - k
        let node := nodeAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length) k
        if p.2 % pow4Unary (pow2Unary (φ p.1).length) r = 0 then
          [HTOFGate.tof (oracleTreeBase (φ p.1) (ancStart p.1) + 2 * node)
            (oracleTreeBase (φ p.1) (ancStart p.1) + 2 * node + 1)
            (oracleTreeBase (φ p.1) (ancStart p.1) + node)]
        else []) (encPair encIn encUnary) (encList HTOFGate.enc) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd') ?_
    let encQ := encPair (encPair encIn encUnary) encUnary
    have htb'' := htb'.comp (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hd'' := hd'.comp (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hp2'' := hp2'.comp (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hs'' := hs'.comp (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary)
    have hk'' := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
    have hnode := poly_nodeAtUnary hs'' hp2'' hd'' hk''
    have hpow4 := poly_pow4Unary hp2'' (by fun_prop : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ => ceilLog2 (φ q.1.1).length - 1 - q.2) encQ encUnary)
    have hrem : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        q.1.2 % pow4Unary (pow2Unary (φ q.1.1).length)
          (ceilLog2 (φ q.1.1).length - 1 - q.2)) encQ encUnary := by fun_prop
    have hmod : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        decide (q.1.2 % pow4Unary (pow2Unary (φ q.1.1).length)
          (ceilLog2 (φ q.1.1).length - 1 - q.2) = 0)) encQ encBool :=
      ComputableInPolyTime.decide_eq' hrem (ComputableInPolyTime.const 0)
    have h2node : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        2 * nodeAtUnary q.1.2 (pow2Unary (φ q.1.1).length) (ceilLog2 (φ q.1.1).length) q.2)
        encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hnode)
    have hc1 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        oracleTreeBase (φ q.1.1) (ancStart q.1.1) +
          2 * nodeAtUnary q.1.2 (pow2Unary (φ q.1.1).length) (ceilLog2 (φ q.1.1).length) q.2)
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (htb''.prod h2node)
    have hc2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        oracleTreeBase (φ q.1.1) (ancStart q.1.1) +
          2 * nodeAtUnary q.1.2 (pow2Unary (φ q.1.1).length) (ceilLog2 (φ q.1.1).length) q.2 + 1)
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (hc1.prod (ComputableInPolyTime.const 1))
    have htg : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        oracleTreeBase (φ q.1.1) (ancStart q.1.1) +
          nodeAtUnary q.1.2 (pow2Unary (φ q.1.1).length) (ceilLog2 (φ q.1.1).length) q.2)
        encQ encUnary :=
      ComputableInPolyTime.unary_add.comp (htb''.prod hnode)
    exact poly_ite_prop hmod
      (poly_singleton (poly_htof_tof hc1 hc2 htg))
      (ComputableInPolyTime.const [])
  have hleafIdx : ComputableInPolyTime (fun p : γ × ℕ =>
      leafAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length)
        (ceilLog2 (φ p.1).length)) (encPair encIn encUnary) encUnary :=
    poly_leafAtUnary hs' hp2' hd' hd'
  have hnodeD : ComputableInPolyTime (fun p : γ × ℕ =>
      nodeAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length)
        (ceilLog2 (φ p.1).length)) (encPair encIn encUnary) encUnary :=
    poly_nodeAtUnary hs' hp2' hd' hd'
  have htgt : ComputableInPolyTime (fun p : γ × ℕ =>
      oracleTreeBase (φ p.1) (ancStart p.1) +
        nodeAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length)
          (ceilLog2 (φ p.1).length)) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp (htb'.prod hnodeD)
  have hlt_cond : ComputableInPolyTime (fun p : γ × ℕ =>
      decide (leafAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length)
        (ceilLog2 (φ p.1).length) < (φ p.1).length)) (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hleafIdx)
      (ComputableInPolyTime.unary_to_binary.comp hlen')
  have hclause : ComputableInPolyTime (fun p : γ × ℕ =>
      (φ p.1).getD (leafAtUnary p.2 (pow2Unary (φ p.1).length) (ceilLog2 (φ p.1).length)
        (ceilLog2 (φ p.1).length)) []) (encPair encIn encUnary)
      (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.listGetDWithInput (fallback := []) hφ' hleafIdx
  have ho1' : ComputableInPolyTime (fun p : γ × ℕ => o p.1 + 1)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp (ho'.prod (ComputableInPolyTime.const 1))
  have hpart2 := poly_ite_prop hlt_cond
    (poly_clauseToggle hφ' ho' hmcxAnc' hclause htgt)
    (poly_singleton (poly_htof_tof ho' ho1' htgt))
  exact poly_list_append hpart1 hpart2

private theorem poly_extendedPhaseOracle {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {o ancStart : γ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (ho : ComputableInPolyTime o encIn encUnary)
    (hanc : ComputableInPolyTime ancStart encIn encUnary) :
    ComputableInPolyTime (fun x => extendedPhaseOracle (φ x) (o x) (ancStart x))
      encIn (encList HTOFGate.enc) := by
  have hbalAnc : ComputableInPolyTime
      (fun x => [ancStart x, ancStart x + 1, ancStart x + 2, ancStart x + 3])
      encIn (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hanc.prod
      ((ComputableInPolyTime.cons encUnary).comp ((by fun_prop : ComputableInPolyTime
        (fun x => ancStart x + 1) encIn encUnary).prod
        ((ComputableInPolyTime.cons encUnary).comp ((by fun_prop : ComputableInPolyTime
          (fun x => ancStart x + 2) encIn encUnary).prod
          (poly_singleton (by fun_prop)))))))
  have hbal := poly_balPolyPhaseOracle ho hbalAnc
  have hvlen := CNF.computableInPolyTime_vars_length hφ
  have htb : ComputableInPolyTime (fun x => oracleTreeBase (φ x) (ancStart x)) encIn encUnary := by
    change ComputableInPolyTime (fun x => ancStart x + (φ x).vars.length) encIn encUnary; fun_prop
  have hroot : ComputableInPolyTime (fun x => oracleTreeBase (φ x) (ancStart x) + 1)
      encIn encUnary := by fun_prop
  have hctrls : ComputableInPolyTime
      (fun x => [o x, o x + 1, oracleTreeBase (φ x) (ancStart x) + 1])
      encIn (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (ho.prod
      ((ComputableInPolyTime.cons encUnary).comp ((by fun_prop : ComputableInPolyTime
        (fun x => o x + 1) encIn encUnary).prod (poly_singleton hroot))))
  have ho2 : ComputableInPolyTime (fun x => o x + 2) encIn encUnary := by fun_prop
  have hgate := poly_mcxDirty hctrls ho2 (poly_singleton (by fun_prop : ComputableInPolyTime
    (fun x => o x + 3) encIn encUnary))
  have hbody := poly_cnfToggleFlat hφ ho hanc
  have hh := poly_singleton (poly_htof_h ho2)
  exact poly_list_append hbal
    (poly_list_append (poly_list_append (poly_list_append (poly_list_append
      (poly_list_append hh hgate) hbody) hgate) hbody) hh)

private theorem poly_hadamardBlockHTOF {γ : Type} {encIn : γ ↪ List Bool} {o k : γ → ℕ}
    (ho : ComputableInPolyTime o encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => hadamardBlockHTOF (o x) (k x)) encIn (encList HTOFGate.enc) := by
  change ComputableInPolyTime (fun x => (List.range (k x)).map fun j => HTOFGate.h (o x + j))
    encIn (encList HTOFGate.enc)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk) ?_
  refine poly_htof_h ?_
  have h1 := ho.comp (ComputableInPolyTime.fst encIn encUnary)
  have h2 := ComputableInPolyTime.snd encIn encUnary
  fun_prop

private theorem poly_commutatorHTOF {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {o ancStart : γ → ℕ} {mcG mcK : γ → List HTOFGate}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (ho : ComputableInPolyTime o encIn encUnary)
    (hanc : ComputableInPolyTime ancStart encIn encUnary)
    (hG : ComputableInPolyTime mcG encIn (encList HTOFGate.enc))
    (hK : ComputableInPolyTime mcK encIn (encList HTOFGate.enc)) :
    ComputableInPolyTime (fun x => commutatorHTOF (φ x) (o x) (ancStart x) (mcG x) (mcK x))
      encIn (encList HTOFGate.enc) := by
  have hvlen := CNF.computableInPolyTime_vars_length hφ
  have hn : ComputableInPolyTime (fun x => nExt (φ x)) encIn encUnary := by
    change ComputableInPolyTime (fun x => 6 + (φ x).vars.length) encIn encUnary; fun_prop
  have hhad := poly_hadamardBlockHTOF ho hn
  have hor := poly_extendedPhaseOracle hφ ho hanc
  have hdj := poly_list_append (poly_list_append hhad hor) hhad
  have hq := poly_list_append (poly_list_append hdj hG) hdj
  exact poly_list_append (poly_list_append (poly_list_append hK hq) hK) hq

/-- The full pure `{H, TOF}` reduction circuit compiler `reductionCircuitHTOF` is computable in
polynomial time (`encCNF → HTOFCircuit.enc`). -/
theorem computableInPolyTime_reductionCircuitHTOF :
    ComputableInPolyTime reductionCircuitHTOF encCNF HTOFCircuit.enc := by
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length ComputableInPolyTime.id'
  have hvlen : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    CNF.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hn : ComputableInPolyTime nExt encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.const 6).prod hvlen)
  have hA : ComputableInPolyTime reductionActiveWidth encCNF encUnary := by
    have h1 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 3))
    have h2 := ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 4))
    exact ComputableInPolyTime.unary_add.comp (h1.prod h2)
  have hancW : ComputableInPolyTime oracleAncWidth encCNF encUnary := by
    have hp2 := poly_pow2Unary hlen
    have h2p2 := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hp2)
    have h1 := ComputableInPolyTime.unary_add.comp (hvlen.prod h2p2)
    exact ComputableInPolyTime.unary_add.comp (h1.prod (ComputableInPolyTime.const 4))
  have hW : ComputableInPolyTime reductionWidth encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hA.prod hancW)
  have hanc : ComputableInPolyTime blockMcxAnc encCNF (encList encUnary) := by
    change ComputableInPolyTime (fun φ : CNF ℕ => (List.range (nExt φ)).map
      (reductionActiveWidth φ + ·)) encCNF (encList encUnary)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    exact ComputableInPolyTime.unary_add.comp
      ((hA.comp (ComputableInPolyTime.fst encCNF encUnary)).prod
        (ComputableInPolyTime.snd encCNF encUnary))
  have hn1 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 1) encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 1))
  have hn2 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 2))
  have hsup : ComputableInPolyTime supBlockHTOF encCNF (encList HTOFGate.enc) := by
    have hctrls : ComputableInPolyTime (fun φ : CNF ℕ => List.range (nExt φ))
        encCNF (encList encUnary) := ComputableInPolyTime.range.comp hn
    have hG := poly_list_append (poly_list_append
      (poly_singleton (poly_htof_h hn))
      (poly_mcxDirty (poly_list_append hctrls (poly_singleton hn)) hn1 hanc))
      (poly_singleton (poly_htof_h hn))
    have hK := poly_mcxDirty (poly_list_append hctrls (poly_singleton hn1)) hn2 hanc
    exact poly_commutatorHTOF ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) hA hG hK
  have hna : ComputableInPolyTime naBlockHTOF encCNF (encList HTOFGate.enc) := by
    have ho : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 3) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (hn.prod (ComputableInPolyTime.const 3))
    have hctrls : ComputableInPolyTime (fun φ : CNF ℕ => (List.range (nExt φ)).map (nExt φ + 3 + ·))
        encCNF (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
      exact ComputableInPolyTime.unary_add.comp
        ((ho.comp (ComputableInPolyTime.fst encCNF encUnary)).prod
          (ComputableInPolyTime.snd encCNF encUnary))
    have ha0 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 3 + nExt φ) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (ho.prod hn)
    have ha1 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 3 + nExt φ + 1) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (ha0.prod (ComputableInPolyTime.const 1))
    have ha2 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 3 + nExt φ + 2) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (ha0.prod (ComputableInPolyTime.const 2))
    have ha3 : ComputableInPolyTime (fun φ : CNF ℕ => nExt φ + 3 + nExt φ + 3) encCNF encUnary :=
      ComputableInPolyTime.unary_add.comp (ha0.prod (ComputableInPolyTime.const 3))
    have hpair : ComputableInPolyTime
        (fun φ : CNF ℕ => [nExt φ + 3 + nExt φ, nExt φ + 3 + nExt φ + 1])
        encCNF (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp (ha0.prod (poly_singleton ha1))
    have hG := poly_mcxDirty (poly_list_append hctrls hpair) ha2 hanc
    have hK := poly_mcxDirty (poly_list_append hctrls (poly_singleton ha2)) ha3 hanc
    exact poly_commutatorHTOF ComputableInPolyTime.id' ho hA hG hK
  exact poly_htofCircuit_mk hW (poly_list_append hsup hna)

end Papers.arxiv_2510_16420
