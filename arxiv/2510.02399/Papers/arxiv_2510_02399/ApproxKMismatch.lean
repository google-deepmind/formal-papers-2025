module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02399.ShiftedOracle
public import Papers.arxiv_2510_02399.WeakSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate $k$-Mismatch Pattern Matching (Section 3 & Theorem `thm:approximate_epsilon`)

This module formalizes Algorithm 5 (`ApproxBoundedDistMatching`; `main.tex:828-842`),
Theorem `thm:approximate_epsilon` (`main.tex:806-863`), the identical Section 3 Main Theorem
(`main.tex:376-393`), and concrete non-degenerate joint non-vacuity witnesses for `arXiv:2510.02399`
unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2510_02399.substringDeciderCircuit`: coherent substring decider `Decider(j)`
  from Algorithm 5 (`main.tex:833-839`), computing `j + i` via `cleanReversible (carryLookaheadAdd)`
  and calling `ApproxBoundedHammingDecider` on `T[j..j+m)` and `P`.
- `Papers.arxiv_2510_02399.approxKMismatchCircuit`: Algorithm 5 (`ApproxBoundedDistMatching`),
  applying `weakSearchCircuit` to `substringDeciderCircuit`.

## Main results

- `Papers.arxiv_2510_02399.approxKMismatch`: Theorem `thm:approximate_epsilon`
  (`main.tex:806-824`) and the Section 3 Main Theorem (`main.tex:376-393`), proving both `≥ 2/3`
  probabilistic guarantees and the explicit `Õ(ε⁻¹ √(mn/k))` gate-level circuit size bound.
- `Papers.arxiv_2510_02399.approxKMismatch_nonvacuity_yes`,
  `Papers.arxiv_2510_02399.approxKMismatch_nonvacuity_no`,
  `Papers.arxiv_2510_02399.approxBoundedHammingDecider_nonvacuity`,
  `Papers.arxiv_2510_02399.weakSearch_nonvacuity`: concrete non-degenerate intended-domain
  witnesses inhabiting the main theorems.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Cslib.Circuits.Boolean Finset Real

/-! ### Coherent substring decider (`Decider(j)` in Algorithm 5) -/

private noncomputable def ctrlGroverStepOps {m w : ℕ} {Tag : Type*}
    (A : Circuit m) (ctrl : Fin w) (regA regAnc0 : Fin m ↪ Fin w)
    (ctrlSchiOps : List (QueryOp w Tag))
    (hrc : ∀ i, regA i ≠ ctrl) (hac : ∀ i, regAnc0 i ≠ ctrl)
    (hra : ∀ i j, regA i ≠ regAnc0 j) : List (QueryOp w Tag) :=
  ctrlSchiOps ++ QueryOp.ofElemCircuit ((circuitInv A).mapWires regA) ++
    QueryOp.ofElemCircuit (ctrlReflectZero ctrl regA regAnc0 hrc hac hra) ++
    QueryOp.ofElemCircuit (A.mapWires regA)

private noncomputable def subDeciderPreQftOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    List (QueryOp (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) Bool) :=
  let nWS := matchSearchBits n m; let nIdx := nextPow2Exp m; let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε; let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let regK_cnt : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans eCnt
  let regX_cnt : Fin nIdx ↪ Fin Wtot := (trialRegA p nIdx ancF).trans eCnt
  let regAnc0_cnt : Fin nIdx ↪ Fin Wtot := (trialRegAnc0 p nIdx ancF).trans eCnt
  have hrc (r : Fin p) (i : Fin nIdx) : regX_cnt i ≠ regK_cnt r := by
    intro h; have := congrArg Fin.val (eCnt.injective h); simp at this; omega
  have hac (r : Fin p) (i : Fin nIdx) : regAnc0_cnt i ≠ regK_cnt r := by
    intro h; have := congrArg Fin.val (eCnt.injective h); simp at this; omega
  have hra (i l : Fin nIdx) : regX_cnt i ≠ regAnc0_cnt l := by
    intro h; have := congrArg Fin.val (eCnt.injective h); simp at this; omega
  QueryOp.ofElemCircuit (hadamardLayer regK_cnt) ++
    QueryOp.ofElemCircuit ((uniformCircuit nIdx).mapWires regX_cnt) ++
    ((List.finRange p).flatMap fun r ↦
      QueryOp.repeatOp (2 ^ r.val)
        (ctrlGroverStepOps (uniformCircuit nIdx) (regK_cnt r) regX_cnt regAnc0_cnt
          (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r)
          (hrc r) (hac r) hra))

/-- Pre-QFT controlled Grover iteration stage of `substringDeciderCircuit`, running on `eCnt`
inside `Fin (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε)`. -/
private noncomputable def subDeciderPreQft {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  QueryOp.toCircuit (subDeciderPreQftOps (k := k) (ε := ε) hmn T' P')

private theorem subDeciderPreQft_eq {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    let nIdx := nextPow2Exp m; let p := deciderPhaseBits m k ε
    let eCnt := subDeciderCntEmb n m k wAlph ε
    let ancF := shiftedAncWidth nIdx (matchAddBits n m) wAlph
    let regK_cnt := (trialRegK p nIdx ancF).trans eCnt
    let regX_cnt := (trialRegA p nIdx ancF).trans eCnt
    let regAnc0_cnt := (trialRegAnc0 p nIdx ancF).trans eCnt
    have hrc : ∀ r i, regX_cnt i ≠ regK_cnt r := fun r i h ↦ by
      have := congrArg Fin.val (eCnt.injective h); simp at this; omega
    have hac : ∀ r i, regAnc0_cnt i ≠ regK_cnt r := fun r i h ↦ by
      have := congrArg Fin.val (eCnt.injective h); simp at this; omega
    have hra : ∀ i l, regX_cnt i ≠ regAnc0_cnt l := fun i l h ↦ by
      have := congrArg Fin.val (eCnt.injective h); simp at this; omega
    subDeciderPreQft (k := k) (ε := ε) hmn T' P' =
      hadamardLayer regK_cnt ++ (uniformCircuit nIdx).mapWires regX_cnt ++
        ((List.finRange p).flatMap fun r ↦ repeatCircuit (2 ^ r.val)
          (ctrlGroverStep (uniformCircuit nIdx) (regK_cnt r) regX_cnt regAnc0_cnt
            (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r) (hrc r) (hac r) hra)) := by
  simp only [subDeciderPreQft, subDeciderPreQftOps, ctrlGroverStepOps,
    QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit, QueryOp.toCircuit_flatMap,
    QueryOp.toCircuit_repeatOp, toCircuit_shiftedMismatchFullOracleOps]
  simp_rw [← repeatCircuit_eq, ← ctrlGroverStep_eq]

/-- Full coherent quantum counting stage inside `substringDeciderCircuit`. -/
private noncomputable def subDeciderCntFull {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  let nWS := matchSearchBits n m
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let regK_cnt : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans eCnt
  subDeciderPreQft (k := k) (ε := ε) hmn T' P' ++ (invQftCircuit p).mapWires regK_cnt

/-- Threshold-check stage inside `substringDeciderCircuit`. -/
private noncomputable def subDeciderThresh (n m k wAlph : ℕ) (ε : ℝ) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  let nWS := matchSearchBits n m
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let Wcnt := countWidth p nIdx ancF
  let eCore := subDeciderCoreEmb n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let eThreshAnc : Fin (threshAncWidth p) ↪ Fin Wtot :=
    (blockEmb (1 + Wcnt)
      (by
        dsimp only [Wcnt, p, nIdx, wAdd, ancF]
        rw [deciderCoreWidth_eq_add])).trans eCore
  let decBit : Fin Wtot := eCore (deciderCoreOutBit m k ancF ε)
  let regK : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans eCnt
  thresholdCheckCircuit (nextPow2 m) ((1 + ε / 2) * (k : ℝ)) regK decBit eThreshAnc
    (fun i l h ↦ by
      have := congrArg Fin.val (eCore.injective h)
      have hi : i.val < Wcnt := by
        dsimp only [Wcnt]; rw [countWidth_eq_trialWidth, trialWidth_eq_add]; omega
      simp at this; omega)
    (fun l h ↦ by
      have := congrArg Fin.val (eCore.injective h)
      simp [deciderCoreOutBit_val] at this; omega)

/-- **Coherent Substring Decider (`Decider(j)` in Algorithm 5, `main.tex:833-839`)**:
quantum circuit on `nWS + 1 + subDeciderAnc n m k wAlph ε` qubits that takes `j` in the first `nWS`
wires, computes `bValid := (j < n - m + 1)`, runs `ApproxBoundedHammingDecider(T[j..j+m), P, k, ε)`
using `shiftedMismatchFullOracle`, and writes `bValid ∧ decBit` onto wire `nWS`. -/
private noncomputable def subDeciderCheckValid (n m k wAlph : ℕ) (ε : ℝ) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  let nWS := matchSearchBits n m
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let eJ : Fin nWS ↪ Fin Wtot := blockEmb 0 (by unfold Wtot; omega)
  let eValConst : Fin nWS ↪ Fin Wtot :=
    blockEmb (nWS + 1) (by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega)
  let eValCmpA : Fin ((leCircuit nWS).size + 1) ↪ Fin Wtot :=
    blockEmb (nWS + 1 + nWS) (by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega)
  let bValid : Fin Wtot :=
    ⟨nWS + 1 + nWS + ((leCircuit nWS).size + 1),
      by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega⟩
  ltConstCircuit (n - m + 1) eJ eValConst bValid eValCmpA
    (fun i l h ↦ by have := congrArg Fin.val h; simp [eJ, eValConst] at this; omega)
    (fun i h ↦ by have := congrArg Fin.val h; simp [eJ, bValid] at this; omega)
    (fun i h ↦ by have := congrArg Fin.val h; simp [eValConst, bValid] at this; omega)
    (fun i l h ↦ by have := congrArg Fin.val h; simp [eJ, eValCmpA] at this; omega)
    (fun i l h ↦ by have := congrArg Fin.val h; simp [eValConst, eValCmpA] at this; omega)
    (fun l h ↦ by
      have := congrArg Fin.val h; dsimp only [bValid, eValCmpA, blockEmb_apply_val] at this; omega)

/-- Combined substring `k`-mismatch decider circuit validating `j ≤ n - m` before running
`approxBoundedHammingDecider` on `T'[j..j+m-1]` and `P'`. -/
noncomputable def substringDeciderCircuit {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  let nWS := matchSearchBits n m
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let outWire : Fin Wtot := ⟨nWS, by unfold Wtot; omega⟩
  let bValid : Fin Wtot :=
    ⟨nWS + 1 + nWS + ((leCircuit nWS).size + 1),
      by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega⟩
  let eCore := subDeciderCoreEmb n m k wAlph ε
  let decBit : Fin Wtot := eCore (deciderCoreOutBit m k ancF ε)
  let runCore : Circuit Wtot :=
    if m ≤ k then [placeNot decBit]
    else subDeciderCntFull (k := k) (ε := ε) hmn T' P' ++ subDeciderThresh n m k wAlph ε
  subDeciderCheckValid n m k wAlph ε ++ runCore ++
    [placeToffoli (a := bValid) (b := decBit) (c := outWire)
      (by intro h; have := congrArg Fin.val h
          dsimp only [bValid, decBit, eCore, nWS] at this
          rw [subDeciderCoreEmb_apply_val] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp only [bValid, outWire] at this; omega)
      (by intro h; have := congrArg Fin.val h
          dsimp only [decBit, eCore, outWire, nWS] at this
          rw [subDeciderCoreEmb_apply_val] at this; omega)]

/-- **Algorithm 5 (`ApproxBoundedDistMatching`, `main.tex:828-842`)**:
applies `weakSearchCircuit` to `substringDeciderCircuit`. -/
noncomputable def approxKMismatchCircuit {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (weakSearchWidth (matchSearchBits n m) (subDeciderAnc n m k wAlph ε)) :=
  weakSearchCircuit (matchSearchBits n m) (subDeciderAnc n m k wAlph ε)
    (substringDeciderCircuit hmn T' P')

private noncomputable def substringDeciderOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    List (QueryOp (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) Bool) :=
  let nWS := matchSearchBits n m; let nIdx := nextPow2Exp m; let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε; let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let outWire : Fin Wtot := ⟨nWS, by unfold Wtot; omega⟩
  let bValid : Fin Wtot :=
    ⟨nWS + 1 + nWS + ((leCircuit nWS).size + 1),
      by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega⟩
  let eCore := subDeciderCoreEmb n m k wAlph ε
  let decBit : Fin Wtot := eCore (deciderCoreOutBit m k ancF ε)
  let regK_cnt : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans (subDeciderCntEmb n m k wAlph ε)
  let runCore : List (QueryOp Wtot Bool) :=
    if m ≤ k then QueryOp.ofElemCircuit [placeNot decBit]
    else subDeciderPreQftOps (k := k) (ε := ε) hmn T' P' ++
      QueryOp.ofElemCircuit ((invQftCircuit p).mapWires regK_cnt) ++
      QueryOp.ofElemCircuit (subDeciderThresh n m k wAlph ε)
  QueryOp.ofElemCircuit (subDeciderCheckValid n m k wAlph ε) ++ runCore ++
    QueryOp.ofElemCircuit
      [placeToffoli (a := bValid) (b := decBit) (c := outWire)
        (by intro h; have := congrArg Fin.val h
            dsimp only [bValid, decBit, eCore, nWS] at this
            rw [subDeciderCoreEmb_apply_val] at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only [bValid, outWire] at this; omega)
        (by intro h; have := congrArg Fin.val h
            dsimp only [decBit, eCore, outWire, nWS] at this
            rw [subDeciderCoreEmb_apply_val] at this; omega)]

private theorem toCircuit_substringDeciderOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    QueryOp.toCircuit (substringDeciderOps (k := k) (ε := ε) hmn T' P') =
      substringDeciderCircuit (k := k) (ε := ε) hmn T' P' := by
  unfold substringDeciderOps substringDeciderCircuit
  by_cases hmk : m ≤ k <;>
    simp [hmk, QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit, subDeciderCntFull,
      subDeciderPreQft]

private theorem allElemOver_substringDeciderOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    QueryOp.AllElemOver ElementaryGateSet (substringDeciderOps (k := k) (ε := ε) hmn T' P') := by
  have hpre : QueryOp.AllElemOver ElementaryGateSet
      (subDeciderPreQftOps (k := k) (ε := ε) hmn T' P') := by
    unfold subDeciderPreQftOps ctrlGroverStepOps
    simp only [QueryOp.allElemOver_append, QueryOp.allElemOver_flatMap]
    refine ⟨⟨QueryOp.allElemOver_ofElemCircuit (isOver_hadamardLayer _),
      QueryOp.allElemOver_ofElemCircuit (isOver_mapWires (isOver_uniformCircuit _))⟩,
      fun r _ ↦ QueryOp.allElemOver_repeatOp _ ?_⟩
    simp only [QueryOp.allElemOver_append]
    exact ⟨⟨⟨allElemOver_shiftedMismatchFullOracleOps hmn T' P' r,
        QueryOp.allElemOver_ofElemCircuit (isOver_mapWires
          (isOver_circuitInv mem_elementaryGateSet_inv (isOver_uniformCircuit _)))⟩,
        QueryOp.allElemOver_ofElemCircuit (isOver_ctrlReflectZero _ _ _ _ _ _)⟩,
      QueryOp.allElemOver_ofElemCircuit (isOver_mapWires (isOver_uniformCircuit _))⟩
  unfold substringDeciderOps subDeciderCheckValid
  dsimp only; simp only [QueryOp.allElemOver_append]
  refine ⟨⟨QueryOp.allElemOver_ofElemCircuit (isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _),
    ?_⟩, QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
      simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.toffoli)⟩
  split_ifs
  · exact QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
      simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.not)
  · simp only [QueryOp.allElemOver_append]
    exact ⟨⟨hpre, QueryOp.allElemOver_ofElemCircuit (isOver_mapWires (isOver_invQftCircuit _))⟩,
      QueryOp.allElemOver_ofElemCircuit
        (by unfold subDeciderThresh; exact isOver_thresholdCheckCircuit _ _ _ _ _ _ _)⟩

private theorem allCallsSat_substringDeciderOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    QueryOp.AllCallsSat (fun tag sub ↦ if tag then IsXorQueryCall P' sub else IsXorQueryCall T' sub)
      (substringDeciderOps (k := k) (ε := ε) hmn T' P') := by
  have hpre : QueryOp.AllCallsSat
      (fun tag sub ↦ if tag then IsXorQueryCall P' sub else IsXorQueryCall T' sub)
      (subDeciderPreQftOps (k := k) (ε := ε) hmn T' P') := by
    unfold subDeciderPreQftOps ctrlGroverStepOps
    simp only [QueryOp.allCallsSat_append, QueryOp.allCallsSat_flatMap]
    refine ⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _, QueryOp.allCallsSat_ofElemCircuit _ _⟩,
      fun r _ ↦ QueryOp.allCallsSat_repeatOp _ ?_⟩
    simp only [QueryOp.allCallsSat_append]
    exact ⟨⟨⟨allCallsSat_shiftedMismatchFullOracleOps hmn T' P' r,
        QueryOp.allCallsSat_ofElemCircuit _ _⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩,
      QueryOp.allCallsSat_ofElemCircuit _ _⟩
  unfold substringDeciderOps; dsimp only; simp only [QueryOp.allCallsSat_append]
  refine ⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _, ?_⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩
  split_ifs
  · exact QueryOp.allCallsSat_ofElemCircuit _ _
  · simp only [QueryOp.allCallsSat_append]
    exact ⟨⟨hpre, QueryOp.allCallsSat_ofElemCircuit _ _⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩

private theorem callCount_substringDeciderOps {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) (b : Bool) :
    QueryOp.callCount b (substringDeciderOps (k := k) (ε := ε) hmn T' P') =
      if m ≤ k then 0 else 2 * (2 ^ deciderPhaseBits m k ε - 1) := by
  have hpre : QueryOp.callCount b (subDeciderPreQftOps (k := k) (ε := ε) hmn T' P') =
      2 * (2 ^ deciderPhaseBits m k ε - 1) := by
    rw [QueryOp.callCount_eq_callCountPred]
    unfold subDeciderPreQftOps ctrlGroverStepOps
    simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit,
      zero_add, add_zero, QueryOp.callCountPred_flatMap, QueryOp.callCountPred_repeatOp]
    have hmap :
        ((List.finRange (deciderPhaseBits m k ε)).map fun r ↦
          2 ^ r.val * QueryOp.callCountPred (fun t ↦ decide (t = b))
            (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r)) =
        (List.finRange (deciderPhaseBits m k ε)).map fun r ↦ 2 * 2 ^ r.val := by
      refine List.map_congr_left fun r _ ↦ ?_
      have hor := callCount_shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r b
      rw [QueryOp.callCount_eq_callCountPred] at hor
      rw [hor]; ring
    rw [hmap, ← List.ofFn_eq_map, List.sum_ofFn, ← mul_sum,
      Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
    congr 1
    have hgeom : ∀ t : ℕ, (∑ i ∈ range t, 2 ^ i) + 1 = 2 ^ t := fun t ↦ by
      induction t with | zero => simp | succ t ih => rw [sum_range_succ, pow_succ]; omega
    rw [← hgeom (deciderPhaseBits m k ε), Nat.add_sub_cancel]
  unfold substringDeciderOps; dsimp only
  rw [QueryOp.callCount_eq_callCountPred] at hpre ⊢
  simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit,
    zero_add, add_zero]
  split_ifs
  · simp [QueryOp.callCountPred_ofElemCircuit]
  · simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit, add_zero]
    exact hpre

/-! ### Exact slice evaluation of `subDeciderCntFull` and `substringDeciderCircuit` -/

/-- Helper: `subDeciderCntFull` on a basis state `ket x₁` with `j` in the first `nWS` wires and
all `eCnt` wires equal to `false` equals `embedKet eCnt x₁` of `countCircuit` on the fixed-`j`
inner oracle `shiftedMismatchInnerOracle`. -/
private theorem eval_subDeciderCntFull_ket {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (j : BitString (matchSearchBits n m))
    (x₁ : Fin (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) → Bool)
    (hx1_J : ∀ i, x₁ ⟨i.val, by omega⟩ = j i)
    (hx1_cnt : ∀ q, x₁ (subDeciderCntEmb n m k wAlph ε q) = false) :
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let p := deciderPhaseBits m k ε
    let ancF := shiftedAncWidth nIdx wAdd wAlph
    let eCnt := subDeciderCntEmb n m k wAlph ε
    let inner := shiftedMismatchInnerOracle (p := p) m (matchSearchBits_le_matchAddBits n m)
      (nextPow2Exp_le_matchAddBits hmn) T' P' j
    Circuit.eval (subDeciderCntFull (k := k) (ε := ε) hmn T' P') (ket x₁) =
      embedKet eCnt x₁ (Circuit.run (countCircuit inner) (zeroBits (countWidth p nIdx ancF))) := by
  intro nIdx wAdd p ancF eCnt inner
  let nWS := matchSearchBits n m
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  have hWS_add : nWS ≤ wAdd := matchSearchBits_le_matchAddBits n m
  have hIdx_add : nIdx ≤ wAdd := nextPow2Exp_le_matchAddBits hmn
  let Wcnt := countWidth p nIdx ancF
  let regK_cnt : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans eCnt
  let regX_cnt : Fin nIdx ↪ Fin Wtot := (trialRegA p nIdx ancF).trans eCnt
  let regAnc0_cnt : Fin nIdx ↪ Fin Wtot := (trialRegAnc0 p nIdx ancF).trans eCnt
  let f_j : BitString nIdx → Bool := fun z ↦
    let sumIdx : BitString wAdd :=
      (BitString.equivFin wAdd).symm
        ⟨((BitString.equivFin nWS j : ℕ) + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd,
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z)
  have hSf_in : ∀ (r : Fin p) (kb : Fin p → Bool) (z : Fin nIdx → Bool),
      Circuit.eval (inner r)
        (ket (glue (trialRegA p nIdx ancF) z
          (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt)))) =
      (if kb r && f_j z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p nIdx ancF) z
          (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt))) :=
    fun r kb z ↦ eval_shiftedMismatchInnerOracle_ket m hWS_add hIdx_add T' P' j r kb z
  have hglue_nest (kb : Fin p → Bool) (z : Fin nIdx → Bool) :
      glue regX_cnt z (glue regK_cnt kb x₁) =
        glue eCnt (glue (trialRegA p nIdx ancF) z
          (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt))) x₁ := by
    ext q
    by_cases hqe : ∃ l : Fin Wcnt, eCnt l = q
    · obtain ⟨l, rfl⟩ := hqe
      rw [glue_apply_emb eCnt]
      by_cases hqa : ∃ i : Fin nIdx, trialRegA p nIdx ancF i = l
      · obtain ⟨i, rfl⟩ := hqa
        change glue regX_cnt z (glue regK_cnt kb x₁) (regX_cnt i) = _
        rw [glue_apply_emb regX_cnt, glue_apply_emb (trialRegA p nIdx ancF)]
      · rw [glue_of_not regX_cnt _ _ (fun i hi ↦ hqa ⟨i, eCnt.injective hi⟩),
          glue_of_not (trialRegA p nIdx ancF) _ _ (forall_not_of_not_exists hqa)]
        by_cases hqk : ∃ r : Fin p, trialRegK p nIdx ancF r = l
        · obtain ⟨r, rfl⟩ := hqk
          change glue regK_cnt kb x₁ (regK_cnt r) = _
          rw [glue_apply_emb regK_cnt, glue_apply_emb (trialRegK p nIdx ancF)]
        · rw [glue_of_not regK_cnt _ _ (fun r hr ↦ hqk ⟨r, eCnt.injective hr⟩),
            glue_of_not (trialRegK p nIdx ancF) _ _ (forall_not_of_not_exists hqk),
            hx1_cnt l]
          rfl
    · rw [glue_of_not eCnt _ _ (forall_not_of_not_exists hqe),
        glue_of_not regX_cnt _ _ (fun i hi ↦ hqe ⟨trialRegA p nIdx ancF i, hi⟩),
        glue_of_not regK_cnt _ _ (fun r hr ↦ hqe ⟨trialRegK p nIdx ancF r, hr⟩)]
  have hembed_nest (kb : Fin p → Bool) (φ : Qubits nIdx) :
      embedKet regX_cnt (glue regK_cnt kb x₁) φ =
        embedKet eCnt x₁
          (embedKet (trialRegA p nIdx ancF)
            (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt)) φ) := by
    rw [embedKet_eq_sum, embedKet_eq_sum, embedKet_eq_sum]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [sum_eq_single (glue (trialRegA p nIdx ancF) z
      (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt)))]
    · simp only [↓reduceIte, hglue_nest kb z]
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (mem_univ _) h
  have hpre :
      Circuit.eval (subDeciderPreQft (k := k) (ε := ε) hmn T' P') (ket x₁) =
        embedKet eCnt x₁
          (Circuit.eval (qsearchTrialCircuit (uniformCircuit nIdx) inner)
            (ket (zeroBits Wcnt))) := by
    let Q := amplitudeAmpOp (Circuit.eval (uniformCircuit nIdx)) f_j
    let ψ₀ := Circuit.eval (uniformCircuit nIdx) (ket (zeroBits nIdx))
    have hpre_eval :
        Circuit.eval (subDeciderPreQft (k := k) (ε := ε) hmn T' P') (ket x₁) =
          (((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) •
            ∑ kb : Fin p → Bool,
              embedKet regX_cnt (glue regK_cnt kb x₁)
                ((Q ^ (BitString.equivFin p kb : ℕ)) ψ₀) := by
      rw [subDeciderPreQft_eq]
      rw [Circuit.eval_append, Circuit.eval_append,
        eval_hadamardLayer_ket_zero regK_cnt (fun i ↦ hx1_cnt (trialRegK p nIdx ancF i)),
        map_smul, map_sum, map_smul, map_sum]
      congr 1
      refine sum_congr rfl fun kb _ ↦ ?_
      have hcomp_zero : glue regK_cnt kb x₁ ∘ regX_cnt = zeroBits nIdx := by
        ext i
        rw [Function.comp_apply, glue_of_not regK_cnt _ _ (fun r hr ↦ by
          have := congrArg Fin.val (eCnt.injective hr)
          simp at this; omega)]
        exact hx1_cnt (trialRegA p nIdx ancF i)
      rw [eval_mapWires_ket, hcomp_zero]
      have hrc (r : Fin p) (i : Fin nIdx) : regX_cnt i ≠ regK_cnt r := by
        intro h; have := congrArg Fin.val (eCnt.injective h)
        simp at this; omega
      have hac (r : Fin p) (i : Fin nIdx) : regAnc0_cnt i ≠ regK_cnt r := by
        intro h; have := congrArg Fin.val (eCnt.injective h)
        simp at this; omega
      have hra (i l : Fin nIdx) : regX_cnt i ≠ regAnc0_cnt l := by
        intro h; have := congrArg Fin.val (eCnt.injective h)
        simp at this; omega
      have hstep (r : Fin p) (φ : Qubits nIdx) :
          Circuit.eval
            (ctrlGroverStep (uniformCircuit nIdx) (regK_cnt r) regX_cnt regAnc0_cnt
              (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r) (hrc r) (hac r) hra)
            (embedKet regX_cnt (glue regK_cnt kb x₁) φ) =
          embedKet regX_cnt (glue regK_cnt kb x₁) (if kb r then Q φ else φ) := by
        have hctrl : glue regK_cnt kb x₁ (regK_cnt r) = kb r := glue_apply_emb regK_cnt kb x₁ r
        have hanc0 : ∀ i, glue regK_cnt kb x₁ (regAnc0_cnt i) = false := fun i ↦ by
          rw [glue_of_not regK_cnt _ _ (fun l hl ↦ by
            have := congrArg Fin.val (eCnt.injective hl)
            simp at this; omega)]
          exact hx1_cnt (trialRegAnc0 p nIdx ancF i)
        have hSchi_full : ∀ z : Fin nIdx → Bool,
            Circuit.eval (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r)
              (ket (glue regX_cnt z (glue regK_cnt kb x₁))) =
            (if glue regK_cnt kb x₁ (regK_cnt r) && f_j z then (-1 : ℂ) else 1) •
              ket (glue regX_cnt z (glue regK_cnt kb x₁)) := by
          intro z
          rw [hctrl]
          refine eval_shiftedMismatchFullOracle_ket hmn T' P' r j z (kb r) _ ?_ ?_ ?_ ?_
          · intro i
            rw [glue_of_not regX_cnt _ _ (fun l hl ↦ by
                have := congrArg Fin.val hl
                dsimp only [regX_cnt, eCnt] at this
                rw [Function.Embedding.trans_apply, subDeciderCntEmb_apply_val] at this; omega),
              glue_of_not regK_cnt _ _ (fun l hl ↦ by
                have := congrArg Fin.val hl
                dsimp only [regK_cnt, eCnt] at this
                rw [Function.Embedding.trans_apply, subDeciderCntEmb_apply_val] at this; omega)]
            exact hx1_J i
          · exact glue_comp regX_cnt z _
          · rw [glue_of_not regX_cnt _ _ (fun i hi ↦ by
              have := congrArg Fin.val (eCnt.injective hi)
              simp at this; omega)]
            exact hctrl
          · intro a
            rw [glue_of_not regX_cnt _ _ (fun i hi ↦ by
                have := congrArg Fin.val (eCnt.injective hi)
                simp at this; omega),
              glue_of_not regK_cnt _ _ (fun l hl ↦ by
                have := congrArg Fin.val (eCnt.injective hl)
                simp at this; omega)]
            exact hx1_cnt (trialRegAncChi p nIdx ancF a)
        rw [eval_ctrlGroverStep (uniformCircuit nIdx) f_j (regK_cnt r) regX_cnt regAnc0_cnt
          (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r) (hrc r) (hac r) hra
          hanc0 hSchi_full φ, hctrl]
      have hrep (r : Fin p) (t : ℕ) (φ : Qubits nIdx) :
          Circuit.eval
            (repeatCircuit t
              (ctrlGroverStep (uniformCircuit nIdx) (regK_cnt r) regX_cnt regAnc0_cnt
                (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r) (hrc r) (hac r) hra))
            (embedKet regX_cnt (glue regK_cnt kb x₁) φ) =
          embedKet regX_cnt (glue regK_cnt kb x₁)
            ((Q ^ (if kb r then t else 0)) φ) := by
        rw [eval_repeatCircuit]
        induction t generalizing φ with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hstep]
          cases kb r
          · simp
          · simp only [↓reduceIte, pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
      have hprefix (t : ℕ) (ht : t ≤ p) :
          Circuit.eval
            (((List.finRange p).take t).flatMap fun r ↦
              repeatCircuit (2 ^ r.val)
                (ctrlGroverStep (uniformCircuit nIdx) (regK_cnt r) regX_cnt regAnc0_cnt
                  (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r)
                  (hrc r) (hac r) hra))
            (embedKet regX_cnt (glue regK_cnt kb x₁) ψ₀) =
          embedKet regX_cnt (glue regK_cnt kb x₁)
            ((Q ^ (∑ i ∈ range t, if h : i < p then (kb ⟨i, h⟩).toNat * 2 ^ i else 0)) ψ₀) := by
        induction t with
        | zero => simp
        | succ t ih =>
          let r0 : Fin p := ⟨t, ht⟩
          have htake : (List.finRange p).take (t + 1) = (List.finRange p).take t ++ [r0] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
            rfl
          rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append,
            ih (by omega), hrep, sum_range_succ,
            show (if h : t < p then (kb ⟨t, h⟩).toNat * 2 ^ t else 0) =
              (kb r0).toNat * 2 ^ t by simp [r0, show t < p by omega]]
          have hpow : (Q ^ (if kb r0 then 2 ^ r0.val else 0))
              ((Q ^ (∑ i ∈ range t, if h : i < p then (kb ⟨i, h⟩).toNat * 2 ^ i else 0)) ψ₀) =
              (Q ^ ((∑ i ∈ range t, if h : i < p then (kb ⟨i, h⟩).toNat * 2 ^ i else 0) +
                (kb r0).toNat * 2 ^ t)) ψ₀ := by
            rw [add_comm, pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply]
            congr 2; cases kb r0 <;> simp [r0]
          rw [hpow]
      have hfull := hprefix p le_rfl
      rw [List.take_of_length_le (by simp)] at hfull
      rw [hfull]
      congr 2
      rw [BitString.val_equivFin_eq_sum]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range
        (fun i ↦ if h : i < p then (kb ⟨i, h⟩).toNat * 2 ^ i else 0)]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    have hqt := eval_qsearchTrialCircuit_zero (uniformCircuit nIdx) f_j inner hSf_in
    have hembed_smul (c : ℂ) (φ : Qubits Wcnt) :
        embedKet eCnt x₁ (c • φ) = c • embedKet eCnt x₁ φ := by
      simp only [embedKet_eq_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul]
    have hembed_sum (g : (Fin p → Bool) → Qubits Wcnt) :
        embedKet eCnt x₁ (∑ kb, g kb) = ∑ kb, embedKet eCnt x₁ (g kb) := by
      simp only [embedKet_eq_sum, WithLp.ofLp_sum, Finset.sum_apply, sum_smul]
      rw [sum_comm]
    rw [hpre_eval]
    change _ = embedKet eCnt x₁
      ((qsearchTrialCircuit (uniformCircuit nIdx) inner).eval
        (ket (zeroBits (trialWidth p nIdx ancF))))
    rw [hqt, hembed_smul, hembed_sum]
    congr 1
    exact sum_congr rfl fun kb _ ↦ hembed_nest kb _
  unfold subDeciderCntFull
  rw [Circuit.eval_append, hpre, Circuit.run, countCircuit_eq_append, Circuit.eval_append]
  have hinv : (invQftCircuit p).mapWires regK_cnt =
      ((invQftCircuit p).mapWires (trialRegK p nIdx ancF)).mapWires eCnt :=
    (mapWires_mapWires ..).symm
  rw [hinv, eval_mapWires_embedKet]

/-- Exact `j`-slice evaluation of `substringDeciderCircuit`: leaves `j` untouched, sets `outWire`
to `0` with probability `1` when `n - m < j`, and achieves probability `≥ 9/10 ≥ 2/3` matching
`decide (F j = 1)` whenever `F j ∈ {0, 1}`. -/
private theorem substringDeciderCircuit_spec {α : Type*} [DecidableEq α] {n m k wAlph : ℕ} {ε : ℝ}
    (enc : α ↪ BitString wAlph) (T P : List α)
    (hT : T.length = n) (hP : P.length = m) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hε0 : 0 < ε) :
    let nWS := matchSearchBits n m
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let T' : BitString wAdd → BitString wAlph := fun z ↦
      if h : (BitString.equivFin wAdd z : ℕ) < n then enc (T[BitString.equivFin wAdd z]'(by omega))
      else zeroBits wAlph
    let P' : BitString nIdx → BitString wAlph := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < m then enc (P[BitString.equivFin nIdx z]'(by omega))
      else zeroBits wAlph
    let D := substringDeciderCircuit (k := k) (ε := ε) hmn T' P'
    let F : BitString nWS → Fin 3 := fun j ↦
      let jv := (BitString.equivFin nWS j : ℕ)
      @ite _ (n - m < jv ∨ ¬IsRMismatch (substring T jv (jv + m)) P ((1 + ε) * (k : ℝ)))
        (Classical.propDecidable _) 0
        (if hammingDistance (substring T jv (jv + m)) P ≤ k then 1 else 2)
    ∀ j : BitString nWS, F j = 0 ∨ F j = 1 →
      (2 / 3 : ℝ) ≤
        measureProb (Circuit.run D (deciderBasis nWS (subDeciderAnc n m k wAlph ε) j false))
        (univ.filter fun w ↦
          (fun i : Fin nWS ↦ w ⟨i.val, by omega⟩) = j ∧
            w ⟨nWS, by omega⟩ = decide (F j = 1)) := by
  classical
  intro nWS nIdx wAdd T' P' D F j hFj
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let Wcore := deciderCoreWidth m k ancF ε
  let Wcnt := countWidth p nIdx ancF
  let eCore := subDeciderCoreEmb n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let eThreshAnc : Fin (threshAncWidth p) ↪ Fin Wtot :=
    (blockEmb (1 + Wcnt)
      (by
        dsimp only [Wcnt, p, nIdx, wAdd, ancF]
        rw [deciderCoreWidth_eq_add])).trans eCore
  let bValid : Fin Wtot :=
    ⟨nWS + 1 + nWS + ((leCircuit nWS).size + 1),
      by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega⟩
  let outWire : Fin Wtot := ⟨nWS, by unfold Wtot; omega⟩
  let decBit : Fin Wtot := eCore (deciderCoreOutBit m k ancF ε)
  let regK : Fin p ↪ Fin Wtot := (trialRegK p nIdx ancF).trans eCnt
  let x₀ := deciderBasis nWS (subDeciderAnc n m k wAlph ε) j false
  let x₁ := Function.update x₀ bValid (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1))
  have hx1_J (i : Fin nWS) : x₁ ⟨i.val, by omega⟩ = j i := by
    dsimp only [x₁]
    rw [Function.update_of_ne (by
      intro h; have := congrArg Fin.val h; dsimp only [bValid] at this; omega)]
    exact deciderBasis_apply_lt j false ⟨i.val, by omega⟩ i.isLt
  have hx1_core (q : Fin Wcore) : x₁ (eCore q) = false := by
    dsimp only [x₁]
    rw [Function.update_of_ne (by
      intro h; have := congrArg Fin.val h
      dsimp only [eCore, bValid, nWS] at this; rw [subDeciderCoreEmb_apply_val] at this; omega)]
    exact deciderBasis_apply_gt j false (eCore q) (by
      dsimp only [eCore, nWS]; rw [subDeciderCoreEmb_apply_val]; omega)
  have hx1_out : x₁ outWire = false := by
    dsimp only [x₁]
    rw [Function.update_of_ne (by
      intro h; have := congrArg Fin.val h; dsimp only [outWire, bValid] at this; omega)]
    exact deciderBasis_apply_eq j false outWire rfl
  let eJ_val : Fin nWS ↪ Fin Wtot := blockEmb 0 (by unfold Wtot; omega)
  let eValConst : Fin nWS ↪ Fin Wtot :=
    blockEmb (nWS + 1) (by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega)
  let eValCmpA : Fin ((leCircuit nWS).size + 1) ↪ Fin Wtot :=
    blockEmb (nWS + 1 + nWS) (by dsimp only [Wtot, nWS]; rw [subDeciderAnc_eq_add]; omega)
  have hval_eval :
      Circuit.eval
        (ltConstCircuit (n - m + 1) eJ_val eValConst bValid eValCmpA
          (fun i l h ↦ by have := congrArg Fin.val h; simp [eJ_val, eValConst] at this; omega)
          (fun i h ↦ by have := congrArg Fin.val h; simp [eJ_val, bValid] at this; omega)
          (fun i h ↦ by have := congrArg Fin.val h; simp [eValConst, bValid] at this; omega)
          (fun i l h ↦ by have := congrArg Fin.val h; simp [eJ_val, eValCmpA] at this; omega)
          (fun i l h ↦ by have := congrArg Fin.val h; simp [eValConst, eValCmpA] at this; omega)
          (fun l h ↦ by
            have := congrArg Fin.val h
            dsimp only [bValid, eValCmpA, blockEmb_apply_val] at this; omega))
        (ket x₀) = ket x₁ := by
    rw [eval_ltConstCircuit_ket _ _ _ _ _ _ _ _ _ _ _
      (fun i ↦ deciderBasis_apply_gt j false (eValConst i)
        (by dsimp only [eValConst, blockEmb_apply_val]; omega))
      (fun i ↦ deciderBasis_apply_gt j false (eValCmpA i)
        (by dsimp only [eValCmpA, blockEmb_apply_val]; omega))]
    have hx0_b : x₀ bValid = false :=
      deciderBasis_apply_gt j false bValid (by dsimp only [bValid]; omega)
    have hx0_comp : x₀ ∘ eJ_val = j := by
      ext i
      rw [Function.comp_apply]
      dsimp only [x₀]
      rw [deciderBasis_apply_lt j false (eJ_val i) (by simp [eJ_val])]
      congr 1
    dsimp only [x₀] at hx0_b hx0_comp
    rw [hx0_b, Bool.false_xor, hx0_comp]
  have hbValid_ne_dec : bValid ≠ decBit := by
    intro h; have := congrArg Fin.val h
    dsimp only [bValid, decBit, eCore, nWS] at this
    rw [subDeciderCoreEmb_apply_val] at this; omega
  have hdec_ne_out : decBit ≠ outWire := by
    intro h; have := congrArg Fin.val h
    dsimp only [decBit, eCore, outWire, nWS] at this
    rw [subDeciderCoreEmb_apply_val] at this; omega
  have hJ_ne_dec (i : Fin nWS) : (⟨i.val, by omega⟩ : Fin Wtot) ≠ decBit := by
    intro h; have := congrArg Fin.val h
    dsimp only [decBit, eCore, nWS] at this; rw [subDeciderCoreEmb_apply_val] at this; omega
  have hJ_ne_out (i : Fin nWS) : (⟨i.val, by omega⟩ : Fin Wtot) ≠ outWire := by
    intro h; have := congrArg Fin.val h; dsimp only [outWire] at this; omega
  by_cases hmk : m ≤ k
  · -- Degenerate branch `m ≤ k`: `runCore = [placeNot decBit]`
    have hrun : Circuit.run D x₀ =
        ket (Function.update (Function.update x₁ decBit true) outWire
          (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1))) := by
      change Circuit.eval (substringDeciderCircuit (k := k) (ε := ε) hmn T' P') (ket x₀) = _
      unfold substringDeciderCircuit subDeciderCheckValid
      simp only [hmk, ↓reduceIte, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [hval_eval, eval_placeNot_ket, hx1_core, Bool.not_false, eval_placeToffoli_ket,
        Function.update_of_ne hdec_ne_out.symm, hx1_out, Bool.false_xor,
        Function.update_of_ne hbValid_ne_dec, Function.update_self, Bool.and_true]
      simp only [x₁, Function.update_self]
      rfl
    rw [hrun, measureProb_ket]
    have hmatch_J (b : Bool) : (fun i : Fin nWS ↦
        Function.update (Function.update x₁ decBit true) ⟨nWS, by omega⟩ b ⟨i.val, by omega⟩) =
        j := by
      ext i
      rw [Function.update_of_ne (hJ_ne_out i), Function.update_of_ne (hJ_ne_dec i), hx1_J i]
    have hmatch_out :
        decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) = decide (F j = 1) := by
      by_cases hjlt : (BitString.equivFin nWS j : ℕ) < n - m + 1
      · have hle : (BitString.equivFin nWS j : ℕ) ≤ n - m := by omega
        have hsub_len : (substring T (BitString.equivFin nWS j : ℕ)
            ((BitString.equivFin nWS j : ℕ) + m)).length = P.length := by
          rw [length_substring T (by omega) (by omega), hP]; omega
        have hhd_le : hammingDistance (substring T (BitString.equivFin nWS j : ℕ)
            ((BitString.equivFin nWS j : ℕ) + m)) P ≤ k :=
          (hammingDistance_le_length hsub_len).trans (by
            rw [hsub_len, hP]; exact_mod_cast hmk)
        have hrm : IsRMismatch (substring T (BitString.equivFin nWS j : ℕ)
            ((BitString.equivFin nWS j : ℕ) + m)) P ((1 + ε) * (k : ℝ)) := by
          rw [isRMismatch_iff_of_length_eq hsub_len]
          rw [hammingDistance_of_length_eq hsub_len] at hhd_le
          have hd_nat : hammingDist (fun t : Fin (substring T (BitString.equivFin nWS j : ℕ)
              ((BitString.equivFin nWS j : ℕ) + m)).length ↦
              (substring T (BitString.equivFin nWS j : ℕ)
                ((BitString.equivFin nWS j : ℕ) + m))[t])
              (fun t : Fin (substring T (BitString.equivFin nWS j : ℕ)
                ((BitString.equivFin nWS j : ℕ) + m)).length ↦ P[t.cast hsub_len]) ≤ k := by
            exact_mod_cast hhd_le
          have hd_r : (hammingDist (fun t : Fin (substring T (BitString.equivFin nWS j : ℕ)
              ((BitString.equivFin nWS j : ℕ) + m)).length ↦
              (substring T (BitString.equivFin nWS j : ℕ)
                ((BitString.equivFin nWS j : ℕ) + m))[t])
              (fun t : Fin (substring T (BitString.equivFin nWS j : ℕ)
                ((BitString.equivFin nWS j : ℕ) + m)).length ↦ P[t.cast hsub_len]) : ℝ) ≤
              (k : ℝ) := by
            exact_mod_cast hd_nat
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          nlinarith
        have hF1 : F j = 1 := by
          simp only [F, (show ¬(n - m < (BitString.equivFin nWS j : ℕ)) by omega), hrm,
            not_true_eq_false, or_self, ↓reduceIte, hhd_le]
        simp [hjlt, hF1]
      · have hF0 : F j = 0 := by
          simp only [F, (show n - m < (BitString.equivFin nWS j : ℕ) by omega),
            true_or, ↓reduceIte]
        simp [hjlt, hF0]
    simp only [mem_filter, mem_univ, outWire, Function.update_self, hmatch_out, hmatch_J,
      and_self, ↓reduceIte]
    norm_num
  · -- Main branch `k < m`
    have hWS_add : nWS ≤ wAdd := matchSearchBits_le_matchAddBits n m
    have hIdx_add : nIdx ≤ wAdd := nextPow2Exp_le_matchAddBits hmn
    let inner := shiftedMismatchInnerOracle (p := p) m hWS_add hIdx_add T' P' j
    let post : Circuit Wtot := subDeciderThresh n m k wAlph ε ++
      [placeToffoli (a := bValid) (b := decBit) (c := outWire)
        hbValid_ne_dec
        (by intro h; have := congrArg Fin.val h; dsimp only [bValid, outWire] at this; omega)
        hdec_ne_out]
    have hrun : Circuit.run D x₀ =
        Circuit.eval post
          (embedKet eCnt x₁ (Circuit.run (countCircuit inner) (zeroBits Wcnt))) := by
      change Circuit.eval (substringDeciderCircuit (k := k) (ε := ε) hmn T' P') (ket x₀) = _
      unfold substringDeciderCircuit subDeciderCheckValid
      simp only [hmk, ↓reduceIte, Circuit.eval_append, post]
      rw [hval_eval, eval_subDeciderCntFull_ket hmn T' P' j x₁ hx1_J (fun q ↦ hx1_core _)]
    have hKO_regK : ∀ i : Fin p, regK i ≠ decBit := fun i h ↦ by
      have := congrArg Fin.val (eCore.injective h)
      simp [deciderCoreOutBit_val] at this
    have hpost_ket (z : Fin Wcnt → Bool) :
        let v := decide (countEstimate (nextPow2 m) (2 ^ p)
          (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ))
        Circuit.eval post (ket (glue eCnt z x₁)) =
          ket (Function.update (Function.update (glue eCnt z x₁) decBit v) outWire
            (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) && v)) := by
      intro v
      have hanc : ∀ l, glue eCnt z x₁ (eThreshAnc l) = false := fun l ↦ by
        rw [glue_of_not eCnt z x₁ (fun i h ↦ by
          have := congrArg Fin.val (eCore.injective h)
          dsimp only [eCnt, eThreshAnc, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this
          have hi : i.val < Wcnt := i.isLt
          omega)]
        exact hx1_core _
      have hdec0 : glue eCnt z x₁ decBit = false := by
        rw [glue_of_not eCnt z x₁ (fun i h ↦ by
          have := congrArg Fin.val (eCore.injective h)
          simp [deciderCoreOutBit_val] at this)]
        exact hx1_core _
      have hout0 : glue eCnt z x₁ outWire = false := by
        rw [glue_of_not eCnt z x₁ (fun i h ↦ by
          have := congrArg Fin.val h
          dsimp only [eCnt, outWire, nWS] at this; rw [subDeciderCntEmb_apply_val] at this; omega)]
        exact hx1_out
      have hbval : glue eCnt z x₁ bValid = decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) := by
        rw [glue_of_not eCnt z x₁ (fun i h ↦ by
          have := congrArg Fin.val h
          dsimp only [eCnt, bValid, nWS] at this; rw [subDeciderCntEmb_apply_val] at this; omega)]
        simp [x₁]
      have hcomp : glue eCnt z x₁ ∘ regK = z ∘ trialRegK p nIdx ancF := by
        ext i; exact glue_apply_emb eCnt z x₁ (trialRegK p nIdx ancF i)
      simp only [post, subDeciderThresh, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      rw [eval_thresholdCheckCircuit_ket _ _ _ _ _ hKO_regK _ _ hanc, hdec0, Bool.false_xor,
        hcomp, eval_placeToffoli_ket, Function.update_of_ne hdec_ne_out.symm, hout0,
        Bool.false_xor, Function.update_of_ne hbValid_ne_dec, hbval, Function.update_self]
    have horth : Orthonormal ℂ (fun z : Fin Wcnt → Bool ↦ ket (glue eCnt z x₁)) := by
      rw [orthonormal_iff_ite]; intro z₁ z₂
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        sum_eq_single (glue eCnt z₁ x₁)]
      · simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, mul_one]
        by_cases h : z₁ = z₂
        · subst h; simp
        · have hne : glue eCnt z₁ x₁ ≠ glue eCnt z₂ x₁ := fun hg ↦
            h (by rw [← glue_comp eCnt z₁ x₁, ← glue_comp eCnt z₂ x₁, hg])
          simp [h, hne]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (mem_univ _) h
    have hprob_eq :
        measureProb (Circuit.run D x₀)
          (univ.filter fun w ↦
            (fun i : Fin nWS ↦ w ⟨i.val, by omega⟩) = j ∧
              w ⟨nWS, by omega⟩ = decide (F j = 1)) =
        measureProb (Circuit.run (countCircuit inner) (zeroBits Wcnt))
          (univ.filter fun z ↦
            (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) &&
              decide (countEstimate (nextPow2 m) (2 ^ p)
                (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ))) =
              decide (F j = 1)) := by
      rw [hrun, embedKet_eq_sum]
      change measureProb ((Circuit.eval post).toLinearIsometry _) _ = _
      rw [measureProb_map_sum_orthonormal (Circuit.eval post).toLinearIsometry horth
        (fun z ↦ (Circuit.run (countCircuit inner) (zeroBits Wcnt)).ofLp z)
        (univ.filter fun w ↦
          (fun i : Fin nWS ↦ w ⟨i.val, by omega⟩) = j ∧ w ⟨nWS, by omega⟩ = decide (F j = 1))
        (fun z ↦
          (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) &&
            decide (countEstimate (nextPow2 m) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ))) =
            decide (F j = 1))]
      · rfl
      · intro z hz
        have hJ_eq (b₁ b₂ : Bool) : (fun i : Fin nWS ↦
            Function.update (Function.update (glue eCnt z x₁) decBit b₁) ⟨nWS, by omega⟩ b₂
              ⟨i.val, by omega⟩) = j := by
          ext i
          rw [Function.update_of_ne (hJ_ne_out i), Function.update_of_ne (hJ_ne_dec i),
            glue_of_not eCnt z x₁ (fun l hl ↦ by
              have := congrArg Fin.val hl
              dsimp only [eCnt, nWS] at this; rw [subDeciderCntEmb_apply_val] at this; omega),
            hx1_J i]
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, hpost_ket z, measureProb_ket,
          mem_filter, mem_univ, outWire, hJ_eq, Function.update_self, hz, and_self, ↓reduceIte]
      · intro z hz
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, hpost_ket z, measureProb_ket,
          mem_filter, mem_univ, outWire, Function.update_self, hz, and_false, ↓reduceIte]
    rw [hprob_eq]
    by_cases hjlt : (BitString.equivFin nWS j : ℕ) < n - m + 1
    · -- Valid shift `j ≤ n - m`: apply `measureProb_countCircuit_good (k := 6)`
      let jVal := (BitString.equivFin nWS j : ℕ)
      have hj_le : jVal ≤ n - m := by omega
      have hsub_len : (substring T jVal (jVal + m)).length = P.length := by
        rw [length_substring T (by omega) (by omega), hP]; omega
      let f_j : BitString nIdx → Bool := fun z ↦
        let sumIdx : BitString wAdd :=
          (BitString.equivFin wAdd).symm
            ⟨(jVal + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd,
              Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z)
      have hSf_in : ∀ (r : Fin p) (kb : Fin p → Bool) (z : Fin nIdx → Bool),
          Circuit.eval (inner r)
            (ket (glue (trialRegA p nIdx ancF) z
              (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt)))) =
          (if kb r && f_j z then (-1 : ℂ) else 1) •
            ket (glue (trialRegA p nIdx ancF) z
              (glue (trialRegK p nIdx ancF) kb (zeroBits Wcnt))) :=
        fun r kb z ↦ eval_shiftedMismatchInnerOracle_ket m hWS_add hIdx_add T' P' j r kb z
      have hcard_eq : (goodSet f_j).card =
          hammingDist (fun i : Fin (substring T jVal (jVal + m)).length ↦
            (substring T jVal (jVal + m))[i])
          (fun i : Fin (substring T jVal (jVal + m)).length ↦ P[i.cast hsub_len]) := by
        rw [hammingDist]
        have hn_le_add : n ≤ 2 ^ wAdd :=
          (le_nextPow2 n).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
        refine Finset.card_bij
          (fun z hz ↦ ⟨(BitString.equivFin nIdx z : ℕ), by
            have hf := (mem_filter.mp hz).2
            have hlt : (BitString.equivFin nIdx z : ℕ) < m := by
              simpa [f_j] using (Bool.and_eq_true_iff.mp hf).1
            omega⟩)
          (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_) (fun i hi ↦ ?_)
        · simp only [mem_filter, mem_univ, true_and] at hz ⊢
          have hf : f_j z = true := (mem_filter.mp hz).2
          have h1 : (BitString.equivFin nIdx z : ℕ) < m := by
            simpa [f_j] using (Bool.and_eq_true_iff.mp hf).1
          have h2 : T' ((BitString.equivFin wAdd).symm
              ⟨(jVal + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd,
                Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ≠ P' z := by
            simpa [f_j] using (Bool.and_eq_true_iff.mp hf).2
          have hmod : (jVal + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd =
              jVal + (BitString.equivFin nIdx z : ℕ) := Nat.mod_eq_of_lt (by omega)
          intro heq
          apply h2
          simp only [T', P', Equiv.apply_symm_apply, hmod, h1,
            (show jVal + (BitString.equivFin nIdx z : ℕ) < n by omega), ↓reduceDIte]
          simp only [Fin.getElem_fin, Fin.val_cast] at heq
          rw [getElem_substring] at heq
          exact congrArg enc heq
        · have hv := congrArg Fin.val h
          exact (BitString.equivFin nIdx).injective (Fin.ext hv)
        · have hi_lt : i.val < m := by omega
          have hi_N : i.val < 2 ^ nIdx := lt_of_lt_of_le hi_lt (le_nextPow2 m)
          let z := (BitString.equivFin nIdx).symm ⟨i.val, hi_N⟩
          refine ⟨z, mem_filter.mpr ⟨mem_univ z, ?_⟩, Fin.ext (by simp [z])⟩
          have hne := (mem_filter.mp hi).2
          have hmod : (jVal + i.val) % 2 ^ wAdd = jVal + i.val := Nat.mod_eq_of_lt (by omega)
          simp only [f_j, z, Equiv.apply_symm_apply, hi_lt, decide_true, Bool.true_and,
            decide_eq_true_eq, T', P', hmod, (show jVal + i.val < n by omega), ↓reduceDIte]
          intro heq
          apply hne
          simp only [Fin.getElem_fin, Fin.val_cast]
          rw [getElem_substring]
          exact enc.injective heq
      have hcnt6 := measureProb_countCircuit_good (k := 6) (by decide) f_j inner hSf_in
      dsimp only at hcnt6
      have h910 : (1 - 1 / (2 * (((6 : ℕ) : ℝ) - 1)) : ℝ) = 9 / 10 := by norm_num
      rw [h910] at hcnt6
      have hM' : (countParam m k ε : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by
        exact_mod_cast le_nextPow2 (countParam m k ε)
      have hcast_err (z : Fin Wcnt → Bool)
          (hz : |countEstimate (2 ^ nIdx) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) - ((goodSet f_j).card : ℝ)| ≤
            2 * π * ((6 : ℕ) : ℝ) *
              Real.sqrt (((goodSet f_j).card : ℝ) *
                (((2 ^ nIdx : ℕ) : ℝ) - ((goodSet f_j).card : ℝ))) / ((2 ^ p : ℕ) : ℝ) +
            π ^ 2 * ((6 : ℕ) : ℝ) ^ 2 * ((2 ^ nIdx : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) ^ 2) :
          |countEstimate (nextPow2 m) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) - ((goodSet f_j).card : ℝ)| ≤
            2 * π * 6 *
              Real.sqrt (((goodSet f_j).card : ℝ) *
                ((nextPow2 m : ℝ) - ((goodSet f_j).card : ℝ))) / ((2 ^ p : ℕ) : ℝ) +
              π ^ 2 * 6 ^ 2 * (nextPow2 m : ℝ) / ((2 ^ p : ℕ) : ℝ) ^ 2 := by
        simpa only [nextPow2_eq_two_pow, nIdx, Nat.cast_ofNat] using hz
      rcases hFj with hF0 | hF1
      · -- `F j = 0` with `j ≤ n - m`, hence `δ_H > (1 + ε) k`
        have hnotRM : ¬IsRMismatch (substring T jVal (jVal + m)) P ((1 + ε) * (k : ℝ)) := by
          by_contra hRM
          have h1 : ¬(n - m < jVal) := by omega
          by_cases hle : hammingDistance (substring T jVal (jVal + m)) P ≤ k
          · have : F j = 1 := by simp [F, jVal, h1, hRM, hle]
            rw [hF0] at this; exact absurd this (by decide)
          · have : F j = 2 := by simp [F, jVal, h1, hRM, hle]
            rw [hF0] at this; exact absurd this (by decide)
        rw [isRMismatch_iff_of_length_eq hsub_len, not_le, ← hcard_eq] at hnotRM
        refine (by norm_num : (2 / 3 : ℝ) ≤ 9 / 10).trans (hcnt6.le.trans (measureProb_mono _ ?_))
        intro z hz
        simp only [mem_filter, mem_univ, true_and, hjlt, decide_true, Bool.true_and, hF0,
          (show decide ((0 : Fin 3) = 1) = false by decide), decide_eq_false_iff_not, not_lt]
          at hz ⊢
        exact (threshold_lt_est_of_gt (m := m) (M' := 2 ^ p) hk hε0 hM' hnotRM
          (hcast_err z hz)).le
      · -- `F j = 1` with `j ≤ n - m`, hence `δ_H ≤ k`
        have hle_k : hammingDistance (substring T jVal (jVal + m)) P ≤ k := by
          by_contra hgt
          have h1 : ¬(n - m < jVal) := by omega
          by_cases hRM : IsRMismatch (substring T jVal (jVal + m)) P ((1 + ε) * (k : ℝ))
          · have : F j = 2 := by simp [F, jVal, h1, hRM, hgt]
            rw [hF1] at this; exact absurd this (by decide)
          · have : F j = 0 := by simp [F, jVal, h1, hRM]
            rw [hF1] at this; exact absurd this (by decide)
        rw [hammingDistance_of_length_eq hsub_len] at hle_k
        have ht_le : (goodSet f_j).card ≤ k := by rw [hcard_eq]; exact_mod_cast hle_k
        refine (by norm_num : (2 / 3 : ℝ) ≤ 9 / 10).trans (hcnt6.le.trans (measureProb_mono _ ?_))
        intro z hz
        simp only [mem_filter, mem_univ, true_and, hjlt, decide_true, Bool.true_and, hF1,
          decide_eq_true_eq] at hz ⊢
        exact est_lt_threshold_of_le_k (m := m) (M' := 2 ^ p) hk hε0 hM' ht_le (hcast_err z hz)
    · -- Invalid shift `n - m < j`: output bit is deterministically `false = decide (F j = 1)`
      have hF0 : F j = 0 := by
        simp only [F, (show n - m < (BitString.equivFin nWS j : ℕ) by omega), true_or, ↓reduceIte]
      have huniv : (univ.filter fun z : Fin Wcnt → Bool ↦
          (decide ((BitString.equivFin nWS j : ℕ) < n - m + 1) &&
            decide (countEstimate (nextPow2 m) (2 ^ p)
              (BitString.equivFin p (z ∘ trialRegK p nIdx ancF)) < (1 + ε / 2) * (k : ℝ))) =
            decide (F j = 1)) = univ := by
        ext z; simp [hjlt, hF0]
      rw [huniv, measureProb_univ, Circuit.norm_run, one_pow]
      norm_num

/-! ### Gate-count and ancilla bounds for `substringDeciderCircuit` -/

/-- Upper bound on the ancilla count `subDeciderAnc n m k wAlph ε` (purely polylogarithmic in `n`,
`m`, `1/ε`, and linear in `wAlph`). -/
private theorem subDeciderAnc_le (n m k wAlph : ℕ) (ε : ℝ) :
    let nWS := matchSearchBits n m
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let p := deciderPhaseBits m k ε
    subDeciderAnc n m k wAlph ε ≤
      6 * nWS + 8 * nIdx + 24 * (wAdd + 1) ^ 2 + 3 * wAlph + 7 * p + 20 := by
  intro nWS nIdx wAdd p
  rw [subDeciderAnc_eq_add, deciderCoreWidth_eq_add, countWidth_eq_trialWidth, trialWidth_eq_add,
    shiftedAncWidth_eq_add, threshAncWidth_eq_add]
  have h1 := size_leCircuit nWS
  have h2 := size_leCircuit nIdx
  have h3 := size_leCircuit p
  have h4 := size_carryLookaheadAdd_le wAdd
  have h5 : wAdd ≤ (wAdd + 1) ^ 2 := by nlinarith
  dsimp only [nWS, nIdx, wAdd, p] at h1 h2 h3 h4 h5 ⊢
  nlinarith

/-- Explicit gate-count bound for `substringDeciderCircuit`. -/
private theorem length_substringDeciderCircuit_le {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    let nWS := matchSearchBits n m
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let p := deciderPhaseBits m k ε
    (substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length ≤
      2 ^ p * (72 * nIdx + 2 * nWS + 254 * (wAdd + 1) ^ 2 + 12 * wAlph + 27) +
        p ^ 2 + 130 * p + 32 * nWS + nIdx + 43 := by
  intro nWS nIdx wAdd p
  have hcnt_le :
      (subDeciderCntFull (k := k) (ε := ε) hmn T' P').length ≤
        2 ^ p * (72 * nIdx + 2 * nWS + 254 * (wAdd + 1) ^ 2 + 12 * wAlph + 27) +
          p ^ 2 + 2 * p + nIdx := by
    unfold subDeciderCntFull
    rw [subDeciderPreQft_eq]
    simp only [List.length_append, length_hadamardLayer, length_mapWires, length_uniformCircuit,
      List.length_flatMap]
    have hq := length_invQftCircuit_le p
    set B := 72 * nIdx + 2 * nWS + 254 * (wAdd + 1) ^ 2 + 12 * wAlph + 27
    have hgeom : ∀ t : ℕ, (∑ i ∈ range t, 2 ^ i) + 1 = 2 ^ t := fun t ↦ by
      induction t with | zero => simp | succ t ih => rw [sum_range_succ, pow_succ]; omega
    have hsumB : ((List.finRange p).map fun r ↦ 2 ^ r.val * B).sum ≤ 2 ^ p * B := by
      rw [← List.ofFn_eq_map, List.sum_ofFn, ← sum_mul, Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
      exact Nat.mul_le_mul_right B (by have := hgeom p; omega)
    refine (Nat.add_le_add (Nat.add_le_add_left (?_ : _ ≤ 2 ^ p * B) _) hq).trans ?_
    · refine (List.sum_le_sum fun r _ ↦ ?_).trans hsumB
      rw [length_repeatCircuit, length_ctrlGroverStep, length_uniformCircuit]
      have hor := length_shiftedMismatchFullOracle_le (k := k) (ε := ε) hmn T' P' r
      have hstep : (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r).length +
          2 * nIdx + 4 * nIdx + 2 ≤ B := by dsimp only [B, wAdd]; omega
      exact Nat.mul_le_mul_left _ hstep
    · dsimp only [p, nIdx, B]; omega
  have hth_le : (subDeciderThresh n m k wAlph ε).length ≤ 128 * p + 32 := by
    unfold subDeciderThresh
    exact length_thresholdCheckCircuit_le _ _ _ _ _ _ _
  unfold substringDeciderCircuit subDeciderCheckValid
  simp only [List.length_append, List.length_singleton]
  split_ifs with hmk
  · simp only [List.length_singleton]
    refine (Nat.add_le_add_right (Nat.add_le_add_right
      (length_ltConstCircuit_le (n - m + 1) _ _ _ _ _ _ _ _ _ _) _) _).trans ?_
    omega
  · rw [List.length_append]
    refine (Nat.add_le_add_right
      (Nat.add_le_add
        (length_ltConstCircuit_le (n - m + 1) _ _ _ _ _ _ _ _ _ _)
        (Nat.add_le_add hcnt_le hth_le)) _).trans ?_
    omega

/-! ### Main Theorem (`thm:approximate_epsilon` & Section 3 Main Theorem) -/

/-- **Theorem `thm:approximate_epsilon` (`main.tex:806-824`) & Section 3 Main Theorem
(`main.tex:376-393`)**:
Given oracle access (`xorQuery`) to a pattern `P` of length `m` and a text `T` of length `n`
(`1 ≤ n`, `m ≤ n`, alphabet encoded in `wAlph` bits via `enc : α ↪ BitString wAlph`), an integer
threshold `k > 0`, and `ε ∈ (0, 1]`, `approxKMismatchCircuit` outputs `(j', b)` upon measurement
such that:
1. If `∃ j ∈ [0..n - m]` with `δ_H(T[j..j+m), P) ≤ k`, then with probability at least `2/3` it
   outputs `(j', 1)` for some `j' ∈ [0..n - m]` with `δ_H(T[j'..j'+m), P) ≤ (1 + ε)k`.
2. If `∀ j ∈ [0..n - m]`, `δ_H(T[j..j+m), P) > (1 + ε)k`, then with probability at least `2/3` it
   outputs `(j', 0)` for some `j' ∈ [0..2n - 1]`.
3. Total circuit size is explicitly bounded by `Õ(ε⁻¹ √(mn/k))` in elementary gates and oracle
   queries to `T` and `P`, with an explicit `QueryOp` decomposition proving `Õ(ε⁻¹ √(mn/k))`
   `xorQuery` oracle calls wired directly into `C`. -/
theorem approxKMismatch {α : Type*} [DecidableEq α] {n m k wAlph : ℕ} {ε : ℝ}
    (enc : α ↪ BitString wAlph) (T P : List α)
    (hT : T.length = n) (hP : P.length = m) (hn : 1 ≤ n) (hmn : m ≤ n) (hk : 1 ≤ k)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let nWS := matchSearchBits n m
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let p := deciderPhaseBits m k ε
    let T' : BitString wAdd → BitString wAlph := fun z ↦
      if h : (BitString.equivFin wAdd z : ℕ) < n then enc (T[BitString.equivFin wAdd z]'(by omega))
      else zeroBits wAlph
    let P' : BitString nIdx → BitString wAlph := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < m then enc (P[BitString.equivFin nIdx z]'(by omega))
      else zeroBits wAlph
    let C := approxKMismatchCircuit (k := k) (ε := ε) hmn T' P'
    let W := weakSearchWidth nWS (subDeciderAnc n m k wAlph ε)
    let ψ := Circuit.run C (zeroBits W)
    let outJ (w : Fin W → Bool) : ℕ :=
      (BitString.equivFin nWS (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) : ℕ)
    let outFlag (w : Fin W → Bool) : Bool :=
      w (weakSearchOutFlag nWS (subDeciderAnc n m k wAlph ε))
    -- (1) YES case: if there exists a `k`-mismatch, returns `(j', 1)` with `j' ≤ n - m` and
    -- `(1 + ε)k`-mismatch with probability `≥ 2/3`
    (HasKMismatch T P k →
      2 / 3 ≤ measureProb ψ (@Finset.filter _ (fun w ↦
        outFlag w = true ∧ outJ w ≤ n - m ∧
          IsRMismatch (substring T (outJ w) (outJ w + m)) P ((1 + ε) * (k : ℝ)))
        (Classical.decPred _) univ)) ∧
    -- (2) NO case: if every alignment has distance `> (1 + ε)k`, returns `(j', 0)` with
    -- `j' ≤ 2n - 1` with probability `≥ 2/3`
    (¬HasRMismatch T P ((1 + ε) * (k : ℝ)) →
      2 / 3 ≤ measureProb ψ (univ.filter fun w ↦
        outFlag w = false ∧ outJ w < 2 * n)) ∧
    -- (3) Explicit gate-level circuit size bound `Õ(ε⁻¹ √(mn/k))`
    ((C.length : ℝ) ≤
      (512 * Real.sqrt (n : ℝ) + 128) *
        ((boostReps nWS : ℝ) *
          ((2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
            (72 * (nIdx : ℝ) + 2 * (nWS : ℝ) + 254 * ((wAdd : ℝ) + 1) ^ 2 +
              12 * (wAlph : ℝ) + 27) +
          (p : ℝ) ^ 2 + 144 * (p : ℝ) + 45 * (nWS : ℝ) + 17 * (nIdx : ℝ) +
          48 * ((wAdd : ℝ) + 1) ^ 2 + 6 * (wAlph : ℝ) + 87) +
        100 * ((boostReps nWS : ℝ) ^ 2 + 1)) +
      100 * (nWS : ℝ) + 1000) ∧
    -- (4) Formal query decomposition over `ElementaryGateSet` (`false` = `T'`, `true` = `P'`)
    (∃ ops : List (QueryOp W Bool),
      QueryOp.toCircuit ops = C ∧
      QueryOp.AllElemOver ElementaryGateSet ops ∧
      QueryOp.AllCallsSat
        (fun tag sub ↦ if tag then IsXorQueryCall P' sub else IsXorQueryCall T' sub) ops ∧
      ((QueryOp.callCount false ops + QueryOp.callCount true ops : ℕ) : ℝ) ≤
        (128 * Real.sqrt (n : ℝ) + 14) * (boostReps nWS : ℝ) *
          (4 * (2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))))) := by
  classical
  intro nWS nIdx wAdd p T' P' C W ψ outJ outFlag
  let F : BitString nWS → Fin 3 := fun j ↦
    let jv := (BitString.equivFin nWS j : ℕ)
    @ite _ (n - m < jv ∨ ¬IsRMismatch (substring T jv (jv + m)) P ((1 + ε) * (k : ℝ)))
      (Classical.propDecidable _) 0
      (if hammingDistance (substring T jv (jv + m)) P ≤ k then 1 else 2)
  have hD := substringDeciderCircuit_spec enc T P hT hP hmn hk hε0
  have hWS := weakSearch F (substringDeciderCircuit hmn T' P') hD
  have hpow : (2 ^ nWS : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast two_pow_matchSearchBits_le hn
  have hsqrt_le : Real.sqrt (2 * (2 ^ nWS : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (2 * (2 ^ nWS : ℝ))
        ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2 * (n : ℝ)) := by norm_num
      _ = 2 * Real.sqrt (n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2p_bound (hm : 1 ≤ m) :
      (2 ^ p : ℝ) ≤ 2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ)) := by
    have h1 : (2 ^ p : ℝ) ≤ 2 * (countParam m k ε : ℝ) := by
      exact_mod_cast nextPow2_le_two_mul (one_le_countParam hk hε0)
    linarith [countParam_le hm hk hε0 hε1]
  refine ⟨fun hYes ↦ ?_, fun hNo ↦ ?_, ?_, ?_⟩
  · -- YES case
    obtain ⟨i, hi_len, hi_dist⟩ := (hasKMismatch_iff T P k).mp hYes
    have hi_le : i ≤ n - m := by omega
    have hi_lt : i < 2 ^ nWS :=
      lt_of_lt_of_le (by omega : i < n - m + 1) (le_two_pow_matchSearchBits n m)
    let j₀ : BitString nWS := (BitString.equivFin nWS).symm ⟨i, hi_lt⟩
    have hj0_val : (BitString.equivFin nWS j₀ : ℕ) = i := by simp [j₀]
    have hFj0 : F j₀ = 1 := by
      have hnot_gt : ¬(n - m < i) := by omega
      have hRM : IsRMismatch (substring T i (i + m)) P ((1 + ε) * (k : ℝ)) := by
        have hlen : (substring T i (i + m)).length = P.length := by
          rw [length_substring T (by omega) (by omega), hP]; omega
        rw [isRMismatch_iff_of_length_eq hlen]
        have hi_dist' : hammingDistance (substring T i (i + m)) P ≤ k := by
          simpa [hP] using hi_dist
        rw [hammingDistance_of_length_eq hlen] at hi_dist'
        have hd_nat : hammingDist (fun t : Fin (substring T i (i + m)).length ↦
            (substring T i (i + m))[t])
            (fun t : Fin (substring T i (i + m)).length ↦ P[t.cast hlen]) ≤ k := by
          exact_mod_cast hi_dist'
        have hd_r := Nat.cast_le (α := ℝ).mpr hd_nat
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        nlinarith
      simp only [F, hj0_val, hnot_gt, hRM, not_true_eq_false, or_self, ↓reduceIte,
        (show hammingDistance (substring T i (i + m)) P ≤ k by simpa [hP] using hi_dist)]
    refine (hWS.2.1 ⟨j₀, hFj0⟩).trans (measureProb_mono _ fun w hw ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    refine ⟨hw.1, ?_, ?_⟩
    · by_contra hgt
      have hF0 : F (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) = 0 := by
        have hgt' : n - m < (BitString.equivFin nWS
            (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) : ℕ) := by
          dsimp only [outJ] at hgt; omega
        simp [F, hgt']
      rcases hw.2 with h | h <;> simp [hF0] at h
    · by_contra hnotRM
      have hF0 : F (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) = 0 := by
        have hnotRM' : ¬IsRMismatch (substring T (BitString.equivFin nWS
            (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) : ℕ)
            ((BitString.equivFin nWS
              (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) : ℕ) + m))
            P ((1 + ε) * (k : ℝ)) := hnotRM
        simp [F, hnotRM']
      rcases hw.2 with h | h <;> simp [hF0] at h
  · -- NO case: every `j` has `F j = 0`, so `Pr[outFlag = true] ≤ 1/3`,
    -- hence `Pr[outFlag = false] ≥ 2/3`
    have hF_all0 : ∀ j : BitString nWS, F j = 0 := fun j ↦ by
      by_cases hgt : n - m < (BitString.equivFin nWS j : ℕ)
      · simp [F, hgt]
      · have hnotRM : ¬IsRMismatch (substring T (BitString.equivFin nWS j : ℕ)
            ((BitString.equivFin nWS j : ℕ) + m)) P ((1 + ε) * (k : ℝ)) := fun hRM ↦
          hNo ((hasRMismatch_iff T P ((1 + ε) * (k : ℝ))).mpr
            ⟨(BitString.equivFin nWS j : ℕ), by omega, by simpa [hP] using hRM⟩)
        simp [F, hnotRM]
    have hfp : measureProb ψ (univ.filter fun w ↦ outFlag w = true) ≤ 1 / 3 := by
      have h1 := hWS.1
      rwa [show (univ.filter fun w : Fin W → Bool ↦
          outFlag w = true ∧ F (w ∘ weakSearchOutJ nWS (subDeciderAnc n m k wAlph ε)) = 0) =
          univ.filter fun w : Fin W → Bool ↦ outFlag w = true from by ext w; simp [hF_all0]] at h1
    have hcompl := measureProb_compl ψ (univ.filter fun w ↦ outFlag w = true)
    rw [Circuit.norm_run, one_pow, show (univ.filter fun w : Fin W → Bool ↦ outFlag w = true)ᶜ =
        univ.filter fun w : Fin W → Bool ↦ outFlag w = false from by ext w; simp] at hcompl
    refine (by linarith : 2 / 3 ≤ measureProb ψ (univ.filter fun w ↦ outFlag w = false)).trans
      (measureProb_mono _ fun w hw ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact ⟨hw, lt_of_lt_of_le (BitString.equivFin nWS _).isLt (two_pow_matchSearchBits_le hn)⟩
  · -- Gate size bound `Õ(ε⁻¹ √(mn/k))`
    have hlenWS := hWS.2.2.1
    have hanc_r : (subDeciderAnc n m k wAlph ε : ℝ) ≤
        6 * (nWS : ℝ) + 8 * (nIdx : ℝ) + 24 * ((wAdd : ℝ) + 1) ^ 2 +
          3 * (wAlph : ℝ) + 7 * (p : ℝ) + 20 := by exact_mod_cast subDeciderAnc_le n m k wAlph ε
    have hinner :
        ((substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length : ℝ) + (nWS : ℝ) +
          2 * (subDeciderAnc n m k wAlph ε : ℝ) + 4 ≤
        (2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
          (72 * (nIdx : ℝ) + 2 * (nWS : ℝ) + 254 * ((wAdd : ℝ) + 1) ^ 2 +
            12 * (wAlph : ℝ) + 27) +
        (p : ℝ) ^ 2 + 144 * (p : ℝ) + 45 * (nWS : ℝ) + 17 * (nIdx : ℝ) +
        48 * ((wAdd : ℝ) + 1) ^ 2 + 6 * (wAlph : ℝ) + 87 := by
      by_cases hmk : m ≤ k
      · have hD_nat_mk : (substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length ≤
            32 * nWS + 43 := by
          unfold substringDeciderCircuit subDeciderCheckValid
          simp only [hmk, ↓reduceIte, List.length_append, List.length_singleton]
          refine (Nat.add_le_add_right (Nat.add_le_add_right
            (length_ltConstCircuit_le (n - m + 1) _ _ _ _ _ _ _ _ _ _) _) _).trans ?_; omega
        have hD_r : ((substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length : ℝ) ≤
            32 * (nWS : ℝ) + 43 := by exact_mod_cast hD_nat_mk
        have hfac_nn : 0 ≤ (72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
            (72 * (nIdx : ℝ) + 2 * (nWS : ℝ) + 254 * ((wAdd : ℝ) + 1) ^ 2 +
              12 * (wAlph : ℝ) + 27) := by positivity
        nlinarith [hD_r, hanc_r, sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) p,
          Nat.cast_nonneg (α := ℝ) nIdx, Nat.cast_nonneg (α := ℝ) wAdd,
          Nat.cast_nonneg (α := ℝ) wAlph]
      · have h2p_le := h2p_bound (by omega)
        have hD_r : ((substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length : ℝ) ≤
            (2 ^ p : ℝ) * (72 * (nIdx : ℝ) + 2 * (nWS : ℝ) + 254 * ((wAdd : ℝ) + 1) ^ 2 +
              12 * (wAlph : ℝ) + 27) +
            (p : ℝ) ^ 2 + 130 * (p : ℝ) + 32 * (nWS : ℝ) + (nIdx : ℝ) + 43 := by
          exact_mod_cast length_substringDeciderCircuit_le (k := k) (ε := ε) hmn T' P'
        have hcoef_nn : (0 : ℝ) ≤ 72 * (nIdx : ℝ) + 2 * (nWS : ℝ) +
            254 * ((wAdd : ℝ) + 1) ^ 2 + 12 * (wAlph : ℝ) + 27 := by positivity
        nlinarith [hD_r, hanc_r, h2p_le, hcoef_nn]
    have hmid :
        (boostReps nWS : ℝ) * (((substringDeciderCircuit (k := k) (ε := ε) hmn T' P').length : ℝ) +
            (nWS : ℝ) + 2 * (subDeciderAnc n m k wAlph ε : ℝ) + 4) +
          100 * ((boostReps nWS : ℝ) ^ 2 + 1) ≤
        (boostReps nWS : ℝ) *
          ((2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) *
            (72 * (nIdx : ℝ) + 2 * (nWS : ℝ) + 254 * ((wAdd : ℝ) + 1) ^ 2 +
              12 * (wAlph : ℝ) + 27) +
            (p : ℝ) ^ 2 + 144 * (p : ℝ) + 45 * (nWS : ℝ) + 17 * (nIdx : ℝ) +
            48 * ((wAdd : ℝ) + 1) ^ 2 + 6 * (wAlph : ℝ) + 87) +
          100 * ((boostReps nWS : ℝ) ^ 2 + 1) := by gcongr
    have hmul := mul_le_mul (by linarith : 256 * Real.sqrt (2 * (2 ^ nWS : ℝ)) + 128 ≤
        512 * Real.sqrt (n : ℝ) + 128) hmid (by positivity) (by positivity)
    unfold C approxKMismatchCircuit; linarith
  · -- Query decomposition and explicit query-count bound
    let Dops := substringDeciderOps (k := k) (ε := ε) hmn T' P'
    let ops := weakSearchOps nWS (subDeciderAnc n m k wAlph ε) Dops id
    refine ⟨ops, toCircuit_weakSearchOps nWS _ (toCircuit_substringDeciderOps hmn T' P') id,
      allElemOver_weakSearchOps nWS _ (allElemOver_substringDeciderOps hmn T' P') id,
      allCallsSat_weakSearchOps nWS _ id
        (fun e tag sub h ↦ by cases tag <;> exact isXorQueryCall_mapWires e h)
        (fun e tag sub h ↦ by
          cases tag <;> exact isXorQueryCall_mapWires e (isXorQueryCall_circuitInv h))
        (allCallsSat_substringDeciderOps hmn T' P'), ?_⟩
    have hcF := callCountPred_weakSearchOps nWS (subDeciderAnc n m k wAlph ε)
      (fun t ↦ decide (t = false)) Dops id
    have hcT := callCountPred_weakSearchOps nWS (subDeciderAnc n m k wAlph ε)
      (fun t ↦ decide (t = true)) Dops id
    rw [QueryOp.callCount_eq_callCountPred false ops, QueryOp.callCount_eq_callCountPred true ops,
      hcF, hcT]
    simp only [id_eq]
    by_cases hmk : m ≤ k
    · have hc0 (b : Bool) : QueryOp.callCountPred (fun t ↦ decide (t = b)) Dops = 0 := by
        have hc := callCount_substringDeciderOps (k := k) (ε := ε) hmn T' P' b
        rw [QueryOp.callCount_eq_callCountPred] at hc; simpa [Dops, hmk] using hc
      rw [hc0 false, hc0 true]; simp only [mul_zero, add_zero, Nat.cast_zero]; positivity
    · have hc2 (b : Bool) :
          QueryOp.callCountPred (fun t ↦ decide (t = b)) Dops = 2 * (2 ^ p - 1) := by
        have hc := callCount_substringDeciderOps (k := k) (ε := ε) hmn T' P' b
        rw [QueryOp.callCount_eq_callCountPred] at hc; simpa [Dops, hmk] using hc
      rw [hc2 false, hc2 true]
      have hw1 : 1 ≤ 2 ^ weakSearchPhaseBits nWS := Nat.one_le_two_pow
      have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
      push_cast [hw1, hp1]
      have houter : (2 + 4 * (2 ^ weakSearchPhaseBits nWS : ℝ)) * (boostReps nWS : ℝ) +
            4 * ((2 ^ weakSearchPhaseBits nWS : ℝ) - 1) * (boostReps nWS : ℝ) ≤
          (128 * Real.sqrt (n : ℝ) + 14) * (boostReps nWS : ℝ) := by
        have h2w := two_pow_weakSearchPhaseBits_le nWS
        have hboost : (0 : ℝ) ≤ boostReps nWS := Nat.cast_nonneg _
        nlinarith [hsqrt_le]
      have hinner : 4 * ((2 ^ p : ℝ) - 1) ≤
          4 * (2 + 72 * π * Real.sqrt 2 * ε⁻¹ * Real.sqrt ((m : ℝ) / (k : ℝ))) := by
        linarith [h2p_bound (by omega)]
      have h1r : (1 : ℝ) ≤ (2 ^ p : ℝ) := by exact_mod_cast hp1
      nlinarith [mul_le_mul houter hinner (by linarith) (by positivity)]

/-! ### Concrete non-degenerate joint non-vacuity witnesses -/

/-- Concrete 1-bit encoding `Bool ↪ BitString 1` for binary-alphabet non-vacuity witnesses. -/
@[expose] def boolBitEnc : Bool ↪ BitString 1 :=
  ⟨fun b _ ↦ b, fun _ _ h ↦ congrFun h 0⟩

/-- Joint non-vacuity witness for `approxKMismatch` in the YES regime on a non-trivial instance:
`T = [false, true, false, true, true, false]` (`n = 6`), `P = [true, false, true]` (`m = 3`),
`k = 1`, `ε = 1/2`. Alignment `j = 1` matches `P` with distance `0 ≤ 1`, while alignments
`j = 0, 2, 3` have strictly positive mismatch counts. -/
theorem approxKMismatch_nonvacuity_yes :
    let T : List Bool := [false, true, false, true, true, false]
    let P : List Bool := [true, false, true]
    let nWS := matchSearchBits 6 3
    let nIdx := nextPow2Exp 3
    let wAdd := matchAddBits 6 3
    let T' : BitString wAdd → BitString 1 := fun z ↦
      if h : (BitString.equivFin wAdd z : ℕ) < 6 then
        boolBitEnc (T[BitString.equivFin wAdd z]'(by omega)) else zeroBits 1
    let P' : BitString nIdx → BitString 1 := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < 3 then
        boolBitEnc (P[BitString.equivFin nIdx z]'(by omega)) else zeroBits 1
    let C := approxKMismatchCircuit (n := 6) (m := 3) (k := 1) (ε := 1 / 2) (by decide) T' P'
    let W := weakSearchWidth nWS (subDeciderAnc 6 3 1 1 (1 / 2))
    let ψ := Circuit.run C (zeroBits W)
    let outJ (w : Fin W → Bool) : ℕ :=
      (BitString.equivFin nWS (w ∘ weakSearchOutJ nWS (subDeciderAnc 6 3 1 1 (1 / 2))) : ℕ)
    let outFlag (w : Fin W → Bool) : Bool :=
      w (weakSearchOutFlag nWS (subDeciderAnc 6 3 1 1 (1 / 2)))
    2 / 3 ≤ measureProb ψ (@Finset.filter _ (fun w ↦
      outFlag w = true ∧ outJ w ≤ 6 - 3 ∧
        IsRMismatch (substring T (outJ w) (outJ w + 3)) P ((1 + (1 / 2 : ℝ)) * (1 : ℕ)))
      (Classical.decPred _) univ) := by
  intro T P nWS nIdx wAdd T' P' C W ψ outJ outFlag
  have hmain := approxKMismatch (α := Bool) (n := 6) (m := 3) (k := 1) (wAlph := 1) (ε := 1 / 2)
    boolBitEnc T P rfl rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  refine hmain.1 ((hasKMismatch_iff T P 1).mpr ⟨1, by decide, ?_⟩)
  have hsub : substring T 1 (1 + P.length) = P := rfl
  rw [hsub, hammingDistance_self]; exact bot_le

/-- Joint non-vacuity witness for `approxKMismatch` in the NO regime on a non-trivial instance:
`T = [false, false, false, false, false, false]` (`n = 6`), `P = [true, true, true]` (`m = 3`),
`k = 1`, `ε = 1/2`. Every alignment `j ∈ [0..3]` has Hamming distance `3 > (1 + 1/2) * 1`. -/
theorem approxKMismatch_nonvacuity_no :
    let T : List Bool := [false, false, false, false, false, false]
    let P : List Bool := [true, true, true]
    let nWS := matchSearchBits 6 3
    let nIdx := nextPow2Exp 3
    let wAdd := matchAddBits 6 3
    let T' : BitString wAdd → BitString 1 := fun z ↦
      if h : (BitString.equivFin wAdd z : ℕ) < 6 then
        boolBitEnc (T[BitString.equivFin wAdd z]'(by omega)) else zeroBits 1
    let P' : BitString nIdx → BitString 1 := fun z ↦
      if h : (BitString.equivFin nIdx z : ℕ) < 3 then
        boolBitEnc (P[BitString.equivFin nIdx z]'(by omega)) else zeroBits 1
    let C := approxKMismatchCircuit (n := 6) (m := 3) (k := 1) (ε := 1 / 2) (by decide) T' P'
    let W := weakSearchWidth nWS (subDeciderAnc 6 3 1 1 (1 / 2))
    let ψ := Circuit.run C (zeroBits W)
    let outJ (w : Fin W → Bool) : ℕ :=
      (BitString.equivFin nWS (w ∘ weakSearchOutJ nWS (subDeciderAnc 6 3 1 1 (1 / 2))) : ℕ)
    let outFlag (w : Fin W → Bool) : Bool :=
      w (weakSearchOutFlag nWS (subDeciderAnc 6 3 1 1 (1 / 2)))
    2 / 3 ≤ measureProb ψ (univ.filter fun w ↦ outFlag w = false ∧ outJ w < 2 * 6) := by
  intro T P nWS nIdx wAdd T' P' C W ψ outJ outFlag
  have hmain := approxKMismatch (α := Bool) (n := 6) (m := 3) (k := 1) (wAlph := 1) (ε := 1 / 2)
    boolBitEnc T P rfl rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  refine hmain.2.1 fun hRM_ex ↦ ?_
  obtain ⟨i, hi_len, hRM⟩ := (hasRMismatch_iff T P ((1 + (1 / 2 : ℝ)) * (1 : ℕ))).mp hRM_ex
  have hsub_eq : substring T i (i + P.length) = [false, false, false] := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [T, P] at hi_len; omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  rw [hsub_eq, isRMismatch_iff_of_length_eq
    (show ([false, false, false] : List Bool).length = P.length from rfl)] at hRM
  have hhd : hammingDist (fun t : Fin ([false, false, false] : List Bool).length ↦
      ([false, false, false])[t])
      (fun t : Fin ([false, false, false] : List Bool).length ↦
        P[t.cast (show ([false, false, false] : List Bool).length = P.length from rfl)]) = 3 := by
    change hammingDist (fun t : Fin 3 ↦ ([false, false, false])[t])
      (fun t : Fin 3 ↦ ([true, true, true])[t]) = 3; decide
  rw [hhd] at hRM; norm_num at hRM

/-- Joint non-vacuity witness for `approxBoundedHammingDecider` on non-trivial 4-bit strings:
`X = [false, true, false, true]`, `Y = [false, false, false, true]` (distance `1 ≤ 1`, YES case)
and `Z = [true, false, true, false]` (distance `4 > 3/2`, NO case), with `m = 4`, `k = 1`,
`ε = 1/2`. -/
theorem approxBoundedHammingDecider_nonvacuity :
    let X : List Bool := [false, true, false, true]
    let Y : List Bool := [false, false, false, true]
    let Z : List Bool := [true, false, true, false]
    let encFn (L : List Bool) (hL : L.length = 4) : BitString (nextPow2Exp 4) → BitString 1 :=
      fun z ↦ if h : (BitString.equivFin (nextPow2Exp 4) z : ℕ) < 4 then
        boolBitEnc (L[BitString.equivFin (nextPow2Exp 4) z]'(by omega)) else zeroBits 1
    let W := deciderCoreWidth 4 1 (mismatchAncWidth (nextPow2Exp 4) 1) (1 / 2)
    9 / 10 ≤ measureProb
      (Circuit.run (approxHammingDeciderCircuit 4 1 (1 / 2) (encFn X rfl) (encFn Y rfl))
        (zeroBits W))
      (univ.filter fun w ↦
        w (deciderCoreOutBit 4 1 (mismatchAncWidth (nextPow2Exp 4) 1) (1 / 2)) = true) ∧
    9 / 10 ≤ measureProb
      (Circuit.run (approxHammingDeciderCircuit 4 1 (1 / 2) (encFn X rfl) (encFn Z rfl))
        (zeroBits W))
      (univ.filter fun w ↦
        w (deciderCoreOutBit 4 1 (mismatchAncWidth (nextPow2Exp 4) 1) (1 / 2)) = false) := by
  intro X Y Z encFn W
  have hY := approxBoundedHammingDecider (α := Bool) (wAlph := 1) (m := 4) (k := 1) (ε := 1 / 2)
    boolBitEnc X Y rfl rfl (by decide) (by norm_num) (by norm_num)
  have hZ := approxBoundedHammingDecider (α := Bool) (wAlph := 1) (m := 4) (k := 1) (ε := 1 / 2)
    boolBitEnc X Z rfl rfl (by decide) (by norm_num) (by norm_num)
  refine ⟨hY.1 ?_, hZ.2.1 ?_⟩
  · rw [hammingDistance_of_length_eq (show X.length = Y.length from rfl)]
    exact_mod_cast (by decide : hammingDist (fun i : Fin X.length ↦ X[i])
      (fun i : Fin X.length ↦ Y[i.cast (show X.length = Y.length from rfl)]) ≤ 1)
  · rw [isRMismatch_iff_of_length_eq (show X.length = Z.length from rfl), not_le]
    have hd : hammingDist (fun i : Fin X.length ↦ X[i])
        (fun i : Fin X.length ↦ Z[i.cast (show X.length = Z.length from rfl)]) = 4 := by decide
    rw [hd]; norm_num

/-- Joint non-vacuity witness for `weakSearch` on a non-trivial 3-valued function
`F : (Fin 2 → Bool) → Fin 3` taking all three values `0, 1, 2`, realized by a single `CNOT`
decider circuit `D` on `2 + 1 + 0 = 3` qubits (`F(b₀, b₁) = 0` when `b₀ = false`, `1` when
`b₀ = true ∧ b₁ = true`, and `2` when `b₀ = true ∧ b₁ = false`). -/
theorem weakSearch_nonvacuity :
    let F : (Fin 2 → Bool) → Fin 3 := fun j ↦
      if j 0 = false then 0 else if j 1 = true then 1 else 2
    let D : Circuit (2 + 1 + 0) :=
      [placeCnot (a := (⟨0, by decide⟩ : Fin (2 + 1 + 0)))
        (b := (⟨2, by decide⟩ : Fin (2 + 1 + 0))) (by decide)]
    let B := weakSearchCircuit 2 0 D
    let ψ := Circuit.run B (zeroBits (weakSearchWidth 2 0))
    measureProb ψ (univ.filter fun w ↦
      w (weakSearchOutFlag 2 0) = true ∧ F (w ∘ weakSearchOutJ 2 0) = 0) ≤ 1 / 3 ∧
    2 / 3 ≤ measureProb ψ (univ.filter fun w ↦
      w (weakSearchOutFlag 2 0) = true ∧
        (F (w ∘ weakSearchOutJ 2 0) = 1 ∨ F (w ∘ weakSearchOutJ 2 0) = 2)) := by
  intro F D B ψ
  have hD : ∀ j : Fin 2 → Bool, F j = 0 ∨ F j = 1 →
      (2 / 3 : ℝ) ≤ measureProb (Circuit.run D (deciderBasis 2 0 j false))
        (univ.filter fun w ↦
          (fun i : Fin 2 ↦ w ⟨i.val, by omega⟩) = j ∧ w ⟨2, by omega⟩ = decide (F j = 1)) := by
    intro j hj
    simp only [D, Circuit.run, Circuit.eval_cons, Circuit.eval_nil, eval_placeCnot_ket,
      measureProb_ket]
    have hJ (b : Bool) : (fun i : Fin 2 ↦
        Function.update (deciderBasis 2 0 j false) ⟨2, by decide⟩ b ⟨i.val, by omega⟩) = j := by
      ext i
      rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      exact deciderBasis_apply_lt j false ⟨i.val, by omega⟩ i.isLt
    have hbit : j 0 = decide (F j = 1) := by
      cases h0' : j 0 <;> cases h1' : j 1 <;> simp [F, h0', h1'] at hj ⊢
    simp only [mem_filter, mem_univ, hJ, Function.update_self,
      deciderBasis_apply_eq (n := 2) (x := 0) j false ⟨2, by decide⟩ rfl,
      deciderBasis_apply_lt (n := 2) (x := 0) j false ⟨0, by decide⟩ (by decide),
      Bool.false_xor]
    split_ifs with heq <;> [norm_num; exact absurd (by simpa using hbit) heq]
  have hWS := weakSearch F D hD
  refine ⟨hWS.1, hWS.2.1 ⟨fun _ ↦ true, by simp [F]⟩⟩

end Papers.arxiv_2510_02399
