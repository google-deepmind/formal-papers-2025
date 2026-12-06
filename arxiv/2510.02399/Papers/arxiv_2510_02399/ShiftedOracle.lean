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

public import Papers.arxiv_2510_02399.ApproxHammingDecider
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coherent Shifted-Index Mismatch Oracle

This module builds the coherent shifted-index mismatch phase oracle `T[j + i] ≠ P[i]` used inside
Algorithm 5 (`ApproxBoundedDistMatching`, `main.tex:828-842`) of `arXiv:2510.02399`. Both the
fixed-`j` inner oracle (`shiftedMismatchInnerOracle`, using `xorConstLayer`) and the coherent
outer oracle (`shiftedMismatchFullOracle`, reading `j` from the Weak Search index register via
`cnotCopy`) are constructed using `cleanReversible (carryLookaheadAdd wAdd)` and `xorQuery`,
together with exact ket evaluation (`eval_shiftedMismatchFullOracle_ket`) and explicit
gate-count bounds.

## Main definitions

- `Papers.arxiv_2510_02399.matchSearchBits`: index width `max 1 ⌈log₂(n - m + 1)⌉` for Weak
  Search over alignments `j ∈ [0..n - m]`.
- `Papers.arxiv_2510_02399.matchAddBits`: carry-free addition width for `j + i`.
- `Papers.arxiv_2510_02399.shiftedMismatchInnerOracle`: fixed-`j` controlled phase oracle for
  `i < m ∧ T'[j + i] ≠ P'[i]`.
- `Papers.arxiv_2510_02399.shiftedMismatchFullOracle`: coherent outer controlled phase oracle
  reading `j` from the first `matchSearchBits n m` wires.

## Main results

- `Papers.arxiv_2510_02399.eval_shiftedMismatchInnerOracle_ket`: exact ket action of
  `shiftedMismatchInnerOracle`.
- `Papers.arxiv_2510_02399.eval_shiftedMismatchFullOracle_ket`: exact ket action of
  `shiftedMismatchFullOracle` on basis states with coherent `j` register.
- `Papers.arxiv_2510_02399.length_shiftedMismatchFullOracle_le`: explicit gate-count bound per
  oracle call.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Cslib.Circuits.Boolean Finset Real

/-! ### Bit-width helpers and ancilla layouts -/

/-- Number of index qubits for Weak Search over `j ∈ [0..n - m]`: `max 1 ⌈log₂(n - m + 1)⌉`,
guaranteeing `1 ≤ nWS` and `n - m + 1 ≤ 2^nWS ≤ 2n` for all `1 ≤ n`. -/
@[expose] def matchSearchBits (n m : ℕ) : ℕ :=
  max 1 (nextPow2Exp (n - m + 1))

/-- Adder bit-width `max (matchSearchBits n m) (nextPow2Exp n)` so `j + i < 2^wAdd` without
wraparound for all `j ≤ n - m` and `i < m`. -/
@[expose] def matchAddBits (n m : ℕ) : ℕ :=
  max (matchSearchBits n m) (nextPow2Exp n)

/-- `matchSearchBits n m ≤ matchAddBits n m`. -/
theorem matchSearchBits_le_matchAddBits (n m : ℕ) : matchSearchBits n m ≤ matchAddBits n m :=
  le_max_left _ _

/-- For `m ≤ n`, `nextPow2Exp m ≤ matchAddBits n m`. -/
theorem nextPow2Exp_le_matchAddBits {n m : ℕ} (hmn : m ≤ n) :
    nextPow2Exp m ≤ matchAddBits n m :=
  (Nat.clog_mono_right 2 hmn).trans (le_max_right _ _)

/-- `1 ≤ matchSearchBits n m`. -/
theorem one_le_matchSearchBits (n m : ℕ) : 1 ≤ matchSearchBits n m :=
  le_max_left 1 _

/-- `n - m + 1 ≤ 2 ^ matchSearchBits n m`. -/
theorem le_two_pow_matchSearchBits (n m : ℕ) : n - m + 1 ≤ 2 ^ matchSearchBits n m :=
  (le_nextPow2 (n - m + 1)).trans (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))

/-- For `1 ≤ n`, `2 ^ matchSearchBits n m ≤ 2 * n`. -/
theorem two_pow_matchSearchBits_le {n m : ℕ} (hn : 1 ≤ n) :
    2 ^ matchSearchBits n m ≤ 2 * n := by
  unfold matchSearchBits
  rcases le_or_gt (nextPow2Exp (n - m + 1)) 1 with hle | hgt
  · rw [max_eq_left hle]; omega
  · rw [max_eq_right hgt.le]
    have hlt : 2 ^ (nextPow2Exp (n - m + 1) - 1) < n - m + 1 := by
      by_contra hge
      exact absurd (nextPow2Exp_le_of_le_pow (le_of_not_gt hge)) (by omega)
    have hpow : 2 ^ nextPow2Exp (n - m + 1) = 2 * 2 ^ (nextPow2Exp (n - m + 1) - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

/-- Ancilla count inside the shifted mismatch phase oracle `i < m ∧ T'[j + i] ≠ P'[i]`:
`nIdx` scratch + `(leCircuit nIdx).size + 1` cmp ancillas + `1` (`bLt`) +
`wAdd` (`regJExt`) + `wAdd` (`regIExt`) + `wAdd` (`regSum`) + `((carryLookaheadAdd wAdd).size + 1)`
+ `wAlph` (`regA`) + `wAlph` (`regB`) + `wAlph` (`regNeqA`) + `1` (`bNeq`) + `1` (`bRes`). -/
@[expose] def shiftedAncWidth (nIdx wAdd wAlph : ℕ) : ℕ :=
  nIdx + ((leCircuit nIdx).size + 1) + 1 +
    wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1) +
    wAlph + wAlph + wAlph + 1 + 1

/-- Expanded sum formula for `shiftedAncWidth`. -/
theorem shiftedAncWidth_eq_add (nIdx wAdd wAlph : ℕ) :
    shiftedAncWidth nIdx wAdd wAlph =
      nIdx + ((leCircuit nIdx).size + 1) + 1 +
        wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1) +
        wAlph + wAlph + wAlph + 1 + 1 := rfl

/-- Ancilla count `x` of `substringDeciderCircuit` (`nWS + 1 + x` total qubits):
`nWS` scratch + `(leCircuit nWS).size + 1` cmp ancillas + `1` (`bValid`) +
`deciderCoreWidth m k (shiftedAncWidth nIdx wAdd wAlph) ε`. -/
@[expose] noncomputable def subDeciderAnc (n m k wAlph : ℕ) (ε : ℝ) : ℕ :=
  let nWS := matchSearchBits n m
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  nWS + ((leCircuit nWS).size + 1) + 1 +
    deciderCoreWidth m k (shiftedAncWidth nIdx wAdd wAlph) ε

/-- Expanded sum formula for `subDeciderAnc`. -/
theorem subDeciderAnc_eq_add (n m k wAlph : ℕ) (ε : ℝ) :
    subDeciderAnc n m k wAlph ε =
      matchSearchBits n m + ((leCircuit (matchSearchBits n m)).size + 1) + 1 +
        deciderCoreWidth m k (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph) ε := rfl

/-- Embedding of the `deciderCoreWidth` block inside `substringDeciderCircuit`. -/
@[expose] noncomputable def subDeciderCoreEmb (n m k wAlph : ℕ) (ε : ℝ) :
    Fin (deciderCoreWidth m k (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph) ε) ↪
      Fin (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  blockEmb
    (matchSearchBits n m + 1 + matchSearchBits n m + ((leCircuit (matchSearchBits n m)).size + 1) +
      1)
    (by dsimp only [subDeciderAnc]; omega)

/-- Value of `subDeciderCoreEmb`. -/
theorem subDeciderCoreEmb_apply_val (n m k wAlph : ℕ) (ε : ℝ)
    (i : Fin (deciderCoreWidth m k (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph) ε)) :
    (subDeciderCoreEmb n m k wAlph ε i).val =
      i.val + (matchSearchBits n m + 1 + matchSearchBits n m +
        ((leCircuit (matchSearchBits n m)).size + 1) + 1) := by
  unfold subDeciderCoreEmb
  exact blockEmb_apply_val ..

/-- Embedding of the `countWidth` block inside `substringDeciderCircuit`. -/
@[expose] noncomputable def subDeciderCntEmb (n m k wAlph : ℕ) (ε : ℝ) :
    Fin (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m)
      (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph)) ↪
      Fin (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  (blockEmb 1 (by rw [deciderCoreWidth_eq_add]; omega)).trans (subDeciderCoreEmb n m k wAlph ε)

/-- Value of `subDeciderCntEmb`. -/
theorem subDeciderCntEmb_apply_val (n m k wAlph : ℕ) (ε : ℝ)
    (i : Fin (countWidth (deciderPhaseBits m k ε) (nextPow2Exp m)
      (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph))) :
    (subDeciderCntEmb n m k wAlph ε i).val =
      i.val + 1 + (matchSearchBits n m + 1 + matchSearchBits n m +
        ((leCircuit (matchSearchBits n m)).size + 1) + 1) := by
  unfold subDeciderCntEmb
  simp only [Function.Embedding.trans_apply, subDeciderCoreEmb_apply_val, blockEmb_apply_val]

/-- Helper: zero-extend `x : BitString a` to `BitString b` (when `a ≤ b`), preserving `equivFin`. -/
private theorem val_equivFin_zeroExtend_eq {a b : ℕ} (hab : a ≤ b) (x : BitString a) :
    (BitString.equivFin b (BitString.zeroExtend (d' := b) x) : ℕ) =
      (BitString.equivFin a x : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  let e : Fin a ↪ Fin b := ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hab⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsum :
      ∑ i : Fin b, (BitString.zeroExtend (d' := b) x i).toNat * 2 ^ i.val =
      ∑ i ∈ univ.map e, (BitString.zeroExtend (d' := b) x i).toNat * 2 ^ i.val := by
    symm
    refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
    have hge : a ≤ i.val := by
      by_contra hlt
      exact hi (mem_map.mpr ⟨⟨i.val, not_le.mp hlt⟩, mem_univ _, rfl⟩)
    simp [BitString.zeroExtend, show ¬(i.val < a) by omega]
  rw [hsum, sum_map]
  refine sum_congr rfl fun i _ ↦ ?_
  change (if h : i.val < a then x ⟨i.val, h⟩ else false).toNat * 2 ^ i.val =
    (x i).toNat * 2 ^ i.val
  simp [i.isLt]

/-! ### Inner (fixed-`j`) shifted mismatch phase oracle -/

/-- Compute stage of `shiftedMismatchInnerOracle` (independent of control wire `r`). -/
private noncomputable def shiftedMismatchInnerCompute {p nIdx nWS wAdd wAlph : ℕ} (m : ℕ)
    (hWS_add : nWS ≤ wAdd) (hIdx_add : nIdx ≤ wAdd)
    (T' : BitString wAdd → BitString wAlph) (P' : BitString nIdx → BitString wAlph)
    (j : BitString nWS) :
    Circuit (countWidth p nIdx (shiftedAncWidth nIdx wAdd wAlph)) :=
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let W := countWidth p nIdx ancF
  let regX : Fin nIdx ↪ Fin W := trialRegA p nIdx ancF
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  let eConst : Fin nIdx ↪ Fin W := (blockEmb 0 (by unfold ancF shiftedAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin W :=
    (blockEmb nIdx (by unfold ancF shiftedAncWidth; omega)).trans anc
  let bLt : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF shiftedAncWidth; omega⟩
  let eJExt : Fin wAdd ↪ Fin W :=
    (blockEmb off0 (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eJLow : Fin nWS ↪ Fin W := (blockEmb 0 (by omega : 0 + nWS ≤ wAdd)).trans eJExt
  let eIExt : Fin wAdd ↪ Fin W :=
    (blockEmb (off0 + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eILow : Fin nIdx ↪ Fin W := (blockEmb 0 (by omega : 0 + nIdx ≤ wAdd)).trans eIExt
  let eSum : Fin wAdd ↪ Fin W :=
    (blockEmb (off0 + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eAddAnc : Fin ((carryLookaheadAdd wAdd).size + 1) ↪ Fin W :=
    (blockEmb (off0 + wAdd + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eA : Fin wAlph ↪ Fin W :=
    (blockEmb off1 (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eB : Fin wAlph ↪ Fin W :=
    (blockEmb (off1 + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin W :=
    (blockEmb (off1 + wAlph + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let bNeq : Fin W :=
    anc ⟨off1 + wAlph + wAlph + wAlph, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  let bRes : Fin W :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  have hXA (i : Fin nIdx) (a : Fin ancF) : regX i ≠ anc a := by
    intro h; have := congrArg Fin.val h; simp [W, regX, anc] at this; omega
  have hCA_ne {α β : Type} {e₁ : α ↪ Fin ancF} {e₂ : β ↪ Fin ancF} {i : α} {l : β}
      (hne : (e₁ i).val ≠ (e₂ l).val) : (e₁.trans anc) i ≠ (e₂.trans anc) l :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hCA_l {α : Type} {e₁ : α ↪ Fin ancF} {i : α} {a : Fin ancF}
      (hne : (e₁ i).val ≠ a.val) : (e₁.trans anc) i ≠ anc a :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hCA_r {α : Type} {a : Fin ancF} {e₂ : α ↪ Fin ancF} {l : α}
      (hne : a.val ≠ (e₂ l).val) : anc a ≠ (e₂.trans anc) l :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hXA_t {α : Type} {e : α ↪ Fin ancF} (i : Fin nIdx) (l : α) :
      regX i ≠ (e.trans anc) l := hXA i (e l)
  let eBoth : Fin (wAdd + wAdd) ↪ Fin W :=
    appendEmb eJExt eIExt (fun i l ↦ by
      refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
  ltConstCircuit m regX eConst bLt eCmpA
    (fun i l ↦ hXA_t i l) (fun i ↦ hXA i _)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i l ↦ hXA_t i l)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun l ↦ by refine hCA_r ?_; dsimp only [blockEmb_apply_val]; omega) ++
  xorConstLayer j eJLow ++
  cnotCopy regX eILow (fun i l ↦ by
    intro h; exact hXA i _ h) ++
  cleanReversible (carryLookaheadAdd wAdd) eBoth eSum eAddAnc
    (fun k l ↦ Fin.addCases
      (fun i ↦ by
        rw [show eBoth (Fin.castAdd wAdd i) = eJExt i from appendEmb_castAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
      (fun i ↦ by
        rw [show eBoth (Fin.natAdd wAdd i) = eIExt i from appendEmb_natAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) k)
    (fun k l ↦ Fin.addCases
      (fun i ↦ by
        rw [show eBoth (Fin.castAdd wAdd i) = eJExt i from appendEmb_castAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
      (fun i ↦ by
        rw [show eBoth (Fin.natAdd wAdd i) = eIExt i from appendEmb_natAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) k)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) ++
  [xorQuery T' (appendEmb eSum eA
     (fun i l ↦ by refine hCA_ne ?_; dsimp only [off1, blockEmb_apply_val]; omega)),
   xorQuery P' (appendEmb regX eB (fun i l ↦ hXA_t i l))] ++
  neqCircuit eA eB eNeqA bNeq
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) ++
  [placeToffoli (a := bLt) (b := bNeq) (c := bRes)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bLt, bNeq, off1, off0] at this; omega)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bLt, bRes, off1, off0] at this; omega)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bNeq, bRes, off1, off0] at this; omega)]

/-- Inner (fixed-`j`) shifted mismatch phase oracle on `countWidth p nIdx (shiftedAncWidth ...)`:
loads constant `j` via `xorConstLayer`, adds `j + i` via `cleanReversible (carryLookaheadAdd wAdd)`,
queries `T'` at `j + i` and `P'` at `i`, compares via `neqCircuit`, applies `CZ`, and uncomputes. -/
noncomputable def shiftedMismatchInnerOracle {p nIdx nWS wAdd wAlph : ℕ} (m : ℕ)
    (hWS_add : nWS ≤ wAdd) (hIdx_add : nIdx ≤ wAdd)
    (T' : BitString wAdd → BitString wAlph) (P' : BitString nIdx → BitString wAlph)
    (j : BitString nWS) (r : Fin p) :
    Circuit (countWidth p nIdx (shiftedAncWidth nIdx wAdd wAlph)) :=
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let W := countWidth p nIdx ancF
  let ctrl : Fin W := trialRegK p nIdx ancF r
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  let bRes : Fin W :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  shiftedMismatchInnerCompute (p := p) m hWS_add hIdx_add T' P' j ++
    [placeCtrlZ (a := ctrl) (b := bRes) (by
      intro h; have := congrArg Fin.val h
      simp [W, ctrl, bRes, anc] at this; omega)] ++
    circuitInv (shiftedMismatchInnerCompute (p := p) m hWS_add hIdx_add T' P' j)

/-- Exact ket action of `shiftedMismatchInnerOracle` when `jVal + i < 2^wAdd` for `i < m`:
multiplies by `(-1)^{k r ∧ (i < m ∧ T' (j + i) ≠ P' i)}` and restores all ancillas to `false`. -/
theorem eval_shiftedMismatchInnerOracle_ket {p nIdx nWS wAdd wAlph : ℕ} (m : ℕ)
    (hWS_add : nWS ≤ wAdd) (hIdx_add : nIdx ≤ wAdd)
    (T' : BitString wAdd → BitString wAlph) (P' : BitString nIdx → BitString wAlph)
    (j : BitString nWS) (r : Fin p) (k : Fin p → Bool) (z : Fin nIdx → Bool) :
    let ancF := shiftedAncWidth nIdx wAdd wAlph
    let W := countWidth p nIdx ancF
    let x := glue (trialRegA p nIdx ancF) z (glue (trialRegK p nIdx ancF) k (zeroBits W))
    let sumIdx : BitString wAdd :=
      (BitString.equivFin wAdd).symm
        ⟨((BitString.equivFin nWS j : ℕ) + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd,
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    Circuit.eval (shiftedMismatchInnerOracle m hWS_add hIdx_add T' P' j r) (ket x) =
      (if k r && (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z))
        then (-1 : ℂ) else 1) • ket x := by
  intro ancF W x sumIdx
  let regX : Fin nIdx ↪ Fin W := trialRegA p nIdx ancF
  let anc : Fin ancF ↪ Fin W := trialRegAncChi p nIdx ancF
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  let eConst : Fin nIdx ↪ Fin W := (blockEmb 0 (by unfold ancF shiftedAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin W :=
    (blockEmb nIdx (by unfold ancF shiftedAncWidth; omega)).trans anc
  let bLt : Fin W :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF shiftedAncWidth; omega⟩
  let eJExt : Fin wAdd ↪ Fin W :=
    (blockEmb off0 (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eJLow : Fin nWS ↪ Fin W := (blockEmb 0 (by omega : 0 + nWS ≤ wAdd)).trans eJExt
  let eIExt : Fin wAdd ↪ Fin W :=
    (blockEmb (off0 + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eILow : Fin nIdx ↪ Fin W := (blockEmb 0 (by omega : 0 + nIdx ≤ wAdd)).trans eIExt
  let eSum : Fin wAdd ↪ Fin W :=
    (blockEmb (off0 + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eAddAnc : Fin ((carryLookaheadAdd wAdd).size + 1) ↪ Fin W :=
    (blockEmb (off0 + wAdd + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eA : Fin wAlph ↪ Fin W :=
    (blockEmb off1 (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eB : Fin wAlph ↪ Fin W :=
    (blockEmb (off1 + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin W :=
    (blockEmb (off1 + wAlph + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let bNeq : Fin W :=
    anc ⟨off1 + wAlph + wAlph + wAlph, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  let bRes : Fin W :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  have hx_anc (a : Fin ancF) : x (anc a) = false := by
    rw [show x = glue regX z (glue (trialRegK p nIdx ancF) k (zeroBits W)) from rfl,
      glue_of_not regX _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, regX, anc] at this; omega),
      glue_of_not (trialRegK p nIdx ancF) _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, anc] at this; omega)]
    rfl
  have hx_ctrl : x (trialRegK p nIdx ancF r) = k r := by
    rw [show x = glue regX z (glue (trialRegK p nIdx ancF) k (zeroBits W)) from rfl,
      glue_of_not regX _ _ (fun i h ↦ by
        have := congrArg Fin.val h; simp [W, regX] at this; omega),
      glue_apply_emb]
  have hx_X : x ∘ regX = z := glue_comp regX z _
  have hxor_eval {a b : ℕ} (H : BitString a → BitString b) (src : Fin a ↪ Fin W)
      (dst : Fin b ↪ Fin W) (hsd : ∀ i l, src i ≠ dst l) (y : Fin W → Bool)
      (hdst0 : ∀ i, y (dst i) = false) :
      (xorQuery H (appendEmb src dst hsd)).eval (ket y) =
        ket (glue dst (H (y ∘ src)) y) := by
    set eQ := appendEmb src dst hsd
    have hq := xorQuery_eval_ket H eQ (queryRegisters eQ y).1 (queryRegisters eQ y).2.1
      (queryRegisters eQ y).2.2
    rw [Equiv.symm_apply_apply] at hq
    rw [hq]; congr 1; ext q
    by_cases hqd : ∃ l : Fin b, dst l = q
    · obtain ⟨l, rfl⟩ := hqd
      have heq : dst l = eQ (Fin.natAdd a l) := (appendEmb_natAdd ..).symm
      rw [glue_apply_emb dst]
      conv_lhs => rw [heq]
      rw [queryRegisters_symm_response]
      simp only [queryRegisters_apply, Pi.add_apply]
      have h1 : eQ (Fin.natAdd a l) = dst l := heq.symm
      have h2 : (fun i ↦ y (eQ (Fin.castAdd b i))) = y ∘ src := by
        ext i; simp only [Function.comp_apply, show eQ (Fin.castAdd b i) = src i from
          appendEmb_castAdd ..]
      rw [h1, hdst0 l, h2]
      exact Bool.false_xor _
    · rw [glue_of_not dst _ _ (forall_not_of_not_exists hqd)]
      by_cases hqs : ∃ i : Fin a, src i = q
      · obtain ⟨i, rfl⟩ := hqs
        have heq : src i = eQ (Fin.castAdd b i) := (appendEmb_castAdd ..).symm
        conv_lhs => rw [heq]
        rw [queryRegisters_symm_query]
        simp only [queryRegisters_apply, ← heq]
      · have hnot : ¬∃ t : Fin (a + b), eQ t = q := by
          rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases
            (fun i ht ↦ hqs ⟨i, by rw [show eQ (Fin.castAdd b i) = src i from
              appendEmb_castAdd ..] at ht; exact ht⟩)
            (fun l ht ↦ hqd ⟨l, by rw [show eQ (Fin.natAdd a l) = dst l from
              appendEmb_natAdd ..] at ht; exact ht⟩) t
        rw [queryRegisters_symm_workspace _ _ _ _ q hnot]
        simp [queryRegisters_apply]
  unfold shiftedMismatchInnerOracle
  have hcomp_ket :
      ∃ y : Fin W → Bool,
        Circuit.eval (shiftedMismatchInnerCompute (p := p) m hWS_add hIdx_add T' P' j) (ket x) =
          ket y ∧
        y (trialRegK p nIdx ancF r) = k r ∧
        y bRes = (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z)) := by
    unfold shiftedMismatchInnerCompute
    simp only [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_ltConstCircuit_ket m regX eConst bLt eCmpA _ _ _ _ _ _ (fun _ ↦ hx_anc _)
      (fun _ ↦ hx_anc _), hx_X, show x bLt = false from hx_anc _, Bool.false_xor]
    let x1 := Function.update x bLt (decide ((BitString.equivFin nIdx z : ℕ) < m))
    rw [eval_xorConstLayer_ket j eJLow x1]
    let x2 := glue eJLow (fun i ↦ x1 (eJLow i) ^^ j i) x1
    rw [eval_cnotCopy_ket regX eILow _ x2]
    let x3 := glue eILow (fun i ↦ x2 (eILow i) ^^ x2 (regX i)) x2
    have hx3_anc (a : Fin ((carryLookaheadAdd wAdd).size + 1)) : x3 (eAddAnc a) = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eILow _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eAddAnc, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eAddAnc, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bLt, eAddAnc, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx3_J : x3 ∘ eJExt = BitString.zeroExtend (d' := wAdd) j := by
      ext i; dsimp only [Function.comp_apply, x3, x2]
      rw [glue_of_not eILow _ _ (fun l h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eILow, eIExt, eJExt, Function.Embedding.trans_apply,
          blockEmb_apply_val] at this; omega)]
      by_cases hi : i.val < nWS
      · have heq : eJExt i = eJLow ⟨i.val, hi⟩ :=
          congrArg eJExt (Fin.ext (by simp [blockEmb_apply_val]))
        rw [heq, glue_apply_emb eJLow]
        have hx1_0 : x1 (eJLow ⟨i.val, hi⟩) = false := by
          dsimp only [x1]
          rw [Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega)]
          exact hx_anc _
        simp [hx1_0, BitString.zeroExtend, hi]
      · dsimp only [x1]
        rw [glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          show x (eJExt i) = false from hx_anc _]
        simp [BitString.zeroExtend, hi]
    have hx3_I : x3 ∘ eIExt = BitString.zeroExtend (d' := wAdd) z := by
      ext i; dsimp only [Function.comp_apply, x3]
      by_cases hi : i.val < nIdx
      · have heq : eIExt i = eILow ⟨i.val, hi⟩ :=
          congrArg eIExt (Fin.ext (by simp [blockEmb_apply_val]))
        rw [heq, glue_apply_emb eILow]
        have hx2_i : x2 (eILow ⟨i.val, hi⟩) = false := by
          dsimp only [x2, x1]
          rw [glue_of_not eJLow _ _ (fun l h ↦ by
              have := congrArg Fin.val (anc.injective h)
              dsimp only [eJLow, eJExt, eILow, eIExt, Function.Embedding.trans_apply,
                blockEmb_apply_val] at this; omega),
            Function.update_of_ne (by
              intro h; have := congrArg Fin.val (anc.injective h)
              dsimp only [eILow, eIExt, bLt, off0, Function.Embedding.trans_apply,
                blockEmb_apply_val] at this; omega)]
          exact hx_anc _
        have hx2_r : x2 (regX ⟨i.val, hi⟩) = z ⟨i.val, hi⟩ := by
          dsimp only [x2, x1]
          rw [glue_of_not eJLow _ _ (fun l h ↦ by
              have := congrArg Fin.val h
              simp [W, eJLow, eJExt, regX, anc] at this; omega),
            Function.update_of_ne (by
              intro h; have := congrArg Fin.val h
              simp [W, bLt, regX, anc] at this; omega)]
          exact congrFun hx_X ⟨i.val, hi⟩
        simp [hx2_i, hx2_r, BitString.zeroExtend, hi]
      · dsimp only [x2, x1]
        rw [glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, eIExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eIExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          show x (eIExt i) = false from hx_anc _]
        simp [BitString.zeroExtend, hi]
    have heJ_I (i l : Fin wAdd) : eJExt i ≠ eIExt l := fun h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eJExt, eIExt, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
    have hx3_both : x3 ∘ appendEmb eJExt eIExt heJ_I =
        Fin.append (BitString.zeroExtend (d' := wAdd) j) (BitString.zeroExtend (d' := wAdd) z) := by
      ext q
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) q
      · rw [Function.comp_apply, appendEmb_castAdd, Fin.append_left]
        exact congrFun hx3_J i
      · rw [Function.comp_apply, appendEmb_natAdd, Fin.append_right]
        exact congrFun hx3_I i
    have hadd_eq :
        (carryLookaheadAdd wAdd).eval interpretation (x3 ∘ appendEmb eJExt eIExt heJ_I) =
          sumIdx := by
      rw [hx3_both]
      apply (BitString.equivFin wAdd).injective
      apply Fin.ext
      rw [val_eval_carryLookaheadAdd, val_equivFin_zeroExtend_eq hWS_add,
        val_equivFin_zeroExtend_eq hIdx_add]
      simp [sumIdx]
    rw [eval_cleanReversible_ket _ _ _ _ _ _ _ hx3_anc, hadd_eq]
    have hx3_sum (i : Fin wAdd) : x3 (eSum i) = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eSum, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eSum, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, bLt, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hglue_sum : glue eSum (fun i ↦ x3 (eSum i) ^^ sumIdx i) x3 = glue eSum sumIdx x3 := by
      congr 1; ext i; rw [hx3_sum i, Bool.false_xor]
    rw [hglue_sum]
    let x4 := glue eSum sumIdx x3
    have hx4_A (i : Fin wAlph) : x4 (eA i) = false := by
      dsimp only [x4, x3, x2, x1]
      rw [glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    rw [hxor_eval T' eSum eA _ x4 hx4_A, glue_comp eSum sumIdx x3]
    let x5 := glue eA (T' sumIdx) x4
    have hx5_B (i : Fin wAlph) : x5 (eB i) = false := by
      dsimp only [x5, x4, x3, x2, x1]
      rw [glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, eB, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx5_X : x5 ∘ regX = z := by
      ext i; dsimp only [Function.comp_apply, x5, x4, x3, x2, x1]
      rw [glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eA, regX, anc] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eSum, regX, anc] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eILow, eIExt, regX, anc] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eJLow, eJExt, regX, anc] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp [W, bLt, regX, anc] at this; omega)]
      exact congrFun hx_X i
    rw [hxor_eval P' regX eB _ x5 hx5_B, hx5_X]
    let x6 := glue eB (P' z) x5
    have hx6_neqA (i : Fin wAlph) : x6 (eNeqA i) = false := by
      dsimp only [x6, x5, x4, x3, x2, x1]
      rw [glue_of_not eB _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eNeqA, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx6_A : x6 ∘ eA = T' sumIdx := by
      ext i; dsimp only [Function.comp_apply, x6, x5]
      rw [glue_of_not eB _ _ (fun l h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eB, eA, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_apply_emb eA]
    have hx6_B : x6 ∘ eB = P' z := glue_comp eB _ _
    have hx6_bNeq : x6 bNeq = false := by
      dsimp only [x6, x5, x4, x3, x2, x1]
      rw [glue_of_not eB _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bNeq, bLt, off1, off0] at this; omega)]
      exact hx_anc _
    rw [eval_neqCircuit_ket eA eB eNeqA bNeq _ (fun i h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
      _ _ _ hx6_neqA, hx6_A, hx6_B, hx6_bNeq, Bool.false_xor, eval_placeToffoli_ket]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only [x6, x5, x4, x3, x2, x1]
      rw [Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp [W, bNeq, anc] at this; omega),
        glue_of_not eB _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eB, anc] at this; omega),
        glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eA, anc] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eSum, anc] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eILow, eIExt, anc] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val h
          simp [W, eJLow, eJExt, anc] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val h
          simp [W, bLt, anc] at this; omega)]
      exact hx_ctrl
    · have hbRes0 : x6 bRes = false := by
        dsimp only [x6, x5, x4, x3, x2, x1]
        rw [glue_of_not eB _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eSum _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eSum, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [bRes, bLt, off1, off0] at this; omega)]
        exact hx_anc _
      have hbLt_val : x6 bLt = decide ((BitString.equivFin nIdx z : ℕ) < m) := by
        dsimp only [x6, x5, x4, x3, x2]
        rw [glue_of_not eB _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bLt, off1, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bLt, off1, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eSum _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eSum, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega)]
        simp [x1]
      rw [Function.update_self, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bRes, bNeq] at this; omega),
        hbRes0, Bool.false_xor, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bLt, bNeq, off1, off0] at this; omega),
        hbLt_val, Function.update_self]
  obtain ⟨y, hy, hyctrl, hyres⟩ := hcomp_ket
  rw [Circuit.eval_append, Circuit.eval_append, hy, Circuit.eval_cons, Circuit.eval_nil,
    eval_placeCtrlZ_ket, hyctrl, hyres, map_smul, ← hy, eval_circuitInv,
    LinearIsometryEquiv.symm_apply_apply]

/-! ### Outer coherent shifted mismatch oracle reading `j` from the first `nWS` wires -/

/-- Structured `QueryOp` compute stage of `shiftedMismatchFullOracle`
(`false` = `T'`, `true` = `P'`). -/
private noncomputable def shiftedMismatchFullComputeOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    List (QueryOp (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) Bool) :=
  let nWS := matchSearchBits n m
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let eJ : Fin nWS ↪ Fin Wtot := blockEmb 0 (by dsimp only [Wtot]; omega)
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let regX : Fin nIdx ↪ Fin Wtot := (trialRegA p nIdx ancF).trans eCnt
  let anc : Fin ancF ↪ Fin Wtot := (trialRegAncChi p nIdx ancF).trans eCnt
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  have hWS_add : nWS ≤ wAdd := matchSearchBits_le_matchAddBits n m
  have hIdx_add : nIdx ≤ wAdd := nextPow2Exp_le_matchAddBits hmn
  let eConst : Fin nIdx ↪ Fin Wtot := (blockEmb 0 (by unfold ancF shiftedAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin Wtot :=
    (blockEmb nIdx (by unfold ancF shiftedAncWidth; omega)).trans anc
  let bLt : Fin Wtot :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF shiftedAncWidth; omega⟩
  let eJExt : Fin wAdd ↪ Fin Wtot :=
    (blockEmb off0 (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eJLow : Fin nWS ↪ Fin Wtot := (blockEmb 0 (by omega : 0 + nWS ≤ wAdd)).trans eJExt
  let eIExt : Fin wAdd ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eILow : Fin nIdx ↪ Fin Wtot := (blockEmb 0 (by omega : 0 + nIdx ≤ wAdd)).trans eIExt
  let eSum : Fin wAdd ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eAddAnc : Fin ((carryLookaheadAdd wAdd).size + 1) ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eA : Fin wAlph ↪ Fin Wtot :=
    (blockEmb off1 (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eB : Fin wAlph ↪ Fin Wtot :=
    (blockEmb (off1 + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin Wtot :=
    (blockEmb (off1 + wAlph + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let bNeq : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  let bRes : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  have hXA (i : Fin nIdx) (a : Fin ancF) : regX i ≠ anc a := by
    intro h; have := congrArg Fin.val (eCnt.injective h)
    simp at this; omega
  have hCA_ne {α β : Type} {e₁ : α ↪ Fin ancF} {e₂ : β ↪ Fin ancF} {i : α} {l : β}
      (hne : (e₁ i).val ≠ (e₂ l).val) : (e₁.trans anc) i ≠ (e₂.trans anc) l :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hCA_l {α : Type} {e₁ : α ↪ Fin ancF} {i : α} {a : Fin ancF}
      (hne : (e₁ i).val ≠ a.val) : (e₁.trans anc) i ≠ anc a :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hCA_r {α : Type} {a : Fin ancF} {e₂ : α ↪ Fin ancF} {l : α}
      (hne : a.val ≠ (e₂ l).val) : anc a ≠ (e₂.trans anc) l :=
    fun h ↦ hne (congrArg Fin.val (anc.injective h))
  have hXA_t {α : Type} {e : α ↪ Fin ancF} (i : Fin nIdx) (l : α) :
      regX i ≠ (e.trans anc) l := hXA i (e l)
  have hJA (i : Fin nWS) (a : Fin ancF) : eJ i ≠ anc a := by
    intro h; have := congrArg Fin.val h
    dsimp only [eJ, anc, eCnt, blockEmb_apply_val] at this
    rw [Function.Embedding.trans_apply, subDeciderCntEmb_apply_val] at this
    omega
  let eBoth : Fin (wAdd + wAdd) ↪ Fin Wtot :=
    appendEmb eJExt eIExt (fun i l ↦ by
      refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
  QueryOp.ofElemCircuit (ltConstCircuit m regX eConst bLt eCmpA
    (fun i l ↦ hXA_t i l) (fun i ↦ hXA i _)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i l ↦ hXA_t i l)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun l ↦ by refine hCA_r ?_; dsimp only [blockEmb_apply_val]; omega)) ++
  QueryOp.ofElemCircuit (cnotCopy eJ eJLow (fun i l h ↦ hJA i _ h)) ++
  QueryOp.ofElemCircuit (cnotCopy regX eILow (fun i l h ↦ hXA i _ h)) ++
  QueryOp.ofElemCircuit (cleanReversible (carryLookaheadAdd wAdd) eBoth eSum eAddAnc
    (fun k l ↦ Fin.addCases
      (fun i ↦ by
        rw [show eBoth (Fin.castAdd wAdd i) = eJExt i from appendEmb_castAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
      (fun i ↦ by
        rw [show eBoth (Fin.natAdd wAdd i) = eIExt i from appendEmb_natAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) k)
    (fun k l ↦ Fin.addCases
      (fun i ↦ by
        rw [show eBoth (Fin.castAdd wAdd i) = eJExt i from appendEmb_castAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
      (fun i ↦ by
        rw [show eBoth (Fin.natAdd wAdd i) = eIExt i from appendEmb_natAdd ..]
        refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega) k)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)) ++
  [.call false [xorQuery T' (appendEmb eSum eA
      (fun i l ↦ by refine hCA_ne ?_; dsimp only [off1, blockEmb_apply_val]; omega))],
   .call true [xorQuery P' (appendEmb regX eB (fun i l ↦ hXA_t i l))]] ++
  QueryOp.ofElemCircuit (neqCircuit eA eB eNeqA bNeq
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i ↦ by refine hCA_l ?_; dsimp only [blockEmb_apply_val]; omega)
    (fun i l ↦ by refine hCA_ne ?_; dsimp only [blockEmb_apply_val]; omega)) ++
  QueryOp.ofElemCircuit [placeToffoli (a := bLt) (b := bNeq) (c := bRes)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bLt, bNeq, off1, off0] at this; omega)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bLt, bRes, off1, off0] at this; omega)
    (by intro h; have := congrArg Fin.val (anc.injective h)
        dsimp only [bNeq, bRes, off1, off0] at this; omega)]

/-- Compute stage of `shiftedMismatchFullOracle` (independent of control wire `r`). -/
private noncomputable def shiftedMismatchFullCompute {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  QueryOp.toCircuit (shiftedMismatchFullComputeOps (k := k) (ε := ε) hmn T' P')

/-- Outer coherent shifted mismatch oracle reading `j` from the first `nWS` wires of
`Fin (nWS + 1 + subDeciderAnc n m k wAlph ε)` via `cnotCopy` instead of `xorConstLayer`. -/
noncomputable def shiftedMismatchFullOracle {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    Circuit (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) :=
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let ctrl : Fin Wtot := eCnt (trialRegK p nIdx ancF r)
  let anc : Fin ancF ↪ Fin Wtot := (trialRegAncChi p nIdx ancF).trans eCnt
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  let bRes : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  shiftedMismatchFullCompute (k := k) (ε := ε) hmn T' P' ++
    [placeCtrlZ (a := ctrl) (b := bRes) (by
      intro h; have := congrArg Fin.val (eCnt.injective h)
      simp at this; omega)] ++
    circuitInv (shiftedMismatchFullCompute (k := k) (ε := ε) hmn T' P')

/-- Structured `QueryOp` decomposition of `shiftedMismatchFullOracle`
(`false` = `T'`, `true` = `P'`). -/
noncomputable def shiftedMismatchFullOracleOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    List (QueryOp (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) Bool) :=
  let nIdx := nextPow2Exp m
  let wAdd := matchAddBits n m
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let ctrl : Fin Wtot := eCnt (trialRegK p nIdx ancF r)
  let anc : Fin ancF ↪ Fin Wtot := (trialRegAncChi p nIdx ancF).trans eCnt
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  let bRes : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  shiftedMismatchFullComputeOps (k := k) (ε := ε) hmn T' P' ++
    [.elem (placeCtrlZ (a := ctrl) (b := bRes) (by
      intro h; have := congrArg Fin.val (eCnt.injective h)
      simp at this; omega))] ++
    QueryOp.invOp id (shiftedMismatchFullComputeOps (k := k) (ε := ε) hmn T' P')

theorem toCircuit_shiftedMismatchFullOracleOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    QueryOp.toCircuit (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r) =
      shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r := by
  simp [shiftedMismatchFullOracleOps, shiftedMismatchFullOracle, shiftedMismatchFullCompute]

theorem allElemOver_shiftedMismatchFullOracleOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    QueryOp.AllElemOver ElementaryGateSet
      (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r) := by
  have hcomp : QueryOp.AllElemOver ElementaryGateSet
      (shiftedMismatchFullComputeOps (k := k) (ε := ε) hmn T' P') := by
    simp only [shiftedMismatchFullComputeOps, QueryOp.allElemOver_append,
      QueryOp.allElemOver_cons_call, QueryOp.allElemOver_nil]
    refine ⟨⟨⟨⟨⟨⟨QueryOp.allElemOver_ofElemCircuit
        (isOver_ltConstCircuit _ _ _ _ _ _ _ _ _ _ _),
        QueryOp.allElemOver_ofElemCircuit (isOver_cnotCopy _ _ _)⟩,
        QueryOp.allElemOver_ofElemCircuit (isOver_cnotCopy _ _ _)⟩,
        QueryOp.allElemOver_ofElemCircuit (isOver_cleanReversible _ _ _ _ _ _ _)⟩,
        trivial⟩, QueryOp.allElemOver_ofElemCircuit (isOver_neqCircuit _ _ _ _ _ _ _ _)⟩,
      QueryOp.allElemOver_ofElemCircuit (fun g hg ↦ by
        simp only [List.mem_singleton] at hg; rw [hg]; exact IsElementaryGate.toffoli)⟩
  simp only [shiftedMismatchFullOracleOps, QueryOp.allElemOver_append,
    QueryOp.allElemOver_cons_elem, QueryOp.allElemOver_nil]
  exact ⟨⟨hcomp, IsElementaryGate.ctrlZ, trivial⟩,
    QueryOp.allElemOver_invOp mem_elementaryGateSet_inv id hcomp⟩

theorem allCallsSat_shiftedMismatchFullOracleOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    QueryOp.AllCallsSat (fun tag sub ↦ if tag then IsXorQueryCall P' sub else IsXorQueryCall T' sub)
      (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r) := by
  have hcomp : QueryOp.AllCallsSat
      (fun tag sub ↦ if tag then IsXorQueryCall P' sub else IsXorQueryCall T' sub)
      (shiftedMismatchFullComputeOps (k := k) (ε := ε) hmn T' P') := by
    simp only [shiftedMismatchFullComputeOps, QueryOp.allCallsSat_append,
      QueryOp.allCallsSat_cons_call, QueryOp.allCallsSat_nil]
    exact ⟨⟨⟨⟨⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _, QueryOp.allCallsSat_ofElemCircuit _ _⟩,
      QueryOp.allCallsSat_ofElemCircuit _ _⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩,
      isXorQueryCall_singleton T' _, isXorQueryCall_singleton P' _, trivial⟩,
      QueryOp.allCallsSat_ofElemCircuit _ _⟩, QueryOp.allCallsSat_ofElemCircuit _ _⟩
  simp only [shiftedMismatchFullOracleOps, QueryOp.allCallsSat_append,
    QueryOp.allCallsSat_cons_elem, QueryOp.allCallsSat_nil]
  exact ⟨⟨hcomp, trivial⟩, QueryOp.allCallsSat_invOp (fun tag sub h ↦ by
    cases tag <;> exact isXorQueryCall_circuitInv h) hcomp⟩

theorem callCount_shiftedMismatchFullOracleOps {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) (b : Bool) :
    QueryOp.callCount b (shiftedMismatchFullOracleOps (k := k) (ε := ε) hmn T' P' r) = 2 := by
  rw [QueryOp.callCount_eq_callCountPred]
  simp only [shiftedMismatchFullOracleOps, shiftedMismatchFullComputeOps,
    QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit, QueryOp.callCountPred_invOp,
    id_eq, QueryOp.callCountPred_cons_call, QueryOp.callCountPred_cons_elem,
    QueryOp.callCountPred_nil]
  cases b <;> norm_num

/-- Gate count bound for one call to `shiftedMismatchFullOracle`. -/
theorem length_shiftedMismatchFullOracle_le {n m k wAlph : ℕ} {ε : ℝ}
    (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) :
    (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r).length ≤
      66 * nextPow2Exp m + 2 * matchSearchBits n m + 254 * (matchAddBits n m + 1) ^ 2 +
        12 * wAlph + 25 := by
  have hcomp :
      (shiftedMismatchFullCompute (k := k) (ε := ε) hmn T' P').length ≤
        33 * nextPow2Exp m + matchSearchBits n m + 127 * (matchAddBits n m + 1) ^ 2 +
          6 * wAlph + 12 := by
    unfold shiftedMismatchFullCompute shiftedMismatchFullComputeOps
    simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
      QueryOp.toCircuit_cons_call, QueryOp.toCircuit_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil]
    rw [length_cnotCopy, length_cnotCopy, length_neqCircuit]
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_right
          (length_ltConstCircuit_le m _ _ _ _ _ _ _ _ _ _) _) _)
        (length_cleanReversible_le (carryLookaheadAdd (matchAddBits n m)) _ _ _ _ _ _))
      _) _) _).trans ?_
    have hadd_sz := size_carryLookaheadAdd_le (matchAddBits n m)
    nlinarith
  unfold shiftedMismatchFullOracle
  simp only [List.length_append, List.length_cons, List.length_nil, length_circuitInv]
  omega

/-- Exact ket action of `shiftedMismatchFullOracle`: on any basis state `x` with `j` on the first
`nWS` wires, `z` on `regX`, control bit `b` on `ctrl`, and clean ancillas `anc`, it multiplies
`ket x` by `(-1)^{b ∧ (z < m ∧ T'(j + z) ≠ P' z)}`. -/
theorem eval_shiftedMismatchFullOracle_ket {n m k wAlph : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (T' : BitString (matchAddBits n m) → BitString wAlph)
    (P' : BitString (nextPow2Exp m) → BitString wAlph)
    (r : Fin (deciderPhaseBits m k ε)) (j : BitString (matchSearchBits n m))
    (z : BitString (nextPow2Exp m)) (b : Bool)
    (x : Fin (matchSearchBits n m + 1 + subDeciderAnc n m k wAlph ε) → Bool)
    (hx_J : ∀ i : Fin (matchSearchBits n m), x ⟨i.val, by omega⟩ = j i)
    (hx_X : x ∘ ((trialRegA (deciderPhaseBits m k ε) (nextPow2Exp m)
      (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph)).trans
      (subDeciderCntEmb n m k wAlph ε)) = z)
    (hx_ctrl : x (subDeciderCntEmb n m k wAlph ε
      (trialRegK (deciderPhaseBits m k ε) (nextPow2Exp m)
        (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph) r)) = b)
    (hx_anc : ∀ a : Fin (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph),
      x (subDeciderCntEmb n m k wAlph ε
        (trialRegAncChi (deciderPhaseBits m k ε) (nextPow2Exp m)
          (shiftedAncWidth (nextPow2Exp m) (matchAddBits n m) wAlph) a)) = false) :
    let nWS := matchSearchBits n m
    let nIdx := nextPow2Exp m
    let wAdd := matchAddBits n m
    let sumIdx : BitString wAdd :=
      (BitString.equivFin wAdd).symm
        ⟨((BitString.equivFin nWS j : ℕ) + (BitString.equivFin nIdx z : ℕ)) % 2 ^ wAdd,
          Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    Circuit.eval (shiftedMismatchFullOracle (k := k) (ε := ε) hmn T' P' r) (ket x) =
      (if b && (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z))
        then (-1 : ℂ) else 1) • ket x := by
  intro nWS nIdx wAdd sumIdx
  let p := deciderPhaseBits m k ε
  let ancF := shiftedAncWidth nIdx wAdd wAlph
  let Wtot := nWS + 1 + subDeciderAnc n m k wAlph ε
  let eJ : Fin nWS ↪ Fin Wtot := blockEmb 0 (by dsimp only [Wtot]; omega)
  let eCnt := subDeciderCntEmb n m k wAlph ε
  let regX : Fin nIdx ↪ Fin Wtot := (trialRegA p nIdx ancF).trans eCnt
  let anc : Fin ancF ↪ Fin Wtot := (trialRegAncChi p nIdx ancF).trans eCnt
  let ctrl : Fin Wtot := eCnt (trialRegK p nIdx ancF r)
  let off0 := nIdx + ((leCircuit nIdx).size + 1) + 1
  let off1 := off0 + wAdd + wAdd + wAdd + ((carryLookaheadAdd wAdd).size + 1)
  have hWS_add : nWS ≤ wAdd := matchSearchBits_le_matchAddBits n m
  have hIdx_add : nIdx ≤ wAdd := nextPow2Exp_le_matchAddBits hmn
  let eConst : Fin nIdx ↪ Fin Wtot := (blockEmb 0 (by unfold ancF shiftedAncWidth; omega)).trans anc
  let eCmpA : Fin ((leCircuit nIdx).size + 1) ↪ Fin Wtot :=
    (blockEmb nIdx (by unfold ancF shiftedAncWidth; omega)).trans anc
  let bLt : Fin Wtot :=
    anc ⟨nIdx + ((leCircuit nIdx).size + 1), by unfold ancF shiftedAncWidth; omega⟩
  let eJExt : Fin wAdd ↪ Fin Wtot :=
    (blockEmb off0 (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eJLow : Fin nWS ↪ Fin Wtot := (blockEmb 0 (by omega : 0 + nWS ≤ wAdd)).trans eJExt
  let eIExt : Fin wAdd ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eILow : Fin nIdx ↪ Fin Wtot := (blockEmb 0 (by omega : 0 + nIdx ≤ wAdd)).trans eIExt
  let eSum : Fin wAdd ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eAddAnc : Fin ((carryLookaheadAdd wAdd).size + 1) ↪ Fin Wtot :=
    (blockEmb (off0 + wAdd + wAdd + wAdd) (by unfold ancF shiftedAncWidth off0; omega)).trans anc
  let eA : Fin wAlph ↪ Fin Wtot :=
    (blockEmb off1 (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eB : Fin wAlph ↪ Fin Wtot :=
    (blockEmb (off1 + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let eNeqA : Fin wAlph ↪ Fin Wtot :=
    (blockEmb (off1 + wAlph + wAlph) (by unfold ancF shiftedAncWidth off1 off0; omega)).trans anc
  let bNeq : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  let bRes : Fin Wtot :=
    anc ⟨off1 + wAlph + wAlph + wAlph + 1, by unfold ancF shiftedAncWidth off1 off0; omega⟩
  have hJA (i : Fin nWS) (a : Fin ancF) : eJ i ≠ anc a := by
    intro h; have := congrArg Fin.val h
    dsimp only [eJ, anc, eCnt, blockEmb_apply_val] at this
    rw [Function.Embedding.trans_apply, subDeciderCntEmb_apply_val] at this
    omega
  have hXA (i : Fin nIdx) (a : Fin ancF) : regX i ≠ anc a := by
    intro h; have := congrArg Fin.val (eCnt.injective h)
    simp at this; omega
  have hKA (a : Fin ancF) : ctrl ≠ anc a := by
    intro h; have := congrArg Fin.val (eCnt.injective h)
    simp at this; omega
  have hxor_eval {a' b' : ℕ} (H : BitString a' → BitString b') (src : Fin a' ↪ Fin Wtot)
      (dst : Fin b' ↪ Fin Wtot) (hsd : ∀ i l, src i ≠ dst l) (y : Fin Wtot → Bool)
      (hdst0 : ∀ i, y (dst i) = false) :
      (xorQuery H (appendEmb src dst hsd)).eval (ket y) =
        ket (glue dst (H (y ∘ src)) y) := by
    set eQ := appendEmb src dst hsd
    have hq := xorQuery_eval_ket H eQ (queryRegisters eQ y).1 (queryRegisters eQ y).2.1
      (queryRegisters eQ y).2.2
    rw [Equiv.symm_apply_apply] at hq
    rw [hq]; congr 1; ext q
    by_cases hqd : ∃ l : Fin b', dst l = q
    · obtain ⟨l, rfl⟩ := hqd
      have heq : dst l = eQ (Fin.natAdd a' l) := (appendEmb_natAdd ..).symm
      rw [glue_apply_emb dst]
      conv_lhs => rw [heq]
      rw [queryRegisters_symm_response]
      simp only [queryRegisters_apply, Pi.add_apply]
      have h1 : eQ (Fin.natAdd a' l) = dst l := heq.symm
      have h2 : (fun i ↦ y (eQ (Fin.castAdd b' i))) = y ∘ src := by
        ext i; simp only [Function.comp_apply, show eQ (Fin.castAdd b' i) = src i from
          appendEmb_castAdd ..]
      rw [h1, hdst0 l, h2]
      exact Bool.false_xor _
    · rw [glue_of_not dst _ _ (forall_not_of_not_exists hqd)]
      by_cases hqs : ∃ i : Fin a', src i = q
      · obtain ⟨i, rfl⟩ := hqs
        have heq : src i = eQ (Fin.castAdd b' i) := (appendEmb_castAdd ..).symm
        conv_lhs => rw [heq]
        rw [queryRegisters_symm_query]
        simp only [queryRegisters_apply, ← heq]
      · have hnot : ¬∃ t : Fin (a' + b'), eQ t = q := by
          rintro ⟨t, ht⟩
          revert ht
          refine Fin.addCases
            (fun i ht ↦ hqs ⟨i, by rw [show eQ (Fin.castAdd b' i) = src i from
              appendEmb_castAdd ..] at ht; exact ht⟩)
            (fun l ht ↦ hqd ⟨l, by rw [show eQ (Fin.natAdd a' l) = dst l from
              appendEmb_natAdd ..] at ht; exact ht⟩) t
        rw [queryRegisters_symm_workspace _ _ _ _ q hnot]
        simp [queryRegisters_apply]
  unfold shiftedMismatchFullOracle
  have hcomp_ket :
      ∃ y : Fin Wtot → Bool,
        Circuit.eval (shiftedMismatchFullCompute (k := k) (ε := ε) hmn T' P') (ket x) = ket y ∧
        y ctrl = b ∧
        y bRes = (decide ((BitString.equivFin nIdx z : ℕ) < m) && decide (T' sumIdx ≠ P' z)) := by
    unfold shiftedMismatchFullCompute shiftedMismatchFullComputeOps
    simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
      QueryOp.toCircuit_cons_call, QueryOp.toCircuit_nil, List.append_nil,
      Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_ltConstCircuit_ket m regX eConst bLt eCmpA _ _ _ _ _ _ (fun _ ↦ hx_anc _)
      (fun _ ↦ hx_anc _), hx_X, show x bLt = false from hx_anc _, Bool.false_xor]
    let x1 := Function.update x bLt (decide ((BitString.equivFin nIdx z : ℕ) < m))
    rw [eval_cnotCopy_ket eJ eJLow _ x1]
    let x2 := glue eJLow (fun i ↦ x1 (eJLow i) ^^ x1 (eJ i)) x1
    rw [eval_cnotCopy_ket regX eILow _ x2]
    let x3 := glue eILow (fun i ↦ x2 (eILow i) ^^ x2 (regX i)) x2
    have hx3_anc (a : Fin ((carryLookaheadAdd wAdd).size + 1)) : x3 (eAddAnc a) = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eILow _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eAddAnc, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun i h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eAddAnc, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bLt, eAddAnc, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx3_J : x3 ∘ eJExt = BitString.zeroExtend (d' := wAdd) j := by
      ext i; dsimp only [Function.comp_apply, x3, x2]
      rw [glue_of_not eILow _ _ (fun l h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eILow, eIExt, eJExt, Function.Embedding.trans_apply,
          blockEmb_apply_val] at this; omega)]
      by_cases hi : i.val < nWS
      · have heq : eJExt i = eJLow ⟨i.val, hi⟩ :=
          congrArg eJExt (Fin.ext (by simp [blockEmb_apply_val]))
        rw [heq, glue_apply_emb eJLow]
        have hx1_0 : x1 (eJLow ⟨i.val, hi⟩) = false := by
          dsimp only [x1]
          rw [Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega)]
          exact hx_anc _
        have hx1_j : x1 (eJ ⟨i.val, hi⟩) = j ⟨i.val, hi⟩ := by
          dsimp only [x1]
          rw [Function.update_of_ne (hJA _ _)]
          exact hx_J ⟨i.val, hi⟩
        have hi' : i.val < matchSearchBits n m := hi
        simp [hx1_0, hx1_j, BitString.zeroExtend, hi']
      · dsimp only [x1]
        rw [glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          show x (eJExt i) = false from hx_anc _]
        have hi' : ¬(i.val < matchSearchBits n m) := hi
        simp [BitString.zeroExtend, hi']
    have hx3_I : x3 ∘ eIExt = BitString.zeroExtend (d' := wAdd) z := by
      ext i; dsimp only [Function.comp_apply, x3]
      by_cases hi : i.val < nIdx
      · have heq : eIExt i = eILow ⟨i.val, hi⟩ :=
          congrArg eIExt (Fin.ext (by simp [blockEmb_apply_val]))
        rw [heq, glue_apply_emb eILow]
        have hx2_i : x2 (eILow ⟨i.val, hi⟩) = false := by
          dsimp only [x2, x1]
          rw [glue_of_not eJLow _ _ (fun l h ↦ by
              have := congrArg Fin.val (anc.injective h)
              dsimp only [eJLow, eJExt, eILow, eIExt, Function.Embedding.trans_apply,
                blockEmb_apply_val] at this; omega),
            Function.update_of_ne (by
              intro h; have := congrArg Fin.val (anc.injective h)
              dsimp only [eILow, eIExt, bLt, off0, Function.Embedding.trans_apply,
                blockEmb_apply_val] at this; omega)]
          exact hx_anc _
        have hx2_r : x2 (regX ⟨i.val, hi⟩) = z ⟨i.val, hi⟩ := by
          dsimp only [x2, x1]
          rw [glue_of_not eJLow _ _ (fun l h ↦ (hXA _ _ h.symm).elim),
            Function.update_of_ne (hXA _ _)]
          exact congrFun hx_X ⟨i.val, hi⟩
        have hi' : i.val < nextPow2Exp m := hi
        simp [hx2_i, hx2_r, BitString.zeroExtend, hi']
      · dsimp only [x2, x1]
        rw [glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, eIExt, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [eIExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          show x (eIExt i) = false from hx_anc _]
        have hi' : ¬(i.val < nextPow2Exp m) := hi
        simp [BitString.zeroExtend, hi']
    have heJ_I (i l : Fin wAdd) : eJExt i ≠ eIExt l := fun h ↦ by
      have := congrArg Fin.val (anc.injective h)
      dsimp only [eJExt, eIExt, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega
    have hx3_both : x3 ∘ appendEmb eJExt eIExt heJ_I =
        Fin.append (BitString.zeroExtend (d' := wAdd) j) (BitString.zeroExtend (d' := wAdd) z) := by
      ext q
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) q
      · rw [Function.comp_apply, appendEmb_castAdd, Fin.append_left]
        exact congrFun hx3_J i
      · rw [Function.comp_apply, appendEmb_natAdd, Fin.append_right]
        exact congrFun hx3_I i
    have hadd_eq :
        (carryLookaheadAdd wAdd).eval interpretation (x3 ∘ appendEmb eJExt eIExt heJ_I) =
          sumIdx := by
      rw [hx3_both]
      apply (BitString.equivFin wAdd).injective
      apply Fin.ext
      rw [val_eval_carryLookaheadAdd, val_equivFin_zeroExtend_eq hWS_add,
        val_equivFin_zeroExtend_eq hIdx_add]
      simp [sumIdx]
    rw [eval_cleanReversible_ket _ _ _ _ _ _ _ hx3_anc, hadd_eq]
    have hx3_sum (i : Fin wAdd) : x3 (eSum i) = false := by
      dsimp only [x3, x2, x1]
      rw [glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eSum, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eSum, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, bLt, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hglue_sum : glue eSum (fun i ↦ x3 (eSum i) ^^ sumIdx i) x3 = glue eSum sumIdx x3 := by
      congr 1; ext i; rw [hx3_sum i, Bool.false_xor]
    rw [hglue_sum]
    let x4 := glue eSum sumIdx x3
    have hx4_A (i : Fin wAlph) : x4 (eA i) = false := by
      dsimp only [x4, x3, x2, x1]
      rw [glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    rw [hxor_eval T' eSum eA _ x4 hx4_A, glue_comp eSum sumIdx x3]
    let x5 := glue eA (T' sumIdx) x4
    have hx5_B (i : Fin wAlph) : x5 (eB i) = false := by
      dsimp only [x5, x4, x3, x2, x1]
      rw [glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, eB, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eB, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx5_X : x5 ∘ regX = z := by
      ext i; dsimp only [Function.comp_apply, x5, x4, x3, x2, x1]
      rw [glue_of_not eA _ _ (fun l h ↦ (hXA _ _ h.symm).elim),
        glue_of_not eSum _ _ (fun l h ↦ (hXA _ _ h.symm).elim),
        glue_of_not eILow _ _ (fun l h ↦ (hXA _ _ h.symm).elim),
        glue_of_not eJLow _ _ (fun l h ↦ (hXA _ _ h.symm).elim),
        Function.update_of_ne (hXA _ _)]
      exact congrFun hx_X i
    rw [hxor_eval P' regX eB _ x5 hx5_B, hx5_X]
    let x6 := glue eB (P' z) x5
    have hx6_neqA (i : Fin wAlph) : x6 (eNeqA i) = false := by
      dsimp only [x6, x5, x4, x3, x2, x1]
      rw [glue_of_not eB _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, eNeqA, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, eNeqA, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [eNeqA, bLt, off1, off0, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega)]
      exact hx_anc _
    have hx6_A : x6 ∘ eA = T' sumIdx := by
      ext i; dsimp only [Function.comp_apply, x6, x5]
      rw [glue_of_not eB _ _ (fun l h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eB, eA, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_apply_emb eA]
    have hx6_B : x6 ∘ eB = P' z := glue_comp eB _ _
    have hx6_bNeq : x6 bNeq = false := by
      dsimp only [x6, x5, x4, x3, x2, x1]
      rw [glue_of_not eB _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eB, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eA _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega),
        glue_of_not eSum _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eSum, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eILow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eILow, eIExt, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        glue_of_not eJLow _ _ (fun l h ↦ by
          have := congrArg Fin.val (anc.injective h)
          dsimp only [eJLow, eJExt, bNeq, off1, Function.Embedding.trans_apply,
            blockEmb_apply_val] at this; omega),
        Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bNeq, bLt, off1, off0] at this; omega)]
      exact hx_anc _
    rw [eval_neqCircuit_ket eA eB eNeqA bNeq _ (fun i h ↦ by
        have := congrArg Fin.val (anc.injective h)
        dsimp only [eA, bNeq, Function.Embedding.trans_apply, blockEmb_apply_val] at this; omega)
      _ _ _ hx6_neqA, hx6_A, hx6_B, hx6_bNeq, Bool.false_xor, eval_placeToffoli_ket]
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only [x6, x5, x4, x3, x2, x1]
      rw [Function.update_of_ne (hKA _), Function.update_of_ne (hKA _),
        glue_of_not eB _ _ (fun l h ↦ (hKA _ h.symm).elim),
        glue_of_not eA _ _ (fun l h ↦ (hKA _ h.symm).elim),
        glue_of_not eSum _ _ (fun l h ↦ (hKA _ h.symm).elim),
        glue_of_not eILow _ _ (fun l h ↦ (hKA _ h.symm).elim),
        glue_of_not eJLow _ _ (fun l h ↦ (hKA _ h.symm).elim),
        Function.update_of_ne (hKA _)]
      exact hx_ctrl
    · have hbRes0 : x6 bRes = false := by
        dsimp only [x6, x5, x4, x3, x2, x1]
        rw [glue_of_not eB _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bRes, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eSum _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eSum, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bRes, off1, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val (anc.injective h)
            dsimp only [bRes, bLt, off1, off0] at this; omega)]
        exact hx_anc _
      have hbLt_val : x6 bLt = decide ((BitString.equivFin nIdx z : ℕ) < m) := by
        dsimp only [x6, x5, x4, x3, x2]
        rw [glue_of_not eB _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eB, bLt, off1, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eA _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eA, bLt, off1, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eSum _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eSum, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eILow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eILow, eIExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega),
          glue_of_not eJLow _ _ (fun l h ↦ by
            have := congrArg Fin.val (anc.injective h)
            dsimp only [eJLow, eJExt, bLt, off0, Function.Embedding.trans_apply,
              blockEmb_apply_val] at this; omega)]
        simp [x1]
      rw [Function.update_self, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bRes, bNeq, off1, off0, wAdd, nIdx] at this; omega),
        hbRes0, Bool.false_xor, Function.update_of_ne (by
          intro h; have := congrArg Fin.val (anc.injective h)
          dsimp only [bLt, bNeq, off1, off0, wAdd, nIdx] at this; omega),
        hbLt_val, Function.update_self]
  obtain ⟨y, hy, hyctrl, hyres⟩ := hcomp_ket
  rw [Circuit.eval_append, Circuit.eval_append, hy, Circuit.eval_cons, Circuit.eval_nil,
    eval_placeCtrlZ_ket, hyctrl, hyres, map_smul, ← hy, eval_circuitInv,
    LinearIsometryEquiv.symm_apply_apply]

end Papers.arxiv_2510_02399
