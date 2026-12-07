module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelos Gkekas, Nikos A. Mitsiou, Ioannis
   Souldatos, George K. Karagiannidis, "On the Computability of Finding Capacity-Achieving
   Codes", arXiv:2511.01414 (v2), https://arxiv.org/abs/2511.01414v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01414.TuringSimulation
import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Output Codec Transducer and Base-2503 Increment Simulation

This module defines the `TextbookTM` output codec transducer `outputTM` and establishes its
binary-decrement and base-2503 ripple-carry increment simulation lemmas for Section III.B of
Gkekas, Mitsiou, Souldatos, and Karagiannidis, *On the Computability of Finding Capacity-Achieving
Codes* (`arXiv:2511.01414v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Output word and base-2503 arithmetic (`coreOutputWord`, `digitsList`)**: represents the
  `TM2to1` stack-tape word for a natural number `y : ℕ` and relates binary decrements
  (`decBitsList`) to base-2503 ripple-carry increments (`digitsList_succ_cases`).
- **Output codec transducer (`outputTM`)**: a `TextbookTM` over `(GammaR, SigmaR)` together with
  its binary decrement pass (`outputTM_dec_to_digits`), base-2503 increment pass
  (`outputTM_inc_digits`), and rewind pass (`outputTM_return_to_bits`).
- **End-to-end transducer reachability and Section III.B equivalences**: completed in
  `Papers.arxiv_2511_01414.TuringEquivalence` (`outputTM_reaches`,
  `isGeneralRecursive_of_partrec`, `isGeneralRecursive_iff_partrec`,
  `isGeneralRecursive_iff_isMuRecTuple`).

## Main declarations

- `coreOutputWord`: `TM2to1` stack-tape word representing a single natural-number output `y`.
- `OutputQ`, `outputTM`: finite control state space and `TextbookTM` output codec transducer.
- `outputTM_dec_to_digits`, `outputTM_inc_digits`, `outputTM_return_to_bits`: main loop passes of
  `outputTM` converting binary stack bits into base-2503 digits.

## Source correspondence

From `main.tex` (`arXiv:2511.01414v2`), Section III.B:
- Output codec transducer infrastructure supporting the completeness direction
  $R_\mu \subseteq R(\mathbb{N})$ (`outputTM`, `outputTM_dec_to_digits`, `outputTM_inc_digits`,
  `outputTM_return_to_bits`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_01414

/-! #### 1. Output Word Representation and Binary-to-Base-2503 Arithmetic -/

/-- `TM2to1` output stack-tape word representing a single natural number `y : ℕ`. -/
def coreOutputWord (y : ℕ) : List GammaR :=
  symHead 0 :: (natToBits y).reverse.map (fun b ↦ symTail (if b then 2 else 1))

/-- Tape symbol encoding a binary output bit (`tok6 4` for `0`, `tok6 5` for `1`). -/
def bitTok (b : Bool) : GammaR := if b then tok6 5 else tok6 4

lemma bitTok_ne_blank (b : Bool) : bitTok b ≠ .blank := by
  cases b <;> intro h <;> cases h

lemma bitTok_ne_mark (b : Bool) : bitTok b ≠ .mark := by
  cases b <;> intro h <;> cases h

lemma bitTok_false_ne_true : bitTok false ≠ bitTok true := by
  intro h
  have h1 : (match bitTok false with | .sym c => c.2 0 | _ => none) =
      (match bitTok true with | .sym c => c.2 0 | _ => none) :=
    congrArg (fun s ↦ match s with | .sym c => c.2 0 | _ => none) h
  revert h1; decide

/-- Accumulator evaluating a big-endian list of bits in base 2. -/
def bitsValAux (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => bitsValAux (2 * acc + if b then 1 else 0) bs

lemma bitsValAux_append (acc : ℕ) (l₁ l₂ : List Bool) :
    bitsValAux acc (l₁ ++ l₂) = bitsValAux (bitsValAux acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons b l₁ ih => simp [bitsValAux, ih]

lemma bitsValAux_natToBits (y : ℕ) : bitsValAux 0 (natToBits y).reverse = y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    cases y with
    | zero => simp [natToBits_zero, bitsValAux]
    | succ m =>
      rw [natToBits_succ, List.reverse_cons, bitsValAux_append]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih _ hlt]
      simp only [bitsValAux]
      by_cases hmod : (m + 1) % 2 = 1
      · simp [hmod]; omega
      · have hmod0 : (m + 1) % 2 = 0 := by omega
        simp [hmod0]; omega

lemma bitsValAux_eq_zero_iff (acc : ℕ) (bs : List Bool) :
    bitsValAux acc bs = 0 ↔ acc = 0 ∧ ∀ b ∈ bs, b = false := by
  induction bs generalizing acc with
  | nil => simp [bitsValAux]
  | cons b bs ih =>
    simp only [bitsValAux, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      cases b
      · simp at h1; exact ⟨by omega, rfl, h2⟩
      · simp at h1
    · rintro ⟨rfl, rfl, h2⟩
      exact ⟨rfl, h2⟩

/-- Decrements a little-endian bit list by 1 with borrow propagation. -/
def decBitsRev : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decBitsRev l

/-- Decrements a big-endian bit list by 1 with borrow propagation. -/
def decBitsList (bs : List Bool) : List Bool :=
  (decBitsRev bs.reverse).reverse

lemma decBitsList_append_true (l : List Bool) :
    decBitsList (l ++ [true]) = l ++ [false] := by
  simp [decBitsList, decBitsRev]

lemma decBitsList_append_false (l : List Bool) :
    decBitsList (l ++ [false]) = decBitsList l ++ [true] := by
  simp [decBitsList, decBitsRev]

lemma bitsValAux_decBitsList {bs : List Bool} (hbs : ∃ b ∈ bs, b = true) :
    bitsValAux 0 (decBitsList bs) + 1 = bitsValAux 0 bs := by
  induction bs using List.reverseRecOn with
  | nil => rcases hbs with ⟨_, h, _⟩; cases h
  | append_singleton l b ih =>
    cases b with
    | true =>
      rw [decBitsList_append_true, bitsValAux_append, bitsValAux_append]
      simp [bitsValAux]
    | false =>
      have hl : ∃ x ∈ l, x = true := by
        rcases hbs with ⟨_, hx, rfl⟩
        rcases List.mem_append.mp hx with hxl | hxr
        · exact ⟨_, hxl, rfl⟩
        · simp at hxr
      rw [decBitsList_append_false l, bitsValAux_append, bitsValAux_append]
      simp [bitsValAux]
      have hih := ih hl
      omega

/-- Big-endian base-2502 digit representation of `y : ℕ` on `GammaR`. -/
def digitsList : ℕ → List GammaR
  | 0 => []
  | m + 1 =>
    (decOptList (m / 2502)).map equivGammaROpt.symm ++
      [equivGammaROpt.symm (some ⟨m % 2502, Nat.mod_lt m (by decide)⟩)]

lemma digitsList_eq_tmOutputInv (y : ℕ) : digitsList y = tmOutputInv y := by
  cases y <;> rfl

/-- Interleaves each symbol of `w` with a preceding `.mark` separator cell. -/
def pairEncode (w : List GammaR) : List GammaR :=
  w.flatMap (fun s ↦ [.mark, s])

lemma pairEncode_length (w : List GammaR) : (pairEncode w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change ([GammaR.mark, x] ++ pairEncode xs).length = 2 * (xs.length + 1)
    rw [List.length_append, ih]; simp; omega

private def incOpt : Option (Fin 2502) → Option (Fin 2502)
  | none => some 0
  | some r => if h : r.1 < 2501 then some ⟨r.1 + 1, by omega⟩ else none

private lemma decOptList_succ_cases (q' : ℕ) :
    (∃ (j : ℕ) (d : Option (Fin 2502)) (rest : List (Option (Fin 2502))),
      d ≠ some ⟨2501, by decide⟩ ∧
      decOptList (q' + 1) = List.replicate j (some ⟨2501, by decide⟩) ++ d :: rest ∧
      decOptList (q' + 2) = List.replicate j none ++ incOpt d :: rest) ∨
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧
      decOptList (q' + 1) = List.replicate L₀ (some ⟨2501, by decide⟩) ∧
      decOptList (q' + 2) = List.replicate (L₀ + 1) none) := by
  induction q' using Nat.strongRecOn with
  | ind q' ih =>
    by_cases hmod : q' % 2503 < 2502
    · left
      have hdiv : (q' + 1) / 2503 = q' / 2503 := by omega
      have hmod1 : (q' + 1) % 2503 = q' % 2503 + 1 := by omega
      by_cases h0 : q' % 2503 = 0
      · refine ⟨0, none, decOptList (q' / 2503), by decide, ?_, ?_⟩
        · rw [decOptList_succ]; simp [h0]
        · rw [decOptList_succ]; simp [hmod1, h0, hdiv, incOpt]
      · let r : Fin 2502 := ⟨q' % 2503 - 1, by omega⟩
        have hr_lt : r.1 < 2501 := by dsimp [r]; omega
        have hne : (some r : Option (Fin 2502)) ≠ some ⟨2501, by decide⟩ := by
          intro h; injection h with h'; have := congrArg Fin.val h'; dsimp [r] at this; omega
        refine ⟨0, some r, decOptList (q' / 2503), hne, ?_, ?_⟩
        · rw [decOptList_succ]; simp only [h0, ↓reduceDIte, Nat.pred_eq_sub_one]; rfl
        · rw [decOptList_succ]; simp only [hmod1, Nat.add_eq_zero_iff, h0, one_ne_zero, and_false,
            ↓reduceDIte, Nat.pred_eq_sub_one, hdiv, incOpt, hr_lt]
          congr 2; ext; dsimp [r]; omega
    · have hmod_eq : q' % 2503 = 2502 := by have := Nat.mod_lt q' (by decide : 0 < 2503); omega
      have hmod1 : (q' + 1) % 2503 = 0 := by omega
      have hdiv1 : (q' + 1) / 2503 = q' / 2503 + 1 := by omega
      have hhead1 : decOptList (q' + 1) = some ⟨2501, by decide⟩ :: decOptList (q' / 2503) := by
        rw [decOptList_succ]; simp only [hmod_eq]; rfl
      have hhead2 : decOptList (q' + 2) = none :: decOptList (q' / 2503 + 1) := by
        rw [decOptList_succ]; simp only [hmod1, hdiv1, ↓reduceDIte]
      rcases hq'' : q' / 2503 with _ | q'''
      · right
        refine ⟨1, le_rfl, ?_, ?_⟩
        · rw [hhead1, hq'', decOptList_zero]; rfl
        · rw [hhead2, hq'', decOptList_succ]; simp [decOptList_zero]
      · have hlt : q''' < q' := by omega
        rcases ih q''' hlt with ⟨j, d, rest, hd, h1, h2⟩ | ⟨L₀, hL₀, h1, h2⟩
        · left
          refine ⟨j + 1, d, rest, hd, ?_, ?_⟩
          · rw [hhead1, hq'', h1, List.replicate_succ, List.cons_append]
          · rw [hhead2, hq'', h2, List.replicate_succ, List.cons_append]
        · right
          refine ⟨L₀ + 1, by omega, ?_, ?_⟩
          · rw [hhead1, hq'', h1, List.replicate_succ]
          · rw [hhead2, hq'', h2, ← List.replicate_succ]

private lemma digitsList_succ_cases (acc : ℕ) :
    (acc = 0 ∧ digitsList 0 = [] ∧ digitsList 1 = [.mark]) ∨
    (∃ (pref : List GammaR) (r : Fin 2502) (hr : r.1 < 2501),
      digitsList acc = pref ++ [equivGammaROpt.symm (some r)] ∧
      digitsList (acc + 1) = pref ++ [equivGammaROpt.symm (some ⟨r.1 + 1, by omega⟩)]) ∨
    (digitsList acc = [equivGammaROpt.symm (some ⟨2501, by decide⟩)] ∧
      digitsList (acc + 1) = [.blank, .mark]) ∨
    (∃ (j : ℕ) (d : Option (Fin 2502)) (rest : List GammaR),
      d ≠ some ⟨2501, by decide⟩ ∧
      digitsList acc = List.replicate j (equivGammaROpt.symm (some ⟨2501, by decide⟩)) ++
        equivGammaROpt.symm d :: rest ++ [equivGammaROpt.symm (some ⟨2501, by decide⟩)] ∧
      digitsList (acc + 1) = List.replicate j .blank ++
        equivGammaROpt.symm (incOpt d) :: rest ++ [.mark]) ∨
    (∃ L₀ : ℕ, 1 ≤ L₀ ∧
      digitsList acc = List.replicate (L₀ + 1) (equivGammaROpt.symm (some ⟨2501, by decide⟩)) ∧
      digitsList (acc + 1) = List.replicate (L₀ + 1) .blank ++ [.mark]) := by
  have hnone : equivGammaROpt.symm none = .blank := rfl
  cases acc with
  | zero =>
    exact Or.inl ⟨rfl, rfl, by simp [digitsList, decOptList_zero]; rfl⟩
  | succ m =>
    by_cases hmod : m % 2502 < 2501
    · right; left
      let r : Fin 2502 := ⟨m % 2502, Nat.mod_lt m (by decide)⟩
      have hdiv : (m + 1) / 2502 = m / 2502 := by omega
      have hmod' : (m + 1) % 2502 = r.1 + 1 := by dsimp [r]; omega
      refine ⟨(decOptList (m / 2502)).map equivGammaROpt.symm, r, hmod, rfl, ?_⟩
      dsimp only [digitsList]; rw [hdiv]
      exact congrArg (List.append _)
        (congrArg (fun x ↦ [equivGammaROpt.symm (some x)]) (Fin.ext hmod'))
    · have hmod_eq : m % 2502 = 2501 := by have := Nat.mod_lt m (by decide : 0 < 2502); omega
      have hdiv : (m + 1) / 2502 = m / 2502 + 1 := by omega
      have hmod1 : (m + 1) % 2502 = 0 := by omega
      have hlast1 : (⟨m % 2502, Nat.mod_lt m (by decide)⟩ : Fin 2502) = ⟨2501, by decide⟩ :=
        Fin.ext hmod_eq
      have hlast2 : equivGammaROpt.symm (some ⟨(m + 1) % 2502, Nat.mod_lt (m + 1) (by decide)⟩) =
          .mark := by
        have : (⟨(m + 1) % 2502, Nat.mod_lt (m + 1) (by decide)⟩ : Fin 2502) = 0 := Fin.ext hmod1
        rw [this]; rfl
      rcases hq : m / 2502 with _ | q'
      · right; right; left
        refine ⟨?_, ?_⟩
        · dsimp only [digitsList]; rw [hq, decOptList_zero, hlast1]; rfl
        · dsimp only [digitsList]; rw [hdiv, hq, decOptList_succ, hlast2]
          simp [hnone, decOptList_zero]
      · rcases decOptList_succ_cases q' with ⟨j, d, rest, hd, h1, h2⟩ | ⟨L₀, hL₀, h1, h2⟩
        · right; right; right; left
          refine ⟨j, d, rest.map equivGammaROpt.symm, hd, ?_, ?_⟩
          · dsimp only [digitsList]; rw [hq, h1, hlast1]
            simp [List.map_append, List.map_replicate, List.append_assoc]
          · dsimp only [digitsList]; rw [hdiv, hq, h2, hlast2]
            simp [hnone, List.map_append, List.map_replicate, List.append_assoc]
        · right; right; right; right
          refine ⟨L₀, hL₀, ?_, ?_⟩
          · dsimp only [digitsList]; rw [hq, h1, hlast1]
            simp [List.map_replicate, List.replicate_succ']
          · dsimp only [digitsList]; rw [hdiv, hq, h2, hlast2]
            simp [hnone, List.map_replicate]

/-! #### 2. Output Codec Transducer (`outputTM`) -/

/-- Finite control state space of the output codec transducer `outputTM`. -/
abbrev OutputQ : Type := Fin 50 ⊕ (Fin 22 × GammaR)

/-- State `0`. -/ abbrev qInit : OutputQ := Sum.inl ⟨0, by decide⟩
/-- State `1`. -/ abbrev qCheckEmpty : OutputQ := Sum.inl ⟨1, by decide⟩
/-- State `2`. -/ abbrev qCheckZero : OutputQ := Sum.inl ⟨2, by decide⟩
/-- State `3`. -/ abbrev qSeekBitsEnd : OutputQ := Sum.inl ⟨3, by decide⟩
/-- State `4`. -/ abbrev qDecBits : OutputQ := Sum.inl ⟨4, by decide⟩
/-- State `5`. -/ abbrev qGotoDigits : OutputQ := Sum.inl ⟨5, by decide⟩
/-- State `6`. -/ abbrev qDigitsStart : OutputQ := Sum.inl ⟨6, by decide⟩
/-- State `7`. -/ abbrev qWriteFirstZero : OutputQ := Sum.inl ⟨7, by decide⟩
/-- State `8`. -/ abbrev qSeekDigitsVal : OutputQ := Sum.inl ⟨8, by decide⟩
/-- State `9`. -/ abbrev qSeekDigitsMark : OutputQ := Sum.inl ⟨9, by decide⟩
/-- State `10`. -/ abbrev qIncLastDigit : OutputQ := Sum.inl ⟨10, by decide⟩
/-- State `11`. -/ abbrev qStepBack1 : OutputQ := Sum.inl ⟨11, by decide⟩
/-- State `12`. -/ abbrev qStepBack2 : OutputQ := Sum.inl ⟨12, by decide⟩
/-- State `13`. -/ abbrev qCheckL1 : OutputQ := Sum.inl ⟨13, by decide⟩
/-- State `14`. -/ abbrev qExpandL1_0 : OutputQ := Sum.inl ⟨14, by decide⟩
/-- State `15`. -/ abbrev qExpandL1_1 : OutputQ := Sum.inl ⟨15, by decide⟩
/-- State `16`. -/ abbrev qExpandL1_2 : OutputQ := Sum.inl ⟨16, by decide⟩
/-- State `17`. -/ abbrev qExpandL1_3 : OutputQ := Sum.inl ⟨17, by decide⟩
/-- State `18`. -/ abbrev qExpandL1_4 : OutputQ := Sum.inl ⟨18, by decide⟩
/-- State `19`. -/ abbrev qRewindDigitsVal : OutputQ := Sum.inl ⟨19, by decide⟩
/-- State `20`. -/ abbrev qRewindDigitsCheck : OutputQ := Sum.inl ⟨20, by decide⟩
/-- State `21`. -/ abbrev qRewindDigitsStep : OutputQ := Sum.inl ⟨21, by decide⟩
/-- State `22`. -/ abbrev qRippleMark : OutputQ := Sum.inl ⟨22, by decide⟩
/-- State `23`. -/ abbrev qRippleVal : OutputQ := Sum.inl ⟨23, by decide⟩
/-- State `24`. -/ abbrev qRippleNextMark : OutputQ := Sum.inl ⟨24, by decide⟩
/-- State `25`. -/ abbrev qRipplePeekVal : OutputQ := Sum.inl ⟨25, by decide⟩
/-- State `26`. -/ abbrev qRipplePeekEnd : OutputQ := Sum.inl ⟨26, by decide⟩
/-- State `27`. -/ abbrev qRippleBackToVal : OutputQ := Sum.inl ⟨27, by decide⟩
/-- State `28`. -/ abbrev qRippleExtendLast : OutputQ := Sum.inl ⟨28, by decide⟩
/-- State `29`. -/ abbrev qRippleFixBack : OutputQ := Sum.inl ⟨29, by decide⟩
/-- State `30`. -/ abbrev qRippleFixLast : OutputQ := Sum.inl ⟨30, by decide⟩
/-- State `31`. -/ abbrev qRetMark : OutputQ := Sum.inl ⟨31, by decide⟩
/-- State `32`. -/ abbrev qRetVal : OutputQ := Sum.inl ⟨32, by decide⟩
/-- State `33`. -/ abbrev qRetCheck : OutputQ := Sum.inl ⟨33, by decide⟩
/-- State `34`. -/ abbrev qRewindBits : OutputQ := Sum.inl ⟨34, by decide⟩
/-- State `35`. -/ abbrev qEraseBits : OutputQ := Sum.inl ⟨35, by decide⟩
/-- State `36`. -/ abbrev qSeekPairsEndOdd : OutputQ := Sum.inl ⟨36, by decide⟩
/-- State `37`. -/ abbrev qSeekPairsEndEven : OutputQ := Sum.inl ⟨37, by decide⟩
/-- State `38`. -/ abbrev qHalt : OutputQ := Sum.inl ⟨38, by decide⟩
/-- State `39`. -/ abbrev qUnpackStepMark : OutputQ := Sum.inl ⟨39, by decide⟩
/-- State `40`. -/ abbrev qUnpackEraseMark : OutputQ := Sum.inl ⟨40, by decide⟩
/-- State `41`. -/ abbrev qMarksStartLeft : OutputQ := Sum.inl ⟨41, by decide⟩
/-- State `42`. -/ abbrev qMarksWalkLeft : OutputQ := Sum.inl ⟨42, by decide⟩
/-- State `43`. -/ abbrev qMarksEraseRight : OutputQ := Sum.inl ⟨43, by decide⟩
/-- State `44`. -/ abbrev qMarksSkipBlank2 : OutputQ := Sum.inl ⟨44, by decide⟩
/-- State `45`. -/ abbrev qMarksSkipBlank3 : OutputQ := Sum.inl ⟨45, by decide⟩
/-- State `46`. -/ abbrev qClearZeroMark : OutputQ := Sum.inl ⟨46, by decide⟩

/-- `TextbookTM` output codec transducer converting `coreOutputWord y` into `tmOutputInv y`. -/
def outputTM : TextbookTM OutputQ GammaR SigmaR where
  blank := .blank
  embedInput := embedInputR
  delta q s := match q with
    | .inl n =>
      match n.1 with
      | 0 => some (Sum.inl ⟨1, by decide⟩, .blank, .right)
      | 1 => if s = .blank then some (Sum.inl ⟨38, by decide⟩, .blank, .right)
          else if s = tok6 4 then some (Sum.inl ⟨2, by decide⟩, tok6 4, .right)
          else some (Sum.inl ⟨3, by decide⟩, tok6 5, .right)
      | 2 => if s = .blank then some (Sum.inl ⟨35, by decide⟩, bitTok false, .left)
          else if s = tok6 4 then some (Sum.inl ⟨2, by decide⟩, tok6 4, .right)
          else some (Sum.inl ⟨3, by decide⟩, tok6 5, .right)
      | 3 => if s = .blank then some (Sum.inl ⟨4, by decide⟩, .blank, .left)
          else some (Sum.inl ⟨3, by decide⟩, s, .right)
      | 4 => if s = tok6 4 then some (Sum.inl ⟨4, by decide⟩, tok6 5, .left)
          else some (Sum.inl ⟨5, by decide⟩, tok6 4, .right)
      | 5 => if s = .blank then some (Sum.inl ⟨6, by decide⟩, .blank, .right)
          else some (Sum.inl ⟨5, by decide⟩, s, .right)
      | 6 => if s = .blank then some (Sum.inl ⟨7, by decide⟩, .mark, .right)
          else some (Sum.inl ⟨8, by decide⟩, .mark, .right)
      | 7 => some (Sum.inl ⟨31, by decide⟩, equivGammaROpt.symm (some 0), .left)
      | 8 => some (Sum.inl ⟨9, by decide⟩, s, .right)
      | 9 => if s = .blank then some (Sum.inl ⟨10, by decide⟩, .blank, .left)
          else some (Sum.inl ⟨8, by decide⟩, .mark, .right)
      | 10 => match equivGammaROpt s with
          | some r => if h : r.1 < 2501 then
              some (Sum.inl ⟨31, by decide⟩, equivGammaROpt.symm (some ⟨r.1 + 1, by omega⟩), .left)
            else some (Sum.inl ⟨11, by decide⟩, equivGammaROpt.symm (some 0), .left)
          | none => none
      | 11 => some (Sum.inl ⟨12, by decide⟩, s, .left)
      | 12 => some (Sum.inl ⟨13, by decide⟩, s, .left)
      | 13 => if s = .mark then some (Sum.inl ⟨19, by decide⟩, .mark, .left)
          else some (Sum.inl ⟨14, by decide⟩, s, .right)
      | 14 => some (Sum.inl ⟨15, by decide⟩, .blank, .right)
      | 15 => some (Sum.inl ⟨16, by decide⟩, .mark, .right)
      | 16 => some (Sum.inl ⟨17, by decide⟩, .blank, .right)
      | 17 => some (Sum.inl ⟨18, by decide⟩, .mark, .right)
      | 18 => some (Sum.inl ⟨31, by decide⟩, equivGammaROpt.symm (some 0), .left)
      | 19 => some (Sum.inl ⟨20, by decide⟩, s, .left)
      | 20 => if s = .mark then some (Sum.inl ⟨19, by decide⟩, .mark, .left)
          else some (Sum.inl ⟨21, by decide⟩, s, .right)
      | 21 => some (Sum.inl ⟨22, by decide⟩, s, .right)
      | 22 => some (Sum.inl ⟨23, by decide⟩, s, .right)
      | 23 => match equivGammaROpt s with
          | none => some (Sum.inl ⟨31, by decide⟩, equivGammaROpt.symm (some 0), .left)
          | some r => if h : r.1 < 2501 then
              some (Sum.inl ⟨31, by decide⟩, equivGammaROpt.symm (some ⟨r.1 + 1, by omega⟩), .left)
            else some (Sum.inl ⟨24, by decide⟩, .blank, .right)
      | 24 => some (Sum.inl ⟨25, by decide⟩, s, .right)
      | 25 => some (Sum.inl ⟨26, by decide⟩, s, .right)
      | 26 => if s = .mark then some (Sum.inl ⟨27, by decide⟩, .mark, .left)
          else some (Sum.inl ⟨28, by decide⟩, .mark, .right)
      | 27 => some (Sum.inl ⟨22, by decide⟩, s, .left)
      | 28 => some (Sum.inl ⟨29, by decide⟩, equivGammaROpt.symm (some 0), .left)
      | 29 => some (Sum.inl ⟨30, by decide⟩, s, .left)
      | 30 => some (Sum.inl ⟨31, by decide⟩, .blank, .left)
      | 31 => some (Sum.inl ⟨32, by decide⟩, s, .left)
      | 32 => some (Sum.inl ⟨33, by decide⟩, s, .left)
      | 33 => if s = .mark then some (Sum.inl ⟨32, by decide⟩, .mark, .left)
          else some (Sum.inl ⟨34, by decide⟩, s, .left)
      | 34 => if s = .blank then some (Sum.inl ⟨1, by decide⟩, .blank, .right)
          else some (Sum.inl ⟨34, by decide⟩, s, .left)
      | 35 => if s = .blank then some (Sum.inr (⟨0, by decide⟩, .blank), .mark, .right)
          else some (Sum.inl ⟨35, by decide⟩, s, .left)
      | 36 => if s = .mark then some (Sum.inl ⟨37, by decide⟩, .mark, .right)
          else some (Sum.inl ⟨39, by decide⟩, .blank, .right)
      | 37 => some (Sum.inl ⟨36, by decide⟩, s, .right)
      | 39 => some (Sum.inl ⟨40, by decide⟩, .mark, .left)
      | 40 => some (Sum.inr (⟨10, by decide⟩, .blank), .blank, .left)
      | 41 => some (Sum.inl ⟨43, by decide⟩, .blank, .right)
      | 43 => if s = .mark then some (Sum.inl ⟨38, by decide⟩, .blank, .right)
          else some (Sum.inl ⟨43, by decide⟩, .blank, .right)
      | _ => none
    | .inr (k, x) =>
      match k.1 with
      | 0 => if s = .mark then some (Sum.inl ⟨37, by decide⟩, .mark, .right)
          else some (Sum.inr (⟨0, by decide⟩, .blank), s, .right)
      | 10 => some (Sum.inr (⟨11, by decide⟩, s), .blank, .left)
      | 11 => some (Sum.inr (⟨12, by decide⟩, x), .blank, .right)
      | 12 => if s = .blank then some (Sum.inr (⟨12, by decide⟩, x), .blank, .right)
          else some (Sum.inr (⟨13, by decide⟩, .blank), x, .left)
      | 13 => some (Sum.inr (⟨14, by decide⟩, .blank), .mark, .left)
      | 14 => if s = .blank then some (Sum.inr (⟨14, by decide⟩, .blank), .blank, .left)
          else if s = .mark then some (Sum.inr (⟨18, by decide⟩, .blank), .mark, .left)
          else some (Sum.inr (⟨15, by decide⟩, .blank), s, .left)
      | 15 => if s = .mark then some (Sum.inr (⟨10, by decide⟩, .blank), .mark, .right)
          else some (Sum.inr (⟨17, by decide⟩, .blank), s, .left)
      | 17 => if s = .blank then some (Sum.inl ⟨41, by decide⟩, .blank, .right)
          else some (Sum.inr (⟨17, by decide⟩, .blank), s, .left)
      | 18 => if s = .mark then some (Sum.inr (⟨19, by decide⟩, .blank), .mark, .left)
          else some (Sum.inr (⟨20, by decide⟩, .blank), s, .right)
      | 19 => if s = .mark then some (Sum.inr (⟨18, by decide⟩, .blank), .mark, .left)
          else some (Sum.inr (⟨20, by decide⟩, .blank), s, .right)
      | 20 => if s = .mark then some (Sum.inr (⟨16, by decide⟩, .blank), .mark, .right)
          else some (Sum.inr (⟨10, by decide⟩, .blank), s, .left)
      | 16 => if s = .mark then some (Sum.inr (⟨20, by decide⟩, .blank), .mark, .right)
          else some (Sum.inr (⟨21, by decide⟩, .blank), s, .left)
      | 21 => some (Sum.inr (⟨10, by decide⟩, .blank), s, .right)
      | _ => none
  q₀ := Sum.inl ⟨0, by decide⟩
  accept := {Sum.inl ⟨38, by decide⟩}

lemma inl_not_mem_accept (n : Fin 50) (hn : n.1 ≠ 38) :
    (Sum.inl n : OutputQ) ∉ outputTM.accept := by
  intro h; exact hn (congrArg Fin.val (Sum.inl.inj (Finset.mem_singleton.mp h)))

lemma inr_not_mem_accept (p : Fin 22 × GammaR) :
    (Sum.inr p : OutputQ) ∉ outputTM.accept := by
  intro h; cases Finset.mem_singleton.mp h

lemma outputStep_right_to (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    {w w' : List GammaR} {i j : ℕ} (hi : i < w.length) (s' : GammaR)
    (hd : outputTM.delta q w[i] = some (q', s', .right))
    (hw' : w.set i s' = w') (hij : i + 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w', q'⟩ := by
  have h := tmStep_right_at outputTM hq w i hi hd
  have hij' : (i : ℤ) + 1 = j := by exact_mod_cast hij
  rwa [hw', hij'] at h

lemma outputStep_left_to (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    {w w' : List GammaR} {i j : ℕ} (hi : i < w.length) (s' : GammaR)
    (hd : outputTM.delta q w[i] = some (q', s', .left))
    (hw' : w.set i s' = w') (hij : (i : ℤ) - 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w', q'⟩ := by
  have h := tmStep_left_at outputTM hq w i hi hd; rwa [hw', hij] at h

lemma outputStep_right_stay (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (w : List GammaR) {i j : ℕ} (hi : i < w.length) (s' : GammaR)
    (hs' : w[i] = s') (hd : outputTM.delta q s' = some (q', s', .right)) (hij : i + 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w, q'⟩ :=
  outputStep_right_to q q' hq hi s' (by rw [hs']; exact hd)
    (by rw [← hs', List.set_getElem_self]) hij

lemma outputStep_left_stay (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (w : List GammaR) {i j : ℕ} (hi : i < w.length) (s' : GammaR)
    (hs' : w[i] = s') (hd : outputTM.delta q s' = some (q', s', .left)) (hij : (i : ℤ) - 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w, q'⟩ :=
  outputStep_left_to q q' hq hi s' (by rw [hs']; exact hd)
    (by rw [← hs', List.set_getElem_self]) hij

lemma outputStep_right_end_to (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    {w w' : List GammaR} {i j : ℕ} (hi : i = w.length) (s' : GammaR)
    (hd : outputTM.delta q .blank = some (q', s', .right))
    (hw' : w ++ [s'] = w') (hij : i + 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w', q'⟩ := by
  subst hi
  have h := tmStep_right_at_end outputTM hq w hd
  have hij' : (w.length : ℤ) + 1 = j := by exact_mod_cast hij
  rwa [hw', hij'] at h

lemma outputStep_left_end_to (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (w : List GammaR) {i j : ℕ} (hi : i = w.length)
    (hd : outputTM.delta q .blank = some (q', .blank, .left)) (hij : (i : ℤ) - 1 = j) :
    TMReaches outputTM ⟨shiftedTape i w, q⟩ ⟨shiftedTape j w, q'⟩ := by
  subst hi; have h := tmStep_left_at_end outputTM hq w hd; rwa [hij] at h

/-- Tape word encoding a list of binary bits via `bitTok`. -/
def bitsWord (bs : List Bool) : List GammaR := bs.map bitTok

/-- Working tape layout `[.blank] ++ bitsWord bs ++ [.blank] ++ pairEncode ds` of `outputTM`. -/
def tapeFrame (bs : List Bool) (ds : List GammaR) : List GammaR :=
  [.blank] ++ bitsWord bs ++ [.blank] ++ pairEncode ds

lemma tapeFrame_length (bs : List Bool) (ds : List GammaR) :
    (tapeFrame bs ds).length = bs.length + 2 + 2 * ds.length := by
  simp [tapeFrame, bitsWord, pairEncode_length]; omega

lemma tapeFrame_get_zero (bs : List Bool) (ds : List GammaR)
    (h : 0 < (tapeFrame bs ds).length) : (tapeFrame bs ds)[0]'h = .blank := rfl

lemma getElem_congr {w₁ w₂ : List GammaR} {i j : ℕ}
    (hw : w₁ = w₂) (hij : i = j) (h₁ : i < w₁.length) (h₂ : j < w₂.length) :
    w₁[i]'h₁ = w₂[j]'h₂ := by
  subst hw hij; rfl

lemma tapeFrame_get_bit (bs : List Bool) (ds : List GammaR) (i : ℕ) (hi : i < bs.length)
    (h : 1 + i < (tapeFrame bs ds).length) :
    (tapeFrame bs ds)[1 + i]'h = bitTok bs[i] := by
  have heq : tapeFrame bs ds =
      ([GammaR.blank] ++ bitsWord bs) ++ ([GammaR.blank] ++ pairEncode ds) := by
    simp [tapeFrame, List.append_assoc]
  have hlen : ([GammaR.blank] ++ bitsWord bs).length = 1 + bs.length := by simp [bitsWord]; omega
  have h1 : (tapeFrame bs ds)[1 + i]'h =
      ([GammaR.blank] ++ bitsWord bs)[1 + i]'(by omega) := by
    simp only [heq]; exact List.getElem_append_left (by omega)
  rw [h1]
  have h2 : ([GammaR.blank] ++ bitsWord bs)[1 + i]'(by omega) =
      (bitsWord bs)[i]'(by simp [bitsWord, hi]) := by
    rw [List.getElem_append_right (by simp)]; simp
  rw [h2]; simp [bitsWord]

lemma getElem_append_head (l₁ : List GammaR) (y : GammaR) (l₂ : List GammaR)
    (h : l₁.length < (l₁ ++ y :: l₂).length) : (l₁ ++ y :: l₂)[l₁.length]'h = y := by
  rw [List.getElem_append_right le_rfl]; simp

lemma set_append_head (l₁ : List GammaR) (y y' : GammaR) (l₂ : List GammaR) :
    (l₁ ++ y :: l₂).set l₁.length y' = l₁ ++ y' :: l₂ := by
  rw [List.set_append_right _ _ le_rfl]; simp

lemma tapeFrame_get_sep (bs : List Bool) (ds : List GammaR)
    (h : bs.length + 1 < (tapeFrame bs ds).length) :
    (tapeFrame bs ds)[bs.length + 1]'h = .blank := by
  have heq : tapeFrame bs ds =
      ([GammaR.blank] ++ bitsWord bs) ++ (GammaR.blank :: pairEncode ds) := by
    simp [tapeFrame, List.append_assoc]
  have hlen : bs.length + 1 = ([GammaR.blank] ++ bitsWord bs).length := by simp [bitsWord]
  exact (getElem_congr heq hlen h (by rw [← heq, ← hlen]; exact h)).trans
    (getElem_append_head _ _ _ _)

lemma pairEncode_split (a : List GammaR) (x : GammaR) (b : List GammaR) :
    pairEncode (a ++ [x] ++ b) = pairEncode a ++ ([GammaR.mark, x] ++ pairEncode b) := by
  rw [pairEncode, List.flatMap_append]
  simp [pairEncode]

lemma tapeFrame_split_digit (bs : List Bool) (a : List GammaR) (x : GammaR)
    (b : List GammaR) :
    tapeFrame bs (a ++ [x] ++ b) =
      ([GammaR.blank] ++ bitsWord bs ++ [GammaR.blank] ++ pairEncode a ++ [GammaR.mark]) ++
        (x :: pairEncode b) := by
  rw [tapeFrame, pairEncode_split]
  simp [List.append_assoc]

lemma tapeFrame_get_mark (bs : List Bool) (a : List GammaR) (x : GammaR) (b : List GammaR)
    (h : bs.length + 2 + 2 * a.length < (tapeFrame bs (a ++ [x] ++ b)).length) :
    (tapeFrame bs (a ++ [x] ++ b))[bs.length + 2 + 2 * a.length]'h = .mark := by
  have heq : tapeFrame bs (a ++ [x] ++ b) =
      ([GammaR.blank] ++ bitsWord bs ++ [GammaR.blank] ++ pairEncode a) ++
        (GammaR.mark :: x :: pairEncode b) := by
    rw [tapeFrame, pairEncode_split]
    simp [List.append_assoc]
  have hlen : bs.length + 2 + 2 * a.length =
      ([GammaR.blank] ++ bitsWord bs ++ [GammaR.blank] ++ pairEncode a).length := by
    simp [bitsWord, pairEncode_length]; omega
  exact (getElem_congr heq hlen h (by rw [← heq, ← hlen]; exact h)).trans
    (getElem_append_head _ _ _ _)

lemma tapeFrame_get_val (bs : List Bool) (a : List GammaR) (x : GammaR) (b : List GammaR)
    (h : bs.length + 2 + 2 * a.length + 1 < (tapeFrame bs (a ++ [x] ++ b)).length) :
    (tapeFrame bs (a ++ [x] ++ b))[bs.length + 2 + 2 * a.length + 1]'h = x := by
  have hlen : bs.length + 2 + 2 * a.length + 1 =
      ([GammaR.blank] ++ bitsWord bs ++ [GammaR.blank] ++ pairEncode a ++
        [GammaR.mark]).length := by
    simp [bitsWord, pairEncode_length]; omega
  exact (getElem_congr (tapeFrame_split_digit bs a x b) hlen h
    (by rw [← tapeFrame_split_digit, ← hlen]; exact h)).trans (getElem_append_head _ _ _ _)

lemma tapeFrame_set_val (bs : List Bool) (a : List GammaR) (x x' : GammaR)
    (b : List GammaR) :
    (tapeFrame bs (a ++ [x] ++ b)).set (bs.length + 2 + 2 * a.length + 1) x' =
      tapeFrame bs (a ++ [x'] ++ b) := by
  have hlen :
      ([GammaR.blank] ++ bitsWord bs ++ [GammaR.blank] ++ pairEncode a ++ [GammaR.mark]).length =
      bs.length + 2 + 2 * a.length + 1 := by simp [bitsWord, pairEncode_length]; omega
  rw [tapeFrame_split_digit, ← hlen, set_append_head, ← tapeFrame_split_digit]

lemma tapeFrame_set_bit (bs₁ : List Bool) (b : Bool) (bs₂ : List Bool) (b' : Bool)
    (ds : List GammaR) :
    (tapeFrame (bs₁ ++ b :: bs₂) ds).set (1 + bs₁.length) (bitTok b') =
      tapeFrame (bs₁ ++ b' :: bs₂) ds := by
  have heq : tapeFrame (bs₁ ++ b :: bs₂) ds =
      ([GammaR.blank] ++ bitsWord bs₁) ++
        (bitTok b :: (bitsWord bs₂ ++ [GammaR.blank] ++ pairEncode ds)) := by
    simp [tapeFrame, bitsWord, List.append_assoc]
  have hlen : ([GammaR.blank] ++ bitsWord bs₁).length = 1 + bs₁.length := by simp [bitsWord]; omega
  rw [heq, ← hlen, set_append_head]
  simp [tapeFrame, bitsWord, List.append_assoc]

lemma outputTM_dec_to_digits (bs : List Bool) (hbs : ∃ b ∈ bs, b = true)
    (ds : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape 1 (tapeFrame bs ds), qCheckEmpty⟩
      ⟨shiftedTape (bs.length + 2) (tapeFrame (decBitsList bs) ds), qDigitsStart⟩ := by
  have hex : ∃ (l₁ l₂ : List Bool), bs = l₁ ++ true :: l₂ ∧ ∀ x ∈ l₂, x = false := by
    induction bs using List.reverseRecOn with
    | nil => rcases hbs with ⟨_, h, _⟩; cases h
    | append_singleton l b ih =>
      cases b with
      | true => exact ⟨l, [], rfl, by simp⟩
      | false =>
        have hl : ∃ x ∈ l, x = true := by
          rcases hbs with ⟨_, hx, rfl⟩
          rcases List.mem_append.mp hx with hxl | hxr
          · exact ⟨_, hxl, rfl⟩
          · simp at hxr
        obtain ⟨l₁, l₂, rfl, hl₂⟩ := ih hl
        refine ⟨l₁, l₂ ++ [false], by simp [List.append_assoc], fun x hx ↦ ?_⟩
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hl₂ x hx1
        · simp only [List.mem_singleton] at hx2; exact hx2
  obtain ⟨l₁, l₂, rfl, hl₂⟩ := hex
  have hdec_eq : decBitsList (l₁ ++ true :: l₂) = l₁ ++ false :: List.replicate l₂.length true := by
    induction l₂ using List.reverseRecOn with
    | nil => simpa using decBitsList_append_true l₁
    | append_singleton l₂ b ih =>
      have hb : b = false := hl₂ b (by simp); subst hb
      have hassoc : l₁ ++ true :: (l₂ ++ [false]) = (l₁ ++ true :: l₂) ++ [false] := by
        simp [List.append_assoc]
      rw [hassoc, decBitsList_append_false,
        ih (fun x hx ↦ hl₂ x (List.mem_append_left _ hx)) ⟨true, by simp, rfl⟩]
      simp [List.replicate_succ', List.append_assoc]
  have hwalk_seek : ∀ (p q suf : List Bool),
      TMReaches outputTM
        ⟨shiftedTape (1 + p.length : ℕ) (tapeFrame (p ++ q ++ suf) ds), qSeekBitsEnd⟩
        ⟨shiftedTape (1 + (p ++ q).length : ℕ) (tapeFrame (p ++ q ++ suf) ds), qSeekBitsEnd⟩ := by
    intro p q suf
    refine walk_right_shifted outputTM qSeekBitsEnd (inl_not_mem_accept _ (by decide))
      (fun s ↦ decide (s ≠ .blank))
      (fun s hs ↦ by
        simp only [decide_eq_true_eq] at hs
        dsimp only [outputTM]; simp only []; rw [ite_eq_right (fun h ↦ absurd h hs)])
      (tapeFrame (p ++ q ++ suf) ds) (1 + p.length) (1 + (p ++ q).length) (by simp)
      (by simp [tapeFrame_length]; omega)
      (fun k hk hk1 hk2 ↦ by
        simp only [decide_eq_true_eq]
        obtain ⟨d, hd⟩ : ∃ d, k = 1 + d := ⟨k - 1, by omega⟩
        have hbit := tapeFrame_get_bit (p ++ q ++ suf) ds d (by simp at hk2 ⊢; omega)
          (by simpa [hd] using hk)
        simp only [hd, hbit]; exact bitTok_ne_blank _)
  have hdelta_ce : ∀ b : Bool, outputTM.delta qCheckEmpty (bitTok b) =
      some (if b then qSeekBitsEnd else qCheckZero, bitTok b, .right) := by
    intro b; cases b
    · dsimp only [outputTM, bitTok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (fun h : tok6 4 = .blank ↦ absurd h (bitTok_ne_blank false))]
    · dsimp only [outputTM, bitTok]; simp only [↓reduceIte]
      rw [ite_eq_right (fun h : tok6 5 = .blank ↦ absurd h (bitTok_ne_blank true)),
        ite_eq_right (fun h : tok6 5 = tok6 4 ↦ absurd h.symm bitTok_false_ne_true)]
  have hdelta_cz : ∀ b : Bool, outputTM.delta qCheckZero (bitTok b) =
      some (if b then qSeekBitsEnd else qCheckZero, bitTok b, .right) := by
    intro b; cases b
    · dsimp only [outputTM, bitTok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (fun h : tok6 4 = .blank ↦ absurd h (bitTok_ne_blank false))]
    · dsimp only [outputTM, bitTok]; simp only [↓reduceIte]
      rw [ite_eq_right (fun h : tok6 5 = .blank ↦ absurd h (bitTok_ne_blank true)),
        ite_eq_right (fun h : tok6 5 = tok6 4 ↦ absurd h.symm bitTok_false_ne_true)]
  have hdelta_dec : ∀ b : Bool, outputTM.delta qDecBits (bitTok b) =
      some (if b then qGotoDigits else qDecBits, bitTok (!b), if b then .right else .left) := by
    intro b; cases b
    · dsimp only [outputTM, bitTok]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    · dsimp only [outputTM, bitTok]; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [ite_eq_right (fun h : tok6 5 = tok6 4 ↦ absurd h.symm bitTok_false_ne_true)]
  have hreach_seek : ∀ (q : OutputQ) (_ : q = qCheckEmpty ∨ q = qCheckZero) (p r : List Bool),
      TMReaches outputTM
        ⟨shiftedTape (1 + p.length : ℕ) (tapeFrame (p ++ r ++ true :: l₂) ds), q⟩
        ⟨shiftedTape (1 + p.length + r.length + 1 : ℕ) (tapeFrame (p ++ r ++ true :: l₂) ds),
          qSeekBitsEnd⟩ := by
    intro q hq p r; induction r generalizing q p with
    | nil =>
      simp only [List.append_nil, List.length_nil]
      have hbit := tapeFrame_get_bit (p ++ true :: l₂) ds p.length (by simp)
        (by simp [tapeFrame_length]; omega)
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hbit
      have hd_eq : outputTM.delta q (bitTok true) = some (qSeekBitsEnd, bitTok true, .right) := by
        rcases hq with rfl | rfl <;> [exact hdelta_ce true; exact hdelta_cz true]
      exact outputStep_right_stay q qSeekBitsEnd
        (by rcases hq with rfl | rfl <;> exact inl_not_mem_accept _ (by decide))
        _ (i := 1 + p.length) (j := 1 + p.length + 0 + 1)
        (by simp [tapeFrame_length]; omega) (bitTok true) hbit hd_eq (by omega)
    | cons b r ih =>
      cases b
      · have hd_eq : outputTM.delta q (bitTok false) = some (qCheckZero, bitTok false, .right) := by
          rcases hq with rfl | rfl <;> [exact hdelta_ce false; exact hdelta_cz false]
        have hlt_b : 1 + p.length < (tapeFrame (p ++ false :: r ++ true :: l₂) ds).length := by
          simp [tapeFrame_length]; omega
        have hbit_f : (tapeFrame (p ++ false :: r ++ true :: l₂) ds)[1 + p.length]'hlt_b =
            bitTok false := by
          simpa [List.append_assoc] using tapeFrame_get_bit (p ++ (false :: r ++ true :: l₂)) ds
            p.length (by simp) (by simpa [List.append_assoc] using hlt_b)
        have hs1 := outputStep_right_stay q qCheckZero
          (by rcases hq with rfl | rfl <;> exact inl_not_mem_accept _ (by decide))
          (tapeFrame (p ++ false :: r ++ true :: l₂) ds) (i := 1 + p.length)
          (j := 1 + (p ++ [false]).length) hlt_b (bitTok false) hbit_f hd_eq (by simp; omega)
        have hih := ih qCheckZero (Or.inr rfl) (p ++ [false])
        have hassoc_f : (p ++ [false]) ++ r ++ true :: l₂ = p ++ false :: r ++ true :: l₂ := by
          simp [List.append_assoc]
        have hpos : 1 + (p ++ [false]).length + r.length + 1 =
            1 + p.length + (false :: r).length + 1 := by simp; omega
        rw [hpos, hassoc_f] at hih; exact hs1.trans hih
      · have hd_eq : outputTM.delta q (bitTok true) = some (qSeekBitsEnd, bitTok true, .right) := by
          rcases hq with rfl | rfl <;> [exact hdelta_ce true; exact hdelta_cz true]
        have hlt_b : 1 + p.length < (tapeFrame (p ++ true :: r ++ true :: l₂) ds).length := by
          simp [tapeFrame_length]; omega
        have hbit_t : (tapeFrame (p ++ true :: r ++ true :: l₂) ds)[1 + p.length]'hlt_b =
            bitTok true := by
          simpa [List.append_assoc] using tapeFrame_get_bit (p ++ (true :: r ++ true :: l₂)) ds
            p.length (by simp) (by simpa [List.append_assoc] using hlt_b)
        have hs1 := outputStep_right_stay q qSeekBitsEnd
          (by rcases hq with rfl | rfl <;> exact inl_not_mem_accept _ (by decide))
          (tapeFrame (p ++ true :: r ++ true :: l₂) ds) (i := 1 + p.length)
          (j := 1 + (p ++ [true]).length) hlt_b (bitTok true) hbit_t hd_eq (by simp; omega)
        have hw := hwalk_seek (p ++ [true]) (r ++ [true]) l₂
        have hassoc_t : (p ++ [true]) ++ (r ++ [true]) ++ l₂ =
            p ++ true :: r ++ true :: l₂ := by simp [List.append_assoc]
        have hpos : 1 + ((p ++ [true]) ++ (r ++ [true])).length =
            1 + p.length + (true :: r).length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [hpos, hassoc_t] at hw; exact hs1.trans hw
  have hstep1 : TMReaches outputTM
      ⟨shiftedTape (1 : ℕ) (tapeFrame (l₁ ++ true :: l₂) ds), qCheckEmpty⟩
      ⟨shiftedTape (1 + l₁.length + 1 : ℕ) (tapeFrame (l₁ ++ true :: l₂) ds), qSeekBitsEnd⟩ := by
    simpa using hreach_seek qCheckEmpty (Or.inl rfl) [] l₁
  have hstep2 : TMReaches outputTM
      ⟨shiftedTape (1 + l₁.length + 1 : ℕ) (tapeFrame (l₁ ++ true :: l₂) ds), qSeekBitsEnd⟩
      ⟨shiftedTape (1 + l₁.length + l₂.length : ℕ) (tapeFrame (l₁ ++ true :: l₂) ds),
        qDecBits⟩ := by
    have hlen_all : (l₁ ++ true :: l₂).length = l₁.length + 1 + l₂.length := by
      rw [List.length_append, List.length_cons]; omega
    have hw := hwalk_seek (l₁ ++ [true]) l₂ []
    have hpos1 : 1 + (l₁ ++ [true]).length = 1 + l₁.length + 1 := by simp; omega
    have hpos2 : 1 + ((l₁ ++ [true]) ++ l₂).length = (l₁ ++ true :: l₂).length + 1 := by
      rw [List.length_append, hlen_all]; simp; omega
    have hassoc : (l₁ ++ [true]) ++ l₂ ++ [] = l₁ ++ true :: l₂ := by simp [List.append_assoc]
    rw [hpos1, hpos2, hassoc] at hw
    have hlt_sep : (l₁ ++ true :: l₂).length + 1 < (tapeFrame (l₁ ++ true :: l₂) ds).length := by
      rw [tapeFrame_length, hlen_all]; omega
    have hturn := outputStep_left_stay qSeekBitsEnd qDecBits (inl_not_mem_accept _ (by decide))
      (tapeFrame (l₁ ++ true :: l₂) ds) (i := (l₁ ++ true :: l₂).length + 1)
      (j := 1 + l₁.length + l₂.length) hlt_sep .blank
      (tapeFrame_get_sep (l₁ ++ true :: l₂) ds hlt_sep)
      (by dsimp only [outputTM]; simp only [ite_true]) (by rw [hlen_all]; omega)
    exact hw.trans hturn
  have hdec_loop : ∀ (q suf : List Bool), (∀ x ∈ q, x = false) →
      TMReaches outputTM
        ⟨shiftedTape (1 + l₁.length + q.length : ℕ) (tapeFrame (l₁ ++ true :: q ++ suf) ds),
          qDecBits⟩
        ⟨shiftedTape (l₁.length + 2 : ℕ)
          (tapeFrame (l₁ ++ false :: List.replicate q.length true ++ suf) ds), qGotoDigits⟩ := by
    intro q; induction q using List.reverseRecOn with
    | nil =>
      intro suf _
      rw [List.append_assoc l₁ [true] suf]
      have hassoc_nil' : l₁ ++ false :: List.replicate ([] : List Bool).length true ++ suf =
          l₁ ++ false :: suf := by
        simp only [List.length_nil, List.replicate_zero]; exact List.append_assoc l₁ [false] suf
      rw [hassoc_nil']; simp only [List.length_nil, Nat.add_zero]
      have hbit := tapeFrame_get_bit (l₁ ++ ([true] ++ suf)) ds l₁.length (by simp)
        (by simp [tapeFrame_length]; omega)
      simp only [List.getElem_append_right le_rfl, Nat.sub_self] at hbit
      exact outputStep_right_to qDecBits qGotoDigits (inl_not_mem_accept _ (by decide))
        (i := 1 + l₁.length) (j := l₁.length + 2) (by simp [tapeFrame_length]; omega)
        (bitTok false) (by rw [hbit]; exact hdelta_dec true)
        (tapeFrame_set_bit l₁ true suf false ds) (by omega)
    | append_singleton q b ih =>
      intro suf hq
      have hb : b = false := hq b (by simp); subst hb
      have hassoc1 : l₁ ++ true :: (q ++ [false]) ++ suf =
          (l₁ ++ true :: q) ++ false :: suf := by simp [List.append_assoc]
      have hpos : 1 + (l₁ ++ true :: q).length = 1 + l₁.length + (q ++ [false]).length := by
        simp; omega
      have hlt_idx : 1 + l₁.length + (q ++ [false]).length <
          (tapeFrame (l₁ ++ true :: (q ++ [false]) ++ suf) ds).length := by
        simp [tapeFrame_length]; omega
      have hbit : (tapeFrame (l₁ ++ true :: (q ++ [false]) ++ suf) ds)[1 + l₁.length +
          (q ++ [false]).length]'hlt_idx = bitTok false := by
        have hlt_b : 1 + (l₁ ++ true :: q).length <
            (tapeFrame ((l₁ ++ true :: q) ++ false :: suf) ds).length := by
          rw [← hassoc1, hpos]; exact hlt_idx
        have h := tapeFrame_get_bit ((l₁ ++ true :: q) ++ false :: suf) ds
          (l₁ ++ true :: q).length (by simp) hlt_b
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h
        exact (getElem_congr (congrArg (fun bs ↦ tapeFrame bs ds) hassoc1)
          hpos.symm hlt_idx hlt_b).trans h
      have hset : (tapeFrame (l₁ ++ true :: (q ++ [false]) ++ suf) ds).set
          (1 + l₁.length + (q ++ [false]).length) (bitTok true) =
          tapeFrame (l₁ ++ true :: q ++ (true :: suf)) ds := by
        rw [hassoc1, ← hpos, tapeFrame_set_bit]
      have hs1 := outputStep_left_to qDecBits qDecBits (inl_not_mem_accept _ (by decide))
        (i := 1 + l₁.length + (q ++ [false]).length) (j := 1 + l₁.length + q.length) hlt_idx
        (bitTok true) (by rw [hbit]; exact hdelta_dec false) hset (by simp; omega)
      have hih := ih (true :: suf) (fun x hx ↦ hq x (List.mem_append_left _ hx))
      have hassoc2 : l₁ ++ false :: List.replicate (q ++ [false]).length true ++ suf =
          l₁ ++ false :: List.replicate q.length true ++ (true :: suf) := by
        simp [List.replicate_succ', List.append_assoc]
      rw [hassoc2]; exact hs1.trans hih
  have hstep3 := hdec_loop l₂ [] hl₂
  simp only [List.append_nil] at hstep3
  have hstep4 : TMReaches outputTM
      ⟨shiftedTape (l₁.length + 2 : ℕ)
        (tapeFrame (l₁ ++ false :: List.replicate l₂.length true) ds), qGotoDigits⟩
      ⟨shiftedTape ((l₁ ++ true :: l₂).length + 2)
        (tapeFrame (decBitsList (l₁ ++ true :: l₂)) ds), qDigitsStart⟩ := by
    let bs' := l₁ ++ false :: List.replicate l₂.length true
    have hbs'_len : bs'.length = (l₁ ++ true :: l₂).length := by simp [bs']
    have hwalk := walk_right_shifted outputTM qGotoDigits (inl_not_mem_accept _ (by decide))
      (fun s ↦ decide (s ≠ .blank))
      (fun s hs ↦ by
        simp only [decide_eq_true_eq] at hs
        dsimp only [outputTM]; simp only []; rw [ite_eq_right (fun h ↦ absurd h hs)])
      (tapeFrame bs' ds) (l₁.length + 2) (bs'.length + 1)
      (by simp only [bs', List.length_append, List.length_cons, List.length_replicate]; omega)
      (by simp [tapeFrame_length]; omega)
      (fun k hk hk1 hk2 ↦ by
        simp only [decide_eq_true_eq]
        obtain ⟨d, hd⟩ : ∃ d, k = 1 + d := ⟨k - 1, by omega⟩
        have hbit := tapeFrame_get_bit bs' ds d (by omega) (by simpa [hd] using hk)
        simp only [hd, hbit]; exact bitTok_ne_blank _)
    have hsep := tapeFrame_get_sep bs' ds (by simp [tapeFrame_length]; omega)
    have hturn := outputStep_right_stay qGotoDigits qDigitsStart (inl_not_mem_accept _ (by decide))
      (tapeFrame bs' ds) (i := bs'.length + 1) (j := (l₁ ++ true :: l₂).length + 2)
      (by simp [tapeFrame_length]; omega) .blank hsep
      (by dsimp only [outputTM]; simp only [ite_true]) (by omega)
    have hres := hwalk.trans hturn
    have hcast2 : (((l₁ ++ true :: l₂).length + 2 : ℕ) : ℤ) =
        ((l₁ ++ true :: l₂).length : ℤ) + 2 := by omega
    rw [hdec_eq]; rw [hcast2] at hres; exact hres
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

lemma outputTM_return_to_bits (bs : List Bool) (hbs : 1 ≤ bs.length)
    (pref : List GammaR) (x : GammaR) (suf : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * pref.length : ℕ) (tapeFrame bs (pref ++ [x] ++ suf)),
        qRetMark⟩
      ⟨shiftedTape (1 : ℕ) (tapeFrame bs (pref ++ [x] ++ suf)), qCheckEmpty⟩ := by
  have hloop : ∀ (a : List GammaR) (y : GammaR) (b : List GammaR),
      TMReaches outputTM
        ⟨shiftedTape (bs.length + 2 + 2 * a.length : ℕ) (tapeFrame bs (a ++ [y] ++ b)), qRetCheck⟩
        ⟨shiftedTape (bs.length : ℕ) (tapeFrame bs (a ++ [y] ++ b)), qRetCheck⟩ := by
    intro a; induction a using List.reverseRecOn with
    | nil =>
      intro y b
      have hmark := tapeFrame_get_mark bs [] y b (by simp [tapeFrame_length])
      have hs1 := outputStep_left_stay qRetCheck qRetVal (inl_not_mem_accept _ (by decide))
        (tapeFrame bs ([] ++ [y] ++ b)) (i := bs.length + 2 + 2 * ([] : List GammaR).length)
        (j := bs.length + 1) (by simp [tapeFrame_length]) .mark hmark rfl (by simp; omega)
      have hs2 := outputStep_left_stay qRetVal qRetCheck (inl_not_mem_accept _ (by decide))
        (tapeFrame bs ([] ++ [y] ++ b)) (i := bs.length + 1) (j := bs.length)
        (by simp [tapeFrame_length]; omega) _ rfl rfl (by omega)
      have hres := hs1.trans hs2
      have hcast : ((bs.length + 2 + 2 * ([] : List GammaR).length : ℕ) : ℤ) =
          ((bs.length + 2 : ℕ) : ℤ) := by simp
      rw [hcast] at hres; exact hres
    | append_singleton a z ih =>
      intro y b
      have hmark := tapeFrame_get_mark bs (a ++ [z]) y b (by simp [tapeFrame_length])
      have hs1 := outputStep_left_stay qRetCheck qRetVal (inl_not_mem_accept _ (by decide))
        (tapeFrame bs ((a ++ [z]) ++ [y] ++ b))
        (i := bs.length + 2 + 2 * (a ++ [z]).length) (j := bs.length + 2 + 2 * a.length + 1)
        (by simp [tapeFrame_length]) .mark hmark rfl (by simp; omega)
      have hs2 := outputStep_left_stay qRetVal qRetCheck (inl_not_mem_accept _ (by decide))
        (tapeFrame bs ((a ++ [z]) ++ [y] ++ b))
        (i := bs.length + 2 + 2 * a.length + 1) (j := bs.length + 2 + 2 * a.length)
        (by simp [tapeFrame_length]; omega) _ rfl rfl (by omega)
      have hassoc : (a ++ [z]) ++ [y] ++ b = a ++ [z] ++ ([y] ++ b) := by simp [List.append_assoc]
      rw [hassoc] at hs1 hs2 ⊢; exact hs1.trans (hs2.trans (ih z ([y] ++ b)))
  have hmark := tapeFrame_get_mark bs pref x suf (by simp [tapeFrame_length])
  have hs1 := outputStep_left_stay qRetMark qRetVal (inl_not_mem_accept _ (by decide))
    (tapeFrame bs (pref ++ [x] ++ suf))
    (i := bs.length + 2 + 2 * pref.length) (j := bs.length + 2 * pref.length + 1)
    (by simp [tapeFrame_length]) .mark hmark rfl (by omega)
  have hs2 := outputStep_left_stay qRetVal qRetCheck (inl_not_mem_accept _ (by decide))
    (tapeFrame bs (pref ++ [x] ++ suf))
    (i := bs.length + 2 * pref.length + 1) (j := bs.length + 2 * pref.length)
    (by simp [tapeFrame_length]; omega) _ rfl rfl (by omega)
  have hto_k : TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * pref.length : ℕ) (tapeFrame bs (pref ++ [x] ++ suf)),
        qRetMark⟩
      ⟨shiftedTape (bs.length : ℕ) (tapeFrame bs (pref ++ [x] ++ suf)), qRetCheck⟩ := by
    cases pref using List.reverseRecOn with
    | nil =>
      have hres := hs1.trans hs2
      have hcast1 : ((bs.length + 2 + 2 * ([] : List GammaR).length : ℕ) : ℤ) =
          ((bs.length + 2 : ℕ) : ℤ) := by simp
      have hcast2 : ((bs.length + 2 * ([] : List GammaR).length : ℕ) : ℤ) =
          (bs.length : ℤ) := by simp
      rw [hcast1, hcast2] at hres; exact hres
    | append_singleton a z =>
      have hpos1 : bs.length + 2 * (a ++ [z]).length + 1 =
          bs.length + 2 + 2 * a.length + 1 := by simp; omega
      have hpos2 : bs.length + 2 * (a ++ [z]).length = bs.length + 2 + 2 * a.length := by
        simp; omega
      have hassoc : (a ++ [z]) ++ [x] ++ suf = a ++ [z] ++ ([x] ++ suf) := by
        simp [List.append_assoc]
      rw [hpos1] at hs1; rw [hpos2] at hs2
      have hrest := hloop a z ([x] ++ suf)
      rw [← hassoc] at hrest; exact hs1.trans (hs2.trans hrest)
  obtain ⟨bs_init, b_last, rfl⟩ : ∃ bs_init b_last, bs = bs_init ++ [b_last] := by
    induction bs using List.reverseRecOn with
    | nil => simp at hbs
    | append_singleton l b _ => exact ⟨l, b, rfl⟩
  have hlen_bs : (bs_init ++ [b_last]).length = 1 + bs_init.length := by simp; omega
  have hbit_last : (tapeFrame (bs_init ++ [b_last]) (pref ++ [x] ++ suf))[(bs_init ++
      [b_last]).length]'(by simp [tapeFrame_length]; omega) = bitTok b_last := by
    simpa [hlen_bs] using tapeFrame_get_bit (bs_init ++ [b_last]) (pref ++ [x] ++ suf)
      bs_init.length (by simp) (by simp [tapeFrame_length]; omega)
  have hstep_k := outputStep_left_stay qRetCheck qRewindBits (inl_not_mem_accept _ (by decide))
    (tapeFrame (bs_init ++ [b_last]) (pref ++ [x] ++ suf))
    (i := (bs_init ++ [b_last]).length) (j := bs_init.length)
    (by simp [tapeFrame_length]; omega) (bitTok b_last) hbit_last
    (by dsimp only [outputTM]; simp only []
        rw [ite_eq_right (fun h ↦ absurd h (bitTok_ne_mark b_last))])
    (by simp only [List.length_append, List.length_singleton]; omega)
  have hwalk_l := walk_left_shifted outputTM qRewindBits (inl_not_mem_accept _ (by decide))
    (fun s ↦ decide (s ≠ .blank))
    (fun s hs ↦ by
      simp only [decide_eq_true_eq] at hs
      dsimp only [outputTM]; simp only []; rw [ite_eq_right (fun h ↦ absurd h hs)])
    (tapeFrame (bs_init ++ [b_last]) (pref ++ [x] ++ suf)) 0 bs_init.length (Nat.zero_le _)
    (by simp [tapeFrame_length]; omega)
    (fun k hk hk1 hk2 ↦ by
      simp only [decide_eq_true_eq]
      obtain ⟨d, hd⟩ : ∃ d, k = 1 + d := ⟨k - 1, by omega⟩
      have hbit := tapeFrame_get_bit (bs_init ++ [b_last]) (pref ++ [x] ++ suf) d
        (by simp; omega) (by simpa [hd] using hk)
      simp only [hd, hbit]; exact bitTok_ne_blank _)
  have hstep_0 := outputStep_right_stay qRewindBits qCheckEmpty (inl_not_mem_accept _ (by decide))
    (tapeFrame (bs_init ++ [b_last]) (pref ++ [x] ++ suf)) (i := 0) (j := 1)
    (by simp [tapeFrame_length]) .blank
    (tapeFrame_get_zero _ _ (by simp [tapeFrame_length])) rfl rfl
  exact hto_k.trans (hstep_k.trans (hwalk_l.trans hstep_0))

lemma tmReaches_pos_eq {q₁ q₂ : OutputQ} {w₁ w₂ : List GammaR} {z₁ z₂ : ℤ}
    (z₃ z₄ : ℤ) (h : TMReaches outputTM ⟨shiftedTape z₁ w₁, q₁⟩ ⟨shiftedTape z₂ w₂, q₂⟩)
    (hz₁ : z₁ = z₃) (hz₂ : z₂ = z₄) :
    TMReaches outputTM ⟨shiftedTape z₃ w₁, q₁⟩ ⟨shiftedTape z₄ w₂, q₂⟩ := by
  subst hz₁ hz₂; exact h

private lemma tapeFrame_last_bit_ne_mark (bs' : List Bool) (ds : List GammaR)
    (h : bs'.length < (tapeFrame bs' ds).length) :
    (tapeFrame bs' ds)[bs'.length]'h ≠ .mark := by
  induction bs' using List.reverseRecOn with
  | nil => simp [tapeFrame]
  | append_singleton l b _ =>
    have hb := tapeFrame_get_bit (l ++ [b]) ds l.length (by simp)
      (by simp [tapeFrame_length] at h ⊢; omega)
    have hidx : 1 + l.length = (l ++ [b]).length := by simp; omega
    have h0 : (tapeFrame (l ++ [b]) ds)[(l ++ [b]).length]'h = bitTok b :=
      (getElem_congr rfl hidx.symm h (by rw [hidx]; exact h)).trans (by simpa using hb)
    rw [h0]; exact bitTok_ne_mark b

private lemma outputTM_step_mark_right (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (bs : List Bool) (a : List GammaR) (x : GammaR) (b : List GammaR)
    (hd : outputTM.delta q .mark = some (q', .mark, .right)) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * a.length) (tapeFrame bs (a ++ [x] ++ b)), q⟩
      ⟨shiftedTape (bs.length + 2 + 2 * a.length + 1) (tapeFrame bs (a ++ [x] ++ b)), q'⟩ := by
  have hlt : bs.length + 2 + 2 * a.length < (tapeFrame bs (a ++ [x] ++ b)).length := by
    simp [tapeFrame_length]
  exact outputStep_right_stay q q' hq _ (i := bs.length + 2 + 2 * a.length)
    (j := bs.length + 2 + 2 * a.length + 1) hlt .mark (tapeFrame_get_mark bs a x b hlt) hd
    (by omega)

private lemma outputTM_step_val_left (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (bs : List Bool) (a : List GammaR) (x x' : GammaR) (b : List GammaR)
    (hd : outputTM.delta q x = some (q', x', .left)) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * a.length + 1) (tapeFrame bs (a ++ [x] ++ b)), q⟩
      ⟨shiftedTape (bs.length + 2 + 2 * a.length) (tapeFrame bs (a ++ [x'] ++ b)), q'⟩ := by
  have hlt : bs.length + 2 + 2 * a.length + 1 < (tapeFrame bs (a ++ [x] ++ b)).length := by
    simp [tapeFrame_length]; omega
  exact outputStep_left_to q q' hq (i := bs.length + 2 + 2 * a.length + 1)
    (j := bs.length + 2 + 2 * a.length) hlt x'
    (by rw [tapeFrame_get_val bs a x b hlt]; exact hd) (tapeFrame_set_val bs a x x' b) (by omega)

private lemma outputTM_step_val_left_nil (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (bs : List Bool) (a : List GammaR) (x x' : GammaR)
    (hd : outputTM.delta q x = some (q', x', .left)) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * a.length + 1) (tapeFrame bs (a ++ [x])), q⟩
      ⟨shiftedTape (bs.length + 2 + 2 * a.length) (tapeFrame bs (a ++ [x'])), q'⟩ := by
  simpa using outputTM_step_val_left q q' hq bs a x x' [] hd

private lemma outputTM_step_val_right (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (bs : List Bool) (a : List GammaR) (x x' : GammaR) (b : List GammaR)
    (hd : outputTM.delta q x = some (q', x', .right)) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * a.length + 1) (tapeFrame bs (a ++ [x] ++ b)), q⟩
      ⟨shiftedTape (bs.length + 2 + 2 * (a.length + 1)) (tapeFrame bs (a ++ [x'] ++ b)), q'⟩ := by
  have hlt : bs.length + 2 + 2 * a.length + 1 < (tapeFrame bs (a ++ [x] ++ b)).length := by
    simp [tapeFrame_length]; omega
  exact outputStep_right_to q q' hq (i := bs.length + 2 + 2 * a.length + 1)
    (j := bs.length + 2 + 2 * (a.length + 1)) hlt x'
    (by rw [tapeFrame_get_val bs a x b hlt]; exact hd) (tapeFrame_set_val bs a x x' b) (by omega)

private lemma outputTM_step_val_right_nil (q q' : OutputQ) (hq : q ∉ outputTM.accept)
    (bs : List Bool) (a : List GammaR) (x x' : GammaR)
    (hd : outputTM.delta q x = some (q', x', .right)) :
    TMReaches outputTM
      ⟨shiftedTape (bs.length + 2 + 2 * a.length + 1) (tapeFrame bs (a ++ [x])), q⟩
      ⟨shiftedTape (bs.length + 2 + 2 * (a.length + 1)) (tapeFrame bs (a ++ [x'])), q'⟩ := by
  simpa using outputTM_step_val_right q q' hq bs a x x' [] hd

private lemma outputTM_seek_last_digit (bs' : List Bool) (init_ds : List GammaR) (last_d : GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (bs'.length + 2) (tapeFrame bs' (init_ds ++ [last_d])), qDigitsStart⟩
      ⟨shiftedTape (bs'.length + 2 + 2 * init_ds.length + 1)
        (tapeFrame bs' (init_ds ++ [last_d])), qIncLastDigit⟩ := by
  cases init_ds with
  | nil =>
    have hs1 := outputTM_step_mark_right qDigitsStart qSeekDigitsVal
      (inl_not_mem_accept _ (by decide)) bs' [] last_d [] rfl
    have hs2 := outputTM_step_val_right qSeekDigitsVal qSeekDigitsMark
      (inl_not_mem_accept _ (by decide)) bs' [] last_d last_d [] rfl
    have hs3 := outputStep_left_end_to qSeekDigitsMark qIncLastDigit
      (inl_not_mem_accept _ (by decide)) (tapeFrame bs' ([] ++ [last_d] ++ []))
      (i := bs'.length + 4) (j := bs'.length + 3) (by simp [tapeFrame_length]) rfl (by omega)
    exact tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * ([] : List GammaR).length + 1)
      (hs1.trans (hs2.trans hs3)) (by simp) (by simp; omega)
  | cons d₀ ds' =>
    have hs1 := tmReaches_pos_eq (bs'.length + 2) (bs'.length + 3)
      (outputTM_step_mark_right qDigitsStart qSeekDigitsVal (inl_not_mem_accept _ (by decide))
        bs' [] d₀ (ds' ++ [last_d]) rfl) (by simp) (by simp; omega)
    have hloop : ∀ (p q : List GammaR), p ++ q = d₀ :: ds' →
        TMReaches outputTM
          ⟨shiftedTape (bs'.length + 2 + 2 * p.length + 1)
            (tapeFrame bs' ((d₀ :: ds') ++ [last_d])), qSeekDigitsVal⟩
          ⟨shiftedTape (bs'.length + 2 + 2 * (ds' ++ [last_d]).length + 1)
            (tapeFrame bs' ((d₀ :: ds') ++ [last_d])), qSeekDigitsVal⟩ := by
      intro p q; induction q generalizing p with
      | nil =>
        intro hp; simp only [List.append_nil] at hp; subst hp
        exact tmReaches_pos_eq (bs'.length + 2 + 2 * (d₀ :: ds').length + 1)
          (bs'.length + 2 + 2 * (ds' ++ [last_d]).length + 1)
          Relation.ReflTransGen.refl rfl (by simp)
      | cons y q ih =>
        intro hpq
        have hw_sp : (d₀ :: ds') ++ [last_d] = p ++ [y] ++ (q ++ [last_d]) := by
          rw [← hpq]; simp [List.append_assoc]
        have hsv := outputTM_step_val_right qSeekDigitsVal qSeekDigitsMark
          (inl_not_mem_accept _ (by decide)) bs' p y y (q ++ [last_d]) rfl
        rcases hq_cons : q ++ [last_d] with _ | ⟨z, q_rest⟩
        · simp at hq_cons
        · have hw_sp2 : p ++ [y] ++ (q ++ [last_d]) = (p ++ [y]) ++ [z] ++ q_rest := by
            rw [hq_cons]; simp [List.append_assoc]
          have hsm := outputTM_step_mark_right qSeekDigitsMark qSeekDigitsVal
            (inl_not_mem_accept _ (by decide)) bs' (p ++ [y]) z q_rest rfl
          have hsm' := tmReaches_pos_eq (bs'.length + 2 + 2 * (p.length + 1))
            (bs'.length + 2 + 2 * (p ++ [y]).length + 1) hsm
            (by simp only [List.length_append, List.length_singleton]; push_cast; omega) rfl
          have hih := tmReaches_pos_eq (bs'.length + 2 + 2 * (p ++ [y]).length + 1)
            (bs'.length + 2 + 2 * (ds' ++ [last_d]).length + 1)
            (ih (p ++ [y]) (by simpa [List.append_assoc] using hpq)) rfl rfl
          rw [hw_sp] at hih ⊢; rw [hw_sp2] at hsv hih ⊢; exact hsv.trans (hsm'.trans hih)
    have hmid := tmReaches_pos_eq (bs'.length + 3)
      (bs'.length + 2 + 2 * (ds' ++ [last_d]).length + 1)
      (hloop [] (d₀ :: ds') rfl) (by simp only [List.length_nil]; push_cast; omega) rfl
    have hsl := tmReaches_pos_eq (bs'.length + 2 + 2 * (ds' ++ [last_d]).length + 1)
      (bs'.length + 2 + 2 * ((d₀ :: ds').length + 1))
      (outputTM_step_val_right_nil qSeekDigitsVal qSeekDigitsMark
        (inl_not_mem_accept _ (by decide)) bs' (d₀ :: ds') last_d last_d rfl)
      (by simp) (by simp)
    have hse := outputStep_left_end_to qSeekDigitsMark qIncLastDigit
      (inl_not_mem_accept _ (by decide)) (tapeFrame bs' ((d₀ :: ds') ++ [last_d]))
      (i := bs'.length + 2 + 2 * ((d₀ :: ds').length + 1))
      (j := bs'.length + 2 + 2 * (d₀ :: ds').length + 1)
      (by simp [tapeFrame_length]) rfl (by omega)
    exact tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * (d₀ :: ds').length + 1)
      (hs1.trans (hmid.trans (hsl.trans hse))) rfl (by simp)

private lemma outputTM_rewind_to_ripple (bs' : List Bool) (l_init : List GammaR) (d_prev : GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (bs'.length + 2 + 2 * (l_init.length + 1))
        (tapeFrame bs' (l_init ++ [d_prev, .mark])), qStepBack1⟩
      ⟨shiftedTape (bs'.length + 2)
        (tapeFrame bs' (l_init ++ [d_prev, .mark])), qRippleMark⟩ := by
  let w := tapeFrame bs' (l_init ++ [d_prev, .mark])
  have hlen : w.length = bs'.length + 2 + 2 * (l_init.length + 2) := by simp [w, tapeFrame_length]
  have hs1 := outputStep_left_stay qStepBack1 qStepBack2 (inl_not_mem_accept _ (by decide)) w
    (i := bs'.length + 2 + 2 * (l_init.length + 1)) (j := bs'.length + 3 + 2 * l_init.length)
    (by omega) _ rfl rfl (by omega)
  have hs2 := outputStep_left_stay qStepBack2 qCheckL1 (inl_not_mem_accept _ (by decide)) w
    (i := bs'.length + 3 + 2 * l_init.length) (j := bs'.length + 2 + 2 * l_init.length)
    (by omega) _ rfl rfl (by omega)
  have hmk0 : w[bs'.length + 2 + 2 * l_init.length]'(by omega) = .mark := by
    have hlt_sp : bs'.length + 2 + 2 * l_init.length <
        (tapeFrame bs' (l_init ++ [d_prev] ++ [.mark])).length := by simp [tapeFrame_length]
    exact (getElem_congr (congrArg (tapeFrame bs') (by simp [List.append_assoc])) rfl
      (by simp only [w, tapeFrame_length] at hlen ⊢; omega) hlt_sp).trans
      (tapeFrame_get_mark bs' l_init d_prev [.mark] hlt_sp)
  have hs3 := outputStep_left_stay qCheckL1 qRewindDigitsVal (inl_not_mem_accept _ (by decide)) w
    (i := bs'.length + 2 + 2 * l_init.length) (j := bs'.length + 1 + 2 * l_init.length)
    (by omega) .mark hmk0 rfl (by omega)
  have hloop : ∀ (p q : List GammaR), p ++ q = l_init →
      TMReaches outputTM
        ⟨shiftedTape (bs'.length + 1 + 2 * p.length) w, qRewindDigitsVal⟩
        ⟨shiftedTape (bs'.length + 1) w, qRewindDigitsVal⟩ := by
    intro p; induction p using List.reverseRecOn with
    | nil => intro _ _; exact Relation.ReflTransGen.refl
    | append_singleton a z ih =>
      intro q haq
      have hlen_a : w.length = bs'.length + 2 + 2 * (a.length + 1 + q.length + 2) := by
        rw [hlen, ← haq]; simp; omega
      have hv := outputStep_left_stay qRewindDigitsVal qRewindDigitsCheck
        (inl_not_mem_accept _ (by decide)) w
        (i := bs'.length + 1 + 2 * (a ++ [z]).length) (j := bs'.length + 2 + 2 * a.length)
        (by simp at hlen_a ⊢; omega) _ rfl rfl (by simp; omega)
      have hw_a : l_init ++ [d_prev, .mark] = a ++ [z] ++ (q ++ [d_prev, .mark]) := by
        rw [← haq]; simp [List.append_assoc]
      have hmk : w[bs'.length + 2 + 2 * a.length]'(by omega) = .mark := by
        have hlt_a : bs'.length + 2 + 2 * a.length <
            (tapeFrame bs' (a ++ [z] ++ (q ++ [d_prev, .mark]))).length := by
          simp [tapeFrame_length]
        exact (getElem_congr (congrArg (tapeFrame bs') hw_a) rfl
          (by simp only [w, tapeFrame_length] at hlen ⊢; omega) hlt_a).trans
          (tapeFrame_get_mark bs' a z (q ++ [d_prev, .mark]) hlt_a)
      have hc := outputStep_left_stay qRewindDigitsCheck qRewindDigitsVal
        (inl_not_mem_accept _ (by decide)) w
        (i := bs'.length + 2 + 2 * a.length) (j := bs'.length + 1 + 2 * a.length)
        (by omega) .mark hmk rfl (by omega)
      exact hv.trans (hc.trans (ih (z :: q) (by simpa [List.append_assoc] using haq)))
  have h0_ne := tapeFrame_last_bit_ne_mark bs' (l_init ++ [d_prev, .mark])
    (by simp only [w, tapeFrame_length] at hlen ⊢; omega)
  have hs4 := outputStep_left_stay qRewindDigitsVal qRewindDigitsCheck
    (inl_not_mem_accept _ (by decide)) w (i := bs'.length + 1) (j := bs'.length)
    (by omega) _ rfl rfl (by omega)
  have hs5 := outputStep_right_stay qRewindDigitsCheck qRewindDigitsStep
    (inl_not_mem_accept _ (by decide)) w (i := bs'.length) (j := bs'.length + 1)
    (by omega) (w[bs'.length]'(by omega)) rfl
    (by dsimp only [outputTM]; simp only []; rw [ite_eq_right (fun h ↦ absurd h h0_ne)])
    (by omega)
  have hsep : w[bs'.length + 1]'(by omega) = .blank :=
    tapeFrame_get_sep bs' (l_init ++ [d_prev, .mark])
      (by simp only [w, tapeFrame_length] at hlen ⊢; omega)
  have hs6 := outputStep_right_stay qRewindDigitsStep qRippleMark
    (inl_not_mem_accept _ (by decide)) w (i := bs'.length + 1) (j := bs'.length + 2)
    (by omega) .blank hsep rfl (by omega)
  exact hs1.trans (hs2.trans (hs3.trans ((hloop l_init [] (List.append_nil _)).trans
    (hs4.trans (hs5.trans hs6)))))

private lemma outputTM_ripple_dMax (bs' : List Bool) (k : ℕ) (x_next : GammaR)
    (rest_end : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (bs'.length + 2)
        (tapeFrame bs' (List.replicate k (equivGammaROpt.symm (some ⟨2501, by decide⟩)) ++
          x_next :: rest_end ++ [.mark])), qRippleMark⟩
      ⟨shiftedTape (bs'.length + 2 + 2 * k)
        (tapeFrame bs' (List.replicate k .blank ++ x_next :: rest_end ++ [.mark])),
        qRippleMark⟩ := by
  let dMax : GammaR := equivGammaROpt.symm (some ⟨2501, by decide⟩)
  have hstep_one : ∀ (j : ℕ) (hj : j < k),
      TMReaches outputTM
        ⟨shiftedTape (bs'.length + 2 + 2 * j)
          (tapeFrame bs' (List.replicate j .blank ++ List.replicate (k - j) dMax ++
            x_next :: rest_end ++ [.mark])), qRippleMark⟩
        ⟨shiftedTape (bs'.length + 2 + 2 * (j + 1))
          (tapeFrame bs' (List.replicate (j + 1) .blank ++ List.replicate (k - (j + 1)) dMax ++
            x_next :: rest_end ++ [.mark])), qRippleMark⟩ := by
    intro j hj
    let tail_after := List.replicate (k - (j + 1)) dMax ++ x_next :: rest_end ++ [.mark]
    have hlist_eq : List.replicate j .blank ++ List.replicate (k - j) dMax ++
        x_next :: rest_end ++ [.mark] = List.replicate j .blank ++ [dMax] ++ tail_after := by
      have hkj : k - j = (k - (j + 1)) + 1 := by omega
      rw [hkj, List.replicate_succ]; simp [tail_after, List.append_assoc]
    have hlist_eq' : List.replicate (j + 1) .blank ++ List.replicate (k - (j + 1)) dMax ++
        x_next :: rest_end ++ [.mark] = List.replicate j .blank ++ [.blank] ++ tail_after := by
      rw [List.replicate_succ']; simp [tail_after, List.append_assoc]
    rw [hlist_eq, hlist_eq']
    have hs1 := tmReaches_pos_eq (bs'.length + 2 + 2 * j) (bs'.length + 2 + 2 * j + 1)
      (outputTM_step_mark_right qRippleMark qRippleVal (inl_not_mem_accept _ (by decide))
        bs' (List.replicate j .blank) dMax tail_after rfl) (by simp) (by simp)
    have hs2 := tmReaches_pos_eq (bs'.length + 2 + 2 * j + 1) (bs'.length + 2 + 2 * (j + 1))
      (outputTM_step_val_right qRippleVal qRippleNextMark (inl_not_mem_accept _ (by decide))
        bs' (List.replicate j .blank) dMax .blank tail_after
        (by dsimp only [outputTM, dMax]; simp)) (by simp) (by simp)
    have htail_len : 2 ≤ tail_after.length := by simp [tail_after]; omega
    obtain ⟨y₁, y₂, rem_t, htail_sp⟩ : ∃ y₁ y₂ rem_t, tail_after = [y₁] ++ (y₂ :: rem_t) := by
      rcases tail_after with _ | ⟨y₁, _ | ⟨y₂, rem_t⟩⟩ <;> simp at htail_len
      exact ⟨y₁, y₂, rem_t, rfl⟩
    have hw1_sp1 : List.replicate j .blank ++ [.blank] ++ tail_after =
        (List.replicate j .blank ++ [GammaR.blank]) ++ [y₁] ++ (y₂ :: rem_t) := by
      rw [htail_sp]; simp [List.append_assoc]
    have hs3 := tmReaches_pos_eq (bs'.length + 2 + 2 * (j + 1))
      (bs'.length + 2 + 2 * (j + 1) + 1)
      (outputTM_step_mark_right qRippleNextMark qRipplePeekVal
        (inl_not_mem_accept _ (by decide)) bs'
        (List.replicate j GammaR.blank ++ [GammaR.blank]) y₁ (y₂ :: rem_t) rfl) (by simp) (by simp)
    have hs4 := tmReaches_pos_eq (bs'.length + 2 + 2 * (j + 1) + 1)
      (bs'.length + 2 + 2 * (j + 2))
      (outputTM_step_val_right qRipplePeekVal qRipplePeekEnd
        (inl_not_mem_accept _ (by decide)) bs'
        (List.replicate j GammaR.blank ++ [GammaR.blank]) y₁ y₁ (y₂ :: rem_t) rfl)
      (by simp) (by simp; omega)
    have hw1_sp2 : List.replicate j .blank ++ [.blank] ++ tail_after =
        (List.replicate j .blank ++ [GammaR.blank, y₁]) ++ [y₂] ++ rem_t := by
      rw [htail_sp]; simp [List.append_assoc]
    let w1 := tapeFrame bs' ((List.replicate j .blank ++ [GammaR.blank, y₁]) ++ [y₂] ++ rem_t)
    have hlt2 : bs'.length + 2 + 2 * (j + 2) < w1.length := by simp [w1, tapeFrame_length]
    have hmk2 : w1[bs'.length + 2 + 2 * (j + 2)]'hlt2 = .mark := by
      have hlt_m :
          bs'.length + 2 + 2 * (List.replicate j GammaR.blank ++ [GammaR.blank, y₁]).length <
            (tapeFrame bs'
              ((List.replicate j GammaR.blank ++ [GammaR.blank, y₁]) ++ [y₂] ++ rem_t)).length := by
        simp [tapeFrame_length]
      exact (getElem_congr rfl (by simp) hlt2 hlt_m).trans
        (tapeFrame_get_mark bs'
          (List.replicate j GammaR.blank ++ [GammaR.blank, y₁]) y₂ rem_t hlt_m)
    have hs5' := outputStep_left_stay qRipplePeekEnd qRippleBackToVal
      (inl_not_mem_accept _ (by decide)) w1 (i := bs'.length + 2 + 2 * (j + 2))
      (j := bs'.length + 2 + 2 * (j + 1) + 1) hlt2 .mark hmk2 rfl (by omega)
    have hs6' := outputStep_left_stay qRippleBackToVal qRippleMark
      (inl_not_mem_accept _ (by decide)) w1 (i := bs'.length + 2 + 2 * (j + 1) + 1)
      (j := bs'.length + 2 + 2 * (j + 1)) (by omega) _ rfl rfl (by omega)
    have htail_steps : TMReaches outputTM
        ⟨shiftedTape (bs'.length + 2 + 2 * (j + 1))
          (tapeFrame bs' (List.replicate j .blank ++ [.blank] ++ tail_after)), qRippleNextMark⟩
        ⟨shiftedTape (bs'.length + 2 + 2 * (j + 1))
          (tapeFrame bs' (List.replicate j .blank ++ [.blank] ++ tail_after)), qRippleMark⟩ := by
      rw [hw1_sp1]; refine hs3.trans (hs4.trans ?_)
      rw [← hw1_sp1, hw1_sp2]; exact hs5'.trans hs6'
    exact hs1.trans (hs2.trans htail_steps)
  have hloop : ∀ m (hm : m ≤ k),
      TMReaches outputTM
        ⟨shiftedTape (bs'.length + 2)
          (tapeFrame bs' (List.replicate k dMax ++ x_next :: rest_end ++ [.mark])), qRippleMark⟩
        ⟨shiftedTape (bs'.length + 2 + 2 * m)
          (tapeFrame bs' (List.replicate m .blank ++ List.replicate (k - m) dMax ++
            x_next :: rest_end ++ [.mark])), qRippleMark⟩ := by
    intro m; induction m with
    | zero =>
      intro _; simp only [List.append_assoc, List.cons_append, CharP.cast_eq_zero, mul_zero,
        add_zero, List.replicate_zero, tsub_zero, List.nil_append]; exact Relation.ReflTransGen.refl
    | succ m ih => intro hm; exact (ih (Nat.le_of_lt hm)).trans (hstep_one m hm)
  simpa [dMax] using hloop k le_rfl

private lemma outputTM_inc_last_dMax (bs' : List Bool) (init_ds : List GammaR) :
    TMReaches outputTM
      ⟨shiftedTape (bs'.length + 2) (tapeFrame bs' (init_ds ++
        [equivGammaROpt.symm (some ⟨2501, by decide⟩)])), qDigitsStart⟩
      ⟨shiftedTape (bs'.length + 2 + 2 * init_ds.length)
        (tapeFrame bs' (init_ds ++ [.mark])), qStepBack1⟩ := by
  let dMax : GammaR := equivGammaROpt.symm (some ⟨2501, by decide⟩)
  exact (outputTM_seek_last_digit bs' init_ds dMax).trans
    (outputTM_step_val_left_nil qIncLastDigit qStepBack1 (inl_not_mem_accept _ (by decide))
      bs' init_ds dMax .mark (by dsimp only [outputTM, dMax]; simp; rfl))

lemma outputTM_inc_digits (bs' : List Bool) (acc : ℕ) :
    ∃ (pref : List GammaR) (x : GammaR) (suf : List GammaR),
      digitsList (acc + 1) = pref ++ [x] ++ suf ∧
      TMReaches outputTM
        ⟨shiftedTape (bs'.length + 2) (tapeFrame bs' (digitsList acc)), qDigitsStart⟩
        ⟨shiftedTape (bs'.length + 2 + 2 * pref.length : ℕ)
          (tapeFrame bs' (pref ++ [x] ++ suf)), qRetMark⟩ := by
  let dMax : GammaR := equivGammaROpt.symm (some ⟨2501, by decide⟩)
  rcases digitsList_succ_cases acc with
    ⟨hacc0, h0, h1⟩ | ⟨pref, r, hr, ha, ha1⟩ | ⟨ha, ha1⟩ | ⟨j, d, rest, hd, ha, ha1⟩ |
    ⟨L₀, hL₀, ha, ha1⟩
  · subst hacc0; refine ⟨[], .mark, [], h1, ?_⟩; rw [h0]
    have hs1 := outputStep_right_end_to qDigitsStart qWriteFirstZero
      (inl_not_mem_accept _ (by decide)) (w := tapeFrame bs' [])
      (i := bs'.length + 2) (j := bs'.length + 3)
      (by simp [tapeFrame_length]) .mark rfl rfl (by omega)
    have hs2_raw := tmStep_left_at outputTM (q := qWriteFirstZero) (q' := qRetMark)
      (s' := GammaR.mark) (inl_not_mem_accept _ (by decide))
      ((tapeFrame bs' [] ++ [GammaR.mark]) ++ [GammaR.blank])
      (tapeFrame bs' [] ++ [GammaR.mark]).length (by simp)
      (by dsimp only [outputTM, qWriteFirstZero, qRetMark]; rfl)
    have hset2 : ((tapeFrame bs' [] ++ [GammaR.mark]) ++ [GammaR.blank]).set
        (tapeFrame bs' [] ++ [GammaR.mark]).length GammaR.mark =
        (tapeFrame bs' [] ++ [GammaR.mark]) ++ [GammaR.mark] := by
      rw [List.set_append_right _ _ le_rfl]; simp
    rw [shiftedTape_append_blank, hset2] at hs2_raw
    have hs2 : TMReaches outputTM
        ⟨shiftedTape (bs'.length + 3) (tapeFrame bs' [] ++ [.mark]), qWriteFirstZero⟩
        ⟨shiftedTape (bs'.length + 2) ((tapeFrame bs' [] ++ [.mark]) ++ [.mark]), qRetMark⟩ := by
      convert hs2_raw using 3 <;> simp [tapeFrame_length]; omega
    have htf : (tapeFrame bs' [] ++ [.mark]) ++ [.mark] = tapeFrame bs' ([] ++ [.mark] ++ []) := by
      simp [tapeFrame, bitsWord, pairEncode, List.append_assoc]
    rw [htf] at hs2
    exact tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * ([] : List GammaR).length)
      (hs1.trans hs2) (by simp) (by simp)
  · let x := equivGammaROpt.symm (some ⟨r.1 + 1, by omega⟩)
    refine ⟨pref, x, [], by simpa [x] using ha1, ?_⟩; rw [ha]
    have hs := outputTM_step_val_left_nil qIncLastDigit qRetMark (inl_not_mem_accept _ (by decide))
      bs' pref (equivGammaROpt.symm (some r)) x (by dsimp only [outputTM]; simp [hr, x])
    simpa [List.append_assoc] using tmReaches_pos_eq (bs'.length + 2)
      (bs'.length + 2 + 2 * pref.length)
      ((outputTM_seek_last_digit bs' pref (equivGammaROpt.symm (some r))).trans hs)
      (by simp) (by simp)
  · refine ⟨[GammaR.blank], .mark, [], ha1, ?_⟩; rw [ha]
    have hinc := tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2)
      (outputTM_inc_last_dMax bs' []) (by simp) (by simp)
    let w1 := tapeFrame bs' [.mark]
    have hlen1 : w1.length = bs'.length + 4 := by simp [w1, tapeFrame_length]
    have hs_b1 := outputStep_left_stay qStepBack1 qStepBack2 (inl_not_mem_accept _ (by decide)) w1
      (i := bs'.length + 2) (j := bs'.length + 1) (by omega) _ rfl rfl (by omega)
    have hs_b2 := outputStep_left_stay qStepBack2 qCheckL1 (inl_not_mem_accept _ (by decide)) w1
      (i := bs'.length + 1) (j := bs'.length) (by omega) _ rfl rfl (by omega)
    have h0_ne := tapeFrame_last_bit_ne_mark bs' [.mark] (by dsimp only [w1] at hlen1; omega)
    have hs_c := outputStep_right_stay qCheckL1 qExpandL1_0 (inl_not_mem_accept _ (by decide)) w1
      (i := bs'.length) (j := bs'.length + 1) (by omega) (w1[bs'.length]'(by omega)) rfl
      (by dsimp only [outputTM]; simp only []; rw [ite_eq_right (fun h ↦ absurd h h0_ne)])
      (by omega)
    have hs_e0 := outputStep_right_stay qExpandL1_0 qExpandL1_1
      (inl_not_mem_accept _ (by decide)) w1
      (i := bs'.length + 1) (j := bs'.length + 2) (by omega) .blank
      (tapeFrame_get_sep bs' [.mark] (by dsimp only [w1] at hlen1; omega)) rfl (by omega)
    have hs_e1 := tmReaches_pos_eq (bs'.length + 2) (bs'.length + 3)
      (outputTM_step_mark_right qExpandL1_1 qExpandL1_2 (inl_not_mem_accept _ (by decide))
        bs' [] .mark [] rfl) (by simp) (by simp; omega)
    have hs_e2 := tmReaches_pos_eq (bs'.length + 3) (bs'.length + 4)
      (outputTM_step_val_right qExpandL1_2 qExpandL1_3 (inl_not_mem_accept _ (by decide))
        bs' [] .mark .blank [] rfl) (by simp; omega) (by simp; omega)
    let w2 := tapeFrame bs' [.blank]
    have hs_e3 := outputStep_right_end_to qExpandL1_3 qExpandL1_4
      (inl_not_mem_accept _ (by decide)) (w := w2) (i := bs'.length + 4) (j := bs'.length + 5)
      (by simp [w2, tapeFrame_length]) .mark rfl rfl (by omega)
    have hs_e4_raw := tmStep_left_at outputTM (q := qExpandL1_4) (q' := qRetMark)
      (s' := GammaR.mark) (inl_not_mem_accept _ (by decide))
      ((w2 ++ [GammaR.mark]) ++ [GammaR.blank])
      (w2 ++ [GammaR.mark]).length (by simp) (by dsimp only [outputTM, qExpandL1_4, qRetMark]; rfl)
    have hset_e4 : ((w2 ++ [GammaR.mark]) ++ [GammaR.blank]).set
        (w2 ++ [GammaR.mark]).length GammaR.mark = (w2 ++ [GammaR.mark]) ++ [GammaR.mark] := by
      rw [List.set_append_right _ _ le_rfl]; simp
    rw [shiftedTape_append_blank, hset_e4] at hs_e4_raw
    have hs_e4 : TMReaches outputTM
        ⟨shiftedTape (bs'.length + 5) (w2 ++ [.mark]), qExpandL1_4⟩
        ⟨shiftedTape (bs'.length + 4) ((w2 ++ [.mark]) ++ [.mark]), qRetMark⟩ := by
      convert hs_e4_raw using 3 <;> simp [w2, tapeFrame_length] <;> omega
    have hw2_eq : (w2 ++ [.mark]) ++ [.mark] = tapeFrame bs' ([GammaR.blank] ++ [.mark] ++ []) := by
      simp [w2, tapeFrame, bitsWord, pairEncode, List.append_assoc]
    rw [hw2_eq] at hs_e4
    exact tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * ([GammaR.blank]).length)
      (hinc.trans (hs_b1.trans (hs_b2.trans (hs_c.trans
        (hs_e0.trans (hs_e1.trans (hs_e2.trans (hs_e3.trans hs_e4)))))))) (by simp) (by simp; omega)
  · let pref : List GammaR := List.replicate j .blank
    let x := equivGammaROpt.symm (incOpt d); let suf := rest ++ [.mark]
    refine ⟨pref, x, suf, by simpa [pref, x, suf, List.append_assoc] using ha1, ?_⟩; rw [ha]
    let init_ds := List.replicate j dMax ++ equivGammaROpt.symm d :: rest
    have hinc := outputTM_inc_last_dMax bs' init_ds
    obtain ⟨l_init, d_prev, hl_init⟩ : ∃ l_init d_prev, init_ds = l_init ++ [d_prev] := by
      induction rest using List.reverseRecOn with
      | nil => exact ⟨List.replicate j dMax, equivGammaROpt.symm d, rfl⟩
      | append_singleton r' z _ =>
        exact ⟨List.replicate j dMax ++ equivGammaROpt.symm d :: r', z,
          by simp [init_ds, List.append_assoc]⟩
    have hrew := outputTM_rewind_to_ripple bs' l_init d_prev
    have hrew_eq : l_init ++ [d_prev, .mark] = init_ds ++ [.mark] := by
      rw [hl_init]; simp [List.append_assoc]
    have hrew_len : (bs'.length + 2 + 2 * (l_init.length + 1) : ℤ) =
        bs'.length + 2 + 2 * init_ds.length := by
      have : init_ds.length = l_init.length + 1 := by simp [hl_init]
      omega
    rw [hrew_eq, hrew_len] at hrew
    have hrip := outputTM_ripple_dMax bs' j (equivGammaROpt.symm d) rest
    have hrip_eq : List.replicate j dMax ++ equivGammaROpt.symm d :: rest ++ [.mark] =
        init_ds ++ [.mark] := by simp [init_ds, List.append_assoc]
    rw [hrip_eq] at hrip
    have hs_rm := tmReaches_pos_eq (bs'.length + 2 + 2 * j) (bs'.length + 2 + 2 * j + 1)
      (outputTM_step_mark_right qRippleMark qRippleVal (inl_not_mem_accept _ (by decide))
        bs' pref (equivGammaROpt.symm d) suf rfl) (by simp [pref]) (by simp [pref])
    have hd_rv : outputTM.delta qRippleVal (equivGammaROpt.symm d) = some (qRetMark, x, .left) := by
      dsimp only [outputTM, x, incOpt]; rcases d with _ | r
      · simp
      · have hr_lt : r.1 < 2501 := by
          have hne : r.1 ≠ 2501 := fun h ↦ hd (congrArg some (Fin.ext h)); omega
        simp [hr_lt]
    have hs_rv := tmReaches_pos_eq (bs'.length + 2 + 2 * j + 1) (bs'.length + 2 + 2 * j)
      (outputTM_step_val_left qRippleVal qRetMark (inl_not_mem_accept _ (by decide))
        bs' pref (equivGammaROpt.symm d) x suf hd_rv) (by simp [pref]) (by simp [pref])
    have hw2_def : pref ++ equivGammaROpt.symm d :: rest ++ [.mark] =
        pref ++ [equivGammaROpt.symm d] ++ suf := by simp [suf, List.append_assoc]
    rw [hw2_def] at hrip
    exact tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * pref.length)
      (hinc.trans (hrew.trans (hrip.trans (hs_rm.trans hs_rv)))) (by simp) (by simp [pref])
  · let pref : List GammaR := List.replicate L₀ .blank
    refine ⟨pref, .blank, [GammaR.mark], by
      simpa [pref, List.replicate_succ', List.append_assoc] using ha1, ?_⟩; rw [ha]
    obtain ⟨m₀, rfl⟩ : ∃ m₀, L₀ = m₀ + 1 := ⟨L₀ - 1, by omega⟩
    have hrep_split : List.replicate (m₀ + 1 + 1) dMax =
        List.replicate (m₀ + 1) dMax ++ [dMax] := by simp [List.replicate_succ']
    rw [hrep_split]
    have hinc := tmReaches_pos_eq (bs'.length + 2) (bs'.length + 2 + 2 * (m₀ + 1))
      (outputTM_inc_last_dMax bs' (List.replicate (m₀ + 1) dMax)) (by simp) (by simp)
    have hrew := outputTM_rewind_to_ripple bs' (List.replicate m₀ dMax) dMax
    have hrew_eq : List.replicate m₀ dMax ++ [dMax, .mark] =
        List.replicate (m₀ + 1) dMax ++ [.mark] := by simp [List.replicate_succ', List.append_assoc]
    have hrew_len : (bs'.length + 2 + 2 * ((List.replicate m₀ dMax).length + 1) : ℤ) =
        bs'.length + 2 + 2 * (m₀ + 1) := by simp
    rw [hrew_eq, hrew_len] at hrew
    have hrip := outputTM_ripple_dMax bs' m₀ dMax []
    have hrip_eq : List.replicate m₀ dMax ++ dMax :: [] ++ [.mark] =
        List.replicate (m₀ + 1) dMax ++ [.mark] := by simp [List.replicate_succ', List.append_assoc]
    have hw2_def : List.replicate m₀ .blank ++ dMax :: [] ++ [.mark] =
        List.replicate m₀ .blank ++ [dMax] ++ [.mark] := by simp [List.append_assoc]
    rw [hrip_eq, hw2_def] at hrip
    have hs_rm := tmReaches_pos_eq (bs'.length + 2 + 2 * m₀) (bs'.length + 2 + 2 * m₀ + 1)
      (outputTM_step_mark_right qRippleMark qRippleVal (inl_not_mem_accept _ (by decide))
        bs' (List.replicate m₀ .blank) dMax [.mark] rfl) (by simp) (by simp)
    have hs_rv := tmReaches_pos_eq (bs'.length + 2 + 2 * m₀ + 1)
      (bs'.length + 2 + 2 * (m₀ + 1))
      (outputTM_step_val_right qRippleVal qRippleNextMark (inl_not_mem_accept _ (by decide))
        bs' (List.replicate m₀ .blank) dMax .blank [.mark]
        (by dsimp only [outputTM, dMax]; simp)) (by simp) (by simp)
    have hw3_sp : List.replicate m₀ .blank ++ [GammaR.blank] ++ [.mark] =
        (List.replicate m₀ .blank ++ [GammaR.blank]) ++ [.mark] ++ [] := by simp [List.append_assoc]
    rw [hw3_sp] at hs_rv
    have hs_nm := tmReaches_pos_eq (bs'.length + 2 + 2 * (m₀ + 1))
      (bs'.length + 2 + 2 * (m₀ + 1) + 1)
      (outputTM_step_mark_right qRippleNextMark qRipplePeekVal
        (inl_not_mem_accept _ (by decide)) bs' (List.replicate m₀ .blank ++ [GammaR.blank]) .mark
        [] rfl) (by simp) (by simp)
    have hs_pv := tmReaches_pos_eq (bs'.length + 2 + 2 * (m₀ + 1) + 1)
      (bs'.length + 2 + 2 * (m₀ + 2))
      (outputTM_step_val_right qRipplePeekVal qRipplePeekEnd
        (inl_not_mem_accept _ (by decide)) bs' (List.replicate m₀ .blank ++ [GammaR.blank]) .mark
        .mark [] rfl) (by simp) (by simp; omega)
    let w3 := tapeFrame bs' ((List.replicate m₀ .blank ++ [GammaR.blank]) ++ [.mark] ++ [])
    have hlen3 : w3.length = bs'.length + 2 + 2 * (m₀ + 2) := by simp [w3, tapeFrame_length]
    have hs_pe := outputStep_right_end_to qRipplePeekEnd qRippleExtendLast
      (inl_not_mem_accept _ (by decide)) (w := w3) (i := bs'.length + 2 + 2 * (m₀ + 2))
      (j := bs'.length + 2 + 2 * (m₀ + 2) + 1) hlen3.symm .mark rfl rfl (by omega)
    have hs_el_raw := tmStep_left_at outputTM (q := qRippleExtendLast) (q' := qRippleFixBack)
      (s' := GammaR.mark) (inl_not_mem_accept _ (by decide))
      ((w3 ++ [GammaR.mark]) ++ [GammaR.blank]) ((w3 ++ [GammaR.mark]).length) (by simp)
      (by simp [outputTM]; rfl)
    have hset_el : ((w3 ++ [GammaR.mark]) ++ [GammaR.blank]).set (w3 ++ [GammaR.mark]).length
        GammaR.mark = w3 ++ [.mark, .mark] := by rw [List.set_append_right _ _ le_rfl]; simp
    rw [shiftedTape_append_blank, hset_el] at hs_el_raw
    have hs_el : TMReaches outputTM
        ⟨shiftedTape (bs'.length + 2 + 2 * (m₀ + 2) + 1) (w3 ++ [.mark]), qRippleExtendLast⟩
        ⟨shiftedTape (bs'.length + 2 + 2 * (m₀ + 2)) (w3 ++ [.mark, .mark]), qRippleFixBack⟩ := by
      convert hs_el_raw using 3 <;> simp [hlen3]
    have hmark_end : (w3 ++ [.mark, .mark])[bs'.length + 2 + 2 * (m₀ + 2)]'(by simp [hlen3]) =
        .mark := by rw [List.getElem_append_right (by omega)]; simp [hlen3]
    have hs_fb := outputStep_left_stay qRippleFixBack qRippleFixLast
      (inl_not_mem_accept _ (by decide)) (w3 ++ [.mark, .mark])
      (i := bs'.length + 2 + 2 * (m₀ + 2)) (j := bs'.length + 2 + 2 * (m₀ + 1) + 1)
      (by simp [hlen3]) .mark hmark_end rfl (by omega)
    have hlt_w3 : bs'.length + 2 + 2 * (m₀ + 1) + 1 < w3.length := by rw [hlen3]; omega
    have hlen_p : bs'.length + 2 + 2 * (m₀ + 1) + 1 =
        bs'.length + 2 + 2 * (List.replicate m₀ GammaR.blank ++ [GammaR.blank]).length + 1 := by
      simp
    have hval3' : (w3 ++ [.mark, .mark])[bs'.length + 2 + 2 * (m₀ + 1) + 1]'(by simp [hlen3]) =
        .mark := by
      rw [List.getElem_append_left hlt_w3]
      exact (getElem_congr rfl hlen_p hlt_w3 (by rw [← hlen_p]; exact hlt_w3)).trans
        (tapeFrame_get_val bs' (List.replicate m₀ .blank ++ [GammaR.blank]) .mark []
          (by rw [← hlen_p]; exact hlt_w3))
    have hset4 : (w3 ++ [GammaR.mark, GammaR.mark]).set (bs'.length + 2 + 2 * (m₀ + 1) + 1) .blank =
        tapeFrame bs' (pref ++ [GammaR.blank] ++ [.mark]) := by
      have hset_w3 : w3.set (bs'.length + 2 + 2 * (m₀ + 1) + 1) .blank =
          tapeFrame bs' (List.replicate m₀ .blank ++ [GammaR.blank] ++ [.blank]) := by
        dsimp only [w3]; rw [hlen_p, tapeFrame_set_val, List.append_nil]
      have hsp3 : w3 ++ [.mark, .mark] = (w3 ++ [.mark]) ++ [.mark] := by simp
      rw [hsp3, List.set_append_left, List.set_append_left, hset_w3]
      · dsimp only [pref]; rw [← List.replicate_succ']
        simp [tapeFrame, pairEncode, List.flatMap_append, List.append_assoc]
      · exact hlt_w3
      · simp; omega
    have hs_fl := outputStep_left_to qRippleFixLast qRetMark (inl_not_mem_accept _ (by decide))
      (i := bs'.length + 2 + 2 * (m₀ + 1) + 1) (j := bs'.length + 2 + 2 * (m₀ + 1))
      (by simp [hlen3]) .blank (by rw [hval3']; rfl) hset4 (by omega)
    exact tmReaches_pos_eq (bs'.length + 2) ((bs'.length + 2 + 2 * pref.length : ℕ) : ℤ)
      (hinc.trans (hrew.trans (hrip.trans (hs_rm.trans (hs_rv.trans
        (hs_nm.trans (hs_pv.trans (hs_pe.trans (hs_el.trans (hs_fb.trans hs_fl))))))))))
      (by simp) (by simp [pref])

end Papers.arxiv_2511_01414
