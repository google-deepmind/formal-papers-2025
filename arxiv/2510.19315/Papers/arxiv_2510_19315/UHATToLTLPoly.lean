module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.UHATToLTL
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Ring

/-!
# Padded Polynomial-Time Realization of the UHAT-to-LTL Translation

This module defines the budget-guarded padded UHAT-to-LTL translation `uhatToLTLPad` and its
polynomial exponent `uhatLTLPadExp`, proves that both are computable in polynomial time
(`polyTime_uhatToLTLPad`, `polyTime_uhatLTLPadExp`), and exports shared polynomial-time encoding
combinators (`polyTime_enc_length`, `pt_lt`, `pt_le`, `pt_eq`) reused across the PSPACE/EXPSPACE
complexity modules. Combined with the cap-non-triggering bounds in `UHATToLTLExpTime`, this yields
Proposition 12 (`prop:UHAT-LTL`) of `arXiv:2510.19315v3`.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing Turing.MultiTapeTM

/-! ### Padded Definitions -/

/-- Padded fixed-precision rational grid truncated to at most `N` entries. -/
@[expose] def uhatValueGridCap (T : UHAT) (N : ℕ) : List ℚ :=
  let D := uhatCommonDen T
  let B := uhatNumBound T
  (List.range (min N (2 * B + 1))).map fun k : ℕ ↦ Rat.divInt ((k : ℤ) - (B : ℤ)) (D : ℤ)

/-- When the budget `N` covers the full grid size, `uhatValueGridCap T N` equals
`uhatValueGrid T`. -/
theorem uhatValueGridCap_eq_uhatValueGrid {T : UHAT} {N : ℕ}
    (hN : 2 * uhatNumBound T + 1 ≤ N) :
    uhatValueGridCap T N = uhatValueGrid T := by
  unfold uhatValueGridCap
  dsimp only
  rw [Nat.min_eq_right hN, uhatValueGrid_eq_map_divInt]

/-- Guarded single coordinate-extension step for enumerating `F^d` within encoding budget `N`. -/
@[expose] def vecGridStepCap (F : List ℚ) (N : ℕ) (acc : List (List ℚ)) : List (List ℚ) :=
  let next := F.flatMap fun q ↦ acc.map fun v ↦ q :: v
  if (encList (encList encRat) next).length ≤ N then next else []

/-- Guarded `d`-fold Cartesian power of `F` within encoding budget `N`. -/
@[expose] def vecGridCap (F : List ℚ) (d N : ℕ) : List (List ℚ) :=
  (vecGridStepCap F N)^[d] [[]]

/-- Base case of `vecGridCap` at dimension `0`. -/
@[simp] theorem vecGridCap_zero (F : List ℚ) (N : ℕ) : vecGridCap F 0 N = [[]] := rfl

/-- Inductive step of `vecGridCap` when the next grid fits within encoding budget `N`. -/
theorem vecGridCap_succ_of_le {F : List ℚ} {d N : ℕ}
    (hprev : vecGridCap F d N = vecGrid F d)
    (hle : (encList (encList encRat) (vecGrid F (d + 1))).length ≤ N) :
    vecGridCap F (d + 1) N = vecGrid F (d + 1) := by
  unfold vecGridCap at hprev ⊢
  rw [Function.iterate_succ_apply', hprev]
  dsimp only [vecGridStepCap]
  change (if (encList (encList encRat) (vecGrid F (d + 1))).length ≤ N then
      vecGrid F (d + 1) else []) = vecGrid F (d + 1)
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Guarded initial layer-0 formula table within encoding budget `N`. -/
@[expose] def uhatInitTableCap (T : UHAT) (F : List ℚ) (N : ℕ) :
    List (List ℚ × LTLFormula ℕ) :=
  let next := (vecGridCap F T.embDim N).map fun v ↦
    (v, LTLFormula.bigOr (((List.range T.alphSize).filter fun a ↦
      decide (T.emb.getD a (List.replicate T.embDim 0) = v)).map LTLFormula.atom))
  if (encList (encPair (encList encRat) encLTLFormula) next).length ≤ N then next else []

/-- When the guarded vector grid and table encoding fit within `N`, `uhatInitTableCap` equals
`uhatInitTable`. -/
theorem uhatInitTableCap_eq_uhatInitTable {T : UHAT} {F : List ℚ} {N : ℕ}
    (hgrid : vecGridCap F T.embDim N = vecGrid F T.embDim)
    (hle : (encList (encPair (encList encRat) encLTLFormula) (uhatInitTable T F)).length ≤ N) :
    uhatInitTableCap T F N = uhatInitTable T F := by
  unfold uhatInitTableCap
  rw [hgrid]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Guarded single-layer table update within encoding budget `N`. -/
@[expose] def uhatLayerStepCap (F : List ℚ) (N : ℕ)
    (prev : List (List ℚ × LTLFormula ℕ)) (L : UHATLayer) : List (List ℚ × LTLFormula ℕ) :=
  let next := match L with
    | .relu d k =>
      (vecGridCap F d N).map fun v ↦
        (v, LTLFormula.bigOr ((prev.filter fun p ↦ decide (applyReLUAt k p.1 = v)).map Prod.snd))
    | .attn A =>
      (vecGridCap F A.outDim N).map fun v ↦ (v, uhatAttnFormula prev A v)
  if (encList (encPair (encList encRat) encLTLFormula) next).length ≤ N then next else []

/-- When the guarded vector grid and updated table encoding fit within `N`, `uhatLayerStepCap`
agrees with `uhatLayerStep`. -/
theorem uhatLayerStepCap_eq_uhatLayerStep {F : List ℚ} {N : ℕ}
    {prev : List (List ℚ × LTLFormula ℕ)} {L : UHATLayer}
    (hgrid : vecGridCap F L.outDim N = vecGrid F L.outDim)
    (hle : (encList (encPair (encList encRat) encLTLFormula)
      (uhatLayerStep F prev L)).length ≤ N) :
    uhatLayerStepCap F N prev L = uhatLayerStep F prev L := by
  cases L with
  | relu d k =>
    unfold uhatLayerStepCap
    dsimp only
    simp only [UHATLayer.outDim_relu] at hgrid
    rw [hgrid]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  | attn A =>
    unfold uhatLayerStepCap
    dsimp only
    simp only [UHATLayer.outDim_attn] at hgrid
    rw [hgrid]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

/-- Padded version of `uhatToLTL` taking a unary budget `N`. -/
@[expose] def uhatToLTLPad (p : UHAT × ℕ) : LTLRecognizer :=
  let T := p.1
  let N := p.2
  if T.isWellFormed then
    let F := uhatValueGridCap T N
    let tbl := T.layers.foldl (uhatLayerStepCap F N) (uhatInitTableCap T F N)
    { alphSize := T.alphSize, formula := uhatFinalFormula T tbl, outputPos := T.outputPos }
  else
    { alphSize := T.alphSize, formula := .bot, outputPos := T.outputPos }

/-- Evaluation of `uhatToLTLPad` on a well-formed UHAT. -/
theorem uhatToLTLPad_of_isWellFormed {T : UHAT} {N : ℕ} (h : T.isWellFormed = true) :
    uhatToLTLPad (T, N) =
      let F := uhatValueGridCap T N
      let tbl := T.layers.foldl (uhatLayerStepCap F N) (uhatInitTableCap T F N)
      { alphSize := T.alphSize, formula := uhatFinalFormula T tbl, outputPos := T.outputPos } := by
  simp [uhatToLTLPad, h]

/-- Evaluation of `uhatToLTLPad` on a malformed UHAT produces the constant `⊥` recognizer. -/
theorem uhatToLTLPad_of_isWellFormed_false {T : UHAT} {N : ℕ} (h : T.isWellFormed = false) :
    uhatToLTLPad (T, N) = { alphSize := T.alphSize, formula := .bot, outputPos := T.outputPos } :=
  by simp [uhatToLTLPad, h]

/-- Polynomial exponent `ν(T) = 32 * (uhatSize T + 1) ^ 4` for the padded translation. -/
abbrev uhatLTLPadExp (T : UHAT) : ℕ :=
  32 * (uhatSize T + 1) ^ 4

/-! ### Shared Polynomial-Time Helpers -/

/-- Encoding bit-length is computable in polynomial time into unary. -/
theorem polyTime_enc_length {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α ↦ (enc x).length) enc encUnary :=
  ComputableInPolyTime.length_bits_comp
    (ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := enc)))

/-- Polynomial-time Boolean conjunction combinator. -/
theorem pt_and {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool :=
  pt_comp (ComputableInPolyTime.of_finite (fun p : Bool × Bool ↦ p.1 && p.2))
    (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time unary strict comparison combinator. -/
theorem pt_lt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x < g x)) enc encBool :=
  ComputableInPolyTime.unary_lt' hf hg

/-- Polynomial-time unary `≤` comparison combinator. -/
theorem pt_le {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x ≤ g x)) enc encBool :=
  ComputableInPolyTime.unary_le' hf hg

/-- Polynomial-time decidable equality combinator. -/
theorem pt_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} [DecidableEq β]
    {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (hg : ComputableInPolyTime g encA encB) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encA encBool :=
  ComputableInPolyTime.decide_eq' hf hg

/-- Helper converting `if P then a else b` to `if decide P = true then a else b`. -/
theorem ite_eq_ite_decide {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    (if P then a else b) = (if decide P = true then a else b) := by
  by_cases h : P <;> simp [h]

/-- Polynomial-time constructor for `LTLRecognizer`. -/
theorem polyTime_mkLTLRecognizer :
    ComputableInPolyTime
      (fun p : ℕ × (OutputPos × LTLFormula ℕ) ↦
        ({ alphSize := p.1, formula := p.2.2, outputPos := p.2.1 } : LTLRecognizer))
      (encPair encUnary (encPair encOutputPos encLTLFormula)) encLTL :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encLTL_apply]

/-- Output dimension of a `UHATLayer` is bounded by its encoded bit-length. -/
theorem uhatLayer_outDim_le_enc (L : UHATLayer) :
    L.outDim ≤ (encUHATLayer L).length := by
  cases L with
  | attn A =>
    change A.outDim ≤ (encSum encUHALayer (encPair encUnary encUnary) (Sum.inl A)).length
    have hA : (encUHALayer A).length =
        (encPair (encPair encUnary encUnary)
          (encPair (encPair encAffineMap encAffineMap)
            (encPair encAffineMap (encPair encMask encTieBreak)))
          ((A.inDim, A.outDim), ((A.query, A.key), (A.outMap, (A.mask, A.tieBreak))))).length :=
      rfl
    have hsum : (encSum encUHALayer (encPair encUnary encUnary) (Sum.inl A)).length =
        (encUHALayer A).length + 1 := by simp [encSum]
    rw [hsum, hA]
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  | relu d k =>
    change d ≤ (encSum encUHALayer (encPair encUnary encUnary) (Sum.inr (d, k))).length
    have hsum : (encSum encUHALayer (encPair encUnary encUnary) (Sum.inr (d, k))).length =
        (encPair encUnary encUnary (d, k)).length + 1 := by simp [encSum]
    rw [hsum]
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega

/-! ### Polynomial-Time Accessors and Well-Formedness Checks -/

private abbrev Vec := List ℚ
private abbrev Entry := Vec × LTLFormula ℕ
private abbrev Tbl := List Entry
private abbrev encVec : Vec ↪ List Bool := encList encRat
private abbrev encEntry : Entry ↪ List Bool := encPair encVec encLTLFormula
private abbrev encTbl : Tbl ↪ List Bool := encList encEntry

private theorem polyTime_uhatSize : ComputableInPolyTime uhatSize encUHAT encUnary :=
  polyTime_enc_length encUHAT

private theorem polyTime_affine_unpack :
    ComputableInPolyTime (fun f : AffineMap ↦ ((f.inDim, f.outDim), (f.matrix, f.bias)))
      encAffineMap (encPair (encPair encUnary encUnary) (encPair (encList encVec) encVec)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encAffineMap_apply]

/-- Polynomial-time `LTLFormula.and` combinator. -/
theorem pt_ltl_and {α : Type} {enc : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula)
    (hg : ComputableInPolyTime g enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).and (g x)) enc encLTLFormula :=
  pt_comp polyTime_ltl_and (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.or` combinator. -/
theorem pt_ltl_or {α : Type} {enc : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula)
    (hg : ComputableInPolyTime g enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).or (g x)) enc encLTLFormula :=
  pt_comp polyTime_ltl_or (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.since` combinator. -/
theorem pt_ltl_since {α : Type} {enc : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula)
    (hg : ComputableInPolyTime g enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).since (g x)) enc encLTLFormula :=
  pt_comp polyTime_ltl_since (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.untilOp` combinator. -/
theorem pt_ltl_untilOp {α : Type} {enc : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula)
    (hg : ComputableInPolyTime g enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).untilOp (g x)) enc encLTLFormula :=
  pt_comp polyTime_ltl_untilOp (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.neg` combinator. -/
theorem pt_ltl_neg {α : Type} {enc : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).neg) enc encLTLFormula :=
  pt_comp polyTime_ltl_neg hf fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.past` combinator. -/
theorem pt_ltl_past {α : Type} {enc : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).past) enc encLTLFormula :=
  pt_comp polyTime_ltl_past hf fun _ ↦ rfl

/-- Polynomial-time `LTLFormula.future` combinator. -/
theorem pt_ltl_future {α : Type} {enc : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f enc encLTLFormula) :
    ComputableInPolyTime (fun x ↦ (f x).future) enc encLTLFormula :=
  pt_comp polyTime_ltl_future hf fun _ ↦ rfl

private theorem polyTime_affine_inDim :
    ComputableInPolyTime AffineMap.inDim encAffineMap encUnary :=
  polyTime_affine_unpack.fst'.fst'

private theorem polyTime_affine_outDim :
    ComputableInPolyTime AffineMap.outDim encAffineMap encUnary :=
  polyTime_affine_unpack.fst'.snd'

private theorem polyTime_affine_matrix :
    ComputableInPolyTime AffineMap.matrix encAffineMap (encList encVec) :=
  polyTime_affine_unpack.snd'.fst'

private theorem polyTime_affine_bias : ComputableInPolyTime AffineMap.bias encAffineMap encVec :=
  polyTime_affine_unpack.snd'.snd'

private theorem polyTime_affine_isWellFormed :
    ComputableInPolyTime AffineMap.isWellFormed encAffineMap encBool := by
  have h1 := pt_lt (ComputableInPolyTime.const 0) polyTime_affine_inDim
  have h2 := pt_lt (ComputableInPolyTime.const 0) polyTime_affine_outDim
  have h3 := pt_eq (pt_comp (ComputableInPolyTime.length_list encVec)
    polyTime_affine_matrix fun _ ↦ rfl) polyTime_affine_outDim
  have h4 := pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
    polyTime_affine_bias fun _ ↦ rfl) polyTime_affine_outDim
  have hrow : ComputableInPolyTime (fun p : AffineMap × Vec ↦ decide (p.2.length = p.1.inDim))
      (encPair encAffineMap encVec) encBool :=
    pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
        (ComputableInPolyTime.snd encAffineMap encVec) fun _ ↦ rfl)
      (pt_comp polyTime_affine_inDim
        (ComputableInPolyTime.fst encAffineMap encVec) fun _ ↦ rfl)
  have h5 := ComputableInPolyTime.allWithInput
    (test := fun (f : AffineMap) (r : Vec) ↦ decide (r.length = f.inDim))
    polyTime_affine_matrix hrow
  have hall := pt_and (pt_and (pt_and (pt_and h1 h2) h3) h5) h4
  exact hall.of_enc_eq fun _ ↦ rfl

private theorem polyTime_affineRats :
    ComputableInPolyTime affineRats encAffineMap encVec :=
  pt_comp (ComputableInPolyTime.listAppend encRat)
    ((pt_comp (ComputableInPolyTime.flatten encRat) polyTime_affine_matrix fun _ ↦ rfl).prod
      polyTime_affine_bias)
    fun _ ↦ rfl

private theorem polyTime_uha_unpack :
    ComputableInPolyTime
      (fun L : UHALayer ↦
        ((L.inDim, L.outDim), ((L.query, L.key), (L.outMap, (L.mask, L.tieBreak)))))
      encUHALayer
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak)))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encUHALayer_apply]

private theorem polyTime_uha_inDim : ComputableInPolyTime UHALayer.inDim encUHALayer encUnary :=
  polyTime_uha_unpack.fst'.fst'

private theorem polyTime_uha_outDim : ComputableInPolyTime UHALayer.outDim encUHALayer encUnary :=
  polyTime_uha_unpack.fst'.snd'

private theorem polyTime_uha_query : ComputableInPolyTime UHALayer.query encUHALayer encAffineMap :=
  polyTime_uha_unpack.snd'.fst'.fst'

private theorem polyTime_uha_key : ComputableInPolyTime UHALayer.key encUHALayer encAffineMap :=
  polyTime_uha_unpack.snd'.fst'.snd'

private theorem polyTime_uha_outMap :
    ComputableInPolyTime UHALayer.outMap encUHALayer encAffineMap :=
  polyTime_uha_unpack.snd'.snd'.fst'

private theorem polyTime_uha_mask : ComputableInPolyTime UHALayer.mask encUHALayer encMask :=
  polyTime_uha_unpack.snd'.snd'.snd'.fst'

private theorem polyTime_uha_tieBreak :
    ComputableInPolyTime UHALayer.tieBreak encUHALayer encTieBreak :=
  polyTime_uha_unpack.snd'.snd'.snd'.snd'

private theorem polyTime_uha_isWellFormed :
    ComputableInPolyTime UHALayer.isWellFormed encUHALayer encBool := by
  have h1 := pt_lt (ComputableInPolyTime.const 0) polyTime_uha_inDim
  have h2 := pt_lt (ComputableInPolyTime.const 0) polyTime_uha_outDim
  have h3 := pt_comp polyTime_affine_isWellFormed polyTime_uha_query fun _ ↦ rfl
  have h4 := pt_eq (pt_comp polyTime_affine_inDim polyTime_uha_query fun _ ↦ rfl) polyTime_uha_inDim
  have h5 := pt_eq (pt_comp polyTime_affine_outDim polyTime_uha_query fun _ ↦ rfl)
    polyTime_uha_inDim
  have h6 := pt_comp polyTime_affine_isWellFormed polyTime_uha_key fun _ ↦ rfl
  have h7 := pt_eq (pt_comp polyTime_affine_inDim polyTime_uha_key fun _ ↦ rfl) polyTime_uha_inDim
  have h8 := pt_eq (pt_comp polyTime_affine_outDim polyTime_uha_key fun _ ↦ rfl) polyTime_uha_inDim
  have h9 := pt_comp polyTime_affine_isWellFormed polyTime_uha_outMap fun _ ↦ rfl
  have h2in : ComputableInPolyTime (fun L : UHALayer ↦ 2 * L.inDim) encUHALayer encUnary :=
    (pt_comp ComputableInPolyTime.unary_add
      (polyTime_uha_inDim.prod polyTime_uha_inDim) fun _ ↦ rfl).of_enc_eq fun L ↦ by
        congr 1; omega
  have h10 := pt_eq (pt_comp polyTime_affine_inDim polyTime_uha_outMap fun _ ↦ rfl) h2in
  have h11 := pt_eq (pt_comp polyTime_affine_outDim polyTime_uha_outMap fun _ ↦ rfl)
    polyTime_uha_outDim
  have hall := pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and
    h1 h2) h3) h4) h5) h6) h7) h8) h9) h10) h11
  exact hall.of_enc_eq fun _ ↦ rfl

private theorem polyTime_uhatLayer_unpack :
    ComputableInPolyTime
      (fun L : UHATLayer ↦ match L with | .attn A => Sum.inl A | .relu d k => Sum.inr (d, k))
      encUHATLayer (encSum encUHALayer (encPair encUnary encUnary)) :=
  ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> simp

private theorem polyTime_uhatLayer_inDim :
    ComputableInPolyTime UHATLayer.inDim encUHATLayer encUnary :=
  pt_comp (ComputableInPolyTime.sumElim polyTime_uha_inDim (ComputableInPolyTime.fst _ _))
    polyTime_uhatLayer_unpack fun L ↦ by cases L <;> rfl

private theorem polyTime_uhatLayer_outDim :
    ComputableInPolyTime UHATLayer.outDim encUHATLayer encUnary :=
  pt_comp (ComputableInPolyTime.sumElim polyTime_uha_outDim (ComputableInPolyTime.fst _ _))
    polyTime_uhatLayer_unpack fun L ↦ by cases L <;> rfl

private theorem polyTime_uhatLayer_isWellFormed :
    ComputableInPolyTime UHATLayer.isWellFormed encUHATLayer encBool := by
  have hrelu : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (0 < p.1) && decide (p.2 < p.1))
      (encPair encUnary encUnary) encBool :=
    pt_and (pt_lt (ComputableInPolyTime.const 0) (ComputableInPolyTime.fst encUnary encUnary))
      (pt_lt (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.fst encUnary encUnary))
  exact pt_comp (ComputableInPolyTime.sumElim polyTime_uha_isWellFormed hrelu)
    polyTime_uhatLayer_unpack fun L ↦ by cases L <;> rfl

private theorem polyTime_layerOutRats :
    ComputableInPolyTime layerOutRats encUHATLayer encVec :=
  pt_comp
    (ComputableInPolyTime.sumElim
      (pt_comp polyTime_affineRats polyTime_uha_outMap fun _ ↦ rfl)
      (ComputableInPolyTime.const ([] : Vec)))
    polyTime_uhatLayer_unpack fun L ↦ by cases L <;> rfl

private theorem layersOutDim_eq_foldl (d : ℕ) (ls : List UHATLayer) :
    layersOutDim d ls = ls.foldl (fun _ L ↦ L.outDim) d := by
  induction ls generalizing d with
  | nil => rfl
  | cons L ls ih => exact ih L.outDim

private theorem layersAreWellFormed_eq_foldl (d : ℕ) (ls : List UHATLayer) :
    layersAreWellFormed d ls =
      (ls.foldl (fun st L ↦ (st.1 && L.isWellFormed && decide (L.inDim = st.2), L.outDim))
        (true, d)).1 := by
  suffices h : ∀ (b : Bool) (d : ℕ) (ls : List UHATLayer),
      (ls.foldl (fun st L ↦ (st.1 && L.isWellFormed && decide (L.inDim = st.2), L.outDim))
        (b, d)).1 = (b && layersAreWellFormed d ls) by
    simpa using (h true d ls).symm
  intro b d ls
  induction ls generalizing b d with
  | nil => simp
  | cons L ls ih =>
    simp only [List.foldl_cons]
    rw [ih, layersAreWellFormed_cons]
    simp only [Bool.and_assoc]

private theorem polyTime_layersOutDim :
    ComputableInPolyTime (fun p : ℕ × List UHATLayer ↦ layersOutDim p.1 p.2)
      (encPair encUnary (encList encUHATLayer)) encUnary := by
  have hfold : ComputableInPolyTime (fun p : ℕ × List UHATLayer ↦
      p.2.foldl (fun (_ : ℕ) (L : UHATLayer) ↦ L.outDim) p.1)
      (encPair encUnary (encList encUHATLayer)) encUnary := by
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.snd encUnary (encList encUHATLayer))
      (ComputableInPolyTime.fst encUnary (encList encUHATLayer))
      (pt_comp polyTime_uhatLayer_outDim (ComputableInPolyTime.snd encUnary encUHATLayer)
        fun _ ↦ rfl)
      (B := fun p : ℕ × List UHATLayer ↦ (encPair encUnary (encList encUHATLayer) p).length)
      (PolyBounded.of_forall_le 1 1 fun p ↦ by simp)
      fun p i _ ↦ ?_
    have haux : ∀ (ls : List UHATLayer) (d : ℕ),
        ls.foldl (fun (_ : ℕ) L ↦ L.outDim) d ≤ d + (encList encUHATLayer ls).length := by
      intro ls d
      induction ls generalizing d with
      | nil => simp
      | cons L ls ih =>
        simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
        have h1 := ih L.outDim; have h2 := uhatLayer_outDim_le_enc L; omega
    have htake := length_encList_take_le encUHATLayer p.2 i
    have h1 := haux (p.2.take i) p.1
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  exact hfold.of_enc_eq fun p ↦ congrArg encUnary (layersOutDim_eq_foldl p.1 p.2)

private theorem polyTime_layersAreWellFormed :
    ComputableInPolyTime (fun p : ℕ × List UHATLayer ↦ layersAreWellFormed p.1 p.2)
      (encPair encUnary (encList encUHATLayer)) encBool := by
  let step : (Bool × ℕ) → UHATLayer → (Bool × ℕ) :=
    fun st L ↦ (st.1 && L.isWellFormed && decide (L.inDim = st.2), L.outDim)
  have hstep : ComputableInPolyTime (fun q : (Bool × ℕ) × UHATLayer ↦ step q.1 q.2)
      (encPair (encPair encBool encUnary) encUHATLayer) (encPair encBool encUnary) := by
    have hid := ComputableInPolyTime.id'
      (encIn := encPair (encPair encBool encUnary) encUHATLayer)
    have hwf := pt_comp polyTime_uhatLayer_isWellFormed hid.snd' fun _ ↦ rfl
    have hin := pt_comp polyTime_uhatLayer_inDim hid.snd' fun _ ↦ rfl
    have hout := pt_comp polyTime_uhatLayer_outDim hid.snd' fun _ ↦ rfl
    exact (pt_and (pt_and hid.fst'.fst' hwf) (pt_eq hin hid.fst'.snd')).prod hout
  have hfold : ComputableInPolyTime (fun p : ℕ × List UHATLayer ↦ p.2.foldl step (true, p.1))
      (encPair encUnary (encList encUHATLayer)) (encPair encBool encUnary) := by
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.snd encUnary (encList encUHATLayer))
      ((ComputableInPolyTime.const true).prod
        (ComputableInPolyTime.fst encUnary (encList encUHATLayer)))
      hstep
      (B := fun p : ℕ × List UHATLayer ↦ (encPair encUnary (encList encUHATLayer) p).length + 3)
      (PolyBounded.of_forall_le 4 1 fun p ↦ by simp; omega)
      fun p i _ ↦ ?_
    have haux : ∀ (ls : List UHATLayer) (st : Bool × ℕ),
        (ls.foldl step st).2 ≤ st.2 + (encList encUHATLayer ls).length := by
      intro ls st
      induction ls generalizing st with
      | nil => simp
      | cons L ls ih =>
        simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
        have h1 := ih (step st L); have h2 := uhatLayer_outDim_le_enc L
        dsimp only [step] at h1 ⊢; omega
    have htake := length_encList_take_le encUHATLayer p.2 i
    have h1 := haux (p.2.take i) (true, p.1)
    simp only [length_encPair, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate]
    omega
  exact hfold.fst'.of_enc_eq fun p ↦ congrArg encBool (layersAreWellFormed_eq_foldl p.1 p.2)

private theorem polyTime_uhat_unpack :
    ComputableInPolyTime
      (fun T : UHAT ↦ ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos)))))
      encUHAT
      (encPair (encPair encUnary encUnary)
        (encPair (encList encVec)
          (encPair (encList encUHATLayer) (encPair encVec encOutputPos)))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encUHAT_apply]

private theorem polyTime_uhat_alphSize : ComputableInPolyTime UHAT.alphSize encUHAT encUnary :=
  polyTime_uhat_unpack.fst'.fst'

private theorem polyTime_uhat_embDim : ComputableInPolyTime UHAT.embDim encUHAT encUnary :=
  polyTime_uhat_unpack.fst'.snd'

private theorem polyTime_uhat_emb : ComputableInPolyTime UHAT.emb encUHAT (encList encVec) :=
  polyTime_uhat_unpack.snd'.fst'

private theorem polyTime_uhat_layers :
    ComputableInPolyTime UHAT.layers encUHAT (encList encUHATLayer) :=
  polyTime_uhat_unpack.snd'.snd'.fst'

private theorem polyTime_uhat_accept : ComputableInPolyTime UHAT.accept encUHAT encVec :=
  polyTime_uhat_unpack.snd'.snd'.snd'.fst'

private theorem polyTime_uhat_outputPos :
    ComputableInPolyTime UHAT.outputPos encUHAT encOutputPos :=
  polyTime_uhat_unpack.snd'.snd'.snd'.snd'

private theorem polyTime_uhat_isWellFormed :
    ComputableInPolyTime UHAT.isWellFormed encUHAT encBool := by
  have h1 := pt_lt (ComputableInPolyTime.const 0) polyTime_uhat_alphSize
  have h2 := pt_lt (ComputableInPolyTime.const 0) polyTime_uhat_embDim
  have h3 := pt_eq (pt_comp (ComputableInPolyTime.length_list encVec)
    polyTime_uhat_emb fun _ ↦ rfl) polyTime_uhat_alphSize
  have hrow : ComputableInPolyTime (fun p : UHAT × Vec ↦ decide (p.2.length = p.1.embDim))
      (encPair encUHAT encVec) encBool :=
    pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
        (ComputableInPolyTime.snd encUHAT encVec) fun _ ↦ rfl)
      (pt_comp polyTime_uhat_embDim (ComputableInPolyTime.fst encUHAT encVec) fun _ ↦ rfl)
  have h4 := ComputableInPolyTime.allWithInput
    (test := fun (T : UHAT) (v : Vec) ↦ decide (v.length = T.embDim)) polyTime_uhat_emb hrow
  have h5 := pt_comp polyTime_layersAreWellFormed
    (polyTime_uhat_embDim.prod polyTime_uhat_layers) fun _ ↦ rfl
  have hout := pt_comp polyTime_layersOutDim
    (polyTime_uhat_embDim.prod polyTime_uhat_layers) fun _ ↦ rfl
  have h6 := pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
    polyTime_uhat_accept fun _ ↦ rfl) hout
  have hall := pt_and (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5) h6
  exact hall.of_enc_eq fun _ ↦ rfl

/-! ### Polynomial-Time Computation of Padded Grid, Tables, and `uhatToLTLPad` -/

private theorem prodDen_eq_intProd_toNat (qs : List ℚ) :
    (qs.map Rat.den).prod = (qs.map fun q ↦ (q.den : ℤ)).prod.toNat := by
  have h2 : (qs.map fun q ↦ (q.den : ℤ)).prod = ((qs.map Rat.den).prod : ℤ) := by
    induction qs with
    | nil => simp
    | cons q qs ih => simp [ih]
  rw [h2, Int.toNat_natCast]

private theorem polyTime_uhatCommonDen : ComputableInPolyTime uhatCommonDen encUHAT encNat := by
  have hembFlat := pt_comp (ComputableInPolyTime.flatten encRat) polyTime_uhat_emb fun _ ↦ rfl
  have hlayRats := ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : UHAT) (L : UHATLayer) ↦ layerOutRats L) polyTime_uhat_layers
    (pt_comp polyTime_layerOutRats (ComputableInPolyTime.snd encUHAT encUHATLayer) fun _ ↦ rfl)
  have hqs := pt_comp (ComputableInPolyTime.listAppend encRat) (hembFlat.prod hlayRats) fun _ ↦ rfl
  have hdens : ComputableInPolyTime
      (fun qs : List ℚ ↦ qs.map fun q ↦ (q.den : ℤ)) encVec (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (f := fun (_ : List ℚ) (q : ℚ) ↦ (q.den : ℤ))
      ComputableInPolyTime.id'
      (pt_comp ComputableInPolyTime.intBin_natCast
        (pt_comp ComputableInPolyTime.rat_den (ComputableInPolyTime.snd encVec encRat)
          fun _ ↦ rfl) fun _ ↦ rfl)
  have hprod := pt_comp ComputableInPolyTime.intBin_toNat
    (pt_comp ComputableInPolyTime.intBin_prod (pt_comp hdens hqs fun _ ↦ rfl) fun _ ↦ rfl)
    fun _ ↦ rfl
  exact hprod.of_enc_eq fun T ↦ by
    congr 1; rw [uhatCommonDen_eq_prod_den]; exact prodDen_eq_intProd_toNat _

private theorem polyTime_uhatNumBound : ComputableInPolyTime uhatNumBound encUHAT encNat := by
  have hS := polyTime_uhatSize
  have hS2 := pt_comp ComputableInPolyTime.unary_mul (hS.prod hS) fun _ ↦ rfl
  have h2S2 := pt_comp ComputableInPolyTime.unary_mul
    ((ComputableInPolyTime.const 2).prod hS2) fun _ ↦ rfl
  have h3S := pt_comp ComputableInPolyTime.unary_mul
    ((ComputableInPolyTime.const 3).prod hS) fun _ ↦ rfl
  have hexp : ComputableInPolyTime (fun T : UHAT ↦ 2 * (uhatSize T) ^ 2 + 3 * uhatSize T)
      encUHAT encUnary :=
    (pt_comp ComputableInPolyTime.unary_add (h2S2.prod h3S) fun _ ↦ rfl).of_enc_eq fun T ↦ by
      congr 1; ring
  exact pt_comp ComputableInPolyTime.binary_two_pow hexp fun _ ↦ rfl

private theorem polyTime_uhatValueGridCap :
    ComputableInPolyTime (fun p : UHAT × ℕ ↦ uhatValueGridCap p.1 p.2)
      (encPair encUHAT encUnary) encVec := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUHAT encUnary)
  have hD := pt_comp polyTime_uhatCommonDen hid.fst' fun _ ↦ rfl
  have hB := pt_comp polyTime_uhatNumBound hid.fst' fun _ ↦ rfl
  have h2B1 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hB)
    (ComputableInPolyTime.const 1)
  have hrng := pt_comp ComputableInPolyTime.range
    (ComputableInPolyTime.binary_min_unary' hid.snd' h2B1) fun _ ↦ rfl
  have hidq := ComputableInPolyTime.id' (encIn := encPair (encPair encUHAT encUnary) encUnary)
  have hk := pt_comp ComputableInPolyTime.intBin_natCast_unary hidq.snd' fun _ ↦ rfl
  have hBp := pt_comp ComputableInPolyTime.intBin_natCast
    (pt_comp hB hidq.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hDp := pt_comp ComputableInPolyTime.intBin_natCast
    (pt_comp hD hidq.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hcell := ComputableInPolyTime.rat_divInt'
    (pt_comp ComputableInPolyTime.intBin_sub (hk.prod hBp) fun _ ↦ rfl) hDp
  exact ComputableInPolyTime.mapWithInput
    (f := fun (p : UHAT × ℕ) (k : ℕ) ↦
      Rat.divInt ((k : ℤ) - (uhatNumBound p.1 : ℤ)) (uhatCommonDen p.1 : ℤ))
    hrng hcell

private theorem polyTime_vecGridStepCap :
    ComputableInPolyTime (fun p : (Vec × ℕ) × List Vec ↦ vecGridStepCap p.1.1 p.1.2 p.2)
      (encPair (encPair encVec encUnary) (encList encVec)) (encList encVec) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encVec encUnary) (encList encVec))
  have hid2 := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encVec encUnary) (encList encVec)) encRat)
  have hid3 := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encVec encUnary) (encList encVec)) encRat) encVec)
  have hcons := pt_comp (ComputableInPolyTime.cons encRat)
    (hid3.fst'.snd'.prod hid3.snd') fun _ ↦ rfl
  have hinner := ComputableInPolyTime.mapWithInput
    (f := fun (r : ((Vec × ℕ) × List Vec) × ℚ) (v : Vec) ↦ r.2 :: v) hid2.fst'.snd' hcons
  have hnext := ComputableInPolyTime.flatMapWithInput
    (f := fun (p : (Vec × ℕ) × List Vec) (q : ℚ) ↦ p.2.map fun v ↦ q :: v) hid.fst'.fst' hinner
  have hlen := pt_comp (polyTime_enc_length (encList encVec)) hnext fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' (pt_le hlen hid.fst'.snd') hnext
    (ComputableInPolyTime.const ([] : List Vec))).of_enc_eq fun p ↦ by simp [vecGridStepCap]

private theorem polyTime_vecGridCap :
    ComputableInPolyTime (fun p : (Vec × ℕ) × ℕ ↦ vecGridCap p.1.1 p.1.2 p.2)
      (encPair (encPair encVec encUnary) encUnary) (encList encVec) := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encVec encUnary) encUnary)
  refine ComputableInPolyTime.iterateWith
    (par := fun p : (Vec × ℕ) × ℕ ↦ (p.1.1, p.2))
    (count := fun p : (Vec × ℕ) × ℕ ↦ p.1.2)
    (init := fun _ ↦ ([[]] : List Vec))
    (step := fun q acc ↦ vecGridStepCap q.1 q.2 acc)
    (hid.fst'.fst'.prod hid.snd') hid.fst'.snd' (ComputableInPolyTime.const ([[]] : List Vec))
    polyTime_vecGridStepCap
    (bound := fun p : (Vec × ℕ) × ℕ ↦ p.2 + 1)
    (PolyBounded.of_forall_le 2 1 fun p ↦ by
      simp only [pow_one, length_encPair, encUnary_apply, List.length_replicate]; omega)
    fun p i _ ↦ ?_
  cases i with
  | zero => simp [encList_cons]
  | succ i =>
    rw [Function.iterate_succ_apply']; dsimp only [vecGridStepCap]
    split_ifs with h
    · exact Nat.le_succ_of_le h
    · simp [encList_nil]

private theorem polyTime_disjScore (cmp : ℚ → ℚ → Bool)
    (hcmp : ComputableInPolyTime (fun p : ℚ × ℚ ↦ cmp p.1 p.2) (encPair encRat encRat) encBool) :
    ComputableInPolyTime
      (fun q : ((Tbl × UHALayer) × Vec) × Vec ↦
        LTLFormula.bigOr ((q.1.1.1.filter fun p ↦
          cmp (q.1.1.2.score q.1.2 p.1) (q.1.1.2.score q.1.2 q.2)).map Prod.snd))
      (encPair (encPair (encPair encTbl encUHALayer) encVec) encVec) encLTLFormula := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encTbl encUHALayer) encVec) encVec)
  have hidr := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encTbl encUHALayer) encVec) encVec) encEntry)
  have hs1 := pt_comp polyTime_uhaLayer_score
    (hidr.fst'.fst'.fst'.snd'.prod (hidr.fst'.fst'.snd'.prod hidr.snd'.fst')) fun _ ↦ rfl
  have hs2 := pt_comp polyTime_uhaLayer_score
    (hidr.fst'.fst'.fst'.snd'.prod (hidr.fst'.fst'.snd'.prod hidr.fst'.snd')) fun _ ↦ rfl
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (q : ((Tbl × UHALayer) × Vec) × Vec) (p : Entry) ↦
      cmp (q.1.1.2.score q.1.2 p.1) (q.1.1.2.score q.1.2 q.2))
    hid.fst'.fst'.fst' (pt_comp hcmp (hs1.prod hs2) fun _ ↦ rfl)
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (_ : ((Tbl × UHALayer) × Vec) × Vec) (p : Entry) ↦ p.2) hfilt hidr.snd'.snd'
  exact pt_comp polyTime_ltl_bigOr hmap fun _ ↦ rfl

private theorem polyTime_disjScoreLt :
    ComputableInPolyTime
      (fun q : ((Tbl × UHALayer) × Vec) × Vec ↦ disjScoreLt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encTbl encUHALayer) encVec) encVec) encLTLFormula :=
  polyTime_disjScore (fun x y ↦ decide (x < y))
    (ComputableInPolyTime.rat_lt' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))

private theorem polyTime_disjScoreGt :
    ComputableInPolyTime
      (fun q : ((Tbl × UHALayer) × Vec) × Vec ↦ disjScoreGt q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encTbl encUHALayer) encVec) encVec) encLTLFormula :=
  polyTime_disjScore (fun x y ↦ decide (y < x))
    (ComputableInPolyTime.rat_lt' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))

private theorem polyTime_disjScoreGe :
    ComputableInPolyTime
      (fun q : ((Tbl × UHALayer) × Vec) × Vec ↦ disjScoreGe q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encTbl encUHALayer) encVec) encVec) encLTLFormula :=
  polyTime_disjScore (fun x y ↦ decide (y ≤ x))
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _))

private def attnPairBody (mode : ℕ) (prev : Tbl) (A : UHALayer) (p q : Entry) : LTLFormula ℕ :=
  match mode with
  | 0 => p.2.and ((disjScoreLt prev A p.1 q.1).since
      (q.2.and (disjScoreGt prev A p.1 q.1).past.neg))
  | 1 => p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
      (disjScoreGt prev A p.1 q.1).past.neg)
  | 2 => p.2.and ((disjScoreLt prev A p.1 q.1).untilOp
      (q.2.and (disjScoreGt prev A p.1 q.1).future.neg))
  | 3 => p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
      (disjScoreGt prev A p.1 q.1).future.neg)
  | 4 => p.2.and (((disjScoreGe prev A p.1 q.1).future.neg).and
      ((disjScoreLt prev A p.1 q.1).since
        (q.2.and (disjScoreGt prev A p.1 q.1).past.neg)))
  | 5 => p.2.and (((disjScoreGt prev A p.1 q.1).past.neg).and
      (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
        (disjScoreGt prev A p.1 q.1).future.neg))
  | 6 => p.2.and (((disjScoreGt prev A p.1 q.1).future.neg).and
      (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
        (disjScoreGt prev A p.1 q.1).past.neg))
  | _ => p.2.and (((disjScoreGe prev A p.1 q.1).past.neg).and
      ((disjScoreLt prev A p.1 q.1).untilOp
        (q.2.and (disjScoreGt prev A p.1 q.1).future.neg)))

private def attnPairPred (mode : ℕ) (A : UHALayer) (v : Vec) (p q : Entry) : Bool :=
  match mode with
  | 0 => decide (A.outMap.eval (p.1 ++ q.1) = v)
  | 1 => decide (A.outMap.eval (p.1 ++ q.1) = v) && decide (A.score p.1 p.1 < A.score p.1 q.1)
  | _ => decide (A.outMap.eval (p.1 ++ q.1) = v) && decide (A.score p.1 p.1 ≤ A.score p.1 q.1)

private theorem polyTime_attnPairBody (mode : ℕ) :
    ComputableInPolyTime
      (fun r : (((Tbl × UHALayer) × Vec) × Entry) × Entry ↦
        attnPairBody mode r.1.1.1.1 r.1.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry) encEntry)
      encLTLFormula := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry) encEntry)
  have harg := (hid.fst'.fst'.fst'.prod hid.fst'.snd'.fst').prod hid.snd'.fst'
  have hlt := pt_comp polyTime_disjScoreLt harg fun _ ↦ rfl
  have hgt := pt_comp polyTime_disjScoreGt harg fun _ ↦ rfl
  have hge := pt_comp polyTime_disjScoreGe harg fun _ ↦ rfl
  have hgtP := pt_comp polyTime_ltl_neg (pt_comp polyTime_ltl_past hgt fun _ ↦ rfl) fun _ ↦ rfl
  have hgtF := pt_comp polyTime_ltl_neg (pt_comp polyTime_ltl_future hgt fun _ ↦ rfl) fun _ ↦ rfl
  have hgeP := pt_comp polyTime_ltl_neg (pt_comp polyTime_ltl_past hge fun _ ↦ rfl) fun _ ↦ rfl
  have hgeF := pt_comp polyTime_ltl_neg (pt_comp polyTime_ltl_future hge fun _ ↦ rfl) fun _ ↦ rfl
  have hp2 := hid.fst'.snd'.snd'
  have hq2 := hid.snd'.snd'
  match mode with
  | 0 => exact pt_ltl_and hp2 (pt_ltl_since hlt (pt_ltl_and hq2 hgtP))
  | 1 =>
    exact pt_ltl_and hp2
      (pt_ltl_and (pt_comp polyTime_ltl_past (pt_ltl_and hq2 hgeP) fun _ ↦ rfl) hgtP)
  | 2 => exact pt_ltl_and hp2 (pt_ltl_untilOp hlt (pt_ltl_and hq2 hgtF))
  | 3 =>
    exact pt_ltl_and hp2
      (pt_ltl_and (pt_comp polyTime_ltl_future (pt_ltl_and hq2 hgeF) fun _ ↦ rfl) hgtF)
  | 4 => exact pt_ltl_and hp2 (pt_ltl_and hgeF (pt_ltl_since hlt (pt_ltl_and hq2 hgtP)))
  | 5 => exact pt_ltl_and hp2 (pt_ltl_and hgtP (pt_ltl_and
      (pt_comp polyTime_ltl_future (pt_ltl_and hq2 hgeF) fun _ ↦ rfl) hgtF))
  | 6 => exact pt_ltl_and hp2 (pt_ltl_and hgtF (pt_ltl_and
      (pt_comp polyTime_ltl_past (pt_ltl_and hq2 hgeP) fun _ ↦ rfl) hgtP))
  | _ + 7 => exact pt_ltl_and hp2 (pt_ltl_and hgeP (pt_ltl_untilOp hlt (pt_ltl_and hq2 hgtF)))

private theorem polyTime_uhatAttnPairBigOr (cmpMode termMode : ℕ) :
    ComputableInPolyTime
      (fun x : (Tbl × UHALayer) × Vec ↦
        LTLFormula.bigOr (x.1.1.flatMap fun p ↦
          (x.1.1.filter fun q ↦ attnPairPred cmpMode x.1.2 x.2 p q).map fun q ↦
            attnPairBody termMode x.1.1 x.1.2 p q))
      (encPair (encPair encTbl encUHALayer) encVec) encLTLFormula := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encTbl encUHALayer) encVec)
  have hids := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry)
  have hidr := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry) encEntry)
  have hA := hidr.fst'.fst'.fst'.snd'
  have hv := hidr.fst'.fst'.snd'
  have hp1 := hidr.fst'.snd'.fst'
  have hq1 := hidr.snd'.fst'
  have hout := pt_comp polyTime_affineMap_eval
    ((pt_comp polyTime_uha_outMap hA fun _ ↦ rfl).prod
      (pt_comp (ComputableInPolyTime.listAppend encRat) (hp1.prod hq1) fun _ ↦ rfl)) fun _ ↦ rfl
  have heq := pt_eq hout hv
  have hspp := pt_comp polyTime_uhaLayer_score (hA.prod (hp1.prod hp1)) fun _ ↦ rfl
  have hspq := pt_comp polyTime_uhaLayer_score (hA.prod (hp1.prod hq1)) fun _ ↦ rfl
  have hpred : ComputableInPolyTime
      (fun r : (((Tbl × UHALayer) × Vec) × Entry) × Entry ↦
        attnPairPred cmpMode r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry) encEntry)
      encBool := by
    match cmpMode with
    | 0 => exact heq
    | 1 => exact pt_and heq (ComputableInPolyTime.rat_lt' hspp hspq)
    | _ + 2 => exact pt_and heq (ComputableInPolyTime.rat_le' hspp hspq)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (s : ((Tbl × UHALayer) × Vec) × Entry) (q : Entry) ↦
      attnPairPred cmpMode s.1.1.2 s.1.2 s.2 q)
    hids.fst'.fst'.fst' hpred
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (s : ((Tbl × UHALayer) × Vec) × Entry) (q : Entry) ↦
      attnPairBody termMode s.1.1.1 s.1.1.2 s.2 q)
    hfilt (polyTime_attnPairBody termMode)
  have hflat := ComputableInPolyTime.flatMapWithInput
    (f := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
      (x.1.1.filter fun q ↦ attnPairPred cmpMode x.1.2 x.2 p q).map fun q ↦
        attnPairBody termMode x.1.1 x.1.2 p q)
    hid.fst'.fst' hmap
  exact pt_comp polyTime_ltl_bigOr hflat fun _ ↦ rfl

private theorem polyTime_uhatAttnSinglePart (mode : ℕ) :
    ComputableInPolyTime
      (fun x : (Tbl × UHALayer) × Vec ↦
        match mode with
        | 0 => LTLFormula.top.past.neg.and
            (LTLFormula.bigOr ((x.1.1.filter fun p ↦
              decide (x.1.2.outMap.eval (p.1 ++ List.replicate x.1.2.inDim 0) = x.2)).map Prod.snd))
        | 1 => LTLFormula.top.future.neg.and
            (LTLFormula.bigOr ((x.1.1.filter fun p ↦
              decide (x.1.2.outMap.eval (p.1 ++ List.replicate x.1.2.inDim 0) = x.2)).map Prod.snd))
        | 2 => LTLFormula.bigOr
            ((x.1.1.filter fun p ↦ decide (x.1.2.outMap.eval (p.1 ++ p.1) = x.2)).map fun p ↦
              p.2.and (((disjScoreGt x.1.1 x.1.2 p.1 p.1).past.neg).and
                (disjScoreGe x.1.1 x.1.2 p.1 p.1).future.neg))
        | _ => LTLFormula.bigOr
            ((x.1.1.filter fun p ↦ decide (x.1.2.outMap.eval (p.1 ++ p.1) = x.2)).map fun p ↦
              p.2.and (((disjScoreGe x.1.1 x.1.2 p.1 p.1).past.neg).and
                (disjScoreGt x.1.1 x.1.2 p.1 p.1).future.neg)))
      (encPair (encPair encTbl encUHALayer) encVec) encLTLFormula := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encTbl encUHALayer) encVec)
  have hidr := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encTbl encUHALayer) encVec) encEntry)
  have hPA := hidr.fst'.fst'
  have hA := hPA.snd'
  have hv := hidr.fst'.snd'
  have hp1 := hidr.snd'.fst'
  have hp2 := hidr.snd'.snd'
  match mode with
  | 0 =>
    have hzero := ComputableInPolyTime.replicate (encA := encRat)
      (pt_comp polyTime_uha_inDim hA fun _ ↦ rfl) (ComputableInPolyTime.const (0 : ℚ))
    have hout := pt_comp polyTime_affineMap_eval
      ((pt_comp polyTime_uha_outMap hA fun _ ↦ rfl).prod
        (pt_comp (ComputableInPolyTime.listAppend encRat) (hp1.prod hzero) fun _ ↦ rfl)) fun _ ↦ rfl
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
        decide (x.1.2.outMap.eval (p.1 ++ List.replicate x.1.2.inDim 0) = x.2))
      hid.fst'.fst' (pt_eq hout hv)
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (_ : (Tbl × UHALayer) × Vec) (p : Entry) ↦ p.2) hfilt hp2
    exact pt_comp polyTime_ltl_and
      ((ComputableInPolyTime.const LTLFormula.top.past.neg).prod
        (pt_comp polyTime_ltl_bigOr hmap fun _ ↦ rfl)) fun _ ↦ rfl
  | 1 =>
    have hzero := ComputableInPolyTime.replicate (encA := encRat)
      (pt_comp polyTime_uha_inDim hA fun _ ↦ rfl) (ComputableInPolyTime.const (0 : ℚ))
    have hout := pt_comp polyTime_affineMap_eval
      ((pt_comp polyTime_uha_outMap hA fun _ ↦ rfl).prod
        (pt_comp (ComputableInPolyTime.listAppend encRat) (hp1.prod hzero) fun _ ↦ rfl)) fun _ ↦ rfl
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
        decide (x.1.2.outMap.eval (p.1 ++ List.replicate x.1.2.inDim 0) = x.2))
      hid.fst'.fst' (pt_eq hout hv)
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (_ : (Tbl × UHALayer) × Vec) (p : Entry) ↦ p.2) hfilt hp2
    exact pt_comp polyTime_ltl_and
      ((ComputableInPolyTime.const LTLFormula.top.future.neg).prod
        (pt_comp polyTime_ltl_bigOr hmap fun _ ↦ rfl)) fun _ ↦ rfl
  | 2 =>
    have hout := pt_comp polyTime_affineMap_eval
      ((pt_comp polyTime_uha_outMap hA fun _ ↦ rfl).prod
        (pt_comp (ComputableInPolyTime.listAppend encRat) (hp1.prod hp1) fun _ ↦ rfl)) fun _ ↦ rfl
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
        decide (x.1.2.outMap.eval (p.1 ++ p.1) = x.2))
      hid.fst'.fst' (pt_eq hout hv)
    have harg := (hPA.prod hp1).prod hp1
    have hgtP := pt_comp polyTime_ltl_neg
      (pt_comp polyTime_ltl_past (pt_comp polyTime_disjScoreGt harg fun _ ↦ rfl) fun _ ↦ rfl)
      fun _ ↦ rfl
    have hgeF := pt_comp polyTime_ltl_neg
      (pt_comp polyTime_ltl_future (pt_comp polyTime_disjScoreGe harg fun _ ↦ rfl) fun _ ↦ rfl)
      fun _ ↦ rfl
    have hbody := pt_comp polyTime_ltl_and
      (hp2.prod (pt_comp polyTime_ltl_and (hgtP.prod hgeF) fun _ ↦ rfl)) fun _ ↦ rfl
    exact pt_comp polyTime_ltl_bigOr
      (ComputableInPolyTime.mapWithInput
        (f := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
          p.2.and (((disjScoreGt x.1.1 x.1.2 p.1 p.1).past.neg).and
            (disjScoreGe x.1.1 x.1.2 p.1 p.1).future.neg))
        hfilt hbody) fun _ ↦ rfl
  | _ + 3 =>
    have hout := pt_comp polyTime_affineMap_eval
      ((pt_comp polyTime_uha_outMap hA fun _ ↦ rfl).prod
        (pt_comp (ComputableInPolyTime.listAppend encRat) (hp1.prod hp1) fun _ ↦ rfl)) fun _ ↦ rfl
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
        decide (x.1.2.outMap.eval (p.1 ++ p.1) = x.2))
      hid.fst'.fst' (pt_eq hout hv)
    have harg := (hPA.prod hp1).prod hp1
    have hgeP := pt_comp polyTime_ltl_neg
      (pt_comp polyTime_ltl_past (pt_comp polyTime_disjScoreGe harg fun _ ↦ rfl) fun _ ↦ rfl)
      fun _ ↦ rfl
    have hgtF := pt_comp polyTime_ltl_neg
      (pt_comp polyTime_ltl_future (pt_comp polyTime_disjScoreGt harg fun _ ↦ rfl) fun _ ↦ rfl)
      fun _ ↦ rfl
    have hbody := pt_comp polyTime_ltl_and
      (hp2.prod (pt_comp polyTime_ltl_and (hgeP.prod hgtF) fun _ ↦ rfl)) fun _ ↦ rfl
    exact pt_comp polyTime_ltl_bigOr
      (ComputableInPolyTime.mapWithInput
        (f := fun (x : (Tbl × UHALayer) × Vec) (p : Entry) ↦
          p.2.and (((disjScoreGe x.1.1 x.1.2 p.1 p.1).past.neg).and
            (disjScoreGt x.1.1 x.1.2 p.1 p.1).future.neg))
        hfilt hbody) fun _ ↦ rfl

private theorem polyTime_uhatAttnFormula :
    ComputableInPolyTime (fun x : (Tbl × UHALayer) × Vec ↦ uhatAttnFormula x.1.1 x.1.2 x.2)
      (encPair (encPair encTbl encUHALayer) encVec) encLTLFormula := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encTbl encUHALayer) encVec)
  have hm := pt_comp polyTime_uha_mask hid.fst'.snd' fun _ ↦ rfl
  have ht := pt_comp polyTime_uha_tieBreak hid.fst'.snd' fun _ ↦ rfl
  have hSF := ComputableInPolyTime.ite'
    (pt_eq ht (ComputableInPolyTime.const TieBreak.rightmost))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 0) (polyTime_uhatAttnPairBigOr 0 0))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 0) (polyTime_uhatAttnPairBigOr 0 1))
  have hSP := ComputableInPolyTime.ite'
    (pt_eq ht (ComputableInPolyTime.const TieBreak.leftmost))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 1) (polyTime_uhatAttnPairBigOr 0 2))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 1) (polyTime_uhatAttnPairBigOr 0 3))
  have hN := ComputableInPolyTime.ite'
    (pt_eq ht (ComputableInPolyTime.const TieBreak.rightmost))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 2)
      (pt_ltl_or (polyTime_uhatAttnPairBigOr 1 4) (polyTime_uhatAttnPairBigOr 2 5)))
    (pt_ltl_or (polyTime_uhatAttnSinglePart 3)
      (pt_ltl_or (polyTime_uhatAttnPairBigOr 2 6) (polyTime_uhatAttnPairBigOr 1 7)))
  have hall := ComputableInPolyTime.ite'
    (pt_eq hm (ComputableInPolyTime.const Mask.strictFuture)) hSF
    (ComputableInPolyTime.ite' (pt_eq hm (ComputableInPolyTime.const Mask.strictPast)) hSP hN)
  exact hall.of_enc_eq fun x ↦ by
    congr 1; cases hmx : x.1.2.mask <;> cases htx : x.1.2.tieBreak
    · rw [uhatAttnFormula_none_leftmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]
    · rw [uhatAttnFormula_none_rightmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]
    · rw [uhatAttnFormula_strictFuture_leftmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]
    · rw [uhatAttnFormula_strictFuture_rightmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]
    · rw [uhatAttnFormula_strictPast_leftmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]
    · rw [uhatAttnFormula_strictPast_rightmost _ _ _ hmx htx]
      simp [attnPairPred, attnPairBody]

private theorem polyTime_uhatInitTableCap :
    ComputableInPolyTime (fun p : (UHAT × Vec) × ℕ ↦ uhatInitTableCap p.1.1 p.1.2 p.2)
      (encPair (encPair encUHAT encVec) encUnary) encTbl := by
  have hid := ComputableInPolyTime.id' (encIn := encPair (encPair encUHAT encVec) encUnary)
  have hvg := pt_comp polyTime_vecGridCap
    ((hid.fst'.snd'.prod (pt_comp polyTime_uhat_embDim hid.fst'.fst' fun _ ↦ rfl)).prod hid.snd')
    fun _ ↦ rfl
  have hidq := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encUHAT encVec) encUnary) encVec)
  have hidr := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair (encPair encUHAT encVec) encUnary) encVec) encUnary)
  have hrng := pt_comp ComputableInPolyTime.range
    (pt_comp polyTime_uhat_alphSize hidq.fst'.fst'.fst' fun _ ↦ rfl) fun _ ↦ rfl
  have hTr := hidr.fst'.fst'.fst'.fst'
  have hopt := ComputableInPolyTime.getElem? (encA := encVec)
    (pt_comp polyTime_uhat_emb hTr fun _ ↦ rfl) hidr.snd'
  have hfb := ComputableInPolyTime.replicate (encA := encRat)
    (pt_comp polyTime_uhat_embDim hTr fun _ ↦ rfl) (ComputableInPolyTime.const (0 : ℚ))
  have hget : ComputableInPolyTime
      (fun r : (((UHAT × Vec) × ℕ) × Vec) × ℕ ↦
        r.1.1.1.1.emb.getD r.2 (List.replicate r.1.1.1.1.embDim 0))
      (encPair (encPair (encPair (encPair encUHAT encVec) encUnary) encVec) encUnary) encVec :=
    (ComputableInPolyTime.optionGetDWithInput hopt hfb).of_enc_eq fun _ ↦ rfl
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (q : ((UHAT × Vec) × ℕ) × Vec) (a : ℕ) ↦
      decide (q.1.1.1.emb.getD a (List.replicate q.1.1.1.embDim 0) = q.2))
    hrng (pt_eq hget hidr.fst'.snd')
  have hatom := pt_comp polyTime_ltl_atom
    (pt_comp ComputableInPolyTime.unary_to_binary hidr.snd' fun _ ↦ rfl) fun _ ↦ rfl
  have hform := pt_comp polyTime_ltl_bigOr
    (ComputableInPolyTime.mapWithInput
      (f := fun (_ : ((UHAT × Vec) × ℕ) × Vec) (a : ℕ) ↦ LTLFormula.atom a) hfilt hatom)
    fun _ ↦ rfl
  have hnext := ComputableInPolyTime.mapWithInput
    (f := fun (p : (UHAT × Vec) × ℕ) (v : Vec) ↦
      (v, LTLFormula.bigOr (((List.range p.1.1.alphSize).filter fun a ↦
        decide (p.1.1.emb.getD a (List.replicate p.1.1.embDim 0) = v)).map LTLFormula.atom)))
    hvg (hidq.snd'.prod hform)
  have hlen := pt_comp (polyTime_enc_length encTbl) hnext fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' (pt_le hlen hid.snd') hnext
    (ComputableInPolyTime.const ([] : Tbl))).of_enc_eq fun p ↦ by simp [uhatInitTableCap]

private theorem polyTime_uhatLayerStepCap :
    ComputableInPolyTime
      (fun q : ((Vec × ℕ) × Tbl) × UHATLayer ↦ uhatLayerStepCap q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer) encTbl := by
  have hid := ComputableInPolyTime.id'
    (encIn := encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
  have hLsum := pt_comp polyTime_uhatLayer_unpack hid.snd' fun _ ↦ rfl
  have hAttn : ComputableInPolyTime
      (fun s : (((Vec × ℕ) × Tbl) × UHATLayer) × UHALayer ↦
        (vecGridCap s.1.1.1.1 s.2.outDim s.1.1.1.2).map fun v ↦ (v, uhatAttnFormula s.1.1.2 s.2 v))
      (encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer) encUHALayer)
      encTbl := by
    have hs := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
        encUHALayer)
    have ht := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
        encUHALayer) encVec)
    have hd := pt_comp polyTime_uha_outDim hs.snd' fun _ ↦ rfl
    have hvg := pt_comp polyTime_vecGridCap ((hs.fst'.fst'.fst'.fst'.prod hd).prod
      hs.fst'.fst'.fst'.snd') fun _ ↦ rfl
    have hbody := ht.snd'.prod (pt_comp polyTime_uhatAttnFormula
      ((ht.fst'.fst'.fst'.snd'.prod ht.fst'.snd').prod ht.snd') fun _ ↦ rfl)
    exact ComputableInPolyTime.mapWithInput
      (f := fun (s : (((Vec × ℕ) × Tbl) × UHATLayer) × UHALayer) (v : Vec) ↦
        (v, uhatAttnFormula s.1.1.2 s.2 v)) hvg hbody
  have hRelu : ComputableInPolyTime
      (fun s : (((Vec × ℕ) × Tbl) × UHATLayer) × (ℕ × ℕ) ↦
        (vecGridCap s.1.1.1.1 s.2.1 s.1.1.1.2).map fun v ↦
          (v, LTLFormula.bigOr ((s.1.1.2.filter fun p ↦
            decide (applyReLUAt s.2.2 p.1 = v)).map Prod.snd)))
      (encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
        (encPair encUnary encUnary)) encTbl := by
    have hs := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
        (encPair encUnary encUnary))
    have ht := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair (encPair encVec encUnary) encTbl) encUHATLayer)
        (encPair encUnary encUnary)) encVec)
    have hu := ComputableInPolyTime.id'
      (encIn := encPair (encPair (encPair (encPair (encPair (encPair encVec encUnary) encTbl)
        encUHATLayer) (encPair encUnary encUnary)) encVec) encEntry)
    have hvg := pt_comp polyTime_vecGridCap
      ((hs.fst'.fst'.fst'.fst'.prod hs.snd'.fst').prod hs.fst'.fst'.fst'.snd') fun _ ↦ rfl
    have hpred := pt_eq (pt_comp polyTime_applyReLUAt
      (hu.fst'.fst'.snd'.snd'.prod hu.snd'.fst') fun _ ↦ rfl) hu.fst'.snd'
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (t : ((((Vec × ℕ) × Tbl) × UHATLayer) × (ℕ × ℕ)) × Vec) (p : Entry) ↦
        decide (applyReLUAt t.1.2.2 p.1 = t.2))
      ht.fst'.fst'.fst'.snd' hpred
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (_ : ((((Vec × ℕ) × Tbl) × UHATLayer) × (ℕ × ℕ)) × Vec) (p : Entry) ↦ p.2)
      hfilt hu.snd'.snd'
    have hbody := ht.snd'.prod (pt_comp polyTime_ltl_bigOr hmap fun _ ↦ rfl)
    exact ComputableInPolyTime.mapWithInput
      (f := fun (s : (((Vec × ℕ) × Tbl) × UHATLayer) × (ℕ × ℕ)) (v : Vec) ↦
        (v, LTLFormula.bigOr ((s.1.1.2.filter fun p ↦
          decide (applyReLUAt s.2.2 p.1 = v)).map Prod.snd))) hvg hbody
  have hnext := ComputableInPolyTime.sumElimWithInput
    (left := fun (q : ((Vec × ℕ) × Tbl) × UHATLayer) (A : UHALayer) ↦
      (vecGridCap q.1.1.1 A.outDim q.1.1.2).map fun v ↦ (v, uhatAttnFormula q.1.2 A v))
    (right := fun (q : ((Vec × ℕ) × Tbl) × UHATLayer) (dk : ℕ × ℕ) ↦
      (vecGridCap q.1.1.1 dk.1 q.1.1.2).map fun v ↦
        (v, LTLFormula.bigOr ((q.1.2.filter fun p ↦
          decide (applyReLUAt dk.2 p.1 = v)).map Prod.snd)))
    hLsum hAttn hRelu
  have hlen := pt_comp (polyTime_enc_length encTbl) hnext fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' (pt_le hlen hid.fst'.fst'.snd') hnext
    (ComputableInPolyTime.const ([] : Tbl))).of_enc_eq fun q ↦ by
      congr 1; cases q.2 <;> exact ite_eq_ite_decide _ _ _

private theorem polyTime_uhatFinalFormula :
    ComputableInPolyTime (fun p : UHAT × Tbl ↦ uhatFinalFormula p.1 p.2)
      (encPair encUHAT encTbl) encLTLFormula := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUHAT encTbl)
  have hidq := ComputableInPolyTime.id' (encIn := encPair (encPair encUHAT encTbl) encEntry)
  have hacc := pt_comp polyTime_uhat_accept hidq.fst'.fst' fun _ ↦ rfl
  have hpred := ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const (0 : ℚ))
    (pt_comp polyTime_dotProd (hacc.prod hidq.snd'.fst') fun _ ↦ rfl)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (p : UHAT × Tbl) (q : Entry) ↦ decide (0 < dotProd p.1.accept q.1))
    hid.snd' hpred
  have hmap := ComputableInPolyTime.mapWithInput
    (f := fun (_ : UHAT × Tbl) (q : Entry) ↦ q.2) hfilt hidq.snd'.snd'
  exact pt_comp polyTime_ltl_bigOr hmap fun _ ↦ rfl

/-- The padded UHAT-to-LTL translation `uhatToLTLPad` is computable in polynomial time. -/
theorem polyTime_uhatToLTLPad :
    ComputableInPolyTime uhatToLTLPad (encPair encUHAT encUnary) encLTL := by
  have hid := ComputableInPolyTime.id' (encIn := encPair encUHAT encUnary)
  have hF := polyTime_uhatValueGridCap
  have hinit := pt_comp polyTime_uhatInitTableCap ((hid.fst'.prod hF).prod hid.snd') fun _ ↦ rfl
  have htbl : ComputableInPolyTime
      (fun p : UHAT × ℕ ↦
        p.1.layers.foldl (uhatLayerStepCap (uhatValueGridCap p.1 p.2) p.2)
          (uhatInitTableCap p.1 (uhatValueGridCap p.1 p.2) p.2))
      (encPair encUHAT encUnary) encTbl := by
    refine ComputableInPolyTime.foldlWith
      (par := fun p : UHAT × ℕ ↦ (uhatValueGridCap p.1 p.2, p.2))
      (list := fun p : UHAT × ℕ ↦ p.1.layers)
      (init := fun p : UHAT × ℕ ↦ uhatInitTableCap p.1 (uhatValueGridCap p.1 p.2) p.2)
      (step := fun q prev L ↦ uhatLayerStepCap q.1 q.2 prev L)
      (hF.prod hid.snd') (pt_comp polyTime_uhat_layers hid.fst' fun _ ↦ rfl)
      hinit polyTime_uhatLayerStepCap
      (B := fun p : UHAT × ℕ ↦ p.2)
      (PolyBounded.of_forall_le 1 1 fun p ↦ by
        simp only [pow_one, one_mul, length_encPair, encUnary_apply, List.length_replicate]; omega)
      fun p i _ ↦ ?_
    cases i with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]; dsimp only [uhatInitTableCap]
      split_ifs with h
      · exact h
      · simp [encList_nil]
    | succ i =>
      by_cases hi : i < p.1.layers.length
      · rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [uhatLayerStepCap]
        split_ifs with h
        · exact h
        · simp [encList_nil]
      · rw [List.take_of_length_le (by omega)]
        cases hls : p.1.layers using List.reverseRecOn with
        | nil =>
          simp only [List.foldl_nil]; dsimp only [uhatInitTableCap]
          split_ifs with h
          · exact h
          · simp [encList_nil]
        | append_singleton ls L =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [uhatLayerStepCap]
          split_ifs with h
          · exact h
          · simp [encList_nil]
  have hwf := pt_comp polyTime_uhat_isWellFormed hid.fst' fun _ ↦ rfl
  have halph := pt_comp polyTime_uhat_alphSize hid.fst' fun _ ↦ rfl
  have hpos := pt_comp polyTime_uhat_outputPos hid.fst' fun _ ↦ rfl
  have hform := pt_comp polyTime_uhatFinalFormula (hid.fst'.prod htbl) fun _ ↦ rfl
  have hgood := pt_comp polyTime_mkLTLRecognizer (halph.prod (hpos.prod hform)) fun _ ↦ rfl
  have hbad := pt_comp polyTime_mkLTLRecognizer
    (halph.prod (hpos.prod (ComputableInPolyTime.const (LTLFormula.bot : LTLFormula ℕ))))
    fun _ ↦ rfl
  exact (ComputableInPolyTime.ite' hwf hgood hbad).of_enc_eq fun _ ↦ rfl

/-- The padding exponent `uhatLTLPadExp` is computable in polynomial time into unary. -/
theorem polyTime_uhatLTLPadExp : ComputableInPolyTime uhatLTLPadExp encUHAT encUnary := by
  have hS1 := pt_comp ComputableInPolyTime.unary_add
    (polyTime_uhatSize.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
  have hS2 := pt_comp ComputableInPolyTime.unary_mul (hS1.prod hS1) fun _ ↦ rfl
  have hS4 := pt_comp ComputableInPolyTime.unary_mul (hS2.prod hS2) fun _ ↦ rfl
  exact (pt_comp ComputableInPolyTime.unary_mul
    ((ComputableInPolyTime.const 32).prod hS4) fun _ ↦ rfl).of_enc_eq fun T ↦ by
      congr 1; unfold uhatLTLPadExp; ring

end Papers.arxiv_2510_19315
