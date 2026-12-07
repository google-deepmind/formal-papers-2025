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

public import Papers.arxiv_2510_19315.LTLPolyPrimitives
public import Papers.arxiv_2510_19315.UHATValues
public import Papers.arxiv_2510_19315.UHATReversal
import Mathlib.Tactic.Linarith

/-!
# Translation from Masked UHATs to LTL (Semantics and Fragment Preservation)

This module constructs the explicit finite-grid translation `uhatToLTL : UHAT → LTLRecognizer`
from Appendix A.3 of Pascal Bergsträßer, Ryan Cotterell, and Anthony W. Lin, *Transformers are
Inherently Succinct* (`arXiv:2510.19315v3`), proving:

* Exact language equivalence `language_uhatToLTL` for every well-formed `UHAT` across all six
  `(Mask, TieBreak)` combinations and ReLU layers.
* Fragment preservation: strict-future leftmost UHATs translate into the `P`-only fragment
  (`isPastOnly_uhatToLTL_of_strictFutureLeftmost`) and strict-past rightmost UHATs translate into
  the `F`-only fragment (`isFutureOnly_uhatToLTL_of_strictPastRightmost`).
-/

public section

namespace Papers.arxiv_2510_19315

/-! ### Finite-Grid Vector Enumeration and UHAT-to-LTL Table Construction -/

/-- All length-`d` rational vectors with coordinates in a finite grid `F`. -/
@[expose] def vecGrid (F : List ℚ) : ℕ → List (List ℚ)
  | 0 => [[]]
  | d + 1 => F.flatMap fun q ↦ (vecGrid F d).map fun v ↦ q :: v

theorem length_vecGrid (F : List ℚ) (d : ℕ) : (vecGrid F d).length = F.length ^ d := by
  induction d with
  | zero => simp [vecGrid]
  | succ d ih =>
    simp only [vecGrid, List.length_flatMap, List.length_map, ih,
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.pow_succ']

theorem mem_vecGrid_iff (F : List ℚ) (d : ℕ) (v : List ℚ) :
    v ∈ vecGrid F d ↔ v.length = d ∧ ∀ q ∈ v, q ∈ F := by
  induction d generalizing v with
  | zero =>
    simp only [vecGrid, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ d ih =>
    simp only [vecGrid, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨q, hq, u, hu, rfl⟩
      obtain ⟨hlen, hmem⟩ := (ih u).mp hu
      refine ⟨by simp [hlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hq
      · exact hmem x hx
    · rintro ⟨hlen, hmem⟩
      cases v with
      | nil => simp at hlen
      | cons q u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨q, hmem q List.mem_cons_self, u,
          (ih u).mpr ⟨hlen, fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)⟩, rfl⟩

/-- Disjunction of all layer-`ℓ` formulas whose vector `b` has strictly smaller score than `a`
with respect to query vector `u`. -/
@[expose] def disjScoreLt (prev : List (List ℚ × LTLFormula ℕ)) (A : UHALayer)
    (u a : List ℚ) : LTLFormula ℕ :=
  LTLFormula.bigOr ((prev.filter fun p ↦ decide (A.score u p.1 < A.score u a)).map Prod.snd)

/-- Disjunction of all layer-`ℓ` formulas whose vector `b` has strictly greater score than `a`
with respect to query vector `u`. -/
@[expose] def disjScoreGt (prev : List (List ℚ × LTLFormula ℕ)) (A : UHALayer)
    (u a : List ℚ) : LTLFormula ℕ :=
  LTLFormula.bigOr ((prev.filter fun p ↦ decide (A.score u a < A.score u p.1)).map Prod.snd)

/-- Disjunction of all layer-`ℓ` formulas whose vector `b` has score at least that of `a`
with respect to query vector `u`. -/
@[expose] def disjScoreGe (prev : List (List ℚ × LTLFormula ℕ)) (A : UHALayer)
    (u a : List ℚ) : LTLFormula ℕ :=
  LTLFormula.bigOr ((prev.filter fun p ↦ decide (A.score u a ≤ A.score u p.1)).map Prod.snd)

/-- Attention-layer LTL formula `φ_v^{ℓ+1}` for a single output vector `v`, implementing all six
`(Mask, TieBreak)` cases of Appendix A.3 of `arXiv:2510.19315v3`. -/
@[expose] def uhatAttnFormula (prev : List (List ℚ × LTLFormula ℕ)) (A : UHALayer)
    (v : List ℚ) : LTLFormula ℕ :=
  let zeroVec := List.replicate A.inDim (0 : ℚ)
  match A.mask, A.tieBreak with
  | .strictFuture, .rightmost =>
    let emptyPart := LTLFormula.top.past.neg.and
      (LTLFormula.bigOr ((prev.filter fun p ↦
        decide (A.outMap.eval (p.1 ++ zeroVec) = v)).map Prod.snd))
    let matchPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
        p.2.and ((disjScoreLt prev A p.1 q.1).since
          (q.2.and (disjScoreGt prev A p.1 q.1).past.neg)))
    emptyPart.or matchPart
  | .strictFuture, .leftmost =>
    let emptyPart := LTLFormula.top.past.neg.and
      (LTLFormula.bigOr ((prev.filter fun p ↦
        decide (A.outMap.eval (p.1 ++ zeroVec) = v)).map Prod.snd))
    let matchPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
        p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
          (disjScoreGt prev A p.1 q.1).past.neg))
    emptyPart.or matchPart
  | .strictPast, .leftmost =>
    let emptyPart := LTLFormula.top.future.neg.and
      (LTLFormula.bigOr ((prev.filter fun p ↦
        decide (A.outMap.eval (p.1 ++ zeroVec) = v)).map Prod.snd))
    let matchPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
        p.2.and ((disjScoreLt prev A p.1 q.1).untilOp
          (q.2.and (disjScoreGt prev A p.1 q.1).future.neg)))
    emptyPart.or matchPart
  | .strictPast, .rightmost =>
    let emptyPart := LTLFormula.top.future.neg.and
      (LTLFormula.bigOr ((prev.filter fun p ↦
        decide (A.outMap.eval (p.1 ++ zeroVec) = v)).map Prod.snd))
    let matchPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
        p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
          (disjScoreGt prev A p.1 q.1).future.neg))
    emptyPart.or matchPart
  | .none, .rightmost =>
    let selfPart := LTLFormula.bigOr
      ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ p.1) = v)).map fun p ↦
        p.2.and (((disjScoreGt prev A p.1 p.1).past.neg).and
          (disjScoreGe prev A p.1 p.1).future.neg))
    let leftPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦
        decide (A.outMap.eval (p.1 ++ q.1) = v) &&
          decide (A.score p.1 p.1 < A.score p.1 q.1)).map fun q ↦
        p.2.and (((disjScoreGe prev A p.1 q.1).future.neg).and
          ((disjScoreLt prev A p.1 q.1).since
            (q.2.and (disjScoreGt prev A p.1 q.1).past.neg))))
    let rightPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦
        decide (A.outMap.eval (p.1 ++ q.1) = v) &&
          decide (A.score p.1 p.1 ≤ A.score p.1 q.1)).map fun q ↦
        p.2.and (((disjScoreGt prev A p.1 q.1).past.neg).and
          (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
            (disjScoreGt prev A p.1 q.1).future.neg)))
    selfPart.or (leftPart.or rightPart)
  | .none, .leftmost =>
    let selfPart := LTLFormula.bigOr
      ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ p.1) = v)).map fun p ↦
        p.2.and (((disjScoreGe prev A p.1 p.1).past.neg).and
          (disjScoreGt prev A p.1 p.1).future.neg))
    let leftPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦
        decide (A.outMap.eval (p.1 ++ q.1) = v) &&
          decide (A.score p.1 p.1 ≤ A.score p.1 q.1)).map fun q ↦
        p.2.and (((disjScoreGt prev A p.1 q.1).future.neg).and
          (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
            (disjScoreGt prev A p.1 q.1).past.neg)))
    let rightPart := LTLFormula.bigOr (prev.flatMap fun p ↦
      (prev.filter fun q ↦
        decide (A.outMap.eval (p.1 ++ q.1) = v) &&
          decide (A.score p.1 p.1 < A.score p.1 q.1)).map fun q ↦
        p.2.and (((disjScoreGe prev A p.1 q.1).past.neg).and
          ((disjScoreLt prev A p.1 q.1).untilOp
            (q.2.and (disjScoreGt prev A p.1 q.1).future.neg))))
    selfPart.or (leftPart.or rightPart)

/-- Case expansion of `uhatAttnFormula` for `strictFuture` masking and `rightmost` tie-breaking. -/
theorem uhatAttnFormula_strictFuture_rightmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .strictFuture) (ht : A.tieBreak = .rightmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.top.past.neg.and
        (LTLFormula.bigOr ((prev.filter fun p ↦
          decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map Prod.snd))).or
      (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
          p.2.and ((disjScoreLt prev A p.1 q.1).since
            (q.2.and (disjScoreGt prev A p.1 q.1).past.neg)))) := by
  have hM : A.mask = .strictFuture := hm
  have hT : A.tieBreak = .rightmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Case expansion of `uhatAttnFormula` for `strictFuture` masking and `leftmost` tie-breaking. -/
theorem uhatAttnFormula_strictFuture_leftmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .strictFuture) (ht : A.tieBreak = .leftmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.top.past.neg.and
        (LTLFormula.bigOr ((prev.filter fun p ↦
          decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map Prod.snd))).or
      (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
          p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
            (disjScoreGt prev A p.1 q.1).past.neg))) := by
  have hM : A.mask = .strictFuture := hm
  have hT : A.tieBreak = .leftmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Case expansion of `uhatAttnFormula` for `strictPast` masking and `leftmost` tie-breaking. -/
theorem uhatAttnFormula_strictPast_leftmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .strictPast) (ht : A.tieBreak = .leftmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.top.future.neg.and
        (LTLFormula.bigOr ((prev.filter fun p ↦
          decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map Prod.snd))).or
      (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
          p.2.and ((disjScoreLt prev A p.1 q.1).untilOp
            (q.2.and (disjScoreGt prev A p.1 q.1).future.neg)))) := by
  have hM : A.mask = .strictPast := hm
  have hT : A.tieBreak = .leftmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Case expansion of `uhatAttnFormula` for `strictPast` masking and `rightmost` tie-breaking. -/
theorem uhatAttnFormula_strictPast_rightmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .strictPast) (ht : A.tieBreak = .rightmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.top.future.neg.and
        (LTLFormula.bigOr ((prev.filter fun p ↦
          decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map Prod.snd))).or
      (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦ decide (A.outMap.eval (p.1 ++ q.1) = v)).map fun q ↦
          p.2.and (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
            (disjScoreGt prev A p.1 q.1).future.neg))) := by
  have hM : A.mask = .strictPast := hm
  have hT : A.tieBreak = .rightmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Case expansion of `uhatAttnFormula` for `none` masking and `rightmost` tie-breaking. -/
theorem uhatAttnFormula_none_rightmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .none) (ht : A.tieBreak = .rightmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ p.1) = v)).map fun p ↦
          p.2.and (((disjScoreGt prev A p.1 p.1).past.neg).and
            (disjScoreGe prev A p.1 p.1).future.neg))).or
      ((LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦
          decide (A.outMap.eval (p.1 ++ q.1) = v) &&
            decide (A.score p.1 p.1 < A.score p.1 q.1)).map fun q ↦
          p.2.and (((disjScoreGe prev A p.1 q.1).future.neg).and
            ((disjScoreLt prev A p.1 q.1).since
              (q.2.and (disjScoreGt prev A p.1 q.1).past.neg))))).or
       (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦
          decide (A.outMap.eval (p.1 ++ q.1) = v) &&
            decide (A.score p.1 p.1 ≤ A.score p.1 q.1)).map fun q ↦
          p.2.and (((disjScoreGt prev A p.1 q.1).past.neg).and
            (((q.2.and (disjScoreGe prev A p.1 q.1).future.neg).future).and
              (disjScoreGt prev A p.1 q.1).future.neg))))) := by
  have hM : A.mask = .none := hm
  have hT : A.tieBreak = .rightmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Case expansion of `uhatAttnFormula` for `none` masking and `leftmost` tie-breaking. -/
theorem uhatAttnFormula_none_leftmost (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) (v : List ℚ) (hm : A.mask = .none) (ht : A.tieBreak = .leftmost) :
    uhatAttnFormula prev A v =
      (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ p.1) = v)).map fun p ↦
          p.2.and (((disjScoreGe prev A p.1 p.1).past.neg).and
            (disjScoreGt prev A p.1 p.1).future.neg))).or
      ((LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦
          decide (A.outMap.eval (p.1 ++ q.1) = v) &&
            decide (A.score p.1 p.1 ≤ A.score p.1 q.1)).map fun q ↦
          p.2.and (((disjScoreGt prev A p.1 q.1).future.neg).and
            (((q.2.and (disjScoreGe prev A p.1 q.1).past.neg).past).and
              (disjScoreGt prev A p.1 q.1).past.neg)))).or
       (LTLFormula.bigOr (prev.flatMap fun p ↦
        (prev.filter fun q ↦
          decide (A.outMap.eval (p.1 ++ q.1) = v) &&
            decide (A.score p.1 p.1 < A.score p.1 q.1)).map fun q ↦
          p.2.and (((disjScoreGe prev A p.1 q.1).past.neg).and
            ((disjScoreLt prev A p.1 q.1).untilOp
              (q.2.and (disjScoreGt prev A p.1 q.1).future.neg)))))) := by
  have hM : A.mask = .none := hm
  have hT : A.tieBreak = .leftmost := ht
  simp [uhatAttnFormula, hM, hT]

/-- Single-layer table update mapping `{(u, φ_u^ℓ)}` to `{(v, φ_v^{ℓ+1})}` over grid `F`. -/
@[expose] def uhatLayerStep (F : List ℚ) (prev : List (List ℚ × LTLFormula ℕ))
    (L : UHATLayer) : List (List ℚ × LTLFormula ℕ) :=
  match L with
  | .relu d k =>
    (vecGrid F d).map fun v ↦
      (v, LTLFormula.bigOr ((prev.filter fun p ↦ decide (applyReLUAt k p.1 = v)).map Prod.snd))
  | .attn A =>
    (vecGrid F A.outDim).map fun v ↦ (v, uhatAttnFormula prev A v)

/-- Layer-table step on a ReLU layer. -/
@[simp] theorem uhatLayerStep_relu (F : List ℚ) (prev : List (List ℚ × LTLFormula ℕ)) (d k : ℕ) :
    uhatLayerStep F prev (.relu d k) =
      (vecGrid F d).map fun v ↦
        (v, LTLFormula.bigOr ((prev.filter fun p ↦ decide (applyReLUAt k p.1 = v)).map Prod.snd)) :=
  rfl

/-- Layer-table step on an attention layer. -/
@[simp] theorem uhatLayerStep_attn (F : List ℚ) (prev : List (List ℚ × LTLFormula ℕ))
    (A : UHALayer) :
    uhatLayerStep F prev (.attn A) =
      (vecGrid F A.outDim).map fun v ↦ (v, uhatAttnFormula prev A v) := rfl

/-- Initial layer-0 formula table `{(v, φ_v^0)}` for `v ∈ F^embDim`. -/
@[expose] def uhatInitTable (T : UHAT) (F : List ℚ) : List (List ℚ × LTLFormula ℕ) :=
  (vecGrid F T.embDim).map fun v ↦
    (v, LTLFormula.bigOr (((List.range T.alphSize).filter fun a ↦
      decide (T.emb.getD a (List.replicate T.embDim 0) = v)).map LTLFormula.atom))

/-- Length of the initial layer-0 formula table equals `(vecGrid F T.embDim).length`. -/
theorem length_uhatInitTable (T : UHAT) (F : List ℚ) :
    (uhatInitTable T F).length = (vecGrid F T.embDim).length := by
  cases T; simp [uhatInitTable]

/-- Membership characterization for `uhatInitTable T F`. -/
theorem mem_uhatInitTable_iff (T : UHAT) (F : List ℚ) (p : List ℚ × LTLFormula ℕ) :
    p ∈ uhatInitTable T F ↔
      ∃ v ∈ vecGrid F T.embDim,
        (v, LTLFormula.bigOr (((List.range T.alphSize).filter fun a ↦
          decide (T.emb.getD a (List.replicate T.embDim 0) = v)).map LTLFormula.atom)) = p := by
  cases T; simp [uhatInitTable]

/-- Final LTL formula extracted from the last-layer table via `⟨T.accept, v⟩ > 0`. -/
@[expose] def uhatFinalFormula (T : UHAT) (tbl : List (List ℚ × LTLFormula ℕ)) : LTLFormula ℕ :=
  LTLFormula.bigOr ((tbl.filter fun p ↦ decide (0 < dotProd T.accept p.1)).map Prod.snd)

/-- Explicit translation from a `UHAT` to an equivalent `LTLRecognizer` (Proposition 12,
`prop:UHAT-LTL` of `arXiv:2510.19315v3`). Malformed inputs map to the empty recognizer `⊥`. -/
@[expose] def uhatToLTL (T : UHAT) : LTLRecognizer :=
  if T.isWellFormed then
    let F := uhatValueGrid T
    let tbl := T.layers.foldl (uhatLayerStep F) (uhatInitTable T F)
    { alphSize := T.alphSize
      formula := uhatFinalFormula T tbl
      outputPos := T.outputPos }
  else
    { alphSize := T.alphSize
      formula := .bot
      outputPos := T.outputPos }

/-- Translation of a well-formed UHAT expands to folding `uhatLayerStep` over `uhatValueGrid T`. -/
theorem uhatToLTL_of_isWellFormed {T : UHAT} (h : T.isWellFormed = true) :
    uhatToLTL T =
      { alphSize := T.alphSize
        formula := uhatFinalFormula T
          (T.layers.foldl (uhatLayerStep (uhatValueGrid T)) (uhatInitTable T (uhatValueGrid T)))
        outputPos := T.outputPos } := by
  simp [uhatToLTL, h]

/-- Translation of a malformed UHAT produces the constant `⊥` recognizer. -/
theorem uhatToLTL_of_isWellFormed_false {T : UHAT} (h : T.isWellFormed = false) :
    uhatToLTL T = { alphSize := T.alphSize, formula := .bot, outputPos := T.outputPos } := by
  simp [uhatToLTL, h]

theorem uhatToLTL_alphSize (T : UHAT) : (uhatToLTL T).alphSize = T.alphSize := by
  cases T; unfold uhatToLTL; split_ifs <;> rfl

theorem uhatToLTL_outputPos (T : UHAT) : (uhatToLTL T).outputPos = T.outputPos := by
  cases T; unfold uhatToLTL; split_ifs <;> rfl

/-! ### Semantic Equivalence Proof for All Six `(Mask, TieBreak)` Cases -/

/-- Layer table soundness and completeness invariant on word `w` and layer sequence `vs`. -/
private def TableMatches (T : UHAT) (w : List (Fin T.alphSize)) (vs : List (List ℚ))
    (tbl : List (List ℚ × LTLFormula ℕ)) : Prop :=
  vs.length = w.length ∧
    (∀ p ∈ tbl, ∀ i : Fin w.length,
      p.2.eval (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
        vs.getD i.val [] = p.1) ∧
    (∀ i : Fin w.length, ∃ p ∈ tbl, vs.getD i.val [] = p.1)

private theorem eval_disjScore_pred {T : UHAT} {w : List (Fin T.alphSize)} {vs : List (List ℚ)}
    {prev : List (List ℚ × LTLFormula ℕ)} (hM : TableMatches T w vs prev)
    (P : List ℚ → Prop) [DecidablePred P] (i : Fin w.length) :
    (LTLFormula.bigOr ((prev.filter fun p ↦ decide (P p.1)).map Prod.snd)).eval
        (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
      P (vs.getD i.val []) := by
  rw [LTLFormula.eval_bigOr_eq_true]
  constructor
  · rintro ⟨φ, hφ, hev⟩
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hφ
    obtain ⟨p, ⟨hp, hsc⟩, rfl⟩ := hφ
    rw [(hM.2.1 p hp i).mp hev]; exact hsc
  · intro hsc
    obtain ⟨p, hp, hpeq⟩ := hM.2.2 i
    refine ⟨p.2, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (hpeq ▸ hsc)⟩, rfl⟩,
      (hM.2.1 p hp i).mpr hpeq⟩

private theorem eval_disjScoreLt {T : UHAT} {w : List (Fin T.alphSize)} {vs : List (List ℚ)}
    {prev : List (List ℚ × LTLFormula ℕ)} (hM : TableMatches T w vs prev)
    (A : UHALayer) (u a : List ℚ) (i : Fin w.length) :
    (disjScoreLt prev A u a).eval (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
      A.score u (vs.getD i.val []) < A.score u a :=
  eval_disjScore_pred hM (fun x ↦ A.score u x < A.score u a) i

private theorem eval_disjScoreGt {T : UHAT} {w : List (Fin T.alphSize)} {vs : List (List ℚ)}
    {prev : List (List ℚ × LTLFormula ℕ)} (hM : TableMatches T w vs prev)
    (A : UHALayer) (u a : List ℚ) (i : Fin w.length) :
    (disjScoreGt prev A u a).eval (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
      A.score u a < A.score u (vs.getD i.val []) :=
  eval_disjScore_pred hM (fun x ↦ A.score u a < A.score u x) i

private theorem eval_disjScoreGe {T : UHAT} {w : List (Fin T.alphSize)} {vs : List (List ℚ)}
    {prev : List (List ℚ × LTLFormula ℕ)} (hM : TableMatches T w vs prev)
    (A : UHALayer) (u a : List ℚ) (i : Fin w.length) :
    (disjScoreGe prev A u a).eval (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
      A.score u a ≤ A.score u (vs.getD i.val []) :=
  eval_disjScore_pred hM (fun x ↦ A.score u a ≤ A.score u x) i

private theorem getD_eq_getD_nil {vs : List (List ℚ)} {d : ℕ} {i : ℕ} (hi : i < vs.length) :
    vs.getD i (List.replicate d 0) = vs.getD i [] := by
  rw [getD_eq_getElem _ _ hi, getD_eq_getElem _ _ hi]

private theorem uhatAttnFormula_eval_iff {T : UHAT} {w : List (Fin T.alphSize)}
    {vs : List (List ℚ)} {prev : List (List ℚ × LTLFormula ℕ)}
    (hM : TableMatches T w vs prev) (A : UHALayer) (v : List ℚ) (i : Fin w.length) :
    (uhatAttnFormula prev A v).eval (w.map Fin.val) (i.cast (List.length_map _).symm) = true ↔
      (A.eval vs).getD i.val [] = v := by
  have hiVs : i.val < vs.length := by rw [hM.1]; exact i.isLt
  have hEvEq : (A.eval vs).getD i.val [] =
      A.outMap.eval (vs.getD i.val [] ++ A.attnVec vs i.val) := by
    rw [UHALayer.eval_getD A vs hiVs, getD_eq_getD_nil hiVs]
  rw [hEvEq]
  let idx (k : Fin w.length) : Fin (w.map Fin.val).length := k.cast (List.length_map _).symm
  have hScoreEq : ∀ j (hj : j < vs.length),
      A.score (vs.getD i.val (List.replicate A.inDim 0))
        (vs.getD j (List.replicate A.inDim 0)) =
      A.score (vs.getD i.val []) (vs.getD j []) := fun j hj ↦ by
    rw [getD_eq_getD_nil hiVs, getD_eq_getD_nil hj]
  have hPastNeg : ∀ (ψ : LTLFormula ℕ) (k : Fin w.length),
      ψ.past.neg.eval (w.map Fin.val) (k.cast (List.length_map _).symm) = true ↔
        ∀ j : Fin w.length, j.val < k.val →
          ¬(ψ.eval (w.map Fin.val) (j.cast (List.length_map _).symm) = true) := by
    intro ψ k
    rw [LTLFormula.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      LTLFormula.eval_past_eq_true]
    push Not
    constructor
    · intro h j hj; exact h (j.cast (List.length_map _).symm) hj
    · intro h j hj; exact h (j.cast (List.length_map _)) hj
  have hFutNeg : ∀ (ψ : LTLFormula ℕ) (k : Fin w.length),
      ψ.future.neg.eval (w.map Fin.val) (k.cast (List.length_map _).symm) = true ↔
        ∀ j : Fin w.length, k.val < j.val →
          ¬(ψ.eval (w.map Fin.val) (j.cast (List.length_map _).symm) = true) := by
    intro ψ k
    rw [LTLFormula.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      LTLFormula.eval_future_eq_true]
    push Not
    constructor
    · intro h j hj; exact h (j.cast (List.length_map _).symm) hj
    · intro h j hj; exact h (j.cast (List.length_map _)) hj
  have hTopPastNeg : LTLFormula.top.past.neg.eval (w.map Fin.val)
      (i.cast (List.length_map _).symm) = true ↔ i.val = 0 := by
    rw [hPastNeg]
    constructor
    · intro h
      by_contra h0
      exact h ⟨0, by omega⟩ (by dsimp only; omega) rfl
    · intro h0 j hj; omega
  have hTopFutNeg : LTLFormula.top.future.neg.eval (w.map Fin.val)
      (i.cast (List.length_map _).symm) = true ↔ i.val + 1 = w.length := by
    rw [hFutNeg]
    constructor
    · intro h
      by_contra hne
      exact h ⟨i.val + 1, by omega⟩ (by dsimp only; omega) rfl
    · intro hlast j hj; omega
  unfold uhatAttnFormula
  dsimp only
  cases hMask : A.mask <;> cases hTie : A.tieBreak
  · -- Case 1: `mask = .none, tieBreak = .leftmost`
    have hNonEmpty : ∃ jStar, A.selectIndex vs i.val = some jStar := by
      cases hsel : A.selectIndex vs i.val with
      | some jStar => exact ⟨jStar, rfl⟩
      | none =>
        have hnone := (A.selectIndex_eq_none_iff vs i.val).mp hsel i.val hiVs
        simp [hMask] at hnone
    simp only [LTLFormula.eval_or, Bool.or_eq_true, LTLFormula.eval_bigOr_eq_true, List.mem_map,
      List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | (⟨_, ⟨p, hp, q, ⟨hq, hOut, hScLe⟩, rfl⟩, hev⟩ |
        ⟨_, ⟨p, hp, q, ⟨hq, hOut, hScLt⟩, rfl⟩, hev⟩))
      · -- `jStar = i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hL := (hPastNeg _ i).mp hev.2.1
        have hR := (hFutNeg _ i).mp hev.2.2
        have hsel : A.selectIndex vs i.val = some i.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hiVs, by simp [hMask], fun j hj _ ↦ ?_, fun _ j hj _ hEq ↦ ?_,
            fun h ↦ by rw [hTie] at h; cases h⟩
          · rw [hScoreEq j hj, hScoreEq i.val hiVs]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · have hnot := hL jf hlt
              rw [eval_disjScoreGe hM A p.1 p.1 jf] at hnot
              rw [hpi]; exact le_of_not_ge hnot
            · exact le_rfl
            · have hnot := hR jf hgt
              rw [eval_disjScoreGt hM A p.1 p.1 jf] at hnot
              rw [hpi]; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq i.val hiVs] at hEq
            by_contra hgt
            have hlt : j < i.val := by omega
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hL jf hlt
            rw [eval_disjScoreGe hM A p.1 p.1 jf] at hnot
            rw [hpi] at hEq; exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hiVs, hpi]; exact hOut
      · -- `jStar < i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_past_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hFut := (hFutNeg _ i).mp hev.2.1
        obtain ⟨j0, hj0Lt, hj0ev⟩ := hev.2.2.1
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hBeforeJ := (hPastNeg _ jStar).mp hj0ev.2
        have hBeforeI := (hPastNeg _ i).mp hev.2.2.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp [hMask], fun j hj _ ↦ ?_, fun _ j hj _ hEq ↦ ?_,
            fun h ↦ by rw [hTie] at h; cases h⟩
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · have hnot := hBeforeI jf hlt
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
            · rw [hpi]; exact hScLe
            · have hnot := hFut jf hgt
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hlt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hBeforeJ jf (by dsimp only [jf]; omega)
            rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot
            exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
      · -- `jStar > i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_untilOp_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hPast := (hPastNeg _ i).mp hev.2.1
        obtain ⟨j0, hj0Gt, hj0ev, hMid⟩ := hev.2.2
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hAfterJ := (hFutNeg _ jStar).mp hj0ev.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp [hMask], fun j hj _ ↦ ?_, fun _ j hj _ hEq ↦ ?_,
            fun h ↦ by rw [hTie] at h; cases h⟩
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · have hnot := hPast jf hlt
              rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact (lt_of_not_ge hnot).le
            · rw [hpi]; exact hScLt.le
            · rcases lt_trichotomy j jStar.val with hlt' | rfl | hgt'
              · exact ((eval_disjScoreLt hM A p.1 q.1 jf).mp (hMid (idx jf) hgt hlt')).le
              · rw [hqj]
              · have hnot := hAfterJ jf hgt'
                rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hlt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with h1 | rfl | h2
            · have hnot := hPast jf h1
              rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact hnot hEq.ge
            · rw [hpi] at hEq; linarith
            · have hltm := (eval_disjScoreLt hM A p.1 q.1 jf).mp
                (hMid (idx jf) h2 (by
                  simp only [idx, Fin.val_cast, jf]
                  simp only [jStar, Fin.val_cast] at hlt; omega))
              linarith
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨jStar, hsel⟩ := hNonEmpty
      obtain ⟨hjVs, _, hMax, hLeft, _⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
      have hLeft' := hLeft hTie
      rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs] at hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
      obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
      have hMax' : ∀ k : Fin w.length,
          A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k ↦ by
        have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
        have hm := hMax k.val hkVs (by simp [hMask])
        rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
      have hStrictL : ∀ k : Fin w.length, k.val < jStar →
          A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hk ↦ by
        have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
        have hle := hMax' k
        by_contra hge
        have hEq : A.score p.1 (vs.getD k.val []) = A.score p.1 q.1 :=
          le_antisymm hle (le_of_not_gt hge)
        have := hLeft' k.val hkVs (by simp [hMask])
          (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
        omega
      rcases lt_trichotomy jStar i.val with hlt | rfl | hgt
      · right; left
        have hScLe : A.score p.1 p.1 ≤ A.score p.1 q.1 := hpi ▸ hMax' i
        refine ⟨_, ⟨p, hp, q, ⟨hq, hpi ▸ hqj ▸ hOutEq, hScLe⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_past_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hFutNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk),
          ⟨idx jF, hlt, (hM.2.1 q hq jF).mpr hqj,
            (hPastNeg _ jF).mpr fun k hk hge ↦
              not_le.mpr (hStrictL k hk) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge)⟩,
          (hPastNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk)⟩
      · left
        have hpq : p.1 = q.1 := hpi.symm.trans hqj
        refine ⟨_, ⟨p, ⟨hp, hpi ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hPastNeg _ i).mpr fun k hk hge ↦
            not_le.mpr (hpq ▸ hStrictL k hk) ((eval_disjScoreGe hM A p.1 p.1 k).mp hge),
          (hFutNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hpq ▸ hMax' k) ((eval_disjScoreGt hM A p.1 p.1 k).mp hk)⟩
      · right; right
        have hScLt : A.score p.1 p.1 < A.score p.1 q.1 := hpi ▸ hStrictL i hgt
        refine ⟨_, ⟨p, hp, q, ⟨hq, hpi ▸ hqj ▸ hOutEq, hScLt⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_untilOp_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hPastNeg _ i).mpr fun k hk hge ↦
            not_le.mpr (hStrictL k (hk.trans hgt)) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge),
          idx jF, hgt, ⟨(hM.2.1 q hq jF).mpr hqj,
            (hFutNeg _ jF).mpr fun k _ hk ↦
              not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk)⟩,
          fun k hik hkj ↦ (eval_disjScoreLt hM A p.1 q.1 (k.cast (List.length_map _))).mpr
            (hStrictL (k.cast (List.length_map _)) hkj)⟩
  · -- Case 2: `mask = .none, tieBreak = .rightmost`
    have hNonEmpty : ∃ jStar, A.selectIndex vs i.val = some jStar := by
      cases hsel : A.selectIndex vs i.val with
      | some jStar => exact ⟨jStar, rfl⟩
      | none =>
        have hnone := (A.selectIndex_eq_none_iff vs i.val).mp hsel i.val hiVs
        simp [hMask] at hnone
    simp only [LTLFormula.eval_or, Bool.or_eq_true, LTLFormula.eval_bigOr_eq_true, List.mem_map,
      List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | (⟨_, ⟨p, hp, q, ⟨hq, hOut, hScLt⟩, rfl⟩, hev⟩ |
        ⟨_, ⟨p, hp, q, ⟨hq, hOut, hScLe⟩, rfl⟩, hev⟩))
      · -- `jStar = i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hL := (hPastNeg _ i).mp hev.2.1
        have hR := (hFutNeg _ i).mp hev.2.2
        have hsel : A.selectIndex vs i.val = some i.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hiVs, by simp [hMask], fun j hj _ ↦ ?_,
            (fun h ↦ by rw [hTie] at h; cases h), fun _ j hj _ hEq ↦ ?_⟩
          · rw [hScoreEq j hj, hScoreEq i.val hiVs]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · have hnot := hL jf hlt
              rw [eval_disjScoreGt hM A p.1 p.1 jf] at hnot
              rw [hpi]; exact le_of_not_gt hnot
            · exact le_rfl
            · have hnot := hR jf hgt
              rw [eval_disjScoreGe hM A p.1 p.1 jf] at hnot
              rw [hpi]; exact (lt_of_not_ge hnot).le
          · rw [hScoreEq j hj, hScoreEq i.val hiVs] at hEq
            by_contra hlt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hR jf (by dsimp only [jf]; omega)
            rw [eval_disjScoreGe hM A p.1 p.1 jf] at hnot
            rw [hpi] at hEq; exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hiVs, hpi]; exact hOut
      · -- `jStar < i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_since_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hFut := (hFutNeg _ i).mp hev.2.1
        obtain ⟨j0, hj0Lt, hj0ev, hMid⟩ := hev.2.2
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hBeforeJ := (hPastNeg _ jStar).mp hj0ev.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp [hMask], fun j hj _ ↦ ?_,
            (fun h ↦ by rw [hTie] at h; cases h), fun _ j hj _ hEq ↦ ?_⟩
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · rcases lt_trichotomy j jStar.val with h1 | rfl | h2
              · have hnot := hBeforeJ jf h1
                rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
              · rw [hqj]
              · exact ((eval_disjScoreLt hM A p.1 q.1 jf).mp (hMid (idx jf) h2 hlt)).le
            · rw [hpi]; exact hScLt.le
            · have hnot := hFut jf hgt
              rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact (lt_of_not_ge hnot).le
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hgt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with h1 | rfl | h2
            · have hltm := (eval_disjScoreLt hM A p.1 q.1 jf).mp
                (hMid (idx jf) (by
                  simp only [idx, Fin.val_cast, jf]
                  simp only [jStar, Fin.val_cast] at hgt; omega)
                  h1)
              linarith
            · rw [hpi] at hEq; linarith
            · have hnot := hFut jf h2
              rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
      · -- `jStar > i`
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_future_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        have hPast := (hPastNeg _ i).mp hev.2.1
        obtain ⟨j0, hj0Gt, hj0ev⟩ := hev.2.2.1
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hAfterJ := (hFutNeg _ jStar).mp hj0ev.2
        have hAfterI := (hFutNeg _ i).mp hev.2.2.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp [hMask], fun j hj _ ↦ ?_,
            (fun h ↦ by rw [hTie] at h; cases h), fun _ j hj _ hEq ↦ ?_⟩
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j i.val with hlt | rfl | hgt
            · have hnot := hPast jf hlt
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
            · rw [hpi]; exact hScLe
            · have hnot := hAfterI jf hgt
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hgt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hAfterJ jf (by dsimp only [jf]; omega)
            rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot
            exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨jStar, hsel⟩ := hNonEmpty
      obtain ⟨hjVs, _, hMax, _, hRight⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
      have hRight' := hRight hTie
      rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs] at hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
      obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
      have hMax' : ∀ k : Fin w.length,
          A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k ↦ by
        have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
        have hm := hMax k.val hkVs (by simp [hMask])
        rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
      have hStrictR : ∀ k : Fin w.length, jStar < k.val →
          A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hk ↦ by
        have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
        have hle := hMax' k
        by_contra hge
        have hEq : A.score p.1 (vs.getD k.val []) = A.score p.1 q.1 :=
          le_antisymm hle (le_of_not_gt hge)
        have := hRight' k.val hkVs (by simp [hMask])
          (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
        omega
      rcases lt_trichotomy jStar i.val with hlt | rfl | hgt
      · right; left
        have hScLt : A.score p.1 p.1 < A.score p.1 q.1 := hpi ▸ hStrictR i hlt
        refine ⟨_, ⟨p, hp, q, ⟨hq, hpi ▸ hqj ▸ hOutEq, hScLt⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_since_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hFutNeg _ i).mpr fun k hk hge ↦
            not_le.mpr (hStrictR k (hlt.trans hk)) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge),
          idx jF, hlt, ⟨(hM.2.1 q hq jF).mpr hqj,
            (hPastNeg _ jF).mpr fun k _ hk ↦
              not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk)⟩,
          fun k hjk hki ↦ (eval_disjScoreLt hM A p.1 q.1 (k.cast (List.length_map _))).mpr
            (hStrictR (k.cast (List.length_map _)) hjk)⟩
      · left
        have hpq : p.1 = q.1 := hpi.symm.trans hqj
        refine ⟨_, ⟨p, ⟨hp, hpi ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hPastNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hpq ▸ hMax' k) ((eval_disjScoreGt hM A p.1 p.1 k).mp hk),
          (hFutNeg _ i).mpr fun k hk hge ↦
            not_le.mpr (hpq ▸ hStrictR k hk) ((eval_disjScoreGe hM A p.1 p.1 k).mp hge)⟩
      · right; right
        have hScLe : A.score p.1 p.1 ≤ A.score p.1 q.1 := hpi ▸ hMax' i
        refine ⟨_, ⟨p, hp, q, ⟨hq, hpi ▸ hqj ▸ hOutEq, hScLe⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_future_eq_true]
        refine ⟨(hM.2.1 p hp i).mpr hpi,
          (hPastNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk),
          ⟨idx jF, hgt, (hM.2.1 q hq jF).mpr hqj,
            (hFutNeg _ jF).mpr fun k hk hge ↦
              not_le.mpr (hStrictR k hk) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge)⟩,
          (hFutNeg _ i).mpr fun k _ hk ↦
            not_lt.mpr (hMax' k) ((eval_disjScoreGt hM A p.1 q.1 k).mp hk)⟩
  · -- Case 3: `mask = .strictFuture, tieBreak = .leftmost`
    simp only [LTLFormula.eval_or, LTLFormula.eval_and, Bool.or_eq_true, Bool.and_eq_true,
      LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (⟨h0, _, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | ⟨_, ⟨p, hp, q, ⟨hq, hOut⟩, rfl⟩, hev⟩)
      · have hi0 : i.val = 0 := hTopPastNeg.mp h0
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev
        have hsel : A.selectIndex vs i.val = none :=
          (A.selectIndex_eq_none_iff vs i.val).mpr fun j _ ↦ by
            simp [hMask, hi0]
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi]; exact hOut
      · simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_past_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        obtain ⟨j0, hj0Lt, hj0ev⟩ := hev.2.1
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hBeforeJ := (hPastNeg _ jStar).mp hj0ev.2
        have hBeforeI := (hPastNeg _ i).mp hev.2.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs,
            by simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq]; exact hj0Lt,
            fun j hj hmk ↦ ?_,
            fun _ j hj hmk hEq ↦ ?_, fun h ↦ by rw [hTie] at h; cases h⟩
          · simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hBeforeI jf hmk
            rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hlt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hBeforeJ jf (by dsimp only [jf]; omega)
            rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      cases hsel : A.selectIndex vs i.val with
      | none =>
        have h0 : i.val = 0 := by
          by_contra hne
          have hfalse := (A.selectIndex_eq_none_iff vs i.val).mp hsel 0 (by omega)
          simp [hMask, Nat.pos_of_ne_zero hne] at hfalse
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi] at hOutEq
        exact Or.inl ⟨hTopPastNeg.mpr h0, p.2,
          ⟨p, ⟨hp, hOutEq⟩, rfl⟩, (hM.2.1 p hp i).mpr hpi⟩
      | some jStar =>
        obtain ⟨hjVs, hmk, hMax, hLeft, _⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
        simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq] at hmk
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi] at hOutEq
        let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
        obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
        have hMax' : ∀ k : Fin w.length, k.val < i.val →
            A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hm := hMax k.val hkVs (by simp [hMask, hk])
          rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
        have hStrictL : ∀ k : Fin w.length, k.val < jStar →
            A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hle := hMax' k (hk.trans hmk)
          by_contra hge
          have hEq := le_antisymm hle (le_of_not_gt hge)
          have := hLeft hTie k.val hkVs (by simp [hMask, hk.trans hmk])
            (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
          omega
        refine Or.inr ⟨_, ⟨p, hp, q, ⟨hq, hqj ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_past_eq_true]
        exact ⟨(hM.2.1 p hp i).mpr hpi,
          ⟨idx jF, hmk, (hM.2.1 q hq jF).mpr hqj,
            (hPastNeg _ jF).mpr fun k hk hge ↦
              not_le.mpr (hStrictL k hk) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge)⟩,
          (hPastNeg _ i).mpr fun k hk hgt ↦
            not_lt.mpr (hMax' k hk) ((eval_disjScoreGt hM A p.1 q.1 k).mp hgt)⟩
  · -- Case 4: `mask = .strictFuture, tieBreak = .rightmost`
    simp only [LTLFormula.eval_or, LTLFormula.eval_and, Bool.or_eq_true, Bool.and_eq_true,
      LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (⟨h0, _, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | ⟨_, ⟨p, hp, q, ⟨hq, hOut⟩, rfl⟩, hev⟩)
      · have hi0 : i.val = 0 := hTopPastNeg.mp h0
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev
        have hsel : A.selectIndex vs i.val = none :=
          (A.selectIndex_eq_none_iff vs i.val).mpr fun j _ ↦ by
            simp [hMask, hi0]
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi]; exact hOut
      · simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_since_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        obtain ⟨j0, hj0Lt, hj0ev, hMid⟩ := hev.2
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hBeforeJ := (hPastNeg _ jStar).mp hj0ev.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs,
            by simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq]; exact hj0Lt,
            fun j hj hmk ↦ ?_,
            (fun h ↦ by rw [hTie] at h; cases h), fun _ j hj hmk hEq ↦ ?_⟩
          · simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j jStar.val with h1 | rfl | h2
            · have hnot := hBeforeJ jf h1
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
            · rw [hqj]
            · exact ((eval_disjScoreLt hM A p.1 q.1 jf).mp (hMid (idx jf) h2 hmk)).le
          · simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hgt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hltm := (eval_disjScoreLt hM A p.1 q.1 jf).mp
              (hMid (idx jf) (by
                simp only [idx, Fin.val_cast, jf]
                simp only [jStar, Fin.val_cast] at hgt; omega)
                hmk)
            linarith
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      cases hsel : A.selectIndex vs i.val with
      | none =>
        have h0 : i.val = 0 := by
          by_contra hne
          have hfalse := (A.selectIndex_eq_none_iff vs i.val).mp hsel 0 (by omega)
          simp [hMask, Nat.pos_of_ne_zero hne] at hfalse
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi] at hOutEq
        exact Or.inl ⟨hTopPastNeg.mpr h0, p.2,
          ⟨p, ⟨hp, hOutEq⟩, rfl⟩, (hM.2.1 p hp i).mpr hpi⟩
      | some jStar =>
        obtain ⟨hjVs, hmk, hMax, _, hRight⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
        simp only [hMask, Mask.holds_strictFuture, decide_eq_true_eq] at hmk
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi] at hOutEq
        let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
        obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
        have hMax' : ∀ k : Fin w.length, k.val < i.val →
            A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hm := hMax k.val hkVs (by simp [hMask, hk])
          rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
        have hStrictR : ∀ k : Fin w.length, jStar < k.val → k.val < i.val →
            A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hjk hki ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hle := hMax' k hki
          by_contra hge
          have hEq := le_antisymm hle (le_of_not_gt hge)
          have := hRight hTie k.val hkVs (by simp [hMask, hki])
            (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
          omega
        refine Or.inr ⟨_, ⟨p, hp, q, ⟨hq, hqj ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_since_eq_true]
        exact ⟨(hM.2.1 p hp i).mpr hpi, idx jF, hmk,
          ⟨(hM.2.1 q hq jF).mpr hqj,
            (hPastNeg _ jF).mpr fun k hk hgt ↦
              not_lt.mpr (hMax' k (hk.trans hmk)) ((eval_disjScoreGt hM A p.1 q.1 k).mp hgt)⟩,
          fun k hjk hki ↦ (eval_disjScoreLt hM A p.1 q.1 (k.cast (List.length_map _))).mpr
            (hStrictR (k.cast (List.length_map _)) hjk hki)⟩
  · -- Case 5: `mask = .strictPast, tieBreak = .leftmost`
    simp only [LTLFormula.eval_or, LTLFormula.eval_and, Bool.or_eq_true, Bool.and_eq_true,
      LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (⟨hlast, _, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | ⟨_, ⟨p, hp, q, ⟨hq, hOut⟩, rfl⟩, hev⟩)
      · have hil : i.val + 1 = w.length := hTopFutNeg.mp hlast
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev
        have hsel : A.selectIndex vs i.val = none :=
          (A.selectIndex_eq_none_iff vs i.val).mpr fun j hj ↦ by
            simp only [hMask, Mask.holds_strictPast, decide_eq_false_iff_not]
            rw [hM.1] at hj; omega
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi]; exact hOut
      · simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_untilOp_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        obtain ⟨j0, hj0Gt, hj0ev, hMid⟩ := hev.2
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hAfterJ := (hFutNeg _ jStar).mp hj0ev.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq]; exact hj0Gt,
            fun j hj hmk ↦ ?_,
            fun _ j hj hmk hEq ↦ ?_, fun h ↦ by rw [hTie] at h; cases h⟩
          · simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            rcases lt_trichotomy j jStar.val with h1 | rfl | h2
            · exact ((eval_disjScoreLt hM A p.1 q.1 jf).mp (hMid (idx jf) hmk h1)).le
            · rw [hqj]
            · have hnot := hAfterJ jf h2
              rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hlt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hltm := (eval_disjScoreLt hM A p.1 q.1 jf).mp
              (hMid (idx jf) hmk (by
                simp only [idx, Fin.val_cast, jf]
                simp only [jStar, Fin.val_cast] at hlt; omega))
            linarith
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      cases hsel : A.selectIndex vs i.val with
      | none =>
        have hlast : i.val + 1 = w.length := by
          by_contra hne
          have hfalse := (A.selectIndex_eq_none_iff vs i.val).mp hsel (i.val + 1)
            (by rw [hM.1]; omega)
          simp [hMask] at hfalse
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi] at hOutEq
        exact Or.inl ⟨hTopFutNeg.mpr hlast, p.2,
          ⟨p, ⟨hp, hOutEq⟩, rfl⟩, (hM.2.1 p hp i).mpr hpi⟩
      | some jStar =>
        obtain ⟨hjVs, hmk, hMax, hLeft, _⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
        simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq] at hmk
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi] at hOutEq
        let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
        obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
        have hMax' : ∀ k : Fin w.length, i.val < k.val →
            A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hm := hMax k.val hkVs (by simp [hMask, hk])
          rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
        have hStrictL : ∀ k : Fin w.length, i.val < k.val → k.val < jStar →
            A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hik hkj ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hle := hMax' k hik
          by_contra hge
          have hEq := le_antisymm hle (le_of_not_gt hge)
          have := hLeft hTie k.val hkVs (by simp [hMask, hik])
            (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
          omega
        refine Or.inr ⟨_, ⟨p, hp, q, ⟨hq, hqj ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_untilOp_eq_true]
        exact ⟨(hM.2.1 p hp i).mpr hpi, idx jF, hmk,
          ⟨(hM.2.1 q hq jF).mpr hqj,
            (hFutNeg _ jF).mpr fun k hk hgt ↦
              not_lt.mpr (hMax' k (hmk.trans hk)) ((eval_disjScoreGt hM A p.1 q.1 k).mp hgt)⟩,
          fun k hik hkj ↦ (eval_disjScoreLt hM A p.1 q.1 (k.cast (List.length_map _))).mpr
            (hStrictL (k.cast (List.length_map _)) hik hkj)⟩
  · -- Case 6: `mask = .strictPast, tieBreak = .rightmost`
    simp only [LTLFormula.eval_or, LTLFormula.eval_and, Bool.or_eq_true, Bool.and_eq_true,
      LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro (⟨hlast, _, ⟨p, ⟨hp, hOut⟩, rfl⟩, hev⟩ | ⟨_, ⟨p, hp, q, ⟨hq, hOut⟩, rfl⟩, hev⟩)
      · have hil : i.val + 1 = w.length := hTopFutNeg.mp hlast
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev
        have hsel : A.selectIndex vs i.val = none :=
          (A.selectIndex_eq_none_iff vs i.val).mpr fun j hj ↦ by
            simp only [hMask, Mask.holds_strictPast, decide_eq_false_iff_not]
            rw [hM.1] at hj; omega
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi]; exact hOut
      · simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_future_eq_true] at hev
        have hpi : vs.getD i.val [] = p.1 := (hM.2.1 p hp i).mp hev.1
        obtain ⟨j0, hj0Gt, hj0ev⟩ := hev.2.1
        let jStar : Fin w.length := j0.cast (List.length_map _)
        have hqj : vs.getD jStar.val [] = q.1 := (hM.2.1 q hq jStar).mp hj0ev.1
        have hAfterJ := (hFutNeg _ jStar).mp hj0ev.2
        have hAfterI := (hFutNeg _ i).mp hev.2.2
        have hjVs : jStar.val < vs.length := hM.1.symm ▸ jStar.isLt
        have hsel : A.selectIndex vs i.val = some jStar.val := by
          rw [A.selectIndex_eq_some_iff]
          refine ⟨hjVs, by simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq]; exact hj0Gt,
            fun j hj hmk ↦ ?_,
            (fun h ↦ by rw [hTie] at h; cases h), fun _ j hj hmk hEq ↦ ?_⟩
          · simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq] at hmk
            rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj]
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hAfterI jf hmk
            rw [eval_disjScoreGt hM A p.1 q.1 jf] at hnot; exact le_of_not_gt hnot
          · rw [hScoreEq j hj, hScoreEq jStar.val hjVs, hpi, hqj] at hEq
            by_contra hgt
            let jf : Fin w.length := ⟨j, hM.1 ▸ hj⟩
            have hnot := hAfterJ jf (by dsimp only [jf]; omega)
            rw [eval_disjScoreGe hM A p.1 q.1 jf] at hnot; exact hnot hEq.ge
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi, hqj]; exact hOut
    · intro hOutEq
      obtain ⟨p, hp, hpi⟩ := hM.2.2 i
      cases hsel : A.selectIndex vs i.val with
      | none =>
        have hlast : i.val + 1 = w.length := by
          by_contra hne
          have hfalse := (A.selectIndex_eq_none_iff vs i.val).mp hsel (i.val + 1)
            (by rw [hM.1]; omega)
          simp [hMask] at hfalse
        rw [UHALayer.attnVec_of_selectIndex_none hsel, hpi] at hOutEq
        exact Or.inl ⟨hTopFutNeg.mpr hlast, p.2,
          ⟨p, ⟨hp, hOutEq⟩, rfl⟩, (hM.2.1 p hp i).mpr hpi⟩
      | some jStar =>
        obtain ⟨hjVs, hmk, hMax, _, hRight⟩ := (A.selectIndex_eq_some_iff vs i.val jStar).mp hsel
        simp only [hMask, Mask.holds_strictPast, decide_eq_true_eq] at hmk
        rw [UHALayer.attnVec_of_selectIndex_some hsel, getD_eq_getD_nil hjVs, hpi] at hOutEq
        let jF : Fin w.length := ⟨jStar, hM.1 ▸ hjVs⟩
        obtain ⟨q, hq, hqj⟩ := hM.2.2 jF
        have hMax' : ∀ k : Fin w.length, i.val < k.val →
            A.score p.1 (vs.getD k.val []) ≤ A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hm := hMax k.val hkVs (by simp [hMask, hk])
          rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj] at hm; exact hm
        have hStrictR : ∀ k : Fin w.length, jStar < k.val →
            A.score p.1 (vs.getD k.val []) < A.score p.1 q.1 := fun k hk ↦ by
          have hkVs : k.val < vs.length := hM.1.symm ▸ k.isLt
          have hle := hMax' k (hmk.trans hk)
          by_contra hge
          have hEq := le_antisymm hle (le_of_not_gt hge)
          have := hRight hTie k.val hkVs (by simp [hMask, hmk.trans hk])
            (by rw [hScoreEq k.val hkVs, hScoreEq jStar hjVs, hpi, hqj]; exact hEq)
          omega
        refine Or.inr ⟨_, ⟨p, hp, q, ⟨hq, hqj ▸ hOutEq⟩, rfl⟩, ?_⟩
        simp only [LTLFormula.eval_and, Bool.and_eq_true, LTLFormula.eval_future_eq_true]
        exact ⟨(hM.2.1 p hp i).mpr hpi,
          ⟨idx jF, hmk, (hM.2.1 q hq jF).mpr hqj,
            (hFutNeg _ jF).mpr fun k hk hge ↦
              not_le.mpr (hStrictR k hk) ((eval_disjScoreGe hM A p.1 q.1 k).mp hge)⟩,
          (hFutNeg _ i).mpr fun k hk hgt ↦
            not_lt.mpr (hMax' k hk) ((eval_disjScoreGt hM A p.1 q.1 k).mp hgt)⟩

private theorem layersOutDim_append_uhat (d : ℕ) (l₁ l₂ : List UHATLayer) :
    layersOutDim d (l₁ ++ l₂) = layersOutDim (layersOutDim d l₁) l₂ := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons L ls ih => exact ih L.outDim

private theorem layersWellFormed_getElem_uhat {d : ℕ} {ls : List UHATLayer}
    (h : LayersWellFormed d ls) {ℓ : ℕ} (hℓ : ℓ < ls.length) :
    (ls[ℓ]'hℓ).WellFormed ∧ (ls[ℓ]'hℓ).inDim = layersOutDim d (ls.take ℓ) := by
  induction ls generalizing d ℓ with
  | nil => cases hℓ
  | cons L ls ih =>
    rcases h with ⟨hL, hIn, hRest⟩
    cases ℓ with
    | zero => exact ⟨hL, hIn⟩
    | succ ℓ => exact ih hRest (Nat.lt_of_succ_lt_succ hℓ)

private theorem ltl_eval_congr {φ : LTLFormula ℕ} {w₁ w₂ : List ℕ} (hw : w₁ = w₂)
    {i₁ : Fin w₁.length} {i₂ : Fin w₂.length} (hi : i₁.val = i₂.val) :
    φ.eval w₁ i₁ = φ.eval w₂ i₂ := by
  subst hw
  congr 1
  exact Fin.ext hi

private theorem evalUpTo_vec_length (T : UHAT) (hT : T.WellFormed) (w : List (Fin T.alphSize))
    {ℓ : ℕ} (hℓ : ℓ ≤ T.layers.length) :
    (T.evalUpTo w ℓ).length = w.length ∧
      ∀ v ∈ T.evalUpTo w ℓ, v.length = layersOutDim T.embDim (T.layers.take ℓ) := by
  induction ℓ with
  | zero =>
    simp only [UHAT.evalUpTo_zero, List.length_map, List.take_zero, layersOutDim_nil, true_and]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨a, _, rfl⟩ := hv
    have ha : a.val < T.emb.length := by rw [hT.2.2.1]; exact a.isLt
    rw [getD_eq_getElem _ _ ha]
    exact hT.2.2.2.1 _ (List.getElem_mem ha)
  | succ ℓ ih =>
    have hlt : ℓ < T.layers.length := by omega
    obtain ⟨hLen, hDim⟩ := ih (by omega)
    rw [UHAT.evalUpTo_succ T w hlt]
    obtain ⟨hLwf, hLin⟩ := layersWellFormed_getElem_uhat hT.2.2.2.2.1 hlt
    have hout : layersOutDim T.embDim (T.layers.take (ℓ + 1)) = (T.layers[ℓ]'hlt).outDim := by
      rw [List.take_succ_eq_append_getElem hlt, layersOutDim_append_uhat]; rfl
    rw [hout]
    refine ⟨by rw [UHATLayer.length_eval, hLen], fun v hv ↦ ?_⟩
    cases hL : T.layers[ℓ]'hlt with
    | relu d k =>
      rw [hL] at hv hLin
      simp only [UHATLayer.eval_relu, List.mem_map] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      simpa [← hLin] using hDim u hu
    | attn A =>
      rw [hL] at hv hLwf
      rw [UHATLayer.eval_attn, UHALayer.mem_eval_iff] at hv
      obtain ⟨i, _, rfl⟩ := hv
      rw [AffineMap.length_eval A.outMap hLwf.2.2.2.2.2.2.2.2.1,
        hLwf.2.2.2.2.2.2.2.2.2.2, UHATLayer.outDim_attn]

private theorem tableMatches_evalUpTo (T : UHAT) (hT : T.WellFormed) (w : List (Fin T.alphSize))
    {ℓ : ℕ} (hℓ : ℓ ≤ T.layers.length) :
    TableMatches T w (T.evalUpTo w ℓ)
      ((T.layers.take ℓ).foldl (uhatLayerStep (uhatValueGrid T))
        (uhatInitTable T (uhatValueGrid T))) := by
  induction ℓ with
  | zero =>
    simp only [List.take_zero, List.foldl_nil, UHAT.evalUpTo_zero]
    refine ⟨by simp, fun p hp i ↦ ?_, fun i ↦ ?_⟩
    · simp only [uhatInitTable, List.mem_map] at hp
      obtain ⟨v, _, rfl⟩ := hp
      simp only [LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨a, ⟨ha, hEmb⟩, rfl⟩, hev⟩
        simp only [LTLFormula.eval_atom, decide_eq_true_eq] at hev
        have hwi : (w.map Fin.val)[i.cast (List.length_map _).symm] = (w[i.val]'i.isLt).val :=
          List.getElem_map Fin.val
        rw [hwi] at hev
        rw [getD_eq_getElem _ _ (by simp), List.getElem_map, hev]; exact hEmb
      · intro heq
        rw [getD_eq_getElem _ _ (by simp), List.getElem_map] at heq
        exact ⟨.atom (w[i.val]'i.isLt).val,
          ⟨(w[i.val]'i.isLt).val, ⟨(w[i.val]'i.isLt).isLt, heq⟩, rfl⟩,
          by simp [LTLFormula.eval_atom]⟩
    · have hmem : T.emb.getD (w[i.val]'i.isLt).val (List.replicate T.embDim 0) ∈
          vecGrid (uhatValueGrid T) T.embDim := by
        rw [mem_vecGrid_iff]
        have hvm : T.emb.getD (w[i.val]'i.isLt).val (List.replicate T.embDim 0) ∈ T.evalUpTo w 0 :=
          List.mem_map.mpr ⟨w[i.val]'i.isLt, List.getElem_mem i.isLt, rfl⟩
        exact ⟨by simpa using (evalUpTo_vec_length T hT w (Nat.zero_le _)).2 _ hvm,
          fun q hq ↦ mem_uhatValueGrid_of_evalUpTo T hT w (Nat.zero_le _) hvm hq⟩
      refine ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
      rw [getD_eq_getElem _ _ (by simp), List.getElem_map]
  | succ ℓ ih =>
    have hlt : ℓ < T.layers.length := by omega
    have hprev := ih (by omega)
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      UHAT.evalUpTo_succ T w hlt]
    set prev := (T.layers.take ℓ).foldl (uhatLayerStep (uhatValueGrid T))
      (uhatInitTable T (uhatValueGrid T))
    set vs := T.evalUpTo w ℓ
    have hNextLenDim := evalUpTo_vec_length T hT w hℓ
    rw [UHAT.evalUpTo_succ T w hlt] at hNextLenDim
    have hout : layersOutDim T.embDim (T.layers.take (ℓ + 1)) = (T.layers[ℓ]'hlt).outDim := by
      rw [List.take_succ_eq_append_getElem hlt, layersOutDim_append_uhat]; rfl
    cases hL : T.layers[ℓ]'hlt with
    | relu d k =>
      refine ⟨by rw [UHATLayer.length_eval, hprev.1], fun p hp i ↦ ?_, fun i ↦ ?_⟩
      · simp only [uhatLayerStep, List.mem_map] at hp
        obtain ⟨v, _, rfl⟩ := hp
        simp only [LTLFormula.eval_bigOr_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
        have hiVs : i.val < vs.length := by rw [hprev.1]; exact i.isLt
        have hEv : ((UHATLayer.relu d k).eval vs).getD i.val [] =
            applyReLUAt k (vs.getD i.val []) := by
          rw [getD_eq_getElem _ _ (by rw [UHATLayer.length_eval]; exact hiVs),
            getD_eq_getElem _ _ hiVs]
          simp
        rw [hEv]
        constructor
        · rintro ⟨_, ⟨u, ⟨hu, hEq⟩, rfl⟩, hev⟩
          rw [(hprev.2.1 u hu i).mp hev]; exact hEq
        · intro hEq
          obtain ⟨u, hu, hueq⟩ := hprev.2.2 i
          exact ⟨u.2, ⟨u, ⟨hu, hueq ▸ hEq⟩, rfl⟩, (hprev.2.1 u hu i).mpr hueq⟩
      · have hiNext : i.val < ((UHATLayer.relu d k).eval vs).length := by
          rw [UHATLayer.length_eval, hprev.1]; exact i.isLt
        have hvMem : ((UHATLayer.relu d k).eval vs).getD i.val [] ∈ T.evalUpTo w (ℓ + 1) := by
          rw [UHAT.evalUpTo_succ T w hlt, hL, getD_eq_getElem _ _ hiNext]
          exact List.getElem_mem hiNext
        have hvGrid : ((UHATLayer.relu d k).eval vs).getD i.val [] ∈
            vecGrid (uhatValueGrid T) d := by
          rw [mem_vecGrid_iff]
          refine ⟨?_, fun q hq ↦ mem_uhatValueGrid_of_evalUpTo T hT w hℓ hvMem hq⟩
          have hmem' : ((UHATLayer.relu d k).eval vs).getD i.val [] ∈
              (T.layers[ℓ]'hlt).eval (T.evalUpTo w ℓ) := by
            rw [hL, getD_eq_getElem _ _ hiNext]; exact List.getElem_mem hiNext
          have hd := hNextLenDim.2 _ hmem'
          rwa [hout, hL, UHATLayer.outDim_relu] at hd
        exact ⟨_, List.mem_map.mpr ⟨_, hvGrid, rfl⟩, rfl⟩
    | attn A =>
      refine ⟨by rw [UHATLayer.length_eval, hprev.1], fun p hp i ↦ ?_, fun i ↦ ?_⟩
      · simp only [uhatLayerStep, List.mem_map] at hp
        obtain ⟨v, _, rfl⟩ := hp
        exact uhatAttnFormula_eval_iff hprev A v i
      · have hiNext : i.val < ((UHATLayer.attn A).eval vs).length := by
          rw [UHATLayer.length_eval, hprev.1]; exact i.isLt
        have hvMem : ((UHATLayer.attn A).eval vs).getD i.val [] ∈ T.evalUpTo w (ℓ + 1) := by
          rw [UHAT.evalUpTo_succ T w hlt, hL, getD_eq_getElem _ _ hiNext]
          exact List.getElem_mem hiNext
        have hvGrid : ((UHATLayer.attn A).eval vs).getD i.val [] ∈
            vecGrid (uhatValueGrid T) A.outDim := by
          rw [mem_vecGrid_iff]
          refine ⟨?_, fun q hq ↦ mem_uhatValueGrid_of_evalUpTo T hT w hℓ hvMem hq⟩
          have hmem' : ((UHATLayer.attn A).eval vs).getD i.val [] ∈
              (T.layers[ℓ]'hlt).eval (T.evalUpTo w ℓ) := by
            rw [hL, getD_eq_getElem _ _ hiNext]; exact List.getElem_mem hiNext
          have hd := hNextLenDim.2 _ hmem'
          rwa [hout, hL, UHATLayer.outDim_attn] at hd
        exact ⟨_, List.mem_map.mpr ⟨_, hvGrid, rfl⟩, rfl⟩

/-- **Language equivalence for `uhatToLTL`**: for every well-formed UHAT `T`, the constructed LTL
recognizer `uhatToLTL T` recognizes the exact same language as `T`. -/
theorem language_uhatToLTL (T : UHAT) (hT : T.WellFormed) :
    ∀ w : List (Fin T.alphSize),
      w ∈ T.language ↔ w.map (Fin.cast (uhatToLTL_alphSize T).symm) ∈ (uhatToLTL T).language := by
  intro w
  have hwf : T.isWellFormed = true := (T.isWellFormed_eq_true).mpr hT
  have hM := tableMatches_evalUpTo T hT w (le_refl T.layers.length)
  rw [List.take_length, UHAT.evalUpTo_length_layers] at hM
  set tbl := T.layers.foldl (uhatLayerStep (uhatValueGrid T)) (uhatInitTable T (uhatValueGrid T))
  have hMapEq : (w.map (Fin.cast (uhatToLTL_alphSize T).symm)).map Fin.val = w.map Fin.val := by
    simp [List.map_map, Function.comp_def]
  have hFormEq : (uhatToLTL T).formula = uhatFinalFormula T tbl := by
    simp [uhatToLTL, hwf, tbl]
  change (∃ h : 0 < w.length,
      0 < dotProd T.accept ((T.eval w).getD (T.outputPos.index w.length h).val [])) ↔
    (∃ h : 0 < (w.map (Fin.cast (uhatToLTL_alphSize T).symm)).length,
      (uhatToLTL T).formula.eval ((w.map (Fin.cast (uhatToLTL_alphSize T).symm)).map Fin.val)
        (((uhatToLTL T).outputPos.index _ h).cast (List.length_map _).symm) = true)
  constructor
  · rintro ⟨h, hdot⟩
    refine ⟨by simpa using h, ?_⟩
    have hidx : ((uhatToLTL T).outputPos.index
          (w.map (Fin.cast (uhatToLTL_alphSize T).symm)).length (by simpa using h)).val =
        (T.outputPos.index w.length h).val := by
      cases hp : T.outputPos <;> simp [uhatToLTL_outputPos, hp]
    have hEvalEq :
        (uhatToLTL T).formula.eval ((w.map (Fin.cast (uhatToLTL_alphSize T).symm)).map Fin.val)
          (((uhatToLTL T).outputPos.index _ (by simpa using h)).cast (List.length_map _).symm) =
        (uhatFinalFormula T tbl).eval (w.map Fin.val)
          ((T.outputPos.index w.length h).cast (List.length_map _).symm) := by
      rw [hFormEq]
      exact ltl_eval_congr hMapEq (by simp [Fin.val_cast, hidx])
    rw [hEvalEq, uhatFinalFormula, LTLFormula.eval_bigOr_eq_true]
    obtain ⟨p, hp, hpeq⟩ := hM.2.2 (T.outputPos.index w.length h)
    exact ⟨p.2, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (hpeq ▸ hdot)⟩, rfl⟩,
      (hM.2.1 p hp (T.outputPos.index w.length h)).mpr hpeq⟩
  · rintro ⟨h, hev⟩
    have hw : 0 < w.length := by simpa using h
    refine ⟨hw, ?_⟩
    have hidx : ((uhatToLTL T).outputPos.index
          (w.map (Fin.cast (uhatToLTL_alphSize T).symm)).length h).val =
        (T.outputPos.index w.length hw).val := by
      cases hp : T.outputPos <;> simp [uhatToLTL_outputPos, hp]
    have hEvalEq :
        (uhatToLTL T).formula.eval ((w.map (Fin.cast (uhatToLTL_alphSize T).symm)).map Fin.val)
          (((uhatToLTL T).outputPos.index _ h).cast (List.length_map _).symm) =
        (uhatFinalFormula T tbl).eval (w.map Fin.val)
          ((T.outputPos.index w.length hw).cast (List.length_map _).symm) := by
      rw [hFormEq]
      exact ltl_eval_congr hMapEq (by simp [Fin.val_cast, hidx])
    rw [hEvalEq, uhatFinalFormula, LTLFormula.eval_bigOr_eq_true] at hev
    obtain ⟨_, hmem, hevp⟩ := hev
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨p, ⟨hp, hdot⟩, rfl⟩ := hmem
    rw [(hM.2.1 p hp (T.outputPos.index w.length hw)).mp hevp]
    exact hdot

/-! ### Fragment Preservation (`P`-only and `F`-only) -/

private theorem isPastOnly_disjScore {prev : List (List ℚ × LTLFormula ℕ)}
    (hprev : ∀ p ∈ prev, p.2.IsPastOnly) (A : UHALayer) (u a : List ℚ) :
    (disjScoreLt prev A u a).IsPastOnly ∧
    (disjScoreGt prev A u a).IsPastOnly ∧
    (disjScoreGe prev A u a).IsPastOnly := by
  refine ⟨LTLFormula.isPastOnly_bigOr ?_, LTLFormula.isPastOnly_bigOr ?_,
    LTLFormula.isPastOnly_bigOr ?_⟩ <;>
  · intro φ hφ
    simp only [List.mem_map, List.mem_filter] at hφ
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hφ
    exact hprev p hp

private theorem isFutureOnly_disjScore {prev : List (List ℚ × LTLFormula ℕ)}
    (hprev : ∀ p ∈ prev, p.2.IsFutureOnly) (A : UHALayer) (u a : List ℚ) :
    (disjScoreLt prev A u a).IsFutureOnly ∧
    (disjScoreGt prev A u a).IsFutureOnly ∧
    (disjScoreGe prev A u a).IsFutureOnly := by
  refine ⟨LTLFormula.isFutureOnly_bigOr ?_, LTLFormula.isFutureOnly_bigOr ?_,
    LTLFormula.isFutureOnly_bigOr ?_⟩ <;>
  · intro φ hφ
    simp only [List.mem_map, List.mem_filter] at hφ
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hφ
    exact hprev p hp

/-- Strict-future leftmost UHATs translate into the `P`-only LTL fragment (remark after
Proposition 12 in `arXiv:2510.19315v3`). -/
theorem isPastOnly_uhatToLTL_of_strictFutureLeftmost (T : UHAT)
    (hMT : T.UsesOnlyMaskTie .strictFuture .leftmost) :
    (uhatToLTL T).formula.IsPastOnly := by
  unfold uhatToLTL
  split_ifs with hwf
  · dsimp only
    have hInit : ∀ p ∈ uhatInitTable T (uhatValueGrid T), p.2.IsPastOnly := by
      intro p hp
      simp only [uhatInitTable, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      refine LTLFormula.isPastOnly_bigOr fun φ hφ ↦ ?_
      simp only [List.mem_map] at hφ
      obtain ⟨_, _, rfl⟩ := hφ
      trivial
    have hFold : ∀ ls : List UHATLayer,
        (∀ L ∈ ls, ∀ A, L = .attn A → A.mask = .strictFuture ∧ A.tieBreak = .leftmost) →
        ∀ tbl, (∀ p ∈ tbl, p.2.IsPastOnly) →
        ∀ p ∈ ls.foldl (uhatLayerStep (uhatValueGrid T)) tbl, p.2.IsPastOnly := by
      intro ls
      induction ls with
      | nil => intro _ tbl ht; exact ht
      | cons L ls ih =>
        intro hls tbl htbl
        refine ih (fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')) _ fun p hp ↦ ?_
        cases L with
        | relu d k =>
          simp only [uhatLayerStep, List.mem_map] at hp
          obtain ⟨_, _, rfl⟩ := hp
          refine LTLFormula.isPastOnly_bigOr fun φ hφ ↦ ?_
          simp only [List.mem_map, List.mem_filter] at hφ
          obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hφ
          exact htbl q hq
        | attn A =>
          obtain ⟨hm, ht⟩ := hls (.attn A) List.mem_cons_self A rfl
          simp only [uhatLayerStep, List.mem_map] at hp
          obtain ⟨v, _, rfl⟩ := hp
          simp only [uhatAttnFormula, hm, ht]
          refine ⟨⟨⟨rfl, trivial⟩, LTLFormula.isPastOnly_bigOr fun φ hφ ↦ ?_⟩,
            LTLFormula.isPastOnly_bigOr fun φ hφ ↦ ?_⟩
          · simp only [List.mem_map, List.mem_filter] at hφ
            obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hφ; exact htbl q hq
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hφ
            obtain ⟨u, hu, q, ⟨hq, _⟩, rfl⟩ := hφ
            have hd := isPastOnly_disjScore htbl A u.1 q.1
            exact ⟨htbl u hu, ⟨rfl, htbl q hq, rfl, hd.2.2⟩, rfl, hd.2.1⟩
    have hFin := hFold T.layers hMT _ hInit
    refine LTLFormula.isPastOnly_bigOr fun φ hφ ↦ ?_
    simp only [List.mem_map, List.mem_filter] at hφ
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hφ
    exact hFin p hp
  · trivial

/-- Strict-past rightmost UHATs translate into the `F`-only LTL fragment (remark after
Proposition 12 in `arXiv:2510.19315v3`). -/
theorem isFutureOnly_uhatToLTL_of_strictPastRightmost (T : UHAT)
    (hMT : T.UsesOnlyMaskTie .strictPast .rightmost) :
    (uhatToLTL T).formula.IsFutureOnly := by
  unfold uhatToLTL
  split_ifs with hwf
  · dsimp only
    have hInit : ∀ p ∈ uhatInitTable T (uhatValueGrid T), p.2.IsFutureOnly := by
      intro p hp
      simp only [uhatInitTable, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      refine LTLFormula.isFutureOnly_bigOr fun φ hφ ↦ ?_
      simp only [List.mem_map] at hφ
      obtain ⟨_, _, rfl⟩ := hφ
      trivial
    have hFold : ∀ ls : List UHATLayer,
        (∀ L ∈ ls, ∀ A, L = .attn A → A.mask = .strictPast ∧ A.tieBreak = .rightmost) →
        ∀ tbl, (∀ p ∈ tbl, p.2.IsFutureOnly) →
        ∀ p ∈ ls.foldl (uhatLayerStep (uhatValueGrid T)) tbl, p.2.IsFutureOnly := by
      intro ls
      induction ls with
      | nil => intro _ tbl ht; exact ht
      | cons L ls ih =>
        intro hls tbl htbl
        refine ih (fun L' hL' ↦ hls L' (List.mem_cons_of_mem _ hL')) _ fun p hp ↦ ?_
        cases L with
        | relu d k =>
          simp only [uhatLayerStep, List.mem_map] at hp
          obtain ⟨_, _, rfl⟩ := hp
          refine LTLFormula.isFutureOnly_bigOr fun φ hφ ↦ ?_
          simp only [List.mem_map, List.mem_filter] at hφ
          obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hφ
          exact htbl q hq
        | attn A =>
          obtain ⟨hm, ht⟩ := hls (.attn A) List.mem_cons_self A rfl
          simp only [uhatLayerStep, List.mem_map] at hp
          obtain ⟨v, _, rfl⟩ := hp
          simp only [uhatAttnFormula, hm, ht]
          refine ⟨⟨⟨rfl, trivial⟩, LTLFormula.isFutureOnly_bigOr fun φ hφ ↦ ?_⟩,
            LTLFormula.isFutureOnly_bigOr fun φ hφ ↦ ?_⟩
          · simp only [List.mem_map, List.mem_filter] at hφ
            obtain ⟨q, ⟨hq, _⟩, rfl⟩ := hφ; exact htbl q hq
          · simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hφ
            obtain ⟨u, hu, q, ⟨hq, _⟩, rfl⟩ := hφ
            have hd := isFutureOnly_disjScore htbl A u.1 q.1
            exact ⟨htbl u hu, ⟨rfl, htbl q hq, rfl, hd.2.2⟩, rfl, hd.2.1⟩
    have hFin := hFold T.layers hMT _ hInit
    refine LTLFormula.isFutureOnly_bigOr fun φ hφ ↦ ?_
    simp only [List.mem_map, List.mem_filter] at hφ
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hφ
    exact hFin p hp
  · trivial

end Papers.arxiv_2510_19315
