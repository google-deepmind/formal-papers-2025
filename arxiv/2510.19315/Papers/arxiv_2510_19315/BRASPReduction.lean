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

public import Papers.arxiv_2510_19315.BRASPHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# B-RASP Reduction from the `2^n`-Tiling Problem

This module constructs the polynomial-time reduction `tilingToBRASP` from `ExpTilingInstance` to
`BRASPProgram` following Appendix A.1 of `arXiv:2510.19315v3`, proves its well-formedness, and
certifies `polyTime_tilingToBRASP`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Construction of `tilingToBRASP` (Appendix A.1) -/

/-- Canonical empty B-RASP program for malformed tiling instances (`n = 0` or
`finalTile ∉ tiles`). -/
@[expose] def emptyBRASP : BRASPProgram :=
  ⟨1, [.poswise .bot], 1, .last⟩

/-- Alphabet size `m + 3` for a tiling instance with `m` tiles (`0 = '0'`, `1 = '1'`, `2 = '#'`,
`3 + idx = tile idx`). -/
abbrev braspBase (m : ℕ) : ℕ := m + 3

/-- Vector index for `A_T` (previous symbol is a tile). -/
abbrev idxAT (m : ℕ) : ℕ := braspBase m

/-- Vector index for `A_C(k)` (offset `k + 1` to the left is a bit). -/
abbrev idxAC (m k : ℕ) : ℕ := braspBase m + 1 + k

/-- Vector index for `A_H(k)` (position `≤ k` or offset `k + 1` to the left is `#`). -/
abbrev idxAH (m n k : ℕ) : ℕ := braspBase m + 1 + n + k

/-- Vector index for local encoding validity `A_enc`. -/
abbrev idxAenc (m n : ℕ) : ℕ := braspBase m + 2 * n + 2

/-- Vector index for global encoding validity `A`. -/
abbrev idxA (m n : ℕ) : ℕ := braspBase m + 2 * n + 3

/-- Vector index for counter bit `C_k` (LSB `k = 0`). -/
abbrev idxC (m n k : ℕ) : ℕ := braspBase m + 2 * n + 4 + k

/-- Vector index for counter increment check `C_+`. -/
abbrev idxCplus (m n : ℕ) : ℕ := braspBase m + 3 * n + 4

/-- Vector index for counter wrap-around check `C_{1→0}`. -/
abbrev idxCwrap (m n : ℕ) : ℕ := braspBase m + 3 * n + 5

/-- Vector index for global counter validity `C_ok`. -/
abbrev idxCok (m n : ℕ) : ℕ := braspBase m + 3 * n + 6

/-- Vector index for tile indicator `B_idx` at `#`-positions. -/
abbrev idxB (m n idx : ℕ) : ℕ := braspBase m + 3 * n + 7 + idx

/-- Vector index for final-tile and last-column check `F`. -/
abbrev idxF (m n : ℕ) : ℕ := braspBase m + 3 * n + 7 + m

/-- Vector index for bottom-border check `E_bot`. -/
abbrev idxEbot (m n : ℕ) : ℕ := braspBase m + 3 * n + 8 + m

/-- Vector index for top-border check `E_top`. -/
abbrev idxEtop (m n : ℕ) : ℕ := braspBase m + 3 * n + 9 + m

/-- Vector index for left-border check `E_left`. -/
abbrev idxEleft (m n : ℕ) : ℕ := braspBase m + 3 * n + 10 + m

/-- Vector index for right-border check `E_right`. -/
abbrev idxEright (m n : ℕ) : ℕ := braspBase m + 3 * n + 11 + m

/-- Vector index for combined border check `E`. -/
abbrev idxE (m n : ℕ) : ℕ := braspBase m + 3 * n + 12 + m

/-- Vector index for vertical matching check `M_down`. -/
abbrev idxMdown (m n : ℕ) : ℕ := braspBase m + 3 * n + 13 + m

/-- Vector index for horizontal matching check `M_left`. -/
abbrev idxMleft (m n : ℕ) : ℕ := braspBase m + 3 * n + 14 + m

/-- Vector index for combined matching check `M`. -/
abbrev idxM (m n : ℕ) : ℕ := braspBase m + 3 * n + 15 + m

/-- Vector index for acceptance output `Y`. -/
abbrev idxY (m n : ℕ) : ℕ := braspBase m + 3 * n + 16 + m

/-- Tile-indicator disjunction at position `i`. -/
@[expose] def qTileExprI (m : ℕ) : BoolExpr :=
  BoolExpr.bigOr ((List.range m).map fun idx ↦ .var (3 + idx))

/-- Tile-indicator disjunction at position `j`. -/
@[expose] def qTileExprJ (m : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigOr ((List.range m).map fun idx ↦ .varJ (3 + idx))

/-- Counter-equality formula `C(i) = C(j)`. -/
@[expose] def eqCounterExpr (m n : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigAnd ((List.range n).map fun k ↦
    PairBoolExpr.iff (.varI (idxC m n k)) (.varJ (idxC m n k)))

/-- All-zero counter formula at position `i`. -/
@[expose] def allZeroExprI (m n : ℕ) : BoolExpr :=
  BoolExpr.bigAnd ((List.range n).map fun k ↦ .neg (.var (idxC m n k)))

/-- All-one counter formula at position `i`. -/
@[expose] def allOneExprI (m n : ℕ) : BoolExpr :=
  BoolExpr.bigAnd ((List.range n).map fun k ↦ .var (idxC m n k))

/-- All-zero counter formula at position `j`. -/
@[expose] def allZeroExprJ (m n : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigAnd ((List.range n).map fun k ↦ .neg (.varJ (idxC m n k)))

/-- Non-zero counter formula at position `i`. -/
@[expose] def anyOneExprI (m n : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigOr ((List.range n).map fun k ↦ .varI (idxC m n k))

/-- Binary increment formula `C(j) + 1 = C(i)`. -/
@[expose] def incCounterExpr (m n : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigOr ((List.range n).map fun k ↦
    .and
      (PairBoolExpr.bigAnd ((List.range k).map fun r ↦
        .and (.neg (.varI (idxC m n r))) (.varJ (idxC m n r))))
      (.and (.and (.varI (idxC m n k)) (.neg (.varJ (idxC m n k))))
        (PairBoolExpr.bigAnd ((List.range (n - (k + 1))).map fun d ↦
          PairBoolExpr.iff (.varI (idxC m n (k + 1 + d))) (.varJ (idxC m n (k + 1 + d)))))))

/-- Wrap-around formula `C(j) = 1^n ∧ C(i) = 0^n`. -/
@[expose] def wrapCounterExpr (m n : ℕ) : PairBoolExpr :=
  PairBoolExpr.bigAnd ((List.range n).map fun k ↦
    .and (.neg (.varI (idxC m n k))) (.varJ (idxC m n k)))

/-- Disjunction of `B_idx(i)` over tiles satisfying a Boolean predicate. -/
@[expose] def tilePropExprI (m n : ℕ) (T : List WangTile) (p : WangTile → Bool) : BoolExpr :=
  BoolExpr.bigOr (T.zipIdx.flatMap fun q ↦ if p q.1 then [.var (idxB m n q.2)] else [])

/-- Disjunction of `B_idx(i)` as a `PairBoolExpr` over tiles satisfying a Boolean predicate. -/
@[expose] def tilePropPairI (m n : ℕ) (T : List WangTile) (p : WangTile → Bool) : PairBoolExpr :=
  PairBoolExpr.bigOr (T.zipIdx.flatMap fun q ↦ if p q.1 then [.varI (idxB m n q.2)] else [])

/-- Disjunction of `B_idx(j)` as a `PairBoolExpr` over tiles satisfying a Boolean predicate. -/
@[expose] def tilePropPairJ (m n : ℕ) (T : List WangTile) (p : WangTile → Bool) : PairBoolExpr :=
  PairBoolExpr.bigOr (T.zipIdx.flatMap fun q ↦ if p q.1 then [.varJ (idxB m n q.2)] else [])

/-- Pairwise tile-matching disjunction over `T × T`. -/
@[expose] def tileMatchExpr (m n : ℕ) (T : List WangTile) (p : WangTile → WangTile → Bool) :
    PairBoolExpr :=
  PairBoolExpr.bigOr (T.zipIdx.flatMap fun t₁ ↦
    T.zipIdx.flatMap fun t₂ ↦
      if p t₁.1 t₂.1 then [.and (.varI (idxB m n t₁.2)) (.varJ (idxB m n t₂.2))] else [])

/-- Operation `A_T`. -/
@[expose] def braspOpAT (m : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost .top (qTileExprJ m) .bot

/-- Operations `A_C(0..n-1)`. -/
@[expose] def braspOpsAC (m n : ℕ) : List BRASPOp :=
  (List.range n).map fun k ↦
    if k = 0 then .attn .strictFuture .rightmost .top (.or (.varJ 0) (.varJ 1)) .bot
    else .attn .strictFuture .rightmost .top (.varJ (idxAC m (k - 1))) .bot

/-- Operations `A_H(0..n)`. -/
@[expose] def braspOpsAH (m n : ℕ) : List BRASPOp :=
  (List.range (n + 1)).map fun k ↦
    if k = 0 then .attn .strictFuture .rightmost .top (.varJ 2) .top
    else .attn .strictFuture .rightmost .top (.varJ (idxAH m n (k - 1))) .top

/-- Operation `A_enc`. -/
@[expose] def braspOpAenc (m n : ℕ) : BRASPOp :=
  .poswise (.and (BoolExpr.imp (.var 2) (.var (idxAT m)))
    (BoolExpr.imp (qTileExprI m)
      (.and (BoolExpr.bigAnd ((List.range n).map fun k ↦ .var (idxAC m k)))
        (.var (idxAH m n n)))))

/-- Operation `A`. -/
@[expose] def braspOpA (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost (.neg (.varJ (idxAenc m n))) .bot (.var (idxAenc m n))

/-- Operations `C(0..n-1)`. -/
@[expose] def braspOpsC (m n : ℕ) : List BRASPOp :=
  (List.range n).map fun k ↦
    if k = 0 then .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ 1) .bot
    else .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ (idxC m n (k - 1))) .bot

/-- Operation `C_+`. -/
@[expose] def braspOpCplus (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost (.varJ 2) (incCounterExpr m n) .bot

/-- Operation `C_{1→0}`. -/
@[expose] def braspOpCwrap (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost (.varJ 2) (wrapCounterExpr m n) (allZeroExprI m n)

/-- Operation `C_ok`. -/
@[expose] def braspOpCok (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost
    (.and (.varJ 2) (.neg (.or (.varJ (idxCwrap m n)) (.varJ (idxCplus m n)))))
    .bot (.or (.var (idxCwrap m n)) (.var (idxCplus m n)))

/-- Operations `B(0..m-1)`. -/
@[expose] def braspOpsB (m : ℕ) : List BRASPOp :=
  (List.range m).map fun idx ↦
    .attn .strictFuture .rightmost (qTileExprJ m) (.varJ (3 + idx)) .bot

/-- Operation `F`. -/
@[expose] def braspOpF (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .poswise (.and (.var 2)
    (.and (tilePropExprI m n inst.tiles (fun t ↦ decide (t = inst.finalTile)))
      (allOneExprI m n)))

/-- Operation `E_bot`. -/
@[expose] def braspOpEbot (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .attn .strictFuture .rightmost (.and (.varJ 2) (eqCounterExpr m n)) .top
    (tilePropExprI m n inst.tiles (fun t ↦ decide (t.bottom = 0)))

/-- Operation `E_top`. -/
@[expose] def braspOpEtop (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .attn .strictFuture .rightmost
    (.and (.varJ 2)
      (.or (tilePropPairJ m n inst.tiles (fun t ↦ decide (t.top ≠ 0))) (allZeroExprJ m n)))
    (.and (tilePropPairJ m n inst.tiles (fun t ↦ decide (t.top = 0)))
      (tilePropPairI m n inst.tiles (fun t ↦ decide (t.top = 0))))
    .bot

/-- Operation `E_left`. -/
@[expose] def braspOpEleft (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .poswise (BoolExpr.imp (allZeroExprI m n)
    (tilePropExprI m n inst.tiles (fun t ↦ decide (t.left = 0))))

/-- Operation `E_right`. -/
@[expose] def braspOpEright (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .poswise (BoolExpr.imp (allOneExprI m n)
    (tilePropExprI m n inst.tiles (fun t ↦ decide (t.right = 0))))

/-- Operation `E`. -/
@[expose] def braspOpE (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost
    (.and (.varJ 2) (.neg (.and (.varJ (idxEbot m n))
      (.and (.varJ (idxEleft m n)) (.varJ (idxEright m n))))))
    .bot (.and (.var (idxEbot m n)) (.and (.var (idxEtop m n))
      (.and (.var (idxEleft m n)) (.var (idxEright m n)))))

/-- Operation `M_down`. -/
@[expose] def braspOpMdown (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .attn .strictFuture .rightmost (.and (.varJ 2) (eqCounterExpr m n))
    (tileMatchExpr m n inst.tiles (fun t₁ t₂ ↦ decide (t₁.bottom = t₂.top))) .top

/-- Operation `M_left`. -/
@[expose] def braspOpMleft (inst : ExpTilingInstance) : BRASPOp :=
  let m := inst.tiles.length; let n := inst.n
  .attn .strictFuture .rightmost (.varJ 2)
    (PairBoolExpr.imp (anyOneExprI m n)
      (tileMatchExpr m n inst.tiles (fun t₁ t₂ ↦ decide (t₁.left = t₂.right)))) .top

/-- Operation `M`. -/
@[expose] def braspOpM (m n : ℕ) : BRASPOp :=
  .attn .strictFuture .rightmost
    (.and (.varJ 2) (.neg (.and (.varJ (idxMdown m n)) (.varJ (idxMleft m n)))))
    .bot (.and (.var (idxMdown m n)) (.var (idxMleft m n)))

/-- Operation `Y`. -/
@[expose] def braspOpY (m n : ℕ) : BRASPOp :=
  .poswise (.and (.var (idxA m n)) (.and (.var (idxCok m n))
    (.and (.var (idxF m n)) (.and (.var (idxE m n)) (.var (idxM m n))))))

/-- Operation list for `tilingToBRASP` on an instance `inst`. -/
@[expose] def tilingBRASPOps (inst : ExpTilingInstance) : List BRASPOp :=
  let n := inst.n; let m := inst.tiles.length
  [braspOpAT m] ++ braspOpsAC m n ++ braspOpsAH m n ++ [braspOpAenc m n, braspOpA m n] ++
    braspOpsC m n ++ [braspOpCplus m n, braspOpCwrap m n, braspOpCok m n] ++ braspOpsB m ++
    [braspOpF inst, braspOpEbot inst, braspOpEtop inst, braspOpEleft inst, braspOpEright inst,
      braspOpE m n, braspOpMdown inst, braspOpMleft inst, braspOpM m n, braspOpY m n]

/-- Polynomial-time reduction from `ExpTilingInstance` to `BRASPProgram` (Appendix A.1 of
`arXiv:2510.19315v3`). -/
@[expose] def tilingToBRASP (inst : ExpTilingInstance) : BRASPProgram :=
  if decide (0 < inst.n) && decide (inst.finalTile ∈ inst.tiles) then
    ⟨inst.tiles.length + 3, tilingBRASPOps inst, idxY inst.tiles.length inst.n, .last⟩
  else
    emptyBRASP

/-- Length of `tilingBRASPOps inst`. -/
theorem length_tilingBRASPOps (inst : ExpTilingInstance) :
    (tilingBRASPOps inst).length = 3 * inst.n + inst.tiles.length + 17 := by
  unfold tilingBRASPOps braspOpsAC braspOpsAH braspOpsC braspOpsB
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_range]
  omega

/-! ### Public API Lemmas for `emptyBRASP`, `tilingToBRASP`, and Expression Builders -/

/-- `emptyBRASP` is well-formed. -/
theorem wellFormed_emptyBRASP : emptyBRASP.WellFormed := by
  refine ⟨by decide, fun k hk ↦ ?_, by decide⟩
  have hk0 : k = 0 := by simp [emptyBRASP] at hk; omega
  subst hk0; trivial

/-- `emptyBRASP` accepts no words. -/
theorem not_mem_language_emptyBRASP (w : List (Fin emptyBRASP.alphSize)) :
    w ∉ emptyBRASP.language := by
  rintro ⟨hL, hacc⟩
  have hval := getD_evalVecs_poswise emptyBRASP wellFormed_emptyBRASP w (k := 0)
    (i := (OutputPos.last.index w.length hL).val) (by simp [emptyBRASP])
    (OutputPos.last.index w.length hL).isLt (e := .bot) rfl
  simp only [emptyBRASP, BoolExpr.eval_bot] at hval hacc
  rw [hval] at hacc
  exact absurd hacc (by decide)

/-- Explicit program produced by `tilingToBRASP` on valid tiling instances. -/
theorem tilingToBRASP_of_valid (inst : ExpTilingInstance)
    (hn : 0 < inst.n) (hfin : inst.finalTile ∈ inst.tiles) :
    tilingToBRASP inst =
      ⟨inst.tiles.length + 3, tilingBRASPOps inst, idxY inst.tiles.length inst.n, .last⟩ := by
  unfold tilingToBRASP
  simp [hn, hfin]

/-- On invalid instances, `tilingToBRASP` collapses to `emptyBRASP`. -/
theorem tilingToBRASP_of_invalid (inst : ExpTilingInstance)
    (h : ¬(0 < inst.n ∧ inst.finalTile ∈ inst.tiles)) :
    tilingToBRASP inst = emptyBRASP := by
  have hcond : (decide (0 < inst.n) && decide (inst.finalTile ∈ inst.tiles)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact h hc
  unfold tilingToBRASP
  simp [hcond]

/-- Semantic evaluation of `qTileExprI m`. -/
theorem eval_qTileExprI_eq_true (m : ℕ) (ρ : ℕ → Bool) :
    (qTileExprI m).eval ρ = true ↔ ∃ idx < m, ρ (3 + idx) = true := by
  unfold qTileExprI
  simp only [BoolExpr.eval_bigOr, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    BoolExpr.eval_var]

/-- Semantic evaluation of `qTileExprJ m`. -/
theorem eval_qTileExprJ_eq_true (m : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (qTileExprJ m).eval ρ₁ ρ₂ = true ↔ ∃ idx < m, ρ₂ (3 + idx) = true := by
  unfold qTileExprJ
  simp only [PairBoolExpr.eval_bigOr, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    PairBoolExpr.eval_varJ]

/-- Semantic evaluation of `allZeroExprI m n`. -/
theorem eval_allZeroExprI_eq_true (m n : ℕ) (ρ : ℕ → Bool) :
    (allZeroExprI m n).eval ρ = true ↔ ∀ k < n, ρ (idxC m n k) = false := by
  unfold allZeroExprI
  simp only [BoolExpr.eval_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, BoolExpr.eval_neg, BoolExpr.eval_var, Bool.not_eq_true']

/-- Semantic evaluation of `allOneExprI m n`. -/
theorem eval_allOneExprI_eq_true (m n : ℕ) (ρ : ℕ → Bool) :
    (allOneExprI m n).eval ρ = true ↔ ∀ k < n, ρ (idxC m n k) = true := by
  unfold allOneExprI
  simp only [BoolExpr.eval_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, BoolExpr.eval_var]

/-- Semantic evaluation of `allZeroExprJ m n`. -/
theorem eval_allZeroExprJ_eq_true (m n : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (allZeroExprJ m n).eval ρ₁ ρ₂ = true ↔ ∀ k < n, ρ₂ (idxC m n k) = false := by
  unfold allZeroExprJ
  simp only [PairBoolExpr.eval_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, PairBoolExpr.eval_neg, PairBoolExpr.eval_varJ,
    Bool.not_eq_true']

/-- Semantic evaluation of `anyOneExprI m n`. -/
theorem eval_anyOneExprI_eq_true (m n : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (anyOneExprI m n).eval ρ₁ ρ₂ = true ↔ ∃ k < n, ρ₁ (idxC m n k) = true := by
  unfold anyOneExprI
  simp only [PairBoolExpr.eval_bigOr, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    PairBoolExpr.eval_varI]

/-- Semantic evaluation of `eqCounterExpr m n`. -/
theorem eval_eqCounterExpr_eq_true (m n : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (eqCounterExpr m n).eval ρ₁ ρ₂ = true ↔ ∀ k < n, ρ₁ (idxC m n k) = ρ₂ (idxC m n k) := by
  unfold eqCounterExpr
  simp only [PairBoolExpr.eval_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, PairBoolExpr.eval_iff, PairBoolExpr.eval_varI,
    PairBoolExpr.eval_varJ]

/-- Semantic evaluation of `incCounterExpr m n`. -/
theorem eval_incCounterExpr_eq_true (m n : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (incCounterExpr m n).eval ρ₁ ρ₂ = true ↔
      ∃ k < n,
        (∀ r < k, ρ₁ (idxC m n r) = false ∧ ρ₂ (idxC m n r) = true) ∧
        (ρ₁ (idxC m n k) = true ∧ ρ₂ (idxC m n k) = false) ∧
        (∀ d < n - (k + 1), ρ₁ (idxC m n (k + 1 + d)) = ρ₂ (idxC m n (k + 1 + d))) := by
  unfold incCounterExpr
  simp only [PairBoolExpr.eval_bigOr, PairBoolExpr.eval_bigAnd, PairBoolExpr.eval_and,
    PairBoolExpr.eval_neg, PairBoolExpr.eval_varI, PairBoolExpr.eval_varJ,
    PairBoolExpr.eval_iff, Bool.and_eq_true, Bool.not_eq_true', List.mem_map,
    List.mem_range, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Semantic evaluation of `wrapCounterExpr m n`. -/
theorem eval_wrapCounterExpr_eq_true (m n : ℕ) (ρ₁ ρ₂ : ℕ → Bool) :
    (wrapCounterExpr m n).eval ρ₁ ρ₂ = true ↔
      ∀ k < n, ρ₁ (idxC m n k) = false ∧ ρ₂ (idxC m n k) = true := by
  unfold wrapCounterExpr
  simp only [PairBoolExpr.eval_bigAnd, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, PairBoolExpr.eval_and, PairBoolExpr.eval_neg,
    PairBoolExpr.eval_varI, PairBoolExpr.eval_varJ, Bool.and_eq_true, Bool.not_eq_true']

private theorem mem_tileProp_flatMap_iff {α : Type*} (T : List WangTile) (p : WangTile → Bool)
    (f : ℕ → α) (e : α) :
    e ∈ (T.zipIdx.flatMap fun q ↦ if p q.1 then [f q.2] else []) ↔
      ∃ idx, ∃ h : idx < T.length, p (T[idx]'h) = true ∧ f idx = e := by
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨t, idx⟩, hget, he'⟩
    split_ifs at he' with hp
    · simp only [List.mem_singleton] at he'
      obtain ⟨hidx, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget)
      exact ⟨idx, hidx, hp, he'.symm⟩
    · simp at he'
  · rintro ⟨idx, hidx, hp, rfl⟩
    exact ⟨(T[idx]'hidx, idx), by simp [List.getElem?_eq_getElem hidx], by simp [hp]⟩

/-- Semantic evaluation of `tilePropExprI m n T p`. -/
theorem eval_tilePropExprI_eq_true (m n : ℕ) (T : List WangTile) (p : WangTile → Bool)
    (ρ : ℕ → Bool) :
    (tilePropExprI m n T p).eval ρ = true ↔
      ∃ idx, ∃ h : idx < T.length, p (T[idx]'h) = true ∧ ρ (idxB m n idx) = true := by
  unfold tilePropExprI
  rw [BoolExpr.eval_bigOr]
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨idx, hidx, hp, rfl⟩ :=
      (mem_tileProp_flatMap_iff T p (fun k ↦ .var (idxB m n k)) e).mp he
    exact ⟨idx, hidx, hp, hval⟩
  · rintro ⟨idx, hidx, hp, hρ⟩
    exact ⟨BoolExpr.var (idxB m n idx),
      (mem_tileProp_flatMap_iff T p (fun k ↦ BoolExpr.var (idxB m n k)) _).mpr
        ⟨idx, hidx, hp, rfl⟩, hρ⟩

/-- Semantic evaluation of `tilePropPairI m n T p`. -/
theorem eval_tilePropPairI_eq_true (m n : ℕ) (T : List WangTile) (p : WangTile → Bool)
    (ρ₁ ρ₂ : ℕ → Bool) :
    (tilePropPairI m n T p).eval ρ₁ ρ₂ = true ↔
      ∃ idx, ∃ h : idx < T.length, p (T[idx]'h) = true ∧ ρ₁ (idxB m n idx) = true := by
  unfold tilePropPairI
  rw [PairBoolExpr.eval_bigOr]
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨idx, hidx, hp, rfl⟩ :=
      (mem_tileProp_flatMap_iff T p (fun k ↦ PairBoolExpr.varI (idxB m n k)) e).mp he
    exact ⟨idx, hidx, hp, hval⟩
  · rintro ⟨idx, hidx, hp, hρ⟩
    exact ⟨PairBoolExpr.varI (idxB m n idx),
      (mem_tileProp_flatMap_iff T p (fun k ↦ PairBoolExpr.varI (idxB m n k)) _).mpr
        ⟨idx, hidx, hp, rfl⟩, hρ⟩

/-- Semantic evaluation of `tilePropPairJ m n T p`. -/
theorem eval_tilePropPairJ_eq_true (m n : ℕ) (T : List WangTile) (p : WangTile → Bool)
    (ρ₁ ρ₂ : ℕ → Bool) :
    (tilePropPairJ m n T p).eval ρ₁ ρ₂ = true ↔
      ∃ idx, ∃ h : idx < T.length, p (T[idx]'h) = true ∧ ρ₂ (idxB m n idx) = true := by
  unfold tilePropPairJ
  rw [PairBoolExpr.eval_bigOr]
  constructor
  · rintro ⟨e, he, hval⟩
    obtain ⟨idx, hidx, hp, rfl⟩ :=
      (mem_tileProp_flatMap_iff T p (fun k ↦ PairBoolExpr.varJ (idxB m n k)) e).mp he
    exact ⟨idx, hidx, hp, hval⟩
  · rintro ⟨idx, hidx, hp, hρ⟩
    exact ⟨PairBoolExpr.varJ (idxB m n idx),
      (mem_tileProp_flatMap_iff T p (fun k ↦ PairBoolExpr.varJ (idxB m n k)) _).mpr
        ⟨idx, hidx, hp, rfl⟩, hρ⟩

/-- Semantic evaluation of `tileMatchExpr m n T p`. -/
theorem eval_tileMatchExpr_eq_true (m n : ℕ) (T : List WangTile) (p : WangTile → WangTile → Bool)
    (ρ₁ ρ₂ : ℕ → Bool) :
    (tileMatchExpr m n T p).eval ρ₁ ρ₂ = true ↔
      ∃ idx₁, ∃ h₁ : idx₁ < T.length, ∃ idx₂, ∃ h₂ : idx₂ < T.length,
        p (T[idx₁]'h₁) (T[idx₂]'h₂) = true ∧
        ρ₁ (idxB m n idx₁) = true ∧ ρ₂ (idxB m n idx₂) = true := by
  unfold tileMatchExpr
  rw [PairBoolExpr.eval_bigOr]
  constructor
  · rintro ⟨e, he, hval⟩
    simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at he
    obtain ⟨⟨t₁, idx₁⟩, hget₁, ⟨t₂, idx₂⟩, hget₂, he'⟩ := he
    split_ifs at he' with hp
    · simp only [List.mem_singleton] at he'; subst he'
      obtain ⟨hidx₁, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget₁)
      obtain ⟨hidx₂, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hget₂)
      simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_varI, PairBoolExpr.eval_varJ,
        Bool.and_eq_true] at hval
      exact ⟨idx₁, hidx₁, idx₂, hidx₂, hp, hval.1, hval.2⟩
    · simp at he'
  · rintro ⟨idx₁, h₁, idx₂, h₂, hp, hρ₁, hρ₂⟩
    refine ⟨.and (.varI (idxB m n idx₁)) (.varJ (idxB m n idx₂)), ?_, by simp [hρ₁, hρ₂]⟩
    simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
    exact ⟨(T[idx₁]'h₁, idx₁), by simp [List.getElem?_eq_getElem h₁],
      (T[idx₂]'h₂, idx₂), by simp [List.getElem?_eq_getElem h₂], by simp [hp]⟩

/-! ### Exact Indexing & Well-Formedness of `tilingBRASPOps` -/

private theorem getElem_append_seg {α : Type*} (l₁ l₂ : List α) {k : ℕ}
    (h1 : l₁.length ≤ k) (hk : k < (l₁ ++ l₂).length) :
    (l₁ ++ l₂)[k]'hk = l₂[k - l₁.length]'(by simp at hk; omega) :=
  List.getElem_append_right h1

/-- Exact lookup formulas for all operations in `tilingBRASPOps inst`. -/
theorem tilingBRASPOps_getElem_AT (inst : ExpTilingInstance) :
    (tilingBRASPOps inst)[0]'(by rw [length_tilingBRASPOps]; omega) =
      braspOpAT inst.tiles.length := rfl

/-- Exact lookup for `A_C(k)`. -/
theorem tilingBRASPOps_getElem_AC (inst : ExpTilingInstance) {k : ℕ} (hk : k < inst.n) :
    (tilingBRASPOps inst)[1 + k]'(by rw [length_tilingBRASPOps]; omega) =
      if k = 0 then .attn .strictFuture .rightmost .top (.or (.varJ 0) (.varJ 1)) .bot
      else .attn .strictFuture .rightmost .top (.varJ (idxAC inst.tiles.length (k - 1))) .bot := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp)]
  simp

/-- Exact lookup for `A_H(k)`. -/
theorem tilingBRASPOps_getElem_AH (inst : ExpTilingInstance) {k : ℕ} (hk : k < inst.n + 1) :
    (tilingBRASPOps inst)[1 + inst.n + k]'(by rw [length_tilingBRASPOps]; omega) =
      if k = 0 then .attn .strictFuture .rightmost .top (.varJ 2) .top
      else .attn .strictFuture .rightmost .top
        (.varJ (idxAH inst.tiles.length inst.n (k - 1))) .top := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  have hk' : 1 + inst.n + k - (1 + inst.n) = k := by omega
  simp [hk']

/-- Exact lookup for `A_enc`. -/
theorem tilingBRASPOps_getElem_Aenc (inst : ExpTilingInstance) :
    (tilingBRASPOps inst)[2 * inst.n + 2]'(by rw [length_tilingBRASPOps]; omega) =
      braspOpAenc inst.tiles.length inst.n := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  have h0 : 2 * inst.n + 2 - (1 + inst.n + (inst.n + 1)) = 0 := by omega
  simp [h0]

/-- Exact lookup for `A`. -/
theorem tilingBRASPOps_getElem_A (inst : ExpTilingInstance) :
    (tilingBRASPOps inst)[2 * inst.n + 3]'(by rw [length_tilingBRASPOps]; omega) =
      braspOpA inst.tiles.length inst.n := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_range]
  have h1 : 2 * inst.n + 3 - (1 + inst.n + (inst.n + 1)) = 1 := by omega
  simp [h1]

/-- Exact lookup for `C(k)`. -/
theorem tilingBRASPOps_getElem_C (inst : ExpTilingInstance) {k : ℕ} (hk : k < inst.n) :
    (tilingBRASPOps inst)[2 * inst.n + 4 + k]'(by rw [length_tilingBRASPOps]; omega) =
      if k = 0 then .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ 1) .bot
      else .attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1))
        (.varJ (idxC inst.tiles.length inst.n (k - 1))) .bot := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  have hk' : 2 * inst.n + 4 + k - (1 + inst.n + (inst.n + 1) + 2) = k := by omega
  simp [hk']

/-- Exact lookup for `C_+`, `C_{1→0}`, and `C_ok`. -/
theorem tilingBRASPOps_getElem_Cchk (inst : ExpTilingInstance) {o : ℕ} (ho : o < 3) :
    (tilingBRASPOps inst)[3 * inst.n + 4 + o]'(by rw [length_tilingBRASPOps]; omega) =
      ([braspOpCplus inst.tiles.length inst.n,
        braspOpCwrap inst.tiles.length inst.n,
        braspOpCok inst.tiles.length inst.n])[o]'ho := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  have ho' : 3 * inst.n + 4 + o - (1 + inst.n + (inst.n + 1) + 2 + inst.n) = o := by omega
  simp [ho']

/-- Exact lookup for `B(idx)`. -/
theorem tilingBRASPOps_getElem_B (inst : ExpTilingInstance) {idx : ℕ}
    (hidx : idx < inst.tiles.length) :
    (tilingBRASPOps inst)[3 * inst.n + 7 + idx]'(by rw [length_tilingBRASPOps]; omega) =
      .attn .strictFuture .rightmost (qTileExprJ inst.tiles.length) (.varJ (3 + idx)) .bot := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  have hi' : 3 * inst.n + 7 + idx - (1 + inst.n + (inst.n + 1) + 2 + inst.n + 3) = idx := by omega
  simp [hi']

/-- Exact lookup for the final 10 operations `F, E_bot, E_top, E_left, E_right, E, M_down,
M_left, M, Y`. -/
theorem tilingBRASPOps_getElem_tail (inst : ExpTilingInstance) {o : ℕ} (ho : o < 10) :
    (tilingBRASPOps inst)[3 * inst.n + 7 + inst.tiles.length + o]'(by
        rw [length_tilingBRASPOps]; omega) =
      ([braspOpF inst, braspOpEbot inst, braspOpEtop inst, braspOpEleft inst, braspOpEright inst,
        braspOpE inst.tiles.length inst.n, braspOpMdown inst, braspOpMleft inst,
        braspOpM inst.tiles.length inst.n, braspOpY inst.tiles.length inst.n])[o]'ho := by
  simp only [tilingBRASPOps, braspOpsAC, braspOpsAH, braspOpsC, braspOpsB]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  have ho' :
      3 * inst.n + 7 + inst.tiles.length + o -
        (1 + inst.n + (inst.n + 1) + 2 + inst.n + 3 + inst.tiles.length) = o := by omega
  simp [ho']

private theorem boundedBy_tilePropExprI (m n : ℕ) (T : List WangTile) (hm : T.length = m)
    (p : WangTile → Bool) {b : ℕ} (hb : ∀ idx < m, idxB m n idx < b) :
    (tilePropExprI m n T p).BoundedBy b := by
  refine BoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at he
  obtain ⟨⟨t, idx⟩, hget, he'⟩ := he
  split_ifs at he' with hp
  · simp only [List.mem_singleton] at he'; subst he'
    exact hb idx (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp (by simpa using hget)).1)
  · simp at he'

private theorem boundedBy_tilePropPairI (m n : ℕ) (T : List WangTile) (hm : T.length = m)
    (p : WangTile → Bool) {b : ℕ} (hb : ∀ idx < m, idxB m n idx < b) :
    (tilePropPairI m n T p).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at he
  obtain ⟨⟨t, idx⟩, hget, he'⟩ := he
  split_ifs at he' with hp
  · simp only [List.mem_singleton] at he'; subst he'
    exact hb idx (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp (by simpa using hget)).1)
  · simp at he'

private theorem boundedBy_tilePropPairJ (m n : ℕ) (T : List WangTile) (hm : T.length = m)
    (p : WangTile → Bool) {b : ℕ} (hb : ∀ idx < m, idxB m n idx < b) :
    (tilePropPairJ m n T p).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at he
  obtain ⟨⟨t, idx⟩, hget, he'⟩ := he
  split_ifs at he' with hp
  · simp only [List.mem_singleton] at he'; subst he'
    exact hb idx (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp (by simpa using hget)).1)
  · simp at he'

private theorem boundedBy_tileMatchExpr (m n : ℕ) (T : List WangTile) (hm : T.length = m)
    (p : WangTile → WangTile → Bool) {b : ℕ} (hb : ∀ idx < m, idxB m n idx < b) :
    (tileMatchExpr m n T p).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?] at he
  obtain ⟨⟨t₁, idx₁⟩, hget₁, ⟨t₂, idx₂⟩, hget₂, he'⟩ := he
  split_ifs at he' with hp
  · simp only [List.mem_singleton] at he'; subst he'
    exact ⟨hb idx₁ (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp (by simpa using hget₁)).1),
      hb idx₂ (by rw [← hm]; exact (List.getElem?_eq_some_iff.mp (by simpa using hget₂)).1)⟩
  · simp at he'

private theorem boundedBy_qTileExprI {m b : ℕ} (hb : m + 3 ≤ b) :
    (qTileExprI m).BoundedBy b := by
  refine BoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨idx, hidx, rfl⟩ := he; change 3 + idx < b; omega

private theorem boundedBy_qTileExprJ {m b : ℕ} (hb : m + 3 ≤ b) :
    (qTileExprJ m).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨idx, hidx, rfl⟩ := he; change 3 + idx < b; omega

private theorem boundedBy_eqCounterExpr {m n b : ℕ} (hb : idxCplus m n ≤ b) :
    (eqCounterExpr m n).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigAnd fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (change idxC m n r < b; simp only [idxC, idxCplus, braspBase] at hb ⊢; omega)

private theorem boundedBy_allZeroExprI {m n b : ℕ} (hb : idxCplus m n ≤ b) :
    (allZeroExprI m n).BoundedBy b := by
  refine BoolExpr.boundedBy_bigAnd fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  change idxC m n r < b; simp only [idxC, idxCplus, braspBase] at hb ⊢; omega

private theorem boundedBy_allOneExprI {m n b : ℕ} (hb : idxCplus m n ≤ b) :
    (allOneExprI m n).BoundedBy b := by
  refine BoolExpr.boundedBy_bigAnd fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  change idxC m n r < b; simp only [idxC, idxCplus, braspBase] at hb ⊢; omega

private theorem boundedBy_allZeroExprJ {m n b : ℕ} (hb : idxCplus m n ≤ b) :
    (allZeroExprJ m n).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigAnd fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  change idxC m n r < b; simp only [idxC, idxCplus, braspBase] at hb ⊢; omega

private theorem boundedBy_anyOneExprI {m n b : ℕ} (hb : idxCplus m n ≤ b) :
    (anyOneExprI m n).BoundedBy b := by
  refine PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  change idxC m n r < b; simp only [idxC, idxCplus, braspBase] at hb ⊢; omega

/-- Every B-RASP program constructed by `tilingToBRASP` is well-formed. -/
theorem wellFormed_tilingToBRASP (inst : ExpTilingInstance) :
    (tilingToBRASP inst).WellFormed := by
  unfold tilingToBRASP
  split_ifs with hvalid
  · refine ⟨by dsimp only; omega, ?_, ?_⟩
    · intro k hk
      dsimp only at hk ⊢
      set n := inst.n; set m := inst.tiles.length
      have hlen : (tilingBRASPOps inst).length = 3 * n + m + 17 := length_tilingBRASPOps inst
      by_cases h0 : k = 0
      · subst h0; rw [tilingBRASPOps_getElem_AT]
        exact ⟨trivial, boundedBy_qTileExprJ (by omega), trivial⟩
      · by_cases h1 : k < 1 + n
        · rw [show (tilingBRASPOps inst)[k] = (tilingBRASPOps inst)[1 + (k - 1)]'(by omega) by
              congr 1; omega, tilingBRASPOps_getElem_AC inst (by omega)]
          split_ifs
          · refine ⟨trivial, ⟨?_, ?_⟩, trivial⟩ <;> (simp only [PairBoolExpr.boundedBy_varJ]; omega)
          · exact ⟨trivial, by simp [idxAC, braspBase]; omega, trivial⟩
        · by_cases h2 : k < 2 + 2 * n
          · rw [show (tilingBRASPOps inst)[k] =
                (tilingBRASPOps inst)[1 + n + (k - (1 + n))]'(by omega) by congr 1; omega,
              tilingBRASPOps_getElem_AH inst (by omega)]
            split_ifs
            · exact ⟨trivial, by simp; omega, trivial⟩
            · exact ⟨trivial, by simp [idxAH, braspBase]; omega, trivial⟩
          · by_cases h3 : k = 2 * n + 2
            · subst h3; rw [tilingBRASPOps_getElem_Aenc]
              refine ⟨⟨by simp; omega,
                by simp [idxAT, braspBase]; omega⟩,
                boundedBy_qTileExprI (by omega),
                ⟨?_, by simp [idxAH, braspBase]; omega⟩⟩
              refine BoolExpr.boundedBy_bigAnd fun e he ↦ ?_
              simp only [List.mem_map, List.mem_range] at he
              obtain ⟨r, hr, rfl⟩ := he; simp [idxAC, braspBase]; omega
            · by_cases h4 : k = 2 * n + 3
              · subst h4; rw [tilingBRASPOps_getElem_A]
                exact ⟨by simp [idxAenc, braspBase]; omega, trivial,
                  by simp [idxAenc, braspBase]; omega⟩
              · by_cases h5 : k < 3 * n + 4
                · rw [show (tilingBRASPOps inst)[k] =
                      (tilingBRASPOps inst)[2 * n + 4 + (k - (2 * n + 4))]'(by omega) by
                        congr 1; omega, tilingBRASPOps_getElem_C inst (by omega)]
                  split_ifs
                  · refine ⟨⟨?_, ?_⟩, ?_, trivial⟩ <;>
                      (simp only [PairBoolExpr.boundedBy_varJ]; omega)
                  · refine ⟨⟨?_, ?_⟩, ?_, trivial⟩
                    · simp only [PairBoolExpr.boundedBy_varJ]; omega
                    · simp only [PairBoolExpr.boundedBy_varJ]; omega
                    · simp [idxC, braspBase]; omega
                · by_cases h6 : k < 3 * n + 7
                  · set o := k - (3 * n + 4) with ho_eq
                    have ho : o < 3 := by omega
                    rw [show (tilingBRASPOps inst)[k] =
                        (tilingBRASPOps inst)[3 * n + 4 + o]'(by omega) by congr 1; omega,
                      tilingBRASPOps_getElem_Cchk inst ho]
                    interval_cases o
                    · refine ⟨by simp; omega,
                        PairBoolExpr.boundedBy_bigOr fun e he ↦ ?_, trivial⟩
                      simp only [List.mem_map, List.mem_range] at he
                      obtain ⟨j, hj, rfl⟩ := he
                      refine ⟨PairBoolExpr.boundedBy_bigAnd fun e' he' ↦ ?_,
                        ⟨⟨by simp [idxC, braspBase]; omega,
                          by simp [idxC, braspBase]; omega⟩,
                        PairBoolExpr.boundedBy_bigAnd fun e' he' ↦ ?_⟩⟩
                      · simp only [List.mem_map, List.mem_range] at he'
                        obtain ⟨r, hr, rfl⟩ := he'
                        exact ⟨by simp [idxC, braspBase]; omega,
                          by simp [idxC, braspBase]; omega⟩
                      · simp only [List.mem_map, List.mem_range] at he'
                        obtain ⟨d, hd, rfl⟩ := he'
                        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
                          (simp [idxC, braspBase]; omega)
                    · refine ⟨by simp; omega,
                        PairBoolExpr.boundedBy_bigAnd fun e he ↦ ?_,
                        boundedBy_allZeroExprI (by simp [idxCplus, braspBase]; omega)⟩
                      simp only [List.mem_map, List.mem_range] at he
                      obtain ⟨r, hr, rfl⟩ := he
                      exact ⟨by simp [idxC, braspBase]; omega,
                        by simp [idxC, braspBase]; omega⟩
                    · dsimp [braspOpCok, idxCwrap, idxCplus, braspBase]
                      refine ⟨⟨?_, ?_, ?_⟩, trivial, ?_, ?_⟩ <;> (simp; omega)
                  · by_cases h7 : k < 3 * n + 7 + m
                    · rw [show (tilingBRASPOps inst)[k] =
                          (tilingBRASPOps inst)[3 * n + 7 + (k - (3 * n + 7))]'(by omega) by
                            congr 1; omega, tilingBRASPOps_getElem_B inst (by omega)]
                      exact ⟨boundedBy_qTileExprJ (by omega),
                        by simp; omega, trivial⟩
                    · set o := k - (3 * n + 7 + m) with ho_eq
                      have ho : o < 10 := by omega
                      rw [show (tilingBRASPOps inst)[k] =
                          (tilingBRASPOps inst)[3 * n + 7 + m + o]'(by omega) by congr 1; omega,
                        tilingBRASPOps_getElem_tail inst ho]
                      have hB : ∀ idx < m, idxB m n idx < m + 3 + k :=
                        fun idx hidx ↦ by simp [idxB, braspBase]; omega
                      have hCp : idxCplus m n ≤ m + 3 + k := by
                        simp [idxCplus, braspBase]; omega
                      interval_cases o
                      · exact ⟨by simp; omega,
                          boundedBy_tilePropExprI m n inst.tiles rfl _ hB,
                          boundedBy_allOneExprI hCp⟩
                      · exact ⟨⟨by simp; omega,
                            boundedBy_eqCounterExpr hCp⟩, trivial,
                          boundedBy_tilePropExprI m n inst.tiles rfl _ hB⟩
                      · exact ⟨⟨by simp; omega,
                            ⟨boundedBy_tilePropPairJ m n inst.tiles rfl _ hB,
                             boundedBy_allZeroExprJ hCp⟩⟩,
                          ⟨boundedBy_tilePropPairJ m n inst.tiles rfl _ hB,
                            boundedBy_tilePropPairI m n inst.tiles rfl _ hB⟩, trivial⟩
                      · exact ⟨boundedBy_allZeroExprI hCp,
                          boundedBy_tilePropExprI m n inst.tiles rfl _ hB⟩
                      · exact ⟨boundedBy_allOneExprI hCp,
                          boundedBy_tilePropExprI m n inst.tiles rfl _ hB⟩
                      · dsimp [braspOpE, idxEbot, idxEtop, idxEleft, idxEright, braspBase]
                        refine ⟨⟨?_, ?_, ?_, ?_⟩, trivial, ?_, ?_, ?_, ?_⟩ <;> (simp; omega)
                      · exact ⟨⟨by simp; omega,
                            boundedBy_eqCounterExpr hCp⟩,
                          boundedBy_tileMatchExpr m n inst.tiles rfl _ hB, trivial⟩
                      · exact ⟨by simp; omega,
                          ⟨boundedBy_anyOneExprI hCp,
                           boundedBy_tileMatchExpr m n inst.tiles rfl _ hB⟩, trivial⟩
                      · dsimp [braspOpM, idxMdown, idxMleft, braspBase]
                        refine ⟨⟨?_, ?_, ?_⟩, trivial, ?_, ?_⟩ <;> (simp; omega)
                      · dsimp [braspOpY, idxA, idxCok, idxF, idxE, idxM, braspBase]
                        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp; omega)
    · dsimp only; rw [length_tilingBRASPOps]; simp [idxY, braspBase]; omega
  · refine ⟨by decide, fun k hk ↦ ?_, by decide⟩
    have hk0 : k = 0 := by simp [emptyBRASP] at hk; omega
    subst hk0; trivial

/-! ### Polynomial-Time Computability of `tilingToBRASP` -/

private theorem pt_inst_n :
    ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.n) encExpTilingInstance encUnary := by
  have hunpack : ComputableInPolyTime (fun I : ExpTilingInstance ↦ (I.n, (I.tiles, I.finalTile)))
      encExpTilingInstance (encPair encUnary (encPair (encList encWangTile) encWangTile)) :=
    ComputableInPolyTime.of_eq fun I ↦ by simp [encExpTilingInstance_apply]
  exact comp_of_fun_eq (ComputableInPolyTime.fst encUnary _) hunpack fun _ ↦ rfl

private theorem pt_inst_tiles :
    ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles)
      encExpTilingInstance (encList encWangTile) := by
  have hunpack : ComputableInPolyTime (fun I : ExpTilingInstance ↦ (I.n, (I.tiles, I.finalTile)))
      encExpTilingInstance (encPair encUnary (encPair (encList encWangTile) encWangTile)) :=
    ComputableInPolyTime.of_eq fun I ↦ by simp [encExpTilingInstance_apply]
  have hsnd := comp_of_fun_eq (ComputableInPolyTime.snd encUnary _) hunpack fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.fst (encList encWangTile) encWangTile) hsnd
    fun _ ↦ rfl

private theorem pt_inst_finalTile :
    ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.finalTile)
      encExpTilingInstance encWangTile := by
  have hunpack : ComputableInPolyTime (fun I : ExpTilingInstance ↦ (I.n, (I.tiles, I.finalTile)))
      encExpTilingInstance (encPair encUnary (encPair (encList encWangTile) encWangTile)) :=
    ComputableInPolyTime.of_eq fun I ↦ by simp [encExpTilingInstance_apply]
  have hsnd := comp_of_fun_eq (ComputableInPolyTime.snd encUnary _) hunpack fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.snd (encList encWangTile) encWangTile) hsnd
    fun _ ↦ rfl

private theorem pt_inst_m :
    ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.length)
      encExpTilingInstance encUnary :=
  comp_of_fun_eq (ComputableInPolyTime.length encWangTile) pt_inst_tiles fun _ ↦ rfl

private theorem pt_tile_fields :
    ComputableInPolyTime (fun t : WangTile ↦ t.top) encWangTile encNat ∧
    ComputableInPolyTime (fun t : WangTile ↦ t.bottom) encWangTile encNat ∧
    ComputableInPolyTime (fun t : WangTile ↦ t.left) encWangTile encNat ∧
    ComputableInPolyTime (fun t : WangTile ↦ t.right) encWangTile encNat := by
  have hu : ComputableInPolyTime (fun t : WangTile ↦ (t.top, (t.bottom, (t.left, t.right))))
      encWangTile (encPair encNat (encPair encNat (encPair encNat encNat))) :=
    ComputableInPolyTime.of_eq fun t ↦ by
      simp [encWangTile_apply, WangTile.equivProd]
  have h1 := comp_of_fun_eq (ComputableInPolyTime.fst encNat _) hu fun _ ↦ rfl
  have hr1 := comp_of_fun_eq (ComputableInPolyTime.snd encNat _) hu fun _ ↦ rfl
  have h2 := comp_of_fun_eq (ComputableInPolyTime.fst encNat _) hr1 fun _ ↦ rfl
  have hr2 := comp_of_fun_eq (ComputableInPolyTime.snd encNat _) hr1 fun _ ↦ rfl
  have h3 := comp_of_fun_eq (ComputableInPolyTime.fst encNat encNat) hr2 fun _ ↦ rfl
  have h4 := comp_of_fun_eq (ComputableInPolyTime.snd encNat encNat) hr2 fun _ ↦ rfl
  exact ⟨h1, h2, h3, h4⟩

private theorem pt_tileProp_helper {p : ExpTilingInstance → WangTile → Bool}
    (hp : ComputableInPolyTime (fun x : ExpTilingInstance × WangTile ↦ p x.1 x.2)
      (encPair encExpTilingInstance encWangTile) encBool) :
    ComputableInPolyTime (fun I ↦ tilePropExprI I.tiles.length I.n I.tiles (p I))
      encExpTilingInstance encBoolExpr ∧
    ComputableInPolyTime (fun I ↦ tilePropPairI I.tiles.length I.n I.tiles (p I))
      encExpTilingInstance encPairBoolExpr ∧
    ComputableInPolyTime (fun I ↦ tilePropPairJ I.tiles.length I.n I.tiles (p I))
      encExpTilingInstance encPairBoolExpr := by
  let encZI := encPair encWangTile encUnary
  have hzi : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.zipIdx)
      encExpTilingInstance (encList encZI) :=
    comp_of_fun_eq (ComputableInPolyTime.zipIdx encWangTile) pt_inst_tiles fun _ ↦ rfl
  have hI : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.1)
      (encPair encExpTilingInstance encZI) encExpTilingInstance :=
    ComputableInPolyTime.fst _ _
  have hT : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.2.1)
      (encPair encExpTilingInstance encZI) encWangTile :=
    comp_of_fun_eq (ComputableInPolyTime.fst encWangTile encUnary)
      (ComputableInPolyTime.snd encExpTilingInstance encZI) fun _ ↦ rfl
  have hIdx : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.2.2)
      (encPair encExpTilingInstance encZI) encUnary :=
    comp_of_fun_eq (ComputableInPolyTime.snd encWangTile encUnary)
      (ComputableInPolyTime.snd encExpTilingInstance encZI) fun _ ↦ rfl
  have hm : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.1.tiles.length)
      (encPair encExpTilingInstance encZI) encUnary :=
    comp_of_fun_eq pt_inst_m hI fun _ ↦ rfl
  have hn : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.1.n)
      (encPair encExpTilingInstance encZI) encUnary :=
    comp_of_fun_eq pt_inst_n hI fun _ ↦ rfl
  have hcond : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ p x.1 x.2.1)
      (encPair encExpTilingInstance encZI) encBool :=
    comp_of_fun_eq hp (hI.prod hT) fun _ ↦ rfl
  have hidxB : ComputableInPolyTime
      (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ idxB x.1.tiles.length x.1.n x.2.2)
      (encPair encExpTilingInstance encZI) encUnary := by
    have h1 := ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 3)
    have h2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn
    have h3 := ComputableInPolyTime.unary_add' h1 h2
    have h4 := ComputableInPolyTime.unary_add' h3 (ComputableInPolyTime.const 7)
    exact ComputableInPolyTime.unary_add' h4 hIdx
  refine ⟨?_, ?_, ?_⟩
  · refine pt_bool_bigOr (ComputableInPolyTime.flatMapWithInput hzi ?_)
    exact ComputableInPolyTime.ite' hcond (pt_singleton (pt_bool_var hidxB))
      (ComputableInPolyTime.const [])
  · refine pt_pair_bigOr (ComputableInPolyTime.flatMapWithInput hzi ?_)
    exact ComputableInPolyTime.ite' hcond (pt_singleton (pt_pair_varI hidxB))
      (ComputableInPolyTime.const [])
  · refine pt_pair_bigOr (ComputableInPolyTime.flatMapWithInput hzi ?_)
    exact ComputableInPolyTime.ite' hcond (pt_singleton (pt_pair_varJ hidxB))
      (ComputableInPolyTime.const [])

private theorem pt_tileMatch_helper {p : WangTile → WangTile → Bool}
    (hp : ComputableInPolyTime (fun x : WangTile × WangTile ↦ p x.1 x.2)
      (encPair encWangTile encWangTile) encBool) :
    ComputableInPolyTime (fun I ↦ tileMatchExpr I.tiles.length I.n I.tiles p)
      encExpTilingInstance encPairBoolExpr := by
  let encZI := encPair encWangTile encUnary
  have hzi : ComputableInPolyTime (fun I : ExpTilingInstance ↦ I.tiles.zipIdx)
      encExpTilingInstance (encList encZI) :=
    comp_of_fun_eq (ComputableInPolyTime.zipIdx encWangTile) pt_inst_tiles fun _ ↦ rfl
  refine pt_pair_bigOr (ComputableInPolyTime.flatMapWithInput hzi ?_)
  have hzi2 : ComputableInPolyTime (fun x : ExpTilingInstance × (WangTile × ℕ) ↦ x.1.tiles.zipIdx)
      (encPair encExpTilingInstance encZI) (encList encZI) :=
    comp_of_fun_eq hzi (ComputableInPolyTime.fst encExpTilingInstance encZI) fun _ ↦ rfl
  refine ComputableInPolyTime.flatMapWithInput hzi2 ?_
  let encIn2 := encPair (encPair encExpTilingInstance encZI) encZI
  have hP1 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.1) encIn2 (encPair encExpTilingInstance encZI) := ComputableInPolyTime.fst _ _
  have hI : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.1.1) encIn2 encExpTilingInstance :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hP1 fun _ ↦ rfl
  have hQ1 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.1.2) encIn2 encZI :=
    comp_of_fun_eq (ComputableInPolyTime.snd _ _) hP1 fun _ ↦ rfl
  have hQ2 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.2) encIn2 encZI := ComputableInPolyTime.snd _ _
  have hT1 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.1.2.1) encIn2 encWangTile :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hQ1 fun _ ↦ rfl
  have hIdx1 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.1.2.2) encIn2 encUnary :=
    comp_of_fun_eq (ComputableInPolyTime.snd _ _) hQ1 fun _ ↦ rfl
  have hT2 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.2.1) encIn2 encWangTile :=
    comp_of_fun_eq (ComputableInPolyTime.fst _ _) hQ2 fun _ ↦ rfl
  have hIdx2 : ComputableInPolyTime (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
      y.2.2) encIn2 encUnary :=
    comp_of_fun_eq (ComputableInPolyTime.snd _ _) hQ2 fun _ ↦ rfl
  have hm := comp_of_fun_eq pt_inst_m hI fun _ ↦ rfl
  have hn := comp_of_fun_eq pt_inst_n hI fun _ ↦ rfl
  have hbase : ComputableInPolyTime
      (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
        y.1.1.tiles.length + 3 + 3 * y.1.1.n + 7) encIn2 encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 3))
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn))
      (ComputableInPolyTime.const 7)
  have hB1 : ComputableInPolyTime
      (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
        idxB y.1.1.tiles.length y.1.1.n y.1.2.2) encIn2 encUnary :=
    ComputableInPolyTime.unary_add' hbase hIdx1
  have hB2 : ComputableInPolyTime
      (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦
        idxB y.1.1.tiles.length y.1.1.n y.2.2) encIn2 encUnary :=
    ComputableInPolyTime.unary_add' hbase hIdx2
  have hcond : ComputableInPolyTime
      (fun y : (ExpTilingInstance × (WangTile × ℕ)) × (WangTile × ℕ) ↦ p y.1.2.1 y.2.1)
      encIn2 encBool :=
    comp_of_fun_eq hp (hT1.prod hT2) fun _ ↦ rfl
  exact ComputableInPolyTime.ite' hcond
    (pt_singleton (pt_pair_and (pt_pair_varI hB1) (pt_pair_varJ hB2)))
    (ComputableInPolyTime.const [])

/-- `tilingToBRASP` is computable in polynomial time. -/
theorem polyTime_tilingToBRASP :
    ComputableInPolyTime tilingToBRASP encExpTilingInstance encBRASP := by
  have hn := pt_inst_n
  have hm := pt_inst_m
  have hbase : ComputableInPolyTime (fun I : ExpTilingInstance ↦ braspBase I.tiles.length)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' hm (ComputableInPolyTime.const 3)
  have h2n : ComputableInPolyTime (fun I : ExpTilingInstance ↦ 2 * I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
  have h3n : ComputableInPolyTime (fun I : ExpTilingInstance ↦ 3 * I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hn
  have hidxC : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
      idxC p.1.tiles.length p.1.n p.2) (encPair encExpTilingInstance encUnary) encUnary := by
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (comp_of_fun_eq hbase hI fun _ ↦ rfl)
          (comp_of_fun_eq h2n hI fun _ ↦ rfl))
        (ComputableInPolyTime.const 4)) hk
  have hqTileI : ComputableInPolyTime (fun I ↦ qTileExprI I.tiles.length)
      encExpTilingInstance encBoolExpr := by
    refine pt_bool_bigOr (ComputableInPolyTime.mapWithInput (pt_range hm) ?_)
    exact pt_bool_var (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.snd encExpTilingInstance encUnary))
  have hqTileJ : ComputableInPolyTime (fun I ↦ qTileExprJ I.tiles.length)
      encExpTilingInstance encPairBoolExpr := by
    refine pt_pair_bigOr (ComputableInPolyTime.mapWithInput (pt_range hm) ?_)
    exact pt_pair_varJ (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.snd encExpTilingInstance encUnary))
  have heqC : ComputableInPolyTime (fun I ↦ eqCounterExpr I.tiles.length I.n)
      encExpTilingInstance encPairBoolExpr :=
    pt_pair_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn)
      (pt_pair_iff (pt_pair_varI hidxC) (pt_pair_varJ hidxC)))
  have hallZeroI : ComputableInPolyTime (fun I ↦ allZeroExprI I.tiles.length I.n)
      encExpTilingInstance encBoolExpr :=
    pt_bool_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn)
      (pt_bool_neg (pt_bool_var hidxC)))
  have hallOneI : ComputableInPolyTime (fun I ↦ allOneExprI I.tiles.length I.n)
      encExpTilingInstance encBoolExpr :=
    pt_bool_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn) (pt_bool_var hidxC))
  have hallZeroJ : ComputableInPolyTime (fun I ↦ allZeroExprJ I.tiles.length I.n)
      encExpTilingInstance encPairBoolExpr :=
    pt_pair_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn)
      (pt_pair_neg (pt_pair_varJ hidxC)))
  have hanyOneI : ComputableInPolyTime (fun I ↦ anyOneExprI I.tiles.length I.n)
      encExpTilingInstance encPairBoolExpr :=
    pt_pair_bigOr (ComputableInPolyTime.mapWithInput (pt_range hn) (pt_pair_varI hidxC))
  -- Segments of `tilingBRASPOps`:
  have hAT : ComputableInPolyTime (fun I ↦ [braspOpAT I.tiles.length])
      encExpTilingInstance (encList encBRASPOp) :=
    pt_singleton (pt_braspOp_attn .strictFuture .rightmost
      (ComputableInPolyTime.const PairBoolExpr.top) hqTileJ
      (ComputableInPolyTime.const BoolExpr.bot))
  have hAC : ComputableInPolyTime (fun I ↦ braspOpsAC I.tiles.length I.n)
      encExpTilingInstance (encList encBRASPOp) := by
    refine ComputableInPolyTime.mapWithInput (pt_range hn) ?_
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
    have hcond : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦ decide (p.2 = 0))
        (encPair encExpTilingInstance encUnary) encBool :=
      hk.decide_eq' (ComputableInPolyTime.const 0)
    have hidx : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        idxAC p.1.tiles.length (p.2 - 1)) (encPair encExpTilingInstance encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (comp_of_fun_eq hbase hI fun _ ↦ rfl)
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1))
    refine polyTime_of_enc_eq (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.const
        (BRASPOp.attn .strictFuture .rightmost .top (.or (.varJ 0) (.varJ 1)) .bot))
      (pt_braspOp_attn .strictFuture .rightmost (ComputableInPolyTime.const PairBoolExpr.top)
        (pt_pair_varJ hidx) (ComputableInPolyTime.const BoolExpr.bot))) fun p ↦ by simp
  have hAH : ComputableInPolyTime (fun I ↦ braspOpsAH I.tiles.length I.n)
      encExpTilingInstance (encList encBRASPOp) := by
    refine ComputableInPolyTime.mapWithInput
      (pt_range (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1))) ?_
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
    have hcond : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦ decide (p.2 = 0))
        (encPair encExpTilingInstance encUnary) encBool :=
      hk.decide_eq' (ComputableInPolyTime.const 0)
    have hidx : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        idxAH p.1.tiles.length p.1.n (p.2 - 1)) (encPair encExpTilingInstance encUnary) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (comp_of_fun_eq hbase hI fun _ ↦ rfl)
            (ComputableInPolyTime.const 1))
          (comp_of_fun_eq hn hI fun _ ↦ rfl))
        (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1))
    refine polyTime_of_enc_eq (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.const (BRASPOp.attn .strictFuture .rightmost .top (.varJ 2) .top))
      (pt_braspOp_attn .strictFuture .rightmost (ComputableInPolyTime.const PairBoolExpr.top)
        (pt_pair_varJ hidx) (ComputableInPolyTime.const BoolExpr.top))) fun p ↦ by simp
  have hAenc : ComputableInPolyTime (fun I ↦ braspOpAenc I.tiles.length I.n)
      encExpTilingInstance encBRASPOp := by
    refine pt_braspOp_poswise (pt_bool_and
      (pt_bool_imp (ComputableInPolyTime.const (BoolExpr.var 2)) (pt_bool_var hbase))
      (pt_bool_imp hqTileI (pt_bool_and ?_ ?_)))
    · refine pt_bool_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn) ?_)
      have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
      have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
      exact pt_bool_var (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (comp_of_fun_eq hbase hI fun _ ↦ rfl)
          (ComputableInPolyTime.const 1)) hk)
    · exact pt_bool_var (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1)) hn) hn)
  have hidxAenc : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxAenc I.tiles.length I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h2n)
      (ComputableInPolyTime.const 2)
  have hA : ComputableInPolyTime (fun I ↦ braspOpA I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_attn .strictFuture .rightmost (pt_pair_neg (pt_pair_varJ hidxAenc))
      (ComputableInPolyTime.const PairBoolExpr.bot) (pt_bool_var hidxAenc)
  have hC : ComputableInPolyTime (fun I ↦ braspOpsC I.tiles.length I.n)
      encExpTilingInstance (encList encBRASPOp) := by
    refine ComputableInPolyTime.mapWithInput (pt_range hn) ?_
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
    have hcond : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦ decide (p.2 = 0))
        (encPair encExpTilingInstance encUnary) encBool :=
      hk.decide_eq' (ComputableInPolyTime.const 0)
    have hidx : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        idxC p.1.tiles.length p.1.n (p.2 - 1)) (encPair encExpTilingInstance encUnary) encUnary :=
      comp_of_fun_eq hidxC
        (hI.prod (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1))) fun _ ↦ rfl
    refine polyTime_of_enc_eq (ComputableInPolyTime.ite' hcond
      (ComputableInPolyTime.const
        (BRASPOp.attn .strictFuture .rightmost (.or (.varJ 0) (.varJ 1)) (.varJ 1) .bot))
      (pt_braspOp_attn .strictFuture .rightmost
        (ComputableInPolyTime.const (PairBoolExpr.or (.varJ 0) (.varJ 1)))
        (pt_pair_varJ hidx) (ComputableInPolyTime.const BoolExpr.bot))) fun p ↦ by simp
  have hCplus : ComputableInPolyTime (fun I ↦ braspOpCplus I.tiles.length I.n)
      encExpTilingInstance encBRASPOp := by
    refine pt_braspOp_attn .strictFuture .rightmost
      (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
      (pt_pair_bigOr (ComputableInPolyTime.mapWithInput (pt_range hn) ?_))
      (ComputableInPolyTime.const BoolExpr.bot)
    let encIK := encPair encExpTilingInstance encUnary
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hk := ComputableInPolyTime.snd encExpTilingInstance encUnary
    have hLow : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        PairBoolExpr.bigAnd ((List.range p.2).map fun r ↦
          .and (.neg (.varI (idxC p.1.tiles.length p.1.n r)))
            (.varJ (idxC p.1.tiles.length p.1.n r)))) encIK encPairBoolExpr := by
      refine pt_pair_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hk) ?_)
      have hI' := comp_of_fun_eq hI (ComputableInPolyTime.fst encIK encUnary) fun _ ↦ rfl
      have hr := ComputableInPolyTime.snd encIK encUnary
      have hc := comp_of_fun_eq hidxC (hI'.prod hr) fun _ ↦ rfl
      exact pt_pair_and (pt_pair_neg (pt_pair_varI hc)) (pt_pair_varJ hc)
    have hMid : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        PairBoolExpr.and (.varI (idxC p.1.tiles.length p.1.n p.2))
          (.neg (.varJ (idxC p.1.tiles.length p.1.n p.2)))) encIK encPairBoolExpr :=
      pt_pair_and (pt_pair_varI hidxC) (pt_pair_neg (pt_pair_varJ hidxC))
    have hHigh : ComputableInPolyTime (fun p : ExpTilingInstance × ℕ ↦
        PairBoolExpr.bigAnd ((List.range (p.1.n - (p.2 + 1))).map fun d ↦
          PairBoolExpr.iff (.varI (idxC p.1.tiles.length p.1.n (p.2 + 1 + d)))
            (.varJ (idxC p.1.tiles.length p.1.n (p.2 + 1 + d))))) encIK encPairBoolExpr := by
      have hrem := ComputableInPolyTime.unary_sub' (comp_of_fun_eq hn hI fun _ ↦ rfl)
        (ComputableInPolyTime.unary_add' hk (ComputableInPolyTime.const 1))
      refine pt_pair_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hrem) ?_)
      have hP := ComputableInPolyTime.fst encIK encUnary
      have hd := ComputableInPolyTime.snd encIK encUnary
      have hI' := comp_of_fun_eq hI hP fun _ ↦ rfl
      have hk' := comp_of_fun_eq hk hP fun _ ↦ rfl
      have hpos := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' hk' (ComputableInPolyTime.const 1)) hd
      have hc := comp_of_fun_eq hidxC (hI'.prod hpos) fun _ ↦ rfl
      exact pt_pair_iff (pt_pair_varI hc) (pt_pair_varJ hc)
    exact pt_pair_and hLow (pt_pair_and hMid hHigh)
  have hCwrap : ComputableInPolyTime (fun I ↦ braspOpCwrap I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_attn .strictFuture .rightmost (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
      (pt_pair_bigAnd (ComputableInPolyTime.mapWithInput (pt_range hn)
        (pt_pair_and (pt_pair_neg (pt_pair_varI hidxC)) (pt_pair_varJ hidxC))))
      hallZeroI
  have hidxCp : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxCplus I.tiles.length I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h3n)
      (ComputableInPolyTime.const 4)
  have hidxCw : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxCwrap I.tiles.length I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h3n)
      (ComputableInPolyTime.const 5)
  have hCok : ComputableInPolyTime (fun I ↦ braspOpCok I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
        (pt_pair_neg (pt_pair_or (pt_pair_varJ hidxCw) (pt_pair_varJ hidxCp))))
      (ComputableInPolyTime.const PairBoolExpr.bot)
      (pt_bool_or (pt_bool_var hidxCw) (pt_bool_var hidxCp))
  have hB : ComputableInPolyTime (fun I ↦ braspOpsB I.tiles.length)
      encExpTilingInstance (encList encBRASPOp) := by
    refine ComputableInPolyTime.mapWithInput (pt_range hm) ?_
    have hI := ComputableInPolyTime.fst encExpTilingInstance encUnary
    have hidx := ComputableInPolyTime.snd encExpTilingInstance encUnary
    exact pt_braspOp_attn .strictFuture .rightmost
      (comp_of_fun_eq hqTileJ hI fun _ ↦ rfl)
      (pt_pair_varJ (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3) hidx))
      (ComputableInPolyTime.const BoolExpr.bot)
  have hF : ComputableInPolyTime braspOpF encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2 = x.1.finalTile))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (ComputableInPolyTime.snd encExpTilingInstance encWangTile).decide_eq'
        (comp_of_fun_eq pt_inst_finalTile (ComputableInPolyTime.fst _ _) fun _ ↦ rfl)
    exact pt_braspOp_poswise (pt_bool_and (ComputableInPolyTime.const (BoolExpr.var 2))
      (pt_bool_and (pt_tileProp_helper hp).1 hallOneI))
  have hEbot : ComputableInPolyTime braspOpEbot encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2.bottom = 0))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.2.1 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl).decide_eq'
        (ComputableInPolyTime.const 0)
    exact pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2)) heqC)
      (ComputableInPolyTime.const PairBoolExpr.top) (pt_tileProp_helper hp).1
  have hEtop : ComputableInPolyTime braspOpEtop encExpTilingInstance encBRASPOp := by
    have hp0 : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2.top = 0))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.1 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl).decide_eq'
        (ComputableInPolyTime.const 0)
    have hpne : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2.top ≠ 0))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.1 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl).decide_ne
        (ComputableInPolyTime.const 0)
    exact pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
        (pt_pair_or (pt_tileProp_helper hpne).2.2 hallZeroJ))
      (pt_pair_and (pt_tileProp_helper hp0).2.2 (pt_tileProp_helper hp0).2.1)
      (ComputableInPolyTime.const BoolExpr.bot)
  have hEleft : ComputableInPolyTime braspOpEleft encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2.left = 0))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.2.2.1 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl).decide_eq'
        (ComputableInPolyTime.const 0)
    exact pt_braspOp_poswise (pt_bool_imp hallZeroI (pt_tileProp_helper hp).1)
  have hEright : ComputableInPolyTime braspOpEright encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime
        (fun x : ExpTilingInstance × WangTile ↦ decide (x.2.right = 0))
        (encPair encExpTilingInstance encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.2.2.2 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl).decide_eq'
        (ComputableInPolyTime.const 0)
    exact pt_braspOp_poswise (pt_bool_imp hallOneI (pt_tileProp_helper hp).1)
  have hidxOff (c : ℕ) : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦ braspBase I.tiles.length + 3 * I.n + c + I.tiles.length)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h3n)
        (ComputableInPolyTime.const c)) hm
  have hE : ComputableInPolyTime (fun I ↦ braspOpE I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
        (pt_pair_neg (pt_pair_and (pt_pair_varJ (hidxOff 8))
          (pt_pair_and (pt_pair_varJ (hidxOff 10)) (pt_pair_varJ (hidxOff 11))))))
      (ComputableInPolyTime.const PairBoolExpr.bot)
      (pt_bool_and (pt_bool_var (hidxOff 8))
        (pt_bool_and (pt_bool_var (hidxOff 9))
          (pt_bool_and (pt_bool_var (hidxOff 10)) (pt_bool_var (hidxOff 11)))))
  have hMdown : ComputableInPolyTime braspOpMdown encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime (fun x : WangTile × WangTile ↦ decide (x.1.bottom = x.2.top))
        (encPair encWangTile encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.2.1 (ComputableInPolyTime.fst _ _) fun _ ↦ rfl).decide_eq'
        (comp_of_fun_eq pt_tile_fields.1 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl)
    exact pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2)) heqC)
      (pt_tileMatch_helper hp) (ComputableInPolyTime.const BoolExpr.top)
  have hMleft : ComputableInPolyTime braspOpMleft encExpTilingInstance encBRASPOp := by
    have hp : ComputableInPolyTime (fun x : WangTile × WangTile ↦ decide (x.1.left = x.2.right))
        (encPair encWangTile encWangTile) encBool :=
      (comp_of_fun_eq pt_tile_fields.2.2.1 (ComputableInPolyTime.fst _ _) fun _ ↦ rfl).decide_eq'
        (comp_of_fun_eq pt_tile_fields.2.2.2 (ComputableInPolyTime.snd _ _) fun _ ↦ rfl)
    exact pt_braspOp_attn .strictFuture .rightmost
      (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
      (pt_pair_imp hanyOneI (pt_tileMatch_helper hp)) (ComputableInPolyTime.const BoolExpr.top)
  have hM : ComputableInPolyTime (fun I ↦ braspOpM I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_attn .strictFuture .rightmost
      (pt_pair_and (ComputableInPolyTime.const (PairBoolExpr.varJ 2))
        (pt_pair_neg (pt_pair_and (pt_pair_varJ (hidxOff 13)) (pt_pair_varJ (hidxOff 14)))))
      (ComputableInPolyTime.const PairBoolExpr.bot)
      (pt_bool_and (pt_bool_var (hidxOff 13)) (pt_bool_var (hidxOff 14)))
  have hidxA : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxA I.tiles.length I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h2n)
      (ComputableInPolyTime.const 3)
  have hidxCok : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxCok I.tiles.length I.n)
      encExpTilingInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hbase h3n)
      (ComputableInPolyTime.const 6)
  have hY : ComputableInPolyTime (fun I ↦ braspOpY I.tiles.length I.n)
      encExpTilingInstance encBRASPOp :=
    pt_braspOp_poswise (pt_bool_and (pt_bool_var hidxA)
      (pt_bool_and (pt_bool_var hidxCok)
        (pt_bool_and (pt_bool_var (hidxOff 7))
          (pt_bool_and (pt_bool_var (hidxOff 12)) (pt_bool_var (hidxOff 15))))))
  have hTail : ComputableInPolyTime (fun I ↦
      [braspOpF I, braspOpEbot I, braspOpEtop I, braspOpEleft I, braspOpEright I,
        braspOpE I.tiles.length I.n, braspOpMdown I, braspOpMleft I,
        braspOpM I.tiles.length I.n, braspOpY I.tiles.length I.n])
      encExpTilingInstance (encList encBRASPOp) := by
    have hcons {f : ExpTilingInstance → BRASPOp} {g : ExpTilingInstance → List BRASPOp}
        (hf : ComputableInPolyTime f encExpTilingInstance encBRASPOp)
        (hg : ComputableInPolyTime g encExpTilingInstance (encList encBRASPOp)) :
        ComputableInPolyTime (fun I ↦ f I :: g I) encExpTilingInstance (encList encBRASPOp) :=
      comp_of_fun_eq (ComputableInPolyTime.cons encBRASPOp) (hf.prod hg) fun _ ↦ rfl
    exact hcons hF (hcons hEbot (hcons hEtop (hcons hEleft (hcons hEright
      (hcons hE (hcons hMdown (hcons hMleft (hcons hM (pt_singleton hY)))))))))
  have hOps : ComputableInPolyTime tilingBRASPOps encExpTilingInstance (encList encBRASPOp) := by
    have h2ops := comp_of_fun_eq (ComputableInPolyTime.cons encBRASPOp)
      (hAenc.prod (pt_singleton hA)) fun _ ↦ rfl
    have h3ops := comp_of_fun_eq (ComputableInPolyTime.cons encBRASPOp)
      (hCplus.prod (comp_of_fun_eq (ComputableInPolyTime.cons encBRASPOp)
        (hCwrap.prod (pt_singleton hCok)) fun _ ↦ rfl)) fun _ ↦ rfl
    exact pt_listAppend (pt_listAppend (pt_listAppend (pt_listAppend
      (pt_listAppend (pt_listAppend (pt_listAppend hAT hAC) hAH) h2ops) hC) h3ops) hB) hTail
  have hValidProg : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦
        (⟨I.tiles.length + 3, tilingBRASPOps I, idxY I.tiles.length I.n, .last⟩ : BRASPProgram))
      encExpTilingInstance encBRASP := by
    have hYbin : ComputableInPolyTime (fun I : ExpTilingInstance ↦ idxY I.tiles.length I.n)
        encExpTilingInstance encNat :=
      comp_of_fun_eq ComputableInPolyTime.unary_to_binary (hidxOff 16) fun _ ↦ rfl
    have hpack : ComputableInPolyTime
        (fun I : ExpTilingInstance ↦
          (I.tiles.length + 3, (tilingBRASPOps I, (idxY I.tiles.length I.n, OutputPos.last))))
        encExpTilingInstance
        (encPair encUnary (encPair (encList encBRASPOp) (encPair encNat encOutputPos))) :=
      hbase.prod (hOps.prod (hYbin.prod (ComputableInPolyTime.const OutputPos.last)))
    exact polyTime_of_enc_eq hpack fun _ ↦ by simp [encBRASP_apply]
  have hCond : ComputableInPolyTime
      (fun I : ExpTilingInstance ↦ decide (0 < I.n) && decide (I.finalTile ∈ I.tiles))
      encExpTilingInstance encBool := by
    have hpos : ComputableInPolyTime (fun I : ExpTilingInstance ↦ decide (0 < I.n))
        encExpTilingInstance encBool :=
      ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hn
    have hmem : ComputableInPolyTime (fun I : ExpTilingInstance ↦ decide (I.finalTile ∈ I.tiles))
        encExpTilingInstance encBool := by
      have hany := ComputableInPolyTime.anyWithInput
        (test := fun (I : ExpTilingInstance) (t : WangTile) ↦ decide (t = I.finalTile))
        pt_inst_tiles
        ((ComputableInPolyTime.snd encExpTilingInstance encWangTile).decide_eq'
          (comp_of_fun_eq pt_inst_finalTile
            (ComputableInPolyTime.fst encExpTilingInstance encWangTile) fun _ ↦ rfl))
      exact polyTime_of_enc_eq hany fun I ↦ by
        congr 1; apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.any_eq_true]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
    exact comp_of_fun_eq ComputableInPolyTime.bool_and (hpos.prod hmem) fun _ ↦ rfl
  exact ComputableInPolyTime.ite' hCond hValidProg (ComputableInPolyTime.const emptyBRASP)

end Papers.arxiv_2510_19315
