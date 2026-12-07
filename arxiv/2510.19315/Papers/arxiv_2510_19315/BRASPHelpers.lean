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

public import Papers.arxiv_2510_19315.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# B-RASP Combinators, Evaluation Lemmas, and Polynomial-Time Builders

This module provides reusable Boolean-expression combinators (`BoolExpr.imp`, `bigAnd`, `bigOr`,
and their `PairBoolExpr` counterparts), `BRASPProgram.evalVecs` lookup lemmas, and polynomial-time
computability combinators for `BoolExpr`, `PairBoolExpr`, and `BRASPOp`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Boolean Formula Combinators and Prefix-Token Lemmas -/

/-- Implication in `BoolExpr`. -/
@[expose] def BoolExpr.imp (e₁ e₂ : BoolExpr) : BoolExpr := .or (.neg e₁) e₂

/-- Iterated conjunction in `BoolExpr`. -/
@[expose] def BoolExpr.bigAnd : List BoolExpr → BoolExpr
  | [] => .top
  | e :: es => .and e (bigAnd es)

/-- Iterated disjunction in `BoolExpr`. -/
@[expose] def BoolExpr.bigOr : List BoolExpr → BoolExpr
  | [] => .bot
  | e :: es => .or e (bigOr es)

/-- Implication in `PairBoolExpr`. -/
@[expose] def PairBoolExpr.imp (e₁ e₂ : PairBoolExpr) : PairBoolExpr := .or (.neg e₁) e₂

/-- Bi-implication in `PairBoolExpr`. -/
@[expose] def PairBoolExpr.iff (e₁ e₂ : PairBoolExpr) : PairBoolExpr :=
  .or (.and e₁ e₂) (.and (.neg e₁) (.neg e₂))

/-- Iterated conjunction in `PairBoolExpr`. -/
@[expose] def PairBoolExpr.bigAnd : List PairBoolExpr → PairBoolExpr
  | [] => .top
  | e :: es => .and e (bigAnd es)

/-- Iterated disjunction in `PairBoolExpr`. -/
@[expose] def PairBoolExpr.bigOr : List PairBoolExpr → PairBoolExpr
  | [] => .bot
  | e :: es => .or e (bigOr es)

/-- Semantics of `BoolExpr.imp`. -/
theorem BoolExpr.eval_imp (val : ℕ → Bool) (e₁ e₂ : BoolExpr) :
    (e₁.imp e₂).eval val = true ↔ (e₁.eval val = true → e₂.eval val = true) := by
  simp only [imp, eval, Bool.or_eq_true, Bool.not_eq_true']
  cases e₁.eval val <;> simp

/-- Semantics of `BoolExpr.bigAnd`. -/
theorem BoolExpr.eval_bigAnd (val : ℕ → Bool) (es : List BoolExpr) :
    (BoolExpr.bigAnd es).eval val = true ↔ ∀ e ∈ es, e.eval val = true := by
  induction es with
  | nil => simp [bigAnd]
  | cons e es ih => simp [bigAnd, ih]

/-- Semantics of `BoolExpr.bigOr`. -/
theorem BoolExpr.eval_bigOr (val : ℕ → Bool) (es : List BoolExpr) :
    (BoolExpr.bigOr es).eval val = true ↔ ∃ e ∈ es, e.eval val = true := by
  induction es with
  | nil => simp [bigOr]
  | cons e es ih => simp [bigOr, ih]

/-- Variable bound for `BoolExpr.bigAnd`. -/
theorem BoolExpr.boundedBy_bigAnd {b : ℕ} {es : List BoolExpr}
    (h : ∀ e ∈ es, e.BoundedBy b) : (BoolExpr.bigAnd es).BoundedBy b := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp), ih fun e' he' ↦ h e' (by simp [he'])⟩

/-- Variable bound for `BoolExpr.bigOr`. -/
theorem BoolExpr.boundedBy_bigOr {b : ℕ} {es : List BoolExpr}
    (h : ∀ e ∈ es, e.BoundedBy b) : (BoolExpr.bigOr es).BoundedBy b := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp), ih fun e' he' ↦ h e' (by simp [he'])⟩

/-- Semantics of `PairBoolExpr.imp`. -/
theorem PairBoolExpr.eval_imp (vI vJ : ℕ → Bool) (e₁ e₂ : PairBoolExpr) :
    (e₁.imp e₂).eval vI vJ = true ↔ (e₁.eval vI vJ = true → e₂.eval vI vJ = true) := by
  simp only [imp, eval, Bool.or_eq_true, Bool.not_eq_true']
  cases e₁.eval vI vJ <;> simp

/-- Semantics of `PairBoolExpr.iff`. -/
theorem PairBoolExpr.eval_iff (vI vJ : ℕ → Bool) (e₁ e₂ : PairBoolExpr) :
    (e₁.iff e₂).eval vI vJ = true ↔ e₁.eval vI vJ = e₂.eval vI vJ := by
  simp only [iff, eval, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  cases e₁.eval vI vJ <;> cases e₂.eval vI vJ <;> simp

/-- Semantics of `PairBoolExpr.bigAnd`. -/
theorem PairBoolExpr.eval_bigAnd (vI vJ : ℕ → Bool) (es : List PairBoolExpr) :
    (PairBoolExpr.bigAnd es).eval vI vJ = true ↔ ∀ e ∈ es, e.eval vI vJ = true := by
  induction es with
  | nil => simp [bigAnd]
  | cons e es ih => simp [bigAnd, ih]

/-- Semantics of `PairBoolExpr.bigOr`. -/
theorem PairBoolExpr.eval_bigOr (vI vJ : ℕ → Bool) (es : List PairBoolExpr) :
    (PairBoolExpr.bigOr es).eval vI vJ = true ↔ ∃ e ∈ es, e.eval vI vJ = true := by
  induction es with
  | nil => simp [bigOr]
  | cons e es ih => simp [bigOr, ih]

/-- Variable bound for `PairBoolExpr.bigAnd`. -/
theorem PairBoolExpr.boundedBy_bigAnd {b : ℕ} {es : List PairBoolExpr}
    (h : ∀ e ∈ es, e.BoundedBy b) : (PairBoolExpr.bigAnd es).BoundedBy b := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp), ih fun e' he' ↦ h e' (by simp [he'])⟩

/-- Variable bound for `PairBoolExpr.bigOr`. -/
theorem PairBoolExpr.boundedBy_bigOr {b : ℕ} {es : List PairBoolExpr}
    (h : ∀ e ∈ es, e.BoundedBy b) : (PairBoolExpr.bigOr es).BoundedBy b := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨h e (by simp), ih fun e' he' ↦ h e' (by simp [he'])⟩

/-- Evaluation congruence for bounded `BoolExpr`. -/
theorem BoolExpr.eval_congr {b : ℕ} {e : BoolExpr} (hb : e.BoundedBy b)
    {v₁ v₂ : ℕ → Bool} (h : ∀ k < b, v₁ k = v₂ k) : e.eval v₁ = e.eval v₂ := by
  induction e with
  | top | bot => rfl
  | var k => exact h k hb
  | neg e ih => simp [eval, ih hb]
  | and e₁ e₂ ih₁ ih₂ => simp [eval, ih₁ hb.1, ih₂ hb.2]
  | or e₁ e₂ ih₁ ih₂ => simp [eval, ih₁ hb.1, ih₂ hb.2]

/-- Evaluation congruence for bounded `PairBoolExpr`. -/
theorem PairBoolExpr.eval_congr {b : ℕ} {e : PairBoolExpr} (hb : e.BoundedBy b)
    {vI₁ vI₂ vJ₁ vJ₂ : ℕ → Bool} (hI : ∀ k < b, vI₁ k = vI₂ k) (hJ : ∀ k < b, vJ₁ k = vJ₂ k) :
    e.eval vI₁ vJ₁ = e.eval vI₂ vJ₂ := by
  induction e with
  | top | bot => rfl
  | varI k => exact hI k hb
  | varJ k => exact hJ k hb
  | neg e ih => simp [eval, ih hb]
  | and e₁ e₂ ih₁ ih₂ => simp [eval, ih₁ hb.1, ih₂ hb.2]
  | or e₁ e₂ ih₁ ih₂ => simp [eval, ih₁ hb.1, ih₂ hb.2]

private theorem BoolExpr.tokens_bigAnd (es : List BoolExpr) :
    (BoolExpr.bigAnd es).tokens = (es.flatMap fun e ↦ (4, 0) :: e.tokens) ++ [(0, 0)] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [bigAnd, ih, List.append_assoc]

private theorem BoolExpr.tokens_bigOr (es : List BoolExpr) :
    (BoolExpr.bigOr es).tokens = (es.flatMap fun e ↦ (5, 0) :: e.tokens) ++ [(1, 0)] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [bigOr, ih, List.append_assoc]

private theorem PairBoolExpr.tokens_bigAnd (es : List PairBoolExpr) :
    (PairBoolExpr.bigAnd es).tokens = (es.flatMap fun e ↦ (5, 0) :: e.tokens) ++ [(0, 0)] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [bigAnd, ih, List.append_assoc]

private theorem PairBoolExpr.tokens_bigOr (es : List PairBoolExpr) :
    (PairBoolExpr.bigOr es).tokens = (es.flatMap fun e ↦ (6, 0) :: e.tokens) ++ [(1, 0)] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [bigOr, ih, List.append_assoc]

/-! ### General `BRASPProgram.evalVecs` Indexing Lemmas -/

private theorem length_evalVecs_foldl (n : ℕ) (ops : List BRASPOp) (init : List (List Bool)) :
    (ops.foldl (fun vecs op ↦ vecs ++ [op.eval n vecs]) init).length =
      init.length + ops.length := by
  induction ops generalizing init with
  | nil => simp
  | cons op ops ih => simp [ih]; omega

private theorem getD_evalVecs_foldl_lt (n : ℕ) (ops : List BRASPOp) (init : List (List Bool))
    {k : ℕ} (hk : k < init.length) :
    (ops.foldl (fun vecs op ↦ vecs ++ [op.eval n vecs]) init).getD k [] = init.getD k [] := by
  induction ops generalizing init with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    have hlt : k < (init ++ [op.eval n init]).length := by simp; omega
    rw [ih (init ++ [op.eval n init]) hlt, getD_eq_getElem _ _ hlt,
      List.getElem_append_left hk, getD_eq_getElem _ _ hk]

private theorem getD_evalVecs_foldl_op (n : ℕ) (ops : List BRASPOp) (init : List (List Bool))
    {k : ℕ} (hk : k < ops.length) :
    (ops.foldl (fun vecs op ↦ vecs ++ [op.eval n vecs]) init).getD (init.length + k) [] =
      ops[k].eval n ((ops.take k).foldl (fun vecs op ↦ vecs ++ [op.eval n vecs]) init) := by
  induction ops generalizing init k with
  | nil => simp at hk
  | cons op ops ih =>
    cases k with
    | zero =>
      simp only [List.foldl_cons, List.take_zero, List.foldl_nil, Nat.add_zero,
        List.getElem_cons_zero]
      have hlt : init.length < (init ++ [op.eval n init]).length := by simp
      rw [getD_evalVecs_foldl_lt n ops (init ++ [op.eval n init]) hlt,
        getD_eq_getElem _ _ hlt, List.getElem_append_right (le_refl _)]
      simp
    | succ k =>
      simp only [List.foldl_cons, List.take_succ_cons, List.getElem_cons_succ]
      have hlen : (init ++ [op.eval n init]).length = init.length + 1 := by simp
      have hidx : init.length + (k + 1) = (init ++ [op.eval n init]).length + k := by omega
      rw [hidx, ih (init ++ [op.eval n init]) (by simp at hk; omega)]

private theorem BRASPOp.eval_congr {n b : ℕ} {op : BRASPOp} (hb : op.BoundedBy b)
    {v₁ v₂ : List (List Bool)} (h : ∀ k < b, v₁.getD k [] = v₂.getD k []) :
    op.eval n v₁ = op.eval n v₂ := by
  cases op with
  | poswise e =>
    simp only [BRASPOp.eval_poswise]
    refine List.map_congr_left fun i _ ↦ ?_
    exact e.eval_congr hb fun k hk ↦ by rw [h k hk]
  | attn mask tb s v d =>
    simp only [BRASPOp.eval_attn]
    refine List.map_congr_left fun i _ ↦ ?_
    have hfilter :
        (List.range n).filter (fun j ↦ mask.holds i j &&
            s.eval (fun k ↦ (v₁.getD k []).getD i false)
              (fun k ↦ (v₁.getD k []).getD j false)) =
        (List.range n).filter (fun j ↦ mask.holds i j &&
            s.eval (fun k ↦ (v₂.getD k []).getD i false)
              (fun k ↦ (v₂.getD k []).getD j false)) := by
      refine List.filter_congr fun j _ ↦ ?_
      congr 1
      exact s.eval_congr hb.1 (fun k hk ↦ by rw [h k hk]) (fun k hk ↦ by rw [h k hk])
    rw [hfilter]
    cases tb with
    | leftmost =>
      cases ((List.range n).filter fun j ↦ mask.holds i j &&
          s.eval (fun k ↦ (v₂.getD k []).getD i false)
            (fun k ↦ (v₂.getD k []).getD j false)).head? with
      | none => exact d.eval_congr hb.2.2 fun k hk ↦ by rw [h k hk]
      | some j =>
        exact v.eval_congr hb.2.1 (fun k hk ↦ by rw [h k hk]) (fun k hk ↦ by rw [h k hk])
    | rightmost =>
      cases ((List.range n).filter fun j ↦ mask.holds i j &&
          s.eval (fun k ↦ (v₂.getD k []).getD i false)
            (fun k ↦ (v₂.getD k []).getD j false)).getLast? with
      | none => exact d.eval_congr hb.2.2 fun k hk ↦ by rw [h k hk]
      | some j =>
        exact v.eval_congr hb.2.1 (fun k hk ↦ by rw [h k hk]) (fun k hk ↦ by rw [h k hk])

/-- Initial indicator vectors of `BRASPProgram.evalVecs`. -/
theorem getD_evalVecs_init (P : BRASPProgram) (w : List (Fin P.alphSize))
    {a i : ℕ} (ha : a < P.alphSize) (hi : i < w.length) :
    ((P.evalVecs w).getD a []).getD i false = decide (w[i].val = a) := by
  rw [BRASPProgram.evalVecs_eq_foldl]
  set init := (List.range P.alphSize).map fun c ↦ w.map (fun x ↦ decide (x.val = c))
  have hlen : init.length = P.alphSize := by simp [init]
  rw [getD_evalVecs_foldl_lt w.length P.ops init (by omega),
    getD_eq_getElem init [] (by omega)]
  simp only [init, List.getElem_map, List.getElem_range]
  rw [getD_eq_getElem _ false (by simp [hi]), List.getElem_map]

/-- Full-vector evaluation equation for operation `k` of a well-formed `BRASPProgram`. -/
theorem getD_evalVecs_op_full (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k : ℕ} (hk : k < P.ops.length) :
    (P.evalVecs w).getD (P.alphSize + k) [] = P.ops[k].eval w.length (P.evalVecs w) := by
  rw [BRASPProgram.evalVecs_eq_foldl]
  set init := (List.range P.alphSize).map fun c ↦ w.map (fun x ↦ decide (x.val = c))
  have hlen : init.length = P.alphSize := by simp [init]
  have h1 := getD_evalVecs_foldl_op w.length P.ops init hk
  rw [hlen] at h1
  rw [h1]
  refine BRASPOp.eval_congr (hWF.2.1 k hk) fun r hr ↦ ?_
  have hsplit : P.ops = P.ops.take k ++ P.ops.drop k := (List.take_append_drop k P.ops).symm
  set pref := (P.ops.take k).foldl (fun vecs op ↦ vecs ++ [op.eval w.length vecs]) init
  have hplen : pref.length = P.alphSize + k := by
    rw [length_evalVecs_foldl, hlen, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hfull : P.ops.foldl (fun vecs op ↦ vecs ++ [op.eval w.length vecs]) init =
      (P.ops.drop k).foldl (fun vecs op ↦ vecs ++ [op.eval w.length vecs]) pref := by
    conv_lhs => rw [hsplit, List.foldl_append]
  rw [hfull, getD_evalVecs_foldl_lt w.length (P.ops.drop k) pref (by omega)]

/-- Position-wise operation lookup lemma for `BRASPProgram.evalVecs`. -/
theorem getD_evalVecs_poswise (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k i : ℕ} (hk : k < P.ops.length) (hi : i < w.length)
    {e : BoolExpr} (hop : P.ops[k] = .poswise e) :
    ((P.evalVecs w).getD (P.alphSize + k) []).getD i false =
      e.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false) := by
  rw [getD_evalVecs_op_full P hWF w hk, hop]
  simp only [BRASPOp.eval_poswise]
  rw [getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem getLast?_filter_range_eq_none_iff (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).getLast? = none ↔ ∀ j < n, p j = false := by
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp

private theorem getLast?_filter_range_eq_some_iff (n : ℕ) (p : ℕ → Bool) (j : ℕ) :
    ((List.range n).filter p).getLast? = some j ↔
      j < n ∧ p j = true ∧ ∀ j', j < j' → j' < n → p j' = false := by
  have hsort : ((List.range n).filter p).Pairwise (· < ·) :=
    List.Pairwise.filter p List.pairwise_lt_range
  constructor
  · intro h
    have hmem : j ∈ (List.range n).filter p := List.mem_of_getLast? h
    simp only [List.mem_filter, List.mem_range] at hmem
    refine ⟨hmem.1, hmem.2, fun j' hjj' hj'n ↦ ?_⟩
    by_contra hne
    have hpt : p j' = true := Bool.eq_true_of_not_eq_false hne
    have hmem' : j' ∈ (List.range n).filter p := by
      simp [List.mem_filter, List.mem_range, hj'n, hpt]
    have hle : j' ≤ j := by
      have hneL : (List.range n).filter p ≠ [] := by
        intro he; rw [he] at h; simp at h
      have hj_eq : ((List.range n).filter p).getLast hneL = j := by
        rw [List.getLast?_eq_some_getLast hneL] at h; exact Option.some.inj h
      rw [← hj_eq]
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem'
      rw [List.getLast_eq_getElem]
      by_cases heq : idx = ((List.range n).filter p).length - 1
      · simp [heq]
      · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hsort) idx _ hidx
          (Nat.sub_lt (List.length_pos_iff.mpr hneL) Nat.one_pos) (by omega))
    omega
  · rintro ⟨hjn, hpj, hmax⟩
    have hmem : j ∈ (List.range n).filter p := by
      simp [List.mem_filter, List.mem_range, hjn, hpj]
    have hneL : (List.range n).filter p ≠ [] := List.ne_nil_of_mem hmem
    rw [List.getLast?_eq_some_getLast hneL]
    congr 1
    set g := ((List.range n).filter p).getLast hneL
    have hg_mem : g ∈ (List.range n).filter p := List.getLast_mem hneL
    simp only [List.mem_filter, List.mem_range] at hg_mem
    have hle : j ≤ g := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
      change _ ≤ ((List.range n).filter p).getLast hneL
      rw [List.getLast_eq_getElem]
      by_cases heq : idx = ((List.range n).filter p).length - 1
      · simp [heq]
      · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hsort) idx _ hidx
          (Nat.sub_lt (List.length_pos_iff.mpr hneL) Nat.one_pos) (by omega))
    by_contra hne
    exact absurd hg_mem.2 (by rw [hmax g (by omega) hg_mem.1]; decide)

/-- Default-branch evaluation lemma for a `.strictFuture .rightmost` attention operation. -/
theorem getD_evalVecs_strictFuture_rightmost (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k i : ℕ} (hk : k < P.ops.length) (hi : i < w.length)
    {s v : PairBoolExpr} {d : BoolExpr}
    (hop : P.ops[k] = .attn .strictFuture .rightmost s v d)
    (hnone : ∀ j < i,
      s.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
        (fun r ↦ ((P.evalVecs w).getD r []).getD j false) = false) :
    ((P.evalVecs w).getD (P.alphSize + k) []).getD i false =
      d.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false) := by
  rw [getD_evalVecs_op_full P hWF w hk, hop]
  simp only [BRASPOp.eval_attn]
  rw [getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hfilt : ((List.range w.length).filter fun j ↦
      Mask.strictFuture.holds i j &&
        s.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
          (fun r ↦ ((P.evalVecs w).getD r []).getD j false)).getLast? = none := by
    rw [getLast?_filter_range_eq_none_iff]
    intro j hj
    by_cases hji : j < i
    · simp only [Mask.holds_strictFuture, decide_eq_true hji, hnone j hji, Bool.and_false]
    · simp only [Mask.holds_strictFuture, decide_eq_false hji, Bool.false_and]
  rw [hfilt]

/-- Matched-branch evaluation lemma for a `.strictFuture .rightmost` attention operation. -/
theorem getD_evalVecs_strictFuture_rightmost_some (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k i j : ℕ} (hk : k < P.ops.length) (hi : i < w.length)
    {s v : PairBoolExpr} {d : BoolExpr}
    (hop : P.ops[k] = .attn .strictFuture .rightmost s v d)
    (hji : j < i)
    (hsj : s.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
      (fun r ↦ ((P.evalVecs w).getD r []).getD j false) = true)
    (hmax : ∀ j', j < j' → j' < i →
      s.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
        (fun r ↦ ((P.evalVecs w).getD r []).getD j' false) = false) :
    ((P.evalVecs w).getD (P.alphSize + k) []).getD i false =
      v.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
        (fun r ↦ ((P.evalVecs w).getD r []).getD j false) := by
  rw [getD_evalVecs_op_full P hWF w hk, hop]
  simp only [BRASPOp.eval_attn]
  rw [getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hfilt : ((List.range w.length).filter fun j' ↦
      Mask.strictFuture.holds i j' &&
        s.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
          (fun r ↦ ((P.evalVecs w).getD r []).getD j' false)).getLast? = some j := by
    rw [getLast?_filter_range_eq_some_iff]
    refine ⟨by omega,
      by simp only [Mask.holds_strictFuture, decide_eq_true hji, hsj, Bool.and_self],
      fun j' hjj' hj'w ↦ ?_⟩
    by_cases hj'i : j' < i
    · simp only [Mask.holds_strictFuture, decide_eq_true hj'i, hmax j' hjj' hj'i, Bool.and_false]
    · simp only [Mask.holds_strictFuture, decide_eq_false hj'i, Bool.false_and]
  rw [hfilt]

/-- Universal guarded past check: `attn .strictFuture .rightmost (sP ∧ ¬sQ) .bot dQ` holds at `i`
iff `dQ` holds at `i` and every `j < i` satisfying `sP` also satisfies `sQ`. -/
theorem getD_evalVecs_all_past_iff (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k i : ℕ} (hk : k < P.ops.length) (hi : i < w.length)
    {p q : ℕ → Bool} {qi : Bool} {sP sQ : PairBoolExpr} {dQ : BoolExpr}
    (hop : P.ops[k] = .attn .strictFuture .rightmost (.and sP (.neg sQ)) .bot dQ)
    (hp : ∀ j < i, sP.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
      (fun r ↦ ((P.evalVecs w).getD r []).getD j false) = p j)
    (hq : ∀ j < i, sQ.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
      (fun r ↦ ((P.evalVecs w).getD r []).getD j false) = q j)
    (hd : dQ.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false) = qi) :
    ((P.evalVecs w).getD (P.alphSize + k) []).getD i false = true ↔
      qi = true ∧ ∀ j < i, p j = true → q j = true := by
  by_cases hex : ∃ j < i, p j = true ∧ q j = false
  · classical
    have hfin : (Finset.filter (fun j : Fin i ↦ p j.val = true ∧ q j.val = false)
        Finset.univ).Nonempty := by
      obtain ⟨j, hji, hpj, hqj⟩ := hex
      exact ⟨⟨j, hji⟩, by simp [hpj, hqj]⟩
    let jMax := (Finset.filter (fun j : Fin i ↦ p j.val = true ∧ q j.val = false)
      Finset.univ).max' hfin
    have hjMem := Finset.max'_mem _ hfin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjMem
    change p jMax.val = true ∧ q jMax.val = false at hjMem
    have hval := getD_evalVecs_strictFuture_rightmost_some P hWF w hk hi hop jMax.isLt
      (by
        simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_neg,
          hp jMax.val jMax.isLt, hq jMax.val jMax.isLt, hjMem.1, hjMem.2]
        rfl)
      (fun j' hjj' hj'i ↦ by
        simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_neg, hp j' hj'i, hq j' hj'i]
        by_contra hne
        have ht : (p j' && !q j') = true := Bool.eq_true_of_not_eq_false hne
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
        have hle : (⟨j', hj'i⟩ : Fin i) ≤ jMax :=
          Finset.le_max' _ (⟨j', hj'i⟩ : Fin i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1, ht.2⟩)
        exact absurd hjj' (not_lt_of_ge hle))
    rw [hval]
    simp only [PairBoolExpr.eval_bot, Bool.false_eq_true, false_iff, not_and, not_forall]
    intro _
    exact ⟨jMax.val, jMax.isLt, hjMem.1, by rw [hjMem.2]; decide⟩
  · push Not at hex
    have hval := getD_evalVecs_strictFuture_rightmost P hWF w hk hi hop fun j hji ↦ by
      simp only [PairBoolExpr.eval_and, PairBoolExpr.eval_neg, hp j hji, hq j hji]
      by_cases hpj : p j = true
      · have hqj : q j = true := Bool.eq_true_of_not_eq_false (hex j hji hpj)
        simp [hpj, hqj]
      · simp [Bool.eq_false_iff.mpr hpj]
    rw [hval, hd]
    exact ⟨fun hqi ↦ ⟨hqi, fun j hji hpj ↦ Bool.eq_true_of_not_eq_false (hex j hji hpj)⟩,
      fun h ↦ h.1⟩

/-- Unconditional universal past check: `attn .strictFuture .rightmost (¬sQ) .bot dQ` holds at `i`
iff `dQ` holds at `i` and every `j < i` satisfies `sQ`. -/
theorem getD_evalVecs_all_past_true_iff (P : BRASPProgram) (hWF : P.WellFormed)
    (w : List (Fin P.alphSize)) {k i : ℕ} (hk : k < P.ops.length) (hi : i < w.length)
    {q : ℕ → Bool} {sQ : PairBoolExpr} {dQ : BoolExpr}
    (hop : P.ops[k] = .attn .strictFuture .rightmost (.neg sQ) .bot dQ)
    (hq : ∀ j < i, sQ.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false)
      (fun r ↦ ((P.evalVecs w).getD r []).getD j false) = q j)
    (hd : dQ.eval (fun r ↦ ((P.evalVecs w).getD r []).getD i false) = q i) :
    ((P.evalVecs w).getD (P.alphSize + k) []).getD i false = true ↔
      ∀ j ≤ i, q j = true := by
  by_cases hex : ∃ j < i, q j = false
  · classical
    have hfin : (Finset.filter (fun j : Fin i ↦ q j.val = false) Finset.univ).Nonempty := by
      obtain ⟨j, hji, hqj⟩ := hex
      exact ⟨⟨j, hji⟩, by simp [hqj]⟩
    let jMax := (Finset.filter (fun j : Fin i ↦ q j.val = false) Finset.univ).max' hfin
    have hjMem := Finset.max'_mem _ hfin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjMem
    change q jMax.val = false at hjMem
    have hval := getD_evalVecs_strictFuture_rightmost_some P hWF w hk hi hop jMax.isLt
      (by simp only [PairBoolExpr.eval_neg, hq jMax.val jMax.isLt, hjMem]; rfl)
      (fun j' hjj' hj'i ↦ by
        simp only [PairBoolExpr.eval_neg, hq j' hj'i]
        by_contra hne
        have ht : (!q j') = true := Bool.eq_true_of_not_eq_false hne
        simp only [Bool.not_eq_true'] at ht
        have hle : (⟨j', hj'i⟩ : Fin i) ≤ jMax :=
          Finset.le_max' _ (⟨j', hj'i⟩ : Fin i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        exact absurd hjj' (not_lt_of_ge hle))
    rw [hval]
    simp only [PairBoolExpr.eval_bot, Bool.false_eq_true, false_iff, not_forall]
    exact ⟨jMax.val, Nat.le_of_lt jMax.isLt, by rw [hjMem]; decide⟩
  · push Not at hex
    have hval := getD_evalVecs_strictFuture_rightmost P hWF w hk hi hop fun j hji ↦ by
      simp only [PairBoolExpr.eval_neg, hq j hji]
      have hqj : q j = true := Bool.eq_true_of_not_eq_false (hex j hji)
      simp [hqj]
    rw [hval, hd]
    constructor
    · intro hqi j hji
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact Bool.eq_true_of_not_eq_false (hex j hlt)
      · exact hqi
    · intro hall; exact hall i le_rfl


/-! ### Polynomial-Time Computability of `tilingToBRASP` -/

/-- Function-equality wrapper for `ComputableInPolyTime.comp`. -/
theorem comp_of_fun_eq {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : α → β} {g : β → γ} {h : α → γ}
    (hg : ComputableInPolyTime g encB encC) (hf : ComputableInPolyTime f encA encB)
    (heq : ∀ a, g (f a) = h a) : ComputableInPolyTime h encA encC := by
  have hfun : h = g ∘ f := funext fun a ↦ (heq a).symm
  rw [hfun]; exact hg.comp hf

/-- Transport `ComputableInPolyTime` across identically encoded outputs. -/
theorem polyTime_of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {encMid : β ↪ List Bool} {encOut : γ ↪ List Bool}
    {g : α → β} {f : α → γ} (hg : ComputableInPolyTime g encIn encMid)
    (h : ∀ a, encOut (f a) = encMid (g a)) : ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hg
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun a ↦ ?_⟩
  rw [h a]; exact htm a

private abbrev encTok : (ℕ × ℕ) ↪ List Bool := encPair encUnary encNat
private abbrev encToks : List (ℕ × ℕ) ↪ List Bool := encList encTok

private theorem pt_boolTokens :
    ComputableInPolyTime BoolExpr.tokens encBoolExpr encToks :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem pt_pairTokens :
    ComputableInPolyTime PairBoolExpr.tokens encPairBoolExpr encToks :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem pt_bool_of_tokens {α : Type} {encIn : α ↪ List Bool} {f : α → BoolExpr}
    (h : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks) :
    ComputableInPolyTime f encIn encBoolExpr :=
  polyTime_of_enc_eq h fun _ ↦ rfl

private theorem pt_pair_of_tokens {α : Type} {encIn : α ↪ List Bool} {f : α → PairBoolExpr}
    (h : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks) :
    ComputableInPolyTime f encIn encPairBoolExpr :=
  polyTime_of_enc_eq h fun _ ↦ rfl

/-- Polynomial-time `BoolExpr.var`. -/
theorem pt_bool_var {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a ↦ BoolExpr.var (f a)) encIn encBoolExpr := by
  refine pt_bool_of_tokens ?_
  have hbin : ComputableInPolyTime f encIn encNat :=
    comp_of_fun_eq ComputableInPolyTime.unary_to_binary hf fun _ ↦ rfl
  have htok : ComputableInPolyTime (fun a ↦ (2, f a)) encIn encTok :=
    (ComputableInPolyTime.const 2).prod hbin
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    (htok.prod (ComputableInPolyTime.const [])) fun _ ↦ rfl

/-- Polynomial-time `BoolExpr.neg`. -/
theorem pt_bool_neg {α : Type} {encIn : α ↪ List Bool} {f : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BoolExpr.neg (f a)) encIn encBoolExpr := by
  refine pt_bool_of_tokens ?_
  have ht : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks :=
    comp_of_fun_eq pt_boolTokens hf fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    ((ComputableInPolyTime.const (3, 0)).prod ht) fun _ ↦ rfl

private theorem pt_bool_bin {α : Type} {encIn : α ↪ List Bool} (tag : ℕ)
    (mk : BoolExpr → BoolExpr → BoolExpr)
    (htok : ∀ e₁ e₂, (mk e₁ e₂).tokens = (tag, 0) :: (e₁.tokens ++ e₂.tokens))
    {f g : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr)
    (hg : ComputableInPolyTime g encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ mk (f a) (g a)) encIn encBoolExpr := by
  refine pt_bool_of_tokens ?_
  have hf' : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks :=
    comp_of_fun_eq pt_boolTokens hf fun _ ↦ rfl
  have hg' : ComputableInPolyTime (fun a ↦ (g a).tokens) encIn encToks :=
    comp_of_fun_eq pt_boolTokens hg fun _ ↦ rfl
  have happ : ComputableInPolyTime (fun a ↦ (f a).tokens ++ (g a).tokens) encIn encToks :=
    comp_of_fun_eq (ComputableInPolyTime.listAppend encTok) (hf'.prod hg') fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    ((ComputableInPolyTime.const (tag, 0)).prod happ) fun a ↦ (htok (f a) (g a)).symm

/-- Polynomial-time `BoolExpr.and`. -/
theorem pt_bool_and {α : Type} {encIn : α ↪ List Bool} {f g : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr)
    (hg : ComputableInPolyTime g encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BoolExpr.and (f a) (g a)) encIn encBoolExpr :=
  pt_bool_bin 4 .and (fun _ _ ↦ rfl) hf hg

/-- Polynomial-time `BoolExpr.or`. -/
theorem pt_bool_or {α : Type} {encIn : α ↪ List Bool} {f g : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr)
    (hg : ComputableInPolyTime g encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BoolExpr.or (f a) (g a)) encIn encBoolExpr :=
  pt_bool_bin 5 .or (fun _ _ ↦ rfl) hf hg

/-- Polynomial-time `BoolExpr.imp`. -/
theorem pt_bool_imp {α : Type} {encIn : α ↪ List Bool} {f g : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr)
    (hg : ComputableInPolyTime g encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BoolExpr.imp (f a) (g a)) encIn encBoolExpr :=
  pt_bool_or (pt_bool_neg hf) hg

/-- Polynomial-time `BoolExpr.bigAnd`. -/
theorem pt_bool_bigAnd {α : Type} {encIn : α ↪ List Bool} {fs : α → List BoolExpr}
    (hfs : ComputableInPolyTime fs encIn (encList encBoolExpr)) :
    ComputableInPolyTime (fun a ↦ BoolExpr.bigAnd (fs a)) encIn encBoolExpr := by
  refine pt_bool_of_tokens ?_
  have hstep : ComputableInPolyTime (fun p : α × BoolExpr ↦ (4, 0) :: p.2.tokens)
      (encPair encIn encBoolExpr) encToks :=
    comp_of_fun_eq (ComputableInPolyTime.cons encTok)
      ((ComputableInPolyTime.const (4, 0)).prod
        (comp_of_fun_eq pt_boolTokens (ComputableInPolyTime.snd encIn encBoolExpr) fun _ ↦ rfl))
      fun _ ↦ rfl
  have hfm : ComputableInPolyTime (fun a ↦ (fs a).flatMap fun e ↦ (4, 0) :: e.tokens)
      encIn encToks :=
    ComputableInPolyTime.flatMapWithInput hfs hstep
  exact comp_of_fun_eq (ComputableInPolyTime.listAppend encTok)
    (hfm.prod (ComputableInPolyTime.const [(0, 0)])) fun a ↦ (BoolExpr.tokens_bigAnd (fs a)).symm

/-- Polynomial-time `BoolExpr.bigOr`. -/
theorem pt_bool_bigOr {α : Type} {encIn : α ↪ List Bool} {fs : α → List BoolExpr}
    (hfs : ComputableInPolyTime fs encIn (encList encBoolExpr)) :
    ComputableInPolyTime (fun a ↦ BoolExpr.bigOr (fs a)) encIn encBoolExpr := by
  refine pt_bool_of_tokens ?_
  have hstep : ComputableInPolyTime (fun p : α × BoolExpr ↦ (5, 0) :: p.2.tokens)
      (encPair encIn encBoolExpr) encToks :=
    comp_of_fun_eq (ComputableInPolyTime.cons encTok)
      ((ComputableInPolyTime.const (5, 0)).prod
        (comp_of_fun_eq pt_boolTokens (ComputableInPolyTime.snd encIn encBoolExpr) fun _ ↦ rfl))
      fun _ ↦ rfl
  have hfm : ComputableInPolyTime (fun a ↦ (fs a).flatMap fun e ↦ (5, 0) :: e.tokens)
      encIn encToks :=
    ComputableInPolyTime.flatMapWithInput hfs hstep
  exact comp_of_fun_eq (ComputableInPolyTime.listAppend encTok)
    (hfm.prod (ComputableInPolyTime.const [(1, 0)])) fun a ↦ (BoolExpr.tokens_bigOr (fs a)).symm

/-- Polynomial-time `PairBoolExpr.varI`. -/
theorem pt_pair_varI {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.varI (f a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have hbin : ComputableInPolyTime f encIn encNat :=
    comp_of_fun_eq ComputableInPolyTime.unary_to_binary hf fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    (((ComputableInPolyTime.const 2).prod hbin).prod (ComputableInPolyTime.const [])) fun _ ↦ rfl

/-- Polynomial-time `PairBoolExpr.varJ`. -/
theorem pt_pair_varJ {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.varJ (f a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have hbin : ComputableInPolyTime f encIn encNat :=
    comp_of_fun_eq ComputableInPolyTime.unary_to_binary hf fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    (((ComputableInPolyTime.const 3).prod hbin).prod (ComputableInPolyTime.const [])) fun _ ↦ rfl

/-- Polynomial-time `PairBoolExpr.neg`. -/
theorem pt_pair_neg {α : Type} {encIn : α ↪ List Bool} {f : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.neg (f a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have ht : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks :=
    comp_of_fun_eq pt_pairTokens hf fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    ((ComputableInPolyTime.const (4, 0)).prod ht) fun _ ↦ rfl

private theorem pt_pair_bin {α : Type} {encIn : α ↪ List Bool} (tag : ℕ)
    (mk : PairBoolExpr → PairBoolExpr → PairBoolExpr)
    (htok : ∀ e₁ e₂, (mk e₁ e₂).tokens = (tag, 0) :: (e₁.tokens ++ e₂.tokens))
    {f g : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr)
    (hg : ComputableInPolyTime g encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ mk (f a) (g a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have hf' : ComputableInPolyTime (fun a ↦ (f a).tokens) encIn encToks :=
    comp_of_fun_eq pt_pairTokens hf fun _ ↦ rfl
  have hg' : ComputableInPolyTime (fun a ↦ (g a).tokens) encIn encToks :=
    comp_of_fun_eq pt_pairTokens hg fun _ ↦ rfl
  have happ : ComputableInPolyTime (fun a ↦ (f a).tokens ++ (g a).tokens) encIn encToks :=
    comp_of_fun_eq (ComputableInPolyTime.listAppend encTok) (hf'.prod hg') fun _ ↦ rfl
  exact comp_of_fun_eq (ComputableInPolyTime.cons encTok)
    ((ComputableInPolyTime.const (tag, 0)).prod happ) fun a ↦ (htok (f a) (g a)).symm

/-- Polynomial-time `PairBoolExpr.and`. -/
theorem pt_pair_and {α : Type} {encIn : α ↪ List Bool} {f g : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr)
    (hg : ComputableInPolyTime g encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.and (f a) (g a)) encIn encPairBoolExpr :=
  pt_pair_bin 5 .and (fun _ _ ↦ rfl) hf hg

/-- Polynomial-time `PairBoolExpr.or`. -/
theorem pt_pair_or {α : Type} {encIn : α ↪ List Bool} {f g : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr)
    (hg : ComputableInPolyTime g encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.or (f a) (g a)) encIn encPairBoolExpr :=
  pt_pair_bin 6 .or (fun _ _ ↦ rfl) hf hg

/-- Polynomial-time `PairBoolExpr.imp`. -/
theorem pt_pair_imp {α : Type} {encIn : α ↪ List Bool} {f g : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr)
    (hg : ComputableInPolyTime g encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.imp (f a) (g a)) encIn encPairBoolExpr :=
  pt_pair_or (pt_pair_neg hf) hg

/-- Polynomial-time `PairBoolExpr.iff`. -/
theorem pt_pair_iff {α : Type} {encIn : α ↪ List Bool} {f g : α → PairBoolExpr}
    (hf : ComputableInPolyTime f encIn encPairBoolExpr)
    (hg : ComputableInPolyTime g encIn encPairBoolExpr) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.iff (f a) (g a)) encIn encPairBoolExpr :=
  pt_pair_or (pt_pair_and hf hg) (pt_pair_and (pt_pair_neg hf) (pt_pair_neg hg))

/-- Polynomial-time `PairBoolExpr.bigAnd`. -/
theorem pt_pair_bigAnd {α : Type} {encIn : α ↪ List Bool} {fs : α → List PairBoolExpr}
    (hfs : ComputableInPolyTime fs encIn (encList encPairBoolExpr)) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.bigAnd (fs a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have hstep : ComputableInPolyTime (fun p : α × PairBoolExpr ↦ (5, 0) :: p.2.tokens)
      (encPair encIn encPairBoolExpr) encToks :=
    comp_of_fun_eq (ComputableInPolyTime.cons encTok)
      ((ComputableInPolyTime.const (5, 0)).prod
        (comp_of_fun_eq pt_pairTokens (ComputableInPolyTime.snd encIn encPairBoolExpr)
          fun _ ↦ rfl))
      fun _ ↦ rfl
  have hfm : ComputableInPolyTime (fun a ↦ (fs a).flatMap fun e ↦ (5, 0) :: e.tokens)
      encIn encToks :=
    ComputableInPolyTime.flatMapWithInput hfs hstep
  exact comp_of_fun_eq (ComputableInPolyTime.listAppend encTok)
    (hfm.prod (ComputableInPolyTime.const [(0, 0)]))
    fun a ↦ (PairBoolExpr.tokens_bigAnd (fs a)).symm

/-- Polynomial-time `PairBoolExpr.bigOr`. -/
theorem pt_pair_bigOr {α : Type} {encIn : α ↪ List Bool} {fs : α → List PairBoolExpr}
    (hfs : ComputableInPolyTime fs encIn (encList encPairBoolExpr)) :
    ComputableInPolyTime (fun a ↦ PairBoolExpr.bigOr (fs a)) encIn encPairBoolExpr := by
  refine pt_pair_of_tokens ?_
  have hstep : ComputableInPolyTime (fun p : α × PairBoolExpr ↦ (6, 0) :: p.2.tokens)
      (encPair encIn encPairBoolExpr) encToks :=
    comp_of_fun_eq (ComputableInPolyTime.cons encTok)
      ((ComputableInPolyTime.const (6, 0)).prod
        (comp_of_fun_eq pt_pairTokens (ComputableInPolyTime.snd encIn encPairBoolExpr)
          fun _ ↦ rfl))
      fun _ ↦ rfl
  have hfm : ComputableInPolyTime (fun a ↦ (fs a).flatMap fun e ↦ (6, 0) :: e.tokens)
      encIn encToks :=
    ComputableInPolyTime.flatMapWithInput hfs hstep
  exact comp_of_fun_eq (ComputableInPolyTime.listAppend encTok)
    (hfm.prod (ComputableInPolyTime.const [(1, 0)]))
    fun a ↦ (PairBoolExpr.tokens_bigOr (fs a)).symm

/-- Polynomial-time `BRASPOp.poswise`. -/
theorem pt_braspOp_poswise {α : Type} {encIn : α ↪ List Bool} {f : α → BoolExpr}
    (hf : ComputableInPolyTime f encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BRASPOp.poswise (f a)) encIn encBRASPOp := by
  let encR := encPair (encPair encMask encTieBreak)
    (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr))
  have hsum : ComputableInPolyTime (fun a ↦ (Sum.inl (f a) :
      BoolExpr ⊕ ((Mask × TieBreak) × (PairBoolExpr × (PairBoolExpr × BoolExpr)))))
      encIn (encSum encBoolExpr encR) :=
    comp_of_fun_eq (ComputableInPolyTime.sumInl encBoolExpr encR) hf fun _ ↦ rfl
  exact polyTime_of_enc_eq hsum fun _ ↦ by simp [encR]

/-- Polynomial-time `BRASPOp.attn`. -/
theorem pt_braspOp_attn {α : Type} {encIn : α ↪ List Bool} (m : Mask) (tb : TieBreak)
    {s v : α → PairBoolExpr} {d : α → BoolExpr}
    (hs : ComputableInPolyTime s encIn encPairBoolExpr)
    (hv : ComputableInPolyTime v encIn encPairBoolExpr)
    (hd : ComputableInPolyTime d encIn encBoolExpr) :
    ComputableInPolyTime (fun a ↦ BRASPOp.attn m tb (s a) (v a) (d a)) encIn encBRASPOp := by
  let encR := encPair (encPair encMask encTieBreak)
    (encPair encPairBoolExpr (encPair encPairBoolExpr encBoolExpr))
  have hpair : ComputableInPolyTime (fun a ↦ ((m, tb), (s a, (v a, d a)))) encIn encR :=
    (ComputableInPolyTime.const (m, tb)).prod (hs.prod (hv.prod hd))
  have hsum : ComputableInPolyTime (fun a ↦ (Sum.inr ((m, tb), (s a, (v a, d a))) :
      BoolExpr ⊕ ((Mask × TieBreak) × (PairBoolExpr × (PairBoolExpr × BoolExpr)))))
      encIn (encSum encBoolExpr encR) :=
    comp_of_fun_eq (ComputableInPolyTime.sumInr encBoolExpr encR) hpair fun _ ↦ rfl
  exact polyTime_of_enc_eq hsum fun _ ↦ by simp [encR]

/-- Polynomial-time list append. -/
theorem pt_listAppend {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β}
    (hf : ComputableInPolyTime f encIn (encList encB))
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun a ↦ f a ++ g a) encIn (encList encB) :=
  comp_of_fun_eq (ComputableInPolyTime.listAppend encB) (hf.prod hg) fun _ ↦ rfl

/-- Polynomial-time singleton list. -/
theorem pt_singleton {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun a ↦ [f a]) encIn (encList encB) :=
  comp_of_fun_eq (ComputableInPolyTime.cons encB)
    (hf.prod (ComputableInPolyTime.const [])) fun _ ↦ rfl

/-- Polynomial-time `List.range`. -/
theorem pt_range {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a ↦ List.range (f a)) encIn (encList encUnary) :=
  comp_of_fun_eq ComputableInPolyTime.range hf fun _ ↦ rfl


end Papers.arxiv_2510_19315
