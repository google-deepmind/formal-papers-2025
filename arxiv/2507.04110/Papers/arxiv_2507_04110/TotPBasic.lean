module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Ivanashev, "Low Sets and Closure
   Properties of Counting Function Classes", arXiv:2507.04110, https://arxiv.org/abs/2507.04110.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04110.OracleClasses
public import Papers.arxiv_2507_04110.TotPTree
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.GapMachine
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Core Inclusions and Closure Properties of `TotP`

Using `TotP_eq_TotPTree`, this module establishes the inclusions `FP_+ ⊆ TotP ⊆ #P`, the
`GapP = TotP - TotP = TotP - FP` characterizations, decidability of `TotP` supports in `P`,
and closure of `TotP` under addition, precomposition, and scaling by `2 ^ k(x)`.

## Main results

* `Papers.arxiv_2507_04110.FPPos_subset_TotP`, `Papers.arxiv_2507_04110.TotP_subset_SharpP`:
  `FP_+ ⊆ TotP ⊆ #P`.
* `Papers.arxiv_2507_04110.SharpP_add_two_pow_sub_one_mem_TotP`,
  `Papers.arxiv_2507_04110.mem_GapP_iff_exists_TotP_sub_FP`,
  `Papers.arxiv_2507_04110.mem_GapP_iff_exists_TotP_sub_TotP`: `GapP = TotP - TotP = TotP - FP`.
* `Papers.arxiv_2507_04110.TotP.zero_mem`, `Papers.arxiv_2507_04110.TotP.add_mem`,
  `Papers.arxiv_2507_04110.TotP.two_pow_mul_mem`, `Papers.arxiv_2507_04110.TotP.comp_mem`:
  closure properties of `TotP`.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeCTM

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Pruned-tree combinatorial helpers -/

private theorem binaryValue_append_replicate_false' (xs : List Bool) (m : ℕ) :
    BitString.binaryValue (xs ++ List.replicate m false) = BitString.binaryValue xs * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, BitString.binaryValue_snoc, ih]
    simp [Nat.pow_succ]
    ring

private theorem binaryValue_le_append_replicate_false (u : List Bool) (b : Bool) (m : ℕ) :
    BitString.binaryValue (u ++ List.replicate (m + 1) false) ≤
      BitString.binaryValue (u ++ [b] ++ List.replicate m false) := by
  rw [binaryValue_append_replicate_false', binaryValue_append_replicate_false',
    BitString.binaryValue_snoc, pow_succ]
  have : 0 ≤ b.toNat * 2 ^ m := Nat.zero_le _
  nlinarith

private theorem isPrunedTree_prefix_live {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ {u v : List Bool}, (u ++ v).length ≤ p.eval (enc a).length →
      T (a, u ++ v) = true → T (a, u) = true := by
  intro u v
  induction v using List.reverseRecOn with
  | nil => intro _ h; simpa using h
  | append_singleton v b ih =>
    intro hlen hlive
    have hlt : (u ++ v).length < p.eval (enc a).length := by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
    have hparent : T (a, u ++ v) = true := by
      cases h : T (a, u ++ v)
      · have hdead := ((hpruned a).2 (u ++ v) hlt).2 h
        rw [← List.append_assoc] at hlive
        cases b <;> simp_all
      · rfl
    exact ih (by omega) hparent

/-- Number of live leaves at depth `u.length + rem` in the subtree rooted at `u`. -/
private def treeLeaves (T : α × List Bool → Bool) (a : α) (u : List Bool) (rem : ℕ) : ℕ :=
  (Finset.univ.filter fun v : BitString rem => T (a, u ++ List.ofFn v) = true).card

private theorem treeLeaves_zero (T : α × List Bool → Bool) (a : α) (u : List Bool) :
    treeLeaves T a u 0 = if T (a, u) = true then 1 else 0 := by
  unfold treeLeaves
  have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim v Fin.elim0
  rw [huniv, Finset.filter_singleton]
  have hnil : List.ofFn (Fin.elim0 : BitString 0) = [] := by simp
  rw [hnil, List.append_nil]
  split_ifs <;> simp

private theorem treeLeaves_succ (T : α × List Bool → Bool) (a : α) (u : List Bool) (rem : ℕ) :
    treeLeaves T a u (rem + 1) =
      treeLeaves T a (u ++ [false]) rem + treeLeaves T a (u ++ [true]) rem := by
  unfold treeLeaves
  let e : BitString (rem + 1) ≃ Bool × BitString rem :=
    { toFun := fun v => (v 0, fun i => v i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => by ext i; refine Fin.cases rfl (fun j => rfl) i
      right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
  have hofFn (p : Bool × BitString rem) :
      List.ofFn (e.symm p) = p.1 :: List.ofFn p.2 := by
    simp [e, List.ofFn_succ]
  have hcard : (Finset.univ.filter fun v : BitString (rem + 1) =>
      T (a, u ++ List.ofFn v) = true).card =
    (Finset.univ.filter fun p : Bool × BitString rem =>
      T (a, u ++ (p.1 :: List.ofFn p.2)) = true).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hv' : e.symm (e v) = v := e.symm_apply_apply v
      rw [← hofFn (e v), hv']
      exact hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hofFn]; exact hp
  rw [hcard]
  have hsplit : (Finset.univ.filter fun p : Bool × BitString rem =>
      T (a, u ++ (p.1 :: List.ofFn p.2)) = true) =
    (Finset.univ.filter fun w : BitString rem =>
      T (a, u ++ [false] ++ List.ofFn w) = true).image (fun w => (false, w)) ∪
    (Finset.univ.filter fun w : BitString rem =>
      T (a, u ++ [true] ++ List.ofFn w) = true).image (fun w => (true, w)) := by
    ext ⟨b, w⟩
    cases b <;> simp [List.append_assoc]
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · intro w₁ w₂ h; simpa using h
  · intro w₁ w₂ h; simpa using h
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hp2
    cases h

private theorem treeLeaves_pos_of_live {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ (rem : ℕ) (u : List Bool), u.length + rem = p.eval (enc a).length →
      T (a, u) = true → 1 ≤ treeLeaves T a u rem := by
  intro rem
  induction rem with
  | zero => intro u _ hlive; simp [treeLeaves_zero, hlive]
  | succ rem ih =>
    intro u hlen hlive
    rw [treeLeaves_succ]
    rcases ((hpruned a).2 u (by omega)).1 hlive with hL | hR
    · have := ih (u ++ [false]) (by simp; omega) hL; omega
    · have := ih (u ++ [true]) (by simp; omega) hR; omega

private theorem treeLeaves_eq_zero_of_dead {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ (rem : ℕ) (u : List Bool), u.length + rem = p.eval (enc a).length →
      T (a, u) = false → treeLeaves T a u rem = 0 := by
  intro rem
  induction rem with
  | zero => intro u _ hdead; simp [treeLeaves_zero, hdead]
  | succ rem ih =>
    intro u hlen hdead
    rw [treeLeaves_succ]
    have hch := ((hpruned a).2 u (by omega)).2 hdead
    rw [ih (u ++ [false]) (by simp; omega) hch.1, ih (u ++ [true]) (by simp; omega) hch.2]

private theorem treeLeaves_nil (T : α × List Bool → Bool) (a : α) (n : ℕ) :
    treeLeaves T a [] n = Complexity.acceptCount T a n := by
  simp [treeLeaves, Complexity.acceptCount]

private theorem acceptCount_pos_of_isPrunedTree {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    1 ≤ Complexity.acceptCount T a (p.eval (enc a).length) := by
  rw [← treeLeaves_nil]
  exact treeLeaves_pos_of_live hpruned a (p.eval (enc a).length) [] (by simp) (hpruned a).1

/-! ### Leftmost live path and non-leftmost subtree pruning -/

/-- One greedy step following the leftmost live child in `T`. -/
private def leftmostStep (T : α × List Bool → Bool) (a : α) (u : List Bool) : List Bool :=
  u ++ [!(T (a, u ++ [false]))]

/-- The unique leftmost live path of length `d` in a pruned binary tree `T`. -/
private def leftmostPath (T : α × List Bool → Bool) (a : α) (d : ℕ) : List Bool :=
  (leftmostStep T a)^[d] []

private theorem length_leftmostPath (T : α × List Bool → Bool) (a : α) (d : ℕ) :
    (leftmostPath T a d).length = d := by
  unfold leftmostPath
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simp [leftmostStep, ih]

private theorem leftmostPath_take (T : α × List Bool → Bool) (a : α) {k d : ℕ} (hk : k ≤ d) :
    (leftmostPath T a d).take k = leftmostPath T a k := by
  induction d with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ d ih =>
    rcases hk.lt_or_eq with hlt | rfl
    · have hle : k ≤ d := Nat.lt_succ_iff.mp hlt
      unfold leftmostPath
      rw [Function.iterate_succ_apply']
      change ((leftmostPath T a d) ++ [_]).take k = _
      rw [List.take_append_of_le_length (by rw [length_leftmostPath]; exact hle)]
      exact ih hle
    · rw [List.take_of_length_le (by rw [length_leftmostPath])]

private theorem leftmostPath_live {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ {d : ℕ}, d ≤ p.eval (enc a).length → T (a, leftmostPath T a d) = true := by
  intro d
  induction d with
  | zero => intro _; exact (hpruned a).1
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    unfold leftmostPath
    rw [Function.iterate_succ_apply']
    change T (a, leftmostPath T a d ++ [!(T (a, leftmostPath T a d ++ [false]))]) = true
    have hlt : (leftmostPath T a d).length < p.eval (enc a).length := by
      rw [length_leftmostPath]; omega
    cases hL : T (a, leftmostPath T a d ++ [false])
    · rcases ((hpruned a).2 _ hlt).1 hprev with h | h
      · simp [hL] at h
      · simpa [hL] using h
    · simp [hL]

private theorem leftmostPath_getD_true_imp_left_dead (T : α × List Bool → Bool) (a : α)
    {d i : ℕ} (hi : i < d) (hbit : (leftmostPath T a d).getD i false = true) :
    T (a, (leftmostPath T a d).take i ++ [false]) = false := by
  have htake : (leftmostPath T a d).take (i + 1) = leftmostPath T a (i + 1) :=
    leftmostPath_take T a (by omega)
  have htakei : (leftmostPath T a d).take i = leftmostPath T a i :=
    leftmostPath_take T a (by omega)
  have hstep : leftmostPath T a (i + 1) =
      leftmostPath T a i ++ [!(T (a, leftmostPath T a i ++ [false]))] := by
    unfold leftmostPath; rw [Function.iterate_succ_apply']; rfl
  have hget : (leftmostPath T a d).getD i false =
      ((leftmostPath T a d).take (i + 1)).getD i false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self i)]
  have hlen_i : (leftmostPath T a i).length = i := length_leftmostPath T a i
  rw [htake, hstep] at hget
  conv_rhs at hget =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen_i.le, hlen_i, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  rw [hget] at hbit
  rw [htakei]
  simpa using hbit

private theorem eq_leftmostPath_of_all_left_dead {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α)
    {w : List Bool} (hwlen : w.length = p.eval (enc a).length) (hwlive : T (a, w) = true)
    (hleft : ∀ i < p.eval (enc a).length,
      w.getD i false = true → T (a, w.take i ++ [false]) = false) :
    w = leftmostPath T a (p.eval (enc a).length) := by
  have hprefix : ∀ k ≤ p.eval (enc a).length, w.take k = leftmostPath T a k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have htake_succ : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      have hlp_succ : leftmostPath T a (k + 1) =
          leftmostPath T a k ++ [!(T (a, leftmostPath T a k ++ [false]))] := by
        unfold leftmostPath; rw [Function.iterate_succ_apply']; rfl
      rw [htake_succ, hlp_succ, hprev]
      congr 1
      have hw_take_live : T (a, w.take (k + 1)) = true := by
        refine isPrunedTree_prefix_live hpruned a (v := w.drop (k + 1)) ?_ ?_
        · rw [List.take_append_drop, hwlen]
        · rw [List.take_append_drop]; exact hwlive
      rw [htake_succ, hprev] at hw_take_live
      cases hwk : w[k]'(by omega)
      · rw [hwk] at hw_take_live
        simp [hw_take_live]
      · have hget : w.getD k false = true := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < w.length), hwk]
        have hdead := hleft k (by omega) hget
        rw [hprev] at hdead
        simp [hdead]
  have := hprefix (p.eval (enc a).length) le_rfl
  rwa [List.take_of_length_le (by omega)] at this

private theorem computableInPolyTime_leftmostPath {enc : α ↪ List Bool}
    {T : α × List Bool → Bool} (hT : ComputableInPolyTime T (encPair enc encBits) encBool)
    (p : Polynomial ℕ) :
    ComputableInPolyTime (fun a => leftmostPath T a (p.eval (enc a).length)) enc encBits := by
  have hcount : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary := by
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : α × List Bool => leftmostStep T q.1 q.2) (encPair enc encBits) encBits := by
    unfold leftmostStep
    have hqF : ComputableInPolyTime (fun q : α × List Bool => (q.1, q.2 ++ [false]))
        (encPair enc encBits) (encPair enc encBits) :=
      (ComputableInPolyTime.fst enc encBits).prod
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd enc encBits) (.const [false]))
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd enc encBits)
      (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_not.comp (hT.comp hqF)) (.const []))
  refine (ComputableInPolyTime.iterateWith_spec (par := id) (count :=
    fun a => p.eval (enc a).length)
    (init := fun _ => []) (step := leftmostStep T)
    ComputableInPolyTime.id' hcount (.const []) hstep
    (fun _ i u => u.length = i) (fun _ => rfl)
    (fun _ i u _ hu => by simp [leftmostStep, hu])
    (size := fun a => p.eval (enc a).length)
    (by
      have hpoly : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary := by
        fun_prop
      exact hpoly.polyBounded)
    (fun _ i u hi hu => by simpa [hu] using hi)).1

/-- `hasNonLeftmost T p a u` holds iff `u` is a live node of `T` whose subtree contains at least
one live leaf strictly different from the unique leftmost live leaf `leftmostPath T a D`. -/
private def hasNonLeftmost (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (T : α × List Bool → Bool) (a : α) (u : List Bool) : Bool :=
  let D := p.eval (enc a).length
  let w0 := leftmostPath T a D
  T (a, u) &&
    (decide (u ≠ w0.take u.length) ||
      (List.range D).any fun i =>
        decide (u.length ≤ i) && !(w0.getD i false) && T (a, w0.take i ++ [true]))

private theorem computableInPolyTime_hasNonLeftmost {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {T : α × List Bool → Bool}
    (hT : ComputableInPolyTime T (encPair enc encBits) encBool) :
    ComputableInPolyTime (fun q : α × List Bool => hasNonLeftmost enc p T q.1 q.2)
      (encPair enc encBits) encBool := by
  let E := encPair enc encBits
  have ha : ComputableInPolyTime (fun q : α × List Bool => q.1) E enc :=
    ComputableInPolyTime.fst enc encBits
  have hu : ComputableInPolyTime (fun q : α × List Bool => q.2) E encBits :=
    ComputableInPolyTime.snd enc encBits
  have hD : ComputableInPolyTime (fun q : α × List Bool => p.eval (enc q.1).length) E encUnary :=
    ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)).comp ha
  have hw0 : ComputableInPolyTime
      (fun q : α × List Bool => leftmostPath T q.1 (p.eval (enc q.1).length)) E encBits :=
    (computableInPolyTime_leftmostPath hT p).comp ha
  have hulen : ComputableInPolyTime (fun q : α × List Bool => q.2.length) E encUnary :=
    (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
  have hne : ComputableInPolyTime (fun q : α × List Bool =>
      decide (q.2 ≠ (leftmostPath T q.1 (p.eval (enc q.1).length)).take q.2.length)) E encBool :=
    ComputableInPolyTime.decide_ne hu (ComputableInPolyTime.bitsTakeWithInput hw0 hulen)
  have hrange : ComputableInPolyTime
      (fun q : α × List Bool => List.range (p.eval (enc q.1).length)) E (encList encUnary) :=
    ComputableInPolyTime.range.comp hD
  have htest : ComputableInPolyTime
      (fun r : (α × List Bool) × ℕ =>
        decide (r.1.2.length ≤ r.2) &&
          !((leftmostPath T r.1.1 (p.eval (enc r.1.1).length)).getD r.2 false) &&
          T (r.1.1, (leftmostPath T r.1.1 (p.eval (enc r.1.1).length)).take r.2 ++ [true]))
      (encPair E encUnary) encBool := by
    let E' := encPair E encUnary
    have hq : ComputableInPolyTime (fun r : (α × List Bool) × ℕ => r.1) E' E :=
      ComputableInPolyTime.fst E encUnary
    have hi : ComputableInPolyTime (fun r : (α × List Bool) × ℕ => r.2) E' encUnary :=
      ComputableInPolyTime.snd E encUnary
    have hw0' := hw0.comp hq
    have hle := ComputableInPolyTime.unary_le' (hulen.comp hq) hi
    have hbit := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hw0' hi false)
    have hright := hT.comp
      ((ha.comp hq).prod
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.bitsTakeWithInput hw0' hi) (.const [true])))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hle hbit) hright
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (q : α × List Bool) (i : ℕ) =>
      decide (q.2.length ≤ i) &&
        !((leftmostPath T q.1 (p.eval (enc q.1).length)).getD i false) &&
        T (q.1, (leftmostPath T q.1 (p.eval (enc q.1).length)).take i ++ [true]))
    hrange htest
  exact ComputableInPolyTime.bool_and' hT (ComputableInPolyTime.bool_or' hne hany)

private theorem hasNonLeftmost_leaf_iff {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (a : α) {w : List Bool} (hw : w.length = p.eval (enc a).length) :
    hasNonLeftmost enc p T a w = true ↔
      T (a, w) = true ∧ w ≠ leftmostPath T a (p.eval (enc a).length) := by
  unfold hasNonLeftmost
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.not_eq_true']
  have htake : (leftmostPath T a (p.eval (enc a).length)).take w.length =
      leftmostPath T a (p.eval (enc a).length) := by
    rw [hw, List.take_of_length_le (by rw [length_leftmostPath])]
  rw [htake]
  constructor
  · rintro ⟨hlive, hne | ⟨i, hi, ⟨hle, _⟩, _⟩⟩
    · exact ⟨hlive, hne⟩
    · omega
  · rintro ⟨hlive, hne⟩
    exact ⟨hlive, Or.inl hne⟩

private theorem hasNonLeftmost_pruned_step {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α)
    {u : List Bool} (hlt : u.length < p.eval (enc a).length) :
    (hasNonLeftmost enc p T a u = true →
      hasNonLeftmost enc p T a (u ++ [false]) = true ∨
      hasNonLeftmost enc p T a (u ++ [true]) = true) ∧
    (hasNonLeftmost enc p T a u = false →
      hasNonLeftmost enc p T a (u ++ [false]) = false ∧
      hasNonLeftmost enc p T a (u ++ [true]) = false) := by
  set D := p.eval (enc a).length
  set w0 := leftmostPath T a D
  have hw0len : w0.length = D := length_leftmostPath T a D
  have hw0take : w0.take (u.length + 1) = w0.take u.length ++ [w0.getD u.length false] := by
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : u.length < w0.length)]
  constructor
  · intro h
    simp only [hasNonLeftmost, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range, Bool.not_eq_true'] at h
    rcases h with ⟨hlive, hne | ⟨i, hi, ⟨hle, hw0i⟩, hright⟩⟩
    · -- `u ≠ w0.take u.length`, so any live child also differs from `w0.take (u.length + 1)`
      rcases ((hpruned a).2 u hlt).1 hlive with hL | hR
      · left
        simp only [hasNonLeftmost, hL, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        left
        intro heq
        have hlen' : (u ++ [false]).length = u.length + 1 := by simp
        rw [hlen', hw0take] at heq
        exact hne (List.append_inj_left' heq (by simp))
      · right
        simp only [hasNonLeftmost, hR, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
        left
        intro heq
        have hlen' : (u ++ [true]).length = u.length + 1 := by simp
        rw [hlen', hw0take] at heq
        exact hne (List.append_inj_left' heq (by simp))
    · -- `u` may equal `w0.take u.length`, and there is a branching point `i ≥ u.length`
      by_cases heq : u = w0.take u.length
      · by_cases hi_eq : i = u.length
        · -- Branching right here: `u ++ [true]` is live and differs from `w0.take (u.length + 1)`
          subst hi_eq
          right
          rw [← heq] at hright
          simp only [hasNonLeftmost, hright, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
          left
          intro hcontra
          have hlen' : (u ++ [true]).length = u.length + 1 := by simp
          rw [hlen', hw0take] at hcontra
          have hb := List.append_inj_right' hcontra (by simp)
          have hw0i' : w0.getD u.length false = false := hw0i
          simp only [List.cons.injEq, and_true] at hb
          rw [hw0i'] at hb; cases hb
        · -- Branching strictly below (`i ≥ u.length + 1`), follow `w0.getD u.length false`!
          have hlive_next : T (a, u ++ [w0.getD u.length false]) = true := by
            have hcat : u ++ [w0.getD u.length false] = w0.take (u.length + 1) := by
              rw [hw0take, ← heq]
            rw [hcat, leftmostPath_take T a (by omega)]
            exact leftmostPath_live hpruned a (by omega)
          have hmem : hasNonLeftmost enc p T a (u ++ [w0.getD u.length false]) = true := by
            simp only [hasNonLeftmost, hlive_next, Bool.true_and, Bool.or_eq_true,
              List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true']
            right
            exact ⟨i, hi, ⟨by simp; omega, hw0i⟩, hright⟩
          cases hb : w0.getD u.length false <;> rw [hb] at hmem
          · exact Or.inl hmem
          · exact Or.inr hmem
      · -- `u ≠ w0.take u.length` already
        rcases ((hpruned a).2 u hlt).1 hlive with hL | hR
        · left
          simp only [hasNonLeftmost, hL, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
          left
          intro hcontra
          have hlen' : (u ++ [false]).length = u.length + 1 := by simp
          rw [hlen', hw0take] at hcontra
          exact heq (List.append_inj_left' hcontra (by simp))
        · right
          simp only [hasNonLeftmost, hR, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
          left
          intro hcontra
          have hlen' : (u ++ [true]).length = u.length + 1 := by simp
          rw [hlen', hw0take] at hcontra
          exact heq (List.append_inj_left' hcontra (by simp))
  · intro hdead
    have hchild (b : Bool) : hasNonLeftmost enc p T a (u ++ [b]) = false := by
      by_contra htrue
      simp only [Bool.not_eq_false] at htrue
      simp only [hasNonLeftmost, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.any_eq_true, List.mem_range, Bool.not_eq_true'] at htrue
      have hlive_u : T (a, u) = true :=
        isPrunedTree_prefix_live hpruned a (v := [b]) (by simp; omega) htrue.1
      have hcontra : hasNonLeftmost enc p T a u = true := by
        simp only [hasNonLeftmost, hlive_u, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
          List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
        by_cases heq : u = w0.take u.length
        · right
          rcases htrue.2 with hne | ⟨i, hi, ⟨hle, hw0i⟩, hright⟩
          · -- `u = w0.take u.length` but `u ++ [b] ≠ w0.take (u.length + 1)`
            have hlen' : (u ++ [b]).length = u.length + 1 := by simp
            rw [hlen', hw0take, ← heq] at hne
            have hbne : b ≠ w0.getD u.length false := fun h => hne (by simp [h])
            cases hb : b
            · -- `b = false`, so `w0.getD u.length false = true`; contradicts `u ++ [false]` live
              subst hb
              have hw0_true : w0.getD u.length false = true := by
                cases h : w0.getD u.length false
                · rw [h] at hbne; exact absurd rfl hbne
                · rfl
              have hdead_l := leftmostPath_getD_true_imp_left_dead T a hlt hw0_true
              rw [← heq] at hdead_l
              exact absurd htrue.1 (by simp [hdead_l])
            · -- `b = true`, so `w0.getD u.length false = false` and `u ++ [true]` is live!
              subst hb
              have hw0_false : w0.getD u.length false = false := by
                cases h : w0.getD u.length false
                · rfl
                · rw [h] at hbne; exact absurd rfl hbne
              exact ⟨u.length, hlt, ⟨le_rfl, hw0_false⟩, by rw [← heq]; exact htrue.1⟩
          · exact ⟨i, hi, ⟨by simp at hle; omega, hw0i⟩, hright⟩
        · exact Or.inl heq
      rw [hcontra] at hdead; cases hdead
    exact ⟨hchild false, hchild true⟩

private theorem acceptCount_hasNonLeftmost {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    Complexity.acceptCount (fun q => hasNonLeftmost enc p T q.1 q.2) a (p.eval (enc a).length) =
      Complexity.acceptCount T a (p.eval (enc a).length) - 1 := by
  set D := p.eval (enc a).length
  set w0 := leftmostPath T a D
  have hw0len : w0.length = D := length_leftmostPath T a D
  let b0 : BitString D := fun i => w0[i.val]'(by omega)
  have hb0_ofFn : List.ofFn b0 = w0 := by
    apply List.ext_getElem (by simp [hw0len])
    intro i hi _; simp [b0]
  have hb0_mem : b0 ∈ Finset.univ.filter (fun w : BitString D => T (a, List.ofFn w) = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb0_ofFn]
    exact leftmostPath_live hpruned a le_rfl
  have hset : (Finset.univ.filter fun w : BitString D =>
      hasNonLeftmost enc p T a (List.ofFn w) = true) =
      (Finset.univ.filter fun w : BitString D => T (a, List.ofFn w) = true).erase b0 := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      hasNonLeftmost_leaf_iff a (List.length_ofFn)]
    constructor
    · rintro ⟨hlive, hne⟩
      exact ⟨fun h => hne (by rw [h, hb0_ofFn]), hlive⟩
    · rintro ⟨hne, hlive⟩
      exact ⟨hlive, fun h => hne (List.ofFn_injective (h.trans hb0_ofFn.symm))⟩
  unfold Complexity.acceptCount
  rw [hset, Finset.card_erase_of_mem hb0_mem]

private theorem hasNonLeftmost_nil_iff {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    hasNonLeftmost enc p T a [] = true ↔
      0 < Complexity.acceptCount T a (p.eval (enc a).length) - 1 := by
  rw [← acceptCount_hasNonLeftmost hpruned a]
  set D := p.eval (enc a).length
  constructor
  · intro h
    -- By pruned step, a live root yields at least one leaf
    have hpos : ∀ (rem : ℕ) (u : List Bool), u.length + rem = D →
        hasNonLeftmost enc p T a u = true →
        1 ≤ treeLeaves (fun q => hasNonLeftmost enc p T q.1 q.2) a u rem := by
      intro rem
      induction rem with
      | zero => intro u _ hlive; simp [treeLeaves_zero, hlive]
      | succ rem ih =>
        intro u hlen hlive
        rw [treeLeaves_succ]
        rcases (hasNonLeftmost_pruned_step hpruned a (by omega)).1 hlive with hL | hR
        · have := ih (u ++ [false]) (by simp; omega) hL; omega
        · have := ih (u ++ [true]) (by simp; omega) hR; omega
    have := hpos D [] (by simp) h
    rw [treeLeaves_nil] at this; omega
  · intro hpos
    by_contra hfalse
    simp only [Bool.not_eq_true] at hfalse
    have hzero : ∀ (rem : ℕ) (u : List Bool), u.length + rem = D →
        hasNonLeftmost enc p T a u = false →
        treeLeaves (fun q => hasNonLeftmost enc p T q.1 q.2) a u rem = 0 := by
      intro rem
      induction rem with
      | zero => intro u _ hdead; simp [treeLeaves_zero, hdead]
      | succ rem ih =>
        intro u hlen hdead
        rw [treeLeaves_succ]
        have hch := (hasNonLeftmost_pruned_step hpruned a (by omega)).2 hdead
        rw [ih (u ++ [false]) (by simp; omega) hch.1, ih (u ++ [true]) (by simp; omega) hch.2]
    have := hzero D [] (by simp) hfalse
    rw [treeLeaves_nil] at this; omega

/-! ### Fundamental inclusions: `FP_+ ⊆ TotP ⊆ #P` -/

/-- `FP_+ ⊆ TotP`: every non-negative polynomial-time computable function belongs to `TotP`. -/
theorem FPPos_subset_TotP (enc : α ↪ List Bool) : FPPos enc ⊆ TotP enc := by
  rw [TotP_eq_TotPTree]
  intro f hf
  obtain ⟨p, hp⟩ := hf.polyBounded_length.exists_polynomial
  let q : Polynomial ℕ := p + 1
  let T : α × List Bool → Bool := fun x =>
    decide (BitString.binaryValue
      (x.2 ++ List.replicate (q.eval (enc x.1).length - x.2.length) false) ≤ f x.1)
  have hlt_pow (a : α) : f a < 2 ^ q.eval (enc a).length := by
    have hlen : (encNat (f a)).length ≤ p.eval (enc a).length := hp a
    have hsize : (f a).size ≤ (encNat (f a)).length := by
      change (f a).size ≤ (f a).bits.length
      rw [Nat.size_eq_bits_len]
    have hlt : f a < 2 ^ (f a).size := Nat.lt_size_self (f a)
    have hq : (f a).size ≤ q.eval (enc a).length := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_one]; omega
    exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) hq)
  refine ⟨q, T, ?_, ?_, ?_⟩
  · -- `T` is computable in polynomial time
    have hD : ComputableInPolyTime (fun x : α × List Bool => q.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      ((ComputableInPolyTime.unary_eval q).comp
        (ComputableInPolyTime.encoding_length enc)).comp (ComputableInPolyTime.fst enc encBits)
    have hlen : ComputableInPolyTime (fun x : α × List Bool => x.2.length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.length encBool (encL := encBits)).comp
        (ComputableInPolyTime.snd enc encBits)
    have hpad : ComputableInPolyTime
        (fun x : α × List Bool =>
          x.2 ++ List.replicate (q.eval (enc x.1).length - x.2.length) false)
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd enc encBits)
        (ComputableInPolyTime.bitsReplicate false |>.comp
          (ComputableInPolyTime.unary_sub.comp (hD.prod hlen)))
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.bitsBinaryValue.comp hpad)
      (hf.comp (ComputableInPolyTime.fst enc encBits))
  · -- `IsPrunedTree enc q T`
    intro a
    refine ⟨?_, ?_⟩
    · simp only [T, List.nil_append, List.length_nil, Nat.sub_zero, decide_eq_true_eq]
      have h0 : BitString.binaryValue (List.replicate (q.eval (enc a).length) false) = 0 := by
        simpa [BitString.binaryValue] using
          binaryValue_append_replicate_false' [] (q.eval (enc a).length)
      rw [h0]; exact Nat.zero_le _
    · intro u hlt
      have hexp : q.eval (enc a).length - u.length =
          (q.eval (enc a).length - (u.length + 1)) + 1 := by omega
      constructor
      · intro hlive
        left
        simp only [T, decide_eq_true_eq, List.length_append, List.length_singleton] at hlive ⊢
        have heq : u ++ [false] ++ List.replicate (q.eval (enc a).length - (u.length + 1)) false =
            u ++ List.replicate (q.eval (enc a).length - u.length) false := by
          rw [List.append_assoc, hexp, List.replicate_succ]; rfl
        rwa [heq]
      · intro hdead
        have hch (b : Bool) : T (a, u ++ [b]) = false := by
          simp only [T, decide_eq_false_iff_not, Nat.not_le, List.length_append,
            List.length_singleton] at hdead ⊢
          have hle := binaryValue_le_append_replicate_false u b
            (q.eval (enc a).length - (u.length + 1))
          rw [← hexp] at hle
          exact lt_of_lt_of_le hdead hle
        exact ⟨hch false, hch true⟩
  · -- Exact leaf count `f a + 1`
    intro a
    set D := q.eval (enc a).length with hD_def
    have hcard : Complexity.acceptCount T a D = f a + 1 := by
      unfold Complexity.acceptCount
      have hbij : (Finset.univ.filter fun w : BitString D => T (a, List.ofFn w) = true).card =
          (Finset.range (f a + 1)).card := by
        refine Finset.card_bij (fun w _ => BitString.binaryValue (List.ofFn w)) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, ← hD_def, List.length_ofFn,
            Nat.sub_self, List.replicate_zero, List.append_nil, decide_eq_true_eq] at hw
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hw)
        · intro w₁ _ w₂ _ h
          exact List.ofFn_injective
            (BitString.binaryValue_injective_of_length_eq (by simp) h)
        · intro k hk
          have hkle : k ≤ f a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hklt : k < 2 ^ D := lt_of_le_of_lt hkle (hlt_pow a)
          obtain ⟨w, hval⟩ := BitString.exists_binaryValue_eq hklt
          refine ⟨w, ?_, hval⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, ← hD_def, List.length_ofFn,
            Nat.sub_self, List.replicate_zero, List.append_nil, decide_eq_true_eq, hval]
          exact hkle
      rw [hbij, Finset.card_range]
    rw [hcard, Nat.add_sub_cancel]

/-- `TotP ⊆ #P`: dropping the unique leftmost live leaf turns any pruned binary tree into a
`#P` verifier. -/
theorem TotP_subset_SharpP (enc : α ↪ List Bool) : TotP enc ⊆ SharpP enc := by
  rw [TotP_eq_TotPTree]
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  refine mem_SharpP.mpr ⟨p, fun q => hasNonLeftmost enc p T q.1 q.2,
    computableInPolyTime_hasNonLeftmost hT, fun a => ?_⟩
  rw [acceptCount_hasNonLeftmost hpruned a, hcount a]

/-- Every `TotP` function has a polynomial-time decidable support `{a | 0 < f a} ∈ P`. -/
theorem setOf_pos_mem_P_of_mem_TotP {f : α → ℕ} (hf : f ∈ TotP enc) :
    {a | 0 < f a} ∈ P enc := by
  rw [TotP_eq_TotPTree] at hf
  obtain ⟨p, T, hT, hpruned, hcount⟩ := hf
  refine ⟨fun a => hasNonLeftmost enc p T a [],
    (computableInPolyTime_hasNonLeftmost hT).comp
      (ComputableInPolyTime.id'.prod (.const [])), fun a => ?_⟩
  simp only [Set.mem_ofPred_eq, hasNonLeftmost_nil_iff hpruned a, hcount a]

/-- Shifting any `#P` function by `2 ^ p(|x|) - 1` lands in `TotP`. -/
theorem SharpP_add_two_pow_sub_one_mem_TotP {f : α → ℕ} (hf : f ∈ SharpP enc) :
    ∃ p : Polynomial ℕ, (fun a => f a + (2 ^ p.eval (enc a).length - 1)) ∈ TotP enc := by
  obtain ⟨p, V, hV, hcount⟩ := mem_SharpP.mp hf
  obtain ⟨k, State, hfin, machine, clock, hnon, hmach⟩ :=
    exists_signed_verifier_machine enc p (fun q => !V q)
      (ComputableInPolyTime.bool_not.comp hV) true
  refine ⟨p, k, State, hfin, machine, clock, hnon, fun a => ?_⟩
  obtain ⟨hhalt, hacc, hrej⟩ := hmach a
  refine ⟨hhalt, ?_⟩
  have hnot_count : Complexity.acceptCount (fun q => !V q) a (p.eval (enc a).length) =
      2 ^ p.eval (enc a).length - f a := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (BitString (p.eval (enc a).length))))
      (fun w => V (a, List.ofFn w) = true)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    apply Nat.eq_sub_of_add_eq'
    rw [hcount a]
    unfold Complexity.acceptCount
    convert hsum using 2
    congr 1
  have hfle : f a ≤ 2 ^ p.eval (enc a).length := by
    rw [hcount a]; exact Complexity.acceptCount_le_two_pow
  have htot : (machine.branches (clock.eval (enc a).length)
      (Cfg.init machine.initial (enc a))).card =
      machine.acceptCount (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) +
      machine.rejectCount (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)) := by
    rw [MultiTapeCTM.acceptCount, MultiTapeCTM.rejectCount,
      hhalt.branchCount_eq_countP, hhalt.branchCount_eq_countP]
    have hcard_eq : (machine.branches (clock.eval (enc a).length)
        (Cfg.init machine.initial (enc a))).card =
        (machine.runList (clock.eval (enc a).length)
          (Cfg.init machine.initial (enc a))).length := by
      have hlen_c : (machine.runList (clock.eval (enc a).length)
          (Cfg.init machine.initial (enc a))).length =
          (machine.runList (clock.eval (enc a).length)
            (Cfg.init machine.initial (enc a))).countP (fun _ => true) :=
        (congrFun List.countP_true _).symm
      rw [hlen_c, ← hhalt.branchCount_eq_countP (verdict := fun _ => true)]
      unfold branchCount
      have hfil : ∀ choices ∈ machine.branches (clock.eval (enc a).length)
          (Cfg.init machine.initial (enc a)),
          (machine.runBranch (Cfg.init machine.initial (enc a)) choices).any
            (fun _ => true) = true := by
        intro choices hc
        obtain ⟨_, final, hrun, _⟩ := (machine.mem_branches_iff _ _ _).mp hc
        rw [hrun]; rfl
      rw [Finset.filter_true_of_mem hfil]
    rw [hcard_eq]
    have hpart := List.length_eq_countP_add_countP
      (l := machine.runList (clock.eval (enc a).length) (Cfg.init machine.initial (enc a)))
      (fun final : Cfg k Bool State (enc a) => final.output == [true])
    convert hpart using 2
    apply List.countP_congr
    intro final _; simp
  have hpos : 1 ≤ 2 ^ p.eval (enc a).length := Nat.one_le_two_pow
  simp only [↓reduceIte] at hacc hrej
  rw [htot, hacc, hrej, hnot_count]
  dsimp only; omega

/-- `GapP = TotP - FP_+` and `GapP = TotP - TotP` (and `GapP = #P - FP_+`). -/
theorem mem_GapP_iff_exists_SharpP_sub_FPPos {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f ∈ SharpP enc, ∃ h ∈ FPPos enc, ∀ a, g a = (f a : ℤ) - (h a : ℤ) := by
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, hg⟩
    obtain ⟨p, V₂, hV₂, hcount₂⟩ := mem_SharpP.mp hf₂
    let f₂c : α → ℕ := fun a => 2 ^ p.eval (enc a).length - f₂ a
    have hf₂c : f₂c ∈ SharpP enc := by
      refine mem_SharpP.mpr ⟨p, fun q => !V₂ q, ComputableInPolyTime.bool_not.comp hV₂, fun a => ?_⟩
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitString (p.eval (enc a).length))))
        (fun w => V₂ (a, List.ofFn w) = true)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
      dsimp only [f₂c]
      symm
      apply Nat.eq_sub_of_add_eq'
      rw [hcount₂ a]
      unfold Complexity.acceptCount
      convert hsum using 2
      congr 1
    have hpow : (fun a => 2 ^ p.eval (enc a).length) ∈ FPPos enc :=
      ComputableInPolyTime.binary_two_pow.comp
        ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc))
    refine ⟨fun a => f₁ a + f₂c a, SharpP.add_mem hf₁ hf₂c,
      fun a => 2 ^ p.eval (enc a).length, hpow, fun a => ?_⟩
    have hle : f₂ a ≤ 2 ^ p.eval (enc a).length := by
      rw [hcount₂ a]; exact Complexity.acceptCount_le_two_pow
    dsimp only; rw [hg a]; dsimp only [f₂c]; omega
  · rintro ⟨f, hf, h, hh, hg⟩
    exact ⟨f, hf, h, TotP_subset_SharpP enc (FPPos_subset_TotP enc hh), hg⟩

theorem mem_GapP_iff_exists_TotP_sub_FPPos {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f ∈ TotP enc, ∃ h ∈ FPPos enc, ∀ a, g a = (f a : ℤ) - (h a : ℤ) := by
  constructor
  · intro hg
    obtain ⟨f, hf, h, hh, hgh⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
    obtain ⟨p, hshift⟩ := SharpP_add_two_pow_sub_one_mem_TotP hf
    have hpow_sub : (fun a => 2 ^ p.eval (enc a).length - 1) ∈ FPPos enc :=
      ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)))
        (.const 1)
    refine ⟨fun a => f a + (2 ^ p.eval (enc a).length - 1), hshift,
      fun a => h a + (2 ^ p.eval (enc a).length - 1),
      ComputableInPolyTime.binary_add' hh hpow_sub, fun a => ?_⟩
    rw [hgh a]; push_cast; ring
  · rintro ⟨f, hf, h, hh, hg⟩
    exact ⟨f, TotP_subset_SharpP enc hf, h, TotP_subset_SharpP enc (FPPos_subset_TotP enc hh), hg⟩

theorem mem_GapP_iff_exists_TotP_sub_TotP {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f ∈ TotP enc, ∃ h ∈ TotP enc, ∀ a, g a = (f a : ℤ) - (h a : ℤ) := by
  constructor
  · intro hg
    obtain ⟨f, hf, h, hh, hgh⟩ := mem_GapP_iff_exists_TotP_sub_FPPos.mp hg
    exact ⟨f, hf, h, FPPos_subset_TotP enc hh, hgh⟩
  · rintro ⟨f, hf, h, hh, hg⟩
    exact ⟨f, TotP_subset_SharpP enc hf, h, TotP_subset_SharpP enc hh, hg⟩

theorem mem_GapP_iff_exists_TotP_sub_FP {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f ∈ TotP enc, ∃ h ∈ FP enc, ∀ a, g a = (f a : ℤ) - h a := by
  constructor
  · intro hg
    obtain ⟨f, hf, h, hh, hgh⟩ := mem_GapP_iff_exists_TotP_sub_FPPos.mp hg
    exact ⟨f, hf, fun a => (h a : ℤ), ComputableInPolyTime.intBin_natCast.comp hh, hgh⟩
  · rintro ⟨f, hf, h, hh, hg⟩
    have hpos : (fun a => (h a).toNat) ∈ FPPos enc :=
      ComputableInPolyTime.intBin_toNat.comp hh
    have hneg : (fun a => (-h a).toNat) ∈ FPPos enc :=
      ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp hh)
    refine ⟨fun a => f a + (-h a).toNat,
      SharpP.add_mem (TotP_subset_SharpP enc hf)
        (TotP_subset_SharpP enc (FPPos_subset_TotP enc hneg)),
      fun a => (h a).toNat,
      TotP_subset_SharpP enc (FPPos_subset_TotP enc hpos), fun a => ?_⟩
    dsimp only; rw [hg a]; omega

theorem mem_GapP_iff_exists_SharpP_sub_FP {g : α → ℤ} :
    g ∈ GapP enc ↔ ∃ f ∈ SharpP enc, ∃ h ∈ FP enc, ∀ a, g a = (f a : ℤ) - h a := by
  constructor
  · intro hg
    obtain ⟨f, hf, h, hh, hgh⟩ := mem_GapP_iff_exists_TotP_sub_FP.mp hg
    exact ⟨f, TotP_subset_SharpP enc hf, h, hh, hgh⟩
  · rintro ⟨f, hf, h, hh, hg⟩
    have hpos : (fun a => (h a).toNat) ∈ FPPos enc :=
      ComputableInPolyTime.intBin_toNat.comp hh
    have hneg : (fun a => (-h a).toNat) ∈ FPPos enc :=
      ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp hh)
    refine ⟨fun a => f a + (-h a).toNat,
      SharpP.add_mem hf (TotP_subset_SharpP enc (FPPos_subset_TotP enc hneg)),
      fun a => (h a).toNat,
      TotP_subset_SharpP enc (FPPos_subset_TotP enc hpos), fun a => ?_⟩
    dsimp only; rw [hg a]; omega

/-! ### Closure properties of `TotP` -/

/-- The constant zero function belongs to `TotP`. -/
theorem TotP.zero_mem (enc : α ↪ List Bool) : (fun _ : α => (0 : ℕ)) ∈ TotP enc :=
  FPPos_subset_TotP enc (ComputableInPolyTime.const 0)

/-- Padding a pruned binary tree from depth `d a` up to a polynomial bound `p(|enc a|)` by
extending every leaf along `false` bits preserves leaf counts and prunedness. -/
private def padTree (T : α × List Bool → Bool) (d : α → ℕ) (x : α × List Bool) : Bool :=
  if x.2.length ≤ d x.1 then T x
  else T (x.1, x.2.take (d x.1)) && !((x.2.drop (d x.1)).any fun b => b)

private theorem computableInPolyTime_padTree {enc : α ↪ List Bool}
    {T : α × List Bool → Bool} {d : α → ℕ}
    (hT : ComputableInPolyTime T (encPair enc encBits) encBool)
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (padTree T d) (encPair enc encBits) encBool := by
  let E := encPair enc encBits
  have ha : ComputableInPolyTime (fun x : α × List Bool => x.1) E enc :=
    ComputableInPolyTime.fst enc encBits
  have hu : ComputableInPolyTime (fun x : α × List Bool => x.2) E encBits :=
    ComputableInPolyTime.snd enc encBits
  have hd' := hd.comp ha
  have hlen : ComputableInPolyTime (fun x : α × List Bool => x.2.length) E encUnary :=
    (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
  have hle := ComputableInPolyTime.unary_le' hlen hd'
  have htake := hT.comp (ha.prod (ComputableInPolyTime.bitsTakeWithInput hu hd'))
  have hdrop := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
      (ComputableInPolyTime.bitsDropWithInput hu hd')
      (ComputableInPolyTime.snd E encBool))
  convert hle.ite' hT (ComputableInPolyTime.bool_and' htake hdrop) using 1
  funext x; simp [padTree]

private theorem acceptCount_padTree {T : α × List Bool → Bool} {d : α → ℕ} {D : ℕ} {a : α}
    (hle : d a ≤ D) :
    Complexity.acceptCount (padTree T d) a D = Complexity.acceptCount T a (d a) := by
  unfold Complexity.acceptCount
  have hsplit := BitString.card_filter_take_drop (m := D) (a := d a) hle
    (fun u => T (a, u) = true) (fun v => (!(v.any fun b => b)) = true)
  rw [BitString.card_filter_not_any, mul_one] at hsplit
  rw [← hsplit]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, padTree, List.length_ofFn]
  by_cases hlt : D ≤ d a
  · have hEq : d a = D := by omega
    simp only [hlt, ↓reduceIte]
    have htake : (List.ofFn w).take (d a) = List.ofFn w := by
      rw [hEq, List.take_of_length_le (by simp)]
    have hdrop : (List.ofFn w).drop (d a) = [] := by
      rw [hEq, List.drop_eq_nil_of_le (by simp)]
    simp [htake, hdrop]
  · simp [hlt]

private theorem padTree_step_of_step {T : α × List Bool → Bool} {d : α → ℕ} (a : α)
    {D : ℕ} (_hd : d a ≤ D)
    (hstep : ∀ u : List Bool, u.length < d a →
      (T (a, u) = true → T (a, u ++ [false]) = true ∨ T (a, u ++ [true]) = true) ∧
      (T (a, u) = false → T (a, u ++ [false]) = false ∧ T (a, u ++ [true]) = false)) :
    ∀ u : List Bool, u.length < D →
      (padTree T d (a, u) = true →
        padTree T d (a, u ++ [false]) = true ∨ padTree T d (a, u ++ [true]) = true) ∧
      (padTree T d (a, u) = false →
        padTree T d (a, u ++ [false]) = false ∧ padTree T d (a, u ++ [true]) = false) := by
  intro u hlt
  by_cases hu : u.length < d a
  · have hle1 : u.length ≤ d a := hu.le
    have hle2 : (u ++ [false]).length ≤ d a := by simp; omega
    have hle3 : (u ++ [true]).length ≤ d a := by simp; omega
    simp only [padTree, hle1, hle2, hle3, ↓reduceIte]
    exact hstep u hu
  · have hge : d a ≤ u.length := by omega
    have hnot1 : ¬ (u ++ [false]).length ≤ d a := by simp; omega
    have hnot2 : ¬ (u ++ [true]).length ≤ d a := by simp; omega
    have htake (b : Bool) : (u ++ [b]).take (d a) = u.take (d a) :=
      List.take_append_of_le_length hge
    have hdrop (b : Bool) : (u ++ [b]).drop (d a) = u.drop (d a) ++ [b] :=
      List.drop_append_of_le_length hge
    by_cases heq : u.length = d a
    · have htake_u : u.take (d a) = u := by rw [← heq, List.take_length]
      have hdrop_u : u.drop (d a) = [] := by rw [← heq, List.drop_length]
      simp only [padTree, heq, le_refl, hnot1, hnot2, htake, hdrop, htake_u, hdrop_u, ↓reduceIte]
      simp
    · have hnot0 : ¬ u.length ≤ d a := by omega
      simp only [padTree, hnot0, hnot1, hnot2, htake, hdrop, ↓reduceIte]
      simp

/-- `TotP` is closed under precomposition with polynomial-time computable functions. -/
theorem TotP.comp_mem {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : β → ℕ} {h : α → β} (hf : f ∈ TotP encB) (hh : ComputableInPolyTime h encA encB) :
    (f ∘ h) ∈ TotP encA := by
  rw [TotP_eq_TotPTree] at hf ⊢
  obtain ⟨p, T, hT, hpruned, hcount⟩ := hf
  let d : α → ℕ := fun a => p.eval (encB (h a)).length
  have hd : ComputableInPolyTime d encA encUnary :=
    (ComputableInPolyTime.unary_eval p).comp ((ComputableInPolyTime.encoding_length encB).comp hh)
  obtain ⟨q, hq⟩ := hd.polyBounded.exists_polynomial
  let T' : α × List Bool → Bool := padTree (fun x => T (h x.1, x.2)) d
  refine ⟨q, T', computableInPolyTime_padTree
    (hT.comp ((hh.comp (ComputableInPolyTime.fst encA encBits)).prod
      (ComputableInPolyTime.snd encA encBits))) hd, ?_, ?_⟩
  · intro a
    refine ⟨by simp [T', padTree, (hpruned (h a)).1],
      padTree_step_of_step a (hq a) (fun u hu => (hpruned (h a)).2 u hu)⟩
  · intro a
    change Complexity.acceptCount (padTree (fun x => T (h x.1, x.2)) d) a
        (q.eval (encA a).length) - 1 = f (h a)
    rw [acceptCount_padTree (hq a)]
    exact hcount (h a)

/-- `TotP` is closed under addition. -/
theorem TotP.add_mem {f g : α → ℕ} (hf : f ∈ TotP enc) (hg : g ∈ TotP enc) :
    (fun a => f a + g a) ∈ TotP enc := by
  rw [TotP_eq_TotPTree] at hf hg ⊢
  obtain ⟨p₁, T₁, hT₁, hp₁, hc₁⟩ := hf
  obtain ⟨p₂, T₂, hT₂, hp₂, hc₂⟩ := hg
  let q : Polynomial ℕ := p₁ + p₂
  let P₁ : α × List Bool → Bool := padTree T₁ (fun a => p₁.eval (enc a).length)
  let P₂ : α × List Bool → Bool :=
    padTree (fun x => hasNonLeftmost enc p₂ T₂ x.1 x.2) (fun a => p₂.eval (enc a).length)
  let T : α × List Bool → Bool := fun x =>
    if x.2.isEmpty then true
    else if x.2.headD false then P₂ (x.1, x.2.tail)
    else P₁ (x.1, x.2.tail)
  have hP₁ : ComputableInPolyTime P₁ (encPair enc encBits) encBool :=
    computableInPolyTime_padTree hT₁
      ((ComputableInPolyTime.unary_eval p₁).comp (ComputableInPolyTime.encoding_length enc))
  have hP₂ : ComputableInPolyTime P₂ (encPair enc encBits) encBool :=
    computableInPolyTime_padTree (computableInPolyTime_hasNonLeftmost hT₂)
      ((ComputableInPolyTime.unary_eval p₂).comp (ComputableInPolyTime.encoding_length enc))
  have hle1 (a : α) : p₁.eval (enc a).length ≤ q.eval (enc a).length := by
    simp only [q, Polynomial.eval_add]; omega
  have hle2 (a : α) : p₂.eval (enc a).length ≤ q.eval (enc a).length := by
    simp only [q, Polynomial.eval_add]; omega
  refine ⟨q + 1, T, ?_, ?_, ?_⟩
  · let E := encPair enc encBits
    have ha := ComputableInPolyTime.fst enc encBits
    have hu := ComputableInPolyTime.snd enc encBits
    have hempty := ComputableInPolyTime.bitsIsEmpty.comp hu
    have hhd := Decoder.bool.computableInPolyTime.comp hu
    have htl := ComputableInPolyTime.bitsTail.comp hu
    exact hempty.ite' (.const true) (hhd.ite' (hP₂.comp (ha.prod htl)) (hP₁.comp (ha.prod htl)))
  · intro a
    refine ⟨by simp [T], fun u hlt => ?_⟩
    cases u with
    | nil =>
      refine ⟨fun _ => Or.inl (by simp [T, P₁, padTree, (hp₁ a).1]), fun h => by simp [T] at h⟩
    | cons b rest =>
      have hrest_lt : rest.length < q.eval (enc a).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons] at hlt; omega
      cases b
      · simpa [T] using padTree_step_of_step a (hle1 a) (fun v hv => (hp₁ a).2 v hv) rest hrest_lt
      · simpa [T] using padTree_step_of_step a (hle2 a)
          (fun v hv => hasNonLeftmost_pruned_step hp₂ a hv) rest hrest_lt
  · intro a
    set Q := q.eval (enc a).length
    have hQ : (q + 1).eval (enc a).length = Q + 1 := by simp [Q]
    rw [hQ]
    unfold Complexity.acceptCount
    rw [BitString.card_filter_ofFn_succ Q (fun l => T (a, l) = true)]
    have hL : (Finset.univ.filter fun w : BitString Q =>
        T (a, false :: List.ofFn w) = true).card = f a + 1 := by
      have h1 : (Finset.univ.filter fun w : BitString Q =>
          T (a, false :: List.ofFn w) = true).card =
          Complexity.acceptCount (padTree T₁ (fun a => p₁.eval (enc a).length)) a Q := rfl
      rw [h1, acceptCount_padTree (d := fun a => p₁.eval (enc a).length) (hle1 a)]
      have hpos := acceptCount_pos_of_isPrunedTree hp₁ a
      have := hc₁ a; omega
    have hR : (Finset.univ.filter fun w : BitString Q =>
        T (a, true :: List.ofFn w) = true).card = g a := by
      have h1 : (Finset.univ.filter fun w : BitString Q =>
          T (a, true :: List.ofFn w) = true).card =
          Complexity.acceptCount (padTree (fun x => hasNonLeftmost enc p₂ T₂ x.1 x.2)
            (fun a => p₂.eval (enc a).length)) a Q := rfl
      rw [h1, acceptCount_padTree (d := fun a => p₂.eval (enc a).length) (hle2 a),
        acceptCount_hasNonLeftmost hp₂ a, hc₂ a]
    rw [hL, hR]; dsimp only; omega

/-- `TotP` is closed under multiplication by `2 ^ k(a)` for any unary polynomial-time `k`. -/
theorem TotP.two_pow_mul_mem {f : α → ℕ} {k : α → ℕ}
    (hf : f ∈ TotP enc) (hk : ComputableInPolyTime k enc encUnary) :
    (fun a => 2 ^ k a * f a) ∈ TotP enc := by
  rw [TotP_eq_TotPTree] at hf ⊢
  obtain ⟨p, T, hT, hpruned, hcount⟩ := hf
  obtain ⟨pk, hpk⟩ := hk.polyBounded.exists_polynomial
  -- Depth `1 + pk + p`:
  -- root `[]` is live;
  -- `false :: u` is the single baseline leaf `u = false...false`;
  -- `true :: u` is live iff `hasNonLeftmost []` and `u` has `k a` free bits, `pk - k a` false
  -- bits, and `p` bits following `hasNonLeftmost T`.
  let Tcore : α × List Bool → Bool := fun x =>
    let Dk := pk.eval (enc x.1).length
    if !hasNonLeftmost enc p T x.1 [] then false
    else if x.2.length ≤ k x.1 then true
    else if x.2.length ≤ Dk then !((x.2.drop (k x.1)).any fun b => b)
    else !(((x.2.take Dk).drop (k x.1)).any fun b => b) &&
      hasNonLeftmost enc p T x.1 (x.2.drop Dk)
  let Tfinal : α × List Bool → Bool := fun x =>
    if x.2.isEmpty then true
    else if x.2.headD false then Tcore (x.1, x.2.tail)
    else !(x.2.tail.any fun b => b)
  have hNL := computableInPolyTime_hasNonLeftmost (p := p) hT
  have hTcore : ComputableInPolyTime Tcore (encPair enc encBits) encBool := by
    let E := encPair enc encBits
    have ha := ComputableInPolyTime.fst enc encBits
    have hu := ComputableInPolyTime.snd enc encBits
    have hroot : ComputableInPolyTime
        (fun x : α × List Bool => !hasNonLeftmost enc p T x.1 []) E encBool :=
      ComputableInPolyTime.bool_not.comp (hNL.comp (ha.prod (.const [])))
    have hk' := hk.comp ha
    have hDk : ComputableInPolyTime (fun x : α × List Bool => pk.eval (enc x.1).length)
        E encUnary :=
      ((ComputableInPolyTime.unary_eval pk).comp (ComputableInPolyTime.encoding_length enc)).comp ha
    have hulen := (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
    have hle1 := ComputableInPolyTime.unary_le' hulen hk'
    have hle2 := ComputableInPolyTime.unary_le' hulen hDk
    have hdropk := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
        (ComputableInPolyTime.bitsDropWithInput hu hk') (ComputableInPolyTime.snd E encBool))
    have hmid := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
        (ComputableInPolyTime.bitsDropWithInput
          (ComputableInPolyTime.bitsTakeWithInput hu hDk) hk') (ComputableInPolyTime.snd E encBool))
    have htail := hNL.comp (ha.prod (ComputableInPolyTime.bitsDropWithInput hu hDk))
    have hbranch := hle1.ite' (.const true)
      (hle2.ite' hdropk (ComputableInPolyTime.bool_and' hmid htail))
    simpa only [Tcore, decide_eq_true_eq, Function.comp_def] using hroot.ite' (.const false) hbranch
  refine ⟨pk + p + 1, Tfinal, ?_, ?_, ?_⟩
  · let E := encPair enc encBits
    have ha := ComputableInPolyTime.fst enc encBits
    have hu := ComputableInPolyTime.snd enc encBits
    have hempty := ComputableInPolyTime.bitsIsEmpty.comp hu
    have hhd := Decoder.bool.computableInPolyTime.comp hu
    have htl := ComputableInPolyTime.bitsTail.comp hu
    have hallF := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) htl
        (ComputableInPolyTime.snd E encBool))
    exact hempty.ite' (.const true) (hhd.ite' (hTcore.comp (ha.prod htl)) hallF)
  · -- `IsPrunedTree`
    intro a
    set Dk := pk.eval (enc a).length with hDk_def
    set Dp := p.eval (enc a).length with hDp_def
    have hkle : k a ≤ Dk := hpk a
    refine ⟨by simp [Tfinal], fun u hlt => ?_⟩
    cases u with
    | nil =>
      refine ⟨fun _ => Or.inl (by simp [Tfinal]), fun h => by simp [Tfinal] at h⟩
    | cons b rest =>
      have hrest_lt : rest.length < Dk + Dp := by
        simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons] at hlt
        dsimp only [Dk, Dp]; omega
      cases b
      · -- Baseline branch `false :: rest`: live iff `rest` is all `false`
        simp only [Tfinal, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        constructor
        · intro h; left; simp_all
        · intro h; simp_all
      · -- Active branch `true :: rest`
        simp only [Tfinal, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        cases hroot : hasNonLeftmost enc p T a []
        · simp [Tcore, hroot]
        · by_cases h1 : rest.length < k a
          · have h1a : rest.length ≤ k a := h1.le
            simp [Tcore, ← hDk_def, hroot, h1a, h1]
          · by_cases h2 : rest.length < Dk
            · have hge : k a ≤ rest.length := by omega
              have hnot1 : ¬ (rest ++ [false]).length ≤ k a := by simp; omega
              have hnot2 : ¬ (rest ++ [true]).length ≤ k a := by simp; omega
              have hle1 : (rest ++ [false]).length ≤ Dk := by simp; omega
              have hle2 : (rest ++ [true]).length ≤ Dk := by simp; omega
              have hdrop (c : Bool) : (rest ++ [c]).drop (k a) = rest.drop (k a) ++ [c] :=
                List.drop_append_of_le_length hge
              by_cases heq : rest.length = k a
              · have hdk : rest.drop (k a) = [] := by rw [← heq, List.drop_length]
                have hlt : k a < Dk := by omega
                simp [Tcore, ← hDk_def, hroot, heq, hlt, hdrop, hdk]
              · have hnot0 : ¬ rest.length ≤ k a := by omega
                simp only [Tcore, ← hDk_def, hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hnot0, h2.le, hnot1, hnot2, hle1, hle2, hdrop]
                simp
            · have hgeDk : Dk ≤ rest.length := by omega
              have hge_k : k a ≤ rest.length := hkle.trans hgeDk
              have hnotk1 : ¬ (rest ++ [false]).length ≤ k a := by simp; omega
              have hnotk2 : ¬ (rest ++ [true]).length ≤ k a := by simp; omega
              have hnotD1 : ¬ (rest ++ [false]).length ≤ Dk := by simp; omega
              have hnotD2 : ¬ (rest ++ [true]).length ≤ Dk := by simp; omega
              have htake (c : Bool) : (rest ++ [c]).take Dk = rest.take Dk :=
                List.take_append_of_le_length hgeDk
              have hdrop (c : Bool) : (rest ++ [c]).drop Dk = rest.drop Dk ++ [c] :=
                List.drop_append_of_le_length hgeDk
              have hstep_nl := hasNonLeftmost_pruned_step hpruned a
                (u := rest.drop Dk) (by rw [List.length_drop]; omega)
              by_cases heq : rest.length = Dk
              · have htake_r : rest.take Dk = rest := by rw [← heq, List.take_length]
                have hdrop_r : rest.drop Dk = [] := by rw [← heq, List.drop_length]
                rw [hdrop_r] at hstep_nl
                by_cases heq' : Dk = k a
                · have hle_k0 : rest.length ≤ k a := by omega
                  have hdropk : rest.drop (k a) = [] := by rw [← heq', ← heq, List.drop_length]
                  simp only [Tcore, ← hDk_def, hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hle_k0, hnotk1, hnotk2, hnotD1, hnotD2, htake, hdrop, htake_r, hdrop_r,
                    hdropk, List.any_nil, Bool.not_false, Bool.true_and, List.nil_append]
                  exact ⟨fun _ => hstep_nl.1 hroot, fun h => by cases h⟩
                · have hnotk0 : ¬ rest.length ≤ k a := by omega
                  have hleD0 : rest.length ≤ Dk := le_of_eq heq
                  simp only [Tcore, ← hDk_def, hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    hnotk0, hleD0, hnotk1, hnotk2, hnotD1, hnotD2, htake, hdrop, htake_r, hdrop_r,
                    List.nil_append]
                  cases hmid : (rest.drop (k a)).any fun b => b
                  · simp only [Bool.not_false, Bool.true_and]
                    exact ⟨fun _ => hstep_nl.1 hroot, fun h => by cases h⟩
                  · simp
              · have hnotk0 : ¬ rest.length ≤ k a := by omega
                have hnotD0 : ¬ rest.length ≤ Dk := by omega
                simp only [Tcore, ← hDk_def, hroot, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hnotk0, hnotD0, hnotk1, hnotk2, hnotD1, hnotD2, htake, hdrop]
                cases hmid : ((rest.take Dk).drop (k a)).any fun b => b
                · simpa using hstep_nl
                · simp
  · -- Exact leaf count `1 + 2 ^ k a * f a`
    intro a
    set Dk := pk.eval (enc a).length with hDk_def
    set Dp := p.eval (enc a).length with hDp_def
    have hkle : k a ≤ Dk := hpk a
    have hD_eq : (pk + p + 1).eval (enc a).length = (Dk + Dp) + 1 := by
      simp [Dk, Dp]
    rw [hD_eq]
    unfold Complexity.acceptCount
    rw [BitString.card_filter_ofFn_succ (Dk + Dp) (fun l => Tfinal (a, l) = true)]
    have hL : (Finset.univ.filter fun w : BitString (Dk + Dp) =>
        Tfinal (a, false :: List.ofFn w) = true).card = 1 := by
      simpa [Tfinal] using BitString.card_filter_not_any (Dk + Dp)
    have hR : (Finset.univ.filter fun w : BitString (Dk + Dp) =>
        Tfinal (a, true :: List.ofFn w) = true).card = 2 ^ k a * f a := by
      cases hroot : hasNonLeftmost enc p T a []
      · have hf0 : f a = 0 := by
          have hiff := hasNonLeftmost_nil_iff hpruned a
          rw [hroot, hcount a] at hiff
          have hnot : ¬ (0 < f a) := by simpa using hiff
          omega
        rw [hf0, mul_zero]
        have hempty : (Finset.univ.filter fun w : BitString (Dk + Dp) =>
            Tfinal (a, true :: List.ofFn w) = true) = ∅ := by
          ext w; simp [Tfinal, Tcore, hroot]
        rw [hempty, Finset.card_empty]
      · have hsplit := BitString.card_filter_take_drop (m := Dk + Dp) (a := Dk) (by omega)
          (fun u => (!((u.drop (k a)).any fun b => b)) = true)
          (fun v => hasNonLeftmost enc p T a v = true)
        have hcore_eq : (Finset.univ.filter fun w : BitString (Dk + Dp) =>
            Tfinal (a, true :: List.ofFn w) = true) =
            Finset.univ.filter fun w : BitString (Dk + Dp) =>
              (!(((List.ofFn w).take Dk).drop (k a)).any (fun b => b)) = true ∧
              hasNonLeftmost enc p T a ((List.ofFn w).drop Dk) = true := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tfinal, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, Tcore, ← hDk_def,
            hroot, Bool.not_true, List.length_ofFn]
          by_cases hDp0 : Dp = 0
          · have htake : (List.ofFn w).take Dk = List.ofFn w := by
              rw [List.take_of_length_le (by simp [hDp0])]
            have hdrop : (List.ofFn w).drop Dk = [] := by
              rw [List.drop_eq_nil_of_le (by simp [hDp0])]
            rw [htake, hdrop, hroot]
            by_cases hle : Dk + Dp ≤ k a
            · have hkDk : k a = Dk := by omega
              have hdropk : (List.ofFn w).drop (k a) = [] := by
                rw [List.drop_eq_nil_of_le (by simp [hkDk, hDp0])]
              simp [hle, hdropk]
            · have hleDk : Dk + Dp ≤ Dk := by omega
              simp only [hle, hleDk, ↓reduceIte, and_true]
          · have hnot1 : ¬ Dk + Dp ≤ k a := by omega
            have hnot2 : ¬ Dk + Dp ≤ Dk := by omega
            simp only [hnot1, hnot2, ↓reduceIte, Bool.and_eq_true]
        rw [hcore_eq, hsplit]
        have hleft_card : (Finset.univ.filter fun u : BitString Dk =>
            (!(((List.ofFn u).drop (k a)).any fun b => b)) = true).card = 2 ^ k a := by
          have hsp := BitString.card_filter_take_drop (m := Dk) (a := k a) hkle
            (fun _ => True) (fun v => (!(v.any fun b => b)) = true)
          simp only [true_and, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin] at hsp
          have hnot_any : (Finset.univ.filter fun v : BitString (Dk - k a) =>
              (!((List.ofFn v).any fun b => b)) = true).card = 1 :=
            BitString.card_filter_not_any (Dk - k a)
          rw [hsp, hnot_any, mul_one]
        have hright_card : (Finset.univ.filter fun v : BitString (Dk + Dp - Dk) =>
            hasNonLeftmost enc p T a (List.ofFn v) = true).card = f a := by
          have hsub : Dk + Dp - Dk = Dp := by omega
          rw [hsub]
          have := acceptCount_hasNonLeftmost hpruned a
          rw [hcount a] at this
          exact this
        rw [hleft_card, hright_card]
    rw [hL, hR]; dsimp only; omega

/-- Every `TotP` function is bounded by `2 ^ p(|enc a|)`. -/
theorem TotP.exists_le_two_pow {f : α → ℕ} (hf : f ∈ TotP enc) :
    ∃ p : Polynomial ℕ, ∀ a, f a ≤ 2 ^ p.eval (enc a).length :=
  SharpP.exists_le_two_pow (TotP_subset_SharpP enc hf)

/-- Every `TotP` function has polynomially bounded binary encoding length. -/
theorem TotP.polyBoundedLength {f : List Bool → ℕ} (hf : f ∈ TotP encBits) :
    PolyBoundedLength encNat f := by
  obtain ⟨p, hp⟩ := TotP.exists_le_two_pow hf
  refine ⟨p + 2, fun x => ?_⟩
  have h1 : (encNat (f x)).length = (f x).size := by
    change (f x).bits.length = (f x).size
    rw [Nat.size_eq_bits_len]
  have h2 : (f x).size ≤ p.eval x.length + 1 := by
    rw [Nat.size_le]
    exact (hp x).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  omega

end Papers.arxiv_2507_04110
