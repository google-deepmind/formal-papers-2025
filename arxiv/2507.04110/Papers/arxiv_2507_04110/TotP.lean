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

public import Papers.arxiv_2507_04110.TotPBasic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Deterministic DFS on `TotP`, Collapse Characterization, and Lowness

This module proves that every polynomially bounded `TotP` function lies in `FP_+` via deterministic
DFS on pruned binary trees, and derives `#P = TotP ↔ P = NP`, `Low(TotP) = P`, and
`Low_f(TotP) = FP`.

## Main results

* `Papers.arxiv_2507_04110.TotP_polyBounded_mem_FPPos`: polynomially bounded `TotP` lies in
  `FP_+`.
* `Papers.arxiv_2507_04110.SharpP_eq_TotP_iff_P_eq_NP`: `#P = TotP ↔ P = NP`.
* `Papers.arxiv_2507_04110.TotPWithOracle_eq_TotP_iff`: `Low(TotP) = P`.
* `Papers.arxiv_2507_04110.TotPWithFuncOracle_eq_TotP_iff`: `Low_f(TotP) = FP`.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool}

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

/-! ### Polynomially bounded `TotP` functions lie in `FP_+` (DFS on pruned binary trees) -/

/-- Total number of live nodes (internal and leaf) in the subtree of `T` rooted at `u` of
remaining depth `rem`. -/
private def treeNodes (T : α × List Bool → Bool) (a : α) (u : List Bool) : ℕ → ℕ
  | 0 => if T (a, u) = true then 1 else 0
  | rem + 1 =>
    if T (a, u) = true then
      1 + treeNodes T a (u ++ [false]) rem + treeNodes T a (u ++ [true]) rem
    else 0

/-- Evaluation of a polynomial over `ℕ` is monotone. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private theorem treeNodes_pos_of_live (T : α × List Bool → Bool) (a : α) (u : List Bool)
    (rem : ℕ) (hlive : T (a, u) = true) : 1 ≤ treeNodes T a u rem := by
  cases rem with
  | zero => simp [treeNodes, hlive]
  | succ _ => simp [treeNodes, hlive]; omega

private theorem treeNodes_eq_zero_of_dead (T : α × List Bool → Bool) (a : α) (u : List Bool)
    (rem : ℕ) (hdead : T (a, u) = false) : treeNodes T a u rem = 0 := by
  cases rem <;> simp [treeNodes, hdead]

private theorem treeNodes_le_mul_treeLeaves {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {T : α × List Bool → Bool} (hpruned : IsPrunedTree enc p T) (a : α) :
    ∀ (rem : ℕ) (u : List Bool), u.length + rem = p.eval (enc a).length →
      treeNodes T a u rem ≤ (rem + 1) * treeLeaves T a u rem := by
  intro rem
  induction rem with
  | zero =>
    intro u _
    cases h : T (a, u) <;> simp [treeNodes, treeLeaves_zero, h]
  | succ rem ih =>
    intro u hlen
    cases h : T (a, u)
    · simp [treeNodes, h]
    · simp only [treeNodes, h, ↓reduceIte, treeLeaves_succ]
      have hL := ih (u ++ [false]) (by simp; omega)
      have hR := ih (u ++ [true]) (by simp; omega)
      have hpos : 1 ≤ treeLeaves T a (u ++ [false]) rem + treeLeaves T a (u ++ [true]) rem := by
        rw [← treeLeaves_succ]; exact treeLeaves_pos_of_live hpruned a (rem + 1) u hlen h
      nlinarith

/-- One deterministic DFS step on a pruned binary tree of depth `D`. -/
private def dfsStep (enc : α ↪ List Bool) (p : Polynomial ℕ) (T : α × List Bool → Bool)
    (a : α) (state : List (List Bool) × ℕ) : List (List Bool) × ℕ :=
  if state.1.isEmpty then state
  else
    let u := state.1.headD []
    let rest := state.1.tail
    let D := p.eval (enc a).length
    if D ≤ u.length then (rest, state.2 + 1)
    else
      let s1 := if T (a, u ++ [true]) then (u ++ [true]) :: rest else rest
      let s2 := if T (a, u ++ [false]) then (u ++ [false]) :: s1 else s1
      (s2, state.2)

/-- Every polynomially bounded `TotP` function is computable in polynomial time (`FP_+`). -/
theorem TotP_polyBounded_mem_FPPos {f : α → ℕ} (hf : f ∈ TotP enc)
    (hpoly : ∃ B : Polynomial ℕ, ∀ a, f a ≤ B.eval (enc a).length) :
    f ∈ FPPos enc := by
  rw [TotP_eq_TotPTree] at hf
  obtain ⟨p, T, hT, hpruned, hcount⟩ := hf
  obtain ⟨B, hB⟩ := hpoly
  let encS : (List (List Bool) × ℕ) ↪ List Bool := encPair (encList encBits) encUnary
  let steps : α → ℕ := fun a => (p.eval (enc a).length + 1) * (B.eval (enc a).length + 1)
  have hsteps : ComputableInPolyTime steps enc encUnary := by
    dsimp only [steps]; fun_prop
  have hinit : ComputableInPolyTime (fun _ : α => (([[]] : List (List Bool)), 0)) enc encS :=
    .const ([[]], 0)
  have hdfs_step : ComputableInPolyTime
      (fun q : α × (List (List Bool) × ℕ) => dfsStep enc p T q.1 q.2)
      (encPair enc encS) encS := by
    let E := encPair enc encS
    have ha : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.1) E enc :=
      ComputableInPolyTime.fst enc encS
    have hst : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2) E encS :=
      ComputableInPolyTime.snd enc encS
    have hstack : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2.1)
        E (encList encBits) :=
      (ComputableInPolyTime.fst (encList encBits) encUnary).comp hst
    have hcnt : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2.2) E encUnary :=
      (ComputableInPolyTime.snd (encList encBits) encUnary).comp hst
    have hempty : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2.1.isEmpty)
        E encBool :=
      (ComputableInPolyTime.listIsEmpty' encBits).comp hstack
    have hu : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2.1.headD [])
        E encBits :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp hstack
    have hrest : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => q.2.1.tail)
        E (encList encBits) :=
      (ComputableInPolyTime.listTail encBits).comp hstack
    have hD : ComputableInPolyTime (fun q : α × (List (List Bool) × ℕ) => p.eval (enc q.1).length)
        E encUnary :=
      ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)).comp ha
    have hulen : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => (q.2.1.headD []).length) E encUnary :=
      (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
    have hleaf : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) =>
          decide (p.eval (enc q.1).length ≤ (q.2.1.headD []).length)) E encBool :=
      ComputableInPolyTime.unary_le' hD hulen
    have hleaf_branch : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => (q.2.1.tail, q.2.2 + 1)) E encS :=
      hrest.prod (ComputableInPolyTime.unary_add.comp (hcnt.prod (.const 1)))
    have huT : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => q.2.1.headD [] ++ [true]) E encBits :=
      ComputableInPolyTime.bitsAppend hu (.const [true])
    have huF : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => q.2.1.headD [] ++ [false]) E encBits :=
      ComputableInPolyTime.bitsAppend hu (.const [false])
    have hRT : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => T (q.1, q.2.1.headD [] ++ [true])) E encBool :=
      hT.comp (ha.prod huT)
    have hLF : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) => T (q.1, q.2.1.headD [] ++ [false])) E encBool :=
      hT.comp (ha.prod huF)
    have hs1 : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) =>
          if T (q.1, q.2.1.headD [] ++ [true]) then (q.2.1.headD [] ++ [true]) :: q.2.1.tail
          else q.2.1.tail) E (encList encBits) :=
      hRT.ite' ((ComputableInPolyTime.cons encBits).comp (huT.prod hrest)) hrest
    have hs2 : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) =>
          let s1 := if T (q.1, q.2.1.headD [] ++ [true])
            then (q.2.1.headD [] ++ [true]) :: q.2.1.tail else q.2.1.tail
          if T (q.1, q.2.1.headD [] ++ [false]) then (q.2.1.headD [] ++ [false]) :: s1 else s1)
        E (encList encBits) :=
      hLF.ite' ((ComputableInPolyTime.cons encBits).comp (huF.prod hs1)) hs1
    have hinner : ComputableInPolyTime
        (fun q : α × (List (List Bool) × ℕ) =>
          if p.eval (enc q.1).length ≤ (q.2.1.headD []).length then (q.2.1.tail, q.2.2 + 1)
          else
            let s1 := if T (q.1, q.2.1.headD [] ++ [true])
              then (q.2.1.headD [] ++ [true]) :: q.2.1.tail else q.2.1.tail
            let s2 := if T (q.1, q.2.1.headD [] ++ [false])
              then (q.2.1.headD [] ++ [false]) :: s1 else s1
            (s2, q.2.2)) E encS := by
      simpa only [decide_eq_true_eq] using hleaf.ite' hleaf_branch (hs2.prod hcnt)
    exact hempty.ite' hst hinner
  let inv : α → ℕ → (List (List Bool) × ℕ) → Prop := fun a i st =>
    let D := p.eval (enc a).length
    (∀ u ∈ st.1, T (a, u) = true ∧ u.length ≤ D) ∧
    st.2 + (st.1.map fun u => treeLeaves T a u (D - u.length)).sum =
      Complexity.acceptCount T a D ∧
    (st.1.map fun u => treeNodes T a u (D - u.length)).sum + i ≤
      (D + 1) * (B.eval (enc a).length + 1)
  have hacc_le (a : α) : Complexity.acceptCount T a (p.eval (enc a).length) ≤
      B.eval (enc a).length + 1 := by
    have := hB a; have := hcount a; omega
  have hlen_encList : ∀ (D : ℕ) (stk : List (List Bool)),
      (∀ u ∈ stk, u.length ≤ D) →
      (encList encBits stk).length ≤ stk.length * (2 * D + 2) := by
    intro D stk hstk
    induction stk with
    | nil =>
      change (List.flatMap (frame ∘ encBits) []).length ≤ 0 * (2 * D + 2)
      simp
    | cons u rest ih =>
      change (List.flatMap (frame ∘ encBits) (u :: rest)).length ≤ (u :: rest).length * (2 * D + 2)
      have hu : u.length ≤ D := hstk u List.mem_cons_self
      have hr : (List.flatMap (frame ∘ encBits) rest).length ≤ rest.length * (2 * D + 2) :=
        ih fun v hv => hstk v (List.mem_cons_of_mem u hv)
      simp only [List.flatMap_cons, List.length_append, Function.comp_apply, length_frame,
        encBits_apply, List.length_cons]
      nlinarith
  have hsize_poly : PolyBounded (fun a : α => (enc a).length)
      (fun a => 2 * ((B.eval (enc a).length + 1) * (2 * p.eval (enc a).length + 2)) + 2 +
        (B.eval (enc a).length + 1)) := by
    have hcomp : ComputableInPolyTime
        (fun a : α => 2 * ((B.eval (enc a).length + 1) * (2 * p.eval (enc a).length + 2)) + 2 +
          (B.eval (enc a).length + 1)) enc encUnary := by fun_prop
    exact hcomp.polyBounded
  have hit := ComputableInPolyTime.iterateWith_spec (par := fun x : α => x) (count := steps)
    (init := fun _ => ([[]], 0)) (step := dfsStep enc p T)
    ComputableInPolyTime.id' hsteps hinit hdfs_step inv
    (fun a => by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_singleton] at hu; subst hu
        exact ⟨(hpruned a).1, Nat.zero_le _⟩
      · simp [treeLeaves_nil]
      · simp only [List.map_cons, List.map_nil, List.length_nil, Nat.sub_zero, List.sum_cons,
          List.sum_nil, add_zero]
        have h1 := treeNodes_le_mul_treeLeaves hpruned a (p.eval (enc a).length) [] (by simp)
        rw [treeLeaves_nil] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (hacc_le a)))
    (fun a i st hi hinv => by
      rcases hinv with ⟨hall, hleaves, hnodes⟩
      set D := p.eval (enc a).length with hD_def
      dsimp only [inv]
      rw [← hD_def]
      cases hstk : st.1 with
      | nil =>
        have : dfsStep enc p T a st = st := by simp [dfsStep, hstk]
        rw [this]
        refine ⟨hall, hleaves, ?_⟩
        simp only [hstk, List.map_nil, List.sum_nil, zero_add] at hnodes ⊢
        dsimp only [steps] at hi; rw [← hD_def] at hi; omega
      | cons u rest =>
        have hu_mem : u ∈ st.1 := by rw [hstk]; exact List.mem_cons_self
        have ⟨hu_live, hu_le⟩ := hall u hu_mem
        have hrest_all : ∀ v ∈ rest, T (a, v) = true ∧ v.length ≤ D :=
          fun v hv => hall v (by rw [hstk]; exact List.mem_cons_of_mem u hv)
        simp only [dfsStep, ← hD_def, hstk, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, List.tail_cons]
        by_cases hDu : D ≤ u.length
        · have huD : u.length = D := by omega
          simp only [hDu, ↓reduceIte]
          refine ⟨hrest_all, ?_, ?_⟩
          · rw [hstk, List.map_cons, List.sum_cons, huD, Nat.sub_self,
              treeLeaves_zero, hu_live] at hleaves
            simp only [↓reduceIte] at hleaves
            omega
          · rw [hstk, List.map_cons, List.sum_cons, huD, Nat.sub_self] at hnodes
            have h1 := treeNodes_pos_of_live T a u 0 hu_live
            omega
        · have hlt : u.length < D := by omega
          have hrem : D - u.length = (D - (u.length + 1)) + 1 := by omega
          simp only [hDu, ↓reduceIte]
          have hleaves_u : treeLeaves T a u (D - u.length) =
              treeLeaves T a (u ++ [false]) (D - (u.length + 1)) +
              treeLeaves T a (u ++ [true]) (D - (u.length + 1)) := by
            rw [hrem, treeLeaves_succ]
          have hnodes_u : treeNodes T a u (D - u.length) =
              1 + treeNodes T a (u ++ [false]) (D - (u.length + 1)) +
              treeNodes T a (u ++ [true]) (D - (u.length + 1)) := by
            rw [hrem]; simp [treeNodes, hu_live]
          cases hR : T (a, u ++ [true]) <;> cases hL : T (a, u ++ [false])
          · exfalso
            rcases ((hpruned a).2 u hlt).1 hu_live with h | h
            · rw [hL] at h; cases h
            · rw [hR] at h; cases h
          · -- Only `u ++ [false]` live
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun v hv => ?_, ?_, ?_⟩
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact ⟨hL, by simp; omega⟩
              · exact hrest_all v hv'
            · rw [hstk, List.map_cons, List.sum_cons, hleaves_u,
                treeLeaves_eq_zero_of_dead hpruned a (D - (u.length + 1)) (u ++ [true])
                  (by simp; omega) hR, Nat.add_zero] at hleaves
              simpa [List.length_append] using hleaves
            · rw [hstk, List.map_cons, List.sum_cons, hnodes_u,
                treeNodes_eq_zero_of_dead T a (u ++ [true]) (D - (u.length + 1)) hR,
                Nat.add_zero] at hnodes
              simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
              omega
          · -- Only `u ++ [true]` live
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun v hv => ?_, ?_, ?_⟩
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact ⟨hR, by simp; omega⟩
              · exact hrest_all v hv'
            · rw [hstk, List.map_cons, List.sum_cons, hleaves_u,
                treeLeaves_eq_zero_of_dead hpruned a (D - (u.length + 1)) (u ++ [false])
                  (by simp; omega) hL, Nat.zero_add] at hleaves
              simpa [List.length_append] using hleaves
            · rw [hstk, List.map_cons, List.sum_cons, hnodes_u,
                treeNodes_eq_zero_of_dead T a (u ++ [false]) (D - (u.length + 1)) hL] at hnodes
              simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
              omega
          · -- Both children live
            simp only [↓reduceIte]
            refine ⟨fun v hv => ?_, ?_, ?_⟩
            · rcases List.mem_cons.mp hv with rfl | hv'
              · exact ⟨hL, by simp; omega⟩
              · rcases List.mem_cons.mp hv' with rfl | hv''
                · exact ⟨hR, by simp; omega⟩
                · exact hrest_all v hv''
            · rw [hstk, List.map_cons, List.sum_cons, hleaves_u] at hleaves
              simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
              omega
            · rw [hstk, List.map_cons, List.sum_cons, hnodes_u] at hnodes
              simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
              omega)
    hsize_poly
    (fun a i st _ hinv => by
      rcases hinv with ⟨hall, hleaves, _⟩
      set D := p.eval (enc a).length with hD_def
      have hacc_a : Complexity.acceptCount T a D ≤ B.eval (enc a).length + 1 := by
        simpa only [← hD_def] using hacc_le a
      have hcnt_le : st.2 ≤ B.eval (enc a).length + 1 := by omega
      have hstk_len : st.1.length ≤ B.eval (enc a).length + 1 := by
        have hsum_ge : st.1.length ≤ (st.1.map fun u => treeLeaves T a u (D - u.length)).sum := by
          have : ∀ l : List (List Bool), (∀ u ∈ l, T (a, u) = true ∧ u.length ≤ D) →
              l.length ≤ (l.map fun u => treeLeaves T a u (D - u.length)).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons u rest ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have ⟨hu1, hu2⟩ := hl u List.mem_cons_self
              have h1 := treeLeaves_pos_of_live hpruned a (D - u.length) u (by omega) hu1
              have h2 := ih fun v hv => hl v (List.mem_cons_of_mem u hv)
              omega
          exact this st.1 hall
        omega
      have hencL : (encList encBits st.1).length ≤
          (B.eval (enc a).length + 1) * (2 * D + 2) :=
        (hlen_encList D st.1 (fun u hu => (hall u hu).2)).trans
          (Nat.mul_le_mul_right _ hstk_len)
      simp only [encS, length_encPair, encUnary_apply, List.length_replicate]
      omega)
  -- Extract `st.2 - 1` and convert unary → binary
  have hfinal_eq (a : α) :
      ((dfsStep enc p T a)^[steps a] ([[]], 0)).2 - 1 = f a := by
    have ⟨hall, hleaves, hnodes⟩ := hit.2 a
    have hzero : (((dfsStep enc p T a)^[steps a] ([[]], 0)).1.map
        fun u => treeNodes T a u (p.eval (enc a).length - u.length)).sum = 0 := by
      have hle : (((dfsStep enc p T a)^[steps a] ([[]], 0)).1.map
          fun u => treeNodes T a u (p.eval (enc a).length - u.length)).sum + steps a ≤ steps a :=
        hnodes
      omega
    have hnil : ((dfsStep enc p T a)^[steps a] ([[]], 0)).1 = [] := by
      cases hstk : ((dfsStep enc p T a)^[steps a] ([[]], 0)).1 with
      | nil => rfl
      | cons u rest =>
        have ⟨hu_live, _⟩ := hall u (by rw [hstk]; exact List.mem_cons_self)
        rw [hstk, List.map_cons, List.sum_cons] at hzero
        have hpos := treeNodes_pos_of_live T a u (p.eval (enc a).length - u.length) hu_live
        omega
    rw [hnil, List.map_nil, List.sum_nil, Nat.add_zero] at hleaves
    rw [hleaves, hcount a]
  have hf_unary : ComputableInPolyTime f enc encUnary := by
    have hcomp := ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.snd (encList encBits) encUnary).comp hit.1).prod (.const 1))
    have hfun : f = (fun p : ℕ × ℕ => p.1 - p.2) ∘
        fun a => (((fun p : List (List Bool) × ℕ => p.2) ∘
          fun x => (dfsStep enc p T x)^[steps x] ([[]], 0)) a, 1) :=
      funext fun a => (hfinal_eq a).symm
    rw [hfun]; exact hcomp
  exact ComputableInPolyTime.unary_to_binary.comp hf_unary

/-! ### Theorem 2.2(1): `#P = TotP ↔ P = NP` -/

/-- **Theorem 2.2(1)** (`[iva25]`): `#P = TotP` if and only if `P = NP`. -/
theorem SharpP_eq_TotP_iff_P_eq_NP :
    SharpP encBits = TotP encBits ↔ P encBits = NP encBits := by
  constructor
  · intro hEq
    apply Set.Subset.antisymm P_subset_NP
    intro L hL
    obtain ⟨f, hf, hLiff⟩ := mem_NP_iff_exists_SharpP.mp hL
    rw [hEq] at hf
    have hpos := setOf_pos_mem_P_of_mem_TotP hf
    convert hpos using 1
    ext x
    simp only [Set.mem_ofPred_eq, hLiff x]
  · intro hPN
    apply Set.Subset.antisymm _ (TotP_subset_SharpP encBits)
    intro f hf
    rw [TotP_eq_TotPTree]
    obtain ⟨p, V, hV, hcount⟩ := mem_SharpP.mp hf
    let E : Set (List Bool) :=
      { q | ∃ x u : List Bool, q = encPair encBits encBits (x, u) ∧ u.length ≤ p.eval x.length ∧
          ∃ w : List Bool, w.length = p.eval x.length - u.length ∧ V (x, u ++ w) = true }
    have hE_NP : E ∈ NP encBits := by
      let D := Decoder.pair Decoder.bits Decoder.bits
      let Ver : List Bool × List Bool → Bool := fun qw =>
        let xu := D.decode qw.1
        decide (encPair encBits encBits xu = qw.1) &&
          decide (xu.2.length ≤ p.eval xu.1.length) &&
          V (xu.1, xu.2 ++ qw.2.take (p.eval xu.1.length - xu.2.length))
      have hVer : ComputableInPolyTime Ver (encPair encBits encBits) encBool := by
        let E0 := encPair encBits encBits
        have hq := ComputableInPolyTime.fst encBits encBits
        have hw := ComputableInPolyTime.snd encBits encBits
        have hxu := D.computableInPolyTime.comp hq
        have hx := (ComputableInPolyTime.fst encBits encBits).comp hxu
        have hu := (ComputableInPolyTime.snd encBits encBits).comp hxu
        have hre : ComputableInPolyTime (fun qw : List Bool × List Bool =>
            encPair encBits encBits (D.decode qw.1)) E0 encBits :=
          ComputableInPolyTime.encoding_comp hxu
        have h1 := ComputableInPolyTime.decide_eq' hre hq
        have hpx := (ComputableInPolyTime.unary_eval p).comp
          ((ComputableInPolyTime.length encBool (encL := encBits)).comp hx)
        have hul := (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
        have h2 := ComputableInPolyTime.unary_le' hul hpx
        have hrem := ComputableInPolyTime.unary_sub.comp (hpx.prod hul)
        have h3 := hV.comp (hx.prod (ComputableInPolyTime.bitsAppend hu
          (ComputableInPolyTime.bitsTakeWithInput hw hrem)))
        exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
      refine mem_NP.mpr ⟨p, Ver, hVer, fun q => ?_⟩
      constructor
      · rintro ⟨x, u, rfl, hule, w, hwlen, hVw⟩
        have hxlen : x.length ≤ (encPair encBits encBits (x, u)).length :=
          length_le_encPair_left encBits encBits (x, u)
        have hple : p.eval x.length ≤ p.eval (encPair encBits encBits (x, u)).length :=
          poly_eval_mono p hxlen
        let wpad := w ++ List.replicate
          (p.eval (encPair encBits encBits (x, u)).length - w.length) false
        refine ⟨wpad, by
          simp only [wpad, List.length_append, List.length_replicate, encBits_apply]; omega, ?_⟩
        simp only [Ver, D.decode_enc, decide_true, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨hule, ?_⟩
        have htake : wpad.take (p.eval x.length - u.length) = w := by
          rw [← hwlen]; simp [wpad]
        rwa [htake]
      · rintro ⟨w, hwlen, hVerw⟩
        simp only [Ver, Bool.and_eq_true, decide_eq_true_eq] at hVerw
        rcases hVerw with ⟨⟨heq, hule⟩, hVw⟩
        refine ⟨(D.decode q).1, (D.decode q).2, heq.symm, hule,
          w.take (p.eval (D.decode q).1.length - (D.decode q).2.length), ?_, hVw⟩
        have hxlen : (D.decode q).1.length ≤ q.length := by
          simpa only [encBits_apply, heq] using length_le_encPair_left encBits encBits (D.decode q)
        have hple := poly_eval_mono p hxlen
        rw [List.length_take, hwlen, encBits_apply]; omega
    rw [← hPN] at hE_NP
    obtain ⟨decE, hdecE, hdecE_iff⟩ := hE_NP
    let T : List Bool × List Bool → Bool := fun xu =>
      if xu.2.isEmpty then true
      else if xu.2.headD false then decE (encPair encBits encBits (xu.1, xu.2.tail))
      else !(xu.2.tail.any fun b => b)
    refine ⟨p + 1, T, ?_, ?_, ?_⟩
    · let E0 := encPair encBits encBits
      have hx := ComputableInPolyTime.fst encBits encBits
      have hu := ComputableInPolyTime.snd encBits encBits
      have hempty := ComputableInPolyTime.bitsIsEmpty.comp hu
      have hhd := Decoder.bool.computableInPolyTime.comp hu
      have htl := ComputableInPolyTime.bitsTail.comp hu
      have hR := hdecE.comp (ComputableInPolyTime.encoding_comp (hx.prod htl))
      have hL := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) htl
          (ComputableInPolyTime.snd E0 encBool))
      exact hempty.ite' (.const true) (hhd.ite' hR hL)
    · -- `IsPrunedTree`
      intro x
      refine ⟨by simp [T], fun u hlt => ?_⟩
      cases u with
      | nil =>
        refine ⟨fun _ => Or.inl (by simp [T]), fun h => by simp [T] at h⟩
      | cons b rest =>
        have hrest_lt : rest.length < p.eval x.length := by
          simp only [Polynomial.eval_add, Polynomial.eval_one, List.length_cons,
            encBits_apply] at hlt
          omega
        cases b
        · simp only [T, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons]
          constructor
          · intro h; left; simp_all
          · intro h; simp_all
        · simp only [T, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons]
          have hmem_E (v : List Bool) (hv : v.length ≤ p.eval x.length) :
              decE (encPair encBits encBits (x, v)) = true ↔
                ∃ w : List Bool, w.length = p.eval x.length - v.length ∧ V (x, v ++ w) = true := by
            rw [← hdecE_iff]
            constructor
            · rintro ⟨x', v', hp', _, w, hw⟩
              cases (encPair encBits encBits).injective hp'
              exact ⟨w, hw⟩
            · rintro ⟨w, hw⟩
              exact ⟨x, v, rfl, hv, w, hw⟩
          constructor
          · intro hlive
            obtain ⟨w, hwlen, hVw⟩ := (hmem_E rest hrest_lt.le).mp hlive
            cases w with
            | nil => simp at hwlen; omega
            | cons c wt =>
              cases c
              · left
                refine (hmem_E (rest ++ [false]) (by simp; omega)).mpr ⟨wt, ?_, ?_⟩
                · simp at hwlen ⊢; omega
                · simpa [List.append_assoc] using hVw
              · right
                refine (hmem_E (rest ++ [true]) (by simp; omega)).mpr ⟨wt, ?_, ?_⟩
                · simp at hwlen ⊢; omega
                · simpa [List.append_assoc] using hVw
          · intro hdead
            have hch (c : Bool) : decE (encPair encBits encBits (x, rest ++ [c])) = false := by
              by_contra htrue
              simp only [Bool.not_eq_false] at htrue
              obtain ⟨wt, hwt, hVwt⟩ := (hmem_E (rest ++ [c]) (by simp; omega)).mp htrue
              have hlive : decE (encPair encBits encBits (x, rest)) = true :=
                (hmem_E rest hrest_lt.le).mpr ⟨c :: wt, by simp at hwt ⊢; omega,
                  by simpa [List.append_assoc] using hVwt⟩
              rw [hlive] at hdead; cases hdead
            exact ⟨hch false, hch true⟩
    · intro x
      set D := p.eval x.length
      have hD : (p + 1).eval (encBits x).length = D + 1 := by simp [D]
      rw [hD]
      unfold Complexity.acceptCount
      rw [BitString.card_filter_ofFn_succ D (fun l => T (x, l) = true)]
      have hL : (Finset.univ.filter fun w : BitString D =>
          T (x, false :: List.ofFn w) = true).card = 1 := by
        simpa [T] using BitString.card_filter_not_any D
      have hR : (Finset.univ.filter fun w : BitString D =>
          T (x, true :: List.ofFn w) = true).card = f x := by
        rw [hcount x, encBits_apply]
        change (Finset.univ.filter fun w : BitString D => T (x, true :: List.ofFn w) = true).card =
          (Finset.univ.filter fun w : BitString D => V (x, List.ofFn w) = true).card
        refine congrArg Finset.card (Finset.filter_congr fun w _ => ?_)
        simp only [T, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons, ← hdecE_iff]
        constructor
        · rintro ⟨x', u', hp', _, wt, hwt, hVw⟩
          cases (encPair encBits encBits).injective hp'
          have hnil : wt = [] := List.eq_nil_of_length_eq_zero (by
            rw [List.length_ofFn] at hwt; dsimp only [D] at hwt; omega)
          simpa [hnil] using hVw
        · intro hVw
          exact ⟨x, List.ofFn w, rfl, by simp [D], [], by simp [D], by simpa using hVw⟩
      rw [hL, hR]; omega

/-! ### Theorem 3.1(5) and Theorem 3.2(4): `Low(TotP) = P` and `Low_f(TotP) = FP` -/

/-- Oracle substitution into `TotPWithOracle` from a language oracle in `P^B`. -/
theorem TotPWithOracle_subset_TotPWithOracle {A B : Set (List Bool)}
    (hA : A ∈ PWithOracle B encBits) :
    TotPWithOracle A enc ⊆ TotPWithOracle B enc := by
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, computableInPolyTimeWithOracle_subst_PWithOracle hA hT, hpruned, hcount⟩

/-- Oracle substitution into `TotPWithFuncOracle` from a language oracle in `P^g`. -/
theorem TotPWithOracle_subset_TotPWithFuncOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β} (hA : A ∈ PWithFuncOracle outG g encBits) :
    TotPWithOracle A enc ⊆ TotPWithFuncOracle outG g enc := by
  classical
  obtain ⟨dec, hdec, hiff⟩ := hA
  have hdecA : ComputableInPolyTimeWithFuncOracle outG g (fun w => decide (w ∈ A))
      encBits encBool := by
    convert hdec using 1
    funext w; rw [Bool.eq_iff_iff]; simpa using hiff w
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, computableInPolyTimeWithOracle_subst_funcOracle hdecA hT, hpruned, hcount⟩

/-- Oracle substitution into `TotPWithOracle` from a function oracle computable in `FP^A`. -/
theorem TotPWithFuncOracle_subset_TotPWithOracle {A : Set (List Bool)}
    {outG : β ↪ List Bool} {g : List Bool → β}
    (hg : ComputableInPolyTimeWithOracle A g encBits outG) :
    TotPWithFuncOracle outG g enc ⊆ TotPWithOracle A enc := by
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, hT.subst_oracle hg, hpruned, hcount⟩

/-- Every `TotP` function lies in `TotP^A` and `TotP^g`. -/
theorem TotP_subset_TotPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    TotP enc ⊆ TotPWithOracle A enc := by
  rw [TotP_eq_TotPTree]
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, hT.computableInPolyTimeWithOracle A, hpruned, hcount⟩

theorem TotP_subset_TotPWithFuncOracle (outG : β ↪ List Bool) (g : List Bool → β)
    (enc : α ↪ List Bool) : TotP enc ⊆ TotPWithFuncOracle outG g enc := by
  rw [TotP_eq_TotPTree]
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, ComputableInPolyTimeWithFuncOracle.of_polyTime hT, hpruned, hcount⟩

/-- Any oracle `A ∈ P` is low for `TotP`. -/
theorem TotPWithOracle_eq_TotP_of_mem_P {A : Set (List Bool)} (hA : A ∈ P encBits) :
    TotPWithOracle A enc = TotP enc := by
  apply Set.Subset.antisymm _ (TotP_subset_TotPWithOracle A enc)
  rw [TotP_eq_TotPTree]
  rintro f ⟨p, T, hT, hpruned, hcount⟩
  exact ⟨p, T, hT.computableInPolyTime hA, hpruned, hcount⟩

/-- The indicator function of `A` belongs to `TotP^A`. -/
theorem indicator_mem_TotPWithOracle (A : Set (List Bool)) :
    (fun x : List Bool => @ite ℕ (x ∈ A) (Classical.propDecidable _) 1 0) ∈
      TotPWithOracle A encBits := by
  classical
  let T : List Bool × List Bool → Bool := fun xu =>
    if xu.2.isEmpty then true
    else if xu.2.headD false then decide (xu.1 ∈ A)
    else true
  refine ⟨1, T, ?_, ?_, ?_⟩
  · have hq : ComputableInPolyTimeWithOracle A
        (fun xu : List Bool × List Bool => decide (xu.1 ∈ A))
        (encPair encBits encBits) encBool :=
      (computableInPolyTimeWithOracle_mem A).preprocess (ComputableInPolyTime.fst encBits encBits)
    have hpost : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × Bool =>
          if p.1.2.isEmpty then true else if p.1.2.headD false then p.2 else true)
        (encPair (encPair encBits encBits) encBool) encBool := by
      let E0 := encPair encBits encBits
      have hxu := ComputableInPolyTime.fst E0 encBool
      have hb := ComputableInPolyTime.snd E0 encBool
      have hu := (ComputableInPolyTime.snd encBits encBits).comp hxu
      have hempty := ComputableInPolyTime.bitsIsEmpty.comp hu
      have hhd := Decoder.bool.computableInPolyTime.comp hu
      exact hempty.ite' (.const true) (hhd.ite' hb (.const true))
    exact hq.map_with (g := fun xu b =>
      if xu.2.isEmpty then true else if xu.2.headD false then b else true) hpost
  · intro x
    refine ⟨by simp [T], fun u hlt => ?_⟩
    simp only [Polynomial.eval_one] at hlt
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu
    exact ⟨fun _ => Or.inl (by simp [T]), fun h => by simp [T] at h⟩
  · intro x
    simp only [Polynomial.eval_one]
    unfold Complexity.acceptCount
    rw [show (1 : ℕ) = 0 + 1 from rfl,
      BitString.card_filter_ofFn_succ 0 (fun l => T (x, l) = true)]
    have hL : (Finset.univ.filter fun w : BitString 0 =>
        T (x, false :: List.ofFn w) = true).card = 1 := by
      have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim v Fin.elim0
      rw [huniv, Finset.filter_singleton]; simp [T]
    have hR : (Finset.univ.filter fun w : BitString 0 =>
        T (x, true :: List.ofFn w) = true).card = if x ∈ A then 1 else 0 := by
      have huniv : (Finset.univ : Finset (BitString 0)) = {Fin.elim0} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim v Fin.elim0
      rw [huniv, Finset.filter_singleton]
      by_cases hx : x ∈ A <;> simp [T, hx]
    rw [hL, hR]
    by_cases hx : x ∈ A <;> simp [hx]

/-- **Theorem 3.1(5)**: `Low(TotP) = P`, i.e. `TotP^A = TotP ↔ A ∈ P`. -/
theorem TotPWithOracle_eq_TotP_iff {A : Set (List Bool)} :
    TotPWithOracle A encBits = TotP encBits ↔ A ∈ P encBits := by
  classical
  constructor
  · intro hEq
    have hind : (fun x : List Bool => if x ∈ A then 1 else 0) ∈ TotP encBits := by
      rw [← hEq]; exact indicator_mem_TotPWithOracle A
    have hfp : (fun x : List Bool => if x ∈ A then 1 else 0) ∈ FPPos encBits :=
      TotP_polyBounded_mem_FPPos hind ⟨1, fun x => by split_ifs <;> simp⟩
    refine ⟨fun x => decide ((if x ∈ A then (1 : ℕ) else 0) = 1),
      ComputableInPolyTime.decide_eq' hfp (.const 1), fun x => ?_⟩
    by_cases hx : x ∈ A <;> simp [hx]
  · exact TotPWithOracle_eq_TotP_of_mem_P

/-- **Theorem 3.2(4)** (polymorphic in decoded output encoding): a polynomially length-bounded
function `g` is low for `TotP` if and only if `g` is computable in polynomial time. -/
theorem TotPWithFuncOracle_eq_TotP_iff {outG : β ↪ List Bool} (D : Decoder outG)
    {g : List Bool → β} (hbd : PolyBoundedLength outG g) :
    TotPWithFuncOracle outG g encBits = TotP encBits ↔ ComputableInPolyTime g encBits outG := by
  constructor
  · intro hEq
    have hpre_low : TotPWithOracle (pregraph outG g) encBits = TotP encBits := by
      apply Set.Subset.antisymm _ (TotP_subset_TotPWithOracle (pregraph outG g) encBits)
      rw [← hEq]
      exact TotPWithOracle_subset_TotPWithFuncOracle (pregraph_mem_PWithFuncOracle hbd)
    have hpre_P : pregraph outG g ∈ P encBits :=
      TotPWithOracle_eq_TotP_iff.mp hpre_low
    exact (computableInPolyTimeWithOracle_of_pregraph D hbd).computableInPolyTime hpre_P
  · intro hg
    apply Set.Subset.antisymm _ (TotP_subset_TotPWithFuncOracle outG g encBits)
    rw [TotP_eq_TotPTree]
    rintro f ⟨p, T, hT, hpruned, hcount⟩
    exact ⟨p, T, hT.computableInPolyTime hg, hpruned, hcount⟩

end Papers.arxiv_2507_04110
