module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v1), https://arxiv.org/abs/2507.20611v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.RationalSolver

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for DP Table Construction and Layer Transitions

Proves multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`)
for the layer-0 table initializers (`initBlackTable`, `initWhiteTable`), table transition maps
(`stepBlackTable`, `stepWhiteTable`), layer-exit collector (`collectLayerExit`), and full
one-layer transition `dpLayerStep`.

## Main declarations

- `initBlackTable_polyTime`, `initWhiteTable_polyTime`
- `stepBlackTable_polyTime`, `stepWhiteTable_polyTime`
- `collectLayerExit_polyTime`, `dpLayerStep_polyTime`

## Source correspondence

- `algorithm.tex` (lines 44–46, Corollary 4.1): polynomial-time DP layer transition step.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open List Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private abbrev encJobRat : (ℚ × Bool) ↪ List Bool := encPair encRat encBool
private abbrev encCandRat : List (ℚ × Bool) ↪ List Bool := encList encJobRat
private abbrev encOptCand : Option (List (ℚ × Bool)) ↪ List Bool := encOption encCandRat
private abbrev encRow : List (Option (List (ℚ × Bool))) ↪ List Bool := encList encOptCand
private abbrev encTable : List (List (Option (List (ℚ × Bool)))) ↪ List Bool := encList encRow

private lemma map_fst_zip_sublist {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.fst <+ l₁
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, _ :: bs => by
    simpa [List.zip_cons_cons] using (map_fst_zip_sublist as bs).cons_cons a

@[fun_prop]
private lemma initBlackRow_polyTime :
    ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
      initBlackRow p.1.1 p.1.2 p.2)
      (encPair (encPair encCandRat encCandRat) encUnary) encRow := by
  simp_rw [initBlackRow_def]
  refine ite' (by fun_prop) (const []) ?_
  let parFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → Unit := fun _ ↦ ()
  let listFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → List (ℚ × Bool) :=
    fun p ↦ p.1.2.tail
  let initFn : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ →
      List (ℚ × Bool) × List (Option (List (ℚ × Bool))) :=
    fun p ↦
      let b0 := p.1.2.headD (0, true)
      let c0 := orientFirstBlockRat (p.1.1.take (p.2 + 1)) b0 ++ [b0]
      (c0, [some c0])
  let stepFn : Unit →
      (List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) → (ℚ × Bool) →
      (List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) :=
    fun _ acc b ↦ let nxt := acc.1 ++ [b]; (nxt, some nxt :: acc.2)
  let tailBound (B consumed : List (ℚ × Bool)) : ℕ :=
    match B with
    | [] => (encCandRat [(0, true)]).length
    | bh :: _ => (encCandRat (bh :: consumed)).length
  let inv : ((List (ℚ × Bool) × List (ℚ × Bool)) × ℕ) → List (ℚ × Bool) →
      (List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) → Prop :=
    fun p consumed st ↦
      (encCandRat st.1).length ≤ (encCandRat p.1.1).length + tailBound p.1.2 consumed ∧
      st.2.length ≤ consumed.length + 1 ∧
      ∀ o ∈ st.2, (encOptCand o).length ≤
        1 + (encCandRat p.1.1).length + (encCandRat p.1.2).length + (encCandRat [(0, true)]).length
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encPair (encPair encCandRat encCandRat) encUnary)
    (encA := encJobRat)
    (encB := encPair encCandRat encRow)
    (encL := encCandRat)
    (encP := encUnit)
    (par := parFn) (list := listFn) (init := initFn) (step := stepFn)
    (by fun_prop)
    (by fun_prop)
    (by dsimp only [initFn]; fun_prop)
    (by dsimp only [stepFn]; fun_prop)
    inv
    (fun p ↦ by
      set b0 := p.1.2.headD (0, true)
      set c0 := orientFirstBlockRat (p.1.1.take (p.2 + 1)) b0 ++ [b0]
      have ht := length_encCand_sublist_le (List.take_sublist (p.2 + 1) p.1.1)
      cases hB : p.1.2 with
      | nil =>
        have hc0 : (encCandRat c0).length ≤
            (encCandRat p.1.1).length + (encCandRat [(0, true)]).length := by
          simp only [c0, b0, hB, List.headD_nil, encList_append, List.length_append,
            length_encCand_orientFirst]
          dsimp only [encCandRat, encJobRat] at ht ⊢
          omega
        refine ⟨by simpa [inv, tailBound, hB] using hc0, by simp [initFn], ?_⟩
        intro o ho
        simp only [initFn, List.mem_singleton] at ho
        subst ho
        simp only [encOption_some, List.length_cons]
        dsimp only [c0, b0] at hc0
        simp only [hB] at hc0 ⊢
        omega
      | cons bh bt =>
        have hc0 : (encCandRat c0).length ≤
            (encCandRat p.1.1).length + (encCandRat [bh]).length := by
          simp only [c0, b0, hB, List.headD_cons, encList_append, List.length_append,
            length_encCand_orientFirst]
          dsimp only [encCandRat, encJobRat] at ht ⊢
          omega
        have hbh_le : (encCandRat [bh]).length ≤ (encCandRat (bh :: bt)).length :=
          length_encCand_sublist_le (by simp)
        refine ⟨by simpa [inv, tailBound, hB] using hc0, by simp [initFn], ?_⟩
        intro o ho
        simp only [initFn, List.mem_singleton] at ho
        subst ho
        simp only [encOption_some, List.length_cons]
        dsimp only [c0, b0] at hc0
        simp only [hB] at hc0 hbh_le ⊢
        omega)
    (fun p consumed st b hpref ⟨hst1, _, ho⟩ ↦ by
      cases hB : p.1.2 with
      | nil => simp [listFn, hB] at hpref
      | cons bh bt =>
        simp only [listFn, hB, List.tail_cons] at hpref
        have hstep1 : (encCandRat (st.1 ++ [b])).length ≤
            (encCandRat p.1.1).length + (encCandRat (bh :: (consumed ++ [b]))).length := by
          simp only [tailBound, hB] at hst1
          simp only [encList_append, List.length_append] at hst1 ⊢
          have hcons : (encCandRat (bh :: (consumed ++ [b]))).length =
              (encCandRat (bh :: consumed)).length + (encCandRat [b]).length := by
            rw [show bh :: (consumed ++ [b]) = (bh :: consumed) ++ [b] from rfl,
              encList_append, List.length_append]
          dsimp only [encCandRat] at hst1 hcons ⊢
          omega
        have hsub : (encCandRat (bh :: (consumed ++ [b]))).length ≤
            (encCandRat (bh :: bt)).length :=
          encCand_head_cons_sublist_length hpref
        refine ⟨by simpa [tailBound, hB, stepFn] using hstep1,
          by simp [stepFn]; omega, ?_⟩
        intro o ho_mem
        simp only [stepFn, List.mem_cons] at ho_mem
        rcases ho_mem with rfl | htail
        · simp only [encOption_some, List.length_cons]
          rw [hB]; omega
        · exact ho o htail)
    (size := fun p ↦
      let C := 1 + (encCandRat p.1.1).length + (encCandRat p.1.2).length +
        (encCandRat [(0, true)]).length
      2 * C + 1 + ((encCandRat p.1.2).length + 1) * (2 * C + 1))
    (by
      let f1 : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → ℕ :=
        fun p ↦ (encCandRat p.1.1).length
      let f2 : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ → ℕ :=
        fun p ↦ (encCandRat p.1.2).length
      have hf1 : PolyBounded
          (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
            (encPair (encPair encCandRat encCandRat) encUnary p).length) f1 :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
      have hf2 : PolyBounded
          (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × ℕ ↦
            (encPair (encPair encCandRat encCandRat) encUnary p).length) f2 :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p))
      let Cfn := ((PolyBounded.const 1 |>.add hf1).add hf2).add
        (PolyBounded.const (encCandRat [(0, true)]).length)
      exact (((PolyBounded.const 2 |>.mul Cfn).add (PolyBounded.const 1)).add
        ((hf2.add (PolyBounded.const 1)).mul
          ((PolyBounded.const 2 |>.mul Cfn).add (PolyBounded.const 1)))))
    (fun p consumed st hpref ⟨hst1, _, ho⟩ ↦ by
      have htb : tailBound p.1.2 consumed ≤
          (encCandRat p.1.2).length + (encCandRat [(0, true)]).length := by
        cases hB : p.1.2 with
        | nil => simp [tailBound]
        | cons bh bt =>
          simp only [listFn, hB, List.tail_cons] at hpref
          simp only [tailBound]
          exact (encCand_head_cons_sublist_length hpref).trans (Nat.le_add_right _ _)
      have hst1_le : (encCandRat st.1).length ≤
          1 + (encCandRat p.1.1).length + (encCandRat p.1.2).length +
            (encCandRat [(0, true)]).length := by omega
      have hlen_cons : consumed.length ≤ (encCandRat p.1.2).length := by
        have h1 : consumed.length ≤ (listFn p).length := hpref.length_le
        have h2 : (listFn p).length ≤ p.1.2.length := by simp [listFn]
        exact h1.trans (h2.trans (length_le_length_encList encJobRat p.1.2))
      have hrow : (encRow st.2).length ≤ ((encCandRat p.1.2).length + 1) *
          (2 * (1 + (encCandRat p.1.1).length + (encCandRat p.1.2).length +
            (encCandRat [(0, true)]).length) + 1) := by
        refine (length_encList_le encOptCand st.2 ho).trans ?_
        exact Nat.mul_le_mul_right _ (by omega)
      rw [length_encPair]
      dsimp only
      omega)
  exact (listReverse encOptCand).comp hfold.1.snd'

@[fun_prop]
lemma initBlackTable_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × List (ℚ × Bool) ↦ initBlackTable p.1 p.2)
      (encPair (encList (encPair encRat encBool)) (encList (encPair encRat encBool)))
      (encList (encList (encOption (encList (encPair encRat encBool))))) := by
  simp_rw [initBlackTable_def]
  refine mapWithInput (ComputableInPolyTime.range.comp
    ((length_list encJobRat).comp (fst encCandRat encCandRat))) ?_
  exact initBlackRow_polyTime

@[fun_prop]
lemma initWhiteTable_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × List (ℚ × Bool) ↦ initWhiteTable p.1 p.2)
      (encPair (encList (encPair encRat encBool)) (encList (encPair encRat encBool)))
      (encList (encList (encOption (encList (encPair encRat encBool))))) := by
  simp_rw [initWhiteTable_def]
  refine ite' (by fun_prop) (const []) ?_
  let row0Fn : List (ℚ × Bool) × List (ℚ × Bool) → List (Option (List (ℚ × Bool))) := fun p ↦
    let w0 := p.1.headD (0, false)
    (List.range p.2.length).map fun j ↦
      some (orientFirstBlockRat (p.2.take (j + 1)) w0 ++ [w0])
  have hrow0 : ComputableInPolyTime row0Fn (encPair encCandRat encCandRat) encRow := by
    dsimp only [row0Fn]
    refine mapWithInput (ComputableInPolyTime.range.comp
      ((length_list encJobRat).comp (snd encCandRat encCandRat))) ?_
    fun_prop
  have hrow0_bound : ∀ p (o : Option (List (ℚ × Bool))), o ∈ row0Fn p →
      (encOptCand o).length ≤ 1 + (encCandRat p.2).length + (encCandRat p.1).length +
        (encCandRat [(0, false)]).length := by
    intro p o ho
    simp only [row0Fn, List.mem_map, List.mem_range] at ho
    rcases ho with ⟨j, _, rfl⟩
    simp only [encOption_some, List.length_cons]
    have ht := length_encCand_sublist_le (List.take_sublist (j + 1) p.2)
    have hlen_app : (encCandRat (orientFirstBlockRat (p.2.take (j + 1)) (p.1.headD (0, false)) ++
        [p.1.headD (0, false)])).length =
        (encCandRat (p.2.take (j + 1))).length + (encCandRat [p.1.headD (0, false)]).length := by
      rw [encList_append, List.length_append, length_encCand_orientFirst]
    have hw0 : (encCandRat [p.1.headD (0, false)]).length ≤
        (encCandRat p.1).length + (encCandRat [(0, false)]).length := by
      cases hW : p.1 with
      | nil => simp
      | cons wh wt =>
        simp only [List.headD_cons]
        exact (length_encCand_sublist_le (by simp)).trans (Nat.le_add_right _ _)
    dsimp only [encCandRat, encJobRat] at ht hlen_app hw0 ⊢
    omega
  have hrow0_len : ∀ p, (row0Fn p).length = p.2.length := fun p ↦ by simp [row0Fn]
  let parFn : List (ℚ × Bool) × List (ℚ × Bool) → Unit := fun _ ↦ ()
  let listFn : List (ℚ × Bool) × List (ℚ × Bool) → List (ℚ × Bool) := fun p ↦ p.1.tail
  let initFn : List (ℚ × Bool) × List (ℚ × Bool) →
      List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool)))) :=
    fun p ↦ let r := row0Fn p; (r, [r])
  let stepFn : Unit →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) →
      (ℚ × Bool) →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) :=
    fun _ acc w ↦
      let newRow := acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]
      (newRow, newRow :: acc.2)
  have hstep : ComputableInPolyTime
      (fun q : (Unit × (List (Option (List (ℚ × Bool))) ×
          List (List (Option (List (ℚ × Bool)))))) × (ℚ × Bool) ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit (encPair encRow encTable)) encJobRat)
      (encPair encRow encTable) := by
    dsimp only [stepFn]
    have hnew : ComputableInPolyTime
        (fun q : (Unit × (List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool)))))) × (ℚ × Bool) ↦
          q.1.2.1.map fun o ↦ o.map fun s ↦ s ++ [q.2])
        (encPair (encPair encUnit (encPair encRow encTable)) encJobRat) encRow := by
      refine mapWithInput (by fun_prop) ?_
      refine optionMapWithInput (by fun_prop) ?_
      fun_prop
    exact hnew.prod (ComputableInPolyTime.cons encRow |>.comp (hnew.prod (by fun_prop)))
  let inv : (List (ℚ × Bool) × List (ℚ × Bool)) → List (ℚ × Bool) →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) → Prop :=
    fun p consumed st ↦
      st.1.length = p.2.length ∧
      st.2.length ≤ consumed.length + 1 ∧
      (∀ o ∈ st.1, (encOptCand o).length ≤
        1 + (encCandRat p.2).length + (encCandRat p.1).length +
          (encCandRat [(0, false)]).length + (encCandRat consumed).length) ∧
      (∀ r ∈ st.2, r.length = p.2.length ∧
        ∀ o ∈ r, (encOptCand o).length ≤
          1 + (encCandRat p.2).length + (encCandRat p.1).length +
            (encCandRat [(0, false)]).length + (encCandRat consumed).length)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encPair encCandRat encCandRat)
    (encA := encJobRat)
    (encB := encPair encRow encTable)
    (encL := encCandRat)
    (encP := encUnit)
    (par := parFn) (list := listFn) (init := initFn) (step := stepFn)
    (by fun_prop) (by fun_prop) (hrow0.prod (by fun_prop)) hstep inv
    (fun p ↦ ⟨hrow0_len p, by simp [initFn], fun o ho ↦ by simpa using hrow0_bound p o ho,
      fun r hr ↦ by
        simp only [initFn, List.mem_singleton] at hr; subst hr
        exact ⟨hrow0_len p, fun o ho ↦ by simpa using hrow0_bound p o ho⟩⟩)
    (fun p consumed st w _ ⟨hlen1, _, ho1, hr2⟩ ↦ by
      have hnew_len : (st.1.map fun o ↦ o.map fun s ↦ s ++ [w]).length = p.2.length := by
        simpa using hlen1
      have hnew_o : ∀ o ∈ (st.1.map fun o ↦ o.map fun s ↦ s ++ [w]),
          (encOptCand o).length ≤ 1 + (encCandRat p.2).length + (encCandRat p.1).length +
            (encCandRat [(0, false)]).length + (encCandRat (consumed ++ [w])).length := by
        intro o ho
        simp only [List.mem_map] at ho
        rcases ho with ⟨o0, ho0, rfl⟩
        have h0 := ho1 o0 ho0
        cases o0 with
        | none => simp
        | some s =>
          simp only [Option.map_some, encOption_some, List.length_cons, encList_append,
            List.length_append] at h0 ⊢
          dsimp only [encCandRat] at h0 ⊢
          omega
      refine ⟨hnew_len, by simp [stepFn]; omega, hnew_o, fun r hr ↦ ?_⟩
      simp only [stepFn, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact ⟨hnew_len, hnew_o⟩
      · obtain ⟨hrlen, hro⟩ := hr2 r htail
        refine ⟨hrlen, fun o ho ↦ (hro o ho).trans ?_⟩
        simp only [encList_append, List.length_append]
        dsimp only [encCandRat]
        omega)
    (size := fun p ↦
      let B := 1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
        (encCandRat [(0, false)]).length
      let R := (encCandRat p.2).length * (2 * B + 1)
      2 * R + 1 + ((encCandRat p.1).length + 1) * (2 * R + 1))
    (by
      let f1 : List (ℚ × Bool) × List (ℚ × Bool) → ℕ := fun p ↦ (encCandRat p.1).length
      let f2 : List (ℚ × Bool) × List (ℚ × Bool) → ℕ := fun p ↦ (encCandRat p.2).length
      have hf1 : PolyBounded (fun p : List (ℚ × Bool) × List (ℚ × Bool) ↦
          (encPair encCandRat encCandRat p).length) f1 :=
        PolyBounded.mono PolyBounded.self (fun p ↦ length_le_encPair_left _ _ p)
      have hf2 : PolyBounded (fun p : List (ℚ × Bool) × List (ℚ × Bool) ↦
          (encPair encCandRat encCandRat p).length) f2 :=
        PolyBounded.mono PolyBounded.self (fun p ↦ length_le_encPair_right _ _ p)
      let Bfn := (((PolyBounded.const 1 |>.add hf2).add
        (PolyBounded.const 2 |>.mul hf1)).add (PolyBounded.const (encCandRat [(0, false)]).length))
      let Rfn := hf2.mul ((PolyBounded.const 2 |>.mul Bfn).add (PolyBounded.const 1))
      exact ((PolyBounded.const 2 |>.mul Rfn).add (PolyBounded.const 1)).add
        ((hf1.add (PolyBounded.const 1)).mul
          ((PolyBounded.const 2 |>.mul Rfn).add (PolyBounded.const 1))))
    (fun p consumed st hpref ⟨hlen1, _, ho1, hr2⟩ ↦ by
      have hcons_sub : consumed <+ p.1 :=
        hpref.sublist.trans (List.tail_sublist p.1)
      have hcons_enc : (encCandRat consumed).length ≤ (encCandRat p.1).length :=
        length_encCand_sublist_le hcons_sub
      have hcons_len : consumed.length ≤ (encCandRat p.1).length :=
        hcons_sub.length_le.trans (length_le_length_encList encJobRat p.1)
      have hB_le : p.2.length ≤ (encCandRat p.2).length := length_le_length_encList encJobRat p.2
      have hrow1 : (encRow st.1).length ≤ (encCandRat p.2).length *
          (2 * (1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
            (encCandRat [(0, false)]).length) + 1) := by
        have ho1' : ∀ o ∈ st.1, (encOptCand o).length ≤
            1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
              (encCandRat [(0, false)]).length := fun o ho ↦ (ho1 o ho).trans (by omega)
        refine (length_encList_le encOptCand st.1 ho1').trans ?_
        rw [hlen1]
        exact Nat.mul_le_mul_right _ hB_le
      have htab2 : (encTable st.2).length ≤ ((encCandRat p.1).length + 1) *
          (2 * ((encCandRat p.2).length *
            (2 * (1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
              (encCandRat [(0, false)]).length) + 1)) + 1) := by
        have hrow_r : ∀ r ∈ st.2, (encRow r).length ≤ (encCandRat p.2).length *
            (2 * (1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
              (encCandRat [(0, false)]).length) + 1) := by
          intro r hr
          obtain ⟨hrlen, hro⟩ := hr2 r hr
          have hro' : ∀ o ∈ r, (encOptCand o).length ≤
              1 + (encCandRat p.2).length + 2 * (encCandRat p.1).length +
                (encCandRat [(0, false)]).length := fun o ho ↦ (hro o ho).trans (by omega)
          refine (length_encList_le encOptCand r hro').trans ?_
          rw [hrlen]
          exact Nat.mul_le_mul_right _ hB_le
        refine (length_encList_le encRow st.2 hrow_r).trans ?_
        exact Nat.mul_le_mul_right _ (by omega)
      rw [length_encPair]
      dsimp only
      omega)
  exact (listReverse encRow).comp hfold.1.snd'

@[fun_prop]
private lemma stepBlackRow_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) ↦
      stepBlackRow p.1 p.2)
      (encPair encCandRat encRow) encRow := by
  simp_rw [stepBlackRow_def]
  refine ite' (by fun_prop) (const []) ?_
  let parFn : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) → Unit := fun _ ↦ ()
  let listFn : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) →
      List ((ℚ × Bool) × Option (List (ℚ × Bool))) := fun p ↦ p.1.tail.zip p.2
  let initFn : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) →
      Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool))) := fun _ ↦ (none, [none])
  let stepFn : Unit → (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool)))) →
      ((ℚ × Bool) × Option (List (ℚ × Bool))) →
      (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool)))) :=
    fun _ acc p ↦
      let candW := p.2.map fun s ↦ s ++ [p.1]
      let candB := acc.1.map fun s ↦ s ++ [p.1]
      let nxt := pickCheaperOpt candW candB
      (nxt, nxt :: acc.2)
  have hstep : ComputableInPolyTime
      (fun q : (Unit × (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool))))) ×
          ((ℚ × Bool) × Option (List (ℚ × Bool))) ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit (encPair encOptCand encRow)) (encPair encJobRat encOptCand))
      (encPair encOptCand encRow) := by
    dsimp only [stepFn]
    have hcandW : ComputableInPolyTime
        (fun q : (Unit × (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool))))) ×
            ((ℚ × Bool) × Option (List (ℚ × Bool))) ↦
          q.2.2.map fun s ↦ s ++ [q.2.1])
        (encPair (encPair encUnit (encPair encOptCand encRow)) (encPair encJobRat encOptCand))
        encOptCand := by
      refine optionMapWithInput (by fun_prop) ?_
      fun_prop
    have hcandB : ComputableInPolyTime
        (fun q : (Unit × (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool))))) ×
            ((ℚ × Bool) × Option (List (ℚ × Bool))) ↦
          q.1.2.1.map fun s ↦ s ++ [q.2.1])
        (encPair (encPair encUnit (encPair encOptCand encRow)) (encPair encJobRat encOptCand))
        encOptCand := by
      refine optionMapWithInput (by fun_prop) ?_
      fun_prop
    have hnxt : ComputableInPolyTime
        (fun q : (Unit × (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool))))) ×
            ((ℚ × Bool) × Option (List (ℚ × Bool))) ↦
          pickCheaperOpt (q.2.2.map fun s ↦ s ++ [q.2.1]) (q.1.2.1.map fun s ↦ s ++ [q.2.1]))
        (encPair (encPair encUnit (encPair encOptCand encRow)) (encPair encJobRat encOptCand))
        encOptCand :=
      pickCheaperOpt_polyTime.comp (hcandW.prod hcandB)
    exact hnxt.prod (ComputableInPolyTime.cons encOptCand |>.comp (hnxt.prod (by fun_prop)))
  let inv : (List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) →
      List ((ℚ × Bool) × Option (List (ℚ × Bool))) →
      (Option (List (ℚ × Bool)) × List (Option (List (ℚ × Bool)))) → Prop :=
    fun p consumed st ↦
      (encOptCand st.1).length ≤
        1 + (encRow p.2).length + (encCandRat (consumed.map Prod.fst)).length ∧
      st.2.length ≤ consumed.length + 1 ∧
      ∀ o ∈ st.2, (encOptCand o).length ≤
        1 + (encRow p.2).length + (encCandRat (consumed.map Prod.fst)).length
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encPair encCandRat encRow)
    (encA := encPair encJobRat encOptCand)
    (encB := encPair encOptCand encRow)
    (encL := encList (encPair encJobRat encOptCand))
    (encP := encUnit)
    (par := parFn) (list := listFn) (init := initFn) (step := stepFn)
    (by fun_prop)
    (by dsimp only [listFn]; fun_prop)
    (by dsimp only [initFn]; fun_prop)
    hstep
    inv
    (fun p ↦ by simp [inv, initFn])
    (fun p consumed st v hpref ⟨hst1, _, ho⟩ ↦ by
      have hv_mem : v ∈ p.1.tail.zip p.2 := hpref.mem (by simp)
      have hv2_mem : v.2 ∈ p.2 := (List.of_mem_zip hv_mem).2
      have hv2_le : (encOptCand v.2).length ≤ (encRow p.2).length :=
        length_encOptCand_mem_row hv2_mem
      have hcw : (encOptCand (v.2.map fun s ↦ s ++ [v.1])).length ≤
          1 + (encRow p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
        cases h2 : v.2 with
        | none => simp
        | some s =>
          simp only [h2, encOption_some, List.length_cons] at hv2_le
          simp only [Option.map_some, encOption_some, List.length_cons, encList_append,
            List.map_append, List.map_singleton, List.length_append]
          have hv1_le : (encCandRat [v.1]).length ≤
              (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
            simp [encList_append]
          dsimp only [encCandRat, encJobRat, encOptCand] at hv2_le hv1_le ⊢
          omega
      have hcb : (encOptCand (st.1.map fun s ↦ s ++ [v.1])).length ≤
          1 + (encRow p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
        cases h1 : st.1 with
        | none => simp
        | some s =>
          simp only [h1, encOption_some, List.length_cons] at hst1
          simp only [Option.map_some, encOption_some, List.length_cons, encList_append,
            List.map_append, List.map_singleton, List.length_append]
          dsimp only [encCandRat, encJobRat, encOptCand] at hst1 ⊢
          omega
      have hnxt_eq :
          pickCheaperOpt (v.2.map fun s ↦ s ++ [v.1]) (st.1.map fun s ↦ s ++ [v.1]) =
          (v.2.map fun s ↦ s ++ [v.1]) ∨
          pickCheaperOpt (v.2.map fun s ↦ s ++ [v.1]) (st.1.map fun s ↦ s ++ [v.1]) =
          (st.1.map fun s ↦ s ++ [v.1]) :=
        pickCheaperOpt_eq_left_or_right _ _
      have hnxt_le : (encOptCand (stepFn () st v).1).length ≤
          1 + (encRow p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
        dsimp only [stepFn]
        rcases hnxt_eq with heq | heq
        · rw [heq]; exact hcw
        · rw [heq]; exact hcb
      refine ⟨hnxt_le, by simp [stepFn]; omega, fun o ho_mem ↦ ?_⟩
      simp only [stepFn, List.mem_cons] at ho_mem
      rcases ho_mem with rfl | htail
      · exact hnxt_le
      · refine (ho o htail).trans ?_
        simp [encList_append])
    (size := fun p ↦
      let M := 1 + (encRow p.2).length + (encCandRat p.1).length
      2 * M + 1 + ((encCandRat p.1).length + 1) * (2 * M + 1))
    (by
      let f1 : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) → ℕ :=
        fun p ↦ (encCandRat p.1).length
      let f2 : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) → ℕ :=
        fun p ↦ (encRow p.2).length
      have hf1 : PolyBounded (fun p : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) ↦
          (encPair encCandRat encRow p).length) f1 :=
        PolyBounded.mono PolyBounded.self (fun p ↦ length_le_encPair_left _ _ p)
      have hf2 : PolyBounded (fun p : List (ℚ × Bool) × List (Option (List (ℚ × Bool))) ↦
          (encPair encCandRat encRow p).length) f2 :=
        PolyBounded.mono PolyBounded.self (fun p ↦ length_le_encPair_right _ _ p)
      let Mfn := (PolyBounded.const 1 |>.add hf2).add hf1
      exact ((PolyBounded.const 2 |>.mul Mfn).add (PolyBounded.const 1)).add
        ((hf1.add (PolyBounded.const 1)).mul
          ((PolyBounded.const 2 |>.mul Mfn).add (PolyBounded.const 1))))
    (fun p consumed st hpref ⟨hst1, _, ho⟩ ↦ by
      have hsub_zip : consumed.map Prod.fst <+ (listFn p).map Prod.fst :=
        (hpref.sublist.map Prod.fst)
      have hsub_tail : (listFn p).map Prod.fst <+ p.1.tail := map_fst_zip_sublist _ _
      have hcons_sub : consumed.map Prod.fst <+ p.1 :=
        hsub_zip.trans (hsub_tail.trans (List.tail_sublist p.1))
      have hcons_enc : (encCandRat (consumed.map Prod.fst)).length ≤ (encCandRat p.1).length :=
        length_encCand_sublist_le hcons_sub
      have hcons_len : consumed.length ≤ (encCandRat p.1).length := by
        have := hcons_sub.length_le
        simp only [List.length_map] at this
        exact this.trans (length_le_length_encList encJobRat p.1)
      have hrow : (encRow st.2).length ≤ ((encCandRat p.1).length + 1) *
          (2 * (1 + (encRow p.2).length + (encCandRat p.1).length) + 1) := by
        have ho' : ∀ o ∈ st.2, (encOptCand o).length ≤
            1 + (encRow p.2).length + (encCandRat p.1).length :=
          fun o ho_m ↦ (ho o ho_m).trans (by omega)
        refine (length_encList_le encOptCand st.2 ho').trans ?_
        exact Nat.mul_le_mul_right _ (by omega)
      rw [length_encPair]
      dsimp only
      omega)
  exact (listReverse encOptCand).comp hfold.1.snd'

@[fun_prop]
private lemma stepBlackTable_polyTime :
    ComputableInPolyTime (fun p : List (ℚ × Bool) × List (List (Option (List (ℚ × Bool)))) ↦
      stepBlackTable p.1 p.2)
      (encPair encCandRat encTable) encTable := by
  simp_rw [stepBlackTable_def]
  refine mapWithInput (by fun_prop) ?_
  exact stepBlackRow_polyTime.comp ((fst _ _ |>.fst').prod (snd _ _))

@[fun_prop]
private lemma stepWhiteRow_polyTime :
    ComputableInPolyTime (fun p : (ℚ × Bool) ×
      (List (Option (List (ℚ × Bool))) × List (Option (List (ℚ × Bool)))) ↦
      stepWhiteRow p.1 p.2.1 p.2.2)
      (encPair encJobRat (encPair encRow encRow)) encRow := by
  simp_rw [stepWhiteRow_def]
  refine mapWithInput (by fun_prop) ?_
  refine pickCheaperOpt_polyTime.comp (ComputableInPolyTime.prod ?_ ?_)
  · refine optionMapWithInput (by fun_prop) ?_
    fun_prop
  · refine optionMapWithInput (by fun_prop) ?_
    fun_prop

@[fun_prop]
private lemma stepWhiteTable_polyTime :
    ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
      List (List (Option (List (ℚ × Bool)))) ↦ stepWhiteTable p.1.1 p.1.2 p.2)
      (encPair (encPair encCandRat encCandRat) encTable) encTable := by
  simp_rw [stepWhiteTable_def]
  refine ite' (by fun_prop) (const []) ?_
  let parFn : (List (ℚ × Bool) × List (ℚ × Bool)) ×
      List (List (Option (List (ℚ × Bool)))) → Unit := fun _ ↦ ()
  let listFn : (List (ℚ × Bool) × List (ℚ × Bool)) × List (List (Option (List (ℚ × Bool)))) →
      List ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) := fun p ↦ p.1.1.tail.zip p.2
  let initFn : (List (ℚ × Bool) × List (ℚ × Bool)) × List (List (Option (List (ℚ × Bool)))) →
      List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool)))) :=
    fun p ↦ let r0 := List.replicate p.1.2.length none; (r0, [r0])
  let stepFn : Unit →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) →
      ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) :=
    fun _ acc p ↦
      let newRow := stepWhiteRow p.1 p.2 acc.1
      (newRow, newRow :: acc.2)
  have hstep : ComputableInPolyTime
      (fun q : (Unit × (List (Option (List (ℚ × Bool))) ×
          List (List (Option (List (ℚ × Bool)))))) ×
          ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) ↦
        stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encUnit (encPair encRow encTable)) (encPair encJobRat encRow))
      (encPair encRow encTable) := by
    dsimp only [stepFn]
    have hnew : ComputableInPolyTime
        (fun q : (Unit × (List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool)))))) ×
            ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) ↦
          stepWhiteRow q.2.1 q.2.2 q.1.2.1)
        (encPair (encPair encUnit (encPair encRow encTable)) (encPair encJobRat encRow))
        encRow := by
      have harg : ComputableInPolyTime
          (fun q : (Unit × (List (Option (List (ℚ × Bool))) ×
              List (List (Option (List (ℚ × Bool)))))) ×
              ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) ↦
            (q.2.1, (q.2.2, q.1.2.1)))
          (encPair (encPair encUnit (encPair encRow encTable)) (encPair encJobRat encRow))
          (encPair encJobRat (encPair encRow encRow)) := by
        fun_prop
      exact stepWhiteRow_polyTime.comp harg
    exact hnew.prod (ComputableInPolyTime.cons encRow |>.comp (hnew.prod (by fun_prop)))
  let inv : ((List (ℚ × Bool) × List (ℚ × Bool)) × List (List (Option (List (ℚ × Bool))))) →
      List ((ℚ × Bool) × List (Option (List (ℚ × Bool)))) →
      (List (Option (List (ℚ × Bool))) × List (List (Option (List (ℚ × Bool))))) → Prop :=
    fun p consumed st ↦
      st.1.length ≤ p.1.2.length ∧
      st.2.length ≤ consumed.length + 1 ∧
      (∀ o ∈ st.1, (encOptCand o).length ≤
        1 + (encTable p.2).length + (encCandRat (consumed.map Prod.fst)).length) ∧
      (∀ r ∈ st.2, r.length ≤ p.1.2.length ∧
        ∀ o ∈ r, (encOptCand o).length ≤
          1 + (encTable p.2).length + (encCandRat (consumed.map Prod.fst)).length)
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encPair (encPair encCandRat encCandRat) encTable)
    (encA := encPair encJobRat encRow)
    (encB := encPair encRow encTable)
    (encL := encList (encPair encJobRat encRow))
    (encP := encUnit)
    (par := parFn) (list := listFn) (init := initFn) (step := stepFn)
    (by fun_prop)
    (by dsimp only [listFn]; fun_prop)
    (by dsimp only [initFn]; fun_prop)
    hstep
    inv
    (fun p ↦ by
      refine ⟨by simp [initFn], by simp [initFn], fun o ho ↦ ?_, fun r hr ↦ ?_⟩
      · simp only [initFn, List.mem_replicate] at ho
        obtain ⟨_, rfl⟩ := ho
        simp
      · simp only [initFn, List.mem_singleton] at hr
        subst hr
        refine ⟨by simp, fun o ho ↦ ?_⟩
        simp only [List.mem_replicate] at ho
        obtain ⟨_, rfl⟩ := ho
        simp)
    (fun p consumed st v hpref ⟨hlen1, _, ho1, hr2⟩ ↦ by
      have hv_mem : v ∈ p.1.1.tail.zip p.2 := hpref.mem (by simp)
      have hv2_mem : v.2 ∈ p.2 := (List.of_mem_zip hv_mem).2
      have hv2_le : (encRow v.2).length ≤ (encTable p.2).length :=
        length_encRow_mem_table hv2_mem
      have hnew_len : (stepWhiteRow v.1 v.2 st.1).length ≤ p.1.2.length := by
        simp [stepWhiteRow_def, hlen1]
      have hnew_o : ∀ o ∈ stepWhiteRow v.1 v.2 st.1, (encOptCand o).length ≤
          1 + (encTable p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
        intro o ho
        simp only [stepWhiteRow_def, List.mem_map] at ho
        rcases ho with ⟨⟨o1, o2⟩, ho12, rfl⟩
        have ho1_mem : o1 ∈ v.2 := (List.of_mem_zip ho12).1
        have ho2_mem : o2 ∈ st.1 := (List.of_mem_zip ho12).2
        have h1_le : (encOptCand o1).length ≤ (encTable p.2).length :=
          (length_encOptCand_mem_row ho1_mem).trans hv2_le
        have h2_le := ho1 o2 ho2_mem
        have hc1 : (encOptCand (o1.map fun s ↦ s ++ [v.1])).length ≤
            1 + (encTable p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
          cases o1 with
          | none => simp
          | some s =>
            simp only [encOption_some, List.length_cons] at h1_le
            simp only [Option.map_some, encOption_some, List.length_cons, encList_append,
              List.map_append, List.map_singleton, List.length_append]
            have hv1 : (encCandRat [v.1]).length ≤
                (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
              simp [encList_append]
            dsimp only [encCandRat, encJobRat, encOptCand] at h1_le hv1 ⊢
            omega
        have hc2 : (encOptCand (o2.map fun s ↦ s ++ [v.1])).length ≤
            1 + (encTable p.2).length + (encCandRat ((consumed ++ [v]).map Prod.fst)).length := by
          cases o2 with
          | none => simp
          | some s =>
            simp only [encOption_some, List.length_cons] at h2_le
            simp only [Option.map_some, encOption_some, List.length_cons, encList_append,
              List.map_append, List.map_singleton, List.length_append]
            dsimp only [encCandRat, encJobRat, encOptCand] at h2_le ⊢
            omega
        have hpick : pickCheaperOpt (o1.map fun s ↦ s ++ [v.1]) (o2.map fun s ↦ s ++ [v.1]) =
            (o1.map fun s ↦ s ++ [v.1]) ∨
            pickCheaperOpt (o1.map fun s ↦ s ++ [v.1]) (o2.map fun s ↦ s ++ [v.1]) =
            (o2.map fun s ↦ s ++ [v.1]) :=
          pickCheaperOpt_eq_left_or_right _ _
        rcases hpick with heq | heq <;> rw [heq]
        · exact hc1
        · exact hc2
      refine ⟨hnew_len, by simp [stepFn]; omega, hnew_o, fun r hr ↦ ?_⟩
      simp only [stepFn, List.mem_cons] at hr
      rcases hr with rfl | htail
      · exact ⟨hnew_len, hnew_o⟩
      · obtain ⟨hrlen, hro⟩ := hr2 r htail
        refine ⟨hrlen, fun o ho ↦ (hro o ho).trans ?_⟩
        simp [encList_append])
    (size := fun p ↦
      let M := 1 + (encTable p.2).length + (encCandRat p.1.1).length
      let R := (encCandRat p.1.2).length * (2 * M + 1)
      2 * R + 1 + ((encCandRat p.1.1).length + 1) * (2 * R + 1))
    (by
      let f1 : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) → ℕ :=
        fun p ↦ (encCandRat p.1.1).length
      let f2 : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) → ℕ :=
        fun p ↦ (encCandRat p.1.2).length
      let f3 : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) → ℕ :=
        fun p ↦ (encTable p.2).length
      have hf1 : PolyBounded (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) ↦
          (encPair (encPair encCandRat encCandRat) encTable p).length) f1 :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_left _ _ p.1).trans (length_le_encPair_left _ _ p))
      have hf2 : PolyBounded (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) ↦
          (encPair (encPair encCandRat encCandRat) encTable p).length) f2 :=
        PolyBounded.mono PolyBounded.self (fun p ↦
          (length_le_encPair_right _ _ p.1).trans (length_le_encPair_left _ _ p))
      have hf3 : PolyBounded (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
          List (List (Option (List (ℚ × Bool)))) ↦
          (encPair (encPair encCandRat encCandRat) encTable p).length) f3 :=
        PolyBounded.mono PolyBounded.self (fun p ↦ length_le_encPair_right _ _ p)
      let Mfn := (PolyBounded.const 1 |>.add hf3).add hf1
      let Rfn := hf2.mul ((PolyBounded.const 2 |>.mul Mfn).add (PolyBounded.const 1))
      exact ((PolyBounded.const 2 |>.mul Rfn).add (PolyBounded.const 1)).add
        ((hf1.add (PolyBounded.const 1)).mul
          ((PolyBounded.const 2 |>.mul Rfn).add (PolyBounded.const 1))))
    (fun p consumed st hpref ⟨hlen1, _, ho1, hr2⟩ ↦ by
      have hsub_zip : consumed.map Prod.fst <+ (listFn p).map Prod.fst :=
        hpref.sublist.map Prod.fst
      have hsub_tail : (listFn p).map Prod.fst <+ p.1.1.tail := map_fst_zip_sublist _ _
      have hcons_sub : consumed.map Prod.fst <+ p.1.1 :=
        hsub_zip.trans (hsub_tail.trans (List.tail_sublist p.1.1))
      have hcons_enc : (encCandRat (consumed.map Prod.fst)).length ≤ (encCandRat p.1.1).length :=
        length_encCand_sublist_le hcons_sub
      have hcons_len : consumed.length ≤ (encCandRat p.1.1).length := by
        have := hcons_sub.length_le
        simp only [List.length_map] at this
        exact this.trans (length_le_length_encList encJobRat p.1.1)
      have hB_le : p.1.2.length ≤ (encCandRat p.1.2).length :=
        length_le_length_encList encJobRat p.1.2
      have hrow1 : (encRow st.1).length ≤ (encCandRat p.1.2).length *
          (2 * (1 + (encTable p.2).length + (encCandRat p.1.1).length) + 1) := by
        have ho1' : ∀ o ∈ st.1, (encOptCand o).length ≤
            1 + (encTable p.2).length + (encCandRat p.1.1).length :=
          fun o ho ↦ (ho1 o ho).trans (by omega)
        refine (length_encList_le encOptCand st.1 ho1').trans ?_
        exact Nat.mul_le_mul_right _ (hlen1.trans hB_le)
      have htab2 : (encTable st.2).length ≤ ((encCandRat p.1.1).length + 1) *
          (2 * ((encCandRat p.1.2).length *
            (2 * (1 + (encTable p.2).length + (encCandRat p.1.1).length) + 1)) + 1) := by
        have hrow_r : ∀ r ∈ st.2, (encRow r).length ≤ (encCandRat p.1.2).length *
            (2 * (1 + (encTable p.2).length + (encCandRat p.1.1).length) + 1) := by
          intro r hr
          obtain ⟨hrlen, hro⟩ := hr2 r hr
          have hro' : ∀ o ∈ r, (encOptCand o).length ≤
              1 + (encTable p.2).length + (encCandRat p.1.1).length :=
            fun o ho ↦ (hro o ho).trans (by omega)
          refine (length_encList_le encOptCand r hro').trans ?_
          exact Nat.mul_le_mul_right _ (hrlen.trans hB_le)
        refine (length_encList_le encRow st.2 hrow_r).trans ?_
        exact Nat.mul_le_mul_right _ (by omega)
      rw [length_encPair]
      dsimp only
      omega)
  exact (listReverse encRow).comp hfold.1.snd'

@[fun_prop]
private lemma collectLayerExit_polyTime :
    ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
      (List (List (Option (List (ℚ × Bool)))) × List (List (Option (List (ℚ × Bool))))) ↦
      collectLayerExit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encCandRat encCandRat) (encPair encTable encTable)) encOptCand := by
  simp_rw [collectLayerExit_def]
  refine ite' (by fun_prop) (const none) ?_
  have hfromW : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
      (List (List (Option (List (ℚ × Bool)))) × List (List (Option (List (ℚ × Bool))))) ↦
      ((p.2.1.reverse.headD []).zipIdx).map fun q ↦
        if decide (q.2 + 1 < p.1.2.length) then
          q.1.map fun s ↦
            s ++ orientLastBlockRat (p.1.2.drop (q.2 + 1)) (p.1.1.reverse.headD (0, false))
        else none)
      (encPair (encPair encCandRat encCandRat) (encPair encTable encTable)) encRow := by
    refine mapWithInput (by fun_prop) ?_
    refine ite' (by fun_prop) ?_ (const none)
    refine optionMapWithInput (by fun_prop) ?_
    fun_prop
  have hfromB : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) ×
      (List (List (Option (List (ℚ × Bool)))) × List (List (Option (List (ℚ × Bool))))) ↦
      (p.2.2.zipIdx).map fun q ↦
        if decide (q.2 + 1 < p.1.1.length) then
          (q.1.reverse.headD none).map fun s ↦
            s ++ orientLastBlockRat (p.1.1.drop (q.2 + 1)) (p.1.2.reverse.headD (0, true))
        else none)
      (encPair (encPair encCandRat encCandRat) (encPair encTable encTable)) encRow := by
    refine mapWithInput (by fun_prop) ?_
    refine ite' (by fun_prop) ?_ (const none)
    refine optionMapWithInput (by fun_prop) ?_
    fun_prop
  exact foldl_pickCheaperOpt_polyTime.comp ((listAppend encOptCand).comp (hfromW.prod hfromB))

@[fun_prop]
lemma dpLayerStep_polyTime :
    ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
      dpLayerStep p.1 p.2)
      (encPair (encPair (encList (encPair encRat encBool)) (encList (encPair encRat encBool)))
        (encPair (encList (encList (encOption (encList (encPair encRat encBool)))))
          (encPair (encList (encList (encOption (encList (encPair encRat encBool)))))
            (encOption (encList (encPair encRat encBool))))))
      (encPair (encList (encList (encOption (encList (encPair encRat encBool)))))
        (encPair (encList (encList (encOption (encList (encPair encRat encBool)))))
          (encOption (encList (encPair encRat encBool))))) := by
  simp_rw [dpLayerStep_def]
  have hW : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
      stepWhiteTable p.1.1 p.1.2 p.2.2.1)
      (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
      encTable := by
    have harg : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
        (p.1, p.2.2.1))
        (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
        (encPair (encPair encCandRat encCandRat) encTable) := by
      fun_prop
    exact stepWhiteTable_polyTime.comp harg
  have hB : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
      stepBlackTable p.1.2 p.2.1)
      (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
      encTable := by
    have harg : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
        (p.1.2, p.2.1))
        (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
        (encPair encCandRat encTable) := by
      fun_prop
    exact stepBlackTable_polyTime.comp harg
  have hExit : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
      pickCheaperOpt p.2.2.2 (collectLayerExit p.1.1 p.1.2 p.2.1 p.2.2.1))
      (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
      encOptCand := by
    have harg : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
        (p.1, (p.2.1, p.2.2.1)))
        (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
        (encPair (encPair encCandRat encCandRat) (encPair encTable encTable)) := by
      fun_prop
    have hprev : ComputableInPolyTime (fun p : (List (ℚ × Bool) × List (ℚ × Bool)) × DPState ↦
        p.2.2.2)
        (encPair (encPair encCandRat encCandRat) (encPair encTable (encPair encTable encOptCand)))
        encOptCand := by
      fun_prop
    exact pickCheaperOpt_polyTime.comp (hprev.prod (collectLayerExit_polyTime.comp harg))
  exact hW.prod (hB.prod hExit)

end Papers.arxiv_2507_20611
