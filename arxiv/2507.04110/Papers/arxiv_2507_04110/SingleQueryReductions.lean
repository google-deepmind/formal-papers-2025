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


public import Papers.arxiv_2507_04110.Composition
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Single-Query Reductions for `#P^{#P}` and `GapP^{#P}`

This module proves Proposition 6.3 (`sp-sp`: `#P^{#P} = #P^{#P[1]}` and `GapP^{#P} = GapP^{#P[1]}`)
via base-`2^M` batching of `#P` oracle queries and deterministic canonical replay.

## Main results

* `Papers.arxiv_2507_04110.SharpPWithFuncOracle_SharpP_eq_queries_one`,
  `Papers.arxiv_2507_04110.GapPWithFuncOracle_SharpP_eq_queries_one`: Proposition 6.3 (`sp-sp`).
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Helper lemmas for `ofBits`, `encList`, and base-`2^M` uniqueness -/

private theorem ofBits_lt_two_pow (w : List Bool) : ofBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [ofBits, List.foldr_cons, ← ofBits, Nat.bit_val, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem ofBits_append_replicate_false (w : List Bool) (k : ℕ) :
    ofBits (w ++ List.replicate k false) = ofBits w := by
  induction w with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.nil_append, List.replicate_succ]
      rw [ofBits, List.foldr_cons, ← ofBits]
      simp only [List.nil_append] at ih
      rw [ih]; simp [ofBits]
  | cons b w ih =>
    rw [List.cons_append]
    change Nat.bit b (ofBits (w ++ List.replicate k false)) = Nat.bit b (ofBits w)
    rw [ih]

theorem ofBits_inj_of_length {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (heq : ofBits w₁ = ofBits w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change Nat.bit b₁ (ofBits t₁) = Nat.bit b₂ (ofBits t₂) at heq
      rw [Nat.bit_val, Nat.bit_val] at heq
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq <;>
          first | rfl | omega
      subst hb
      have ht : ofBits t₁ = ofBits t₂ := by
        cases b₁ <;> simp only [Bool.toNat_false, Bool.toNat_true] at heq <;> omega
      rw [ih hlen ht]

private theorem length_le_encList_bits (qs : List (List Bool)) :
    qs.length ≤ (encList encBits qs).length ∧
      ∀ q ∈ qs, q.length ≤ (encList encBits qs).length := by
  induction qs with
  | nil => simp
  | cons q rest ih =>
    have hlen : (encList encBits (q :: rest)).length =
        (2 * q.length + 1) + (encList encBits rest).length := by
      rw [encList_cons, List.length_append, length_frame, encBits_apply]
    refine ⟨by simp only [List.length_cons]; omega, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hrest
    · omega
    · exact (ih.2 u hrest).trans (by omega)

private theorem base_two_pow_sum_inj :
    ∀ {m M : ℕ} {a b : Fin m → ℕ},
      (∀ i, a i < 2 ^ M) → (∀ i, b i < 2 ^ M) →
      (∑ i : Fin m, a i * 2 ^ (i.val * M)) = ∑ i : Fin m, b i * 2 ^ (i.val * M) →
      a = b
  | 0, _, _, _, _, _, _ => Subsingleton.elim _ _
  | m + 1, M, a, b, ha, hb, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, zero_mul, pow_zero, mul_one, Fin.val_succ] at hsum
    have hpow (i : Fin m) : 2 ^ ((i.val + 1) * M) = 2 ^ M * 2 ^ (i.val * M) := by
      rw [add_mul, one_mul, pow_add, mul_comm]
    have hfactor (f : Fin (m + 1) → ℕ) :
        ∑ i : Fin m, f i.succ * 2 ^ ((i.val + 1) * M) =
          2 ^ M * ∑ i : Fin m, f i.succ * 2 ^ (i.val * M) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpow i]; ring
    rw [hfactor a, hfactor b] at hsum
    have hpos : 0 < 2 ^ M := Nat.pos_of_ne_zero (by positivity)
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % 2 ^ M) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
      exact hmod
    have htail_sum :
        (∑ i : Fin m, a i.succ * 2 ^ (i.val * M)) = ∑ i : Fin m, b i.succ * 2 ^ (i.val * M) := by
      have hdiv := congrArg (· / 2 ^ M) hsum
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt (ha 0), Nat.div_eq_of_lt (hb 0), zero_add, zero_add] at hdiv
      exact hdiv
    have htail : (fun i : Fin m => a i.succ) = fun i : Fin m => b i.succ :=
      base_two_pow_sum_inj (fun i => ha i.succ) (fun i => hb i.succ) htail_sum
    funext i
    refine Fin.cases h0 (fun j => congrFun htail j) i

private theorem list_sum_zipIdx_eq_fin_sum_aux (vs : List ℕ) (k M : ℕ) :
    ((vs.zipIdx k).map fun p => p.1 * 2 ^ (p.2 * M)).sum =
      ∑ i : Fin vs.length, vs[i.val] * 2 ^ ((k + i.val) * M) := by
  induction vs generalizing k with
  | nil => simp
  | cons v rest ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
      Fin.sum_univ_succ, Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    rw [ih (k + 1)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

private theorem list_sum_zipIdx_eq_fin_sum (vs : List ℕ) (M : ℕ) :
    (vs.zipIdx.map fun p => p.1 * 2 ^ (p.2 * M)).sum =
      ∑ i : Fin vs.length, vs[i.val] * 2 ^ (i.val * M) := by
  simpa only [zero_add] using list_sum_zipIdx_eq_fin_sum_aux vs 0 M

/-! ### Batch `#P` oracle for Proposition 6.3 (`sp-sp`) -/

/-- Batch `#P` oracle evaluating `f` on an encoded list `qs` of queries and packing the answers
in base `2 ^ (p.eval u.length + 1)`. -/
private def batchOracle (f : List Bool → ℕ) (p : Polynomial ℕ) (u : List Bool) : ℕ :=
  let qs := (Decoder.list Decoder.bits).decode u
  if encList encBits qs = u then
    ∑ i : Fin qs.length, f (qs[i.val]) * 2 ^ (i.val * (p.eval u.length + 1))
  else 0

private theorem batchOracle_encList (f : List Bool → ℕ) (p : Polynomial ℕ) (qs : List (List Bool)) :
    batchOracle f p (encList encBits qs) =
      ∑ i : Fin qs.length,
        f (qs[i.val]) * 2 ^ (i.val * (p.eval (encList encBits qs).length + 1)) := by
  have haux : ∀ qs' : List (List Bool), qs' = qs →
      (if encList encBits qs' = encList encBits qs then
        ∑ i : Fin qs'.length,
          f (qs'[i.val]) * 2 ^ (i.val * (p.eval (encList encBits qs).length + 1))
      else 0) =
      ∑ i : Fin qs.length,
        f (qs[i.val]) * 2 ^ (i.val * (p.eval (encList encBits qs).length + 1)) := by
    rintro _ rfl; simp only [↓reduceIte]
  exact haux _ ((Decoder.list Decoder.bits).decode_enc qs)

/-- `batchOracle f p` belongs to `#P` whenever `f` is counted by verifier `Vf` with witness
length `p`. -/
private theorem batchOracle_mem_SharpP {f : List Bool → ℕ} {p : Polynomial ℕ}
    {Vf : List Bool × List Bool → Bool}
    (hVf : ComputableInPolyTime Vf (encPair encBits encBits) encBool)
    (hcount : ∀ q, f q = acceptCount Vf q (p.eval q.length)) :
    batchOracle f p ∈ SharpP encBits := by
  let Dlist := Decoder.list Decoder.bits
  let Qlen : Polynomial ℕ := Polynomial.X + p + Polynomial.X * (p + 1)
  let V : List Bool × List Bool → Bool := fun uw =>
    let u := uw.1
    let w := uw.2
    let U := u.length
    let P := p.eval U
    let M := P + 1
    let qs := Dlist.decode u
    let wIdx := w.take U
    let i := wIdx.findIdx (fun b => b)
    let wF := (w.drop U).take P
    let wPow := w.drop (U + P)
    let q := qs.getD i []
    let dq := p.eval q.length
    decide (encList encBits qs = u) &&
      decide (wIdx.count true = 1) &&
      decide (i < qs.length) &&
      Vf (q, wF.take dq) &&
      !((wF.drop dq).any fun b => b) &&
      !((wPow.drop (i * M)).any fun b => b)
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    let E0 := encPair encBits encBits
    have hu := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hU := (ComputableInPolyTime.length encBool (encL := encBits)).comp hu
    have hP := (ComputableInPolyTime.unary_eval p).comp hU
    have hM := ComputableInPolyTime.unary_add.comp (hP.prod (.const 1))
    have hqs := Dlist.computableInPolyTime.comp hu
    have hre : ComputableInPolyTime
        (fun uw : List Bool × List Bool => encList encBits (Dlist.decode uw.1)) E0 encBits :=
      ComputableInPolyTime.encoding_comp hqs
    have hvalid := ComputableInPolyTime.decide_eq' hre hu
    have hwIdx := ComputableInPolyTime.bitsTakeWithInput hw hU
    have hcnt1 := ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.bitsCountWithInput hwIdx (.const true)) (.const 1)
    have hi : ComputableInPolyTime
        (fun uw : List Bool × List Bool => (uw.2.take uw.1.length).findIdx (fun b => b))
        E0 encUnary :=
      ComputableInPolyTime.findIdxWithInput (ComputableInPolyTime.bitsToList.comp hwIdx)
        (ComputableInPolyTime.snd E0 encBool)
    have hqslen := (ComputableInPolyTime.length encBits (encL := encList encBits)).comp hqs
    have hilt := ComputableInPolyTime.unary_lt' hi hqslen
    have hwF := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hw hU) hP
    have hUP := ComputableInPolyTime.unary_add.comp (hU.prod hP)
    have hwPow := ComputableInPolyTime.bitsDropWithInput hw hUP
    have hq := ComputableInPolyTime.listGetDWithInput hqs hi []
    have hdq := (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp hq)
    have hVf' := hVf.comp (hq.prod (ComputableInPolyTime.bitsTakeWithInput hwF hdq))
    have hFpad := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
        (ComputableInPolyTime.bitsDropWithInput hwF hdq)
        (ComputableInPolyTime.snd E0 encBool))
    have hiM := ComputableInPolyTime.unary_mul.comp (hi.prod hM)
    have hPpad := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
        (ComputableInPolyTime.bitsDropWithInput hwPow hiM)
        (ComputableInPolyTime.snd E0 encBool))
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hvalid hcnt1) hilt) hVf') hFpad) hPpad
  refine mem_SharpP.mpr ⟨Qlen, V, hV, fun u => ?_⟩
  set U := u.length
  set P := p.eval U
  set M := P + 1
  set qs := Dlist.decode u
  have hQ : Qlen.eval (encBits u).length = U + P + U * M := by
    simp only [Qlen, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, U, P, M]
  rw [hQ]
  unfold batchOracle
  change (if encList encBits qs = u then
      ∑ i : Fin qs.length, f qs[i.val] * 2 ^ (i.val * (p.eval u.length + 1))
    else 0) = _
  by_cases hvalid : encList encBits qs = u
  · simp only [hvalid, ↓reduceIte]
    have ⟨hqslen_le, hq_le⟩ := length_le_encList_bits qs
    rw [hvalid] at hqslen_le hq_le
    have hidx_uniq (i : Fin qs.length) :
        ∃! wIdx : BitString U,
          (List.ofFn wIdx).count true = 1 ∧ (List.ofFn wIdx).findIdx (fun b => b) = i.val := by
      let w0 : BitString U := fun j => decide (j.val = i.val)
      have hw0_eq : List.ofFn w0 =
          List.replicate i.val false ++ true :: List.replicate (U - 1 - i.val) false := by
        apply List.ext_getElem (by simp; omega)
        intro j hj _
        simp only [List.getElem_ofFn, w0]
        by_cases hj1 : j < i.val
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [Nat.ne_of_lt hj1]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate]
          by_cases hj2 : j = i.val
          · subst hj2; simp
          · have hjgt : i.val < j := by omega
            set k := j - i.val - 1
            have hsub : j - i.val = k + 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]
            simp [Nat.ne_of_gt hjgt]
      have hfind_rep : ∀ (k : ℕ) (rest : List Bool),
          (List.replicate k false ++ true :: rest).findIdx (fun b => b) = k := by
        intro k rest
        induction k with
        | zero => simp [List.findIdx_cons]
        | succ k ih => simp [List.replicate_succ, List.findIdx_cons, ih]
      refine ⟨w0, ⟨?_, ?_⟩, fun w ⟨hcnt, hfind⟩ => ?_⟩
      · rw [hw0_eq, List.count_append, List.count_cons_self, List.count_replicate,
          List.count_replicate]; simp
      · rw [hw0_eq, hfind_rep]
      · have hlt : (List.ofFn w).findIdx (fun b => b) < (List.ofFn w).length := by
          rw [List.length_ofFn]; omega
        have htrue_at : (List.ofFn w)[i.val]'(by simp; omega) = true := by
          have hfe : (List.ofFn w)[(List.ofFn w).findIdx (fun b => b)]'hlt = true :=
            List.findIdx_getElem (p := fun b => b) (xs := List.ofFn w)
          simpa [hfind] using hfe
        have hwi : w ⟨i.val, by omega⟩ = true := by simpa using htrue_at
        have hother : ∀ j : Fin U, j.val ≠ i.val → w j = false := by
          intro j hne
          by_contra hne_f
          have hwj : w j = true := Bool.eq_true_of_not_eq_false hne_f
          have hcard2 : 2 ≤ (Finset.univ.filter fun k : Fin U => w k = true).card := by
            have hsub : ({⟨i.val, by omega⟩, j} : Finset (Fin U)) ⊆
                Finset.univ.filter fun k : Fin U => w k = true := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [hwi, hwj]
            have hne_fin : (⟨i.val, by omega⟩ : Fin U) ≠ j := fun h =>
              hne (congrArg Fin.val h).symm
            calc 2 = ({⟨i.val, by omega⟩, j} : Finset (Fin U)).card :=
                  (Finset.card_pair hne_fin).symm
              _ ≤ _ := Finset.card_le_card hsub
          have hcnt_eq : (List.ofFn w).count true =
              (Finset.univ.filter fun k : Fin U => w k = true).card := by
            rw [List.count_eq_countP, List.countP_ofFn]
            congr 1
          omega
        funext j
        by_cases hj : j.val = i.val
        · have : j = ⟨i.val, by omega⟩ := Fin.ext hj
          rw [this, hwi]; simp [w0]
        · rw [hother j hj]; simp [w0, hj]
    have hfiber (i : Fin qs.length) :
        (Finset.univ.filter fun w : BitString (U + P + U * M) =>
          V (u, List.ofFn w) = true ∧ ((List.ofFn w).take U).findIdx (fun b => b) = i.val).card =
          f (qs[i.val]) * 2 ^ (i.val * M) := by
      have hq_mem : qs[i.val] ∈ qs := List.getElem_mem i.isLt
      have hqlen : qs[i.val].length ≤ U := hq_le _ hq_mem
      have hdq_le : p.eval qs[i.val].length ≤ P := poly_eval_mono p hqlen
      have hiM_le : i.val * M ≤ U * M := Nat.mul_le_mul_right M (by omega)
      have hsp1 := BitString.card_filter_take_drop (m := (U + P) + U * M) (a := U + P) (by omega)
        (fun wUP =>
          (wUP.take U).count true = 1 ∧ (wUP.take U).findIdx (fun b => b) = i.val ∧
          Vf (qs[i.val], (wUP.drop U).take (p.eval qs[i.val].length)) = true ∧
          (!(((wUP.drop U).drop (p.eval qs[i.val].length)).any fun b => b)) = true)
        (fun wPow => (!((wPow.drop (i.val * M)).any fun b => b)) = true)
      have hmatch : (Finset.univ.filter fun w : BitString (U + P + U * M) =>
          V (u, List.ofFn w) = true ∧ ((List.ofFn w).take U).findIdx (fun b => b) = i.val) =
          Finset.univ.filter fun w : BitString (U + P + U * M) =>
            (((List.ofFn w).take (U + P)).take U).count true = 1 ∧
            (((List.ofFn w).take (U + P)).take U).findIdx (fun b => b) = i.val ∧
            Vf (qs[i.val], (((List.ofFn w).take (U + P)).drop U).take (p.eval qs[i.val].length)) =
              true ∧
            (!(((((List.ofFn w).take (U + P)).drop U).drop
              (p.eval qs[i.val].length)).any fun b => b)) = true ∧
            (!((((List.ofFn w).drop (U + P)).drop (i.val * M)).any fun b => b)) = true := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdroptake : ((List.ofFn w).take (U + P)).drop U = ((List.ofFn w).drop U).take P := by
          rw [List.drop_take]; congr 1; omega
        have hV' : V (u, List.ofFn w) = true ↔
            ((List.ofFn w).take U).count true = 1 ∧
            ((List.ofFn w).take U).findIdx (fun b => b) < qs.length ∧
            Vf (qs.getD (((List.ofFn w).take U).findIdx (fun b => b)) [],
              (((List.ofFn w).drop U).take P).take
                (p.eval (qs.getD (((List.ofFn w).take U).findIdx (fun b => b)) []).length)) =
                true ∧
            (!(((((List.ofFn w).drop U).take P).drop
              (p.eval (qs.getD (((List.ofFn w).take U).findIdx (fun b => b)) []).length)).any
              fun b => b)) = true ∧
            (!((((List.ofFn w).drop (U + P)).drop
              (((List.ofFn w).take U).findIdx (fun b => b) * M)).any fun b => b)) = true := by
          simp only [V, Bool.and_eq_true, decide_eq_true_eq]
          change (((((encList encBits qs = u ∧ _) ∧ _) ∧ _) ∧ _) ∧ _) ↔ _
          simp only [hvalid, true_and, and_assoc]
          rfl
        rw [hV', hdroptake, List.take_take (i := U) (j := U + P),
          Nat.min_eq_left (Nat.le_add_right U P)]
        constructor
        · rintro ⟨⟨h1, _, h3, h4, h5⟩, hfi⟩
          have hget : qs.getD i.val [] = qs[i.val] := List.getD_eq_getElem _ _ i.isLt
          rw [hfi] at h3 h4 h5
          rw [hget] at h3 h4
          exact ⟨h1, hfi, h3, h4, h5⟩
        · rintro ⟨h1, hfi, h3, h4, h5⟩
          have hget : qs.getD i.val [] = qs[i.val] := List.getD_eq_getElem _ _ i.isLt
          rw [hfi, hget]
          exact ⟨⟨h1, i.isLt, h3, h4, h5⟩, rfl⟩
      rw [hmatch]
      have hsp1' : (Finset.univ.filter fun w : BitString (U + P + U * M) =>
            (((List.ofFn w).take (U + P)).take U).count true = 1 ∧
            (((List.ofFn w).take (U + P)).take U).findIdx (fun b => b) = i.val ∧
            Vf (qs[i.val], (((List.ofFn w).take (U + P)).drop U).take (p.eval qs[i.val].length)) =
              true ∧
            (!(((((List.ofFn w).take (U + P)).drop U).drop
              (p.eval qs[i.val].length)).any fun b => b)) = true ∧
            (!((((List.ofFn w).drop (U + P)).drop (i.val * M)).any fun b => b)) = true).card =
          (Finset.univ.filter fun wUP : BitString (U + P) =>
            ((List.ofFn wUP).take U).count true = 1 ∧
            ((List.ofFn wUP).take U).findIdx (fun b => b) = i.val ∧
            Vf (qs[i.val], ((List.ofFn wUP).drop U).take (p.eval qs[i.val].length)) = true ∧
            (!((((List.ofFn wUP).drop U).drop
              (p.eval qs[i.val].length)).any fun b => b)) = true).card *
          (Finset.univ.filter fun wPow : BitString (U + P + U * M - (U + P)) =>
            (!(((List.ofFn wPow).drop (i.val * M)).any fun b => b)) = true).card := by
        simpa only [and_assoc] using hsp1
      rw [hsp1']
      have hright : (Finset.univ.filter fun wPow : BitString (U + P + U * M - (U + P)) =>
          (!(((List.ofFn wPow).drop (i.val * M)).any fun b => b)) = true).card =
            2 ^ (i.val * M) := by
        have hsub : U + P + U * M - (U + P) = U * M := by omega
        rw [hsub]
        have hsp := BitString.card_filter_take_drop (m := U * M) (a := i.val * M) hiM_le
          (fun _ => True) (fun v => (!(v.any fun b => b)) = true)
        simp only [true_and, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin] at hsp
        rw [hsp, BitString.card_filter_not_any, mul_one]
      have hleft : (Finset.univ.filter fun wUP : BitString (U + P) =>
            ((List.ofFn wUP).take U).count true = 1 ∧
            ((List.ofFn wUP).take U).findIdx (fun b => b) = i.val ∧
            Vf (qs[i.val], ((List.ofFn wUP).drop U).take (p.eval qs[i.val].length)) = true ∧
            (!((((List.ofFn wUP).drop U).drop
              (p.eval qs[i.val].length)).any fun b => b)) = true).card =
          f (qs[i.val]) := by
        have hsp2 := BitString.card_filter_take_drop (m := U + P) (a := U) (by omega)
          (fun wIdx => wIdx.count true = 1 ∧ wIdx.findIdx (fun b => b) = i.val)
          (fun wF => Vf (qs[i.val], wF.take (p.eval qs[i.val].length)) = true ∧
            (!((wF.drop (p.eval qs[i.val].length)).any fun b => b)) = true)
        have hsp2' : (Finset.univ.filter fun wUP : BitString (U + P) =>
              ((List.ofFn wUP).take U).count true = 1 ∧
              ((List.ofFn wUP).take U).findIdx (fun b => b) = i.val ∧
              Vf (qs[i.val], ((List.ofFn wUP).drop U).take (p.eval qs[i.val].length)) = true ∧
              (!((((List.ofFn wUP).drop U).drop
                (p.eval qs[i.val].length)).any fun b => b)) = true).card =
            (Finset.univ.filter fun wIdx : BitString U =>
              (List.ofFn wIdx).count true = 1 ∧
                (List.ofFn wIdx).findIdx (fun b => b) = i.val).card *
            (Finset.univ.filter fun wF : BitString (U + P - U) =>
              Vf (qs[i.val], (List.ofFn wF).take (p.eval qs[i.val].length)) = true ∧
              (!(((List.ofFn wF).drop (p.eval qs[i.val].length)).any fun b => b)) = true).card := by
          simpa only [and_assoc] using hsp2
        rw [hsp2']
        have hidx1 : (Finset.univ.filter fun wIdx : BitString U =>
            (List.ofFn wIdx).count true = 1 ∧
              (List.ofFn wIdx).findIdx (fun b => b) = i.val).card = 1 := by
          obtain ⟨w0, hw0, huniq⟩ := hidx_uniq i
          have hset : (Finset.univ.filter fun wIdx : BitString U =>
              (List.ofFn wIdx).count true = 1 ∧
                (List.ofFn wIdx).findIdx (fun b => b) = i.val) = {w0} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => huniq w h, fun h => h ▸ hw0⟩
          rw [hset, Finset.card_singleton]
        have hf_card : (Finset.univ.filter fun wF : BitString (U + P - U) =>
            Vf (qs[i.val], (List.ofFn wF).take (p.eval qs[i.val].length)) = true ∧
            (!(((List.ofFn wF).drop (p.eval qs[i.val].length)).any fun b => b)) = true).card =
            f (qs[i.val]) := by
          have hsub : U + P - U = P := by omega
          rw [hsub]
          have hsp3 := BitString.card_filter_take_drop
            (m := P) (a := p.eval qs[i.val].length) hdq_le
            (fun v => Vf (qs[i.val], v) = true)
            (fun r => (!(r.any fun b => b)) = true)
          rw [hsp3, BitString.card_filter_not_any, mul_one, hcount qs[i.val]]
          rfl
        rw [hidx1, hf_card, one_mul]
      rw [hleft, hright]
    unfold acceptCount
    have hpart : (Finset.univ.filter fun w : BitString (U + P + U * M) =>
          V (u, List.ofFn w) = true) =
        (Finset.univ : Finset (Fin qs.length)).biUnion fun i =>
          Finset.univ.filter fun w : BitString (U + P + U * M) =>
            V (u, List.ofFn w) = true ∧ ((List.ofFn w).take U).findIdx (fun b => b) = i.val := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hVw
        have hlt : ((List.ofFn w).take U).findIdx (fun b => b) < qs.length := by
          simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hVw
          exact hVw.1.1.1.2
        exact ⟨⟨((List.ofFn w).take U).findIdx (fun b => b), hlt⟩, hVw, rfl⟩
      · rintro ⟨_, hVw, _⟩; exact hVw
    rw [hpart, Finset.card_biUnion]
    · exact (Finset.sum_congr rfl fun i _ => hfiber i).symm
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (Fin.ext (h1.2.symm.trans h2.2))
  · simp only [hvalid, ↓reduceIte]
    unfold acceptCount
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp only [V, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hvalid h

/-! ### Proposition 6.3 (`sp-sp`): `#P^{#P} = #P^{#P[1]}` and `GapP^{#P} = GapP^{#P[1]}` -/

private def isPref (y z : List Bool) : Bool :=
  decide (y.length ≤ z.length) && decide (z.take y.length = y)

private theorem isPref_eq_true_iff (y z : List Bool) : isPref y z = true ↔ y <+: z := by
  simp only [isPref, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, htake⟩
    exact ⟨z.drop y.length, by conv_rhs => rw [← List.take_append_drop y.length z]; rw [htake]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨by simp, List.take_left⟩

private structure BatchReplayCtx where
  k : ℕ
  m : ℕ
  machine : MultiTapePTM k Bool (Fin m) Unit
  pV : Polynomial ℕ
  clock : Polynomial ℕ
  pf : Polynomial ℕ

private noncomputable def BatchReplayCtx.Tpoly (ctx : BatchReplayCtx) : Polynomial ℕ :=
  ctx.clock.comp (Polynomial.C 2 * Polynomial.X + ctx.pV + Polynomial.C 2)

private noncomputable def BatchReplayCtx.Mpoly (ctx : BatchReplayCtx) : Polynomial ℕ :=
  ctx.pf.comp ctx.Tpoly + 1

private noncomputable def BatchReplayCtx.Wlen (ctx : BatchReplayCtx) : Polynomial ℕ :=
  ctx.pV + ctx.Tpoly + ctx.Tpoly * ctx.Mpoly

private def BatchReplayCtx.getW (ctx : BatchReplayCtx) (xr : List Bool × List Bool) : List Bool :=
  xr.2.take (ctx.pV.eval xr.1.length)

private def BatchReplayCtx.getClock (ctx : BatchReplayCtx) (xr : List Bool × List Bool) : ℕ :=
  ctx.clock.eval (encPair encBits encBits (xr.1, ctx.getW xr)).length

private noncomputable def BatchReplayCtx.getAns (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) : List Bool :=
  (xr.2.drop (ctx.pV.eval xr.1.length)).take (ctx.Tpoly.eval xr.1.length)

private noncomputable def BatchReplayCtx.getBlock (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) (i : ℕ) : List Bool :=
  let M := ctx.Mpoly.eval xr.1.length
  ((xr.2.drop (ctx.pV.eval xr.1.length + ctx.Tpoly.eval xr.1.length)).drop (i * M)).take M

private noncomputable def BatchReplayCtx.stepIsValid (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) (i : ℕ) : Bool :=
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let cfg := ctx.machine.replayPrefix (encPair encBits encBits (xr.1, ctx.getW xr))
    ((ctx.getAns xr).take (ctx.getClock xr)) i
  let u := ctx.machine.pendingRequest cfg
  decide (i < ctx.getClock xr) && (ctx.machine.pendingQuery cfg).isSome &&
    decide (encPair encBits encBits (Epair.decode u) = u)

private noncomputable def BatchReplayCtx.stepReq (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) (i : ℕ) : List Bool :=
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let cfg := ctx.machine.replayPrefix (encPair encBits encBits (xr.1, ctx.getW xr))
    ((ctx.getAns xr).take (ctx.getClock xr)) i
  (Epair.decode (ctx.machine.pendingRequest cfg)).1

private noncomputable def BatchReplayCtx.stepY (ctx : BatchReplayCtx) (xr : List Bool × List Bool)
    (i : ℕ) : List Bool :=
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let cfg := ctx.machine.replayPrefix (encPair encBits encBits (xr.1, ctx.getW xr))
    ((ctx.getAns xr).take (ctx.getClock xr)) i
  (Epair.decode (ctx.machine.pendingRequest cfg)).2

private noncomputable def BatchReplayCtx.validSteps (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) : List ℕ :=
  (List.range (ctx.Tpoly.eval xr.1.length)).filter (ctx.stepIsValid xr)

private noncomputable def BatchReplayCtx.queryList (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) : List (List Bool) :=
  (ctx.validSteps xr).map (ctx.stepReq xr)

private noncomputable def BatchReplayCtx.q1 (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) : List Bool :=
  encList encBits (ctx.queryList xr)

private noncomputable def BatchReplayCtx.stepLocalOk (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) (i : ℕ) : Bool :=
  let b := ctx.getBlock xr i
  if ctx.stepIsValid xr i then
    let q := ctx.stepReq xr i
    let y := ctx.stepY xr i
    let dq := ctx.pf.eval q.length + 1
    !((b.drop dq).any fun c => c) &&
      decide ((ctx.getAns xr).getD i false = isPref y (ofBits b).bits)
  else
    !((ctx.getAns xr).getD i false) && !(b.any fun c => c)

private noncomputable def BatchReplayCtx.expectedSum (ctx : BatchReplayCtx)
    (xr : List Bool × List Bool) : ℕ :=
  let u := ctx.q1 xr
  let Mu := ctx.pf.eval u.length + 1
  let vs := (ctx.validSteps xr).map fun i => ofBits (ctx.getBlock xr i)
  (vs.zipIdx.map fun p => p.1 * 2 ^ (p.2 * Mu)).sum

private noncomputable def BatchReplayCtx.q2 (ctx : BatchReplayCtx)
    (xrg : (List Bool × List Bool) × ℕ) : Bool :=
  let xr := xrg.1
  let gval := xrg.2
  (List.range (ctx.Tpoly.eval xr.1.length)).all (ctx.stepLocalOk xr) &&
    decide (ctx.machine.replayOutput (encPair encBits encBits (xr.1, ctx.getW xr))
      ((ctx.getAns xr).take (ctx.getClock xr)) = [true]) &&
    decide (gval = ctx.expectedSum xr)

private theorem BatchReplayCtx.clock_le (ctx : BatchReplayCtx) (x : List Bool)
    (w : BitString (ctx.pV.eval x.length)) :
    ctx.clock.eval (encPair encBits encBits (x, List.ofFn w)).length ≤ ctx.Tpoly.eval x.length := by
  have hpair : (encPair encBits encBits (x, List.ofFn w)).length ≤
      (Polynomial.C 2 * Polynomial.X + ctx.pV + Polynomial.C 2).eval x.length := by
    simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  simpa [BatchReplayCtx.Tpoly, Polynomial.eval_comp] using poly_eval_mono ctx.clock hpair

private theorem BatchReplayCtx.polyTime (ctx : BatchReplayCtx) :
    ComputableInPolyTime ctx.q1 (encPair encBits encBits) encBits ∧
      ComputableInPolyTime ctx.q2 (encPair (encPair encBits encBits) encNat) encBool := by
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let E0 := encPair encBits encBits
  let E1 := encPair E0 encUnary
  have hx := ComputableInPolyTime.fst encBits encBits
  have hraw := ComputableInPolyTime.snd encBits encBits
  have hxlen := (ComputableInPolyTime.length encBool (encL := encBits)).comp hx
  have hpV := (ComputableInPolyTime.unary_eval ctx.pV).comp hxlen
  have hT := (ComputableInPolyTime.unary_eval ctx.Tpoly).comp hxlen
  have hM := (ComputableInPolyTime.unary_eval ctx.Mpoly).comp hxlen
  have hw : ComputableInPolyTime ctx.getW E0 encBits :=
    ComputableInPolyTime.bitsTakeWithInput hraw hpV
  have hxw : ComputableInPolyTime
      (fun xr : List Bool × List Bool => encPair encBits encBits (xr.1, ctx.getW xr)) E0 encBits :=
    ComputableInPolyTime.encoding_comp (hx.prod hw)
  have hclk : ComputableInPolyTime ctx.getClock E0 encUnary :=
    (ComputableInPolyTime.unary_eval ctx.clock).comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp hxw)
  have hans : ComputableInPolyTime ctx.getAns E0 encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hraw hpV) hT
  have hansT : ComputableInPolyTime
      (fun xr : List Bool × List Bool => (ctx.getAns xr).take (ctx.getClock xr)) E0 encBits :=
    ComputableInPolyTime.bitsTakeWithInput hans hclk
  have hxr1 := ComputableInPolyTime.fst E0 encUnary
  have hi1 := ComputableInPolyTime.snd E0 encUnary
  have hrepArg : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ =>
        ((encPair encBits encBits (p.1.1, ctx.getW p.1),
          (ctx.getAns p.1).take (ctx.getClock p.1)), p.2))
      E1 (encPair (encPair encBits encBits) encUnary) :=
    ((hxw.comp hxr1).prod (hansT.comp hxr1)).prod hi1
  have hisQ := ctx.machine.replayPrefix_isQuery_pt.comp hrepArg
  have hreq := ctx.machine.replayPrefix_pendingRequest_pt.comp hrepArg
  have hdec := Epair.computableInPolyTime.comp hreq
  have hrePair : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ =>
        encPair encBits encBits
          (Epair.decode (ctx.machine.pendingRequest
            (ctx.machine.replayPrefix (encPair encBits encBits (p.1.1, ctx.getW p.1))
              ((ctx.getAns p.1).take (ctx.getClock p.1)) p.2)))) E1 encBits :=
    ComputableInPolyTime.encoding_comp hdec
  have hiltClk := ComputableInPolyTime.unary_lt' hi1 (hclk.comp hxr1)
  have hstepValid : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => ctx.stepIsValid p.1 p.2) E1 encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' hiltClk hisQ)
      (ComputableInPolyTime.decide_eq' hrePair hreq)
  have hstepReq : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => ctx.stepReq p.1 p.2) E1 encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hstepY : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => ctx.stepY p.1 p.2) E1 encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hdec
  have hrange : ComputableInPolyTime
      (fun xr : List Bool × List Bool => List.range (ctx.Tpoly.eval xr.1.length))
      E0 (encList encUnary) :=
    ComputableInPolyTime.unary_range' hT
  have hvalidSteps : ComputableInPolyTime ctx.validSteps E0 (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange hstepValid
  have hqueryList : ComputableInPolyTime ctx.queryList E0 (encList encBits) :=
    ComputableInPolyTime.mapWith hstepReq ComputableInPolyTime.id' hvalidSteps
  have hq1 : ComputableInPolyTime ctx.q1 E0 encBits :=
    ComputableInPolyTime.encoding_comp hqueryList
  have hblock : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => ctx.getBlock p.1 p.2) E1 encBits := by
    have hoff := ComputableInPolyTime.unary_add.comp ((hpV.comp hxr1).prod (hT.comp hxr1))
    have hrest := ComputableInPolyTime.bitsDropWithInput (hraw.comp hxr1) hoff
    have hM1 := hM.comp hxr1
    have hiM := ComputableInPolyTime.unary_mul.comp (hi1.prod hM1)
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hrest hiM) hM1
  have hstepOk : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => ctx.stepLocalOk p.1 p.2) E1 encBool := by
    have hdq := ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.unary_eval ctx.pf).comp
        ((ComputableInPolyTime.length encBool (encL := encBits)).comp hstepReq)).prod
        (.const 1))
    have hpad0 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ c => c)
        (ComputableInPolyTime.bitsDropWithInput hblock hdq)
        (ComputableInPolyTime.snd E1 encBool))
    have hball0 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ c => c) hblock
        (ComputableInPolyTime.snd E1 encBool))
    have hans_i := ComputableInPolyTime.bitsGetDWithInput (hans.comp hxr1) hi1 false
    have hv_bits : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × ℕ => (ofBits (ctx.getBlock p.1 p.2)).bits) E1 encBits :=
      ComputableInPolyTime.natBits.comp (Decoder.nat.computableInPolyTime.comp hblock)
    have hyl := (ComputableInPolyTime.length encBool (encL := encBits)).comp hstepY
    have hzl := (ComputableInPolyTime.length encBool (encL := encBits)).comp hv_bits
    have hpref := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' hyl hzl)
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.bitsTakeWithInput hv_bits hyl) hstepY)
    have hbranchT := ComputableInPolyTime.bool_and' hpad0
      (ComputableInPolyTime.decide_eq' hans_i hpref)
    have hbranchF := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp hans_i) hball0
    exact hstepValid.ite' hbranchT hbranchF
  have hallOk : ComputableInPolyTime
      (fun xr : List Bool × List Bool =>
        (List.range (ctx.Tpoly.eval xr.1.length)).all (ctx.stepLocalOk xr)) E0 encBool :=
    ComputableInPolyTime.allWithInput hrange hstepOk
  have hrepOut : ComputableInPolyTime
      (fun xr : List Bool × List Bool =>
        decide (ctx.machine.replayOutput (encPair encBits encBits (xr.1, ctx.getW xr))
          ((ctx.getAns xr).take (ctx.getClock xr)) = [true])) E0 encBool :=
    ComputableInPolyTime.decide_eq'
      (ctx.machine.computableInPolyTime_replayOutput.comp (hxw.prod hansT)) (.const [true])
  have hexpSum : ComputableInPolyTime ctx.expectedSum E0 encNat := by
    have hMu := ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.unary_eval ctx.pf).comp
        ((ComputableInPolyTime.length encBool (encL := encBits)).comp hq1)).prod (.const 1))
    have hvs : ComputableInPolyTime
        (fun xr : List Bool × List Bool =>
          (ctx.validSteps xr).map fun i => ofBits (ctx.getBlock xr i)) E0 (encList encNat) :=
      ComputableInPolyTime.mapWith (Decoder.nat.computableInPolyTime.comp hblock)
        ComputableInPolyTime.id' hvalidSteps
    have hzip := (ComputableInPolyTime.zipIdx encNat).comp hvs
    have hterm : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) => q.2.1 * 2 ^ (q.2.2 * q.1))
        (encPair encUnary (encPair encNat encUnary)) encNat := by
      have hM' := ComputableInPolyTime.fst encUnary (encPair encNat encUnary)
      have hp2 := ComputableInPolyTime.snd encUnary (encPair encNat encUnary)
      have hv' := (ComputableInPolyTime.fst encNat encUnary).comp hp2
      have hj' := (ComputableInPolyTime.snd encNat encUnary).comp hp2
      exact ComputableInPolyTime.binary_mul' hv'
        (ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.unary_mul.comp (hj'.prod hM')))
    exact ComputableInPolyTime.binary_sum.comp
      (ComputableInPolyTime.mapWith hterm hMu hzip)
  have hxr2 := ComputableInPolyTime.fst E0 encNat
  have hg2 := ComputableInPolyTime.snd E0 encNat
  have hq2 : ComputableInPolyTime ctx.q2 (encPair E0 encNat) encBool :=
    ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (hallOk.comp hxr2) (hrepOut.comp hxr2))
      (ComputableInPolyTime.decide_eq' hg2 (hexpSum.comp hxr2))
  exact ⟨hq1, hq2⟩

private theorem BatchReplayCtx.sound (ctx : BatchReplayCtx)
    {f : List Bool → ℕ} {V : List Bool × List Bool → Bool}
    (hf_le : ∀ q, f q ≤ 2 ^ ctx.pf.eval q.length)
    (hreplay : ∀ a,
      ctx.machine.replayOutput (encPair encBits encBits a)
        (ctx.machine.oracleReplies
          (fun u => @decide (u ∈ pregraph encNat f) (Classical.propDecidable _))
          (ctx.clock.eval (encPair encBits encBits a).length) (encPair encBits encBits a)) =
        encBool (V a))
    (x : List Bool)
    (raw : BitString (ctx.pV.eval x.length + ctx.Tpoly.eval x.length +
      ctx.Tpoly.eval x.length * ctx.Mpoly.eval x.length))
    (hacc : ctx.q2 ((x, List.ofFn raw), batchOracle f ctx.pf (ctx.q1 (x, List.ofFn raw))) = true) :
    let P := ctx.pV.eval x.length
    let T := ctx.Tpoly.eval x.length
    let M := ctx.Mpoly.eval x.length
    let xr := (x, List.ofFn raw)
    let w : BitString P := fun i => raw ⟨i.val, by omega⟩
    let t := ctx.clock.eval (encPair encBits encBits (x, List.ofFn w)).length
    let ans0 := ctx.machine.oracleReplies
      (fun u => @decide (u ∈ pregraph encNat f) (Classical.propDecidable _)) t
      (encPair encBits encBits (x, List.ofFn w))
    V (x, List.ofFn w) = true ∧
    ctx.getAns xr = ans0 ++ List.replicate (T - t) false ∧
    ∀ i < T, ctx.getBlock xr i =
      if ctx.stepIsValid xr i then
        let q := ctx.stepReq xr i
        Cslib.BitString.lowBits (ctx.pf.eval q.length + 1) (f q) ++
          List.replicate (M - (ctx.pf.eval q.length + 1)) false
      else List.replicate M false := by
  classical
  intro P T M xr w t ans0
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let g : List Bool → Bool := fun u => decide (u ∈ pregraph encNat f)
  have hw_eq : ctx.getW xr = List.ofFn w := by
    apply List.ext_getElem (by simp [BatchReplayCtx.getW, xr, P]; omega)
    intro i hi _; simp [BatchReplayCtx.getW, xr, w]
  have ht_eq : ctx.getClock xr = t := by simp only [BatchReplayCtx.getClock, xr, hw_eq, t]
  have ht_le : t ≤ T := ctx.clock_le x w
  have hans_len : (ctx.getAns xr).length = T := by
    simp only [BatchReplayCtx.getAns, xr, List.length_take, List.length_drop, List.length_ofFn]
    change min T (P + T + T * M - P) = T
    omega
  have hblock_len (i : ℕ) (hi : i < T) : (ctx.getBlock xr i).length = M := by
    simp only [BatchReplayCtx.getBlock, xr, List.length_take, List.length_drop, List.length_ofFn]
    change min M (P + T + T * M - (P + T) - i * M) = M
    have : (i + 1) * M ≤ T * M := Nat.mul_le_mul_right M (by omega)
    rw [add_mul, one_mul] at this
    omega
  change ctx.q2 (xr, batchOracle f ctx.pf (ctx.q1 xr)) = true at hacc
  simp only [BatchReplayCtx.q2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hacc
  rcases hacc with ⟨⟨hallOk, hrepTrue⟩, hGeq⟩
  let vs := (ctx.validSteps xr).map fun i => ofBits (ctx.getBlock xr i)
  let qs := ctx.queryList xr
  set Mu := ctx.pf.eval (ctx.q1 xr).length + 1
  have hG_unfold : batchOracle f ctx.pf (ctx.q1 xr) =
      ∑ j : Fin qs.length, f (qs[j.val]) * 2 ^ (j.val * Mu) :=
    batchOracle_encList f ctx.pf qs
  have hexp_unfold : ctx.expectedSum xr = ∑ j : Fin vs.length, vs[j.val] * 2 ^ (j.val * Mu) := by
    simpa [BatchReplayCtx.expectedSum, vs, Mu] using list_sum_zipIdx_eq_fin_sum vs Mu
  have hlen_vq : vs.length = qs.length := by
    simp only [vs, qs, BatchReplayCtx.queryList, List.length_map]
  have hvalid_vals :
      ∀ i ∈ ctx.validSteps xr, ofBits (ctx.getBlock xr i) = f (ctx.stepReq xr i) := by
    have ha_lt : ∀ j : Fin qs.length, f (qs[j.val]) < 2 ^ Mu := by
      intro j
      have hq_mem : qs[j.val] ∈ qs := List.getElem_mem j.isLt
      have hqlen : qs[j.val].length ≤ (ctx.q1 xr).length :=
        (length_le_encList_bits qs).2 _ hq_mem
      have hple : ctx.pf.eval qs[j.val].length ≤ ctx.pf.eval (ctx.q1 xr).length :=
        poly_eval_mono ctx.pf hqlen
      exact (hf_le _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hb_lt : ∀ j : Fin qs.length, vs[j.val]'(by omega) < 2 ^ Mu := by
      intro j
      have hi_lt : j.val < (ctx.validSteps xr).length := by
        simpa only [qs, BatchReplayCtx.queryList, List.length_map] using j.isLt
      set idx := (ctx.validSteps xr)[j.val]'hi_lt
      have hidx_mem : idx ∈ ctx.validSteps xr := List.getElem_mem hi_lt
      have hidx_range : idx < T := List.mem_range.mp (List.mem_filter.mp hidx_mem).1
      have hidx_val : ctx.stepIsValid xr idx = true := (List.mem_filter.mp hidx_mem).2
      have hok := hallOk idx hidx_range
      simp only [BatchReplayCtx.stepLocalOk, hidx_val, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_false] at hok
      have hq_eq : ctx.stepReq xr idx = qs[j.val] := by
        simp only [qs, BatchReplayCtx.queryList, List.getElem_map, idx]
      have hqlen : (ctx.stepReq xr idx).length ≤ (ctx.q1 xr).length := by
        rw [hq_eq]; exact (length_le_encList_bits qs).2 _ (List.getElem_mem j.isLt)
      have hdq_le : ctx.pf.eval (ctx.stepReq xr idx).length + 1 ≤ Mu := by
        have := poly_eval_mono ctx.pf hqlen; omega
      have hdrop_eq : (ctx.getBlock xr idx).drop (ctx.pf.eval (ctx.stepReq xr idx).length + 1) =
          List.replicate
            ((ctx.getBlock xr idx).length - (ctx.pf.eval (ctx.stepReq xr idx).length + 1))
            false := by
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_replicate]
        exact Bool.eq_false_iff.mpr (hok.1 _ (List.getElem_mem hk))
      have hof_eq : ofBits (ctx.getBlock xr idx) =
          ofBits ((ctx.getBlock xr idx).take (ctx.pf.eval (ctx.stepReq xr idx).length + 1)) := by
        conv_lhs =>
          rw [← List.take_append_drop
            (ctx.pf.eval (ctx.stepReq xr idx).length + 1) (ctx.getBlock xr idx)]
        rw [hdrop_eq, ofBits_append_replicate_false]
      have hv_eq : vs[j.val]'(by omega) = ofBits (ctx.getBlock xr idx) := by
        simp only [vs, List.getElem_map, idx]
      rw [hv_eq, hof_eq]
      exact (ofBits_lt_two_pow _).trans_le
        (Nat.pow_le_pow_right (by norm_num) (le_trans (List.length_take_le _ _) hdq_le))
    have hsum_eq :
        (∑ j : Fin qs.length, f (qs[j.val]) * 2 ^ (j.val * Mu)) =
          ∑ j : Fin qs.length, vs[j.val]'(by omega) * 2 ^ (j.val * Mu) := by
      rw [← hG_unfold, hGeq, hexp_unfold]
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have heq_fn := base_two_pow_sum_inj ha_lt hb_lt hsum_eq
    intro i hi_mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi_mem
    have hj_q : j < qs.length := by
      simpa only [qs, BatchReplayCtx.queryList, List.length_map] using hj
    have := congrFun heq_fn ⟨j, hj_q⟩
    simp only [qs, BatchReplayCtx.queryList, vs, List.getElem_map] at this
    exact this.symm
  have hans_take : (ctx.getAns xr).take t = ans0 := by
    have hlen_t : ((ctx.getAns xr).take t).length = t := by
      rw [List.length_take, hans_len, Nat.min_eq_left ht_le]
    rw [show ans0 = ctx.machine.oracleReplies g ((ctx.getAns xr).take t).length
      (encPair encBits encBits (x, List.ofFn w)) by rw [hlen_t]]
    rw [ctx.machine.eq_oracleReplies_iff]
    intro i hi
    rw [hlen_t] at hi
    have hiT : i < T := hi.trans_le ht_le
    have hok := hallOk i hiT
    have hgetD : ((ctx.getAns xr).take t).getD i false = (ctx.getAns xr).getD i false := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getElem_take]
    rw [hgetD]
    set cfg := ctx.machine.replayPrefix (encPair encBits encBits (x, List.ofFn w))
      ((ctx.getAns xr).take t) i
    by_cases hQ : (ctx.machine.pendingQuery cfg).isSome = true
    · simp only [hQ, ↓reduceIte]
      set u := ctx.machine.pendingRequest cfg
      by_cases hpair : encPair encBits encBits (Epair.decode u) = u
      · have hsv : ctx.stepIsValid xr i = true := by
          dsimp only [BatchReplayCtx.stepIsValid]
          rw [hw_eq, ht_eq]
          change decide (i < t) && (ctx.machine.pendingQuery cfg).isSome &&
            decide (encPair encBits encBits (Epair.decode u) = u) = true
          simp only [hi, decide_true, Bool.true_and, hQ, hpair]
        have hi_mem : i ∈ ctx.validSteps xr :=
          List.mem_filter.mpr ⟨List.mem_range.mpr hiT, hsv⟩
        have hval_i := hvalid_vals i hi_mem
        simp only [BatchReplayCtx.stepLocalOk, hsv, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hok
        rw [hok.2, hval_i, Bool.eq_iff_iff, isPref_eq_true_iff]
        simp only [g, decide_eq_true_eq, BatchReplayCtx.stepReq, BatchReplayCtx.stepY,
          hw_eq, ht_eq]
        change (Epair.decode u).2 <+: (f (Epair.decode u).1).bits ↔ u ∈ pregraph encNat f
        rw [← encNat_apply, ← hpair, Epair.decode_enc, mem_pregraph_pair]
      · have hsv : ctx.stepIsValid xr i = false := by
          dsimp only [BatchReplayCtx.stepIsValid]
          rw [hw_eq, ht_eq]
          change (decide (i < t) && (ctx.machine.pendingQuery cfg).isSome &&
            decide (encPair encBits encBits (Epair.decode u) = u)) = false
          simp only [hi, decide_true, Bool.true_and, hQ, decide_eq_false_iff_not]
          exact hpair
        simp only [BatchReplayCtx.stepLocalOk, hsv, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.not_eq_true'] at hok
        rw [hok.1]
        symm
        simp only [g, decide_eq_false_iff_not]
        rintro ⟨x', y', heq, _⟩
        exact hpair (by rw [heq, Epair.decode_enc])
    · have hQ' : (ctx.machine.pendingQuery cfg).isSome = false := Bool.eq_false_iff.mpr hQ
      simp only [hQ', Bool.false_eq_true, ↓reduceIte]
      have hsv : ctx.stepIsValid xr i = false := by
        dsimp only [BatchReplayCtx.stepIsValid]
        rw [hw_eq, ht_eq]
        change (decide (i < t) && (ctx.machine.pendingQuery cfg).isSome && _) = false
        simp only [hQ', Bool.and_false, Bool.false_and]
      simp only [BatchReplayCtx.stepLocalOk, hsv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at hok
      exact hok.1
  have hVw : V (x, List.ofFn w) = true := by
    rw [hw_eq, ht_eq, hans_take] at hrepTrue
    have hrep_w := hreplay (x, List.ofFn w)
    change ctx.machine.replayOutput (encPair encBits encBits (x, List.ofFn w)) ans0 =
      [V (x, List.ofFn w)] at hrep_w
    rw [hrep_w] at hrepTrue
    exact (List.cons.inj hrepTrue).1
  have hans_full : ctx.getAns xr = ans0 ++ List.replicate (T - t) false := by
    rw [← List.take_append_drop t (ctx.getAns xr), hans_take]
    congr 1
    apply List.ext_getElem (by simp [hans_len])
    intro j hj _
    rw [List.getElem_drop, List.getElem_replicate]
    have htj : t + j < T := by simp [hans_len] at hj; omega
    have hsv : ctx.stepIsValid xr (t + j) = false := by
      simp only [BatchReplayCtx.stepIsValid, ht_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; left; omega
    have hok := hallOk (t + j) htj
    simp only [BatchReplayCtx.stepLocalOk, hsv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hok
    rw [List.getD_eq_getElem _ _ (by omega)] at hok
    exact hok.1
  have hblocks : ∀ i < T, ctx.getBlock xr i =
      if ctx.stepIsValid xr i then
        let q := ctx.stepReq xr i
        Cslib.BitString.lowBits (ctx.pf.eval q.length + 1) (f q) ++
          List.replicate (M - (ctx.pf.eval q.length + 1)) false
      else List.replicate M false := by
    intro i hiT
    have hok := hallOk i hiT
    by_cases hsv : ctx.stepIsValid xr i = true
    · simp only [hsv, ↓reduceIte]
      have hi_mem : i ∈ ctx.validSteps xr := List.mem_filter.mpr ⟨List.mem_range.mpr hiT, hsv⟩
      have hval_i := hvalid_vals i hi_mem
      set q := ctx.stepReq xr i
      set dq := ctx.pf.eval q.length + 1
      have hq_le_T : q.length ≤ ctx.Tpoly.eval x.length := by
        set cfg := ctx.machine.replayPrefix (encPair encBits encBits (x, List.ofFn w))
          ((ctx.getAns xr).take t) i
        set u := ctx.machine.pendingRequest cfg
        have hreq_le := ctx.machine.length_pendingRequest_replayPrefix_le
          (encPair encBits encBits (x, List.ofFn w)) ((ctx.getAns xr).take t) i
        have hpair_u : encPair encBits encBits (Epair.decode u) = u := by
          dsimp only [BatchReplayCtx.stepIsValid] at hsv
          rw [hw_eq, ht_eq] at hsv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsv
          exact hsv.2
        have hq_eq_u : q = (Epair.decode u).1 := by
          dsimp only [q, BatchReplayCtx.stepReq]; rw [hw_eq, ht_eq]
        have hq_pair : q.length ≤ u.length := by
          rw [hq_eq_u]
          calc (Epair.decode u).1.length
              ≤ (encPair encBits encBits (Epair.decode u)).length := by
                simpa only [encBits_apply] using
                  length_le_encPair_left encBits encBits (Epair.decode u)
            _ = u.length := congrArg List.length hpair_u
        exact hq_pair.trans (hreq_le.trans ((Nat.min_le_left _ _).trans hiT.le))
      have hdq_le_M : dq ≤ M := by
        have := poly_eval_mono ctx.pf hq_le_T
        simp only [dq, M, BatchReplayCtx.Mpoly, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_one]
        omega
      simp only [BatchReplayCtx.stepLocalOk, hsv, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hok
      have hdrop_eq : (ctx.getBlock xr i).drop dq = List.replicate (M - dq) false := by
        apply List.ext_getElem (by simp [hblock_len i hiT])
        intro j hj _
        rw [List.getElem_replicate]
        exact Bool.eq_false_iff.mpr (hok.1 _ (List.getElem_mem hj))
      have hfq_lt : f q < 2 ^ dq :=
        (hf_le q).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      have htake_eq : (ctx.getBlock xr i).take dq = Cslib.BitString.lowBits dq (f q) := by
        apply ofBits_inj_of_length
        · rw [List.length_take, hblock_len i hiT, Nat.min_eq_left hdq_le_M,
            Cslib.BitString.length_lowBits]
        · rw [ofBits_lowBits hfq_lt, ← hval_i]
          conv_rhs => rw [← List.take_append_drop dq (ctx.getBlock xr i), hdrop_eq,
            ofBits_append_replicate_false]
      conv_lhs => rw [← List.take_append_drop dq (ctx.getBlock xr i)]
      rw [htake_eq, hdrop_eq]
    · have hsv' : ctx.stepIsValid xr i = false := Bool.eq_false_iff.mpr hsv
      simp only [hsv', Bool.false_eq_true, ↓reduceIte]
      simp only [BatchReplayCtx.stepLocalOk, hsv', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_false] at hok
      apply List.ext_getElem (by simp [hblock_len i hiT])
      intro j hj _
      rw [List.getElem_replicate]
      exact Bool.eq_false_iff.mpr (hok.2 _ (List.getElem_mem hj))
  exact ⟨hVw, hans_full, hblocks⟩

private theorem BatchReplayCtx.surj (ctx : BatchReplayCtx)
    {f : List Bool → ℕ} {V : List Bool × List Bool → Bool}
    (hf_le : ∀ q, f q ≤ 2 ^ ctx.pf.eval q.length)
    (hreplay : ∀ a,
      ctx.machine.replayOutput (encPair encBits encBits a)
        (ctx.machine.oracleReplies
          (fun u => @decide (u ∈ pregraph encNat f) (Classical.propDecidable _))
          (ctx.clock.eval (encPair encBits encBits a).length) (encPair encBits encBits a)) =
        encBool (V a))
    (x : List Bool) (w : BitString (ctx.pV.eval x.length))
    (hw : V (x, List.ofFn w) = true) :
    ∃ raw : BitString (ctx.pV.eval x.length + ctx.Tpoly.eval x.length +
        ctx.Tpoly.eval x.length * ctx.Mpoly.eval x.length),
      ctx.q2 ((x, List.ofFn raw), batchOracle f ctx.pf (ctx.q1 (x, List.ofFn raw))) = true ∧
      (fun i : Fin (ctx.pV.eval x.length) => raw ⟨i.val, by omega⟩) = w := by
  classical
  let P := ctx.pV.eval x.length
  let T := ctx.Tpoly.eval x.length
  let M := ctx.Mpoly.eval x.length
  let Epair := Decoder.pair Decoder.bits Decoder.bits
  let g : List Bool → Bool := fun u => decide (u ∈ pregraph encNat f)
  set t := ctx.clock.eval (encPair encBits encBits (x, List.ofFn w)).length
  have ht_le : t ≤ T := ctx.clock_le x w
  let ans0 := ctx.machine.oracleReplies g t (encPair encBits encBits (x, List.ofFn w))
  have hans0_len : ans0.length = t := ctx.machine.length_oracleReplies _ _ _
  let ansFull := ans0 ++ List.replicate (T - t) false
  have hansFull_len : ansFull.length = T := by simp [ansFull, hans0_len]; omega
  let mkBlk : ℕ → List Bool := fun i =>
    let cfg := ctx.machine.replayPrefix (encPair encBits encBits (x, List.ofFn w)) ans0 i
    let u := ctx.machine.pendingRequest cfg
    if decide (i < t) && (ctx.machine.pendingQuery cfg).isSome &&
        decide (encPair encBits encBits (Epair.decode u) = u) then
      let q := (Epair.decode u).1
      Cslib.BitString.lowBits (ctx.pf.eval q.length + 1) (f q) ++
        List.replicate (M - (ctx.pf.eval q.length + 1)) false
    else List.replicate M false
  have hmkBlk_len (i : ℕ) (hi : i < T) : (mkBlk i).length = M := by
    dsimp only [mkBlk]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set u := ctx.machine.pendingRequest
        (ctx.machine.replayPrefix (encPair encBits encBits (x, List.ofFn w)) ans0 i)
      have hq_le_T : (Epair.decode u).1.length ≤ ctx.Tpoly.eval x.length := by
        have h1 : (Epair.decode u).1.length ≤ u.length := by
          simpa only [encBits_apply, hcond.2] using
            length_le_encPair_left encBits encBits (Epair.decode u)
        have h2 := ctx.machine.length_pendingRequest_replayPrefix_le
          (encPair encBits encBits (x, List.ofFn w)) ans0 i
        exact h1.trans (h2.trans ((Nat.min_le_left _ _).trans hi.le))
      have hdq_le : ctx.pf.eval (Epair.decode u).1.length + 1 ≤ M := by
        have := poly_eval_mono ctx.pf hq_le_T
        simp only [M, BatchReplayCtx.Mpoly, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_one]
        omega
      simp [Cslib.BitString.length_lowBits]; omega
    · simp
  let allBlks := ((List.range T).map mkBlk).flatten
  have hallBlks_len : allBlks.length = T * M := by
    rw [List.length_flatten, List.map_map]
    have hmap : ((List.range T).map (List.length ∘ mkBlk)) = List.replicate T M := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
      exact hmkBlk_len i (by simp only [List.length_map, List.length_range] at hi; exact hi)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  let rawList := List.ofFn w ++ ansFull ++ allBlks
  have hrawList_len : rawList.length = P + T + T * M := by
    simp [rawList, hansFull_len, hallBlks_len, P]; omega
  let raw : BitString (P + T + T * M) := fun i => rawList[i.val]'(by omega)
  have hraw_eq : List.ofFn raw = rawList := by
    apply List.ext_getElem (by simp [hrawList_len]); intro i hi _; simp [raw]
  have hgetW_raw : ctx.getW (x, List.ofFn raw) = List.ofFn w := by
    simp only [BatchReplayCtx.getW, hraw_eq, rawList, List.append_assoc]
    exact List.take_left' List.length_ofFn
  have hgetClk_raw : ctx.getClock (x, List.ofFn raw) = t := by
    simp only [BatchReplayCtx.getClock, hgetW_raw, t]
  have hgetAns_raw : ctx.getAns (x, List.ofFn raw) = ansFull := by
    simp only [BatchReplayCtx.getAns, hraw_eq, rawList, List.append_assoc]
    rw [List.drop_left' List.length_ofFn, List.take_left' hansFull_len]
  have hans_take_raw :
      (ctx.getAns (x, List.ofFn raw)).take (ctx.getClock (x, List.ofFn raw)) = ans0 := by
    rw [hgetAns_raw, hgetClk_raw]
    exact List.take_left' hans0_len
  have hgetBlk_raw (i : ℕ) (hi : i < T) : ctx.getBlock (x, List.ofFn raw) i = mkBlk i := by
    have hdropPT : rawList.drop (P + T) = allBlks := by
      have hlen1 : (List.ofFn w ++ ansFull).length = P + T := by simp [hansFull_len, P]
      exact List.drop_left' hlen1
    simp only [BatchReplayCtx.getBlock, hraw_eq]
    change ((rawList.drop (P + T)).drop (i * M)).take M = mkBlk i
    rw [hdropPT]
    have hsplit : allBlks = ((List.range i).map mkBlk).flatten ++ mkBlk i ++
        (((List.range T).drop (i + 1)).map mkBlk).flatten := by
      have hrange_eq : List.range T = List.range i ++ i :: (List.range T).drop (i + 1) := by
        have h1 : (List.range T).take i = List.range i := by
          apply List.ext_getElem (by simp; omega); intro j hj _; simp
        have h2 : (List.range T).drop i = i :: (List.range T).drop (i + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
          simp
        conv_lhs => rw [← List.take_append_drop i (List.range T), h1, h2]
      dsimp only [allBlks]
      conv_lhs => rw [hrange_eq]
      rw [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        ← List.append_assoc]
    have hpref_len : (((List.range i).map mkBlk).flatten).length = i * M := by
      rw [List.length_flatten, List.map_map]
      have hmap : ((List.range i).map (List.length ∘ mkBlk)) = List.replicate i M := by
        apply List.ext_getElem (by simp); intro j hj _
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
          List.getElem_replicate]
        exact hmkBlk_len j (by simp only [List.length_map, List.length_range] at hj; omega)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    rw [hsplit, List.append_assoc, List.drop_left' hpref_len,
      List.take_left' (hmkBlk_len i hi)]
  refine ⟨raw, ?_, ?_⟩
  · simp only [BatchReplayCtx.q2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hiT
      have hblk_i := hgetBlk_raw i hiT
      have hsv_iff : ctx.stepIsValid (x, List.ofFn raw) i =
          (decide (i < t) &&
            (ctx.machine.pendingQuery (ctx.machine.replayPrefix
              (encPair encBits encBits (x, List.ofFn w)) ans0 i)).isSome &&
            decide (encPair encBits encBits
              (Epair.decode (ctx.machine.pendingRequest (ctx.machine.replayPrefix
                (encPair encBits encBits (x, List.ofFn w)) ans0 i))) =
              ctx.machine.pendingRequest (ctx.machine.replayPrefix
                (encPair encBits encBits (x, List.ofFn w)) ans0 i))) := by
        dsimp only [BatchReplayCtx.stepIsValid]
        rw [hgetW_raw, hans_take_raw, hgetClk_raw]
      by_cases hsv : ctx.stepIsValid (x, List.ofFn raw) i = true
      · simp only [BatchReplayCtx.stepLocalOk, hsv, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq]
        have hcond := hsv_iff.symm.trans hsv
        have hmk : mkBlk i = Cslib.BitString.lowBits
            (ctx.pf.eval (ctx.stepReq (x, List.ofFn raw) i).length + 1)
            (f (ctx.stepReq (x, List.ofFn raw) i)) ++
            List.replicate (M - (ctx.pf.eval (ctx.stepReq (x, List.ofFn raw) i).length + 1))
              false := by
          simp only [mkBlk, hcond, ↓reduceIte, BatchReplayCtx.stepReq, hgetW_raw, hans_take_raw,
            Epair]
        rw [hblk_i, hmk]
        have hfq_lt : f (ctx.stepReq (x, List.ofFn raw) i) <
            2 ^ (ctx.pf.eval (ctx.stepReq (x, List.ofFn raw) i).length + 1) :=
          (hf_le _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
        refine ⟨?_, ?_⟩
        · rw [List.drop_left' (Cslib.BitString.length_lowBits _ _)]; simp
        · rw [ofBits_append_replicate_false, ofBits_lowBits hfq_lt]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hit : i < t := hcond.1.1
          have hans_i : (ctx.getAns (x, List.ofFn raw)).getD i false = ans0.getD i false := by
            rw [hgetAns_raw, List.getD_eq_getElem _ _ (by omega),
              List.getD_eq_getElem _ _ (by omega)]
            simp [ansFull, List.getElem_append_left (by omega : i < ans0.length)]
          rw [hans_i, ctx.machine.getD_oracleReplies g t _ i hit]
          dsimp only
          change (if (ctx.machine.pendingQuery (ctx.machine.replayPrefix
            (encPair encBits encBits (x, List.ofFn w)) ans0 i)).isSome then _ else false) = _
          simp only [hcond.1.2, ↓reduceIte]
          rw [Bool.eq_iff_iff, isPref_eq_true_iff]
          simp only [g, decide_eq_true_eq, BatchReplayCtx.stepReq, BatchReplayCtx.stepY,
            hgetW_raw, hans_take_raw]
          set u := ctx.machine.pendingRequest
            (ctx.machine.replayPrefix (encPair encBits encBits (x, List.ofFn w)) ans0 i)
          rw [← encNat_apply, ← hcond.2, Epair.decode_enc, mem_pregraph_pair]
      · have hsv' : ctx.stepIsValid (x, List.ofFn raw) i = false := Bool.eq_false_iff.mpr hsv
        have hcond : (decide (i < t) &&
            (ctx.machine.pendingQuery (ctx.machine.replayPrefix
              (encPair encBits encBits (x, List.ofFn w)) ans0 i)).isSome &&
            decide (encPair encBits encBits
              (Epair.decode (ctx.machine.pendingRequest (ctx.machine.replayPrefix
                (encPair encBits encBits (x, List.ofFn w)) ans0 i))) =
              ctx.machine.pendingRequest (ctx.machine.replayPrefix
                (encPair encBits encBits (x, List.ofFn w)) ans0 i))) = false :=
          hsv_iff.symm.trans hsv'
        simp only [BatchReplayCtx.stepLocalOk, hsv', Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, ?_⟩
        · by_cases hit : i < t
          · have hans_i : (ctx.getAns (x, List.ofFn raw)).getD i false = ans0.getD i false := by
              rw [hgetAns_raw, List.getD_eq_getElem _ _ (by omega),
                List.getD_eq_getElem _ _ (by omega)]
              simp [ansFull, List.getElem_append_left (by omega : i < ans0.length)]
            rw [hans_i, ctx.machine.getD_oracleReplies g t _ i hit]
            dsimp only
            change (if (ctx.machine.pendingQuery (ctx.machine.replayPrefix
              (encPair encBits encBits (x, List.ofFn w)) ans0 i)).isSome then _ else false) = false
            by_cases hQ : (ctx.machine.pendingQuery (ctx.machine.replayPrefix
                (encPair encBits encBits (x, List.ofFn w)) ans0 i)).isSome = true
            · simp only [hQ, ↓reduceIte]
              simp only [hQ, hit, decide_true, Bool.true_and, decide_eq_false_iff_not] at hcond
              simp only [g, decide_eq_false_iff_not]
              rintro ⟨x', y', heq, _⟩
              exact hcond (by rw [heq, Epair.decode_enc])
            · simp only [Bool.eq_false_iff.mpr hQ, Bool.false_eq_true, ↓reduceIte]
          · rw [hgetAns_raw, List.getD_eq_getElem _ _ (by omega)]
            simp [ansFull, List.getElem_append_right (by omega : ans0.length ≤ i)]
        · rw [hblk_i]
          dsimp only [mkBlk]
          rw [hcond]
          simp
    · rw [hgetW_raw, hans_take_raw]
      have := hreplay (x, List.ofFn w)
      change ctx.machine.replayOutput (encPair encBits encBits (x, List.ofFn w)) ans0 =
        [V (x, List.ofFn w)] at this
      rw [this, hw]
    · rw [BatchReplayCtx.q1, batchOracle_encList]
      dsimp only [BatchReplayCtx.expectedSum]
      rw [list_sum_zipIdx_eq_fin_sum]
      have hlen_eq : ((ctx.validSteps (x, List.ofFn raw)).map fun i =>
          ofBits (ctx.getBlock (x, List.ofFn raw) i)).length =
          (ctx.queryList (x, List.ofFn raw)).length := by
        simp only [BatchReplayCtx.queryList, List.length_map]
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => ?_)
      dsimp only
      congr 1
      simp only [BatchReplayCtx.queryList, List.getElem_map]
      set idx := (ctx.validSteps (x, List.ofFn raw))[j.val]'(by
        have := j.isLt; simp only [BatchReplayCtx.queryList, List.length_map] at this; exact this)
      have hidx_mem : idx ∈ ctx.validSteps (x, List.ofFn raw) := List.getElem_mem _
      have hidx_T : idx < T := List.mem_range.mp (List.mem_filter.mp hidx_mem).1
      have hidx_val : ctx.stepIsValid (x, List.ofFn raw) idx = true :=
        (List.mem_filter.mp hidx_mem).2
      have hcond : (decide (idx < t) &&
          (ctx.machine.pendingQuery (ctx.machine.replayPrefix
            (encPair encBits encBits (x, List.ofFn w)) ans0 idx)).isSome &&
          decide (encPair encBits encBits
            (Epair.decode (ctx.machine.pendingRequest (ctx.machine.replayPrefix
              (encPair encBits encBits (x, List.ofFn w)) ans0 idx))) =
            ctx.machine.pendingRequest (ctx.machine.replayPrefix
              (encPair encBits encBits (x, List.ofFn w)) ans0 idx))) = true := by
        dsimp only [BatchReplayCtx.stepIsValid] at hidx_val
        rw [hgetW_raw, hans_take_raw, hgetClk_raw] at hidx_val
        exact hidx_val
      rw [hgetBlk_raw idx hidx_T]
      simp only [mkBlk, hcond, ↓reduceIte, BatchReplayCtx.stepReq, hgetW_raw, hans_take_raw, Epair]
      have hfq_lt : f (Epair.decode (ctx.machine.pendingRequest (ctx.machine.replayPrefix
          (encPair encBits encBits (x, List.ofFn w)) ans0 idx))).1 <
          2 ^ (ctx.pf.eval (Epair.decode (ctx.machine.pendingRequest (ctx.machine.replayPrefix
            (encPair encBits encBits (x, List.ofFn w)) ans0 idx))).1.length + 1) :=
        (hf_le _).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      rw [ofBits_append_replicate_false, ofBits_lowBits hfq_lt]
  · funext i
    simp only [raw, rawList, List.append_assoc]
    rw [List.getElem_append_left (by simp), List.getElem_ofFn]

/-- **Proposition 6.3(1)** (`sp-sp`): `#P^{#P} = #P^{#P[1]}`. -/
theorem SharpPWithFuncOracle_SharpP_eq_queries_one :
    (⋃ f ∈ SharpP encBits, SharpPWithFuncOracle encNat f encBits) =
      (⋃ f ∈ SharpP encBits, SharpPWithFuncOracleQueries encNat f 1 encBits) := by
  classical
  apply Set.Subset.antisymm
  · intro h hh
    obtain ⟨f, hf, hh_f⟩ := Set.mem_iUnion₂.mp hh
    obtain ⟨pf, Vf, hVf, hf_count⟩ := mem_SharpP.mp hf
    have hf_le : ∀ q, f q ≤ 2 ^ pf.eval q.length := fun q => by
      rw [hf_count]; exact Complexity.acceptCount_le_two_pow
    have hh_pre : h ∈ SharpPWithOracle (pregraph encNat f) encBits :=
      SharpPWithFuncOracle_subset_SharpPWithOracle
        (computableInPolyTimeWithOracle_of_pregraph Decoder.nat (SharpP.polyBoundedLength hf))
        encBits hh_f
    obtain ⟨pV, V, hV, hh_count⟩ := hh_pre
    obtain ⟨k, m, machine, clock, hreplay⟩ := hV.exists_replayOutput
    let ctx : BatchReplayCtx := ⟨k, m, machine, pV, clock, pf⟩
    let G : List Bool → ℕ := batchOracle f pf
    have hG : G ∈ SharpP encBits := batchOracle_mem_SharpP hVf hf_count
    let Vnew : List Bool × List Bool → Bool := fun xr => ctx.q2 (xr, G (ctx.q1 xr))
    have hVnew_q1 : ComputableInPolyTimeWithFuncOracleQueries encNat G 1 Vnew
        (encPair encBits encBits) encBool :=
      computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
        (SharpP.polyBoundedLength hG) ⟨ctx.q1, ctx.q2, ctx.polyTime.1, ctx.polyTime.2, fun _ => rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨G, hG, ctx.Wlen, Vnew, hVnew_q1, fun x => ?_⟩
    rw [hh_count x, encBits_apply]
    let P := pV.eval x.length
    let T := ctx.Tpoly.eval x.length
    let M := ctx.Mpoly.eval x.length
    have hWlen : ctx.Wlen.eval x.length = P + T + T * M := by
      simp only [BatchReplayCtx.Wlen, Polynomial.eval_add, Polynomial.eval_mul, P, T, M, ctx]
    rw [hWlen]
    unfold acceptCount
    symm
    refine Finset.card_bij
      (fun (raw : BitString (P + T + T * M)) _ => fun i : Fin P => raw ⟨i.val, by omega⟩) ?_ ?_ ?_
    · intro raw hraw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hraw ⊢
      exact (ctx.sound hf_le hreplay x raw hraw).1
    · intro r₁ hr₁ r₂ hr₂ hw_eq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have ⟨_, ha₁, hb₁⟩ := ctx.sound hf_le hreplay x r₁ hr₁
      have ⟨_, ha₂, hb₂⟩ := ctx.sound hf_le hreplay x r₂ hr₂
      have hgetW_eq : ctx.getW (x, List.ofFn r₁) = ctx.getW (x, List.ofFn r₂) := by
        apply List.ext_getElem (by simp [BatchReplayCtx.getW, ctx])
        intro i hi _
        simp only [BatchReplayCtx.getW, List.getElem_take, List.getElem_ofFn]
        exact congrFun hw_eq ⟨i, by simp [BatchReplayCtx.getW, P, ctx] at hi; omega⟩
      have hans_eq : ctx.getAns (x, List.ofFn r₁) = ctx.getAns (x, List.ofFn r₂) := by
        rw [ha₁, ha₂, hw_eq]
      have hstep_eq : ∀ i, ctx.stepIsValid (x, List.ofFn r₁) i =
            ctx.stepIsValid (x, List.ofFn r₂) i ∧
          ctx.stepReq (x, List.ofFn r₁) i = ctx.stepReq (x, List.ofFn r₂) i := fun i =>
        ⟨by simp only [BatchReplayCtx.stepIsValid, BatchReplayCtx.getClock, hgetW_eq, hans_eq]; rfl,
         by simp only [BatchReplayCtx.stepReq, BatchReplayCtx.getClock, hgetW_eq, hans_eq]⟩
      have hblk_eq :
          ∀ i < T, ctx.getBlock (x, List.ofFn r₁) i = ctx.getBlock (x, List.ofFn r₂) i := by
        intro i hiT
        rw [hb₁ i hiT, hb₂ i hiT, (hstep_eq i).1, (hstep_eq i).2]
      funext idx
      by_cases h1 : idx.val < P
      · exact congrFun hw_eq ⟨idx.val, h1⟩
      · by_cases h2 : idx.val < P + T
        · have hget := congrArg (fun l => l[idx.val - P]?) hans_eq
          change (((List.ofFn r₁).drop P).take T)[idx.val - P]? =
            (((List.ofFn r₂).drop P).take T)[idx.val - P]? at hget
          have hlt : P + (idx.val - P) < P + T + T * M := by omega
          simp only [List.getElem?_take_of_lt (show idx.val - P < T by omega), List.getElem?_drop,
            List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq] at hget
          convert hget using 2 <;> (apply Fin.ext; dsimp only; omega)
        · have hposM : 0 < M := by simp [M, BatchReplayCtx.Mpoly]
          let q := (idx.val - (P + T)) / M
          let rem := (idx.val - (P + T)) % M
          have hq_lt : q < T := by
            have h1' : idx.val - (P + T) < T * M := by omega
            have h2' : idx.val - (P + T) < M * T :=
              calc idx.val - (P + T) < T * M := h1'
                _ = M * T := mul_comm T M
            exact Nat.div_lt_of_lt_mul h2'
          have hrem_lt : rem < M := Nat.mod_lt _ hposM
          have hget := congrArg (fun l => l[rem]?) (hblk_eq q hq_lt)
          change ((((List.ofFn r₁).drop (P + T)).drop (q * M)).take M)[rem]? =
            ((((List.ofFn r₂).drop (P + T)).drop (q * M)).take M)[rem]? at hget
          have hidx_eq : P + T + (q * M + rem) = idx.val := by
            have hdm := Nat.div_add_mod (idx.val - (P + T)) M
            have hmul : q * M = M * q := mul_comm q M
            rw [hmul]
            dsimp only [q, rem]
            omega
          have hlt : P + T + (q * M + rem) < P + T + T * M := by omega
          simp only [List.getElem?_take_of_lt hrem_lt, List.getElem?_drop, List.getElem?_ofFn,
            hlt, ↓reduceDIte, Option.some.injEq] at hget
          convert hget using 2 <;> (apply Fin.ext; dsimp only; exact hidx_eq.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨raw, hraw, hproj⟩ := ctx.surj hf_le hreplay x w hw
      exact ⟨raw, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hraw, hproj⟩
  · intro h hh
    obtain ⟨f, hf, p, V, hV, hcount⟩ := Set.mem_iUnion₂.mp hh
    exact Set.mem_iUnion₂.mpr ⟨f, hf, p, V, hV.computableInPolyTimeWithFuncOracle, hcount⟩

/-- Disjoint tagged combination of two `#P` functions into a single `#P` function. -/
private theorem tagged_SharpP_mem {f₁ f₂ : List Bool → ℕ}
    (hf₁ : f₁ ∈ SharpP encBits) (hf₂ : f₂ ∈ SharpP encBits) :
    (fun w : List Bool => if w.isEmpty then 0 else if w.headD false then f₂ w.tail else f₁ w.tail) ∈
      SharpP encBits := by
  have h1 : (fun w : List Bool => f₁ w.tail) ∈ SharpP encBits :=
    SharpP.comp_mem hf₁ ComputableInPolyTime.bitsTail
  have h2 : (fun w : List Bool => f₂ w.tail) ∈ SharpP encBits :=
    SharpP.comp_mem hf₂ ComputableInPolyTime.bitsTail
  exact SharpP.ite_mem ComputableInPolyTime.bitsIsEmpty SharpP.zero_mem
    (SharpP.ite_mem
      (ComputableInPolyTime.bitsHeadDWithInput ComputableInPolyTime.id' (.const false)) h2 h1)

/-- **Proposition 6.3(2)** (`sp-sp`): `GapP^{#P} = GapP^{#P[1]}`. -/
theorem GapPWithFuncOracle_SharpP_eq_queries_one :
    (⋃ f ∈ SharpP encBits, GapPWithFuncOracle encNat f encBits) =
      (⋃ f ∈ SharpP encBits, GapPWithFuncOracleQueries encNat f 1 encBits) := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨f, hf, f₁, hf₁, f₂, hf₂, hg_eq⟩ := Set.mem_iUnion₂.mp hg
    have hf₁_q1 : f₁ ∈ ⋃ G ∈ SharpP encBits, SharpPWithFuncOracleQueries encNat G 1 encBits := by
      rw [← SharpPWithFuncOracle_SharpP_eq_queries_one]
      exact Set.mem_iUnion₂.mpr ⟨f, hf, hf₁⟩
    have hf₂_q1 : f₂ ∈ ⋃ G ∈ SharpP encBits, SharpPWithFuncOracleQueries encNat G 1 encBits := by
      rw [← SharpPWithFuncOracle_SharpP_eq_queries_one]
      exact Set.mem_iUnion₂.mpr ⟨f, hf, hf₂⟩
    obtain ⟨G₁, hG₁, p₁, V₁, hV₁, hc₁⟩ := Set.mem_iUnion₂.mp hf₁_q1
    obtain ⟨G₂, hG₂, p₂, V₂, hV₂, hc₂⟩ := Set.mem_iUnion₂.mp hf₂_q1
    let Gtag : List Bool → ℕ := fun w =>
      if w.isEmpty then 0 else if w.headD false then G₂ w.tail else G₁ w.tail
    have hGtag : Gtag ∈ SharpP encBits := tagged_SharpP_mem hG₁ hG₂
    obtain ⟨q1, q2, hq1, hq2, hV1_eq⟩ :=
      computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.bool hV₁
    obtain ⟨r1, r2, hr1, hr2, hV2_eq⟩ :=
      computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.bool hV₂
    have hV1_tag : ComputableInPolyTimeWithFuncOracleQueries encNat Gtag 1 V₁
        (encPair encBits encBits) encBool :=
      computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
        (SharpP.polyBoundedLength hGtag)
        ⟨_, q2, ComputableInPolyTime.bitsCons (.const false) hq1, hq2,
          fun x => by simp [Gtag, hV1_eq x]⟩
    have hV2_tag : ComputableInPolyTimeWithFuncOracleQueries encNat Gtag 1 V₂
        (encPair encBits encBits) encBool :=
      computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
        (SharpP.polyBoundedLength hGtag)
        ⟨_, r2, ComputableInPolyTime.bitsCons (.const true) hr1, hr2,
          fun x => by simp [Gtag, hV2_eq x]⟩
    exact Set.mem_iUnion₂.mpr ⟨Gtag, hGtag, f₁, ⟨p₁, V₁, hV1_tag, hc₁⟩,
      f₂, ⟨p₂, V₂, hV2_tag, hc₂⟩, hg_eq⟩
  · intro g hg
    obtain ⟨f, hf, f₁, ⟨p₁, V₁, hV₁, hc₁⟩, f₂, ⟨p₂, V₂, hV₂, hc₂⟩, hg_eq⟩ := Set.mem_iUnion₂.mp hg
    exact Set.mem_iUnion₂.mpr ⟨f, hf,
      f₁, ⟨p₁, V₁, hV₁.computableInPolyTimeWithFuncOracle, hc₁⟩,
      f₂, ⟨p₂, V₂, hV₂.computableInPolyTimeWithFuncOracle, hc₂⟩, hg_eq⟩


end Papers.arxiv_2507_04110
