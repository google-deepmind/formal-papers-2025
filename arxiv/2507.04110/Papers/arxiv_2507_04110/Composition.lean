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

public import Papers.arxiv_2507_04110.SingleValued
public import CslibFrontier.Computability.Complexity.Classes.CeqP
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words

/-!
# Left Composition, Multi-Function Packing, and Section 5 Collapses

This module establishes the trailing-ones packing technique showing that a single function in `#P`,
`GapP`, `GapP_+`, `TotP`, or `SpanP` can encode any fixed tuple of functions from the class
together with the input word, proving Lemma 6.1 (`comp-sp`), Corollary 6.2 (`comp-sev`),
Proposition 2.1 (`rel-bas`), and all five closure-under-composition characterizations of Section 5
(Theorems 5.1–5.5).

## Main definitions

* `Papers.arxiv_2507_04110.CompLeft`: univariate left composition `F ∘ C`.
* `Papers.arxiv_2507_04110.CompLeftMulti`: multivariate left composition `F ∘ (C × ... × C)`.

## Main results

* `Papers.arxiv_2507_04110.Proposition_rel_bas`: Proposition 2.1 (`rel-bas`, all 5 parts).
* `Papers.arxiv_2507_04110.Lemma_comp_sp`: Lemma 6.1 (`comp-sp`).
* `Papers.arxiv_2507_04110.Corollary_comp_sev`: Corollary 6.2 (`comp-sev`).
* `Papers.arxiv_2507_04110.Theorem_fp_sp`, `Theorem_fp_span`, `Theorem_fp_gapp`,
  `Theorem_fp_gapp_pos`, `Theorem_fp_totp`: Theorems 5.1–5.5.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

variable {α β γ : Type}

/-! ### Left composition classes -/

/-- Univariate left composition `F ∘ C = { x ↦ f (g x) | f ∈ F, g ∈ C }`. -/
@[expose] def CompLeft (F : Set (γ → β)) (C : Set (α → γ)) : Set (α → β) :=
  { h | ∃ f ∈ F, ∃ g ∈ C, ∀ a, h a = f (g a) }

/-- Multivariate left composition `F ∘ (C × ... × C)` over any fixed finite arity `k : ℕ`. -/
@[expose] def CompLeftMulti (F : Set (List γ → β)) (C : Set (α → γ)) : Set (α → β) :=
  { h | ∃ (k : ℕ) (f : List γ → β) (gs : Fin k → α → γ),
      f ∈ F ∧ (∀ i, gs i ∈ C) ∧ ∀ a, h a = f (List.ofFn fun i => gs i a) }

/-! ### Self-delimiting bit-string ↔ `ℕ` coding and trailing-ones packing -/

/-- Injective encoding of a bit string as a natural number with a sentinel `true` top bit. -/
private def encodeBitsToNat (x : List Bool) : ℕ := ofBits (x ++ [true])

/-- Inverse of `encodeBitsToNat`. -/
private def decodeNatToBits (n : ℕ) : List Bool := n.bits.take (n.bits.length - 1)

private theorem bits_encodeBitsToNat (x : List Bool) :
    (encodeBitsToNat x).bits = x ++ [true] := by
  unfold encodeBitsToNat
  rw [bits_ofBits, List.rdropWhile, List.reverse_append]
  simp

private theorem decodeNatToBits_encodeBitsToNat (x : List Bool) :
    decodeNatToBits (encodeBitsToNat x) = x := by
  unfold decodeNatToBits
  rw [bits_encodeBitsToNat]
  simp

private theorem computableInPolyTime_encodeBitsToNat :
    ComputableInPolyTime encodeBitsToNat encBits encNat := by
  have h : ComputableInPolyTime (fun x : List Bool => x ++ [true]) encBits encBits :=
    ComputableInPolyTime.bitsAppend ComputableInPolyTime.id' (.const [true])
  exact Decoder.nat.computableInPolyTime.comp h

private theorem computableInPolyTime_decodeNatToBits :
    ComputableInPolyTime decodeNatToBits encNat encBits := by
  have hbits := ComputableInPolyTime.natBits
  have hlen := ComputableInPolyTime.unary_sub.comp
    (((ComputableInPolyTime.length encBool (encL := encBits)).comp hbits).prod (.const 1))
  exact ComputableInPolyTime.bitsTakeWithInput hbits hlen

/-- Number of trailing `1`-bits of a natural number `n`. -/
private def trailingOnes (n : ℕ) : ℕ := n.bits.findIdx (fun b => !b)

private theorem computableInPolyTime_trailingOnes :
    ComputableInPolyTime trailingOnes encNat encUnary :=
  ComputableInPolyTime.findIdxWithInput
    (ComputableInPolyTime.bitsToList.comp ComputableInPolyTime.natBits)
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encNat encBool))

private theorem bits_two_pow_sub_one (B : ℕ) :
    (2 ^ B - 1).bits = List.replicate B true := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hge : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    have heq : 2 ^ (B + 1) - 1 = Nat.bit true (2 ^ B - 1) := by
      rw [Nat.bit_val, pow_succ']; simp; omega
    rw [heq, Nat.bits_append_bit _ _ (fun h => by simp), ih, List.replicate_succ]

private theorem bits_two_pow_sub_one_add_mul (B M : ℕ) :
    ((2 ^ B - 1) + 2 ^ (B + 1) * M).bits =
      if M = 0 then List.replicate B true
      else List.replicate B true ++ false :: M.bits := by
  split_ifs with hM
  · simp [hM, bits_two_pow_sub_one]
  · induction B with
    | zero =>
      have heq : (2 ^ 0 - 1) + 2 ^ 1 * M = Nat.bit false M := by
        rw [Nat.bit_val]; simp
      rw [heq, Nat.bits_append_bit _ _ (fun h => absurd h hM)]
      simp
    | succ B ih =>
      have hge : 1 ≤ 2 ^ B := Nat.one_le_two_pow
      have h1 : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
      have h2 : 2 ^ (B + 1 + 1) = 2 * 2 ^ (B + 1) := pow_succ' 2 (B + 1)
      have heq : (2 ^ (B + 1) - 1) + 2 ^ (B + 1 + 1) * M =
          Nat.bit true ((2 ^ B - 1) + 2 ^ (B + 1) * M) := by
        rw [Nat.bit_val, h2, mul_assoc]; simp only [Bool.toNat_true]; omega
      rw [heq, Nat.bits_append_bit _ _ (fun h => by simp), ih,
        List.replicate_succ, List.cons_append]

private theorem trailingOnes_pack (B M : ℕ) :
    trailingOnes ((2 ^ B - 1) + 2 ^ (B + 1) * M) = B := by
  unfold trailingOnes
  rw [bits_two_pow_sub_one_add_mul]
  split_ifs with hM
  · induction B with
    | zero => simp
    | succ B ih => simp [List.replicate_succ, List.findIdx_cons, ih]
  · induction B with
    | zero => simp [List.findIdx_cons]
    | succ B ih => simp [List.replicate_succ, List.findIdx_cons, ih]

/-- Pack a fixed-length list of naturals (each `< 2 ^ B`) into a single natural number whose
number of trailing ones is `B`. -/
private def packList (B : ℕ) (vals : List ℕ) : ℕ :=
  (2 ^ B - 1) + 2 ^ (B + 1) * (vals.foldr (fun v acc => v + 2 ^ B * acc) 0)

/-- Extract the `k` packed components from `packList B vals`. -/
private def unpackList : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, B, M => (M % 2 ^ B) :: unpackList k B (M / 2 ^ B)

private theorem unpackList_foldr (B : ℕ) :
    ∀ (vals : List ℕ), (∀ v ∈ vals, v < 2 ^ B) →
      unpackList vals.length B (vals.foldr (fun v acc => v + 2 ^ B * acc) 0) = vals := by
  intro vals hvals
  induction vals with
  | nil => rfl
  | cons v rest ih =>
    have hv : v < 2 ^ B := hvals v List.mem_cons_self
    have hrest := ih fun u hu => hvals u (List.mem_cons_of_mem v hu)
    have hpos : 0 < 2 ^ B := Nat.pos_of_ne_zero (by positivity)
    simp only [List.length_cons, List.foldr_cons, unpackList]
    have hmod : (v + 2 ^ B * rest.foldr (fun v acc => v + 2 ^ B * acc) 0) % 2 ^ B = v := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    have hdiv : (v + 2 ^ B * rest.foldr (fun v acc => v + 2 ^ B * acc) 0) / 2 ^ B =
        rest.foldr (fun v acc => v + 2 ^ B * acc) 0 := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, zero_add]
    rw [hmod, hdiv, hrest]

private theorem unpackList_packList (B : ℕ) (vals : List ℕ) (hvals : ∀ v ∈ vals, v < 2 ^ B) :
    unpackList vals.length (trailingOnes (packList B vals))
      (packList B vals / 2 ^ (trailingOnes (packList B vals) + 1)) = vals := by
  unfold packList
  rw [trailingOnes_pack]
  have hpos : 0 < 2 ^ (B + 1) := Nat.pos_of_ne_zero (by positivity)
  have hlt : 2 ^ B - 1 < 2 ^ (B + 1) := by
    have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [pow_succ']; omega
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  exact unpackList_foldr B vals hvals

private theorem computableInPolyTime_unpackList (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => unpackList k p.1 p.2)
      (encPair encUnary encNat) (encList encNat) := by
  induction k with
  | zero => exact .const []
  | succ k ih =>
    have hB := ComputableInPolyTime.fst encUnary encNat
    have hM := ComputableInPolyTime.snd encUnary encNat
    have hpow := ComputableInPolyTime.binary_two_pow.comp hB
    have hhead := ComputableInPolyTime.binary_mod' hM hpow
    have htail := ih.comp (hB.prod (ComputableInPolyTime.binary_div' hM hpow))
    exact (ComputableInPolyTime.cons encNat).comp (hhead.prod htail)

private theorem computableInPolyTime_unpackFromPacked (k : ℕ) :
    ComputableInPolyTime
      (fun n : ℕ => unpackList k (trailingOnes n) (n / 2 ^ (trailingOnes n + 1)))
      encNat (encList encNat) := by
  have hB := computableInPolyTime_trailingOnes
  have hB1 := ComputableInPolyTime.unary_add.comp (hB.prod (.const 1))
  have hM := ComputableInPolyTime.binary_div' ComputableInPolyTime.id'
    (ComputableInPolyTime.binary_two_pow.comp hB1)
  exact (computableInPolyTime_unpackList k).comp (hB.prod hM)

/-! ### Generic packing theorem for counting classes on `ℕ` -/

/-- Any non-negative counting class `C` containing `FP_+` and closed under precomposition,
addition, scaling by `2 ^ (unary polytime)`, and polynomial exponential upper bounds satisfies
`F ∘ C = F^{C[1]} = F ∘ (C × ... × C)` for both `F = FP` and `F = FP_+`. -/
private theorem comp_packing_nat
    (C : Set (List Bool → ℕ))
    (hFP : FPPos encBits ⊆ C)
    (hcomp : ∀ {f : List Bool → ℕ} {q : List Bool → List Bool},
      f ∈ C → ComputableInPolyTime q encBits encBits → (f ∘ q) ∈ C)
    (hadd : ∀ {f g : List Bool → ℕ}, f ∈ C → g ∈ C → (fun x => f x + g x) ∈ C)
    (hscale : ∀ {f : List Bool → ℕ} {k : List Bool → ℕ},
      f ∈ C → ComputableInPolyTime k encBits encUnary → (fun x => 2 ^ k x * f x) ∈ C)
    (hbound : ∀ {f : List Bool → ℕ}, f ∈ C → ∃ p : Polynomial ℕ, ∀ x, f x < 2 ^ p.eval x.length)
    (hbdLen : ∀ {f : List Bool → ℕ}, f ∈ C → PolyBoundedLength encNat f)
    {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } C =
      (⋃ g ∈ C, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat g 1 h encBits outβ }) ∧
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } C =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ } C := by
  have hpack : ∀ (k : ℕ) (gs : Fin k → List Bool → ℕ), (∀ i, gs i ∈ C) →
      ∃ G ∈ C, ∀ x,
        unpackList k (trailingOnes (G x)) (G x / 2 ^ (trailingOnes (G x) + 1)) =
          List.ofFn fun i => gs i x := by
    intro k gs hgs
    -- Choose a common polynomial `P` bounding all `gs i`
    have hP : ∃ P : Polynomial ℕ, ∀ (i : Fin k) (x : List Bool), gs i x < 2 ^ P.eval x.length := by
      have hch : ∀ i : Fin k, ∃ p : Polynomial ℕ, ∀ x, gs i x < 2 ^ p.eval x.length :=
        fun i => hbound (hgs i)
      choose ps hps using hch
      refine ⟨∑ i : Fin k, ps i, fun i x => ?_⟩
      have hle : (ps i).eval x.length ≤ (∑ j : Fin k, ps j).eval x.length := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        exact Finset.single_le_sum (f := fun j => (Polynomial.evalRingHom x.length) (ps j))
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact (hps i x).trans_le (Nat.pow_le_pow_right (by norm_num) hle)
    obtain ⟨P, hP⟩ := hP
    let B : List Bool → ℕ := fun x => P.eval x.length
    have hB : ComputableInPolyTime B encBits encUnary :=
      (ComputableInPolyTime.unary_eval P).comp (ComputableInPolyTime.encoding_length encBits)
    -- Build the inner foldr in `C` by induction on `k`
    have hfold : ∀ (m : ℕ) (fs : Fin m → List Bool → ℕ), (∀ i, fs i ∈ C) →
        (fun x => (List.ofFn fun i => fs i x).foldr (fun v acc => v + 2 ^ B x * acc) 0) ∈ C := by
      intro m
      induction m with
      | zero =>
        intro _ _
        simpa using hFP (.const 0)
      | succ m ih =>
        intro fs hfs
        have htail := ih (fun i => fs i.succ) (fun i => hfs i.succ)
        have hsum := hadd (hfs 0) (hscale htail hB)
        convert hsum using 1
        funext x
        simp [List.ofFn_succ]
    have hinner := hfold k gs hgs
    have hB1 : ComputableInPolyTime (fun x => B x + 1) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp (hB.prod (.const 1))
    have hprefix : (fun x => 2 ^ B x - 1) ∈ C :=
      hFP (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_two_pow.comp hB) (.const 1))
    refine ⟨fun x => packList (B x) (List.ofFn fun i => gs i x),
      hadd hprefix (hscale hinner hB1), fun x => ?_⟩
    have hlt : ∀ v ∈ (List.ofFn fun i => gs i x), v < 2 ^ B x := by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hP i x
    simpa [List.length_ofFn] using unpackList_packList (B x) (List.ofFn fun i => gs i x) hlt
  -- 1. `CompLeft = Queries 1`
  have h1 : CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } C =
      (⋃ g ∈ C, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat g 1 h encBits outβ }) := by
    apply Set.Subset.antisymm
    · rintro h ⟨f, hf, g, hg, hEq⟩
      refine Set.mem_iUnion₂.mpr ⟨g, hg, ?_⟩
      exact computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat (hbdLen hg)
        ⟨id, _, ComputableInPolyTime.id', hf.comp (ComputableInPolyTime.snd encBits encNat), hEq⟩
    · intro h hh
      obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.mp hh
      obtain ⟨q1, q2, hq1, hq2, hEq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Dβ hh
      let gs : Fin 2 → List Bool → ℕ := ![encodeBitsToNat, g ∘ q1]
      have hgs : ∀ i : Fin 2, gs i ∈ C := fun i => by
        fin_cases i
        · simpa [gs] using hFP computableInPolyTime_encodeBitsToNat
        · simpa [gs] using hcomp hg hq1
      obtain ⟨G, hG, hG_unpack⟩ := hpack 2 gs hgs
      let f : ℕ → β := fun n =>
        let l := unpackList 2 (trailingOnes n) (n / 2 ^ (trailingOnes n + 1))
        q2 (decodeNatToBits (l.headD 0), l.tail.headD 0)
      have hf : ComputableInPolyTime f encNat outβ := by
        have hl := computableInPolyTime_unpackFromPacked 2
        have h0 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hl
        have h1 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
          ((ComputableInPolyTime.listTail encNat).comp hl)
        exact hq2.comp ((computableInPolyTime_decodeNatToBits.comp h0).prod h1)
      refine ⟨f, hf, G, hG, fun x => ?_⟩
      dsimp only [f]
      rw [hG_unpack x]
      simp [gs, List.ofFn_succ, decodeNatToBits_encodeBitsToNat, hEq x]
  -- 2. `CompLeft = CompLeftMulti`
  have h2 : CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } C =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ } C := by
    apply Set.Subset.antisymm
    · rintro h ⟨f, hf, g, hg, hEq⟩
      refine ⟨1, fun l => f (l.headD 0), fun _ => g,
        hf.comp (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0),
        fun _ => hg, fun x => by simp [hEq x]⟩
    · rintro h ⟨k, f, gs, hf, hgs, hEq⟩
      obtain ⟨G, hG, hG_unpack⟩ := hpack k gs hgs
      refine ⟨fun n => f (unpackList k (trailingOnes n) (n / 2 ^ (trailingOnes n + 1))),
        hf.comp (computableInPolyTime_unpackFromPacked k), G, hG, fun x => ?_⟩
      dsimp only
      rw [hG_unpack x, hEq x]
  exact ⟨h1, h2⟩

/-! ### Packing for `GapP` (signed integer values) -/

/-- Elementwise difference of two fixed-length lists of natural numbers. -/
private def diffNatLists : ℕ → List ℕ → List ℕ → List ℤ
  | 0, _, _ => []
  | m + 1, l1, l2 =>
    ((l1.headD 0 : ℤ) - (l2.headD 0 : ℤ)) :: diffNatLists m l1.tail l2.tail

private theorem computableInPolyTime_diffNatLists (m : ℕ) :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => diffNatLists m p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encIntBin) := by
  induction m with
  | zero => exact .const []
  | succ m ih =>
    have hl1 := ComputableInPolyTime.fst (encList encNat) (encList encNat)
    have hl2 := ComputableInPolyTime.snd (encList encNat) (encList encNat)
    have hh1 := ComputableInPolyTime.intBin_natCast.comp
      ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hl1)
    have hh2 := ComputableInPolyTime.intBin_natCast.comp
      ((ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hl2)
    have hhd := ComputableInPolyTime.intBin_sub' hh1 hh2
    have htl := ih.comp (((ComputableInPolyTime.listTail encNat).comp hl1).prod
      ((ComputableInPolyTime.listTail encNat).comp hl2))
    have hcomp := (ComputableInPolyTime.cons encIntBin).comp (hhd.prod htl)
    have hfun : (fun p : List ℕ × List ℕ => diffNatLists (m + 1) p.1 p.2) =
        (fun q : ℤ × List ℤ => q.1 :: q.2) ∘
          (fun p : List ℕ × List ℕ =>
            ((((fun n : ℕ => (n : ℤ)) ∘ (fun l : List ℕ => l.headD 0) ∘ Prod.fst) p -
              ((fun n : ℕ => (n : ℤ)) ∘ (fun l : List ℕ => l.headD 0) ∘ Prod.snd) p),
            ((fun p : List ℕ × List ℕ => diffNatLists m p.1 p.2) ∘
              fun p : List ℕ × List ℕ =>
                ((List.tail ∘ Prod.fst) p, (List.tail ∘ Prod.snd) p)) p)) := by
      funext p; rfl
    rw [hfun]; exact hcomp

private theorem diffNatLists_ofFn (m : ℕ) (u v : Fin m → ℕ) :
    diffNatLists m (List.ofFn u) (List.ofFn v) = List.ofFn fun i => (u i : ℤ) - (v i : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.ofFn_succ, diffNatLists, List.headD_cons, List.tail_cons, ih]

/-- Shared multi-function packing specialization for `#P`. -/
private theorem comp_packing_sharpP {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (SharpP encBits) =
      (⋃ f ∈ SharpP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat f 1 h encBits outβ }) ∧
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (SharpP encBits) =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ }
        (SharpP encBits) :=
  comp_packing_nat (outβ := outβ) (SharpP encBits)
    (fun _ hf => TotP_subset_SharpP encBits (FPPos_subset_TotP encBits hf))
    (fun hf hq => SharpP.comp_mem hf hq)
    (fun hf hg => SharpP.add_mem hf hg)
    (fun hf hk => SharpP.mul_mem
      (TotP_subset_SharpP encBits (FPPos_subset_TotP encBits
        (ComputableInPolyTime.binary_two_pow.comp hk))) hf)
    (fun hf => by
      obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hf
      refine ⟨p + 1, fun x => (hp x).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)⟩
      simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_one]; omega)
    (fun hf => SharpP.polyBoundedLength hf) Dβ

/-- `FP ∘ GapP = FP^{GapP[1]} = FP ∘ (GapP × ... × GapP)` (and similarly for `FP_+`). -/
private theorem comp_packing_gapp {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℤ → β | ComputableInPolyTime f encIntBin outβ } (GapP encBits) =
      (⋃ g ∈ GapP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encIntBin g 1 h encBits outβ }) ∧
    CompLeft { f : ℤ → β | ComputableInPolyTime f encIntBin outβ } (GapP encBits) =
      CompLeftMulti { f : List ℤ → β | ComputableInPolyTime f (encList encIntBin) outβ }
        (GapP encBits) := by
  have hGapP_sharp := comp_packing_sharpP Dβ
  have hQeq : (⋃ g ∈ GapP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encIntBin g 1 h encBits outβ }) =
      (⋃ f ∈ SharpP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat f 1 h encBits outβ }) := by
    apply Set.Subset.antisymm
    · intro h hh
      obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.mp hh
      obtain ⟨q1, q2, hq1, hq2, hEq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Dβ hh
      obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
      refine Set.mem_iUnion₂.mpr ⟨f, hf,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (SharpP.polyBoundedLength hf)
          ⟨q1, _, hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encNat).prod
              (ComputableInPolyTime.intBin_sub'
                (ComputableInPolyTime.intBin_natCast.comp
                  (ComputableInPolyTime.snd encBits encNat))
                (ComputableInPolyTime.intBin_natCast.comp
                  (hk.comp (hq1.comp (ComputableInPolyTime.fst encBits encNat)))))),
            fun x => by rw [hEq x, hgk (q1 x)]; rfl⟩⟩
    · intro h hh
      obtain ⟨f, hf, hh⟩ := Set.mem_iUnion₂.mp hh
      obtain ⟨q1, q2, hq1, hq2, hEq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Dβ hh
      refine Set.mem_iUnion₂.mpr ⟨fun x => (f x : ℤ), SharpP.natCast_mem_GapP hf,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
          (GapP.polyBoundedLength (SharpP.natCast_mem_GapP hf))
          ⟨q1, _, hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encIntBin).prod
              (ComputableInPolyTime.intBin_toNat.comp
                (ComputableInPolyTime.snd encBits encIntBin))),
            fun x => by simpa using hEq x⟩⟩
  have h1 : CompLeft { f : ℤ → β | ComputableInPolyTime f encIntBin outβ } (GapP encBits) =
      (⋃ g ∈ GapP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encIntBin g 1 h encBits outβ }) := by
    apply Set.Subset.antisymm
    · rintro h ⟨f, hf, g, hg, hEq⟩
      exact Set.mem_iUnion₂.mpr ⟨g, hg,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
          (GapP.polyBoundedLength hg)
          ⟨id, _, ComputableInPolyTime.id',
            hf.comp (ComputableInPolyTime.snd encBits encIntBin), hEq⟩⟩
    · rw [hQeq, ← hGapP_sharp.1]
      rintro h ⟨f, hf, g, hg, hEq⟩
      exact ⟨fun z => f z.toNat, hf.comp ComputableInPolyTime.intBin_toNat,
        fun x => (g x : ℤ), SharpP.natCast_mem_GapP hg, fun x => by simpa using hEq x⟩
  have h2 : CompLeft { f : ℤ → β | ComputableInPolyTime f encIntBin outβ } (GapP encBits) =
      CompLeftMulti { f : List ℤ → β | ComputableInPolyTime f (encList encIntBin) outβ }
        (GapP encBits) := by
    apply Set.Subset.antisymm
    · rintro h ⟨f, hf, g, hg, hEq⟩
      refine ⟨1, fun l => f (l.headD 0), fun _ => g,
        hf.comp (ComputableInPolyTime.headD (encA := encIntBin) (encL := encList encIntBin) 0),
        fun _ => hg, fun x => by simp [hEq x]⟩
    · rintro h ⟨k, f, gs, hf, hgs, hEq⟩
      -- Write each `gs i = f_i - k_i` with `f_i ∈ #P`, `k_i ∈ FP_+`, pack `2*k` `#P` functions
      have hdecomp : ∀ i : Fin k, ∃ a ∈ SharpP encBits, ∃ b ∈ SharpP encBits,
          ∀ x, gs i x = (a x : ℤ) - (b x : ℤ) := fun i => hgs i
      choose as has bs hbs hgab using hdecomp
      let allNat : Fin (k + k) → List Bool → ℕ := fun j =>
        if hj : j.val < k then as ⟨j.val, hj⟩ else bs ⟨j.val - k, by omega⟩
      have hall : ∀ j, allNat j ∈ SharpP encBits := fun j => by
        dsimp only [allNat]; split_ifs with hj
        · exact has ⟨j.val, hj⟩
        · exact hbs ⟨j.val - k, by omega⟩
      -- Subtract pairs `(a_i, b_i)` in polytime from `List ℕ` of length `2*k`
      have hmulti_sharp : h ∈ CompLeftMulti
          { F : List ℕ → β | ComputableInPolyTime F (encList encNat) outβ } (SharpP encBits) := by
        let F : List ℕ → β := fun l => f (diffNatLists k (l.take k) (l.drop k))
        have hF : ComputableInPolyTime F (encList encNat) outβ :=
          hf.comp ((computableInPolyTime_diffNatLists k).comp
            ((ComputableInPolyTime.listTakeWithInput (encA := encNat)
              ComputableInPolyTime.id' (.const k)).prod
            (ComputableInPolyTime.listDropWithInput (encA := encNat)
              ComputableInPolyTime.id' (.const k))))
        refine ⟨k + k, F, allNat, hF, hall, fun x => ?_⟩
        have htake : (List.ofFn fun j : Fin (k + k) => allNat j x).take k =
            List.ofFn fun i : Fin k => as i x := by
          apply List.ext_getElem (by simp); intro i hi _
          simp only [List.getElem_take, List.getElem_ofFn, allNat]
          have hik : i < k := by
            simp only [List.length_take, List.length_ofFn] at hi; omega
          simp [hik]
        have hdrop : (List.ofFn fun j : Fin (k + k) => allNat j x).drop k =
            List.ofFn fun i : Fin k => bs i x := by
          apply List.ext_getElem (by simp); intro i hi _
          simp only [List.getElem_drop, List.getElem_ofFn, allNat]
          have hnot : ¬ (k + i < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        dsimp only [F]
        rw [htake, hdrop, diffNatLists_ofFn, hEq x]
        congr 1; apply List.ext_getElem (by simp); intro i hi _
        simp only [List.getElem_ofFn,
          hgab ⟨i, by simp only [List.length_ofFn] at hi; exact hi⟩ x]
      rw [← hGapP_sharp.2, hGapP_sharp.1, ← hQeq, ← h1] at hmulti_sharp
      exact hmulti_sharp
  exact ⟨h1, h2⟩

/-! ### Lemma 6.1 (`comp-sp`) and Corollary 6.2 (`comp-sev`) -/

/-- **Lemma 6.1 (`comp-sp`)** (for `FP`):
`FP ∘ #P = FP^{#P[1]} = FP ∘ (#P × ... × #P)`. -/
theorem Lemma_comp_sp :
    CompLeft (FP encNat) (SharpP encBits) =
      (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) ∧
    CompLeft (FP encNat) (SharpP encBits) =
      CompLeftMulti (FP (encList encNat)) (SharpP encBits) :=
  comp_packing_sharpP Decoder.intBin

/-- **Lemma 6.1 (`comp-sp`)** (for `FP_+`):
`FP_+ ∘ #P = FP_+^{#P[1]} = FP_+ ∘ (#P × ... × #P)`. -/
theorem Lemma_comp_sp_pos :
    CompLeft (FPPos encNat) (SharpP encBits) =
      (⋃ f ∈ SharpP encBits, FPPosWithFuncOracleQueries encNat f 1 encBits) ∧
    CompLeft (FPPos encNat) (SharpP encBits) =
      CompLeftMulti (FPPos (encList encNat)) (SharpP encBits) :=
  comp_packing_sharpP Decoder.nat

/-- Packing for `TotP` (both `FP` and `FP_+`). -/
theorem comp_totp {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (TotP encBits) =
      (⋃ t ∈ TotP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat t 1 h encBits outβ }) ∧
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (TotP encBits) =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ }
        (TotP encBits) :=
  comp_packing_nat (outβ := outβ) (TotP encBits)
    (FPPos_subset_TotP encBits)
    (fun hf hq => TotP.comp_mem hf hq)
    (fun hf hg => TotP.add_mem hf hg)
    (fun hf hk => TotP.two_pow_mul_mem hf hk)
    (fun hf => by
      obtain ⟨p, hp⟩ := TotP.exists_le_two_pow hf
      refine ⟨p + 1, fun x => (hp x).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)⟩
      simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_one]; omega)
    (fun hf => TotP.polyBoundedLength hf) Dβ

/-- Packing for `SpanP` (both `FP` and `FP_+`). -/
theorem comp_spanp {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (SpanP encBits) =
      (⋃ s ∈ SpanP encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat s 1 h encBits outβ }) ∧
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (SpanP encBits) =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ }
        (SpanP encBits) :=
  comp_packing_nat (outβ := outβ) (SpanP encBits)
    ((FPPos_subset_TotP encBits).trans
      ((TotP_subset_SharpP encBits).trans (SharpP_subset_SpanP encBits)))
    (fun hf hq => SpanP.comp_mem hf hq)
    (fun hf hg => SpanP.add_mem hf hg)
    (fun hf hk => SpanP.two_pow_mul_mem hf hk)
    (fun hf => by
      obtain ⟨p, hp⟩ := SpanP.exists_le_two_pow hf
      refine ⟨p + 1, fun x => (hp x).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)⟩
      simp only [encBits_apply, Polynomial.eval_add, Polynomial.eval_one]; omega)
    (fun hf => SpanP.polyBoundedLength hf) Dβ

/-- Packing for `GapP_+` (both `FP` and `FP_+`). -/
theorem comp_gapp_pos {outβ : β ↪ List Bool} (Dβ : Decoder outβ) :
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (GapPPos encBits) =
      (⋃ g ∈ GapPPos encBits, { h : List Bool → β |
        ComputableInPolyTimeWithFuncOracleQueries encNat g 1 h encBits outβ }) ∧
    CompLeft { f : ℕ → β | ComputableInPolyTime f encNat outβ } (GapPPos encBits) =
      CompLeftMulti { f : List ℕ → β | ComputableInPolyTime f (encList encNat) outβ }
        (GapPPos encBits) :=
  comp_packing_nat (outβ := outβ) (GapPPos encBits)
    (fun _ hf =>
      SharpP.natCast_mem_GapP (TotP_subset_SharpP encBits (FPPos_subset_TotP encBits hf)))
    (fun {f} {q} hf hq => by
      change ((fun x => (f x : ℤ)) ∘ q) ∈ GapP encBits
      exact GapP.comp_mem hf hq)
    (fun {f} {g} hf hg => by
      change (fun x => ((f x + g x : ℕ) : ℤ)) ∈ GapP encBits
      have h := GapP.add_mem hf hg
      convert h using 1; funext x; push_cast; rfl)
    (fun {f} {k} hf hk => by
      change (fun x => ((2 ^ k x * f x : ℕ) : ℤ)) ∈ GapP encBits
      have hpow : (fun x => ((2 ^ k x : ℕ) : ℤ)) ∈ GapP encBits :=
        SharpP.natCast_mem_GapP (TotP_subset_SharpP encBits (FPPos_subset_TotP encBits
          (ComputableInPolyTime.binary_two_pow.comp hk)))
      have h := GapP.mul_mem hpow hf
      convert h using 1; funext x; push_cast; rfl)
    (fun {f} hf => by
      obtain ⟨f₁, hf₁, f₂, _, hgeq⟩ := hf
      obtain ⟨p₁, hp₁⟩ := SharpP.exists_le_two_pow hf₁
      refine ⟨p₁ + 1, fun x => ?_⟩
      have h1 := hp₁ x
      simp only [encBits_apply] at h1
      have hle : f x ≤ f₁ x := by have := hgeq x; dsimp only at this; omega
      refine hle.trans_lt (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_))
      simp only [Polynomial.eval_add, Polynomial.eval_one]; omega)
    (fun {f} hf => by
      obtain ⟨f₁, hf₁, _, _, hgeq⟩ := hf
      obtain ⟨p₁, hp₁⟩ := SharpP.exists_le_two_pow hf₁
      refine ⟨p₁ + 2, fun x => ?_⟩
      have h1_pow := hp₁ x
      simp only [encBits_apply] at h1_pow
      have hle : f x ≤ f₁ x := by have := hgeq x; dsimp only at this; omega
      have h1 : (encNat (f x)).length = (f x).size := by
        change (f x).bits.length = (f x).size; rw [Nat.size_eq_bits_len]
      have h2 : (f x).size ≤ p₁.eval x.length + 1 := by
        rw [Nat.size_le]
        exact hle.trans_lt
          (h1_pow.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)))
      simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega) Dβ

/-- **Corollary 6.2 (`comp-sev`)**: all twelve univariate composition, 1-query, and multivariate
composition classes over `#P`, `GapP`, `TotP`, and `SpanP` coincide. -/
theorem Corollary_comp_sev :
    let base := CompLeft (FP encNat) (SharpP encBits)
    CompLeft (FP encIntBin) (GapP encBits) = base ∧
    CompLeft (FP encNat) (TotP encBits) = base ∧
    CompLeft (FP encNat) (SpanP encBits) = base ∧
    (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) = base ∧
    (⋃ g ∈ GapP encBits, FPWithFuncOracleQueries encIntBin g 1 encBits) = base ∧
    (⋃ t ∈ TotP encBits, FPWithFuncOracleQueries encNat t 1 encBits) = base ∧
    (⋃ s ∈ SpanP encBits, FPWithFuncOracleQueries encNat s 1 encBits) = base ∧
    CompLeftMulti (FP (encList encNat)) (SharpP encBits) = base ∧
    CompLeftMulti (FP (encList encIntBin)) (GapP encBits) = base ∧
    CompLeftMulti (FP (encList encNat)) (TotP encBits) = base ∧
    CompLeftMulti (FP (encList encNat)) (SpanP encBits) = base := by
  dsimp only
  obtain ⟨hQ_gap, hQ_tot, hQ_span⟩ := FPWithFuncOracleQueries_one_eq_chain
  obtain ⟨hS1, hS2⟩ := Lemma_comp_sp
  obtain ⟨hG1, hG2⟩ := comp_packing_gapp Decoder.intBin
  obtain ⟨hT1, hT2⟩ := comp_totp Decoder.intBin
  obtain ⟨hSp1, hSp2⟩ := comp_spanp Decoder.intBin
  have hG1' : CompLeft (FP encIntBin) (GapP encBits) =
      ⋃ g ∈ GapP encBits, FPWithFuncOracleQueries encIntBin g 1 encBits := hG1
  have hG2' : CompLeft (FP encIntBin) (GapP encBits) =
      CompLeftMulti (FP (encList encIntBin)) (GapP encBits) := hG2
  have hT1' : CompLeft (FP encNat) (TotP encBits) =
      ⋃ t ∈ TotP encBits, FPWithFuncOracleQueries encNat t 1 encBits := hT1
  have hT2' : CompLeft (FP encNat) (TotP encBits) =
      CompLeftMulti (FP (encList encNat)) (TotP encBits) := hT2
  have hSp1' : CompLeft (FP encNat) (SpanP encBits) =
      ⋃ s ∈ SpanP encBits, FPWithFuncOracleQueries encNat s 1 encBits := hSp1
  have hSp2' : CompLeft (FP encNat) (SpanP encBits) =
      CompLeftMulti (FP (encList encNat)) (SpanP encBits) := hSp2
  refine ⟨?_, ?_, ?_, hS1.symm, ?_, ?_, ?_, hS2.symm, ?_, ?_, ?_⟩
  · rw [hG1', ← hQ_gap, ← hS1]
  · rw [hT1', ← hQ_tot, ← hS1]
  · rw [hSp1', ← hQ_span, ← hS1]
  · rw [← hQ_gap, ← hS1]
  · rw [← hQ_tot, ← hS1]
  · rw [← hQ_span, ← hS1]
  · rw [← hG2', hG1', ← hQ_gap, ← hS1]
  · rw [← hT2', hT1', ← hQ_tot, ← hS1]
  · rw [← hSp2', hSp1', ← hQ_span, ← hS1]

/-- `FP_+` counterpart of Corollary 6.2 (`comp-sev`), used directly in Section 5. -/
theorem Corollary_comp_sev_pos :
    let base := CompLeft (FPPos encNat) (SharpP encBits)
    CompLeft (FPPos encIntBin) (GapP encBits) = base ∧
    CompLeft (FPPos encNat) (GapPPos encBits) = base ∧
    CompLeft (FPPos encNat) (TotP encBits) = base ∧
    CompLeft (FPPos encNat) (SpanP encBits) = base ∧
    (⋃ f ∈ SharpP encBits, FPPosWithFuncOracleQueries encNat f 1 encBits) = base := by
  dsimp only
  obtain ⟨hQ_gap, hQ_tot, hQ_span⟩ := FPPosWithFuncOracleQueries_one_eq_chain
  obtain ⟨hS1, _⟩ := Lemma_comp_sp_pos
  obtain ⟨hG1, _⟩ := comp_packing_gapp Decoder.nat
  obtain ⟨hGP1, _⟩ := comp_gapp_pos Decoder.nat
  obtain ⟨hT1, _⟩ := comp_totp Decoder.nat
  obtain ⟨hSp1, _⟩ := comp_spanp Decoder.nat
  have hG1' : CompLeft (FPPos encIntBin) (GapP encBits) =
      ⋃ g ∈ GapP encBits, FPPosWithFuncOracleQueries encIntBin g 1 encBits := hG1
  have hGP1' : CompLeft (FPPos encNat) (GapPPos encBits) =
      ⋃ g ∈ GapPPos encBits, FPPosWithFuncOracleQueries encNat g 1 encBits := hGP1
  have hT1' : CompLeft (FPPos encNat) (TotP encBits) =
      ⋃ t ∈ TotP encBits, FPPosWithFuncOracleQueries encNat t 1 encBits := hT1
  have hSp1' : CompLeft (FPPos encNat) (SpanP encBits) =
      ⋃ s ∈ SpanP encBits, FPPosWithFuncOracleQueries encNat s 1 encBits := hSp1
  have hGP_eq : CompLeft (FPPos encNat) (GapPPos encBits) =
      CompLeft (FPPos encNat) (SharpP encBits) := by
    apply Set.Subset.antisymm
    · rw [hGP1']
      intro h hh
      obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.mp hh
      have hGmem : h ∈ ⋃ g' ∈ GapP encBits, FPPosWithFuncOracleQueries encIntBin g' 1 encBits := by
        obtain ⟨q1, q2, hq1, hq2, hEq⟩ :=
          computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.nat hh
        exact Set.mem_iUnion₂.mpr ⟨fun x => (g x : ℤ), hg,
          computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
            (GapP.polyBoundedLength hg)
            ⟨q1, _, hq1,
              hq2.comp ((ComputableInPolyTime.fst encBits encIntBin).prod
                (ComputableInPolyTime.intBin_toNat.comp
                  (ComputableInPolyTime.snd encBits encIntBin))),
              fun x => by simpa using hEq x⟩⟩
      rw [← hQ_gap, ← hS1] at hGmem
      exact hGmem
    · rintro h ⟨f, hf, g, hg, hEq⟩
      exact ⟨f, hf, g, SharpP.natCast_mem_GapP hg, hEq⟩
  refine ⟨?_, hGP_eq, ?_, ?_, hS1.symm⟩
  · rw [hG1', ← hQ_gap, ← hS1]
  · rw [hT1', ← hQ_tot, ← hS1]
  · rw [hSp1', ← hQ_span, ← hS1]

/-! ### Proposition 2.1 (`rel-bas`): Basic Class Relations -/

/-- **Proposition 2.1 (`rel-bas`)**:
1. `FP_+ ⊆ TotP ⊆ #P ⊆ SpanP`.
2. `GapP = #P - #P = #P - FP = TotP - TotP = TotP - FP`.
3. `P ⊆ UP ⊆ NP ⊆ PP`.
4. `coNP ⊆ C_=P ⊆ PP`.
5. `#P ⊆ FP_+^PP`. -/
theorem Proposition_rel_bas :
    (FPPos encBits ⊆ TotP encBits ∧ TotP encBits ⊆ SharpP encBits ∧
      SharpP encBits ⊆ SpanP encBits) ∧
    (∀ g : List Bool → ℤ,
      (g ∈ GapP encBits ↔ ∃ f₁ ∈ SharpP encBits, ∃ f₂ ∈ SharpP encBits, ∀ x, g x = f₁ x - f₂ x) ∧
      (g ∈ GapP encBits ↔ ∃ f ∈ SharpP encBits, ∃ h ∈ FP encBits, ∀ x, g x = f x - h x) ∧
      (g ∈ GapP encBits ↔ ∃ f₁ ∈ TotP encBits, ∃ f₂ ∈ TotP encBits, ∀ x, g x = f₁ x - f₂ x) ∧
      (g ∈ GapP encBits ↔ ∃ f ∈ TotP encBits, ∃ h ∈ FP encBits, ∀ x, g x = f x - h x)) ∧
    (P encBits ⊆ UP encBits ∧ UP encBits ⊆ NP encBits ∧ NP encBits ⊆ PP encBits) ∧
    (coNP encBits ⊆ CeqP encBits ∧ CeqP encBits ⊆ PP encBits) ∧
    (SharpP encBits ⊆ ⋃ A ∈ PP encBits, FPPosWithOracle A encBits) :=
  ⟨⟨FPPos_subset_TotP encBits, TotP_subset_SharpP encBits, SharpP_subset_SpanP encBits⟩,
    fun _ => ⟨Iff.rfl, mem_GapP_iff_exists_SharpP_sub_FP, mem_GapP_iff_exists_TotP_sub_TotP,
      mem_GapP_iff_exists_TotP_sub_FP⟩,
    ⟨P_subset_UP, UP_subset_NP, NP_subset_PP⟩,
    ⟨coNP_subset_CeqP, CeqP_subset_PP⟩,
    SharpP_subset_FPPosWithPPOracle⟩

/-! ### Section 5: Closure Under Composition With `FP_+` (Theorems 5.1–5.5) -/

/-- Helper: the 0/1 indicator of any `PP` language lies in `FP_+ ∘ #P`. -/
private theorem indicator_mem_comp_sp_of_mem_PP {L : Set (List Bool)} (hL : L ∈ PP encBits) :
    (fun x : List Bool => @ite ℕ (x ∈ L) (Classical.propDecidable _) 1 0) ∈
      CompLeft (FPPos encNat) (SharpP encBits) := by
  classical
  obtain ⟨g, hg, hLiff⟩ := mem_PP_iff_exists_GapP.mp hL
  obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
  rw [Lemma_comp_sp_pos.1]
  let post : List Bool × ℕ → ℕ := fun xf => if decide (k xf.1 < xf.2) then 1 else 0
  have hpost : ComputableInPolyTime post (encPair encBits encNat) encNat :=
    (ComputableInPolyTime.binary_lt'
      (hk.comp (ComputableInPolyTime.fst encBits encNat))
      (ComputableInPolyTime.snd encBits encNat)).ite' (.const 1) (.const 0)
  refine Set.mem_iUnion₂.mpr ⟨f, hf,
    computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
      (SharpP.polyBoundedLength hf) ⟨id, post, ComputableInPolyTime.id', hpost, fun x => ?_⟩⟩
  dsimp only [post]
  rw [hLiff x, hgk x]
  by_cases h : k x < f x <;> simp [h]

/-- **Theorem 5.1 (`fp-sp`)**:
The following are equivalent:
1. `FP_+ ∘ #P ⊆ #P`,
2. `#P = UPSV_t`,
3. `PP = UP`. -/
theorem Theorem_fp_sp :
    List.TFAE [
      CompLeft (FPPos encNat) (SharpP encBits) ⊆ SharpP encBits,
      SharpP encBits = UPSVt encBits encNat,
      PP encBits = UP encBits
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hSub
    apply Set.Subset.antisymm _ (UP_subset_NP.trans NP_subset_PP)
    intro L hL
    have hind : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈ SharpP encBits :=
      hSub (indicator_mem_comp_sp_of_mem_PP hL)
    exact ⟨_, hind, fun x => by split_ifs <;> omega,
      fun x => by by_cases hx : x ∈ L <;> simp [hx]⟩
  tfae_have 3 → 2 := by
    intro hPP
    exact Set.Subset.antisymm ((in_UPSVt_tfae.out 5 2).mp hPP) UPSVt_subset_SharpP
  tfae_have 2 → 1 := by
    intro hEq
    rw [hEq, UPSVt_eq_iUnion_FPPosWithOracle]
    rintro h ⟨f, hf, g, hg, hEq'⟩
    obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp hg
    refine Set.mem_iUnion₂.mpr ⟨A, hA, ?_⟩
    change ComputableInPolyTimeWithOracle A h encBits encNat
    convert hgA.map hf using 1
    funext x; exact hEq' x
  tfae_finish

/-- **Theorem 5.2 (`fp-span`)**:
The following are equivalent:
1. `FP_+ ∘ SpanP ⊆ SpanP`,
2. `SpanP = NPSV_t`,
3. `PP = NP`. -/
theorem Theorem_fp_span :
    List.TFAE [
      CompLeft (FPPos encNat) (SpanP encBits) ⊆ SpanP encBits,
      SpanP encBits = NPSVt encBits encNat,
      PP encBits = NP encBits
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hSub
    apply Set.Subset.antisymm _ NP_subset_PP
    intro L hL
    have hind_comp : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈
        CompLeft (FPPos encNat) (SpanP encBits) := by
      rw [Corollary_comp_sev_pos.2.2.2.1]
      exact indicator_mem_comp_sp_of_mem_PP hL
    have hind := hSub hind_comp
    exact mem_NP_iff_exists_SpanP_indicator.mpr
      ⟨_, hind, fun x => by by_cases hx : x ∈ L <;> simp [hx]⟩
  tfae_have 3 → 2 := by
    intro hPP
    exact Set.Subset.antisymm ((in_NPSVt_tfae.out 5 4).mp hPP) NPSVt_subset_SpanP
  tfae_have 2 → 1 := by
    intro hEq
    rw [hEq, NPSVt_eq_iUnion_FPPosWithOracle]
    rintro h ⟨f, hf, g, hg, hEq'⟩
    obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp hg
    refine Set.mem_iUnion₂.mpr ⟨A, hA, ?_⟩
    change ComputableInPolyTimeWithOracle A h encBits encNat
    convert hgA.map hf using 1
    funext x; exact hEq' x
  tfae_finish

/-- `FP^A ⊆ GapP` whenever `A ∈ SPP`. -/
private theorem FPWithOracle_subset_GapP_of_mem_SPP {A : Set (List Bool)} (hA : A ∈ SPP encBits) :
    FPWithOracle A encBits ⊆ GapP encBits := by
  intro g hg
  have hpos : (fun x => (g x).toNat) ∈ FPPosWithOracle A encBits :=
    hg.map ComputableInPolyTime.intBin_toNat
  have hneg : (fun x => (-g x).toNat) ∈ FPPosWithOracle A encBits :=
    hg.map (ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.intBin_neg)
  have h1 := FPPosWithOracle_subset_GapPPos_of_mem_SPP hA hpos
  have h2 := FPPosWithOracle_subset_GapPPos_of_mem_SPP hA hneg
  have hsub := GapP.sub_mem' h1 h2
  convert hsub using 1
  funext x; change g x = ((g x).toNat : ℤ) - ((-g x).toNat : ℤ); omega

/-- **Theorem 5.3** (`[thi94,gup91,fen94]`):
The following are equivalent:
1. `FP_+ ∘ GapP ⊆ GapP` (equivalently `⊆ GapP_+`),
2. `GapP = FP^SPP`,
3. `PP = SPP`. -/
theorem Theorem_fp_gapp :
    List.TFAE [
      CompLeft (FPPos encIntBin) (GapP encBits) ⊆ GapPPos encBits,
      GapP encBits = ⋃ A ∈ SPP encBits, FPWithOracle A encBits,
      PP encBits = SPP encBits
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hSub
    apply Set.Subset.antisymm _ (SPP_subset_CeqP.trans CeqP_subset_PP)
    intro L hL
    have hind_comp : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈
        CompLeft (FPPos encIntBin) (GapP encBits) := by
      rw [Corollary_comp_sev_pos.1]
      exact indicator_mem_comp_sp_of_mem_PP hL
    have hind : (fun x : List Bool => ((if x ∈ L then (1 : ℕ) else 0 : ℕ) : ℤ)) ∈ GapP encBits :=
      hSub hind_comp
    exact ⟨_, hind, fun x => by by_cases hx : x ∈ L <;> simp [hx],
      fun x => by by_cases hx : x ∈ L <;> simp [hx]⟩
  tfae_have 3 → 2 := by
    intro hPP
    apply Set.Subset.antisymm
    · rw [← hPP]; exact GapP_subset_FPWithPPOracle
    · intro g hg
      obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp hg
      exact FPWithOracle_subset_GapP_of_mem_SPP hA hgA
  tfae_have 2 → 1 := by
    intro hEq
    rintro h ⟨f, hf, g, hg, hEq'⟩
    rw [hEq] at hg
    obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp hg
    have hhA : h ∈ FPPosWithOracle A encBits := by
      change ComputableInPolyTimeWithOracle A h encBits encNat
      convert hgA.map hf using 1
      funext x; exact hEq' x
    exact FPPosWithOracle_subset_GapPPos_of_mem_SPP hA hhA
  tfae_finish

/-- **Theorem 5.4** (`[thi94,gup91,fen94]`):
The following are equivalent:
1. `FP_+ ∘ GapP_+ ⊆ GapP_+`,
2. `GapP_+ = FP_+^SPP`,
3. `PP = SPP`. -/
theorem Theorem_fp_gapp_pos :
    List.TFAE [
      CompLeft (FPPos encNat) (GapPPos encBits) ⊆ GapPPos encBits,
      GapPPos encBits = ⋃ A ∈ SPP encBits, FPPosWithOracle A encBits,
      PP encBits = SPP encBits
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hSub
    apply Set.Subset.antisymm _ (SPP_subset_CeqP.trans CeqP_subset_PP)
    intro L hL
    have hind_comp : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈
        CompLeft (FPPos encNat) (GapPPos encBits) := by
      rw [Corollary_comp_sev_pos.2.1]
      exact indicator_mem_comp_sp_of_mem_PP hL
    have hind : (fun x : List Bool => ((if x ∈ L then (1 : ℕ) else 0 : ℕ) : ℤ)) ∈ GapP encBits :=
      hSub hind_comp
    exact ⟨_, hind, fun x => by by_cases hx : x ∈ L <;> simp [hx],
      fun x => by by_cases hx : x ∈ L <;> simp [hx]⟩
  tfae_have 3 → 2 := by
    intro hPP
    apply Set.Subset.antisymm
    · rw [← hPP]; exact GapPPos_subset_FPPosWithPPOracle
    · intro f hf
      obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp hf
      exact FPPosWithOracle_subset_GapPPos_of_mem_SPP hA hfA
  tfae_have 2 → 1 := by
    intro hEq
    rintro h ⟨f, hf, g, hg, hEq'⟩
    rw [hEq] at hg
    obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp hg
    have hhA : h ∈ FPPosWithOracle A encBits := by
      change ComputableInPolyTimeWithOracle A h encBits encNat
      convert hgA.map hf using 1
      funext x; exact hEq' x
    exact FPPosWithOracle_subset_GapPPos_of_mem_SPP hA hhA
  tfae_finish

/-- **Theorem 5.5** (`[iva25]`):
The following are equivalent:
1. `FP_+ ∘ TotP ⊆ TotP`,
2. `TotP = FP_+`,
3. `PP = P`. -/
theorem Theorem_fp_totp :
    List.TFAE [
      CompLeft (FPPos encNat) (TotP encBits) ⊆ TotP encBits,
      TotP encBits = FPPos encBits,
      PP encBits = P encBits
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hSub
    apply Set.Subset.antisymm _ (P_subset_NP.trans NP_subset_PP)
    intro L hL
    have hind_comp : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈
        CompLeft (FPPos encNat) (TotP encBits) := by
      rw [Corollary_comp_sev_pos.2.2.1]
      exact indicator_mem_comp_sp_of_mem_PP hL
    have hind := hSub hind_comp
    have hfp := TotP_polyBounded_mem_FPPos hind ⟨1, fun x => by split_ifs <;> simp⟩
    refine ⟨fun x => decide ((if x ∈ L then (1 : ℕ) else 0) = 1),
      ComputableInPolyTime.decide_eq' hfp (.const 1), fun x => ?_⟩
    by_cases hx : x ∈ L <;> simp [hx]
  tfae_have 3 → 2 := by
    intro hPP
    apply Set.Subset.antisymm _ (FPPos_subset_TotP encBits)
    intro f hf
    obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp
      (SharpP_subset_FPPosWithPPOracle (TotP_subset_SharpP encBits hf))
    rw [hPP] at hA
    exact ComputableInPolyTimeWithOracle.computableInPolyTime hA hfA
  tfae_have 2 → 1 := by
    intro hEq
    rw [hEq]
    rintro h ⟨f, hf, g, hg, hEq'⟩
    have hcomp := hf.comp hg
    change ComputableInPolyTime h encBits encNat
    convert hcomp using 1
    funext x; exact hEq' x
  tfae_finish

end Papers.arxiv_2507_04110
