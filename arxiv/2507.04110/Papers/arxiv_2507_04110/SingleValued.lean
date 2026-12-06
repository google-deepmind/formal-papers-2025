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

public import Papers.arxiv_2507_04110.TodaWatanabe
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy.Aggregation
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Search
import CslibFrontier.Computability.Complexity.Classes.SharpP.OracleReplay
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Single-Valued Nondeterministic Functions, Lowness, and Counting-Class Relations

This module defines `NPSV_t`, `UPSV_t` (Definition 2.5), proves Proposition 2.6 (`npsv-fp`),
defines language and function lowness `Low(C)` and `Low_f(C)` (Definition 3.1), proves all five
parts of Theorems 3.1 and 3.2 (`low-functions`), and establishes all unconditional inclusions and
collapse characterizations of Section 4 (Propositions 4.1–4.4).

## Main definitions

* `Papers.arxiv_2507_04110.NPSVt`, `Papers.arxiv_2507_04110.UPSVt`: total single-valued
  nondeterministic polynomial-time functions (Definition 2.5).
* `Papers.arxiv_2507_04110.LowLang`, `Papers.arxiv_2507_04110.LowFunc`: language and function
  lowness classes (Definition 3.1).

## Main results

* `Papers.arxiv_2507_04110.NPSVt_eq_iUnion_FPWithOracle_NP_inter_coNP`,
  `Papers.arxiv_2507_04110.UPSVt_eq_iUnion_FPWithOracle_UP_inter_coUP`: Proposition 2.6.
* `Papers.arxiv_2507_04110.LowLang_counting_classes`: Theorem 3.1 (all 5 parts).
* `Papers.arxiv_2507_04110.LowFunc_counting_classes`: Theorem 3.2 (`low-functions`, all 5 parts).
* `Papers.arxiv_2507_04110.UPSVt_subset_TotP_iff`: Proposition 4.1 (`upsv-totp`).
* `Papers.arxiv_2507_04110.NPSVt_subset_TotP_iff`, `NPSVt_subset_SharpP_iff`,
  `NPSVt_subset_GapPPos_iff`: Proposition 4.2.
* `Papers.arxiv_2507_04110.in_UPSVt_tfae`: Proposition 4.3 (`in-upsv`).
* `Papers.arxiv_2507_04110.in_NPSVt_tfae`: Proposition 4.4.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {output : β ↪ List Bool}

/-! ### Definition 2.5: `NPSV_t` and `UPSV_t` -/

/-- **`NPSV_t`** (Definition 2.5(1)): total functions computed by a polynomial-time nondeterministic
machine that has at least one accepting path on every input and outputs `f(a)` on every accepting
path. -/
@[expose] def NPSVt (enc : α ↪ List Bool) (output : β ↪ List Bool) : Set (α → β) :=
  { f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (out : α × List Bool → β),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ComputableInPolyTime out (encPair enc encBits) output ∧
      ∀ a, (∃ w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = true) ∧
        ∀ w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = true →
          out (a, List.ofFn w) = f a }

/-- **`UPSV_t`** (Definition 2.5(2)): total functions computed by a polynomial-time nondeterministic
machine that has exactly one accepting path on every input and outputs `f(a)` on that path. -/
@[expose] def UPSVt (enc : α ↪ List Bool) (output : β ↪ List Bool) : Set (α → β) :=
  { f | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (out : α × List Bool → β),
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      ComputableInPolyTime out (encPair enc encBits) output ∧
      ∀ a, (∃! w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = true) ∧
        ∀ w : BitString (p.eval (enc a).length), V (a, List.ofFn w) = true →
          out (a, List.ofFn w) = f a }

/-- `UPSV_t ⊆ NPSV_t`. -/
theorem UPSVt_subset_NPSVt (enc : α ↪ List Bool) (output : β ↪ List Bool) :
    UPSVt enc output ⊆ NPSVt enc output := by
  rintro f ⟨p, V, out, hV, hout, hspec⟩
  exact ⟨p, V, out, hV, hout, fun a => ⟨(hspec a).1.exists, (hspec a).2⟩⟩

/-- Every `NPSV_t` function has polynomially bounded encoded output length. -/
theorem NPSVt.polyBoundedLength {f : List Bool → β} (hf : f ∈ NPSVt encBits output) :
    PolyBoundedLength output f := by
  obtain ⟨p, V, out, _, hout, hspec⟩ := hf
  simp only [encBits_apply] at hspec
  obtain ⟨q, hq⟩ := hout.polyBounded_length.exists_polynomial
  refine ⟨q.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2), fun x => ?_⟩
  obtain ⟨w, hVw⟩ := (hspec x).1
  have hout_eq : out (x, List.ofFn w) = f x := (hspec x).2 w hVw
  have h1 : (output (f x)).length ≤ q.eval (encPair encBits encBits (x, List.ofFn w)).length := by
    rw [← hout_eq]; exact hq (x, List.ofFn w)
  have h2 : (encPair encBits encBits (x, List.ofFn w)).length ≤
      (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2).eval x.length := by
    simp only [length_encPair, encBits_apply, List.length_ofFn, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  simpa [Polynomial.eval_comp] using h1.trans (poly_eval_mono q h2)

/-- Every `UPSV_t` function has polynomially bounded encoded output length. -/
theorem UPSVt.polyBoundedLength {f : List Bool → β} (hf : f ∈ UPSVt encBits output) :
    PolyBoundedLength output f :=
  NPSVt.polyBoundedLength (UPSVt_subset_NPSVt encBits output hf)

/-! ### Proposition 2.6 (`npsv-fp`): `NPSV_t = FP^{NP ∩ coNP}` and `UPSV_t = FP^{UP ∩ coUP}` -/

/-- Helper: given an `NPSV_t` (resp. `UPSV_t`) machine for `f`, construct a `UP`/`NP` verifier for
`pregraph output f` and its complement whose accepting counts equal `1` when `V` is unambiguous. -/
private theorem pregraph_verifiers_of_NPSVt {f : List Bool → β}
    {p : Polynomial ℕ} {V : List Bool × List Bool → Bool} {out : List Bool × List Bool → β}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (hout : ComputableInPolyTime out (encPair encBits encBits) output)
    (hspec : ∀ x, (∃ w : BitString (p.eval x.length), V (x, List.ofFn w) = true) ∧
      ∀ w : BitString (p.eval x.length), V (x, List.ofFn w) = true →
        out (x, List.ofFn w) = f x) :
    ∃ (pLen : Polynomial ℕ) (Vyes Vno : List Bool × List Bool → Bool),
      ComputableInPolyTime Vyes (encPair encBits encBits) encBool ∧
      ComputableInPolyTime Vno (encPair encBits encBits) encBool ∧
      (∀ u, u ∈ pregraph output f ↔ 0 < acceptCount Vyes u (pLen.eval u.length)) ∧
      (∀ u, u ∉ pregraph output f ↔ 0 < acceptCount Vno u (pLen.eval u.length)) ∧
      ((∀ x, ∃! w : BitString (p.eval x.length), V (x, List.ofFn w) = true) →
        (∀ u, acceptCount Vyes u (pLen.eval u.length) ≤ 1) ∧
        (∀ u, acceptCount Vno u (pLen.eval u.length) ≤ 1)) := by
  let E := Decoder.pair Decoder.bits Decoder.bits
  have hE : ComputableInPolyTime E.decode encBits (encPair encBits encBits) :=
    E.computableInPolyTime
  have hd_pt : ComputableInPolyTime (fun u : List Bool => p.eval (E.decode u).1.length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp
      ((ComputableInPolyTime.length encBool (encL := encBits)).comp
        ((ComputableInPolyTime.fst encBits encBits).comp hE))
  obtain ⟨pLen, hpLen⟩ := hd_pt.polyBounded.exists_polynomial
  let isPref : List Bool → List Bool → Bool := fun y z =>
    decide (y.length ≤ z.length) && decide (z.take y.length = y)
  have hisPref (y z : List Bool) : isPref y z = true ↔ y <+: z := by
    simp only [isPref, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, htake⟩
      exact ⟨z.drop y.length, by conv_rhs => rw [← List.take_append_drop y.length z]; rw [htake]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨by simp, List.take_left⟩
  let Vyes : List Bool × List Bool → Bool := fun uw =>
    let xy := E.decode uw.1
    let d := p.eval xy.1.length
    decide (encPair encBits encBits xy = uw.1) &&
      !((uw.2.drop d).any fun b => b) &&
      V (xy.1, uw.2.take d) &&
      isPref xy.2 (output (out (xy.1, uw.2.take d)))
  let Vno : List Bool × List Bool → Bool := fun uw =>
    let xy := E.decode uw.1
    let d := p.eval xy.1.length
    if encPair encBits encBits xy = uw.1 then
      !((uw.2.drop d).any fun b => b) &&
        V (xy.1, uw.2.take d) &&
        !(isPref xy.2 (output (out (xy.1, uw.2.take d))))
    else
      !(uw.2.any fun b => b)
  have hcomp : ComputableInPolyTime Vyes (encPair encBits encBits) encBool ∧
      ComputableInPolyTime Vno (encPair encBits encBits) encBool := by
    let E0 := encPair encBits encBits
    have hu := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hxy := hE.comp hu
    have hx := (ComputableInPolyTime.fst encBits encBits).comp hxy
    have hy := (ComputableInPolyTime.snd encBits encBits).comp hxy
    have hre : ComputableInPolyTime (fun uw : List Bool × List Bool =>
        encPair encBits encBits (E.decode uw.1)) E0 encBits :=
      ComputableInPolyTime.encoding_comp hxy
    have hvalid := ComputableInPolyTime.decide_eq' hre hu
    have hd := hd_pt.comp hu
    have hwt := ComputableInPolyTime.bitsTakeWithInput hw hd
    have hwd := ComputableInPolyTime.bitsDropWithInput hw hd
    have htail0 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hwd
        (ComputableInPolyTime.snd E0 encBool))
    have hall0 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hw
        (ComputableInPolyTime.snd E0 encBool))
    have hV' := hV.comp (hx.prod hwt)
    have hout' : ComputableInPolyTime (fun uw : List Bool × List Bool =>
        output (out ((E.decode uw.1).1, uw.2.take (p.eval (E.decode uw.1).1.length))))
        E0 encBits :=
      ComputableInPolyTime.encoding_comp (hout.comp (hx.prod hwt))
    have hyl := (ComputableInPolyTime.length encBool (encL := encBits)).comp hy
    have hzl := (ComputableInPolyTime.length encBool (encL := encBits)).comp hout'
    have hpref : ComputableInPolyTime (fun uw : List Bool × List Bool =>
        isPref (E.decode uw.1).2
          (output (out ((E.decode uw.1).1, uw.2.take (p.eval (E.decode uw.1).1.length)))))
        E0 encBool :=
      ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le' hyl hzl)
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.bitsTakeWithInput hout' hyl) hy)
    refine ⟨ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hvalid htail0) hV')
        hpref, ?_⟩
    have hno := hvalid.ite'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' htail0 hV')
        (ComputableInPolyTime.bool_not.comp hpref))
      hall0
    convert hno using 1
    funext uw; dsimp only [Vno]; split_ifs <;> simp_all
  refine ⟨pLen, Vyes, Vno, hcomp.1, hcomp.2, ?_, ?_, ?_⟩
  · -- `u ∈ pregraph ↔ 0 < acceptCount Vyes u (pLen.eval u.length)`
    intro u
    set D := pLen.eval u.length
    set d := p.eval (E.decode u).1.length
    have hdle : d ≤ D := hpLen u
    unfold acceptCount
    rw [Finset.card_pos]
    constructor
    · rintro ⟨x, y, rfl, hpref⟩
      have hdec : E.decode (encPair encBits encBits (x, y)) = (x, y) := E.decode_enc (x, y)
      obtain ⟨w₀, hVw₀⟩ := (hspec x).1
      have hd_eq : d = p.eval x.length := by simp only [d, hdec]
      let wl := List.ofFn w₀ ++ List.replicate (D - d) false
      have hwl : wl.length = D := by simp [wl]; omega
      let w : BitString D := fun i => wl[i.val]'(by omega)
      have hw : List.ofFn w = wl := by
        apply List.ext_getElem (by simp [hwl]); intro i hi _; simp [w]
      have htake : wl.take (p.eval x.length) = List.ofFn w₀ := List.take_left' List.length_ofFn
      have hdrop : wl.drop (p.eval x.length) = List.replicate (D - d) false :=
        List.drop_left' List.length_ofFn
      refine ⟨w, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [Vyes]
      rw [hdec]
      simp only [decide_true, Bool.true_and, hw, htake, hdrop, List.any_replicate, ite_self,
        Bool.not_false, hVw₀, (hspec x).2 w₀ hVw₀, (hisPref y (output (f x))).mpr hpref]
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vyes, Bool.and_eq_true,
        decide_eq_true_eq] at hw
      rcases hw with ⟨⟨⟨heq, _⟩, hVw⟩, hpref⟩
      let w₀ : BitString d := fun i => w ⟨i.val, by omega⟩
      have hw₀ : List.ofFn w₀ = (List.ofFn w).take d := by
        apply List.ext_getElem (by simp; omega); intro i hi _; simp [w₀]
      rw [← hw₀] at hVw hpref
      have hout_eq := (hspec (E.decode u).1).2 w₀ hVw
      rw [hout_eq, hisPref] at hpref
      exact ⟨(E.decode u).1, (E.decode u).2, heq.symm, hpref⟩
  · -- `u ∉ pregraph ↔ 0 < acceptCount Vno u (pLen.eval u.length)`
    intro u
    set D := pLen.eval u.length
    set d := p.eval (E.decode u).1.length
    have hdle : d ≤ D := hpLen u
    unfold acceptCount
    rw [Finset.card_pos]
    by_cases hvalid : encPair encBits encBits (E.decode u) = u
    · constructor
      · intro hnot
        have hnotpref : ¬ ((E.decode u).2 <+: output (f (E.decode u).1)) :=
          fun hp => hnot ⟨(E.decode u).1, (E.decode u).2, hvalid.symm, hp⟩
        obtain ⟨w₀, hVw₀⟩ := (hspec (E.decode u).1).1
        let wl := List.ofFn w₀ ++ List.replicate (D - d) false
        have hwl : wl.length = D := by simp [wl]; omega
        let w : BitString D := fun i => wl[i.val]'(by omega)
        have hw : List.ofFn w = wl := by
          apply List.ext_getElem (by simp [hwl]); intro i hi _; simp [w]
        have htake : wl.take (p.eval (E.decode u).1.length) = List.ofFn w₀ :=
          List.take_left' List.length_ofFn
        have hdrop : wl.drop (p.eval (E.decode u).1.length) = List.replicate (D - d) false :=
          List.drop_left' List.length_ofFn
        refine ⟨w, ?_⟩
        have hpf : isPref (E.decode u).2 (output (f (E.decode u).1)) = false := by
          cases h : isPref (E.decode u).2 (output (f (E.decode u).1))
          · rfl
          · exact absurd ((hisPref _ _).mp h) hnotpref
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [Vno]
        simp only [hvalid, ↓reduceIte, hw, htake, hdrop, List.any_replicate, ite_self,
          Bool.not_false, Bool.true_and, hVw₀, (hspec (E.decode u).1).2 w₀ hVw₀, hpf]
      · rintro ⟨w, hw⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vno, hvalid, ↓reduceIte,
          Bool.and_eq_true, Bool.not_eq_true'] at hw
        rcases hw with ⟨⟨_, hVw⟩, hpf⟩
        let w₀ : BitString d := fun i => w ⟨i.val, by omega⟩
        have hw₀ : List.ofFn w₀ = (List.ofFn w).take d := by
          apply List.ext_getElem (by simp; omega); intro i hi _; simp [w₀]
        rw [← hw₀] at hVw hpf
        rw [(hspec (E.decode u).1).2 w₀ hVw] at hpf
        obtain ⟨x, y, heq, hpref⟩ := hmem
        have hxy : E.decode u = (x, y) := by rw [heq, E.decode_enc]
        rw [hxy] at hpf
        have hpt := (hisPref y (output (f x))).mpr hpref
        rw [hpt] at hpf; cases hpf
    · constructor
      · intro _
        refine ⟨fun _ => false, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vno, hvalid, ↓reduceIte]
        have : (List.ofFn fun _ : Fin D => false) = List.replicate D false := by
          apply List.ext_getElem (by simp); intro i hi _; simp
        simp [this]
      · intro _ hmem
        obtain ⟨x, y, heq, _⟩ := hmem
        apply hvalid
        rw [heq, E.decode_enc]
  · -- Unambiguity (`≤ 1` witnesses for both `Vyes` and `Vno`)
    intro huniq
    have hcard_le_one (u : List Bool) (P : BitString (pLen.eval u.length) → Prop)
        [DecidablePred P] (hsub : ∀ w₁ w₂, P w₁ → P w₂ → w₁ = w₂) :
        (Finset.univ.filter P).card ≤ 1 :=
      Finset.card_le_one.mpr fun w₁ h1 w₂ h2 =>
        hsub w₁ w₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hEq_of_V (u : List Bool) (w₁ w₂ : BitString (pLen.eval u.length))
        (ht1 : (!(((List.ofFn w₁).drop (p.eval (E.decode u).1.length)).any fun b => b)) = true)
        (ht2 : (!(((List.ofFn w₂).drop (p.eval (E.decode u).1.length)).any fun b => b)) = true)
        (hv1 : V ((E.decode u).1, (List.ofFn w₁).take (p.eval (E.decode u).1.length)) = true)
        (hv2 : V ((E.decode u).1, (List.ofFn w₂).take (p.eval (E.decode u).1.length)) = true) :
        w₁ = w₂ := by
      have hdle : p.eval (E.decode u).1.length ≤ pLen.eval u.length := hpLen u
      let u₁ : BitString (p.eval (E.decode u).1.length) := fun i => w₁ ⟨i.val, by omega⟩
      let u₂ : BitString (p.eval (E.decode u).1.length) := fun i => w₂ ⟨i.val, by omega⟩
      have hu1 : List.ofFn u₁ = (List.ofFn w₁).take (p.eval (E.decode u).1.length) := by
        apply List.ext_getElem (by simp; omega); intro i hi _; simp [u₁]
      have hu2 : List.ofFn u₂ = (List.ofFn w₂).take (p.eval (E.decode u).1.length) := by
        apply List.ext_getElem (by simp; omega); intro i hi _; simp [u₂]
      rw [← hu1] at hv1; rw [← hu2] at hv2
      have heq_u : u₁ = u₂ := (huniq (E.decode u).1).unique hv1 hv2
      funext i
      by_cases hi : i.val < p.eval (E.decode u).1.length
      · exact congrFun heq_u ⟨i.val, hi⟩
      · have hall (w : BitString (pLen.eval u.length))
            (ht : (!(((List.ofFn w).drop (p.eval (E.decode u).1.length)).any fun b => b)) = true) :
            w i = false := by
          simp only [Bool.not_eq_true', List.any_eq_false] at ht
          have hmem : w i ∈ (List.ofFn w).drop (p.eval (E.decode u).1.length) := by
            have hidx : i.val - p.eval (E.decode u).1.length <
                ((List.ofFn w).drop (p.eval (E.decode u).1.length)).length := by
              rw [List.length_drop, List.length_ofFn]; omega
            have hget : ((List.ofFn w).drop (p.eval (E.decode u).1.length))[
                i.val - p.eval (E.decode u).1.length]'hidx = w i := by
              rw [List.getElem_drop, List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp; omega
            rw [← hget]; exact List.getElem_mem hidx
          exact Bool.eq_false_iff.mpr (ht (w i) hmem)
        rw [hall w₁ ht1, hall w₂ ht2]
    refine ⟨fun u => hcard_le_one u _ fun w₁ w₂ h1 h2 => ?_,
      fun u => hcard_le_one u _ fun w₁ w₂ h1 h2 => ?_⟩
    · simp only [Vyes, Bool.and_eq_true] at h1 h2
      exact hEq_of_V u w₁ w₂ h1.1.1.2 h2.1.1.2 h1.1.2 h2.1.2
    · by_cases hvalid : encPair encBits encBits (E.decode u) = u
      · simp only [Vno, hvalid, ↓reduceIte, Bool.and_eq_true] at h1 h2
        exact hEq_of_V u w₁ w₂ h1.1.1 h2.1.1 h1.1.2 h2.1.2
      · simp only [Vno, hvalid, ↓reduceIte, Bool.not_eq_true', List.any_eq_false] at h1 h2
        funext i
        have h1i : w₁ i = false := Bool.eq_false_iff.mpr (h1 (w₁ i) (by simp))
        have h2i : w₂ i = false := Bool.eq_false_iff.mpr (h2 (w₂ i) (by simp))
        rw [h1i, h2i]

/-- Helper: any function in `FP^A` whose oracle `A` has `#P` certificate counts `(fYes, fNo)`
lies in `NPSV_t`, and if `fYes, fNo ≤ 1`, it lies in `UPSV_t`. -/
private theorem mem_NPSVt_UPSVt_of_oracle_certs {A : Set (List Bool)}
    {f : List Bool → β} (D : Decoder output)
    (hf : ComputableInPolyTimeWithOracle A f encBits output)
    {fYes fNo : List Bool → ℕ} (hYes : fYes ∈ SharpP encBits) (hNo : fNo ∈ SharpP encBits)
    (hYes_iff : ∀ q, q ∈ A ↔ 0 < fYes q) (hNo_iff : ∀ q, q ∉ A ↔ 0 < fNo q) :
    f ∈ NPSVt encBits output ∧
      ((∀ q, fYes q ≤ 1) → (∀ q, fNo q ≤ 1) → f ∈ UPSVt encBits output) := by
  classical
  obtain ⟨k, m, machine, p, hreplay⟩ := hf.exists_replayOutput
  simp only [encBits_apply] at hreplay
  have hR_mem : replayPathCount machine id fYes fNo ∈ SharpP (encPair encBits encBits) :=
    replayPathCount_mem_SharpP machine ComputableInPolyTime.id' hYes hNo
  obtain ⟨qCert, Vcert, hVcert, hRcount⟩ := mem_SharpP.mp hR_mem
  let qBound : Polynomial ℕ := qCert.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)
  let V : List Bool × List Bool → Bool := fun xw =>
    let ans := xw.2.take (p.eval xw.1.length)
    let cert := xw.2.drop (p.eval xw.1.length)
    let d := qCert.eval (encPair encBits encBits (xw.1, ans)).length
    Vcert ((xw.1, ans), cert.take d) && !((cert.drop d).any fun b => b)
  let out : List Bool × List Bool → β := fun xw =>
    D.decode (machine.replayOutput xw.1 (xw.2.take (p.eval xw.1.length)))
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    let E0 := encPair encBits encBits
    have hx := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hp := ((ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.encoding_length encBits)).comp hx
    have hans := ComputableInPolyTime.bitsTakeWithInput hw hp
    have hcert := ComputableInPolyTime.bitsDropWithInput hw hp
    have hxa := hx.prod hans
    have hd := (ComputableInPolyTime.unary_eval qCert).comp
      ((ComputableInPolyTime.encoding_length E0).comp hxa)
    exact ComputableInPolyTime.bool_and'
      (hVcert.comp (hxa.prod (ComputableInPolyTime.bitsTakeWithInput hcert hd)))
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b)
          (ComputableInPolyTime.bitsDropWithInput hcert hd)
          (ComputableInPolyTime.snd E0 encBool)))
  have hout : ComputableInPolyTime out (encPair encBits encBits) output := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hp := ((ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.encoding_length encBits)).comp hx
    exact D.computableInPolyTime.comp
      (machine.computableInPolyTime_replayOutput.comp
        (hx.prod (ComputableInPolyTime.bitsTakeWithInput hw hp)))
  have hpos_iff (x ans : List Bool) :
      0 < replayPathCount machine id fYes fNo (x, ans) ↔
        ans = machine.oracleReplies (fun q => decide (q ∈ A)) ans.length x :=
    replayPathCount_pos_iff machine id
      (g := fun q => decide (q ∈ A))
      (fun q => by simpa using hYes_iff q)
      (fun q => by simpa using hNo_iff q) x ans
  have hbound (x ans : List Bool) (hlen : ans.length = p.eval x.length) :
      qCert.eval (encPair encBits encBits (x, ans)).length ≤ qBound.eval x.length := by
    have hpair : (encPair encBits encBits (x, ans)).length ≤
        (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2).eval x.length := by
      simp only [length_encPair, encBits_apply, hlen, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; omega
    simpa [qBound, Polynomial.eval_comp] using poly_eval_mono qCert hpair
  have hex (x : List Bool) :
      ∃ w : BitString ((p + qBound).eval x.length), V (x, List.ofFn w) = true := by
    set P := p.eval x.length
    set Q := qBound.eval x.length
    have hPQ : (p + qBound).eval x.length = P + Q := by simp [P, Q]
    let ans₀ := machine.oracleReplies (fun q => decide (q ∈ A)) P x
    have hans₀ : ans₀.length = P := machine.length_oracleReplies _ _ _
    have hpos : 0 < replayPathCount machine id fYes fNo (x, ans₀) :=
      (hpos_iff x ans₀).mpr (by rw [hans₀])
    rw [hRcount (x, ans₀)] at hpos
    set d := qCert.eval (encPair encBits encBits (x, ans₀)).length
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₀
    have hdle : d ≤ Q := hbound x ans₀ hans₀
    let wl := ans₀ ++ List.ofFn c₀ ++ List.replicate (Q - d) false
    have hwl : wl.length = (p + qBound).eval x.length := by simp [wl, hans₀, hPQ]; omega
    let w : BitString ((p + qBound).eval x.length) := fun i => wl[i.val]'(by omega)
    have hw : List.ofFn w = wl := by
      apply List.ext_getElem (by simp [hwl]); intro i hi _; simp [w]
    have htakeP : wl.take P = ans₀ := by
      simp only [wl, List.append_assoc]; exact List.take_left' hans₀
    have hdropP : wl.drop P = List.ofFn c₀ ++ List.replicate (Q - d) false := by
      simp only [wl, List.append_assoc]; exact List.drop_left' hans₀
    have htakeD : (wl.drop P).take d = List.ofFn c₀ := by
      rw [hdropP]; exact List.take_left' List.length_ofFn
    have hdropD : (wl.drop P).drop d = List.replicate (Q - d) false := by
      rw [hdropP]; exact List.drop_left' List.length_ofFn
    refine ⟨w, ?_⟩
    dsimp only [V]
    rw [hw, show p.eval x.length = P from rfl, htakeP,
      show qCert.eval (encPair encBits encBits (x, ans₀)).length = d from rfl,
      htakeD, hdropD]
    simp only [hc₀, List.any_replicate, ite_self, Bool.not_false, Bool.and_self]
  have hsound (x : List Bool) (w : BitString ((p + qBound).eval x.length))
      (hVw : V (x, List.ofFn w) = true) :
      (List.ofFn w).take (p.eval x.length) =
        machine.oracleReplies (fun q => decide (q ∈ A)) (p.eval x.length) x ∧
      out (x, List.ofFn w) = f x := by
    set P := p.eval x.length
    set Q := qBound.eval x.length
    have hPQ : (p + qBound).eval x.length = P + Q := by simp [P, Q]
    set ans := (List.ofFn w).take P
    have hans_len : ans.length = P := by rw [List.length_take, List.length_ofFn, hPQ]; omega
    set d := qCert.eval (encPair encBits encBits (x, ans)).length
    have hdle : d ≤ Q := hbound x ans hans_len
    simp only [V, Bool.and_eq_true] at hVw
    let c : BitString d := fun i => w ⟨P + i.val, by omega⟩
    have hc : List.ofFn c = ((List.ofFn w).drop P).take d := by
      apply List.ext_getElem (by simp [hPQ]; omega)
      intro i hi _; rw [List.getElem_ofFn]; simp [c]
    have hpos : 0 < replayPathCount machine id fYes fNo (x, ans) := by
      rw [hRcount (x, ans)]
      unfold acceptCount
      have h1 : Vcert ((x, ans), List.ofFn c) = true := by
        have hw1 := hVw.1
        rw [show p.eval x.length = P from rfl, show (List.ofFn w).take P = ans from rfl,
          show qCert.eval (encPair encBits encBits (x, ans)).length = d from rfl, ← hc] at hw1
        exact hw1
      exact Finset.card_pos.mpr
        ⟨c, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1⟩
    have hans_eq : ans = machine.oracleReplies (fun q => decide (q ∈ A)) P x := by
      have := (hpos_iff x ans).mp hpos
      rwa [hans_len] at this
    refine ⟨hans_eq, ?_⟩
    dsimp only [out]
    rw [show (List.ofFn w).take (p.eval x.length) = ans from rfl, hans_eq,
      show P = p.eval x.length from rfl, hreplay x, D.decode_enc]
  refine ⟨⟨p + qBound, V, out, hV, hout, fun x => by
      simp only [encBits_apply]
      exact ⟨hex x, fun w hVw => (hsound x w hVw).2⟩⟩,
    fun hYes1 hNo1 =>
      ⟨p + qBound, V, out, hV, hout, fun x => by
        simp only [encBits_apply]
        refine ⟨?_, fun w hVw => (hsound x w hVw).2⟩
        obtain ⟨w₀, hVw₀⟩ := hex x
        refine ⟨w₀, hVw₀, fun w hVw => ?_⟩
        set P := p.eval x.length
        set Q := qBound.eval x.length
        have hPQ : (p + qBound).eval x.length = P + Q := by simp [P, Q]
        have hans_eq : (List.ofFn w).take P = (List.ofFn w₀).take P := by
          rw [(hsound x w hVw).1, (hsound x w₀ hVw₀).1]
        set ans := (List.ofFn w₀).take P
        have hans_len : ans.length = P := by rw [List.length_take, List.length_ofFn, hPQ]; omega
        set d := qCert.eval (encPair encBits encBits (x, ans)).length
        have hdle : d ≤ Q := hbound x ans hans_len
        simp only [V, Bool.and_eq_true] at hVw hVw₀
        let c : BitString d := fun i => w ⟨P + i.val, by omega⟩
        let c₀ : BitString d := fun i => w₀ ⟨P + i.val, by omega⟩
        have hc : List.ofFn c = ((List.ofFn w).drop P).take d := by
          apply List.ext_getElem (by simp [hPQ]; omega)
          intro i hi _; rw [List.getElem_ofFn]; simp [c]
        have hc₀ : List.ofFn c₀ = ((List.ofFn w₀).drop P).take d := by
          apply List.ext_getElem (by simp [hPQ]; omega)
          intro i hi _; rw [List.getElem_ofFn]; simp [c₀]
        have hle1 : acceptCount Vcert (x, ans) d ≤ 1 := by
          rw [← hRcount (x, ans)]
          exact replayPathCount_le_one machine id hYes1 hNo1 (x, ans)
        unfold acceptCount at hle1
        have h1 : Vcert ((x, ans), List.ofFn c) = true := by
          have hw1 := hVw.1
          rw [show p.eval x.length = P from rfl, hans_eq,
            show qCert.eval (encPair encBits encBits (x, ans)).length = d from rfl, ← hc] at hw1
          exact hw1
        have h2 : Vcert ((x, ans), List.ofFn c₀) = true := by
          have hw2 := hVw₀.1
          rw [show p.eval x.length = P from rfl,
            show qCert.eval (encPair encBits encBits (x, ans)).length = d from rfl, ← hc₀] at hw2
          exact hw2
        have hc_eq : c = c₀ := Finset.card_le_one.mp hle1 c
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h1) c₀
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h2)
        funext i
        by_cases hi1 : i.val < P
        · have hget := congrArg (fun l => l[i.val]?) hans_eq
          rw [List.getElem?_take_of_lt hi1, List.getElem?_take_of_lt hi1,
            List.getElem?_ofFn, List.getElem?_ofFn] at hget
          simpa only [i.isLt, ↓reduceDIte, Option.some.injEq] using hget
        · by_cases hi2 : i.val < P + d
          · have hci := congrFun hc_eq ⟨i.val - P, by omega⟩
            dsimp only [c, c₀] at hci
            have hidx : (⟨P + (i.val - P), by omega⟩ : Fin ((p + qBound).eval x.length)) = i :=
              Fin.ext (by dsimp; omega)
            rwa [hidx] at hci
          · have htail (u : BitString ((p + qBound).eval x.length))
                (ht : (!((((List.ofFn u).drop P).drop d).any fun b => b)) = true) :
                u i = false := by
              simp only [Bool.not_eq_true', List.any_eq_false] at ht
              have hidx : i.val - P - d < (((List.ofFn u).drop P).drop d).length := by
                simp [hPQ]; omega
              have hget : (((List.ofFn u).drop P).drop d)[i.val - P - d]'hidx = u i := by
                rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn]
                congr 1; apply Fin.ext; dsimp; omega
              exact Bool.eq_false_iff.mpr (ht (u i) (by rw [← hget]; exact List.getElem_mem hidx))
            have ht1 : (!((((List.ofFn w).drop P).drop d).any fun b => b)) = true := by
              have hw2 := hVw.2
              rwa [show p.eval x.length = P from rfl, hans_eq] at hw2
            have ht2 : (!((((List.ofFn w₀).drop P).drop d).any fun b => b)) = true := by
              have hw2 := hVw₀.2
              rwa [show p.eval x.length = P from rfl] at hw2
            rw [htail w ht1, htail w₀ ht2]⟩⟩

/-- **Proposition 2.6(1)** (`[sel94]`): `NPSV_t = FP^{NP ∩ coNP}` (decoded output). -/
theorem NPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_NP_inter_coNP (D : Decoder output) :
    NPSVt encBits output =
      ⋃ A ∈ NP encBits ∩ coNP encBits,
        { f : List Bool → β | ComputableInPolyTimeWithOracle A f encBits output } := by
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨p, V, out, hV, hout, hspec⟩ := hf
    have hbd := NPSVt.polyBoundedLength ⟨p, V, out, hV, hout, hspec⟩
    obtain ⟨pLen, Vyes, Vno, hVyes, hVno, hyes, hno, _⟩ :=
      pregraph_verifiers_of_NPSVt hV hout hspec
    have hNP : pregraph output f ∈ NP encBits :=
      mem_NP_iff_exists_SharpP.mpr ⟨_, mem_SharpP.mpr ⟨pLen, Vyes, hVyes, fun _ => rfl⟩, hyes⟩
    have hcoNP : pregraph output f ∈ coNP encBits :=
      mem_NP_iff_exists_SharpP.mpr ⟨_, mem_SharpP.mpr ⟨pLen, Vno, hVno, fun _ => rfl⟩, hno⟩
    exact Set.mem_iUnion₂.mpr ⟨pregraph output f, ⟨hNP, hcoNP⟩,
      computableInPolyTimeWithOracle_of_pregraph D hbd⟩
  · intro f hf
    obtain ⟨A, ⟨hNP, hcoNP⟩, hfA⟩ := Set.mem_iUnion₂.mp hf
    obtain ⟨fYes, hfYes, hYes_iff⟩ := mem_NP_iff_exists_SharpP.mp hNP
    obtain ⟨fNo, hfNo, hNo_iff⟩ := mem_NP_iff_exists_SharpP.mp hcoNP
    exact (mem_NPSVt_UPSVt_of_oracle_certs D hfA hfYes hfNo hYes_iff hNo_iff).1

/-- **Proposition 2.6(2)** (`[hem06]`): `UPSV_t = FP^{UP ∩ coUP}` (decoded output). -/
theorem UPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_UP_inter_coUP (D : Decoder output) :
    UPSVt encBits output =
      ⋃ A ∈ UP encBits ∩ coUP encBits,
        { f : List Bool → β | ComputableInPolyTimeWithOracle A f encBits output } := by
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨p, V, out, hV, hout, hspec⟩ := hf
    have hbd := UPSVt.polyBoundedLength ⟨p, V, out, hV, hout, hspec⟩
    obtain ⟨pLen, Vyes, Vno, hVyes, hVno, hyes, hno, huniq⟩ :=
      pregraph_verifiers_of_NPSVt hV hout (fun x => ⟨(hspec x).1.exists, (hspec x).2⟩)
    obtain ⟨hyle, hnle⟩ := huniq (fun x => (hspec x).1)
    have hUP : pregraph output f ∈ UP encBits :=
      mem_UP.mpr ⟨pLen, Vyes, hVyes, fun u => by simpa only [encBits_apply] using hyle u,
        fun u => by simp only [encBits_apply]; rw [hyes u]; have := hyle u; omega⟩
    have hcoUP : pregraph output f ∈ coUP encBits :=
      mem_UP.mpr ⟨pLen, Vno, hVno, fun u => by simpa only [encBits_apply] using hnle u,
        fun u => by simp only [encBits_apply]; rw [Set.mem_compl_iff, hno u]; have := hnle u; omega⟩
    exact Set.mem_iUnion₂.mpr ⟨pregraph output f, ⟨hUP, hcoUP⟩,
      computableInPolyTimeWithOracle_of_pregraph D hbd⟩
  · intro f hf
    obtain ⟨A, ⟨hUP, hcoUP⟩, hfA⟩ := Set.mem_iUnion₂.mp hf
    obtain ⟨fYes, hfYes, hYes1, hYes_iff⟩ := hUP
    obtain ⟨fNo, hfNo, hNo1, hNo_iff⟩ := hcoUP
    exact (mem_NPSVt_UPSVt_of_oracle_certs D hfA hfYes hfNo
      (fun q => by rw [hYes_iff q]; have := hYes1 q; omega)
      (fun q => by rw [← Set.mem_compl_iff, hNo_iff q]; have := hNo1 q; omega)).2 hYes1 hNo1

/-- **Proposition 2.6 (`npsv-fp`)** for `FP` (`ℤ`-valued functions). -/
theorem NPSVt_eq_iUnion_FPWithOracle :
    NPSVt encBits encIntBin = ⋃ A ∈ NP encBits ∩ coNP encBits, FPWithOracle A encBits :=
  NPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_NP_inter_coNP Decoder.intBin

theorem UPSVt_eq_iUnion_FPWithOracle :
    UPSVt encBits encIntBin = ⋃ A ∈ UP encBits ∩ coUP encBits, FPWithOracle A encBits :=
  UPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_UP_inter_coUP Decoder.intBin

/-- **Proposition 2.6 (`npsv-fp`)** for `FP_+` (`ℕ`-valued functions, Sections 4–5). -/
theorem NPSVt_eq_iUnion_FPPosWithOracle :
    NPSVt encBits encNat = ⋃ A ∈ NP encBits ∩ coNP encBits, FPPosWithOracle A encBits :=
  NPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_NP_inter_coNP Decoder.nat

theorem UPSVt_eq_iUnion_FPPosWithOracle :
    UPSVt encBits encNat = ⋃ A ∈ UP encBits ∩ coUP encBits, FPPosWithOracle A encBits :=
  UPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_UP_inter_coUP Decoder.nat

/-! ### Definition 3.1 and Theorems 3.1–3.2: Low Languages and Low Functions -/

/-- **Definition 3.1(1)**: `Low(C)` is the class of all languages `L` such that `C^L = C`. -/
@[expose] def LowLang {γ : Type} (C : Set (List Bool) → Set γ) (C0 : Set γ) :
    Set (Set (List Bool)) :=
  { L | C L = C0 }

/-- **Definition 3.1(2)**: `Low_f(C)` is the class of all polynomially length-bounded functions
`g` such that `C^g = C` (per the paper's standing polynomial-output-length assumption for
Theorem 3.2). -/
@[expose] def LowFunc {γ : Type} (outG : β ↪ List Bool) (C : (List Bool → β) → Set γ)
    (C0 : Set γ) : Set (List Bool → β) :=
  { g | PolyBoundedLength outG g ∧ C g = C0 }

/-- **Theorem 3.1** (all five parts):
1. `Low(#P) = UP ∩ coUP` (`[li93]`),
2. `Low(GapP) = SPP` (`[fen94]`),
3. `Low(GapP_+) = SPP` (`[fen94]`),
4. `Low(SpanP) = NP ∩ coNP` (`[tor88]`),
5. `Low(TotP) = P`. -/
theorem LowLang_counting_classes :
    LowLang (fun A => SharpPWithOracle A encBits) (SharpP encBits) = UP encBits ∩ coUP encBits ∧
    LowLang (fun A => GapPWithOracle A encBits) (GapP encBits) = SPP encBits ∧
    LowLang (fun A => GapPPosWithOracle A encBits) (GapPPos encBits) = SPP encBits ∧
    LowLang (fun A => SpanPWithOracle A encBits) (SpanP encBits) = NP encBits ∩ coNP encBits ∧
    LowLang (fun A => TotPWithOracle A encBits) (TotP encBits) = P encBits := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext A; exact SharpPWithOracle_eq_SharpP_iff
  · ext A; exact GapPWithOracle_eq_GapP_iff
  · ext A; exact GapPPosWithOracle_eq_GapPPos_iff
  · ext A; exact SpanPWithOracle_eq_SpanP_iff
  · ext A; exact TotPWithOracle_eq_TotP_iff

/-- Generic transfer from language lowness `Low(C) = L` to function lowness `Low_f(C) = FP^L` via
`pregraph`. -/
private theorem LowFunc_eq_iUnion_of_pregraph {γ : Type} {outG : β ↪ List Bool}
    (D : Decoder outG) (CL : Set (List Bool) → Set γ) (CF : (List Bool → β) → Set γ)
    (C0 : Set γ) (L : Set (Set (List Bool)))
    (hLowL : ∀ A, CL A = C0 ↔ A ∈ L)
    (hMonoL : ∀ A, C0 ⊆ CL A)
    (hMonoF : ∀ g, C0 ⊆ CF g)
    (hPre : ∀ g, PolyBoundedLength outG g → CL (pregraph outG g) ⊆ CF g)
    (hSubst : ∀ A g, ComputableInPolyTimeWithOracle A g encBits outG → CF g ⊆ CL A) :
    LowFunc outG CF C0 =
      ⋃ A ∈ L, { g : List Bool → β | ComputableInPolyTimeWithOracle A g encBits outG } := by
  ext g
  simp only [LowFunc, Set.mem_ofPred_eq, Set.mem_iUnion₂]
  constructor
  · rintro ⟨hbd, hEq⟩
    have hpre_eq : CL (pregraph outG g) = C0 :=
      Set.Subset.antisymm ((hPre g hbd).trans_eq hEq) (hMonoL _)
    exact ⟨pregraph outG g, (hLowL _).mp hpre_eq, computableInPolyTimeWithOracle_of_pregraph D hbd⟩
  · rintro ⟨A, hA, hgA⟩
    refine ⟨hgA.polyBounded_length.exists_polynomial, Set.Subset.antisymm ?_ (hMonoF g)⟩
    exact (hSubst A g hgA).trans_eq ((hLowL A).mpr hA)

/-- **Theorem 3.2 (`low-functions`)** (polymorphic in decoded output encoding `outG`, specialized
below to `ℤ`-valued functions `encIntBin`):
1. `Low_f(#P) = UPSV_t`,
2. `Low_f(GapP) = FP^SPP`,
3. `Low_f(GapP_+) = FP^SPP`,
4. `Low_f(TotP) = FP`,
5. `Low_f(SpanP) = NPSV_t`. -/
theorem LowFunc_counting_classes_decoder {outG : β ↪ List Bool} (D : Decoder outG) :
    LowFunc outG (fun g => SharpPWithFuncOracle outG g encBits) (SharpP encBits) =
      UPSVt encBits outG ∧
    LowFunc outG (fun g => GapPWithFuncOracle outG g encBits) (GapP encBits) =
      (⋃ A ∈ SPP encBits, { g | ComputableInPolyTimeWithOracle A g encBits outG }) ∧
    LowFunc outG (fun g => GapPPosWithFuncOracle outG g encBits) (GapPPos encBits) =
      (⋃ A ∈ SPP encBits, { g | ComputableInPolyTimeWithOracle A g encBits outG }) ∧
    LowFunc outG (fun g => TotPWithFuncOracle outG g encBits) (TotP encBits) =
      { g | ComputableInPolyTime g encBits outG } ∧
    LowFunc outG (fun g => SpanPWithFuncOracle outG g encBits) (SpanP encBits) =
      NPSVt encBits outG := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [UPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_UP_inter_coUP D]
    exact LowFunc_eq_iUnion_of_pregraph D
      (fun A => SharpPWithOracle A encBits) (fun g => SharpPWithFuncOracle outG g encBits)
      (SharpP encBits) (UP encBits ∩ coUP encBits)
      (fun _ => SharpPWithOracle_eq_SharpP_iff)
      (fun A => SharpP_subset_SharpPWithOracle A encBits)
      (fun g => SharpP_subset_SharpPWithFuncOracle outG g encBits)
      (fun g hbd => SharpPWithOracle_subset_SharpPWithFuncOracle_of_pregraph hbd encBits)
      (fun _ _ hg => SharpPWithFuncOracle_subset_SharpPWithOracle hg encBits)
  · exact LowFunc_eq_iUnion_of_pregraph D
      (fun A => GapPWithOracle A encBits) (fun g => GapPWithFuncOracle outG g encBits)
      (GapP encBits) (SPP encBits)
      (fun _ => GapPWithOracle_eq_GapP_iff)
      (fun A => GapP_subset_GapPWithOracle A encBits)
      (fun g => GapP_subset_GapPWithFuncOracle outG g encBits)
      (fun g hbd => GapPWithOracle_subset_GapPWithFuncOracle_of_pregraph hbd encBits)
      (fun _ _ hg => GapPWithFuncOracle_subset_GapPWithOracle hg encBits)
  · exact LowFunc_eq_iUnion_of_pregraph D
      (fun A => GapPPosWithOracle A encBits) (fun g => GapPPosWithFuncOracle outG g encBits)
      (GapPPos encBits) (SPP encBits)
      (fun _ => GapPPosWithOracle_eq_GapPPos_iff)
      (fun A _ hf => GapP_subset_GapPWithOracle A encBits hf)
      (fun g => GapPPos_subset_GapPPosWithFuncOracle outG g encBits)
      (fun g hbd => GapPPosWithOracle_subset_GapPPosWithFuncOracle_of_pregraph hbd encBits)
      (fun _ _ hg => GapPPosWithFuncOracle_subset_GapPPosWithOracle hg encBits)
  · ext g
    simp only [LowFunc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hbd, hEq⟩ => (TotPWithFuncOracle_eq_TotP_iff D hbd).mp hEq,
      fun hg => ⟨hg.polyBounded_length.exists_polynomial,
        (TotPWithFuncOracle_eq_TotP_iff D hg.polyBounded_length.exists_polynomial).mpr hg⟩⟩
  · rw [NPSVt_eq_iUnion_ComputableInPolyTimeWithOracle_NP_inter_coNP D]
    exact LowFunc_eq_iUnion_of_pregraph D
      (fun A => SpanPWithOracle A encBits) (fun g => SpanPWithFuncOracle outG g encBits)
      (SpanP encBits) (NP encBits ∩ coNP encBits)
      (fun _ => SpanPWithOracle_eq_SpanP_iff)
      (fun A => SpanP_subset_SpanPWithOracle A encBits)
      (fun g => SpanP_subset_SpanPWithFuncOracle outG g encBits)
      (fun g hbd => SpanPWithOracle_subset_SpanPWithFuncOracle (pregraph_mem_PWithFuncOracle hbd))
      (fun _ _ hg => SpanPWithFuncOracle_subset_SpanPWithOracle hg)

/-- **Theorem 3.2 (`low-functions`)** for integer-valued functions (`encIntBin`). -/
theorem LowFunc_counting_classes :
    LowFunc encIntBin (fun g => SharpPWithFuncOracle encIntBin g encBits) (SharpP encBits) =
      UPSVt encBits encIntBin ∧
    LowFunc encIntBin (fun g => GapPWithFuncOracle encIntBin g encBits) (GapP encBits) =
      (⋃ A ∈ SPP encBits, FPWithOracle A encBits) ∧
    LowFunc encIntBin (fun g => GapPPosWithFuncOracle encIntBin g encBits) (GapPPos encBits) =
      (⋃ A ∈ SPP encBits, FPWithOracle A encBits) ∧
    LowFunc encIntBin (fun g => TotPWithFuncOracle encIntBin g encBits) (TotP encBits) =
      FP encBits ∧
    LowFunc encIntBin (fun g => SpanPWithFuncOracle encIntBin g encBits) (SpanP encBits) =
      NPSVt encBits encIntBin :=
  LowFunc_counting_classes_decoder Decoder.intBin

/-! ### Section 4: Unconditional Inclusions and Propositions 4.1–4.4 -/

/-- `FP_+^A ⊆ #P^A` (and hence `⊆ GapP_+^A` and `⊆ SpanP^A`). -/
theorem FPPosWithOracle_subset_SharpPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    FPPosWithOracle A enc ⊆ SharpPWithOracle A enc :=
  fun _ hf => mem_SharpPWithOracle_of_polyTime hf

/-- `UPSV_t ⊆ #P` (Section 4 unconditional inclusion). -/
theorem UPSVt_subset_SharpP : UPSVt encBits encNat ⊆ SharpP encBits := by
  rw [UPSVt_eq_iUnion_FPPosWithOracle]
  intro f hf
  obtain ⟨A, ⟨hUP, hcoUP⟩, hfA⟩ := Set.mem_iUnion₂.mp hf
  rw [← SharpPWithOracle_eq_SharpP_of_mem_UP_of_mem_coUP hUP hcoUP encBits]
  exact FPPosWithOracle_subset_SharpPWithOracle A encBits hfA

/-- `UPSV_t ⊆ GapP_+` (Section 4 unconditional inclusion). -/
theorem UPSVt_subset_GapPPos : UPSVt encBits encNat ⊆ GapPPos encBits :=
  fun _ hf => SharpP.natCast_mem_GapP (UPSVt_subset_SharpP hf)

/-- `UPSV_t ⊆ SpanP` (Section 4 unconditional inclusion). -/
theorem UPSVt_subset_SpanP : UPSVt encBits encNat ⊆ SpanP encBits :=
  UPSVt_subset_SharpP.trans (SharpP_subset_SpanP encBits)

/-- `NPSV_t ⊆ SpanP` (Section 4 unconditional inclusion). -/
theorem NPSVt_subset_SpanP : NPSVt encBits encNat ⊆ SpanP encBits := by
  rw [NPSVt_eq_iUnion_FPPosWithOracle]
  intro f hf
  obtain ⟨A, ⟨hNP, hcoNP⟩, hfA⟩ := Set.mem_iUnion₂.mp hf
  rw [← SpanPWithOracle_eq_SpanP_of_mem_NP_of_mem_coNP hNP hcoNP encBits]
  obtain ⟨p, V, hV, hcount⟩ := FPPosWithOracle_subset_SharpPWithOracle A encBits hfA
  refine ⟨p, V, Prod.snd, hV,
    (ComputableInPolyTime.snd encBits encBits).computableInPolyTimeWithOracle A, fun x => ?_⟩
  dsimp only
  rw [Finset.card_image_of_injective _ List.ofFn_injective, hcount x]
  rfl

/-- `FP_+^A ⊆ GapP_+` for every `A ∈ SPP`. -/
theorem FPPosWithOracle_subset_GapPPos_of_mem_SPP {A : Set (List Bool)} (hA : A ∈ SPP encBits) :
    FPPosWithOracle A encBits ⊆ GapPPos encBits := by
  intro f hf
  have hmem : f ∈ GapPPosWithOracle A encBits :=
    SharpPWithOracle_subset_GapPPosWithOracle A encBits
      (FPPosWithOracle_subset_SharpPWithOracle A encBits hf)
  rwa [GapPPosWithOracle_eq_GapPPos_iff.mpr hA] at hmem

/-- Helper: the 0/1 indicator of a language `L` lies in `FP_+^L`. -/
theorem indicator_mem_FPPosWithOracle (L : Set (List Bool)) :
    (fun x : List Bool => @ite ℕ (x ∈ L) (Classical.propDecidable _) 1 0) ∈
      FPPosWithOracle L encBits := by
  classical
  have hq := computableInPolyTimeWithOracle_mem L
  have hmap : ComputableInPolyTime (fun b : Bool => if b then (1 : ℕ) else 0) encBool encNat :=
    ComputableInPolyTime.id'.ite' (.const 1) (.const 0)
  change ComputableInPolyTimeWithOracle L _ encBits encNat
  convert hq.map hmap using 1
  funext x; by_cases hx : x ∈ L <;> simp [hx]

/-- **Proposition 4.1 (`upsv-totp`)**: `UPSV_t ⊆ TotP` if and only if `P = UP ∩ coUP`. -/
theorem UPSVt_subset_TotP_iff :
    UPSVt encBits encNat ⊆ TotP encBits ↔ P encBits = UP encBits ∩ coUP encBits := by
  classical
  constructor
  · intro hSub
    apply Set.Subset.antisymm
    · intro L hP; exact ⟨P_subset_UP hP, P_subset_coUP hP⟩
    intro L hL
    have hind_upsv :
        (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈ UPSVt encBits encNat := by
      rw [UPSVt_eq_iUnion_FPPosWithOracle]
      exact Set.mem_iUnion₂.mpr ⟨L, hL, indicator_mem_FPPosWithOracle L⟩
    have hind_totp := hSub hind_upsv
    have hfp := TotP_polyBounded_mem_FPPos hind_totp ⟨1, fun x => by split_ifs <;> simp⟩
    refine ⟨fun x => decide ((if x ∈ L then (1 : ℕ) else 0) = 1),
      ComputableInPolyTime.decide_eq' hfp (.const 1), fun x => ?_⟩
    by_cases hx : x ∈ L <;> simp [hx]
  · intro hEq
    rw [UPSVt_eq_iUnion_FPPosWithOracle, ← hEq]
    intro f hf
    obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp hf
    exact FPPos_subset_TotP encBits (ComputableInPolyTimeWithOracle.computableInPolyTime hA hfA)

/-- **Proposition 4.2(1)**: `NPSV_t ⊆ TotP` if and only if `P = NP ∩ coNP`. -/
theorem NPSVt_subset_TotP_iff :
    NPSVt encBits encNat ⊆ TotP encBits ↔ P encBits = NP encBits ∩ coNP encBits := by
  classical
  constructor
  · intro hSub
    apply Set.Subset.antisymm
    · intro L hP; exact ⟨P_subset_NP hP, P_subset_coNP hP⟩
    intro L hL
    have hind_npsv :
        (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈ NPSVt encBits encNat := by
      rw [NPSVt_eq_iUnion_FPPosWithOracle]
      exact Set.mem_iUnion₂.mpr ⟨L, hL, indicator_mem_FPPosWithOracle L⟩
    have hind_totp := hSub hind_npsv
    have hfp := TotP_polyBounded_mem_FPPos hind_totp ⟨1, fun x => by split_ifs <;> simp⟩
    refine ⟨fun x => decide ((if x ∈ L then (1 : ℕ) else 0) = 1),
      ComputableInPolyTime.decide_eq' hfp (.const 1), fun x => ?_⟩
    by_cases hx : x ∈ L <;> simp [hx]
  · intro hEq
    rw [NPSVt_eq_iUnion_FPPosWithOracle, ← hEq]
    intro f hf
    obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp hf
    exact FPPos_subset_TotP encBits (ComputableInPolyTimeWithOracle.computableInPolyTime hA hfA)

/-- **Proposition 4.2(2)**: `NPSV_t ⊆ #P` if and only if `UP ∩ coUP = NP ∩ coNP`. -/
theorem NPSVt_subset_SharpP_iff :
    NPSVt encBits encNat ⊆ SharpP encBits ↔
      UP encBits ∩ coUP encBits = NP encBits ∩ coNP encBits := by
  classical
  constructor
  · intro hSub
    apply Set.Subset.antisymm
    · intro L h; exact ⟨UP_subset_NP h.1, coUP_subset_coNP h.2⟩
    intro L ⟨hNP, hcoNP⟩
    have hmem_UP : ∀ M ∈ NP encBits ∩ coNP encBits, M ∈ UP encBits := by
      intro M hM
      have hind : (fun x : List Bool => if x ∈ M then (1 : ℕ) else 0) ∈ SharpP encBits := by
        apply hSub
        rw [NPSVt_eq_iUnion_FPPosWithOracle]
        exact Set.mem_iUnion₂.mpr ⟨M, hM, indicator_mem_FPPosWithOracle M⟩
      exact ⟨_, hind, fun x => by split_ifs <;> omega,
        fun x => by by_cases hx : x ∈ M <;> simp [hx]⟩
    refine ⟨hmem_UP L ⟨hNP, hcoNP⟩, ?_⟩
    have hLc : Lᶜ ∈ NP encBits ∩ coNP encBits := ⟨hcoNP, by simpa [coNP] using hNP⟩
    exact hmem_UP Lᶜ hLc
  · intro hEq
    rw [NPSVt_eq_iUnion_FPPosWithOracle, ← hEq, ← UPSVt_eq_iUnion_FPPosWithOracle]
    exact UPSVt_subset_SharpP

/-- **Proposition 4.2(3)**: `NPSV_t ⊆ GapP_+` if and only if `NP ∩ coNP ⊆ SPP`. -/
theorem NPSVt_subset_GapPPos_iff :
    NPSVt encBits encNat ⊆ GapPPos encBits ↔ NP encBits ∩ coNP encBits ⊆ SPP encBits := by
  classical
  constructor
  · intro hSub L hL
    have hind : (fun x : List Bool => if x ∈ L then (1 : ℕ) else 0) ∈ GapPPos encBits := by
      apply hSub
      rw [NPSVt_eq_iUnion_FPPosWithOracle]
      exact Set.mem_iUnion₂.mpr ⟨L, hL, indicator_mem_FPPosWithOracle L⟩
    refine ⟨fun x => ((if x ∈ L then (1 : ℕ) else 0 : ℕ) : ℤ), hind, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ L <;> simp [hx]
    · by_cases hx : x ∈ L <;> simp [hx]
  · intro hSub
    rw [NPSVt_eq_iUnion_FPPosWithOracle]
    intro f hf
    obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp hf
    exact FPPosWithOracle_subset_GapPPos_of_mem_SPP (hSub hA) hfA

/-- Every `#P` function belongs to `FP_+^PP` (Proposition 2.1(5), needed for Section 4). -/
theorem SharpP_subset_FPPosWithPPOracle :
    SharpP encBits ⊆ ⋃ A ∈ PP encBits, FPPosWithOracle A encBits := by
  intro f hf
  have hcf := SharpPWithOracle.mem_CountingFunction (a := 0) Decoder.bits
    empty_mem_P (SharpP_subset_SharpPWithOracle ∅ encBits hf)
  obtain ⟨A, hA, hfA⟩ := hcf
  rw [CountingLevel_one] at hA
  exact Set.mem_iUnion₂.mpr ⟨A, hA, hfA⟩

/-- Every `GapP` function belongs to `FP^PP`. -/
theorem GapP_subset_FPWithPPOracle :
    GapP encBits ⊆ ⋃ A ∈ PP encBits, FPWithOracle A encBits := by
  intro g hg
  have hcf := GapPWithOracle.mem_CountingFunction (a := 0) Decoder.bits
    empty_mem_P (GapP_subset_GapPWithOracle ∅ encBits hg)
  obtain ⟨A, hA, hgA⟩ := hcf
  rw [CountingLevel_one] at hA
  exact Set.mem_iUnion₂.mpr ⟨A, hA, hgA⟩

/-- Every `GapP_+` function belongs to `FP_+^PP`. -/
theorem GapPPos_subset_FPPosWithPPOracle :
    GapPPos encBits ⊆ ⋃ A ∈ PP encBits, FPPosWithOracle A encBits := by
  intro f hf
  obtain ⟨A, hA, hfA⟩ := Set.mem_iUnion₂.mp (GapP_subset_FPWithPPOracle hf)
  refine Set.mem_iUnion₂.mpr ⟨A, hA, ?_⟩
  change ComputableInPolyTimeWithOracle A f encBits encNat
  convert hfA.map ComputableInPolyTime.intBin_toNat using 1
  funext x; simp

/-- Every `SpanP` function belongs to `FP_+^PP` (via Toda–Watanabe and `#P ⊆ FP_+^PP`). -/
theorem SpanP_subset_FPPosWithPPOracle :
    SpanP encBits ⊆ ⋃ A ∈ PP encBits, FPPosWithOracle A encBits := by
  intro f hf
  obtain ⟨H, hH, hTW⟩ := SpanP_subset_FPPosWithSharpPQueries_one hf
  obtain ⟨A, hA, hHA⟩ := Set.mem_iUnion₂.mp (SharpP_subset_FPPosWithPPOracle hH)
  exact Set.mem_iUnion₂.mpr ⟨A, hA, hTW.computableInPolyTimeWithFuncOracle.subst_oracle hHA⟩

/-- **Proposition 4.3 (`in-upsv`)**: the five conditions `TotP ⊆ UPSV_t`, `#P ⊆ UPSV_t`,
`GapP_+ ⊆ UPSV_t`, `SpanP ⊆ UPSV_t`, and `PP = UP` are equivalent. -/
theorem in_UPSVt_tfae :
    List.TFAE [
      TotP encBits ⊆ UPSVt encBits encNat,
      SharpP encBits ⊆ UPSVt encBits encNat,
      GapPPos encBits ⊆ UPSVt encBits encNat,
      SpanP encBits ⊆ UPSVt encBits encNat,
      PP encBits = UP encBits
    ] := by
  have h15 : TotP encBits ⊆ UPSVt encBits encNat → PP encBits = UP encBits := by
    intro hSub
    apply Set.Subset.antisymm _ (UP_subset_NP.trans NP_subset_PP)
    intro L hL
    obtain ⟨g, hg, hLiff⟩ := mem_PP_iff_exists_GapP.mp hL
    obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_TotP_sub_FPPos.mp hg
    obtain ⟨p, V, out, hV, hout, hspec⟩ := hSub hf
    simp only [encBits_apply] at hspec
    let V' : List Bool × List Bool → Bool := fun xw =>
      V xw && decide (k xw.1 < out xw)
    have hV' : ComputableInPolyTime V' (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bool_and' hV
        (ComputableInPolyTime.binary_lt'
          (hk.comp (ComputableInPolyTime.fst encBits encBits)) hout)
    refine mem_UP.mpr ⟨p, V', hV', fun x => ?_, fun x => ?_⟩
    · simp only [encBits_apply]
      refine Finset.card_le_one.mpr fun w₁ h1 w₂ h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V', Bool.and_eq_true] at h1 h2
      exact (hspec x).1.unique h1.1 h2.1
    · simp only [encBits_apply]
      obtain ⟨w₀, hVw₀, huniq⟩ := (hspec x).1
      have hcard : acceptCount V' x (p.eval x.length) = if k x < f x then 1 else 0 := by
        unfold acceptCount
        by_cases hlt : k x < f x
        · have hset : (Finset.univ.filter fun w : BitString (p.eval x.length) =>
              V' (x, List.ofFn w) = true) = {w₀} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, V',
              Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hVw, _⟩; exact huniq w hVw
            · rintro rfl; exact ⟨hVw₀, by rwa [(hspec x).2 w hVw₀]⟩
          rw [hset, Finset.card_singleton]; simp only [hlt, ↓reduceIte]
        · have hset : (Finset.univ.filter fun w : BitString (p.eval x.length) =>
              V' (x, List.ofFn w) = true) = ∅ := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, V', Bool.and_eq_true, decide_eq_true_eq]
            rintro ⟨hVw, hlt'⟩
            rw [(hspec x).2 w hVw] at hlt'
            exact hlt hlt'
          rw [hset, Finset.card_empty]; simp only [hlt, ↓reduceIte]
      rw [hLiff x, hgk x, hcard]
      by_cases hlt : k x < f x <;> simp [hlt]
  have h5_all : PP encBits = UP encBits →
      (⋃ A ∈ PP encBits, FPPosWithOracle A encBits) = UPSVt encBits encNat := by
    intro hPP
    rw [UPSVt_eq_iUnion_FPPosWithOracle]
    have hPP_eq : PP encBits = UP encBits ∩ coUP encBits := by
      ext A
      simp only [Set.mem_inter_iff, mem_coUP, ← hPP]
      exact ⟨fun h => ⟨h, compl_mem_PP h⟩, fun h => h.1⟩
    rw [hPP_eq]
  tfae_have 1 → 5 := h15
  tfae_have 2 → 1 := fun h => (TotP_subset_SharpP encBits).trans h
  tfae_have 3 → 2 := fun h f hf => h (SharpP.natCast_mem_GapP hf)
  tfae_have 4 → 2 := fun h => (SharpP_subset_SpanP encBits).trans h
  tfae_have 5 → 3 := fun h => by rw [← h5_all h]; exact GapPPos_subset_FPPosWithPPOracle
  tfae_have 5 → 4 := fun h => by rw [← h5_all h]; exact SpanP_subset_FPPosWithPPOracle
  tfae_finish

/-- **Proposition 4.4**: the five conditions `TotP ⊆ NPSV_t`, `#P ⊆ NPSV_t`, `GapP_+ ⊆ NPSV_t`,
`SpanP ⊆ NPSV_t`, and `PP = NP` are equivalent. -/
theorem in_NPSVt_tfae :
    List.TFAE [
      TotP encBits ⊆ NPSVt encBits encNat,
      SharpP encBits ⊆ NPSVt encBits encNat,
      GapPPos encBits ⊆ NPSVt encBits encNat,
      SpanP encBits ⊆ NPSVt encBits encNat,
      PP encBits = NP encBits
    ] := by
  have h15 : TotP encBits ⊆ NPSVt encBits encNat → PP encBits = NP encBits := by
    intro hSub
    apply Set.Subset.antisymm _ NP_subset_PP
    intro L hL
    obtain ⟨g, hg, hLiff⟩ := mem_PP_iff_exists_GapP.mp hL
    obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_TotP_sub_FPPos.mp hg
    obtain ⟨p, V, out, hV, hout, hspec⟩ := hSub hf
    simp only [encBits_apply] at hspec
    let V' : List Bool × List Bool → Bool := fun xw =>
      V xw && decide (k xw.1 < out xw)
    have hV' : ComputableInPolyTime V' (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bool_and' hV
        (ComputableInPolyTime.binary_lt'
          (hk.comp (ComputableInPolyTime.fst encBits encBits)) hout)
    refine mem_NP.mpr ⟨p, V', hV', fun x => ?_⟩
    simp only [encBits_apply]
    rw [hLiff x, hgk x]
    constructor
    · intro hpos
      obtain ⟨w₀, hVw₀⟩ := (hspec x).1
      refine ⟨List.ofFn w₀, List.length_ofFn, ?_⟩
      simp only [V', Bool.and_eq_true, decide_eq_true_eq, hVw₀, (hspec x).2 w₀ hVw₀, true_and]
      omega
    · rintro ⟨w, hwlen, hV'w⟩
      let bw : BitString (p.eval x.length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      rw [← hbw] at hV'w
      simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hV'w
      rw [(hspec x).2 bw hV'w.1] at hV'w
      omega
  have h5_all : PP encBits = NP encBits →
      (⋃ A ∈ PP encBits, FPPosWithOracle A encBits) = NPSVt encBits encNat := by
    intro hPP
    rw [NPSVt_eq_iUnion_FPPosWithOracle]
    have hPP_eq : PP encBits = NP encBits ∩ coNP encBits := by
      ext A
      simp only [Set.mem_inter_iff, coNP, Set.mem_ofPred_eq, ← hPP]
      exact ⟨fun h => ⟨h, compl_mem_PP h⟩, fun h => h.1⟩
    rw [hPP_eq]
  tfae_have 1 → 5 := h15
  tfae_have 2 → 1 := fun h => (TotP_subset_SharpP encBits).trans h
  tfae_have 3 → 2 := fun h f hf => h (SharpP.natCast_mem_GapP hf)
  tfae_have 4 → 2 := fun h => (SharpP_subset_SpanP encBits).trans h
  tfae_have 5 → 3 := fun h => by rw [← h5_all h]; exact GapPPos_subset_FPPosWithPPOracle
  tfae_have 5 → 4 := fun h => by rw [← h5_all h]; exact SpanP_subset_FPPosWithPPOracle
  tfae_finish

end Papers.arxiv_2507_04110
