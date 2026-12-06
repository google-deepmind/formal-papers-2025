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


public import Papers.arxiv_2507_04110.SingleQueryReductions
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.PP.Characterization
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Single-Query `C_=P` Reductions, Oracle Chains, `PH` Collapse, and Witnesses

This module proves the single-query `C_=P` reduction `#P^{#P[1]} ⊆ #P^{C_=P[1]}`, Corollary 6.4
(both 8-way oracle equivalence chains for `NP` and `PP`), Theorem 2.2(4)–(5)
(`GapP_+ ⊆ SpanP → PH = Σ^P_2` and `#P = GapP_+ → PH = Σ^P_2`), and non-degenerate non-vacuity
witnesses for the local complexity-class definitions.

## Main results

* `Papers.arxiv_2507_04110.SharpPWithFuncOracleQueries_one_subset_CeqPQueries_one`,
  `Papers.arxiv_2507_04110.GapPWithFuncOracleQueries_one_subset_CeqPQueries_one`.
* `Papers.arxiv_2507_04110.Corollary_np_oracle_chain`,
  `Papers.arxiv_2507_04110.Corollary_pp_oracle_chain`: Corollary 6.4.
* `Papers.arxiv_2507_04110.GapPPos_subset_SpanP_imp_PH_eq_SigmaP_two`,
  `Papers.arxiv_2507_04110.SharpP_eq_GapPPos_imp_PH_eq_SigmaP_two`: Theorem 2.2(4)–(5).
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Single-query `C_=P` reduction: `#P^{#P[1]} ⊆ #P^{C_=P[1]}` -/

/-- Every `#P^{#P[1]}` function belongs to `#P^{C_=P[1]}`: guess the single `#P` oracle value `v`
in binary and verify `f(q) = v` with a single `C_=P` query. -/
theorem SharpPWithFuncOracleQueries_one_subset_CeqPQueries_one :
    (⋃ f ∈ SharpP encBits, SharpPWithFuncOracleQueries encNat f 1 encBits) ⊆
      (⋃ A ∈ CeqP encBits, SharpPWithOracleQueries A 1 encBits) := by
  classical
  intro h hh
  obtain ⟨f, hf, p, V, hV, hcount⟩ := Set.mem_iUnion₂.mp hh
  obtain ⟨q1, q2, hq1, hq2, hV_eq⟩ :=
    computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.bool hV
  obtain ⟨pf, hpf⟩ := SharpP.exists_le_two_pow hf
  obtain ⟨pq, hpq⟩ := hq1.polyBounded_length.exists_polynomial
  let E := Decoder.pair Decoder.bits Decoder.nat
  let Af : Set (List Bool) := { u | (E.decode u).2 = f (E.decode u).1 }
  have hAf : Af ∈ CeqP encBits := by
    refine mem_CeqP.mpr ⟨fun u => (f (E.decode u).1 : ℤ) - ((E.decode u).2 : ℤ),
      GapP.sub_mem'
        (SharpP.natCast_mem_GapP (SharpP.comp_mem hf
          ((ComputableInPolyTime.fst encBits encNat).comp E.computableInPolyTime)))
        (SharpP.natCast_mem_GapP (TotP_subset_SharpP encBits (FPPos_subset_TotP encBits
          ((ComputableInPolyTime.snd encBits encNat).comp E.computableInPolyTime)))),
      fun u => by simp only [Af, Set.mem_ofPred_eq, sub_eq_zero, Nat.cast_inj]; exact eq_comm⟩
  let Bpoly : Polynomial ℕ :=
    pf.comp (pq.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)) + 1
  let W : List Bool × List Bool → Bool := fun xwv =>
    let w := xwv.2.take (p.eval xwv.1.length)
    let v := ofBits (xwv.2.drop (p.eval xwv.1.length))
    decide (encPair encBits encNat (q1 (xwv.1, w), v) ∈ Af) && q2 ((xwv.1, w), v)
  have hW : ComputableInPolyTimeWithOracleQueries Af 1 W (encPair encBits encBits) encBool := by
    rw [computableInPolyTimeWithOracleQueries_iff_funcOracleQueries]
    have hx := ComputableInPolyTime.fst encBits encBits
    have hwv := ComputableInPolyTime.snd encBits encBits
    have hp := ((ComputableInPolyTime.unary_eval p).comp
      (ComputableInPolyTime.encoding_length encBits)).comp hx
    have hw := ComputableInPolyTime.bitsTakeWithInput hwv hp
    have hv := Decoder.nat.computableInPolyTime.comp
      (ComputableInPolyTime.bitsDropWithInput hwv hp)
    have hr1 : ComputableInPolyTime
        (fun xwv : List Bool × List Bool =>
          encPair encBits encNat (q1 (xwv.1, xwv.2.take (p.eval xwv.1.length)),
            ofBits (xwv.2.drop (p.eval xwv.1.length))))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.encoding_comp ((hq1.comp (hx.prod hw)).prod hv)
    have hr2 : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × Bool =>
          z.2 && q2 ((z.1.1, z.1.2.take (p.eval z.1.1.length)),
            ofBits (z.1.2.drop (p.eval z.1.1.length))))
        (encPair (encPair encBits encBits) encBool) encBool :=
      ComputableInPolyTime.bool_and' (ComputableInPolyTime.snd _ _)
        (hq2.comp (((hx.prod hw).prod hv).comp (ComputableInPolyTime.fst _ _)))
    exact computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.bool
      (polyBoundedLength_bool _) ⟨_, _, hr1, hr2, fun xwv => by
        simp only [W]
        congr 1
        exact decide_eq_decide.mpr Iff.rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨Af, hAf, p + Bpoly, W, hW, fun x => ?_⟩
  rw [hcount x, encBits_apply]
  let P := p.eval x.length
  let B := Bpoly.eval x.length
  have hPB : (p + Bpoly).eval x.length = P + B := by simp [P, B]
  rw [hPB]
  have hbound (w : BitString P) : f (q1 (x, List.ofFn w)) < 2 ^ B := by
    have hpair : (encPair encBits encBits (x, List.ofFn w)).length ≤
        (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2).eval x.length := by
      simp only [length_encPair, encBits_apply, List.length_ofFn, P, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
    have hq_le : (q1 (x, List.ofFn w)).length ≤
        (pq.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)).eval x.length := by
      have h1 : (q1 (x, List.ofFn w)).length ≤
          pq.eval (encPair encBits encBits (x, List.ofFn w)).length := by
        simpa only [encBits_apply] using hpq (x, List.ofFn w)
      simpa [Polynomial.eval_comp] using h1.trans (poly_eval_mono pq hpair)
    have hpf_le : pf.eval (q1 (x, List.ofFn w)).length + 1 ≤ B := by
      have h1 := poly_eval_mono pf hq_le
      have hB : B = pf.eval ((pq.comp (Polynomial.C 2 * Polynomial.X + p + Polynomial.C 2)).eval
          x.length) + 1 := by
        simp only [B, Bpoly, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
      omega
    have hfle : f (q1 (x, List.ofFn w)) ≤ 2 ^ pf.eval (q1 (x, List.ofFn w)).length := by
      simpa only [encBits_apply] using hpf (q1 (x, List.ofFn w))
    exact hfle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold acceptCount
  symm
  refine Finset.card_bij
    (fun (wv : BitString (P + B)) _ => fun i : Fin P => wv ⟨i.val, by omega⟩) ?_ ?_ ?_
  · intro wv hwv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Bool.and_eq_true,
      decide_eq_true_eq, Af, Set.mem_ofPred_eq, E.decode_enc] at hwv ⊢
    let w : BitString P := fun i => wv ⟨i.val, by omega⟩
    have hw : List.ofFn w = (List.ofFn wv).take P := by
      apply List.ext_getElem (by simp); intro i hi _; simp [w]
    rw [hV_eq (x, List.ofFn w), hw, ← hwv.1]
    exact hwv.2
  · intro wv₁ h1 wv₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Bool.and_eq_true,
      decide_eq_true_eq, Af, Set.mem_ofPred_eq, E.decode_enc] at h1 h2
    have htake : (List.ofFn wv₁).take P = (List.ofFn wv₂).take P := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_take, List.getElem_ofFn]
      exact congrFun heq ⟨i, by simp only [List.length_take, List.length_ofFn] at hi; omega⟩
    have hof_eq : ofBits ((List.ofFn wv₁).drop P) = ofBits ((List.ofFn wv₂).drop P) := by
      rw [h1.1, h2.1, htake]
    have hdrop : (List.ofFn wv₁).drop P = (List.ofFn wv₂).drop P :=
      ofBits_inj_of_length (by simp) hof_eq
    apply List.ofFn_injective
    rw [← List.take_append_drop P (List.ofFn wv₁), ← List.take_append_drop P (List.ofFn wv₂),
      htake, hdrop]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let vbits := Cslib.BitString.lowBits B (f (q1 (x, List.ofFn w)))
    have hvlen : vbits.length = B := Cslib.BitString.length_lowBits _ _
    let wvl := List.ofFn w ++ vbits
    have hwvl : wvl.length = P + B := by simp [wvl, hvlen, P]
    let wv : BitString (P + B) := fun i => wvl[i.val]'(by omega)
    have hwv : List.ofFn wv = wvl := by
      apply List.ext_getElem (by simp [hwvl]); intro i hi _; simp [wv]
    have htake : wvl.take (p.eval x.length) = List.ofFn w := List.take_left' List.length_ofFn
    have hdrop : wvl.drop (p.eval x.length) = vbits := List.drop_left' List.length_ofFn
    refine ⟨wv, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, hwv, htake, hdrop, vbits,
        ofBits_lowBits (hbound w), Bool.and_eq_true, decide_eq_true_eq, Af, Set.mem_ofPred_eq,
        E.decode_enc, true_and]
      rwa [← hV_eq (x, List.ofFn w)]
    · funext i
      simp only [wv, wvl]
      rw [List.getElem_append_left (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]

/-- `GapP^{#P[1]} ⊆ GapP^{C_=P[1]}` via tagged union of two `C_=P` oracles. -/
theorem GapPWithFuncOracleQueries_one_subset_CeqPQueries_one :
    (⋃ f ∈ SharpP encBits, GapPWithFuncOracleQueries encNat f 1 encBits) ⊆
      (⋃ A ∈ CeqP encBits, GapPWithOracleQueries A 1 encBits) := by
  classical
  intro g hg
  obtain ⟨f, hf, f₁, hf₁, f₂, hf₂, hg_eq⟩ := Set.mem_iUnion₂.mp hg
  obtain ⟨A₁, hA₁, p₁, V₁, hV₁, hc₁⟩ := Set.mem_iUnion₂.mp
    (SharpPWithFuncOracleQueries_one_subset_CeqPQueries_one (Set.mem_iUnion₂.mpr ⟨f, hf, hf₁⟩))
  obtain ⟨A₂, hA₂, p₂, V₂, hV₂, hc₂⟩ := Set.mem_iUnion₂.mp
    (SharpPWithFuncOracleQueries_one_subset_CeqPQueries_one (Set.mem_iUnion₂.mpr ⟨f, hf, hf₂⟩))
  let Atag : Set (List Bool) :=
    { w | ¬ w.isEmpty ∧ if w.headD false then w.tail ∈ A₂ else w.tail ∈ A₁ }
  have hAtag : Atag ∈ CeqP encBits := by
    obtain ⟨g₁, hg₁, hiff₁⟩ := mem_CeqP.mp hA₁
    obtain ⟨g₂, hg₂, hiff₂⟩ := mem_CeqP.mp hA₂
    have h1 : (fun w : List Bool => g₁ w.tail) ∈ GapP encBits :=
      GapP.comp_mem hg₁ ComputableInPolyTime.bitsTail
    have h2 : (fun w : List Bool => g₂ w.tail) ∈ GapP encBits :=
      GapP.comp_mem hg₂ ComputableInPolyTime.bitsTail
    have hcomb : (fun w : List Bool =>
        if w.isEmpty then (1 : ℤ) else if w.headD false then g₂ w.tail else g₁ w.tail) ∈
        GapP encBits :=
      GapP.ite_mem ComputableInPolyTime.bitsIsEmpty GapP.one_mem
        (GapP.ite_mem
          (ComputableInPolyTime.bitsHeadDWithInput ComputableInPolyTime.id' (.const false)) h2 h1)
    refine mem_CeqP.mpr ⟨_, hcomb, fun w => ?_⟩
    cases w with
    | nil => simp [Atag]
    | cons b t => cases b <;> simp [Atag, hiff₁, hiff₂]
  have liftV {A : Set (List Bool)} (b : Bool) {V : List Bool × List Bool → Bool}
      (hV : ComputableInPolyTimeWithOracleQueries A 1 V (encPair encBits encBits) encBool)
      (hmem : ∀ u, b :: u ∈ Atag ↔ u ∈ A) :
      ComputableInPolyTimeWithOracleQueries Atag 1 V (encPair encBits encBits) encBool := by
    rw [computableInPolyTimeWithOracleQueries_iff_funcOracleQueries] at hV ⊢
    obtain ⟨q1, q2, hq1, hq2, hEq⟩ :=
      computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.bool hV
    exact computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.bool
      (polyBoundedLength_bool _)
      ⟨_, q2, ComputableInPolyTime.bitsCons (.const b) hq1, hq2,
        fun x => by
          rw [hEq x]; congr 2; rw [Bool.eq_iff_iff]; simpa using (hmem (q1 x)).symm⟩
  exact Set.mem_iUnion₂.mpr ⟨Atag, hAtag,
    f₁, ⟨p₁, V₁, liftV false hV₁ (fun u => by simp [Atag]), hc₁⟩,
    f₂, ⟨p₂, V₂, liftV true hV₂ (fun u => by simp [Atag]), hc₂⟩, hg_eq⟩

/-! ### Corollary 6.4: 8-way oracle equivalence chains for `NP` and `PP` -/

/-- Helper: `L ∈ NP^{f[r]}` iff `L` is the positivity set of a `#P^{f[r]}` function. -/
private theorem mem_NPWithFuncOracleQueries_iff_exists_SharpP {β : Type} {outF : β ↪ List Bool}
    {f : List Bool → β} {r : ℕ → ℕ} {L : Set (List Bool)} :
    L ∈ NPWithFuncOracleQueries outF f r encBits ↔
      ∃ h ∈ SharpPWithFuncOracleQueries outF f r encBits, ∀ x, x ∈ L ↔ 0 < h x := by
  constructor
  · rintro ⟨p, V, hV, hL⟩
    refine ⟨fun x => acceptCount V x (p.eval x.length),
      ⟨p, V, hV, fun x => by simp only [encBits_apply]⟩, fun x => ?_⟩
    rw [hL x]; simp only [encBits_apply]; unfold acceptCount; rw [Finset.card_pos]
    constructor
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval x.length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact ⟨bw, by simp [hbw, hVw]⟩
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · rintro ⟨h, ⟨p, V, hV, hc⟩, hL⟩
    refine ⟨p, V, hV, fun x => ?_⟩
    rw [hL x, hc x]; simp only [encBits_apply]; unfold acceptCount; rw [Finset.card_pos]
    constructor
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval x.length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact ⟨bw, by simp [hbw, hVw]⟩

private theorem mem_NPWithFuncOracle_iff_exists_SharpP {β : Type} {outF : β ↪ List Bool}
    {f : List Bool → β} {L : Set (List Bool)} :
    L ∈ NPWithFuncOracle outF f encBits ↔
      ∃ h ∈ SharpPWithFuncOracle outF f encBits, ∀ x, x ∈ L ↔ 0 < h x := by
  constructor
  · rintro ⟨p, V, hV, hL⟩
    refine ⟨fun x => acceptCount V x (p.eval x.length),
      ⟨p, V, hV, fun x => by simp only [encBits_apply]⟩, fun x => ?_⟩
    rw [hL x]; simp only [encBits_apply]; unfold acceptCount; rw [Finset.card_pos]
    constructor
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval x.length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact ⟨bw, by simp [hbw, hVw]⟩
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
  · rintro ⟨h, ⟨p, V, hV, hc⟩, hL⟩
    refine ⟨p, V, hV, fun x => ?_⟩
    rw [hL x, hc x]; simp only [encBits_apply]; unfold acceptCount; rw [Finset.card_pos]
    constructor
    · rintro ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval x.length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w := by
        apply List.ext_getElem (by simp [hwlen]); intro i hi _; simp [bw]
      exact ⟨bw, by simp [hbw, hVw]⟩

private theorem mem_NPWithOracleQueries_iff_exists_SharpP {A : Set (List Bool)} {r : ℕ → ℕ}
    {L : Set (List Bool)} :
    L ∈ NPWithOracleQueries A r encBits ↔
      ∃ h ∈ SharpPWithOracleQueries A r encBits, ∀ x, x ∈ L ↔ 0 < h x := by
  rw [NPWithOracleQueries_eq_funcOracleQueries, SharpPWithOracleQueries_eq_funcOracleQueries]
  exact mem_NPWithFuncOracleQueries_iff_exists_SharpP

/-- Helper: any language in `PP` is decided in poly time relative to a `#P` function oracle. -/
private theorem exists_SharpP_decider_of_mem_PP {A : Set (List Bool)} (hA : A ∈ PP encBits) :
    ∃ f ∈ SharpP encBits,
      ComputableInPolyTimeWithFuncOracle encNat f
        (fun x => @decide (x ∈ A) (Classical.propDecidable _)) encBits encBool := by
  classical
  obtain ⟨g, hg, hiff⟩ := mem_PP_iff_exists_GapP.mp hA
  obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
  refine ⟨f, hf,
    (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
      (SharpP.polyBoundedLength hf)
      ⟨id, _, ComputableInPolyTime.id',
        ComputableInPolyTime.binary_lt'
          (hk.comp (ComputableInPolyTime.fst encBits encNat))
          (ComputableInPolyTime.snd encBits encNat),
        fun x => by
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, hiff x, hgk x, Function.comp_apply, id_eq]
          omega⟩).computableInPolyTimeWithFuncOracle⟩

/-- **Corollary 6.4(1)**:
`NP^{C_=P[1]} = NP^{PP[1]} = NP^{PP} = NP^{#P[1]} = NP^{#P} = NP^{GapP} = NP^{TotP} = NP^{SpanP}`.
-/
theorem Corollary_np_oracle_chain :
    let base := ⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits
    (⋃ A ∈ CeqP encBits, NPWithOracleQueries A 1 encBits) = base ∧
    (⋃ A ∈ PP encBits, NPWithOracleQueries A 1 encBits) = base ∧
    (⋃ A ∈ PP encBits, NPWithOracle A encBits) = base ∧
    (⋃ f ∈ SharpP encBits, NPWithFuncOracleQueries encNat f 1 encBits) = base ∧
    (⋃ g ∈ GapP encBits, NPWithFuncOracle encIntBin g encBits) = base ∧
    (⋃ t ∈ TotP encBits, NPWithFuncOracle encNat t encBits) = base ∧
    (⋃ s ∈ SpanP encBits, NPWithFuncOracle encNat s encBits) = base := by
  dsimp only
  have hCeq_PP1 : (⋃ A ∈ CeqP encBits, NPWithOracleQueries A 1 encBits) ⊆
      (⋃ A ∈ PP encBits, NPWithOracleQueries A 1 encBits) :=
    fun _ h => let ⟨A, hA, hL⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨A, CeqP_subset_PP hA, hL⟩
  have hPP1_PP : (⋃ A ∈ PP encBits, NPWithOracleQueries A 1 encBits) ⊆
      (⋃ A ∈ PP encBits, NPWithOracle A encBits) :=
    fun _ h => let ⟨A, hA, p, V, hV, hL⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨A, hA,
        mem_NPWithOracle.mpr ⟨p, V, hV.computableInPolyTimeWithOracle, hL⟩⟩
  have hPP_SP : (⋃ A ∈ PP encBits, NPWithOracle A encBits) ⊆
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) := by
    intro L hL
    obtain ⟨A, hA, hLA⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨f, hf, hdec⟩ := exists_SharpP_decider_of_mem_PP hA
    obtain ⟨p, V, hV, hiff⟩ := mem_NPWithOracle.mp hLA
    exact Set.mem_iUnion₂.mpr ⟨f, hf, p, V,
      computableInPolyTimeWithOracle_subst_funcOracle hdec hV, hiff⟩
  have hSP_SP1 : (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) ⊆
      (⋃ f ∈ SharpP encBits, NPWithFuncOracleQueries encNat f 1 encBits) := by
    intro L hL
    obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨h, hh, hiff⟩ := mem_NPWithFuncOracle_iff_exists_SharpP.mp hLf
    have hh1 : h ∈ ⋃ g ∈ SharpP encBits, SharpPWithFuncOracleQueries encNat g 1 encBits := by
      rw [← SharpPWithFuncOracle_SharpP_eq_queries_one]
      exact Set.mem_iUnion₂.mpr ⟨f, hf, hh⟩
    obtain ⟨g, hg, hh_g⟩ := Set.mem_iUnion₂.mp hh1
    exact Set.mem_iUnion₂.mpr
      ⟨g, hg, mem_NPWithFuncOracleQueries_iff_exists_SharpP.mpr ⟨h, hh_g, hiff⟩⟩
  have hSP1_Ceq : (⋃ f ∈ SharpP encBits, NPWithFuncOracleQueries encNat f 1 encBits) ⊆
      (⋃ A ∈ CeqP encBits, NPWithOracleQueries A 1 encBits) := by
    intro L hL
    obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨h, hh, hiff⟩ := mem_NPWithFuncOracleQueries_iff_exists_SharpP.mp hLf
    obtain ⟨A, hA, hhA⟩ := Set.mem_iUnion₂.mp
      (SharpPWithFuncOracleQueries_one_subset_CeqPQueries_one (Set.mem_iUnion₂.mpr ⟨f, hf, hh⟩))
    exact Set.mem_iUnion₂.mpr ⟨A, hA, mem_NPWithOracleQueries_iff_exists_SharpP.mpr ⟨h, hhA, hiff⟩⟩
  have hCeq_eq : (⋃ A ∈ CeqP encBits, NPWithOracleQueries A 1 encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hCeq_PP1.trans (hPP1_PP.trans hPP_SP)) (hSP_SP1.trans hSP1_Ceq)
  have hPP1_eq : (⋃ A ∈ PP encBits, NPWithOracleQueries A 1 encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hPP1_PP.trans hPP_SP) (hCeq_eq ▸ hCeq_PP1)
  have hPP_eq : (⋃ A ∈ PP encBits, NPWithOracle A encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm hPP_SP (hPP1_eq ▸ hPP1_PP)
  have hSP1_eq : (⋃ f ∈ SharpP encBits, NPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hSP1_Ceq.trans_eq hCeq_eq) hSP_SP1
  -- Function-oracle swaps: `GapP`, `TotP`, `SpanP`
  have hGap_eq : (⋃ g ∈ GapP encBits, NPWithFuncOracle encIntBin g encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨g, hg, hLg⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
      have hg_f : ComputableInPolyTimeWithFuncOracle encNat f g encBits encIntBin :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (SharpP.polyBoundedLength hf)
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.intBin_sub'
              (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encBits encNat))
              (ComputableInPolyTime.intBin_natCast.comp
                (hk.comp (ComputableInPolyTime.fst encBits encNat))),
            fun x => hgk x⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨f, hf, NPWithFuncOracle_subset_NPWithFuncOracle hg_f encBits hLg⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      have hf_g : ComputableInPolyTimeWithFuncOracle encIntBin (fun x => (f x : ℤ)) f
          encBits encNat :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
          (GapP.polyBoundedLength (SharpP.natCast_mem_GapP hf))
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.snd encBits encIntBin),
            fun x => by simp⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨fun x => (f x : ℤ), SharpP.natCast_mem_GapP hf,
        NPWithFuncOracle_subset_NPWithFuncOracle hf_g encBits hLf⟩
  have hTot_eq : (⋃ t ∈ TotP encBits, NPWithFuncOracle encNat t encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨t, ht, hLt⟩ := Set.mem_iUnion₂.mp hL
      exact Set.mem_iUnion₂.mpr ⟨t, TotP_subset_SharpP encBits ht, hLt⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨p, hshift⟩ := SharpP_add_two_pow_sub_one_mem_TotP hf
      have hf_t : ComputableInPolyTimeWithFuncOracle encNat
          (fun x => f x + (2 ^ p.eval x.length - 1)) f encBits encNat :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (TotP.polyBoundedLength hshift)
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd encBits encNat)
              (ComputableInPolyTime.binary_sub'
                (ComputableInPolyTime.binary_two_pow.comp
                  ((ComputableInPolyTime.unary_eval p).comp
                    ((ComputableInPolyTime.encoding_length encBits).comp
                      (ComputableInPolyTime.fst encBits encNat))))
                (.const 1)),
            fun x => by simp⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨_, hshift,
        NPWithFuncOracle_subset_NPWithFuncOracle hf_t encBits hLf⟩
  have hSpan_eq : (⋃ s ∈ SpanP encBits, NPWithFuncOracle encNat s encBits) =
      (⋃ f ∈ SharpP encBits, NPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨s, hs, hLs⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨H, hH, hTW⟩ := SpanP_subset_FPPosWithSharpPQueries_one hs
      exact Set.mem_iUnion₂.mpr ⟨H, hH,
        NPWithFuncOracle_subset_NPWithFuncOracle hTW.computableInPolyTimeWithFuncOracle encBits hLs⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      exact Set.mem_iUnion₂.mpr ⟨f, SharpP_subset_SpanP encBits hf, hLf⟩
  exact ⟨hCeq_eq, hPP1_eq, hPP_eq, hSP1_eq, hGap_eq, hTot_eq, hSpan_eq⟩

/-- **Corollary 6.4(2)**:
`PP^{C_=P[1]} = PP^{PP[1]} = PP^{PP} = PP^{#P[1]} = PP^{#P} = PP^{GapP} = PP^{TotP} = PP^{SpanP}`.
-/
theorem Corollary_pp_oracle_chain :
    let base := ⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits
    (⋃ A ∈ CeqP encBits, PPWithOracleQueries A 1 encBits) = base ∧
    (⋃ A ∈ PP encBits, PPWithOracleQueries A 1 encBits) = base ∧
    (⋃ A ∈ PP encBits, PPWithOracle A encBits) = base ∧
    (⋃ f ∈ SharpP encBits, PPWithFuncOracleQueries encNat f 1 encBits) = base ∧
    (⋃ g ∈ GapP encBits, PPWithFuncOracle encIntBin g encBits) = base ∧
    (⋃ t ∈ TotP encBits, PPWithFuncOracle encNat t encBits) = base ∧
    (⋃ s ∈ SpanP encBits, PPWithFuncOracle encNat s encBits) = base := by
  dsimp only
  have hCeq_PP1 : (⋃ A ∈ CeqP encBits, PPWithOracleQueries A 1 encBits) ⊆
      (⋃ A ∈ PP encBits, PPWithOracleQueries A 1 encBits) :=
    fun _ h => let ⟨A, hA, hL⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨A, CeqP_subset_PP hA, hL⟩
  have hPP1_PP : (⋃ A ∈ PP encBits, PPWithOracleQueries A 1 encBits) ⊆
      (⋃ A ∈ PP encBits, PPWithOracle A encBits) :=
    fun _ h => let ⟨A, hA, p, V, hV, hL⟩ := Set.mem_iUnion₂.mp h
      Set.mem_iUnion₂.mpr ⟨A, hA, p, V, hV.computableInPolyTimeWithOracle, hL⟩
  have hPP_SP : (⋃ A ∈ PP encBits, PPWithOracle A encBits) ⊆
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) := by
    intro L hL
    obtain ⟨A, hA, hLA⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨f, hf, hdec⟩ := exists_SharpP_decider_of_mem_PP hA
    obtain ⟨p, V, hV, hmaj⟩ := hLA
    exact Set.mem_iUnion₂.mpr ⟨f, hf, p, V,
      computableInPolyTimeWithOracle_subst_funcOracle hdec hV, hmaj⟩
  have hSP_SP1 : (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) ⊆
      (⋃ f ∈ SharpP encBits, PPWithFuncOracleQueries encNat f 1 encBits) := by
    intro L hL
    obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨g, hg, hiff⟩ := mem_PPWithFuncOracle_iff_exists_GapPWithFuncOracle.mp hLf
    have hg1 : g ∈ ⋃ G ∈ SharpP encBits, GapPWithFuncOracleQueries encNat G 1 encBits := by
      rw [← GapPWithFuncOracle_SharpP_eq_queries_one]
      exact Set.mem_iUnion₂.mpr ⟨f, hf, hg⟩
    obtain ⟨G, hG, hgG⟩ := Set.mem_iUnion₂.mp hg1
    exact Set.mem_iUnion₂.mpr ⟨G, hG,
      mem_PPWithFuncOracleQueries_iff_exists_GapPWithFuncOracleQueries.mpr ⟨g, hgG, hiff⟩⟩
  have hSP1_Ceq : (⋃ f ∈ SharpP encBits, PPWithFuncOracleQueries encNat f 1 encBits) ⊆
      (⋃ A ∈ CeqP encBits, PPWithOracleQueries A 1 encBits) := by
    intro L hL
    obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨g, hg, hiff⟩ := mem_PPWithFuncOracleQueries_iff_exists_GapPWithFuncOracleQueries.mp hLf
    obtain ⟨A, hA, hgA⟩ := Set.mem_iUnion₂.mp
      (GapPWithFuncOracleQueries_one_subset_CeqPQueries_one (Set.mem_iUnion₂.mpr ⟨f, hf, hg⟩))
    exact Set.mem_iUnion₂.mpr ⟨A, hA,
      mem_PPWithOracleQueries_iff_exists_GapPWithOracleQueries.mpr ⟨g, hgA, hiff⟩⟩
  have hCeq_eq : (⋃ A ∈ CeqP encBits, PPWithOracleQueries A 1 encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hCeq_PP1.trans (hPP1_PP.trans hPP_SP)) (hSP_SP1.trans hSP1_Ceq)
  have hPP1_eq : (⋃ A ∈ PP encBits, PPWithOracleQueries A 1 encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hPP1_PP.trans hPP_SP) (hCeq_eq ▸ hCeq_PP1)
  have hPP_eq : (⋃ A ∈ PP encBits, PPWithOracle A encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm hPP_SP (hPP1_eq ▸ hPP1_PP)
  have hSP1_eq : (⋃ f ∈ SharpP encBits, PPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) :=
    Set.Subset.antisymm (hSP1_Ceq.trans_eq hCeq_eq) hSP_SP1
  have hGap_eq : (⋃ g ∈ GapP encBits, PPWithFuncOracle encIntBin g encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨g, hg, hLg⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
      have hg_f : ComputableInPolyTimeWithFuncOracle encNat f g encBits encIntBin :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (SharpP.polyBoundedLength hf)
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.intBin_sub'
              (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encBits encNat))
              (ComputableInPolyTime.intBin_natCast.comp
                (hk.comp (ComputableInPolyTime.fst encBits encNat))),
            fun x => hgk x⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨f, hf, PPWithFuncOracle_subset_PPWithFuncOracle hg_f encBits hLg⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      have hf_g : ComputableInPolyTimeWithFuncOracle encIntBin (fun x => (f x : ℤ)) f
          encBits encNat :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
          (GapP.polyBoundedLength (SharpP.natCast_mem_GapP hf))
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.snd encBits encIntBin),
            fun x => by simp⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨fun x => (f x : ℤ), SharpP.natCast_mem_GapP hf,
        PPWithFuncOracle_subset_PPWithFuncOracle hf_g encBits hLf⟩
  have hTot_eq : (⋃ t ∈ TotP encBits, PPWithFuncOracle encNat t encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨t, ht, hLt⟩ := Set.mem_iUnion₂.mp hL
      exact Set.mem_iUnion₂.mpr ⟨t, TotP_subset_SharpP encBits ht, hLt⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨p, hshift⟩ := SharpP_add_two_pow_sub_one_mem_TotP hf
      have hf_t : ComputableInPolyTimeWithFuncOracle encNat
          (fun x => f x + (2 ^ p.eval x.length - 1)) f encBits encNat :=
        (computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (TotP.polyBoundedLength hshift)
          ⟨id, _, ComputableInPolyTime.id',
            ComputableInPolyTime.binary_sub' (ComputableInPolyTime.snd encBits encNat)
              (ComputableInPolyTime.binary_sub'
                (ComputableInPolyTime.binary_two_pow.comp
                  ((ComputableInPolyTime.unary_eval p).comp
                    ((ComputableInPolyTime.encoding_length encBits).comp
                      (ComputableInPolyTime.fst encBits encNat))))
                (.const 1)),
            fun x => by simp⟩).computableInPolyTimeWithFuncOracle
      exact Set.mem_iUnion₂.mpr ⟨_, hshift,
        PPWithFuncOracle_subset_PPWithFuncOracle hf_t encBits hLf⟩
  have hSpan_eq : (⋃ s ∈ SpanP encBits, PPWithFuncOracle encNat s encBits) =
      (⋃ f ∈ SharpP encBits, PPWithFuncOracle encNat f encBits) := by
    apply Set.Subset.antisymm
    · intro L hL
      obtain ⟨s, hs, hLs⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨H, hH, hTW⟩ := SpanP_subset_FPPosWithSharpPQueries_one hs
      exact Set.mem_iUnion₂.mpr ⟨H, hH,
        PPWithFuncOracle_subset_PPWithFuncOracle hTW.computableInPolyTimeWithFuncOracle encBits hLs⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := Set.mem_iUnion₂.mp hL
      exact Set.mem_iUnion₂.mpr ⟨f, SharpP_subset_SpanP encBits hf, hLf⟩
  exact ⟨hCeq_eq, hPP1_eq, hPP_eq, hSP1_eq, hGap_eq, hTot_eq, hSpan_eq⟩

/-! ### Theorem 2.2(4)–(5): `GapP_+ ⊆ SpanP → PH = Σ^P_2` and `#P = GapP_+ → PH = Σ^P_2` -/

/-- `#P ⊆ GapP_+`. -/
theorem SharpP_subset_GapPPos : SharpP encBits ⊆ GapPPos encBits :=
  fun _ hf => SharpP.natCast_mem_GapP hf

/-- **Theorem 2.2(4)**: if `GapP_+ ⊆ SpanP`, then `PH = Σ^P_2`. -/
theorem GapPPos_subset_SpanP_imp_PH_eq_SigmaP_two
    (hSub : GapPPos encBits ⊆ SpanP encBits) :
    PH encBits = SigmaP 2 encBits := by
  classical
  -- Step 1: `C_=P ⊆ coNP`
  have hCeq_coNP : CeqP encBits ⊆ coNP encBits := by
    intro A hA
    obtain ⟨g, hg, hiff⟩ := mem_CeqP.mp hA
    have hsq_gap : (fun x => g x * g x) ∈ GapP encBits := GapP.mul_mem hg hg
    have hsq_pos : (fun x => (g x * g x).toNat) ∈ GapPPos encBits := by
      have heq : (fun x => ((g x * g x).toNat : ℤ)) = fun x => g x * g x := by
        funext x; exact Int.toNat_of_nonneg (mul_self_nonneg (g x))
      change (fun x => ((g x * g x).toNat : ℤ)) ∈ GapP encBits
      rw [heq]; exact hsq_gap
    have hsq_span : (fun x => (g x * g x).toNat) ∈ SpanP encBits := hSub hsq_pos
    obtain ⟨p, V, out, hV, _, hc⟩ := hsq_span
    refine mem_NP.mpr ⟨p, V, hV, fun x => ?_⟩
    rw [Set.mem_compl_iff, hiff x]
    change g x ≠ 0 ↔ _
    have hpos_iff : 0 < (g x * g x).toNat ↔ g x ≠ 0 := by
      have hnn : 0 ≤ g x * g x := mul_self_nonneg (g x)
      constructor
      · intro hpos h0; simp [h0] at hpos
      · intro hne
        have : 0 < g x * g x := lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hne hne))
        omega
    dsimp only at hc
    rw [← hpos_iff, ← hc x, Finset.card_pos]
    constructor
    · intro hne
      obtain ⟨w, hw⟩ := Finset.Nonempty.of_image hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨List.ofFn w, List.length_ofFn, hw⟩
    · rintro ⟨w, hwlen, hVw⟩
      let bw : BitString (p.eval (encBits x).length) := fun i => w[i.val]'(by omega)
      have hbw : List.ofFn bw = w :=
        List.ext_getElem (List.length_ofFn.trans hwlen.symm) (fun _ hi _ => List.getElem_ofFn hi)
      exact Finset.Nonempty.image ⟨bw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hbw]⟩⟩ _
  -- Step 2: `PH ⊆ NP^{#P[1]} = NP^{C_=P[1]} ⊆ NP^{coNP} = Σ^P_2`
  apply Set.Subset.antisymm _ (SigmaP_subset_PH 2)
  intro L hL
  obtain ⟨f, hf, p, hbit⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  have hL_NP_SP1 : L ∈ ⋃ g ∈ SharpP encBits, NPWithFuncOracleQueries encNat g 1 encBits := by
    refine Set.mem_iUnion₂.mpr ⟨f, hf, 0, fun xw => (f xw.1).testBit (p.eval xw.1.length), ?_,
      fun x => by simp [hbit x]⟩
    have hpost : ComputableInPolyTime
        (fun z : (List Bool × List Bool) × ℕ => z.2.testBit (p.eval z.1.1.length))
        (encPair (encPair encBits encBits) encNat) encBool := by
      have hz1 := ComputableInPolyTime.fst (encPair encBits encBits) encNat
      have hz2 := ComputableInPolyTime.snd (encPair encBits encBits) encNat
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hz1
      have hp := (ComputableInPolyTime.unary_eval p).comp
        ((ComputableInPolyTime.length encBool (encL := encBits)).comp hx)
      have hbits := ComputableInPolyTime.natBits.comp hz2
      have hget := ComputableInPolyTime.bitsGetDWithInput hbits hp false
      convert hget using 1
      funext z
      dsimp only [Function.comp_apply]
      exact (BinarySub.bits_getD z.2 (p.eval z.1.1.length)).symm
    exact computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
      (SharpP.polyBoundedLength hf)
      ⟨Prod.fst, _, ComputableInPolyTime.fst encBits encBits, hpost, fun _ => rfl⟩
  rw [Corollary_np_oracle_chain.2.2.2.1, ← Corollary_np_oracle_chain.1] at hL_NP_SP1
  obtain ⟨A, hA, pA, VA, hVA, hLA⟩ := Set.mem_iUnion₂.mp hL_NP_SP1
  have hAc_NP : Aᶜ ∈ SigmaP 1 encBits := by rw [SigmaP_one]; exact hCeq_coNP hA
  have hL_Ac : L ∈ NPWithOracle Aᶜ encBits := by
    have hA_in_P : A ∈ PWithOracle Aᶜ encBits := by
      have hmem := computableInPolyTimeWithOracle_mem Aᶜ
      refine ⟨fun w => !@decide (w ∈ Aᶜ) (Classical.propDecidable _),
        hmem.map ComputableInPolyTime.bool_not, fun w => by simp⟩
    exact mem_NPWithOracle.mpr ⟨pA, VA,
      computableInPolyTimeWithOracle_subst_PWithOracle hA_in_P hVA.computableInPolyTimeWithOracle,
      hLA⟩
  exact NPWithOracle_subset_SigmaP_succ hAc_NP hL_Ac

/-- **Theorem 2.2(5)**: if `#P = GapP_+`, then `PH = Σ^P_2`. -/
theorem SharpP_eq_GapPPos_imp_PH_eq_SigmaP_two
    (hEq : SharpP encBits = GapPPos encBits) :
    PH encBits = SigmaP 2 encBits :=
  GapPPos_subset_SpanP_imp_PH_eq_SigmaP_two (hEq ▸ SharpP_subset_SpanP encBits)

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Non-degenerate inhabitation witness for all local function classes (`TotP`, `SpanP`, `GapP_+`,
`UPSV_t`, `NPSV_t`, `Low_f`) via the non-constant length function `x ↦ x.length`. -/
theorem nonvacuity_counting_function_classes :
    let f : List Bool → ℕ := fun x => x.length
    let fZ : List Bool → ℤ := fun x => (x.length : ℤ)
    f [] ≠ f [true, false] ∧
    f ∈ FPPos encBits ∧
    f ∈ TotP encBits ∧
    f ∈ SharpP encBits ∧
    f ∈ GapPPos encBits ∧
    f ∈ SpanP encBits ∧
    f ∈ UPSVt encBits encNat ∧
    f ∈ NPSVt encBits encNat ∧
    fZ ∈ LowFunc encIntBin (fun g => SharpPWithFuncOracle encIntBin g encBits) (SharpP encBits) ∧
    fZ ∈ LowFunc encIntBin (fun g => TotPWithFuncOracle encIntBin g encBits) (TotP encBits) ∧
    fZ ∈ LowFunc encIntBin (fun g => SpanPWithFuncOracle encIntBin g encBits) (SpanP encBits) := by
  dsimp only
  have hf_fp : (fun x : List Bool => x.length) ∈ FPPos encBits :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length encBool (encL := encBits))
  have hf_tot : (fun x : List Bool => x.length) ∈ TotP encBits :=
    FPPos_subset_TotP encBits hf_fp
  have hf_sp : (fun x : List Bool => x.length) ∈ SharpP encBits :=
    TotP_subset_SharpP encBits hf_tot
  have hf_gap : (fun x : List Bool => x.length) ∈ GapPPos encBits :=
    SharpP.natCast_mem_GapP hf_sp
  have hf_span : (fun x : List Bool => x.length) ∈ SpanP encBits :=
    SharpP_subset_SpanP encBits hf_sp
  have hf_upsv : (fun x : List Bool => x.length) ∈ UPSVt encBits encNat := by
    rw [UPSVt_eq_iUnion_FPPosWithOracle]
    exact Set.mem_iUnion₂.mpr ⟨∅, ⟨P_subset_UP empty_mem_P, P_subset_coUP empty_mem_P⟩,
      hf_fp.computableInPolyTimeWithOracle ∅⟩
  have hf_npsv : (fun x : List Bool => x.length) ∈ NPSVt encBits encNat :=
    UPSVt_subset_NPSVt encBits encNat hf_upsv
  have hfZ_fp : (fun x : List Bool => (x.length : ℤ)) ∈ FP encBits :=
    ComputableInPolyTime.intBin_natCast.comp hf_fp
  have hlow := LowFunc_counting_classes
  refine ⟨by decide, hf_fp, hf_tot, hf_sp, hf_gap, hf_span, hf_upsv, hf_npsv, ?_, ?_, ?_⟩
  · rw [hlow.1, UPSVt_eq_iUnion_FPWithOracle]
    exact Set.mem_iUnion₂.mpr ⟨∅, ⟨P_subset_UP empty_mem_P, P_subset_coUP empty_mem_P⟩,
      hfZ_fp.computableInPolyTimeWithOracle ∅⟩
  · rw [hlow.2.2.2.1]; exact hfZ_fp
  · rw [hlow.2.2.2.2, NPSVt_eq_iUnion_FPWithOracle]
    exact Set.mem_iUnion₂.mpr ⟨∅, ⟨P_subset_NP empty_mem_P, P_subset_coNP empty_mem_P⟩,
      hfZ_fp.computableInPolyTimeWithOracle ∅⟩

/-- Non-degenerate inhabitation witness for `LowLang` across all five counting classes via the
odd-length parity language `{ x | x.length % 2 = 1 }`. -/
theorem nonvacuity_low_languages :
    let L : Set (List Bool) := { x | x.length % 2 = 1 }
    [] ∉ L ∧ [true] ∈ L ∧
    L ∈ LowLang (fun A => SharpPWithOracle A encBits) (SharpP encBits) ∧
    L ∈ LowLang (fun A => GapPWithOracle A encBits) (GapP encBits) ∧
    L ∈ LowLang (fun A => GapPPosWithOracle A encBits) (GapPPos encBits) ∧
    L ∈ LowLang (fun A => SpanPWithOracle A encBits) (SpanP encBits) ∧
    L ∈ LowLang (fun A => TotPWithOracle A encBits) (TotP encBits) := by
  dsimp only
  have hL_P : ({ x : List Bool | x.length % 2 = 1 } : Set (List Bool)) ∈ P encBits := by
    have hlen := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length encBool (encL := encBits))
    have hbit : ComputableInPolyTime (fun x : List Bool => decide (x.length % 2 = 1))
        encBits encBool := by
      have h0 := ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.natBits.comp hlen) (.const 0) false
      convert h0 using 1
      funext x
      dsimp only [Function.comp_apply]
      rw [BinarySub.bits_getD, Nat.testBit_zero]
    exact ⟨_, hbit, fun x => by simp⟩
  have hlow := LowLang_counting_classes
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow.1]; exact ⟨P_subset_UP hL_P, P_subset_coUP hL_P⟩
  · rw [hlow.2.1]; exact UP_subset_SPP (P_subset_UP hL_P)
  · rw [hlow.2.2.1]; exact UP_subset_SPP (P_subset_UP hL_P)
  · rw [hlow.2.2.2.1]; exact ⟨P_subset_NP hL_P, P_subset_coNP hL_P⟩
  · rw [hlow.2.2.2.2]; exact hL_P

end Papers.arxiv_2507_04110
