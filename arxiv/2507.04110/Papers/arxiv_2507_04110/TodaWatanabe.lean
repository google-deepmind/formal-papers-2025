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

public import Papers.arxiv_2507_04110.SpanP
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# The Toda–Watanabe Reduction and Single-Query Functional Equivalence

This module proves the Toda–Watanabe (1992) 1-query reduction `SpanP ⊆ FP_+^{#P[1]}` via
Toda's random parity representation and exact modular counting recovery, and derives
Proposition 2.4 (`tur-eq`):
`FP^{#P[1]} = FP^{GapP[1]} = FP^{TotP[1]} = FP^{SpanP[1]}` (and the matching `FP_+` chain).

## Main results

* `Papers.arxiv_2507_04110.SharpP.polyBoundedLength`: `#P` functions have polynomially
  bounded binary output length.
* `Papers.arxiv_2507_04110.GapP.polyBoundedLength`: `GapP` functions have polynomially
  bounded signed-binary output length.
* `Papers.arxiv_2507_04110.SpanP_subset_FPPosWithSharpPQueries_one`: Toda–Watanabe reduction
  `SpanP ⊆ FP_+^{#P[1]}`.
* `Papers.arxiv_2507_04110.FPWithFuncOracleQueries_one_eq_chain`: Proposition 2.4 (`tur-eq`)
  for `FP`.
* `Papers.arxiv_2507_04110.FPPosWithFuncOracleQueries_one_eq_chain`: Proposition 2.4 (`tur-eq`)
  for `FP_+`.
-/

public section

namespace Papers.arxiv_2507_04110

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Output-length bounds for `#P` and `GapP` -/

/-- Every `#P` function has polynomially bounded binary encoding length. -/
theorem SharpP.polyBoundedLength {f : List Bool → ℕ} (hf : f ∈ SharpP encBits) :
    PolyBoundedLength encNat f := by
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hf
  refine ⟨p + 2, fun x => ?_⟩
  have h1 : (encNat (f x)).length = (f x).size := by
    change (f x).bits.length = (f x).size; rw [Nat.size_eq_bits_len]
  have h2 : (f x).size ≤ p.eval x.length + 1 := by
    rw [Nat.size_le]
    exact (hp x).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega

/-- Every `GapP` function has polynomially bounded signed-binary encoding length. -/
theorem GapP.polyBoundedLength {g : List Bool → ℤ} (hg : g ∈ GapP encBits) :
    PolyBoundedLength encIntBin g := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hgeq⟩ := hg
  obtain ⟨p₁, hp₁⟩ := SharpP.exists_le_two_pow hf₁
  obtain ⟨p₂, hp₂⟩ := SharpP.exists_le_two_pow hf₂
  refine ⟨p₁ + p₂ + 4, fun x => ?_⟩
  have hnatAbs : (g x).natAbs ≤ 2 ^ (p₁.eval x.length + p₂.eval x.length + 1) := by
    have h1 := hp₁ x
    have h2 := hp₂ x
    simp only [encBits_apply] at h1 h2
    have hpow : 2 ^ (p₁.eval x.length + p₂.eval x.length + 1) =
        2 * (2 ^ p₁.eval x.length * 2 ^ p₂.eval x.length) := by
      rw [pow_succ', pow_add]
    have hle1 : 2 ^ p₁.eval x.length ≤ 2 ^ p₁.eval x.length * 2 ^ p₂.eval x.length :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    have hle2 : 2 ^ p₂.eval x.length ≤ 2 ^ p₁.eval x.length * 2 ^ p₂.eval x.length :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
    rw [hgeq x]
    omega
  have hlen : (encIntBin (g x)).length = (g x).natAbs.size + 1 := length_encIntBin (g x)
  have hsize : (g x).natAbs.size ≤ p₁.eval x.length + p₂.eval x.length + 2 := by
    rw [Nat.size_le]
    exact hnatAbs.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat]; omega

/-! ### Toda–Watanabe 1992 (`SpanP ⊆ FP_+^{#P[1]}`) -/

/-- Exact integer rounding identity for the Toda–Watanabe counting recovery:
if `4 * |G - f * 2^R| ≤ 2^R`, then `(2 * G + 2^R) / 2^(R + 1) = f`. -/
private theorem toda_watanabe_rounding {f G R bad : ℕ}
    (hbad : 4 * bad ≤ 2 ^ R) (hlo : f * 2 ^ R ≤ G + bad) (hhi : G ≤ f * 2 ^ R + bad) :
    (2 * G + 2 ^ R) / 2 ^ (R + 1) = f := by
  have h2R : 1 ≤ 2 ^ R := Nat.one_le_two_pow
  have h2bad_lt : 2 * bad < 2 ^ R := by omega
  have hpow : 2 ^ (R + 1) = 2 * 2 ^ R := by ring
  have hge : f * 2 ^ (R + 1) ≤ 2 * G + 2 ^ R := by rw [hpow]; ring_nf; omega
  have hlt : 2 * G + 2 ^ R < (f + 1) * 2 ^ (R + 1) := by rw [hpow]; ring_nf; omega
  exact Nat.div_eq_of_lt_le hge hlt

/-- **Toda–Watanabe (1992)**: every `SpanP` function is computable in polynomial time with a
single query to a `#P` oracle. -/
theorem SpanP_subset_FPPosWithSharpPQueries_one {f : List Bool → ℕ} (hf : f ∈ SpanP encBits) :
    ∃ H ∈ SharpP encBits,
      ComputableInPolyTimeWithFuncOracleQueries encNat H 1 f encBits encNat := by
  classical
  obtain ⟨ℓ, R, hR, hcount⟩ := mem_SpanP_iff_exists_NP_fixedLen.mp hf
  obtain ⟨pw, VR, hVR, hRiff⟩ := mem_NP.mp hR
  let pwBound : Polynomial ℕ := pw.comp (Polynomial.C 2 * Polynomial.X + ℓ + Polynomial.C 2)
  let V : List Bool × List Bool → Bool := fun xz =>
    let u := xz.2.take (ℓ.eval xz.1.length)
    let w := (xz.2.drop (ℓ.eval xz.1.length)).take
      (pw.eval (encPair encBits encBits (xz.1, u)).length)
    VR ((xz.1, u), w)
  have hV : ComputableInPolyTime V (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hz := ComputableInPolyTime.snd encBits encBits
    have hℓ := ((ComputableInPolyTime.unary_eval ℓ).comp
      (ComputableInPolyTime.encoding_length encBits)).comp hx
    have hu := ComputableInPolyTime.bitsTakeWithInput hz hℓ
    have hxu := hx.prod hu
    have hpw := (ComputableInPolyTime.unary_eval pw).comp
      ((ComputableInPolyTime.encoding_length (encPair encBits encBits)).comp hxu)
    have hw := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hz hℓ) hpw
    exact hVR.comp (hxu.prod hw)
  obtain ⟨ρ, ζ, W, hW, hRep⟩ :=
    Toda.exists_isRandomParityRep_alternation hV [pwBound] true ℓ (ℓ + 2)
  let Rtot : Polynomial ℕ := ℓ + ρ
  let Kpoly : Polynomial ℕ := Rtot + 1
  let Hlen : Polynomial ℕ := Kpoly + (Kpoly + (Rtot + Kpoly * ζ))
  let Wpair : (List Bool × List Bool) × List Bool → Bool := fun p => W (p.1.1, p.1.2 ++ p.2)
  have hWpair : ComputableInPolyTime Wpair
      (encPair (encPair encBits encBits) encBits) encBool :=
    hW.comp (((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.fst (encPair encBits encBits) encBits)).prod
      (ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.snd encBits encBits).comp
          (ComputableInPolyTime.fst (encPair encBits encBits) encBits))
        (ComputableInPolyTime.snd (encPair encBits encBits) encBits)))
  let HV : List Bool × List Bool → Bool := fun xw =>
    Toda.countingTest (fun ur z => Wpair ((xw.1, ur), z))
      (Kpoly.eval xw.1.length) (Rtot.eval xw.1.length) (ζ.eval xw.1.length) xw.2
  have hHV : ComputableInPolyTime HV (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hw := ComputableInPolyTime.snd encBits encBits
    have hxlen := (ComputableInPolyTime.encoding_length encBits).comp hx
    exact Toda.computableInPolyTime_countingTest hWpair hx
      ((ComputableInPolyTime.unary_eval Kpoly).comp hxlen)
      ((ComputableInPolyTime.unary_eval Rtot).comp hxlen)
      ((ComputableInPolyTime.unary_eval ζ).comp hxlen) hw
  let H : List Bool → ℕ := fun x => Complexity.acceptCount HV x (Hlen.eval x.length)
  have hH : H ∈ SharpP encBits := mem_SharpP.mpr ⟨Hlen, HV, hHV, fun _ => rfl⟩
  have hrecover (x : List Bool) :
      (2 * (H x % 2 ^ Kpoly.eval x.length) + 2 ^ ρ.eval x.length) /
        2 ^ (ρ.eval x.length + 1) = f x := by
    set L := ℓ.eval x.length
    set Rr := ρ.eval x.length
    set Z := ζ.eval x.length
    set R0 := Rtot.eval x.length
    set K := Kpoly.eval x.length
    have hR0 : R0 = L + Rr := by simp [R0, Rtot, L, Rr]
    have hK : K = R0 + 1 := by simp [K, Kpoly, R0]
    have hHlen : Hlen.eval x.length = K + (K + (R0 + K * Z)) := by
      simp [Hlen, K, R0, Z]
    let G := (Finset.univ.filter fun ur : BitString R0 =>
      Odd (Finset.univ.filter fun z : BitString Z =>
        W (x, List.ofFn ur ++ List.ofFn z) = true).card).card
    have hHmod : H x % 2 ^ K = G := by
      have hH_eq : H x = Complexity.acceptCount HV x (K + (K + (R0 + K * Z))) := by
        unfold H; rw [hHlen]
      have hcast : (H x : ZMod (2 ^ K)) = (G : ZMod (2 ^ K)) := by
        rw [hH_eq]
        simpa only [HV, Wpair, Complexity.acceptCount, G] using
          Toda.cast_card_filter_countingTest (fun ur z => W (x, ur ++ z)) K R0 Z
      have hGlt : G < 2 ^ K := by
        have hGle : G ≤ 2 ^ R0 := (Finset.card_le_univ _).trans_eq (by simp)
        have : 2 ^ K = 2 * 2 ^ R0 := by rw [hK, pow_succ']
        have := Nat.one_le_two_pow (n := R0)
        omega
      rw [← Nat.mod_eq_of_lt hGlt]
      exact (ZMod.natCast_eq_natCast_iff' (H x) G (2 ^ K)).mp hcast
    rw [hHmod]
    have halt_iff (u : List Bool) (hu : u.length = L) :
        Alternation true ([pwBound].map fun p => p.eval x.length)
          (fun w => V (x, u ++ w) = true) ↔ (x, u) ∈ R := by
      simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_nil,
        List.append_nil]
      rw [hRiff (x, u)]
      have hpair_le : (encPair encBits encBits (x, u)).length ≤
          (Polynomial.C 2 * Polynomial.X + ℓ + Polynomial.C 2).eval x.length := by
        simp only [length_encPair, encBits_apply, hu, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]; omega
      have hpw_le : pw.eval (encPair encBits encBits (x, u)).length ≤ pwBound.eval x.length := by
        simpa [pwBound, Polynomial.eval_comp] using poly_eval_mono pw hpair_le
      constructor
      · rintro ⟨w, hwlen, hVw⟩
        refine ⟨w.take (pw.eval (encPair encBits encBits (x, u)).length),
          by rw [List.length_take]; omega, ?_⟩
        dsimp only [V] at hVw
        rw [show ℓ.eval x.length = L from rfl, ← hu, List.take_left, List.drop_left] at hVw
        exact hVw
      · rintro ⟨w, hwlen, hVRw⟩
        let wpad := w ++ List.replicate (pwBound.eval x.length - w.length) false
        refine ⟨wpad, by simp [wpad]; omega, ?_⟩
        have htake : wpad.take (pw.eval (encPair encBits encBits (x, u)).length) = w := by
          rw [← hwlen]; simp [wpad]
        dsimp only [V]
        rw [show ℓ.eval x.length = L from rfl, ← hu, List.take_left, List.drop_left, htake]
        exact hVRw
    let goodU : BitString L → ℕ := fun u =>
      (Finset.univ.filter fun r : BitString Rr =>
        Odd (Complexity.acceptCount (fun y => W (y.1, List.ofFn u ++ List.ofFn r ++ y.2))
          x Z)).card
    let badU : BitString L → ℕ := fun u =>
      (Finset.univ.filter fun r : BitString Rr =>
        ¬(Odd (Complexity.acceptCount (fun y => W (y.1, List.ofFn u ++ List.ofFn r ++ y.2))
          x Z) ↔ (x, List.ofFn u) ∈ R)).card
    have hG_sum : G = ∑ u : BitString L, goodU u := by
      have hsp := BitString.card_filter_ofFn_add L Rr
        (fun u r => Odd (Finset.univ.filter fun z : BitString Z =>
          W (x, (u ++ r) ++ List.ofFn z) = true).card)
      have hG_eq : G = (Finset.univ.filter fun ur : BitString (L + Rr) =>
          Odd (Finset.univ.filter fun z : BitString Z =>
            W (x, ((List.ofFn ur).take L ++ (List.ofFn ur).drop L) ++ List.ofFn z) =
              true).card).card := by
        have hstep : G = (Finset.univ.filter fun ur : BitString (L + Rr) =>
            Odd (Finset.univ.filter fun z : BitString Z =>
              W (x, List.ofFn ur ++ List.ofFn z) = true).card).card :=
          congrArg (fun n => (Finset.univ.filter fun ur : BitString n =>
            Odd (Finset.univ.filter fun z : BitString Z =>
              W (x, List.ofFn ur ++ List.ofFn z) = true).card).card) hR0
        rw [hstep]
        congr 1; ext ur; simp [List.take_append_drop]
      rw [hG_eq, hsp]
      rfl
    have hbad_u (u : BitString L) : 2 ^ (L + 2) * badU u ≤ 2 ^ Rr := by
      have h1 := hRep x (List.ofFn u) List.length_ofFn
      simp only [Polynomial.eval_add, Polynomial.eval_ofNat, encBits_apply] at h1
      have hcongr : badU u = (Finset.univ.filter fun r : BitString Rr =>
          ¬(Odd (Complexity.acceptCount (fun y => W (y.1, List.ofFn u ++ List.ofFn r ++ y.2))
            x Z) ↔ Alternation true ([pwBound].map fun p => p.eval x.length)
              (fun w => V (x, List.ofFn u ++ w) = true))).card := by
        unfold badU; congr 1; ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          halt_iff (List.ofFn u) List.length_ofFn]
      rw [hcongr]; exact h1
    set badTot := ∑ u : BitString L, badU u
    have hbad_tot : 4 * badTot ≤ 2 ^ Rr := by
      have hsum_le : 2 ^ (L + 2) * badTot ≤ 2 ^ L * 2 ^ Rr := by
        calc 2 ^ (L + 2) * badTot
            = ∑ u : BitString L, 2 ^ (L + 2) * badU u := by rw [Finset.mul_sum]
          _ ≤ ∑ _ : BitString L, 2 ^ Rr := Finset.sum_le_sum fun u _ => hbad_u u
          _ = 2 ^ L * 2 ^ Rr := by simp
      have hpow_split : 2 ^ (L + 2) = 2 ^ L * 4 := by ring
      rw [hpow_split, mul_assoc] at hsum_le
      exact Nat.le_of_mul_le_mul_left hsum_le (Nat.pos_of_ne_zero (by positivity))
    have hterm_bounds (u : BitString L) :
        (if (x, List.ofFn u) ∈ R then 2 ^ Rr else 0) ≤ goodU u + badU u ∧
        goodU u ≤ (if (x, List.ofFn u) ∈ R then 2 ^ Rr else 0) + badU u := by
      by_cases huR : (x, List.ofFn u) ∈ R
      · have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (BitString Rr)))
          (fun r => Odd (Complexity.acceptCount
            (fun y => W (y.1, List.ofFn u ++ List.ofFn r ++ y.2)) x Z))
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
        have hbad_eq : badU u = (Finset.univ.filter fun r : BitString Rr =>
            ¬Odd (Complexity.acceptCount
              (fun y => W (y.1, List.ofFn u ++ List.ofFn r ++ y.2)) x Z)).card := by
          unfold badU; congr 1; ext r; simp [huR]
        simp only [huR, ↓reduceIte, goodU]
        rw [hbad_eq]; omega
      · have hbad_eq : badU u = goodU u := by
          unfold badU goodU; congr 1; ext r; simp [huR]
        simp only [huR, ↓reduceIte, hbad_eq]; omega
    have hfx_eq :
        f x * 2 ^ Rr = ∑ u : BitString L, if (x, List.ofFn u) ∈ R then 2 ^ Rr else 0 := by
      have hc : (Finset.univ.filter fun u : BitString L => (x, List.ofFn u) ∈ R).card = f x := by
        convert hcount x <;> exact (encBits_apply x).symm
      rw [← hc, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases hu : (x, List.ofFn u) ∈ R <;> simp only [hu, ↓reduceIte, one_mul, zero_mul]
    have hlo : f x * 2 ^ Rr ≤ G + badTot := by
      rw [hfx_eq, hG_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => (hterm_bounds u).1
    have hhi : G ≤ f x * 2 ^ Rr + badTot := by
      rw [hfx_eq, hG_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => (hterm_bounds u).2
    exact toda_watanabe_rounding hbad_tot hlo hhi
  refine ⟨H, hH, ?_⟩
  let post : List Bool × ℕ → ℕ := fun xh =>
    (2 * (xh.2 % 2 ^ Kpoly.eval xh.1.length) + 2 ^ ρ.eval xh.1.length) /
      2 ^ (ρ.eval xh.1.length + 1)
  have hpost : ComputableInPolyTime post (encPair encBits encNat) encNat := by
    have hx := ComputableInPolyTime.fst encBits encNat
    have hh := ComputableInPolyTime.snd encBits encNat
    have hxlen := (ComputableInPolyTime.encoding_length encBits).comp hx
    have hK := ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.unary_eval Kpoly).comp hxlen)
    have hR := ComputableInPolyTime.binary_two_pow.comp
      ((ComputableInPolyTime.unary_eval ρ).comp hxlen)
    have hR1 := ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp
        (((ComputableInPolyTime.unary_eval ρ).comp hxlen).prod (.const 1)))
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (.const 2) (ComputableInPolyTime.binary_mod' hh hK))
        hR)
      hR1
  exact computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
    (SharpP.polyBoundedLength hH)
    ⟨id, post, ComputableInPolyTime.id', hpost, fun x => (hrecover x).symm⟩

/-! ### Proposition 2.4 (`tur-eq`) -/

/-- **Proposition 2.4 (`tur-eq`)** (for `FP`):
`FP^{#P[1]} = FP^{GapP[1]} = FP^{TotP[1]} = FP^{SpanP[1]}`. -/
theorem FPWithFuncOracleQueries_one_eq_chain :
    (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ g ∈ GapP encBits, FPWithFuncOracleQueries encIntBin g 1 encBits) ∧
    (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ t ∈ TotP encBits, FPWithFuncOracleQueries encNat t 1 encBits) ∧
    (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ s ∈ SpanP encBits, FPWithFuncOracleQueries encNat s 1 encBits) := by
  have h1 : (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ g ∈ GapP encBits, FPWithFuncOracleQueries encIntBin g 1 encBits) := by
    apply Set.Subset.antisymm
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨f, hf, hh⟩ := hh
      obtain ⟨q1, q2, hq1, hq2, hfeq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.intBin hh
      refine ⟨fun x => (f x : ℤ), SharpP.natCast_mem_GapP hf,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.intBin
          (GapP.polyBoundedLength (SharpP.natCast_mem_GapP hf))
          ⟨q1, _, hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encIntBin).prod
              (ComputableInPolyTime.intBin_toNat.comp
                (ComputableInPolyTime.snd encBits encIntBin))),
            fun x => by simpa using hfeq x⟩⟩
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨g, hg, hh⟩ := hh
      obtain ⟨q1, q2, hq1, hq2, hgeq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.intBin hh
      obtain ⟨f, hf, k, hk, hgk⟩ := mem_GapP_iff_exists_SharpP_sub_FPPos.mp hg
      refine ⟨f, hf,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (SharpP.polyBoundedLength hf)
          ⟨q1, _, hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encNat).prod
              (ComputableInPolyTime.intBin_sub'
                (ComputableInPolyTime.intBin_natCast.comp
                  (ComputableInPolyTime.snd encBits encNat))
                (ComputableInPolyTime.intBin_natCast.comp
                  (hk.comp (hq1.comp (ComputableInPolyTime.fst encBits encNat)))))),
            fun x => by rw [hgeq x, hgk (q1 x)]; rfl⟩⟩
  have h2 : (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ t ∈ TotP encBits, FPWithFuncOracleQueries encNat t 1 encBits) := by
    apply Set.Subset.antisymm
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨f, hf, hh⟩ := hh
      obtain ⟨q1, q2, hq1, hq2, hfeq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.intBin hh
      obtain ⟨p, hshift⟩ := SharpP_add_two_pow_sub_one_mem_TotP hf
      have hpow_sub : ComputableInPolyTime
          (fun x : List Bool => 2 ^ p.eval (q1 x).length - 1) encBits encNat :=
        ComputableInPolyTime.binary_sub'
          (ComputableInPolyTime.binary_two_pow.comp
            ((ComputableInPolyTime.unary_eval p).comp
              ((ComputableInPolyTime.encoding_length encBits).comp hq1)))
          (.const 1)
      refine ⟨fun x => f x + (2 ^ p.eval x.length - 1), hshift,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (TotP.polyBoundedLength hshift)
          ⟨q1, _, hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encNat).prod
              (ComputableInPolyTime.binary_sub'
                (ComputableInPolyTime.snd encBits encNat)
                (hpow_sub.comp (ComputableInPolyTime.fst encBits encNat)))),
            fun x => by simp [hfeq x]⟩⟩
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨t, ht, hh⟩ := hh
      exact ⟨t, TotP_subset_SharpP encBits ht, hh⟩
  have h3 : (⋃ f ∈ SharpP encBits, FPWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ s ∈ SpanP encBits, FPWithFuncOracleQueries encNat s 1 encBits) := by
    apply Set.Subset.antisymm
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨f, hf, hh⟩ := hh
      exact ⟨f, SharpP_subset_SpanP encBits hf, hh⟩
    · rintro h hh
      simp only [Set.mem_iUnion] at hh ⊢
      obtain ⟨s, hs, hh⟩ := hh
      obtain ⟨q1, q2, hq1, hq2, hseq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.intBin hh
      obtain ⟨H, hH, hTW⟩ := SpanP_subset_FPPosWithSharpPQueries_one hs
      obtain ⟨r1, r2, hr1, hr2, hTW_eq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.nat hTW
      refine ⟨H, hH,
        computableInPolyTimeWithFuncOracleQueries_of_metricReducible Decoder.nat
          (SharpP.polyBoundedLength hH)
          ⟨r1 ∘ q1, _, hr1.comp hq1,
            hq2.comp ((ComputableInPolyTime.fst encBits encNat).prod
              (hr2.comp ((hq1.comp (ComputableInPolyTime.fst encBits encNat)).prod
                (ComputableInPolyTime.snd encBits encNat)))),
            fun x => by rw [hseq x, hTW_eq (q1 x)]; rfl⟩⟩
  exact ⟨h1, h2, h3⟩

/-- **Proposition 2.4 (`tur-eq`)** (for `FP_+`):
`FP_+^{#P[1]} = FP_+^{GapP[1]} = FP_+^{TotP[1]} = FP_+^{SpanP[1]}`. -/
theorem FPPosWithFuncOracleQueries_one_eq_chain :
    (⋃ f ∈ SharpP encBits, FPPosWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ g ∈ GapP encBits, FPPosWithFuncOracleQueries encIntBin g 1 encBits) ∧
    (⋃ f ∈ SharpP encBits, FPPosWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ t ∈ TotP encBits, FPPosWithFuncOracleQueries encNat t 1 encBits) ∧
    (⋃ f ∈ SharpP encBits, FPPosWithFuncOracleQueries encNat f 1 encBits) =
      (⋃ s ∈ SpanP encBits, FPPosWithFuncOracleQueries encNat s 1 encBits) := by
  obtain ⟨h1, h2, h3⟩ := FPWithFuncOracleQueries_one_eq_chain
  have lift {γ : Type} {outF : γ ↪ List Bool} (D : Decoder outF)
      {C : Set (List Bool → γ)} (hbd : ∀ f ∈ C, PolyBoundedLength outF f)
      {h : List Bool → ℕ} :
      h ∈ (⋃ f ∈ C, FPPosWithFuncOracleQueries outF f 1 encBits) ↔
        (fun x => (h x : ℤ)) ∈ (⋃ f ∈ C, FPWithFuncOracleQueries outF f 1 encBits) := by
    simp only [Set.mem_iUnion, mem_FPPosWithFuncOracleQueries_iff, mem_FPWithFuncOracleQueries_iff]
    constructor
    · rintro ⟨f, hf, hh⟩
      obtain ⟨q1, q2, hq1, hq2, heq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.nat hh
      exact ⟨f, hf, computableInPolyTimeWithFuncOracleQueries_of_metricReducible D (hbd f hf)
        ⟨q1, _, hq1, ComputableInPolyTime.intBin_natCast.comp hq2, fun x => by simp [heq x]⟩⟩
    · rintro ⟨f, hf, hh⟩
      obtain ⟨q1, q2, hq1, hq2, heq⟩ :=
        computableInPolyTimeWithFuncOracleQueries_one_to_metricReducible Decoder.intBin hh
      exact ⟨f, hf, computableInPolyTimeWithFuncOracleQueries_of_metricReducible D (hbd f hf)
        ⟨q1, _, hq1, ComputableInPolyTime.intBin_toNat.comp hq2, fun x => by
          have := congrArg Int.toNat (heq x); simpa using this⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · ext h
    rw [lift Decoder.nat (fun f hf => SharpP.polyBoundedLength hf),
      lift Decoder.intBin (fun g hg => GapP.polyBoundedLength hg), h1]
  · ext h
    rw [lift Decoder.nat (fun f hf => SharpP.polyBoundedLength hf),
      lift Decoder.nat (fun t ht => TotP.polyBoundedLength ht), h2]
  · ext h
    rw [lift Decoder.nat (fun f hf => SharpP.polyBoundedLength hf),
      lift Decoder.nat (fun s hs => SpanP.polyBoundedLength hs), h3]

end Papers.arxiv_2507_04110
