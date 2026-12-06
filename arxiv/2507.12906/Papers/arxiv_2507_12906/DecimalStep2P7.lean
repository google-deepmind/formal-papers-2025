module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouèssi Norbert Adédji, Marija Bliznac
   Trebješanin, Jelena Pleština, "Thabit and Williams Numbers Base $b$ as a Sum or Difference
   of Two $g$-Repdigits", arXiv:2507.12906, https://arxiv.org/abs/2507.12906, DOI:
   https://doi.org/10.1007/s10474-026-01610-1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12906.Defs
public import Papers.arxiv_2507_12906.PadicLog

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Decimal Step-2 $7$-Adic Reduction for Base $b = 7$

This module proves the Step-2 $7$-adic logarithm congruence eliminations and resulting exponent
bounds $n \le 47$ for base $b = 7$ and decimal repdigits ($g = 10$) in both the sum and
difference equations, under standard Lean axioms, supporting Subsections 3.1 and 4.1 of
Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena Pleština, *Thabit and Williams
Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits* (`arXiv:2507.12906`).

Using the truncated $7$-adic logarithm homomorphism at modulus $M = 7^{46}$ (degree $K = 22$,
Fermat-Euler lift $s = 2$ with exponent $e = 42$, scaling $v_{\max} = 1$, valuation
$v_7(7 \log_7(10^{42})) = 3$), every congruence $10^l A \equiv C \pmod{7^{48}}$ with
$1 \le |C| \le 27$ cancels at most one factor of $7$, descends to modulus $7^{46}$, and pins
$l \bmod 7^{43}$ uniquely. Since $7^{43} > 2.18 \cdot 10^{36} > 10^{32}$, precomputed target
logarithms for the $24$ unit residues in $\{1, \dots, 27\}$ together with modular Horner
evaluation eliminate every tuple with $0 \le k \le 39$ and $1 \le l < 10^{32}$, leaving only
$n \le 47$ for both sum and difference solutions in base $b = 7$.

## Main declarations

- `Papers.arxiv_2507_12906.decimal_sum_p7_step2`: $7$-adic congruence elimination for the
  decimal sum equation at modulus $7^{48}$ with gap $k \le 39$ and $1 \le l < 10^{32}$.
- `Papers.arxiv_2507_12906.decimal_sum_b7_n_le_of_gap`: exponent bound $n \le 47$ for decimal
  sum solutions in base $b = 7$ with $l \le m$, $m - l \le 39$, and $l < 10^{32}$.
- `Papers.arxiv_2507_12906.decimal_diff_p7_step2`: $7$-adic congruence elimination for the
  decimal difference equation at modulus $7^{48}$ with gap $k \le 39$, $1 \le m < 10^{32}$, and
  $(k, m) \ne (0, 1)$.
- `Papers.arxiv_2507_12906.decimal_diff_b7_n_le_of_gap`: exponent bound $n \le 47$ for decimal
  difference solutions in base $b = 7$ with $m \le l$, $l - m \le 39$, and $m < 10^{32}$.

## Source correspondence

- `main.tex` (Subsection 3.1, `\label{eq:jdba_reduction_2}`,
  lines 835–856): `Papers.arxiv_2507_12906.decimal_sum_p7_step2`,
  `Papers.arxiv_2507_12906.decimal_sum_b7_n_le_of_gap`.
- `main.tex` (Subsection 4.1, `\label{ineq:diff_final_app}`,
  lines 1237–1246): `Papers.arxiv_2507_12906.decimal_diff_p7_step2`,
  `Papers.arxiv_2507_12906.decimal_diff_b7_n_le_of_gap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Private $7$-adic logarithm parameters and verified coefficients -/

private def p7Mod : ℕ := 749048330965186233494494102694564493649
private def p7LMod : ℕ := 2183814375991796599109312252753832343
private def p7Bound : ℕ := 100000000000000000000000000000000
private def p7InvL10 : ℕ := 1754283030340880905679233436290453691

private def p7RevCoeffs : List ℕ := [
  715000679557677768335653461662993380301,
  499365553976790822329662735129709662433,
  112357249644777935024174115404184674047,
  709624734598597484363204939394850572931,
  41613796164732568527471894594142471869,
  616863331383094545230759849277876641829,
  327708644797268977153841169928871965971,
  99873110795358164465932547025941932487,
  374524165482593116747247051347282246824,
  460952819055499220611996370888962765323,
  436944859729691969538454893238495954628,
  68095302815016930317681282063142226696,
  224714499289555870048348230808369348094,
  665820738635721096439550313506279549911,
  655417289594537954307682339857743931942,
  1,
  124841388494197705582415683782427415607,
  299619332386074493397797641077825797461,
  561786248223889675120870577020923370235,
  499365553976790822329662735129709662435,
  374524165482593116747247051347282246821,
  7
]

private def lcOfNat : ℕ → ℕ
  | 1 => 0
  | 2 => 153155405105791775880493524239814248394
  | 3 => 405225636242042546979350113150228103389
  | 4 => 306310810211583551760987048479628496788
  | 5 => 57338184483024769211881367960676789272
  | 6 => 558381041347834322859843637390042351783
  | 8 => 459466215317375327641480572719442745182
  | 9 => 61402941518898860464206123605891713129
  | 10 => 210493589588816545092374892200491037666
  | 11 => 378132014363393436439609311839373459944
  | 12 => 711536446453626098740337161629856600177
  | 13 => 286618023164705225395362395625527199919
  | 15 => 462563820725067316191231481110904892661
  | 16 => 612621620423167103521974096959256993576
  | 17 => 676576428279091618439756598652792363381
  | 18 => 214558346624690636344699647845705961523
  | 19 => 190496950742234210754403175755963047339
  | 20 => 363648994694608320972868416440305286060
  | 22 => 531287419469185212320102836079187708338
  | 23 => 549382555760996352320793315014226325967
  | 24 => 115643520594231641126336583175106354922
  | 25 => 114676368966049538423762735921353578544
  | 26 => 439773428270497001275855919865341448313
  | 27 => 466628577760941407443556236756119816518
  | _ => 0

private lemma p7Mod_eq : p7Mod = 7 ^ 46 := by decide
private lemma p7LMod_eq : p7LMod = 7 ^ (46 - 3) := by decide
private lemma p7Bound_eq : p7Bound = 10 ^ 32 := by decide
private lemma p7Bound_lt_p7LMod : p7Bound < p7LMod := by decide

private lemma p7_checkLogCoeffs :
    checkLogCoeffs 7 1 (7 ^ 46) p7RevCoeffs = true := by decide

private lemma p7_L10_dvd :
    7 ^ 3 ∣ hornerLogMod (7 ^ 46) p7RevCoeffs (10 ^ 42 % 7 ^ 46) := by decide

private lemma p7_invL10_ok :
    ((hornerLogMod (7 ^ 46) p7RevCoeffs (10 ^ 42 % 7 ^ 46) / 7 ^ 3) * p7InvL10) %
      (7 ^ (46 - 3)) = 1 := by decide

/-! ### Fast modular 42nd power, Euler lift, and $7$-adic elimination bridge -/

private def pow42Mod (M a : ℕ) : ℕ :=
  let x := a % M
  let x2 := (x * x) % M
  let x3 := (x2 * x) % M
  let x6 := (x3 * x3) % M
  let y2 := (x6 * x6) % M
  let y3 := (y2 * x6) % M
  let y6 := (y3 * y3) % M
  (y6 * x6) % M

private lemma pow42Mod_eq (M a : ℕ) : pow42Mod M a = a ^ 42 % M := by
  unfold pow42Mod
  simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
  congr 1; ring

private lemma pow42Mod_natAbs_eq_int_emod (M : ℕ) (x : ℤ) :
    ((x ^ 42).emod (M : ℤ)).toNat = pow42Mod M x.natAbs := by
  have hpow : x ^ 42 = ((x.natAbs ^ 42 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq x with h | h
    · conv_lhs => rw [h]
      push_cast; rfl
    · conv_lhs => rw [h]
      rw [neg_pow, show (-1 : ℤ) ^ 42 = 1 by norm_num, one_mul]
      push_cast; rfl
  rw [hpow, pow42Mod_eq]
  change ((((x.natAbs ^ 42 : ℕ) : ℤ) % (M : ℤ))).toNat = x.natAbs ^ 42 % M
  rw [← Int.natCast_emod, Int.toNat_natCast]

private lemma fortyNine_dvd_pow_42_sub_one_of_not_seven_dvd {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) :
    (7 : ℤ) ^ 2 ∣ x ^ 42 - 1 := by
  obtain ⟨t, ht⟩ := seven_dvd_pow_six_sub_one_of_not_seven_dvd hx
  have h6 : x ^ 6 = 1 + 7 * t := by linarith
  refine ⟨t + 21 * t ^ 2 + 245 * t ^ 3 + 1715 * t ^ 4 + 7203 * t ^ 5 +
    16807 * t ^ 6 + 16807 * t ^ 7, ?_⟩
  rw [show x ^ 42 = (x ^ 6) ^ 7 by ring, h6]; ring

private lemma lcOfNat_eq {c : ℕ} (hc0 : c ≠ 0) (hc_le : c ≤ 27) (hc7 : c % 7 ≠ 0) :
    lcOfNat c = hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod c) := by
  have hlist : (List.range 28).all (fun x ↦
      (x == 0) || (x % 7 == 0) ||
        (lcOfNat x == hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod x))) = true := by
    decide
  have hx := List.all_eq_true.mp hlist c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with (h0 | h7) | heq
  · exact absurd h0 hc0
  · exact absurd h7 hc7
  · exact heq

private def checkLogDiff (la lc : ℕ) (allowOne : Bool) : Bool :=
  let dL := (lc + p7Mod - la) % p7Mod
  if dL % 343 != 0 then true
  else
    let l0 := ((dL / 343) * p7InvL10) % p7LMod
    (l0 == 0) || (allowOne && l0 == 1) || Nat.ble p7Bound l0

private def checkTwoSigns7 (a cMinus cPlus : ℕ) (allowOne : Bool) : Bool :=
  if a % 7 != 0 then
    let nM := cMinus != 0 && cMinus % 7 != 0
    let nP := cPlus != 0 && cPlus % 7 != 0
    if !nM && !nP then true
    else
      let la := hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod a)
      (!nM || checkLogDiff la (lcOfNat cMinus) allowOne) &&
      (!nP || checkLogDiff la (lcOfNat cPlus) allowOne)
  else
    let a1 := a / 7
    if a1 % 7 == 0 then true
    else
      let nM := cMinus != 0 && cMinus % 7 == 0
      let nP := cPlus != 0 && cPlus % 7 == 0
      if !nM && !nP then true
      else
        let la := hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod a1)
        (!nM || checkLogDiff la (lcOfNat (cMinus / 7)) allowOne) &&
        (!nP || checkLogDiff la (lcOfNat (cPlus / 7)) allowOne)

private lemma false_of_checkLogDiff {a0 l : ℕ} {C0 : ℤ} {allowOne : Bool}
    (ha0 : a0 % 7 ≠ 0) (hC0_ne : C0 ≠ 0) (hC0_le : C0.natAbs ≤ 27) (hC0_7 : C0.natAbs % 7 ≠ 0)
    (hl₁ : 1 ≤ l) (hl₂ : l < 10 ^ 32)
    (hallow : allowOne = false ∨ l ≠ 1)
    (hcong : (10 : ℤ) ^ l * (a0 : ℤ) ≡ C0 [ZMOD ((7 ^ 46 : ℕ) : ℤ)])
    (hcheck : checkLogDiff (hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod a0))
      (lcOfNat C0.natAbs) allowOne = true) : False := by
  have ha0_ndvd : ¬ (7 : ℤ) ∣ (a0 : ℤ) := fun hd ↦
    ha0 (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
  have h10_ndvd : ¬ (7 : ℤ) ∣ (10 : ℤ) := by decide
  have hpadic := l_modEq_of_pow_mul_modEq (p := 7) (s := 2) (e := 42) (vMax := 1) (mExp := 46)
    (r := 46) (v10 := 3) (invL10 := p7InvL10) (revCoeffs := p7RevCoeffs)
    (by decide) (by decide) p7_checkLogCoeffs (by omega) (by omega)
    (fortyNine_dvd_pow_42_sub_one_of_not_seven_dvd h10_ndvd)
    (fortyNine_dvd_pow_42_sub_one_of_not_seven_dvd ha0_ndvd)
    p7_L10_dvd p7_invL10_ok hcong
  dsimp only at hpadic
  rw [pow42Mod_natAbs_eq_int_emod, pow42Mod_natAbs_eq_int_emod, Int.natAbs_natCast,
    ← p7Mod_eq, ← p7LMod_eq, ← lcOfNat_eq (Int.natAbs_ne_zero.mpr hC0_ne) hC0_le hC0_7] at hpadic
  rcases hpadic with ⟨hdL_dvd, hl_mod⟩
  set la := hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod a0)
  set lc := lcOfNat C0.natAbs
  set dL := (lc + p7Mod - la) % p7Mod
  have hdL_mod : dL % 343 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdL_dvd)
  have hl_lt : l < p7LMod := (p7Bound_eq.symm ▸ hl₂).trans p7Bound_lt_p7LMod
  have hl_eq : l = ((dL / 343) * p7InvL10) % p7LMod := by
    rw [show (7 : ℕ) ^ 3 = 343 by norm_num] at hl_mod
    rw [← Nat.mod_eq_of_lt hl_lt, hl_mod]
  unfold checkLogDiff at hcheck
  have hcond : (dL % 343 != 0) = false := by simp [hdL_mod]
  change (if dL % 343 != 0 then true
    else
      let l0 := ((dL / 343) * p7InvL10) % p7LMod
      (l0 == 0) || (allowOne && l0 == 1) || Nat.ble p7Bound l0) = true at hcheck
  rw [hcond] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte, ← hl_eq, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq] at hcheck
  rcases hcheck with (h0 | ⟨ha, h1⟩) | hge
  · omega
  · rcases hallow with rfl | hne
    · cases ha
    · exact hne h1
  · rw [p7Bound_eq] at hge; omega

private lemma false_of_checkTwoSigns7 {a cMinus cPlus l : ℕ} {C : ℤ} {allowOne : Bool}
    (hC_mem : C.natAbs = cMinus ∨ C.natAbs = cPlus)
    (hC_ne : C ≠ 0) (hC_le : C.natAbs ≤ 27)
    (hl₁ : 1 ≤ l) (hl₂ : l < 10 ^ 32)
    (hallow : allowOne = false ∨ l ≠ 1)
    (hcong : (10 : ℤ) ^ l * (a : ℤ) ≡ C [ZMOD ((7 ^ 48 : ℕ) : ℤ)])
    (hcheck : checkTwoSigns7 a cMinus cPlus allowOne = true) : False := by
  have hC_pos : C.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hC_ne
  have hC_n49 : ¬ (49 : ℤ) ∣ C := by
    intro hd
    have h49 : 49 ∣ C.natAbs := Int.ofNat_dvd_left.mp hd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hC_pos) h49
    omega
  by_cases ha7 : a % 7 = 0
  · have ha_dvd : (7 : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero ha7)
    have hcong7 : (10 : ℤ) ^ l * (a : ℤ) ≡ C [ZMOD (7 : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (dvd_pow_self 7 (by omega)))
    have hC_dvd : (7 : ℤ) ∣ C := hcong7.dvd_iff.mp (dvd_mul_of_dvd_right ha_dvd _)
    have hC7 : C.natAbs % 7 = 0 := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd_left.mp hC_dvd)
    have ha1_7 : (a / 7) % 7 ≠ 0 := by
      intro hdiv
      have ha49 : 49 ∣ a := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
        exact ⟨q, by have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha7); omega⟩
      have h49_dvd : 49 ∣ 7 ^ 48 := by
        rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 7 (by omega)
      have hcong49 : (10 : ℤ) ^ l * (a : ℤ) ≡ C [ZMOD (49 : ℤ)] :=
        hcong.of_dvd (Int.ofNat_dvd.mpr h49_dvd)
      exact hC_n49 (hcong49.dvd_iff.mp (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr ha49) _))
    set C0 : ℤ := C / 7
    have hC_eq : 7 * C0 = C := Int.mul_ediv_cancel' hC_dvd
    have hC0_ne : C0 ≠ 0 := fun h0 ↦ hC_ne (by rw [← hC_eq, h0, mul_zero])
    have hC0_abs : C0.natAbs = C.natAbs / 7 := by
      have hmul : C.natAbs = 7 * C0.natAbs := by
        rw [← hC_eq, Int.natAbs_mul]; rfl
      rw [hmul, Nat.mul_div_right _ (by omega)]
    have hC0_le : C0.natAbs ≤ 27 := by rw [hC0_abs]; exact (Nat.div_le_self _ _).trans hC_le
    have hC0_7 : C0.natAbs % 7 ≠ 0 := by
      intro hdiv
      have h7_C0 : (7 : ℤ) ∣ C0 := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero hdiv)
      obtain ⟨q, hq⟩ := h7_C0
      exact hC_n49 ⟨q, by linarith⟩
    have hcong46 : (10 : ℤ) ^ l * ((a / 7 : ℕ) : ℤ) ≡ C0 [ZMOD ((7 ^ 46 : ℕ) : ℤ)] := by
      have ha_eq : (a : ℤ) = 7 * ((a / 7 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha7)).symm
      have hdvd := Int.modEq_iff_dvd.mp hcong
      rw [ha_eq, ← hC_eq, show ((7 ^ 48 : ℕ) : ℤ) = 7 * ((7 ^ 47 : ℕ) : ℤ) by norm_num] at hdvd
      have hdvd47 : ((7 ^ 47 : ℕ) : ℤ) ∣ C0 - (10 : ℤ) ^ l * ((a / 7 : ℕ) : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd
        exact ⟨q, by linarith⟩
      exact (Int.modEq_iff_dvd.mpr hdvd47).of_dvd
        (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 7 (by omega)))
    have hlog : checkLogDiff (hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod (a / 7)))
        (lcOfNat C0.natAbs) allowOne = true := by
      unfold checkTwoSigns7 at hcheck
      have h1 : (a % 7 != 0) = false := by simp [ha7]
      have h2 : ((a / 7) % 7 == 0) = false := beq_false_of_ne ha1_7
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcheck
      rcases hC_mem with hm | hp
      · have hnM : (cMinus != 0 && cMinus % 7 == 0) = true := by
          simp [← hm, hC_pos, hC7]
        simp only [hnM, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.and_eq_true] at hcheck
        rw [hC0_abs, hm]; exact hcheck.1
      · have hnP : (cPlus != 0 && cPlus % 7 == 0) = true := by
          simp [← hp, hC_pos, hC7]
        simp only [hnP, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.and_eq_true] at hcheck
        rw [hC0_abs, hp]; exact hcheck.2
    exact false_of_checkLogDiff ha1_7 hC0_ne hC0_le hC0_7 hl₁ hl₂ hallow hcong46 hlog
  · have hC7 : C.natAbs % 7 ≠ 0 := by
      intro hdiv
      have hC_dvd : (7 : ℤ) ∣ C := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero hdiv)
      have hcong7 : (10 : ℤ) ^ l * (a : ℤ) ≡ C [ZMOD (7 : ℤ)] :=
        hcong.of_dvd (Int.ofNat_dvd.mpr (dvd_pow_self 7 (by omega)))
      have hprod : (7 : ℤ) ∣ (10 : ℤ) ^ l * (a : ℤ) := hcong7.dvd_iff.mpr hC_dvd
      have hprodN : 7 ∣ 10 ^ l * a := Int.ofNat_dvd.mp (by simpa using hprod)
      have hcop : Nat.Coprime 7 (10 ^ l) := (by decide : Nat.Coprime 7 10).pow_right l
      exact ha7 (Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hprodN))
    have hcong46 : (10 : ℤ) ^ l * (a : ℤ) ≡ C [ZMOD ((7 ^ 46 : ℕ) : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 7 (by omega)))
    have hlog : checkLogDiff (hornerLogMod p7Mod p7RevCoeffs (pow42Mod p7Mod a))
        (lcOfNat C.natAbs) allowOne = true := by
      unfold checkTwoSigns7 at hcheck
      have h1 : (a % 7 != 0) = true := by simp [ha7]
      simp only [h1, ↓reduceIte] at hcheck
      rcases hC_mem with hm | hp
      · have hnM : (cMinus != 0 && cMinus % 7 != 0) = true := by
          simp [← hm, hC_pos, hC7]
        simp only [hnM, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.and_eq_true] at hcheck
        rw [hm]; exact hcheck.1
      · have hnP : (cPlus != 0 && cPlus % 7 != 0) = true := by
          simp [← hp, hC_pos, hC7]
        simp only [hnP, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, Bool.and_eq_true] at hcheck
        rw [hp]; exact hcheck.2
    exact false_of_checkLogDiff ha7 hC_ne hC_le hC7 hl₁ hl₂ hallow hcong46 hlog

/-! ### Chunked kernel-verified elimination for `0 ≤ k ≤ 39` -/

private def digits19 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9]

private lemma mem_digits19 {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) : d ∈ digits19 := by
  unfold digits19
  interval_cases d <;> simp

private def checkSumK (k : ℕ) : Bool :=
  let p10 := 10 ^ k
  digits19.all fun d₁ ↦
    digits19.all fun d₂ ↦
      let cMinus := if d₁ + d₂ < 9 then 9 - (d₁ + d₂) else d₁ + d₂ - 9
      checkTwoSigns7 (d₁ + d₂ * p10) cMinus (d₁ + d₂ + 9) false

private def checkDiffK (k : ℕ) : Bool :=
  let p10 := 10 ^ k
  let allowOne := k == 0
  digits19.all fun d₁ ↦
    digits19.all fun d₂ ↦
      if d₁ * p10 ≤ d₂ then true
      else checkTwoSigns7 (d₁ * p10 - d₂) (9 + d₂ - d₁) (9 + d₁ - d₂) allowOne

private lemma checkSumK_0_1 : checkSumK 0 = true ∧ checkSumK 1 = true := by decide
private lemma checkSumK_2_3 : checkSumK 2 = true ∧ checkSumK 3 = true := by decide
private lemma checkSumK_4_5 : checkSumK 4 = true ∧ checkSumK 5 = true := by decide
private lemma checkSumK_6_7 : checkSumK 6 = true ∧ checkSumK 7 = true := by decide
private lemma checkSumK_8_9 : checkSumK 8 = true ∧ checkSumK 9 = true := by decide
private lemma checkSumK_10_11 : checkSumK 10 = true ∧ checkSumK 11 = true := by decide
private lemma checkSumK_12_13 : checkSumK 12 = true ∧ checkSumK 13 = true := by decide
private lemma checkSumK_14_15 : checkSumK 14 = true ∧ checkSumK 15 = true := by decide
private lemma checkSumK_16_17 : checkSumK 16 = true ∧ checkSumK 17 = true := by decide
private lemma checkSumK_18_19 : checkSumK 18 = true ∧ checkSumK 19 = true := by decide
private lemma checkSumK_20_21 : checkSumK 20 = true ∧ checkSumK 21 = true := by decide
private lemma checkSumK_22_23 : checkSumK 22 = true ∧ checkSumK 23 = true := by decide
private lemma checkSumK_24_25 : checkSumK 24 = true ∧ checkSumK 25 = true := by decide
private lemma checkSumK_26_27 : checkSumK 26 = true ∧ checkSumK 27 = true := by decide
private lemma checkSumK_28_29 : checkSumK 28 = true ∧ checkSumK 29 = true := by decide
private lemma checkSumK_30_31 : checkSumK 30 = true ∧ checkSumK 31 = true := by decide
private lemma checkSumK_32_33 : checkSumK 32 = true ∧ checkSumK 33 = true := by decide
private lemma checkSumK_34_35 : checkSumK 34 = true ∧ checkSumK 35 = true := by decide
private lemma checkSumK_36_37 : checkSumK 36 = true ∧ checkSumK 37 = true := by decide
private lemma checkSumK_38_39 : checkSumK 38 = true ∧ checkSumK 39 = true := by decide

private lemma checkSumK_all {k : ℕ} (hk : k ≤ 39) : checkSumK k = true := by
  match k with
  | 0 => exact checkSumK_0_1.1   | 1 => exact checkSumK_0_1.2
  | 2 => exact checkSumK_2_3.1   | 3 => exact checkSumK_2_3.2
  | 4 => exact checkSumK_4_5.1   | 5 => exact checkSumK_4_5.2
  | 6 => exact checkSumK_6_7.1   | 7 => exact checkSumK_6_7.2
  | 8 => exact checkSumK_8_9.1   | 9 => exact checkSumK_8_9.2
  | 10 => exact checkSumK_10_11.1 | 11 => exact checkSumK_10_11.2
  | 12 => exact checkSumK_12_13.1 | 13 => exact checkSumK_12_13.2
  | 14 => exact checkSumK_14_15.1 | 15 => exact checkSumK_14_15.2
  | 16 => exact checkSumK_16_17.1 | 17 => exact checkSumK_16_17.2
  | 18 => exact checkSumK_18_19.1 | 19 => exact checkSumK_18_19.2
  | 20 => exact checkSumK_20_21.1 | 21 => exact checkSumK_20_21.2
  | 22 => exact checkSumK_22_23.1 | 23 => exact checkSumK_22_23.2
  | 24 => exact checkSumK_24_25.1 | 25 => exact checkSumK_24_25.2
  | 26 => exact checkSumK_26_27.1 | 27 => exact checkSumK_26_27.2
  | 28 => exact checkSumK_28_29.1 | 29 => exact checkSumK_28_29.2
  | 30 => exact checkSumK_30_31.1 | 31 => exact checkSumK_30_31.2
  | 32 => exact checkSumK_32_33.1 | 33 => exact checkSumK_32_33.2
  | 34 => exact checkSumK_34_35.1 | 35 => exact checkSumK_34_35.2
  | 36 => exact checkSumK_36_37.1 | 37 => exact checkSumK_36_37.2
  | 38 => exact checkSumK_38_39.1 | 39 => exact checkSumK_38_39.2
  | _ + 40 => omega

private lemma checkDiffK_0_1 : checkDiffK 0 = true ∧ checkDiffK 1 = true := by decide
private lemma checkDiffK_2_3 : checkDiffK 2 = true ∧ checkDiffK 3 = true := by decide
private lemma checkDiffK_4_5 : checkDiffK 4 = true ∧ checkDiffK 5 = true := by decide
private lemma checkDiffK_6_7 : checkDiffK 6 = true ∧ checkDiffK 7 = true := by decide
private lemma checkDiffK_8_9 : checkDiffK 8 = true ∧ checkDiffK 9 = true := by decide
private lemma checkDiffK_10_11 : checkDiffK 10 = true ∧ checkDiffK 11 = true := by decide
private lemma checkDiffK_12_13 : checkDiffK 12 = true ∧ checkDiffK 13 = true := by decide
private lemma checkDiffK_14_15 : checkDiffK 14 = true ∧ checkDiffK 15 = true := by decide
private lemma checkDiffK_16_17 : checkDiffK 16 = true ∧ checkDiffK 17 = true := by decide
private lemma checkDiffK_18_19 : checkDiffK 18 = true ∧ checkDiffK 19 = true := by decide
private lemma checkDiffK_20_21 : checkDiffK 20 = true ∧ checkDiffK 21 = true := by decide
private lemma checkDiffK_22_23 : checkDiffK 22 = true ∧ checkDiffK 23 = true := by decide
private lemma checkDiffK_24_25 : checkDiffK 24 = true ∧ checkDiffK 25 = true := by decide
private lemma checkDiffK_26_27 : checkDiffK 26 = true ∧ checkDiffK 27 = true := by decide
private lemma checkDiffK_28_29 : checkDiffK 28 = true ∧ checkDiffK 29 = true := by decide
private lemma checkDiffK_30_31 : checkDiffK 30 = true ∧ checkDiffK 31 = true := by decide
private lemma checkDiffK_32_33 : checkDiffK 32 = true ∧ checkDiffK 33 = true := by decide
private lemma checkDiffK_34_35 : checkDiffK 34 = true ∧ checkDiffK 35 = true := by decide
private lemma checkDiffK_36_37 : checkDiffK 36 = true ∧ checkDiffK 37 = true := by decide
private lemma checkDiffK_38_39 : checkDiffK 38 = true ∧ checkDiffK 39 = true := by decide

private lemma checkDiffK_all {k : ℕ} (hk : k ≤ 39) : checkDiffK k = true := by
  match k with
  | 0 => exact checkDiffK_0_1.1   | 1 => exact checkDiffK_0_1.2
  | 2 => exact checkDiffK_2_3.1   | 3 => exact checkDiffK_2_3.2
  | 4 => exact checkDiffK_4_5.1   | 5 => exact checkDiffK_4_5.2
  | 6 => exact checkDiffK_6_7.1   | 7 => exact checkDiffK_6_7.2
  | 8 => exact checkDiffK_8_9.1   | 9 => exact checkDiffK_8_9.2
  | 10 => exact checkDiffK_10_11.1 | 11 => exact checkDiffK_10_11.2
  | 12 => exact checkDiffK_12_13.1 | 13 => exact checkDiffK_12_13.2
  | 14 => exact checkDiffK_14_15.1 | 15 => exact checkDiffK_14_15.2
  | 16 => exact checkDiffK_16_17.1 | 17 => exact checkDiffK_16_17.2
  | 18 => exact checkDiffK_18_19.1 | 19 => exact checkDiffK_18_19.2
  | 20 => exact checkDiffK_20_21.1 | 21 => exact checkDiffK_20_21.2
  | 22 => exact checkDiffK_22_23.1 | 23 => exact checkDiffK_22_23.2
  | 24 => exact checkDiffK_24_25.1 | 25 => exact checkDiffK_24_25.2
  | 26 => exact checkDiffK_26_27.1 | 27 => exact checkDiffK_26_27.2
  | 28 => exact checkDiffK_28_29.1 | 29 => exact checkDiffK_28_29.2
  | 30 => exact checkDiffK_30_31.1 | 31 => exact checkDiffK_30_31.2
  | 32 => exact checkDiffK_32_33.1 | 33 => exact checkDiffK_32_33.2
  | 34 => exact checkDiffK_34_35.1 | 35 => exact checkDiffK_34_35.2
  | 36 => exact checkDiffK_36_37.1 | 37 => exact checkDiffK_36_37.2
  | 38 => exact checkDiffK_38_39.1 | 39 => exact checkDiffK_38_39.2
  | _ + 40 => omega

/-! ### Sum Step-2 elimination and base-$7$ exponent bound -/

/-- **Sum Step-2 $7$-adic elimination**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ l < 10 ^ 32` with `9 * s₂ + d₁ + d₂ ≠ 0` can satisfy
`10 ^ l * (d₁ + d₂ * 10 ^ k) ≡ 9 * s₂ + d₁ + d₂ [ZMOD 7 ^ 48]`. -/
theorem decimal_sum_p7_step2 {s₂ : ℤ} {d₁ d₂ l k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hl₁ : 1 ≤ l) (hl₂ : l < 10 ^ 32)
    (hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) ≠ 0)
    (hcong : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) ≡
      9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) [ZMOD ((7 ^ 48 : ℕ) : ℤ)]) : False := by
  have hcast : ((d₁ + d₂ * 10 ^ k : ℕ) : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k := by
    push_cast; rfl
  rw [← hcast] at hcong
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (checkSumK_all hk)
    d₁ (mem_digits19 hd₁ hd₁')) d₂ (mem_digits19 hd₂ hd₂')
  dsimp only at hchk
  have hmem : (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)).natAbs =
      (if d₁ + d₂ < 9 then 9 - (d₁ + d₂) else d₁ + d₂ - 9) ∨
      (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)).natAbs = d₁ + d₂ + 9 := by
    rcases isSign_iff.mp hs₂ with rfl | rfl
    · left; split_ifs <;> omega
    · right; omega
  have hle : (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)).natAbs ≤ 27 := by
    rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  exact false_of_checkTwoSigns7 hmem hC hle hl₁ hl₂ (Or.inl rfl) hcong hchk

/-- Every base-`7` decimal sum-of-two-repdigits solution with `l ≤ m`, `m - l ≤ 39`, and
`l < 10 ^ 32` satisfies `n ≤ 47`. -/
theorem decimal_sum_b7_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n)
    (hlm : l ≤ m) (hgap : m - l ≤ 39) (hl : l < 10 ^ 32) : n ≤ 47 := by
  rcases isSumRepdigitSolution_iff.mp hsol with
    ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl₁, _, heq⟩
  set k := m - l
  have hm_eq : m = l + k := (Nat.add_sub_cancel' hlm).symm
  have hmul : 9 * ((7 : ℤ) + s₁) * (7 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)) =
      (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) := by
    have h9 := congrArg (fun x : ℤ ↦ x * ((10 : ℕ) - 1 : ℤ)) heq
    rw [add_mul, intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10),
      intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10), thabitWilliamsVal_def, hm_eq,
      pow_add] at h9
    push_cast at h9 ⊢
    linarith
  have hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hmul
    have h10_dvd : (10 : ℤ) ^ l ∣ 9 * ((7 : ℤ) + s₁) * (7 : ℤ) ^ n :=
      ⟨(d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k, by linarith⟩
    have h5Z : (5 : ℤ) ∣ 9 * ((7 : ℤ) + s₁) * (7 : ℤ) ^ n :=
      ((by norm_num : (5 : ℤ) ∣ 10).trans (dvd_pow_self (10 : ℤ) (by omega : l ≠ 0))).trans h10_dvd
    have hcop : Nat.Coprime 5 (7 ^ n) := (by decide : Nat.Coprime 5 7).pow_right n
    rcases isSign_iff.mp hs₁ with rfl | rfl
    · have h5N : 5 ∣ 54 * 7 ^ n := Int.ofNat_dvd.mp (by simpa using h5Z)
      have h54 : 5 ∣ 54 := hcop.dvd_of_dvd_mul_right h5N
      norm_num at h54
    · have h5N : 5 ∣ 72 * 7 ^ n := Int.ofNat_dvd.mp (by simpa using h5Z)
      have h72 : 5 ∣ 72 := hcop.dvd_of_dvd_mul_right h5N
      norm_num at h72
  by_contra hgt
  have h48 : 48 ≤ n := by omega
  have hdvd : ((7 ^ 48 : ℕ) : ℤ) ∣ (7 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_dvd_pow 7 h48
  have hcong : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) ≡
      9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) [ZMOD ((7 ^ 48 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ?_
    have hsub : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) -
        (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) =
        -(9 * ((7 : ℤ) + s₁)) * (7 : ℤ) ^ n := by linarith
    rw [hsub]
    exact dvd_mul_of_dvd_right hdvd _
  exact decimal_sum_p7_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hl₁ hl hC hcong

/-! ### Diff Step-2 elimination and base-$7$ exponent bound -/

/-- **Diff Step-2 $7$-adic elimination**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ m < 10 ^ 32` with `0 < d₁ * 10 ^ k - d₂` and `(k, m) ≠ (0, 1)` can
satisfy `10 ^ m * (d₁ * 10 ^ k - d₂) ≡ 9 * s₂ + d₁ - d₂ [ZMOD 7 ^ 48]`. -/
theorem decimal_diff_p7_step2 {s₂ : ℤ} {d₁ d₂ m k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hm₁ : 1 ≤ m) (hm₂ : m < 10 ^ 32)
    (hposA : 0 < (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ))
    (hnot_triv : ¬ (k = 0 ∧ m = 1))
    (hcong : (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) ≡
      9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) [ZMOD ((7 ^ 48 : ℕ) : ℤ)]) : False := by
  have hlt_nat : d₂ < d₁ * 10 ^ k := by
    have : (d₂ : ℤ) < ((d₁ * 10 ^ k : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hcast : ((d₁ * 10 ^ k - d₂ : ℕ) : ℤ) = (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hlt_nat)]; push_cast; rfl
  rw [← hcast] at hcong
  have hallow : (k == 0) = false ∨ m ≠ 1 := by
    by_cases hk0 : k = 0
    · exact Or.inr fun hm1 ↦ hnot_triv ⟨hk0, hm1⟩
    · exact Or.inl (beq_false_of_ne hk0)
  have hnotle : ¬ (d₁ * 10 ^ k ≤ d₂) := by omega
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (checkDiffK_all hk)
    d₁ (mem_digits19 hd₁ hd₁')) d₂ (mem_digits19 hd₂ hd₂')
  simp only [hnotle, ↓reduceIte] at hchk
  have hmem : (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = 9 + d₂ - d₁ ∨
      (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = 9 + d₁ - d₂ := by
    rcases isSign_iff.mp hs₂ with rfl | rfl
    · left; omega
    · right; omega
  have hC : 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) ≠ 0 := by
    rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have hle : (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)).natAbs ≤ 27 := by
    rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  exact false_of_checkTwoSigns7 hmem hC hle hm₁ hm₂ hallow hcong hchk

/-- Every base-`7` decimal difference-of-two-repdigits solution with `m ≤ l`, `l - m ≤ 39`, and
`m < 10 ^ 32` satisfies `n ≤ 47`. -/
theorem decimal_diff_b7_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 7 10 s₁ s₂ d₁ d₂ l m n)
    (hml : m ≤ l) (hgap : l - m ≤ 39) (hm : m < 10 ^ 32) : n ≤ 47 := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm₁, heq⟩
  set k := l - m
  have hl_eq : l = m + k := (Nat.add_sub_cancel' hml).symm
  have hs1_ge : (6 : ℤ) ≤ (7 : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  have hs2_ge : (-1 : ℤ) ≤ s₂ := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have h7_ge1 : (1 : ℤ) ≤ (7 : ℤ) ^ n := one_le_pow₀ (by norm_num)
  by_contra hgt
  have h48 : 48 ≤ n := by omega
  have hnot_triv : ¬ (k = 0 ∧ m = 1) := by
    rintro ⟨hk0, hm1⟩
    have hl1 : l = 1 := by omega
    rw [hl1, hm1, repdigitVal_one_right (by omega : 2 ≤ 10),
      repdigitVal_one_right (by omega : 2 ≤ 10), thabitWilliamsVal_def] at heq
    push_cast at heq
    have h7_ge7 : (7 : ℤ) ≤ (7 : ℤ) ^ n :=
      (by norm_num : (7 : ℤ) = (7 : ℤ) ^ 1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hprod : (42 : ℤ) ≤ ((7 : ℤ) + s₁) * (7 : ℤ) ^ n := by nlinarith
    omega
  have hmul : 9 * ((7 : ℤ) + s₁) * (7 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) =
      (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) := by
    have h9 := congrArg (fun x : ℤ ↦ x * ((10 : ℕ) - 1 : ℤ)) heq
    rw [sub_mul, intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10),
      intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10), thabitWilliamsVal_def, hl_eq,
      pow_add] at h9
    push_cast at h9 ⊢
    linarith
  have hposA : 0 < (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ) := by
    have hlhs_pos : 0 < 9 * ((7 : ℤ) + s₁) * (7 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) := by
      have hprod : (6 : ℤ) ≤ ((7 : ℤ) + s₁) * (7 : ℤ) ^ n := by nlinarith
      nlinarith
    have h10m_pos : (0 : ℤ) < (10 : ℤ) ^ m := by positivity
    nlinarith
  have hdvd : ((7 ^ 48 : ℕ) : ℤ) ∣ (7 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_dvd_pow 7 h48
  have hcong : (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) ≡
      9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) [ZMOD ((7 ^ 48 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ?_
    have hsub : 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) -
        (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) =
        -(9 * ((7 : ℤ) + s₁)) * (7 : ℤ) ^ n := by linarith
    rw [hsub]
    exact dvd_mul_of_dvd_right hdvd _
  exact decimal_diff_p7_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hm₁ hm hposA hnot_triv hcong

end Papers.arxiv_2507_12906
