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
# Decimal Step-2 $11$-Adic Reduction for Base $b = 11$

This module proves the Step-2 $11$-adic logarithm congruence eliminations and resulting exponent
bounds $n \le 39$ for base $b = 11$ and decimal repdigits ($g = 10$) in both the sum and
difference equations, under standard Lean axioms, supporting Subsections 3.1 and 4.1 of
Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena Pleština, *Thabit and Williams
Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits* (`arXiv:2507.12906`).

Using the truncated $11$-adic logarithm homomorphism at modulus $M = 11^{40}$ (degree $K = 39$,
scaling $v_{\max} = 1$, exponent $e = 10$, valuation $v_{11}(\log_{11}(10^{10})) = 2$), every
congruence $10^l A \equiv C \pmod{11^{40}}$ with $1 \le |C| \le 27$ cancels at most one factor
of $11$ and pins $l \bmod 11^{37}$ uniquely. Since $11^{37} > 1.5 \cdot 10^{32}$, an initial
$\bmod\, 11$ filter (exploiting $10 \equiv -1 \pmod{11}$) together with modular Horner evaluation
eliminates every tuple with $0 \le k \le 39$ and $1 \le l < 15 \cdot 10^{31}$, leaving only
$n \le 39$ for both sum and difference solutions in base $b = 11$.

## Main declarations

- `Papers.arxiv_2507_12906.decimal_sum_p11_step2`: $11$-adic congruence elimination for the
  decimal sum equation at modulus $11^{40}$ with gap $k \le 39$ and $1 \le l < 15 \cdot 10^{31}$.
- `Papers.arxiv_2507_12906.decimal_sum_b11_n_le_of_gap`: exponent bound $n \le 39$ for decimal
  sum solutions in base $b = 11$ with $l \le m$, $m - l \le 39$, and $l < 15 \cdot 10^{31}$.
- `Papers.arxiv_2507_12906.decimal_diff_p11_step2`: $11$-adic congruence elimination for the
  decimal difference equation at modulus $11^{40}$ with gap $k \le 39$,
  $1 \le m < 15 \cdot 10^{31}$, and $(k, m) \ne (0, 1)$.
- `Papers.arxiv_2507_12906.decimal_diff_b11_n_le_of_gap`: exponent bound $n \le 39$ for decimal
  difference solutions in base $b = 11$ with $m \le l$, $l - m \le 39$, and
  $m < 15 \cdot 10^{31}$.

## Source correspondence

- `main.tex` (Subsection 3.1, `\label{eq:jdba_reduction_2}`,
  lines 835–856): `Papers.arxiv_2507_12906.decimal_sum_p11_step2`,
  `Papers.arxiv_2507_12906.decimal_sum_b11_n_le_of_gap`.
- `main.tex` (Subsection 4.1, `\label{ineq:diff_final_app}`,
  lines 1237–1246): `Papers.arxiv_2507_12906.decimal_diff_p11_step2`,
  `Papers.arxiv_2507_12906.decimal_diff_b11_n_le_of_gap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### Private $11$-adic logarithm parameters and verified coefficients -/

private def p11Mod : ℕ := 452592555681759518058893560348969204658401
private def p11LMod : ℕ := 340039485861577398992406882305761986971
private def p11Bound : ℕ := 150000000000000000000000000000000
private def p11InvL10 : ℕ := 97068261616306081183458640462970207228

private def p11RevCoeffs : List ℕ := [
  359753057080372950251941035149180649856678,
  11910330412677882054181409482867610648905,
  12232231234642149136726852982404573098876,
  440020540246155087001702072561497837862334,
  439661339805137817542925172910427227382447,
  306165552372954968098663290824302697268918,
  301728370454506345372595706899312803105601,
  155578691015604834332744661369958164101325,
  58399039442807679749534652948254090923665,
  165950603749978489954927638794622041708080,
  405772636128474050673490778243903424866153,
  242460297686656884674407264472662073924143,
  167626872474725747429219837166284890614223,
  365555525742959610739875567974167434531785,
  253451831181785330112980393795422754608705,
  207438254687473112443659548493277552135100,
  354202869663985709785221047229628073210923,
  226296277840879759029446780174484602329200,
  280176343993470177845981727835076174312344,
  248925905624967734932391458191933062562120,
  428771894856403753950530741383233983360591,
  427448524810550655944510584774026471066267,
  292854006617609099920460539049333014778966,
  311157382031209668665489322739916328202650,
  120691348181802538149038282759725121242241,
  32328039691554251289920968596354943189885,
  174074059877599814638035984749603540253232,
  414876509374946224887319096986555104270200,
  1,
  45259255568175951805889356034896920465839,
  50288061742417724228765951149885467184268,
  169722208380659819272085085130863451746899,
  387936476298651015479051623156259318278631,
  377160463068132931715744633624141003881999,
  362074044545407614447114848279175363726723,
  339444416761319638544170170261726903493798,
  150864185227253172686297853449656401552804,
  226296277840879759029446780174484602329195,
  11
]

private lemma p11Mod_eq : p11Mod = 11 ^ 40 := by decide
private lemma p11LMod_eq : p11LMod = 11 ^ (39 - 2) := by decide
private lemma p11Bound_eq : p11Bound = 15 * 10 ^ 31 := by decide
private lemma p11Bound_lt_p11LMod : p11Bound < p11LMod := by decide

private lemma p11_checkLogCoeffs :
    checkLogCoeffs 11 1 (11 ^ 40) p11RevCoeffs = true := by decide

private lemma p11_L10_dvd :
    11 ^ 2 ∣ hornerLogMod (11 ^ 40) p11RevCoeffs (10 ^ 10 % 11 ^ 40) := by decide

private lemma p11_invL10_ok :
    ((hornerLogMod (11 ^ 40) p11RevCoeffs (10 ^ 10 % 11 ^ 40) / 11 ^ 2) * p11InvL10) %
      (11 ^ (39 - 2)) = 1 := by decide

/-! ### Fast modular 10th power and $11$-adic elimination bridge -/

private def pow10Mod (M a : ℕ) : ℕ :=
  let a1 := a % M
  let a2 := (a1 * a1) % M
  let a4 := (a2 * a2) % M
  let a5 := (a4 * a1) % M
  (a5 * a5) % M

private lemma pow10Mod_eq (M a : ℕ) : pow10Mod M a = a ^ 10 % M := by
  have h1 : a % M ≡ a [MOD M] := Nat.mod_modEq a M
  have h2 : ((a % M) * (a % M)) % M ≡ a ^ 2 [MOD M] :=
    (Nat.mod_modEq _ M).trans (by rw [sq]; exact h1.mul h1)
  have h4 : ((((a % M) * (a % M)) % M) * (((a % M) * (a % M)) % M)) % M ≡ a ^ 4 [MOD M] :=
    (Nat.mod_modEq _ M).trans (by rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]; exact h2.mul h2)
  have h5 : (((((a % M) * (a % M)) % M) * (((a % M) * (a % M)) % M)) % M * (a % M)) % M ≡
      a ^ 5 [MOD M] :=
    (Nat.mod_modEq _ M).trans (by rw [show a ^ 5 = a ^ 4 * a by ring]; exact h4.mul h1)
  have h10 : pow10Mod M a ≡ a ^ 10 [MOD M] :=
    (Nat.mod_modEq _ M).trans (by rw [show a ^ 10 = a ^ 5 * a ^ 5 by ring]; exact h5.mul h5)
  rw [Nat.ModEq] at h10
  simpa [pow10Mod, Nat.mod_mod] using h10

private lemma pow10Mod_natAbs_eq_int_emod (M : ℕ) (x : ℤ) :
    ((x ^ 10).emod (M : ℤ)).toNat = pow10Mod M x.natAbs := by
  have hpow : x ^ 10 = ((x.natAbs ^ 10 : ℕ) : ℤ) := by
    rcases Int.natAbs_eq x with h | h
    · conv_lhs => rw [h]
      push_cast; rfl
    · conv_lhs => rw [h]
      rw [neg_pow]
      have hev : (-1 : ℤ) ^ 10 = 1 := by norm_num
      rw [hev, one_mul]; push_cast; rfl
  rw [hpow, pow10Mod_eq]
  change ((((x.natAbs ^ 10 : ℕ) : ℤ) % (M : ℤ))).toNat = x.natAbs ^ 10 % M
  rw [← Int.natCast_emod, Int.toNat_natCast]

private def checkReduced11 (a2 c2 : ℕ) (allowOne : Bool) : Bool :=
  if a2 % 11 == 0 then true
  else if a2 % 11 != c2 % 11 && (a2 + c2) % 11 != 0 then true
  else
    let la := hornerLogMod p11Mod p11RevCoeffs (pow10Mod p11Mod a2)
    let lc := hornerLogMod p11Mod p11RevCoeffs (pow10Mod p11Mod c2)
    let dL := (lc + p11Mod - la) % p11Mod
    if dL % 121 != 0 then true
    else
      let l0 := ((dL / 121) * p11InvL10) % p11LMod
      (l0 == 0) || (allowOne && l0 == 1) || Nat.ble p11Bound l0

private def checkPair11 (aNat cNat : ℕ) (allowOne : Bool) : Bool :=
  if cNat % 11 == 0 then
    if aNat % 11 != 0 then true
    else checkReduced11 (aNat / 11) (cNat / 11) allowOne
  else
    checkReduced11 aNat cNat allowOne

private lemma false_of_checkReduced11 {a2 l : ℕ} {C2 : ℤ} {allowOne : Bool}
    (hC2_ndvd : ¬ (11 : ℤ) ∣ C2)
    (hl₁ : 1 ≤ l) (hl₂ : l < 15 * 10 ^ 31)
    (hallow : allowOne = false ∨ l ≠ 1)
    (hcong : (10 : ℤ) ^ l * (a2 : ℤ) ≡ C2 [ZMOD ((11 ^ 39 : ℕ) : ℤ)])
    (hcheck : checkReduced11 a2 C2.natAbs allowOne = true) : False := by
  have hcong11 : (10 : ℤ) ^ l * (a2 : ℤ) ≡ C2 [ZMOD (11 : ℤ)] :=
    hcong.of_dvd (Int.ofNat_dvd.mpr (dvd_pow_self 11 (by omega)))
  have ha2_ndvd : ¬ (11 : ℤ) ∣ (a2 : ℤ) := fun hd ↦
    hC2_ndvd (hcong11.dvd_iff.mp (dvd_mul_of_dvd_right hd _))
  have ha2_mod : a2 % 11 ≠ 0 := fun h ↦ ha2_ndvd (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  have h10_mod : (10 : ℤ) ^ l ≡ (-1 : ℤ) ^ l [ZMOD (11 : ℤ)] :=
    (Int.modEq_iff_dvd.mpr ⟨-1, by norm_num⟩).pow l
  have hsign : (a2 : ℤ) ≡ C2 [ZMOD (11 : ℤ)] ∨ (a2 : ℤ) ≡ -C2 [ZMOD (11 : ℤ)] := by
    have hprod : (-1 : ℤ) ^ l * (a2 : ℤ) ≡ C2 [ZMOD (11 : ℤ)] :=
      (h10_mod.symm.mul_right (a2 : ℤ)).trans hcong11
    rcases Nat.even_or_odd l with hev | hodd
    · rw [hev.neg_one_pow, one_mul] at hprod; exact Or.inl hprod
    · rw [hodd.neg_one_pow, neg_one_mul] at hprod
      exact Or.inr (by simpa using hprod.neg)
  have hmod11 : a2 % 11 = C2.natAbs % 11 ∨ (a2 + C2.natAbs) % 11 = 0 := by
    have hcases : (a2 : ℤ) ≡ (C2.natAbs : ℤ) [ZMOD (11 : ℤ)] ∨
        (a2 : ℤ) ≡ -(C2.natAbs : ℤ) [ZMOD (11 : ℤ)] := by
      rcases Int.natAbs_eq C2 with hC | hC <;> rcases hsign with hs | hs
      · left; exact hC ▸ hs
      · right; exact hC ▸ hs
      · right; exact hC ▸ hs
      · left; rw [hC, neg_neg] at hs; exact hs
    rcases hcases with h1 | h2
    · exact Or.inl (Int.natCast_modEq_iff.mp h1)
    · right
      have hdZ : (11 : ℤ) ∣ ((a2 + C2.natAbs : ℕ) : ℤ) := by
        have hd := h2.symm.dvd
        have heq : (a2 : ℤ) - -(C2.natAbs : ℤ) = ((a2 + C2.natAbs : ℕ) : ℤ) := by push_cast; ring
        rwa [heq] at hd
      exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdZ)
  have hpadic := l_modEq_of_pow_mul_modEq (p := 11) (s := 1) (e := 10) (vMax := 1) (mExp := 40)
    (r := 39) (v10 := 2) (invL10 := p11InvL10) (revCoeffs := p11RevCoeffs)
    (by decide) (by decide) p11_checkLogCoeffs (by omega) (by omega) (by decide)
    (by simpa using eleven_dvd_pow_ten_sub_one_of_not_eleven_dvd ha2_ndvd)
    p11_L10_dvd p11_invL10_ok hcong
  dsimp only at hpadic
  rw [pow10Mod_natAbs_eq_int_emod, pow10Mod_natAbs_eq_int_emod, Int.natAbs_natCast,
    ← p11Mod_eq, ← p11LMod_eq] at hpadic
  rcases hpadic with ⟨hdL_dvd, hl_mod⟩
  set la := hornerLogMod p11Mod p11RevCoeffs (pow10Mod p11Mod a2)
  set lc := hornerLogMod p11Mod p11RevCoeffs (pow10Mod p11Mod C2.natAbs)
  set dL := (lc + p11Mod - la) % p11Mod
  have hdL_mod : dL % 121 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdL_dvd)
  have hl_lt : l < p11LMod := by
    have hlt1 : l < p11Bound := p11Bound_eq.symm ▸ hl₂
    exact hlt1.trans p11Bound_lt_p11LMod
  have hl_eq : l = ((dL / 121) * p11InvL10) % p11LMod := by
    rw [show (11 : ℕ) ^ 2 = 121 by norm_num] at hl_mod
    rw [← Nat.mod_eq_of_lt hl_lt, hl_mod]
  unfold checkReduced11 at hcheck
  have hcond1 : (a2 % 11 == 0) = false := beq_false_of_ne ha2_mod
  have hcond2 : (a2 % 11 != C2.natAbs % 11 && (a2 + C2.natAbs) % 11 != 0) = false := by
    rcases hmod11 with h1 | h2
    · simp [h1]
    · simp [h2]
  have hcond3 : (dL % 121 != 0) = false := by simp [hdL_mod]
  simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte] at hcheck
  change (if dL % 121 != 0 then true
    else
      let l0 := ((dL / 121) * p11InvL10) % p11LMod
      (l0 == 0) || (allowOne && l0 == 1) || Nat.ble p11Bound l0) = true at hcheck
  rw [hcond3] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte, ← hl_eq, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq] at hcheck
  rcases hcheck with (h0 | ⟨ha, h1⟩) | hge
  · omega
  · rcases hallow with rfl | hne
    · cases ha
    · exact hne h1
  · rw [p11Bound_eq] at hge; omega

private lemma false_of_checkPair11 {aNat l : ℕ} {C : ℤ} {allowOne : Bool}
    (hC_ne : C ≠ 0) (hC_lt : C.natAbs < 121)
    (hl₁ : 1 ≤ l) (hl₂ : l < 15 * 10 ^ 31)
    (hallow : allowOne = false ∨ l ≠ 1)
    (hcong : (10 : ℤ) ^ l * (aNat : ℤ) ≡ C [ZMOD ((11 ^ 40 : ℕ) : ℤ)])
    (hcheck : checkPair11 aNat C.natAbs allowOne = true) : False := by
  by_cases hC11 : C.natAbs % 11 = 0
  · have h11_dvd_C : (11 : ℤ) ∣ C := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mod_eq_zero hC11)
    have hcong11 : (10 : ℤ) ^ l * (aNat : ℤ) ≡ C [ZMOD (11 : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (dvd_pow_self 11 (by omega)))
    have h11_dvd_prod : 11 ∣ 10 ^ l * aNat := by
      have hdZ : (11 : ℤ) ∣ (10 : ℤ) ^ l * (aNat : ℤ) := hcong11.dvd_iff.mpr h11_dvd_C
      exact Int.ofNat_dvd.mp (by simpa using hdZ)
    have h11_dvd_a : 11 ∣ aNat :=
      ((by decide : Nat.Coprime 11 10).pow_right l).dvd_of_dvd_mul_left h11_dvd_prod
    have ha_mod : aNat % 11 = 0 := Nat.mod_eq_zero_of_dvd h11_dvd_a
    set C2 : ℤ := C / 11
    have hC_eq : C = 11 * C2 := (Int.mul_ediv_cancel' h11_dvd_C).symm
    have hC_abs_eq : C.natAbs = 11 * C2.natAbs := by
      calc C.natAbs = (11 * C2).natAbs := congrArg Int.natAbs hC_eq
        _ = 11 * C2.natAbs := by rw [Int.natAbs_mul]; rfl
    have hC2_abs : C2.natAbs = C.natAbs / 11 := by
      rw [hC_abs_eq, Nat.mul_div_right _ (by omega)]
    have hC2_ndvd : ¬ (11 : ℤ) ∣ C2 := fun hd ↦ by
      have h11_c2 : 11 ∣ C2.natAbs := Int.ofNat_dvd_left.mp hd
      have h121_c : 121 ∣ C.natAbs := by
        rw [hC_abs_eq]; exact mul_dvd_mul_left 11 h11_c2
      have hpos : 0 < C.natAbs := Int.natAbs_pos.mpr hC_ne
      exact absurd (Nat.le_of_dvd hpos h121_c) (by omega)
    have hcong39 : (10 : ℤ) ^ l * ((aNat / 11 : ℕ) : ℤ) ≡ C2 [ZMOD ((11 ^ 39 : ℕ) : ℤ)] := by
      have hdvd : ((11 ^ 40 : ℕ) : ℤ) ∣ C - (10 : ℤ) ^ l * (aNat : ℤ) := hcong.dvd
      have ha_eq : (aNat : ℤ) = 11 * ((aNat / 11 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' h11_dvd_a).symm
      have hpow40 : ((11 ^ 40 : ℕ) : ℤ) = 11 * ((11 ^ 39 : ℕ) : ℤ) := by
        rw [show (11 : ℕ) ^ 40 = 11 * 11 ^ 39 by rw [pow_succ']]; push_cast
      rw [hpow40, hC_eq, ha_eq] at hdvd
      have hfac : 11 * C2 - (10 : ℤ) ^ l * (11 * ((aNat / 11 : ℕ) : ℤ)) =
          11 * (C2 - (10 : ℤ) ^ l * ((aNat / 11 : ℕ) : ℤ)) := by ring
      rw [hfac] at hdvd
      exact Int.modEq_iff_dvd.mpr ((mul_dvd_mul_iff_left (by norm_num : (11 : ℤ) ≠ 0)).mp hdvd)
    unfold checkPair11 at hcheck
    simp only [beq_iff_eq, hC11, ↓reduceIte, bne_iff_ne, ne_eq, ha_mod, not_true_eq_false,
      ← hC2_abs] at hcheck
    exact false_of_checkReduced11 hC2_ndvd hl₁ hl₂ hallow hcong39 hcheck
  · have hC_ndvd : ¬ (11 : ℤ) ∣ C := fun hd ↦
      hC11 (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd_left.mp hd))
    have hcong39 : (10 : ℤ) ^ l * (aNat : ℤ) ≡ C [ZMOD ((11 ^ 39 : ℕ) : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 11 (by omega)))
    unfold checkPair11 at hcheck
    simp only [beq_iff_eq, hC11, ↓reduceIte] at hcheck
    exact false_of_checkReduced11 hC_ndvd hl₁ hl₂ hallow hcong39 hcheck

/-! ### Chunked computable verification over $0 \le k \le 39$ and $1 \le d_1, d_2 \le 9$ -/

private def digits19 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9]

private lemma mem_digits19 {d : ℕ} (hd₁ : 1 ≤ d) (hd₂ : d ≤ 9) : d ∈ digits19 := by
  simp only [digits19, List.mem_cons, List.not_mem_nil, or_false]; omega

private def listAll (p : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | false => false
    | true => listAll p xs

private lemma listAll_eq_true {p : ℕ → Bool} :
    ∀ {l : List ℕ}, listAll p l = true → ∀ x ∈ l, p x = true
  | [], _, _, hx => by simp at hx
  | a :: xs, h, x, hx => by
    unfold listAll at h
    cases ha : p a with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ha
      · exact listAll_eq_true h x hmem

private lemma listAll_append {p : ℕ → Bool} :
    ∀ (l₁ l₂ : List ℕ), listAll p (l₁ ++ l₂) = (listAll p l₁ && listAll p l₂)
  | [], _ => by simp [listAll]
  | a :: xs, l₂ => by
    simp only [List.cons_append, listAll]
    cases p a <;> simp [listAll_append xs l₂]

private lemma all_le_39_of_chunks {P : ℕ → Bool}
    (h0 : listAll P [0, 1, 2] = true)
    (h1 : listAll P [3, 4, 5] = true)
    (h2 : listAll P [6, 7, 8] = true)
    (h3 : listAll P [9, 10, 11] = true)
    (h4 : listAll P [12, 13, 14] = true)
    (h5 : listAll P [15, 16, 17] = true)
    (h6 : listAll P [18, 19, 20] = true)
    (h7 : listAll P [21, 22, 23] = true)
    (h8 : listAll P [24, 25, 26] = true)
    (h9 : listAll P [27, 28, 29] = true)
    (h10 : listAll P [30, 31, 32] = true)
    (h11 : listAll P [33, 34, 35] = true)
    (h12 : listAll P [36, 37, 38] = true)
    (h13 : listAll P [39] = true)
    {k : ℕ} (hk : k ≤ 39) : P k = true := by
  have hcat : List.range 40 =
      [0, 1, 2] ++ [3, 4, 5] ++ [6, 7, 8] ++ [9, 10, 11] ++ [12, 13, 14] ++
      [15, 16, 17] ++ [18, 19, 20] ++ [21, 22, 23] ++ [24, 25, 26] ++ [27, 28, 29] ++
      [30, 31, 32] ++ [33, 34, 35] ++ [36, 37, 38] ++ [39] := by decide
  have hall : listAll P (List.range 40) = true := by
    rw [hcat]
    simp only [listAll_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  exact listAll_eq_true hall k (List.mem_range.mpr (by omega))

private def checkSumK (s₂Pos : Bool) (k : ℕ) : Bool :=
  let p10 := 10 ^ k
  listAll (fun d₁ ↦
    listAll (fun d₂ ↦
      if !s₂Pos && d₁ + d₂ == 9 then true
      else
        let cNat := if s₂Pos then 9 + d₁ + d₂
          else if Nat.ble 9 (d₁ + d₂) then d₁ + d₂ - 9 else 9 - (d₁ + d₂)
        checkPair11 (d₁ + d₂ * p10) cNat false) digits19) digits19

private def checkDiffK (s₂Pos : Bool) (k : ℕ) : Bool :=
  let p10 := 10 ^ k
  let isK0 := k == 0
  listAll (fun d₁ ↦
    listAll (fun d₂ ↦
      if isK0 && Nat.ble d₁ d₂ then true
      else
        let cNat := if s₂Pos then 9 + d₁ - d₂ else 9 + d₂ - d₁
        checkPair11 (d₁ * p10 - d₂) cNat isK0) digits19) digits19

private lemma sum_neg_0 : listAll (checkSumK false) [0, 1, 2] = true := by decide
private lemma sum_neg_1 : listAll (checkSumK false) [3, 4, 5] = true := by decide
private lemma sum_neg_2 : listAll (checkSumK false) [6, 7, 8] = true := by decide
private lemma sum_neg_3 : listAll (checkSumK false) [9, 10, 11] = true := by decide
private lemma sum_neg_4 : listAll (checkSumK false) [12, 13, 14] = true := by decide
private lemma sum_neg_5 : listAll (checkSumK false) [15, 16, 17] = true := by decide
private lemma sum_neg_6 : listAll (checkSumK false) [18, 19, 20] = true := by decide
private lemma sum_neg_7 : listAll (checkSumK false) [21, 22, 23] = true := by decide
private lemma sum_neg_8 : listAll (checkSumK false) [24, 25, 26] = true := by decide
private lemma sum_neg_9 : listAll (checkSumK false) [27, 28, 29] = true := by decide
private lemma sum_neg_10 : listAll (checkSumK false) [30, 31, 32] = true := by decide
private lemma sum_neg_11 : listAll (checkSumK false) [33, 34, 35] = true := by decide
private lemma sum_neg_12 : listAll (checkSumK false) [36, 37, 38] = true := by decide
private lemma sum_neg_13 : listAll (checkSumK false) [39] = true := by decide

private lemma sum_pos_0 : listAll (checkSumK true) [0, 1, 2] = true := by decide
private lemma sum_pos_1 : listAll (checkSumK true) [3, 4, 5] = true := by decide
private lemma sum_pos_2 : listAll (checkSumK true) [6, 7, 8] = true := by decide
private lemma sum_pos_3 : listAll (checkSumK true) [9, 10, 11] = true := by decide
private lemma sum_pos_4 : listAll (checkSumK true) [12, 13, 14] = true := by decide
private lemma sum_pos_5 : listAll (checkSumK true) [15, 16, 17] = true := by decide
private lemma sum_pos_6 : listAll (checkSumK true) [18, 19, 20] = true := by decide
private lemma sum_pos_7 : listAll (checkSumK true) [21, 22, 23] = true := by decide
private lemma sum_pos_8 : listAll (checkSumK true) [24, 25, 26] = true := by decide
private lemma sum_pos_9 : listAll (checkSumK true) [27, 28, 29] = true := by decide
private lemma sum_pos_10 : listAll (checkSumK true) [30, 31, 32] = true := by decide
private lemma sum_pos_11 : listAll (checkSumK true) [33, 34, 35] = true := by decide
private lemma sum_pos_12 : listAll (checkSumK true) [36, 37, 38] = true := by decide
private lemma sum_pos_13 : listAll (checkSumK true) [39] = true := by decide

private lemma diff_neg_0 : listAll (checkDiffK false) [0, 1, 2] = true := by decide
private lemma diff_neg_1 : listAll (checkDiffK false) [3, 4, 5] = true := by decide
private lemma diff_neg_2 : listAll (checkDiffK false) [6, 7, 8] = true := by decide
private lemma diff_neg_3 : listAll (checkDiffK false) [9, 10, 11] = true := by decide
private lemma diff_neg_4 : listAll (checkDiffK false) [12, 13, 14] = true := by decide
private lemma diff_neg_5 : listAll (checkDiffK false) [15, 16, 17] = true := by decide
private lemma diff_neg_6 : listAll (checkDiffK false) [18, 19, 20] = true := by decide
private lemma diff_neg_7 : listAll (checkDiffK false) [21, 22, 23] = true := by decide
private lemma diff_neg_8 : listAll (checkDiffK false) [24, 25, 26] = true := by decide
private lemma diff_neg_9 : listAll (checkDiffK false) [27, 28, 29] = true := by decide
private lemma diff_neg_10 : listAll (checkDiffK false) [30, 31, 32] = true := by decide
private lemma diff_neg_11 : listAll (checkDiffK false) [33, 34, 35] = true := by decide
private lemma diff_neg_12 : listAll (checkDiffK false) [36, 37, 38] = true := by decide
private lemma diff_neg_13 : listAll (checkDiffK false) [39] = true := by decide

private lemma diff_pos_0 : listAll (checkDiffK true) [0, 1, 2] = true := by decide
private lemma diff_pos_1 : listAll (checkDiffK true) [3, 4, 5] = true := by decide
private lemma diff_pos_2 : listAll (checkDiffK true) [6, 7, 8] = true := by decide
private lemma diff_pos_3 : listAll (checkDiffK true) [9, 10, 11] = true := by decide
private lemma diff_pos_4 : listAll (checkDiffK true) [12, 13, 14] = true := by decide
private lemma diff_pos_5 : listAll (checkDiffK true) [15, 16, 17] = true := by decide
private lemma diff_pos_6 : listAll (checkDiffK true) [18, 19, 20] = true := by decide
private lemma diff_pos_7 : listAll (checkDiffK true) [21, 22, 23] = true := by decide
private lemma diff_pos_8 : listAll (checkDiffK true) [24, 25, 26] = true := by decide
private lemma diff_pos_9 : listAll (checkDiffK true) [27, 28, 29] = true := by decide
private lemma diff_pos_10 : listAll (checkDiffK true) [30, 31, 32] = true := by decide
private lemma diff_pos_11 : listAll (checkDiffK true) [33, 34, 35] = true := by decide
private lemma diff_pos_12 : listAll (checkDiffK true) [36, 37, 38] = true := by decide
private lemma diff_pos_13 : listAll (checkDiffK true) [39] = true := by decide

private lemma checkSumK_all (s₂Pos : Bool) {k : ℕ} (hk : k ≤ 39) :
    checkSumK s₂Pos k = true := by
  cases s₂Pos
  · exact all_le_39_of_chunks sum_neg_0 sum_neg_1 sum_neg_2 sum_neg_3 sum_neg_4 sum_neg_5
      sum_neg_6 sum_neg_7 sum_neg_8 sum_neg_9 sum_neg_10 sum_neg_11 sum_neg_12 sum_neg_13 hk
  · exact all_le_39_of_chunks sum_pos_0 sum_pos_1 sum_pos_2 sum_pos_3 sum_pos_4 sum_pos_5
      sum_pos_6 sum_pos_7 sum_pos_8 sum_pos_9 sum_pos_10 sum_pos_11 sum_pos_12 sum_pos_13 hk

private lemma checkDiffK_all (s₂Pos : Bool) {k : ℕ} (hk : k ≤ 39) :
    checkDiffK s₂Pos k = true := by
  cases s₂Pos
  · exact all_le_39_of_chunks diff_neg_0 diff_neg_1 diff_neg_2 diff_neg_3 diff_neg_4 diff_neg_5
      diff_neg_6 diff_neg_7 diff_neg_8 diff_neg_9 diff_neg_10 diff_neg_11 diff_neg_12 diff_neg_13
      hk
  · exact all_le_39_of_chunks diff_pos_0 diff_pos_1 diff_pos_2 diff_pos_3 diff_pos_4 diff_pos_5
      diff_pos_6 diff_pos_7 diff_pos_8 diff_pos_9 diff_pos_10 diff_pos_11 diff_pos_12 diff_pos_13
      hk

private lemma checkSumK_spec (s₂Pos : Bool) {d₁ d₂ k : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9) (hk : k ≤ 39) :
    (if !s₂Pos && d₁ + d₂ == 9 then true
     else
       let cNat := if s₂Pos then 9 + d₁ + d₂
         else if Nat.ble 9 (d₁ + d₂) then d₁ + d₂ - 9 else 9 - (d₁ + d₂)
       checkPair11 (d₁ + d₂ * 10 ^ k) cNat false) = true := by
  have h1 := listAll_eq_true (checkSumK_all s₂Pos hk) d₁ (mem_digits19 hd₁ hd₁')
  exact listAll_eq_true h1 d₂ (mem_digits19 hd₂ hd₂')

private lemma checkDiffK_spec (s₂Pos : Bool) {d₁ d₂ k : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9) (hk : k ≤ 39) :
    (if (k == 0) && Nat.ble d₁ d₂ then true
     else
       let cNat := if s₂Pos then 9 + d₁ - d₂ else 9 + d₂ - d₁
       checkPair11 (d₁ * 10 ^ k - d₂) cNat (k == 0)) = true := by
  have h1 := listAll_eq_true (checkDiffK_all s₂Pos hk) d₁ (mem_digits19 hd₁ hd₁')
  exact listAll_eq_true h1 d₂ (mem_digits19 hd₂ hd₂')

/-! ### Step-2 $11$-adic elimination and $n \le 39$ bounds for base $b = 11$ -/

/-- **Sum Step-2 $11$-adic elimination**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ l < 15 * 10 ^ 31` with `9 * s₂ + d₁ + d₂ ≠ 0` can satisfy
`10 ^ l * (d₁ + d₂ * 10 ^ k) ≡ 9 * s₂ + d₁ + d₂ [ZMOD 11 ^ 40]`. -/
theorem decimal_sum_p11_step2 {s₂ : ℤ} {d₁ d₂ l k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hl₁ : 1 ≤ l) (hl₂ : l < 15 * 10 ^ 31)
    (hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) ≠ 0)
    (hcong : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) ≡
      9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) [ZMOD ((11 ^ 40 : ℕ) : ℤ)]) : False := by
  have hcast : ((d₁ + d₂ * 10 ^ k : ℕ) : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k := by
    push_cast; rfl
  rw [← hcast] at hcong
  rcases isSign_iff.mp hs₂ with rfl | rfl
  · have hchk := checkSumK_spec false hd₁ hd₁' hd₂ hd₂' hk
    have hne9 : d₁ + d₂ ≠ 9 := by omega
    have hcond : (d₁ + d₂ == 9) = false := beq_false_of_ne hne9
    have habs : (9 * (-1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs =
        if Nat.ble 9 (d₁ + d₂) then d₁ + d₂ - 9 else 9 - (d₁ + d₂) := by
      by_cases h9 : 9 ≤ d₁ + d₂
      · simp only [Nat.ble_eq.mpr h9, ↓reduceIte]; omega
      · have hble : Nat.ble 9 (d₁ + d₂) = false := by
          cases h : Nat.ble 9 (d₁ + d₂)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) h9
        simp only [hble, Bool.false_eq_true, ↓reduceIte]; omega
    simp only [Bool.not_false, Bool.true_and, hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [← habs] at hchk
    exact false_of_checkPair11 hC (by omega) hl₁ hl₂ (Or.inl rfl) hcong hchk
  · have hchk := checkSumK_spec true hd₁ hd₁' hd₂ hd₂' hk
    have habs : (9 * (1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs = 9 + d₁ + d₂ := by omega
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [← habs] at hchk
    exact false_of_checkPair11 hC (by omega) hl₁ hl₂ (Or.inl rfl) hcong hchk

/-- Every base-`11` decimal sum-of-two-repdigits solution with `l ≤ m`, `m - l ≤ 39`, and
`l < 15 * 10 ^ 31` satisfies `n ≤ 39`. -/
theorem decimal_sum_b11_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n)
    (hlm : l ≤ m) (hgap : m - l ≤ 39) (hl : l < 15 * 10 ^ 31) : n ≤ 39 := by
  rcases isSumRepdigitSolution_iff.mp hsol with
    ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl₁, _, heq⟩
  set k := m - l
  have hm_eq : m = l + k := (Nat.add_sub_cancel' hlm).symm
  have hmul : 9 * ((11 : ℤ) + s₁) * (11 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)) =
      (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) := by
    have h9 := congrArg (fun x : ℤ ↦ x * ((10 : ℕ) - 1 : ℤ)) heq
    rw [add_mul, intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10),
      intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10), thabitWilliamsVal_def, hm_eq,
      pow_add] at h9
    push_cast at h9 ⊢
    linarith
  by_cases hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) = 0
  · rw [hC, add_zero] at hmul
    have h5_dvd : 5 ^ l ∣ 9 * (11 + s₁).toNat * 11 ^ n := by
      have h10_dvd : (10 : ℤ) ^ l ∣ 9 * ((11 : ℤ) + s₁) * (11 : ℤ) ^ n :=
        ⟨(d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k, by linarith⟩
      have h5Z : (5 : ℤ) ^ l ∣ 9 * ((11 : ℤ) + s₁) * (11 : ℤ) ^ n :=
        (pow_dvd_pow_of_dvd (by norm_num : (5 : ℤ) ∣ 10) l).trans h10_dvd
      have hs1_nn : 0 ≤ (11 : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
      rw [← Int.toNat_of_nonneg hs1_nn] at h5Z
      exact Int.ofNat_dvd.mp (by simpa [Nat.cast_mul, Nat.cast_pow] using h5Z)
    have h5_cop : Nat.Coprime (5 ^ l) (11 ^ n) :=
      (by decide : Nat.Coprime 5 11).pow l n
    have h5_coeff : 5 ^ l ∣ 9 * (11 + s₁).toNat :=
      h5_cop.dvd_of_dvd_mul_right h5_dvd
    rcases isSign_iff.mp hs₁ with rfl | rfl
    · have hl_eq : l = 1 := by
        by_contra hne
        have h25 : 25 ∣ 90 :=
          (show 25 ∣ 5 ^ l from (by norm_num : 25 = 5 ^ 2) ▸ Nat.pow_dvd_pow 5 (by omega)).trans
            (by simpa using h5_coeff)
        norm_num at h25
      rw [hl_eq, pow_one] at hmul
      have h9n : 9 * (11 : ℤ) ^ n = (d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k := by linarith
      by_contra hgt
      have h40 : 40 ≤ n := by omega
      have h11_ge : (11 : ℤ) ^ 40 ≤ (11 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) h40
      have h10_le : (10 : ℤ) ^ k ≤ (10 : ℤ) ^ 39 := pow_le_pow_right₀ (by norm_num) hgap
      have hdom : (d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k ≤ 9 + 9 * (10 : ℤ) ^ 39 := by
        have hd1Z : (d₁ : ℤ) ≤ 9 := by exact_mod_cast hd₁'
        have hd2Z : (d₂ : ℤ) ≤ 9 := by exact_mod_cast hd₂'
        have h10_nn : (0 : ℤ) ≤ (10 : ℤ) ^ k := by positivity
        nlinarith
      have hcontra : (9 : ℤ) + 9 * (10 : ℤ) ^ 39 < 9 * (11 : ℤ) ^ 40 := by norm_num
      linarith
    · have h5_108 : 5 ∣ 108 :=
        (dvd_pow_self 5 (by omega : l ≠ 0)).trans (by simpa using h5_coeff)
      norm_num at h5_108
  · by_contra hgt
    have h40 : 40 ≤ n := by omega
    have hdvd : ((11 ^ 40 : ℕ) : ℤ) ∣ (11 : ℤ) ^ n := by
      exact_mod_cast Nat.pow_dvd_pow 11 h40
    have hcong : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) ≡
        9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) [ZMOD ((11 ^ 40 : ℕ) : ℤ)] := by
      refine Int.modEq_iff_dvd.mpr ?_
      have hsub : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) -
          (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) =
          -(9 * ((11 : ℤ) + s₁)) * (11 : ℤ) ^ n := by linarith
      rw [hsub]
      exact dvd_mul_of_dvd_right hdvd _
    exact decimal_sum_p11_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hl₁ hl hC hcong

/-- **Diff Step-2 $11$-adic elimination**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ m < 15 * 10 ^ 31` with `0 < d₁ * 10 ^ k - d₂` and `(k, m) ≠ (0, 1)` can
satisfy `10 ^ m * (d₁ * 10 ^ k - d₂) ≡ 9 * s₂ + d₁ - d₂ [ZMOD 11 ^ 40]`. -/
theorem decimal_diff_p11_step2 {s₂ : ℤ} {d₁ d₂ m k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hm₁ : 1 ≤ m) (hm₂ : m < 15 * 10 ^ 31)
    (hposA : 0 < (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ))
    (hnot_triv : ¬ (k = 0 ∧ m = 1))
    (hcong : (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) ≡
      9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) [ZMOD ((11 ^ 40 : ℕ) : ℤ)]) : False := by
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
  have hcond : ((k == 0) && Nat.ble d₁ d₂) = false := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, mul_one] at hlt_nat
      have hble : Nat.ble d₁ d₂ = false := by
        cases h : Nat.ble d₁ d₂
        · rfl
        · exact absurd (Nat.ble_eq.mp h) (by omega)
      simp [hble]
    · simp [beq_false_of_ne hk0]
  rcases isSign_iff.mp hs₂ with rfl | rfl
  · have hchk := checkDiffK_spec false hd₁ hd₁' hd₂ hd₂' hk
    have habs : (9 * (-1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = 9 + d₂ - d₁ := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [← habs] at hchk
    exact false_of_checkPair11 (by omega) (by omega) hm₁ hm₂ hallow hcong hchk
  · have hchk := checkDiffK_spec true hd₁ hd₁' hd₂ hd₂' hk
    have habs : (9 * (1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = 9 + d₁ - d₂ := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    rw [← habs] at hchk
    exact false_of_checkPair11 (by omega) (by omega) hm₁ hm₂ hallow hcong hchk

/-- Every base-`11` decimal difference-of-two-repdigits solution with `m ≤ l`, `l - m ≤ 39`, and
`m < 15 * 10 ^ 31` satisfies `n ≤ 39`. -/
theorem decimal_diff_b11_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 11 10 s₁ s₂ d₁ d₂ l m n)
    (hml : m ≤ l) (hgap : l - m ≤ 39) (hm : m < 15 * 10 ^ 31) : n ≤ 39 := by
  rcases isDiffRepdigitSolution_iff.mp hsol with
    ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm₁, heq⟩
  set k := l - m
  have hl_eq : l = m + k := (Nat.add_sub_cancel' hml).symm
  have hs1_ge : (10 : ℤ) ≤ (11 : ℤ) + s₁ := by rcases isSign_iff.mp hs₁ with rfl | rfl <;> omega
  have hs2_ge : (-1 : ℤ) ≤ s₂ := by rcases isSign_iff.mp hs₂ with rfl | rfl <;> omega
  have h11_ge1 : (1 : ℤ) ≤ (11 : ℤ) ^ n := one_le_pow₀ (by norm_num)
  have hnot_triv : ¬ (k = 0 ∧ m = 1) := by
    rintro ⟨hk0, hm1⟩
    have hl1 : l = 1 := by omega
    rw [hl1, hm1, repdigitVal_one_right (by omega : 2 ≤ 10),
      repdigitVal_one_right (by omega : 2 ≤ 10), thabitWilliamsVal_def] at heq
    push_cast at heq
    have hprod : (10 : ℤ) ≤ ((11 : ℤ) + s₁) * (11 : ℤ) ^ n := by nlinarith
    omega
  have hmul : 9 * ((11 : ℤ) + s₁) * (11 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) =
      (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) := by
    have h9 := congrArg (fun x : ℤ ↦ x * ((10 : ℕ) - 1 : ℤ)) heq
    rw [sub_mul, intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10),
      intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10), thabitWilliamsVal_def, hl_eq,
      pow_add] at h9
    push_cast at h9 ⊢
    linarith
  have hposA : 0 < (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ) := by
    have hlhs_pos : 0 < 9 * ((11 : ℤ) + s₁) * (11 : ℤ) ^ n + (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) := by
      have hprod : (10 : ℤ) ≤ ((11 : ℤ) + s₁) * (11 : ℤ) ^ n := by nlinarith
      nlinarith
    have h10m_pos : (0 : ℤ) < (10 : ℤ) ^ m := by positivity
    nlinarith
  by_contra hgt
  have h40 : 40 ≤ n := by omega
  have hdvd : ((11 ^ 40 : ℕ) : ℤ) ∣ (11 : ℤ) ^ n := by
    exact_mod_cast Nat.pow_dvd_pow 11 h40
  have hcong : (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) ≡
      9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) [ZMOD ((11 ^ 40 : ℕ) : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ?_
    have hsub : 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) -
        (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) =
        -(9 * ((11 : ℤ) + s₁)) * (11 : ℤ) ^ n := by linarith
    rw [hsub]
    exact dvd_mul_of_dvd_right hdvd _
  exact decimal_diff_p11_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hm₁ hm hposA hnot_triv hcong

end Papers.arxiv_2507_12906
