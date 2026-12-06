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

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Decimal Step-2 $3$-Adic Reduction for Bases $b = 3$ and $b = 9$

Step 2 $3$-adic logarithm reduction for decimal repdigit equations ($g = 10$) in bases $b = 3$
and $b = 9$, covering both the sum and difference equations under standard Lean axioms for
Subsections 3.1 and 4.1 of Kouèssi Norbert Adédji, Marija Bliznac Trebješanin, and Jelena
Pleština, *Thabit and Williams Numbers Base $b$ as a Sum or Difference of Two $g$-Repdigits*
(`arXiv:2507.12906v2`, `main.tex`).

Using the truncated $3$-adic logarithm homomorphism `hornerLogMod` at modulus $3^{82}$ with Euler
exponent $e = 54$ ($3^4 \mid x^{54} - 1$ for $3 \nmid x$), truncation degree $K = 20$, and
precomputed logarithm lookup for $|C| \le 27$, every non-trivial congruence
$10^l A \equiv C \pmod{3^{82}}$ with gap $k \le 39$ and $1 \le l < 10^{32}$ is refuted.

## Main declarations

- **Core $3$-adic Step-2 refutations**: `decimal_sum_p3_step2`, `decimal_diff_p3_step2`.
- **Base $b = 3$ and $b = 9$ exponent bounds**: `decimal_sum_b3_n_le_of_gap`,
  `decimal_sum_b9_n_le_of_gap`, `decimal_diff_b3_n_le_of_gap`, `decimal_diff_b9_n_le_of_gap`.

## Source correspondence

- Subsection 3.1 (`main.tex`, lines 835–856): $3$-adic Step-2 reduction for $b \in \{3, 9\}$
  in the sum equation (`decimal_sum_p3_step2`, `decimal_sum_b3_n_le_of_gap`,
  `decimal_sum_b9_n_le_of_gap`).
- Subsection 4.1 (`main.tex`, lines 1237–1246): $3$-adic Step-2 reduction for $b \in \{3, 9\}$
  in the difference equation (`decimal_diff_p3_step2`, `decimal_diff_b3_n_le_of_gap`,
  `decimal_diff_b9_n_le_of_gap`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12906

/-! ### $3$-adic logarithm constants and computable evaluators -/

private def p3Mod : ℕ := 1330279464729113309844748891857449678409
private def p3V10Pow : ℕ := 2187
private def p3Bound : ℕ := 100000000000000000000000000000000
private def p3InvL10 : ℕ := 196728724154180539569335277495203294

private def p3LMod : ℕ → ℕ
  | 0 => 608266787713357709119683992618861307
  | 1 => 202755595904452569706561330872953769
  | 2 => 67585198634817523235520443624317923
  | _ => 22528399544939174411840147874772641

private def p3RevCoeffs : List ℕ := [
  66513973236455665492237444592872483920,
  210044126009859996291276140819597317644,
  665139732364556654922374445928724839204,
  1252027731509753703383293074689364403209,
  83142466545569581865296805741090604900,
  798167678837467985906849335114469807046,
  1045219579430017600592302700745139033035,
  1023291895945471776803652993736499752623,
  997709598546834982383561668893087258806,
  1209344967935557554404317174415863344009,
  133027946472911330984474889185744967840,
  1,
  166284933091139163730593611482181209800,
  570119770598191418504892382224621290748,
  665139732364556654922374445928724839203,
  1064223571783290647875799113485959742729,
  332569866182278327461187222964362419600,
  3,
  665139732364556654922374445928724839200,
  9
]

private def p3LC : ℕ → ℕ
  | 1 => 0
  | 2 => 492264487093576602849561298077709255164
  | 4 => 984528974187153205699122596155418510328
  | 5 => 503507195026348238294461907835146869746
  | 7 => 598004717335341675652260091293901622208
  | 8 => 146513996551616498703935002375678087083
  | 10 => 995771682119924841144023205912856124910
  | 11 => 417714880395943931747274118762550262108
  | 13 => 497601381981473608688424179812116899145
  | 14 => 1090269204428918278501821389371610877372
  | 16 => 638778483645193101553496300453387342247
  | 17 => 436336272824230091303030527232461895088
  | 19 => 212295610866929182557287513558893730982
  | 20 => 157756704484388134148835612133115701665
  | 22 => 909979367489520534596835416840259517272
  | 23 => 638248074891207147743802223872134636352
  | 25 => 1007014390052696476588923815670293739492
  | 26 => 989865869075050211537985477889826154309
  | _ => 0

private def strip3 (n : ℕ) : ℕ × ℕ :=
  if n % 3 = 0 then
    let n1 := n / 3
    if n1 % 3 = 0 then
      let n2 := n1 / 3
      if n2 % 3 = 0 then (3, n2 / 3) else (2, n2)
    else (1, n1)
  else (0, n)

private def pow2Mod (M x : ℕ) : ℕ := (x * x) % M
private def pow3Mod (M x : ℕ) : ℕ := (((x * x) % M) * x) % M

private def pow54Mod (M a : ℕ) : ℕ :=
  let a1 := a % M
  let a3 := pow3Mod M a1
  let a6 := pow2Mod M a3
  pow3Mod M (pow3Mod M a6)

private def checkTarget (vA aUnitMod3 la cAbs : ℕ) (allowOne : Bool) : Bool :=
  let rc := strip3 cAbs
  if vA != rc.1 || aUnitMod3 == 0 then true
  else
    let lc := p3LC rc.2
    let dL := (lc + p3Mod - la) % p3Mod
    if dL % p3V10Pow != 0 then true
    else
      let lMod := p3LMod rc.1
      let l0 := ((dL / p3V10Pow) * p3InvL10) % lMod
      (l0 == 0) || (p3Bound ≤ l0) || (allowOne && l0 == 1)

private def checkDigits (f : ℕ → ℕ → Bool) : Bool :=
  (List.range 9).all fun i₁ ↦ (List.range 9).all fun i₂ ↦ f (i₁ + 1) (i₂ + 1)

private def checkSumTriple (tenPow d₁ d₂ : ℕ) : Bool :=
  let a := d₁ + d₂ * tenPow
  let ra := strip3 a
  let aMod3 := ra.2 % 3
  let cPos := 9 + d₁ + d₂
  let cNegAbs := if d₁ + d₂ < 9 then 9 - (d₁ + d₂) else (d₁ + d₂) - 9
  let needPos := (ra.1 == (strip3 cPos).1) && (aMod3 != 0)
  let needNeg := (cNegAbs != 0) && (ra.1 == (strip3 cNegAbs).1) && (aMod3 != 0)
  if !needPos && !needNeg then true
  else
    let la := hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2)
    checkTarget ra.1 aMod3 la cPos false &&
    (cNegAbs == 0 || checkTarget ra.1 aMod3 la cNegAbs false)

private def checkDiffTriple (isK0 : Bool) (tenPow d₁ d₂ : ℕ) : Bool :=
  if d₁ * tenPow ≤ d₂ then true
  else
    let a := d₁ * tenPow - d₂
    let ra := strip3 a
    let aMod3 := ra.2 % 3
    let cPos := 9 + d₁ - d₂
    let cNegAbs := 9 + d₂ - d₁
    let needPos := (ra.1 == (strip3 cPos).1) && (aMod3 != 0)
    let needNeg := (ra.1 == (strip3 cNegAbs).1) && (aMod3 != 0)
    if !needPos && !needNeg then true
    else
      let la := hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2)
      checkTarget ra.1 aMod3 la cPos isK0 &&
      checkTarget ra.1 aMod3 la cNegAbs isK0

private def checkSumK (k : ℕ) : Bool := checkDigits (checkSumTriple (10 ^ k))
private def checkDiffK (k : ℕ) : Bool := checkDigits (checkDiffTriple (k == 0) (10 ^ k))
private def checkSumChunk (k0 : ℕ) : Bool := checkSumK k0 && checkSumK (k0 + 1)
private def checkDiffChunk (k0 : ℕ) : Bool := checkDiffK k0 && checkDiffK (k0 + 1)

/-! ### Private algebraic and verification helpers -/

private lemma p3Mod_eq : p3Mod = 3 ^ 82 := by decide
private lemma p3V10Pow_eq : p3V10Pow = 3 ^ 7 := by decide
private lemma p3Bound_eq : p3Bound = 10 ^ 32 := by decide
private lemma p3CheckCoeffs : checkLogCoeffs 3 2 (3 ^ 82) p3RevCoeffs = true := by decide
private lemma p3Coeffs_len : 82 ≤ (p3RevCoeffs.length + 1) * 4 := by decide
private lemma p3H10 : (3 : ℤ) ^ 4 ∣ (10 : ℤ) ^ 54 - 1 := by decide
private lemma p3Hdiv :
    3 ^ 7 ∣ hornerLogMod (3 ^ 82) p3RevCoeffs ((10 ^ 54) % (3 ^ 82)) := by decide
private lemma p3Hinv0 :
    ((hornerLogMod (3 ^ 82) p3RevCoeffs ((10 ^ 54) % (3 ^ 82)) / 3 ^ 7) * p3InvL10) %
      (3 ^ 75) = 1 := by decide

private lemma p3Hinv {v : ℕ} (hv : v ≤ 3) :
    ((hornerLogMod (3 ^ 82) p3RevCoeffs ((10 ^ 54) % (3 ^ 82)) / 3 ^ 7) * p3InvL10) %
      (3 ^ (82 - v - 7)) = 1 := by
  have hdvd : 3 ^ (82 - v - 7) ∣ 3 ^ 75 := Nat.pow_dvd_pow 3 (by omega)
  rw [← Nat.mod_mod_of_dvd _ hdvd, p3Hinv0]
  exact Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))

private lemma p3LMod_eq {v : ℕ} (hv : v ≤ 3) : p3LMod v = 3 ^ (82 - v - 7) := by
  interval_cases v <;> decide

private lemma p3Bound_lt_p3LMod {v : ℕ} (hv : v ≤ 3) : p3Bound < p3LMod v := by
  interval_cases v <;> decide

private lemma strip3_c_spec : ∀ c ∈ Finset.Icc 1 27,
    (strip3 c).1 ≤ 3 ∧ 3 ^ (strip3 c).1 * (strip3 c).2 = c ∧ (strip3 c).2 % 3 ≠ 0 := by
  decide

private lemma p3LC_eq : ∀ c ∈ Finset.Icc 1 27,
    p3LC (strip3 c).2 = hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod (strip3 c).2) := by
  decide

private lemma strip3_spec (n : ℕ) :
    (strip3 n).1 ≤ 3 ∧ 3 ^ (strip3 n).1 * (strip3 n).2 = n ∧
      ((strip3 n).1 < 3 → (strip3 n).2 % 3 ≠ 0) := by
  dsimp only [strip3]
  by_cases h1 : n % 3 = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    by_cases h2 : (n / 3) % 3 = 0
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      by_cases h3 : (n / 3 / 3) % 3 = 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn)]
        exact ⟨by dsimp only; omega, by change 27 * (n / 3 / 3 / 3) = n; omega, by omega⟩
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h3)]
        exact ⟨by dsimp only; omega, by change 9 * (n / 3 / 3) = n; omega, fun _ ↦ h3⟩
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)]
      exact ⟨by dsimp only; omega, by change 3 * (n / 3) = n; omega, fun _ ↦ h2⟩
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h1)]
    exact ⟨by dsimp only; omega, by change 1 * n = n; omega, fun _ ↦ h1⟩

private lemma pow2Mod_mod (M x : ℕ) : pow2Mod M (x % M) = x ^ 2 % M := by
  dsimp only [pow2Mod]; rw [← Nat.mul_mod, pow_two]

private lemma pow3Mod_mod (M x : ℕ) : pow3Mod M (x % M) = x ^ 3 % M := by
  dsimp only [pow3Mod]
  rw [← Nat.mul_mod x x M, ← Nat.mul_mod (x * x) x M, show x * x * x = x ^ 3 by ring]

private lemma pow54Mod_eq (M a : ℕ) : pow54Mod M a = a ^ 54 % M := by
  simp only [pow54Mod, pow3Mod_mod, pow2Mod_mod, ← pow_mul]

private lemma int_pow_54_eq_natAbs (c : ℤ) : c ^ 54 = (c.natAbs : ℤ) ^ 54 := by
  rw [show (54 : ℕ) = 2 * 27 by rfl, pow_mul, pow_mul, Int.natAbs_sq]

private lemma int_pow_emod_toNat (M a e : ℕ) :
    (((a : ℤ) ^ e).emod (M : ℤ)).toNat = a ^ e % M := by
  change ((((a ^ e : ℕ) : ℤ) % ((M : ℕ) : ℤ))).toNat = a ^ e % M
  rw [← Int.natCast_emod, Int.toNat_natCast]

private lemma pow_three_lift_dvd {k : ℕ} (hk : 1 ≤ k) {y : ℤ} (hy : (3 : ℤ) ^ k ∣ y - 1) :
    (3 : ℤ) ^ (k + 1) ∣ y ^ 3 - 1 := by
  obtain ⟨t, ht⟩ := hy
  have hy_eq : y = 1 + (3 : ℤ) ^ k * t := by linarith
  have hk_split1 : (3 : ℤ) ^ (2 * k + 1) = (3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hk_split2 : (3 : ℤ) ^ (3 * k) = (3 : ℤ) ^ (k + 1) * (3 : ℤ) ^ (2 * k - 1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨t + (3 : ℤ) ^ k * t ^ 2 + (3 : ℤ) ^ (2 * k - 1) * t ^ 3, ?_⟩
  rw [hy_eq]
  calc (1 + (3 : ℤ) ^ k * t) ^ 3 - 1
      = (3 : ℤ) ^ (k + 1) * t + (3 : ℤ) ^ (2 * k + 1) * t ^ 2 + (3 : ℤ) ^ (3 * k) * t ^ 3 := by
        rw [pow_succ, show (3 : ℤ) ^ (2 * k + 1) = 3 * ((3 : ℤ) ^ k) ^ 2 by
          rw [pow_succ', ← pow_mul, mul_comm 2 k],
          show (3 : ℤ) ^ (3 * k) = ((3 : ℤ) ^ k) ^ 3 by rw [← pow_mul, mul_comm 3 k]]
        ring
    _ = (3 : ℤ) ^ (k + 1) * (t + (3 : ℤ) ^ k * t ^ 2 + (3 : ℤ) ^ (2 * k - 1) * t ^ 3) := by
        rw [hk_split1, hk_split2]; ring

private lemma eightyOne_dvd_pow_54_sub_one_of_not_three_dvd {x : ℤ} (hx : ¬ (3 : ℤ) ∣ x) :
    (3 : ℤ) ^ 4 ∣ x ^ 54 - 1 := by
  have h2 : (3 : ℤ) ^ 2 ∣ x ^ 6 - 1 := by
    simpa using nine_dvd_pow_six_sub_one_of_not_three_dvd hx
  have h3 : (3 : ℤ) ^ 3 ∣ x ^ 18 - 1 := by
    simpa [← pow_mul] using pow_three_lift_dvd (by omega : 1 ≤ 2) h2
  simpa [← pow_mul] using pow_three_lift_dvd (by omega : 1 ≤ 3) h3

private lemma checkDigits_spec {f : ℕ → ℕ → Bool} (h : checkDigits f = true)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9) :
    f d₁ d₂ = true := by
  simp only [checkDigits, List.all_eq_true, List.mem_range] at h
  simpa [show d₁ - 1 + 1 = d₁ by omega, show d₂ - 1 + 1 = d₂ by omega] using
    h (d₁ - 1) (by omega) (d₂ - 1) (by omega)

private lemma false_of_checkTarget {aNat l : ℕ} {c : ℤ} {allowOne : Bool}
    (hc_ne : c ≠ 0) (hc_le : c.natAbs ≤ 27)
    (hl₁ : 1 ≤ l) (hl₂ : l < 10 ^ 32)
    (hnot_one : allowOne = true → l ≠ 1)
    (hcong : (10 : ℤ) ^ l * (aNat : ℤ) ≡ c [ZMOD ((3 ^ 82 : ℕ) : ℤ)])
    (hchk :
      let ra := strip3 aNat
      checkTarget ra.1 (ra.2 % 3)
        (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2)) c.natAbs allowOne = true) :
    False := by
  set ra := strip3 aNat
  set rc := strip3 c.natAbs
  have hca_mem : c.natAbs ∈ Finset.Icc 1 27 :=
    Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hc_ne, hc_le⟩
  obtain ⟨hra_v, hra_eq, hra_lt⟩ := strip3_spec aNat
  obtain ⟨hrc_v, hrc_eq, hrc_mod⟩ := strip3_c_spec c.natAbs hca_mem
  change ra.1 ≤ 3 at hra_v
  change 3 ^ ra.1 * ra.2 = aNat at hra_eq
  change ra.1 < 3 → ra.2 % 3 ≠ 0 at hra_lt
  change rc.1 ≤ 3 at hrc_v
  change 3 ^ rc.1 * rc.2 = c.natAbs at hrc_eq
  change rc.2 % 3 ≠ 0 at hrc_mod
  have hdvd_c : ((3 ^ rc.1 : ℕ) : ℤ) ∣ c :=
    Int.ofNat_dvd_left.mpr ⟨rc.2, hrc_eq.symm⟩
  have hndvd_c : ¬ ((3 ^ (rc.1 + 1) : ℕ) : ℤ) ∣ c := fun hd ↦ by
    have hd_nat : 3 ^ (rc.1 + 1) ∣ c.natAbs := Int.ofNat_dvd_left.mp hd
    rw [← hrc_eq, pow_succ] at hd_nat
    exact hrc_mod (Nat.mod_eq_zero_of_dvd ((mul_dvd_mul_iff_left (by positivity)).mp hd_nat))
  have hdvd_a : 3 ^ rc.1 ∣ aNat := by
    have hcong_v : (10 : ℤ) ^ l * (aNat : ℤ) ≡ c [ZMOD ((3 ^ rc.1 : ℕ) : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 (by omega)))
    have h10a : ((3 ^ rc.1 : ℕ) : ℤ) ∣ (10 : ℤ) ^ l * (aNat : ℤ) :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [hcong_v, Int.emod_eq_zero_of_dvd hdvd_c])
    have hnat : 3 ^ rc.1 ∣ 10 ^ l * aNat := by exact_mod_cast h10a
    exact ((by decide : Nat.Coprime 3 10).pow rc.1 l).dvd_of_dvd_mul_left hnat
  have hndvd_a : ¬ 3 ^ (rc.1 + 1) ∣ aNat := fun hd ↦ by
    have hcong_v1 : (10 : ℤ) ^ l * (aNat : ℤ) ≡ c [ZMOD ((3 ^ (rc.1 + 1) : ℕ) : ℤ)] :=
      hcong.of_dvd (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 (by omega)))
    have haZ : ((3 ^ (rc.1 + 1) : ℕ) : ℤ) ∣ (10 : ℤ) ^ l * (aNat : ℤ) :=
      dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd) _
    exact hndvd_c (Int.dvd_iff_emod_eq_zero.mpr (by
      rw [← hcong_v1, Int.emod_eq_zero_of_dvd haZ]))
  have hva_eq : ra.1 = rc.1 := by
    rcases lt_trichotomy ra.1 rc.1 with hlt | heq | hgt
    · exfalso
      have hd1 : 3 ^ (ra.1 + 1) ∣ 3 ^ ra.1 * ra.2 :=
        hra_eq.symm ▸ (Nat.pow_dvd_pow 3 (by omega : ra.1 + 1 ≤ rc.1)).trans hdvd_a
      rw [pow_succ] at hd1
      exact hra_lt (by omega)
        (Nat.mod_eq_zero_of_dvd ((mul_dvd_mul_iff_left (by positivity)).mp hd1))
    · exact heq
    · exfalso
      exact hndvd_a ((Nat.pow_dvd_pow 3 (by omega : rc.1 + 1 ≤ ra.1)).trans ⟨ra.2, hra_eq.symm⟩)
  have hamod_ne : ra.2 % 3 ≠ 0 := fun h0 ↦ by
    have h3 : 3 ∣ ra.2 := Nat.dvd_of_mod_eq_zero h0
    have hd : 3 ^ (rc.1 + 1) ∣ aNat := by
      rw [← hra_eq, hva_eq, pow_succ]; exact mul_dvd_mul_left (3 ^ rc.1) h3
    exact hndvd_a hd
  set v := rc.1
  set aUnit := ra.2
  set cUnit := rc.2
  set c' : ℤ := if c < 0 then -(cUnit : ℤ) else (cUnit : ℤ)
  have hc'_abs : c'.natAbs = cUnit := by
    dsimp only [c']; split_ifs <;> simp
  have hc_mul : ((3 ^ v : ℕ) : ℤ) * c' = c := by
    dsimp only [c']; split_ifs with hneg
    · have h1 : ((3 ^ v * cUnit : ℕ) : ℤ) = -c := by
        rw [hrc_eq]; exact Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      push_cast at h1 ⊢; linarith
    · have h1 : ((3 ^ v * cUnit : ℕ) : ℤ) = c := by
        rw [hrc_eq]; exact Int.ofNat_natAbs_of_nonneg (not_lt.mp hneg)
      push_cast at h1 ⊢; linarith
  have ha_mul : ((3 ^ v : ℕ) : ℤ) * (aUnit : ℤ) = (aNat : ℤ) := by
    have : 3 ^ v * aUnit = aNat := by rw [← hva_eq]; exact hra_eq
    exact_mod_cast this
  have hcong' : (10 : ℤ) ^ l * (aUnit : ℤ) ≡ c' [ZMOD ((3 ^ (82 - v) : ℕ) : ℤ)] := by
    have hdvd82 : ((3 ^ 82 : ℕ) : ℤ) ∣ c - (10 : ℤ) ^ l * (aNat : ℤ) :=
      Int.modEq_iff_dvd.mp hcong
    have hsplit : ((3 ^ 82 : ℕ) : ℤ) = ((3 ^ v : ℕ) : ℤ) * ((3 ^ (82 - v) : ℕ) : ℤ) := by
      exact_mod_cast (show 3 ^ 82 = 3 ^ v * 3 ^ (82 - v) by rw [← pow_add]; congr 1; omega)
    have hrhs : c - (10 : ℤ) ^ l * (aNat : ℤ) =
        ((3 ^ v : ℕ) : ℤ) * (c' - (10 : ℤ) ^ l * (aUnit : ℤ)) := by
      rw [← hc_mul, ← ha_mul]; ring
    rw [hsplit, hrhs] at hdvd82
    exact Int.modEq_iff_dvd.mpr
      ((mul_dvd_mul_iff_left (by positivity : ((3 ^ v : ℕ) : ℤ) ≠ 0)).mp hdvd82)
  have hnot3_a : ¬ (3 : ℤ) ∣ (aUnit : ℤ) := fun hd ↦
    hamod_ne (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
  have hres := l_modEq_of_pow_mul_modEq (p := 3) (s := 4) (e := 54) (vMax := 2) (mExp := 82)
    (r := 82 - v) (v10 := 7) (invL10 := p3InvL10) (revCoeffs := p3RevCoeffs)
    (by decide) p3Coeffs_len p3CheckCoeffs (by omega) (by omega) p3H10
    (eightyOne_dvd_pow_54_sub_one_of_not_three_dvd hnot3_a) p3Hdiv (p3Hinv hrc_v) hcong'
  dsimp only at hres
  have hLA_eq : hornerLogMod (3 ^ 82) p3RevCoeffs
      (((aUnit : ℤ) ^ 54).emod ((3 ^ 82 : ℕ) : ℤ)).toNat =
      hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit) := by
    rw [← p3Mod_eq, int_pow_emod_toNat, pow54Mod_eq]
  have hLC_eq : hornerLogMod (3 ^ 82) p3RevCoeffs
      ((c' ^ 54).emod ((3 ^ 82 : ℕ) : ℤ)).toNat = p3LC cUnit := by
    rw [int_pow_54_eq_natAbs, hc'_abs, ← p3Mod_eq, int_pow_emod_toNat, ← pow54Mod_eq]
    exact (p3LC_eq c.natAbs hca_mem).symm
  rw [hLA_eq, hLC_eq, ← p3Mod_eq, ← p3V10Pow_eq, ← p3LMod_eq hrc_v] at hres
  obtain ⟨hdvd_dL, hl_mod⟩ := hres
  have hl_lt : l < p3LMod v := lt_trans (by rwa [p3Bound_eq]) (p3Bound_lt_p3LMod hrc_v)
  rw [Nat.mod_eq_of_lt hl_lt] at hl_mod
  change checkTarget ra.1 (aUnit % 3)
    (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) c.natAbs allowOne = true at hchk
  dsimp only [checkTarget] at hchk
  change (if (ra.1 != v || aUnit % 3 == 0) = true then true
    else if ((p3LC cUnit + p3Mod -
        hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) % p3Mod % p3V10Pow != 0) = true
      then true
    else ((p3LC cUnit + p3Mod -
        hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) % p3Mod / p3V10Pow *
          p3InvL10 % p3LMod v == 0 ||
      decide (p3Bound ≤ (p3LC cUnit + p3Mod -
        hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) % p3Mod / p3V10Pow *
          p3InvL10 % p3LMod v) ||
      allowOne && ((p3LC cUnit + p3Mod -
        hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) % p3Mod / p3V10Pow *
          p3InvL10 % p3LMod v == 1))) = true at hchk
  have hskip1 : (ra.1 != v || aUnit % 3 == 0) = false := by
    simp [hva_eq, hamod_ne]
  have hskip2 : ((p3LC cUnit + p3Mod -
      hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod aUnit)) % p3Mod % p3V10Pow != 0) = false := by
    simp [Nat.mod_eq_zero_of_dvd hdvd_dL]
  rw [hskip1, hskip2, ← hl_mod] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  rw [p3Bound_eq] at hchk
  rcases hchk with (h0 | hge) | ⟨hone, hl1⟩
  · omega
  · omega
  · exact hnot_one hone hl1

private lemma checkTarget_of_checkSumTriple {tenPow d₁ d₂ : ℕ} {s₂ : ℤ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) ≠ 0)
    (h : checkSumTriple tenPow d₁ d₂ = true) :
    let ra := strip3 (d₁ + d₂ * tenPow)
    checkTarget ra.1 (ra.2 % 3)
      (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)).natAbs false = true := by
  set ra := strip3 (d₁ + d₂ * tenPow)
  set cPos := 9 + d₁ + d₂
  set cNegAbs := if d₁ + d₂ < 9 then 9 - (d₁ + d₂) else (d₁ + d₂) - 9
  set needPos := (ra.1 == (strip3 cPos).1) && (ra.2 % 3 != 0)
  set needNeg := (cNegAbs != 0) && (ra.1 == (strip3 cNegAbs).1) && (ra.2 % 3 != 0)
  have h' : (if (!needPos && !needNeg) = true then true else
      checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
        cPos false &&
      (cNegAbs == 0 ||
        checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
          cNegAbs false)) = true := h
  rw [isSign_iff] at hs₂
  rcases hs₂ with rfl | rfl
  · have habs : (9 * (-1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs = cNegAbs := by
      dsimp only [cNegAbs]; split_ifs <;> omega
    have hne : cNegAbs ≠ 0 := by dsimp only [cNegAbs]; split_ifs <;> omega
    change checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * (-1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs false = true
    rw [habs]
    by_cases hskip : (!needPos && !needNeg) = true
    · have hnn : needNeg = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip; exact hskip.2
      simp only [needNeg, Bool.and_eq_false_iff, bne_eq_false_iff_eq,
        beq_eq_false_iff_ne] at hnn
      dsimp only [checkTarget]
      have hcond : (ra.1 != (strip3 cNegAbs).1 || ra.2 % 3 == 0) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
        rcases hnn with (h0 | hneq) | hmod0
        · exact absurd h0 hne
        · exact Or.inl hneq
        · exact Or.inr hmod0
      rw [hcond]; rfl
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hskip)] at h'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h'
      exact h'.2.resolve_left hne
  · have habs : (9 * (1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs = cPos := by
      dsimp only [cPos]; omega
    change checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * (1 : ℤ) + (d₁ : ℤ) + (d₂ : ℤ)).natAbs false = true
    rw [habs]
    by_cases hskip : (!needPos && !needNeg) = true
    · have hnp : needPos = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip; exact hskip.1
      simp only [needPos, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        bne_eq_false_iff_eq] at hnp
      dsimp only [checkTarget]
      have hcond : (ra.1 != (strip3 cPos).1 || ra.2 % 3 == 0) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hnp
      rw [hcond]; rfl
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hskip)] at h'
      simp only [Bool.and_eq_true] at h'; exact h'.1

private lemma checkTarget_of_checkDiffTriple {k d₁ d₂ : ℕ} {s₂ : ℤ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hpos : d₂ < d₁ * 10 ^ k)
    (h : checkDiffTriple (k == 0) (10 ^ k) d₁ d₂ = true) :
    let ra := strip3 (d₁ * 10 ^ k - d₂)
    checkTarget ra.1 (ra.2 % 3)
      (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)).natAbs (k == 0) = true := by
  dsimp only [checkDiffTriple] at h
  rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by omega : ¬ d₁ * 10 ^ k ≤ d₂))] at h
  set ra := strip3 (d₁ * 10 ^ k - d₂)
  set cPos := 9 + d₁ - d₂
  set cNegAbs := 9 + d₂ - d₁
  set needPos := (ra.1 == (strip3 cPos).1) && (ra.2 % 3 != 0)
  set needNeg := (ra.1 == (strip3 cNegAbs).1) && (ra.2 % 3 != 0)
  have h' : (if (!needPos && !needNeg) = true then true else
      checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
        cPos (k == 0) &&
      checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
        cNegAbs (k == 0)) = true := h
  rw [isSign_iff] at hs₂
  rcases hs₂ with rfl | rfl
  · have habs : (9 * (-1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = cNegAbs := by
      dsimp only [cNegAbs]; omega
    change checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * (-1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs (k == 0) = true
    rw [habs]
    by_cases hskip : (!needPos && !needNeg) = true
    · have hnn : needNeg = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip; exact hskip.2
      simp only [needNeg, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        bne_eq_false_iff_eq] at hnn
      dsimp only [checkTarget]
      have hcond : (ra.1 != (strip3 cNegAbs).1 || ra.2 % 3 == 0) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hnn
      rw [hcond]; rfl
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hskip)] at h'
      simp only [Bool.and_eq_true] at h'; exact h'.2
  · have habs : (9 * (1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs = cPos := by
      dsimp only [cPos]; omega
    change checkTarget ra.1 (ra.2 % 3) (hornerLogMod p3Mod p3RevCoeffs (pow54Mod p3Mod ra.2))
      (9 * (1 : ℤ) + (d₁ : ℤ) - (d₂ : ℤ)).natAbs (k == 0) = true
    rw [habs]
    by_cases hskip : (!needPos && !needNeg) = true
    · have hnp : needPos = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip; exact hskip.1
      simp only [needPos, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
        bne_eq_false_iff_eq] at hnp
      dsimp only [checkTarget]
      have hcond : (ra.1 != (strip3 cPos).1 || ra.2 % 3 == 0) = true := by
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact hnp
      rw [hcond]; rfl
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hskip)] at h'
      simp only [Bool.and_eq_true] at h'; exact h'.1

/-! ### Kernel-verified $3$-adic chunks for $k \in \{0, \dots, 39\}$ -/

private lemma checkSumChunk_0 : checkSumChunk 0 = true := by decide
private lemma checkSumChunk_2 : checkSumChunk 2 = true := by decide
private lemma checkSumChunk_4 : checkSumChunk 4 = true := by decide
private lemma checkSumChunk_6 : checkSumChunk 6 = true := by decide
private lemma checkSumChunk_8 : checkSumChunk 8 = true := by decide
private lemma checkSumChunk_10 : checkSumChunk 10 = true := by decide
private lemma checkSumChunk_12 : checkSumChunk 12 = true := by decide
private lemma checkSumChunk_14 : checkSumChunk 14 = true := by decide
private lemma checkSumChunk_16 : checkSumChunk 16 = true := by decide
private lemma checkSumChunk_18 : checkSumChunk 18 = true := by decide
private lemma checkSumChunk_20 : checkSumChunk 20 = true := by decide
private lemma checkSumChunk_22 : checkSumChunk 22 = true := by decide
private lemma checkSumChunk_24 : checkSumChunk 24 = true := by decide
private lemma checkSumChunk_26 : checkSumChunk 26 = true := by decide
private lemma checkSumChunk_28 : checkSumChunk 28 = true := by decide
private lemma checkSumChunk_30 : checkSumChunk 30 = true := by decide
private lemma checkSumChunk_32 : checkSumChunk 32 = true := by decide
private lemma checkSumChunk_34 : checkSumChunk 34 = true := by decide
private lemma checkSumChunk_36 : checkSumChunk 36 = true := by decide
private lemma checkSumChunk_38 : checkSumChunk 38 = true := by decide

private lemma checkDiffChunk_0 : checkDiffChunk 0 = true := by decide
private lemma checkDiffChunk_2 : checkDiffChunk 2 = true := by decide
private lemma checkDiffChunk_4 : checkDiffChunk 4 = true := by decide
private lemma checkDiffChunk_6 : checkDiffChunk 6 = true := by decide
private lemma checkDiffChunk_8 : checkDiffChunk 8 = true := by decide
private lemma checkDiffChunk_10 : checkDiffChunk 10 = true := by decide
private lemma checkDiffChunk_12 : checkDiffChunk 12 = true := by decide
private lemma checkDiffChunk_14 : checkDiffChunk 14 = true := by decide
private lemma checkDiffChunk_16 : checkDiffChunk 16 = true := by decide
private lemma checkDiffChunk_18 : checkDiffChunk 18 = true := by decide
private lemma checkDiffChunk_20 : checkDiffChunk 20 = true := by decide
private lemma checkDiffChunk_22 : checkDiffChunk 22 = true := by decide
private lemma checkDiffChunk_24 : checkDiffChunk 24 = true := by decide
private lemma checkDiffChunk_26 : checkDiffChunk 26 = true := by decide
private lemma checkDiffChunk_28 : checkDiffChunk 28 = true := by decide
private lemma checkDiffChunk_30 : checkDiffChunk 30 = true := by decide
private lemma checkDiffChunk_32 : checkDiffChunk 32 = true := by decide
private lemma checkDiffChunk_34 : checkDiffChunk 34 = true := by decide
private lemma checkDiffChunk_36 : checkDiffChunk 36 = true := by decide
private lemma checkDiffChunk_38 : checkDiffChunk 38 = true := by decide

private lemma checkSumK_all {k : ℕ} (hk : k ≤ 39) : checkSumK k = true := by
  have h : ∀ k0, checkSumChunk k0 = true → checkSumK k0 = true ∧ checkSumK (k0 + 1) = true :=
    fun _ hc ↦ by simpa [checkSumChunk] using hc
  interval_cases k
  · exact (h 0 checkSumChunk_0).1
  · exact (h 0 checkSumChunk_0).2
  · exact (h 2 checkSumChunk_2).1
  · exact (h 2 checkSumChunk_2).2
  · exact (h 4 checkSumChunk_4).1
  · exact (h 4 checkSumChunk_4).2
  · exact (h 6 checkSumChunk_6).1
  · exact (h 6 checkSumChunk_6).2
  · exact (h 8 checkSumChunk_8).1
  · exact (h 8 checkSumChunk_8).2
  · exact (h 10 checkSumChunk_10).1
  · exact (h 10 checkSumChunk_10).2
  · exact (h 12 checkSumChunk_12).1
  · exact (h 12 checkSumChunk_12).2
  · exact (h 14 checkSumChunk_14).1
  · exact (h 14 checkSumChunk_14).2
  · exact (h 16 checkSumChunk_16).1
  · exact (h 16 checkSumChunk_16).2
  · exact (h 18 checkSumChunk_18).1
  · exact (h 18 checkSumChunk_18).2
  · exact (h 20 checkSumChunk_20).1
  · exact (h 20 checkSumChunk_20).2
  · exact (h 22 checkSumChunk_22).1
  · exact (h 22 checkSumChunk_22).2
  · exact (h 24 checkSumChunk_24).1
  · exact (h 24 checkSumChunk_24).2
  · exact (h 26 checkSumChunk_26).1
  · exact (h 26 checkSumChunk_26).2
  · exact (h 28 checkSumChunk_28).1
  · exact (h 28 checkSumChunk_28).2
  · exact (h 30 checkSumChunk_30).1
  · exact (h 30 checkSumChunk_30).2
  · exact (h 32 checkSumChunk_32).1
  · exact (h 32 checkSumChunk_32).2
  · exact (h 34 checkSumChunk_34).1
  · exact (h 34 checkSumChunk_34).2
  · exact (h 36 checkSumChunk_36).1
  · exact (h 36 checkSumChunk_36).2
  · exact (h 38 checkSumChunk_38).1
  · exact (h 38 checkSumChunk_38).2

private lemma checkDiffK_all {k : ℕ} (hk : k ≤ 39) : checkDiffK k = true := by
  have h : ∀ k0, checkDiffChunk k0 = true → checkDiffK k0 = true ∧ checkDiffK (k0 + 1) = true :=
    fun _ hc ↦ by simpa [checkDiffChunk] using hc
  interval_cases k
  · exact (h 0 checkDiffChunk_0).1
  · exact (h 0 checkDiffChunk_0).2
  · exact (h 2 checkDiffChunk_2).1
  · exact (h 2 checkDiffChunk_2).2
  · exact (h 4 checkDiffChunk_4).1
  · exact (h 4 checkDiffChunk_4).2
  · exact (h 6 checkDiffChunk_6).1
  · exact (h 6 checkDiffChunk_6).2
  · exact (h 8 checkDiffChunk_8).1
  · exact (h 8 checkDiffChunk_8).2
  · exact (h 10 checkDiffChunk_10).1
  · exact (h 10 checkDiffChunk_10).2
  · exact (h 12 checkDiffChunk_12).1
  · exact (h 12 checkDiffChunk_12).2
  · exact (h 14 checkDiffChunk_14).1
  · exact (h 14 checkDiffChunk_14).2
  · exact (h 16 checkDiffChunk_16).1
  · exact (h 16 checkDiffChunk_16).2
  · exact (h 18 checkDiffChunk_18).1
  · exact (h 18 checkDiffChunk_18).2
  · exact (h 20 checkDiffChunk_20).1
  · exact (h 20 checkDiffChunk_20).2
  · exact (h 22 checkDiffChunk_22).1
  · exact (h 22 checkDiffChunk_22).2
  · exact (h 24 checkDiffChunk_24).1
  · exact (h 24 checkDiffChunk_24).2
  · exact (h 26 checkDiffChunk_26).1
  · exact (h 26 checkDiffChunk_26).2
  · exact (h 28 checkDiffChunk_28).1
  · exact (h 28 checkDiffChunk_28).2
  · exact (h 30 checkDiffChunk_30).1
  · exact (h 30 checkDiffChunk_30).2
  · exact (h 32 checkDiffChunk_32).1
  · exact (h 32 checkDiffChunk_32).2
  · exact (h 34 checkDiffChunk_34).1
  · exact (h 34 checkDiffChunk_34).2
  · exact (h 36 checkDiffChunk_36).1
  · exact (h 36 checkDiffChunk_36).2
  · exact (h 38 checkDiffChunk_38).1
  · exact (h 38 checkDiffChunk_38).2

/-! ### Core $3$-adic Step-2 refutation theorems -/

/-- **Sum Step-2 $3$-adic refutation**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ l < 10 ^ 32` with `9 * s₂ + d₁ + d₂ ≠ 0` satisfy
`10 ^ l * (d₁ + d₂ * 10 ^ k) ≡ 9 * s₂ + d₁ + d₂ (mod 3 ^ 82)`. -/
theorem decimal_sum_p3_step2 {s₂ : ℤ} {d₁ d₂ l k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hl₁ : 1 ≤ l) (hl₂ : l < 10 ^ 32)
    (hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) ≠ 0)
    (hcong : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k) ≡
      9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) [ZMOD ((3 ^ 82 : ℕ) : ℤ)]) : False := by
  have htriple : checkSumTriple (10 ^ k) d₁ d₂ = true :=
    checkDigits_spec (checkSumK_all hk) hd₁ hd₁' hd₂ hd₂'
  have hchk := checkTarget_of_checkSumTriple hs₂ hd₁ hd₁' hd₂ hd₂' hC htriple
  have hc_le : (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)).natAbs ≤ 27 := by
    rw [isSign_iff] at hs₂; rcases hs₂ with rfl | rfl <;> omega
  have hcast : ((d₁ + d₂ * 10 ^ k : ℕ) : ℤ) = (d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ k := by
    push_cast; rfl
  exact false_of_checkTarget hC hc_le hl₁ hl₂ (by simp) (hcast.symm ▸ hcong) hchk

/-- **Diff Step-2 $3$-adic refutation**: no sign `s₂ ∈ {-1, 1}`, digits `1 ≤ d₁, d₂ ≤ 9`, gap
`k ≤ 39`, and length `1 ≤ m < 10 ^ 32` with `d₁ * 10 ^ k - d₂ > 0` and `¬ (k = 0 ∧ m = 1)`
satisfy `10 ^ m * (d₁ * 10 ^ k - d₂) ≡ 9 * s₂ + d₁ - d₂ (mod 3 ^ 82)`. -/
theorem decimal_diff_p3_step2 {s₂ : ℤ} {d₁ d₂ m k : ℕ}
    (hs₂ : IsSign s₂) (hd₁ : 1 ≤ d₁) (hd₁' : d₁ ≤ 9) (hd₂ : 1 ≤ d₂) (hd₂' : d₂ ≤ 9)
    (hk : k ≤ 39) (hm₁ : 1 ≤ m) (hm₂ : m < 10 ^ 32)
    (hposA : 0 < (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ))
    (hnot_triv : ¬ (k = 0 ∧ m = 1))
    (hcong : (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ)) ≡
      9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) [ZMOD ((3 ^ 82 : ℕ) : ℤ)]) : False := by
  have hpos_nat : d₂ < d₁ * 10 ^ k := by
    have : (d₂ : ℤ) < ((d₁ * 10 ^ k : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have htriple : checkDiffTriple (k == 0) (10 ^ k) d₁ d₂ = true :=
    checkDigits_spec (checkDiffK_all hk) hd₁ hd₁' hd₂ hd₂'
  have hchk := checkTarget_of_checkDiffTriple hs₂ hd₁ hd₁' hd₂ hd₂' hpos_nat htriple
  have hC : 9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ) ≠ 0 := by
    rw [isSign_iff] at hs₂; rcases hs₂ with rfl | rfl <;> omega
  have hc_le : (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)).natAbs ≤ 27 := by
    rw [isSign_iff] at hs₂; rcases hs₂ with rfl | rfl <;> omega
  have hcast : ((d₁ * 10 ^ k - d₂ : ℕ) : ℤ) = (d₁ : ℤ) * (10 : ℤ) ^ k - (d₂ : ℤ) := by
    rw [Nat.cast_sub (le_of_lt hpos_nat)]; push_cast; rfl
  have hnot_one : (k == 0) = true → m ≠ 1 := fun hk0 hm1 ↦
    hnot_triv ⟨beq_iff_eq.mp hk0, hm1⟩
  exact false_of_checkTarget hC hc_le hm₁ hm₂ hnot_one (hcast.symm ▸ hcong) hchk

/-! ### Direct exponent bounds for $b = 3$ and $b = 9$ -/

private lemma sum_eq_mul_nine_fact {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) (hlm : l ≤ m) :
    (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ (m - l)) -
      (9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ)) = 9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n := by
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
  have hmul := congrArg (· * 9) heq; rw [thabitWilliamsVal_def, add_mul] at hmul
  have hr1 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
  have hr2 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ m
  have hpow : (10 : ℤ) ^ m = (10 : ℤ) ^ l * (10 : ℤ) ^ (m - l) := by
    rw [← pow_add, Nat.add_sub_of_le hlm]
  push_cast at hmul hr1 hr2; rw [hpow] at hr2; linarith

private lemma diff_eq_mul_nine_fact {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) (hml : m ≤ l) :
    (10 : ℤ) ^ m * ((d₁ : ℤ) * (10 : ℤ) ^ (l - m) - (d₂ : ℤ)) -
      (9 * s₂ + (d₁ : ℤ) - (d₂ : ℤ)) = 9 * ((b : ℤ) + s₁) * (b : ℤ) ^ n := by
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
  have hmul := congrArg (· * 9) heq; rw [thabitWilliamsVal_def, sub_mul] at hmul
  have hr1 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
  have hr2 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ m
  have hpow : (10 : ℤ) ^ l = (10 : ℤ) ^ m * (10 : ℤ) ^ (l - m) := by
    rw [← pow_add, Nat.add_sub_of_le hml]
  push_cast at hmul hr1 hr2; rw [hpow] at hr1; linarith

private lemma diff_posA {b : ℕ} {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ} (hb : 3 ≤ b)
    (hsol : IsDiffRepdigitSolution b 10 s₁ s₂ d₁ d₂ l m n) (hml : m ≤ l) :
    0 < (d₁ : ℤ) * (10 : ℤ) ^ (l - m) - (d₂ : ℤ) := by
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨hb2, _, hs₁, hs₂, hd₁, _, _, hd₂', _, hm₁, heq⟩
  rcases Nat.eq_zero_or_pos (l - m) with h0 | hpos
  · have hlm : l = m := by omega
    subst hlm
    have htw_pos : 0 < thabitWilliamsVal b n s₁ s₂ :=
      (thabitWilliamsVal_pos_iff hb2 hs₁ hs₂).mpr (by omega)
    have hmul : (d₂ : ℤ) * ((10 : ℤ) ^ l - 1) < (d₁ : ℤ) * ((10 : ℤ) ^ l - 1) := by
      have h1 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₁ l
      have h2 := intCast_repdigitVal_mul_sub_one (by omega : 2 ≤ 10) d₂ l
      push_cast at heq h1 h2; linarith
    have h10 : (1 : ℤ) < (10 : ℤ) ^ l := one_lt_pow₀ (by norm_num) (by omega)
    have hd : (d₂ : ℤ) < (d₁ : ℤ) := lt_of_mul_lt_mul_right hmul (by linarith)
    rw [h0, pow_zero, mul_one]; linarith
  · have h10 : (10 : ℤ) ≤ (10 : ℤ) ^ (l - m) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 10) hpos
    have hd1z : (1 : ℤ) ≤ (d₁ : ℤ) := by exact_mod_cast hd₁
    have hd2z : (d₂ : ℤ) ≤ 9 := by exact_mod_cast hd₂'
    nlinarith

private lemma not_five_dvd_mul_three_pow {a n : ℕ} (ha : ¬ 5 ∣ a) : ¬ 5 ∣ a * 3 ^ n := by
  intro hdvd
  rcases (by decide : Nat.Prime 5).dvd_mul.mp hdvd with h1 | h2
  · exact ha h1
  · exact (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h2)

private lemma modEq_of_nine_mul_three_pow {x y s₁ : ℤ} {n : ℕ} (hn : 80 ≤ n)
    (heq : x - y = 9 * (3 + s₁) * (3 : ℤ) ^ n) :
    x ≡ y [ZMOD ((3 ^ 82 : ℕ) : ℤ)] := by
  have hdvd : ((3 ^ 82 : ℕ) : ℤ) ∣ 9 * (3 + s₁) * (3 : ℤ) ^ n := by
    obtain ⟨t, ht⟩ := pow_dvd_pow (3 : ℤ) hn
    refine ⟨(3 + s₁) * t, ?_⟩
    rw [ht]; push_cast; ring
  exact (Int.modEq_iff_dvd.mpr (heq ▸ hdvd)).symm

private lemma modEq_of_nine_mul_nine_pow {x y s₁ : ℤ} {n : ℕ} (hn : 40 ≤ n)
    (heq : x - y = 9 * (9 + s₁) * (9 : ℤ) ^ n) :
    x ≡ y [ZMOD ((3 ^ 82 : ℕ) : ℤ)] := by
  have h9 : (9 : ℤ) ^ n = (3 : ℤ) ^ (2 * n) := by
    rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num, ← pow_mul]
  have hdvd : ((3 ^ 82 : ℕ) : ℤ) ∣ 9 * (9 + s₁) * (9 : ℤ) ^ n := by
    obtain ⟨t, ht⟩ := pow_dvd_pow (3 : ℤ) (by omega : 80 ≤ 2 * n)
    refine ⟨(9 + s₁) * t, ?_⟩
    rw [h9, ht]; push_cast; ring
  exact (Int.modEq_iff_dvd.mpr (heq ▸ hdvd)).symm

/-- Every ordered (`l ≤ m`) decimal sum-of-two-repdigits solution in base `b = 3` with gap
`m - l ≤ 39` and `l < 10 ^ 32` satisfies `n ≤ 79`. -/
theorem decimal_sum_b3_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n)
    (hlm : l ≤ m) (hgap : m - l ≤ 39) (hl : l < 10 ^ 32) : n ≤ 79 := by
  have hfact := sum_eq_mul_nine_fact hsol hlm
  push_cast at hfact
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl₁, _, _⟩
  by_cases hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) = 0
  · exfalso
    have h10 : (5 : ℤ) ∣ (10 : ℤ) ^ l :=
      (by decide : (5 : ℤ) ∣ 10).trans (dvd_pow_self 10 (by omega))
    have h5 : (5 : ℤ) ∣ 9 * ((3 : ℤ) + s₁) * (3 : ℤ) ^ n :=
      (by linarith : 9 * ((3 : ℤ) + s₁) * (3 : ℤ) ^ n =
        (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ (m - l))) ▸
        dvd_mul_of_dvd_left h10 _
    rw [isSign_iff] at hs₁; rcases hs₁ with rfl | rfl
    · have hnat : 5 ∣ 18 * 3 ^ n := by
        exact_mod_cast (by norm_num at h5; exact h5 : (5 : ℤ) ∣ 18 * 3 ^ n)
      exact not_five_dvd_mul_three_pow (by decide) hnat
    · have hnat : 5 ∣ 36 * 3 ^ n := by
        exact_mod_cast (by norm_num at h5; exact h5 : (5 : ℤ) ∣ 36 * 3 ^ n)
      exact not_five_dvd_mul_three_pow (by decide) hnat
  · by_contra hn; push Not at hn
    exact decimal_sum_p3_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hl₁ hl hC
      (modEq_of_nine_mul_three_pow (n := n) hn hfact)

/-- Every ordered (`l ≤ m`) decimal sum-of-two-repdigits solution in base `b = 9` with gap
`m - l ≤ 39` and `l < 10 ^ 32` satisfies `n ≤ 41`. -/
theorem decimal_sum_b9_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsSumRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n)
    (hlm : l ≤ m) (hgap : m - l ≤ 39) (hl : l < 10 ^ 32) : n ≤ 41 := by
  have hfact := sum_eq_mul_nine_fact hsol hlm
  push_cast at hfact
  rw [isSumRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', hl₁, _, _⟩
  by_cases hC : 9 * s₂ + (d₁ : ℤ) + (d₂ : ℤ) = 0
  · have hmul_eq : (10 : ℤ) ^ l * ((d₁ : ℤ) + (d₂ : ℤ) * (10 : ℤ) ^ (m - l)) =
        9 * ((9 : ℤ) + s₁) * (9 : ℤ) ^ n := by linarith
    rw [isSign_iff] at hs₁; rcases hs₁ with rfl | rfl
    · exfalso
      have h10 : (5 : ℤ) ∣ (10 : ℤ) ^ l :=
        (by decide : (5 : ℤ) ∣ 10).trans (dvd_pow_self 10 (by omega))
      have h5 : (5 : ℤ) ∣ 72 * (3 : ℤ) ^ (2 * n) := by
        have : 9 * ((9 : ℤ) + -1) * (9 : ℤ) ^ n = 72 * (3 : ℤ) ^ (2 * n) := by
          rw [show (9 : ℤ) ^ n = (3 : ℤ) ^ (2 * n) by
            rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num, ← pow_mul]]; ring
        rw [← this, ← hmul_eq]; exact dvd_mul_of_dvd_left h10 _
      exact not_five_dvd_mul_three_pow (by decide) (by exact_mod_cast h5 : 5 ∣ 72 * 3 ^ (2 * n))
    · have hl_eq : l = 1 := by
        by_contra hl_ne
        have h25 : (25 : ℤ) ∣ (10 : ℤ) ^ l :=
          (by decide : (25 : ℤ) ∣ 10 ^ 2).trans (pow_dvd_pow 10 (by omega : 2 ≤ l))
        have h25_rhs : (25 : ℤ) ∣ 90 * (3 : ℤ) ^ (2 * n) := by
          have : 9 * ((9 : ℤ) + 1) * (9 : ℤ) ^ n = 90 * (3 : ℤ) ^ (2 * n) := by
            rw [show (9 : ℤ) ^ n = (3 : ℤ) ^ (2 * n) by
              rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num, ← pow_mul]]; ring
          rw [← this, ← hmul_eq]; exact dvd_mul_of_dvd_left h25 _
        have h5_rhs : (5 : ℤ) ∣ 18 * (3 : ℤ) ^ (2 * n) :=
          (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp
            (by simpa [show (25 : ℤ) = 5 * 5 by norm_num,
              show 90 * (3 : ℤ) ^ (2 * n) = 5 * (18 * (3 : ℤ) ^ (2 * n)) by ring] using h25_rhs)
        exact not_five_dvd_mul_three_pow (by decide)
          (by exact_mod_cast h5_rhs : 5 ∣ 18 * 3 ^ (2 * n))
      subst hl_eq; rw [pow_one] at hmul_eq
      have hpow_eq : 9 ^ (n + 1) = d₁ + d₂ * 10 ^ (m - 1) := by
        have hz : ((9 ^ (n + 1) : ℕ) : ℤ) = ((d₁ + d₂ * 10 ^ (m - 1) : ℕ) : ℤ) := by
          push_cast; rw [pow_succ']; linarith
        exact_mod_cast hz
      have hlt : 9 ^ (n + 1) < 9 ^ 42 := by
        calc 9 ^ (n + 1) = d₁ + d₂ * 10 ^ (m - 1) := hpow_eq
          _ ≤ 9 + 9 * 10 ^ 39 :=
            Nat.add_le_add hd₁' (Nat.mul_le_mul hd₂' (Nat.pow_le_pow_right (by omega) hgap))
          _ < 9 ^ 42 := by decide
      have : n + 1 < 42 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 9)).mp hlt
      omega
  · by_contra hn; push Not at hn
    exact decimal_sum_p3_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hl₁ hl hC
      (modEq_of_nine_mul_nine_pow (n := n) (by omega) hfact)

/-- Every decimal difference-of-two-repdigits solution in base `b = 3` with `m ≤ l`, gap
`l - m ≤ 39`, and `m < 10 ^ 32` satisfies `n ≤ 79`. -/
theorem decimal_diff_b3_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 3 10 s₁ s₂ d₁ d₂ l m n)
    (hml : m ≤ l) (hgap : l - m ≤ 39) (hm : m < 10 ^ 32) : n ≤ 79 := by
  have hfact := diff_eq_mul_nine_fact hsol hml
  push_cast at hfact
  have hposA := diff_posA (by omega : 3 ≤ 3) hsol hml
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm₁, heq⟩
  by_cases htriv : l - m = 0 ∧ m = 1
  · obtain ⟨h0, rfl⟩ := htriv
    have hlm : l = 1 := by omega
    subst hlm
    rw [repdigitVal_one_right (by omega), repdigitVal_one_right (by omega),
      thabitWilliamsVal_def] at heq
    push_cast at heq
    by_contra hn; push Not at hn
    have h3n : (9 : ℤ) ≤ (3 : ℤ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 2 ≤ n)
    have hd1z : (d₁ : ℤ) ≤ 9 := by omega
    have hd2z : (1 : ℤ) ≤ d₂ := by omega
    rw [isSign_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> nlinarith
  · by_contra hn; push Not at hn
    exact decimal_diff_p3_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hm₁ hm hposA htriv
      (modEq_of_nine_mul_three_pow (n := n) hn hfact)

/-- Every decimal difference-of-two-repdigits solution in base `b = 9` with `m ≤ l`, gap
`l - m ≤ 39`, and `m < 10 ^ 32` satisfies `n ≤ 39`. -/
theorem decimal_diff_b9_n_le_of_gap {s₁ s₂ : ℤ} {d₁ d₂ l m n : ℕ}
    (hsol : IsDiffRepdigitSolution 9 10 s₁ s₂ d₁ d₂ l m n)
    (hml : m ≤ l) (hgap : l - m ≤ 39) (hm : m < 10 ^ 32) : n ≤ 39 := by
  have hfact := diff_eq_mul_nine_fact hsol hml
  push_cast at hfact
  have hposA := diff_posA (by omega : 3 ≤ 9) hsol hml
  rw [isDiffRepdigitSolution_iff] at hsol
  rcases hsol with ⟨_, _, hs₁, hs₂, hd₁, hd₁', hd₂, hd₂', _, hm₁, heq⟩
  by_cases htriv : l - m = 0 ∧ m = 1
  · obtain ⟨h0, rfl⟩ := htriv
    have hlm : l = 1 := by omega
    subst hlm
    rw [repdigitVal_one_right (by omega), repdigitVal_one_right (by omega),
      thabitWilliamsVal_def] at heq
    push_cast at heq
    by_contra hn; push Not at hn
    have h9n : (9 : ℤ) ≤ (9 : ℤ) ^ n := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 9) (by omega : 1 ≤ n)
    have hd1z : (d₁ : ℤ) ≤ 9 := by omega
    have hd2z : (1 : ℤ) ≤ d₂ := by omega
    rw [isSign_iff] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> nlinarith
  · by_contra hn; push Not at hn
    exact decimal_diff_p3_step2 hs₂ hd₁ hd₁' hd₂ hd₂' hgap hm₁ hm hposA htriv
      (modEq_of_nine_mul_nine_pow (n := n) hn hfact)

end Papers.arxiv_2507_12906

end
