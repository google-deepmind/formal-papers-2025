module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "The
   Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member
   of the $k$th Lucas sequence", arXiv:2504.02514, https://arxiv.org/abs/2504.02514. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02514.Defs
public import Papers.arxiv_2504_02514.CaseR3ToKBounds

import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.TwoAdic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Multiplicity

/-!
# Section 6.5: Elimination of the Residue Range $3 \le r \le k$

This module formalizes the elimination sweep of Section 6.5 of Batte and Luca
(`arXiv:2504.02514v1`), ruling out solutions $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $200 < k < 7 \cdot 10^{16}$ and
$3 \le n \bmod (k + 1) \le k$ under the explicit growth bounds on $n$ and the linear form
$\Gamma_1$, using the analytic, $2$-adic, and $(\delta, d)$ bounds from
`Papers.arxiv_2504_02514.CaseR3ToKBounds`.

## Main declarations

- `Papers.arxiv_2504_02514.no_solution_of_three_le_r_of_bounds`: complete elimination of all
  candidates with $3 \le n \bmod (k + 1) \le k$.

## Source correspondence

Formalizes the elimination step of Section 6.5 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`, lines 722--737), combining the bounds in
`CaseR3ToKBounds` (`main.tex`, lines 587--721) with analytic elimination of the remaining bucket
and decidable congruence/valuation checks modulo $2^{64}$:
- Congruence elimination of all remaining $(m, a, k)$ triples (lines 722--737):
  `no_solution_of_three_le_r_of_bounds`.

## Formalization Notes

In `main.tex` lines 674 and 720, the lower bound $m \ge 9$ is stated for $k > 200$, whereas for
$201 \le k \le 255$ one has $\log_2 k < 8$ so $m = 8$ is not excluded by $k > 200$ alone.
Accordingly, `CaseR3ToKBounds.abs_k_sub_two_pow_lt_300` proves $8 \le m \le 55$, and
`no_solution_of_three_le_r_of_bounds` eliminates $m = 8$ alongside $9 \le m \le 55$.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Bucket 4 (`16 ≤ m ≤ 55`, `t < -(m - 2)`): Purely Analytic Elimination -/

private lemma bucket4_impossible {m r a : ℕ} {δ : ℤ}
    (hm16 : 16 ≤ m) (hm55 : m ≤ 55) (hr3 : 3 ≤ r)
    (ha1 : 1 ≤ a) (ha_eq : a = padicValInt 2 (Int.kGenLucasCongFactor m r))
    (hd_le : a - 1 ≤ 3 * m + 2)
    (hδ_lo : 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) - 182000 < 100000 * δ)
    (hr_rel : (r : ℤ) = (2 : ℤ) ^ m + δ - ((a - 1 : ℕ) : ℤ))
    (ht_lt : δ - ((a - 1 : ℕ) : ℤ) < -((m - 2 : ℕ) : ℤ)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := a - 1; set u : ℕ := ((d : ℤ) - δ).toNat
  have hu_cast : (u : ℤ) = (d : ℤ) - δ := by dsimp [u]; omega
  have hu_ge : m - 1 ≤ u := by omega
  have hu_le : u ≤ 3 * m + 5 := by omega
  have hu_lt_2m : u < 2 ^ m := by
    have : 65536 ≤ 2 ^ m :=
      (by decide : 65536 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right (by omega) hm16)
    omega
  have hr_nat : r = 2 ^ m - u := by
    exact_mod_cast
      (by rw [Nat.cast_sub hu_lt_2m.le, Nat.cast_pow, Nat.cast_ofNat, hu_cast]; omega :
        (r : ℤ) = ((2 ^ m - u : ℕ) : ℤ))
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j) =
        ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (u - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_Icc.mp hj
    rw [show r + j = 2 ^ m - (u - j) by omega]
    exact multiplicity_two_pow_sub (by omega) (by omega)
  have hval_u_prod :
      multiplicity 2 (Nat.factorial (m - 2)) + multiplicity 2 ((u - 1).choose (m - 2)) =
        ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (u - j) := by
    have hdesc_u : Nat.factorial (m - 2) * (u - 1).choose (m - 2) =
        ∏ j ∈ Finset.Icc 1 (m - 2), (u - j) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      refine Finset.prod_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
          by simp only [Finset.mem_Icc] at hj; omega⟩)
        (fun i _ ↦ by omega)
    have h1 := Nat.multiplicity_mul (p := 2) (Nat.factorial_ne_zero (m - 2))
      (Nat.choose_pos (by omega : m - 2 ≤ u - 1)).ne'
    rw [hdesc_u, multiplicity_two_prod (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; omega)] at h1
    exact h1.symm
  have hv_ch_le : multiplicity 2 ((u - 1).choose (m - 2)) ≤ 7 := by
    have h1 : 2 ^ ((u - 1).choose (m - 2)).factorization 2 ≤ u - 1 :=
      Nat.pow_factorization_choose_le (by omega)
    rw [Nat.factorization_def _ Nat.prime_two] at h1
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (by omega : 2 ^ multiplicity 2 ((u - 1).choose (m - 2)) < 2 ^ 8)
    omega
  have hQ_ne : quadCongPoly m (-(u : ℤ)) ≠ 0 := quadCongPoly_ne_zero (by omega) (-(u : ℤ))
  have hQ_abs_lt : |quadCongPoly m (-(u : ℤ))| < (2 : ℤ) ^ 16 := by
    rw [quadCongPoly_def, abs_lt]
    have hm16Z : (16 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm16
    have hm55Z : (m : ℤ) ≤ 55 := by exact_mod_cast hm55
    have hu_geZ : (m : ℤ) - 1 ≤ (u : ℤ) := by
      have : ((m - 1 : ℕ) : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_ge
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this; exact this
    have hu_leZ : (u : ℤ) ≤ 3 * (m : ℤ) + 5 := by exact_mod_cast hu_le
    constructor
    · have h12 : 12 * (3 * (-(u : ℤ)) ^ 2 + (10 * (m : ℤ) - 3) * (-(u : ℤ)) +
          8 * (m : ℤ) * ((m : ℤ) - 1)) =
          (6 * (-(u : ℤ)) + 10 * (m : ℤ) - 3) ^ 2 - (4 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 9) := by
        ring
      nlinarith only [h12, sq_nonneg (6 * (-(u : ℤ)) + 10 * (m : ℤ) - 3), hm16Z, hm55Z]
    · have hfac : (3 * (-(u : ℤ)) ^ 2 + (10 * (m : ℤ) - 3) * (-(u : ℤ)) +
          8 * (m : ℤ) * ((m : ℤ) - 1)) - (5 * (m : ℤ) ^ 2 + 41 * (m : ℤ) + 90) =
          ((u : ℤ) - (3 * (m : ℤ) + 5)) * (3 * (u : ℤ) - (m : ℤ) + 18) := by ring
      have hneg : ((u : ℤ) - (3 * (m : ℤ) + 5)) * (3 * (u : ℤ) - (m : ℤ) + 18) ≤ 0 := by
        nlinarith only [hm16Z, hu_geZ, hu_leZ]
      nlinarith only [hfac, hneg, hm16Z, hm55Z]
  have hvQ_eq : padicValInt 2 (quadCongPoly m (r : ℤ)) =
      padicValInt 2 (quadCongPoly m (-(u : ℤ))) := by
    rw [show (r : ℤ) = (2 : ℤ) ^ m + (-(u : ℤ)) by
      rw [hr_nat, Nat.cast_sub hu_lt_2m.le, Nat.cast_pow, Nat.cast_ofNat]; ring]
    exact padicValInt_two_of_modEq_two_pow hQ_ne
      (hQ_abs_lt.trans_le (pow_right_mono₀ (by norm_num) hm16))
      (quadCongPoly_modEq_shift m (-(u : ℤ)))
  have hvQ_le : padicValInt 2 (quadCongPoly m (-(u : ℤ))) ≤ 15 := by
    have hle : (2 : ℤ) ^ padicValInt 2 (quadCongPoly m (-(u : ℤ))) ≤
        |quadCongPoly m (-(u : ℤ))| :=
      Int.le_of_dvd (abs_pos.mpr hQ_ne) (int_dvd_abs (padicValInt_dvd (p := 2) _))
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (by exact_mod_cast hle.trans_lt hQ_abs_lt : 2 ^ _ < 2 ^ 16)
    omega
  have hmf_ge := multiplicity_two_factorial_step (m := m) (by omega)
  have hval_main := padicValInt_kGenLucasCongFactor_sum_eq (m := m) (r := r) (by omega) (by omega)
  rw [← ha_eq, hsum_eq, ← hval_u_prod, hvQ_eq] at hval_main
  omega

/-! ### Computational Verification Primitives (`v2Nat`, Base-16 `powMod`, and `congMod`) -/

private def v2NatAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + v2NatAux fuel (n / 2) else 0

private def v2Nat (n : ℕ) : ℕ := v2NatAux n n

private lemma v2NatAux_eq_multiplicity : ∀ fuel n : ℕ, 0 < n → n ≤ fuel →
    v2NatAux fuel n = multiplicity 2 n
  | 0, _, hn, hle => by omega
  | fuel + 1, n, hn, hle => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp only [v2NatAux]
    by_cases hmod : n % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hdiv_pos : 0 < n / 2 := by omega
      rw [v2NatAux_eq_multiplicity fuel (n / 2) hdiv_pos (by omega)]
      have hmul : n = 2 * (n / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
      conv_rhs => rw [hmul]
      rw [Nat.multiplicity_mul (by decide) hdiv_pos.ne', Nat.multiplicity_self (by omega : 1 < 2)]
    · simp only [hmod, ↓reduceIte]
      exact (multiplicity_eq_zero_of_not_dvd (fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h))).symm

private lemma v2Nat_eq_multiplicity {n : ℕ} (hn : 0 < n) : v2Nat n = multiplicity 2 n :=
  v2NatAux_eq_multiplicity n n hn le_rfl

private def v2Int (z : ℤ) : ℕ := v2Nat z.natAbs

private lemma v2Int_eq_padicValInt {z : ℤ} (hz : z ≠ 0) : v2Int z = padicValInt 2 z := by
  dsimp [v2Int]; rw [v2Nat_eq_multiplicity (Int.natAbs_pos.mpr hz), padicValInt]

private def v2Fact : ℕ → ℕ
  | 0 => 0
  | n + 1 => v2Fact n + v2Nat (n + 1)

private lemma v2Fact_eq_multiplicity (n : ℕ) : v2Fact n = multiplicity 2 (Nat.factorial n) := by
  rw [multiplicity_two_factorial]
  induction n with
  | zero => simp [v2Fact]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp),
      show v2Fact (n + 1) = v2Fact n + v2Nat (n + 1) from rfl,
      ih, v2Nat_eq_multiplicity (Nat.succ_pos n), add_comm]

private def sumV2Range (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => sumV2Range start len + v2Nat (start + len + 1)

private lemma sumV2Range_eq (r : ℕ) : ∀ len : ℕ,
    sumV2Range r len = ∑ j ∈ Finset.Icc 1 len, multiplicity 2 (r + j)
  | 0 => by simp [sumV2Range]
  | len + 1 => by
    have hIcc : Finset.Icc 1 (len + 1) = insert (len + 1) (Finset.Icc 1 len) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp),
      show sumV2Range r (len + 1) = sumV2Range r len + v2Nat (r + len + 1) from rfl,
      sumV2Range_eq r len, v2Nat_eq_multiplicity (by omega), add_assoc, add_comm]

private def powSmallMod (base : ℕ) : ℕ → ℕ → ℕ
  | 0, mod => 1 % mod
  | e + 1, mod => (powSmallMod base e mod * base) % mod

private lemma powSmallMod_eq (base mod : ℕ) : ∀ e : ℕ, powSmallMod base e mod = base ^ e % mod
  | 0 => by simp [powSmallMod]
  | e + 1 => by
    rw [powSmallMod, powSmallMod_eq base mod e, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def powMod16Aux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, mod => acc % mod
  | fuel + 1, base, exp, acc, mod =>
    if exp = 0 then acc % mod
    else
      let d := exp % 16
      let acc' := if d = 0 then acc else (acc * powSmallMod base d mod) % mod
      let b2 := (base * base) % mod
      let b4 := (b2 * b2) % mod
      let b8 := (b4 * b4) % mod
      powMod16Aux fuel ((b8 * b8) % mod) (exp / 16) acc' mod

private def powMod (base exp mod : ℕ) : ℕ :=
  powMod16Aux 16 (base % mod) exp (1 % mod) mod

private lemma powMod16Aux_spec : ∀ fuel base exp acc mod : ℕ, exp < 16 ^ fuel →
    powMod16Aux fuel base exp acc mod = (acc * base ^ exp) % mod
  | 0, _, exp, acc, mod, hlt => by
    obtain rfl : exp = 0 := by omega
    simp [powMod16Aux]
  | fuel + 1, base, exp, acc, mod, hlt => by
    simp only [powMod16Aux]
    by_cases he : exp = 0
    · subst he; simp
    · simp only [he, ↓reduceIte]
      have hdiv_lt : exp / 16 < 16 ^ fuel := by rw [pow_succ'] at hlt; omega
      rw [powMod16Aux_spec fuel _ (exp / 16) _ mod hdiv_lt]
      have hsqMod : ∀ x y : ℕ, x ≡ y [MOD mod] → (x * x) % mod ≡ y ^ 2 [MOD mod] := fun x y h ↦
        (Nat.mod_modEq _ mod).trans (by simpa [sq] using h.mul h)
      have hb2 : (base * base) % mod ≡ base ^ 2 [MOD mod] := hsqMod base base rfl
      have hb4 := hsqMod _ _ hb2; rw [← pow_mul] at hb4
      have hb8 := hsqMod _ _ hb4; rw [← pow_mul] at hb8
      have hb16 := hsqMod _ _ hb8; rw [← pow_mul] at hb16
      have hacc : (if exp % 16 = 0 then acc else (acc * powSmallMod base (exp % 16) mod) % mod) ≡
          acc * base ^ (exp % 16) [MOD mod] := by
        by_cases hd : exp % 16 = 0
        · simp [hd]; rfl
        · simp only [hd, ↓reduceIte, powSmallMod_eq]
          exact (Nat.mod_modEq _ mod).trans (Nat.ModEq.mul_left acc (Nat.mod_modEq _ mod))
      have hprod := hacc.mul (hb16.pow (exp / 16))
      rwa [show acc * base ^ (exp % 16) * (base ^ (2 * 2 * 2 * 2)) ^ (exp / 16) =
        acc * base ^ exp by
          rw [← pow_mul, mul_assoc, ← pow_add, add_comm (exp % 16), Nat.div_add_mod]] at hprod

private lemma powMod_eq_mod {base exp mod : ℕ} (hexp : exp < 2 ^ 64) :
    powMod base exp mod = base ^ exp % mod := by
  dsimp [powMod]
  rw [powMod16Aux_spec 16 (base % mod) exp (1 % mod) mod (by omega : exp < 16 ^ 16)]
  have h1 := (Nat.mod_modEq 1 mod).mul ((Nat.mod_modEq base mod).pow exp)
  simpa only [one_mul, Nat.ModEq] using h1

private def prodRangeMod (r : ℕ) : ℕ → ℕ → ℕ
  | 0, mod => 1 % mod
  | len + 1, mod => (prodRangeMod r len mod * ((r + len + 1) % mod)) % mod

private lemma prodRangeMod_eq (r mod : ℕ) : ∀ len : ℕ,
    prodRangeMod r len mod = (∏ j ∈ Finset.Icc 1 len, (r + j)) % mod
  | 0 => by simp [prodRangeMod]
  | len + 1 => by
    have hIcc : Finset.Icc 1 (len + 1) = insert (len + 1) (Finset.Icc 1 len) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), prodRangeMod, prodRangeMod_eq r mod len]
    have h := (Nat.mod_modEq (∏ j ∈ Finset.Icc 1 len, (r + j)) mod).mul
      (Nat.mod_modEq (r + len + 1) mod)
    change (∏ j ∈ Finset.Icc 1 len, (r + j)) % mod * ((r + len + 1) % mod) ≡
      (r + (len + 1)) * ∏ x ∈ Finset.Icc 1 len, (r + x) [MOD mod]
    rw [mul_comm (r + (len + 1)), ← add_assoc]
    exact h

private def factMod : ℕ → ℕ → ℕ
  | 0, mod => 1 % mod
  | n + 1, mod => (factMod n mod * ((n + 1) % mod)) % mod

private lemma factMod_eq (mod : ℕ) : ∀ n : ℕ, factMod n mod = Nat.factorial n % mod
  | 0 => by simp [factMod]
  | n + 1 => by
    rw [factMod, factMod_eq mod n, Nat.factorial_succ]
    have h := (Nat.mod_modEq (Nat.factorial n) mod).mul (Nat.mod_modEq (n + 1) mod)
    change (Nat.factorial n % mod * ((n + 1) % mod)) ≡ (n + 1) * Nat.factorial n [MOD mod]
    rw [mul_comm (n + 1)]; exact h

private def congMod (M k m r a : ℕ) : Bool :=
  let mod : ℕ := 2 ^ M
  let prodR := prodRangeMod r (m - 2) mod
  let qMod := (quadCongPoly m (r : ℤ) % (mod : ℤ)).toNat
  let km1Sq := (((k - 1) % mod) * ((k - 1) % mod)) % mod
  let baseL := (((km1Sq * prodR) % mod) * qMod) % mod
  let lhs := if m % 2 = 0 then baseL else (mod - baseL) % mod
  let mf := factMod m mod
  let p2 := powMod 2 (a + 2) mod
  let pkk := powMod k k mod
  let phalf := powMod ((k + 1) / 2) (k + 1) mod
  let diff := (pkk + mod - phalf) % mod
  let rhs := (((mf * p2) % mod) * diff) % mod
  lhs == rhs

private lemma congMod_eq_true_of_modEq {M k m r a : ℕ}
    (hk1 : 1 ≤ k) (hk_lt : k + 1 < 2 ^ 64) (ha_lt : a + 2 < 2 ^ 64)
    (hmod : (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
        (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ) ≡
      (Nat.factorial m : ℤ) * (2 : ℤ) ^ (a + 2) *
        ((k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1)) [ZMOD (2 : ℤ) ^ M]) :
    congMod M k m r a = true := by
  set mod : ℕ := 2 ^ M
  have hmod_pos : 0 < mod := by positivity
  have hmodZ_pos : (0 : ℤ) < (mod : ℤ) := by exact_mod_cast hmod_pos
  have hmodZ_eq : (2 : ℤ) ^ M = (mod : ℤ) := by exact_mod_cast (rfl : 2 ^ M = mod)
  rw [hmodZ_eq] at hmod
  set km1Sq := (((k - 1) % mod) * ((k - 1) % mod)) % mod
  set prodR := prodRangeMod r (m - 2) mod
  set qMod := (quadCongPoly m (r : ℤ) % (mod : ℤ)).toNat
  set baseL := (((km1Sq * prodR) % mod) * qMod) % mod
  have hkm1Sq : (km1Sq : ℤ) ≡ ((k : ℤ) - 1) ^ 2 [ZMOD (mod : ℤ)] := by
    have hnat : km1Sq ≡ (k - 1) * (k - 1) [MOD mod] :=
      (Nat.mod_modEq _ mod).trans ((Nat.mod_modEq (k - 1) mod).mul (Nat.mod_modEq (k - 1) mod))
    have hz := Int.natCast_modEq_iff.mpr hnat
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at hz; rwa [sq]
  have hprodR : (prodR : ℤ) ≡
      (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) [ZMOD (mod : ℤ)] := by
    dsimp [prodR]; rw [prodRangeMod_eq]
    simpa [Nat.cast_prod, Nat.cast_add] using
      Int.natCast_modEq_iff.mpr (Nat.mod_modEq (∏ j ∈ Finset.Icc 1 (m - 2), (r + j)) mod)
  have hqMod : (qMod : ℤ) ≡ quadCongPoly m (r : ℤ) [ZMOD (mod : ℤ)] := by
    dsimp [qMod]; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hmodZ_pos.ne')]
    exact Int.mod_modEq _ (mod : ℤ)
  have hbaseL : (baseL : ℤ) ≡ ((k : ℤ) - 1) ^ 2 *
      (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ)
      [ZMOD (mod : ℤ)] := by
    have h1 : (baseL : ℤ) ≡ ((km1Sq : ℤ) * (prodR : ℤ)) * (qMod : ℤ) [ZMOD (mod : ℤ)] := by
      have hnat : baseL ≡ km1Sq * prodR * qMod [MOD mod] :=
        (Nat.mod_modEq _ mod).trans (Nat.ModEq.mul_right qMod (Nat.mod_modEq _ mod))
      have hz := Int.natCast_modEq_iff.mpr hnat
      rwa [Nat.cast_mul, Nat.cast_mul] at hz
    exact h1.trans ((hkm1Sq.mul hprodR).mul hqMod)
  set lhs := if m % 2 = 0 then baseL else (mod - baseL) % mod
  have hlhs_lt : lhs < mod := by dsimp [lhs]; split_ifs <;> exact Nat.mod_lt _ hmod_pos
  have hlhs_mod : (lhs : ℤ) ≡ (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
        (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ)
      [ZMOD (mod : ℤ)] := by
    dsimp [lhs]; by_cases hm2 : m % 2 = 0
    · simp only [hm2, ↓reduceIte]; rw [(Nat.even_iff.mpr hm2).neg_one_pow, one_mul]; exact hbaseL
    · simp only [hm2, ↓reduceIte]; rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]
      have h1 := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (mod - baseL) mod)
      rw [Nat.cast_sub (Nat.mod_lt _ hmod_pos).le] at h1
      simpa [neg_mul, mul_assoc] using
        (h1.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)).trans hbaseL.neg
  set mf := factMod m mod; set p2 := powMod 2 (a + 2) mod
  set pkk := powMod k k mod; set phalf := powMod ((k + 1) / 2) (k + 1) mod
  set diff := (pkk + mod - phalf) % mod; set rhs := (((mf * p2) % mod) * diff) % mod
  have hmf : (mf : ℤ) ≡ (Nat.factorial m : ℤ) [ZMOD (mod : ℤ)] := by
    dsimp [mf]; rw [factMod_eq]; exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ mod)
  have hp2 : (p2 : ℤ) ≡ (2 : ℤ) ^ (a + 2) [ZMOD (mod : ℤ)] := by
    dsimp [p2]; rw [powMod_eq_mod ha_lt]
    simpa using Int.natCast_modEq_iff.mpr (Nat.mod_modEq (2 ^ (a + 2)) mod)
  have hpkk : (pkk : ℤ) ≡ (k : ℤ) ^ k [ZMOD (mod : ℤ)] := by
    dsimp [pkk]; rw [powMod_eq_mod (by omega)]
    simpa using Int.natCast_modEq_iff.mpr (Nat.mod_modEq (k ^ k) mod)
  have hphalf : (phalf : ℤ) ≡ (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1) [ZMOD (mod : ℤ)] := by
    dsimp [phalf]; rw [powMod_eq_mod hk_lt]
    simpa using Int.natCast_modEq_iff.mpr (Nat.mod_modEq (((k + 1) / 2) ^ (k + 1)) mod)
  have hphalf_lt : phalf < mod := by
    dsimp [phalf]; rw [powMod_eq_mod hk_lt]; exact Nat.mod_lt _ hmod_pos
  have hdiff : (diff : ℤ) ≡ (k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1) [ZMOD (mod : ℤ)] := by
    have h1 := Int.natCast_modEq_iff.mpr (Nat.mod_modEq (pkk + mod - phalf) mod)
    rw [Nat.cast_sub (by omega), Nat.cast_add] at h1
    exact (h1.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)).trans (hpkk.sub hphalf)
  have hrhs_mod : (rhs : ℤ) ≡ (Nat.factorial m : ℤ) * (2 : ℤ) ^ (a + 2) *
        ((k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1)) [ZMOD (mod : ℤ)] := by
    have h1 : (rhs : ℤ) ≡ ((mf : ℤ) * (p2 : ℤ)) * (diff : ℤ) [ZMOD (mod : ℤ)] := by
      have hnat : rhs ≡ mf * p2 * diff [MOD mod] :=
        (Nat.mod_modEq _ mod).trans (Nat.ModEq.mul_right diff (Nat.mod_modEq _ mod))
      have hz := Int.natCast_modEq_iff.mpr hnat
      rwa [Nat.cast_mul, Nat.cast_mul] at hz
    exact h1.trans ((hmf.mul hp2).mul hdiff)
  have hnat_eq : lhs = rhs := by
    have hnat_mod := Int.natCast_modEq_iff.mp ((hlhs_mod.trans hmod).trans hrhs_mod.symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlhs_lt,
      Nat.mod_eq_of_lt (Nat.mod_lt _ hmod_pos)] at hnat_mod
  change (lhs == rhs) = true; simp [hnat_eq]

/-! ### Decidable Sweeps for Buckets 1, 2, and 3 -/

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow f n && f n

private lemma allBelow_true {f : ℕ → Bool} : ∀ {n i : ℕ},
    allBelow f n = true → i < n → f i = true
  | 0, _, _, hi => by omega
  | n + 1, i, h, hi => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact allBelow_true h.1 hlt
    · exact h.2

private def checkB1Row (m : ℕ) (delta : ℤ) : Bool :=
  let k : ℕ := ((2 : ℤ) ^ m + delta).toNat
  allBelow (fun d ↦
    let X : ℤ := 3 * (m : ℤ) - (d : ℤ)
    if 69315 * X - 285000 < 100000 * delta && 100000 * delta < 69315 * X + 40000 then
      let r := k - d; let a := d + 1
      if v2Fact m + a == sumV2Range r (m - 2) + v2Int (quadCongPoly m (r : ℤ)) then
        !congMod 64 k m r a
      else true
    else true) (3 * m + 3)

private def checkB1M (m : ℕ) : Bool := allBelow (fun i ↦ checkB1Row m (2 * (i : ℤ) - 3)) (m + 3)

private lemma checkB1M_8 : checkB1M 8 = true := by decide
private lemma checkB1M_9 : checkB1M 9 = true := by decide
private lemma checkB1M_10 : checkB1M 10 = true := by decide
private lemma checkB1M_11 : checkB1M 11 = true := by decide
private lemma checkB1M_12 : checkB1M 12 = true := by decide
private lemma checkB1M_13 : checkB1M 13 = true := by decide
private lemma checkB1M_14 : checkB1M 14 = true := by decide
private lemma checkB1M_15 : checkB1M 15 = true := by decide

private lemma checkB1M_all {m : ℕ} (hm8 : 8 ≤ m) (hm15 : m ≤ 15) : checkB1M m = true := by
  interval_cases m
  · exact checkB1M_8
  · exact checkB1M_9
  · exact checkB1M_10
  · exact checkB1M_11
  · exact checkB1M_12
  · exact checkB1M_13
  · exact checkB1M_14
  · exact checkB1M_15

private def checkB2M (m : ℕ) : Bool :=
  allBelow (fun j ↦
    let u := j + 1
    let lhs := m + v2Fact (u - 1) + v2Fact (m - 2 - u) + v2Int (quadCongPoly m (-(u : ℤ)))
    let mf := v2Fact m
    if mf < lhs then
      let a := lhs - mf; let d := a - 1; let delta : ℤ := (d : ℤ) - (u : ℤ)
      let X : ℤ := 3 * (m : ℤ) - (d : ℤ)
      if delta % 2 != 0 && -3 ≤ delta && delta ≤ 2 * (m : ℤ) + 6 &&
          69315 * X - 182000 < 100000 * delta && 100000 * delta < 69315 * X + 9000 then
        let k : ℕ := ((2 : ℤ) ^ m + delta).toNat; !congMod 64 k m (k - d) a
      else true
    else true) (m - 2)

private lemma checkB2_16_25 : allBelow (fun i ↦ checkB2M (16 + i)) 10 = true := by decide
private lemma checkB2_26_35 : allBelow (fun i ↦ checkB2M (26 + i)) 10 = true := by decide
private lemma checkB2_36_45 : allBelow (fun i ↦ checkB2M (36 + i)) 10 = true := by decide
private lemma checkB2_46_55 : allBelow (fun i ↦ checkB2M (46 + i)) 10 = true := by decide

private lemma checkB2M_all {m : ℕ} (hm16 : 16 ≤ m) (hm55 : m ≤ 55) : checkB2M m = true := by
  have s : ∀ a, allBelow (fun i ↦ checkB2M (a + i)) 10 = true → a ≤ m → m < a + 10 →
      checkB2M m = true := fun a h _ _ ↦ by
    simpa [show a + (m - a) = m by omega] using allBelow_true h (by omega : m - a < 10)
  by_cases h1 : m < 26; · exact s 16 checkB2_16_25 hm16 h1
  by_cases h2 : m < 36; · exact s 26 checkB2_26_35 (by omega) h2
  by_cases h3 : m < 46; · exact s 36 checkB2_36_45 (by omega) h3
  exact s 46 checkB2_46_55 (by omega) (by omega)

private def checkB3M (m : ℕ) : Bool :=
  let tLo := 2 * m - 38
  allBelow (fun i ↦
    let t := tLo + i
    let lhs := sumV2Range t (m - 2) + v2Int (quadCongPoly m (t : ℤ))
    let mf := v2Fact m
    if mf < lhs then
      let a := lhs - mf; let d := a - 1; let delta : ℤ := (t : ℤ) + (d : ℤ)
      let X : ℤ := 3 * (m : ℤ) - (d : ℤ)
      if delta % 2 != 0 && delta ≤ 2 * (m : ℤ) + 6 &&
          69315 * X - 182000 < 100000 * delta && 100000 * delta < 69315 * X + 9000 then
        let k : ℕ := ((2 : ℤ) ^ m + delta).toNat; !congMod 64 k m (k - d) a
      else true
    else true) 45

private lemma checkB3_16_20 : allBelow (fun i ↦ checkB3M (16 + i)) 5 = true := by decide
private lemma checkB3_21_25 : allBelow (fun i ↦ checkB3M (21 + i)) 5 = true := by decide
private lemma checkB3_26_30 : allBelow (fun i ↦ checkB3M (26 + i)) 5 = true := by decide
private lemma checkB3_31_35 : allBelow (fun i ↦ checkB3M (31 + i)) 5 = true := by decide
private lemma checkB3_36_40 : allBelow (fun i ↦ checkB3M (36 + i)) 5 = true := by decide
private lemma checkB3_41_45 : allBelow (fun i ↦ checkB3M (41 + i)) 5 = true := by decide
private lemma checkB3_46_50 : allBelow (fun i ↦ checkB3M (46 + i)) 5 = true := by decide
private lemma checkB3_51_55 : allBelow (fun i ↦ checkB3M (51 + i)) 5 = true := by decide

private lemma checkB3M_all {m : ℕ} (hm16 : 16 ≤ m) (hm55 : m ≤ 55) : checkB3M m = true := by
  have s : ∀ a, allBelow (fun i ↦ checkB3M (a + i)) 5 = true → a ≤ m → m < a + 5 →
      checkB3M m = true := fun a h _ _ ↦ by
    simpa [show a + (m - a) = m by omega] using allBelow_true h (by omega : m - a < 5)
  by_cases h1 : m < 21; · exact s 16 checkB3_16_20 hm16 h1
  by_cases h2 : m < 26; · exact s 21 checkB3_21_25 (by omega) h2
  by_cases h3 : m < 31; · exact s 26 checkB3_26_30 (by omega) h3
  by_cases h4 : m < 36; · exact s 31 checkB3_31_35 (by omega) h4
  by_cases h5 : m < 41; · exact s 36 checkB3_36_40 (by omega) h5
  by_cases h6 : m < 46; · exact s 41 checkB3_41_45 (by omega) h6
  by_cases h7 : m < 51; · exact s 46 checkB3_46_50 (by omega) h7
  exact s 51 checkB3_51_55 (by omega) (by omega)

/-! ### Bucket 1, 2, and 3 Elimination Lemmas -/

private lemma bucket2_sum_eq {m u : ℕ} (hm : 8 ≤ m) (hu1 : 1 ≤ u) (hu_le : u ≤ m - 2) :
    ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (2 ^ m - u + j) =
      m + multiplicity 2 (Nat.factorial (u - 1)) +
        multiplicity 2 (Nat.factorial (m - 2 - u)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2m : m < 2 ^ m := Nat.lt_two_pow_self
  have hsplit : Finset.Icc 1 (m - 2) =
      insert u (Finset.Icc 1 (u - 1) ∪ Finset.Icc (u + 1) (m - 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  have hmid : multiplicity 2 (2 ^ m - u + u) = m := by
    rw [Nat.sub_add_cancel (by omega), Nat.multiplicity_prime_pow]
  have hleft : ∑ j ∈ Finset.Icc 1 (u - 1), multiplicity 2 (2 ^ m - u + j) =
      multiplicity 2 (Nat.factorial (u - 1)) := by
    rw [multiplicity_two_factorial]
    refine Finset.sum_bij (fun j _ ↦ u - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun i hi ↦ ⟨u - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
        by simp only [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; rw [show 2 ^ m - u + j = 2 ^ m - (u - j) by omega]
        exact multiplicity_two_pow_sub (by omega) (by omega))
  have hright : ∑ j ∈ Finset.Icc (u + 1) (m - 2), multiplicity 2 (2 ^ m - u + j) =
      multiplicity 2 (Nat.factorial (m - 2 - u)) := by
    rw [multiplicity_two_factorial]
    refine Finset.sum_bij (fun j _ ↦ j - u)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ h1 _ h2 h ↦ by simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun i hi ↦ ⟨u + i, by simp only [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; rw [show 2 ^ m - u + j = 2 ^ m + (j - u) by omega]
        exact multiplicity_two_add_pow_left (by omega) (by omega))
  rw [hmid, hleft, hright, add_assoc]

private lemma bucket1_impossible {k m r a : ℕ} {δ : ℤ}
    (hm8 : 8 ≤ m) (hm15 : m ≤ 15) (ha1 : 1 ≤ a) (hr_eq : r = k - (a - 1))
    (hd_le : a - 1 ≤ 3 * m + 2) (hδ_eq : δ = (k : ℤ) - (2 : ℤ) ^ m) (hodd_δ : δ % 2 ≠ 0)
    (hδ_ge : -3 ≤ δ) (hδ_le : δ ≤ 2 * (m : ℤ) + 2)
    (hlo_Z : 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) - 285000 < 100000 * δ)
    (hhi_Z : 100000 * δ < 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) + 40000)
    (hval : multiplicity 2 (Nat.factorial m) + a =
      (∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j)) +
        padicValInt 2 (quadCongPoly m (r : ℤ)))
    (hcong : congMod 64 k m r a = true) : False := by
  set d := a - 1; set i : ℕ := ((δ + 3) / 2).toNat
  have hk_toNat : ((2 : ℤ) ^ m + δ).toNat = k := by
    rw [show (2 : ℤ) ^ m + δ = (k : ℤ) by omega, Int.toNat_natCast]
  have hrow := allBelow_true (checkB1M_all hm8 hm15) (by dsimp [i]; omega : i < m + 3)
  rw [show 2 * (i : ℤ) - 3 = δ by dsimp [i]; omega] at hrow
  have hcell := allBelow_true hrow (by omega : d < 3 * m + 3)
  dsimp only at hcell; rw [hk_toNat] at hcell
  have hval_check : v2Fact m + a = sumV2Range r (m - 2) + v2Int (quadCongPoly m (r : ℤ)) := by
    rw [v2Fact_eq_multiplicity, sumV2Range_eq, v2Int_eq_padicValInt (quadCongPoly_ne_zero hm8 _)]
    exact hval
  simp only [show decide (69315 * (3 * (m : ℤ) - (d : ℤ)) - 285000 < 100000 * δ) = true by
      simp [hlo_Z],
    show decide (100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 40000) = true by simp [hhi_Z],
    Bool.and_self, ↓reduceIte, ← hr_eq, show d + 1 = a by omega, hval_check,
    beq_self_eq_true, hcong] at hcell
  cases hcell

private lemma bucket2_impossible {k m r a : ℕ} {δ : ℤ}
    (hm16 : 16 ≤ m) (hm55 : m ≤ 55) (ha1 : 1 ≤ a) (hr_eq : r = k - (a - 1))
    (hδ_eq : δ = (k : ℤ) - (2 : ℤ) ^ m) (hodd_δ : δ % 2 ≠ 0) (hδ_ge : -3 ≤ δ)
    (hδ_le : δ ≤ 2 * (m : ℤ) + 6)
    (hlo_Z : 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) - 182000 < 100000 * δ)
    (hhi_Z : 100000 * δ < 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) + 9000)
    (hr_rel : (r : ℤ) = (2 : ℤ) ^ m + δ - ((a - 1 : ℕ) : ℤ))
    (ht_ge : -((m - 2 : ℕ) : ℤ) ≤ δ - ((a - 1 : ℕ) : ℤ)) (ht_neg : δ - ((a - 1 : ℕ) : ℤ) < 0)
    (hval : multiplicity 2 (Nat.factorial m) + a =
      (∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j)) +
        padicValInt 2 (quadCongPoly m (r : ℤ)))
    (hcong : congMod 64 k m r a = true) : False := by
  set d := a - 1; set u : ℕ := ((d : ℤ) - δ).toNat
  have hu_cast : (u : ℤ) = (d : ℤ) - δ := by dsimp [u]; omega
  have hu1 : 1 ≤ u := by omega
  have hu_le : u ≤ m - 2 := by omega
  have h2m_ge : (65536 : ℤ) ≤ (2 : ℤ) ^ m := by
    linarith [pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) hm16]
  have h2m_nat : 65536 ≤ 2 ^ m := by exact_mod_cast h2m_ge
  have hr_nat : r = 2 ^ m - u := by
    have hu_lt : u < 2 ^ m := by omega
    exact_mod_cast (by rw [Nat.cast_sub hu_lt.le, Nat.cast_pow, Nat.cast_ofNat, hu_cast]; omega :
      (r : ℤ) = ((2 ^ m - u : ℕ) : ℤ))
  have hQ_ne : quadCongPoly m (-(u : ℤ)) ≠ 0 := quadCongPoly_ne_zero (by omega) (-(u : ℤ))
  have hQ_abs_lt : |quadCongPoly m (-(u : ℤ))| < (2 : ℤ) ^ m := by
    rw [quadCongPoly_def, abs_lt]
    have hm16Z : (16 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm16
    have hm55Z : (m : ℤ) ≤ 55 := by exact_mod_cast hm55
    have hu1Z : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu1
    have hu_leZ : (u : ℤ) ≤ (m : ℤ) - 2 := by
      have : (u : ℤ) ≤ ((m - 2 : ℕ) : ℤ) := by exact_mod_cast hu_le
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at this; exact this
    constructor <;> nlinarith only [hm16Z, hm55Z, hu1Z, hu_leZ, h2m_ge]
  have hvQ_eq : padicValInt 2 (quadCongPoly m (r : ℤ)) =
      padicValInt 2 (quadCongPoly m (-(u : ℤ))) := by
    rw [show (r : ℤ) = (2 : ℤ) ^ m + (-(u : ℤ)) by linarith]
    exact padicValInt_two_of_modEq_two_pow hQ_ne hQ_abs_lt (quadCongPoly_modEq_shift m (-(u : ℤ)))
  rw [hr_nat, bucket2_sum_eq (by omega) hu1 hu_le, ← hr_nat, hvQ_eq] at hval
  have hcell := allBelow_true (checkB2M_all hm16 hm55) (by omega : u - 1 < m - 2)
  dsimp only at hcell; rw [show u - 1 + 1 = u by omega] at hcell
  have hlhs_eq : m + v2Fact (u - 1) + v2Fact (m - 2 - u) +
      v2Int (quadCongPoly m (-(u : ℤ))) = v2Fact m + a := by
    rw [v2Fact_eq_multiplicity, v2Fact_eq_multiplicity, v2Fact_eq_multiplicity,
      v2Int_eq_padicValInt hQ_ne]; omega
  rw [hlhs_eq] at hcell
  have hk_toNat : ((2 : ℤ) ^ m + δ).toNat = k := by
    rw [show (2 : ℤ) ^ m + δ = (k : ℤ) by omega, Int.toNat_natCast]
  simp only [show v2Fact m < v2Fact m + a by omega, ↓reduceIte,
    show v2Fact m + a - v2Fact m = a by omega, show a - 1 = d by rfl,
    show (d : ℤ) - (u : ℤ) = δ by omega, show (δ % 2 != 0) = true by simp [hodd_δ],
    show decide (-3 ≤ δ) = true by simp [hδ_ge],
    show decide (δ ≤ 2 * (m : ℤ) + 6) = true by simp [hδ_le],
    show decide (69315 * (3 * (m : ℤ) - (d : ℤ)) - 182000 < 100000 * δ) = true by simp [hlo_Z],
    show decide (100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 9000) = true by simp [hhi_Z],
    Bool.and_self, hk_toNat, ← hr_eq, hcong] at hcell
  cases hcell

private lemma bucket3_impossible {k m r a : ℕ} {δ : ℤ}
    (hm16 : 16 ≤ m) (hm55 : m ≤ 55) (ha1 : 1 ≤ a) (hr_eq : r = k - (a - 1))
    (hδ_eq : δ = (k : ℤ) - (2 : ℤ) ^ m) (hodd_δ : δ % 2 ≠ 0) (hδ_le : δ ≤ 2 * (m : ℤ) + 6)
    (hlo_Z : 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) - 182000 < 100000 * δ)
    (hhi_Z : 100000 * δ < 69315 * (3 * (m : ℤ) - ((a - 1 : ℕ) : ℤ)) + 9000)
    (hr_rel : (r : ℤ) = (2 : ℤ) ^ m + δ - ((a - 1 : ℕ) : ℤ)) (ht_nn : 0 ≤ δ - ((a - 1 : ℕ) : ℤ))
    (hval : multiplicity 2 (Nat.factorial m) + a =
      (∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j)) +
        padicValInt 2 (quadCongPoly m (r : ℤ)))
    (hcong : congMod 64 k m r a = true) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := a - 1; set t : ℕ := (δ - (d : ℤ)).toNat
  have ht_cast : (t : ℤ) = δ - (d : ℤ) := by dsimp [t]; omega
  have ht_le : t ≤ 2 * m + 6 := by omega
  have h2m_ge : (65536 : ℤ) ≤ (2 : ℤ) ^ m := by
    linarith [pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) hm16]
  have h2m_nat : 65536 ≤ 2 ^ m := by exact_mod_cast h2m_ge
  have hr_nat : r = 2 ^ m + t := by
    exact_mod_cast (by push_cast; linarith : (r : ℤ) = ((2 ^ m + t : ℕ) : ℤ))
  have hsum_eq : ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j) =
      ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (t + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_Icc.mp hj; rw [hr_nat, add_assoc]
    exact multiplicity_two_add_pow_left (by omega) (by omega)
  have hm16Z : (16 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm16
  have hm55Z : (m : ℤ) ≤ 55 := by exact_mod_cast hm55
  have ht0Z : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
  have ht_leZ : (t : ℤ) ≤ 2 * (m : ℤ) + 6 := by exact_mod_cast ht_le
  have hQ_pos : 0 < quadCongPoly m (t : ℤ) := by
    rw [quadCongPoly_def]; nlinarith only [hm16Z, ht0Z]
  have hQ_ub : quadCongPoly m (t : ℤ) ≤ 40 * (m : ℤ) ^ 2 + 118 * (m : ℤ) + 90 := by
    rw [quadCongPoly_def]; nlinarith only [hm16Z, ht0Z, ht_leZ]
  have hQ_lt_2m : quadCongPoly m (t : ℤ) < (2 : ℤ) ^ m := by
    by_cases hm16_eq : m = 16
    · rw [hm16_eq] at hQ_ub ⊢; norm_num at hQ_ub ⊢; linarith
    · have h2m17 : (131072 : ℤ) ≤ (2 : ℤ) ^ m := by
        linarith [pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 17 ≤ m)]
      nlinarith only [hQ_ub, hm16Z, hm55Z, h2m17]
  have hvQ_eq : padicValInt 2 (quadCongPoly m (r : ℤ)) =
      padicValInt 2 (quadCongPoly m (t : ℤ)) := by
    rw [show (r : ℤ) = (2 : ℤ) ^ m + (t : ℤ) by linarith]
    exact padicValInt_two_of_modEq_two_pow hQ_pos.ne'
      (by rw [abs_of_pos hQ_pos]; exact hQ_lt_2m) (quadCongPoly_modEq_shift m (t : ℤ))
  have hvQ_le16 : padicValInt 2 (quadCongPoly m (t : ℤ)) ≤ 16 := by
    have hle : (2 : ℤ) ^ padicValInt 2 (quadCongPoly m (t : ℤ)) ≤ quadCongPoly m (t : ℤ) :=
      Int.le_of_dvd hQ_pos (padicValInt_dvd (p := 2) (quadCongPoly m (t : ℤ)))
    have h17 : quadCongPoly m (t : ℤ) < (2 : ℤ) ^ 17 := by nlinarith only [hQ_ub, hm16Z, hm55Z]
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (by exact_mod_cast hle.trans_lt h17 : 2 ^ _ < 2 ^ 17)
    omega
  have hv_t_prod :
      multiplicity 2 (Nat.factorial (m - 2)) + multiplicity 2 ((m - 2 + t).choose (m - 2)) =
        ∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (t + j) := by
    have h1 := Nat.multiplicity_mul (p := 2) (Nat.factorial_ne_zero (m - 2))
      (Nat.choose_pos (by omega : m - 2 ≤ m - 2 + t)).ne'
    rw [factorial_mul_choose_eq_prod_add t (m - 2),
      multiplicity_two_prod (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)] at h1
    exact h1.symm
  have hv_ch_le7 : multiplicity 2 ((m - 2 + t).choose (m - 2)) ≤ 7 := by
    have h1 : 2 ^ ((m - 2 + t).choose (m - 2)).factorization 2 ≤ m - 2 + t :=
      Nat.pow_factorization_choose_le (by omega)
    rw [Nat.factorization_def _ Nat.prime_two] at h1
    have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (by omega : 2 ^ multiplicity 2 ((m - 2 + t).choose (m - 2)) < 2 ^ 8)
    omega
  have hmf_ge := multiplicity_two_factorial_step (m := m) (by omega)
  rw [hsum_eq, hvQ_eq] at hval
  have hcell := allBelow_true (checkB3M_all hm16 hm55) (by omega : t - (2 * m - 38) < 45)
  dsimp only at hcell; rw [show 2 * m - 38 + (t - (2 * m - 38)) = t by omega] at hcell
  have hlhs_eq : sumV2Range t (m - 2) + v2Int (quadCongPoly m (t : ℤ)) = v2Fact m + a := by
    rw [sumV2Range_eq, v2Int_eq_padicValInt hQ_pos.ne', v2Fact_eq_multiplicity]; omega
  rw [hlhs_eq] at hcell
  have hk_toNat : ((2 : ℤ) ^ m + δ).toNat = k := by
    rw [show (2 : ℤ) ^ m + δ = (k : ℤ) by omega, Int.toNat_natCast]
  simp only [show v2Fact m < v2Fact m + a by omega, ↓reduceIte,
    show v2Fact m + a - v2Fact m = a by omega, show a - 1 = d by rfl,
    show (t : ℤ) + (d : ℤ) = δ by omega, show (δ % 2 != 0) = true by simp [hodd_δ],
    show decide (δ ≤ 2 * (m : ℤ) + 6) = true by simp [hδ_le],
    show decide (69315 * (3 * (m : ℤ) - (d : ℤ)) - 182000 < 100000 * δ) = true by simp [hlo_Z],
    show decide (100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 9000) = true by simp [hhi_Z],
    Bool.and_self, hk_toNat, ← hr_eq, hcong] at hcell
  cases hcell

/-! ### Main Elimination Theorem for $3 \le r \le k$ (`main.tex:722-737`) -/

/-- There is no solution `(k, n)` to $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with
`200 < k < 7 * 10^16`, the explicit upper/lower bounds on `n` and `Γ₁`, and `3 ≤ n % (k + 1) ≤ k`.
-/
theorem no_solution_of_three_le_r_of_bounds {k n : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hlog_gamma : |(k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
        Real.log (3 * ((k : ℝ) - 1) ^ 2)| < 146 / (2 : ℝ) ^ ((k : ℝ) / 2))
    (hr3 : 3 ≤ n % (k + 1)) : False := by
  set m := n / (k + 1); set r := n % (k + 1)
  set a := padicValInt 2 (Int.kGenLucasCongFactor m r); set d := a - 1
  set δ : ℤ := (k : ℤ) - (2 : ℤ) ^ m
  obtain ⟨hodd_k, ha1, ha233, hr_eq, _⟩ := lemma_r_ge_three_of_bounds hsol hk hk_lt hn_hi hr3
  change 1 ≤ a at ha1; change a - 1 ≤ 233 at ha233; change r = k - (a - 1) at hr_eq
  obtain ⟨_, hm8, hm55⟩ := abs_k_sub_two_pow_lt_300 hsol hk hk_lt hn_lo hn_hi hlog_gamma hr3
  change 8 ≤ m at hm8; change m ≤ 55 at hm55
  obtain ⟨hd_le, hδ_ge, hδ_le_2m6, hb1_ineq, hb23_ineq⟩ :=
    delta_and_d_bounds hsol hk hk_lt hn_lo hn_hi hlog_gamma hr3
  change a - 1 ≤ 3 * m + 2 at hd_le; change -3 ≤ δ at hδ_ge
  change δ ≤ 2 * (m : ℤ) + 6 at hδ_le_2m6
  have hk_lt64 : k + 1 < 2 ^ 64 := lt_of_le_of_lt (by omega : k + 1 ≤ 7 * 10 ^ 16) (by norm_num)
  have hcong64 : congMod 64 k m r a = true :=
    congMod_eq_true_of_modEq (by omega) hk_lt64 (by omega)
      (main_congruence_mod_two_pow hsol hk hk_lt hn_hi hr3 (by omega) (by omega))
  have hodd_δ : δ % 2 ≠ 0 := by
    have h2m_ev : (2 : ℤ) ∣ (2 : ℤ) ^ m := by simpa using pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ m)
    obtain ⟨t, ht⟩ := hodd_k; obtain ⟨s, hs⟩ := h2m_ev; dsimp [δ]; omega
  have hval := padicValInt_kGenLucasCongFactor_sum_eq (m := m) (r := r) (by omega) (by omega)
  by_cases hm15 : m ≤ 15
  · obtain ⟨hδ_le, hlo_Z, hhi_Z⟩ := hb1_ineq hm15
    exact bucket1_impossible hm8 hm15 ha1 hr_eq hd_le rfl hodd_δ hδ_ge hδ_le hlo_Z hhi_Z
      hval hcong64
  · have hm16 : 16 ≤ m := by omega
    obtain ⟨hlo_Z, hhi_Z⟩ := hb23_ineq hm16
    have hr_rel : (r : ℤ) = (2 : ℤ) ^ m + δ - ((a - 1 : ℕ) : ℤ) := by
      have : (r : ℤ) + ((a - 1 : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast (by omega : r + d = k)
      dsimp [δ]; linarith
    by_cases ht_lt : δ - ((a - 1 : ℕ) : ℤ) < -((m - 2 : ℕ) : ℤ)
    · exact bucket4_impossible hm16 hm55 hr3 ha1 rfl hd_le hlo_Z hr_rel ht_lt
    · push Not at ht_lt
      by_cases ht_neg : δ - ((a - 1 : ℕ) : ℤ) < 0
      · exact bucket2_impossible hm16 hm55 ha1 hr_eq rfl hodd_δ hδ_ge hδ_le_2m6 hlo_Z hhi_Z
          hr_rel ht_lt ht_neg hval hcong64
      · push Not at ht_neg
        exact bucket3_impossible hm16 hm55 ha1 hr_eq rfl hodd_δ hδ_le_2m6 hlo_Z hhi_Z
          hr_rel ht_neg hval hcong64

end Papers.arxiv_2504_02514
