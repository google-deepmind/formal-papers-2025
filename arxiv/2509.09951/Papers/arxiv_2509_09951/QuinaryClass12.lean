module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengen Fang, Lanqiang Li, Fuyin Tian, Li
   Liu, "Several new classes of optimal p-ary cyclic codes", arXiv:2509.09951 (v1),
   https://arxiv.org/abs/2509.09951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09951.Defs

import Papers.arxiv_2509_09951.Preliminaries
import Papers.arxiv_2509_09951.BaseCode
import Papers.arxiv_2509_09951.PolyCert
import Papers.arxiv_2509_09951.QuinaryBase
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# First and Second Classes of Optimal Quinary Cyclic Codes (Sections 4.1–4.2)

Formalizes Sections 4.1 and 4.2 of `arXiv:2509.09951v1` (*Several new classes of optimal $p$-ary
cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu):

1. `coprime_seven_five_pow_sub_one_of_odd` and `theorem_4_3_optimal_code`: Theorem 4.3 (first
   optimal quinary cyclic code family, $7t \equiv -2 \cdot 5^r \pmod{5^m - 1}$ for odd $m$).
2. `lemma_4_4_coset_t` and `theorem_4_5_optimal_code`: Lemma 4.4 and Theorem 4.5 (second optimal
   quinary cyclic code family, $t = 5^{m-1} - 3$ for odd $m \ge 1$ with $9 \nmid m$).

## Main declarations

* `Papers.«arxiv-2509.09951».coprime_seven_five_pow_sub_one_of_odd`
* `Papers.«arxiv-2509.09951».theorem_4_3_optimal_code`
* `Papers.«arxiv-2509.09951».lemma_4_4_coset_t`
* `Papers.«arxiv-2509.09951».theorem_4_5_optimal_code`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 4.1
  (Theorem 4.3) and Section 4.2 (Lemma 4.4 and Theorem 4.5).

## Formalization notes

* In Theorem 4.3 (part (ii)), the source omits the opening parenthesis before the first degree-$10$
  factor $b^{10} + 4b^9 + \cdots$ in the factorization over $\mathbb{F}_5$.
* In Theorem 4.5 (part (iii)), the right-hand side factorization of
  $x(x - 3)^{15} + x^{15}(x - 3) + 3x^{15}(x - 3)^{15}$ over $\mathbb{F}_5$ omits the leading
  scalar factor $3$ (`-2` in $\mathbb{F}_5$).
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### First Class of Optimal Quinary Cyclic Codes (Theorem 4.3) -/

section IrredCert5

private def zpInv5 (x : ZMod 5) : ZMod 5 :=
  if x = 1 then 1 else if x = 2 then 3 else if x = 3 then 2 else if x = 4 then 4 else 0

private def zpSubFast : List (ZMod 5) → List (ZMod 5) → List (ZMod 5)
  | [], bs => bs.map Neg.neg
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: zpSubFast as bs

private def zpShiftMul5 (shift : ℕ) (c : ZMod 5) (m : List (ZMod 5)) : List (ZMod 5) :=
  List.replicate shift 0 ++ m.map (c * ·)

private def zpFrobExpand5 : List (ZMod 5) → List (ZMod 5)
  | [] => []
  | [c] => [c]
  | c :: cs => c :: 0 :: 0 :: 0 :: 0 :: zpFrobExpand5 cs

private def zpDivMod5Aux :
    ℕ → List (ZMod 5) → List (ZMod 5) → List (ZMod 5) × List (ZMod 5)
  | 0, r, _ => ([], zpTrim r)
  | fuel + 1, r, m =>
    let r' := zpTrim r
    let m' := zpTrim m
    if m'.isEmpty || r'.length < m'.length then
      ([], r')
    else
      let shift := r'.length - m'.length
      let lc := r'.getLastD 0 * zpInv5 (m'.getLastD 1)
      let rNext := zpSubFast r' (zpShiftMul5 shift lc m')
      let (qRest, rem) := zpDivMod5Aux fuel rNext m'
      (zpAdd (zpShiftMul5 shift lc [1]) qRest, rem)

private def zpDivMod5 (a m : List (ZMod 5)) : List (ZMod 5) × List (ZMod 5) :=
  zpDivMod5Aux (a.length + 1) a m

private def zpFrobPowMod5 (m : List (ZMod 5)) : ℕ → List (ZMod 5)
  | 0 => (zpDivMod5 [0, 1] m).2
  | k + 1 => (zpDivMod5 (zpFrobExpand5 (zpFrobPowMod5 m k)) m).2

private def zpExtGcd5Aux :
    ℕ → List (ZMod 5) → List (ZMod 5) → List (ZMod 5) × List (ZMod 5) × List (ZMod 5)
  | 0, a, _ => (zpTrim a, [1], [])
  | fuel + 1, a, b =>
    let b' := zpTrim b
    if b'.isEmpty then
      (zpTrim a, [1], [])
    else
      let (q, r) := zpDivMod5 a b'
      let (g, u, v) := zpExtGcd5Aux fuel b' r
      (g, v, zpSubFast u (zpMul q v))

private def zpIsUnit5 : List (ZMod 5) → Bool
  | [c] => c != 0
  | _ => false

private lemma polyOfList_map_neg5 (b : List (ZMod 5)) :
    polyOfList (b.map Neg.neg) = -polyOfList b := by
  induction b with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, polyOfList_cons, ih, map_neg, mul_neg]; ring

private lemma polyOfList_zpSubFast (a b : List (ZMod 5)) :
    polyOfList (zpSubFast a b) = polyOfList a - polyOfList b := by
  induction a generalizing b with
  | nil => simp [zpSubFast, polyOfList_map_neg5]
  | cons a as ih =>
    cases b with
    | nil => simp [zpSubFast]
    | cons b bs => simp only [zpSubFast, polyOfList_cons, ih, map_sub, mul_sub]; ring

private lemma polyOfList_replicate_zero_append (n : ℕ) (l : List (ZMod 5)) :
    polyOfList (List.replicate n 0 ++ l) = X ^ n * polyOfList l := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, polyOfList_cons, ih, map_zero, zero_add,
      pow_succ']
    ring

private lemma polyOfList_map_mul5 (c : ZMod 5) (b : List (ZMod 5)) :
    polyOfList (b.map (c * ·)) = C c * polyOfList b := by
  induction b with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, polyOfList_cons, ih, map_mul, mul_add]; ring

private lemma polyOfList_zpShiftMul5 (shift : ℕ) (c : ZMod 5) (m : List (ZMod 5)) :
    polyOfList (zpShiftMul5 shift c m) = X ^ shift * (C c * polyOfList m) := by
  rw [zpShiftMul5, polyOfList_replicate_zero_append, polyOfList_map_mul5]

private lemma zmod5_pow_five (c : ZMod 5) : c ^ 5 = c := by
  fin_cases c <;> rfl

private lemma polyOfList_zpFrobExpand5 :
    ∀ r : List (ZMod 5), polyOfList (zpFrobExpand5 r) = (polyOfList r) ^ 5
  | [] => by simp [zpFrobExpand5]
  | [c] => by
    simp only [zpFrobExpand5, polyOfList_cons, polyOfList_nil, mul_zero, add_zero, ← map_pow,
      zmod5_pow_five]
  | c :: d :: ds => by
    have ih := polyOfList_zpFrobExpand5 (d :: ds)
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hlhs : polyOfList (zpFrobExpand5 (c :: d :: ds)) =
        C c + X ^ 5 * polyOfList (zpFrobExpand5 (d :: ds)) := by
      change polyOfList (c :: 0 :: 0 :: 0 :: 0 :: zpFrobExpand5 (d :: ds)) = _
      simp only [polyOfList_cons, map_zero, zero_add]
      ring
    calc polyOfList (zpFrobExpand5 (c :: d :: ds))
        = C c + X ^ 5 * (polyOfList (d :: ds)) ^ 5 := by rw [hlhs, ih]
      _ = (C c) ^ 5 + (X * polyOfList (d :: ds)) ^ 5 := by
          rw [← map_pow, zmod5_pow_five, mul_pow]
      _ = (polyOfList (c :: d :: ds)) ^ 5 := by
          conv_rhs => rw [polyOfList_cons, add_pow_char]

private lemma polyOfList_zpDivMod5Aux (fuel : ℕ) (r m : List (ZMod 5)) :
    polyOfList r = polyOfList m * polyOfList (zpDivMod5Aux fuel r m).1 +
      polyOfList (zpDivMod5Aux fuel r m).2 := by
  induction fuel generalizing r m with
  | zero => simp [zpDivMod5Aux, polyOfList_trim]
  | succ f ih =>
    simp only [zpDivMod5Aux]
    split
    · simp [polyOfList_trim]
    · set r' := zpTrim r
      set m' := zpTrim m
      set shift := r'.length - m'.length
      set lc := r'.getLastD 0 * zpInv5 (m'.getLastD 1)
      have hrec := ih (zpSubFast r' (zpShiftMul5 shift lc m')) m'
      simp only [polyOfList_zpSubFast, polyOfList_zpShiftMul5] at hrec
      simp only [polyOfList_add, polyOfList_zpShiftMul5, mul_add]
      have h1 : polyOfList (p := 5) [1] = 1 := by simp [polyOfList_cons, polyOfList_nil]
      rw [h1, mul_one]
      have hr : polyOfList r = polyOfList r' := (polyOfList_trim r).symm
      have hm : polyOfList m = polyOfList m' := (polyOfList_trim m).symm
      rw [hr, hm]
      linear_combination hrec

private lemma polyOfList_zpDivMod5 (a m : List (ZMod 5)) :
    polyOfList a = polyOfList m * polyOfList (zpDivMod5 a m).1 +
      polyOfList (zpDivMod5 a m).2 :=
  polyOfList_zpDivMod5Aux (a.length + 1) a m

private lemma polyOfList_dvd_sub_zpFrobPowMod5 (m : List (ZMod 5)) (k : ℕ) :
    polyOfList m ∣ X ^ (5 ^ k) - polyOfList (zpFrobPowMod5 m k) := by
  induction k with
  | zero =>
    have hdm := polyOfList_zpDivMod5 [0, 1] m
    have h01 : polyOfList (p := 5) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    rw [h01] at hdm
    exact ⟨polyOfList (zpDivMod5 [0, 1] m).1,
      by simp only [zpFrobPowMod5]; linear_combination hdm⟩
  | succ k ih =>
    have hpow5 : polyOfList m ∣ (X ^ (5 ^ k)) ^ 5 - (polyOfList (zpFrobPowMod5 m k)) ^ 5 :=
      dvd_trans ih (sub_dvd_pow_sub_pow _ _ 5)
    have hdm := polyOfList_zpDivMod5 (zpFrobExpand5 (zpFrobPowMod5 m k)) m
    rw [polyOfList_zpFrobExpand5] at hdm
    rw [pow_succ, pow_mul, zpFrobPowMod5]
    rcases hpow5 with ⟨q1, hq1⟩
    exact ⟨q1 + polyOfList (zpDivMod5 (zpFrobExpand5 (zpFrobPowMod5 m k)) m).1,
      by linear_combination hq1 + hdm⟩

private lemma polyOfList_zpExtGcd5Aux (fuel : ℕ) (a b : List (ZMod 5)) :
    polyOfList (zpExtGcd5Aux fuel a b).1 =
      polyOfList a * polyOfList (zpExtGcd5Aux fuel a b).2.1 +
        polyOfList b * polyOfList (zpExtGcd5Aux fuel a b).2.2 := by
  induction fuel generalizing a b with
  | zero => simp [zpExtGcd5Aux, polyOfList_trim]
  | succ f ih =>
    simp only [zpExtGcd5Aux]
    split
    · simp [polyOfList_trim]
    · set b' := zpTrim b
      have hdm := polyOfList_zpDivMod5 a b'
      have hrec := ih b' (zpDivMod5 a b').2
      simp only [polyOfList_zpSubFast, polyOfList_mul] at hrec ⊢
      have hb : polyOfList b = polyOfList b' := (polyOfList_trim b).symm
      rw [hb]
      linear_combination hrec - polyOfList (zpExtGcd5Aux f b' (zpDivMod5 a b').2).2.2 * hdm

private lemma exists_ne_zero_of_zpIsUnit5 : ∀ {g : List (ZMod 5)}, zpIsUnit5 g = true →
    ∃ c : ZMod 5, c ≠ 0 ∧ g = [c]
  | [c], h => ⟨c, by simpa [zpIsUnit5] using h, rfl⟩
  | [], h => by simp [zpIsUnit5] at h
  | _ :: _ :: _, h => by simp [zpIsUnit5] at h

private lemma irreducible_polyOfList5 {cs : List (ZMod 5)}
    (hlast : cs.getLastD 0 = 1) (hdeg : 1 < cs.length)
    (hdvd_top : zpTrim (zpFrobPowMod5 cs (cs.length - 1)) = [0, 1])
    (hcop : ((List.range (cs.length - 1)).filter
        (fun d ↦ decide (0 < d ∧ d ∣ cs.length - 1))).all (fun d ↦
          zpIsUnit5 (zpExtGcd5Aux 20 cs (zpSubFast (zpFrobPowMod5 cs d) [0, 1])).1) = true) :
    Irreducible (polyOfList cs) := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hdeg_eq : (polyOfList cs).natDegree = cs.length - 1 :=
    (monic_and_natDegree_polyOfList cs hlast).2
  have hdeg_pos : 0 < cs.length - 1 := by omega
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (hdeg_eq.symm ▸ hdeg_pos), Nat.card_zmod, hdeg_eq]
  refine ⟨?_, fun d hd hd_ne ↦ ?_⟩
  · have h1 := polyOfList_dvd_sub_zpFrobPowMod5 cs (cs.length - 1)
    have h2 : polyOfList (zpFrobPowMod5 cs (cs.length - 1)) = X := by
      rw [← polyOfList_trim (zpFrobPowMod5 cs (cs.length - 1)), hdvd_top]
      simp [polyOfList_cons, polyOfList_nil]
    rwa [h2] at h1
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd; omega
    have hd_lt : d < cs.length - 1 := lt_of_le_of_ne (Nat.le_of_dvd hdeg_pos hd) hd_ne
    have hd_mem : d ∈ (List.range (cs.length - 1)).filter
        (fun d ↦ decide (0 < d ∧ d ∣ cs.length - 1)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hd_lt, decide_eq_true ⟨hd_pos, hd⟩⟩
    obtain ⟨c, hc0, hg⟩ := exists_ne_zero_of_zpIsUnit5 (List.all_eq_true.mp hcop d hd_mem)
    have hbez := polyOfList_zpExtGcd5Aux 20 cs (zpSubFast (zpFrobPowMod5 cs d) [0, 1])
    rw [hg, polyOfList_zpSubFast] at hbez
    have hc_poly : polyOfList [c] = C c := by simp [polyOfList_cons, polyOfList_nil]
    have h01 : polyOfList (p := 5) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    rw [hc_poly, h01] at hbez
    rcases polyOfList_dvd_sub_zpFrobPowMod5 cs d with ⟨q, hq⟩
    have hmul_c : C c⁻¹ * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    refine ⟨C c⁻¹ * (polyOfList (zpExtGcd5Aux 20 cs
          (zpSubFast (zpFrobPowMod5 cs d) [0, 1])).2.1 -
        q * polyOfList (zpExtGcd5Aux 20 cs (zpSubFast (zpFrobPowMod5 cs d) [0, 1])).2.2),
      C c⁻¹ * polyOfList (zpExtGcd5Aux 20 cs (zpSubFast (zpFrobPowMod5 cs d) [0, 1])).2.2, ?_⟩
    linear_combination hmul_c - C c⁻¹ * hbez +
      C c⁻¹ * polyOfList (zpExtGcd5Aux 20 cs (zpSubFast (zpFrobPowMod5 cs d) [0, 1])).2.2 * hq

end IrredCert5

/-! ### First Class of Optimal Quinary Cyclic Codes (Theorem 4.3) -/

section FirstClass43

/-- For any odd `m ≥ 1`, `Nat.Coprime 7 (5 ^ m - 1)`. -/
theorem coprime_seven_five_pow_sub_one_of_odd {m : ℕ} (hm : Odd m) :
    Nat.Coprime 7 (5 ^ m - 1) := by
  refine Nat.prime_seven.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hdvd6 : 7 ∣ 5 ^ 6 - 1 := ⟨2232, by norm_num⟩
  have hdvd_gcd : 7 ∣ Nat.gcd (5 ^ m - 1) (5 ^ 6 - 1) := Nat.dvd_gcd hdvd hdvd6
  rw [lemma_2_1_gcd_pow_sub_one 5 m 6] at hdvd_gcd
  have hg_dvd6 : Nat.gcd m 6 ∣ 6 := Nat.gcd_dvd_right m 6
  have hg_odd : Odd (Nat.gcd m 6) := hm.of_dvd_nat (Nat.gcd_dvd_left m 6)
  have hg_cases : Nat.gcd m 6 = 1 ∨ Nat.gcd m 6 = 3 := by
    rcases hg_dvd6 with ⟨q, hq⟩
    rcases hg_odd with ⟨k, hk⟩
    have hq_gt : 0 < q := by nlinarith
    have hq_le : q ≤ 6 := by nlinarith
    rcases (by omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rcases hg_cases with h1 | h3
  · rw [h1] at hdvd_gcd; norm_num at hdvd_gcd
  · rw [h3] at hdvd_gcd; norm_num at hdvd_gcd

private abbrev cs43FirstFac6 : List (ZMod 5) := [4, 2, 1, 3, 1, 1, 1]
private abbrev cs43FirstFac10a : List (ZMod 5) := [1, 1, 0, 4, 1, 3, 1, 2, 1, 1, 1]
private abbrev cs43FirstFac10b : List (ZMod 5) := [3, 2, 3, 1, 4, 0, 2, 4, 2, 1, 1]

private lemma poly43First_elim_factor :
    (-X ^ 2 : (ZMod 5)[X]) ^ 7 - (X ^ 7 - C 3) ^ 2 * (C 1 + C 3 * X ^ 2) ^ 7 =
      C 4 * (C 2 * (X + C 1) ^ 2 *
        polyOfList cs43FirstFac6 * polyOfList cs43FirstFac10a * polyOfList cs43FirstFac10b) := by
  have hlist :
      zpSub (zpPow [0, 0, 4] 7)
        (zpMul (zpPow [2, 0, 0, 0, 0, 0, 0, 1] 2) (zpPow [1, 0, 3] 7)) =
      zpMul [4] (zpMul [2] (zpMul (zpPow [1, 1] 2)
        (zpMul cs43FirstFac6 (zpMul cs43FirstFac10a cs43FirstFac10b)))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_mul, polyOfList_pow] at hpoly
  have h41 : (4 : ZMod 5) = -1 := rfl
  have h23 : (2 : ZMod 5) = -3 := rfl
  have h1 : polyOfList (p := 5) [0, 0, 4] = -X ^ 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, h41, map_neg,
      map_one]; ring
  have h2 : polyOfList (p := 5) [2, 0, 0, 0, 0, 0, 0, 1] = X ^ 7 - C 3 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one, h23,
      map_neg]; ring
  have h3 : polyOfList (p := 5) [1, 0, 3] = C 1 + C 3 * X ^ 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have h4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  have h5 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have h6 : polyOfList (p := 5) [1, 1] = X + C 1 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  rw [h1, h2, h3, h4, h5, h6] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly43FirstFac6_irr : Irreducible (polyOfList cs43FirstFac6) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly43FirstFac10a_irr : Irreducible (polyOfList cs43FirstFac10a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly43FirstFac10b_irr : Irreducible (polyOfList cs43FirstFac10b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private abbrev cs43SecondFac6 : List (ZMod 5) := [4, 3, 1, 2, 1, 4, 1]
private abbrev cs43SecondFac10a : List (ZMod 5) := [1, 4, 0, 1, 1, 2, 1, 3, 1, 4, 1]
private abbrev cs43SecondFac10b : List (ZMod 5) := [3, 3, 3, 4, 4, 0, 2, 1, 2, 4, 1]

private lemma poly43Second_elim_factor :
    (-X ^ 2 : (ZMod 5)[X]) ^ 7 - (X ^ 7 + C 3) ^ 2 * (C 1 + C 3 * X ^ 2) ^ 7 =
      C 4 * (C 2 * (X + C 4) ^ 2 *
        polyOfList cs43SecondFac6 * polyOfList cs43SecondFac10a * polyOfList cs43SecondFac10b) := by
  have hlist :
      zpSub (zpPow [0, 0, 4] 7)
        (zpMul (zpPow [3, 0, 0, 0, 0, 0, 0, 1] 2) (zpPow [1, 0, 3] 7)) =
      zpMul [4] (zpMul [2] (zpMul (zpPow [4, 1] 2)
        (zpMul cs43SecondFac6 (zpMul cs43SecondFac10a cs43SecondFac10b)))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_mul, polyOfList_pow] at hpoly
  have h41 : (4 : ZMod 5) = -1 := rfl
  have h1 : polyOfList (p := 5) [0, 0, 4] = -X ^ 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, h41, map_neg,
      map_one]; ring
  have h2 : polyOfList (p := 5) [3, 0, 0, 0, 0, 0, 0, 1] = X ^ 7 + C 3 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have h3 : polyOfList (p := 5) [1, 0, 3] = C 1 + C 3 * X ^ 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have h4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  have h5 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have h6 : polyOfList (p := 5) [4, 1] = X + C 4 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  rw [h1, h2, h3, h4, h5, h6] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly43SecondFac6_irr : Irreducible (polyOfList cs43SecondFac6) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly43SecondFac10a_irr : Irreducible (polyOfList cs43SecondFac10a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly43SecondFac10b_irr : Irreducible (polyOfList cs43SecondFac10b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- Theorem 4.3 (First class): when `m` is odd and `7 * t ≡ -2 * 5 ^ r [ZMOD (5 ^ m - 1)]`, the
quinary cyclic code `C_5(0, s, t)` (`s = (5 ^ m + 1) / 2`) has parameters
`[5 ^ m - 1, 5 ^ m - 2 * m - 2, 4]` and is distance-optimal. -/
theorem theorem_4_3_optimal_code {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m r t : ℕ} (hm : Odd m) (hcard : Fintype.card E = 5 ^ m)
    {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1))
    (ht_cong : (7 * (t : ℤ)) ≡ -2 * (5 : ℤ) ^ r [ZMOD ((5 ^ m - 1 : ℕ) : ℤ)]) :
    (let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, (t : ZMod (5 ^ m - 1))}
    Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C) := by
  classical
  intro _ s code
  have hm1 : 1 ≤ m := hm.pos
  have hP5 : 5 ≤ 5 ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
  have _ : CharP E 5 := charP_five_of_card_five_pow hcard
  have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have hcard1 : Fintype.card E = (5 ^ m - 1) + 1 := by omega
  have hdvd_z : ((5 ^ m - 1 : ℕ) : ℤ) ∣ 7 * (t : ℤ) + 2 * (5 : ℤ) ^ r := by
    rcases ht_cong.symm.dvd with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have hdvd_nat : (5 ^ m - 1) ∣ 7 * t + 2 * 5 ^ r :=
    Int.ofNat_dvd.mp (by exact_mod_cast hdvd_z)
  have h5m4 : 5 ^ m % 4 = 1 := five_pow_mod_four m
  have h5r4 : 5 ^ r % 4 = 1 := five_pow_mod_four r
  have ht_mod2 : t % 4 = 2 := by
    have h4 : 4 ∣ 7 * t + 2 * 5 ^ r := dvd_trans (by omega) hdvd_nat
    omega
  have ht_even : Even t := ⟨t / 2, by omega⟩
  have ht_not_cs : (t : ZMod (5 ^ m - 1)) ∉
      cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)) :=
    lemma_4_1_not_mem_coset_s hm1 (Or.inl ht_even)
  have hct_card : #(cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1))) = m := by
    have hne0 : NeZero (5 ^ m - 1) := ⟨by omega⟩
    have ht_eq : (t : ZMod (5 ^ m - 1)) = ((t % (5 ^ m - 1) : ℕ) : ZMod (5 ^ m - 1)) := by
      rw [ZMod.natCast_mod]
    rw [ht_eq]
    have hndvd_t : ¬ (5 ^ m - 1) ∣ t := fun h ↦ by
      have : 4 ∣ t := dvd_trans (by omega) h
      omega
    have ht1 : 1 ≤ t % (5 ^ m - 1) := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd_t)
    have ht2 : t % (5 ^ m - 1) ≤ 5 ^ m - 2 := by
      have := Nat.mod_lt t (show 0 < 5 ^ m - 1 by omega)
      omega
    have hgcd_le2 : Nat.gcd (t % (5 ^ m - 1)) (5 ^ m - 1) ≤ 2 := by
      rw [← Nat.gcd_rec]
      have hdvd_g : Nat.gcd (5 ^ m - 1) t ∣ 2 * 5 ^ r := by
        have h1 : Nat.gcd (5 ^ m - 1) t ∣ 7 * t + 2 * 5 ^ r :=
          dvd_trans (Nat.gcd_dvd_left _ _) hdvd_nat
        have h2 : Nat.gcd (5 ^ m - 1) t ∣ 7 * t :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 7
        exact (Nat.dvd_add_right h2).mp h1
      have hcop5r : Nat.Coprime (Nat.gcd (5 ^ m - 1) t) (5 ^ r) :=
        Nat.Coprime.pow_right r (Nat.prime_five.coprime_iff_not_dvd.mpr fun h5 ↦ by
          have : 5 ∣ 5 ^ m - 1 := dvd_trans h5 (Nat.gcd_dvd_left _ _)
          have : 5 ∣ 1 := (Nat.dvd_sub_iff_right (by omega) (dvd_pow_self 5 (by omega))).mp this
          exact Nat.prime_five.not_dvd_one this).symm
      have hdvd2 : Nat.gcd (5 ^ m - 1) t ∣ 2 := hcop5r.dvd_of_dvd_mul_right hdvd_g
      exact Nat.le_of_dvd (by omega) hdvd2
    exact lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five hm1 ht1 ht2 (by omega)
  have hiff := theorem_4_2_quinary_optimal_iff hm1 hcard hβ
    (Or.inr (Or.inl ht_mod2)) ht_not_cs hct_card
  dsimp only at hiff
  dsimp only [code, s]
  rw [hiff]
  have hcop7 : Nat.Coprime 7 (5 ^ m - 1) := coprime_seven_five_pow_sub_one_of_odd hm
  have hexists_seventh : ∀ u : E, u ≠ 0 → ∃ a : E, a ≠ 0 ∧ a ^ 7 = u := by
    intro u hu
    have hne0 : NeZero (5 ^ m - 1) := ⟨by omega⟩
    let k := (((7 : ℕ) : ZMod (5 ^ m - 1))⁻¹).val
    have hk_mod : 7 * k ≡ 1 [MOD 5 ^ m - 1] := by
      have hz : ((7 * k : ℕ) : ZMod (5 ^ m - 1)) = ((1 : ℕ) : ZMod (5 ^ m - 1)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 7 _).mpr hcop7), Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have hu_pow : u ^ (5 ^ m - 1) = 1 := by
      have h1 := FiniteField.pow_card_sub_one_eq_one u hu
      rwa [hcard1, Nat.add_sub_cancel] at h1
    refine ⟨u ^ k, pow_ne_zero k hu, ?_⟩
    rw [← pow_mul, mul_comm k 7]
    have h1_mod : 1 % (5 ^ m - 1) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.ModEq, h1_mod] at hk_mod
    have hq_nat : 7 * k = (5 ^ m - 1) * ((7 * k) / (5 ^ m - 1)) + 1 := by
      conv_lhs => rw [← Nat.div_add_mod (7 * k) (5 ^ m - 1), hk_mod]
    rw [hq_nat, pow_add, pow_mul, hu_pow, one_pow, one_mul, pow_one]
  have hpow_t_seventh : ∀ a : E, a ≠ 0 → (a ^ 7) ^ t = (a⁻¹ ^ 2) ^ (5 ^ r) := by
    intro a ha
    have ha_pow : a ^ (5 ^ m - 1) = 1 := by
      have h1 := FiniteField.pow_card_sub_one_eq_one a ha
      rwa [hcard1, Nat.add_sub_cancel] at h1
    rcases hdvd_nat with ⟨q, hq⟩
    have hmul1 : (a ^ 7) ^ t * (a ^ 2) ^ (5 ^ r) = 1 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, hq, pow_mul, ha_pow, one_pow]
    have hmul2 : (a⁻¹ ^ 2) ^ (5 ^ r) * (a ^ 2) ^ (5 ^ r) = 1 := by
      rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_pow]
    exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 ha)) (hmul1.trans hmul2.symm)
  have hquad_rel : ∀ a b : E, a ≠ 0 → b ≠ 0 → (a ^ 7) ^ t + (b ^ 7) ^ t + 3 = 0 →
      a ^ 2 + b ^ 2 + 3 * a ^ 2 * b ^ 2 = 0 := by
    intro a b ha hb heq
    rw [hpow_t_seventh a ha, hpow_t_seventh b hb] at heq
    have h3_pow : (3 : E) = (3 : E) ^ (5 ^ r) := by
      have h3_frob : (3 : E) ^ (5 ^ r) = 3 := by
        simpa only [aeval_C, map_ofNat] using aeval_pow_five_pow hcard r (C 3) (1 : E)
      exact h3_frob.symm
    rw [h3_pow] at heq
    have hfrob : (a⁻¹ ^ 2 + b⁻¹ ^ 2 + 3) ^ (5 ^ r) = 0 := by
      rw [add_pow_char_pow, add_pow_char_pow]
      exact heq
    have hinv_sum : a⁻¹ ^ 2 + b⁻¹ ^ 2 + 3 = 0 := eq_zero_of_pow_eq_zero hfrob
    have hmul := congrArg (· * (a ^ 2 * b ^ 2)) hinv_sum
    simp only [zero_mul] at hmul
    have ha_inv : a⁻¹ ^ 2 * (a ^ 2 * b ^ 2) = b ^ 2 := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
    have hb_inv : b⁻¹ ^ 2 * (a ^ 2 * b ^ 2) = a ^ 2 := by
      calc b⁻¹ ^ 2 * (a ^ 2 * b ^ 2) = (b⁻¹ * b) ^ 2 * a ^ 2 := by ring
        _ = a ^ 2 := by rw [inv_mul_cancel₀ hb, one_pow, one_mul]
    linear_combination hmul - ha_inv - hb_inv
  have hfin_odd : Odd (Module.finrank (ZMod 5) E) := by
    have _ : Module.Finite (ZMod 5) E := Module.Finite.of_finite
    have hcard_f : Fintype.card E = 5 ^ Module.finrank (ZMod 5) E := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 5) (V := E),
        Nat.card_zmod]
    rw [hcard] at hcard_f
    have hmeq : m = Module.finrank (ZMod 5) E := Nat.pow_right_injective (by omega) hcard_f
    rwa [← hmeq]
  have hndvd6 : ¬ 6 ∣ Module.finrank (ZMod 5) E := fun ⟨k, hk⟩ ↦ by
    rcases hfin_odd with ⟨u, hu⟩; omega
  have hndvd10 : ¬ 10 ∣ Module.finrank (ZMod 5) E := fun ⟨k, hk⟩ ↦ by
    rcases hfin_odd with ⟨u, hu⟩; omega
  have h4_ne0 : (4 : E) ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by linear_combination h5_zero - h0)
  have h2_ne0 : (2 : E) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff E 5 2).mp (by simpa using h0)
    omega
  have helim_plus : ∀ x : E, x ≠ 0 → x + 3 ≠ 0 → x ^ t + (x + 3) ^ t + 3 = 0 → x = 1 := by
    intro x hx0 hx3_ne0 heq
    obtain ⟨a, ha, hay⟩ := hexists_seventh x hx0
    obtain ⟨b, hb, hby⟩ := hexists_seventh (x + 3) hx3_ne0
    rw [← hby, ← hay] at heq
    have hq_ab : a ^ 2 + b ^ 2 + 3 * a ^ 2 * b ^ 2 = 0 := hquad_rel a b ha hb heq
    have h1_3b2 : 1 + 3 * b ^ 2 ≠ 0 := by
      intro h0
      have hb0 : b ^ 2 = 0 := by linear_combination hq_ab - a ^ 2 * h0
      exact hb (eq_zero_of_pow_eq_zero hb0)
    have ha2_eq : a ^ 2 = -b ^ 2 / (1 + 3 * b ^ 2) := by
      rw [eq_div_iff h1_3b2]
      linear_combination hq_ab
    have ha7_eq : a ^ 7 = b ^ 7 - 3 := by linear_combination hay - hby
    have hu7 : (-b ^ 2 / (1 + 3 * b ^ 2)) ^ 7 = (b ^ 7 - 3) ^ 2 := by
      rw [← ha2_eq, ← pow_mul, show 2 * 7 = 7 * 2 by ring, pow_mul, ha7_eq]
    rw [div_pow, div_eq_iff (pow_ne_zero 7 h1_3b2)] at hu7
    have hpoly_zero : aeval b
        (C 4 * (C 2 * (X + C 1) ^ 2 * polyOfList cs43FirstFac6 *
          polyOfList cs43FirstFac10a * polyOfList cs43FirstFac10b)) = 0 := by
      rw [← poly43First_elim_factor]
      simp only [map_sub, map_pow, map_neg, map_add, map_mul, aeval_X, map_one, map_ofNat]
      linear_combination hu7
    simp only [map_mul, map_pow, map_add, aeval_X, map_one, map_ofNat] at hpoly_zero
    have hf6 := aeval_ne_zero_of_not_natDegree_dvd poly43FirstFac6_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd6) b
    have hf10a := aeval_ne_zero_of_not_natDegree_dvd poly43FirstFac10a_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd10) b
    have hf10b := aeval_ne_zero_of_not_natDegree_dvd poly43FirstFac10b_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd10) b
    rcases mul_eq_zero.mp hpoly_zero with h40 | hrest
    · exact absurd h40 h4_ne0
    · rcases mul_eq_zero.mp hrest with h1 | h10b
      · rcases mul_eq_zero.mp h1 with h2 | h10a
        · rcases mul_eq_zero.mp h2 with h3 | hf6_0
          · rcases mul_eq_zero.mp h3 with h20 | hb1_sq
            · exact absurd h20 h2_ne0
            · have hb1 : b + 1 = 0 := eq_zero_of_pow_eq_zero hb1_sq
              have hb_val : b = -1 := by linear_combination hb1
              have hb7 : b ^ 7 = -1 := by rw [hb_val]; ring
              linear_combination -hby + hb7 - h5_zero
          · exact absurd hf6_0 hf6
        · exact absurd h10a hf10a
      · exact absurd h10b hf10b
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 _ hqx3 heq
    simp only [ht_even.neg_pow, one_pow, one_mul] at heq
    exact helim_plus x hx0 (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)) heq
  · intro x hx0 _ hqx3 heq
    have hx1 := helim_plus x hx0 (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)) heq
    rw [hx1] at hqx3
    have h4_neg1 : (1 + 3 : E) = -1 := by linear_combination h5_zero
    rw [h4_neg1, quadraticChar_neg_one_of_card_five_pow hcard] at hqx3
    omega
  · intro x hx0 _ hxm3 heq
    simp only [ht_even.neg_pow, one_pow, one_mul] at heq
    have hxm3_ne0 : x - 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hxm3]; decide)
    obtain ⟨a, ha, hay⟩ := hexists_seventh x hx0
    obtain ⟨b, hb, hby⟩ := hexists_seventh (x - 3) hxm3_ne0
    rw [← hby, ← hay] at heq
    have hq_ab : a ^ 2 + b ^ 2 + 3 * a ^ 2 * b ^ 2 = 0 := hquad_rel a b ha hb heq
    have h1_3b2 : 1 + 3 * b ^ 2 ≠ 0 := by
      intro h0
      have hb0 : b ^ 2 = 0 := by linear_combination hq_ab - a ^ 2 * h0
      exact hb (eq_zero_of_pow_eq_zero hb0)
    have ha2_eq : a ^ 2 = -b ^ 2 / (1 + 3 * b ^ 2) := by
      rw [eq_div_iff h1_3b2]
      linear_combination hq_ab
    have ha7_eq : a ^ 7 = b ^ 7 + 3 := by linear_combination hay - hby
    have hu7 : (-b ^ 2 / (1 + 3 * b ^ 2)) ^ 7 = (b ^ 7 + 3) ^ 2 := by
      rw [← ha2_eq, ← pow_mul, show 2 * 7 = 7 * 2 by ring, pow_mul, ha7_eq]
    rw [div_pow, div_eq_iff (pow_ne_zero 7 h1_3b2)] at hu7
    have hpoly_zero : aeval b
        (C 4 * (C 2 * (X + C 4) ^ 2 * polyOfList cs43SecondFac6 *
          polyOfList cs43SecondFac10a * polyOfList cs43SecondFac10b)) = 0 := by
      rw [← poly43Second_elim_factor]
      simp only [map_sub, map_pow, map_neg, map_add, map_mul, aeval_X, map_one, map_ofNat]
      linear_combination hu7
    simp only [map_mul, map_pow, map_add, aeval_X, map_ofNat] at hpoly_zero
    have hf6 := aeval_ne_zero_of_not_natDegree_dvd poly43SecondFac6_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd6) b
    have hf10a := aeval_ne_zero_of_not_natDegree_dvd poly43SecondFac10a_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd10) b
    have hf10b := aeval_ne_zero_of_not_natDegree_dvd poly43SecondFac10b_irr
      (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd10) b
    rcases mul_eq_zero.mp hpoly_zero with h40 | hrest
    · exact absurd h40 h4_ne0
    · rcases mul_eq_zero.mp hrest with h1 | h10b
      · rcases mul_eq_zero.mp h1 with h2 | h10a
        · rcases mul_eq_zero.mp h2 with h3 | hf6_0
          · rcases mul_eq_zero.mp h3 with h20 | hb4_sq
            · exact absurd h20 h2_ne0
            · have hb4 : b + 4 = 0 := eq_zero_of_pow_eq_zero hb4_sq
              have hb_val : b = 1 := by linear_combination hb4 - h5_zero
              have hb7 : b ^ 7 = 1 := by rw [hb_val]; ring
              have hxm3_1 : x - 3 = 1 := by linear_combination -hby + hb7
              rw [hxm3_1, map_one] at hxm3
              omega
          · exact absurd hf6_0 hf6
        · exact absurd h10a hf10a
      · exact absurd h10b hf10b

end FirstClass43

/-! ### Second Class of Optimal Quinary Cyclic Codes (Lemma 4.4 and Theorem 4.5) -/

section SecondClass45

/-- Lemma 4.4: for odd `m > 1` and `t = 5 ^ (m - 1) - 3`, the `5`-cyclotomic coset `C_t`
modulo `5 ^ m - 1` has cardinality `m`. -/
theorem lemma_4_4_coset_t {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    #(cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ (m - 1) - 3 : ℕ) : ZMod (5 ^ m - 1)))) = m := by
  have hm3 : 3 ≤ m := by
    rcases hm with ⟨k, rfl⟩
    omega
  have h25 : 25 ≤ 5 ^ (m - 1) := by
    have : 5 ^ 2 ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    norm_num at this
    exact this
  have h5m_le : 5 ^ (m - 1) ≤ 5 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  set t := 5 ^ (m - 1) - 3
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ 5 ^ m - 2 := by omega
  have hcop7 : Nat.Coprime 7 (5 ^ m - 1) := coprime_seven_five_pow_sub_one_of_odd hm
  have hgcd_le2 : Nat.gcd t (5 ^ m - 1) ≤ 2 := by
    have hdvd_5t : Nat.gcd t (5 ^ m - 1) ∣ 5 * t :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 5
    have h5t_eq : 5 * t + 14 = 5 ^ m - 1 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hpow : 5 * 5 ^ (m - 1) = 5 ^ m := by
        conv_rhs => rw [hm_eq, pow_succ']
      omega
    have hdvd14 : Nat.gcd t (5 ^ m - 1) ∣ 14 := by
      have hsub : 5 ^ m - 1 - 5 * t = 14 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hdvd_5t
    have hcop7_g : Nat.Coprime (Nat.gcd t (5 ^ m - 1)) 7 :=
      (hcop7.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm
    have hdvd2 : Nat.gcd t (5 ^ m - 1) ∣ 2 :=
      hcop7_g.dvd_of_dvd_mul_right (by simpa [show 14 = 2 * 7 by norm_num] using hdvd14)
    exact Nat.le_of_dvd (by omega) hdvd2
  exact lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five (by omega) ht1 ht2 (by omega)

private abbrev cs45FirstFac4 : List (ZMod 5) := [1, 2, 3, 1, 1]
private abbrev cs45FirstFac9a : List (ZMod 5) := [1, 4, 0, 0, 3, 0, 4, 4, 0, 1]
private abbrev cs45FirstFac9b : List (ZMod 5) := [3, 4, 2, 0, 0, 0, 3, 3, 2, 1]

private lemma poly45First_factor :
    X * (X + C 3) ^ 15 + X ^ 15 * (X + C 3) + C 3 * X ^ 15 * (X + C 3) ^ 15 =
      C 3 * X * (X + C 3) * (X + C 4) ^ 6 *
        polyOfList cs45FirstFac4 * polyOfList cs45FirstFac9a * polyOfList cs45FirstFac9b := by
  have hlist :
      zpAdd (zpMul ([0, 1] : List (ZMod 5)) (zpPow [3, 1] 15))
        (zpAdd (zpMul (zpPow [0, 1] 15) [3, 1])
          (zpMul ([3] : List (ZMod 5)) (zpMul (zpPow [0, 1] 15) (zpPow [3, 1] 15)))) =
      zpMul ([3] : List (ZMod 5)) (zpMul [0, 1] (zpMul [3, 1] (zpMul (zpPow [4, 1] 6)
        (zpMul cs45FirstFac4 (zpMul cs45FirstFac9a cs45FirstFac9b))))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx : polyOfList (p := 5) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
  have hx3 : polyOfList (p := 5) [3, 1] = X + C 3 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hx4 : polyOfList (p := 5) [4, 1] = X + C 4 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hc3 : polyOfList (p := 5) [3] = C 3 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx, hx3, hx4, hc3] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly45FirstFac4_irr : Irreducible (polyOfList cs45FirstFac4) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly45FirstFac9a_irr : Irreducible (polyOfList cs45FirstFac9a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly45FirstFac9b_irr : Irreducible (polyOfList cs45FirstFac9b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private abbrev cs45SecondFac4 : List (ZMod 5) := [1, 3, 3, 4, 1]
private abbrev cs45SecondFac9a : List (ZMod 5) := [4, 4, 0, 0, 2, 0, 1, 4, 0, 1]
private abbrev cs45SecondFac9b : List (ZMod 5) := [2, 4, 3, 0, 0, 0, 2, 3, 3, 1]

private lemma poly45Second_factor :
    X * (X - C 3) ^ 15 + X ^ 15 * (X - C 3) + C 3 * X ^ 15 * (X - C 3) ^ 15 =
      C 3 * X * (X + C 1) ^ 6 * (X + C 2) *
        polyOfList cs45SecondFac4 * polyOfList cs45SecondFac9a * polyOfList cs45SecondFac9b := by
  have hlist :
      zpAdd (zpMul ([0, 1] : List (ZMod 5)) (zpPow [2, 1] 15))
        (zpAdd (zpMul (zpPow [0, 1] 15) [2, 1])
          (zpMul ([3] : List (ZMod 5)) (zpMul (zpPow [0, 1] 15) (zpPow [2, 1] 15)))) =
      zpMul ([3] : List (ZMod 5)) (zpMul [0, 1] (zpMul (zpPow [1, 1] 6) (zpMul [2, 1]
        (zpMul cs45SecondFac4 (zpMul cs45SecondFac9a cs45SecondFac9b))))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx : polyOfList (p := 5) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
  have hx2 : polyOfList (p := 5) [2, 1] = X - C 3 := by
    have h23 : (2 : ZMod 5) = -3 := rfl
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one, h23, map_neg]; ring
  have hx2' : polyOfList (p := 5) [2, 1] = X + C 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hx1 : polyOfList (p := 5) [1, 1] = X + C 1 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hc3 : polyOfList (p := 5) [3] = C 3 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx, hx1, hc3] at hpoly
  nth_rw 1 2 3 [hx2] at hpoly
  rw [hx2'] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly45SecondFac4_irr : Irreducible (polyOfList cs45SecondFac4) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly45SecondFac9a_irr : Irreducible (polyOfList cs45SecondFac9a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly45SecondFac9b_irr : Irreducible (polyOfList cs45SecondFac9b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma card_five_exhaustion {E : Type*} [Field E] [Fintype E]
    (hcard : Fintype.card E = 5) (x : E) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  have _ : CharP E 5 := charP_five_of_card_five_pow (m := 1) (by simpa using hcard)
  have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have hx5 : x ^ 5 = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hprod : x * (x - 1) * (x - 2) * (x - 3) * (x - 4) = 0 := by
    linear_combination hx5 + (-2 * x ^ 4 + 7 * x ^ 3 - 10 * x ^ 2 + 5 * x) * h5_zero
  rcases mul_eq_zero.mp hprod with h1 | h4
  · rcases mul_eq_zero.mp h1 with h2 | h3
    · rcases mul_eq_zero.mp h2 with h3' | h2'
      · rcases mul_eq_zero.mp h3' with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1'))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h2')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4))))

private lemma c123_card_five_t_two {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hcard : Fintype.card E = 5) :
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = 1 →
      x ^ 2 + (-1 : E) ^ 2 * (x + 3) ^ 2 + 3 = 0 → x = 1) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = -1 →
      x ^ 2 + (x + 3) ^ 2 + 3 ≠ 0) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = -1 → quadraticChar E (x - 3) = -1 →
      x ^ 2 + (-1 : E) ^ 2 * (x - 3) ^ 2 + 3 ≠ 0) := by
  have _ : CharP E 5 := charP_five_of_card_five_pow (m := 1) (by simpa using hcard)
  have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have hcard1 : Fintype.card E = 5 ^ 1 := by simpa using hcard
  have hq2 : quadraticChar E (2 : E) = -1 := by
    simpa using quadraticChar_two_eq (m := 1) hcard1
  have hq3 : quadraticChar E (3 : E) = -1 := by
    have h3 : (3 : E) = -2 := by linear_combination h5_zero
    rw [h3]
    simpa using quadraticChar_neg_two_eq (m := 1) hcard1
  have hqneg1 : quadraticChar E (-1 : E) = 1 :=
    quadraticChar_neg_one_of_card_five_pow hcard1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hqx hqx3 _
    rcases card_five_exhaustion hcard x with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · rfl
    · rw [hq2] at hqx; omega
    · rw [hq3] at hqx; omega
    · have h7 : (4 + 3 : E) = 2 := by linear_combination h5_zero
      rw [h7, hq2] at hqx3; omega
  · intro x hx0 hqx hqx3 heq
    rcases card_five_exhaustion hcard x with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · have h4 : (1 + 3 : E) = -1 := by linear_combination h5_zero
      rw [h4, hqneg1] at hqx3; omega
    · rw [hq2] at hqx; omega
    · rw [hq3] at hqx; omega
    · have h3_zero : (3 : E) = 0 := by linear_combination heq - 13 * h5_zero
      exact (one_ne_zero : (1 : E) ≠ 0) (by linear_combination 2 * h5_zero - 3 * h3_zero)
  · intro x hx0 hqx hxm3 _
    rcases card_five_exhaustion hcard x with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · rw [map_one] at hqx; omega
    · have hneg1 : (2 - 3 : E) = -1 := by ring
      rw [hneg1, hqneg1] at hxm3; omega
    · have h0 : (3 - 3 : E) = 0 := by ring
      rw [h0, quadraticChar_eq_zero_iff.mpr rfl] at hxm3; omega
    · have hneg1 : (4 : E) = -1 := by linear_combination h5_zero
      rw [hneg1, hqneg1] at hqx; omega

/-- Theorem 4.5 (Second class): for odd `m ≥ 1` with `¬ 9 ∣ m` and `t = 5 ^ (m - 1) - 3`
(interpreted in `ZMod (5 ^ m - 1)` via integer subtraction so `m = 1` gives `2 : ZMod 4`), the
quinary cyclic code `C_5(0, s, t)` (`s = (5 ^ m + 1) / 2`) has parameters
`[5 ^ m - 1, 5 ^ m - 2 * m - 2, 4]` and is distance-optimal. -/
theorem theorem_4_5_optimal_code {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m : ℕ} (hm : Odd m) (hm9 : ¬ 9 ∣ m)
    (hcard : Fintype.card E = 5 ^ m) {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1)) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let t : ZMod (5 ^ m - 1) := (((5 ^ (m - 1) : ℤ) - 3 : ℤ) : ZMod (5 ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, t}
    Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  classical
  intro _ s t code
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have ht_eq2 : t = ((2 : ℕ) : ZMod (5 ^ 1 - 1)) := by
      dsimp only [t]
      decide
    have h2_not_cs : ((2 : ℕ) : ZMod (5 ^ 1 - 1)) ∉
        cyclotomicCoset (5 ^ 1 - 1) 5 (((5 ^ 1 + 1) / 2 : ℕ) : ZMod (5 ^ 1 - 1)) :=
      lemma_4_1_not_mem_coset_s le_rfl (Or.inl ⟨1, rfl⟩)
    have h2_card : #(cyclotomicCoset (5 ^ 1 - 1) 5 ((2 : ℕ) : ZMod (5 ^ 1 - 1))) = 1 :=
      lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five le_rfl (by omega) (by decide) (by decide)
    have hiff := theorem_4_2_quinary_optimal_iff (t := 2) le_rfl hcard hβ
      (Or.inr (Or.inl rfl)) h2_not_cs h2_card
    dsimp only at hiff
    have hcode_eq : code = cyclicCodeOfZeroSet (p := 5) β
        {0, (((5 ^ 1 + 1) / 2 : ℕ) : ZMod (5 ^ 1 - 1)), ((2 : ℕ) : ZMod (5 ^ 1 - 1))} := by
      dsimp only [code, s]
      rw [ht_eq2]
    rw [hcode_eq]
    exact hiff.mpr (c123_card_five_t_two (by simpa using hcard))
  · have hm_pos : 1 ≤ m := hm.pos
    have hm1 : 1 < m := by omega
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨k, rfl⟩
      omega
    have h25 : 25 ≤ 5 ^ (m - 1) := by
      have : 5 ^ 2 ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    set t_nat : ℕ := 5 ^ (m - 1) - 3
    have ht_eq : t = (t_nat : ZMod (5 ^ m - 1)) := by
      dsimp only [t, t_nat]
      rw [← Int.cast_natCast (5 ^ (m - 1) - 3), Int.ofNat_sub (by omega : 3 ≤ 5 ^ (m - 1))]
      rfl
    have ht_mod2 : t_nat % 4 = 2 := by
      have h4 := five_pow_mod_four (m - 1)
      omega
    have ht_even : Even t_nat := ⟨t_nat / 2, by omega⟩
    have ht_not_cs : (t_nat : ZMod (5 ^ m - 1)) ∉
        cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)) :=
      lemma_4_1_not_mem_coset_s hm_pos (Or.inl ht_even)
    have hct_card : #(cyclotomicCoset (5 ^ m - 1) 5 (t_nat : ZMod (5 ^ m - 1))) = m :=
      lemma_4_4_coset_t hm hm1
    have hiff := theorem_4_2_quinary_optimal_iff (t := t_nat) hm_pos hcard hβ
      (Or.inr (Or.inl ht_mod2)) ht_not_cs hct_card
    dsimp only at hiff
    have hcode_eq : code = cyclicCodeOfZeroSet (p := 5) β
        {0, (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)), (t_nat : ZMod (5 ^ m - 1))} := by
      dsimp only [code, s]
      rw [ht_eq]
    rw [hcode_eq]
    refine hiff.mpr ?_
    have _ : CharP E 5 := charP_five_of_card_five_pow hcard
    have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
    have hfin_eq : Module.finrank (ZMod 5) E = m := by
      have _ : Module.Finite (ZMod 5) E := Module.Finite.of_finite
      have hcard_f : Fintype.card E = 5 ^ Module.finrank (ZMod 5) E := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 5) (V := E),
          Nat.card_zmod]
      rw [hcard] at hcard_f
      exact (Nat.pow_right_injective (by omega) hcard_f).symm
    have hndvd4 : ¬ 4 ∣ Module.finrank (ZMod 5) E := by
      rw [hfin_eq]
      rintro ⟨k, hk⟩
      rcases hm with ⟨u, hu⟩
      omega
    have hndvd9 : ¬ 9 ∣ Module.finrank (ZMod 5) E := by rwa [hfin_eq]
    have hpow5_id : ∀ z : E, (z ^ (5 ^ (m - 1))) ^ 5 = z := fun z ↦ by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [← pow_mul, ← pow_succ, ← hm_eq, ← hcard]
      exact FiniteField.pow_card z
    have hreduce : ∀ u v : E, u ^ t_nat + v ^ t_nat + 3 = 0 →
        u * v ^ 15 + u ^ 15 * v + 3 * u ^ 15 * v ^ 15 = 0 := by
      intro u v heq
      have hmul := congrArg (· * (u ^ 3 * v ^ 3)) heq
      simp only [zero_mul] at hmul
      have ht3 : t_nat + 3 = 5 ^ (m - 1) := by omega
      have hu_term : u ^ t_nat * (u ^ 3 * v ^ 3) = u ^ (5 ^ (m - 1)) * v ^ 3 := by
        rw [← mul_assoc, ← pow_add, ht3]
      have hv_term : v ^ t_nat * (u ^ 3 * v ^ 3) = u ^ 3 * v ^ (5 ^ (m - 1)) := by
        rw [mul_left_comm, ← pow_add, ht3]
      have hstep1 :
          u ^ (5 ^ (m - 1)) * v ^ 3 + u ^ 3 * v ^ (5 ^ (m - 1)) + 3 * u ^ 3 * v ^ 3 = 0 := by
        linear_combination hmul - hu_term - hv_term
      have hpow5 := congrArg (· ^ 5) hstep1
      rw [zero_pow (by omega), add_pow_char, add_pow_char,
        mul_pow, mul_pow, mul_pow, mul_pow] at hpow5
      have h3_5 : (3 : E) ^ 5 = 3 := by
        have : (3 : E) ^ 5 - 3 = 48 * 5 := by norm_num
        linear_combination this + 48 * h5_zero
      simp only [hpow5_id, h3_5, ← pow_mul] at hpow5
      simpa [Nat.reduceMul] using hpow5
    have h3_ne0 : (3 : E) ≠ 0 :=
      fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by linear_combination 2 * h5_zero - 3 * h0)
    have helim_plus : ∀ x : E, x ≠ 0 → x + 3 ≠ 0 → x ^ t_nat + (x + 3) ^ t_nat + 3 = 0 →
        x = 1 := by
      intro x hx0 hx3_ne0 heq
      have hpoly_zero : aeval x
          (C 3 * X * (X + C 3) * (X + C 4) ^ 6 * polyOfList cs45FirstFac4 *
            polyOfList cs45FirstFac9a * polyOfList cs45FirstFac9b) = 0 := by
        rw [← poly45First_factor]
        simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
        exact hreduce x (x + 3) heq
      simp only [map_mul, map_pow, map_add, aeval_X, map_ofNat] at hpoly_zero
      have hf4 := aeval_ne_zero_of_not_natDegree_dvd poly45FirstFac4_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd4) x
      have hf9a := aeval_ne_zero_of_not_natDegree_dvd poly45FirstFac9a_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd9) x
      have hf9b := aeval_ne_zero_of_not_natDegree_dvd poly45FirstFac9b_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd9) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | h9b
      · rcases mul_eq_zero.mp h1 with h2 | h9a
        · rcases mul_eq_zero.mp h2 with h3 | hf4_0
          · rcases mul_eq_zero.mp h3 with h3x3 | hx4_pow
            · rcases mul_eq_zero.mp h3x3 with h3x | hx3_0
              · rcases mul_eq_zero.mp h3x with h30 | hx0'
                · exact absurd h30 h3_ne0
                · exact absurd hx0' hx0
              · exact absurd hx3_0 hx3_ne0
            · have hx4 : x + 4 = 0 := eq_zero_of_pow_eq_zero hx4_pow
              linear_combination hx4 - h5_zero
          · exact absurd hf4_0 hf4
        · exact absurd h9a hf9a
      · exact absurd h9b hf9b
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 _ hqx3 heq
      simp only [ht_even.neg_pow, one_pow, one_mul] at heq
      exact helim_plus x hx0 (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)) heq
    · intro x hx0 _ hqx3 heq
      have hx1 := helim_plus x hx0 (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)) heq
      rw [hx1] at hqx3
      have hx3_neg1 : (1 + 3 : E) = -1 := by linear_combination h5_zero
      rw [hx3_neg1, quadraticChar_neg_one_of_card_five_pow hcard] at hqx3
      omega
    · intro x hx0 hqx hxm3 heq
      simp only [ht_even.neg_pow, one_pow, one_mul] at heq
      have hxm3_ne0 : x - 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hxm3]; decide)
      have hpoly_zero : aeval x
          (C 3 * X * (X + C 1) ^ 6 * (X + C 2) *
            polyOfList cs45SecondFac4 * polyOfList cs45SecondFac9a *
            polyOfList cs45SecondFac9b) = 0 := by
        rw [← poly45Second_factor]
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
        exact hreduce x (x - 3) heq
      simp only [map_mul, map_pow, map_add, aeval_X, map_one, map_ofNat] at hpoly_zero
      have hf4 := aeval_ne_zero_of_not_natDegree_dvd poly45SecondFac4_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd4) x
      have hf9a := aeval_ne_zero_of_not_natDegree_dvd poly45SecondFac9a_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd9) x
      have hf9b := aeval_ne_zero_of_not_natDegree_dvd poly45SecondFac9b_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd9) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | h9b
      · rcases mul_eq_zero.mp h1 with h2 | h9a
        · rcases mul_eq_zero.mp h2 with h3 | hf4_0
          · rcases mul_eq_zero.mp h3 with h3x1 | hx2_0
            · rcases mul_eq_zero.mp h3x1 with h3x | hx1_pow
              · rcases mul_eq_zero.mp h3x with h30 | hx0'
                · exact absurd h30 h3_ne0
                · exact absurd hx0' hx0
              · have hx1 : x + 1 = 0 := eq_zero_of_pow_eq_zero hx1_pow
                have hx_neg1 : x = -1 := by linear_combination hx1
                rw [hx_neg1, quadraticChar_neg_one_of_card_five_pow hcard] at hqx
                omega
            · exact hxm3_ne0 (by linear_combination hx2_0 - h5_zero)
          · exact absurd hf4_0 hf4
        · exact absurd h9a hf9a
      · exact absurd h9b hf9b

end SecondClass45

end Papers.arxiv_2509_09951
