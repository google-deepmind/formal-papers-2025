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
# Third and Fourth Classes of Optimal Quinary Cyclic Codes (Sections 4.3–4.4 and Remark 5)

Formalizes Sections 4.3, 4.4, and Remark 5 of `arXiv:2509.09951v1` (*Several new classes of
optimal $p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu):

1. `lemma_4_6_coset_t` and `theorem_4_7_optimal_code`: Lemma 4.6 and Theorem 4.7 (third optimal
   quinary cyclic code family, $t = 5^{(m+1)/2} - 5^{(m-1)/2} + 1$ for odd $m \ge 1$ with
   $\gcd(5, m) = 1$).
2. `lemma_4_8_coset_t` and `theorem_4_9_optimal_code`: Lemma 4.8 and Theorem 4.9 (fourth optimal
   quinary cyclic code family, $t = 5^{(m+1)/2} - 3$ for odd $m \ge 1$ with $\gcd(7, m) = 1$).
3. `remark_5_quinary_s_inv_and_equivalence`: Remark 5 showing $\gcd(s, 5^m - 1) = 1$,
   $s^2 \equiv 1 \pmod{5^m - 1}$, and the coordinate-permutation equivalence between
   $\mathcal{C}_5(0, s, t)$ and $\mathcal{C}_5(0, 1, ts^{-1})$.

## Main declarations

* `Papers.«arxiv-2509.09951».lemma_4_6_coset_t`
* `Papers.«arxiv-2509.09951».theorem_4_7_optimal_code`
* `Papers.«arxiv-2509.09951».lemma_4_8_coset_t`
* `Papers.«arxiv-2509.09951».theorem_4_9_optimal_code`
* `Papers.«arxiv-2509.09951».remark_5_quinary_s_inv_and_equivalence`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 4.3
  (Lemma 4.6 and Theorem 4.7), Section 4.4 (Lemma 4.8 and Theorem 4.9), and Remark 5.

## Formalization notes

* In Lemma 4.6 and Lemma 4.8, the source writes
  $\gcd(5^l - 1, 5^m - 1) = 5^{\gcd(l, m)} - 1 < 5^{(m - 1)/2} - 1$; when $m = 3$ and $l = 1$,
  equality holds ($\gcd(1, 3) = 1 = (3 - 1)/2$), so the sharp inequality is $\le$ (which still
  gives $\gcd(t, 5^m - 1)\gcd(5^l - 1, 5^m - 1) < 5^m - 1$).
* In Theorem 4.7(i), the factored form prints $2x^2$ instead of $2x$.
* In Theorem 4.7(ii), the exponent $5^{(m+1)/2} + 4$ is printed as $5^{\frac{m+1}{2}+4}$, the
  term $4f_1^2 g_1^2$ is printed as $4f_2^4 g_1^2$, the leading scalar $4 = -1$ is omitted from
  the factorization over $\mathbb{F}_5$, and the summary line prints $x^t - (x+3)^t + 3 = 0$
  for $x^t + (x+3)^t + 3 = 0$.
* In Theorem 4.7(iii), the leading scalar $4 = -1$ is omitted from the factorization over
  $\mathbb{F}_5$.
* In Theorem 4.9(i), the multiplier is printed as $x^3(x+1)^3$ instead of $x^3(x+3)^3$, and
  the non-existence conclusion prints $\mathbb{F}_5$ instead of $\mathbb{F}_{5^m}$.
* In Theorem 4.9(iii), the numerator $f_2(x)$ is printed as $x^2 + 2$, omitting the factor
  $x^3$; using $N(x) = x^3(x^2 + 2)$ matches the stated factorization over $\mathbb{F}_5$.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Linear-Time Frobenius Irreducibility Certificate over `ZMod 5` -/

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

/-! ### Shared Finite-Field Helpers for `m = 1` and Odd `m ≥ 3` -/

section SharedHelpers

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

private lemma c123_card_five_t_one_or_two {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (hcard : Fintype.card E = 5) (t : ℕ) (ht : t = 1 ∨ t = 2) :
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = 1 →
      x ^ t + (-1 : E) ^ t * (x + 3) ^ t + 3 = 0 → x = 1) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = -1 →
      x ^ t + (x + 3) ^ t + 3 ≠ 0) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = -1 → quadraticChar E (x - 3) = -1 →
      x ^ t + (-1 : E) ^ t * (x - 3) ^ t + 3 ≠ 0) := by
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
    · rcases ht with rfl | rfl
      · have h4_zero : (4 : E) = 0 := by linear_combination heq - 2 * h5_zero
        exact (one_ne_zero : (1 : E) ≠ 0) (by linear_combination h5_zero - h4_zero)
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

private lemma gcd_dvd_half_pred_of_odd {m i : ℕ} (hm : Odd m) (hi0 : 0 < i) (him : i < m) :
    Nat.gcd i m ≤ (m - 1) / 2 := by
  set g := Nat.gcd i m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hi0
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right i m
  have hg_le_i : g ≤ i := Nat.gcd_le_left m hi0
  have hg_lt_m : g < m := lt_of_le_of_lt hg_le_i him
  rcases hg_dvd_m with ⟨q, hq⟩
  have hq_odd : Odd q := hm.of_dvd_nat ⟨g, by rw [hq, mul_comm]⟩
  have hq_gt1 : 1 < q := by
    by_contra hle
    have hq1 : q ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [mul_zero] at hq; omega
    · have : q = 1 := by omega
      subst this; rw [mul_one] at hq; omega
  have hq3 : 3 ≤ q := by
    rcases hq_odd with ⟨u, rfl⟩
    omega
  have h3g : 3 * g ≤ m := by
    calc 3 * g ≤ q * g := Nat.mul_le_mul_right g hq3
      _ = m := by rw [hq, mul_comm]
  omega

private lemma pow_twice_half_succ_eq_pow_five {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hm : Odd m) (hcard : Fintype.card E = 5 ^ m) (x : E) :
    (x ^ (5 ^ ((m + 1) / 2))) ^ (5 ^ ((m + 1) / 2)) = x ^ 5 := by
  set h := (m + 1) / 2
  have h2h : 2 * h = m + 1 := by
    rcases hm with ⟨k, rfl⟩
    omega
  rw [← pow_mul, ← pow_add, ← two_mul, h2h, pow_succ, pow_mul, ← hcard, FiniteField.pow_card]

private lemma not_dvd_finrank_of_coprime {m p : ℕ} {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] (hcard : Fintype.card E = 5 ^ m) (hp1 : 1 < p)
    (hcop : Nat.Coprime p m) : ¬ p ∣ Module.finrank (ZMod 5) E := by
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have _ : Module.Finite (ZMod 5) E := Module.Finite.of_finite
  have hcard_f : Fintype.card E = 5 ^ Module.finrank (ZMod 5) E := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 5) (V := E),
      Nat.card_zmod]
  rw [hcard] at hcard_f
  have hmeq : m = Module.finrank (ZMod 5) E := Nat.pow_right_injective (by omega) hcard_f
  rw [← hmeq]
  intro hdvd
  have hdiv : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hdvd
  rw [hcop] at hdiv
  exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)

end SharedHelpers

/-! ### Third Class of Optimal Quinary Cyclic Codes (Lemma 4.6 and Theorem 4.7) -/

section ThirdClass47

/-- Lemma 4.6: for odd `m ≥ 1` and `t = 5 ^ ((m + 1) / 2) - 5 ^ ((m - 1) / 2) + 1`, the
`5`-cyclotomic coset `C_t` modulo `5 ^ m - 1` has cardinality `m`. -/
theorem lemma_4_6_coset_t {m : ℕ} (hm : Odd m) :
    #(cyclotomicCoset (5 ^ m - 1) 5
      (((5 ^ ((m + 1) / 2) - 5 ^ ((m - 1) / 2) + 1 : ℕ) : ZMod (5 ^ m - 1)))) = m := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have h5_eq1 : (((5 ^ ((1 + 1) / 2) - 5 ^ ((1 - 1) / 2) + 1 : ℕ)) : ZMod (5 ^ 1 - 1)) =
        ((1 : ℕ) : ZMod (5 ^ 1 - 1)) := by decide
    rw [h5_eq1]
    exact lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five le_rfl
      (by omega) (by decide) (by decide)
  · have hm3 : 3 ≤ m := by
      rcases hm with ⟨k, rfl⟩
      omega
    set r := (m - 1) / 2
    have hr1 : 1 ≤ r := by omega
    have hm_eq : m = 2 * r + 1 := by
      rcases hm with ⟨k, rfl⟩
      omega
    have hh_eq : (m + 1) / 2 = r + 1 := by omega
    have hpow_le : 5 ^ r ≤ 5 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5r_ge5 : 5 ≤ 5 ^ r := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
    set t := 5 ^ ((m + 1) / 2) - 5 ^ ((m - 1) / 2) + 1
    have ht_eq : t = 4 * 5 ^ r + 1 := by
      dsimp only [t]
      rw [hh_eq, show (m - 1) / 2 = r from rfl, pow_succ']
      omega
    have ht1 : 1 ≤ t := by omega
    have h5r1_le : 5 ^ (r + 1) ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5m1_le : 5 ^ (m - 1) * 5 ≤ 5 ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h5m1_ge25 : 25 ≤ 5 ^ (m - 1) := by
      have : 5 ^ 2 ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    have ht2 : t ≤ 5 ^ m - 2 := by
      have hsub_le : t ≤ 5 ^ (r + 1) := by omega
      omega
    refine lemma_2_2_card_cyclotomicCoset_of_not_dvd Nat.prime_five (by omega) ht1 ht2
      fun i hi him hdvd ↦ ?_
    have hP_pos : 0 < 5 ^ m - 1 := by omega
    have hg1_pos : 0 < Nat.gcd t (5 ^ m - 1) := Nat.gcd_pos_of_pos_right _ hP_pos
    have hg2_pos : 0 < Nat.gcd (5 ^ i - 1) (5 ^ m - 1) := Nat.gcd_pos_of_pos_right _ hP_pos
    have hprod_pos : 0 < Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) :=
      Nat.mul_pos hg1_pos hg2_pos
    have hg1_le : Nat.gcd t (5 ^ m - 1) ≤ t := Nat.gcd_le_left _ ht1
    have hg_le_r : Nat.gcd i m ≤ r := gcd_dvd_half_pred_of_odd hm hi him
    have hg2_le : Nat.gcd (5 ^ i - 1) (5 ^ m - 1) ≤ 5 ^ r - 1 := by
      rw [lemma_2_1_gcd_pow_sub_one 5 i m]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hg_le_r) 1
    have hprod_lt : Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) < 5 ^ m - 1 := by
      have hmul_le : Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) ≤
          (4 * 5 ^ r + 1) * (5 ^ r - 1) := by
        rw [← ht_eq]
        exact Nat.mul_le_mul hg1_le hg2_le
      have hstrict : (4 * 5 ^ r + 1) * (5 ^ r - 1) < 5 ^ m - 1 := by
        have h5m_eq : 5 ^ m = 5 * (5 ^ r) ^ 2 := by
          rw [hm_eq, pow_add, pow_one, mul_comm 2 r, pow_mul, mul_comm _ 5]
        have h5m_z : (5 : ℤ) ^ m = 5 * ((5 : ℤ) ^ r) ^ 2 := by exact_mod_cast h5m_eq
        zify [show 1 ≤ 5 ^ r by omega, show 1 ≤ 5 ^ m by omega]
        rw [h5m_z]
        have hsq : (0 : ℤ) < ((5 : ℤ) ^ r) ^ 2 := by positivity
        have hpos : (0 : ℤ) < (5 : ℤ) ^ r := by positivity
        nlinarith
      exact lt_of_le_of_lt hmul_le hstrict
    exact Nat.not_dvd_of_pos_of_lt hprod_pos hprod_lt hdvd

private abbrev cs47G1 : List (ZMod 5) := [3, 4, 2, 1, 1]
private abbrev cs47F1 : List (ZMod 5) := [2, 3, 4, 2, 1]
private abbrev cs47Fac5a : List (ZMod 5) := [2, 3, 1, 0, 0, 1]
private abbrev cs47Fac5b : List (ZMod 5) := [2, 0, 0, 3, 1, 1]
private abbrev cs47Fac5c : List (ZMod 5) := [1, 2, 3, 0, 2, 1]
private abbrev cs47Fac5d : List (ZMod 5) := [4, 2, 0, 3, 3, 1]

private lemma poly47Second_elim_factor :
    let f1 := polyOfList cs47F1
    let g1 := polyOfList cs47G1
    (f1 ^ 4 + C 2 * f1 ^ 3 * g1 + C 4 * f1 ^ 2 * g1 ^ 2 + C 3 * f1 * g1 ^ 3 + C 2 * g1 ^ 4) -
      X ^ 5 * (f1 ^ 4 + f1 ^ 3 * g1 + C 2 * f1 ^ 2 * g1 ^ 2 + C 4 * f1 * g1 ^ 3 +
        C 3 * g1 ^ 4) =
      C 4 * (X + C 3) * polyOfList cs47Fac5a * polyOfList cs47Fac5b *
        polyOfList cs47Fac5c * polyOfList cs47Fac5d := by
  have hlist :
      zpSub
        (zpAdd (zpAdd (zpPow cs47F1 4) (zpMul [2] (zpMul (zpPow cs47F1 3) cs47G1)))
          (zpAdd (zpMul [4] (zpMul (zpPow cs47F1 2) (zpPow cs47G1 2)))
            (zpAdd (zpMul [3] (zpMul cs47F1 (zpPow cs47G1 3)))
              (zpMul [2] (zpPow cs47G1 4)))))
        (zpMul [0, 0, 0, 0, 0, 1]
          (zpAdd (zpAdd (zpPow cs47F1 4) (zpMul (zpPow cs47F1 3) cs47G1))
            (zpAdd (zpMul [2] (zpMul (zpPow cs47F1 2) (zpPow cs47G1 2)))
              (zpAdd (zpMul [4] (zpMul cs47F1 (zpPow cs47G1 3)))
                (zpMul [3] (zpPow cs47G1 4)))))) =
      zpMul [4] (zpMul [3, 1] (zpMul cs47Fac5a
        (zpMul cs47Fac5b (zpMul cs47Fac5c cs47Fac5d)))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx5 : polyOfList (p := 5) [0, 0, 0, 0, 0, 1] = X ^ 5 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have hx3 : polyOfList (p := 5) [3, 1] = X + C 3 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hc2 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have hc3 : polyOfList (p := 5) [3] = C 3 := by simp [polyOfList_cons, polyOfList_nil]
  have hc4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx5, hx3, hc2, hc3, hc4] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly47Fac5a_irr : Irreducible (polyOfList cs47Fac5a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5b_irr : Irreducible (polyOfList cs47Fac5b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5c_irr : Irreducible (polyOfList cs47Fac5c) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5d_irr : Irreducible (polyOfList cs47Fac5d) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private abbrev cs47G2 : List (ZMod 5) := [2, 4, 3, 1]
private abbrev cs47F2 : List (ZMod 5) := [2, 2, 4, 3, 1]
private abbrev cs47Fac5e : List (ZMod 5) := [4, 2, 4, 1, 2, 1]
private abbrev cs47Fac5f : List (ZMod 5) := [1, 0, 0, 4, 2, 1]
private abbrev cs47Fac5g : List (ZMod 5) := [2, 4, 4, 0, 3, 1]
private abbrev cs47Fac5h : List (ZMod 5) := [1, 4, 1, 3, 3, 1]

private lemma poly47Third_elim_factor :
    let f2 := polyOfList cs47F2
    let g2 := polyOfList cs47G2
    (f2 ^ 4 + C 3 * f2 ^ 3 * g2 + C 4 * f2 ^ 2 * g2 ^ 2 + C 2 * f2 * g2 ^ 3 + C 2 * g2 ^ 4) -
      X ^ 5 * (f2 ^ 3 * g2 + C 3 * f2 ^ 2 * g2 ^ 2 + C 4 * f2 * g2 ^ 3 + C 2 * g2 ^ 4) =
      C 4 * polyOfList cs47Fac5e * polyOfList cs47Fac5f *
        polyOfList cs47Fac5g * polyOfList cs47Fac5h := by
  have hlist :
      zpSub
        (zpAdd (zpAdd (zpPow cs47F2 4) (zpMul [3] (zpMul (zpPow cs47F2 3) cs47G2)))
          (zpAdd (zpMul [4] (zpMul (zpPow cs47F2 2) (zpPow cs47G2 2)))
            (zpAdd (zpMul [2] (zpMul cs47F2 (zpPow cs47G2 3)))
              (zpMul [2] (zpPow cs47G2 4)))))
        (zpMul [0, 0, 0, 0, 0, 1]
          (zpAdd (zpAdd (zpMul (zpPow cs47F2 3) cs47G2)
              (zpMul [3] (zpMul (zpPow cs47F2 2) (zpPow cs47G2 2))))
            (zpAdd (zpMul [4] (zpMul cs47F2 (zpPow cs47G2 3)))
              (zpMul [2] (zpPow cs47G2 4))))) =
      zpMul [4] (zpMul cs47Fac5e (zpMul cs47Fac5f (zpMul cs47Fac5g cs47Fac5h))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx5 : polyOfList (p := 5) [0, 0, 0, 0, 0, 1] = X ^ 5 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have hc2 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have hc3 : polyOfList (p := 5) [3] = C 3 := by simp [polyOfList_cons, polyOfList_nil]
  have hc4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx5, hc2, hc3, hc4] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly47Fac5e_irr : Irreducible (polyOfList cs47Fac5e) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5f_irr : Irreducible (polyOfList cs47Fac5f) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5g_irr : Irreducible (polyOfList cs47Fac5g) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly47Fac5h_irr : Irreducible (polyOfList cs47Fac5h) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma aeval_cs47G1_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs47G1) = z ^ 4 + z ^ 3 + 2 * z ^ 2 + 4 * z + 3 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

private lemma aeval_cs47F1_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs47F1) = z ^ 4 + 2 * z ^ 3 + 4 * z ^ 2 + 3 * z + 2 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

private lemma aeval_cs47G2_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs47G2) = z ^ 3 + 3 * z ^ 2 + 4 * z + 2 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

private lemma aeval_cs47F2_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs47F2) = z ^ 4 + 3 * z ^ 3 + 4 * z ^ 2 + 2 * z + 2 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

/-- Theorem 4.7 (Third class): for odd `m ≥ 1` with `Nat.Coprime 5 m` and
`t = 5 ^ ((m + 1) / 2) - 5 ^ ((m - 1) / 2) + 1`, the quinary cyclic code `C_5(0, s, t)`
(`s = (5 ^ m + 1) / 2`) has parameters `[5 ^ m - 1, 5 ^ m - 2 * m - 2, 4]` and is
distance-optimal. -/
theorem theorem_4_7_optimal_code {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m : ℕ} (hm : Odd m) (hcop5 : Nat.Coprime 5 m)
    (hcard : Fintype.card E = 5 ^ m) {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1)) :
    (let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let t : ℕ := 5 ^ ((m + 1) / 2) - 5 ^ ((m - 1) / 2) + 1
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, (t : ZMod (5 ^ m - 1))}
    Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C) := by
  classical
  intro _ s t code
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have ht_eq1 : (t : ZMod (5 ^ 1 - 1)) = ((1 : ℕ) : ZMod (5 ^ 1 - 1)) := by
      dsimp only [t]
      decide
    have h1_not_cs : ((1 : ℕ) : ZMod (5 ^ 1 - 1)) ∉
        cyclotomicCoset (5 ^ 1 - 1) 5 (((5 ^ 1 + 1) / 2 : ℕ) : ZMod (5 ^ 1 - 1)) :=
      lemma_4_1_not_mem_coset_s le_rfl (Or.inr (Or.inr ⟨rfl, hm⟩))
    have h1_card : #(cyclotomicCoset (5 ^ 1 - 1) 5 ((1 : ℕ) : ZMod (5 ^ 1 - 1))) = 1 :=
      lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five le_rfl (by omega) (by decide) (by decide)
    have hiff := theorem_4_2_quinary_optimal_iff (t := 1) le_rfl hcard hβ (Or.inl rfl)
      h1_not_cs h1_card
    dsimp only at hiff
    have hcode_eq : code = cyclicCodeOfZeroSet (p := 5) β
        {0, (((5 ^ 1 + 1) / 2 : ℕ) : ZMod (5 ^ 1 - 1)), ((1 : ℕ) : ZMod (5 ^ 1 - 1))} := by
      dsimp only [code, s]
      rw [ht_eq1]
    rw [hcode_eq]
    exact hiff.mpr (c123_card_five_t_one_or_two (by simpa using hcard) 1 (Or.inl rfl))
  · have hm_pos : 1 ≤ m := hm.pos
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨k, rfl⟩
      omega
    set r := (m - 1) / 2
    set h := (m + 1) / 2
    have hm_eq : m = 2 * r + 1 := by
      rcases hm with ⟨k, rfl⟩
      omega
    have hh_eq : h = r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    have hpow_le : 5 ^ r ≤ 5 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5r_ge5 : 5 ≤ 5 ^ r := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
    have ht_eq : t = 4 * 5 ^ r + 1 := by
      dsimp only [t]
      rw [show (m + 1) / 2 = r + 1 from hh_eq, show (m - 1) / 2 = r from rfl, pow_succ']
      omega
    have ht_mod1 : t % 4 = 1 := by rw [ht_eq]; omega
    have ht_odd : Odd t := ⟨2 * 5 ^ r, by omega⟩
    have ht_not_cs : (t : ZMod (5 ^ m - 1)) ∉
        cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)) :=
      lemma_4_1_not_mem_coset_s hm_pos (Or.inr (Or.inr ⟨ht_mod1, hm⟩))
    have hct_card : #(cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1))) = m :=
      lemma_4_6_coset_t hm
    have hiff := theorem_4_2_quinary_optimal_iff hm_pos hcard hβ (Or.inl ht_mod1)
      ht_not_cs hct_card
    dsimp only at hiff
    have hcode_eq : code = cyclicCodeOfZeroSet (p := 5) β
        {0, (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)), (t : ZMod (5 ^ m - 1))} := rfl
    rw [hcode_eq]
    refine hiff.mpr ?_
    have _ : CharP E 5 := charP_five_of_card_five_pow hcard
    have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
    have h2_ne0 : (2 : E) ≠ 0 := two_ne_zero_of_ge_five (p := 5) le_rfl
    have h4_ne0 : (4 : E) ≠ 0 :=
      fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by linear_combination h5_zero - h0)
    have hP5 : 5 ≤ 5 ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
    have hcard1 : Fintype.card E = (5 ^ m - 1) + 1 := by omega
    have h3_frob : (3 : E) ^ (5 ^ h) = 3 := by
      simpa only [aeval_C, map_ofNat] using aeval_pow_five_pow hcard h (C 3) (1 : E)
    have ht5h : t * 5 ^ h = 4 * (5 ^ m - 1) + (5 ^ h + 4) := by
      have hm_pow : 5 ^ m = 5 * (5 ^ r) ^ 2 := by
        rw [hm_eq, pow_add, pow_one, mul_comm 2 r, pow_mul, mul_comm _ 5]
      have hm_pow_z : (5 : ℤ) ^ m = 5 * ((5 : ℤ) ^ r) ^ 2 := by exact_mod_cast hm_pow
      rw [ht_eq, hh_eq, pow_succ]
      zify [show 1 ≤ 5 ^ m by omega]
      rw [hm_pow_z]
      ring
    have hpow_th : ∀ z : E, z ≠ 0 → (z ^ t) ^ (5 ^ h) = z ^ (5 ^ h) * z ^ 4 := by
      intro z hz
      have hz_pow : z ^ (5 ^ m - 1) = 1 := by
        have h1 := FiniteField.pow_card_sub_one_eq_one z hz
        rwa [hcard1, Nat.add_sub_cancel] at h1
      rw [← pow_mul, ht5h, pow_add, mul_comm 4 _, pow_mul, hz_pow, one_pow, one_mul, pow_add]
    have h2x_frob : ∀ z : E, (z ^ (5 ^ h)) ^ (5 ^ h) = z ^ 5 :=
      pow_twice_half_succ_eq_pow_five hm hcard
    have hndvd5 : ¬ 5 ∣ Module.finrank (ZMod 5) E :=
      not_dvd_finrank_of_coprime hcard (by omega) hcop5
    have hq2 : quadraticChar E (2 : E) = -1 := by
      rw [quadraticChar_two_eq hcard]
      exact ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hm)
    have qm2 : quadraticChar E (-2 : E) = -1 := by
      rw [quadraticChar_neg_two_eq hcard]
      exact ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hm)
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hqx hqx3 heq
      have hx3_ne0 : x + 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)
      simp only [ht_odd.neg_pow, one_pow] at heq
      have heq' : x ^ t + 3 = (x + 3) ^ t := by linear_combination heq
      have hfrob := congrArg (· ^ (5 ^ h)) heq'
      rw [add_pow_char_pow, h3_frob, hpow_th x hx0, hpow_th (x + 3) hx3_ne0,
        add_pow_char_pow, h3_frob] at hfrob
      have hfac : 2 * (x + 1) * (x + 2) * (x + 4) * (x ^ (5 ^ h) - x) = 0 := by
        linear_combination -hfrob -
          ((2 * x ^ 3 + 8 * x ^ 2 + 16 * x + 13) * x ^ (5 ^ h) +
            (x ^ 4 + 10 * x ^ 3 + 38 * x ^ 2 + 68 * x + 48)) * h5_zero
      rcases mul_eq_zero.mp hfac with h1 | hfrob_x
      · rcases mul_eq_zero.mp h1 with h2 | hx4
        · rcases mul_eq_zero.mp h2 with h3 | hx2
          · rcases mul_eq_zero.mp h3 with h20 | hx1
            · exact absurd h20 h2_ne0
            · have hx_neg1 : x = -1 := by linear_combination hx1
              have hx3_2 : x + 3 = 2 := by linear_combination hx_neg1
              rw [hx3_2, hq2] at hqx3
              omega
          · have hx_neg2 : x = -2 := by linear_combination hx2
            rw [hx_neg2, qm2] at hqx
            omega
        · linear_combination hx4 - h5_zero
      · have hx_frob : x ^ (5 ^ h) = x := sub_eq_zero.mp hfrob_x
        have hx_sub1 : x ^ (5 ^ h - 1) = 1 := by
          have h5h_pos : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by omega)
          have hm1 : x ^ (5 ^ h - 1) * x = 1 * x := by
            rw [← pow_succ, Nat.sub_add_cancel h5h_pos, hx_frob, one_mul]
          exact mul_right_cancel₀ hx0 hm1
        have hx_m1 : x ^ (5 ^ m - 1) = 1 := by
          have h1 := FiniteField.pow_card_sub_one_eq_one x hx0
          rwa [hcard1, Nat.add_sub_cancel] at h1
        have hx_gcd : x ^ (Nat.gcd (5 ^ h - 1) (5 ^ m - 1)) = 1 :=
          pow_gcd_eq_one.mpr ⟨hx_sub1, hx_m1⟩
        have hgcd_hm : Nat.gcd h m = 1 := by
          have h2h_eq : 2 * h - m = 1 := by omega
          have hdvd_2h : Nat.gcd h m ∣ 2 * h := dvd_mul_of_dvd_right (Nat.gcd_dvd_left h m) 2
          have hdvd_1 : Nat.gcd h m ∣ 2 * h - m :=
            Nat.dvd_sub hdvd_2h (Nat.gcd_dvd_right h m)
          rw [h2h_eq] at hdvd_1
          exact Nat.dvd_one.mp hdvd_1
        have hgcd_4 : Nat.gcd (5 ^ h - 1) (5 ^ m - 1) = 4 := by
          rw [lemma_2_1_gcd_pow_sub_one 5 h m, hgcd_hm]
          norm_num
        rw [hgcd_4] at hx_gcd
        have hx4_fac : (x - 1) * (x + 1) * (x - 2) * (x + 2) = 0 := by
          linear_combination hx_gcd - (x ^ 2 - 1) * h5_zero
        rcases mul_eq_zero.mp hx4_fac with h1 | hx_p2
        · rcases mul_eq_zero.mp h1 with h2 | hx_m2
          · rcases mul_eq_zero.mp h2 with hx_m1' | hx_p1
            · exact sub_eq_zero.mp hx_m1'
            · have hx_neg1 : x = -1 := by linear_combination hx_p1
              have hx3_2 : x + 3 = 2 := by linear_combination hx_neg1
              rw [hx3_2, hq2] at hqx3
              omega
          · have hx_2 : x = 2 := sub_eq_zero.mp hx_m2
            rw [hx_2, hq2] at hqx
            omega
        · have hx_neg2 : x = -2 := by linear_combination hx_p2
          rw [hx_neg2, qm2] at hqx
          omega
    · intro x hx0 _ hqx3 heq
      have hx3_ne0 : x + 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)
      have heq' : x ^ t + (x + 3) ^ t + 3 = 0 := heq
      have hfrob := congrArg (· ^ (5 ^ h)) heq'
      rw [zero_pow (by positivity), add_pow_char_pow, add_pow_char_pow, h3_frob,
        hpow_th x hx0, hpow_th (x + 3) hx3_ne0, add_pow_char_pow, h3_frob] at hfrob
      set f := aeval x (polyOfList cs47F1)
      set g := aeval x (polyOfList cs47G1)
      have hy_rel : x ^ (5 ^ h) * g = f := by
        have hmul2 : 2 * (x ^ (5 ^ h) * g - f) = 0 := by
          dsimp only [f, g]
          rw [aeval_cs47G1_eq, aeval_cs47F1_eq]
          linear_combination hfrob -
            ((2 * x ^ 3 + 10 * x ^ 2 + 20 * x + 15) * x ^ (5 ^ h) +
              (x ^ 4 + 8 * x ^ 3 + 34 * x ^ 2 + 66 * x + 50)) * h5_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left h2_ne0)
      have hfrob2 := congrArg (· ^ (5 ^ h)) hy_rel
      rw [mul_pow, h2x_frob x, aeval_pow_five_pow hcard, aeval_pow_five_pow hcard] at hfrob2
      set y := x ^ (5 ^ h)
      have hclear : g ^ 4 * aeval y (polyOfList cs47F1) -
          x ^ 5 * (g ^ 4 * aeval y (polyOfList cs47G1)) = 0 := by
        linear_combination -g ^ 4 * hfrob2
      have hpoly_zero : aeval x (C 4 * (X + C 3) * polyOfList cs47Fac5a *
          polyOfList cs47Fac5b * polyOfList cs47Fac5c * polyOfList cs47Fac5d) = 0 := by
        rw [← poly47Second_elim_factor]
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
        have hfg_f : aeval y (polyOfList cs47F1) * g ^ 4 =
            f ^ 4 + 2 * f ^ 3 * g + 4 * f ^ 2 * g ^ 2 + 3 * f * g ^ 3 + 2 * g ^ 4 := by
          rw [aeval_cs47F1_eq]
          calc (y ^ 4 + 2 * y ^ 3 + 4 * y ^ 2 + 3 * y + 2) * g ^ 4
              = (y * g) ^ 4 + 2 * (y * g) ^ 3 * g + 4 * (y * g) ^ 2 * g ^ 2 +
                  3 * (y * g) * g ^ 3 + 2 * g ^ 4 := by ring
            _ = _ := by rw [hy_rel]
        have hfg_g : aeval y (polyOfList cs47G1) * g ^ 4 =
            f ^ 4 + f ^ 3 * g + 2 * f ^ 2 * g ^ 2 + 4 * f * g ^ 3 + 3 * g ^ 4 := by
          rw [aeval_cs47G1_eq]
          calc (y ^ 4 + y ^ 3 + 2 * y ^ 2 + 4 * y + 3) * g ^ 4
              = (y * g) ^ 4 + (y * g) ^ 3 * g + 2 * (y * g) ^ 2 * g ^ 2 +
                  4 * (y * g) * g ^ 3 + 3 * g ^ 4 := by ring
            _ = _ := by rw [hy_rel]
        linear_combination hclear - hfg_f + x ^ 5 * hfg_g
      simp only [map_mul, map_add, aeval_X, map_ofNat] at hpoly_zero
      have hfa := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5a_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hfb := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5b_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hfc := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5c_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hfd := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5d_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | hd0
      · rcases mul_eq_zero.mp h1 with h2 | hc0
        · rcases mul_eq_zero.mp h2 with h3 | hb0
          · rcases mul_eq_zero.mp h3 with h4 | ha0
            · rcases mul_eq_zero.mp h4 with h40 | hx3_0
              · exact absurd h40 h4_ne0
              · exact hx3_ne0 hx3_0
            · exact hfa ha0
          · exact hfb hb0
        · exact hfc hc0
      · exact hfd hd0
    · intro x hx0 _ hxm3 heq
      have hxm3_ne0 : x - 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hxm3]; decide)
      simp only [ht_odd.neg_pow, one_pow] at heq
      have heq' : x ^ t + 3 = (x - 3) ^ t := by linear_combination heq
      have hfrob := congrArg (· ^ (5 ^ h)) heq'
      rw [add_pow_char_pow, h3_frob, hpow_th x hx0, hpow_th (x - 3) hxm3_ne0,
        sub_pow_char_pow, h3_frob] at hfrob
      set f := aeval x (polyOfList cs47F2)
      set g := aeval x (polyOfList cs47G2)
      have hy_rel : x ^ (5 ^ h) * g = f := by
        have hmul2 : 2 * (x ^ (5 ^ h) * g - f) = 0 := by
          dsimp only [f, g]
          rw [aeval_cs47G2_eq, aeval_cs47F2_eq]
          linear_combination hfrob -
            ((2 * x ^ 3 - 12 * x ^ 2 + 20 * x - 17) * x ^ (5 ^ h) +
              (x ^ 4 - 6 * x ^ 3 + 34 * x ^ 2 - 64 * x + 50)) * h5_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_left h2_ne0)
      have hfrob2 := congrArg (· ^ (5 ^ h)) hy_rel
      rw [mul_pow, h2x_frob x, aeval_pow_five_pow hcard, aeval_pow_five_pow hcard] at hfrob2
      set y := x ^ (5 ^ h)
      have hclear : g ^ 4 * aeval y (polyOfList cs47F2) -
          x ^ 5 * (g ^ 4 * aeval y (polyOfList cs47G2)) = 0 := by
        linear_combination -g ^ 4 * hfrob2
      have hpoly_zero : aeval x (C 4 * polyOfList cs47Fac5e * polyOfList cs47Fac5f *
          polyOfList cs47Fac5g * polyOfList cs47Fac5h) = 0 := by
        rw [← poly47Third_elim_factor]
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
        have hfg_f : aeval y (polyOfList cs47F2) * g ^ 4 =
            f ^ 4 + 3 * f ^ 3 * g + 4 * f ^ 2 * g ^ 2 + 2 * f * g ^ 3 + 2 * g ^ 4 := by
          rw [aeval_cs47F2_eq]
          calc (y ^ 4 + 3 * y ^ 3 + 4 * y ^ 2 + 2 * y + 2) * g ^ 4
              = (y * g) ^ 4 + 3 * (y * g) ^ 3 * g + 4 * (y * g) ^ 2 * g ^ 2 +
                  2 * (y * g) * g ^ 3 + 2 * g ^ 4 := by ring
            _ = _ := by rw [hy_rel]
        have hfg_g : aeval y (polyOfList cs47G2) * g ^ 4 =
            f ^ 3 * g + 3 * f ^ 2 * g ^ 2 + 4 * f * g ^ 3 + 2 * g ^ 4 := by
          rw [aeval_cs47G2_eq]
          calc (y ^ 3 + 3 * y ^ 2 + 4 * y + 2) * g ^ 4
              = (y * g) ^ 3 * g + 3 * (y * g) ^ 2 * g ^ 2 +
                  4 * (y * g) * g ^ 3 + 2 * g ^ 4 := by ring
            _ = _ := by rw [hy_rel]
        linear_combination hclear - hfg_f + x ^ 5 * hfg_g
      simp only [map_mul, map_ofNat] at hpoly_zero
      have hfe := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5e_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hff := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5f_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hfg := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5g_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      have hfh := aeval_ne_zero_of_not_natDegree_dvd poly47Fac5h_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd5) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | hh0
      · rcases mul_eq_zero.mp h1 with h2 | hg0
        · rcases mul_eq_zero.mp h2 with h3 | hf0
          · rcases mul_eq_zero.mp h3 with h40 | he0
            · exact absurd h40 h4_ne0
            · exact hfe he0
          · exact hff hf0
        · exact hfg hg0
      · exact hfh hh0

end ThirdClass47

/-! ### Fourth Class of Optimal Quinary Cyclic Codes (Lemma 4.8 and Theorem 4.9) -/

section FourthClass49

/-- Lemma 4.8: for odd `m ≥ 1` and `t = 5 ^ ((m + 1) / 2) - 3`, the `5`-cyclotomic coset `C_t`
modulo `5 ^ m - 1` has cardinality `m`. -/
theorem lemma_4_8_coset_t {m : ℕ} (hm : Odd m) :
    #(cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ ((m + 1) / 2) - 3 : ℕ) : ZMod (5 ^ m - 1)))) = m := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    exact lemma_2_2_card_cyclotomicCoset_of_lt Nat.prime_five le_rfl
      (by norm_num) (by decide) (by decide)
  · have hm3 : 3 ≤ m := by
      rcases hm with ⟨k, rfl⟩
      omega
    set r := (m - 1) / 2
    have hr1 : 1 ≤ r := by omega
    have hm_eq : m = 2 * r + 1 := by
      rcases hm with ⟨k, rfl⟩
      omega
    have hh_eq : (m + 1) / 2 = r + 1 := by omega
    have h5r_ge5 : 5 ≤ 5 ^ r := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
    have h5h_ge25 : 25 ≤ 5 ^ ((m + 1) / 2) := by
      have : 5 ^ 2 ≤ 5 ^ ((m + 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    set t := 5 ^ ((m + 1) / 2) - 3
    have ht1 : 1 ≤ t := by omega
    have h5h_le : 5 ^ ((m + 1) / 2) ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5m1_le : 5 ^ (m - 1) * 5 ≤ 5 ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h5m1_ge25 : 25 ≤ 5 ^ (m - 1) := by
      have : 5 ^ 2 ≤ 5 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    have ht2 : t ≤ 5 ^ m - 2 := by omega
    refine lemma_2_2_card_cyclotomicCoset_of_not_dvd Nat.prime_five (by omega) ht1 ht2
      fun i hi him hdvd ↦ ?_
    have hP_pos : 0 < 5 ^ m - 1 := by omega
    have hg1_pos : 0 < Nat.gcd t (5 ^ m - 1) := Nat.gcd_pos_of_pos_right _ hP_pos
    have hg2_pos : 0 < Nat.gcd (5 ^ i - 1) (5 ^ m - 1) := Nat.gcd_pos_of_pos_right _ hP_pos
    have hprod_pos : 0 < Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) :=
      Nat.mul_pos hg1_pos hg2_pos
    have hg1_le : Nat.gcd t (5 ^ m - 1) ≤ t := Nat.gcd_le_left _ ht1
    have hg_le_r : Nat.gcd i m ≤ r := gcd_dvd_half_pred_of_odd hm hi him
    have hg2_le : Nat.gcd (5 ^ i - 1) (5 ^ m - 1) ≤ 5 ^ r - 1 := by
      rw [lemma_2_1_gcd_pow_sub_one 5 i m]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hg_le_r) 1
    have hprod_lt : Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) < 5 ^ m - 1 := by
      have hmul_le : Nat.gcd t (5 ^ m - 1) * Nat.gcd (5 ^ i - 1) (5 ^ m - 1) ≤
          (5 * 5 ^ r - 3) * (5 ^ r - 1) := by
        have ht_r : t = 5 * 5 ^ r - 3 := by
          dsimp only [t]
          rw [hh_eq, pow_succ']
        rw [← ht_r]
        exact Nat.mul_le_mul hg1_le hg2_le
      have hstrict : (5 * 5 ^ r - 3) * (5 ^ r - 1) < 5 ^ m - 1 := by
        have h5m_eq : 5 ^ m = 5 * (5 ^ r) ^ 2 := by
          rw [hm_eq, pow_add, pow_one, mul_comm 2 r, pow_mul, mul_comm _ 5]
        have h5m_z : (5 : ℤ) ^ m = 5 * ((5 : ℤ) ^ r) ^ 2 := by exact_mod_cast h5m_eq
        have h5r_z : (5 : ℤ) ≤ (5 : ℤ) ^ r := by exact_mod_cast h5r_ge5
        zify [show 1 ≤ 5 ^ r by omega, show 3 ≤ 5 * 5 ^ r by omega, show 1 ≤ 5 ^ m by omega]
        rw [h5m_z]
        nlinarith
      exact lt_of_le_of_lt hmul_le hstrict
    exact Nat.not_dvd_of_pos_of_lt hprod_pos hprod_lt hdvd

private abbrev cs49N : List (ZMod 5) := [0, 0, 0, 2, 0, 1]
private abbrev cs49G1 : List (ZMod 5) := [4, 3, 1]
private abbrev cs49Fac7a : List (ZMod 5) := [4, 3, 0, 0, 1, 0, 2, 1]
private abbrev cs49Fac7b : List (ZMod 5) := [3, 2, 4, 3, 4, 3, 4, 1]

private lemma poly49First_elim_factor :
    let f1 := polyOfList cs49N
    let g1 := polyOfList cs49G1
    (f1 ^ 5 + C 2 * f1 ^ 3 * g1 ^ 2) -
      X ^ 5 * (f1 ^ 2 * g1 ^ 3 + C 3 * f1 * g1 ^ 4 + C 4 * g1 ^ 5) =
      X ^ 5 * (X + C 3) ^ 5 * (X + C 4) *
        polyOfList cs49Fac7a * polyOfList cs49Fac7b := by
  have hlist :
      zpSub
        (zpAdd (zpPow cs49N 5) (zpMul [2] (zpMul (zpPow cs49N 3) (zpPow cs49G1 2))))
        (zpMul [0, 0, 0, 0, 0, 1]
          (zpAdd (zpMul (zpPow cs49N 2) (zpPow cs49G1 3))
            (zpAdd (zpMul [3] (zpMul cs49N (zpPow cs49G1 4)))
              (zpMul [4] (zpPow cs49G1 5))))) =
      zpMul [0, 0, 0, 0, 0, 1]
        (zpMul (zpPow [3, 1] 5) (zpMul [4, 1] (zpMul cs49Fac7a cs49Fac7b))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx5 : polyOfList (p := 5) [0, 0, 0, 0, 0, 1] = X ^ 5 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have hx3 : polyOfList (p := 5) [3, 1] = X + C 3 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hx4 : polyOfList (p := 5) [4, 1] = X + C 4 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hc2 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have hc3 : polyOfList (p := 5) [3] = C 3 := by simp [polyOfList_cons, polyOfList_nil]
  have hc4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx5, hx3, hx4, hc2, hc3, hc4] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly49Fac7a_irr : Irreducible (polyOfList cs49Fac7a) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly49Fac7b_irr : Irreducible (polyOfList cs49Fac7b) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private abbrev cs49G2 : List (ZMod 5) := [4, 2, 1]
private abbrev cs49Fac7c : List (ZMod 5) := [2, 2, 1, 3, 1, 3, 1, 1]
private abbrev cs49Fac7d : List (ZMod 5) := [1, 3, 0, 0, 4, 0, 3, 1]

private lemma poly49Third_elim_factor :
    let n2 := polyOfList cs49N
    let g2 := polyOfList cs49G2
    (n2 ^ 5 + C 2 * n2 ^ 3 * g2 ^ 2) -
      X ^ 5 * (n2 ^ 2 * g2 ^ 3 + C 2 * n2 * g2 ^ 4 + C 4 * g2 ^ 5) =
      X ^ 5 * (X + C 1) * (X + C 2) ^ 5 *
        polyOfList cs49Fac7c * polyOfList cs49Fac7d := by
  have hlist :
      zpSub
        (zpAdd (zpPow cs49N 5) (zpMul [2] (zpMul (zpPow cs49N 3) (zpPow cs49G2 2))))
        (zpMul [0, 0, 0, 0, 0, 1]
          (zpAdd (zpMul (zpPow cs49N 2) (zpPow cs49G2 3))
            (zpAdd (zpMul [2] (zpMul cs49N (zpPow cs49G2 4)))
              (zpMul [4] (zpPow cs49G2 5))))) =
      zpMul [0, 0, 0, 0, 0, 1]
        (zpMul [1, 1] (zpMul (zpPow [2, 1] 5) (zpMul cs49Fac7c cs49Fac7d))) := by
    decide
  have hpoly := congrArg polyOfList hlist
  simp only [polyOfList_sub, polyOfList_add, polyOfList_mul, polyOfList_pow] at hpoly
  have hx5 : polyOfList (p := 5) [0, 0, 0, 0, 0, 1] = X ^ 5 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_zero, map_one]; ring
  have hx1 : polyOfList (p := 5) [1, 1] = X + C 1 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hx2 : polyOfList (p := 5) [2, 1] = X + C 2 := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one]; ring
  have hc2 : polyOfList (p := 5) [2] = C 2 := by simp [polyOfList_cons, polyOfList_nil]
  have hc4 : polyOfList (p := 5) [4] = C 4 := by simp [polyOfList_cons, polyOfList_nil]
  rw [hx5, hx1, hx2, hc2, hc4] at hpoly
  simpa only [add_assoc, mul_assoc] using hpoly

private lemma poly49Fac7c_irr : Irreducible (polyOfList cs49Fac7c) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma poly49Fac7d_irr : Irreducible (polyOfList cs49Fac7d) :=
  irreducible_polyOfList5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private lemma aeval_cs49N_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs49N) = z ^ 5 + 2 * z ^ 3 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

private lemma aeval_cs49G1_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs49G1) = z ^ 2 + 3 * z + 4 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

private lemma aeval_cs49G2_eq {E : Type*} [Field E] [Algebra (ZMod 5) E] (z : E) :
    aeval z (polyOfList cs49G2) = z ^ 2 + 2 * z + 4 := by
  simp only [polyOfList_cons, polyOfList_nil, map_add, map_mul, map_zero, map_one, map_ofNat,
    aeval_X]
  ring

/-- Theorem 4.9 (Fourth class): for odd `m ≥ 1` with `Nat.Coprime 7 m` and
`t = 5 ^ ((m + 1) / 2) - 3`, the quinary cyclic code `C_5(0, s, t)` (`s = (5 ^ m + 1) / 2`)
has parameters `[5 ^ m - 1, 5 ^ m - 2 * m - 2, 4]` and is distance-optimal. -/
theorem theorem_4_9_optimal_code {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m : ℕ} (hm : Odd m) (hcop7 : Nat.Coprime 7 m)
    (hcard : Fintype.card E = 5 ^ m) {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1)) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let t : ℕ := 5 ^ ((m + 1) / 2) - 3
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, (t : ZMod (5 ^ m - 1))}
    Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  classical
  intro _ s t code
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have ht_eq2 : (t : ZMod (5 ^ 1 - 1)) = ((2 : ℕ) : ZMod (5 ^ 1 - 1)) := by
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
    exact hiff.mpr (c123_card_five_t_one_or_two (by simpa using hcard) 2 (Or.inr rfl))
  · have hm_pos : 1 ≤ m := hm.pos
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨k, rfl⟩
      omega
    set h := (m + 1) / 2
    have h5h_ge25 : 25 ≤ 5 ^ h := by
      have : 5 ^ 2 ≤ 5 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    have h5h_mod4 : 5 ^ h % 4 = 1 := five_pow_mod_four h
    have ht_mod2 : t % 4 = 2 := by
      dsimp only [t]
      change (5 ^ h - 3) % 4 = 2
      omega
    have ht_even : Even t := ⟨t / 2, by omega⟩
    have ht_not_cs : (t : ZMod (5 ^ m - 1)) ∉
        cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)) :=
      lemma_4_1_not_mem_coset_s hm_pos (Or.inl ht_even)
    have hct_card : #(cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1))) = m :=
      lemma_4_8_coset_t hm
    have hiff := theorem_4_2_quinary_optimal_iff hm_pos hcard hβ (Or.inr (Or.inl ht_mod2))
      ht_not_cs hct_card
    dsimp only at hiff
    have hcode_eq : code = cyclicCodeOfZeroSet (p := 5) β
        {0, (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)), (t : ZMod (5 ^ m - 1))} := rfl
    rw [hcode_eq]
    refine hiff.mpr ?_
    have _ : CharP E 5 := charP_five_of_card_five_pow hcard
    have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
    have h2_ne0 : (2 : E) ≠ 0 := two_ne_zero_of_ge_five (p := 5) le_rfl
    have h3_frob : (3 : E) ^ (5 ^ h) = 3 := by
      simpa only [aeval_C, map_ofNat] using aeval_pow_five_pow hcard h (C 3) (1 : E)
    have h2x_frob : ∀ z : E, (z ^ (5 ^ h)) ^ (5 ^ h) = z ^ 5 :=
      pow_twice_half_succ_eq_pow_five hm hcard
    have hndvd7 : ¬ 7 ∣ Module.finrank (ZMod 5) E :=
      not_dvd_finrank_of_coprime hcard (by omega) hcop7
    have hq2 : quadraticChar E (2 : E) = -1 := by
      rw [quadraticChar_two_eq hcard]
      exact ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hm)
    have ht3 : t + 3 = 5 ^ h := by
      dsimp only [t]
      change 5 ^ h - 3 + 3 = 5 ^ h
      omega
    have helim_plus : ∀ x : E, x ≠ 0 → x ≠ 1 → quadraticChar E x = 1 →
        x ^ t + (x + 3) ^ t + 3 = 0 → False := by
      intro x hx0 hx1 hqx heq
      have hmul := congrArg (· * (x ^ 3 * (x + 3) ^ 3)) heq
      simp only [zero_mul] at hmul
      have hx_term : x ^ t * (x ^ 3 * (x + 3) ^ 3) = x ^ (5 ^ h) * (x + 3) ^ 3 := by
        rw [← mul_assoc, ← pow_add, ht3]
      have hx3_term : (x + 3) ^ t * (x ^ 3 * (x + 3) ^ 3) = x ^ 3 * (x + 3) ^ (5 ^ h) := by
        rw [mul_left_comm, ← pow_add, ht3]
      have hstep : x ^ (5 ^ h) * (x + 3) ^ 3 + x ^ 3 * (x + 3) ^ (5 ^ h) +
          3 * x ^ 3 * (x + 3) ^ 3 = 0 := by
        linear_combination hmul - hx_term - hx3_term
      rw [add_pow_char_pow, h3_frob] at hstep
      set f := aeval x (polyOfList cs49N)
      set g := aeval x (polyOfList cs49G1)
      have hx4_ne0 : x + 4 ≠ 0 := fun h0 ↦ hx1 (by linear_combination h0 - h5_zero)
      have hy_rel : x ^ (5 ^ h) * g = f := by
        have hmul_fac : 2 * (x + 4) * (x ^ (5 ^ h) * g - f) = 0 := by
          dsimp only [f, g]
          rw [aeval_cs49G1_eq, aeval_cs49N_eq]
          linear_combination hstep +
            ((x ^ 2 + x + 1) * x ^ (5 ^ h) -
              (x ^ 6 + 7 * x ^ 5 + 17 * x ^ 4 + 20 * x ^ 3)) * h5_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_fac).resolve_left (mul_ne_zero h2_ne0 hx4_ne0))
      have hfrob2 := congrArg (· ^ (5 ^ h)) hy_rel
      rw [mul_pow, h2x_frob x, aeval_pow_five_pow hcard, aeval_pow_five_pow hcard] at hfrob2
      set y := x ^ (5 ^ h)
      have hclear : g ^ 5 * aeval y (polyOfList cs49N) -
          x ^ 5 * (g ^ 5 * aeval y (polyOfList cs49G1)) = 0 := by
        linear_combination -g ^ 5 * hfrob2
      have hpoly_zero : aeval x (X ^ 5 * (X + C 3) ^ 5 * (X + C 4) *
          polyOfList cs49Fac7a * polyOfList cs49Fac7b) = 0 := by
        rw [← poly49First_elim_factor]
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
        have hfg_n : aeval y (polyOfList cs49N) * g ^ 5 = f ^ 5 + 2 * f ^ 3 * g ^ 2 := by
          rw [aeval_cs49N_eq]
          calc (y ^ 5 + 2 * y ^ 3) * g ^ 5
              = (y * g) ^ 5 + 2 * (y * g) ^ 3 * g ^ 2 := by ring
            _ = _ := by rw [hy_rel]
        have hfg_g : aeval y (polyOfList cs49G1) * g ^ 5 =
            f ^ 2 * g ^ 3 + 3 * f * g ^ 4 + 4 * g ^ 5 := by
          rw [aeval_cs49G1_eq]
          calc (y ^ 2 + 3 * y + 4) * g ^ 5
              = (y * g) ^ 2 * g ^ 3 + 3 * (y * g) * g ^ 4 + 4 * g ^ 5 := by ring
            _ = _ := by rw [hy_rel]
        linear_combination hclear - hfg_n + x ^ 5 * hfg_g
      simp only [map_mul, map_pow, map_add, aeval_X, map_ofNat] at hpoly_zero
      have hfa := aeval_ne_zero_of_not_natDegree_dvd poly49Fac7a_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd7) x
      have hfb := aeval_ne_zero_of_not_natDegree_dvd poly49Fac7b_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd7) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | hb0
      · rcases mul_eq_zero.mp h1 with h2 | ha0
        · rcases mul_eq_zero.mp h2 with h3 | hx4_0
          · rcases mul_eq_zero.mp h3 with hx5_0 | hx3_pow
            · exact hx0 (eq_zero_of_pow_eq_zero hx5_0)
            · have hx3 : x + 3 = 0 := eq_zero_of_pow_eq_zero hx3_pow
              have hx_2 : x = 2 := by linear_combination hx3 - h5_zero
              rw [hx_2, hq2] at hqx
              omega
          · exact hx4_ne0 hx4_0
        · exact hfa ha0
      · exact hfb hb0
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hqx _ heq
      simp only [ht_even.neg_pow, one_pow, one_mul] at heq
      by_contra hx1
      exact helim_plus x hx0 hx1 hqx heq
    · intro x hx0 hqx hqx3 heq
      have hx1 : x ≠ 1 := by
        intro h1
        rw [h1] at hqx3
        have h4 : (1 + 3 : E) = -1 := by linear_combination h5_zero
        rw [h4, quadraticChar_neg_one_of_card_five_pow hcard] at hqx3
        omega
      exact helim_plus x hx0 hx1 hqx heq
    · intro x hx0 hqx hxm3 heq
      simp only [ht_even.neg_pow, one_pow, one_mul] at heq
      have hxm3_ne0 : x - 3 ≠ 0 := quadraticChar_eq_zero_iff.not.mp (by rw [hxm3]; decide)
      have hx1_ne0 : x + 1 ≠ 0 := fun h0 ↦ by
        have hx_neg1 : x = -1 := by linear_combination h0
        rw [hx_neg1, quadraticChar_neg_one_of_card_five_pow hcard] at hqx
        omega
      have hmul := congrArg (· * (x ^ 3 * (x - 3) ^ 3)) heq
      simp only [zero_mul] at hmul
      have hx_term : x ^ t * (x ^ 3 * (x - 3) ^ 3) = x ^ (5 ^ h) * (x - 3) ^ 3 := by
        rw [← mul_assoc, ← pow_add, ht3]
      have hxm3_term : (x - 3) ^ t * (x ^ 3 * (x - 3) ^ 3) = x ^ 3 * (x - 3) ^ (5 ^ h) := by
        rw [mul_left_comm, ← pow_add, ht3]
      have hstep : x ^ (5 ^ h) * (x - 3) ^ 3 + x ^ 3 * (x - 3) ^ (5 ^ h) +
          3 * x ^ 3 * (x - 3) ^ 3 = 0 := by
        linear_combination hmul - hx_term - hxm3_term
      rw [sub_pow_char_pow, h3_frob] at hstep
      set f := aeval x (polyOfList cs49N)
      set g := aeval x (polyOfList cs49G2)
      have hy_rel : x ^ (5 ^ h) * g = f := by
        have hmul_fac : 2 * (x + 1) * (x ^ (5 ^ h) * g - f) = 0 := by
          dsimp only [f, g]
          rw [aeval_cs49G2_eq, aeval_cs49N_eq]
          linear_combination hstep +
            ((3 * x ^ 2 - 3 * x + 7) * x ^ (5 ^ h) -
              (x ^ 6 - 5 * x ^ 5 + 17 * x ^ 4 - 16 * x ^ 3)) * h5_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_fac).resolve_left (mul_ne_zero h2_ne0 hx1_ne0))
      have hfrob2 := congrArg (· ^ (5 ^ h)) hy_rel
      rw [mul_pow, h2x_frob x, aeval_pow_five_pow hcard, aeval_pow_five_pow hcard] at hfrob2
      set y := x ^ (5 ^ h)
      have hclear : g ^ 5 * aeval y (polyOfList cs49N) -
          x ^ 5 * (g ^ 5 * aeval y (polyOfList cs49G2)) = 0 := by
        linear_combination -g ^ 5 * hfrob2
      have hpoly_zero : aeval x (X ^ 5 * (X + C 1) * (X + C 2) ^ 5 *
          polyOfList cs49Fac7c * polyOfList cs49Fac7d) = 0 := by
        rw [← poly49Third_elim_factor]
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
        have hfg_n : aeval y (polyOfList cs49N) * g ^ 5 = f ^ 5 + 2 * f ^ 3 * g ^ 2 := by
          rw [aeval_cs49N_eq]
          calc (y ^ 5 + 2 * y ^ 3) * g ^ 5
              = (y * g) ^ 5 + 2 * (y * g) ^ 3 * g ^ 2 := by ring
            _ = _ := by rw [hy_rel]
        have hfg_g : aeval y (polyOfList cs49G2) * g ^ 5 =
            f ^ 2 * g ^ 3 + 2 * f * g ^ 4 + 4 * g ^ 5 := by
          rw [aeval_cs49G2_eq]
          calc (y ^ 2 + 2 * y + 4) * g ^ 5
              = (y * g) ^ 2 * g ^ 3 + 2 * (y * g) * g ^ 4 + 4 * g ^ 5 := by ring
            _ = _ := by rw [hy_rel]
        linear_combination hclear - hfg_n + x ^ 5 * hfg_g
      simp only [map_mul, map_pow, map_add, aeval_X, map_one, map_ofNat] at hpoly_zero
      have hfc := aeval_ne_zero_of_not_natDegree_dvd poly49Fac7c_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd7) x
      have hfd := aeval_ne_zero_of_not_natDegree_dvd poly49Fac7d_irr
        (by rw [(monic_and_natDegree_polyOfList _ (by decide)).2]; exact hndvd7) x
      rcases mul_eq_zero.mp hpoly_zero with h1 | hd0
      · rcases mul_eq_zero.mp h1 with h2 | hc0
        · rcases mul_eq_zero.mp h2 with h3 | hx2_pow
          · rcases mul_eq_zero.mp h3 with hx5_0 | hx1_0
            · exact hx0 (eq_zero_of_pow_eq_zero hx5_0)
            · exact hx1_ne0 hx1_0
          · have hx2 : x + 2 = 0 := eq_zero_of_pow_eq_zero hx2_pow
            exact hxm3_ne0 (by linear_combination hx2 - h5_zero)
        · exact hfc hc0
      · exact hfd hd0

end FourthClass49

/-! ### Remark 5: Invertibility of `s` and Code Equivalence -/

section Remark5

/-- Remark 5: for every `m ≥ 1`, `s = (5 ^ m + 1) / 2` satisfies `Nat.Coprime s (5 ^ m - 1)` and
`s * s ≡ 1 [MOD 5 ^ m - 1]` (so `s⁻¹ = s` in `ZMod (5 ^ m - 1)`), and whenever `t ≠ 0` and
`t ∉ C_s`, `C_5(0, s, t)` is Hamming-norm-preserving linearly equivalent to
`C_5(0, 1, t * s⁻¹)`. -/
theorem remark_5_quinary_s_inv_and_equivalence {E : Type*} [Field E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1))
    {t : ZMod (5 ^ m - 1)} (ht0 : t ≠ 0)
    (hts : t ∉ cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s_nat : ℕ := (5 ^ m + 1) / 2
    let s : ZMod (5 ^ m - 1) := (s_nat : ZMod (5 ^ m - 1))
    Nat.Coprime s_nat (5 ^ m - 1) ∧ s_nat * s_nat ≡ 1 [MOD 5 ^ m - 1] ∧
      ∃ e : (cyclicCodeOfZeroSet (p := 5) β {0, s, t}) ≃ₗ[ZMod 5]
          (cyclicCodeOfZeroSet (p := 5) β {0, 1, t * s⁻¹}),
        ∀ v, hammingNorm (e v).1 = hammingNorm v.1 := by
  intro _ s_nat s
  have hP5 : 5 ≤ 5 ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
  have hne0 : NeZero (5 ^ m - 1) := ⟨by omega⟩
  have _ : Fact (1 < 5 ^ m - 1) := ⟨by omega⟩
  have h5m4 : 5 ^ m % 4 = 1 := five_pow_mod_four m
  set k := 5 ^ m / 4
  have h5m_eq : 5 ^ m = 4 * k + 1 := by omega
  have hs_eq : s_nat = 2 * k + 1 := by dsimp only [s_nat]; omega
  have hpm_eq : 5 ^ m - 1 = 4 * k := by omega
  have hsq : s_nat * s_nat = (5 ^ m - 1) * (k + 1) + 1 := by
    rw [hs_eq, hpm_eq]
    ring
  have hcop_s : Nat.Coprime s_nat (5 ^ m - 1) := by
    refine Nat.coprime_of_dvd fun d hd_prime hd_s hd_pm ↦ ?_
    have hd1 : d ∣ 1 := by
      have h1 : d ∣ s_nat * s_nat := dvd_mul_of_dvd_left hd_s s_nat
      rw [hsq] at h1
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd_pm (k + 1))).mp h1
    exact hd_prime.not_dvd_one hd1
  have hmod_sq : s_nat * s_nat ≡ 1 [MOD 5 ^ m - 1] := by
    rw [hsq, Nat.ModEq, Nat.mul_add_mod_self_left]
  have hs_unit : IsUnit s := (ZMod.isUnit_iff_coprime s_nat (5 ^ m - 1)).mpr hcop_s
  have hs_ne0 : s ≠ 0 := hs_unit.ne_zero
  have hcop5 : Nat.Coprime 5 (5 ^ m - 1) := coprime_prime_pow_sub_one' Nat.prime_five hm
  have hcoset0 : cyclotomicCoset (5 ^ m - 1) 5 0 = {0} := by simp
  have h0s : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 s := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact hs_ne0 h1
  have h0t : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 t := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact ht0 h1
  have hst : s ∉ cyclotomicCoset (5 ^ m - 1) 5 t := fun h ↦
    hts ((ZMod.mem_cyclotomicCoset_comm hcop5).mp h)
  have hdisj1 : (({0, s, t} : Finset (ZMod (5 ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (5 ^ m - 1) 5 j := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h0s | exact h0t | exact hst | exact hts |
      (rw [hcoset0, Finset.mem_singleton]; assumption)
  have hts_inv_ne0 : t * s⁻¹ ≠ 0 := by
    intro h0
    have hmul : (t * s⁻¹) * s = 0 := by rw [h0, zero_mul]
    rw [mul_assoc, ZMod.inv_mul_of_unit _ hs_unit, mul_one] at hmul
    exact ht0 hmul
  have hts_inv_not_c1 : t * s⁻¹ ∉ cyclotomicCoset (5 ^ m - 1) 5 1 := by
    intro hmem
    obtain ⟨i, hi⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    have h1 : t = s * ((5 : ℕ) : ZMod (5 ^ m - 1)) ^ i := by
      calc t = (t * s⁻¹) * s := by rw [mul_assoc, ZMod.inv_mul_of_unit _ hs_unit, mul_one]
        _ = (1 * ((5 : ℕ) : ZMod (5 ^ m - 1)) ^ i) * s := by rw [hi]
        _ = s * ((5 : ℕ) : ZMod (5 ^ m - 1)) ^ i := by ring
    exact hts (ZMod.mem_cyclotomicCoset.mpr ⟨i, h1⟩)
  have h01 : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 1 := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact one_ne_zero h1
  have h0ti : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 (t * s⁻¹) := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact hts_inv_ne0 h1
  have h1ti : (1 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 (t * s⁻¹) := fun h ↦
    hts_inv_not_c1 ((ZMod.mem_cyclotomicCoset_comm hcop5).mp h)
  have hdisj2 : (({0, 1, t * s⁻¹} : Finset (ZMod (5 ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (5 ^ m - 1) 5 j := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h01 | exact h0ti | exact h1ti |
      exact hts_inv_not_c1 | (rw [hcoset0, Finset.mem_singleton]; first | exact one_ne_zero |
        exact hts_inv_ne0)
  exact ⟨hcop_s, hmod_sq, cyclicCode_equiv_mul_unit (by omega) hm hβ hs_unit hdisj1 hdisj2⟩

end Remark5

end Papers.arxiv_2509_09951
