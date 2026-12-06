module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha Jarali, Prasanna Poojary, Vadiraja
   Bhatta G. R, "Some more constructions of $n-$cycle permutation polynomials",
   arXiv:2506.21936v1, https://arxiv.org/abs/2506.21936. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21936.Preliminary
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Monomial and Trace-Perturbed Linearized $n$-Cycle Permutation Polynomials

This module formalizes the monomial $n$-cycle criteria, prime-power CRT enumeration, Kasami and
Gold power-function characterizations, and trace-perturbed linearized $n$-cycle criteria from
Section 3 of Varsha Jarali, Prasanna Poojary, and Vadiraja Bhatta G. R.,
*Some more constructions of $n$-cycle permutation polynomials* (`arXiv:2506.21936v1`):

1. **Monomial $n$-cycle criterion (`monomial_isCyclePermPoly_iff`,
   `monomial_isCyclePermPoly_iff_pow`)**: for a finite field $F$, $d > 0$, and $n > 0$, the
   monomial $X^d \in F[X]$ is an $n$-cycle permutation polynomial if and only if
   $d^n \equiv 1 \pmod{|F| - 1}$.
2. **CRT root factorization (`card_poly_root_zmod_eq_prod`)**: for $m > 0$ and
   $f \in \mathbb{Z}[X]$, the number of roots of $f$ in $\mathbb{Z}/m\mathbb{Z}$ factors over the
   prime-power components $p^{v_p(m)}$ ($p \mid m$).
3. **Monomial $n$-cycle enumeration and Mersenne primes
   (`card_units_zmod_two_pow_sub_one_pow_eq_one`, `card_monomial_isCyclePermPoly_eq`,
   `card_monomial_isCyclePermPoly_prime_eq`, `card_monomial_isCyclePermPoly_mersenne_eq`,
   `card_monomial_isCyclePermPoly_mersenne_prime_eq`)**: over $\mathbb{F}_{2^m}$ ($m > 0$, $n > 0$),
   the number of monomial $n$-cycle permutation polynomials $X^d$ ($1 \le d \le 2^m - 1$) equals
   $\prod_{p \mid 2^m - 1} \gcd(n, p^{v_p(2^m - 1) - 1}(p - 1))$, which simplifies to
   $n^t$ when $n$ is prime and to $\gcd(n, 2^m - 2)$ when $2^m - 1$ is a Mersenne prime.
4. **Kasami and Gold power functions (`kasami_isCyclePermPoly_iff`, `kasami_congr_one_iff`,
   `kasami_isCyclePermPoly_iff_dvd_of_coprime`, `gold_isCyclePermPoly_iff`,
   `gold_congr_one_iff`, `gold_isCyclePermPoly_iff_eq_one_of_coprime`)**: exact modular
   characterizations of $X^{2^{2k} - 2^k + 1}$ and $X^{2^k + 1}$ over $\mathbb{F}_{2^m}$, together
   with the equivalences $m \mid k$ and $m = 1$ when $\gcd(n, \varphi(2^m - 1)) = 1$.
5. **Trace-perturbed linearized polynomials (`linearized_add_trace_isCyclePermPoly_iff`,
   `linearized_add_linearizedTrace_isCyclePermPoly_iff`,
   `linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`)**: characterization of $n$-cycle
   permutation polynomials of the form $L(X) + \gamma h(\mathrm{Tr}_{E/K}(X))$ and
   $L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ over finite field extensions $E / K$ (using
   `tracePoly` from `Papers.arxiv_2506_21936.Preliminary`).

## Main declarations

- `Papers.arxiv_2506_21936.monomial_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.monomial_isCyclePermPoly_iff_pow`: monomial $n$-cycle criterion.
- `Papers.arxiv_2506_21936.card_poly_root_zmod_eq_prod`: CRT root-count factorization modulo $m$.
- `Papers.arxiv_2506_21936.card_units_zmod_two_pow_sub_one_pow_eq_one`,
  `Papers.arxiv_2506_21936.fintypeCard_units_zmod_two_pow_sub_one_pow_eq_one`,
  `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_eq`,
  `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_prime_eq`,
  `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_mersenne_eq`,
  `Papers.arxiv_2506_21936.card_monomial_isCyclePermPoly_mersenne_prime_eq`: repaired monomial
  $n$-cycle enumeration and Mersenne prime specialization.
- `Papers.arxiv_2506_21936.kasami_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.kasami_congr_one_iff`,
  `Papers.arxiv_2506_21936.kasami_isCyclePermPoly_iff_dvd_of_coprime`,
  `Papers.arxiv_2506_21936.gold_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.gold_congr_one_iff`,
  `Papers.arxiv_2506_21936.gold_isCyclePermPoly_iff_eq_one_of_coprime`: Kasami and Gold power
  function characterizations.
- `Papers.arxiv_2506_21936.linearized_add_trace_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.linearized_add_trace_isCyclePermPoly_iff_range`,
  `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_iff`,
  `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_iff_of_comm`,
  `Papers.arxiv_2506_21936.linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`: trace-
  perturbed linearized $n$-cycle theorems.

## Source correspondence

- `archive_format.tex` (`arXiv:2506.21936v1`, lines 223–308):
  - Lemma 3.1: `monomial_isCyclePermPoly_iff`, `monomial_isCyclePermPoly_iff_pow`.
  - Lemma 3.2: `card_poly_root_zmod_eq_prod`.
  - Proposition 3.2: `card_units_zmod_two_pow_sub_one_pow_eq_one`,
    `fintypeCard_units_zmod_two_pow_sub_one_pow_eq_one`,
    `card_monomial_isCyclePermPoly_eq`, `card_monomial_isCyclePermPoly_prime_eq`.
  - Remark 3.1: `card_monomial_isCyclePermPoly_mersenne_eq`,
    `card_monomial_isCyclePermPoly_mersenne_prime_eq`.
  - Proposition 3.3 (Kasami): `kasami_isCyclePermPoly_iff`, `kasami_congr_one_iff`,
    `kasami_isCyclePermPoly_iff_dvd_of_coprime`.
  - Proposition 3.4 (Gold): `gold_isCyclePermPoly_iff`, `gold_congr_one_iff`,
    `gold_isCyclePermPoly_iff_eq_one_of_coprime`.
  - Corollary 3.1 (Eqs. (27)–(29)): `linearized_add_trace_isCyclePermPoly_iff`,
    `linearized_add_trace_isCyclePermPoly_iff_range`.
  - Proposition 3.5 (Eq. (30)): `linearized_add_linearizedTrace_isCyclePermPoly_iff`,
    `linearized_add_linearizedTrace_isCyclePermPoly_iff_of_comm`,
    `linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`,
    `linearized_add_linearizedTrace_isCyclePermPoly_of_base_of_char_dvd`,
    `prop_p1_counterexample`, `prop_p1_literal_counterexample`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2506_21936

/-! ### 1. Monomial $n$-Cycle Criterion and CRT Root Factorization -/

section MonomialAndCRT

/-- Iterating evaluation of the monomial $X^d$ $k$ times yields $x \mapsto x^{d^k}$. -/
theorem eval_X_pow_iterate {R : Type*} [CommSemiring R] (d k : ℕ) (x : R) :
    (fun y : R ↦ (X ^ d : R[X]).eval y)^[k] x = x ^ d ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, eval_pow, eval_X, ← pow_mul, pow_succ]

/-- Over a finite field $F$, for $d > 0$ and $n > 0$, the monomial $X^d \in F[X]$ is an
$n$-cycle permutation polynomial if and only if $d^n \equiv 1 \pmod{|F| - 1}$. -/
theorem monomial_isCyclePermPoly_iff {F : Type*} [Field F] [Finite F] {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) :
    IsCyclePermPoly (X ^ d : F[X]) n ↔ d ^ n ≡ 1 [MOD Nat.card F - 1] := by
  let _ := Fintype.ofFinite F
  rw [isCyclePermPoly_iff, and_iff_right hn]
  simp_rw [eval_X_pow_iterate]
  have hdn_pos : 0 < d ^ n := Nat.pow_pos hd
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_unit : g ^ d ^ n = g := Units.ext (by simpa using hx g)
    have hg_sub : g ^ (d ^ n - 1) = 1 := by
      apply mul_right_cancel (b := g)
      rw [← pow_succ, Nat.sub_add_cancel hdn_pos, hg_unit, one_mul]
    have hord_dvd : orderOf g ∣ d ^ n - 1 := orderOf_dvd_of_pow_eq_one hg_sub
    have heqv : Fˣ ≃ Subgroup.zpowers g :=
      ⟨fun u ↦ ⟨u, hg u⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hord_eq : orderOf g = Nat.card F - 1 := by
      rw [← Nat.card_zpowers, ← Nat.card_congr heqv, Nat.card_units]
    rw [hord_eq] at hord_dvd
    exact (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hdn_pos)).mpr hord_dvd
  · intro hmod x
    obtain ⟨k, hk⟩ := (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hdn_pos)).mp hmod
    have hdn_eq : d ^ n = (Nat.card F - 1) * k + 1 := by omega
    by_cases hx0 : x = 0
    · subst hx0
      rw [hdn_eq, zero_pow (Nat.succ_ne_zero _)]
    · rw [hdn_eq, pow_add, pow_one, pow_mul, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one x hx0, one_pow, one_mul]

/-- Specialization of `monomial_isCyclePermPoly_iff` to a finite field of cardinality $q^m$. -/
theorem monomial_isCyclePermPoly_iff_pow {F : Type*} [Field F] [Finite F] {q m d n : ℕ}
    (hcard : Nat.card F = q ^ m) (hd : 0 < d) (hn : 0 < n) :
    IsCyclePermPoly (X ^ d : F[X]) n ↔ d ^ n ≡ 1 [MOD q ^ m - 1] := by
  rw [monomial_isCyclePermPoly_iff hd hn, hcard]

/-- Chinese remainder theorem factorization for the number of roots of $f \in \mathbb{Z}[X]$ in
$\mathbb{Z}/m\mathbb{Z}$ ($m > 0$) across prime-power factors $p^{v_p(m)}$. -/
theorem card_poly_root_zmod_eq_prod {m : ℕ} (hm : 0 < m) (f : ℤ[X]) :
    Nat.card {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).eval x = 0} =
      ∏ p ∈ m.primeFactors,
        Nat.card {x : ZMod (p ^ m.factorization p) //
          (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval x = 0} := by
  let e : ZMod m ≃+* Π p : m.primeFactors, ZMod (p ^ m.factorization p) :=
    ZMod.equivPi m hm.ne'
  have heval : ∀ (p : m.primeFactors) (x : ZMod m),
      (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval (e x p) =
        e ((f.map (Int.castRingHom (ZMod m))).eval x) p := by
    intro p x
    induction f using Polynomial.induction_on' with
    | add q r hq hr => simp only [Polynomial.map_add, eval_add, map_add, Pi.add_apply, hq, hr]
    | monomial i a =>
      simp only [Polynomial.map_monomial, eval_monomial, eq_intCast, map_mul, map_pow,
        map_intCast, Pi.mul_apply, Pi.pow_apply, Pi.intCast_apply]
  have hiff : ∀ x : ZMod m,
      (f.map (Int.castRingHom (ZMod m))).eval x = 0 ↔
        ∀ p : m.primeFactors,
          (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval (e x p) = 0 := by
    intro x
    rw [← e.map_eq_zero_iff, funext_iff]
    refine forall_congr' fun p ↦ ?_
    rw [heval p x, Pi.zero_apply]
  let eqv : {x : ZMod m // (f.map (Int.castRingHom (ZMod m))).eval x = 0} ≃
      Π p : m.primeFactors,
        {x : ZMod (p ^ m.factorization p) //
          (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval x = 0} :=
    { toFun := fun ⟨x, hx⟩ p ↦ ⟨e x p, (hiff x).mp hx p⟩
      invFun := fun y ↦ ⟨e.symm (fun p ↦ (y p).1), (hiff _).mpr fun p ↦ by
        have hpy : e (e.symm (fun q ↦ (y q).1)) p = (y p).1 :=
          congrFun (e.apply_symm_apply (fun q ↦ (y q).1)) p
        rw [hpy]
        exact (y p).2⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y ↦ funext fun p ↦ Subtype.ext (by
        simp) }
  have hfin : ∀ p : m.primeFactors,
      Finite {x : ZMod (p ^ m.factorization p) //
        (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval x = 0} := by
    intro p
    have : NeZero (p.1 ^ m.factorization p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    infer_instance
  rw [Nat.card_congr eqv, Nat.card_pi,
    Finset.prod_coe_sort m.primeFactors (fun p ↦
      Nat.card {x : ZMod (p ^ m.factorization p) //
        (f.map (Int.castRingHom (ZMod (p ^ m.factorization p)))).eval x = 0})]

end MonomialAndCRT

/-! ### 2. Monomial $n$-Cycle Enumeration and Mersenne Prime Specialization -/

section MonomialEnumeration

private lemma odd_two_pow_sub_one {m : ℕ} (hm : 0 < m) : Odd (2 ^ m - 1) := by
  have hk : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by decide)
  refine ⟨2 ^ (m - 1) - 1, ?_⟩
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm_eq, pow_succ']
  omega

private lemma two_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : 2 ^ m - 1 ≠ 0 := by
  have h2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
  omega

private lemma card_units_zmod_prime_pow_pow_eq_one {p α : ℕ} (n : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hα : 1 ≤ α) :
    Nat.card {u : (ZMod (p ^ α))ˣ // u ^ n = 1} = Nat.gcd n (p ^ (α - 1) * (p - 1)) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hcyc : IsCyclic (ZMod (p ^ α))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 α
  let eqv : {u : (ZMod (p ^ α))ˣ // u ^ n = 1} ≃
      (powMonoidHom n : (ZMod (p ^ α))ˣ →* (ZMod (p ^ α))ˣ).ker :=
    Equiv.refl _
  rw [Nat.card_congr eqv, IsCyclic.card_powMonoidHom_ker, Nat.gcd_comm,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hα, mul_comm]

/-- Number of solutions $u \in (\mathbb{Z}/(2^m - 1)\mathbb{Z})^\times$ to $u^n = 1$ ($m > 0$). -/
theorem card_units_zmod_two_pow_sub_one_pow_eq_one {m n : ℕ} (hm : 0 < m) :
    Nat.card {u : (ZMod (2 ^ m - 1))ˣ // u ^ n = 1} =
      ∏ p ∈ (2 ^ m - 1).primeFactors,
        Nat.gcd n (p ^ ((2 ^ m - 1).factorization p - 1) * (p - 1)) := by
  set N := 2 ^ m - 1
  have hN0 : N ≠ 0 := two_pow_sub_one_ne_zero hm
  have hN_odd : Odd N := odd_two_pow_sub_one hm
  let e : (ZMod N)ˣ ≃* Π p : N.primeFactors, (ZMod (p ^ N.factorization p))ˣ :=
    (Units.mapEquiv (ZMod.equivPi N hN0).toMulEquiv).trans MulEquiv.piUnits
  have hiff : ∀ u : (ZMod N)ˣ, u ^ n = 1 ↔ ∀ p : N.primeFactors, (e u p) ^ n = 1 := by
    intro u
    rw [← e.map_eq_one_iff, map_pow, funext_iff]
    rfl
  let eqv : {u : (ZMod N)ˣ // u ^ n = 1} ≃
      Π p : N.primeFactors, {v : (ZMod (p ^ N.factorization p))ˣ // v ^ n = 1} :=
    { toFun := fun ⟨u, hu⟩ p ↦ ⟨e u p, (hiff u).mp hu p⟩
      invFun := fun y ↦ ⟨e.symm (fun p ↦ (y p).1), (hiff _).mpr fun p ↦ by
        have hpy : e (e.symm (fun q ↦ (y q).1)) p = (y p).1 :=
          congrFun (e.apply_symm_apply (fun q ↦ (y q).1)) p
        rw [hpy]
        exact (y p).2⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.symm_apply_apply u)
      right_inv := fun y ↦ funext fun p ↦ Subtype.ext (by
        simp) }
  rw [Nat.card_congr eqv, Nat.card_pi,
    Finset.prod_coe_sort N.primeFactors (fun p ↦
      Nat.card {v : (ZMod (p ^ N.factorization p))ˣ // v ^ n = 1})]
  refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := (hN_odd.of_dvd_nat hdvd).ne_two_of_dvd_nat dvd_rfl
  have hα : 1 ≤ N.factorization p := hp.factorization_pos_of_dvd hN0 hdvd
  exact card_units_zmod_prime_pow_pow_eq_one n hp hp2 hα

/-- `Fintype.card` form of `card_units_zmod_two_pow_sub_one_pow_eq_one`. -/
theorem fintypeCard_units_zmod_two_pow_sub_one_pow_eq_one {m n : ℕ} (hm : 0 < m)
    [NeZero (2 ^ m - 1)] :
    Fintype.card {u : (ZMod (2 ^ m - 1))ˣ // u ^ n = 1} =
      ∏ p ∈ (2 ^ m - 1).primeFactors,
        Nat.gcd n (p ^ ((2 ^ m - 1).factorization p - 1) * (p - 1)) := by
  rw [Fintype.card_eq_nat_card, card_units_zmod_two_pow_sub_one_pow_eq_one hm]

/-- Enumeration of monomial $n$-cycle permutation polynomials $X^d$ ($1 \le d \le 2^m - 1$) over
$\mathbb{F}_{2^m}$ ($m > 0$, $n > 0$). -/
theorem card_monomial_isCyclePermPoly_eq {F : Type*} [Field F] [Finite F] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcard : Nat.card F = 2 ^ m)
    [DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) n] :
    #{d ∈ Finset.Icc 1 (2 ^ m - 1) | IsCyclePermPoly (X ^ d : F[X]) n} =
      ∏ p ∈ (2 ^ m - 1).primeFactors,
        Nat.gcd n (p ^ ((2 ^ m - 1).factorization p - 1) * (p - 1)) := by
  set N := 2 ^ m - 1
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (two_pow_sub_one_ne_zero hm)
  have : NeZero N := ⟨hN_pos.ne'⟩
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  let unitOfPow : ∀ d : ℕ, d ^ n ≡ 1 [MOD N] → (ZMod N)ˣ := fun d hd ↦
    have hpow : (d : ZMod N) ^ n = 1 := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hd
      exact hd
    have hmul : (d : ZMod N) * (d : ZMod N) ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn, hpow]
    ⟨(d : ZMod N), (d : ZMod N) ^ (n - 1), hmul, by rw [mul_comm, hmul]⟩
  have unitOfPow_val : ∀ (d : ℕ) (hd : d ^ n ≡ 1 [MOD N]),
      ((unitOfPow d hd : (ZMod N)ˣ) : ZMod N) = d :=
    fun _ _ ↦ rfl
  let eqv : {d : ℕ // d ∈ (Finset.Icc 1 N).filter (fun d ↦ IsCyclePermPoly (X ^ d : F[X]) n)} ≃
      {u : (ZMod N)ˣ // u ^ n = 1} :=
    { toFun := fun ⟨d, hd_mem⟩ ↦
        have hd_icc := (Finset.mem_filter.mp hd_mem).1
        have hd_cyc := (Finset.mem_filter.mp hd_mem).2
        have hmod : d ^ n ≡ 1 [MOD N] :=
          (monomial_isCyclePermPoly_iff_pow hcard (Finset.mem_Icc.mp hd_icc).1 hn).mp hd_cyc
        have hpow : (d : ZMod N) ^ n = 1 := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hmod
          exact hmod
        ⟨unitOfPow d hmod, Units.ext (by simp [unitOfPow_val, hpow])⟩
      invFun := fun ⟨u, hu⟩ ↦
        let d := if N = 1 then 1 else u.1.val
        have hd_cast : (d : ZMod N) = u.1 := by
          by_cases hN1 : N = 1
          · let _ : Subsingleton (ZMod N) := by rw [hN1]; infer_instance
            exact Subsingleton.elim _ _
          · simp [d, hN1]
        have hd_mod : d ^ n ≡ 1 [MOD N] := by
          rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hd_cast,
            ← Units.val_pow_eq_pow_val, hu, Units.val_one]
        have hd_icc : d ∈ Finset.Icc 1 N := by
          rw [Finset.mem_Icc]
          by_cases hN1 : N = 1
          · simp [d, hN1]
          · have hu0 : u.1 ≠ 0 := by
              intro h0
              have hz : IsUnit (0 : ZMod N) := h0 ▸ u.isUnit
              have h01 : (0 : ZMod N) = 1 := by
                calc (0 : ZMod N) = (hz.unit : ZMod N) * (hz.unit⁻¹ : (ZMod N)ˣ) := by
                      rw [hz.unit_spec, zero_mul]
                  _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
              exact hN1 (ZMod.one_eq_zero_iff.mp h01.symm)
            have hval_pos : 0 < u.1.val := Nat.pos_of_ne_zero fun hv ↦ hu0 (by
              rw [← ZMod.natCast_zmod_val u.1, hv, Nat.cast_zero])
            simp only [d, hN1, ↓reduceIte]
            exact ⟨hval_pos, (ZMod.val_lt u.1).le⟩
        ⟨d, Finset.mem_filter.mpr ⟨hd_icc, (monomial_isCyclePermPoly_iff_pow hcard
          (Finset.mem_Icc.mp hd_icc).1 hn).mpr hd_mod⟩⟩
      left_inv := fun ⟨d, hd_mem⟩ ↦ by
        ext
        dsimp only
        have hd_icc := (Finset.mem_filter.mp hd_mem).1
        have hd_cyc := (Finset.mem_filter.mp hd_mem).2
        by_cases hN1 : N = 1
        · have hd1 : d = 1 := by
            have := Finset.mem_Icc.mp hd_icc
            omega
          simp [hN1, hd1]
        · have hd_lt : d < N := by
            have hle := (Finset.mem_Icc.mp hd_icc).2
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exfalso
              have hmod :=
                (monomial_isCyclePermPoly_iff_pow hcard (Finset.mem_Icc.mp hd_icc).1 hn).mp hd_cyc
              have h0 : (0 : ZMod N) = 1 := by
                have hcast : ((N ^ n : ℕ) : ZMod N) = (1 : ZMod N) := by
                  simpa using (ZMod.natCast_eq_natCast_iff (N ^ n) 1 N).mpr hmod
                simpa [zero_pow hn.ne'] using hcast
              exact hN1 (ZMod.one_eq_zero_iff.mp h0.symm)
            · exact hlt
          simp [hN1, unitOfPow_val, ZMod.val_natCast_of_lt hd_lt]
      right_inv := fun ⟨u, hu⟩ ↦ by
        ext
        dsimp only
        by_cases hN1 : N = 1
        · let _ : Subsingleton (ZMod N) := by rw [hN1]; infer_instance
          exact Subsingleton.elim _ _
        · simp [hN1, unitOfPow_val] }
  rw [Nat.card_congr eqv, card_units_zmod_two_pow_sub_one_pow_eq_one hm]

/-- Prime-$n$ specialization of `card_monomial_isCyclePermPoly_eq`: when $n$ is prime, the count
equals $n^t$, where $t$ is the number of prime factors $p \mid 2^m - 1$ such that $n \mid p - 1$
or ($p = n$ and $v_p(2^m - 1) \ge 2$). -/
theorem card_monomial_isCyclePermPoly_prime_eq {F : Type*} [Field F] [Finite F] {m n : ℕ}
    (hm : 0 < m) (hn : n.Prime) (hcard : Nat.card F = 2 ^ m)
    [DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) n]
    [DecidablePred fun p : ℕ ↦ n ∣ p - 1 ∨ (p = n ∧ 2 ≤ (2 ^ m - 1).factorization p)] :
    #{d ∈ Finset.Icc 1 (2 ^ m - 1) | IsCyclePermPoly (X ^ d : F[X]) n} =
      n ^ #{p ∈ (2 ^ m - 1).primeFactors |
        n ∣ p - 1 ∨ (p = n ∧ 2 ≤ (2 ^ m - 1).factorization p)} := by
  set N := 2 ^ m - 1
  have hN0 : N ≠ 0 := two_pow_sub_one_ne_zero hm
  rw [card_monomial_isCyclePermPoly_eq hm hn.pos hcard]
  have hterm : ∀ p ∈ N.primeFactors,
      Nat.gcd n (p ^ (N.factorization p - 1) * (p - 1)) =
        if n ∣ p - 1 ∨ (p = n ∧ 2 ≤ N.factorization p) then n else 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hα : 1 ≤ N.factorization p :=
      hp.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hdvd_iff : n ∣ p ^ (N.factorization p - 1) * (p - 1) ↔
        n ∣ p - 1 ∨ (p = n ∧ 2 ≤ N.factorization p) := by
      rw [hn.dvd_mul, or_comm]
      refine or_congr_right ⟨fun hdvd ↦ ?_, fun ⟨rfl, h2⟩ ↦ dvd_pow_self p (by omega)⟩
      have hsub_ne : N.factorization p - 1 ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hdvd
        exact hn.not_dvd_one hdvd
      exact ⟨((Nat.prime_dvd_prime_iff_eq hn hp).mp (hn.dvd_of_dvd_pow hdvd)).symm, by omega⟩
    split_ifs with hcond
    · exact Nat.gcd_eq_left (hdvd_iff.mpr hcond)
    · exact (hn.coprime_iff_not_dvd.mpr (mt hdvd_iff.mp hcond)).gcd_eq_one
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  convert rfl

/-- Mersenne prime case of `card_monomial_isCyclePermPoly_eq`: when $2^m - 1$ is prime, the
number of monomial $n$-cycle permutation polynomials over $\mathbb{F}_{2^m}$ equals
$\gcd(n, 2^m - 2)$. -/
theorem card_monomial_isCyclePermPoly_mersenne_eq {F : Type*} [Field F] [Finite F] {m n : ℕ}
    (hp : Nat.Prime (2 ^ m - 1)) (hn : 0 < n) (hcard : Nat.card F = 2 ^ m)
    [DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) n] :
    #{d ∈ Finset.Icc 1 (2 ^ m - 1) | IsCyclePermPoly (X ^ d : F[X]) n} =
      Nat.gcd n (2 ^ m - 2) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    exact hp.ne_zero rfl
  rw [card_monomial_isCyclePermPoly_eq hm hn hcard, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, Nat.sub_self, pow_zero, one_mul, Nat.sub_sub]

/-- Prime-$n$ dichotomy for Mersenne primes: when $2^m - 1$ is prime and $n$ is prime, the number
of monomial $n$-cycle permutation polynomials over $\mathbb{F}_{2^m}$ is $n$ if $n \mid 2^m - 2$
and $1$ otherwise. -/
theorem card_monomial_isCyclePermPoly_mersenne_prime_eq {F : Type*} [Field F] [Finite F]
    {m n : ℕ} (hp : Nat.Prime (2 ^ m - 1)) (hn : n.Prime) (hcard : Nat.card F = 2 ^ m)
    [DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) n] :
    #{d ∈ Finset.Icc 1 (2 ^ m - 1) | IsCyclePermPoly (X ^ d : F[X]) n} =
      if n ∣ 2 ^ m - 2 then n else 1 := by
  rw [card_monomial_isCyclePermPoly_mersenne_eq hp hn.pos hcard]
  split_ifs with h
  · exact Nat.gcd_eq_left h
  · exact (hn.coprime_iff_not_dvd.mpr h).gcd_eq_one

end MonomialEnumeration

/-! ### 3. Kasami and Gold Power Functions -/

section KasamiAndGold

private lemma pow_modEq_one_iff_modEq_one_of_coprime {d n N : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime n (Nat.totient N)) :
    d ^ n ≡ 1 [MOD N] ↔ d ≡ 1 [MOD N] := by
  refine ⟨fun hdn ↦ ?_, fun hd ↦ by simpa using hd.pow n⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at hdn
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hmul : (d : ZMod N) * (d : ZMod N) ^ (n - 1) = 1 := by
    rw [← pow_succ', hn_eq, hdn]
  let u : (ZMod N)ˣ := ⟨(d : ZMod N), (d : ZMod N) ^ (n - 1), hmul, by rw [mul_comm, hmul]⟩
  have hun : u ^ n = 1 := Units.ext (by simpa [u] using hdn)
  have hut : u ^ Nat.totient N = 1 := ZMod.pow_totient u
  have hord_dvd : orderOf u ∣ Nat.gcd n (Nat.totient N) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hun) (orderOf_dvd_of_pow_eq_one hut)
  rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord_dvd
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  simpa [u] using congrArg Units.val hord_dvd

/-- Characterization of when the Kasami power function $X^{2^{2k} - 2^k + 1}$ is an $n$-cycle
permutation polynomial over $\mathbb{F}_{2^m}$. -/
theorem kasami_isCyclePermPoly_iff {F : Type*} [Field F] [Finite F] {m k n : ℕ}
    (hn : 0 < n) (hcard : Nat.card F = 2 ^ m) :
    IsCyclePermPoly (X ^ (2 ^ (2 * k) - 2 ^ k + 1) : F[X]) n ↔
      (2 ^ (2 * k) - 2 ^ k + 1) ^ n ≡ 1 [MOD 2 ^ m - 1] :=
  monomial_isCyclePermPoly_iff_pow hcard (Nat.succ_pos _) hn

/-- Congruence criterion for the Kasami exponent: $2^{2k} - 2^k + 1 \equiv 1 \pmod{2^m - 1}$ if
and only if $m \mid k$. -/
theorem kasami_congr_one_iff {m k : ℕ} (hm : 0 < m) :
    2 ^ (2 * k) - 2 ^ k + 1 ≡ 1 [MOD 2 ^ m - 1] ↔ m ∣ k := by
  set N := 2 ^ m - 1
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (two_pow_sub_one_ne_zero hm)
  have hN_odd : Odd N := odd_two_pow_sub_one hm
  have hcop2 : Nat.Coprime N (2 ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ by
      obtain ⟨s, hs⟩ := hN_odd
      omega).symm.pow_right k
  have hprod : 2 ^ (2 * k) - 2 ^ k = 2 ^ k * (2 ^ k - 1) := by
    rw [two_mul, pow_add, Nat.mul_sub_left_distrib, mul_one]
  have hsub1 : (2 ^ (2 * k) - 2 ^ k + 1) - 1 = 2 ^ (2 * k) - 2 ^ k := by omega
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.succ_pos _), hsub1, hprod, hcop2.dvd_mul_left]
  constructor
  · intro hdvd
    have hr : k % m < m := Nat.mod_lt k hm
    have hpow_k : 2 ^ k = (2 ^ m) ^ (k / m) * 2 ^ (k % m) := by
      conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul]
    have h2m_mod : ((2 ^ m : ℕ) : ZMod N) = 1 := by
      have h2m_eq : 2 ^ m = N + 1 := by
        have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
        omega
      rw [h2m_eq, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
    have h2k_mod : ((2 ^ k : ℕ) : ZMod N) = 1 := by
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      simpa using (ZMod.natCast_eq_natCast_iff (2 ^ k) 1 N).mpr
        (Nat.ModEq.comm.mp ((Nat.modEq_iff_dvd' h1k).mpr hdvd))
    have h2r_mod : ((2 ^ (k % m) : ℕ) : ZMod N) = 1 := by
      have hk_cast : ((2 ^ k : ℕ) : ZMod N) =
          ((2 ^ m : ℕ) : ZMod N) ^ (k / m) * ((2 ^ (k % m) : ℕ) : ZMod N) := by
        rw [hpow_k, Nat.cast_mul, Nat.cast_pow]
      rw [h2k_mod, h2m_mod, one_pow, one_mul] at hk_cast
      exact hk_cast.symm
    have h1r : 1 ≤ 2 ^ (k % m) := Nat.one_le_pow (k % m) 2 (by decide)
    have hdvd_r : N ∣ 2 ^ (k % m) - 1 :=
      (Nat.modEq_iff_dvd' h1r).mp (Nat.ModEq.comm.mp
        ((ZMod.natCast_eq_natCast_iff (2 ^ (k % m)) 1 N).mp (by simpa using h2r_mod)))
    have hlt_r : 2 ^ (k % m) - 1 < N := by
      have hpow_lt : 2 ^ (k % m) < 2 ^ m := Nat.pow_lt_pow_right one_lt_two hr
      omega
    have hzero_r : 2 ^ (k % m) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt_r
    have hmod_zero : k % m = 0 := by
      by_contra hne
      have h2le : 2 ≤ 2 ^ (k % m) := Nat.le_self_pow hne 2
      omega
    exact Nat.dvd_of_mod_eq_zero hmod_zero
  · rintro ⟨t, rfl⟩
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ m) 1 t

/-- When $\gcd(n, \varphi(2^m - 1)) = 1$, the Kasami power function $X^{2^{2k} - 2^k + 1}$ is an
$n$-cycle permutation polynomial over $\mathbb{F}_{2^m}$ if and only if $m \mid k$. -/
theorem kasami_isCyclePermPoly_iff_dvd_of_coprime {F : Type*} [Field F] [Finite F]
    {m k n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcard : Nat.card F = 2 ^ m)
    (hcop : Nat.Coprime n (Nat.totient (2 ^ m - 1))) :
    IsCyclePermPoly (X ^ (2 ^ (2 * k) - 2 ^ k + 1) : F[X]) n ↔ m ∣ k := by
  rw [kasami_isCyclePermPoly_iff hn hcard,
    pow_modEq_one_iff_modEq_one_of_coprime hn hcop, kasami_congr_one_iff hm]

/-- Characterization of when the Gold power function $X^{2^k + 1}$ is an $n$-cycle permutation
polynomial over $\mathbb{F}_{2^m}$. -/
theorem gold_isCyclePermPoly_iff {F : Type*} [Field F] [Finite F] {m k n : ℕ}
    (hn : 0 < n) (hcard : Nat.card F = 2 ^ m) :
    IsCyclePermPoly (X ^ (2 ^ k + 1) : F[X]) n ↔ (2 ^ k + 1) ^ n ≡ 1 [MOD 2 ^ m - 1] :=
  monomial_isCyclePermPoly_iff_pow hcard (Nat.succ_pos _) hn

/-- Congruence criterion for the Gold exponent: $2^k + 1 \equiv 1 \pmod{2^m - 1}$ if and only if
$m = 1$. -/
theorem gold_congr_one_iff {m k : ℕ} (hm : 0 < m) :
    2 ^ k + 1 ≡ 1 [MOD 2 ^ m - 1] ↔ m = 1 := by
  constructor
  · intro hmod
    have hdvd : 2 ^ m - 1 ∣ 2 ^ k := by
      simpa using (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' (Nat.succ_pos _))).mp hmod
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases j with _ | j
    · rw [pow_zero] at hj
      have h2m : 2 ^ m = 2 ^ 1 := by omega
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2m
    · exfalso
      have hN_odd : Odd (2 ^ m - 1) := odd_two_pow_sub_one hm
      have heven : Even (2 ^ (j + 1)) := ⟨2 ^ j, by rw [pow_succ', two_mul]⟩
      rw [← hj] at heven
      exact (Nat.not_even_iff_odd.mpr hN_odd) heven
  · rintro rfl
    simp

/-- When $\gcd(n, \varphi(2^m - 1)) = 1$, the Gold power function $X^{2^k + 1}$ is an $n$-cycle
permutation polynomial over $\mathbb{F}_{2^m}$ if and only if $m = 1$. -/
theorem gold_isCyclePermPoly_iff_eq_one_of_coprime {F : Type*} [Field F] [Finite F]
    {m k n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcard : Nat.card F = 2 ^ m)
    (hcop : Nat.Coprime n (Nat.totient (2 ^ m - 1))) :
    IsCyclePermPoly (X ^ (2 ^ k + 1) : F[X]) n ↔ m = 1 := by
  rw [gold_isCyclePermPoly_iff hn hcard,
    pow_modEq_one_iff_modEq_one_of_coprime hn hcop, gold_congr_one_iff hm]

end KasamiAndGold

/-! ### 4. Trace-Perturbed Linearized $n$-Cycles -/

section TraceLinearized

private lemma iterate_add_mul_comp_trace {E : Type*} [CommRing E]
    (l H tr Fbar : E → E) (c : E)
    (hl_add : ∀ u v : E, l (u + v) = l u + l v)
    (hcomm : ∀ x : E, tr (l x + c * H (tr x)) = Fbar (tr x)) (k : ℕ) (x : E) :
    (fun y : E ↦ l y + c * H (tr y))^[k] x =
      l^[k] x + ∑ i ∈ Finset.range k, l^[i] (c * H (Fbar^[k - 1 - i] (tr x))) := by
  have hl_iter_add : ∀ (i : ℕ) (u v : E), l^[i] (u + v) = l^[i] u + l^[i] v := by
    intro i
    induction i with
    | zero => intro u v; rfl
    | succ i ih => intro u v; simp only [Function.iterate_succ_apply', hl_add, ih]
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (l x + c * H (tr x)), hl_iter_add,
      ← Function.iterate_succ_apply l k x, hcomm x]
    have hterm : ∀ i ∈ Finset.range k,
        l^[i] (c * H (Fbar^[k - 1 - i] (Fbar (tr x)))) =
          l^[i] (c * H (Fbar^[(k + 1) - 1 - i] (tr x))) := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : (k - 1 - i).succ = (k + 1) - 1 - i := by omega
      rw [← Function.iterate_succ_apply Fbar (k - 1 - i) (tr x), hexp]
    rw [Finset.sum_congr rfl hterm, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero_apply,
      add_comm]

private lemma iterate_eval_smul {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] {L : E[X]} (hL : L.IsQLinearized (Nat.card K)) (c : K) (i : ℕ) (v : E) :
    (fun z : E ↦ L.eval z)^[i] (algebraMap K E c * v) =
      algebraMap K E c * (fun z : E ↦ L.eval z)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ← Algebra.smul_def, hL.eval_smul, Algebra.smul_def,
      ← Function.iterate_succ_apply' (fun z : E ↦ L.eval z) i v]

/-- Characterization of when $F(X) = L(X) + \gamma h(\mathrm{Tr}_{E/K}(X))$ is an $n$-cycle
permutation polynomial over $E$, quantified over $x \in E$. -/
theorem linearized_add_trace_isCyclePermPoly_iff {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L : E[X]) (hLlin : L.IsQLinearized (Nat.card K)) (hLcyc : IsCyclePermPoly L n)
    (h : K[X]) {γ : K} (hγ : γ ≠ 0)
    (hcomm : ∀ x : E,
      algebraMap K E (Algebra.trace K E
        ((L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)).eval x)) =
        L.eval (algebraMap K E (Algebra.trace K E x)) +
          algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
            (h.map (algebraMap K E)).eval (algebraMap K E (Algebra.trace K E x))) :
    IsCyclePermPoly (L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)) n ↔
      ∀ x : E,
        (∑ i ∈ Finset.range n,
          (fun z : E ↦ L.eval z)^[i]
            ((h.map (algebraMap K E)).eval
              ((fun y : E ↦ L.eval y +
                algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
                  (h.map (algebraMap K E)).eval y)^[n - 1 - i]
                (algebraMap K E (Algebra.trace K E x))))) = 0 := by
  set F := L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)
  set Fbar : E → E := fun y ↦
    L.eval y +
      algebraMap K E (Algebra.trace K E (algebraMap K E γ)) * (h.map (algebraMap K E)).eval y
  set tr : E → E := fun x ↦ algebraMap K E (Algebra.trace K E x)
  set H : E → E := fun y ↦ (h.map (algebraMap K E)).eval y
  have hFeval : ∀ x : E, F.eval x = L.eval x + algebraMap K E γ * H (tr x) := by
    intro x
    simp [F, H, tr, eval_comp]
  have hcomm' : ∀ x : E, tr (L.eval x + algebraMap K E γ * H (tr x)) = Fbar (tr x) := by
    intro x
    rw [← hFeval x]
    exact hcomm x
  have hiter : ∀ x : E,
      (fun y : E ↦ F.eval y)^[n] x =
        x + algebraMap K E γ *
          ∑ i ∈ Finset.range n, (fun z : E ↦ L.eval z)^[i] (H (Fbar^[n - 1 - i] (tr x))) := by
    intro x
    simp_rw [hFeval]
    rw [iterate_add_mul_comp_trace (fun z ↦ L.eval z) H tr Fbar (algebraMap K E γ)
      hLlin.eval_add hcomm' n x, hLcyc.iterate_eval_eq x]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact iterate_eval_smul hLlin γ i _
  have hγE : algebraMap K E γ ≠ 0 :=
    (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hγ
  rw [isCyclePermPoly_iff, and_iff_right hn]
  refine forall_congr' fun x ↦ ?_
  rw [hiter x, add_eq_left, mul_eq_zero_iff_left hγE]

/-- Range-quantified form of `linearized_add_trace_isCyclePermPoly_iff` over
$\mathrm{Tr}_{E/K}(E)$. -/
theorem linearized_add_trace_isCyclePermPoly_iff_range {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L : E[X]) (hLlin : L.IsQLinearized (Nat.card K)) (hLcyc : IsCyclePermPoly L n)
    (h : K[X]) {γ : K} (hγ : γ ≠ 0)
    (hcomm : ∀ x : E,
      algebraMap K E (Algebra.trace K E
        ((L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)).eval x)) =
        L.eval (algebraMap K E (Algebra.trace K E x)) +
          algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
            (h.map (algebraMap K E)).eval (algebraMap K E (Algebra.trace K E x))) :
    IsCyclePermPoly (L + C (algebraMap K E γ) * (h.map (algebraMap K E)).comp (tracePoly K E)) n ↔
      ∀ y ∈ Set.range (Algebra.trace K E),
        (∑ i ∈ Finset.range n,
          (fun z : E ↦ L.eval z)^[i]
            ((h.map (algebraMap K E)).eval
              ((fun z : E ↦ L.eval z +
                algebraMap K E (Algebra.trace K E (algebraMap K E γ)) *
                  (h.map (algebraMap K E)).eval z)^[n - 1 - i]
                (algebraMap K E y)))) = 0 := by
  rw [linearized_add_trace_isCyclePermPoly_iff hn L hLlin hLcyc h hγ hcomm]
  constructor
  · rintro hx y ⟨x, rfl⟩
    exact hx x
  · intro hy x
    exact hy (Algebra.trace K E x) ⟨x, rfl⟩

/-- Exact $n$-cycle characterization for $F(X) = L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$
when $L_1, L_2 \in E[X]$ are $|K|$-linearized, $L_1$ is an $n$-cycle commuting with
$\mathrm{Tr}_{E/K}$, and $\mathrm{Tr}_{E/K}(\gamma L_2(y)) = 0$ for all $y \in K$. -/
theorem linearized_add_linearizedTrace_isCyclePermPoly_iff {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L₁ L₂ : E[X]) (hL₁lin : L₁.IsQLinearized (Nat.card K))
    (hL₁cyc : IsCyclePermPoly L₁ n)
    (hcomm₁ : ∀ x : E,
      algebraMap K E (Algebra.trace K E (L₁.eval x)) =
        L₁.eval (algebraMap K E (Algebra.trace K E x)))
    (γ : E)
    (htr₂ : ∀ y : K, Algebra.trace K E (γ * L₂.eval (algebraMap K E y)) = 0) :
    IsCyclePermPoly (L₁ + C γ * L₂.comp (tracePoly K E)) n ↔
      ∀ x : E,
        (∑ k ∈ Finset.range n,
          (fun z : E ↦ L₁.eval z)^[k]
            (γ * L₂.eval
              ((fun z : E ↦ L₁.eval z)^[n - 1 - k]
                (algebraMap K E (Algebra.trace K E x))))) = 0 := by
  set F := L₁ + C γ * L₂.comp (tracePoly K E)
  set tr : E → E := fun x ↦ algebraMap K E (Algebra.trace K E x)
  have hFeval : ∀ x : E, F.eval x = L₁.eval x + γ * L₂.eval (tr x) := by
    intro x
    simp [F, tr, eval_comp]
  have hcomm : ∀ x : E,
      tr (L₁.eval x + γ * L₂.eval (tr x)) = L₁.eval (tr x) := by
    intro x
    dsimp only [tr]
    rw [map_add, map_add, hcomm₁ x, htr₂ (Algebra.trace K E x), map_zero, add_zero]
  have hiter : ∀ x : E,
      (fun y : E ↦ F.eval y)^[n] x =
        x + ∑ k ∈ Finset.range n,
          (fun z : E ↦ L₁.eval z)^[k]
            (γ * L₂.eval ((fun z : E ↦ L₁.eval z)^[n - 1 - k] (tr x))) := by
    intro x
    simp_rw [hFeval]
    rw [iterate_add_mul_comp_trace (fun z ↦ L₁.eval z) (fun y ↦ L₂.eval y) tr
      (fun z ↦ L₁.eval z) γ hL₁lin.eval_add hcomm n x, hL₁cyc.iterate_eval_eq x]
  rw [isCyclePermPoly_iff, and_iff_right hn]
  refine forall_congr' fun x ↦ ?_
  rw [hiter x, add_eq_left]

/-- Exact $n$-cycle characterization for $F(X) = L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$
when $\gamma \neq 0$ commutes with $L_1$, factoring $\gamma$ out of the $n$-term sum. -/
theorem linearized_add_linearizedTrace_isCyclePermPoly_iff_of_comm {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L₁ L₂ : E[X]) (hL₁lin : L₁.IsQLinearized (Nat.card K))
    (hL₁cyc : IsCyclePermPoly L₁ n)
    (hcomm₁ : ∀ x : E,
      algebraMap K E (Algebra.trace K E (L₁.eval x)) =
        L₁.eval (algebraMap K E (Algebra.trace K E x)))
    {γ : E} (hγ : γ ≠ 0)
    (hcommγ : ∀ z : E, L₁.eval (γ * z) = γ * L₁.eval z)
    (htr₂ : ∀ y : K, Algebra.trace K E (γ * L₂.eval (algebraMap K E y)) = 0) :
    IsCyclePermPoly (L₁ + C γ * L₂.comp (tracePoly K E)) n ↔
      ∀ x : E,
        (∑ k ∈ Finset.range n,
          (fun z : E ↦ L₁.eval z)^[k]
            (L₂.eval
              ((fun z : E ↦ L₁.eval z)^[n - 1 - k]
                (algebraMap K E (Algebra.trace K E x))))) = 0 := by
  rw [linearized_add_linearizedTrace_isCyclePermPoly_iff
    hn L₁ L₂ hL₁lin hL₁cyc hcomm₁ γ htr₂]
  have hiter_commγ : ∀ (k : ℕ) (z : E),
      (fun w : E ↦ L₁.eval w)^[k] (γ * z) = γ * (fun w : E ↦ L₁.eval w)^[k] z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply' (fun w : E ↦ L₁.eval w) k (γ * z), ih z, hcommγ,
        ← Function.iterate_succ_apply' (fun w : E ↦ L₁.eval w) k z]
  refine forall_congr' fun x ↦ ?_
  simp_rw [hiter_commγ, ← Finset.mul_sum, mul_eq_zero_iff_left hγ]

private lemma map_isQLinearized_comm_trace {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E]
    {L : K[X]} (hL : L.IsQLinearized (Nat.card K)) (x : E) :
    algebraMap K E (Algebra.trace K E ((L.map (algebraMap K E)).eval x)) =
      (L.map (algebraMap K E)).eval (algebraMap K E (Algebra.trace K E x)) := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  set m := Module.finrank K E
  have hm : 0 < m := Module.finrank_pos
  have hcardE : Nat.card E = q ^ m := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E)]
  have htr_pow_q : ∀ y : E, Algebra.trace K E (y ^ q) = Algebra.trace K E y := by
    intro y
    apply (algebraMap K E).injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow K E (y ^ q),
      FiniteField.algebraMap_trace_eq_sum_pow K E y]
    have hpow_comm : ∀ i : ℕ, (y ^ q) ^ Nat.card K ^ i =
        (y ^ q ^ i) ^ q := fun i ↦ by
      dsimp only [q]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ hpow_comm i, ← sum_pow_of_card_eq_pow hm hcardE,
      ← FiniteField.algebraMap_trace_eq_sum_pow K E y, ← map_pow,
      show q = Fintype.card K from Nat.card_eq_fintype_card, FiniteField.pow_card]
  have htr_pow_q_pow : ∀ (j : ℕ) (y : E), Algebra.trace K E (y ^ q ^ j) = Algebra.trace K E y := by
    intro j
    induction j with
    | zero => intro y; rw [pow_zero, pow_one]
    | succ j ih =>
      intro y
      rw [pow_succ, pow_mul, htr_pow_q, ih y]
  have hmon : ∀ (j : ℕ) (a : K),
      algebraMap K E (Algebra.trace K E (algebraMap K E a * x ^ q ^ j)) =
        algebraMap K E a * (algebraMap K E (Algebra.trace K E x)) ^ q ^ j := by
    intro j a
    have htr_fix : (Algebra.trace K E x) ^ q ^ j = Algebra.trace K E x := by
      induction j with
      | zero => rw [pow_zero, pow_one]
      | succ j ih =>
        rw [pow_succ, pow_mul, ih,
          show q = Fintype.card K from Nat.card_eq_fintype_card, FiniteField.pow_card]
    rw [← Algebra.smul_def, map_smul, htr_pow_q_pow j x, smul_eq_mul, map_mul, ← map_pow, htr_fix]
  have heval_sum : ∀ (s : Finset ℕ) (g : ℕ → E[X]) (z : E),
      (∑ d ∈ s, g d).eval z = ∑ d ∈ s, (g d).eval z := by
    intro s g z
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hL_sum : L = ∑ d ∈ L.support, C (L.coeff d) * X ^ d := by
    conv_lhs => rw [L.as_sum_support_C_mul_X_pow]
  rw [hL_sum, Polynomial.map_sum, heval_sum, heval_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨j, rfl⟩ := hL d (mem_support_iff.mp hd)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, eval_mul, eval_C,
    eval_pow, eval_X]
  exact hmon j (L.coeff (q ^ j))

private lemma iterate_eval_map {K E : Type*} [CommSemiring K] [CommSemiring E] [Algebra K E]
    (L : K[X]) (k : ℕ) (y : K) :
    (fun z : E ↦ (L.map (algebraMap K E)).eval z)^[k] (algebraMap K E y) =
      algebraMap K E ((fun z : K ↦ L.eval z)^[k] y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, eval_map_algebraMap,
      aeval_algebraMap_apply, coe_aeval_eq_eval, ih (L.eval y)]

private lemma iterate_comm_of_isQLinearized {K : Type*} [Field K] [Finite K]
    {L₁ L₂ : K[X]} (hL₁ : L₁.IsQLinearized (Nat.card K)) (hL₂ : L₂.IsQLinearized (Nat.card K))
    (k : ℕ) (y : K) :
    (fun z : K ↦ L₁.eval z)^[k] (L₂.eval y) = L₂.eval ((fun z : K ↦ L₁.eval z)^[k] y) := by
  obtain ⟨f₁, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hL₁
  obtain ⟨f₂, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap Finite.one_lt_card).mp hL₂
  let g₁ : K → K := fun z ↦ (qLinearizedMap K (Nat.card K) f₁).eval z
  let g₂ : K → K := fun z ↦ (qLinearizedMap K (Nat.card K) f₂).eval z
  have hcomm : ∀ z : K, g₁ (g₂ z) = g₂ (g₁ z) := by
    intro z
    dsimp only [g₁, g₂]
    rw [← eval_comp, ← eval_comp, qLinearizedMap_comp, qLinearizedMap_comp, mul_comm f₁ f₂]
  change g₁^[k] (g₂ y) = g₂ (g₁^[k] y)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' g₁ k (g₂ y), ih, hcomm,
      ← Function.iterate_succ_apply' g₁ k y]

/-- Sufficient condition for $F(X) = L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ to be an
$n$-cycle permutation polynomial when $L_1, L_2 \in K[X]$ are $|K|$-linearized, $L_1$ is an
$n$-cycle over $E$, $\mathrm{Tr}_{E/K}(\gamma L_2(y)) = 0$ for all $y \in K$, $\gamma$ commutes
with $L_1$, and $\mathrm{char}(K) \mid n$. -/
theorem linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L₁ L₂ : K[X]) (hL₁lin : L₁.IsQLinearized (Nat.card K))
    (hL₂lin : L₂.IsQLinearized (Nat.card K))
    (hL₁cyc : IsCyclePermPoly (L₁.map (algebraMap K E)) n)
    (γ : E)
    (htr₂ : ∀ y : K,
      Algebra.trace K E (γ * (L₂.map (algebraMap K E)).eval (algebraMap K E y)) = 0)
    (hcommγ : ∀ z : E,
      (L₁.map (algebraMap K E)).eval (γ * z) = γ * (L₁.map (algebraMap K E)).eval z)
    (hchar : ringChar K ∣ n) :
    IsCyclePermPoly
      (L₁.map (algebraMap K E) + C γ * (L₂.map (algebraMap K E)).comp (tracePoly K E)) n := by
  have hcomm₁ : ∀ x : E,
      algebraMap K E (Algebra.trace K E ((L₁.map (algebraMap K E)).eval x)) =
        (L₁.map (algebraMap K E)).eval (algebraMap K E (Algebra.trace K E x)) :=
    map_isQLinearized_comm_trace hL₁lin
  rw [linearized_add_linearizedTrace_isCyclePermPoly_iff hn
    (L₁.map (algebraMap K E)) (L₂.map (algebraMap K E))
    (hL₁lin.map (algebraMap K E)) hL₁cyc hcomm₁ γ htr₂]
  have hiter_commγ : ∀ (k : ℕ) (z : E),
      (fun w : E ↦ (L₁.map (algebraMap K E)).eval w)^[k] (γ * z) =
        γ * (fun w : E ↦ (L₁.map (algebraMap K E)).eval w)^[k] z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply' (fun w : E ↦ (L₁.map (algebraMap K E)).eval w) k (γ * z),
        ih z, hcommγ,
        ← Function.iterate_succ_apply' (fun w : E ↦ (L₁.map (algebraMap K E)).eval w) k z]
  intro x
  set y := Algebra.trace K E x
  have hterm : ∀ k ∈ Finset.range n,
      (fun z : E ↦ (L₁.map (algebraMap K E)).eval z)^[k]
        (γ * (L₂.map (algebraMap K E)).eval
          ((fun z : E ↦ (L₁.map (algebraMap K E)).eval z)^[n - 1 - k] (algebraMap K E y))) =
        γ * algebraMap K E (L₂.eval ((fun z : K ↦ L₁.eval z)^[n - 1] y)) := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    rw [iterate_eval_map, eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
      hiter_commγ, iterate_eval_map, iterate_comm_of_isQLinearized hL₁lin hL₂lin,
      ← Function.iterate_add_apply, show k + (n - 1 - k) = n - 1 by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨t, rfl⟩ := hchar
  have hchar0 : (ringChar K : K) = 0 :=
    (CharP.cast_eq_zero_iff K (ringChar K) (ringChar K)).mpr dvd_rfl
  have hcast_zero : ((ringChar K : ℕ) : E) = 0 := by
    rw [← map_natCast (algebraMap K E), hchar0, map_zero]
  rw [Nat.cast_mul, hcast_zero, zero_mul, zero_mul]

/-- Base-field $\gamma \in K$ specialization of
`linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd`, where $\gamma$ automatically
commutes with $L_1 \in K[X]$. -/
theorem linearized_add_linearizedTrace_isCyclePermPoly_of_base_of_char_dvd {K E : Type*}
    [Field K] [Finite K] [Field E] [Finite E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (L₁ L₂ : K[X]) (hL₁lin : L₁.IsQLinearized (Nat.card K))
    (hL₂lin : L₂.IsQLinearized (Nat.card K))
    (hL₁cyc : IsCyclePermPoly (L₁.map (algebraMap K E)) n)
    (γ : K)
    (htr₂ : ∀ y : K,
      Algebra.trace K E (algebraMap K E (γ * L₂.eval y)) = 0)
    (hchar : ringChar K ∣ n) :
    IsCyclePermPoly
      (L₁.map (algebraMap K E) +
        C (algebraMap K E γ) * (L₂.map (algebraMap K E)).comp (tracePoly K E)) n := by
  have htr₂' : ∀ y : K,
      Algebra.trace K E
        (algebraMap K E γ * (L₂.map (algebraMap K E)).eval (algebraMap K E y)) = 0 := by
    intro y
    rw [eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval, ← map_mul]
    exact htr₂ y
  have hcommγ : ∀ z : E,
      (L₁.map (algebraMap K E)).eval (algebraMap K E γ * z) =
        algebraMap K E γ * (L₁.map (algebraMap K E)).eval z := by
    intro z
    rw [← Algebra.smul_def, ((hL₁lin.map (algebraMap K E)).eval_smul γ z), Algebra.smul_def]
  exact linearized_add_linearizedTrace_isCyclePermPoly_of_char_dvd
    hn L₁ L₂ hL₁lin hL₂lin hL₁cyc (algebraMap K E γ) htr₂' hcommγ hchar

end TraceLinearized

/-! ### 5. Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the $n^t$ monomial cycle count formula for composite $n$: over $\mathbb{F}_4$
($m = 2$, $2^2 - 1 = 3$) and $n = 6$, there are $2$ monomial $6$-cycle permutation polynomials,
whereas $6^t = 6^0 = 1$. -/
theorem prop_3_2_counterexample_m2_n6 :
    ∃ (F : Type) (_ : Field F) (_ : Finite F)
      (_ : DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) 6)
      (_ : DecidablePred fun p : ℕ ↦ 6 ∣ p - 1 ∨ (p = 6 ∧ 2 ≤ (2 ^ 2 - 1).factorization p)),
      Nat.card F = 2 ^ 2 ∧
        #{d ∈ Finset.Icc 1 (2 ^ 2 - 1) | IsCyclePermPoly (X ^ d : F[X]) 6} ≠
          6 ^ #{p ∈ (2 ^ 2 - 1).primeFactors |
            6 ∣ p - 1 ∨ (p = 6 ∧ 2 ≤ (2 ^ 2 - 1).factorization p)} := by
  classical
  refine ⟨GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
    GaloisField.card 2 2 (by decide), ?_⟩
  rw [card_monomial_isCyclePermPoly_mersenne_eq (by decide) (by decide)
    (GaloisField.card 2 2 (by decide))]
  have hp3 : Nat.Prime (2 ^ 2 - 1) := by decide
  rw [hp3.primeFactors, Finset.filter_singleton,
    ite_eq_right (fun h ↦ by rw [hp3.factorization_self] at h; contradiction),
    Finset.card_empty, pow_zero]
  decide

/-- Counterexample to the $n^t$ monomial cycle count formula for composite $n$: over $\mathbb{F}_8$
($m = 3$, $2^3 - 1 = 7$) and $n = 4$, there are $2$ monomial $4$-cycle permutation polynomials,
whereas $4^t = 4^0 = 1$. -/
theorem prop_3_2_counterexample_m3_n4 :
    ∃ (F : Type) (_ : Field F) (_ : Finite F)
      (_ : DecidablePred fun d : ℕ ↦ IsCyclePermPoly (X ^ d : F[X]) 4)
      (_ : DecidablePred fun p : ℕ ↦ 4 ∣ p - 1 ∨ (p = 4 ∧ 2 ≤ (2 ^ 3 - 1).factorization p)),
      Nat.card F = 2 ^ 3 ∧
        #{d ∈ Finset.Icc 1 (2 ^ 3 - 1) | IsCyclePermPoly (X ^ d : F[X]) 4} ≠
          4 ^ #{p ∈ (2 ^ 3 - 1).primeFactors |
            4 ∣ p - 1 ∨ (p = 4 ∧ 2 ≤ (2 ^ 3 - 1).factorization p)} := by
  classical
  refine ⟨GaloisField 2 3, inferInstance, inferInstance, inferInstance, inferInstance,
    GaloisField.card 2 3 (by decide), ?_⟩
  rw [card_monomial_isCyclePermPoly_mersenne_eq (by decide) (by decide)
    (GaloisField.card 2 3 (by decide))]
  have hp7 : Nat.Prime (2 ^ 3 - 1) := by decide
  rw [hp7.primeFactors, Finset.filter_singleton,
    ite_eq_right (fun h ↦ by rw [hp7.factorization_self] at h; contradiction),
    Finset.card_empty, pow_zero]
  decide

/-- Counterexample showing that the Kasami power function can be an $n$-cycle without $m \mid k$:
over $\mathbb{F}_{16}$ ($m = 4$ even), for $k = 2$ and $n = 4$, $X^{2^{2k} - 2^k + 1} = X^{13}$
is a $4$-cycle permutation polynomial even though $4 \nmid 2$. -/
theorem kasami_counterexample_m4_k2_n4 :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = 2 ^ 4 ∧
        IsCyclePermPoly (X ^ (2 ^ (2 * 2) - 2 ^ 2 + 1) : F[X]) 4 ∧ ¬ (4 ∣ 2) := by
  refine ⟨GaloisField 2 4, inferInstance, inferInstance,
    GaloisField.card 2 4 (by decide), ?_, by decide⟩
  rw [kasami_isCyclePermPoly_iff (by decide) (GaloisField.card 2 4 (by decide))]
  norm_num [Nat.ModEq]

/-- Counterexample showing that the Gold power function can be an $n$-cycle for $m > 1$: over
$\mathbb{F}_8$ ($m = 3$), for $k = 1$ ($\gcd(1, 3) = 1$) and $n = 6$, $X^{2^k + 1} = X^3$ is a
$6$-cycle permutation polynomial even though $3 \neq 1$. -/
theorem gold_counterexample_m3_k1_n6 :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      Nat.card F = 2 ^ 3 ∧
        IsCyclePermPoly (X ^ (2 ^ 1 + 1) : F[X]) 6 ∧ (3 : ℕ) ≠ 1 := by
  refine ⟨GaloisField 2 3, inferInstance, inferInstance,
    GaloisField.card 2 3 (by decide), ?_, by decide⟩
  rw [gold_isCyclePermPoly_iff (by decide) (GaloisField.card 2 3 (by decide))]
  norm_num [Nat.ModEq]

/-- Literal counterexample over $K = \mathbb{F}_2$ and $E = \mathbb{F}_4$ with $n = 3$: taking
$L_1 = X$, $L_2 = \omega X^2 + (\omega + 1) X$ ($\omega^2 + \omega + 1 = 0$), and
$\gamma = 1 \in K^\times$, we have $\mathrm{Tr}_{E/K}(L_2(x)) = 0$ for every $x \in E$, yet
$F(X) = L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ is not a $3$-cycle permutation polynomial. -/
theorem prop_p1_literal_counterexample :
    ∃ (L₁ L₂ : (GaloisField 2 2)[X]),
      L₁.IsQLinearized (Nat.card (ZMod 2)) ∧
      L₂.IsQLinearized (Nat.card (ZMod 2)) ∧
      IsCyclePermPoly L₁ 3 ∧
      (∀ x : GaloisField 2 2, Algebra.trace (ZMod 2) (GaloisField 2 2) (L₂.eval x) = 0) ∧
      ¬ IsCyclePermPoly (L₁ + C 1 * L₂.comp (tracePoly (ZMod 2) (GaloisField 2 2))) 3 := by
  let K := ZMod 2
  let E := GaloisField 2 2
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite Eˣ
  have hfinrank : Module.finrank K E = 2 := GaloisField.finrank 2 (by decide : 2 ≠ 0)
  have hcardE : Nat.card E = 4 := GaloisField.card 2 2 (by decide)
  have hcard_u : Nat.card Eˣ = 3 := by
    rw [Nat.card_units, hcardE]
  have hpow4 : ∀ z : E, z ^ 4 = z := fun z ↦ by
    simpa [← Nat.card_eq_fintype_card, hcardE] using FiniteField.pow_card z
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have htr_eq : ∀ z : E, algebraMap K E (Algebra.trace K E z) = z + z ^ 2 := by
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow K E z, hfinrank, Nat.card_zmod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf u = 3 := (orderOf_eq_card_of_forall_mem_zpowers hu).trans hcard_u
  let ω : E := u
  have hω_ne1 : ω ≠ 1 := fun h1 ↦ by
    have hdvd : 3 ∣ 1 := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [ω] using h1))
    revert hdvd; decide
  have hω3 : ω ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω + 1) * (ω ^ 2 + ω + 1) = ω ^ 3 + 1 := by
      calc (ω + 1) * (ω ^ 2 + ω + 1) = (ω ^ 3 + 1) + 2 * (ω ^ 2 + ω) := by ring
        _ = ω ^ 3 + 1 := by rw [h2, zero_mul, add_zero]
    rw [hω3, CharTwo.add_self_eq_zero, mul_eq_zero] at hfac
    exact hfac.resolve_left fun h1 ↦ hω_ne1 (CharTwo.add_eq_zero.mp h1)
  have hω_sq : ω ^ 2 = ω + 1 := by
    calc ω ^ 2 = ω ^ 2 + 2 * (ω + 1) := by rw [h2, zero_mul, add_zero]
      _ = (ω ^ 2 + ω + 1) + (ω + 1) := by ring
      _ = ω + 1 := by rw [hω_quad, zero_add]
  let L₁ : E[X] := X
  let L₂ : E[X] := C ω * X ^ 2 + C (ω + 1) * X
  have hL₁lin : L₁.IsQLinearized (Nat.card K) := by
    rw [Nat.card_zmod]
    simpa [L₁] using IsQLinearized.X_pow 2 0
  have hL₂lin : L₂.IsQLinearized (Nat.card K) := by
    rw [Nat.card_zmod]
    exact (IsQLinearized.C_mul (IsQLinearized.X_pow 2 1) ω).add
      (by simpa using IsQLinearized.C_mul (IsQLinearized.X_pow 2 0) (ω + 1))
  have hL₁cyc : IsCyclePermPoly L₁ 3 := by
    refine ⟨by decide, fun x ↦ ?_⟩
    simp [L₁]
  have hL₂_tr : ∀ x : E, Algebra.trace K E (L₂.eval x) = 0 := by
    intro x
    apply (algebraMap K E).injective
    rw [map_zero, htr_eq]
    have hev : L₂.eval x = ω * x ^ 2 + (ω + 1) * x := by
      simp [L₂]
    have hev_sq : (L₂.eval x) ^ 2 = L₂.eval x := by
      rw [hev]
      calc (ω * x ^ 2 + (ω + 1) * x) ^ 2
          = (ω * x ^ 2) ^ 2 + ((ω + 1) * x) ^ 2 := CharTwo.add_sq _ _
        _ = ω ^ 2 * x ^ 4 + (ω ^ 2 + 1) * x ^ 2 := by
            rw [mul_pow, mul_pow, CharTwo.add_sq, one_pow, show (x ^ 2) ^ 2 = x ^ 4 by ring]
        _ = (ω + 1) * x + ((ω + 1) + 1) * x ^ 2 := by rw [hω_sq, hpow4 x]
        _ = (ω + 1) * x + (ω + (1 + 1)) * x ^ 2 := by rw [add_assoc]
        _ = ω * x ^ 2 + (ω + 1) * x := by
            rw [CharTwo.add_self_eq_zero, add_zero, add_comm]
    rw [hev_sq, CharTwo.add_self_eq_zero]
  refine ⟨L₁, L₂, hL₁lin, hL₂lin, hL₁cyc, hL₂_tr, fun hcyc ↦ ?_⟩
  set F : E[X] := L₁ + C 1 * L₂.comp (tracePoly K E)
  have htr_ω : algebraMap K E (Algebra.trace K E ω) = 1 := by
    rw [htr_eq, hω_sq]
    calc ω + (ω + 1) = 2 * ω + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]
  have htr_ω1 : algebraMap K E (Algebra.trace K E (ω + 1)) = 1 := by
    rw [map_add, map_add, htr_ω, htr_eq 1, one_pow, CharTwo.add_self_eq_zero, add_zero]
  have hL₂_one : L₂.eval 1 = 1 := by
    simp only [L₂, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    calc ω + (ω + 1) = 2 * ω + 1 := by ring
      _ = 1 := by rw [h2, zero_mul, zero_add]
  have hF_ω : F.eval ω = ω + 1 := by
    simp only [F, L₁, eval_add, eval_X, eval_mul, eval_C, one_mul, eval_comp, eval_tracePoly,
      htr_ω, hL₂_one]
  have hF_ω1 : F.eval (ω + 1) = ω := by
    simp only [F, L₁, eval_add, eval_X, eval_mul, eval_C, one_mul, eval_comp, eval_tracePoly,
      htr_ω1, hL₂_one]
    calc (ω + 1) + 1 = ω + (1 + 1) := by ring
      _ = ω := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hiter3 : (fun y : E ↦ F.eval y)^[3] ω = ω := hcyc.iterate_eval_eq ω
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one,
    hF_ω, hF_ω1, hF_ω] at hiter3
  have h10 : (1 : E) = 0 := by
    calc (1 : E) = (ω + 1) + ω := by
          calc (1 : E) = 2 * ω + 1 := by rw [h2, zero_mul, zero_add]
            _ = (ω + 1) + ω := by ring
      _ = ω + ω := by rw [hiter3]
      _ = 0 := CharTwo.add_self_eq_zero ω
  exact one_ne_zero h10

/-- Counterexample showing that $L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ need not be an $n$-cycle
when $\gamma$ fails to commute with $L_1$: over $K = \mathbb{F}_2$ and $E = \mathbb{F}_{16}$ with
$n = 2$ ($\mathrm{char}(K) \mid n$), $L_1 = X^4$, and $L_2 = X$, there exists $\gamma \in E^\times$
with $\mathrm{Tr}_{E/K}(\gamma L_2(y)) = 0$ for all $y \in K$ such that
$F(X) = L_1(X) + \gamma L_2(\mathrm{Tr}_{E/K}(X))$ is not a $2$-cycle permutation polynomial. -/
theorem prop_p1_counterexample :
    ∃ γ : GaloisField 2 4,
      γ ≠ 0 ∧
      (∀ y : ZMod 2,
        Algebra.trace (ZMod 2) (GaloisField 2 4)
          (γ * ((X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 4))).eval
            (algebraMap (ZMod 2) (GaloisField 2 4) y)) = 0) ∧
      ¬ IsCyclePermPoly
        (((X ^ 4 : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 4))) +
          C γ * ((X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 4))).comp
            (tracePoly (ZMod 2) (GaloisField 2 4))) 2 := by
  let K := ZMod 2
  let E := GaloisField 2 4
  have hfinrank : Module.finrank K E = 4 := GaloisField.finrank 2 (by decide : 4 ≠ 0)
  have hcardE : Nat.card E = 16 := GaloisField.card 2 4 (by decide)
  have hpow16 : ∀ z : E, z ^ 16 = z := by
    intro z
    let _ := Fintype.ofFinite E
    simpa [← Nat.card_eq_fintype_card, hcardE] using FiniteField.pow_card z
  have hadd_sq : ∀ u v : E, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    rw [add_pow_two]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    rw [h2, zero_mul, zero_mul, add_zero]
  have htr_eq : ∀ z : E,
      algebraMap K E (Algebra.trace K E z) = z + z ^ 2 + z ^ 4 + z ^ 8 := by
    intro z
    rw [FiniteField.algebraMap_trace_eq_sum_pow K E z, hfinrank, Nat.card_zmod]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  obtain ⟨α, hα_tr⟩ := FiniteField.trace_surjective (K := K) (L := E) 1
  let γ : E := α + α ^ 2
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hsq : α ^ 2 = α := (CharTwo.add_eq_zero.mp h0).symm
    have h4 : α ^ 4 = α := by rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hsq, hsq]
    have h8 : α ^ 8 = α := by rw [show α ^ 8 = (α ^ 4) ^ 2 by ring, h4, hsq]
    have h1 : (1 : E) = 0 := by
      calc (1 : E) = algebraMap K E 1 := (map_one _).symm
        _ = algebraMap K E (Algebra.trace K E α) := by rw [hα_tr]
        _ = α + α ^ 2 + α ^ 4 + α ^ 8 := htr_eq α
        _ = α + α + α + α := by rw [hsq, h4, h8]
        _ = (α + α) + (α + α) := by ring
        _ = 0 := by simp [CharTwo.add_self_eq_zero]
    exact one_ne_zero h1
  have hγ_tr : Algebra.trace K E γ = 0 := by
    apply (algebraMap K E).injective
    rw [map_zero, htr_eq γ]
    have h2 : γ ^ 2 = α ^ 2 + α ^ 4 := by
      dsimp only [γ]
      rw [hadd_sq, show (α ^ 2) ^ 2 = α ^ 4 by ring]
    have h4 : γ ^ 4 = α ^ 4 + α ^ 8 := by
      rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, h2, hadd_sq,
        show (α ^ 2) ^ 2 = α ^ 4 by ring, show (α ^ 4) ^ 2 = α ^ 8 by ring]
    have h8 : γ ^ 8 = α ^ 8 + α := by
      rw [show γ ^ 8 = (γ ^ 4) ^ 2 by ring, h4, hadd_sq,
        show (α ^ 4) ^ 2 = α ^ 8 by ring, show (α ^ 8) ^ 2 = α ^ 16 by ring, hpow16 α]
    calc γ + γ ^ 2 + γ ^ 4 + γ ^ 8
        = (α + α ^ 2) + (α ^ 2 + α ^ 4) + (α ^ 4 + α ^ 8) + (α ^ 8 + α) := by
            rw [h2, h4, h8]
      _ = (α + α) + (α ^ 2 + α ^ 2) + (α ^ 4 + α ^ 4) + (α ^ 8 + α ^ 8) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have htr₂ : ∀ y : K,
      Algebra.trace K E (γ * ((X : K[X]).map (algebraMap K E)).eval (algebraMap K E y)) = 0 := by
    intro y
    simp only [Polynomial.map_X, eval_X, mul_comm γ, ← Algebra.smul_def, map_smul, hγ_tr,
      smul_zero]
  refine ⟨γ, hγ_ne, htr₂, fun hcyc ↦ ?_⟩
  have hL₁lin : (X ^ 4 : K[X]).IsQLinearized (Nat.card K) := by
    rw [Nat.card_zmod]
    exact IsQLinearized.X_pow 2 2
  have hL₁cyc : IsCyclePermPoly ((X ^ 4 : K[X]).map (algebraMap K E)) 2 := by
    rw [isCyclePermPoly_iff]
    refine ⟨by decide, fun x ↦ ?_⟩
    simp only [Polynomial.map_pow, map_X, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, eval_pow, eval_X]
    rw [← pow_mul]
    exact hpow16 x
  have hcomm₁ : ∀ x : E,
      algebraMap K E (Algebra.trace K E
        (((X ^ 4 : K[X]).map (algebraMap K E)).eval x)) =
        ((X ^ 4 : K[X]).map (algebraMap K E)).eval
          (algebraMap K E (Algebra.trace K E x)) :=
    map_isQLinearized_comm_trace hL₁lin
  have hsum := (linearized_add_linearizedTrace_isCyclePermPoly_iff (by decide)
    ((X ^ 4 : K[X]).map (algebraMap K E)) ((X : K[X]).map (algebraMap K E))
    (hL₁lin.map (algebraMap K E)) hL₁cyc hcomm₁ γ htr₂).mp hcyc α
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Function.iterate_zero, Function.iterate_one, id_eq,
    Polynomial.map_pow, map_X, eval_pow, eval_X, hα_tr, map_one, one_pow, mul_one] at hsum
  have hγ4 : γ ^ 4 = α ^ 4 + α ^ 8 := by
    have h2 : γ ^ 2 = α ^ 2 + α ^ 4 := by
      dsimp only [γ]
      rw [hadd_sq, show (α ^ 2) ^ 2 = α ^ 4 by ring]
    rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, h2, hadd_sq,
      show (α ^ 2) ^ 2 = α ^ 4 by ring, show (α ^ 4) ^ 2 = α ^ 8 by ring]
  have h1 : (1 : E) = 0 := by
    calc (1 : E) = algebraMap K E 1 := (map_one _).symm
      _ = algebraMap K E (Algebra.trace K E α) := by rw [hα_tr]
      _ = α + α ^ 2 + α ^ 4 + α ^ 8 := htr_eq α
      _ = γ + γ ^ 4 := by dsimp only [γ]; rw [hγ4]; ring
      _ = 0 := hsum
  exact one_ne_zero h1

end ErrataCounterexamples

end Papers.arxiv_2506_21936
