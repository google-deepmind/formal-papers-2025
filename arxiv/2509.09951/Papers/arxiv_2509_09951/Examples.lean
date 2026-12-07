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
public import Papers.arxiv_2509_09951.PolyCert
public import Mathlib.RingTheory.AdjoinRoot

import Papers.arxiv_2509_09951.BaseCode
import Papers.arxiv_2509_09951.Preliminaries
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Optimal Cyclic Code Examples over $\mathbb{F}_5$ and $\mathbb{F}_7$

Formalizes Examples 3.5, 3.8, 3.9, 3.12, and 3.13 of `arXiv:2509.09951v1` (*Several new classes of
optimal $p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu), certifying:

* Irreducibility of the defining primitive polynomials over $\mathbb{F}_7$ and $\mathbb{F}_5$,
  extension field cardinalities $|\mathbb{F}_{p^4}| = p^4$, and primitivity of the roots
  $\omega \in \mathbb{F}_{p^4}^*$.
* Exact minimal polynomials $m_0(x)$, $m_s(x)$, $m_t(x)$, exact generator polynomials
  `zeroSetGenPoly ω {0, s, t}`, coset disjointness $t \notin C_s$, coset size $|C_t| = 4$,
  dimension $k = p^4 - 10$, minimum distance $d = 4$, and distance optimality for:
  - Example 3.5: $\mathcal{C}_7(0, 1201, 1208)$ with parameters $[2400, 2391, 4]$.
  - Example 3.8: $\mathcal{C}_5(0, 313, 619)$ with parameters $[624, 615, 4]$.
  - Example 3.9: $\mathcal{C}_7(0, 1201, 2351)$ with parameters $[2400, 2391, 4]$.
  - Example 3.12: $\mathcal{C}_5(0, 313, 155)$ with parameters $[624, 615, 4]$.
  - Example 3.13: $\mathcal{C}_5(0, 313, 467)$ with parameters $[624, 615, 4]$.

## Main declarations

* `Papers.«arxiv-2509.09951».prim7`, `Papers.«arxiv-2509.09951».prim5`
* `Papers.«arxiv-2509.09951».gen35`, `Papers.«arxiv-2509.09951».gen38`,
  `Papers.«arxiv-2509.09951».gen39`, `Papers.«arxiv-2509.09951».gen312`,
  `Papers.«arxiv-2509.09951».gen313`
* `Papers.«arxiv-2509.09951».prim7_irreducible`, `Papers.«arxiv-2509.09951».prim5_irreducible`
* `Papers.«arxiv-2509.09951».omega7_isPrimitiveRoot`,
  `Papers.«arxiv-2509.09951».omega5_isPrimitiveRoot`
* `Papers.«arxiv-2509.09951».card_adjoinRoot_prim7`,
  `Papers.«arxiv-2509.09951».card_adjoinRoot_prim5`
* `Papers.«arxiv-2509.09951».example_3_5_minpolys`, `Papers.«arxiv-2509.09951».example_3_5_code`
* `Papers.«arxiv-2509.09951».example_3_8_minpolys`, `Papers.«arxiv-2509.09951».example_3_8_code`
* `Papers.«arxiv-2509.09951».example_3_9_minpolys`, `Papers.«arxiv-2509.09951».example_3_9_code`,
  `Papers.«arxiv-2509.09951».example_3_9_printed_subscript_ne`
* `Papers.«arxiv-2509.09951».example_3_12_minpolys`, `Papers.«arxiv-2509.09951».example_3_12_code`
* `Papers.«arxiv-2509.09951».example_3_13_minpolys`, `Papers.«arxiv-2509.09951».example_3_13_code`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 3,
  Examples 3.5, 3.8, 3.9, 3.12, and 3.13.

## Formalization notes

* Example 3.9 (`Fang_Mengen.tex`, line 305, `arXiv:2509.09951v1`): the source prints
  $\mathcal{C}_5(0, 1201, 2351)$ for the code with $p = 7$, $m = 4$, $r = 2$, $s = 1201$,
  $t = 2351$, and parameters $[2400, 2391, 4]$. This is a typographical subscript discrepancy for
  $\mathcal{C}_7(0, 1201, 2351)$, which is what `example_3_9_code` formalizes over `ZMod 7`.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial ZMod

/-! ### Coefficient Lists for Primitive and Generator Polynomials -/

section PolynomialData

/-- Little-endian coefficient list of `X ^ 4 + 5 * X ^ 2 + 4 * X + 3` over `ZMod 7`. -/
@[expose] def prim7 : List (ZMod 7) := [3, 4, 5, 0, 1]

/-- Unfolding identity for `prim7`. -/
theorem prim7_def : prim7 = [3, 4, 5, 0, 1] := rfl

/-- Little-endian coefficient list of `X ^ 4 + 4 * X ^ 2 + 4 * X + 2` over `ZMod 5`. -/
@[expose] def prim5 : List (ZMod 5) := [2, 4, 4, 0, 1]

/-- Unfolding identity for `prim5`. -/
theorem prim5_def : prim5 = [2, 4, 4, 0, 1] := rfl

/-- Little-endian coefficient list of the degree-`9` generator polynomial over `ZMod 7` with zeros
`0`, `1201`, and `1208`. -/
@[expose] def gen35 : List (ZMod 7) := [1, 6, 5, 2, 5, 2, 5, 5, 3, 1]

/-- Unfolding identity for `gen35`. -/
theorem gen35_def : gen35 = [1, 6, 5, 2, 5, 2, 5, 5, 3, 1] := rfl

/-- Little-endian coefficient list of the degree-`9` generator polynomial over `ZMod 5` with zeros
`0`, `313`, and `619`. -/
@[expose] def gen38 : List (ZMod 5) := [4, 3, 2, 0, 1, 1, 3, 4, 1, 1]

/-- Unfolding identity for `gen38`. -/
theorem gen38_def : gen38 = [4, 3, 2, 0, 1, 1, 3, 4, 1, 1] := rfl

/-- Little-endian coefficient list of the degree-`9` generator polynomial over `ZMod 7` with zeros
`0`, `1201`, and `2351`. -/
@[expose] def gen39 : List (ZMod 7) := [6, 0, 6, 0, 5, 6, 3, 3, 5, 1]

/-- Unfolding identity for `gen39`. -/
theorem gen39_def : gen39 = [6, 0, 6, 0, 5, 6, 3, 3, 5, 1] := rfl

/-- Little-endian coefficient list of the degree-`9` generator polynomial over `ZMod 5` with zeros
`0`, `313`, and `155`. -/
@[expose] def gen312 : List (ZMod 5) := [4, 3, 0, 2, 0, 4, 0, 3, 3, 1]

/-- Unfolding identity for `gen312`. -/
theorem gen312_def : gen312 = [4, 3, 0, 2, 0, 4, 0, 3, 3, 1] := rfl

/-- Little-endian coefficient list of the degree-`9` generator polynomial over `ZMod 5` with zeros
`0`, `313`, and `467`. -/
@[expose] def gen313 : List (ZMod 5) := [4, 3, 0, 3, 2, 3, 3, 1, 0, 1]

/-- Unfolding identity for `gen313`. -/
theorem gen313_def : gen313 = [4, 3, 0, 3, 2, 3, 3, 1, 0, 1] := rfl

end PolynomialData

/-! ### Finite Extension Fields `F_{7^4}` and `F_{5^4}` and Coset / Certificate Helpers -/

section FieldCertificates

private lemma card_adjoinRoot_of_deg_four {p : ℕ} [Fact (Nat.Prime p)] {cs : List (ZMod p)}
    (hlast : cs.getLastD 0 = 1) (hlen : cs.length = 5) :
    Nat.card (AdjoinRoot (polyOfList cs)) = p ^ 4 := by
  have hmon := (monic_and_natDegree_polyOfList cs hlast).1
  have hdeg : (polyOfList cs).natDegree = 4 := by
    rw [(monic_and_natDegree_polyOfList cs hlast).2, hlen]
  have _ : Module.Finite (ZMod p) (AdjoinRoot (polyOfList cs)) :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfr : Module.finrank (ZMod p) (AdjoinRoot (polyOfList cs)) = 4 := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hfr]

private lemma cyclotomicCoset_eq_four {p n : ℕ} [NeZero n] (hp4 : (p : ZMod n) ^ 4 = 1)
    (γ : ZMod n) :
    cyclotomicCoset n p γ =
      {γ, γ * (p : ZMod n), γ * (p : ZMod n) ^ 2, γ * (p : ZMod n) ^ 3} := by
  ext x
  rw [ZMod.mem_cyclotomicCoset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : (p : ZMod n) ^ k = (p : ZMod n) ^ (k % 4) := by
      conv_lhs => rw [← Nat.div_add_mod k 4]
      rw [pow_add, pow_mul, hp4, one_pow, one_mul]
    have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · left; rw [hpow, h, pow_zero, mul_one]
    · right; left; rw [hpow, h, pow_one]
    · right; right; left; rw [hpow, h]
    · right; right; right; rw [hpow, h]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma minpoly_one_eq_polyOfList {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] :
    minpoly (ZMod p) (1 : E) = polyOfList [((p - 1 : ℕ) : ZMod p), 1] := by
  have hp_pos : 1 ≤ p := (Fact.out : Nat.Prime p).one_le
  have hm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hsum : ((p - 1 + 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel hp_pos, ZMod.natCast_self]
    push_cast at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hpoly : polyOfList [((p - 1 : ℕ) : ZMod p), 1] = (X - 1 : (ZMod p)[X]) := by
    simp only [polyOfList_cons, polyOfList_nil, mul_zero, add_zero, map_one, mul_one, hm1,
      map_neg]
    ring
  rw [hpoly]
  exact (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C (1 : ZMod p))
    (by simp) (Polynomial.monic_X_sub_C 1)).symm

private lemma zeroSetGenPoly_three_eq {p n : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {β : E} {s t : ZMod n}
    (h0 : (0 : ZMod n) ∉ ({s, t} : Finset (ZMod n)))
    (hst : s ∉ ({t} : Finset (ZMod n)))
    (m0 ms mt gen : List (ZMod p))
    (hm0 : minpoly (ZMod p) (β ^ (0 : ZMod n).val) = polyOfList m0)
    (hms : minpoly (ZMod p) (β ^ s.val) = polyOfList ms)
    (hmt : minpoly (ZMod p) (β ^ t.val) = polyOfList mt)
    (hprod : zpTrim (zpMul m0 (zpMul ms mt)) = gen) :
    zeroSetGenPoly (p := p) β {0, s, t} = polyOfList gen := by
  rw [zeroSetGenPoly_def, Finset.prod_insert h0, Finset.prod_insert hst, Finset.prod_singleton,
    hm0, hms, hmt, ← polyOfList_mul, ← polyOfList_mul, ← polyOfList_trim, hprod]

private lemma isCoprime_X_pow_sub_X_of_bezout {p : ℕ} [Fact (Nat.Prime p)]
    (cs u v : List (ZMod p)) (k : ℕ)
    (hbez : zpTrim (zpAdd (zpMul cs u)
      (zpMul (zpSub (zpPowMod [0, 1] k cs) [0, 1]) v)) = [1]) :
    IsCoprime (polyOfList cs) (X ^ k - X) := by
  have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
  have h1 : polyOfList (p := p) [1] = 1 := by simp [polyOfList_cons, polyOfList_nil]
  have heq : polyOfList cs * polyOfList u +
      (polyOfList (zpPowMod [0, 1] k cs) - X) * polyOfList v = 1 := by
    have h := congrArg polyOfList hbez
    rwa [polyOfList_trim, polyOfList_add, polyOfList_mul, polyOfList_mul, polyOfList_sub,
      h01, h1] at h
  have hdvd := polyOfList_dvd_pow_sub_powMod (p := p) [0, 1] k cs
  rw [h01] at hdvd
  rcases hdvd with ⟨q, hq⟩
  refine ⟨polyOfList u - q * polyOfList v, polyOfList v, ?_⟩
  linear_combination heq + polyOfList v * hq

private lemma irr_deg4_of_bezout_cert {p : ℕ} [Fact (Nat.Prime p)]
    (cs u1 v1 u2 v2 : List (ZMod p))
    (hlast : cs.getLastD 0 = 1) (hlen : cs.length = 5)
    (htop : zpTrim (zpPowMod [0, 1] (p ^ 4) cs) = [0, 1])
    (hbez1 : zpTrim (zpAdd (zpMul cs u1)
      (zpMul (zpSub (zpPowMod [0, 1] p cs) [0, 1]) v1)) = [1])
    (hbez2 : zpTrim (zpAdd (zpMul cs u2)
      (zpMul (zpSub (zpPowMod [0, 1] (p ^ 2) cs) [0, 1]) v2)) = [1]) :
    Irreducible (polyOfList cs) := by
  have hdeg_eq : (polyOfList cs).natDegree = 4 := by
    rw [(monic_and_natDegree_polyOfList cs hlast).2, hlen]
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (by rw [hdeg_eq]; decide), Nat.card_zmod, hdeg_eq]
  refine ⟨?_, fun d hd hd4 ↦ ?_⟩
  · have h01 : polyOfList (p := p) [0, 1] = X := by simp [polyOfList_cons, polyOfList_nil]
    have h1 := polyOfList_dvd_pow_sub_powMod (p := p) [0, 1] (p ^ 4) cs
    rw [h01, ← polyOfList_trim (zpPowMod [0, 1] (p ^ 4) cs), htop, h01] at h1
    exact h1
  · have hlt : d < 4 := lt_of_le_of_ne (Nat.le_of_dvd (by decide) hd) hd4
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
    · simp at hd
    · rw [pow_one]
      exact isCoprime_X_pow_sub_X_of_bezout cs u1 v1 p hbez1
    · exact isCoprime_X_pow_sub_X_of_bezout cs u2 v2 (p ^ 2) hbez2
    · exact absurd hd (by decide)

private def isDeg4IrrCert (p : ℕ) (cs u1 v1 u2 v2 : List (ZMod p)) : Bool :=
  zpTrim (zpPowMod [0, 1] (p ^ 4) cs) == [0, 1] &&
    zpTrim (zpAdd (zpMul cs u1) (zpMul (zpSub (zpPowMod [0, 1] p cs) [0, 1]) v1)) == [1] &&
    zpTrim (zpAdd (zpMul cs u2) (zpMul (zpSub (zpPowMod [0, 1] (p ^ 2) cs) [0, 1]) v2)) == [1]

private lemma irr_deg4_of_cert_bool {p : ℕ} [Fact (Nat.Prime p)]
    (cs u1 v1 u2 v2 : List (ZMod p))
    (hlast : cs.getLastD 0 = 1) (hlen : cs.length = 5)
    (hcert : isDeg4IrrCert p cs u1 v1 u2 v2 = true) :
    Irreducible (polyOfList cs) := by
  simp only [isDeg4IrrCert, Bool.and_eq_true, beq_iff_eq] at hcert
  exact irr_deg4_of_bezout_cert cs u1 v1 u2 v2 hlast hlen hcert.1.1 hcert.1.2 hcert.2

private lemma cert_irr_prim7 :
    isDeg4IrrCert 7 [3, 4, 5, 0, 1] [4, 3, 2] [2, 4, 0, 5] [5, 3, 5] [1, 6, 5, 2] = true := by
  decide +kernel

private lemma cert_irr_prim5 :
    isDeg4IrrCert 5 [2, 4, 4, 0, 1] [3, 2] [2, 4, 3] [3, 3, 1] [3, 4, 3, 4] = true := by
  decide +kernel

private lemma cert_prim7_pow_top :
    zpTrim (zpPowMod (p := 7) [0, 1] 2400 [3, 4, 5, 0, 1]) = [1] := by
  decide +kernel

private lemma cert_prim7_pow_proper :
    ∀ q ∈ ([2, 3, 5] : List ℕ),
      (zpTrim (zpPowMod (p := 7) [0, 1] (2400 / q) [3, 4, 5, 0, 1])).length <
        ([3, 4, 5, 0, 1] : List (ZMod 7)).length ∧
        zpTrim (zpPowMod (p := 7) [0, 1] (2400 / q) [3, 4, 5, 0, 1]) ≠ [1] := by
  decide +kernel

private lemma cert_prim5_pow_top :
    zpTrim (zpPowMod (p := 5) [0, 1] 624 [2, 4, 4, 0, 1]) = [1] := by
  decide +kernel

private lemma cert_prim5_pow_proper :
    ∀ q ∈ ([2, 3, 13] : List ℕ),
      (zpTrim (zpPowMod (p := 5) [0, 1] (624 / q) [2, 4, 4, 0, 1])).length <
        ([2, 4, 4, 0, 1] : List (ZMod 5)).length ∧
        zpTrim (zpPowMod (p := 5) [0, 1] (624 / q) [2, 4, 4, 0, 1]) ≠ [1] := by
  decide +kernel

/-- Irreducibility of `polyOfList prim7` (`X ^ 4 + 5 * X ^ 2 + 4 * X + 3`) over `ZMod 7`. -/
theorem prim7_irreducible :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Irreducible (polyOfList prim7) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [prim7_def]
  exact irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_prim7

/-- Irreducibility of `polyOfList prim5` (`X ^ 4 + 4 * X ^ 2 + 4 * X + 2`) over `ZMod 5`. -/
theorem prim5_irreducible :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Irreducible (polyOfList prim5) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [prim5_def]
  exact irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_prim5

/-- The canonical root of `polyOfList prim7` is a primitive `2400`-th root of unity. -/
theorem omega7_isPrimitiveRoot :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim7)) := ⟨prim7_irreducible⟩
    IsPrimitiveRoot (AdjoinRoot.root (polyOfList prim7)) 2400 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine adjoinRoot_isPrimitiveRoot_of_cert (p := 7) (n := 2400) (cs := prim7)
    rfl prim7_irreducible (by decide) (by simpa [prim7_def] using cert_prim7_pow_top)
    [2, 3, 5] ?_ (by simpa [prim7_def] using cert_prim7_pow_proper)
  intro q hq hdvd
  have h2400 : (2400 : ℕ) = 2 ^ 5 * (3 * 5 ^ 2) := by norm_num
  rw [h2400] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | h35
  · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h2
    simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq2]
  · rcases hq.dvd_mul.mp h35 with h3 | h5
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3]
    · have hq5 : q ∣ 5 := hq.dvd_of_dvd_pow h5
      simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq5]

/-- The canonical root of `polyOfList prim5` is a primitive `624`-th root of unity. -/
theorem omega5_isPrimitiveRoot :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    IsPrimitiveRoot (AdjoinRoot.root (polyOfList prim5)) 624 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine adjoinRoot_isPrimitiveRoot_of_cert (p := 5) (n := 624) (cs := prim5)
    rfl prim5_irreducible (by decide) (by simpa [prim5_def] using cert_prim5_pow_top)
    [2, 3, 13] ?_ (by simpa [prim5_def] using cert_prim5_pow_proper)
  intro q hq hdvd
  have h624 : (624 : ℕ) = 2 ^ 4 * (3 * 13) := by norm_num
  rw [h624] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | h313
  · have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow h2
    simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq2]
  · rcases hq.dvd_mul.mp h313 with h3 | h13
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3]
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h13]

/-- The quotient field `AdjoinRoot (polyOfList prim7)` has cardinality `7 ^ 4`. -/
theorem card_adjoinRoot_prim7 :
    Nat.card (AdjoinRoot (polyOfList prim7)) = 7 ^ 4 := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact card_adjoinRoot_of_deg_four (p := 7) (cs := prim7) rfl rfl

/-- The quotient field `AdjoinRoot (polyOfList prim5)` has cardinality `5 ^ 4`. -/
theorem card_adjoinRoot_prim5 :
    Nat.card (AdjoinRoot (polyOfList prim5)) = 5 ^ 4 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact card_adjoinRoot_of_deg_four (p := 5) (cs := prim5) rfl rfl

end FieldCertificates

/-! ### Weight-3 Nonexistence Helpers for `m = 4` Optimality -/

section WeightThreeHelpers

private lemma add_pow_char_pow' {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (r : ℕ) (a b : E) :
    (a + b) ^ (p ^ r) = a ^ (p ^ r) + b ^ (p ^ r) := by
  have _ : CharP E p := charP_of_algebra_zmod
  exact add_pow_char_pow a b p r

private lemma add_pow_char' {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (a b : E) : (a + b) ^ p = a ^ p + b ^ p := by
  simpa only [pow_one] using add_pow_char_pow' 1 a b

private lemma sub_pow_char_pow' {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (r : ℕ) (a b : E) :
    (a - b) ^ (p ^ r) = a ^ (p ^ r) - b ^ (p ^ r) := by
  have _ : CharP E p := charP_of_algebra_zmod
  exact sub_pow_char_pow a b r

private lemma sub_pow_char' {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (a b : E) : (a - b) ^ p = a ^ p - b ^ p := by
  simpa only [pow_one] using sub_pow_char_pow' 1 a b

private lemma algebraMap_zmod_pow_prime {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (d : ZMod p) :
    (algebraMap (ZMod p) E d) ^ p = algebraMap (ZMod p) E d := by
  simpa only [pow_one] using algebraMap_zmod_pow_prime_pow d 1

private lemma wlog_three_zero_m4 {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ 4) (t : ZMod (p ^ 4 - 1))
    (h111 : ∀ {e₂ e₃ : ZMod p} {y₁ y₂ y₃ : E}, e₂ ≠ 0 → e₃ ≠ 0 →
      y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 → y₂ ≠ y₃ →
      1 + algebraMap (ZMod p) E e₂ + algebraMap (ZMod p) E e₃ = 0 →
      y₁ + algebraMap (ZMod p) E e₂ * y₂ + algebraMap (ZMod p) E e₃ * y₃ = 0 →
      y₁ ^ t.val + algebraMap (ZMod p) E e₂ * y₂ ^ t.val +
        algebraMap (ZMod p) E e₃ * y₃ ^ t.val = 0 →
      quadraticChar E y₁ = 1 → quadraticChar E y₂ = 1 → quadraticChar E y₃ = 1 → False)
    (h11m1 : ∀ {e₂ e₃ : ZMod p} {y₁ y₂ y₃ : E}, e₂ ≠ 0 → e₃ ≠ 0 →
      y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 →
      1 + algebraMap (ZMod p) E e₂ + algebraMap (ZMod p) E e₃ = 0 →
      y₁ + algebraMap (ZMod p) E e₂ * y₂ - algebraMap (ZMod p) E e₃ * y₃ = 0 →
      y₁ ^ t.val + algebraMap (ZMod p) E e₂ * y₂ ^ t.val +
        algebraMap (ZMod p) E e₃ * y₃ ^ t.val = 0 →
      quadraticChar E y₁ = 1 → quadraticChar E y₂ = 1 → quadraticChar E y₃ = -1 → False) :
    ∀ (d₂ d₃ : ZMod p) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0 →
      x₁ ^ ((p ^ 4 + 1) / 2) + algebraMap (ZMod p) E d₂ * x₂ ^ ((p ^ 4 + 1) / 2) +
        algebraMap (ZMod p) E d₃ * x₃ ^ ((p ^ 4 + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod p) E d₂ * x₂ ^ t.val +
        algebraMap (ZMod p) E d₃ * x₃ ^ t.val = 0 → False := by
  intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ _ _ hx₂₃ h1d hs ht
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have hpow_s : ∀ x : E, (quadraticChar E x : E) * x = x ^ ((p ^ 4 + 1) / 2) := fun x ↦
    (pow_add_one_div_two_eq_quadraticChar_mul hring hcard x).symm
  have hf : (quadraticChar E x₁ : E) * x₁ +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * x₂) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * x₃) = 0 := by
    simpa only [hpow_s] using hs
  refine wlog_quadraticChar_three hd₂ hd₃ hx₁ hx₂ hx₃ hx₂₃ (f := id) (g := (· ^ t.val))
    h1d hf ht ?_ ?_ ?_
  · intro e₂ e₃ y₁ y₂ y₃ u _ hfy hgy
    refine ⟨?_, ?_⟩
    · simp only [id_eq, hpow_s] at hfy ⊢
      calc (u * y₁) ^ ((p ^ 4 + 1) / 2) +
            algebraMap (ZMod p) E e₂ * (u * y₂) ^ ((p ^ 4 + 1) / 2) +
            algebraMap (ZMod p) E e₃ * (u * y₃) ^ ((p ^ 4 + 1) / 2)
          = u ^ ((p ^ 4 + 1) / 2) * (y₁ ^ ((p ^ 4 + 1) / 2) +
              algebraMap (ZMod p) E e₂ * y₂ ^ ((p ^ 4 + 1) / 2) +
              algebraMap (ZMod p) E e₃ * y₃ ^ ((p ^ 4 + 1) / 2)) := by
              simp only [mul_pow]; ring
        _ = 0 := by rw [hfy, mul_zero]
    · calc (u * y₁) ^ t.val + algebraMap (ZMod p) E e₂ * (u * y₂) ^ t.val +
            algebraMap (ZMod p) E e₃ * (u * y₃) ^ t.val
          = u ^ t.val * (y₁ ^ t.val + algebraMap (ZMod p) E e₂ * y₂ ^ t.val +
              algebraMap (ZMod p) E e₃ * y₃ ^ t.val) := by
              simp only [mul_pow]; ring
        _ = 0 := by rw [hgy, mul_zero]
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ hy₁ hy₂ hy₃ hy₂₃ h1e hfy hgy hq₁ hq₂ hq₃
    simp only [id_eq, hq₁, hq₂, hq₃, Int.cast_one, one_mul] at hfy
    exact h111 he₂ he₃ hy₁ hy₂ hy₃ hy₂₃ h1e hfy hgy hq₁ hq₂ hq₃
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ hy₁ hy₂ hy₃ h1e hfy hgy hq₁ hq₂ hq₃
    simp only [id_eq, hq₁, hq₂, hq₃, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hfy
    have hfy' : y₁ + algebraMap (ZMod p) E e₂ * y₂ - algebraMap (ZMod p) E e₃ * y₃ = 0 := by
      linear_combination hfy
    exact h11m1 he₂ he₃ hy₁ hy₂ hy₃ h1e hfy' hgy hq₁ hq₂ hq₃

private lemma no_weight_three_class1_m4_r1 {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ 4) (t : ZMod (p ^ 4 - 1))
    (ht : t.val = (p ^ 4 - 1) / 2 + p + 1) :
    ∀ (d₂ d₃ : ZMod p) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0 →
      x₁ ^ ((p ^ 4 + 1) / 2) + algebraMap (ZMod p) E d₂ * x₂ ^ ((p ^ 4 + 1) / 2) +
        algebraMap (ZMod p) E d₃ * x₃ ^ ((p ^ 4 + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod p) E d₂ * x₂ ^ t.val +
        algebraMap (ZMod p) E d₃ * x₃ ^ t.val = 0 → False := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have hs_eq : (p ^ 4 - 1) / 2 + 1 = (p ^ 4 + 1) / 2 := by
    have hP_odd : Odd (p ^ 4) := hp_odd.pow
    rcases hP_odd with ⟨u, hu⟩
    omega
  have hpow_t : ∀ x : E, x ^ t.val = (quadraticChar E x : E) * x ^ (p + 1) := fun x ↦ by
    have hexp : t.val = (p ^ 4 + 1) / 2 + p := by omega
    rw [hexp, pow_add, pow_add_one_div_two_eq_quadraticChar_mul hring hcard x, mul_assoc,
      ← pow_succ', add_comm p 1]
  refine wlog_three_zero_m4 hp hcard t ?_ ?_
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ _ _ _ hy₂₃ h1e hfy hgy hq₁ hq₂ hq₃
    set D₂ := algebraMap (ZMod p) E e₂
    set D₃ := algebraMap (ZMod p) E e₃
    have hD₂ : D₂ ≠ 0 := algebraMap_zmod_ne_zero he₂
    have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero he₃
    rw [hpow_t, hpow_t, hpow_t, hq₁, hq₂, hq₃] at hgy
    simp only [Int.cast_one, one_mul] at hgy
    have hy1_eq : y₁ = -(D₂ * y₂ + D₃ * y₃) := by linear_combination hfy
    have hy1_p : y₁ ^ p = -(D₂ * y₂ ^ p + D₃ * y₃ ^ p) := by
      rw [hy1_eq, hp_odd.neg_pow, add_pow_char', mul_pow, mul_pow,
        algebraMap_zmod_pow_prime, algebraMap_zmod_pow_prime]
    have hy1_p1 : y₁ ^ (p + 1) = (D₂ * y₂ ^ p + D₃ * y₃ ^ p) * (D₂ * y₂ + D₃ * y₃) := by
      rw [pow_succ', hy1_p, hy1_eq, neg_mul_neg]; ring
    rw [hy1_p1] at hgy
    have hfac : -D₂ * D₃ * ((y₂ ^ p - y₃ ^ p) * (y₂ - y₃)) = 0 := by
      have hsq2 : D₂ ^ 2 + D₂ = -D₂ * D₃ := by linear_combination D₂ * h1e
      have hsq3 : D₃ ^ 2 + D₃ = -D₂ * D₃ := by linear_combination D₃ * h1e
      rw [pow_succ', pow_succ'] at hgy
      linear_combination hgy - (y₂ ^ p * y₂) * hsq2 - (y₃ ^ p * y₃) * hsq3
    have hzero := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (neg_ne_zero.mpr hD₂) hD₃)
    have hpow_sub : (y₂ - y₃) ^ (p + 1) = 0 := by
      rw [pow_succ', sub_pow_char', mul_comm]
      exact hzero
    exact hy₂₃ (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow_sub))
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ _ hy₂ hy₃ h1e hfy hgy hq₁ hq₂ hq₃
    set D₂ := algebraMap (ZMod p) E e₂
    set D₃ := algebraMap (ZMod p) E e₃
    have hD₂ : D₂ ≠ 0 := algebraMap_zmod_ne_zero he₂
    have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero he₃
    rw [hpow_t, hpow_t, hpow_t, hq₁, hq₂, hq₃] at hgy
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hgy
    have hy1_eq : y₁ = -D₂ * y₂ + D₃ * y₃ := by linear_combination hfy
    have hy1_p : y₁ ^ p = -D₂ * y₂ ^ p + D₃ * y₃ ^ p := by
      rw [hy1_eq, add_pow_char', mul_pow, mul_pow, hp_odd.neg_pow,
        algebraMap_zmod_pow_prime, algebraMap_zmod_pow_prime]
    have hy1_p1 : y₁ ^ (p + 1) = (-D₂ * y₂ ^ p + D₃ * y₃ ^ p) * (-D₂ * y₂ + D₃ * y₃) := by
      rw [pow_succ', hy1_p, hy1_eq]; ring
    rw [hy1_p1] at hgy
    have hfac : -D₃ * (D₂ * ((y₂ + y₃) ^ p * (y₂ + y₃)) + 2 * (y₃ ^ p * y₃)) = 0 := by
      have hsq2 : D₂ ^ 2 + D₂ = -D₂ * D₃ := by linear_combination D₂ * h1e
      have hsq3 : D₃ ^ 2 - D₃ = -D₂ * D₃ - 2 * D₃ := by linear_combination D₃ * h1e
      rw [pow_succ', pow_succ'] at hgy
      rw [add_pow_char']
      linear_combination hgy - (y₂ ^ p * y₂) * hsq2 - (y₃ ^ p * y₃) * hsq3
    have hmain : D₂ * (y₂ + y₃) ^ (p + 1) + 2 * y₃ ^ (p + 1) = 0 := by
      rw [pow_succ', pow_succ', mul_comm (y₂ + y₃), mul_comm y₃]
      exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hD₃)
    set θ : E := (y₂ + y₃) / y₃
    have hθ_pow : D₂ * θ ^ (p + 1) + 2 = 0 := by
      have hy3p1 : y₃ ^ (p + 1) ≠ 0 := pow_ne_zero _ hy₃
      apply mul_right_cancel₀ hy3p1
      rw [zero_mul, add_mul, mul_assoc, div_pow, div_mul_cancel₀ _ hy3p1]
      exact hmain
    have hθ_p1 : θ ^ (p + 1) = algebraMap (ZMod p) E (-2 * e₂⁻¹) := by
      rw [map_mul, map_neg, map_ofNat, map_inv₀]
      have hinv : D₂⁻¹ * D₂ = 1 := inv_mul_cancel₀ hD₂
      calc θ ^ (p + 1) = D₂⁻¹ * (D₂ * θ ^ (p + 1)) := by rw [← mul_assoc, hinv, one_mul]
        _ = D₂⁻¹ * (-2) := by rw [eq_neg_of_add_eq_zero_left hθ_pow]
        _ = -2 * D₂⁻¹ := mul_comm _ _
    have hθ_p2 : θ ^ (p ^ 2 - 1) = 1 := by
      have hpow_exp : p ^ 2 - 1 = (p + 1) * (p - 1) := by
        zify [show 1 ≤ p from hp_prime.one_le, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp_prime.pos]
        ring
      have h2_zmod : (-2 : ZMod p) ≠ 0 := fun h2 ↦
        two_ne_zero_of_ge_five hp (neg_eq_zero.mp (by
          simpa only [map_neg, map_ofNat, map_zero] using congrArg (algebraMap (ZMod p) E) h2))
      rw [hpow_exp, pow_mul, hθ_p1, ← map_pow,
        ZMod.pow_card_sub_one_eq_one (mul_ne_zero h2_zmod (inv_ne_zero he₂)), map_one]
    have hθ_frob2 : θ ^ (p ^ 2) = θ := by
      have h0 : θ ^ (p ^ 2 - 1) * θ = θ := by rw [hθ_p2, one_mul]
      rwa [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 p hp_prime.pos)] at h0
    have hθ1_frob2 : (θ - 1) ^ (p ^ 2) = θ - 1 := by
      rw [sub_pow_char_pow' 2, one_pow, hθ_frob2]
    have hθ1_ne0 : θ - 1 ≠ 0 := by
      have hsub : θ - 1 = y₂ / y₃ := by rw [div_sub_one hy₃, add_sub_cancel_right]
      rw [hsub]
      exact div_ne_zero hy₂ hy₃
    have hθ1_p2 : (θ - 1) ^ (p ^ 2 - 1) = 1 := by
      apply mul_right_cancel₀ hθ1_ne0
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 p hp_prime.pos), hθ1_frob2, one_mul]
    have hθ1_s : (θ - 1) ^ ((p ^ 4 + 1) / 2) = θ - 1 := by
      have hp2_even : 2 ∣ p ^ 2 + 1 := Even.two_dvd (by
        rcases hp_odd with ⟨u, rfl⟩
        refine ⟨2 * u ^ 2 + 2 * u + 1, by ring⟩)
      have hexp : (p ^ 4 + 1) / 2 = (p ^ 2 - 1) * ((p ^ 2 + 1) / 2) + 1 := by
        rcases hp2_even with ⟨k, hk⟩
        have h2 : (p ^ 2 + 1) / 2 = k := by omega
        have h3 : p ^ 4 + 1 = 2 * ((p ^ 2 - 1) * k + 1) := by
          zify [show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp_prime.pos]
          have h1z : (p : ℤ) ^ 2 + 1 = 2 * (k : ℤ) := by exact_mod_cast hk
          nlinarith
        rw [h2, h3, Nat.mul_div_right _ (by decide)]
      rw [hexp, pow_succ, pow_mul, hθ1_p2, one_pow, one_mul]
    have hy2_eq : y₂ = (θ - 1) * y₃ := by
      have hsub : θ - 1 = y₂ / y₃ := by rw [div_sub_one hy₃, add_sub_cancel_right]
      rw [hsub, div_mul_cancel₀ _ hy₃]
    have hy2_s : y₂ ^ ((p ^ 4 + 1) / 2) = y₂ := by
      rw [pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₂, hq₂, Int.cast_one, one_mul]
    have hy3_s : y₃ ^ ((p ^ 4 + 1) / 2) = -y₃ := by
      rw [pow_add_one_div_two_eq_quadraticChar_mul hring hcard y₃, hq₃, Int.cast_neg,
        Int.cast_one, neg_mul, one_mul]
    have hcon : y₂ = -y₂ := by
      calc y₂ = y₂ ^ ((p ^ 4 + 1) / 2) := hy2_s.symm
        _ = ((θ - 1) * y₃) ^ ((p ^ 4 + 1) / 2) := by rw [hy2_eq]
        _ = (θ - 1) ^ ((p ^ 4 + 1) / 2) * y₃ ^ ((p ^ 4 + 1) / 2) := mul_pow _ _ _
        _ = (θ - 1) * (-y₃) := by rw [hθ1_s, hy3_s]
        _ = -((θ - 1) * y₃) := by ring
        _ = -y₂ := by rw [hy2_eq]
    have h2y : 2 * y₂ = 0 := by linear_combination hcon
    exact hy₂ ((mul_eq_zero.mp h2y).resolve_left (two_ne_zero_of_ge_five hp))

private lemma class2_w_mul {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E] [Algebra (ZMod p) E]
    (r : ℕ) (hpr_odd : Odd (p ^ r)) (e₂ e₃ : ZMod p) {y₁ y₂ y₃ : E}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (sgn : E) (hsgn : sgn ^ (p ^ r) = sgn)
    (hfy : y₁ + algebraMap (ZMod p) E e₂ * y₂ + sgn * (algebraMap (ZMod p) E e₃ * y₃) = 0)
    (hgy : (y₁⁻¹) ^ (p ^ r) + algebraMap (ZMod p) E e₂ * (y₂⁻¹) ^ (p ^ r) +
      algebraMap (ZMod p) E e₃ * (y₃⁻¹) ^ (p ^ r) = 0) :
    let D₂ := algebraMap (ZMod p) E e₂
    let D₃ := algebraMap (ZMod p) E e₃
    let w : E := (y₃⁻¹ / y₂⁻¹) ^ (p ^ r)
    w ≠ 0 ∧ (-D₂ - D₃ * w) * (-D₂ * w - sgn * D₃) = w := by
  intro D₂ D₃ w
  set z₁ := y₁⁻¹
  set z₂ := y₂⁻¹
  set z₃ := y₃⁻¹
  have hw_ne0 : w ≠ 0 := pow_ne_zero _ (div_ne_zero (inv_ne_zero hy₃) (inv_ne_zero hy₂))
  have hz₁_f : z₁⁻¹ = -D₂ * z₂⁻¹ - sgn * (D₃ * z₃⁻¹) := by
    simp only [z₁, z₂, z₃, inv_inv]
    linear_combination hfy
  have hz₁_pr : z₁ ^ (p ^ r) = (-D₂ * z₂ - D₃ * z₃) ^ (p ^ r) := by
    have h1 : z₁ ^ (p ^ r) = -(D₂ * z₂ ^ (p ^ r) + D₃ * z₃ ^ (p ^ r)) := by
      linear_combination hgy
    have h2 : (-D₂ * z₂ - D₃ * z₃) ^ (p ^ r) = -(D₂ * z₂ ^ (p ^ r) + D₃ * z₃ ^ (p ^ r)) := by
      rw [sub_pow_char_pow' r, mul_pow, mul_pow, hpr_odd.neg_pow,
        algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow]
      ring
    exact h1.trans h2.symm
  have hz₁_inv_pr : (z₁ ^ (p ^ r))⁻¹ = (-D₂ * z₂⁻¹ - sgn * (D₃ * z₃⁻¹)) ^ (p ^ r) := by
    rw [← inv_pow, hz₁_f]
  have hprod1 : (-D₂ * z₂ ^ (p ^ r) - D₃ * z₃ ^ (p ^ r)) *
      (-D₂ * (z₂ ^ (p ^ r))⁻¹ - sgn * (D₃ * (z₃ ^ (p ^ r))⁻¹)) = 1 := by
    have hA : (-D₂ * z₂ - D₃ * z₃) ^ (p ^ r) = -D₂ * z₂ ^ (p ^ r) - D₃ * z₃ ^ (p ^ r) := by
      rw [sub_pow_char_pow' r, mul_pow, mul_pow, hpr_odd.neg_pow,
        algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow]
    have hB : (-D₂ * z₂⁻¹ - sgn * (D₃ * z₃⁻¹)) ^ (p ^ r) =
        -D₂ * (z₂ ^ (p ^ r))⁻¹ - sgn * (D₃ * (z₃ ^ (p ^ r))⁻¹) := by
      rw [sub_pow_char_pow' r, mul_pow, mul_pow, mul_pow, hpr_odd.neg_pow, hsgn,
        algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow, inv_pow, inv_pow]
      ring
    rw [← hA, ← hB, ← hz₁_pr, ← hz₁_inv_pr, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hy₁))]
  have hw_mul : (-D₂ - D₃ * w) * (-D₂ - sgn * (D₃ * w⁻¹)) = 1 := by
    have hz2r : z₂ ^ (p ^ r) ≠ 0 := pow_ne_zero _ (inv_ne_zero hy₂)
    have hzw : z₃ ^ (p ^ r) = w * z₂ ^ (p ^ r) := by
      rw [show w = z₃ ^ (p ^ r) / z₂ ^ (p ^ r) from div_pow z₃ z₂ (p ^ r), div_mul_cancel₀ _ hz2r]
    have hzwi : (z₃ ^ (p ^ r))⁻¹ = w⁻¹ * (z₂ ^ (p ^ r))⁻¹ := by rw [hzw, mul_inv, mul_comm]
    have hid : (-D₂ - D₃ * w) * (-D₂ - sgn * (D₃ * w⁻¹)) =
        (-D₂ * z₂ ^ (p ^ r) - D₃ * z₃ ^ (p ^ r)) *
          (-D₂ * (z₂ ^ (p ^ r))⁻¹ - sgn * (D₃ * (z₃ ^ (p ^ r))⁻¹)) := by
      rw [hzwi, hzw]
      have hl : (-D₂ * z₂ ^ (p ^ r) - D₃ * (w * z₂ ^ (p ^ r))) =
          (-D₂ - D₃ * w) * z₂ ^ (p ^ r) := by ring
      have hr : (-D₂ * (z₂ ^ (p ^ r))⁻¹ - sgn * (D₃ * (w⁻¹ * (z₂ ^ (p ^ r))⁻¹))) =
          (-D₂ - sgn * (D₃ * w⁻¹)) * (z₂ ^ (p ^ r))⁻¹ := by ring
      rw [hl, hr, mul_mul_mul_comm, mul_inv_cancel₀ hz2r, mul_one]
    rw [hid, hprod1]
  refine ⟨hw_ne0, ?_⟩
  have h1 : (-D₂ - D₃ * w) * (-D₂ * w - sgn * D₃) =
      ((-D₂ - D₃ * w) * (-D₂ - sgn * (D₃ * w⁻¹))) * w := by
    rw [mul_assoc]; congr 1
    rw [sub_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hw_ne0, mul_one]
  rw [h1, hw_mul, one_mul]

private lemma no_weight_three_class2_m4 {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E]
    (hcard : Fintype.card E = p ^ 4) (r : ℕ) (t : ZMod (p ^ 4 - 1))
    (ht : t.val + p ^ r = p ^ 4 - 1) :
    ∀ (d₂ d₃ : ZMod p) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0 →
      x₁ ^ ((p ^ 4 + 1) / 2) + algebraMap (ZMod p) E d₂ * x₂ ^ ((p ^ 4 + 1) / 2) +
        algebraMap (ZMod p) E d₃ * x₃ ^ ((p ^ 4 + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod p) E d₂ * x₂ ^ t.val +
        algebraMap (ZMod p) E d₃ * x₃ ^ t.val = 0 → False := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hpr_odd : Odd (p ^ r) := hp_odd.pow
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have hpow_t : ∀ y : E, y ≠ 0 → y ^ t.val = (y⁻¹) ^ (p ^ r) := fun y hy ↦ by
    have h1 : y ^ (p ^ 4 - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one y hy
    have hmul : y ^ t.val * y ^ (p ^ r) = 1 := by rw [← pow_add, ht, h1]
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hmul
  refine wlog_three_zero_m4 hp hcard t ?_ ?_
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ hy₁ hy₂ hy₃ hy₂₃ h1e hfy hgy _ _ _
    set D₂ := algebraMap (ZMod p) E e₂
    set D₃ := algebraMap (ZMod p) E e₃
    have hD₂ : D₂ ≠ 0 := algebraMap_zmod_ne_zero he₂
    have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero he₃
    rw [hpow_t y₁ hy₁, hpow_t y₂ hy₂, hpow_t y₃ hy₃] at hgy
    obtain ⟨_, hw_mul'⟩ := class2_w_mul r hpr_odd e₂ e₃ hy₁ hy₂ hy₃ 1 (one_pow _)
      (by simpa only [one_mul] using hfy) hgy
    set w : E := (y₃⁻¹ / y₂⁻¹) ^ (p ^ r)
    have hsq : D₂ * D₃ * (w - 1) ^ 2 = 0 := by
      have hsum_sq : D₂ ^ 2 + D₃ ^ 2 - 1 = -2 * D₂ * D₃ := by
        linear_combination (D₂ + D₃ - 1) * h1e
      linear_combination hw_mul' - w * hsum_sq
    have hw1 : w = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsq).resolve_left
      (mul_ne_zero hD₂ hD₃)))
    have hz_eq : (y₃⁻¹) ^ (p ^ r) = (y₂⁻¹) ^ (p ^ r) := by
      have h1 : (y₃⁻¹ / y₂⁻¹) ^ (p ^ r) = 1 := hw1
      rw [div_pow] at h1
      exact (div_eq_one_iff_eq (pow_ne_zero _ (inv_ne_zero hy₂))).mp h1
    exact hy₂₃ (inv_inj.mp (frobenius_pow_injective r hz_eq).symm)
  · intro e₂ e₃ y₁ y₂ y₃ he₂ he₃ hy₁ hy₂ hy₃ h1e hfy hgy hq₁ hq₂ hq₃
    set D₂ := algebraMap (ZMod p) E e₂
    set D₃ := algebraMap (ZMod p) E e₃
    have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero he₃
    rw [hpow_t y₁ hy₁, hpow_t y₂ hy₂, hpow_t y₃ hy₃] at hgy
    obtain ⟨hw_ne0, hw_mul'⟩ := class2_w_mul r hpr_odd e₂ e₃ hy₁ hy₂ hy₃ (-1)
      hpr_odd.neg_one_pow (by linear_combination hfy) hgy
    set w : E := (y₃⁻¹ / y₂⁻¹) ^ (p ^ r)
    have hquad : algebraMap (ZMod p) E e₂ * w ^ 2 + algebraMap (ZMod p) E 2 * w +
        algebraMap (ZMod p) E (-e₂) = 0 := by
      have hdiff_sq : D₂ ^ 2 - D₃ ^ 2 - 1 = 2 * D₃ := by
        linear_combination (D₂ - D₃ - 1) * h1e
      have hfac : D₃ * (D₂ * w ^ 2 + 2 * w - D₂) = 0 := by
        linear_combination hw_mul' - w * hdiff_sq
      have hzero := (mul_eq_zero.mp hfac).resolve_left hD₃
      simpa only [map_ofNat, map_neg, sub_eq_add_neg] using hzero
    have hw_frob : w ^ (p ^ 2) = w := by
      have h := lemma_2_5_root_quadratic_pow_sq (K := ZMod p) (E := E) (Or.inl he₂) hquad
      rwa [Nat.card_zmod] at h
    have hw_half : w ^ ((p ^ 4 - 1) / 2) = 1 := by
      have h2 := lemma_2_6_pow_sub_one_div_two_eq_one (q := p ^ 2) (m := 2)
        hp_odd.pow (by nlinarith [hp]) ⟨1, rfl⟩ hw_ne0 hw_frob
      rw [← pow_mul p 2 2, show 2 * 2 = 4 by decide] at h2
      exact h2
    have hq_w_E : (quadraticChar E w : E) = 1 := by
      rw [quadraticChar_eq_pow_of_char_ne_two' hring w, hcard]
      have hdiv : p ^ 4 / 2 = (p ^ 4 - 1) / 2 := by
        rcases hp_odd.pow (n := 4) with ⟨u, hu⟩
        omega
      rw [hdiv, hw_half]
    have hq_w : quadraticChar E w = 1 := by
      rcases quadraticChar_dichotomy hw_ne0 with h | h
      · exact h
      · rw [h, Int.cast_neg, Int.cast_one] at hq_w_E
        exact absurd (by linear_combination -hq_w_E : (2 : E) = 0) (two_ne_zero_of_ge_five hp)
    have hq_y3_inv : quadraticChar E y₃⁻¹ = -1 := by
      have h1 : quadraticChar E y₃ * quadraticChar E y₃⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy₃, map_one]
      rw [hq₃] at h1
      omega
    have hq_w' : quadraticChar E w = -1 := by
      have hw_eq : w = (y₂ * y₃⁻¹) ^ (p ^ r) := by
        simp only [w, div_eq_mul_inv, inv_inv, mul_comm]
      rw [hw_eq, map_pow, map_mul, hq₂, hq_y3_inv, one_mul, hpr_odd.neg_one_pow]
    omega

private lemma zmod5_one_to_four_ne0 :
    (1 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ 0 ∧ (4 : ZMod 5) ≠ 0 := by
  decide

private lemma zmod5_sq_eq_one_iff (q : ZMod 5) (hq : q ^ 2 = 1) : q = 1 ∨ q = -1 := by
  revert q
  decide

private lemma quarticChar_mem_zmod_five {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 5) E]
    (hcard : Fintype.card E = 5 ^ 4) {y : E} (hy : y ≠ 0) :
    ∃ q : ZMod 5, q ≠ 0 ∧ quarticChar E y = algebraMap (ZMod 5) E q := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : CharP E 5 := charP_of_algebra_zmod
  have h5 : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have hq4 : (quarticChar E y) ^ 4 = 1 := by
    rw [quarticChar_def, hcard, ← pow_mul]
    have hexp : (5 ^ 4 - 1) / 4 * 4 = 5 ^ 4 - 1 := by decide
    rw [hexp, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one y hy
  set η := quarticChar E y
  have hfac : (η - 1) * (η - 2) * (η - 3) * (η - 4) = 0 := by
    calc (η - 1) * (η - 2) * (η - 3) * (η - 4)
        = (η ^ 4 - 1) - 5 * (2 * η ^ 3 - 7 * η ^ 2 + 10 * η - 5) := by ring
      _ = 0 := by rw [hq4, sub_self, h5, zero_mul, sub_zero]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact ⟨1, zmod5_one_to_four_ne0.1, by simpa only [map_one] using sub_eq_zero.mp h1⟩
      · exact ⟨2, zmod5_one_to_four_ne0.2.1, by simpa only [map_ofNat] using sub_eq_zero.mp h2⟩
    · exact ⟨3, zmod5_one_to_four_ne0.2.2.1, by simpa only [map_ofNat] using sub_eq_zero.mp h3⟩
  · exact ⟨4, zmod5_one_to_four_ne0.2.2.2, by simpa only [map_ofNat] using sub_eq_zero.mp h4⟩

private lemma quad_y1_of_class3_sys {E : Type*} [Field E] [Algebra (ZMod 5) E]
    [Algebra.IsAlgebraic (ZMod 5) E] (r : ℕ) {e₁ e₂ q₁ q₂ : ZMod 5}
    (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) {y₁ y₂ : E}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hy₁_q : y₁ ^ 156 = algebraMap (ZMod 5) E q₁)
    (hs_eq : algebraMap (ZMod 5) E e₁ * ((algebraMap (ZMod 5) E q₁) ^ 2 * y₁) +
      algebraMap (ZMod 5) E e₂ * ((algebraMap (ZMod 5) E q₂) ^ 2 * y₂) + 1 = 0)
    (ht_eq : algebraMap (ZMod 5) E e₁ * ((algebraMap (ZMod 5) E q₁) ^ r * y₁⁻¹) +
      algebraMap (ZMod 5) E e₂ * ((algebraMap (ZMod 5) E q₂) ^ r * y₂⁻¹) + 1 = 0) :
    q₁ ^ 2 = 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set E₁ := algebraMap (ZMod 5) E e₁
  set E₂ := algebraMap (ZMod 5) E e₂
  set Q₁ := algebraMap (ZMod 5) E q₁
  set Q₂ := algebraMap (ZMod 5) E q₂
  have hE₂ : E₂ ≠ 0 := algebraMap_zmod_ne_zero he₂
  have hQ₂ : Q₂ ≠ 0 := algebraMap_zmod_ne_zero hq₂
  have hlin : 1 + E₁ * Q₁ ^ 2 * y₁ = -(E₂ * Q₂ ^ 2 * y₂) := by linear_combination hs_eq
  have hlin_ne : 1 + E₁ * Q₁ ^ 2 * y₁ ≠ 0 := by
    rw [hlin]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hE₂ (pow_ne_zero 2 hQ₂)) hy₂)
  have hmul : y₁ * (1 + E₁ * Q₁ ^ 2 * y₁) *
      (E₁ * (Q₁ ^ r * y₁⁻¹) + E₂ * (Q₂ ^ r * y₂⁻¹) + 1) = 0 := by
    rw [ht_eq, mul_zero]
  have hy1_inv : y₁ * y₁⁻¹ = 1 := mul_inv_cancel₀ hy₁
  have hy2_mid : (1 + E₁ * Q₁ ^ 2 * y₁) * y₂⁻¹ = -(E₂ * Q₂ ^ 2) := by
    rw [hlin, neg_mul, mul_assoc, mul_inv_cancel₀ hy₂, mul_one]
  have hquad_E : E₁ * Q₁ ^ 2 * y₁ ^ 2 +
      (1 + E₁ ^ 2 * Q₁ ^ (r + 2) - E₂ ^ 2 * Q₂ ^ (r + 2)) * y₁ + E₁ * Q₁ ^ r = 0 := by
    have hexp : Q₁ ^ (r + 2) = Q₁ ^ r * Q₁ ^ 2 := pow_add Q₁ r 2
    have hexp2 : Q₂ ^ (r + 2) = Q₂ ^ r * Q₂ ^ 2 := pow_add Q₂ r 2
    linear_combination hmul - (1 + E₁ * Q₁ ^ 2 * y₁) * E₁ * Q₁ ^ r * hy1_inv -
      y₁ * E₂ * Q₂ ^ r * hy2_mid + y₁ * E₁ ^ 2 * hexp - y₁ * E₂ ^ 2 * hexp2
  have hquad : algebraMap (ZMod 5) E (e₁ * q₁ ^ 2) * y₁ ^ 2 +
      algebraMap (ZMod 5) E (1 + e₁ ^ 2 * q₁ ^ (r + 2) - e₂ ^ 2 * q₂ ^ (r + 2)) * y₁ +
      algebraMap (ZMod 5) E (e₁ * q₁ ^ r) = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one] using hquad_E
  have hy1_25 : y₁ ^ 25 = y₁ := by
    have h := lemma_2_5_root_quadratic_pow_sq (K := ZMod 5) (E := E)
      (Or.inl (mul_ne_zero he₁ (pow_ne_zero 2 hq₁))) hquad
    simpa only [Nat.card_zmod, show (5 : ℕ) ^ 2 = 25 by norm_num] using h
  have hy1_312 : y₁ ^ 312 = 1 := by
    have h := lemma_2_6_pow_sub_one_div_two_eq_one (q := 25) (m := 2)
      ⟨12, rfl⟩ (by decide) ⟨1, rfl⟩ hy₁ hy1_25
    simpa only [show (25 ^ 2 - 1) / 2 = 312 by norm_num] using h
  have hQ1_sq : Q₁ ^ 2 = 1 := by
    rw [← hy₁_q, ← pow_mul, show 156 * 2 = 312 by norm_num, hy1_312]
  exact (RingHom.injective (algebraMap (ZMod 5) E)) (by simpa only [map_pow, map_one] using hQ1_sq)

private lemma eta_one_neg_one_absurd {E : Type*} [Field E] [Algebra (ZMod 5) E]
    {e₁ e₂ : ZMod 5} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) {y₁ y₂ : E} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0)
    (hs_eq : algebraMap (ZMod 5) E e₁ * y₁ + algebraMap (ZMod 5) E e₂ * y₂ + 1 = 0)
    (ht_eq : algebraMap (ZMod 5) E e₁ * y₁⁻¹ - algebraMap (ZMod 5) E e₂ * y₂⁻¹ + 1 = 0)
    (hy₂_eta : y₂ ^ 156 = -1) : False := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set E₁ := algebraMap (ZMod 5) E e₁
  set E₂ := algebraMap (ZMod 5) E e₂
  have hE₁ : E₁ ≠ 0 := algebraMap_zmod_ne_zero he₁
  have hE₂ : E₂ ≠ 0 := algebraMap_zmod_ne_zero he₂
  have hE1_5 : E₁ ^ 5 = E₁ := algebraMap_zmod_pow_prime e₁
  have hE2_5 : E₂ ^ 5 = E₂ := algebraMap_zmod_pow_prime e₂
  have hlin : 1 + E₁ * y₁ = -(E₂ * y₂) := by linear_combination hs_eq
  have hy1_inv : y₁ * y₁⁻¹ = 1 := mul_inv_cancel₀ hy₁
  have hy2_mid : (1 + E₁ * y₁) * y₂⁻¹ = -E₂ := by
    rw [hlin, neg_mul, mul_assoc, mul_inv_cancel₀ hy₂, mul_one]
  have hq : E₁ * y₁ ^ 2 + (1 + E₁ ^ 2 + E₂ ^ 2) * y₁ + E₁ = 0 := by
    have hmul : y₁ * (1 + E₁ * y₁) * (E₁ * y₁⁻¹ - E₂ * y₂⁻¹ + 1) = 0 := by
      rw [ht_eq, mul_zero]
    linear_combination hmul - (1 + E₁ * y₁) * E₁ * hy1_inv + y₁ * E₂ * hy2_mid
  have hq5 : E₁ * (y₁ ^ 5) ^ 2 + (1 + E₁ ^ 2 + E₂ ^ 2) * y₁ ^ 5 + E₁ = 0 := by
    have h0 := congrArg (· ^ 5) hq
    have hc : (1 + E₁ ^ 2 + E₂ ^ 2) ^ 5 = 1 + E₁ ^ 2 + E₂ ^ 2 := by
      have h1 : (E₁ ^ 2) ^ 5 = E₁ ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hE1_5]
      have h2 : (E₂ ^ 2) ^ 5 = E₂ ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hE2_5]
      rw [add_pow_char', add_pow_char', one_pow, h1, h2]
    rw [zero_pow (by decide), add_pow_char', add_pow_char', mul_pow, mul_pow,
      ← pow_mul y₁ 2 5, mul_comm 2 5, pow_mul, hE1_5, hc] at h0
    exact h0
  by_cases h5 : y₁ ^ 5 = y₁
  · have hy2_5 : y₂ ^ 5 = y₂ := by
      have hs5 := congrArg (· ^ 5) hs_eq
      rw [zero_pow (by decide), add_pow_char', add_pow_char', mul_pow, mul_pow, one_pow,
        hE1_5, hE2_5, h5] at hs5
      exact mul_left_cancel₀ hE₂ (by linear_combination hs5 - hs_eq)
    have hy2_4 : y₂ ^ 4 = 1 := by
      apply mul_right_cancel₀ hy₂
      simpa only [← pow_succ, one_mul] using hy2_5
    have hcon : (1 : E) = -1 := by
      calc (1 : E) = (y₂ ^ 4) ^ 39 := by rw [hy2_4, one_pow]
        _ = y₂ ^ 156 := by rw [← pow_mul]
        _ = -1 := hy₂_eta
    exact two_ne_zero_of_ge_five (p := 5) (by decide) (by linear_combination hcon)
  · have hsum_prod : (y₁ ^ 5 - y₁) * (E₁ * (y₁ ^ 5 + y₁) + (1 + E₁ ^ 2 + E₂ ^ 2)) = 0 := by
      linear_combination hq5 - hq
    have hsum : E₁ * (y₁ ^ 5 + y₁) + (1 + E₁ ^ 2 + E₂ ^ 2) = 0 :=
      (mul_eq_zero.mp hsum_prod).resolve_left (sub_ne_zero.mpr h5)
    have hprod_eq : E₁ * (1 - y₁ * y₁ ^ 5) = 0 := by
      linear_combination hq - y₁ * hsum
    have hy1_6 : y₁ * y₁ ^ 5 = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp hprod_eq).resolve_left hE₁)).symm
    have hy2_5_prod : E₂ ^ 2 * (y₂ * y₂ ^ 5) = -(E₂ ^ 2) := by
      have hy2_eq : -(E₂ * y₂) = 1 + E₁ * y₁ := hlin.symm
      have hy2_5_eq : -(E₂ * y₂ ^ 5) = 1 + E₁ * y₁ ^ 5 := by
        have h0 := congrArg (· ^ 5) hy2_eq
        rw [(show Odd 5 by decide).neg_pow, mul_pow, hE2_5, add_pow_char', one_pow, mul_pow,
          hE1_5] at h0
        exact h0
      have hmul2 : (-(E₂ * y₂)) * (-(E₂ * y₂ ^ 5)) = (1 + E₁ * y₁) * (1 + E₁ * y₁ ^ 5) :=
        congrArg₂ (· * ·) hy2_eq hy2_5_eq
      linear_combination hmul2 + hsum + E₁ ^ 2 * hy1_6
    have hy2_6 : y₂ ^ 6 = -1 := by
      have hsub : E₂ ^ 2 * (y₂ ^ 6 + 1) = 0 := by
        rw [show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one]
        linear_combination hy2_5_prod
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsub).resolve_left (pow_ne_zero 2 hE₂))
    have hcon : (1 : E) = -1 := by
      calc (1 : E) = (y₂ ^ 6) ^ 26 := by rw [hy2_6, (show Even 26 by decide).neg_one_pow]
        _ = y₂ ^ 156 := by rw [← pow_mul]
        _ = -1 := hy₂_eta
    exact two_ne_zero_of_ge_five (p := 5) (by decide) (by linear_combination hcon)

private lemma no_weight_three_class3_p5_m4 {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 5) E]
    [Algebra.IsAlgebraic (ZMod 5) E] (hcard : Fintype.card E = 5 ^ 4)
    (r : ℕ) (hr : r = 1 ∨ r = 3) (t : ZMod (5 ^ 4 - 1)) (ht : t.val = r * 156 - 1) :
    ∀ (d₂ d₃ : ZMod 5) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod 5) E d₂ + algebraMap (ZMod 5) E d₃ = 0 →
      x₁ ^ ((5 ^ 4 + 1) / 2) + algebraMap (ZMod 5) E d₂ * x₂ ^ ((5 ^ 4 + 1) / 2) +
        algebraMap (ZMod 5) E d₃ * x₃ ^ ((5 ^ 4 + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod 5) E d₂ * x₂ ^ t.val +
        algebraMap (ZMod 5) E d₃ * x₃ ^ t.val = 0 → False := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ _ hx₁₃ hx₂₃ h1d hs ht_eq
  set e₁ : ZMod 5 := d₃⁻¹
  set e₂ : ZMod 5 := d₂ * d₃⁻¹
  have he₁ : e₁ ≠ 0 := inv_ne_zero hd₃
  have he₂ : e₂ ≠ 0 := mul_ne_zero hd₂ (inv_ne_zero hd₃)
  set y₁ : E := x₁ / x₃
  set y₂ : E := x₂ / x₃
  have hy₁ : y₁ ≠ 0 := div_ne_zero hx₁ hx₃
  have hy₂ : y₂ ≠ 0 := div_ne_zero hx₂ hx₃
  have hy₁_ne1 : y₁ ≠ 1 := fun h ↦ hx₁₃ ((div_eq_one_iff_eq hx₃).mp h)
  set D₂ := algebraMap (ZMod 5) E d₂
  set D₃ := algebraMap (ZMod 5) E d₃
  set E₁ := algebraMap (ZMod 5) E e₁
  set E₂ := algebraMap (ZMod 5) E e₂
  have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero hd₃
  have hE₁ : E₁ ≠ 0 := algebraMap_zmod_ne_zero he₁
  have he1 : E₁ = D₃⁻¹ := map_inv₀ (algebraMap (ZMod 5) E) d₃
  have he2 : E₂ = D₂ * D₃⁻¹ := by
    rw [show E₂ = algebraMap (ZMod 5) E (d₂ * d₃⁻¹) from rfl, map_mul, map_inv₀]
  have h1e : 1 + E₁ + E₂ = 0 := by
    have hmul : D₃⁻¹ * (1 + D₂ + D₃) = 0 := by rw [h1d, mul_zero]
    have hinv : D₃⁻¹ * D₃ = 1 := inv_mul_cancel₀ hD₃
    rw [he1, he2]
    linear_combination hmul - hinv
  have hy_div_pow : ∀ (k : ℕ) (x : E), (x / x₃) ^ k * x₃ ^ k = x ^ k := fun k x ↦ by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hx₃)]
  have hdiv_pow : ∀ (k : ℕ), x₁ ^ k + D₂ * x₂ ^ k + D₃ * x₃ ^ k = 0 →
      E₁ * y₁ ^ k + E₂ * y₂ ^ k + 1 = 0 := fun k hk ↦ by
    have hxk : x₃ ^ k ≠ 0 := pow_ne_zero k hx₃
    apply mul_right_cancel₀ (mul_ne_zero hD₃ hxk)
    rw [zero_mul, add_mul, add_mul, one_mul, he1, he2]
    have hmul1 : D₃⁻¹ * y₁ ^ k * (D₃ * x₃ ^ k) = x₁ ^ k := by
      calc D₃⁻¹ * y₁ ^ k * (D₃ * x₃ ^ k) = (D₃⁻¹ * D₃) * (y₁ ^ k * x₃ ^ k) := by ring
        _ = x₁ ^ k := by rw [inv_mul_cancel₀ hD₃, one_mul, hy_div_pow]
    have hmul2 : D₂ * D₃⁻¹ * y₂ ^ k * (D₃ * x₃ ^ k) = D₂ * x₂ ^ k := by
      calc D₂ * D₃⁻¹ * y₂ ^ k * (D₃ * x₃ ^ k) = D₂ * (D₃⁻¹ * D₃) * (y₂ ^ k * x₃ ^ k) := by ring
        _ = D₂ * x₂ ^ k := by rw [inv_mul_cancel₀ hD₃, mul_one, hy_div_pow]
    rw [hmul1, hmul2]
    linear_combination hk
  have hs_div : E₁ * y₁ ^ 313 + E₂ * y₂ ^ 313 + 1 = 0 :=
    hdiv_pow 313 (by simpa only [show (5 ^ 4 + 1) / 2 = 313 by decide] using hs)
  have ht_div : E₁ * y₁ ^ t.val + E₂ * y₂ ^ t.val + 1 = 0 := hdiv_pow t.val ht_eq
  obtain ⟨q₁, hq₁, hη₁⟩ := quarticChar_mem_zmod_five hcard hy₁
  obtain ⟨q₂, hq₂, hη₂⟩ := quarticChar_mem_zmod_five hcard hy₂
  have h156 : (Fintype.card E - 1) / 4 = 156 := by rw [hcard]; decide
  have hy₁_156 : y₁ ^ 156 = algebraMap (ZMod 5) E q₁ := by
    simpa only [quarticChar_def, h156] using hη₁
  have hy₂_156 : y₂ ^ 156 = algebraMap (ZMod 5) E q₂ := by
    simpa only [quarticChar_def, h156] using hη₂
  have hpow313 : ∀ {y : E} {q : ZMod 5}, y ^ 156 = algebraMap (ZMod 5) E q →
      y ^ 313 = (algebraMap (ZMod 5) E q) ^ 2 * y := fun {_ _} hq ↦ by
    rw [show (313 : ℕ) = 156 * 2 + 1 by decide, pow_add, pow_mul, pow_one, hq]
  have hpow_t : ∀ {y : E} {q : ZMod 5}, y ≠ 0 → y ^ 156 = algebraMap (ZMod 5) E q →
      y ^ t.val = (algebraMap (ZMod 5) E q) ^ r * y⁻¹ := fun {y q} hy hq ↦ by
    have hr_pos : 1 ≤ r * 156 := by rcases hr with rfl | rfl <;> omega
    have h1 : y ^ t.val * y = (algebraMap (ZMod 5) E q) ^ r := by
      rw [← pow_succ, ht, Nat.sub_add_cancel hr_pos, mul_comm r 156, pow_mul, hq]
    apply mul_right_cancel₀ hy
    rw [mul_assoc, inv_mul_cancel₀ hy, mul_one, h1]
  rw [hpow313 hy₁_156, hpow313 hy₂_156] at hs_div
  rw [hpow_t hy₁ hy₁_156, hpow_t hy₂ hy₂_156] at ht_div
  have hq₁_sq : q₁ ^ 2 = 1 :=
    quad_y1_of_class3_sys r he₁ he₂ hq₁ hq₂ hy₁ hy₂ hy₁_156
      (by linear_combination hs_div) (by linear_combination ht_div)
  have hq₂_sq : q₂ ^ 2 = 1 :=
    quad_y1_of_class3_sys r he₂ he₁ hq₂ hq₁ hy₂ hy₁ hy₂_156
      (by linear_combination hs_div) (by linear_combination ht_div)
  have hq₁_dich : q₁ = 1 ∨ q₁ = -1 := zmod5_sq_eq_one_iff q₁ hq₁_sq
  have hq₂_dich : q₂ = 1 ∨ q₂ = -1 := zmod5_sq_eq_one_iff q₂ hq₂_sq
  have hr_odd : Odd r := by rcases hr with rfl | rfl <;> decide
  rcases hq₁_dich with rfl | rfl <;> rcases hq₂_dich with rfl | rfl
  · simp only [map_one, one_pow] at hs_div ht_div
    have hlin : 1 + E₁ * y₁ = -(E₂ * y₂) := by linear_combination hs_div
    have hy1_inv : y₁ * y₁⁻¹ = 1 := mul_inv_cancel₀ hy₁
    have hy2_mid : (1 + E₁ * y₁) * y₂⁻¹ = -E₂ := by
      rw [hlin, neg_mul, mul_assoc, mul_inv_cancel₀ hy₂, mul_one]
    have hq_sub : E₁ * (y₁ - 1) ^ 2 = 0 := by
      have hmul : y₁ * (1 + E₁ * y₁) * (E₁ * y₁⁻¹ + E₂ * y₂⁻¹ + 1) = 0 := by
        rw [show E₁ * y₁⁻¹ + E₂ * y₂⁻¹ + 1 = E₁ * (1 * y₁⁻¹) + E₂ * (1 * y₂⁻¹) + 1 by ring,
          ht_div, mul_zero]
      have hdiff_sq : 1 + E₁ ^ 2 - E₂ ^ 2 = -2 * E₁ := by
        linear_combination (1 + E₁ - E₂) * h1e
      linear_combination hmul - (1 + E₁ * y₁) * E₁ * hy1_inv - y₁ * E₂ * hy2_mid - y₁ * hdiff_sq
    exact hy₁_ne1
      (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq_sub).resolve_left hE₁)))
  · simp only [map_one, map_neg, one_pow, hr_odd.neg_one_pow, neg_sq] at hs_div ht_div
    have hy₂_neg : y₂ ^ 156 = -1 := by simpa only [map_neg, map_one] using hy₂_156
    exact eta_one_neg_one_absurd he₁ he₂ hy₁ hy₂ (by linear_combination hs_div)
      (by linear_combination ht_div) hy₂_neg
  · simp only [map_one, map_neg, one_pow, hr_odd.neg_one_pow, neg_sq] at hs_div ht_div
    have hy₁_neg : y₁ ^ 156 = -1 := by simpa only [map_neg, map_one] using hy₁_156
    exact eta_one_neg_one_absurd he₂ he₁ hy₂ hy₁
      (by linear_combination hs_div) (by linear_combination ht_div) hy₁_neg
  · simp only [map_neg, map_one, neg_sq, hr_odd.neg_one_pow] at hs_div ht_div
    have hE1_5 : E₁ ^ 5 = E₁ := algebraMap_zmod_pow_prime e₁
    have hE2_5 : E₂ ^ 5 = E₂ := algebraMap_zmod_pow_prime e₂
    have hlin : 1 + E₁ * y₁ = -(E₂ * y₂) := by linear_combination hs_div
    have hy1_inv : y₁ * y₁⁻¹ = 1 := mul_inv_cancel₀ hy₁
    have hy2_mid : (1 + E₁ * y₁) * y₂⁻¹ = -E₂ := by
      rw [hlin, neg_mul, mul_assoc, mul_inv_cancel₀ hy₂, mul_one]
    have hq : E₁ * y₁ ^ 2 + (1 - E₁ ^ 2 + E₂ ^ 2) * y₁ - E₁ = 0 := by
      have hmul : y₁ * (1 + E₁ * y₁) * (E₁ * (-1 * y₁⁻¹) + E₂ * (-1 * y₂⁻¹) + 1) = 0 := by
        rw [ht_div, mul_zero]
      linear_combination hmul + (1 + E₁ * y₁) * E₁ * hy1_inv + y₁ * E₂ * hy2_mid
    have hq5 : E₁ * (y₁ ^ 5) ^ 2 + (1 - E₁ ^ 2 + E₂ ^ 2) * y₁ ^ 5 - E₁ = 0 := by
      have h0 := congrArg (· ^ 5) hq
      have hc : (1 - E₁ ^ 2 + E₂ ^ 2) ^ 5 = 1 - E₁ ^ 2 + E₂ ^ 2 := by
        have h1 : (E₁ ^ 2) ^ 5 = E₁ ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hE1_5]
        have h2 : (E₂ ^ 2) ^ 5 = E₂ ^ 2 := by rw [← pow_mul, mul_comm 2 5, pow_mul, hE2_5]
        rw [add_pow_char', sub_pow_char', one_pow, h1, h2]
      rw [zero_pow (by decide), sub_pow_char', add_pow_char', mul_pow, mul_pow,
        ← pow_mul y₁ 2 5, mul_comm 2 5, pow_mul, hE1_5, hc] at h0
      exact h0
    have hy₁_neg : y₁ ^ 156 = -1 := by simpa only [map_neg, map_one] using hy₁_156
    by_cases h5 : y₁ ^ 5 = y₁
    · have hy1_4 : y₁ ^ 4 = 1 := by
        apply mul_right_cancel₀ hy₁
        simpa only [← pow_succ, one_mul] using h5
      have hcon : (1 : E) = -1 := by
        calc (1 : E) = (y₁ ^ 4) ^ 39 := by rw [hy1_4, one_pow]
          _ = y₁ ^ 156 := by rw [← pow_mul]
          _ = -1 := hy₁_neg
      exact two_ne_zero_of_ge_five (p := 5) (by decide) (by linear_combination hcon)
    · have hsum_prod : (y₁ ^ 5 - y₁) * (E₁ * (y₁ ^ 5 + y₁) + (1 - E₁ ^ 2 + E₂ ^ 2)) = 0 := by
        linear_combination hq5 - hq
      have hsum : E₁ * (y₁ ^ 5 + y₁) + (1 - E₁ ^ 2 + E₂ ^ 2) = 0 :=
        (mul_eq_zero.mp hsum_prod).resolve_left (sub_ne_zero.mpr h5)
      have hprod_eq : E₁ * (-y₁ * y₁ ^ 5 - 1) = 0 := by
        linear_combination hq - y₁ * hsum
      have hy1_6 : y₁ ^ 6 = -1 := by
        have hsub : -y₁ * y₁ ^ 5 - 1 = 0 := (mul_eq_zero.mp hprod_eq).resolve_left hE₁
        rw [show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one]
        linear_combination -hsub
      have hcon : (1 : E) = -1 := by
        calc (1 : E) = (y₁ ^ 6) ^ 26 := by rw [hy1_6, (show Even 26 by decide).neg_one_pow]
          _ = y₁ ^ 156 := by rw [← pow_mul]
          _ = -1 := hy₁_neg
      exact two_ne_zero_of_ge_five (p := 5) (by decide) (by linear_combination hcon)

end WeightThreeHelpers

/-! ### Examples 3.5, 3.8, 3.9, 3.12, and 3.13 -/

section ConcreteExamples

private lemma cert_m1201 :
    zpTrim (zpEvalMod (p := 7) [3, 3, 5, 0, 1]
      (zpPowMod [0, 1] 1201 [3, 4, 5, 0, 1]) [3, 4, 5, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m1208 :
    zpTrim (zpEvalMod (p := 7) [2, 5, 4, 4, 1]
      (zpPowMod [0, 1] 1208 [3, 4, 5, 0, 1]) [3, 4, 5, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m2351 :
    zpTrim (zpEvalMod (p := 7) [5, 0, 4, 6, 1]
      (zpPowMod [0, 1] 2351 [3, 4, 5, 0, 1]) [3, 4, 5, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m313 :
    zpTrim (zpEvalMod (p := 5) [2, 1, 4, 0, 1]
      (zpPowMod [0, 1] 313 [2, 4, 4, 0, 1]) [2, 4, 4, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m619 :
    zpTrim (zpEvalMod (p := 5) [3, 0, 2, 2, 1]
      (zpPowMod [0, 1] 619 [2, 4, 4, 0, 1]) [2, 4, 4, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m155 :
    zpTrim (zpEvalMod (p := 5) [3, 0, 3, 4, 1]
      (zpPowMod [0, 1] 155 [2, 4, 4, 0, 1]) [2, 4, 4, 0, 1]) = [] := by
  decide +kernel

private lemma cert_m467 :
    zpTrim (zpEvalMod (p := 5) [3, 0, 3, 1, 1]
      (zpPowMod [0, 1] 467 [2, 4, 4, 0, 1]) [2, 4, 4, 0, 1]) = [] := by
  decide +kernel

private lemma cert_irr_m1201 :
    isDeg4IrrCert 7 [3, 3, 5, 0, 1] [4, 4, 2] [5, 4, 0, 5] [5, 4, 5] [6, 6, 2, 2] = true := by
  decide +kernel

private lemma cert_irr_m1208 :
    isDeg4IrrCert 7 [2, 5, 4, 4, 1] [6, 3, 2] [6, 3, 0, 2] [5, 6, 2] [4, 4, 4, 6] = true := by
  decide +kernel

private lemma cert_irr_m2351 :
    isDeg4IrrCert 7 [5, 0, 4, 6, 1] [3] [1, 5, 2] [3, 3, 2] [0, 3, 3, 6] = true := by
  decide +kernel

private lemma cert_irr_m313 :
    isDeg4IrrCert 5 [2, 1, 4, 0, 1] [3, 3] [3, 4, 2] [3, 2, 1] [2, 4, 2, 4] = true := by
  decide +kernel

private lemma cert_irr_m619 :
    isDeg4IrrCert 5 [3, 0, 2, 2, 1] [3, 1, 3] [2, 0, 2, 1] [0, 0, 3] [3, 2, 1, 3] = true := by
  decide +kernel

private lemma cert_irr_m155 :
    isDeg4IrrCert 5 [3, 0, 3, 4, 1] [3, 3, 2] [1, 0, 4, 1] [0, 0, 2] [4, 3, 2, 3] = true := by
  decide +kernel

private lemma cert_irr_m467 :
    isDeg4IrrCert 5 [3, 0, 3, 1, 1] [3, 2, 2] [4, 0, 1, 1] [0, 0, 2] [1, 3, 3, 3] = true := by
  decide +kernel

private lemma cert_gen35 :
    zpTrim (zpMul (p := 7) [6, 1] (zpMul [3, 3, 5, 0, 1] [2, 5, 4, 4, 1])) =
      [1, 6, 5, 2, 5, 2, 5, 5, 3, 1] := by
  decide +kernel

private lemma cert_gen38 :
    zpTrim (zpMul (p := 5) [4, 1] (zpMul [2, 1, 4, 0, 1] [3, 0, 2, 2, 1])) =
      [4, 3, 2, 0, 1, 1, 3, 4, 1, 1] := by
  decide +kernel

private lemma cert_gen39 :
    zpTrim (zpMul (p := 7) [6, 1] (zpMul [3, 3, 5, 0, 1] [5, 0, 4, 6, 1])) =
      [6, 0, 6, 0, 5, 6, 3, 3, 5, 1] := by
  decide +kernel

private lemma cert_gen312 :
    zpTrim (zpMul (p := 5) [4, 1] (zpMul [2, 1, 4, 0, 1] [3, 0, 3, 4, 1])) =
      [4, 3, 0, 2, 0, 4, 0, 3, 3, 1] := by
  decide +kernel

private lemma cert_gen313 :
    zpTrim (zpMul (p := 5) [4, 1] (zpMul [2, 1, 4, 0, 1] [3, 0, 3, 1, 1])) =
      [4, 3, 0, 3, 2, 3, 3, 1, 0, 1] := by
  decide +kernel

private lemma example_minpolys_of_certs {p : ℕ} [Fact (Nat.Prime p)]
    {prim ms mt : List (ZMod p)} (hirr : Irreducible (polyOfList prim))
    (hs : Irreducible (polyOfList ms)) (ht : Irreducible (polyOfList mt))
    (js jt : ℕ) (hlast_s : ms.getLastD 0 = 1) (hlast_t : mt.getLastD 0 = 1)
    (hes : zpTrim (zpEvalMod ms (zpPowMod [0, 1] js prim) prim) = [])
    (het : zpTrim (zpEvalMod mt (zpPowMod [0, 1] jt prim) prim) = []) :
    let _ : Fact (Irreducible (polyOfList prim)) := ⟨hirr⟩
    let ω : AdjoinRoot (polyOfList prim) := AdjoinRoot.root (polyOfList prim)
    minpoly (ZMod p) (ω ^ 0) = polyOfList [((p - 1 : ℕ) : ZMod p), 1] ∧
      minpoly (ZMod p) (ω ^ js) = polyOfList ms ∧
      minpoly (ZMod p) (ω ^ jt) = polyOfList mt := by
  have _ : Fact (Irreducible (polyOfList prim)) := ⟨hirr⟩
  exact ⟨by simpa only [pow_zero] using
      minpoly_one_eq_polyOfList (p := p) (E := AdjoinRoot (polyOfList prim)),
    minpoly_adjoinRoot_pow_of_cert hirr hlast_s hs js hes,
    minpoly_adjoinRoot_pow_of_cert hirr hlast_t ht jt het⟩

private lemma example_code_of_certs {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {prim : List (ZMod p)} [Fact (Irreducible (polyOfList prim))]
    (hnat : Nat.card (AdjoinRoot (polyOfList prim)) = p ^ 4)
    (hω : IsPrimitiveRoot (AdjoinRoot.root (polyOfList prim)) (p ^ 4 - 1))
    (hp4 : (p : ZMod (p ^ 4 - 1)) ^ 4 = 1) (s t : ZMod (p ^ 4 - 1))
    (hs_eq : s = (((p ^ 4 + 1) / 2 : ℕ) : ZMod (p ^ 4 - 1))) (ht0 : t ≠ 0)
    (hts : t ∉ ({s, s * p, s * p ^ 2, s * p ^ 3} : Finset (ZMod (p ^ 4 - 1))))
    (ht4 : #({t, t * p, t * p ^ 2, t * p ^ 3} : Finset (ZMod (p ^ 4 - 1))) = 4)
    (h0 : (0 : ZMod (p ^ 4 - 1)) ∉ ({s, t} : Finset (ZMod (p ^ 4 - 1))))
    (hst : s ∉ ({t} : Finset (ZMod (p ^ 4 - 1)))) (m0 ms mt gen : List (ZMod p))
    (hm0 : minpoly (ZMod p)
      (AdjoinRoot.root (polyOfList prim) ^ (0 : ZMod (p ^ 4 - 1)).val) = polyOfList m0)
    (hms : minpoly (ZMod p) (AdjoinRoot.root (polyOfList prim) ^ s.val) = polyOfList ms)
    (hmt : minpoly (ZMod p) (AdjoinRoot.root (polyOfList prim) ^ t.val) = polyOfList mt)
    (hprod : zpTrim (zpMul m0 (zpMul ms mt)) = gen)
    (hno3 : ∀ [Fintype (AdjoinRoot (polyOfList prim))],
      Fintype.card (AdjoinRoot (polyOfList prim)) = p ^ 4 →
      ∀ (d₂ d₃ : ZMod p) (x₁ x₂ x₃ : AdjoinRoot (polyOfList prim)),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₂ +
        algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₃ = 0 →
      x₁ ^ ((p ^ 4 + 1) / 2) +
        algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₂ * x₂ ^ ((p ^ 4 + 1) / 2) +
        algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₃ * x₃ ^ ((p ^ 4 + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₂ * x₂ ^ t.val +
        algebraMap (ZMod p) (AdjoinRoot (polyOfList prim)) d₃ * x₃ ^ t.val = 0 → False) :
    let E := AdjoinRoot (polyOfList prim)
    let ω : E := AdjoinRoot.root (polyOfList prim)
    let C := cyclicCodeOfZeroSet (p := p) ω {0, s, t}
    Nat.card E = p ^ 4 ∧
      IsPrimitiveRoot ω (p ^ 4 - 1) ∧
      t ∉ cyclotomicCoset (p ^ 4 - 1) p s ∧
      #(cyclotomicCoset (p ^ 4 - 1) p t) = 4 ∧
      zeroSetGenPoly (p := p) ω {0, s, t} = polyOfList gen ∧
      Module.finrank (ZMod p) C = p ^ 4 - 10 ∧
      (C : Set (Fin (p ^ 4 - 1) → ZMod p)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  have hp_prime : Nat.Prime p := Fact.out
  have hP5 : 5 ≤ p ^ 4 := le_trans hp (Nat.le_self_pow (by decide) p)
  have _ : NeZero (p ^ 4 - 1) := ⟨by omega⟩
  have _ : Finite (AdjoinRoot (polyOfList prim)) :=
    Nat.finite_of_card_ne_zero (by rw [hnat]; exact pow_ne_zero 4 hp_prime.ne_zero)
  let _ : Fintype (AdjoinRoot (polyOfList prim)) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot (polyOfList prim)) = p ^ 4 :=
    Nat.card_eq_fintype_card.symm.trans hnat
  have hmod1 : p ^ 4 % 4 = 1 := by
    rcases prime_odd_of_ge_five hp_prime hp with ⟨u, rfl⟩
    have h4 : (2 * u + 1) ^ 4 = 4 * (4 * u ^ 4 + 8 * u ^ 3 + 6 * u ^ 2 + 2 * u) + 1 := by ring
    omega
  rw [← cyclotomicCoset_eq_four hp4 s] at hts
  rw [← cyclotomicCoset_eq_four hp4 t] at ht4
  have hgen := zeroSetGenPoly_three_eq h0 hst m0 ms mt gen hm0 hms hmt hprod
  have hts' := hs_eq ▸ hts
  have hopt := optimal_three_zero_of_no_weight_three (p := p) (m := 4) hp (by decide) hmod1
    hcard hω ht0 hts' ht4 (hno3 hcard)
  rw [← hs_eq] at hopt
  exact ⟨hnat, hω, hts, ht4, hgen, hopt.1.trans (by omega), hopt.2.1, hopt.2.2⟩

/-- Minimal polynomials over `ZMod 7` of `ω ^ 0`, `ω ^ 1201`, and `ω ^ 1208` for the primitive root
`ω = AdjoinRoot.root (polyOfList prim7)`. -/
theorem example_3_5_minpolys :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim7)) := ⟨prim7_irreducible⟩
    let ω : AdjoinRoot (polyOfList prim7) := AdjoinRoot.root (polyOfList prim7)
    minpoly (ZMod 7) (ω ^ 0) = polyOfList [6, 1] ∧
      minpoly (ZMod 7) (ω ^ 1201) = polyOfList [3, 3, 5, 0, 1] ∧
      minpoly (ZMod 7) (ω ^ 1208) = polyOfList [2, 5, 4, 4, 1] := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm := example_minpolys_of_certs (p := 7) prim7_irreducible
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m1201)
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m1208) 1201 1208 rfl rfl
    (by simpa only [prim7_def] using cert_m1201) (by simpa only [prim7_def] using cert_m1208)
  simpa only [show ((7 - 1 : ℕ) : ZMod 7) = 6 from rfl] using hm

/-- For `p = 7`, `m = 4`, `r = 1`, `s = 1201`, and `t = 1208`, the three-zero cyclic code over
`AdjoinRoot (polyOfList prim7)` has `t ∉ C_s`, `#C_t = 4`, generator polynomial `polyOfList gen35`,
parameters `[2400, 2391, 4]`, and is distance-optimal. -/
theorem example_3_5_code :
    (let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim7)) := ⟨prim7_irreducible⟩
    let E := AdjoinRoot (polyOfList prim7); let ω : E := AdjoinRoot.root (polyOfList prim7)
    let s : ZMod 2400 := 1201; let t : ZMod 2400 := 1208
    let C := cyclicCodeOfZeroSet (p := 7) ω {0, s, t}
    Nat.card E = 7 ^ 4 ∧ IsPrimitiveRoot ω 2400 ∧
      t ∉ cyclotomicCoset 2400 7 s ∧ #(cyclotomicCoset 2400 7 t) = 4 ∧
      zeroSetGenPoly (p := 7) ω {0, s, t} = polyOfList gen35 ∧
      Module.finrank (ZMod 7) C = 2391 ∧
      (C : Set (Fin 2400 → ZMod 7)).hammingMinDist = 4 ∧ IsDistanceOptimal C) := by
  intro _ _
  obtain ⟨hm0, hm1201, hm1208⟩ := example_3_5_minpolys
  rw [gen35_def]
  exact example_code_of_certs (p := 7) (by decide) card_adjoinRoot_prim7
    omega7_isPrimitiveRoot (by decide) 1201 1208 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [6, 1] [3, 3, 5, 0, 1] [2, 5, 4, 4, 1]
    [1, 6, 5, 2, 5, 2, 5, 5, 3, 1] (by simpa only [ZMod.val_zero] using hm0)
    (by simpa only [show (1201 : ZMod 2400).val = 1201 from rfl] using hm1201)
    (by simpa only [show (1208 : ZMod 2400).val = 1208 from rfl] using hm1208) cert_gen35
    fun hcard ↦ no_weight_three_class1_m4_r1 (p := 7) (by decide) hcard 1208 (by decide)

/-- Minimal polynomials over `ZMod 5` of `ω ^ 0`, `ω ^ 313`, and `ω ^ 619` for the primitive root
`ω = AdjoinRoot.root (polyOfList prim5)`. -/
theorem example_3_8_minpolys :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let ω : AdjoinRoot (polyOfList prim5) := AdjoinRoot.root (polyOfList prim5)
    minpoly (ZMod 5) (ω ^ 0) = polyOfList [4, 1] ∧
      minpoly (ZMod 5) (ω ^ 313) = polyOfList [2, 1, 4, 0, 1] ∧
      minpoly (ZMod 5) (ω ^ 619) = polyOfList [3, 0, 2, 2, 1] := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := example_minpolys_of_certs (p := 5) prim5_irreducible
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m313)
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m619) 313 619 rfl rfl
    (by simpa only [prim5_def] using cert_m313) (by simpa only [prim5_def] using cert_m619)
  simpa only [show ((5 - 1 : ℕ) : ZMod 5) = 4 from rfl] using hm

/-- For `p = 5`, `m = 4`, `r = 1`, `s = 313`, and `t = 619`, the three-zero cyclic code over
`AdjoinRoot (polyOfList prim5)` has `t ∉ C_s`, `#C_t = 4`, generator polynomial `polyOfList gen38`,
parameters `[624, 615, 4]`, and is distance-optimal. -/
theorem example_3_8_code :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let E := AdjoinRoot (polyOfList prim5); let ω : E := AdjoinRoot.root (polyOfList prim5)
    let s : ZMod 624 := 313; let t : ZMod 624 := 619
    let C := cyclicCodeOfZeroSet (p := 5) ω {0, s, t}
    Nat.card E = 5 ^ 4 ∧ IsPrimitiveRoot ω 624 ∧
      t ∉ cyclotomicCoset 624 5 s ∧ #(cyclotomicCoset 624 5 t) = 4 ∧
      zeroSetGenPoly (p := 5) ω {0, s, t} = polyOfList gen38 ∧
      Module.finrank (ZMod 5) C = 615 ∧
      (C : Set (Fin 624 → ZMod 5)).hammingMinDist = 4 ∧ IsDistanceOptimal C := by
  intro _ _
  obtain ⟨hm0, hm313, hm619⟩ := example_3_8_minpolys
  rw [gen38_def]
  exact example_code_of_certs (p := 5) (by decide) card_adjoinRoot_prim5
    omega5_isPrimitiveRoot (by decide) 313 619 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [4, 1] [2, 1, 4, 0, 1] [3, 0, 2, 2, 1]
    [4, 3, 2, 0, 1, 1, 3, 4, 1, 1] (by simpa only [ZMod.val_zero] using hm0)
    (by simpa only [show (313 : ZMod 624).val = 313 from rfl] using hm313)
    (by simpa only [show (619 : ZMod 624).val = 619 from rfl] using hm619) cert_gen38
    fun hcard ↦ no_weight_three_class2_m4 (p := 5) (by decide) hcard 1 619 (by decide)

/-- Minimal polynomials over `ZMod 7` of `ω ^ 0`, `ω ^ 1201`, and `ω ^ 2351` for the primitive root
`ω = AdjoinRoot.root (polyOfList prim7)`. -/
theorem example_3_9_minpolys :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim7)) := ⟨prim7_irreducible⟩
    let ω : AdjoinRoot (polyOfList prim7) := AdjoinRoot.root (polyOfList prim7)
    minpoly (ZMod 7) (ω ^ 0) = polyOfList [6, 1] ∧
      minpoly (ZMod 7) (ω ^ 1201) = polyOfList [3, 3, 5, 0, 1] ∧
      minpoly (ZMod 7) (ω ^ 2351) = polyOfList [5, 0, 4, 6, 1] := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm := example_minpolys_of_certs (p := 7) prim7_irreducible
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m1201)
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m2351) 1201 2351 rfl rfl
    (by simpa only [prim7_def] using cert_m1201) (by simpa only [prim7_def] using cert_m2351)
  simpa only [show ((7 - 1 : ℕ) : ZMod 7) = 6 from rfl] using hm

/-- For `p = 7`, `m = 4`, `r = 2`, `s = 1201`, and `t = 2351`, the three-zero cyclic code over
`AdjoinRoot (polyOfList prim7)` has `t ∉ C_s`, `#C_t = 4`, generator polynomial `polyOfList gen39`,
parameters `[2400, 2391, 4]`, and is distance-optimal. -/
theorem example_3_9_code :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim7)) := ⟨prim7_irreducible⟩
    let E := AdjoinRoot (polyOfList prim7); let ω : E := AdjoinRoot.root (polyOfList prim7)
    let s : ZMod 2400 := 1201; let t : ZMod 2400 := 2351
    let C := cyclicCodeOfZeroSet (p := 7) ω {0, s, t}
    Nat.card E = 7 ^ 4 ∧ IsPrimitiveRoot ω 2400 ∧
      t ∉ cyclotomicCoset 2400 7 s ∧ #(cyclotomicCoset 2400 7 t) = 4 ∧
      zeroSetGenPoly (p := 7) ω {0, s, t} = polyOfList gen39 ∧
      Module.finrank (ZMod 7) C = 2391 ∧
      (C : Set (Fin 2400 → ZMod 7)).hammingMinDist = 4 ∧ IsDistanceOptimal C := by
  intro _ _
  obtain ⟨hm0, hm1201, hm2351⟩ := example_3_9_minpolys
  rw [gen39_def]
  exact example_code_of_certs (p := 7) (by decide) card_adjoinRoot_prim7
    omega7_isPrimitiveRoot (by decide) 1201 2351 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [6, 1] [3, 3, 5, 0, 1] [5, 0, 4, 6, 1]
    [6, 0, 6, 0, 5, 6, 3, 3, 5, 1] (by simpa only [ZMod.val_zero] using hm0)
    (by simpa only [show (1201 : ZMod 2400).val = 1201 from rfl] using hm1201)
    (by simpa only [show (2351 : ZMod 2400).val = 2351 from rfl] using hm2351) cert_gen39
    fun hcard ↦ no_weight_three_class2_m4 (p := 7) (by decide) hcard 2 2351 (by decide)

/-- Discrepancy witness for Example 3.9 (`Fang_Mengen.tex:305`, `arXiv:2509.09951v1`): the
printed subscript `5` in `C_5(0, 1201, 2351)` corresponds to code length `5 ^ 4 - 1 = 624 ≠ 2400`
and dimension `5 ^ 4 - 2 * 4 - 2 = 615 ≠ 2391` (whereas `7 ^ 4 - 1 = 2400` and
`7 ^ 4 - 2 * 4 - 2 = 2391`, as formalized in `example_3_9_code`). -/
theorem example_3_9_printed_subscript_ne :
    5 ^ 4 - 1 ≠ 2400 ∧ 5 ^ 4 - 2 * 4 - 2 ≠ 2391 ∧
      7 ^ 4 - 1 = 2400 ∧ 7 ^ 4 - 2 * 4 - 2 = 2391 := by
  decide

/-- Minimal polynomials over `ZMod 5` of `ω ^ 0`, `ω ^ 313`, and `ω ^ 155` for the primitive root
`ω = AdjoinRoot.root (polyOfList prim5)`. -/
theorem example_3_12_minpolys :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let ω : AdjoinRoot (polyOfList prim5) := AdjoinRoot.root (polyOfList prim5)
    minpoly (ZMod 5) (ω ^ 0) = polyOfList [4, 1] ∧
      minpoly (ZMod 5) (ω ^ 313) = polyOfList [2, 1, 4, 0, 1] ∧
      minpoly (ZMod 5) (ω ^ 155) = polyOfList [3, 0, 3, 4, 1] := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := example_minpolys_of_certs (p := 5) prim5_irreducible
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m313)
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m155) 313 155 rfl rfl
    (by simpa only [prim5_def] using cert_m313) (by simpa only [prim5_def] using cert_m155)
  simpa only [show ((5 - 1 : ℕ) : ZMod 5) = 4 from rfl] using hm

/-- For `p = 5`, `m = 4`, `r = 1`, `s = 313`, and `t = 155`, the three-zero cyclic code over
`AdjoinRoot (polyOfList prim5)` has `t ∉ C_s`, `#C_t = 4`, generator polynomial `polyOfList gen312`,
parameters `[624, 615, 4]`, and is distance-optimal. -/
theorem example_3_12_code :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let E := AdjoinRoot (polyOfList prim5); let ω : E := AdjoinRoot.root (polyOfList prim5)
    let s : ZMod 624 := 313; let t : ZMod 624 := 155
    let C := cyclicCodeOfZeroSet (p := 5) ω {0, s, t}
    Nat.card E = 5 ^ 4 ∧ IsPrimitiveRoot ω 624 ∧
      t ∉ cyclotomicCoset 624 5 s ∧ #(cyclotomicCoset 624 5 t) = 4 ∧
      zeroSetGenPoly (p := 5) ω {0, s, t} = polyOfList gen312 ∧
      Module.finrank (ZMod 5) C = 615 ∧
      (C : Set (Fin 624 → ZMod 5)).hammingMinDist = 4 ∧ IsDistanceOptimal C := by
  intro _ _
  obtain ⟨hm0, hm313, hm155⟩ := example_3_12_minpolys
  rw [gen312_def]
  exact example_code_of_certs (p := 5) (by decide) card_adjoinRoot_prim5
    omega5_isPrimitiveRoot (by decide) 313 155 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [4, 1] [2, 1, 4, 0, 1] [3, 0, 3, 4, 1]
    [4, 3, 0, 2, 0, 4, 0, 3, 3, 1] (by simpa only [ZMod.val_zero] using hm0)
    (by simpa only [show (313 : ZMod 624).val = 313 from rfl] using hm313)
    (by simpa only [show (155 : ZMod 624).val = 155 from rfl] using hm155) cert_gen312
    fun hcard ↦ no_weight_three_class3_p5_m4 hcard 1 (Or.inl rfl) 155 (by decide)

/-- Minimal polynomials over `ZMod 5` of `ω ^ 0`, `ω ^ 313`, and `ω ^ 467` for the primitive root
`ω = AdjoinRoot.root (polyOfList prim5)`. -/
theorem example_3_13_minpolys :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let ω : AdjoinRoot (polyOfList prim5) := AdjoinRoot.root (polyOfList prim5)
    minpoly (ZMod 5) (ω ^ 0) = polyOfList [4, 1] ∧
      minpoly (ZMod 5) (ω ^ 313) = polyOfList [2, 1, 4, 0, 1] ∧
      minpoly (ZMod 5) (ω ^ 467) = polyOfList [3, 0, 3, 1, 1] := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := example_minpolys_of_certs (p := 5) prim5_irreducible
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m313)
    (irr_deg4_of_cert_bool _ _ _ _ _ rfl rfl cert_irr_m467) 313 467 rfl rfl
    (by simpa only [prim5_def] using cert_m313) (by simpa only [prim5_def] using cert_m467)
  simpa only [show ((5 - 1 : ℕ) : ZMod 5) = 4 from rfl] using hm

/-- For `p = 5`, `m = 4`, `r = 3`, `s = 313`, and `t = 467`, the three-zero cyclic code over
`AdjoinRoot (polyOfList prim5)` has `t ∉ C_s`, `#C_t = 4`, generator polynomial `polyOfList gen313`,
parameters `[624, 615, 4]`, and is distance-optimal. -/
theorem example_3_13_code :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Irreducible (polyOfList prim5)) := ⟨prim5_irreducible⟩
    let E := AdjoinRoot (polyOfList prim5); let ω : E := AdjoinRoot.root (polyOfList prim5)
    let s : ZMod 624 := 313; let t : ZMod 624 := 467
    let C := cyclicCodeOfZeroSet (p := 5) ω {0, s, t}
    Nat.card E = 5 ^ 4 ∧ IsPrimitiveRoot ω 624 ∧
      t ∉ cyclotomicCoset 624 5 s ∧ #(cyclotomicCoset 624 5 t) = 4 ∧
      zeroSetGenPoly (p := 5) ω {0, s, t} = polyOfList gen313 ∧
      Module.finrank (ZMod 5) C = 615 ∧
      (C : Set (Fin 624 → ZMod 5)).hammingMinDist = 4 ∧ IsDistanceOptimal C := by
  intro _ _
  obtain ⟨hm0, hm313, hm467⟩ := example_3_13_minpolys
  rw [gen313_def]
  exact example_code_of_certs (p := 5) (by decide) card_adjoinRoot_prim5
    omega5_isPrimitiveRoot (by decide) 313 467 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [4, 1] [2, 1, 4, 0, 1] [3, 0, 3, 1, 1]
    [4, 3, 0, 3, 2, 3, 3, 1, 0, 1] (by simpa only [ZMod.val_zero] using hm0)
    (by simpa only [show (313 : ZMod 624).val = 313 from rfl] using hm313)
    (by simpa only [show (467 : ZMod 624).val = 467 from rfl] using hm467) cert_gen313
    fun hcard ↦ no_weight_three_class3_p5_m4 hcard 3 (Or.inr rfl) 467 (by decide)

end ConcreteExamples

end Papers.arxiv_2509_09951
