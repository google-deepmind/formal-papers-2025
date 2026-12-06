module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   many normalizers", arXiv:2503.22966, https://arxiv.org/abs/2503.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22966.Basic
public import Papers.arxiv_2503_22966.NonNormalizerCount
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Finite Groups with at Most Three Non-Normalizer Subgroups

This module formalizes Lemma 2.1, Theorem 1.2(a)–(c), and the Section 2 remark and dihedral
examples from Marius Tărnăuceanu's *"Finite groups with many normalizers"* (`arXiv:2503.22966`),
under standard Lean axioms:

1. **Lemma 2.1 (`classification_of_natCard_nonNormalizerSet_le_three`)**: every finite group $G$
   with $|L(G) \setminus N_G| \le 3$ is cyclic of order $p^a$ ($p$ prime, $a \le 3$) or $pq$
   ($p, q$ distinct primes), or a ZM-group $\mathrm{ZM}(m, n, r)$ with
   $\tau(m) + \tau(n) \le 5$.
2. **Exact non-normalizer counts for ZM-groups**:
   - `natCard_nonNormalizerSet_zmGroup_of_prime_right`: for $1 < m$, prime $q$,
     $r^q \equiv 1 \pmod m$, and $\gcd(m, r - 1) = 1$, every subgroup of $\mathrm{ZM}(m, q, r)$
     not contained in the normal cyclic base subgroup $\langle a \rangle$ is self-normalizing,
     giving $|L(\mathrm{ZM}(m, q, r)) \setminus N_{\mathrm{ZM}(m, q, r)}| = \tau(m)$.
   - `natCard_nonNormalizerSet_zmGroup_prime_prime`:
     $|L(\mathrm{ZM}(p, q, r)) \setminus N_{\mathrm{ZM}(p, q, r)}| = 2$.
   - `natCard_nonNormalizerSet_zmGroup_prime_sq_prime`:
     $|L(\mathrm{ZM}(p^2, q, r)) \setminus N_{\mathrm{ZM}(p^2, q, r)}| = 3$.
   - `four_le_natCard_nonNormalizerSet_zmGroup_prime_prime_sq`:
     $4 \le |L(\mathrm{ZM}(p, q^2, r)) \setminus N_{\mathrm{ZM}(p, q^2, r)}|$ (using the fourth
     non-normalizer $\langle a, b^q \rangle$ of index $q$).
3. **Theorem 1.2(a)–(c)**:
   - `natCard_normalizerSet_eq_sub_one_iff`: $|N_G| = |L(G)| - 1 \iff G \cong \mathbb{Z}_p$
     ($p$ prime).
   - `natCard_normalizerSet_eq_sub_two_iff`: $|N_G| = |L(G)| - 2 \iff G \cong \mathbb{Z}_{p^2}$
     or $G \cong \mathbb{Z}_p \rtimes \mathbb{Z}_q$ (non-abelian, $p, q$ primes with
     $q \mid p - 1$).
   - `natCard_normalizerSet_eq_sub_three_iff`: $|N_G| = |L(G)| - 3 \iff G \cong \mathbb{Z}_{p^3}$
     or $G \cong \mathbb{Z}_{pq}$ ($p \ne q$ primes) or
     $G \cong \mathbb{Z}_{p^2} \rtimes \mathbb{Z}_q$ (non-abelian, $p, q$ primes with
     $q \mid p - 1$).
4. **Section 2 remark and odd dihedral witnesses**:
   - `zmGroup_divisors_card_add_le_six_of_natCard_normalizerSet_eq_sub_four`: every ZM-group
     $G \cong \mathrm{ZM}(m, n, r)$ with $|N_G| = |L(G)| - 4$ satisfies $\tau(m) + \tau(n) \le 6$.
   - `isZMGroup_dihedralGroup_of_odd` and `natCard_nonNormalizerSet_dihedralGroup_of_odd`: for
     odd $m \ge 3$, `DihedralGroup m` is a ZM-group with
     $|L(D_{2m}) \setminus N_{D_{2m}}| = \tau(m)$.
   - `isZMGroup_and_natCard_normalizerSet_dihedralGroup_fifteen` ($D_{30}$) and
     `isZMGroup_and_natCard_normalizerSet_dihedralGroup_twentySeven` ($D_{54}$).

## Main declarations

- `Papers.arxiv_2503_22966.classification_of_natCard_nonNormalizerSet_le_three`
- `Papers.arxiv_2503_22966.natCard_nonNormalizerSet_zmGroup_of_prime_right`
- `Papers.arxiv_2503_22966.natCard_nonNormalizerSet_zmGroup_prime_prime`
- `Papers.arxiv_2503_22966.natCard_nonNormalizerSet_zmGroup_prime_sq_prime`
- `Papers.arxiv_2503_22966.four_le_natCard_nonNormalizerSet_zmGroup_prime_prime_sq`
- `Papers.arxiv_2503_22966.natCard_normalizerSet_eq_sub_one_iff`
- `Papers.arxiv_2503_22966.natCard_normalizerSet_eq_sub_two_iff`
- `Papers.arxiv_2503_22966.natCard_normalizerSet_eq_sub_three_iff`
- `Papers.arxiv_2503_22966.zmGroup_divisors_card_add_le_six_of_natCard_normalizerSet_eq_sub_four`
- `Papers.arxiv_2503_22966.isZMGroup_dihedralGroup_of_odd`
- `Papers.arxiv_2503_22966.natCard_nonNormalizerSet_dihedralGroup_of_odd`
- `Papers.arxiv_2503_22966.isZMGroup_and_natCard_normalizerSet_dihedralGroup_fifteen`
- `Papers.arxiv_2503_22966.isZMGroup_and_natCard_normalizerSet_dihedralGroup_twentySeven`

## Source correspondence

* `main.tex`:
  - Section 1 (`Theorem 1.2(a)–(c)`): `natCard_normalizerSet_eq_sub_one_iff`,
    `natCard_normalizerSet_eq_sub_two_iff`, `natCard_normalizerSet_eq_sub_three_iff`.
  - Section 2 (`Lemma 2.1`): `classification_of_natCard_nonNormalizerSet_le_three`.
  - Section 2 (`Proof of Theorem 1.2`, items a)–c)):
    `natCard_nonNormalizerSet_zmGroup_prime_prime`,
    `natCard_nonNormalizerSet_zmGroup_prime_sq_prime`,
    `four_le_natCard_nonNormalizerSet_zmGroup_prime_prime_sq`.
  - Section 2 (closing remark and examples $D_{30}$, $D_{54}$):
    `zmGroup_divisors_card_add_le_six_of_natCard_normalizerSet_eq_sub_four`,
    `isZMGroup_dihedralGroup_of_odd`, `natCard_nonNormalizerSet_dihedralGroup_of_odd`,
    `isZMGroup_and_natCard_normalizerSet_dihedralGroup_fifteen`,
    `isZMGroup_and_natCard_normalizerSet_dihedralGroup_twentySeven`.

## Formalization notes

None.
-/

public section

open scoped IsMulCommutative

namespace Papers.arxiv_2503_22966

/-! ### 1. Divisor-Count Arithmetic and Semidirect-Product Bridges -/

section ArithmeticAndBridges

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.card = a + 1 := by
  simp [Nat.divisors_prime_pow hp]

private lemma card_divisors_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).divisors.card = 4 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [hcop.card_divisors_mul, hp.divisors, hq.divisors]
  simp [hp.ne_one.symm, hq.ne_one.symm]

private lemma two_le_card_divisors_of_one_lt {n : ℕ} (hn : 1 < n) : 2 ≤ n.divisors.card := by
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (Finset.card_pair (by omega : (1 : ℕ) ≠ n)) ▸ Finset.card_le_card hsub

private lemma two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, show 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 by
    rw [Finset.prod_const]]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpos : 0 < n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
      (Nat.dvd_of_mem_primeFactors hp)
  omega

private lemma eq_prime_pow_of_primeFactors_card_eq_one {n k : ℕ} (hn0 : n ≠ 0)
    (hc1 : n.primeFactors.card = 1) (hdiv : n.divisors.card = k + 1) :
    ∃ p : ℕ, p.Prime ∧ n = p ^ k := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
  have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  rw [Nat.card_divisors hn0, hp_eq, Finset.prod_singleton] at hdiv
  have hfac : n.factorization p = k := by omega
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton, hfac] at hprod
  exact ⟨p, hp, hprod.symm⟩

private lemma card_divisors_eq_two_iff {n : ℕ} : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hpow := two_pow_card_primeFactors_le_card_divisors hn0
    have hcard_le : n.primeFactors.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ^ 2 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases Nat.eq_zero_or_pos n.primeFactors.card with hc0 | hcpos
    · rw [Nat.card_divisors hn0, Finset.card_eq_zero.mp hc0, Finset.prod_empty] at h; omega
    · obtain ⟨p, hp, rfl⟩ := eq_prime_pow_of_primeFactors_card_eq_one hn0 (by omega) h
      simpa [pow_one] using hp
  · intro hp; simpa [pow_one] using card_divisors_prime_pow hp 1

private lemma card_divisors_eq_three_iff {n : ℕ} :
    n.divisors.card = 3 ↔ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hpow := two_pow_card_primeFactors_le_card_divisors hn0
    have hcard_le : n.primeFactors.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ^ 2 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases Nat.eq_zero_or_pos n.primeFactors.card with hc0 | hcpos
    · rw [Nat.card_divisors hn0, Finset.card_eq_zero.mp hc0, Finset.prod_empty] at h; omega
    · exact eq_prime_pow_of_primeFactors_card_eq_one hn0 (by omega) h
  · rintro ⟨p, hp, rfl⟩; exact card_divisors_prime_pow hp 2

private lemma card_divisors_eq_four_iff {n : ℕ} :
    n.divisors.card = 4 ↔
      (∃ p : ℕ, p.Prime ∧ n = p ^ 3) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; simp at h
    have hpow := two_pow_card_primeFactors_le_card_divisors hn0
    have hcard_le : n.primeFactors.card ≤ 2 := by
      by_contra hgt
      have h2 : 2 ^ 3 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · rw [Nat.card_divisors hn0, Finset.card_eq_zero.mp hc0, Finset.prod_empty] at h; omega
    · exact Or.inl (eq_prime_pow_of_primeFactors_card_eq_one hn0 hc1 h)
    · obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hc2
      have hp_mem : p ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hq_mem : q ∈ n.primeFactors := by rw [hpq_eq]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have ha_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
      have hb_pos : 0 < n.factorization q :=
        Nat.Prime.factorization_pos_of_dvd hq hn0 (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [Nat.card_divisors hn0, hpq_eq, Finset.prod_pair hpq] at h
      have ha1 : n.factorization p = 1 := by nlinarith
      have hb1 : n.factorization q = 1 := by nlinarith
      have hprod := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hpq_eq, Finset.prod_pair hpq, ha1, hb1,
        pow_one, pow_one] at hprod
      exact Or.inr ⟨p, q, hp, hq, hpq, hprod.symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩)
    · exact card_divisors_prime_pow hp 3
    · exact card_divisors_prime_mul hp hq hpq

private lemma card_divisors_le_four_of_pos {n : ℕ} (hn : 0 < n) (hle : n.divisors.card ≤ 4) :
    (∃ p a : ℕ, p.Prime ∧ a ≤ 3 ∧ n = p ^ a) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) := by
  have hpos : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hcases : n.divisors.card = 1 ∨ n.divisors.card = 2 ∨ n.divisors.card = 3 ∨
      n.divisors.card = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · refine Or.inl ⟨2, 0, Nat.prime_two, by decide, ?_⟩
    rw [pow_zero]
    exact (Nat.divisors_card_eq_one_iff n).mp h1
  · exact Or.inl ⟨n, 1, card_divisors_eq_two_iff.mp h2, by decide, (pow_one n).symm⟩
  · obtain ⟨p, hp, rfl⟩ := card_divisors_eq_three_iff.mp h3
    exact Or.inl ⟨p, 2, hp, by decide, rfl⟩
  · rcases card_divisors_eq_four_iff.mp h4 with ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, hpq, rfl⟩
    · exact Or.inl ⟨p, 3, hp, le_rfl, rfl⟩
    · exact Or.inr ⟨p, q, hp, hq, hpq, rfl⟩

private lemma natCard_normalizerSet_eq_sub_iff_nonNormalizerSet
    {G : Type*} [Group G] [Finite G] (k : ℕ) :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - k ↔
      Nat.card (nonNormalizerSet G) = k := by
  rw [natCard_normalizerSet_eq_sub_iff k]
  have hadd := natCard_nonNormalizerSet_add_natCard_normalizerSet (G := G)
  have h1 := one_le_natCard_normalizerSet G
  exact ⟨And.right, fun hk ↦ ⟨by omega, hk⟩⟩

private lemma natCard_nonNormalizerSet_zmod {n : ℕ} (hn : 0 < n) :
    Nat.card (nonNormalizerSet (Multiplicative (ZMod n))) = n.divisors.card - 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [natCard_nonNormalizerSet_of_isCyclic, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma semidirectProduct_exists_zmGroup
    {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (φ : Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod m))) (hφ : φ ≠ 1) :
    ∃ (r : ℕ) (hr : r ^ n ≡ 1 [MOD m]), ¬ r ≡ 1 [MOD m] ∧
      Nonempty (Multiplicative (ZMod m) ⋊[φ] Multiplicative (ZMod n) ≃*
        ZMGroup m n r hn hr) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨hn.ne'⟩
  let σ : MulAut (Multiplicative (ZMod m)) := φ (Multiplicative.ofAdd (1 : ZMod n))
  have hσ_mul : ∀ i : ZMod m,
      σ (Multiplicative.ofAdd i) =
        Multiplicative.ofAdd (Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) * i) := by
    intro i
    have hi : Multiplicative.ofAdd i = (Multiplicative.ofAdd (1 : ZMod m)) ^ i.val := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [hi, map_pow]
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul, mul_comm]
  let r : ℕ := (Multiplicative.toAdd (σ (Multiplicative.ofAdd 1))).val
  have hr_cast : (r : ZMod m) = Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) :=
    ZMod.natCast_zmod_val _
  have hσ_pow_n : σ ^ n = 1 := by
    rw [← map_pow]
    have h1n : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [h1n, map_one]
  have hr : r ^ n ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hr_cast]
    have hpow_eval : (σ ^ n) (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      rw [hσ_pow_n, MulAut.one_apply]
    have hpow_formula : ∀ k : ℕ,
        (σ ^ k) (Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd ((Multiplicative.toAdd (σ (Multiplicative.ofAdd 1))) ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hσ_mul, ← pow_succ']
    rw [hpow_formula n] at hpow_eval
    exact Multiplicative.ofAdd.injective hpow_eval
  have hr1 : ¬ r ≡ 1 [MOD m] := by
    intro hmod
    have hr_one : (r : ZMod m) = 1 := by
      simpa [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff r 1 m).mpr hmod
    have hσ1 : σ = 1 := by
      ext x
      obtain ⟨i, hi⟩ : ∃ i : ZMod m, x = Multiplicative.ofAdd i := ⟨Multiplicative.toAdd x, rfl⟩
      rw [hi, hσ_mul, ← hr_cast, hr_one, one_mul, MulAut.one_apply]
    apply hφ
    refine DFunLike.ext φ 1 fun y ↦ ?_
    have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd y).val := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [hy, map_pow, MonoidHom.one_apply]
    change σ ^ (Multiplicative.toAdd y).val = 1
    rw [hσ1, one_pow]
  have hφ_eq : φ =
      SplitMetacyclicGroup.action m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr) := by
    refine DFunLike.ext φ _ fun y ↦ ?_
    have hy : y = (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd y).val := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [hy, map_pow, map_pow]
    congr 1
    ext x
    obtain ⟨j, hj⟩ : ∃ j : ZMod m, x = Multiplicative.ofAdd j := ⟨Multiplicative.toAdd x, rfl⟩
    rw [hj, SplitMetacyclicGroup.action_ofAdd_one (zmUnit_pow m n r hn hr) j, val_zmUnit, hr_cast]
    exact hσ_mul j
  refine ⟨r, hr, hr1, ⟨SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun y ↦ ?_⟩⟩
  rw [hφ_eq]
  ext x
  rfl

private lemma pow_one_add_mul_modEq_sq (p k t : ℕ) :
    (1 + p * k) ^ t ≡ 1 + t * p * k [MOD p ^ 2] := by
  induction t with
  | zero => simp [Nat.ModEq.refl]
  | succ t ih =>
    rw [pow_succ]
    refine (ih.mul_right (1 + p * k)).trans ?_
    have hexp : (1 + t * p * k) * (1 + p * k) = 1 + (t + 1) * p * k + p ^ 2 * (t * k ^ 2) := by
      ring
    rw [hexp]
    change (1 + (t + 1) * p * k + p ^ 2 * (t * k ^ 2)) % p ^ 2 = (1 + (t + 1) * p * k) % p ^ 2
    rw [Nat.add_mul_mod_self_left]

private lemma coprime_prime_sq_sub_one_of_pow_prime_modEq
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r ^ q ≡ 1 [MOD p ^ 2]) (hr1 : ¬ r ≡ 1 [MOD p ^ 2]) :
    Nat.Coprime (p ^ 2) (r - 1) := by
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    rw [hr_zero, zero_pow hq.ne_zero] at hr
    have hdvd : p ^ 2 ∣ 1 := by simpa using (Nat.modEq_zero_iff_dvd.mp hr.symm)
    have hle := Nat.le_of_dvd (by decide) hdvd
    nlinarith [hp.two_le]
  have hnot_dvd : ¬ p ∣ r - 1 := by
    rintro ⟨k, hk⟩
    have hr_eq : r = 1 + p * k := by omega
    have hmod : 1 + q * p * k ≡ 1 [MOD p ^ 2] := by
      have h1 := pow_one_add_mul_modEq_sq p k q
      rw [← hr_eq] at h1
      exact h1.symm.trans hr
    have hdvd : p ^ 2 ∣ q * p * k := by
      have hsub := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + q * p * k)).mp hmod.symm
      simpa [Nat.add_sub_cancel_left] using hsub
    have hdvd' : p ∣ q * k := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c, mul_left_cancel₀ hp.ne_zero ?_⟩
      calc p * (q * k) = q * p * k := by ring
        _ = p ^ 2 * c := hc
        _ = p * (p * c) := by ring
    have hpk : p ∣ k := (hp.dvd_mul.mp hdvd').resolve_left fun hpq_dvd ↦
      hpq (((Nat.dvd_prime hq).mp hpq_dvd).resolve_left hp.ne_one)
    rcases hpk with ⟨c, rfl⟩
    apply hr1
    rw [hr_eq]
    have hexp : 1 + p * (p * c) = 1 + p ^ 2 * c := by ring
    rw [hexp]
    change (1 + p ^ 2 * c) % p ^ 2 = 1 % p ^ 2
    rw [Nat.add_mul_mod_self_left]
  exact (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2

private lemma zmGroup_action_ne_one {m n r : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (hr1 : ¬ r ≡ 1 [MOD m]) :
    SplitMetacyclicGroup.action m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr) ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨hn.ne'⟩
  intro h1
  have happ := DFunLike.congr_fun
    (DFunLike.congr_fun h1 (Multiplicative.ofAdd (1 : ZMod n)))
    (Multiplicative.ofAdd (1 : ZMod m))
  rw [SplitMetacyclicGroup.action_ofAdd_one, val_zmUnit, mul_one, MonoidHom.one_apply,
    MulAut.one_apply] at happ
  have hcast : (r : ZMod m) = (1 : ZMod m) := Multiplicative.ofAdd.injective happ
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hcast
  exact hr1 hcast

private lemma dvd_prime_sub_one_of_zmGroup_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r ^ q ≡ 1 [MOD p]) (hr1 : ¬ r ≡ 1 [MOD p]) : q ∣ p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let u : (ZMod p)ˣ := zmUnit p q r hq.pos hr
  have hu_ne : u ≠ 1 := by
    intro h1
    have hv := congrArg (Units.val : (ZMod p)ˣ → ZMod p) h1
    rw [val_zmUnit, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hv
    exact hr1 hv
  have hu_ord : orderOf u = q := orderOf_eq_prime (zmUnit_pow p q r hq.pos hr) hu_ne
  have hdvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rwa [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd

private lemma dvd_prime_sub_one_of_zmGroup_prime_sq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hr : r ^ q ≡ 1 [MOD p ^ 2]) (hr1 : ¬ r ≡ 1 [MOD p ^ 2]) : q ∣ p - 1 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  let u : (ZMod (p ^ 2))ˣ := zmUnit (p ^ 2) q r hq.pos hr
  have hu_ne : u ≠ 1 := by
    intro h1
    have hv := congrArg (Units.val : (ZMod (p ^ 2))ˣ → ZMod (p ^ 2)) h1
    rw [val_zmUnit, Units.val_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hv
    exact hr1 hv
  have hu_ord : orderOf u = q := orderOf_eq_prime (zmUnit_pow (p ^ 2) q r hq.pos hr) hu_ne
  have hdvd : orderOf u ∣ Fintype.card (ZMod (p ^ 2))ˣ := orderOf_dvd_card
  rw [hu_ord, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide),
    show 2 - 1 = 1 by decide, pow_one] at hdvd
  exact (hq.dvd_mul.mp hdvd).resolve_left fun hqp ↦
    hpq (((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one).symm

end ArithmeticAndBridges

/-! ### 2. Classification of Finite Groups with $|L(G) \setminus N_G| \le 3$ (Lemma 2.1) -/

section Lemma21

/-- Every finite group $G$ with $|L(G) \setminus N_G| \le 3$ is either cyclic of order $p^a$
($p$ prime, $a \le 3$), cyclic of order $pq$ ($p, q$ distinct primes), or isomorphic to a
ZM-group $\mathrm{ZM}(m, n, r)$ with $\tau(m) + \tau(n) \le 5$. -/
theorem classification_of_natCard_nonNormalizerSet_le_three
    {G : Type*} [Group G] [Finite G] (h : Nat.card (nonNormalizerSet G) ≤ 3) :
    (∃ p a : ℕ, p.Prime ∧ a ≤ 3 ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ a)))) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        Nonempty (G ≃* Multiplicative (ZMod (p * q)))) ∨
      (∃ (m n r : ℕ) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]),
        1 < m ∧ 1 < n ∧ ¬ r ≡ 1 [MOD m] ∧ Nat.Coprime m n ∧ Nat.Coprime m (r - 1) ∧
          m.divisors.card + n.divisors.card ≤ 5 ∧
          Nonempty (G ≃* ZMGroup m n r hn hr)) := by
  rcases isCyclic_or_isZMGroup_of_natCard_nonNormalizerSet_le_three h with hcyc | hzm
  · have hdiv : (Nat.card G).divisors.card ≤ 4 := by
      have hc := natCard_nonNormalizerSet_of_isCyclic G
      omega
    rcases card_divisors_le_four_of_pos Nat.card_pos hdiv with
      ⟨p, a, hp, ha, hcard⟩ | ⟨p, q, hp, hq, hpq, hcard⟩
    · exact Or.inl ⟨p, a, hp, ha, ⟨hcard ▸ (zmodCyclicMulEquiv hcyc).symm⟩⟩
    · exact Or.inr (Or.inl ⟨p, q, hp, hq, hpq, ⟨hcard ▸ (zmodCyclicMulEquiv hcyc).symm⟩⟩)
  · right; right
    obtain ⟨m, n, r, hn, hr, hm_lt, hn_lt, hr1, hcop_mn, hcop_mr, ⟨e⟩⟩ :=
      hzm.exists_mulEquiv_zmGroup
    have hle := zmGroup_divisors_card_sub_two_le_nonNormalizerSet m n r hn hr hm_lt hn_lt hcop_mn
    rw [← natCard_nonNormalizerSet_eq_of_mulEquiv e] at hle
    exact ⟨m, n, r, hn, hr, hm_lt, hn_lt, hr1, hcop_mn, hcop_mr, by omega, ⟨e⟩⟩

end Lemma21

/-! ### 3. Exact Non-Normalizer Counts for ZM-Groups -/

section ZMGroupCounts

private lemma baseSubgroup_eq_zpowers_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) :
    SplitMetacyclicGroup.baseSubgroup m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr) =
      Subgroup.zpowers (ZMGroup.a m n r hn hr) := by
  have : NeZero m := ⟨hm.ne'⟩
  ext g
  rw [SplitMetacyclicGroup.baseSubgroup_eq_range_inl, MonoidHom.mem_range,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨((Multiplicative.toAdd y).val : ℤ), ?_⟩
    rw [zpow_natCast, ZMGroup.a_def, SplitMetacyclicGroup.a_def, ← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  · rintro ⟨k, rfl⟩
    exact ⟨(Multiplicative.ofAdd (1 : ZMod m)) ^ k, by
      rw [ZMGroup.a_def, SplitMetacyclicGroup.a_def, map_zpow]⟩

/-- For $1 < m$, prime $q$, $r^q \equiv 1 \pmod m$, and $\gcd(m, r - 1) = 1$, every subgroup of
$\mathrm{ZM}(m, q, r)$ not contained in the normal cyclic base subgroup is self-normalizing, so
$|L(\mathrm{ZM}(m, q, r)) \setminus N_{\mathrm{ZM}(m, q, r)}| = \tau(m)$. -/
theorem natCard_nonNormalizerSet_zmGroup_of_prime_right
    {m q r : ℕ} (hm : 1 < m) (hq : q.Prime) (hr : r ^ q ≡ 1 [MOD m])
    (hcop : Nat.Coprime m (r - 1)) :
    Nat.card (nonNormalizerSet (ZMGroup m q r hq.pos hr)) = m.divisors.card := by
  let G := ZMGroup m q r hq.pos hr
  have : NeZero m := ⟨by omega⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [ZMGroup.nat_card]; exact mul_ne_zero (by omega) hq.ne_zero)
  let G₁ : Subgroup G :=
    SplitMetacyclicGroup.baseSubgroup m q (zmUnit m q r hq.pos hr) (zmUnit_pow m q r hq.pos hr)
  let a : G := ZMGroup.a m q r hq.pos hr
  let b : G := ZMGroup.b m q r hq.pos hr
  have hG₁_ker : G₁ = SemidirectProduct.rightHom.ker :=
    SplitMetacyclicGroup.baseSubgroup_def m q (zmUnit m q r hq.pos hr)
      (zmUnit_pow m q r hq.pos hr)
  have hG₁_norm : G₁.Normal :=
    SplitMetacyclicGroup.normal_baseSubgroup m q (zmUnit m q r hq.pos hr)
      (zmUnit_pow m q r hq.pos hr)
  have hG₁_cyc : IsCyclic G₁ := inferInstance
  have hG₁_card : Nat.card G₁ = m := by
    rw [Nat.card_congr
      (SplitMetacyclicGroup.baseSubgroupMulEquiv m q (zmUnit m q r hq.pos hr)
        (zmUnit_pow m q r hq.pos hr)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hG₁_ne_top : G₁ ≠ ⊤ := by
    intro htop
    have h1 := congrArg (fun H : Subgroup G ↦ Nat.card H) htop
    rw [Subgroup.card_top, hG₁_card, ZMGroup.nat_card] at h1
    nlinarith [hq.two_le]
  have hG₁_zpow : G₁ = Subgroup.zpowers a := baseSubgroup_eq_zpowers_a (by omega) hq.pos hr
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    rw [hr_zero, Nat.zero_sub, Nat.coprime_zero_right] at hcop
    omega
  have hset : nonNormalizerSet G = {H : Subgroup G | H ≤ G₁} := by
    ext H
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hH
      by_contra hnotle
      have hmap_ne_bot : H.map SemidirectProduct.rightHom ≠ ⊥ := by
        intro hbot
        apply hnotle
        intro x hx
        rw [hG₁_ker, MonoidHom.mem_ker]
        have hxmem : SemidirectProduct.rightHom x ∈ (⊥ : Subgroup (Multiplicative (ZMod q))) :=
          hbot ▸ Subgroup.mem_map_of_mem _ hx
        exact Subgroup.mem_bot.mp hxmem
      have hmap_card_gt : 1 < Nat.card (H.map SemidirectProduct.rightHom) :=
        (Subgroup.one_lt_card_iff_ne_bot _).mpr hmap_ne_bot
      have hmap_dvd : Nat.card (H.map SemidirectProduct.rightHom) ∣ q := by
        have h1 := Subgroup.card_subgroup_dvd_card (H.map SemidirectProduct.rightHom)
        rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h1
      have hmap_eq_q : Nat.card (H.map SemidirectProduct.rightHom) = q :=
        ((Nat.dvd_prime hq).mp hmap_dvd).resolve_left (by omega)
      have hmap_top : H.map SemidirectProduct.rightHom = ⊤ :=
        Subgroup.eq_top_of_card_eq _
          (by rw [hmap_eq_q, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
      have hb_mem : SemidirectProduct.rightHom b ∈ H.map SemidirectProduct.rightHom := by
        rw [hmap_top]; exact Subgroup.mem_top _
      obtain ⟨h, hhH, hh_right⟩ := Subgroup.mem_map.mp hb_mem
      have hbh_ker : b⁻¹ * h ∈ G₁ := by
        rw [hG₁_ker, MonoidHom.mem_ker, map_mul, map_inv, hh_right, inv_mul_cancel]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hG₁_zpow ▸ hbh_ker)
      have hh_eq : h = b * a ^ k := by
        calc h = b * (b⁻¹ * h) := by group
          _ = b * a ^ k := by rw [hk]
      have hnorm_inf : Subgroup.normalizer (H : Set G) ⊓ G₁ ≤ H := by
        rintro x ⟨hxN, hxG₁⟩
        obtain ⟨d, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hG₁_zpow ▸ hxG₁)
        have hconj : h⁻¹ * a ^ d * h = a ^ (d * (r : ℤ)) := by
          have hb_conj : b⁻¹ * a ^ d * b = (b⁻¹ * a * b) ^ d := by
            simpa [MulAut.conj_apply] using map_zpow (MulAut.conj b⁻¹) a d
          calc h⁻¹ * a ^ d * h
              = a ^ (-k) * (b⁻¹ * a ^ d * b) * a ^ k := by
                  rw [hh_eq, mul_inv_rev, zpow_neg]; group
            _ = a ^ (-k) * (b⁻¹ * a * b) ^ d * a ^ k := by rw [hb_conj]
            _ = a ^ (-k) * (a ^ r) ^ d * a ^ k := by rw [ZMGroup.b_inv_mul_a_mul_b]
            _ = a ^ (-k + (r : ℤ) * d + k) := by
                  rw [← zpow_natCast a r, ← zpow_mul, ← zpow_add, ← zpow_add]
            _ = a ^ (d * (r : ℤ)) := by congr 1; ring
        have hinv_mem : (a ^ d)⁻¹ ∈ Subgroup.normalizer (H : Set G) :=
          (Subgroup.normalizer (H : Set G)).inv_mem hxN
        have hcomm_mem : ((a ^ d)⁻¹ * h⁻¹ * a ^ d) * h ∈ H := by
          have h1 : (a ^ d)⁻¹ * h⁻¹ * ((a ^ d)⁻¹)⁻¹ ∈ H :=
            (Subgroup.mem_normalizer_iff.mp hinv_mem h⁻¹).mp (H.inv_mem hhH)
          rw [inv_inv] at h1
          exact H.mul_mem h1 hhH
        have hpow_mem : (a ^ d) ^ ((r - 1 : ℕ) : ℤ) ∈ H := by
          have heq : ((a ^ d)⁻¹ * h⁻¹ * a ^ d) * h = (a ^ d) ^ ((r - 1 : ℕ) : ℤ) := by
            calc ((a ^ d)⁻¹ * h⁻¹ * a ^ d) * h
                = (a ^ d)⁻¹ * (h⁻¹ * a ^ d * h) := by group
              _ = a ^ (-d) * a ^ (d * (r : ℤ)) := by rw [zpow_neg, hconj]
              _ = a ^ (-d + d * (r : ℤ)) := by rw [← zpow_add]
              _ = a ^ (d * ((r - 1 : ℕ) : ℤ)) := by
                    congr 1; rw [Nat.cast_sub hr_pos, Nat.cast_one]; ring
              _ = (a ^ d) ^ ((r - 1 : ℕ) : ℤ) := by rw [← zpow_mul]
          exact heq ▸ hcomm_mem
        obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
        have ham : (a ^ d) ^ (m : ℤ) = 1 := by
          rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ZMGroup.a_pow_m, one_zpow]
        have hx_eq : a ^ d = ((a ^ d) ^ ((r - 1 : ℕ) : ℤ)) ^ v := by
          calc a ^ d = (a ^ d) ^ (1 : ℤ) := (zpow_one _).symm
            _ = (a ^ d) ^ (u * (m : ℤ) + v * ((r - 1 : ℕ) : ℤ)) := by rw [huv]
            _ = ((a ^ d) ^ (m : ℤ)) ^ u * ((a ^ d) ^ ((r - 1 : ℕ) : ℤ)) ^ v := by
                  rw [zpow_add, mul_comm u, zpow_mul, mul_comm v, zpow_mul]
            _ = ((a ^ d) ^ ((r - 1 : ℕ) : ℤ)) ^ v := by rw [ham, one_zpow, one_mul]
        rw [hx_eq]
        exact H.zpow_mem hpow_mem v
      have hnorm_eq : Subgroup.normalizer (H : Set G) = H := by
        refine le_antisymm ?_ Subgroup.le_normalizer
        intro g hg
        have hg_mem : SemidirectProduct.rightHom g ∈ H.map SemidirectProduct.rightHom := by
          rw [hmap_top]; exact Subgroup.mem_top _
        obtain ⟨h', hh'H, hh'_right⟩ := Subgroup.mem_map.mp hg_mem
        have hker : g * h'⁻¹ ∈ G₁ := by
          rw [hG₁_ker, MonoidHom.mem_ker, map_mul, map_inv, hh'_right, mul_inv_cancel]
        have hgh'_H : g * h'⁻¹ ∈ H :=
          hnorm_inf ⟨(Subgroup.normalizer (H : Set G)).mul_mem hg
            ((Subgroup.normalizer (H : Set G)).inv_mem (Subgroup.le_normalizer hh'H)), hker⟩
        simpa [mul_assoc] using H.mul_mem hgh'_H hh'H
      exact (mem_nonNormalizerSet_iff.mp hH) H hnorm_eq
    · intro hHG₁
      exact not_mem_normalizerSet_of_le_normal_isCyclic hG₁_norm hHG₁ fun htop ↦
        hG₁_ne_top (top_unique (htop ▸ hHG₁))
  rw [hset]
  let e : Subgroup G₁ ≃ {H : Subgroup G | H ≤ G₁} :=
    { toFun := fun K ↦ ⟨K.map G₁.subtype, Subgroup.map_subtype_le K⟩
      invFun := fun H ↦ H.1.subgroupOf G₁
      left_inv := fun K ↦ Subgroup.comap_map_eq_self_of_injective G₁.subtype_injective K
      right_inv := fun H ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le H.2) }
  rw [← Nat.card_congr e, natCard_subgroup_of_isCyclic G₁, hG₁_card]

/-- Exact non-normalizer count of $\mathrm{ZM}(p, q, r)$ for primes $p, q$ with
$r^q \equiv 1 \pmod p$ and $r \not\equiv 1 \pmod p$: $|L(G) \setminus N_G| = 2$. -/
theorem natCard_nonNormalizerSet_zmGroup_prime_prime
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r ^ q ≡ 1 [MOD p]) (hr1 : ¬ r ≡ 1 [MOD p]) :
    Nat.card (nonNormalizerSet (ZMGroup p q r hq.pos hr)) = 2 := by
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_zero : r = 0 := by omega
    rw [hr_zero, zero_pow hq.ne_zero] at hr
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hr.symm)
  have hcop : Nat.Coprime p (r - 1) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hr1 ((Nat.modEq_iff_dvd' hr_pos).mpr hdvd).symm
  rw [natCard_nonNormalizerSet_zmGroup_of_prime_right hp.one_lt hq hr hcop,
    card_divisors_eq_two_iff.mpr hp]

/-- Exact non-normalizer count of $\mathrm{ZM}(p^2, q, r)$ for primes $p, q$ with
$r^q \equiv 1 \pmod{p^2}$ and $\gcd(p^2, r - 1) = 1$: $|L(G) \setminus N_G| = 3$. -/
theorem natCard_nonNormalizerSet_zmGroup_prime_sq_prime
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r ^ q ≡ 1 [MOD p ^ 2]) (hcop : Nat.Coprime (p ^ 2) (r - 1)) :
    Nat.card (nonNormalizerSet (ZMGroup (p ^ 2) q r hq.pos hr)) = 3 := by
  rw [natCard_nonNormalizerSet_zmGroup_of_prime_right (by nlinarith [hp.two_le]) hq hr hcop,
    card_divisors_prime_pow hp 2]

private lemma dvd_prime_mul_cases {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p * q) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp

private lemma le_normalizer_of_le_isMulCommutative {G : Type*} [Group G]
    {Q L : Subgroup G} (hQ : IsMulCommutative Q) (hLQ : L ≤ Q) :
    Q ≤ Subgroup.normalizer (L : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro l
  have hcomm : ∀ u ∈ Q, ∀ v ∈ Q, u * v = v * u := fun u hu v hv ↦
    congrArg Subtype.val ((@IsMulCommutative.is_comm Q _ hQ).comm ⟨u, hu⟩ ⟨v, hv⟩)
  constructor
  · intro hl
    rw [hcomm x hx l (hLQ hl), mul_inv_cancel_right]
    exact hl
  · intro hconj
    have h1 := hcomm x⁻¹ (Q.inv_mem hx) (x * l * x⁻¹) (hLQ hconj)
    have heq : l = x * l * x⁻¹ := by
      calc l = x⁻¹ * (x * l * x⁻¹) * x := by group
        _ = (x * l * x⁻¹) * x⁻¹ * x := by rw [h1]
        _ = x * l * x⁻¹ := by group
    exact heq ▸ hconj

/-- Every ZM-group $\mathrm{ZM}(p, q^2, r)$ ($p, q$ distinct primes, $r^{q^2} \equiv 1 \pmod p$,
$\gcd(p, r - 1) = 1$) has at least $4$ non-normalizer subgroups: $\bot$, $\langle a \rangle$,
$\langle b^q \rangle$, and the index-$q$ normal subgroup $\langle a, b^q \rangle$. -/
theorem four_le_natCard_nonNormalizerSet_zmGroup_prime_prime_sq
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r ^ (q ^ 2) ≡ 1 [MOD p]) (hcop : Nat.Coprime p (r - 1)) :
    4 ≤ Nat.card (nonNormalizerSet (ZMGroup p (q ^ 2) r (pow_pos hq.pos 2) hr)) := by
  classical
  let hn : 0 < q ^ 2 := pow_pos hq.pos 2
  let G := ZMGroup p (q ^ 2) r hn hr
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (q ^ 2) := ⟨hn.ne'⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [ZMGroup.nat_card]; exact mul_ne_zero hp.ne_zero hn.ne')
  let a : G := ZMGroup.a p (q ^ 2) r hn hr
  let b : G := ZMGroup.b p (q ^ 2) r hn hr
  let G₁ : Subgroup G :=
    SplitMetacyclicGroup.baseSubgroup p (q ^ 2) (zmUnit p (q ^ 2) r hn hr)
      (zmUnit_pow p (q ^ 2) r hn hr)
  let B : Subgroup G := Subgroup.zpowers b
  let B₁ : Subgroup G := Subgroup.zpowers (b ^ q)
  let Q₁ : Subgroup (Multiplicative (ZMod (q ^ 2))) :=
    Subgroup.zpowers (SemidirectProduct.rightHom (b ^ q))
  let H : Subgroup G := Q₁.comap SemidirectProduct.rightHom
  have hG_card : Nat.card G = p * q ^ 2 := ZMGroup.nat_card p (q ^ 2) r hn hr
  have hG₁_ker : G₁ = SemidirectProduct.rightHom.ker :=
    SplitMetacyclicGroup.baseSubgroup_def p (q ^ 2) (zmUnit p (q ^ 2) r hn hr)
      (zmUnit_pow p (q ^ 2) r hn hr)
  have hG₁_norm : G₁.Normal :=
    SplitMetacyclicGroup.normal_baseSubgroup p (q ^ 2) (zmUnit p (q ^ 2) r hn hr)
      (zmUnit_pow p (q ^ 2) r hn hr)
  have hG₁_cyc : IsCyclic G₁ := inferInstance
  have hG₁_zpow : G₁ = Subgroup.zpowers a := baseSubgroup_eq_zpowers_a hp.pos hn hr
  have hG₁_card : Nat.card G₁ = p := by
    rw [Nat.card_congr
      (SplitMetacyclicGroup.baseSubgroupMulEquiv p (q ^ 2) (zmUnit p (q ^ 2) r hn hr)
        (zmUnit_pow p (q ^ 2) r hn hr)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB_card : Nat.card B = q ^ 2 := by rw [Nat.card_zpowers, ZMGroup.orderOf_b]
  have hB₁_card : Nat.card B₁ = q := by
    rw [Nat.card_zpowers, orderOf_pow, ZMGroup.orderOf_b,
      Nat.gcd_eq_right (dvd_pow_self q (by decide)), sq, Nat.mul_div_cancel_left q hq.pos]
  let t : CalhounTriple p (q ^ 2) r :=
    { m₁ := 1, n₁ := q, s := 0, hm₁ := one_dvd p,
      hn₁ := dvd_pow_self q (by decide), hs := Nat.zero_lt_one, hdvd := one_dvd _ }
  have hH_eq_triple : H = ZMGroup.subgroupOfTriple hn hr t := by
    refine le_antisymm ?_ ?_
    · intro g hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg : SemidirectProduct.rightHom g ∈ Q₁)
      have hker : ((b ^ q) ^ k)⁻¹ * g ∈ G₁ := by
        rw [hG₁_ker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
      have ha_mem : a ∈ ZMGroup.subgroupOfTriple hn hr t := by
        rw [ZMGroup.subgroupOfTriple_def]; exact Subgroup.subset_closure (by simp [t, a])
      have hbq_mem : b ^ q ∈ ZMGroup.subgroupOfTriple hn hr t := by
        rw [ZMGroup.subgroupOfTriple_def]; exact Subgroup.subset_closure (by simp [t, b])
      have hrem : ((b ^ q) ^ k)⁻¹ * g ∈ ZMGroup.subgroupOfTriple hn hr t :=
        Subgroup.zpowers_le.mpr ha_mem (hG₁_zpow ▸ hker)
      have hmul : (b ^ q) ^ k * (((b ^ q) ^ k)⁻¹ * g) = g := by group
      rw [← hmul]
      exact (ZMGroup.subgroupOfTriple hn hr t).mul_mem
        ((ZMGroup.subgroupOfTriple hn hr t).zpow_mem hbq_mem k) hrem
    · rw [ZMGroup.subgroupOfTriple_def, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · change SemidirectProduct.rightHom (a ^ 1) ∈ Q₁
        simp only [pow_one, a, SemidirectProduct.rightHom_eq_right, ZMGroup.right_a]
        exact Q₁.one_mem
      · change SemidirectProduct.rightHom (b ^ q * a ^ 0) ∈ Q₁
        rw [pow_zero, mul_one]; exact Subgroup.mem_zpowers _
  have hH_card : Nat.card H = p * q := by
    rw [hH_eq_triple, ZMGroup.natCard_subgroupOfTriple hp.pos hn hr hcop t]
    change p * q ^ 2 / (1 * q) = p * q
    rw [one_mul, sq, ← mul_assoc, Nat.mul_div_cancel _ hq.pos]
  have hH_norm : H.Normal :=
    Subgroup.Normal.comap (Subgroup.normal_of_isMulCommutative Q₁) SemidirectProduct.rightHom
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ by
    have h1 := congrArg (fun K : Subgroup G ↦ Nat.card K) htop
    rw [Subgroup.card_top, hH_card, hG_card, sq] at h1
    nlinarith [hp.two_le, hq.two_le]
  have hG₁_ne_top : G₁ ≠ ⊤ := fun htop ↦ by
    have h1 := congrArg (fun K : Subgroup G ↦ Nat.card K) htop
    rw [Subgroup.card_top, hG₁_card, hG_card] at h1
    nlinarith [hp.two_le, hq.two_le]
  have hbot_mem : (⊥ : Subgroup G) ∈ nonNormalizerSet G :=
    not_mem_normalizerSet_of_le_normal_isCyclic hG₁_norm bot_le fun htop ↦
      hG₁_ne_top (top_unique (htop ▸ bot_le))
  have hG₁_mem : G₁ ∈ nonNormalizerSet G :=
    not_mem_normalizerSet_of_le_normal_isCyclic hG₁_norm le_rfl hG₁_ne_top
  have hB₁_mem : B₁ ∈ nonNormalizerSet G := by
    have hB₁_le : B₁ ≤ B := Subgroup.zpowers_le.mpr (Subgroup.pow_mem B (Subgroup.mem_zpowers b) q)
    have hB₁_lt : B₁ < B := lt_of_le_of_ne hB₁_le fun heq ↦ by
      have h1 := congrArg (fun K : Subgroup G ↦ Nat.card K) heq
      rw [hB₁_card, hB_card, sq] at h1
      nlinarith [hq.two_le]
    exact not_mem_normalizerSet_of_lt_isMulCommutative inferInstance hB₁_lt
  have hH_mem : H ∈ nonNormalizerSet G := by
    rw [mem_nonNormalizerSet_iff]
    intro L hNL
    have hLH : L ≤ H := hNL ▸ Subgroup.le_normalizer
    have hL_dvd : Nat.card L ∣ p * q := hH_card ▸ Subgroup.card_dvd_of_le hLH
    rcases dvd_prime_mul_cases hp hq hL_dvd with hL1 | hLp | hLq | hLpq
    · rw [Subgroup.card_eq_one.mp hL1, Subgroup.normalizer_eq_top_iff.mpr inferInstance] at hNL
      exact hH_ne_top hNL.symm
    · have hL_le_G₁ : L ≤ G₁ := by
        intro x hx
        rw [hG₁_ker, MonoidHom.mem_ker]
        have hord_x : orderOf x ∣ p := by
          have h0 : orderOf (⟨x, hx⟩ : L) ∣ Nat.card L := orderOf_dvd_natCard (⟨x, hx⟩ : L)
          rwa [Subgroup.orderOf_mk, hLp] at h0
        have h1 : orderOf (SemidirectProduct.rightHom x) ∣ p :=
          (orderOf_map_dvd SemidirectProduct.rightHom x).trans hord_x
        have h2 : orderOf (SemidirectProduct.rightHom x) ∣ q ^ 2 := by
          have h0 := orderOf_dvd_natCard (x := SemidirectProduct.rightHom x)
          rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h0
        have hcop_pq2 : Nat.Coprime p (q ^ 2) :=
          ((Nat.coprime_primes hp hq).mpr hpq).pow_right 2
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop_pq2 ▸ Nat.dvd_gcd h1 h2))
      have hL_eq_G₁ : L = G₁ := Subgroup.eq_of_le_of_card_ge hL_le_G₁ (by rw [hLp, hG₁_card])
      rw [hL_eq_G₁, Subgroup.normalizer_eq_top_iff.mpr hG₁_norm] at hNL
      exact hH_ne_top hNL.symm
    · have hLp_grp : IsPGroup q L := IsPGroup.of_card (by rw [hLq, pow_one])
      obtain ⟨Q, hLQ⟩ := hLp_grp.exists_le_sylow
      obtain ⟨Q₀, hBQ₀⟩ := (IsPGroup.of_card hB_card).exists_le_sylow
      have hQ₀_card : Nat.card (Q₀ : Subgroup G) = q ^ 2 := by
        obtain ⟨k, hk⟩ := Q₀.isPGroup.exists_card_eq
        have hdvd_G : q ^ k ∣ p * q ^ 2 := by
          have h0 := Subgroup.card_subgroup_dvd_card (Q₀ : Subgroup G)
          rwa [hk, hG_card] at h0
        have hdvd_q2 : q ^ k ∣ q ^ 2 :=
          ((Nat.coprime_primes hq hp).mpr hpq.symm |>.pow_left k).dvd_of_dvd_mul_left hdvd_G
        have hle_q2 : Nat.card (Q₀ : Subgroup G) ≤ q ^ 2 := by
          rw [hk]; exact Nat.le_of_dvd hn hdvd_q2
        have hge_q2 : q ^ 2 ≤ Nat.card (Q₀ : Subgroup G) := by
          have h0 := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hBQ₀)
          rwa [hB_card] at h0
        omega
      have hBQ₀_eq : B = (Q₀ : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hBQ₀ (by rw [hB_card, hQ₀_card])
      let eQ : (Q : Subgroup G) ≃* (Q₀ : Subgroup G) := Sylow.equiv Q Q₀
      have hQ_card : Nat.card (Q : Subgroup G) = q ^ 2 := by
        rw [Nat.card_congr eQ.toEquiv, hQ₀_card]
      have hQ₀_comm : IsMulCommutative (Q₀ : Subgroup G) := hBQ₀_eq ▸ inferInstance
      have hQ_comm : IsMulCommutative (Q : Subgroup G) := ⟨⟨fun x y ↦ eQ.injective (by
        rw [map_mul, map_mul]
        exact (@IsMulCommutative.is_comm (Q₀ : Subgroup G) _ hQ₀_comm).comm (eQ x) (eQ y))⟩⟩
      have hQ_le_H : (Q : Subgroup G) ≤ H :=
        hNL ▸ le_normalizer_of_le_isMulCommutative hQ_comm hLQ
      have hq2_dvd : q ^ 2 ∣ p * q :=
        hQ_card ▸ hH_card ▸ Subgroup.card_dvd_of_le hQ_le_H
      have hqp : q ∣ p := by
        rcases hq2_dvd with ⟨c, hc⟩
        refine ⟨c, mul_right_cancel₀ hq.ne_zero ?_⟩
        calc p * q = q ^ 2 * c := hc
          _ = q * c * q := by ring
      exact hpq (((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one).symm
    · have hL_eq_H : L = H := Subgroup.eq_of_le_of_card_ge hLH (by rw [hLpq, hH_card])
      rw [hL_eq_H, Subgroup.normalizer_eq_top_iff.mpr hH_norm] at hNL
      exact hH_ne_top hNL.symm
  let S : Finset (Subgroup G) := {⊥, G₁, B₁, H}
  have hS_card : S.card = 4 := by
    have hne : ∀ A C : Subgroup G, Nat.card A ≠ Nat.card C → A ≠ C :=
      fun _ _ hne heq ↦ hne (congrArg (fun K : Subgroup G ↦ Nat.card K) heq)
    have h1 : (⊥ : Subgroup G) ≠ G₁ :=
      hne _ _ (by rw [Subgroup.card_bot, hG₁_card]; exact hp.ne_one.symm)
    have h2 : (⊥ : Subgroup G) ≠ B₁ :=
      hne _ _ (by rw [Subgroup.card_bot, hB₁_card]; exact hq.ne_one.symm)
    have h3 : (⊥ : Subgroup G) ≠ H :=
      hne _ _ (by rw [Subgroup.card_bot, hH_card]; nlinarith [hp.two_le, hq.two_le])
    have h4 : G₁ ≠ B₁ := hne _ _ (by rw [hG₁_card, hB₁_card]; exact hpq)
    have h5 : G₁ ≠ H := hne _ _ (by rw [hG₁_card, hH_card]; nlinarith [hp.two_le, hq.two_le])
    have h6 : B₁ ≠ H := hne _ _ (by rw [hB₁_card, hH_card]; nlinarith [hp.two_le, hq.two_le])
    simp [S, h1, h2, h3, h4, h5, h6]
  have hS_sub : (S : Set (Subgroup G)) ⊆ nonNormalizerSet G := by
    intro K hK
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl | rfl | rfl
    · exact hbot_mem
    · exact hG₁_mem
    · exact hB₁_mem
    · exact hH_mem
  have hle := Set.ncard_le_ncard hS_sub (Set.toFinite _)
  rwa [Set.ncard_coe_finset, hS_card, ← Nat.card_coe_set_eq] at hle

end ZMGroupCounts

/-! ### 4. Theorem 1.2(a)–(c) -/

section Theorem12

/-- A finite group $G$ satisfies $|N_G| = |L(G)| - 1$ if and only if
$G \cong \mathbb{Z}_p$ for some prime $p$. -/
theorem natCard_normalizerSet_eq_sub_one_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 1 ↔
      ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  rw [natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 1]
  constructor
  · intro h1
    rcases classification_of_natCard_nonNormalizerSet_le_three
        (by omega : Nat.card (nonNormalizerSet G) ≤ 3) with
      ⟨p, a, hp, _, ⟨e⟩⟩ | ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ |
      ⟨m, n, r, hn, hr, hm_lt, hn_lt, _, hcop_mn, _, _, ⟨e⟩⟩
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (pow_pos hp.pos a), card_divisors_prime_pow hp a] at h1
      have ha1 : a = 1 := by omega
      subst ha1
      exact ⟨p, hp, ⟨pow_one p ▸ e⟩⟩
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (Nat.mul_pos hp.pos hq.pos),
        card_divisors_prime_mul hp hq hpq] at h1
      omega
    · have hle := zmGroup_divisors_card_sub_two_le_nonNormalizerSet m n r hn hr hm_lt hn_lt hcop_mn
      rw [← natCard_nonNormalizerSet_eq_of_mulEquiv e, h1] at hle
      have hm2 := two_le_card_divisors_of_one_lt hm_lt
      have hn2 := two_le_card_divisors_of_one_lt hn_lt
      omega
  · rintro ⟨p, hp, ⟨e⟩⟩
    rw [natCard_nonNormalizerSet_eq_of_mulEquiv e, natCard_nonNormalizerSet_zmod hp.pos,
      card_divisors_eq_two_iff.mpr hp]

/-- A finite group $G$ satisfies $|N_G| = |L(G)| - 2$ if and only if
$G \cong \mathbb{Z}_{p^2}$ ($p$ prime) or $G \cong \mathbb{Z}_p \rtimes \mathbb{Z}_q$
(non-abelian semidirect product with $p, q$ primes and $q \mid p - 1$). -/
theorem natCard_normalizerSet_eq_sub_two_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 2 ↔
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ 2)))) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ∣ p - 1 ∧
          ∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod p)),
            φ ≠ 1 ∧ Nonempty (G ≃* Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod q))) := by
  rw [natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 2]
  constructor
  · intro h2
    rcases classification_of_natCard_nonNormalizerSet_le_three
        (by omega : Nat.card (nonNormalizerSet G) ≤ 3) with
      ⟨p, a, hp, _, ⟨e⟩⟩ | ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ |
      ⟨m, n, r, hn, hr, hm_lt, hn_lt, hr1, hcop_mn, _, _, ⟨e⟩⟩
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (pow_pos hp.pos a), card_divisors_prime_pow hp a] at h2
      have ha2 : a = 2 := by omega
      subst ha2
      exact Or.inl ⟨p, hp, ⟨e⟩⟩
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (Nat.mul_pos hp.pos hq.pos),
        card_divisors_prime_mul hp hq hpq] at h2
      omega
    · have hle := zmGroup_divisors_card_sub_two_le_nonNormalizerSet m n r hn hr hm_lt hn_lt hcop_mn
      rw [← natCard_nonNormalizerSet_eq_of_mulEquiv e, h2] at hle
      have hm2 := two_le_card_divisors_of_one_lt hm_lt
      have hn2 := two_le_card_divisors_of_one_lt hn_lt
      have hm_prime : m.Prime := card_divisors_eq_two_iff.mp (by omega)
      have hn_prime : n.Prime := card_divisors_eq_two_iff.mp (by omega)
      have hdvd : n ∣ m - 1 := dvd_prime_sub_one_of_zmGroup_prime hm_prime hn_prime hr hr1
      right
      exact ⟨m, n, hm_prime, hn_prime, hdvd,
        SplitMetacyclicGroup.action m n (zmUnit m n r hn hr) (zmUnit_pow m n r hn hr),
        zmGroup_action_ne_one hm_lt hn hr hr1, ⟨e⟩⟩
  · rintro (⟨p, hp, ⟨e⟩⟩ | ⟨p, q, hp, hq, _, φ, hφ, ⟨e⟩⟩)
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (pow_pos hp.pos 2), card_divisors_prime_pow hp 2]
    · obtain ⟨r, hr, hr1, ⟨e2⟩⟩ := semidirectProduct_exists_zmGroup hp.one_lt hq.pos φ hφ
      rw [natCard_nonNormalizerSet_eq_of_mulEquiv (e.trans e2)]
      exact natCard_nonNormalizerSet_zmGroup_prime_prime hp hq hr hr1

/-- A finite group $G$ satisfies $|N_G| = |L(G)| - 3$ if and only if
$G \cong \mathbb{Z}_{p^3}$ ($p$ prime), $G \cong \mathbb{Z}_{pq}$ ($p, q$ distinct primes), or
$G \cong \mathbb{Z}_{p^2} \rtimes \mathbb{Z}_q$ (non-abelian semidirect product with $p, q$ primes
and $q \mid p - 1$). -/
theorem natCard_normalizerSet_eq_sub_three_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 3 ↔
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ 3)))) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
          Nonempty (G ≃* Multiplicative (ZMod (p * q)))) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ∣ p - 1 ∧
          ∃ φ : Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod (p ^ 2))),
            φ ≠ 1 ∧
              Nonempty (G ≃* Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod q))) := by
  rw [natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 3]
  constructor
  · intro h3
    rcases classification_of_natCard_nonNormalizerSet_le_three
        (by omega : Nat.card (nonNormalizerSet G) ≤ 3) with
      ⟨p, a, hp, _, ⟨e⟩⟩ | ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ |
      ⟨m, n, r, hn, hr, hm_lt, hn_lt, hr1, hcop_mn, hcop_mr, hsum, ⟨e⟩⟩
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (pow_pos hp.pos a), card_divisors_prime_pow hp a] at h3
      have ha3 : a = 3 := by omega
      subst ha3
      exact Or.inl ⟨p, hp, ⟨e⟩⟩
    · exact Or.inr (Or.inl ⟨p, q, hp, hq, hpq, ⟨e⟩⟩)
    · have hm2 := two_le_card_divisors_of_one_lt hm_lt
      have hn2 := two_le_card_divisors_of_one_lt hn_lt
      have hcases : (m.divisors.card = 2 ∧ n.divisors.card = 2) ∨
          (m.divisors.card = 3 ∧ n.divisors.card = 2) ∨
          (m.divisors.card = 2 ∧ n.divisors.card = 3) := by omega
      rcases hcases with ⟨hm_eq, hn_eq⟩ | ⟨hm_eq, hn_eq⟩ | ⟨hm_eq, hn_eq⟩
      · exfalso
        have hm_p : m.Prime := card_divisors_eq_two_iff.mp hm_eq
        have hn_q : n.Prime := card_divisors_eq_two_iff.mp hn_eq
        rw [natCard_nonNormalizerSet_eq_of_mulEquiv e] at h3
        have h2 := natCard_nonNormalizerSet_zmGroup_prime_prime hm_p hn_q hr hr1
        omega
      · obtain ⟨p, hp, rfl⟩ := card_divisors_eq_three_iff.mp hm_eq
        have hq : n.Prime := card_divisors_eq_two_iff.mp hn_eq
        have hpq : p ≠ n := by
          rintro rfl
          have h1 : p ∣ Nat.gcd (p ^ 2) p := Nat.dvd_gcd (dvd_pow_self p (by decide)) dvd_rfl
          rw [hcop_mn] at h1
          exact hp.not_dvd_one h1
        have hdvd : n ∣ p - 1 := dvd_prime_sub_one_of_zmGroup_prime_sq hp hq hpq hr hr1
        right; right
        exact ⟨p, n, hp, hq, hdvd,
          SplitMetacyclicGroup.action (p ^ 2) n (zmUnit (p ^ 2) n r hn hr)
            (zmUnit_pow (p ^ 2) n r hn hr),
          zmGroup_action_ne_one hm_lt hn hr hr1, ⟨e⟩⟩
      · exfalso
        have hp : m.Prime := card_divisors_eq_two_iff.mp hm_eq
        obtain ⟨q, hq, rfl⟩ := card_divisors_eq_three_iff.mp hn_eq
        have hpq : m ≠ q := by
          rintro rfl
          have h1 : m ∣ Nat.gcd m (m ^ 2) := Nat.dvd_gcd dvd_rfl (dvd_pow_self m (by decide))
          rw [hcop_mn] at h1
          exact hp.not_dvd_one h1
        rw [natCard_nonNormalizerSet_eq_of_mulEquiv e] at h3
        have h4 := four_le_natCard_nonNormalizerSet_zmGroup_prime_prime_sq hp hq hpq hr hcop_mr
        omega
  · rintro (⟨p, hp, ⟨e⟩⟩ | ⟨p, q, hp, hq, hpq, ⟨e⟩⟩ | ⟨p, q, hp, hq, hqdvd, φ, hφ, ⟨e⟩⟩)
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (pow_pos hp.pos 3), card_divisors_prime_pow hp 3]
    · rw [natCard_nonNormalizerSet_eq_of_mulEquiv e,
        natCard_nonNormalizerSet_zmod (Nat.mul_pos hp.pos hq.pos),
        card_divisors_prime_mul hp hq hpq]
    · have hpq : p ≠ q := by
        have hp2 := hp.two_le
        have hq2 := hq.two_le
        have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hqdvd
        omega
      obtain ⟨r, hr, hr1, ⟨e2⟩⟩ :=
        semidirectProduct_exists_zmGroup (by nlinarith [hp.two_le]) hq.pos φ hφ
      have hcop := coprime_prime_sq_sub_one_of_pow_prime_modEq hp hq hpq hr hr1
      rw [natCard_nonNormalizerSet_eq_of_mulEquiv (e.trans e2)]
      exact natCard_nonNormalizerSet_zmGroup_prime_sq_prime hp hq hr hcop

end Theorem12

/-! ### 5. Section 2 Remark and Odd Dihedral ZM-Group Examples -/

section DihedralExamples

/-- Any ZM-group $G \cong \mathrm{ZM}(m, n, r)$ with $|N_G| = |L(G)| - 4$ satisfies
$\tau(m) + \tau(n) \le 6$. -/
theorem zmGroup_divisors_card_add_le_six_of_natCard_normalizerSet_eq_sub_four
    {G : Type*} [Group G] [Finite G] {m n r : ℕ} (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m])
    (hm_lt : 1 < m) (hn_lt : 1 < n) (hcop_mn : Nat.Coprime m n)
    (e : G ≃* ZMGroup m n r hn hr)
    (h : Nat.card (normalizerSet G) = Nat.card (Subgroup G) - 4) :
    m.divisors.card + n.divisors.card ≤ 6 := by
  have h4 := (natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 4).mp h
  have hle := zmGroup_divisors_card_sub_two_le_nonNormalizerSet m n r hn hr hm_lt hn_lt hcop_mn
  rw [← natCard_nonNormalizerSet_eq_of_mulEquiv e, h4] at hle
  omega

private lemma sub_one_sq_modEq {m : ℕ} (hm : 3 ≤ m) : (m - 1) ^ 2 ≡ 1 [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one,
    ZMod.natCast_self, zero_sub, neg_one_sq]

private def dihedralGroupMulEquivZMGroup {m : ℕ} (hm : 3 ≤ m) :
    DihedralGroup m ≃* ZMGroup m 2 (m - 1) (by decide) (sub_one_sq_modEq hm) := by
  have : NeZero m := ⟨by omega⟩
  have hr_neg : ((m - 1 : ℕ) : ZMod m) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hact1 : ∀ x : ZMod m,
      SplitMetacyclicGroup.action m 2 (zmUnit m 2 (m - 1) (by decide) (sub_one_sq_modEq hm))
        (zmUnit_pow m 2 (m - 1) (by decide) (sub_one_sq_modEq hm))
        (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd x) =
        Multiplicative.ofAdd (-x) := by
    intro x
    rw [SplitMetacyclicGroup.action_ofAdd_one, val_zmUnit, hr_neg, neg_one_mul]
  exact
    { toFun := fun g ↦ match g with
        | DihedralGroup.r i => ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 0⟩
        | DihedralGroup.sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩
      invFun := fun g ↦
        if Multiplicative.toAdd g.right = 0 then
          DihedralGroup.r (Multiplicative.toAdd g.left)
        else
          DihedralGroup.sr (-Multiplicative.toAdd g.left)
      left_inv := by rintro (i | i) <;> simp
      right_inv := by
        rintro ⟨x, y⟩
        obtain ⟨i, rfl⟩ : ∃ i : ZMod m, x = Multiplicative.ofAdd i := ⟨Multiplicative.toAdd x, rfl⟩
        have h2 : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
        rcases h2 (Multiplicative.toAdd y) with h0 | h1
        · have hy0 : y = Multiplicative.ofAdd (0 : ZMod 2) := Multiplicative.toAdd.injective h0
          subst hy0; simp
        · have hy1 : y = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
          subst hy1; simp
      map_mul' := by
        rintro (i | i) (j | j) <;> apply SemidirectProduct.ext
        · simp
        · simp
        · simp only [DihedralGroup.r_mul_sr, SemidirectProduct.mul_left, ofAdd_zero, map_one,
            MulAut.one_apply, ← ofAdd_add]
          congr 1; ring
        · simp only [DihedralGroup.r_mul_sr, SemidirectProduct.mul_right, ofAdd_zero, one_mul]
        · simp only [DihedralGroup.sr_mul_r, SemidirectProduct.mul_left, hact1, ← ofAdd_add]
          congr 1; ring
        · simp
        · simp only [DihedralGroup.sr_mul_sr, SemidirectProduct.mul_left, hact1, ← ofAdd_add]
          congr 1; ring
        · change Multiplicative.ofAdd (0 : ZMod 2) =
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)
          rw [← ofAdd_add]
          decide }

/-- For every odd $m \ge 3$, `DihedralGroup m` ($D_{2m}$) is a ZM-group. -/
theorem isZMGroup_dihedralGroup_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    IsZMGroup (DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  rw [isZMGroup_iff]
  refine ⟨inferInstance, DihedralGroup.not_commutative (by omega) (by omega), ⟨fun p hp P ↦ ?_⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hdvd : 2 ^ k ∣ 2 * m := by
      rw [← hk, ← DihedralGroup.nat_card (n := m)]
      exact Subgroup.card_subgroup_dvd_card (P : Subgroup (DihedralGroup m))
    have hk_le : k ≤ 1 := by
      by_contra hgt
      have h4_dvd : 2 ^ 2 ∣ 2 * m := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)).trans hdvd
      obtain ⟨c, hc⟩ := h4_dvd
      obtain ⟨t, rfl⟩ := hodd
      omega
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hcardP1 : Nat.card (P : Subgroup (DihedralGroup m)) = 1 := by rw [hk, hk0, pow_zero]
      have hidx : (P : Subgroup (DihedralGroup m)).index = 2 * m := by
        have hmul := (P : Subgroup (DihedralGroup m)).card_mul_index
        rw [hcardP1, one_mul, DihedralGroup.nat_card] at hmul
        exact hmul
      exact P.not_dvd_index (by rw [hidx]; exact dvd_mul_right 2 m)
    have hP_card : Nat.card (P : Subgroup (DihedralGroup m)) = 2 := by
      rw [hk, show k = 1 by omega, pow_one]
    exact isCyclic_of_prime_card hP_card
  · have hP_le :
        (P : Subgroup (DihedralGroup m)) ≤ Subgroup.zpowers (DihedralGroup.r (1 : ZMod m)) := by
      rintro (i | i) hx
      · rw [Subgroup.mem_zpowers_iff]
        exact ⟨(i.val : ℤ), by rw [zpow_natCast, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]⟩
      · exfalso
        obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
        have hord : orderOf (DihedralGroup.sr i) ∣ p ^ k := by
          have h0 : orderOf (⟨DihedralGroup.sr i, hx⟩ : (P : Subgroup (DihedralGroup m))) ∣
              Nat.card (P : Subgroup (DihedralGroup m)) :=
            orderOf_dvd_natCard (⟨DihedralGroup.sr i, hx⟩ : (P : Subgroup (DihedralGroup m)))
          rwa [Subgroup.orderOf_mk, hk] at h0
        rw [DihedralGroup.orderOf_sr] at hord
        have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hord
        exact hp2 (((Nat.dvd_prime hp).mp h2p).resolve_left (by decide)).symm
    exact isCyclic_of_injective (Subgroup.inclusion hP_le) (Subgroup.inclusion_injective hP_le)

/-- For every odd $m \ge 3$, $|L(D_{2m}) \setminus N_{D_{2m}}| = \tau(m)$. -/
theorem natCard_nonNormalizerSet_dihedralGroup_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    Nat.card (nonNormalizerSet (DihedralGroup m)) = m.divisors.card := by
  have hcop : Nat.Coprime m (m - 1 - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm : p ∣ m := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpm2 : p ∣ m - 2 := by
      simpa [Nat.sub_sub] using hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hp2 : p ∣ 2 := by
      have hsub := Nat.dvd_sub hpm hpm2
      simpa [show m - (m - 2) = 2 by omega] using hsub
    have hp_eq : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
    subst hp_eq
    obtain ⟨t, rfl⟩ := hodd
    obtain ⟨c, hc⟩ := hpm
    omega
  rw [natCard_nonNormalizerSet_eq_of_mulEquiv (dihedralGroupMulEquivZMGroup hm)]
  exact natCard_nonNormalizerSet_zmGroup_of_prime_right (by omega) Nat.prime_two
    (sub_one_sq_modEq hm) hcop

/-- Concrete witness: the dihedral group $D_{30}$ (`DihedralGroup 15`) is a ZM-group satisfying
$|N_{D_{30}}| = |L(D_{30})| - 4$. -/
theorem isZMGroup_and_natCard_normalizerSet_dihedralGroup_fifteen :
    IsZMGroup (DihedralGroup 15) ∧
      Nat.card (normalizerSet (DihedralGroup 15)) =
        Nat.card (Subgroup (DihedralGroup 15)) - 4 := by
  refine ⟨isZMGroup_dihedralGroup_of_odd (by decide) ⟨7, by decide⟩, ?_⟩
  rw [natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 4,
    natCard_nonNormalizerSet_dihedralGroup_of_odd (by decide) ⟨7, by decide⟩]
  decide

/-- Concrete witness: the dihedral group $D_{54}$ (`DihedralGroup 27`) is a ZM-group satisfying
$|N_{D_{54}}| = |L(D_{54})| - 4$. -/
theorem isZMGroup_and_natCard_normalizerSet_dihedralGroup_twentySeven :
    IsZMGroup (DihedralGroup 27) ∧
      Nat.card (normalizerSet (DihedralGroup 27)) =
        Nat.card (Subgroup (DihedralGroup 27)) - 4 := by
  refine ⟨isZMGroup_dihedralGroup_of_odd (by decide) ⟨13, by decide⟩, ?_⟩
  rw [natCard_normalizerSet_eq_sub_iff_nonNormalizerSet 4,
    natCard_nonNormalizerSet_dihedralGroup_of_odd (by decide) ⟨13, by decide⟩]
  decide

end DihedralExamples

end Papers.arxiv_2503_22966

end
