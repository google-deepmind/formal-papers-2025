module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Rong Ma, "On a kind of
   generalized multi-harmonic sums", arXiv:2511.23308v2, https://arxiv.org/abs/2511.23308.
   Copyright (c) 2025 Jiaqi Wang, Rong Ma, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.NumberTheory.Supercongruence.Wolstenholme

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Multi-Harmonic Sums, Sieve Expressions, and Coprime Power-Harmonic Congruences

Core definitions, rational $p$-integrality properties, right-hand side congruence expressions, and
prime-power congruences for coprime power-harmonic sums from Jiaqi Wang and Rong Ma, *On a kind of
generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean axioms:

1. **Restricted multi-harmonic and auxiliary coprime sums**: `coprimeIoo`, `restrictedZTriples`,
   `restrictedZSum`, `zTriples`, `zSum`, `sSum`, `tSum`, `coprimePowerHarmonic`, and
   `coprimeFloorHarmonic`, with small evaluations, floor-to-natural-division correspondence
   `intFloor_mul_div_eq_natDiv`, and modular integrality (`Rat.IsModIntegral`).
2. **Bernoulli $p$-integrality and sieve right-hand sides**: `isModIntegral_bernoulli_of_lt` and
   `isModIntegral_bernoulli_sub_three`, together with `sieveRhs`, `sieveSquarefreeRhs`,
   `sieveSubsetRhs`, `paperSubsetRhs`, `paperOrderedRhs`, and `paperFullOrderedRhs`, proving their
   agreement for $n \le 2$ and the explicit two-prime rational identity.
3. **Prime-power congruences for coprime power-harmonic sums**: all four parity and divisibility
   branches of $\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s}$ modulo prime powers.

## Main declarations

* `Papers.arxiv_2511_23308.coprimeIoo`, `Papers.arxiv_2511_23308.restrictedZSum`,
  `Papers.arxiv_2511_23308.zSum`, `Papers.arxiv_2511_23308.sSum`,
  `Papers.arxiv_2511_23308.tSum`, `Papers.arxiv_2511_23308.coprimePowerHarmonic`,
  `Papers.arxiv_2511_23308.coprimeFloorHarmonic`,
  `Papers.arxiv_2511_23308.intFloor_mul_div_eq_natDiv`
* `Papers.arxiv_2511_23308.isModIntegral_bernoulli_of_lt`,
  `Papers.arxiv_2511_23308.isModIntegral_bernoulli_sub_three`,
  `Papers.arxiv_2511_23308.sieveRhs`, `Papers.arxiv_2511_23308.sieveSquarefreeRhs`,
  `Papers.arxiv_2511_23308.sieveSubsetRhs`, `Papers.arxiv_2511_23308.paperSubsetRhs`,
  `Papers.arxiv_2511_23308.paperOrderedRhs`, `Papers.arxiv_2511_23308.paperFullOrderedRhs`,
  `Papers.arxiv_2511_23308.isModIntegral_sieveRhs`
* `Papers.arxiv_2511_23308.coprimePowerHarmonic_odd_dvd_modEq`,
  `Papers.arxiv_2511_23308.coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq`,
  `Papers.arxiv_2511_23308.coprimePowerHarmonic_even_dvd_modEq`,
  `Papers.arxiv_2511_23308.coprimePowerHarmonic_even_not_dvd_modEq`,
  `Papers.arxiv_2511_23308.coprimePowerHarmonic_modEq`

## Source correspondence

* `main__3_.tex` Section 1, Eq. (1.6) (lines 245–248): `zTriples`, `zSum`, `restrictedZTriples`,
  `restrictedZSum`.
* `main__3_.tex` Section 1, Theorems 1–2 (`\label{thm1}`, Eqs. (1.7)–(1.8), lines 252–272) and
  Corollaries 1–2 (Eqs. (1.9)–(1.10), lines 274–290): `localSieveFactor`, `localPsi`, `sieveRhs`,
  `sieveSquarefreeRhs`, `sieveSubsetRhs`, `paperSubsetRhs`, `paperOrderedRhs`,
  `paperFullOrderedRhs`, `paperSubsetRhs_eq_sieveRhs_of_le_two`,
  `paperOrderedRhs_eq_sieveRhs_of_le_two`, `paperFullOrderedRhs_eq_sieveRhs_of_le_two`,
  `sieveRhs_one`, `corollary_two_rhs_identity`, `sieveRhs_two_eq`.
* `main__3_.tex` Section 1, unnumbered displays for $S(m, n; p)$ and $T(m, n; p)$ (lines 294–301):
  `sSum`, `tSum`.
* `main__3_.tex` Section 2, Lemma 2.1 (lines 308–381): `coprimePowerHarmonic`,
  `coprimePowerHarmonic_odd_dvd_modEq`, `coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq`,
  `coprimePowerHarmonic_even_dvd_modEq`, `coprimePowerHarmonic_even_not_dvd_modEq`,
  `coprimePowerHarmonic_modEq`.
* `main__3_.tex` Section 2, Lemma 2.4 sum (lines 451–463): `coprimeFloorHarmonic`,
  `intFloor_mul_div_eq_natDiv`.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

/-! ### Section A: Core Coprime Sums and Modular Integrality -/

/-- The finite set of positive integers $k < m$ that are coprime to $n$. -/
def coprimeIoo (m n : ℕ) : Finset ℕ := (Finset.Ioo 0 m).filter (·.Coprime n)

/-- Definitional unfolding of `coprimeIoo`. -/
theorem coprimeIoo_def (m n : ℕ) : coprimeIoo m n = (Finset.Ioo 0 m).filter (·.Coprime n) := rfl

/-- Membership characterization for `coprimeIoo`. -/
@[simp, grind =] theorem mem_coprimeIoo {m n k : ℕ} :
    k ∈ coprimeIoo m n ↔ 0 < k ∧ k < m ∧ k.Coprime n := by simp [coprimeIoo, and_assoc]

/-- `coprimeIoo 0 n` is empty. -/
@[simp] theorem coprimeIoo_zero (n : ℕ) : coprimeIoo 0 n = ∅ := by simp [coprimeIoo]

/-- `coprimeIoo 1 n` is empty. -/
@[simp] theorem coprimeIoo_one (n : ℕ) : coprimeIoo 1 n = ∅ := by
  ext k; simp [mem_coprimeIoo]; omega

private lemma isModIntegral_natCast_pow_inv {M k : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) (s : ℕ) :
    Rat.IsModIntegral M (((k : ℚ) ^ s)⁻¹) := by
  have hInv : Rat.IsModIntegral M ((k : ℚ)⁻¹) := by
    simpa using (Rat.isModIntegral_one M).div_natCast hk0 hkC
  simpa [inv_pow] using hInv.pow s

/-- Positive integer triples $(i, j, k)$ summing to $K$ whose entries are each coprime to $M$. -/
def restrictedZTriples (K M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun t ↦
    t.1 + t.2.1 + t.2.2 = K ∧ t.1.Coprime M ∧ t.2.1.Coprime M ∧ t.2.2.Coprime M

/-- Definitional unfolding of `restrictedZTriples`. -/
theorem restrictedZTriples_def (K M : ℕ) :
    restrictedZTriples K M = (Finset.Icc 1 K ×ˢ Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun t ↦
      t.1 + t.2.1 + t.2.2 = K ∧ t.1.Coprime M ∧ t.2.1.Coprime M ∧ t.2.2.Coprime M := rfl

/-- Membership characterization for `restrictedZTriples`. -/
@[simp, grind =] theorem mem_restrictedZTriples {K M : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ restrictedZTriples K M ↔ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = K ∧
      t.1.Coprime M ∧ t.2.1.Coprime M ∧ t.2.2.Coprime M := by
  simp only [restrictedZTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩⟩, hs, c1, c2, c3⟩ ↦ ⟨h1, h2, h3, hs, c1, c2, c3⟩,
    fun ⟨h1, h2, h3, hs, c1, c2, c3⟩ ↦
      ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩, hs, c1, c2, c3⟩⟩

/-- The generalized multi-harmonic sum $\sum_{i+j+k=K, (ijk, M)=1} (ijk)^{-1}$. -/
def restrictedZSum (K M : ℕ) : ℚ :=
  ∑ t ∈ restrictedZTriples K M, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹

/-- Definitional unfolding of `restrictedZSum`. -/
theorem restrictedZSum_def (K M : ℕ) :
    restrictedZSum K M = ∑ t ∈ restrictedZTriples K M, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ :=
  rfl

/-- Positive integer triples $(i, j, k)$ summing to $n$ whose entries are coprime to $n$. -/
def zTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) := restrictedZTriples n n

/-- Definitional unfolding of `zTriples`. -/
theorem zTriples_def (n : ℕ) : zTriples n = restrictedZTriples n n := rfl

/-- Membership characterization for `zTriples`. -/
@[simp, grind =] theorem mem_zTriples {n : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ zTriples n ↔ 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      t.1.Coprime n ∧ t.2.1.Coprime n ∧ t.2.2.Coprime n := mem_restrictedZTriples

/-- The multi-harmonic sum $Z(n) = \sum_{i+j+k=n, \, i,j,k \in P_n} \frac{1}{ijk}$. -/
def zSum (n : ℕ) : ℚ := ∑ t ∈ zTriples n, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹

/-- Definitional unfolding of `zSum`. -/
theorem zSum_def (n : ℕ) :
    zSum n = ∑ t ∈ zTriples n, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ := rfl

/-- `zSum n` coincides definitionally with `restrictedZSum n n`. -/
theorem zSum_eq_restrictedZSum (n : ℕ) : zSum n = restrictedZSum n n := rfl

/-- Rewriting `restrictedZSum K M` as an iterated two-variable sum over `coprimeIoo`. -/
theorem restrictedZSum_eq_sum_coprimeIoo (K M : ℕ) :
    restrictedZSum K M = ∑ i ∈ coprimeIoo K M,
      ∑ j ∈ (coprimeIoo (K - i) M).filter (fun j ↦ (K - i - j).Coprime M),
        ((i : ℚ) * (j : ℚ) * ((K - i - j : ℕ) : ℚ))⁻¹ := by
  rw [restrictedZSum_def]; symm
  simp_rw [← Finset.sum_sigma (coprimeIoo K M)
    (fun i ↦ (coprimeIoo (K - i) M).filter (fun j ↦ (K - i - j).Coprime M))
    (fun p ↦ ((p.1 : ℚ) * (p.2 : ℚ) * ((K - p.1 - p.2 : ℕ) : ℚ))⁻¹)]
  refine Finset.sum_bij' (fun p _ ↦ (p.1, p.2, K - p.1 - p.2)) (fun t _ ↦ ⟨t.1, t.2.1⟩)
    (fun p hp ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_sigma, Finset.mem_filter, mem_coprimeIoo, mem_coprimeIoo] at hp
    obtain ⟨⟨hi0, hiK, hiC⟩, ⟨hj0, hjK, hjC⟩, hkC⟩ := hp
    have hSum : p.1 + p.2 + (K - p.1 - p.2) = K := by omega
    have hk0 : 0 < K - p.1 - p.2 := by omega
    exact mem_restrictedZTriples.mpr ⟨hi0, hj0, hk0, hSum, hiC, hjC, hkC⟩
  · obtain ⟨h1, h2, h3, hsum, hc1, hc2, hc3⟩ := mem_restrictedZTriples.mp ht
    rw [Finset.mem_sigma, Finset.mem_filter, mem_coprimeIoo, mem_coprimeIoo]
    have hK1 : t.1 < K := by omega
    have hK2 : t.2.1 < K - t.1 := by omega
    have hK3 : K - t.1 - t.2.1 = t.2.2 := by omega
    exact ⟨⟨h1, hK1, hc1⟩, ⟨h2, hK2, hc2⟩, hK3 ▸ hc3⟩
  · obtain ⟨_, _, _, hsum, _, _, _⟩ := mem_restrictedZTriples.mp ht
    rcases t with ⟨a, b, c⟩
    dsimp only at hsum ⊢
    have hc : K - a - b = c := by omega
    simp [hc]

private lemma restrictedZTriples_eq_empty_of_le_two {K M : ℕ} (hK : K ≤ 2) :
    restrictedZTriples K M = ∅ := by
  ext t; simp only [mem_restrictedZTriples, Finset.notMem_empty, iff_false]; omega

/-- `zSum 0 = 0`. -/
@[simp] theorem zSum_zero : zSum 0 = 0 := by
  simp [zSum, zTriples, restrictedZTriples_eq_empty_of_le_two (by decide : 0 ≤ 2)]

/-- `zSum 1 = 0`. -/
@[simp] theorem zSum_one : zSum 1 = 0 := by
  simp [zSum, zTriples, restrictedZTriples_eq_empty_of_le_two (by decide : 1 ≤ 2)]

/-- `zSum 2 = 0`. -/
@[simp] theorem zSum_two : zSum 2 = 0 := by
  simp [zSum, zTriples, restrictedZTriples_eq_empty_of_le_two (by decide : 2 ≤ 2)]

/-- For a prime $p$, `zSum p` reduces to the unconstrained sum over $0 < i < p$, $0 < j < p - i$. -/
theorem zSum_prime_eq_sum_Ioo {p : ℕ} (hp : p.Prime) :
    zSum p = ∑ i ∈ Finset.Ioo 0 p, ∑ j ∈ Finset.Ioo 0 (p - i),
      ((i : ℚ) * (j : ℚ) * ((p - i - j : ℕ) : ℚ))⁻¹ := by
  rw [zSum_eq_restrictedZSum, restrictedZSum_eq_sum_coprimeIoo]
  have hCop : ∀ {x : ℕ}, 0 < x → x < p → x.Coprime p := fun {x} hx0 hxp ↦
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hx0 hd; omega).symm
  have hOuter : coprimeIoo p p = Finset.Ioo 0 p := by
    ext i; simp only [mem_coprimeIoo, Finset.mem_Ioo]
    exact ⟨fun ⟨h0, hp', _⟩ ↦ ⟨h0, hp'⟩, fun ⟨h0, hp'⟩ ↦ ⟨h0, hp', hCop h0 hp'⟩⟩
  rw [hOuter]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ioo] at hi
  have hInner :
      (coprimeIoo (p - i) p).filter (fun j ↦ (p - i - j).Coprime p) = Finset.Ioo 0 (p - i) := by
    ext j; simp only [Finset.mem_filter, mem_coprimeIoo, Finset.mem_Ioo]
    exact ⟨fun ⟨⟨hj0, hjp, _⟩, _⟩ ↦ ⟨hj0, hjp⟩,
      fun ⟨hj0, hjp⟩ ↦ ⟨⟨hj0, hjp, hCop hj0 (by omega)⟩, hCop (by omega) (by omega)⟩⟩
  rw [hInner]

/-- Exact evaluation $Z(3) = 1$. -/
theorem zSum_three : zSum 3 = 1 := by
  rw [zSum_prime_eq_sum_Ioo Nat.prime_three]
  have h3 : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  have h2 : Finset.Ioo 0 2 = ({1} : Finset ℕ) := by decide
  have h1 : Finset.Ioo 0 1 = (∅ : Finset ℕ) := by decide
  rw [h3, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [h2, h1]

/-- Exact evaluation $Z(5) = 7 / 4$. -/
theorem zSum_five : zSum 5 = 7 / 4 := by
  rw [zSum_prime_eq_sum_Ioo (by decide : Nat.Prime 5)]
  have h5 : Finset.Ioo 0 5 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have h4 : Finset.Ioo 0 4 = ({1, 2, 3} : Finset ℕ) := by decide
  have h3 : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  have h2 : Finset.Ioo 0 2 = ({1} : Finset ℕ) := by decide
  have h1 : Finset.Ioo 0 1 = (∅ : Finset ℕ) := by decide
  simp only [h5, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  norm_num [h4, h3, h2, h1, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ))]

/-- Whenever $d \mid M$, the restricted multi-harmonic sum `restrictedZSum K M` is $d$-integral. -/
theorem isModIntegral_restrictedZSum {d K M : ℕ} (hd : d ∣ M) :
    Rat.IsModIntegral d (restrictedZSum K M) := by
  refine Rat.isModIntegral_sum (restrictedZTriples K M) _ fun t ht ↦ ?_
  obtain ⟨h1, h2, h3, _, hc1, hc2, hc3⟩ := mem_restrictedZTriples.mp ht
  have hNe : t.1 * t.2.1 * t.2.2 ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hCop : (t.1 * t.2.1 * t.2.2).Coprime d :=
    ((hc1.coprime_dvd_right hd).mul_left (hc2.coprime_dvd_right hd)).mul_left
      (hc3.coprime_dvd_right hd)
  simpa [Nat.cast_mul] using isModIntegral_natCast_pow_inv hNe hCop 1

/-- Whenever $d \mid n$, the multi-harmonic sum `zSum n` is $d$-integral. -/
theorem isModIntegral_zSum {d n : ℕ} (hd : d ∣ n) : Rat.IsModIntegral d (zSum n) :=
  isModIntegral_restrictedZSum hd

/-- The auxiliary double harmonic sum $S(m, n; p)$. -/
def sSum (m n p : ℕ) : ℚ :=
  ∑ a ∈ coprimeIoo n p, ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹

/-- Definitional unfolding of `sSum`. -/
theorem sSum_def (m n p : ℕ) :
    sSum m n p = ∑ a ∈ coprimeIoo n p, ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹ :=
  rfl

/-- `sSum m 0 p = 0`. -/
@[simp] theorem sSum_zero_right (m p : ℕ) : sSum m 0 p = 0 := by simp [sSum]

/-- `sSum m 1 p = 0`. -/
@[simp] theorem sSum_one_right (m p : ℕ) : sSum m 1 p = 0 := by simp [sSum]

/-- `sSum 0 n p = 0`. -/
@[simp] theorem sSum_zero_left (n p : ℕ) : sSum 0 n p = 0 := by simp [sSum]

/-- `sSum m n p` is $p$-integral for all $m, n, p \in \mathbb{N}$. -/
theorem isModIntegral_sSum (m n p : ℕ) : Rat.IsModIntegral p (sSum m n p) :=
  Rat.isModIntegral_sum _ _ fun a ha ↦
    (isModIntegral_natCast_pow_inv (by have := (mem_coprimeIoo.mp ha).1; omega)
      (mem_coprimeIoo.mp ha).2.2 2).mul (Rat.isModIntegral_sum _ _ fun i hi ↦ by
        simpa using isModIntegral_natCast_pow_inv (by have := (mem_coprimeIoo.mp hi).1; omega)
          (mem_coprimeIoo.mp hi).2.2 1)

/-- The auxiliary congruence-restricted double harmonic sum $T(m, n; p)$. -/
def tSum (m n p : ℕ) : ℚ :=
  ∑ a ∈ coprimeIoo n p,
    ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]), (i : ℚ)⁻¹

/-- Definitional unfolding of `tSum`. -/
theorem tSum_def (m n p : ℕ) :
    tSum m n p = ∑ a ∈ coprimeIoo n p, ((a : ℚ) ^ 2)⁻¹ *
      ∑ i ∈ (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]), (i : ℚ)⁻¹ := rfl

/-- `tSum m 0 p = 0`. -/
@[simp] theorem tSum_zero_right (m p : ℕ) : tSum m 0 p = 0 := by simp [tSum]

/-- `tSum m 1 p = 0`. -/
@[simp] theorem tSum_one_right (m p : ℕ) : tSum m 1 p = 0 := by simp [tSum]

/-- `tSum 0 n p = 0`. -/
@[simp] theorem tSum_zero_left (n p : ℕ) : tSum 0 n p = 0 := by simp [tSum]

/-- Whenever $\gcd(m, p) = 1$, `tSum m n p` is $p$-integral. -/
theorem isModIntegral_tSum {m n p : ℕ} (hm : m.Coprime p) :
    Rat.IsModIntegral p (tSum m n p) := by
  refine Rat.isModIntegral_sum (coprimeIoo n p) _ fun a ha ↦ ?_
  rw [mem_coprimeIoo] at ha
  refine (isModIntegral_natCast_pow_inv (by omega) ha.2.2 2).mul (Rat.isModIntegral_sum _ _ ?_)
  intro i hi; rw [Finset.mem_filter, Finset.mem_Ioo] at hi
  have hiC : i.Coprime p := by rw [Nat.Coprime, hi.2.gcd_eq]; exact ha.2.2.mul_left hm
  simpa using isModIntegral_natCast_pow_inv (by omega) hiC 1

/-- The coprime power-harmonic sum $\sum_{k=1, (k,p)=1}^{m p^l - 1} \frac{1}{k^s}$. -/
def coprimePowerHarmonic (m p l s : ℕ) : ℚ := ∑ k ∈ coprimeIoo (m * p ^ l) p, ((k : ℚ) ^ s)⁻¹

/-- Definitional unfolding of `coprimePowerHarmonic`. -/
theorem coprimePowerHarmonic_def (m p l s : ℕ) :
    coprimePowerHarmonic m p l s = ∑ k ∈ coprimeIoo (m * p ^ l) p, ((k : ℚ) ^ s)⁻¹ := rfl

/-- `coprimePowerHarmonic 0 p l s = 0`. -/
@[simp] theorem coprimePowerHarmonic_zero_left (p l s : ℕ) :
    coprimePowerHarmonic 0 p l s = 0 := by simp [coprimePowerHarmonic]

/-- `coprimePowerHarmonic m p l s` is $p$-integral for all $m, p, l, s \in \mathbb{N}$. -/
theorem isModIntegral_coprimePowerHarmonic (m p l s : ℕ) :
    Rat.IsModIntegral p (coprimePowerHarmonic m p l s) :=
  Rat.isModIntegral_sum _ _ fun k hk ↦
    isModIntegral_natCast_pow_inv (by have := (mem_coprimeIoo.mp hk).1; omega)
      (mem_coprimeIoo.mp hk).2.2 s

/-- The coprime floor-weighted power-harmonic sum
$\sum_{a=1, (a,p)=1}^{np - 1} \frac{1}{a^k} \lfloor \frac{am}{p} \rfloor$. -/
def coprimeFloorHarmonic (n m p k : ℕ) : ℚ :=
  ∑ a ∈ coprimeIoo (n * p) p, ((a : ℚ) ^ k)⁻¹ * ((a * m / p : ℕ) : ℚ)

/-- Definitional unfolding of `coprimeFloorHarmonic`. -/
theorem coprimeFloorHarmonic_def (n m p k : ℕ) :
    coprimeFloorHarmonic n m p k =
      ∑ a ∈ coprimeIoo (n * p) p, ((a : ℚ) ^ k)⁻¹ * ((a * m / p : ℕ) : ℚ) := rfl

/-- `coprimeFloorHarmonic 0 m p k = 0`. -/
@[simp] theorem coprimeFloorHarmonic_zero_left (m p k : ℕ) :
    coprimeFloorHarmonic 0 m p k = 0 := by simp [coprimeFloorHarmonic]

/-- For $p > 0$, the rational floor $\lfloor (am)/p \rfloor$ coincides with `a * m / p`. -/
theorem intFloor_mul_div_eq_natDiv {p : ℕ} (hp : 0 < p) (a m : ℕ) :
    ⌊((a : ℚ) * (m : ℚ)) / (p : ℚ)⌋ = ((a * m / p : ℕ) : ℤ) := by
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hDiv : (a * m / p) * p + a * m % p = a * m := by
    rw [mul_comm]; exact Nat.div_add_mod (a * m) p
  have hMod : a * m % p < p := Nat.mod_lt (a * m) hp
  rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hpQ, div_lt_iff₀ hpQ]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (a * m / p) * p ≤ a * m by omega)
  · exact_mod_cast (show a * m < (a * m / p + 1) * p by rw [add_mul, one_mul]; omega)

/-- Equivalence between `coprimeFloorHarmonic` and the rational floor sum for $p > 0$. -/
theorem coprimeFloorHarmonic_eq_sum_floor {p : ℕ} (hp : 0 < p) (n m k : ℕ) :
    coprimeFloorHarmonic n m p k =
      ∑ a ∈ coprimeIoo (n * p) p, ((a : ℚ) ^ k)⁻¹ * (⌊((a : ℚ) * (m : ℚ)) / (p : ℚ)⌋ : ℚ) :=
  Finset.sum_congr rfl fun a _ ↦ by rw [intFloor_mul_div_eq_natDiv hp a m, Int.cast_natCast]

/-- `coprimeFloorHarmonic n m p k` is $p$-integral for all $n, m, p, k \in \mathbb{N}$. -/
theorem isModIntegral_coprimeFloorHarmonic (n m p k : ℕ) :
    Rat.IsModIntegral p (coprimeFloorHarmonic n m p k) :=
  Rat.isModIntegral_sum _ _ fun a ha ↦
    (isModIntegral_natCast_pow_inv (by have := (mem_coprimeIoo.mp ha).1; omega)
      (mem_coprimeIoo.mp ha).2.2 k).mul (Rat.isModIntegral_natCast p (a * m / p))

/-! ### Section B: Bernoulli $p$-Integrality and Sieve Right-Hand Side Expressions -/

/-- Every odd prime is at least $3$. -/
theorem three_le_of_prime_of_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have hp2 := hp.two_le; obtain ⟨k, rfl⟩ := hodd; omega

private lemma isModIntegral_bernoulli'_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ {k : ℕ}, k < p - 1 → Rat.IsModIntegral p (bernoulli' k) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [bernoulli'_def]
    refine (Rat.isModIntegral_one p).sub (Rat.isModIntegral_sum (Finset.range k) _ fun j hj ↦ ?_)
    have hjLt : j < k := Finset.mem_range.mp hj
    have hCop : (k - j + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm
    rw [show (k : ℚ) - (j : ℚ) + 1 = ((k - j + 1 : ℕ) : ℚ) by
      rw [Nat.cast_add, Nat.cast_sub (le_of_lt hjLt), Nat.cast_one]]
    exact ((Rat.isModIntegral_natCast p (k.choose j)).div_natCast (by omega) hCop).mul
      (ih j hjLt (by omega))

/-- For a prime $p$ and $k < p - 1$, the Bernoulli number `bernoulli k` is $p$-integral. -/
theorem isModIntegral_bernoulli_of_lt {p k : ℕ} (hp : p.Prime) (hk : k < p - 1) :
    Rat.IsModIntegral p (bernoulli k) :=
  ((Rat.isModIntegral_one p).neg.pow k).mul (isModIntegral_bernoulli'_of_lt hp hk)

/-- For any odd prime $p$, the Bernoulli number `bernoulli (p - 3)` is $p$-integral. -/
theorem isModIntegral_bernoulli_sub_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Rat.IsModIntegral p (bernoulli (p - 3)) := by
  have hp3 := three_le_of_prime_of_odd hp hodd; exact isModIntegral_bernoulli_of_lt hp (by omega)

/-- The index set `Fin n \ {0}` of auxiliary prime indices for $n \ge 1$. -/
def otherIndices (n : ℕ) (hn : 1 ≤ n) : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩

/-- Definitional unfolding of `otherIndices`. -/
theorem otherIndices_def (n : ℕ) (hn : 1 ≤ n) : otherIndices n hn = Finset.univ.erase ⟨0, hn⟩ :=
  rfl

/-- Membership characterization for `otherIndices`. -/
@[simp, grind =] theorem mem_otherIndices {n : ℕ} {hn : 1 ≤ n} {i : Fin n} :
    i ∈ otherIndices n hn ↔ i ≠ ⟨0, hn⟩ := by simp [otherIndices]

/-- When $n = 1$, `otherIndices 1 hn` is empty. -/
@[simp] theorem otherIndices_one (hn : 1 ≤ 1) : otherIndices 1 hn = ∅ := by
  ext i; simp [otherIndices, Subsingleton.elim i ⟨0, hn⟩]

/-- Local Euler-type sieve factor $(1 - \frac{2}{q})(1 - \frac{1}{q^3})$ at a prime $q$. -/
def localSieveFactor (q : ℕ) : ℚ := (1 - 2 / (q : ℚ)) * (1 - 1 / (q : ℚ) ^ 3)

/-- Definitional unfolding of `localSieveFactor`. -/
theorem localSieveFactor_def (q : ℕ) :
    localSieveFactor q = (1 - 2 / (q : ℚ)) * (1 - 1 / (q : ℚ) ^ 3) := rfl

/-- Local inclusion-exclusion weight $\psi(q) = \frac{2q^2 + 1}{q^3} - \frac{2}{q^4}$. -/
def localPsi (q : ℕ) : ℚ := (2 * (q : ℚ) ^ 2 + 1) / (q : ℚ) ^ 3 - 2 / (q : ℚ) ^ 4

/-- Definitional unfolding of `localPsi`. -/
theorem localPsi_def (q : ℕ) :
    localPsi q = (2 * (q : ℚ) ^ 2 + 1) / (q : ℚ) ^ 3 - 2 / (q : ℚ) ^ 4 := rfl

/-- Algebraic identity $1 - \psi(q) = (1 - \frac{2}{q})(1 - \frac{1}{q^3})$ for $q \ne 0$. -/
theorem one_sub_localPsi {q : ℕ} (hq : q ≠ 0) : 1 - localPsi q = localSieveFactor q := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [localPsi_def, localSieveFactor_def]; field_simp [hqQ]; ring

/-- Multiplicative inclusion-exclusion right-hand side for $Z(p_1^{r_1} \cdots p_n^{r_n})$. -/
def sieveRhs {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) : ℚ :=
  -2 * (p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
    (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) *
    bernoulli (p ⟨0, hn⟩ - 3) * ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), localSieveFactor (p i)

/-- Definitional unfolding of `sieveRhs`. -/
theorem sieveRhs_def {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    sieveRhs hn p r = -2 * (p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), localSieveFactor (p i) := rfl

/-- Squarefree specialization of `sieveRhs` with all exponents $r_i = 1$. -/
def sieveSquarefreeRhs {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) : ℚ := sieveRhs hn p (fun _ ↦ 1)

/-- Definitional unfolding of `sieveSquarefreeRhs`. -/
theorem sieveSquarefreeRhs_def {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) :
    sieveSquarefreeRhs hn p = sieveRhs hn p (fun _ ↦ 1) := rfl

/-- Explicit formula for `sieveSquarefreeRhs`. -/
theorem sieveSquarefreeRhs_eq {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) :
    sieveSquarefreeRhs hn p = -2 * (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ)) *
      bernoulli (p ⟨0, hn⟩ - 3) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), localSieveFactor (p i) := by
  simp [sieveSquarefreeRhs, sieveRhs]

/-- Subset-expanded form of `sieveRhs` over nonempty subsets of `Fin n \ {0}`. -/
def sieveSubsetRhs {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) : ℚ :=
  -2 * (p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
    (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ s.card * ∏ i ∈ s, localPsi (p i))

/-- Definitional unfolding of `sieveSubsetRhs`. -/
theorem sieveSubsetRhs_def {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    sieveSubsetRhs hn p r = -2 * (p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ s.card * ∏ i ∈ s, localPsi (p i)) := rfl

private lemma prod_one_sub_eq_sum_powerset {α : Type*} (t : Finset α) (f : α → ℚ) :
    (∏ i ∈ t, (1 - f i)) = ∑ s ∈ t.powerset, (-1 : ℚ) ^ s.card * ∏ i ∈ s, f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_powerset_insert ha]
    have hInsert : (∑ s ∈ t.powerset, (-1 : ℚ) ^ (insert a s).card * ∏ i ∈ insert a s, f i) =
        -f a * ∑ s ∈ t.powerset, (-1 : ℚ) ^ s.card * ∏ i ∈ s, f i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have haNotMem : a ∉ s := fun has ↦ ha (Finset.mem_powerset.mp hs has)
      rw [Finset.card_insert_of_notMem haNotMem, Finset.prod_insert haNotMem, pow_succ]; ring
    rw [hInsert]; ring

/-- Expansion of the product of `localSieveFactor`s into alternating subset products. -/
theorem one_add_sum_powerset_localPsi_eq_prod {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp : ∀ i, p i ≠ 0) :
    1 + (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
          (-1 : ℚ) ^ s.card * ∏ i ∈ s, localPsi (p i)) =
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), localSieveFactor (p i) := by
  set others := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  rw [Finset.prod_congr rfl fun i _ ↦ (one_sub_localPsi (hp i)).symm, prod_one_sub_eq_sum_powerset]
  have hFilter : others.powerset.filter (·.Nonempty) = others.powerset.erase ∅ := by
    ext s; simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [hFilter, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset others)]; simp

/-- When all $p_i$ are nonzero, `sieveSubsetRhs` equals `sieveRhs`. -/
theorem sieveSubsetRhs_eq_sieveRhs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} (r : Fin n → ℕ)
    (hp : ∀ i, p i ≠ 0) : sieveSubsetRhs hn p r = sieveRhs hn p r := by
  rw [sieveSubsetRhs_def, sieveRhs_def, one_add_sum_powerset_localPsi_eq_prod hn hp]

/-- Literal printed right-hand side under the unordered nonempty-subset reading. -/
def paperSubsetRhs {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) : ℚ :=
  (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) * (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
  (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) *
        ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3))))

/-- Definitional unfolding of `paperSubsetRhs`. -/
theorem paperSubsetRhs_def {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    paperSubsetRhs hn p r = (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) * (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
    (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) *
          ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3)))) := rfl

/-- `paperSubsetRhs` rewritten in terms of `localPsi (∏ i ∈ s, p i)` on each nonempty subset $s$. -/
theorem paperSubsetRhs_eq_sum_localPsi_prod {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    paperSubsetRhs hn p r = -2 * (p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      (∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ s.card * localPsi (∏ i ∈ s, p i)) := by
  rw [paperSubsetRhs_def]; set others := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  set S₁ := ∑ s ∈ others.powerset.filter (·.Nonempty),
    (-1 : ℚ) ^ (s.card - 1) * (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4)
  set S₂ := ∑ s ∈ others.powerset.filter (·.Nonempty),
    (-1 : ℚ) ^ (s.card - 1) *
      ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3))
  have hSub : S₁ - 3 * S₂ = ∑ s ∈ others.powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ s.card * localPsi (∏ i ∈ s, p i) := by
    dsimp only [S₁, S₂]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsPos : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hs).2
    have hSign : (-1 : ℚ) ^ s.card = -((-1 : ℚ) ^ (s.card - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsPos, pow_succ]
      ring
    rw [hSign, localPsi_def, Nat.cast_prod]; ring
  rw [← hSub]; ring

/-- Literal printed right-hand side under the ordered distinct-tuple reading (weighting subsets of
size $1 \le k < n - 1$ by $k!$ and size $n - 1$ by $1$). -/
def paperOrderedRhs {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) : ℚ :=
  (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) * (if s.card < n - 1 then (s.card.factorial : ℚ) else 1) *
        (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
  (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) * (if s.card < n - 1 then (s.card.factorial : ℚ) else 1) *
        ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3))))

/-- Definitional unfolding of `paperOrderedRhs`. -/
theorem paperOrderedRhs_def {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    paperOrderedRhs hn p r = (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) * (if s.card < n - 1 then (s.card.factorial : ℚ) else 1) *
          (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
    (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) * (if s.card < n - 1 then (s.card.factorial : ℚ) else 1) *
          ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3)))) := rfl

/-- For $n \le 3$, `paperOrderedRhs` coincides with `paperSubsetRhs`. -/
theorem paperOrderedRhs_eq_paperSubsetRhs_of_le_three {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≤ 3)
    (p r : Fin n → ℕ) : paperOrderedRhs hn p r = paperSubsetRhs hn p r := by
  rw [paperOrderedRhs_def, paperSubsetRhs_def]
  have hWt : ∀ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (if s.card < n - 1 then (s.card.factorial : ℚ) else 1) = 1 := fun s hs ↦ by
    have hsPos : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hs).2
    split_ifs with hLt; · rw [show s.card = 1 by omega]; simp
    · rfl
  congr 1
  · congr 2; exact Finset.sum_congr rfl fun s hs ↦ by rw [hWt s hs, mul_one]
  · congr 1; exact Finset.sum_congr rfl fun s hs ↦ by rw [hWt s hs, mul_one]

/-- For $n \le 2$ and nonzero $p_i$, `paperSubsetRhs` agrees with `sieveRhs`. -/
theorem paperSubsetRhs_eq_sieveRhs_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2)
    {p : Fin n → ℕ} (r : Fin n → ℕ) (hp : ∀ i, p i ≠ 0) :
    paperSubsetRhs hn p r = sieveRhs hn p r := by
  rw [paperSubsetRhs_eq_sum_localPsi_prod, ← sieveSubsetRhs_eq_sieveRhs hn r hp, sieveSubsetRhs_def]
  set others := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  have hCard : others.card = n - 1 := by simp [others, Finset.card_erase_of_mem]
  congr 2; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hs
  have hsLe : s.card ≤ n - 1 := hCard ▸ Finset.card_le_card hs.1
  have hsPos : 1 ≤ s.card := Finset.Nonempty.card_pos hs.2
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega); simp

/-- For $n \le 2$ and nonzero $p_i$, `paperOrderedRhs` agrees with `sieveRhs`. -/
theorem paperOrderedRhs_eq_sieveRhs_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2)
    {p : Fin n → ℕ} (r : Fin n → ℕ) (hp : ∀ i, p i ≠ 0) :
    paperOrderedRhs hn p r = sieveRhs hn p r := by
  rw [paperOrderedRhs_eq_paperSubsetRhs_of_le_three hn (by omega),
    paperSubsetRhs_eq_sieveRhs_of_le_two hn hn2 r hp]

/-- Literal printed right-hand side under the full ordered distinct-tuple reading (weighting every
nonempty subset of size $1 \le k \le n - 1$ by $k!$). -/
def paperFullOrderedRhs {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) : ℚ :=
  (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) * (s.card.factorial : ℚ) *
        (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
  (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
      ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
    (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
      (-1 : ℚ) ^ (s.card - 1) * (s.card.factorial : ℚ) *
        ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3))))

/-- Definitional unfolding of `paperFullOrderedRhs`. -/
theorem paperFullOrderedRhs_def {n : ℕ} (hn : 1 ≤ n) (p r : Fin n → ℕ) :
    paperFullOrderedRhs hn p r = (-2 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (1 + ∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) * (s.card.factorial : ℚ) *
          (2 / (∏ i ∈ s, (p i : ℚ)) ^ 4))) +
    (6 * ((p ⟨0, hn⟩ : ℚ) ^ (r ⟨0, hn⟩ - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), (p i : ℚ) ^ r i) * bernoulli (p ⟨0, hn⟩ - 3) *
      (∑ s ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powerset.filter (·.Nonempty),
        (-1 : ℚ) ^ (s.card - 1) * (s.card.factorial : ℚ) *
          ((2 * (∏ i ∈ s, (p i : ℚ)) ^ 2 + 1) / (3 * (∏ i ∈ s, (p i : ℚ)) ^ 3)))) := rfl

/-- For $n \le 2$ and nonzero $p_i$, `paperFullOrderedRhs` agrees with `sieveRhs`. -/
theorem paperFullOrderedRhs_eq_sieveRhs_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2)
    {p : Fin n → ℕ} (r : Fin n → ℕ) (hp : ∀ i, p i ≠ 0) :
    paperFullOrderedRhs hn p r = sieveRhs hn p r := by
  rw [← paperSubsetRhs_eq_sieveRhs_of_le_two hn hn2 r hp,
    paperFullOrderedRhs_def, paperSubsetRhs_def]
  set others := Finset.univ.erase (⟨0, hn⟩ : Fin n)
  have hCard : others.card = n - 1 := by simp [others, Finset.card_erase_of_mem]
  have hWt : ∀ s ∈ others.powerset.filter (·.Nonempty), (s.card.factorial : ℚ) = 1 := fun s hs ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    have hsLe : s.card ≤ n - 1 := hCard ▸ Finset.card_le_card hs.1
    have hsPos : 1 ≤ s.card := Finset.Nonempty.card_pos hs.2
    rw [show s.card = 1 by omega]; simp
  congr 1
  · congr 2; exact Finset.sum_congr rfl fun s hs ↦ by rw [hWt s hs, mul_one]
  · congr 1; exact Finset.sum_congr rfl fun s hs ↦ by rw [hWt s hs, mul_one]

/-- Specialization of `sieveRhs` to $n = 1$ prime power $p_1^{r_1}$. -/
theorem sieveRhs_one (p₁ r₁ : ℕ) :
    sieveRhs (by decide : 1 ≤ 1) ![p₁] ![r₁] = -2 * (p₁ : ℚ) ^ (r₁ - 1) * bernoulli (p₁ - 3) := by
  simp [sieveRhs_def]

/-- Explicit rational simplification of the two-prime congruence right-hand side. -/
theorem corollary_two_rhs_identity {p₂ r₂ : ℕ} (hp₂ : p₂ ≠ 0) (hr₂ : 1 ≤ r₂) (p₁_pow B : ℚ) :
    -2 * p₁_pow * (p₂ : ℚ) ^ r₂ * B * (1 + 2 / (p₂ : ℚ) ^ 4) +
        6 * p₁_pow * (p₂ : ℚ) ^ r₂ * ((2 * (p₂ : ℚ) ^ 2 + 1) / (3 * (p₂ : ℚ) ^ 3)) * B =
      2 * (2 - (p₂ : ℚ)) * (1 - 1 / (p₂ : ℚ) ^ 3) * p₁_pow * (p₂ : ℚ) ^ (r₂ - 1) * B := by
  have hp₂Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂
  have hPow : (p₂ : ℚ) ^ r₂ = (p₂ : ℚ) ^ (r₂ - 1) * (p₂ : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr₂, pow_succ]
  rw [hPow]; field_simp [hp₂Q]; ring

/-- Specialization of `sieveRhs` to $n = 2$ prime powers `![p₁, p₂]` and `![r₁, r₂]`. -/
theorem sieveRhs_two_eq {p₂ r₂ : ℕ} (p₁ r₁ : ℕ) (hp₂ : p₂ ≠ 0) (hr₂ : 1 ≤ r₂) :
    sieveRhs (by decide : 1 ≤ 2) ![p₁, p₂] ![r₁, r₂] =
      2 * (2 - (p₂ : ℚ)) * (1 - 1 / (p₂ : ℚ) ^ 3) * (p₁ : ℚ) ^ (r₁ - 1) *
        (p₂ : ℚ) ^ (r₂ - 1) * bernoulli (p₁ - 3) := by
  have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hErase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hp₂Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂
  have hPow : (p₂ : ℚ) ^ r₂ = (p₂ : ℚ) ^ (r₂ - 1) * (p₂ : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr₂, pow_succ]
  rw [sieveRhs_def, h0, hErase, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    localSieveFactor_def, hPow]
  field_simp [hp₂Q]; ring

/-- For distinct odd primes $p_1, \dots, p_n$, `sieveRhs hn p r` is $p_1$-integral. -/
theorem isModIntegral_sieveRhs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} (r : Fin n → ℕ)
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p) :
    Rat.IsModIntegral (p ⟨0, hn⟩) (sieveRhs hn p r) := by
  set i₀ : Fin n := ⟨0, hn⟩; set p₀ := p i₀; rw [sieveRhs_def]
  refine ((((Rat.isModIntegral_natCast p₀ 2).neg.mul
    ((Rat.isModIntegral_natCast p₀ p₀).pow (r i₀ - 1))).mul
      (Rat.isModIntegral_prod _ _ fun i _ ↦ (Rat.isModIntegral_natCast p₀ (p i)).pow (r i))).mul
        (isModIntegral_bernoulli_sub_three (hp_prime i₀) (hp_odd i₀))).mul
    (Rat.isModIntegral_prod _ _ fun i hi ↦ ?_)
  have hCop : (p i).Coprime p₀ :=
    (Nat.coprime_primes (hp_prime i) (hp_prime i₀)).mpr (hp_inj.ne (Finset.ne_of_mem_erase hi))
  have hp0 : p i ≠ 0 := (hp_prime i).ne_zero
  rw [localSieveFactor_def, show (1 : ℚ) / (p i : ℚ) ^ 3 = (1 : ℚ) / (((p i) ^ 3 : ℕ) : ℚ) by
    push_cast; rfl]
  exact ((Rat.isModIntegral_one p₀).sub ((Rat.isModIntegral_natCast p₀ 2).div_natCast hp0 hCop)).mul
    ((Rat.isModIntegral_one p₀).sub
      ((Rat.isModIntegral_one p₀).div_natCast (pow_ne_zero 3 hp0) (hCop.pow_left 3)))

/-- For distinct odd primes $p_1, \dots, p_n$ and any $e \in \mathbb{N}$, `sieveRhs hn p r` is
$p_1^e$-integral. -/
theorem isModIntegral_pow_sieveRhs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} (r : Fin n → ℕ)
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (e : ℕ) : Rat.IsModIntegral ((p ⟨0, hn⟩) ^ e) (sieveRhs hn p r) :=
  (isModIntegral_sieveRhs hn r hp_prime hp_odd hp_inj).pow_right e

/-! ### Section C: Prime-Power Congruences for `coprimePowerHarmonic` -/

private lemma zmodOf_mul {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) : Rat.zmodOf M (x * y) = Rat.zmodOf M x * Rat.zmodOf M y := by
  have hEq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) hEq]
  have huX : IsUnit (x.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime x.den hx]; exact Units.isUnit _
  have huY : IsUnit (y.den : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime y.den hy]; exact Units.isUnit _
  have hInv : ((x.den * y.den : ℕ) : ZMod M)⁻¹ = (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ :=
    ZMod.inv_eq_of_mul_eq_one M _ _ (by
      rw [Nat.cast_mul]
      linear_combination (y.den : ZMod M) * (y.den : ZMod M)⁻¹ * ZMod.mul_inv_of_unit _ huX +
        ZMod.mul_inv_of_unit _ huY)
  rw [hInv, Rat.zmodOf_def, Rat.zmodOf_def, Int.cast_mul]; ring

private lemma zmodOf_coprimePowerHarmonic (m p l s e : ℕ) :
    Rat.zmodOf (p ^ e) (coprimePowerHarmonic m p l s) =
      ∑ k ∈ coprimeIoo (m * p ^ l) p, ((k : ZMod (p ^ e))⁻¹) ^ s := by
  rw [coprimePowerHarmonic_def, Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkC : k.Coprime (p ^ e) := (mem_coprimeIoo.mp hk).2.2.pow_right e
    have huK : IsUnit (k : ZMod (p ^ e)) := by
      rw [← ZMod.coe_unitOfCoprime k hkC]; exact Units.isUnit _
    rw [show ((k : ℚ) ^ s)⁻¹ = (((k ^ s : ℕ) : ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv (pow_ne_zero s (by have := (mem_coprimeIoo.mp hk).1; omega))
        (hkC.pow_left s), Nat.cast_pow]
    exact ZMod.inv_eq_of_mul_eq_one (p ^ e) _ _
      (by rw [← mul_pow, ZMod.mul_inv_of_unit _ huK, one_pow])
  · exact fun k hk ↦ (isModIntegral_natCast_pow_inv (by have := (mem_coprimeIoo.mp hk).1; omega)
      (mem_coprimeIoo.mp hk).2.2 s).pow_right e

private lemma add_pow_of_sq_eq_zero {R : Type*} [CommRing R] (u δ : R) (hδ : δ ^ 2 = 0)
    {s : ℕ} (hs : 0 < s) : (u + δ) ^ s = u ^ s + (s : R) * δ * u ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs1 ih =>
    rw [pow_succ, ih, Nat.add_sub_cancel]
    have hMul : δ * (u ^ (s - 1) * u) = δ * u ^ s := by
      rw [← pow_succ, show s - 1 + 1 = s by omega]
    calc (u ^ s + (s : R) * δ * u ^ (s - 1)) * (u + δ)
        = u ^ (s + 1) + (s : R) * (δ * (u ^ (s - 1) * u)) + δ * u ^ s +
            (s : R) * δ ^ 2 * u ^ (s - 1) := by rw [pow_succ]; ring
      _ = u ^ (s + 1) + ((s + 1 : ℕ) : R) * δ * u ^ s := by
          rw [hMul, hδ, Nat.cast_add, Nat.cast_one]; ring

private lemma inv_pow_add_of_sq_eq_zero {M : ℕ} {u δ : ZMod M} (hu : IsUnit u) (hδ : δ ^ 2 = 0)
    {s : ℕ} (hs : 0 < s) : ((u + δ)⁻¹) ^ s = (u⁻¹) ^ s - (s : ZMod M) * δ * (u⁻¹) ^ (s + 1) := by
  have hInv : (u + δ)⁻¹ = u⁻¹ + (-δ * (u⁻¹) ^ 2) := ZMod.inv_eq_of_mul_eq_one M (u + δ) _
    (by linear_combination (1 - δ * u⁻¹) * ZMod.mul_inv_of_unit u hu - (u⁻¹) ^ 2 * hδ)
  have hDeltaSq : (-δ * (u⁻¹) ^ 2) ^ 2 = 0 := by linear_combination (u⁻¹) ^ 4 * hδ
  rw [hInv, add_pow_of_sq_eq_zero (u⁻¹) (-δ * (u⁻¹) ^ 2) hDeltaSq hs]
  have hPow : (u⁻¹) ^ 2 * (u⁻¹) ^ (s - 1) = (u⁻¹) ^ (s + 1) := by
    rw [← pow_add, show 2 + (s - 1) = s + 1 by omega]
  linear_combination -(s : ZMod M) * δ * hPow

private lemma coprimePowerHarmonic_one_one_modEq_zero {p s : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p - 1 ∣ s)) : Rat.QModEq p (coprimePowerHarmonic 1 p 1 s) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hInt : Rat.IsModIntegral p (coprimePowerHarmonic 1 p 1 s) :=
    isModIntegral_coprimePowerHarmonic 1 p 1 s
  rw [Rat.qModEq_iff_zmodOf_eq hInt (Rat.isModIntegral_zero p),
    show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
    coprimePowerHarmonic_def, one_mul, pow_one, Rat.zmodOf_sum]
  · have hSum : (∑ k ∈ coprimeIoo p p, Rat.zmodOf p (((k : ℚ) ^ s)⁻¹)) =
        ∑ k ∈ coprimeIoo p p, ((k : ZMod p)⁻¹) ^ s := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkC := (mem_coprimeIoo.mp hk).2.2
      have hk0 : k ≠ 0 := by have := (mem_coprimeIoo.mp hk).1; omega
      have huK : IsUnit (k : ZMod p) := by
        rw [← ZMod.coe_unitOfCoprime k hkC]; exact Units.isUnit _
      rw [show ((k : ℚ) ^ s)⁻¹ = (((k ^ s : ℕ) : ℚ))⁻¹ by push_cast; rfl,
        Rat.zmodOf_natCast_inv (pow_ne_zero s hk0) (hkC.pow_left s), Nat.cast_pow]
      exact ZMod.inv_eq_of_mul_eq_one p _ _
        (by rw [← mul_pow, ZMod.mul_inv_of_unit _ huK, one_pow])
    rw [hSum]
    have hBij : (∑ k ∈ coprimeIoo p p, ((k : ZMod p)⁻¹) ^ s) =
        ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s :=
      Finset.sum_bij' (fun k hk ↦ ZMod.unitOfCoprime k (mem_coprimeIoo.mp hk).2.2)
        (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ Finset.mem_univ _)
        (fun u _ ↦ mem_coprimeIoo.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _,
          ZMod.val_coe_unit_coprime u⟩)
        (fun k hk ↦ ZMod.val_natCast_of_lt (mem_coprimeIoo.mp hk).2.1)
        (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val (u : ZMod p)))
        (fun _ _ ↦ by rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime])
    refine hBij.trans ?_
    rw [Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ)
      (fun u : (ZMod p)ˣ ↦ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s)
      (fun u : (ZMod p)ˣ ↦ (u : ZMod p) ^ s) fun _ ↦ rfl]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hOrd : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient p, Nat.totient_prime hp]
    have hgCoeNe : (g : ZMod p) ^ s ≠ 1 := fun h1 ↦ hndvd (hOrd ▸ orderOf_dvd_iff_pow_eq_one.mpr
      (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)))
    set S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ s
    have hMulS : (g : ZMod p) ^ s * S = S := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g)
        (fun u : (ZMod p)ˣ ↦ (g : ZMod p) ^ s * (u : ZMod p) ^ s)
        (fun u : (ZMod p)ˣ ↦ (u : ZMod p) ^ s) fun u ↦ by simp [mul_pow]
    exact (mul_eq_zero.mp (by linear_combination hMulS :
      ((g : ZMod p) ^ s - 1) * S = 0)).resolve_left (sub_ne_zero.mpr hgCoeNe)
  · exact fun k hk ↦ isModIntegral_natCast_pow_inv
      (by have := (mem_coprimeIoo.mp hk).1; omega) (mem_coprimeIoo.mp hk).2.2 s

private lemma coprimeIoo_mul_pow_sum_eq {α : Type*} [AddCommMonoid α] {p l : ℕ} (hp : p.Prime)
    (hl : 0 < l) (b : ℕ) (f : ℕ → α) :
    (∑ k ∈ coprimeIoo (b * p ^ l) p, f k) =
      ∑ r ∈ coprimeIoo (p ^ l) p, ∑ t ∈ Finset.range b, f (r + t * p ^ l) := by
  have hPowPos : 0 < p ^ l := pow_pos hp.pos l
  have hpDvdPow : p ∣ p ^ l := dvd_pow_self p (by omega)
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun k _ ↦ (k % p ^ l, k / p ^ l)) (fun rt _ ↦ rt.1 + rt.2 * p ^ l)
    (fun k hk ↦ ?_) (fun rt hrt ↦ ?_) (fun k _ ↦ by simp [mul_comm _ (p ^ l), Nat.mod_add_div])
    (fun rt hrt ↦ ?_) (fun k _ ↦ by congr 1; simp [mul_comm _ (p ^ l), Nat.mod_add_div])
  · obtain ⟨_, hkLt, hkC⟩ := mem_coprimeIoo.mp hk
    have hNotDvdR : ¬ p ∣ k % p ^ l := fun hd ↦ (hp.coprime_iff_not_dvd.mp hkC.symm) <|
      Nat.mod_add_div k (p ^ l) ▸ dvd_add hd (dvd_mul_of_dvd_left hpDvdPow _)
    have hrPos : 0 < k % p ^ l := Nat.pos_of_ne_zero fun h0 ↦ hNotDvdR (h0 ▸ dvd_zero p)
    rw [Finset.mem_product, mem_coprimeIoo, Finset.mem_range]
    exact ⟨⟨hrPos, Nat.mod_lt k hPowPos, (hp.coprime_iff_not_dvd.mpr hNotDvdR).symm⟩,
      Nat.div_lt_of_lt_mul (by linarith)⟩
  · rw [Finset.mem_product, mem_coprimeIoo, Finset.mem_range] at hrt
    obtain ⟨⟨hr0, hrLt, hrC⟩, htLt⟩ := hrt
    have hNotDvdSum : ¬ p ∣ rt.1 + rt.2 * p ^ l := fun hd ↦ (hp.coprime_iff_not_dvd.mp hrC.symm)
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpDvdPow rt.2)).mpr hd)
    have hle : (rt.2 + 1) * p ^ l ≤ b * p ^ l := Nat.mul_le_mul_right (p ^ l) htLt
    exact mem_coprimeIoo.mpr ⟨by omega, by linarith, (hp.coprime_iff_not_dvd.mpr hNotDvdSum).symm⟩
  · have hrLt := (mem_coprimeIoo.mp (Finset.mem_product.mp hrt).1).2.1
    ext
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
    · rw [Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hrLt, zero_add]

private lemma coprimePowerHarmonic_one_succ_modEq {p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hs : 0 < s) :
    Rat.QModEq (p ^ (l + 1)) (coprimePowerHarmonic 1 p (l + 1) s)
      ((p : ℚ) * coprimePowerHarmonic 1 p l s) := by
  set M := p ^ (l + 1)
  have hIntL := (isModIntegral_coprimePowerHarmonic 1 p (l + 1) s).pow_right (l + 1)
  have hIntBase := (isModIntegral_coprimePowerHarmonic 1 p l s).pow_right (l + 1)
  rw [Rat.qModEq_iff_zmodOf_eq hIntL ((Rat.isModIntegral_natCast M p).mul hIntBase),
    zmodOf_coprimePowerHarmonic, zmodOf_mul (Rat.isModIntegral_natCast M p) hIntBase,
    Rat.zmodOf_natCast, zmodOf_coprimePowerHarmonic,
    show 1 * p ^ (l + 1) = p * p ^ l by rw [one_mul, pow_succ'], one_mul,
    coprimeIoo_mul_pow_sum_eq hp hl p, Finset.mul_sum]
  have hSumZero : (∑ t ∈ Finset.range p, (t : ZMod M)) * ((p ^ l : ℕ) : ZMod M) = 0 := by
    rw [← Nat.cast_sum, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨q, hq⟩ := hodd; have hId := Finset.sum_range_id_mul_two p
    rw [show p - 1 = 2 * q by omega] at hId
    have hSumEq : ∑ t ∈ Finset.range p, t = p * q :=
      Nat.eq_of_mul_eq_mul_right two_pos (by linarith)
    exact ⟨q, by dsimp only [M]; rw [hSumEq, pow_succ']; ring⟩
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have huR : IsUnit (r : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime r ((mem_coprimeIoo.mp hr).2.2.pow_right (l + 1))]
    exact Units.isUnit _
  have hTerm : ∀ t ∈ Finset.range p, (((r + t * p ^ l : ℕ) : ZMod M)⁻¹) ^ s =
      ((r : ZMod M)⁻¹) ^ s -
        (s : ZMod M) * ((t : ZMod M) * ((p ^ l : ℕ) : ZMod M)) * ((r : ZMod M)⁻¹) ^ (s + 1) := by
    intro t _
    have hPow0 : (((p ^ l) ^ 2 : ℕ) : ZMod M) = 0 := by
      rw [← pow_mul, ZMod.natCast_eq_zero_iff]; exact Nat.pow_dvd_pow p (by omega)
    have hSq0 : ((t : ZMod M) * ((p ^ l : ℕ) : ZMod M)) ^ 2 = 0 := by
      calc ((t : ZMod M) * ((p ^ l : ℕ) : ZMod M)) ^ 2
          = (t : ZMod M) ^ 2 * (((p ^ l) ^ 2 : ℕ) : ZMod M) := by push_cast; ring
        _ = 0 := by rw [hPow0, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul]; exact inv_pow_add_of_sq_eq_zero huR hSq0 hs
  rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hVanish : (∑ t ∈ Finset.range p,
      (s : ZMod M) * ((t : ZMod M) * ((p ^ l : ℕ) : ZMod M)) * ((r : ZMod M)⁻¹) ^ (s + 1)) = 0 := by
    calc _ = (s : ZMod M) * ((r : ZMod M)⁻¹) ^ (s + 1) *
          ((∑ t ∈ Finset.range p, (t : ZMod M)) * ((p ^ l : ℕ) : ZMod M)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hSumZero, mul_zero]
  rw [hVanish, sub_zero]

private lemma coprimePowerHarmonic_one_not_dvd_aux {p l s : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hl : 0 < l) (hs : 0 < s) (hndvd : ¬ (p - 1 ∣ s)) :
    Rat.QModEq (p ^ l) (coprimePowerHarmonic 1 p l s) 0 := by
  induction l, hl using Nat.le_induction with
  | base => simpa using coprimePowerHarmonic_one_one_modEq_zero hp hndvd
  | succ l hl1 ih =>
    have hScaled := ih.mul_prime_pow_modulus (k := 1) (m := l) hl1
    rw [Nat.add_comm 1 l, pow_one, mul_zero] at hScaled
    exact (coprimePowerHarmonic_one_succ_modEq hp hodd hl1 hs).trans hScaled

private lemma coprimePowerHarmonic_one_dvd_aux {p l s : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hl : 0 < l) (hs : 0 < s) :
    Rat.QModEq (p ^ (l - 1)) (coprimePowerHarmonic 1 p l s) 0 := by
  induction l, hl using Nat.le_induction with
  | base => simp [Rat.qModEq_iff]
  | succ l hl1 ih =>
    rw [Nat.add_sub_cancel]
    rcases eq_or_lt_of_le hl1 with rfl | hl2
    · exact ((coprimePowerHarmonic_one_succ_modEq hp hodd (le_refl 1) hs).of_dvd
        (Nat.pow_dvd_pow p (by decide : 1 ≤ 2))).trans ((Rat.qModEq_mul_prime_pow_zero
          (isModIntegral_coprimePowerHarmonic 1 p 1 s) (le_refl 1)).congr (by ring) rfl)
    · have hScaled := ih.mul_prime_pow_modulus (k := 1) (m := l - 1) (by omega)
      rw [show 1 + (l - 1) = l by omega, pow_one, mul_zero] at hScaled
      exact ((coprimePowerHarmonic_one_succ_modEq hp hodd hl1 hs).of_dvd
        (Nat.pow_dvd_pow p (by omega))).trans hScaled

private lemma coprimePowerHarmonic_mul_modEq {m p l s : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hm : 0 < m) :
    Rat.QModEq (p ^ l) (coprimePowerHarmonic m p l s) ((m : ℚ) * coprimePowerHarmonic 1 p l s) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm1 ih =>
    set M := p ^ l
    have hSplit : Rat.QModEq M (coprimePowerHarmonic (m + 1) p l s)
        (coprimePowerHarmonic m p l s + coprimePowerHarmonic 1 p l s) := by
      have hIntL := (isModIntegral_coprimePowerHarmonic (m + 1) p l s).pow_right l
      have hIntM := (isModIntegral_coprimePowerHarmonic m p l s).pow_right l
      have hInt1 := (isModIntegral_coprimePowerHarmonic 1 p l s).pow_right l
      rw [Rat.qModEq_iff_zmodOf_eq hIntL (Rat.IsModIntegral.add hIntM hInt1),
        Rat.zmodOf_add hIntM hInt1, zmodOf_coprimePowerHarmonic, zmodOf_coprimePowerHarmonic,
        zmodOf_coprimePowerHarmonic, one_mul, coprimeIoo_mul_pow_sum_eq hp hl (m + 1),
        coprimeIoo_mul_pow_sum_eq hp hl m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_range_succ]; congr 1
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left (p ^ l) m), add_zero]
    exact hSplit.trans ((ih.add (Rat.QModEq.refl M _)).congr rfl (by push_cast; ring))

/-- For an odd prime $p$, $l, m, s > 0$, even $s$, and $p - 1 \mid s$,
$\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s} \equiv 0 \pmod{p^{l-1}}$. -/
theorem coprimePowerHarmonic_even_dvd_modEq {m p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) (hs_even : Even s) (hdvd : p - 1 ∣ s) :
    Rat.QModEq (p ^ (l - 1)) (coprimePowerHarmonic m p l s) 0 := by
  obtain ⟨r, rfl⟩ := hs_even; obtain ⟨c, hc⟩ := hdvd
  have hStep := (coprimePowerHarmonic_mul_modEq (s := (p - 1) * c) hp hl hm).of_dvd
    (Nat.pow_dvd_pow p (by omega : l - 1 ≤ l))
  have hOne := ((coprimePowerHarmonic_one_dvd_aux (s := (p - 1) * c) hp hodd hl (hc ▸ hs)).mul_left
    (Rat.isModIntegral_natCast _ m)).congr rfl (mul_zero _)
  simpa [← hc] using hStep.trans hOne

/-- For an odd prime $p$, $l, m, s > 0$, even $s$, and $p - 1 \nmid s$,
$\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s} \equiv 0 \pmod{p^l}$. -/
theorem coprimePowerHarmonic_even_not_dvd_modEq {m p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) (hs_even : Even s) (hndvd : ¬ (p - 1 ∣ s)) :
    Rat.QModEq (p ^ l) (coprimePowerHarmonic m p l s) 0 := by
  obtain ⟨r, rfl⟩ := hs_even
  exact (coprimePowerHarmonic_mul_modEq (s := r + r) hp hl hm).trans
    (((coprimePowerHarmonic_one_not_dvd_aux hp hodd hl hs hndvd).mul_left
      (Rat.isModIntegral_natCast _ m)).congr rfl (mul_zero _))

private lemma two_mul_coprimePowerHarmonic_odd_modEq {m p l s : ℕ} (hp : p.Prime) (hl : 0 < l)
    (hs : 0 < s) (hs_odd : Odd s) :
    Rat.QModEq (p ^ (2 * l)) (2 * coprimePowerHarmonic m p l s)
      (-(s : ℚ) * (m : ℚ) * (p : ℚ) ^ l * coprimePowerHarmonic m p l (s + 1)) := by
  set M := p ^ (2 * l); set N := m * p ^ l
  have hpDvdN : p ∣ N := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hIntS := (isModIntegral_coprimePowerHarmonic m p l s).pow_right (2 * l)
  have hIntS1 := (isModIntegral_coprimePowerHarmonic m p l (s + 1)).pow_right (2 * l)
  have hIntCoef : Rat.IsModIntegral M (-(s : ℚ) * (m : ℚ) * (p : ℚ) ^ l) :=
    ((Rat.isModIntegral_natCast M s).neg.mul (Rat.isModIntegral_natCast M m)).mul
      ((Rat.isModIntegral_natCast M p).pow l)
  have hInt2 : Rat.IsModIntegral M (2 * coprimePowerHarmonic m p l s) := by
    rw [show (2 : ℚ) * coprimePowerHarmonic m p l s = ((2 : ℕ) : ℚ) * coprimePowerHarmonic m p l s
      by norm_num]
    exact (Rat.isModIntegral_natCast M 2).mul hIntS
  rw [Rat.qModEq_iff_zmodOf_eq hInt2 (hIntCoef.mul hIntS1),
    show Rat.zmodOf M (2 * coprimePowerHarmonic m p l s) =
      Rat.zmodOf M (coprimePowerHarmonic m p l s + coprimePowerHarmonic m p l s) by
        rw [two_mul],
    Rat.zmodOf_add hIntS hIntS,
    show -(s : ℚ) * (m : ℚ) * (p : ℚ) ^ l = ((-((s * N : ℕ) : ℤ) : ℤ) : ℚ) by
      dsimp only [N]; push_cast; ring,
    zmodOf_mul (Rat.isModIntegral_intCast M _) hIntS1, Rat.zmodOf_intCast,
    zmodOf_coprimePowerHarmonic, zmodOf_coprimePowerHarmonic]
  have hSubMem : ∀ {k : ℕ}, k ∈ coprimeIoo N p → N - k ∈ coprimeIoo N p := fun {k} hk ↦ by
    obtain ⟨hk0, hkLt, hkC⟩ := mem_coprimeIoo.mp hk
    have hNotDvdSub : ¬ p ∣ N - k := fun hd ↦ (hp.coprime_iff_not_dvd.mp hkC.symm) <|
      (show N - (N - k) = k by omega) ▸ Nat.dvd_sub hpDvdN hd
    exact mem_coprimeIoo.mpr ⟨by omega, by omega, (hp.coprime_iff_not_dvd.mpr hNotDvdSub).symm⟩
  have hRefl : (∑ k ∈ coprimeIoo N p, ((k : ZMod M)⁻¹) ^ s) =
      ∑ k ∈ coprimeIoo N p, (((N - k : ℕ) : ZMod M)⁻¹) ^ s :=
    Finset.sum_bij' (fun k _ ↦ N - k) (fun k _ ↦ N - k)
      (fun _ hk ↦ hSubMem hk) (fun _ hk ↦ hSubMem hk)
      (fun k hk ↦ by have := (mem_coprimeIoo.mp hk).2.1; omega)
      (fun k hk ↦ by have := (mem_coprimeIoo.mp hk).2.1; omega)
      (fun k hk ↦ by have := (mem_coprimeIoo.mp hk).2.1; rw [show N - (N - k) = k by omega])
  have hNSq0 : (N : ZMod M) ^ 2 = 0 := by
    have hPow0 : (((p ^ l) ^ 2 : ℕ) : ZMod M) = 0 := by
      rw [← pow_mul, mul_comm l 2]; exact CharP.cast_eq_zero (ZMod M) M
    calc (N : ZMod M) ^ 2 = (m : ZMod M) ^ 2 * (((p ^ l) ^ 2 : ℕ) : ZMod M) := by
          dsimp only [N]; push_cast; ring
      _ = 0 := by rw [hPow0, mul_zero]
  have hTerm : ∀ k ∈ coprimeIoo N p, (((N - k : ℕ) : ZMod M)⁻¹) ^ s =
      -(((k : ZMod M)⁻¹) ^ s) - (s : ZMod M) * (N : ZMod M) * ((k : ZMod M)⁻¹) ^ (s + 1) := by
    intro k hk; obtain ⟨_, hkLt, hkC⟩ := mem_coprimeIoo.mp hk
    have huK : IsUnit (k : ZMod M) := by
      rw [← ZMod.coe_unitOfCoprime k (hkC.pow_right (2 * l))]; exact Units.isUnit _
    have huSub : IsUnit ((N - k : ℕ) : ZMod M) := by
      rw [← ZMod.coe_unitOfCoprime (N - k) ((mem_coprimeIoo.mp (hSubMem hk)).2.2.pow_right (2 * l))]
      exact Units.isUnit _
    have huDiff : IsUnit ((k : ZMod M) + -(N : ZMod M)) := by
      rw [show (k : ZMod M) + -(N : ZMod M) = -((N - k : ℕ) : ZMod M) by
        rw [Nat.cast_sub (le_of_lt hkLt)]; ring]; exact huSub.neg
    have hInvNeg : (-((k : ZMod M) + -(N : ZMod M)))⁻¹ = -(((k : ZMod M) + -(N : ZMod M))⁻¹) :=
      ZMod.inv_eq_of_mul_eq_one M _ _ (by linear_combination ZMod.mul_inv_of_unit _ huDiff)
    rw [show ((N - k : ℕ) : ZMod M) = -((k : ZMod M) + -(N : ZMod M)) by
      rw [Nat.cast_sub (le_of_lt hkLt)]; ring,
      hInvNeg, neg_eq_neg_one_mul, mul_pow, hs_odd.neg_one_pow,
      inv_pow_add_of_sq_eq_zero huK (by rw [neg_sq, hNSq0]) hs]; ring
  conv_lhs => rhs; rw [hRefl, Finset.sum_congr rfl hTerm]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  push_cast; ring

private lemma qModEq_cancel_two_of_odd {p e : ℕ} (hodd : Odd p) {x : ℚ}
    (h : Rat.QModEq (p ^ e) (2 * x) 0) : Rat.QModEq (p ^ e) x 0 := by
  have h2Cop : (2 : ℕ).Coprime p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦
    Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
  have hHalf : Rat.IsModIntegral (p ^ e) (1 / 2 : ℚ) := by
    simpa [pow_one] using Rat.isModIntegral_div_two_pow (M := p ^ e) (k := 1) 1 (h2Cop.pow_right e)
  exact (h.mul_left hHalf).congr (by ring) (by ring)

/-- For an odd prime $p$, $l, m, s > 0$, odd $s$, and $p - 1 \nmid s + 1$ or $p \mid s$,
$\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s} \equiv 0 \pmod{p^{2l}}$. -/
theorem coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq {m p l s : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) (hs_odd : Odd s)
    (hcond : ¬ (p - 1 ∣ s + 1) ∨ p ∣ s) :
    Rat.QModEq (p ^ (2 * l)) (coprimePowerHarmonic m p l s) 0 := by
  have hTwo := two_mul_coprimePowerHarmonic_odd_modEq (m := m) hp hl hs hs_odd
  refine qModEq_cancel_two_of_odd hodd (hTwo.trans ?_)
  by_cases hndvd : ¬ (p - 1 ∣ s + 1)
  · have hy := coprimePowerHarmonic_even_not_dvd_modEq hp hodd hl hm (by omega) hs_odd.add_one hndvd
    have hScaled := hy.mul_prime_pow_modulus (k := l) (m := l) hl
    rw [show l + l = 2 * l by omega, mul_zero] at hScaled
    have hCoef : Rat.IsModIntegral (p ^ (2 * l)) (-(s : ℚ) * (m : ℚ)) :=
      (Rat.isModIntegral_natCast _ s).neg.mul (Rat.isModIntegral_natCast _ m)
    exact (hScaled.mul_left hCoef).congr (by ring) (by ring)
  · obtain ⟨q, rfl⟩ := hcond.resolve_left hndvd
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hl2
    · have hInt : Rat.IsModIntegral p
          (-(q : ℚ) * (m : ℚ) * coprimePowerHarmonic m p 1 (p * q + 1)) :=
        ((Rat.isModIntegral_natCast p q).neg.mul (Rat.isModIntegral_natCast p m)).mul
          (isModIntegral_coprimePowerHarmonic m p 1 (p * q + 1))
      exact (Rat.qModEq_mul_prime_pow_zero hInt (le_refl 2)).congr (by push_cast; ring) rfl
    · have hy := coprimePowerHarmonic_even_dvd_modEq hp hodd hl hm (by omega) hs_odd.add_one
        (Classical.not_not.mp hndvd)
      have hScaled := hy.mul_prime_pow_modulus (k := l + 1) (m := l - 1) (by omega)
      rw [show l + 1 + (l - 1) = 2 * l by omega, mul_zero] at hScaled
      have hCoef : Rat.IsModIntegral (p ^ (2 * l)) (-(q : ℚ) * (m : ℚ)) :=
        (Rat.isModIntegral_natCast _ q).neg.mul (Rat.isModIntegral_natCast _ m)
      exact (hScaled.mul_left hCoef).congr (by push_cast; ring) (by ring)

/-- For an odd prime $p$, $l, m, s > 0$, odd $s$, and $p - 1 \mid s + 1$,
$\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s} \equiv 0 \pmod{p^{2l-1}}$. -/
theorem coprimePowerHarmonic_odd_dvd_modEq {m p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) (hs_odd : Odd s)
    (hdvd : p - 1 ∣ s + 1) :
    Rat.QModEq (p ^ (2 * l - 1)) (coprimePowerHarmonic m p l s) 0 := by
  have hTwo := (two_mul_coprimePowerHarmonic_odd_modEq (m := m) hp hl hs hs_odd).of_dvd
    (Nat.pow_dvd_pow p (by omega : 2 * l - 1 ≤ 2 * l))
  refine qModEq_cancel_two_of_odd hodd (hTwo.trans ?_)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl) with rfl | hl2
  · obtain ⟨c, hc⟩ := hdvd
    have hInt : Rat.IsModIntegral p (-(s : ℚ) * (m : ℚ) * coprimePowerHarmonic m p 1
        ((p - 1) * c)) :=
      ((Rat.isModIntegral_natCast p s).neg.mul (Rat.isModIntegral_natCast p m)).mul
        (isModIntegral_coprimePowerHarmonic m p 1 ((p - 1) * c))
    exact (Rat.qModEq_mul_prime_pow_zero hInt (le_refl 1)).congr
      (by rw [← hc]; push_cast; ring) rfl
  · have hy := coprimePowerHarmonic_even_dvd_modEq hp hodd hl hm (Nat.succ_pos s)
      hs_odd.add_one hdvd
    have hScaled := hy.mul_prime_pow_modulus (k := l) (m := l - 1) (by omega)
    rw [show l + (l - 1) = 2 * l - 1 by omega, mul_zero] at hScaled
    have hCoef : Rat.IsModIntegral (p ^ (2 * l - 1)) (-(s : ℚ) * (m : ℚ)) :=
      (Rat.isModIntegral_natCast _ s).neg.mul (Rat.isModIntegral_natCast _ m)
    exact (hScaled.mul_left hCoef).congr (by ring) (by ring)

/-- For an odd prime $p$, $l, m, s > 0$, and odd $s$,
$\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s} \equiv 0 \pmod{p^{2l-1}}$. -/
theorem coprimePowerHarmonic_odd_modEq {m p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) (hs_odd : Odd s) :
    Rat.QModEq (p ^ (2 * l - 1)) (coprimePowerHarmonic m p l s) 0 := by
  by_cases h : p - 1 ∣ s + 1
  · exact coprimePowerHarmonic_odd_dvd_modEq hp hodd hl hm hs hs_odd h
  · exact (coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq hp hodd hl hm hs hs_odd (Or.inl h)).of_dvd
      (Nat.pow_dvd_pow p (by omega))

/-- Unified prime-power congruence for $\sum_{k=1, (k,p)=1}^{mp^l - 1} k^{-s}$ across all four
parity and divisibility regimes for an odd prime $p$ and positive integers $l, m, s$. -/
theorem coprimePowerHarmonic_modEq {m p l s : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hl : 0 < l) (hm : 0 < m) (hs : 0 < s) :
    Rat.QModEq
      (if Odd s then
        if p - 1 ∣ s + 1 ∧ ¬ p ∣ s then p ^ (2 * l - 1) else p ^ (2 * l)
      else
        if p - 1 ∣ s then p ^ (l - 1) else p ^ l)
      (coprimePowerHarmonic m p l s) 0 := by
  split_ifs with hs_odd h_odd_cond hs_dvd
  · exact coprimePowerHarmonic_odd_dvd_modEq hp hodd hl hm hs hs_odd h_odd_cond.1
  · have hOr : ¬ (p - 1 ∣ s + 1) ∨ p ∣ s :=
      if h1 : p - 1 ∣ s + 1 then Or.inr (Classical.not_not.mp fun h2 ↦ h_odd_cond ⟨h1, h2⟩)
      else Or.inl h1
    exact coprimePowerHarmonic_odd_not_dvd_or_dvd_modEq hp hodd hl hm hs hs_odd hOr
  · exact coprimePowerHarmonic_even_dvd_modEq hp hodd hl hm hs
      (Nat.not_odd_iff_even.mp hs_odd) hs_dvd
  · exact coprimePowerHarmonic_even_not_dvd_modEq hp hodd hl hm hs
      (Nat.not_odd_iff_even.mp hs_odd) hs_dvd

end Papers.arxiv_2511_23308
