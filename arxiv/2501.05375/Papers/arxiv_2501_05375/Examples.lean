module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishu Garg, Jitender Singh, "Some
   factorization results for formal power series", arXiv:2501.05375,
   https://arxiv.org/abs/2501.05375, DOI: https://doi.org/10.1080/00927872.2025.2561963.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05375.Defs
public import Papers.arxiv_2501_05375.IntroductionAndPID
public import Papers.arxiv_2501_05375.PadicCriteria
public import Papers.arxiv_2501_05375.NewtonDumasCriteria
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-!
# Worked Examples and Errata Counterexamples for `arXiv:2501.05375v2`

Formalization of Examples 1–7 from Section 3 (`sec:4`) of *Some factorization results for formal
power series* (`arXiv:2501.05375v2`, Rishu Garg and Jitender Singh), together with explicit
counterexamples and repaired theorems for the compiled-source flaws in Examples 6 and 7, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_05375.example1_linear_irreducible`,
  `Papers.arxiv_2501_05375.example1`: irreducibility of `p + X` and sharpness of the
  `Ω_f ≤ Ω(a₀)` bound on `(p + X) ^ n` in `ℤ⟦X⟧`.
* `Papers.arxiv_2501_05375.example2`: upper bound `Ω_{f₂} ≤ j` and irreducibility at `j = 1`
  for `p^k ± X^j + X^{j+1} g` in `ℤ⟦X⟧`.
* `Papers.arxiv_2501_05375.example3`: factorization bound over the localization `ℤ_{(p)}`.
* `Papers.arxiv_2501_05375.example4`: irreducibility of `f₄` via `theorem3` with `m = 1`.
* `Papers.arxiv_2501_05375.example5`: irreducibility of `(± p^k + X^j) (1 + X + ...)` and
  `± p^k + X^j` in `ℤ⟦X⟧`.
* `Papers.arxiv_2501_05375.example6_not_dvr_counterexample`,
  `Papers.arxiv_2501_05375.example6_reducible_counterexample`,
  `Papers.arxiv_2501_05375.example6_repaired`,
  `Papers.arxiv_2501_05375.example6_bivariate_repaired`: refutation of the DVR claim on `K[y]`
  and the reducible bivariate example `(1+y)^8 + (1+y)^4 z + (1+y)^2 z^2 + y z^3`, plus the
  repaired criterion over `K[y]_{(1+y)}` and bivariate irreducible instance.
* `Papers.arxiv_2501_05375.example7_not_prime_counterexample`,
  `Papers.arxiv_2501_05375.example7_k1_irreducible_counterexample`,
  `Papers.arxiv_2501_05375.example7_k3_three_factors_counterexample`,
  `Papers.arxiv_2501_05375.example7_repaired`: counterexamples to Example 7 over `ℤ[i]`
  (`4 + 3i` is composite, `k = 1` gives an irreducible series, `k = 3` admits a 3-factor
  series), and the repaired 2-factor theorem replacing `4 + 3i` by `2 + i` for `k ≥ 2`.

## Source correspondence

* `POWERSERIES2025v4.tex`:
  - Section 3 (`sec:4`, lines 363–428): Examples 1–7 (ignoring the commented-out examples at
    lines 395–401 and 422–428).

## Formalization Notes

* Example 6 (`POWERSERIES2025v4.tex`, lines 402–414) claims that `(K[y], v_∞)` is a discrete
  valuation ring with any linear polynomial as a uniformizing parameter, whereas `K[y]` is not
  even a local ring (`example6_not_dvr_counterexample`); moreover, condition (ii) reverses the
  `(1+y)`-adic valuation inequality to `k/n > deg(a_i)/(n-i)` (and condition (i) fails for
  `a_3 = y`), so `(1+y)^8 + (1+y)^4 z + (1+y)^2 z^2 + y z^3` is in fact reducible in
  `(ℚ[y])⟦z⟧` (`example6_reducible_counterexample`). The repaired criterion over `K[y]_{(1+y)}`
  is given in `example6_repaired` and instantiated in `example6_bivariate_repaired`.
* Example 7 (`POWERSERIES2025v4.tex`, lines 415–421) claims `4 + 3i` is a Gaussian prime, whereas
  `4 + 3i = (-i)(1 + 2i)^2` (`example7_not_prime_counterexample`); allows `k = 1` where
  `n₁ = k - 1 = 0` is not positive and `19(4 + 3i) + 4 + z = (80 + 57i) + z` is irreducible
  (`example7_k1_irreducible_counterexample`); and even for `k ≥ 2`, non-primality of `4 + 3i`
  permits `3` irreducible factors at `k = 3` (`example7_k3_three_factors_counterexample`).
  Replacing `4 + 3i` by `2 + i` and requiring `2 ≤ k` restores exact `2`-factorization
  (`example7_repaired`).
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2501_05375

section Examples1To5

/-- **Example 1 (linear polynomial)**: For any prime `p`, the linear polynomial `p + X` is
irreducible in `ℤ⟦X⟧`. -/
theorem example1_linear_irreducible (p : ℕ) (hp : p.Prime) :
    Irreducible (PowerSeries.C (p : ℤ) + PowerSeries.X) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha0 : PowerSeries.constantCoeff (PowerSeries.C (p : ℤ) + PowerSeries.X) = (p : ℤ) := by
    simp
  have ha0_ne : PowerSeries.constantCoeff (PowerSeries.C (p : ℤ) + PowerSeries.X) ≠ 0 := by
    rw [ha0]
    exact hp_int.ne_zero
  have ha0_nu : ¬ IsUnit (PowerSeries.constantCoeff (PowerSeries.C (p : ℤ) + PowerSeries.X)) := by
    rw [ha0]
    exact hp_int.not_isUnit
  exact (theorem1 _ ha0_ne ha0_nu).2 (Or.inl (by rw [ha0]; exact hp_int))

/-- **Example 1**: For any prime `p` and `n ≥ 2`, `f₁ = (p + X)^n ∈ ℤ⟦X⟧` has exactly `n`
irreducible factors, attaining the upper bound `Ω(p^n) = n` in `theorem1` while `ω(p^n) = 1`. -/
theorem example1 (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 2 ≤ n) :
    let f₁ : ℤ⟦X⟧ := (PowerSeries.C (p : ℤ) + PowerSeries.X) ^ n
    seriesFactorCount f₁ = n ∧
      bigOmegaCount (PowerSeries.constantCoeff f₁) = n ∧
      omegaCount (PowerSeries.constantCoeff f₁) = 1 := by
  intro f₁
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hlin : Irreducible (PowerSeries.C (p : ℤ) + PowerSeries.X) :=
    example1_linear_irreducible p hp
  have hcount : seriesFactorCount f₁ = n := by
    dsimp [f₁]
    rw [seriesFactorCount_def, bigOmegaCount_pow hlin.ne_zero, ← seriesFactorCount_def,
      seriesFactorCount_eq_one_iff.mpr hlin, mul_one]
  have hc0 : PowerSeries.constantCoeff f₁ = (p : ℤ) ^ n := by
    simp [f₁]
  have hΩ : bigOmegaCount (PowerSeries.constantCoeff f₁) = n := by
    rw [hc0, bigOmegaCount_pow hp_int.ne_zero, bigOmegaCount_eq_one_iff.mpr hp_int.irreducible,
      mul_one]
  have hω : omegaCount (PowerSeries.constantCoeff f₁) = 1 := by
    rw [hc0]
    exact omegaCount_eq_one_of_associated_prime_pow hp_int (by omega) Associated.rfl
  exact ⟨hcount, hΩ, hω⟩

/-- **Example 2**: For any `g ∈ ℤ⟦X⟧`, prime `p`, positive integers `1 ≤ j < k`, and
`s ∈ {1, -1}`, the series `f₂ = p^k + s X^j + X^{j+1} g` has `seriesFactorCount f₂ ≤ j`, and is
irreducible when `j = 1`. -/
theorem example2 (g : ℤ⟦X⟧) (p : ℕ) (hp : p.Prime) (k j : ℕ) (hj : 1 ≤ j) (hjk : j < k)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let f₂ : ℤ⟦X⟧ :=
      PowerSeries.C ((p : ℤ) ^ k) + PowerSeries.C s * PowerSeries.X ^ j +
        PowerSeries.X ^ (j + 1) * g
    seriesFactorCount f₂ ≤ j ∧ (j = 1 → Irreducible f₂) := by
  intro f₂
  have ha0 : PowerSeries.constantCoeff f₂ = (p : ℤ) ^ k := by
    simp only [f₂, map_add, map_mul, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega : j ≠ 0), mul_zero, add_zero,
      zero_pow (by omega : j + 1 ≠ 0), zero_mul]
  have hcj : PowerSeries.coeff j f₂ = s := by
    simp only [f₂, map_add, PowerSeries.coeff_C_of_ne_zero (by omega : j ≠ 0), zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ↓reduceIte, mul_one,
      PowerSeries.coeff_X_pow_mul', show ¬ j + 1 ≤ j by omega, ↓reduceIte, add_zero]
  have hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff j f₂ := by
    rw [hcj]
    intro hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hs with rfl | rfl
      · exact hdvd
      · exact dvd_neg.mp hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hth2 := theorem2 f₂ hp (by omega) (Or.inl ha0) hj hndvd
  refine ⟨?_, fun hj1 ↦ hth2.2.2.2 (Or.inr hj1)⟩
  have hmin : min k j = j := min_eq_right hjk.le
  exact hmin ▸ hth2.2.2.1

/-- **Example 3**: Over the DVR `ℤ_{(p)}` (`p` prime) with unit `u = (p + 1)⁻¹`, for any `1 ≤ k`
and `g ∈ ℤ_{(p)}⟦X⟧`, the series `f₃ = u p^k + ∑_{i=1}^{k-1} p X^i + (p + 1) X^k + X^{k+1} g`
has `seriesFactorCount f₃ ≤ min k 2` (and is irreducible when `k = 1`). -/
theorem example3 (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k)
    (g : (@Localization.AtPrime ℤ _ (Ideal.span {(p : ℤ)})
      (isPrime_span_singleton_prime (Nat.prime_iff_prime_int.mp hp)).1)⟦X⟧) :
    let hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    let _ : P.IsPrime := (isPrime_span_singleton_prime hp_prime).1
    let Rₚ := Localization.AtPrime P
    let _ : IsDiscreteValuationRing Rₚ := isDiscreteValuationRing_atPrime hp_prime
    let hmem : (p + 1 : ℤ) ∈ P.primeCompl := fun h ↦
      hp.not_dvd_one (Int.natCast_dvd_natCast.mp
        ((dvd_add_right dvd_rfl).mp (Ideal.mem_span_singleton.mp h)))
    let u : Rₚˣ := (IsLocalization.map_units Rₚ ⟨(p + 1 : ℤ), hmem⟩).unit⁻¹
    let f₃ : Rₚ⟦X⟧ :=
      PowerSeries.C ((u : Rₚ) * algebraMap ℤ Rₚ ((p : ℤ) ^ k)) +
        (∑ i ∈ Finset.Ico 1 k, PowerSeries.C (algebraMap ℤ Rₚ (p : ℤ)) * PowerSeries.X ^ i) +
        PowerSeries.C (algebraMap ℤ Rₚ (p + 1 : ℤ)) * PowerSeries.X ^ k +
        PowerSeries.X ^ (k + 1) * g
    seriesFactorCount f₃ ≤ min k 2 ∧ (k = 1 → Irreducible f₃) := by
  intro hp_prime P _ Rₚ _ hmem u f₃
  let φ : ℤ →+* Rₚ := algebraMap ℤ Rₚ
  have hπ : Irreducible (φ (p : ℤ)) := irreducible_algebraMap_atPrime hp_prime
  have hsum_c0 : PowerSeries.coeff 0
      (∑ i ∈ Finset.Ico 1 k, PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
  have ha0 : PowerSeries.constantCoeff f₃ = (u : Rₚ) * (φ (p : ℤ)) ^ k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp only [f₃]
    rw [map_add, map_add, map_add, PowerSeries.coeff_C,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      show (∑ i ∈ Finset.Ico 1 k,
        PowerSeries.C (algebraMap ℤ Rₚ (p : ℤ)) * PowerSeries.X ^ i) =
        ∑ i ∈ Finset.Ico 1 k, PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i from rfl,
      hsum_c0, add_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero, add_zero,
      PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      add_zero, map_pow]
  have hsum_c1 : PowerSeries.coeff 1
      (∑ i ∈ Finset.Ico 1 k, PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i) =
      if 2 ≤ k then φ (p : ℤ) else 0 := by
    rw [map_sum]
    split_ifs with hk2
    · have h1_mem : 1 ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨le_rfl, hk2⟩
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hother : ∑ i ∈ (Finset.Ico 1 k).erase 1,
          PowerSeries.coeff 1 (PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : i ≠ 1 := (Finset.mem_erase.mp hi).1
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm)), mul_zero]
      rw [hother, add_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · have hemp : Finset.Ico 1 k = ∅ := by
        ext i
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hc1 : PowerSeries.coeff 1 f₃ = φ (p + 1 : ℤ) := by
      dsimp only [f₃]
      rw [map_add, map_add, map_add, PowerSeries.coeff_C_of_ne_zero one_ne_zero, zero_add,
        show (∑ i ∈ Finset.Ico 1 1,
          PowerSeries.C (algebraMap ℤ Rₚ (p : ℤ)) * PowerSeries.X ^ i) =
          ∑ i ∈ Finset.Ico 1 1, PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i from rfl,
        hsum_c1, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one,
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        add_zero]
    have hc1_unit : IsUnit (PowerSeries.coeff 1 f₃) := by
      rw [hc1]
      exact IsLocalization.map_units Rₚ ⟨(p + 1 : ℤ), hmem⟩
    have hndvd : ¬ (φ (p : ℤ)) ^ (0 + 1) ∣ PowerSeries.coeff 1 f₃ := by
      rw [zero_add, pow_one]
      intro hdvd
      exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd hc1_unit)
    have h2G := theorem2G hπ f₃ u.isUnit (by omega) ha0 le_rfl (by simp) hndvd
    refine ⟨?_, fun _ ↦ h2G.2.2.2 (Or.inr ⟨rfl, rfl⟩)⟩
    exact h2G.2.2.1.trans (by simp)
  · have hc1 : PowerSeries.coeff 1 f₃ = φ (p : ℤ) := by
      dsimp only [f₃]
      rw [map_add, map_add, map_add, PowerSeries.coeff_C_of_ne_zero one_ne_zero, zero_add,
        show (∑ i ∈ Finset.Ico 1 k,
          PowerSeries.C (algebraMap ℤ Rₚ (p : ℤ)) * PowerSeries.X ^ i) =
          ∑ i ∈ Finset.Ico 1 k, PowerSeries.C (φ (p : ℤ)) * PowerSeries.X ^ i from rfl,
        hsum_c1, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero, add_zero,
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        add_zero]
    have hdvd : (φ (p : ℤ)) ^ 1 ∣ PowerSeries.coeff 1 f₃ := by
      rw [pow_one, hc1]
    have hndvd : ¬ (φ (p : ℤ)) ^ (1 + 1) ∣ PowerSeries.coeff 1 f₃ := by
      rw [hc1]
      rintro ⟨q, hq⟩
      have h1 : φ (p : ℤ) * 1 = φ (p : ℤ) * (φ (p : ℤ) * q) := by
        calc φ (p : ℤ) * 1 = φ (p : ℤ) := mul_one _
          _ = (φ (p : ℤ)) ^ 2 * q := hq
          _ = φ (p : ℤ) * (φ (p : ℤ) * q) := by ring
      have hmul1 : φ (p : ℤ) * q = 1 := (mul_left_cancel₀ hπ.ne_zero h1).symm
      have hunit : IsUnit (φ (p : ℤ)) :=
        isUnit_iff_exists_inv.mpr ⟨q, hmul1⟩
      exact hπ.not_isUnit hunit
    have h2G := theorem2G hπ f₃ u.isUnit (by omega) ha0 le_rfl hdvd hndvd
    refine ⟨?_, fun h1 ↦ False.elim (by omega)⟩
    have hmin : min k (1 + 1) = min k 2 := rfl
    exact hmin ▸ h2G.2.2.1

/-- **Example 4**: For any prime `p`, `k ≥ 2`, and `s ∈ {1, -1}`, the series
`f₄ = s p^k + ∑_{i=1}^k p^{k+1-i} X^i + X^{k+1} (1 + X + X^2 + ...)` is irreducible in `ℤ⟦X⟧`. -/
theorem example4 (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let f₄ : ℤ⟦X⟧ :=
      PowerSeries.C (s * (p : ℤ) ^ k) +
        (∑ i ∈ Finset.Ico 1 (k + 1),
          PowerSeries.C ((p : ℤ) ^ (k + 1 - i)) * PowerSeries.X ^ i) +
        PowerSeries.X ^ (k + 1) * PowerSeries.mk (fun _ ↦ (1 : ℤ))
    Irreducible f₄ := by
  intro f₄
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsum_c0 : PowerSeries.constantCoeff
      (∑ i ∈ Finset.Ico 1 (k + 1),
        PowerSeries.C ((p : ℤ) ^ (k + 1 - i)) * PowerSeries.X ^ i) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : i ≠ 0), mul_zero]
  have ha0 : PowerSeries.constantCoeff f₄ = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f₄ = -((p : ℤ) ^ k) := by
    have hc0 : PowerSeries.constantCoeff f₄ = s * (p : ℤ) ^ k := by
      dsimp only [f₄]
      rw [map_add, map_add, PowerSeries.constantCoeff_C, hsum_c0, add_zero, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : k + 1 ≠ 0), zero_mul, add_zero]
    rw [hc0]
    rcases hs with rfl | rfl
    · exact Or.inl (one_mul _)
    · exact Or.inr (neg_one_mul _)
  have hdvd : ∀ i : ℕ, 1 ≤ i → i ≤ 1 → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
      (p : ℤ) ^ ℓ ∣ PowerSeries.coeff ((k - ℓ) * 1 + i) f₄ ∧
        ¬ (p : ℤ) ^ (ℓ + 1) ∣ PowerSeries.coeff ((k - ℓ) * 1 + i) f₄ := by
    intro i hi1 hii ℓ hℓ1 hℓk
    obtain rfl : i = 1 := by omega
    let t : ℕ := k + 1 - ℓ
    have ht_eq : (k - ℓ) * 1 + 1 = t := by dsimp [t]; omega
    have ht_mem : t ∈ Finset.Ico 1 (k + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hcoeff_t : PowerSeries.coeff t f₄ = (p : ℤ) ^ ℓ := by
      dsimp only [f₄]
      rw [map_add, map_add, PowerSeries.coeff_C_of_ne_zero (by omega : t ≠ 0), zero_add,
        PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
        add_zero, map_sum, ← Finset.add_sum_erase _ _ ht_mem]
      have hother : ∑ j ∈ (Finset.Ico 1 (k + 1)).erase t,
          PowerSeries.coeff t
            (PowerSeries.C ((p : ℤ) ^ (k + 1 - j)) * PowerSeries.X ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ t := (Finset.mem_erase.mp hj).1
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h.symm)), mul_zero]
      rw [hother, add_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      congr 1
      dsimp [t]
      omega
    rw [ht_eq, hcoeff_t]
    refine ⟨dvd_rfl, fun h ↦ ?_⟩
    rw [pow_succ] at h
    have h1 : (p : ℤ) ^ ℓ * (p : ℤ) ∣ (p : ℤ) ^ ℓ * 1 := by simpa [mul_one] using h
    have hp_pow_ne : (p : ℤ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hp_int.ne_zero
    have hd1 : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hp_pow_ne).mp h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd1)
  have hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff (k * 1 + 1) f₄ := by
    have hsum_ck : PowerSeries.coeff (k + 1)
        (∑ j ∈ Finset.Ico 1 (k + 1),
          PowerSeries.C ((p : ℤ) ^ (k + 1 - j)) * PowerSeries.X ^ j) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k + 1 := (Finset.mem_Ico.mp hj).2
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero]
    have hc_k1 : PowerSeries.coeff (k * 1 + 1) f₄ = 1 := by
      rw [mul_one]
      dsimp only [f₄]
      rw [map_add, map_add, PowerSeries.coeff_C_of_ne_zero (by omega : k + 1 ≠ 0), zero_add,
        hsum_ck, zero_add, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self, PowerSeries.coeff_mk]
    rw [hc_k1]
    exact fun h ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  exact theorem3 f₄ hp hk le_rfl ha0 hdvd hndvd

/-- **Example 5**: For any prime `p`, positive coprime integers `k, j`, and `s ∈ {1, -1}`, both
`f₅ = (s p^k + X^j)(1 + X + X^2 + ...)` and `s p^k + X^j` are irreducible in `ℤ⟦X⟧`. -/
theorem example5 (p : ℕ) (hp : p.Prime) (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hcop : Nat.Coprime k j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let f₅ : ℤ⟦X⟧ :=
      (PowerSeries.C (s * (p : ℤ) ^ k) + PowerSeries.X ^ j) *
        PowerSeries.mk (fun _ ↦ (1 : ℤ))
    Irreducible f₅ ∧ Irreducible (PowerSeries.C (s * (p : ℤ) ^ k) + PowerSeries.X ^ j) := by
  intro f₅
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let uSer : ℤ⟦X⟧ := PowerSeries.mk (fun _ ↦ (1 : ℤ))
  have hu_unit : IsUnit uSer := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [uSer]
  have hf_expand : f₅ =
      PowerSeries.C (s * (p : ℤ) ^ k) * uSer + PowerSeries.X ^ j * uSer := by
    dsimp [f₅, uSer]
    ring
  have hcoeff_all : ∀ n : ℕ, PowerSeries.coeff n f₅ =
      s * (p : ℤ) ^ k + if j ≤ n then 1 else 0 := by
    intro n
    rw [hf_expand, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp [uSer]
  have hc0 : PowerSeries.constantCoeff f₅ = s * (p : ℤ) ^ k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hcoeff_all 0,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), add_zero]
  have ha0 : PowerSeries.constantCoeff f₅ = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f₅ = -((p : ℤ) ^ k) := by
    rw [hc0]
    rcases hs with rfl | rfl
    · exact Or.inl (one_mul _)
    · exact Or.inr (neg_one_mul _)
  have hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff j f₅ := by
    rw [hcoeff_all j, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    intro hdvd
    have hpk : (p : ℤ) ∣ s * (p : ℤ) ^ k :=
      dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) s
    have h1 : (p : ℤ) ∣ 1 := (dvd_add_right hpk).mp hdvd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hirr : Irreducible f₅ := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have ha0_ass : Associated (PowerSeries.constantCoeff f₅) ((p : ℤ) ^ 1) := by
        rcases ha0 with h | h
        · rw [h]
        · rw [h]; exact ⟨-1, by simp⟩
      exact theoremB f₅ (p : ℤ) 1 hp_int one_pos ha0_ass (Or.inl rfl)
    · have hgcd : (p : ℤ) ^ k ∣
          Finset.gcd (Finset.Ico 1 j) (fun i ↦ PowerSeries.coeff i f₅) := by
        refine Finset.dvd_gcd fun i hi ↦ ?_
        have hij : i < j := (Finset.mem_Ico.mp hi).2
        rw [hcoeff_all i, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), add_zero]
        exact dvd_mul_left _ _
      exact theorem4 f₅ hp hk2 hj ha0 hgcd hndvd hcop
  have hass : Associated (PowerSeries.C (s * (p : ℤ) ^ k) + PowerSeries.X ^ j) f₅ := by
    obtain ⟨w, hw⟩ := hu_unit
    exact ⟨w, by dsimp [f₅, uSer]; rw [hw]⟩
  exact ⟨hirr, hass.symm.irreducible hirr⟩

end Examples1To5

section Example6

/-- **Example 6 (first erratum counterexample)**: For any field `K`, the polynomial ring `K[X]`
is not a discrete valuation ring (it is not even a local ring, since `X` and `1 - X` are nonunits
summing to `1`). -/
theorem example6_not_dvr_counterexample (K : Type*) [Field K] :
    ¬ IsDiscreteValuationRing (Polynomial K) := by
  intro hdvr
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Polynomial.X : Polynomial K) with hu1 | hu2
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu1
    simp at hdeg
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hdeg1 : (1 - Polynomial.X : Polynomial K).natDegree = 1 := by
      have heq : (1 - Polynomial.X : Polynomial K) = -(Polynomial.X - Polynomial.C (1 : K)) := by
        simp
      rw [heq, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    omega

private noncomputable def ex6TripleStep (fcoeff : ℕ → Polynomial ℚ) (π : Polynomial ℚ)
    (k : ℕ) (IH : ∀ m < k, Polynomial ℚ × Polynomial ℚ × Polynomial ℚ) :
    Polynomial ℚ × Polynomial ℚ × Polynomial ℚ :=
  match k with
  | 0 => (π ^ 4, π ^ 4, 1)
  | 1 => (1 - π ^ 2, π ^ 2, 1)
  | k + 2 =>
    let S_k := (IH (k + 1) (by omega)).2.2
    let middleSum := ∑ j ∈ Finset.Ico 2 (k + 2),
      if hj : j ∈ Finset.Ico 2 (k + 2) then
        (IH j (Finset.mem_Ico.mp hj).2).1 *
          (IH (k + 3 - j) (by have := (Finset.mem_Ico.mp hj).1; omega)).2.1
      else 0
    let A := fcoeff (k + 3) - middleSum - π ^ 2 * S_k
    let h_k := (1 + 2 * π ^ 2) * A
    let g_k := S_k - h_k
    let S_next := 4 * A
    (g_k, h_k, S_next)

private noncomputable def ex6Triple (fcoeff : ℕ → Polynomial ℚ) (π : Polynomial ℚ) :
    ℕ → Polynomial ℚ × Polynomial ℚ × Polynomial ℚ :=
  WellFounded.fix Nat.lt_wfRel.wf (ex6TripleStep fcoeff π)

private theorem ex6Triple_zero (fcoeff : ℕ → Polynomial ℚ) (π : Polynomial ℚ) :
    ex6Triple fcoeff π 0 = (π ^ 4, π ^ 4, 1) := by
  rw [ex6Triple, WellFounded.fix_eq]
  rfl

private theorem ex6Triple_one (fcoeff : ℕ → Polynomial ℚ) (π : Polynomial ℚ) :
    ex6Triple fcoeff π 1 = (1 - π ^ 2, π ^ 2, 1) := by
  rw [ex6Triple, WellFounded.fix_eq]
  rfl

private theorem ex6Triple_succ_succ (fcoeff : ℕ → Polynomial ℚ) (π : Polynomial ℚ) (k : ℕ) :
    let S_k := (ex6Triple fcoeff π (k + 1)).2.2
    let middleSum := ∑ j ∈ Finset.Ico 2 (k + 2),
      (ex6Triple fcoeff π j).1 * (ex6Triple fcoeff π (k + 3 - j)).2.1
    let A := fcoeff (k + 3) - middleSum - π ^ 2 * S_k
    ex6Triple fcoeff π (k + 2) = (S_k - (1 + 2 * π ^ 2) * A, (1 + 2 * π ^ 2) * A, 4 * A) := by
  dsimp only
  conv_lhs => rw [ex6Triple, WellFounded.fix_eq]
  change ex6TripleStep fcoeff π (k + 2) (fun y _ ↦ ex6Triple fcoeff π y) = _
  dsimp only [ex6TripleStep]
  have hsum : (∑ j ∈ Finset.Ico 2 (k + 2),
      if hj : j ∈ Finset.Ico 2 (k + 2) then
        (ex6Triple fcoeff π j).1 * (ex6Triple fcoeff π (k + 3 - j)).2.1
      else 0) =
      ∑ j ∈ Finset.Ico 2 (k + 2),
        (ex6Triple fcoeff π j).1 * (ex6Triple fcoeff π (k + 3 - j)).2.1 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [hj]
  rw [hsum]

/-- **Example 6 (second erratum counterexample)**: In `(ℚ[y])⟦z⟧`, the bivariate polynomial
`(1+y)^8 + (1+y)^4 z + (1+y)^2 z^2 + y z^3` factors explicitly into two nonunits and is therefore
reducible. -/
theorem example6_reducible_counterexample :
    let π : Polynomial ℚ := 1 + Polynomial.X
    let f₆ : (Polynomial ℚ)⟦X⟧ :=
      PowerSeries.C (π ^ 8) + PowerSeries.C (π ^ 4) * PowerSeries.X +
        PowerSeries.C (π ^ 2) * PowerSeries.X ^ 2 +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 3
    (∃ g h : (Polynomial ℚ)⟦X⟧, f₆ = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h) ∧ ¬ Irreducible f₆ := by
  intro π f₆
  let fcoeff : ℕ → Polynomial ℚ := fun n ↦ PowerSeries.coeff n f₆
  let T : ℕ → Polynomial ℚ × Polynomial ℚ × Polynomial ℚ := ex6Triple fcoeff π
  let g : (Polynomial ℚ)⟦X⟧ := PowerSeries.mk (fun n ↦ (T n).1)
  let h : (Polynomial ℚ)⟦X⟧ := PowerSeries.mk (fun n ↦ (T n).2.1)
  have hT0 : T 0 = (π ^ 4, π ^ 4, 1) := ex6Triple_zero fcoeff π
  have hT1 : T 1 = (1 - π ^ 2, π ^ 2, 1) := ex6Triple_one fcoeff π
  have hsum_gh : ∀ n : ℕ, (T (n + 1)).1 + (T (n + 1)).2.1 = (T n).2.2 := by
    intro n
    cases n with
    | zero =>
      rw [hT0, hT1]
      ring
    | succ k =>
      have hk := ex6Triple_succ_succ fcoeff π k
      change (T (k + 2)).1 + (T (k + 2)).2.1 = (T (k + 1)).2.2
      dsimp only [T]
      rw [hk]
      ring
  have hbezout : 4 * π ^ 4 + (1 - 2 * π ^ 2) * (1 + 2 * π ^ 2) = 1 := by ring
  have hmul : f₆ = g * h := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j h)]
    simp only [g, h, PowerSeries.coeff_mk]
    rcases m with _ | _ | _ | k
    · simp only [Finset.sum_range_one, Nat.sub_zero, hT0]
      simp only [f₆, map_add, PowerSeries.coeff_C, ↓reduceIte,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, zero_ne_one, OfNat.zero_ne_ofNat, mul_zero,
        add_zero, PowerSeries.coeff_X_pow]
      ring
    · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.sub_zero, Nat.sub_self, hT0, hT1]
      change PowerSeries.coeff 1 f₆ = π ^ 4 * π ^ 2 + (1 - π ^ 2) * π ^ 4
      simp only [f₆, map_add, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
        zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_one,
        PowerSeries.coeff_X_pow, OfNat.one_ne_ofNat, mul_zero, add_zero,
        show (1 : ℕ) ≠ 3 by decide]
      ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      have h21 : (T 2).1 + (T 2).2.1 = (T 1).2.2 := hsum_gh 1
      have hT1_S : (T 1).2.2 = 1 := by rw [hT1]
      have hg0 : (T 0).1 = π ^ 4 := by rw [hT0]
      have hh0 : (T 0).2.1 = π ^ 4 := by rw [hT0]
      have hg1 : (T 1).1 = 1 - π ^ 2 := by rw [hT1]
      have hh1 : (T 1).2.1 = π ^ 2 := by rw [hT1]
      change PowerSeries.coeff 2 f₆ =
        ((T 0).1 * (T 2).2.1 + (T 1).1 * (T 1).2.1) + (T 2).1 * (T 0).2.1
      have hRHS : ((T 0).1 * (T 2).2.1 + (T 1).1 * (T 1).2.1) + (T 2).1 * (T 0).2.1 =
          π ^ 4 * ((T 2).1 + (T 2).2.1) + (1 - π ^ 2) * π ^ 2 := by
        rw [hg0, hh0, hg1, hh1]; ring
      rw [hRHS, h21, hT1_S]
      simp only [f₆, map_add, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
        zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one, mul_zero,
        PowerSeries.coeff_X_pow, mul_one, show (2 : ℕ) ≠ 3 by decide, add_zero]
      ring
    · change fcoeff (k + 3) =
        ∑ i ∈ Finset.range (k + 4), (T i).1 * (T (k + 3 - i)).2.1
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ k + 2),
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      have hTsucc := ex6Triple_succ_succ fcoeff π k
      change T (k + 2) = _ at hTsucc
      set S_k := (T (k + 1)).2.2
      set middleSum := ∑ j ∈ Finset.Ico 2 (k + 2), (T j).1 * (T (k + 3 - j)).2.1
      set A := fcoeff (k + 3) - middleSum - π ^ 2 * S_k
      have hg_k2 : (T (k + 2)).1 = S_k - (1 + 2 * π ^ 2) * A := congrArg Prod.fst hTsucc
      have hh_k2 : (T (k + 2)).2.1 = (1 + 2 * π ^ 2) * A := congrArg (Prod.fst ∘ Prod.snd) hTsucc
      have hS_k3 : (T (k + 2)).2.2 = 4 * A := congrArg (Prod.snd ∘ Prod.snd) hTsucc
      have hsum_k3 : (T (k + 3)).1 + (T (k + 3)).2.1 = 4 * A := by
        rw [hsum_gh (k + 2), hS_k3]
      have hg0 : (T 0).1 = π ^ 4 := by rw [hT0]
      have hh0 : (T 0).2.1 = π ^ 4 := by rw [hT0]
      have hg1 : (T 1).1 = 1 - π ^ 2 := by rw [hT1]
      have hh1 : (T 1).2.1 = π ^ 2 := by rw [hT1]
      have hsub3 : k + 3 - 0 = k + 3 := rfl
      have hsub2 : k + 3 - 1 = k + 2 := by omega
      have hsub1 : k + 3 - (k + 2) = 1 := by omega
      have hsub0 : k + 3 - (k + 3) = 0 := by omega
      rw [hsub3, hsub2, hsub1, hsub0, hg0, hh0, hg1, hh1, hg_k2, hh_k2]
      change fcoeff (k + 3) =
        (π ^ 4 * (T (k + 3)).2.1 + (1 - π ^ 2) * ((1 + 2 * π ^ 2) * A) + middleSum) +
          (S_k - (1 + 2 * π ^ 2) * A) * π ^ 2 + (T (k + 3)).1 * π ^ 4
      calc fcoeff (k + 3)
          = (4 * π ^ 4 + (1 - 2 * π ^ 2) * (1 + 2 * π ^ 2)) * A + π ^ 2 * S_k + middleSum := by
            rw [hbezout, one_mul]
            dsimp [A]
            ring
        _ = π ^ 4 * ((T (k + 3)).1 + (T (k + 3)).2.1) +
            (1 - 2 * π ^ 2) * ((1 + 2 * π ^ 2) * A) + π ^ 2 * S_k + middleSum := by
            rw [hsum_k3]
            ring
        _ = (π ^ 4 * (T (k + 3)).2.1 + (1 - π ^ 2) * ((1 + 2 * π ^ 2) * A) + middleSum) +
            (S_k - (1 + 2 * π ^ 2) * A) * π ^ 2 + (T (k + 3)).1 * π ^ 4 := by ring
  have hpi_nu : ¬ IsUnit π := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg1 : π.natDegree = 1 := by
      have heq : π = Polynomial.X - Polynomial.C (-1 : ℚ) := by simp [π]; ring
      rw [heq, Polynomial.natDegree_X_sub_C]
    omega
  have hpi4_nu : ¬ IsUnit (π ^ 4) := fun hu ↦
    hpi_nu (isUnit_of_dvd_unit (dvd_pow_self π (by norm_num)) hu)
  have hgnu : ¬ IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [g, hT0] using hpi4_nu
  have hhnu : ¬ IsUnit h := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [h, hT0] using hpi4_nu
  refine ⟨⟨g, h, hmul, hgnu, hhnu⟩, fun hirr ↦ ?_⟩
  rcases hirr.isUnit_or_isUnit hmul with hg | hh
  · exact hgnu hg
  · exact hhnu hh

/-- **Example 6 (repaired)**: Over any field `K`, if `f ∈ (K[y])⟦X⟧` has constant term
`u (y + 1)^k` (`u` a unit in `K[y]`, i.e., `u ∈ Kˣ`), `k, n ≥ 1`, `gcd(k, n) = 1`,
`(y + 1) ∤ a_n`, and `v_{(y+1)}(a_i) > (k / n)(n - i)` for `1 ≤ i < n`, then `f` is irreducible in
`(K[y])⟦X⟧`. -/
theorem example6_repaired (K : Type*) [Field K] (f : (Polynomial K)⟦X⟧)
    (u : Polynomial K) (hu : IsUnit u) (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (ha0 : PowerSeries.constantCoeff f = u * (Polynomial.X + 1 : Polynomial K) ^ k)
    (hndvd : ¬ (Polynomial.X + 1 : Polynomial K) ∣ PowerSeries.coeff n f)
    (hcop : Nat.Coprime k n)
    (hlt : ∀ i : ℕ, 1 ≤ i → i < n → ∃ m : ℕ,
      (k : ℝ) / n * (n - i : ℝ) < m ∧
        (Polynomial.X + 1 : Polynomial K) ^ m ∣ PowerSeries.coeff i f) :
    Irreducible f := by
  let p : Polynomial K := Polynomial.X + 1
  have hp_irr : Irreducible p := by
    have heq : p = Polynomial.X - Polynomial.C (-1 : K) := by
      simp [p, sub_neg_eq_add]
    rw [heq]
    exact Polynomial.irreducible_X_sub_C (-1 : K)
  have hp : Prime p := hp_irr.prime
  have hP := isPrime_span_singleton_prime hp
  have : (Ideal.span ({p} : Set (Polynomial K))).IsPrime := hP.1
  let Rₚ := Localization.AtPrime (Ideal.span ({p} : Set (Polynomial K)))
  let : IsDiscreteValuationRing Rₚ := isDiscreteValuationRing_atPrime hp
  let φ : Polynomial K →+* Rₚ := algebraMap (Polynomial K) Rₚ
  have hπ : Irreducible (φ p) := irreducible_algebraMap_atPrime hp
  have ha0_map : PowerSeries.constantCoeff (f.map φ) = φ u * (φ p) ^ k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ha0, map_mul, map_pow]
  have han : dvrRealVal Rₚ (PowerSeries.coeff n (f.map φ)) = 0 := by
    rw [PowerSeries.coeff_map, dvrRealVal_eq_zero_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff Rₚ (Ideal.span ({p} : Set (Polynomial K)))
        (PowerSeries.coeff n f)]
    intro hmem
    exact hndvd (Ideal.mem_span_singleton.mp hmem)
  have hlt_loc : ∀ i : ℕ, 1 ≤ i → i < n →
      (((k : ℝ) / n * (n - i : ℝ) : ℝ) : WithTop ℝ) <
        dvrRealVal Rₚ (PowerSeries.coeff i (f.map φ)) := by
    intro i hi1 hin
    obtain ⟨m, hm_lt, hm_dvd⟩ := hlt i hi1 hin
    have hm_add : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal Rₚ (φ (PowerSeries.coeff i f)) := by
      rw [← hπ.addVal_pow m, IsDiscreteValuationRing.addVal_le_iff_dvd, ← map_pow]
      exact map_dvd φ hm_dvd
    have hm_real : ((m : ℝ) : WithTop ℝ) ≤ dvrRealVal Rₚ (PowerSeries.coeff i (f.map φ)) := by
      rw [PowerSeries.coeff_map]
      exact natCast_le_dvrRealVal_iff.mpr hm_add
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hm_lt) hm_real
  have hirr_loc : Irreducible (f.map φ) :=
    theorem6 hπ (f.map φ) (hu.map φ) hk ha0_map hn han hcop hlt_loc
  have ha0_ass : Associated (PowerSeries.constantCoeff f) (p ^ k) := by
    rw [ha0]
    obtain ⟨u_unit, rfl⟩ := hu
    exact ⟨u_unit⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
  exact lemma1 hp f hk ha0_ass hirr_loc

/-- **Example 6 (repaired bivariate polynomial)**: Over `ℚ[y]`, the bivariate polynomial
`(1+y)^8 + (1+y)^6 z + (1+y)^3 z^2 + y z^3` satisfies `example6_repaired` (`k = 8`, `n = 3`)
and is therefore irreducible in `(ℚ[y])⟦z⟧`. -/
theorem example6_bivariate_repaired :
    let π : Polynomial ℚ := 1 + Polynomial.X
    let f₆ : (Polynomial ℚ)⟦X⟧ :=
      PowerSeries.C (π ^ 8) + PowerSeries.C (π ^ 6) * PowerSeries.X +
        PowerSeries.C (π ^ 3) * PowerSeries.X ^ 2 +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 3
    Irreducible f₆ := by
  intro π f₆
  have hpi_eq : π = Polynomial.X + 1 := add_comm 1 Polynomial.X
  have ha0 : PowerSeries.constantCoeff f₆ = 1 * (Polynomial.X + 1 : Polynomial ℚ) ^ 8 := by
    simp only [f₆, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, map_pow, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), hpi_eq, one_mul]
  have hndvd : ¬ (Polynomial.X + 1 : Polynomial ℚ) ∣ PowerSeries.coeff 3 f₆ := by
    have hc3 : PowerSeries.coeff 3 f₆ = Polynomial.X := by
      simp only [f₆, map_add, PowerSeries.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
        zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one, mul_zero,
        PowerSeries.coeff_X_pow, show (3 : ℕ) ≠ 2 by decide, add_zero, mul_one]
    rw [hc3]
    intro hdvd
    have hd1 : (Polynomial.X + 1 : Polynomial ℚ) ∣ 1 := by
      have heq : (1 : Polynomial ℚ) = (Polynomial.X + 1) - Polynomial.X := by ring
      conv_rhs => rw [heq]
      exact dvd_sub dvd_rfl hdvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd1)
    have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
      have heq : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C (-1 : ℚ) := by
        simp
      rw [heq, Polynomial.natDegree_X_sub_C]
    omega
  have hcop : Nat.Coprime 8 3 := by norm_num
  have hlt : ∀ i : ℕ, 1 ≤ i → i < 3 → ∃ m : ℕ,
      (8 : ℝ) / 3 * (3 - i : ℝ) < m ∧
        (Polynomial.X + 1 : Polynomial ℚ) ^ m ∣ PowerSeries.coeff i f₆ := by
    intro i hi1 hi3
    interval_cases i
    · refine ⟨6, by norm_num, ?_⟩
      have hc1 : PowerSeries.coeff 1 f₆ = (Polynomial.X + 1) ^ 6 := by
        simp only [f₆, map_add, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
          zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_one,
          PowerSeries.coeff_X_pow, OfNat.one_ne_ofNat, mul_zero, add_zero,
          show (1 : ℕ) ≠ 3 by decide, hpi_eq]
      rw [hc1]
    · refine ⟨3, by norm_num, ?_⟩
      have hc2 : PowerSeries.coeff 2 f₆ = (Polynomial.X + 1) ^ 3 := by
        simp only [f₆, map_add, PowerSeries.coeff_C, OfNat.ofNat_ne_zero,
          ↓reduceIte, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, OfNat.ofNat_ne_one,
          mul_zero, PowerSeries.coeff_X_pow, mul_one, show (2 : ℕ) ≠ 3 by decide, add_zero,
          hpi_eq]
      rw [hc2]
  exact example6_repaired ℚ f₆ 1 isUnit_one 8 3 (by norm_num) (by norm_num) ha0 hndvd hcop hlt

end Example6

section Example7

private theorem prime_of_natAbs_norm_prime {z : GaussianInt} (hz : Nat.Prime z.norm.natAbs) :
    Prime z := by
  have hirr : Irreducible z := by
    refine ⟨fun hu ↦ hz.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), fun {a b} hab ↦ ?_⟩
    have hnorm : z.norm.natAbs = a.norm.natAbs * b.norm.natAbs := by
      rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
    rcases hz.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnorm⟩ with ha1 | haeq
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · have hb1 : b.norm.natAbs = 1 := by
        have hmul : z.norm.natAbs * 1 = z.norm.natAbs * b.norm.natAbs := by
          conv_lhs => rw [mul_one]
          conv_rhs => rw [← haeq, ← hnorm]
        exact (Nat.mul_left_cancel hz.pos hmul).symm
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

/-- **Example 7 (first erratum counterexample)**: `4 + 3i` is not prime in `ℤ[i]`, since
`4 + 3i = (-i) * (1 + 2i)^2`. -/
theorem example7_not_prime_counterexample :
    ¬ Prime (4 + 3 * Zsqrtd.sqrtd : GaussianInt) := by
  intro hp
  have hfac : (4 + 3 * Zsqrtd.sqrtd : GaussianInt) =
      (-Zsqrtd.sqrtd) * (1 + 2 * Zsqrtd.sqrtd) * (1 + 2 * Zsqrtd.sqrtd) := by
    ext <;> simp
  have hdvd : (1 + 2 * Zsqrtd.sqrtd : GaussianInt) ∣ 4 + 3 * Zsqrtd.sqrtd := by
    rw [hfac]
    exact dvd_mul_left _ _
  have hirr : Irreducible (1 + 2 * Zsqrtd.sqrtd : GaussianInt) := by
    have hp5 : Prime (1 + 2 * Zsqrtd.sqrtd : GaussianInt) :=
      prime_of_natAbs_norm_prime (by norm_num [Zsqrtd.norm_def])
    exact hp5.irreducible
  have hass : Associated (1 + 2 * Zsqrtd.sqrtd : GaussianInt) (4 + 3 * Zsqrtd.sqrtd) :=
    hirr.associated_of_dvd hp.irreducible hdvd
  have hnorm_eq : (1 + 2 * Zsqrtd.sqrtd : GaussianInt).norm =
      (4 + 3 * Zsqrtd.sqrtd : GaussianInt).norm :=
    Zsqrtd.norm_eq_of_associated (by norm_num) hass
  norm_num [Zsqrtd.norm_def] at hnorm_eq

/-- **Example 7 (second erratum counterexample, `k = 1`)**: Taking `k = 1`, `u = 1`, `g = 1` in
Example 7 gives `f₇ = (80 + 57i) + z`, which is irreducible (`Ω_{f₇} = 1 ≠ 2`) because
`80 + 57i` has prime norm `9649`. -/
theorem example7_k1_irreducible_counterexample :
    let f₇ : GaussianInt⟦X⟧ :=
      PowerSeries.C ((19 : GaussianInt) ^ 1 * (4 + 3 * Zsqrtd.sqrtd) * 1) +
        PowerSeries.C 4 * PowerSeries.X ^ (1 - 1) +
        PowerSeries.X ^ 1 * (1 : GaussianInt⟦X⟧)
    Irreducible f₇ ∧ seriesFactorCount f₇ = 1 ∧ seriesFactorCount f₇ ≠ 2 := by
  intro f₇
  have hf_eq : f₇ = PowerSeries.C (80 + 57 * Zsqrtd.sqrtd) + PowerSeries.X := by
    have hconst : (19 : GaussianInt) * (4 + 3 * Zsqrtd.sqrtd) + 4 =
        80 + 57 * Zsqrtd.sqrtd := by
      ext <;> simp
    dsimp [f₇]
    simp only [pow_zero, pow_one, mul_one]
    rw [← map_add (PowerSeries.C (R := GaussianInt)), hconst]
  have hp_norm : Nat.Prime (80 + 57 * Zsqrtd.sqrtd : GaussianInt).norm.natAbs := by
    have hnorm : (80 + 57 * Zsqrtd.sqrtd : GaussianInt).norm = 9649 := by
      norm_num [Zsqrtd.norm_def]
    rw [hnorm]
    norm_num
  have hp80 : Prime (80 + 57 * Zsqrtd.sqrtd : GaussianInt) :=
    prime_of_natAbs_norm_prime hp_norm
  have hc0 : PowerSeries.constantCoeff f₇ = 80 + 57 * Zsqrtd.sqrtd := by
    rw [hf_eq]
    simp
  have hirr : Irreducible f₇ := by
    refine (theorem1 f₇ (by rw [hc0]; exact hp80.ne_zero)
      (by rw [hc0]; exact hp80.not_isUnit)).2 (Or.inl (by rw [hc0]; exact hp80))
  have hcount : seriesFactorCount f₇ = 1 := seriesFactorCount_eq_one_iff.mpr hirr
  exact ⟨hirr, hcount, by omega⟩

/-- **Example 7 (third erratum counterexample, `k = 3`)**: Because `4 + 3i = (-i)(1 + 2i)^2` is
reducible, even for `k ≥ 2` the series `f₇` can have `3` irreducible factors (`k = 3`, `u = i`,
`g = -169 x X` with `x = 46367 (1 - 2i)^2`). -/
theorem example7_k3_three_factors_counterexample :
    let x : GaussianInt := 46367 * (1 - 2 * Zsqrtd.sqrtd) ^ 2
    let g : GaussianInt⟦X⟧ := PowerSeries.C (-169 * x) * PowerSeries.X
    let f₇ : GaussianInt⟦X⟧ :=
      PowerSeries.C ((19 : GaussianInt) ^ 3 * (4 + 3 * Zsqrtd.sqrtd) * Zsqrtd.sqrtd) +
        PowerSeries.C 4 * PowerSeries.X ^ (3 - 1) +
        PowerSeries.X ^ 3 * g
    let h₁ : GaussianInt⟦X⟧ :=
      PowerSeries.C (19 ^ 3 : GaussianInt) + PowerSeries.C x * PowerSeries.X ^ 2
    let h₂ : GaussianInt⟦X⟧ :=
      PowerSeries.C (1 + 2 * Zsqrtd.sqrtd) + PowerSeries.C 13 * PowerSeries.X
    let h₃ : GaussianInt⟦X⟧ :=
      PowerSeries.C (1 + 2 * Zsqrtd.sqrtd) - PowerSeries.C 13 * PowerSeries.X
    IsUnit (Zsqrtd.sqrtd : GaussianInt) ∧
      f₇ = h₁ * h₂ * h₃ ∧
      Irreducible h₁ ∧ Irreducible h₂ ∧ Irreducible h₃ ∧
      seriesFactorCount f₇ = 3 ∧ seriesFactorCount f₇ ≠ 2 := by
  intro x g f₇ h₁ h₂ h₃
  have hi_unit : IsUnit (Zsqrtd.sqrtd : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_one_iff]
    norm_num [Zsqrtd.norm_def]
  have hid1 : (4 + 3 * Zsqrtd.sqrtd : GaussianInt) * Zsqrtd.sqrtd =
      (1 + 2 * Zsqrtd.sqrtd) ^ 2 := by
    rw [sq]
    ext <;> simp
  have hid2 : x * (1 + 2 * Zsqrtd.sqrtd) ^ 2 - 169 * (19 : GaussianInt) ^ 3 = 4 := by
    dsimp [x]
    rw [sq, sq]
    ext <;> simp <;> norm_num
  have hfac : f₇ = h₁ * h₂ * h₃ := by
    dsimp [f₇, g, h₁, h₂, h₃]
    have hexpand :
        (PowerSeries.C (19 ^ 3 : GaussianInt) + PowerSeries.C x * PowerSeries.X ^ 2) *
          (PowerSeries.C (1 + 2 * Zsqrtd.sqrtd) + PowerSeries.C 13 * PowerSeries.X) *
          (PowerSeries.C (1 + 2 * Zsqrtd.sqrtd) - PowerSeries.C 13 * PowerSeries.X) =
        PowerSeries.C ((19 : GaussianInt) ^ 3 * (1 + 2 * Zsqrtd.sqrtd) ^ 2) +
          PowerSeries.C (x * (1 + 2 * Zsqrtd.sqrtd) ^ 2 - 169 * (19 : GaussianInt) ^ 3) *
            PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3 * (PowerSeries.C (-169 * x) * PowerSeries.X) := by
      simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat]
      ring
    rw [hexpand, hid2, ← hid1]
    simp only [mul_assoc, map_mul, map_pow, map_ofNat]
  have hp19 : Prime (19 : GaussianInt) :=
    @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 19 ⟨by norm_num⟩ (by norm_num)
  have hndvd19 : ¬ (19 : GaussianInt) ∣ x := by
    rintro ⟨y, hy⟩
    have hnorm : x.norm = (19 : GaussianInt).norm * y.norm := by rw [hy, Zsqrtd.norm_mul]
    have hx_norm : x.norm = 53747467225 := by
      dsimp [x]
      rw [Zsqrtd.norm_mul, sq, Zsqrtd.norm_mul]
      norm_num [Zsqrtd.norm_def]
    have h19_norm : (19 : GaussianInt).norm = 361 := by norm_num [Zsqrtd.norm_def]
    rw [hx_norm, h19_norm] at hnorm
    have hdvd : (361 : ℤ) ∣ 53747467225 := ⟨y.norm, hnorm⟩
    norm_num at hdvd
  have hirr1 : Irreducible h₁ := by
    have hP := isPrime_span_singleton_prime hp19
    have : (Ideal.span ({(19 : GaussianInt)} : Set GaussianInt)).IsPrime := hP.1
    let Rₚ := Localization.AtPrime (Ideal.span ({(19 : GaussianInt)} : Set GaussianInt))
    let : IsDiscreteValuationRing Rₚ := isDiscreteValuationRing_atPrime hp19
    let φ : GaussianInt →+* Rₚ := algebraMap GaussianInt Rₚ
    have hπ : Irreducible (φ 19) := irreducible_algebraMap_atPrime hp19
    have ha0_map : PowerSeries.constantCoeff (h₁.map φ) = 1 * (φ 19) ^ 3 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff]
      dsimp [h₁]
      rw [map_add, PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_C,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by norm_num), mul_zero, add_zero,
        map_pow, map_ofNat, one_mul]
    have han : dvrRealVal Rₚ (PowerSeries.coeff 2 (h₁.map φ)) = 0 := by
      have hc2 : PowerSeries.coeff 2 (h₁.map φ) = φ x := by
        rw [PowerSeries.coeff_map]
        dsimp [h₁]
        rw [map_add, PowerSeries.coeff_C_of_ne_zero (by norm_num), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
      rw [hc2, dvrRealVal_eq_zero_iff,
        IsLocalization.AtPrime.isUnit_to_map_iff Rₚ
          (Ideal.span ({(19 : GaussianInt)} : Set GaussianInt)) x]
      intro hmem
      exact hndvd19 (Ideal.mem_span_singleton.mp hmem)
    have hlt_loc : ∀ i : ℕ, 1 ≤ i → i < 2 →
        (((3 : ℝ) / 2 * (2 - i : ℝ) : ℝ) : WithTop ℝ) <
          dvrRealVal Rₚ (PowerSeries.coeff i (h₁.map φ)) := by
      intro i hi1 hi2
      obtain rfl : i = 1 := by omega
      have hc1 : PowerSeries.coeff 1 (h₁.map φ) = 0 := by
        rw [PowerSeries.coeff_map]
        dsimp [h₁]
        rw [map_add, PowerSeries.coeff_C_of_ne_zero (by norm_num), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_right_iff.mpr (by norm_num), mul_zero, map_zero]
      rw [hc1, (dvrRealVal Rₚ).map_zero]
      exact WithTop.coe_lt_top _
    have hirr_loc : Irreducible (h₁.map φ) :=
      theorem6 hπ (h₁.map φ) isUnit_one (by norm_num) ha0_map (by norm_num) han
        (by norm_num) hlt_loc
    have hc0 : PowerSeries.constantCoeff h₁ = (19 : GaussianInt) ^ 3 := by
      simp [h₁]
    exact lemma1 hp19 h₁ (k := 3) (by norm_num) (by rw [hc0]; exact Associated.rfl) hirr_loc
  have hp12i : Prime (1 + 2 * Zsqrtd.sqrtd : GaussianInt) :=
    prime_of_natAbs_norm_prime (by norm_num [Zsqrtd.norm_def])
  have hirr2 : Irreducible h₂ := by
    have hc0 : PowerSeries.constantCoeff h₂ = 1 + 2 * Zsqrtd.sqrtd := by simp [h₂]
    exact (theorem1 h₂ (by rw [hc0]; exact hp12i.ne_zero)
      (by rw [hc0]; exact hp12i.not_isUnit)).2 (Or.inl (by rw [hc0]; exact hp12i))
  have hirr3 : Irreducible h₃ := by
    have hc0 : PowerSeries.constantCoeff h₃ = 1 + 2 * Zsqrtd.sqrtd := by simp [h₃]
    exact (theorem1 h₃ (by rw [hc0]; exact hp12i.ne_zero)
      (by rw [hc0]; exact hp12i.not_isUnit)).2 (Or.inl (by rw [hc0]; exact hp12i))
  have hcount : seriesFactorCount f₇ = 3 := by
    rw [hfac, seriesFactorCount_mul (mul_ne_zero hirr1.ne_zero hirr2.ne_zero) hirr3.ne_zero,
      seriesFactorCount_mul hirr1.ne_zero hirr2.ne_zero,
      seriesFactorCount_eq_one_iff.mpr hirr1, seriesFactorCount_eq_one_iff.mpr hirr2,
      seriesFactorCount_eq_one_iff.mpr hirr3]
  exact ⟨hi_unit, hfac, hirr1, hirr2, hirr3, hcount, by omega⟩

/-- **Example 7 (repaired)**: Replacing `4 + 3i` by the Gaussian prime `2 + i` and requiring
`2 ≤ k`, for every unit `u : ℤ[i]` and `g ∈ ℤ[i]⟦X⟧`, the series
`f₇ = 19^k (2 + i) u + 4 X^{k-1} + X^k g` factors into exactly `2` irreducible factors in
`ℤ[i]⟦X⟧`. -/
theorem example7_repaired (k : ℕ) (hk : 2 ≤ k) (u : GaussianInt) (hu : IsUnit u)
    (g : GaussianInt⟦X⟧) :
    let f₇ : GaussianInt⟦X⟧ :=
      PowerSeries.C ((19 : GaussianInt) ^ k * (2 + Zsqrtd.sqrtd) * u) +
        PowerSeries.C 4 * PowerSeries.X ^ (k - 1) +
        PowerSeries.X ^ k * g
    f₇ ≠ 0 ∧ ¬ IsUnit f₇ ∧ seriesFactorCount f₇ = 2 ∧
      ∃ h : Fin 2 → GaussianInt⟦X⟧, (∀ i, Irreducible (h i)) ∧ f₇ = ∏ i, h i := by
  intro f₇
  have hp19 : Prime (19 : GaussianInt) :=
    @GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 19 ⟨by norm_num⟩ (by norm_num)
  have hp2i : Prime (2 + Zsqrtd.sqrtd : GaussianInt) :=
    prime_of_natAbs_norm_prime (by norm_num [Zsqrtd.norm_def])
  let p : Fin 2 → GaussianInt := ![19, 2 + Zsqrtd.sqrtd]
  let kExp : Fin 2 → ℕ := ![k, 1]
  let n : Fin 2 → ℕ := ![k - 1, k - 1]
  have hp_all : ∀ i, Prime (p i) := by
    intro i
    fin_cases i
    · exact hp19
    · exact hp2i
  have hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j) := by
    intro i j hij hass
    have hnorm := Zsqrtd.norm_eq_of_associated (by norm_num) hass
    fin_cases i <;> fin_cases j <;> simp at hij
    · norm_num [p, Zsqrtd.norm_def] at hnorm
    · norm_num [p, Zsqrtd.norm_def] at hnorm
  have hk_all : ∀ i, 0 < kExp i := by
    intro i
    fin_cases i <;> dsimp [kExp] <;> omega
  have ha0 : PowerSeries.constantCoeff f₇ = u * ∏ i, p i ^ kExp i := by
    simp only [f₇, map_add, PowerSeries.constantCoeff_C, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (by omega : k - 1 ≠ 0), mul_zero, add_zero,
      zero_pow (by omega : k ≠ 0), zero_mul, Fin.prod_univ_two, p, kExp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one]
    ring
  have hn_all : ∀ i, 0 < n i := by
    intro i
    fin_cases i <;> dsimp [n] <;> omega
  have hdvd : ∀ (i : Fin 2) (t : ℕ), 1 ≤ t → t < n i →
      p i ^ kExp i ∣ PowerSeries.coeff t f₇ := by
    intro i t ht1 htn
    have htn' : t < k - 1 := by
      fin_cases i <;> exact htn
    have hcoeff_t : PowerSeries.coeff t f₇ = 0 := by
      simp only [f₇, map_add, PowerSeries.coeff_C_of_ne_zero (by omega : t ≠ 0),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, show t ≠ k - 1 by omega, ↓reduceIte,
        mul_zero, add_zero, PowerSeries.coeff_X_pow_mul', show ¬ (k ≤ t) by omega]
    rw [hcoeff_t]
    exact dvd_zero _
  have hndvd : ∀ i, ¬ p i ∣ PowerSeries.coeff (n i) f₇ := by
    have hc_k1 : PowerSeries.coeff (k - 1) f₇ = 4 := by
      simp only [f₇, map_add, PowerSeries.coeff_C_of_ne_zero (by omega : k - 1 ≠ 0), zero_add,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one,
        PowerSeries.coeff_X_pow_mul', show ¬ (k ≤ k - 1) by omega, ↓reduceIte, add_zero]
    intro i hd
    have hni : n i = k - 1 := by fin_cases i <;> rfl
    rw [hni, hc_k1] at hd
    rcases hd with ⟨y, hy⟩
    have hnorm : (4 : GaussianInt).norm = (p i).norm * y.norm := by rw [hy, Zsqrtd.norm_mul]
    have h4_norm : (4 : GaussianInt).norm = 16 := by norm_num [Zsqrtd.norm_def]
    rw [h4_norm] at hnorm
    fin_cases i
    · change 16 = (19 : GaussianInt).norm * y.norm at hnorm
      have h19_norm : (19 : GaussianInt).norm = 361 := by norm_num [Zsqrtd.norm_def]
      rw [h19_norm] at hnorm
      have hd361 : (361 : ℤ) ∣ 16 := ⟨y.norm, hnorm⟩
      norm_num at hd361
    · change 16 = (2 + Zsqrtd.sqrtd : GaussianInt).norm * y.norm at hnorm
      have h2i_norm : (2 + Zsqrtd.sqrtd : GaussianInt).norm = 5 := by
        norm_num [Zsqrtd.norm_def]
      rw [h2i_norm] at hnorm
      have hd5 : (5 : ℤ) ∣ 16 := ⟨y.norm, hnorm⟩
      norm_num at hd5
  have hcop : ∀ i, Nat.Coprime (kExp i) (n i) := by
    intro i
    fin_cases i
    · dsimp [kExp, n]
      refine Nat.coprime_of_dvd fun q hq hqk hqk1 ↦ ?_
      have hkeq : k = (k - 1) + 1 := by omega
      rw [hkeq] at hqk
      exact hq.not_dvd_one ((Nat.dvd_add_right hqk1).mp hqk)
    · exact Nat.coprime_one_left _
  have hth7 := theorem7 (by simp : 2 ≤ Fintype.card (Fin 2)) f₇ hu p kExp hp_all hpair hk_all
    ha0 n hn_all hdvd hndvd hcop
  simpa [Fintype.card_fin] using hth7

end Example7

end Papers.arxiv_2501_05375
