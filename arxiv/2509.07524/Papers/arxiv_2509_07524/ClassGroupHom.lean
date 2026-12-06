module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leena Mondal, Amrutha Chalil, Kalyan
   Banerjee, "Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic
   fields", arXiv:2509.07524 (v2), https://arxiv.org/abs/2509.07524v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.ClassGroup.Basic
public import Papers.arxiv_2509_07524.TorsionStructure
public import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Class-Group Homomorphisms from `2`-Torsion (`arXiv:2509.07524v2`)

This module formalizes Section 1 Theorem 2 (`main.tex:138-142`) and Section 4 Theorem 5
(`main.tex:936-938`) of Mondal–Chalil–Banerjee (`arXiv:2509.07524v2`) under standard Lean axioms:
for every `d > 0`, `m > 0`, and `b : ℚ`, there are infinitely many primes `p ∤ 2 m` for which the
class group of `L = ℚ(√(-p³ + 4 m p))` contains a subgroup `H ≅ ℤ/2ℤ × ℤ/2ℤ` and admits an
injective group homomorphism from the `2`-torsion subgroup of `y² = x³ + (-2 m + b √(-d)) x` over
`ℚ(√(-d))` into `H`.

## Main definitions

- `Papers.arxiv_2509_07524.solengRadicand`, `Papers.arxiv_2509_07524.LField`: the radicand
  `-p³ + 4 m p` and target quadratic number field `ℚ(√(-p³ + 4 m p))`.

## Main results

- `Papers.arxiv_2509_07524.classGroup_LField_embeds_zmod2_prod`: embedding of `ℤ/2ℤ × ℤ/2ℤ`
  into the class group of `LField m p` for primes `p ≡ 1 (mod 4)` with `p > 2 m + 1`.
- `Papers.arxiv_2509_07524.theorem5_for_prime`,
  `Papers.arxiv_2509_07524.theorem5_classGroup_hom_and_subgroup`,
  `Papers.arxiv_2509_07524.theorem2_classGroup_hom_and_subgroup`: proofs of Theorem 5
  (`main.tex:936-938`) and Theorem 2 (`main.tex:138-142`).
- `Papers.arxiv_2509_07524.theorem5_standing_hypotheses_nonvacuous`: concrete witness
  (`d = 1, m = 1, b = 0, p = 5`) establishing joint satisfiability of the standing hypotheses.

## Source correspondence (`main.tex`, `arXiv:2509.07524v2`)

- Section 1 (`main.tex:138-142`, Theorem 2): `theorem2_classGroup_hom_and_subgroup`.
- Section 4 (`main.tex:936-938`, Theorem 5): `solengRadicand`, `LField`, `theorem5_for_prime`,
  `theorem5_classGroup_hom_and_subgroup`, `theorem5_standing_hypotheses_nonvacuous`.
-/

public section

namespace Papers.arxiv_2509_07524

open NumberField
open scoped QuadraticAlgebra nonZeroDivisors

/-! ### 1. The Target Field `ℚ(√(-p³ + 4 m p))` and its `ℤ/2ℤ × ℤ/2ℤ` Class Group Subgroup -/

/-- The radicand `-p³ + 4 m p` defining the target quadratic field `ℚ(√(-p³ + 4 m p))`. -/
abbrev solengRadicand (m p : ℕ) : ℤ :=
  -((p : ℤ) ^ 3) + 4 * (m : ℤ) * (p : ℤ)

/-- The target quadratic number field `ℚ(√(-p³ + 4 m p))` in Theorem 2 / Theorem 5
(`arXiv:2509.07524v2`, `main.tex:140-142, 936-938`). -/
abbrev LField (m p : ℕ) : Type :=
  QuadraticAlgebra ℚ ((solengRadicand m p : ℤ) : ℚ) 0

/-- For `m > 0` and `p > 2 m + 1`, the radicand `-p³ + 4 m p` is strictly negative. -/
theorem solengRadicand_neg {m p : ℕ} (hm : 0 < m) (hgt : 2 * m + 1 < p) :
    solengRadicand m p < 0 := by
  have hp_gt : (2 * m + 1 : ℤ) < (p : ℤ) := by exact_mod_cast hgt
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hp2 : 4 * (m : ℤ) < (p : ℤ) ^ 2 := by nlinarith
  have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
  dsimp only [solengRadicand]
  nlinarith

/-- For `m > 0` and `p > 2 m + 1`, `-p³ + 4 m p` is not a square in `ℤ`, yielding
`NumberField (LField m p)`. -/
theorem fact_not_isSquare_solengRadicand {m p : ℕ} (hm : 0 < m) (hgt : 2 * m + 1 < p) :
    Fact (¬ IsSquare (solengRadicand m p)) :=
  ⟨not_isSquare_of_neg (solengRadicand_neg hm hgt)⟩

private lemma exists_decomp_solengRadicand {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hgt : 2 * m + 1 < p) :
    ∃ (s u : ℕ), 5 ≤ s ∧ s % 4 = 1 ∧ Squarefree (s : ℤ) ∧ Nat.Coprime p s ∧ 0 < u ∧
      solengRadicand m p = -((p * s : ℕ) : ℤ) * (u : ℤ) ^ 2 := by
  have hN_pos : 0 < (p : ℤ) ^ 2 - 4 * (m : ℤ) := by
    have hp_gt : (2 * m + 1 : ℤ) < (p : ℤ) := by exact_mod_cast hgt
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    nlinarith
  obtain ⟨a, b, hsf_a, hb0, hab⟩ := Int.exists_squarefree_mul_sq hN_pos.ne'
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
  have ha_pos : 0 < a := by nlinarith
  let s : ℕ := a.toNat
  let u : ℕ := b.natAbs
  have hs_eq : (s : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hu2_eq : (u : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
  have hu_pos : 0 < u := Int.natAbs_pos.mpr hb0
  have hN_eq : (p : ℤ) ^ 2 - 4 * (m : ℤ) = (s : ℤ) * (u : ℤ) ^ 2 := by
    rw [hs_eq, hu2_eq]; exact hab
  have hN_mod4 : ((p : ℤ) ^ 2 - 4 * (m : ℤ)) % 4 = 1 := by
    have hp4z : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
    have hp_eq : (p : ℤ) = 4 * ((p : ℤ) / 4) + 1 := by omega
    have h4 : (p : ℤ) ^ 2 - 4 * (m : ℤ) =
        4 * (4 * ((p : ℤ) / 4) ^ 2 + 2 * ((p : ℤ) / 4) - (m : ℤ)) + 1 := by
      nlinarith
    omega
  have hsu_mod4 : (s * u ^ 2) % 4 = 1 := by
    have h1 : ((s : ℤ) * (u : ℤ) ^ 2) % 4 = 1 := by rw [← hN_eq]; exact hN_mod4
    exact_mod_cast h1
  have hu_odd : u % 2 = 1 := by
    by_contra hu_ev
    have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hu2 with ⟨k, hk⟩
    have : (s * u ^ 2) % 4 = 0 := by
      have : s * u ^ 2 = 4 * (s * k ^ 2) := by rw [hk]; ring
      omega
    omega
  have hs_mod4 : s % 4 = 1 := by
    have hu2_mod4 : u ^ 2 % 4 = 1 := by
      have h1 : u = 2 * (u / 2) + 1 := by omega
      have h2 : u ^ 2 = 4 * ((u / 2) ^ 2 + u / 2) + 1 := by nlinarith
      omega
    have hmul : (s * u ^ 2) % 4 = (s % 4 * (u ^ 2 % 4)) % 4 := Nat.mul_mod s (u ^ 2) 4
    rw [hu2_mod4, mul_one, Nat.mod_mod] at hmul
    omega
  have hs_ne_one : s ≠ 1 := by
    intro hs1
    rw [hs1, Nat.cast_one, one_mul] at hN_eq
    have hp_gt : (2 * m + 1 : ℤ) < (p : ℤ) := by exact_mod_cast hgt
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hlt1 : ((p : ℤ) - 1) ^ 2 < (u : ℤ) ^ 2 := by nlinarith
    have hlt2 : (u : ℤ) ^ 2 < (p : ℤ) ^ 2 := by nlinarith
    have h1 : (p : ℤ) - 1 < (u : ℤ) := by nlinarith
    have h2 : (u : ℤ) < (p : ℤ) := by nlinarith
    omega
  have hs_ge5 : 5 ≤ s := by
    have hs_pos : 0 < s := by omega
    omega
  have hcop : Nat.Coprime p s := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hdvd_z : (p : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have hdvd_N : (p : ℤ) ∣ (p : ℤ) ^ 2 - 4 * (m : ℤ) := by
      rw [hN_eq]; exact dvd_mul_of_dvd_left hdvd_z _
    have hdvd_4m : (p : ℤ) ∣ 4 * (m : ℤ) := by
      have h1 : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
      have h2 := dvd_sub h1 hdvd_N
      simpa using h2
    have hp_dvd_4m : p ∣ 2 * (2 * m) := by
      have h4m : (4 * (m : ℤ)) = ((2 * (2 * m) : ℕ) : ℤ) := by push_cast; ring
      rw [h4m] at hdvd_4m
      exact Int.natCast_dvd_natCast.mp hdvd_4m
    have hp_dvd_2m : p ∣ 2 * m := by
      rcases hp.dvd_mul.mp hp_dvd_4m with h2 | h2m
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
      · exact h2m
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hp_dvd_2m
  refine ⟨s, u, hs_ge5, hs_mod4, hs_eq ▸ hsf_a, hcop, hu_pos, ?_⟩
  dsimp only [solengRadicand]
  push_cast
  linear_combination -(p : ℤ) * hN_eq

private lemma ramified_prime_class_sq_eq_one {d p : ℕ} [NeZero d]
    (hmem : p ∈ NumberField.ramifiedPrimes (KField d)) :
    ∃ (𝔭 : Ideal (𝓞 (KField d))) (h𝔭0 : 𝔭 ∈ (Ideal (𝓞 (KField d)))⁰),
      Ideal.absNorm 𝔭 = p ∧ ClassGroup.mk0 ⟨𝔭, h𝔭0⟩ ^ 2 = 1 := by
  have hp : p.Prime := NumberField.prime_of_mem_ramifiedPrimes hmem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨𝔭, h𝔭prime, h𝔭lies⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 (KField d))))
  have hK : Module.finrank ℚ (KField d) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hnorm : Ideal.absNorm 𝔭 = p :=
    NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hmem 𝔭
  have hsq : (Ideal.span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 (KField d))) = 𝔭 ^ 2 :=
    NumberField.map_span_eq_sq_of_mem_ramifiedPrimes hK hmem 𝔭
  have h𝔭ne : 𝔭 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hnorm
    exact hp.ne_zero hnorm.symm
  have h𝔭0 : 𝔭 ∈ (Ideal (𝓞 (KField d)))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭ne
  have hprinc : (𝔭 ^ 2).IsPrincipal := by
    rw [← hsq, Ideal.map_span, Set.image_singleton]
    exact ⟨⟨(p : 𝓞 (KField d)), by simp⟩⟩
  have hmk : ClassGroup.mk0 ⟨𝔭, h𝔭0⟩ ^ 2 = 1 := by
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem h𝔭0 2)).mpr hprinc
  exact ⟨𝔭, h𝔭0, hnorm, hmk⟩

private lemma norm_eq_imp_im_zero_in_KField {d : ℕ} [NeZero d]
    (hsf : Squarefree (-(d : ℤ))) (hd4 : (-(d : ℤ)) % 4 ≠ 1)
    {I : Ideal (𝓞 (KField d))} (hprinc : I.IsPrincipal) {n : ℕ} (hnorm : Ideal.absNorm I = n)
    (hn : n < d) : ∃ x : ℤ, x ^ 2 = (n : ℤ) := by
  rcases hprinc with ⟨⟨α, hα⟩⟩
  have hI : I = Ideal.span {α} := by
    simpa [Ideal.span] using hα
  rw [hI, Ideal.absNorm_span_singleton] at hnorm
  let eO := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  let z := eO α
  have hz_norm : Algebra.norm ℤ α = z.re ^ 2 + (d : ℤ) * z.im ^ 2 := by
    have h1 := QuadraticAlgebra.norm_ringOfIntegersEquiv_symm (hsf := hsf) (hd4 := hd4) z
    rw [AlgEquiv.symm_apply_apply] at h1
    linarith
  have hnn : 0 ≤ Algebra.norm ℤ α := by
    rw [hz_norm]
    have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hval : z.re ^ 2 + (d : ℤ) * z.im ^ 2 = (n : ℤ) := by
    rw [← hz_norm, ← Int.natAbs_of_nonneg hnn, hnorm]
  have him0 : z.im = 0 := by
    by_contra him
    have him2 : 1 ≤ z.im ^ 2 := by
      rcases lt_or_gt_of_ne him with h | h <;> nlinarith
    have hn_z : (n : ℤ) < (d : ℤ) := by exact_mod_cast hn
    nlinarith [sq_nonneg z.re]
  rw [him0] at hval
  exact ⟨z.re, by linarith⟩

private lemma exists_klein_four_in_KField_mul {p s : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hs5 : 5 ≤ s) (hs4 : s % 4 = 1) (hsf_s : Squarefree (s : ℤ)) (hcop : Nat.Coprime p s) :
    have : NeZero (p * s) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
    ∃ f : ZMod 2 × ZMod 2 →+ Additive (ClassGroup (𝓞 (KField (p * s)))),
      Function.Injective f := by
  have hps_ne : p * s ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
  have : NeZero (p * s) := ⟨hps_ne⟩
  have hsf_s_nat : Squarefree s := Int.squarefree_natCast.mp hsf_s
  have hsf_ps : Squarefree (-((p * s : ℕ) : ℤ)) :=
    (Int.squarefree_natCast.mpr ((Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf_s_nat⟩)).neg
  have hd4 : (-((p * s : ℕ) : ℤ)) % 4 ≠ 1 := by
    have hps_mod4 : (p * s) % 4 = 1 := by
      rw [Nat.mul_mod, hp4, hs4]
    have hps_z : ((p * s : ℕ) : ℤ) % 4 = 1 := by exact_mod_cast hps_mod4
    omega
  have hdiscr : NumberField.discr (KField (p * s)) = 4 * (-((p * s : ℕ) : ℤ)) :=
    QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one (hsf := hsf_ps) (hd4 := hd4)
  have h2ram : 2 ∈ NumberField.ramifiedPrimes (KField (p * s)) := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hdiscr]
    exact ⟨2 * (-((p * s : ℕ) : ℤ)), by ring⟩
  have hpram : p ∈ NumberField.ramifiedPrimes (KField (p * s)) := by
    rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, hdiscr]
    exact ⟨-4 * (s : ℤ), by push_cast; ring⟩
  obtain ⟨𝔭₂, h𝔭₂0, hnorm₂, hsq₂⟩ := ramified_prime_class_sq_eq_one h2ram
  obtain ⟨𝔭ₚ, h𝔭ₚ0, hnormₚ, hsqₚ⟩ := ramified_prime_class_sq_eq_one hpram
  let c₂ : ClassGroup (𝓞 (KField (p * s))) := ClassGroup.mk0 ⟨𝔭₂, h𝔭₂0⟩
  let cₚ : ClassGroup (𝓞 (KField (p * s))) := ClassGroup.mk0 ⟨𝔭ₚ, h𝔭ₚ0⟩
  have hc₂_ne : c₂ ≠ 1 := by
    intro h1
    have hpr : 𝔭₂.IsPrincipal := (ClassGroup.mk0_eq_one_iff h𝔭₂0).mp h1
    have hlt : 2 < p * s := by
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      nlinarith
    obtain ⟨x, hx⟩ := norm_eq_imp_im_zero_in_KField hsf_ps hd4 hpr hnorm₂ hlt
    have : ¬ IsSquare ((2 : ℤ) : ℚ) :=
      not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by norm_num)
    exact this ⟨(x : ℚ), by push_cast at hx; exact_mod_cast (by linarith [sq x] : (2 : ℤ) = x * x)⟩
  have hcₚ_ne : cₚ ≠ 1 := by
    intro h1
    have hpr : 𝔭ₚ.IsPrincipal := (ClassGroup.mk0_eq_one_iff h𝔭ₚ0).mp h1
    have hlt : p < p * s := by
      have := hp.pos
      nlinarith
    obtain ⟨x, hx⟩ := norm_eq_imp_im_zero_in_KField hsf_ps hd4 hpr hnormₚ hlt
    have hsf_p : Squarefree (p : ℤ) := Int.squarefree_natCast.mpr hp.squarefree
    have hp_ne1 : (p : ℤ) ≠ 1 := by exact_mod_cast hp.ne_one
    have : ¬ IsSquare ((p : ℤ) : ℚ) :=
      not_isSquare_intCast_of_squarefree_of_ne_one hsf_p hp_ne1
    exact this ⟨(x : ℚ), by exact_mod_cast (by linarith [sq x] : (p : ℤ) = x * x)⟩
  have hc₂ₚ_ne : c₂ * cₚ ≠ 1 := by
    intro h1
    have hmul : c₂ * cₚ = ClassGroup.mk0 ⟨𝔭₂ * 𝔭ₚ, mul_mem h𝔭₂0 h𝔭ₚ0⟩ := by
      dsimp only [c₂, cₚ]; rw [← map_mul]; rfl
    rw [hmul] at h1
    have hpr : (𝔭₂ * 𝔭ₚ).IsPrincipal := (ClassGroup.mk0_eq_one_iff (mul_mem h𝔭₂0 h𝔭ₚ0)).mp h1
    have hnorm₂ₚ : Ideal.absNorm (𝔭₂ * 𝔭ₚ) = 2 * p := by
      rw [map_mul, hnorm₂, hnormₚ]
    have hlt : 2 * p < p * s := by
      have := hp.pos
      nlinarith
    obtain ⟨x, hx⟩ := norm_eq_imp_im_zero_in_KField hsf_ps hd4 hpr hnorm₂ₚ hlt
    have hx_even : (2 : ℤ) ∣ x := by
      have h2x2 : (2 : ℤ) ∣ x ^ 2 := ⟨(p : ℤ), by push_cast at hx; linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow h2x2
    rcases hx_even with ⟨k, rfl⟩
    have h2p : (2 : ℤ) ∣ (p : ℤ) := ⟨k ^ 2, by push_cast at hx; linarith⟩
    have hp_even : 2 ∣ p := Int.natCast_dvd_natCast.mp h2p
    omega
  let a₂ : Additive (ClassGroup (𝓞 (KField (p * s)))) := Additive.ofMul c₂
  let aₚ : Additive (ClassGroup (𝓞 (KField (p * s)))) := Additive.ofMul cₚ
  have h2a₂ : (2 : ℕ) • a₂ = 0 := by
    change Additive.ofMul (c₂ ^ 2) = Additive.ofMul 1
    rw [hsq₂]
  have h2aₚ : (2 : ℕ) • aₚ = 0 := by
    change Additive.ofMul (cₚ ^ 2) = Additive.ofMul 1
    rw [hsqₚ]
  refine ⟨zmod2ProdHom a₂ aₚ h2a₂ h2aₚ, zmod2ProdHom_injective a₂ aₚ h2a₂ h2aₚ ?_ ?_ ?_⟩
  · exact fun h ↦ hc₂_ne (Additive.ofMul.injective h)
  · exact fun h ↦ hcₚ_ne (Additive.ofMul.injective h)
  · exact fun h ↦ hc₂ₚ_ne (Additive.ofMul.injective h)

/-- For every `m > 0` and prime `p ≡ 1 (mod 4)` with `p > 2 m + 1`, there is an injective
additive homomorphism `ZMod 2 × ZMod 2 →+ Additive (ClassGroup (𝓞 (LField m p)))`. -/
theorem classGroup_LField_embeds_zmod2_prod {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp4 : p % 4 = 1) (hgt : 2 * m + 1 < p) [Fact (¬ IsSquare (solengRadicand m p))] :
    ∃ f : ZMod 2 × ZMod 2 →+ Additive (ClassGroup (𝓞 (LField m p))), Function.Injective f := by
  obtain ⟨s, u, hs5, hs4, hsf_s, hcop, hu_pos, hrad⟩ :=
    exists_decomp_solengRadicand hm hp hp4 hgt
  have : NeZero (p * s) := ⟨Nat.mul_ne_zero hp.ne_zero (by omega)⟩
  obtain ⟨f₀, hf₀⟩ := exists_klein_four_in_KField_mul hp hp4 hs5 hs4 hsf_s hcop
  have hu_ne : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have ha : ((solengRadicand m p : ℤ) : ℚ) =
      ((Units.mk0 (u : ℚ) hu_ne : ℚ) ^ 2 * (-((p * s : ℕ) : ℤ) : ℚ) -
        (Units.mk0 (u : ℚ) hu_ne : ℚ) * 0 * 0 - 0 ^ 2) := by
    have hq : ((solengRadicand m p : ℤ) : ℚ) = (-((p * s : ℕ) : ℤ) : ℚ) * (u : ℚ) ^ 2 := by
      exact_mod_cast hrad
    simp only [Units.val_mk0, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    linarith
  have hb : (0 : ℚ) = (Units.mk0 (u : ℚ) hu_ne : ℚ) * 0 + 2 * 0 := by ring
  let e : LField m p ≃ₐ[ℚ] KField (p * s) :=
    QuadraticAlgebra.changeGeneratorEquiv (-((p * s : ℕ) : ℤ) : ℚ) 0
      (Units.mk0 (u : ℚ) hu_ne) 0 ha hb
  let eCl : ClassGroup (𝓞 (KField (p * s))) ≃* ClassGroup (𝓞 (LField m p)) :=
    e.symm.toRingEquiv.classGroupEquiv
  let eAdd : Additive (ClassGroup (𝓞 (KField (p * s)))) ≃+
      Additive (ClassGroup (𝓞 (LField m p))) :=
    MulEquiv.toAdditive eCl
  exact ⟨eAdd.toAddMonoidHom.comp f₀, eAdd.injective.comp hf₀⟩

/-! ### 2. Theorem 2 (`main.tex:138-142`), Theorem 5 (`main.tex:936-938`), and Non-Vacuity -/

/-- Per-prime core of Theorem 2 / Theorem 5 (`arXiv:2509.07524v2`): for any `d ≠ 0`, `m > 0`,
`b : ℚ`, and any prime `p ≡ 1 (mod 4)` with `p > 2 m + 1`, we have `p ∤ 2 m`, the class group
of `LField m p = ℚ(√(-p³ + 4 m p))` contains a subgroup `H` isomorphic to `ℤ/2ℤ × ℤ/2ℤ`, and
there is an injective homomorphism from the `2`-torsion subgroup of
`y² = x³ + (-2 m + b √(-d)) x` over `ℚ(√(-d))` into `H`. -/
theorem theorem5_for_prime {d m p : ℕ} [NeZero d] (hm : 0 < m) (b : ℚ)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hgt : 2 * m + 1 < p)
    [Fact (¬ IsSquare (solengRadicand m p))] :
    ¬ p ∣ 2 * m ∧
      ∃ H : Subgroup (ClassGroup (𝓞 (LField m p))),
        Nonempty (Additive H ≃+ ZMod 2 × ZMod 2) ∧
        ∃ φ : twoTorsionSubgroup (solengCurve d m b) →+ Additive (ClassGroup (𝓞 (LField m p))),
          Function.Injective φ ∧ ∀ P, Additive.toMul (φ P) ∈ H := by
  have hndvd : ¬ p ∣ 2 * m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hc_ne : (⟨-(2 * (m : ℚ)), b⟩ : KField d) ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_zero] at hre
    have hm0 : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    linarith
  obtain ⟨ψ, hψ⟩ := twoTorsionSubgroup_shortCurve_embeds_zmod2_prod
    (c := (⟨-(2 * (m : ℚ)), b⟩ : KField d)) hc_ne
  obtain ⟨f, hf⟩ := classGroup_LField_embeds_zmod2_prod hm hp hp4 hgt
  let fm : Multiplicative (ZMod 2 × ZMod 2) →* ClassGroup (𝓞 (LField m p)) :=
    { toFun := fun v ↦ Additive.toMul (f (Multiplicative.toAdd v))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  have hfm_inj : Function.Injective fm := fun x y h ↦
    Multiplicative.toAdd.injective (hf (Additive.toMul.injective h))
  let H : Subgroup (ClassGroup (𝓞 (LField m p))) := fm.range
  let eH : Multiplicative (ZMod 2 × ZMod 2) ≃* H :=
    MulEquiv.ofBijective fm.rangeRestrict ⟨fun x y h ↦ hfm_inj (congrArg Subtype.val h),
      fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let eAdd : Additive H ≃+ ZMod 2 × ZMod 2 :=
    { toFun := fun h ↦ Multiplicative.toAdd (eH.symm (Additive.toMul h))
      invFun := fun v ↦ Additive.ofMul (eH (Multiplicative.ofAdd v))
      left_inv := fun h ↦ by simp
      right_inv := fun v ↦ by simp
      map_add' := fun x y ↦ by simp }
  refine ⟨hndvd, H, ⟨eAdd⟩, f.comp ψ, hf.comp hψ, fun P ↦ ⟨Multiplicative.ofAdd (ψ P), rfl⟩⟩

private lemma exists_prime_gt_mod_four_eq_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 4 = 1 := by
  let M : ℕ := (2 * N.factorial) ^ 2 + 1
  have hM_ne1 : M ≠ 1 := by
    have hfac : 0 < N.factorial := Nat.factorial_pos N
    dsimp only [M]
    nlinarith
  let p : ℕ := M.minFac
  have hp : p.Prime := Nat.minFac_prime hM_ne1
  have hp_dvd : p ∣ M := Nat.minFac_dvd M
  have hp_gt : N < p := by
    by_contra hle
    have hle' : p ≤ N := le_of_not_gt hle
    have hdvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp.pos hle'
    have hdvd_sq : p ∣ (2 * N.factorial) ^ 2 :=
      dvd_pow (dvd_mul_of_dvd_right hdvd_fac 2) (by norm_num)
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_sq).mp hp_dvd
    exact hp.not_dvd_one hdvd_one
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd
    have hmod : M % 2 = 1 := by
      dsimp only [M]
      have : (2 * N.factorial) ^ 2 = 2 * (2 * N.factorial ^ 2) := by ring
      omega
    omega
  have : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := ((2 * N.factorial : ℕ) : ZMod p)
  have ha2 : a ^ 2 = -1 := by
    have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
    have hM_cast : (M : ZMod p) = a ^ 2 + 1 := by
      dsimp only [M, a]
      push_cast
      rfl
    rw [hM_cast] at hM0
    exact eq_neg_of_add_eq_zero_left hM0
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_pow (by norm_num)] at ha2
    have h10 : (1 : ZMod p) = 0 := by linear_combination ha2
    exact one_ne_zero h10
  let u : (ZMod p)ˣ := Units.mk0 a ha_ne
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro h1
    have hval : a ^ 2 = 1 := by
      have := congrArg Units.val h1
      simpa [u] using this
    rw [ha2] at hval
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -hval
      simpa using this
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  have hu4 : u ^ 4 = 1 := by
    apply Units.ext
    change a ^ 4 = 1
    have : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [this, ha2]
    ring
  have hord : orderOf u = 4 := by
    have hdvd4 : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hu4
    have hpos : 0 < orderOf u := orderOf_pos u
    have hne1 : orderOf u ≠ 1 := by
      intro h1
      have : u = 1 := orderOf_eq_one_iff.mp h1
      apply hu2_ne
      rw [this, one_pow]
    have hne2 : orderOf u ≠ 2 := by
      intro h2
      have : u ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one u
      exact hu2_ne this
    rcases hdvd4 with ⟨k, hk⟩
    have hk_le : k ≤ 4 := by nlinarith
    have hk_pos : 0 < k := by nlinarith
    have h4 : orderOf u = 4 := by
      interval_cases k <;> omega
    exact h4
  have h4_dvd : 4 ∣ p - 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [← hcard, ← hord]
    exact orderOf_dvd_card
  have hp_ge2 : 2 ≤ p := hp.two_le
  refine ⟨p, hp_gt, hp, ?_⟩
  omega

/-- **Theorem 5** (`main.tex:936-938`, `arXiv:2509.07524v2`):
For every `d ≠ 0`, `m > 0`, and `b : ℚ`, there are infinitely many primes `p ∤ 2 m` such that
the class group of `ℚ(√(-p³ + 4 m p))` contains a subgroup `H ≅ ℤ/2ℤ × ℤ/2ℤ` and admits an
injective homomorphism from the `2`-torsion subgroup of `y² = x³ + (-2 m + b √(-d)) x` over
`ℚ(√(-d))` into `H`. -/
theorem theorem5_classGroup_hom_and_subgroup (d m : ℕ) [NeZero d] (hm : 0 < m) (b : ℚ) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ p ∣ 2 * m ∧
      ∃ (_ : Fact (¬ IsSquare (solengRadicand m p))),
        ∃ H : Subgroup (ClassGroup (𝓞 (LField m p))),
          Nonempty (Additive H ≃+ ZMod 2 × ZMod 2) ∧
          ∃ φ : twoTorsionSubgroup (solengCurve d m b) →+ Additive (ClassGroup (𝓞 (LField m p))),
            Function.Injective φ ∧ ∀ P, Additive.toMul (φ P) ∈ H} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp_gt, hp_prime, hp4⟩ := exists_prime_gt_mod_four_eq_one (max N (2 * m + 1))
  have hgtN : N < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hgt2m : 2 * m + 1 < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hfact : Fact (¬ IsSquare (solengRadicand m p)) :=
    fact_not_isSquare_solengRadicand hm hgt2m
  obtain ⟨hndvd, H, hH, φ, hφ_inj, hφ_mem⟩ := theorem5_for_prime (d := d) hm b hp_prime hp4 hgt2m
  exact ⟨p, ⟨hp_prime, hndvd, hfact, H, hH, φ, hφ_inj, hφ_mem⟩, hgtN⟩

/-- **Theorem 2** (`main.tex:138-142`, `arXiv:2509.07524v2`):
Under the standing class-number-one assumption `d ∈ TauCeti.heegnerNumbers`,
`NumberField.classNumber (KField d) = 1` and the conclusion of Theorem 5 holds for
`y² = x³ + (-2 m + b √(-d)) x` over `ℚ(√(-d))`. -/
theorem theorem2_classGroup_hom_and_subgroup (d m : ℕ) [NeZero d]
    (hd : d ∈ TauCeti.heegnerNumbers) (hm : 0 < m) (b : ℚ) :
    NumberField.classNumber (KField d) = 1 ∧
      Set.Infinite {p : ℕ | p.Prime ∧ ¬ p ∣ 2 * m ∧
        ∃ (_ : Fact (¬ IsSquare (solengRadicand m p))),
          ∃ H : Subgroup (ClassGroup (𝓞 (LField m p))),
            Nonempty (Additive H ≃+ ZMod 2 × ZMod 2) ∧
            ∃ φ : twoTorsionSubgroup (solengCurve d m b) →+
                Additive (ClassGroup (𝓞 (LField m p))),
              Function.Injective φ ∧ ∀ P, Additive.toMul (φ P) ∈ H} :=
  ⟨TauCeti.classNumber_eq_one_of_mem_heegnerNumbers hd,
    theorem5_classGroup_hom_and_subgroup d m hm b⟩

/-- Standing-hypothesis non-vacuity witness for Theorem 2 and Theorem 5 (`d = 1`, `m = 1`, `b = 0`,
`p = 5`, where `E : y² = x³ - 2 x` over `ℚ(i)` and `L = ℚ(√(-105))`). -/
theorem theorem5_standing_hypotheses_nonvacuous :
    (1 : ℕ) ∈ TauCeti.heegnerNumbers ∧
      NumberField.classNumber (KField 1) = 1 ∧
      (solengCurve 1 1 0).IsElliptic ∧
      Nat.Prime 5 ∧ ¬ (5 : ℕ) ∣ 2 * 1 ∧
      solengRadicand 1 5 = -105 ∧
      ∃ (_ : Fact (¬ IsSquare (solengRadicand 1 5))),
        NumberField (LField 1 5) ∧
        ∃ H : Subgroup (ClassGroup (𝓞 (LField 1 5))),
          Nonempty (Additive H ≃+ ZMod 2 × ZMod 2) ∧
          ∃ φ : twoTorsionSubgroup (solengCurve 1 1 0) →+
              Additive (ClassGroup (𝓞 (LField 1 5))),
            Function.Injective φ ∧ ∀ P, Additive.toMul (φ P) ∈ H := by
  have hd : (1 : ℕ) ∈ TauCeti.heegnerNumbers := by simp
  have hp5 : Nat.Prime 5 := by decide
  have hfact : Fact (¬ IsSquare (solengRadicand 1 5)) :=
    fact_not_isSquare_solengRadicand (by norm_num) (by norm_num)
  obtain ⟨hndvd, H, hH, φ, hφ_inj, hφ_mem⟩ :=
    theorem5_for_prime (d := 1) (m := 1) (p := 5) (by norm_num) 0
      hp5 (by norm_num) (by norm_num)
  exact ⟨hd, TauCeti.classNumber_eq_one_of_mem_heegnerNumbers hd,
    solengCurve_isElliptic (by norm_num) 0, hp5, hndvd, by norm_num,
    hfact, inferInstance, H, hH, φ, hφ_inj, hφ_mem⟩

end Papers.arxiv_2509_07524
