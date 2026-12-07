module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kroesche, Lance L. Littlejohn,
   Graeme Reinhart, "Carl Størmer and his Numbers", arXiv:2511.03030 (v3),
   https://arxiv.org/abs/2511.03030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03030.Basic
public import Papers.arxiv_2511_03030.StormerNumbers
public import Papers.arxiv_2511_03030.GregoryNumbers
public import PaperLib.NumberTheory.SmoothNumbers.StormerDensity
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Størmer's Theorem, Concrete Examples, and Todd's Theorems

Formalization of Theorem 5.1 (Størmer's Theorem on unique expansions of Gregory numbers over
`Nat.stormerNumbers` / `conwayGuyStormerSet`), concrete membership and non-membership examples
from Section 5, Theorem 5.2 (Todd's Theorem B on irreducibility of `toddVal n`), and Theorem 5.3
(Todd's Theorem A on prime factors of `n ^ 2 + 1`) from
`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex` (`arXiv:2511.03030v3`),
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03030.stormer_gaussian_reduction`,
  `Papers.arxiv_2511_03030.exists_gregory_expansion_of_gaussianInt_prime_bound`,
  `Papers.arxiv_2511_03030.exists_gregory_expansion_of_gaussianInt`,
  `Papers.arxiv_2511_03030.exists_gregory_expansion_arctan`,
  `Papers.arxiv_2511_03030.exists_gregory_expansion_bounded`: Størmer reduction and bounded
  Gregory expansions.
- `Papers.arxiv_2511_03030.gregory_linearIndependentOn_stormerNumbers`,
  `Papers.arxiv_2511_03030.stormer_theorem`,
  `Papers.arxiv_2511_03030.stormer_theorem_conwayGuy`,
  `Papers.arxiv_2511_03030.stormer_theorem_arctan`,
  `Papers.arxiv_2511_03030.not_exists_gregory_one_span_stormerSet`,
  `Papers.arxiv_2511_03030.stormer_uniqueness_prime_factor`,
  `Papers.arxiv_2511_03030.coprime_sq_add_sq_odd_prime_mod_four`: linear independence,
  Størmer's Theorem, and odd-prime congruence for coprime sums of squares.
- `Papers.arxiv_2511_03030.toddVal`, `Papers.arxiv_2511_03030.IsToddIrreducible`,
  `Papers.arxiv_2511_03030.isToddIrreducible_iff_mem_stormerNumbers`,
  `Papers.arxiv_2511_03030.todd_erratum_two_eq`: Todd's Theorem B and omitted-bound witness.
- `Papers.arxiv_2511_03030.not_isStormerNumber_iff_prime_dvd_occurs_lt`,
  `Papers.arxiv_2511_03030.isStormerNumber_iff_exists_prime_dvd_not_lt`,
  `Papers.arxiv_2511_03030.todd_theorem_a_erratum_one`,
  `Papers.arxiv_2511_03030.todd_theorem_a_erratum_two`,
  `Papers.arxiv_2511_03030.todd_theorem_a_erratum_three`: repaired Todd's Theorem A and
  inverted-sense counterexamples.

## Source correspondence

- Section 5, Theorem 5.1 (L539–574) & Example 5.4 (L689): Størmer
  reduction, existence/uniqueness, `1, 2, 5` memberships (`one_mem_stormerNumbers`,
  `two_mem_stormerNumbers`), and `57, 70, 239, 682, 12943` non-memberships.
- Section 5, Theorem 5.1 (L539–541): L540 breaks off mid-sentence (`"...and each n."`) and omits
  nonzero guards on `a, b` (e.g. `gcd 0 1 = 1` gives zero in `t_{0/1} = arctan (1 / 0)`, witnessed
  by `stormer_theorem_boundary_witness`); `stormer_theorem` requires `0 < a, 0 < b` while
  `stormer_theorem_arctan` generalizes to `0 < a, b : ℤ`.
- Section 5, proof of Theorem 5.1 (L548): writes that all prime divisors of `a ^ 2 + b ^ 2` are
  `1 (mod 4)` when `gcd(a, b) = 1`, omitting *odd* (`2 ∣ 1 ^ 2 + 1 ^ 2`, witnessed by
  `stormer_theorem_prime_divisors_erratum`; repaired in `coprime_sq_add_sq_odd_prime_mod_four`).
- Section 5, Todd's Theorem B (Theorem 5.2, L641–650): L641–645 omits `n_j < n` in defining
  irreducibility for `(n)`, under which `(2) = 3(1) - (3)` (`todd_erratum_two_eq`); adding
  `1 ≤ m ∧ m < n` restores Theorem 5.2 (`isToddIrreducible_iff_mem_stormerNumbers`).
- Section 5, Todd's Theorem A (Theorem 5.3, L652–655): stated with the sense inverted, which fails
  at `n = 1, 2, 3` (`todd_theorem_a_erratum_*`); repaired in
  `not_isStormerNumber_iff_prime_dvd_occurs_lt`.
-/

public section

namespace Papers.arxiv_2511_03030

/-! ### Finsupp and Gaussian Norm Helpers -/

section FinsuppAndNormHelpers

private lemma finsupp_sum_mul_add (g : ℕ → ℝ) (c₁ c₂ : ℕ →₀ ℤ) :
    (c₁ + c₂).sum (fun n k ↦ (k : ℝ) * g n) =
      c₁.sum (fun n k ↦ (k : ℝ) * g n) + c₂.sum (fun n k ↦ (k : ℝ) * g n) := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun n k₁ k₂ ↦ ?_)
  push_cast; ring

private lemma finsupp_sum_mul_sub (g : ℕ → ℝ) (c₁ c₂ : ℕ →₀ ℤ) :
    (c₁ - c₂).sum (fun n k ↦ (k : ℝ) * g n) =
      c₁.sum (fun n k ↦ (k : ℝ) * g n) - c₂.sum (fun n k ↦ (k : ℝ) * g n) := by
  rw [sub_eq_add_neg, finsupp_sum_mul_add, Finsupp.sum_neg_index (fun _ ↦ by simp)]
  simp [Finsupp.sum, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma finsupp_sum_mul_single (g : ℕ → ℝ) (n : ℕ) (k : ℤ) :
    (Finsupp.single n k).sum (fun m j ↦ (j : ℝ) * g m) = (k : ℝ) * g n :=
  Finsupp.sum_single_index (by simp)

private lemma finsupp_sum_mul_smul (g : ℕ → ℝ) (z : ℤ) (e : ℕ →₀ ℤ) :
    (z • e).sum (fun n k ↦ (k : ℝ) * g n) = (z : ℝ) * e.sum (fun n k ↦ (k : ℝ) * g n) := by
  rw [Finsupp.sum_of_support_subset (z • e) Finsupp.support_smul _ (fun _ _ ↦ by simp)]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
    ← Finset.mul_sum]; rfl

private lemma finsupp_sum_mul_finset_sum (g : ℕ → ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ →₀ ℤ) :
    (∑ i ∈ s, f i).sum (fun n k ↦ (k : ℝ) * g n) =
      ∑ i ∈ s, (f i).sum (fun n k ↦ (k : ℝ) * g n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, finsupp_sum_mul_add, ih, Finset.sum_insert ha]

private lemma exists_mem_support_of_mem_support_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℕ →₀ ℤ) {k : ℕ} (hk : k ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, k ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hk
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at hk
      rcases Finset.mem_union.mp (Finsupp.support_add hk) with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨i, hi, hki⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hki⟩

private lemma gaussianInt_norm_natAbs_eq (z : GaussianInt) :
    z.norm.natAbs = z.re.natAbs ^ 2 + z.im.natAbs ^ 2 := by
  simpa [sq] using GaussianInt.natAbs_norm_eq z

private lemma arg_gaussianInt_pos_nat_mul {c : ℕ} (hc : 0 < c) (z : GaussianInt) :
    Complex.arg (((c : GaussianInt) * z : GaussianInt) : ℂ) = Complex.arg (z : ℂ) := by
  rw [GaussianInt.toComplex_mul]
  simpa [GaussianInt.toComplex_def] using arg_pos_real_mul (Nat.cast_pos.mpr hc) (z : ℂ)

private lemma stormerPair_mul_norm_cancel {z w : GaussianInt} {p x m : ℕ} {s : ℤ}
    (hpair : IsStormerPair p x) (hs : s = 1 ∨ s = -1)
    (hmul : z * ⟨x, s⟩ = (p : GaussianInt) * w) (hm : x ^ 2 + 1 = p * m) :
    z.norm.natAbs * m = p * w.norm.natAbs ∧ 0 < m ∧ m < x ∧ m < p ∧ p ∣ z.norm.natAbs := by
  have hnorm_z := congrArg Zsqrtd.norm hmul
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hnorm_z
  have hs_abs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
  have hxs : (⟨(x : ℤ), s⟩ : GaussianInt).norm.natAbs = x ^ 2 + 1 := by
    rw [gaussianInt_norm_natAbs_eq]; simp [hs_abs]
  have hnat : z.norm.natAbs * (x ^ 2 + 1) = p ^ 2 * w.norm.natAbs := by
    simpa [Int.natAbs_mul, hxs, sq] using congrArg Int.natAbs hnorm_z
  have hp_pos : 0 < p := hpair.isPrimeOneModFour.prime.pos
  have h2x := hpair.two_mul_add_one_le; have hx1 := hpair.one_lt
  have hx_lt_p : x ^ 2 + 1 < p ^ 2 := by nlinarith
  have hm_lt_p : m < p := by rw [hm] at hx_lt_p; nlinarith
  have hm_lt_x : m < x := by nlinarith
  have hm_pos : 0 < m := by
    by_contra hm0; have : m = 0 := by omega
    subst this; simp at hm
  have hcancel : z.norm.natAbs * m = p * w.norm.natAbs := by rw [hm] at hnat; nlinarith
  have hdvd : p ∣ z.norm.natAbs :=
    (hpair.isPrimeOneModFour.prime.dvd_mul.mp ⟨w.norm.natAbs, hcancel⟩).resolve_right
      (Nat.not_dvd_of_pos_of_lt hm_pos hm_lt_p)
  exact ⟨hcancel, hm_pos, hm_lt_x, hm_lt_p, hdvd⟩

end FinsuppAndNormHelpers

/-! ### Størmer's Reduction & Existence (Theorem 5.1, L539–559) -/

section ReductionAndExistence

private lemma not_four_dvd_sq_add_sq_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ¬ 4 ∣ a ^ 2 + b ^ 2 := by
  intro h4
  have hmod : (a ^ 2 + b ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha | ha | ha | ha <;>
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb | hb <;>
    try (simp [Nat.add_mod, Nat.pow_mod, ha, hb] at hmod; done)
  all_goals
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (by omega) (by omega)
    rw [hcop] at h2; omega

private lemma exists_odd_prime_dvd_of_two_lt {N : ℕ} (hN2 : 2 < N) (h4 : ¬ 4 ∣ N) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ N := by
  by_cases h2 : 2 ∣ N
  · let m := N / 2
    have hm_mul : 2 * m = N := Nat.mul_div_cancel' h2
    have hm_odd : ¬ 2 ∣ m := fun ⟨k, hk⟩ ↦ h4 ⟨k, by omega⟩
    exact ⟨m.minFac, Nat.minFac_prime (by omega),
      fun h ↦ hm_odd (h ▸ Nat.minFac_dvd m), (Nat.minFac_dvd m).trans ⟨2, by omega⟩⟩
  · exact ⟨N.minFac, Nat.minFac_prime (by omega), fun h ↦ h2 (h ▸ Nat.minFac_dvd N),
      Nat.minFac_dvd N⟩

/-- Single Størmer reduction step on a coprime Gaussian integer `⟨a, b⟩` with `0 < a`, `b ≠ 0`,
and norm `> 2`: taking `p` to be the greatest prime factor of `a ^ 2 + b ^ 2` and
`x = stormerFun p`, there exist `s ∈ {1, -1}` and `w ≠ 0` such that
`⟨a, b⟩ * ⟨x, s⟩ = p * w` and `w.norm < ⟨a, b⟩.norm`. -/
theorem stormer_gaussian_reduction {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0)
    (hcop : Nat.Coprime a.natAbs b.natAbs) (hnorm : 2 < a ^ 2 + b ^ 2) :
    ∃ (p : ℕ) (x : ℕ) (s : ℤ) (w : GaussianInt),
      IsStormerPair p x ∧ (s = 1 ∨ s = -1) ∧ w ≠ 0 ∧
      (⟨a, b⟩ : GaussianInt) * ⟨x, s⟩ = (p : GaussianInt) * w ∧
      w.norm < (⟨a, b⟩ : GaussianInt).norm := by
  let N : ℕ := a.natAbs ^ 2 + b.natAbs ^ 2
  have hNz : (N : ℤ) = a ^ 2 + b ^ 2 := by
    dsimp only [N]
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq, Int.natAbs_sq]
  have hN2 : 2 < N := by omega
  obtain ⟨q, hq_prime, hq2, hqdvd⟩ :=
    exists_odd_prime_dvd_of_two_lt hN2 (not_four_dvd_sq_add_sq_of_coprime hcop)
  let p : ℕ := N.maxPrimeFac
  have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
  have hp_dvd : p ∣ N := Nat.maxPrimeFac_dvd
  have hq_le_p : q ≤ p := Nat.le_maxPrimeFac (by omega) hq_prime hqdvd
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ndvd_b : ¬ p ∣ b.natAbs := by
    intro hpb
    have hpa : p ∣ a.natAbs := hp_prime.dvd_of_dvd_pow
      ((Nat.dvd_add_left (dvd_pow hpb two_ne_zero)).mp hp_dvd)
    have hpgcd : p ∣ Nat.gcd a.natAbs b.natAbs := Nat.dvd_gcd hpa hpb
    rw [hcop] at hpgcd; exact hp_prime.not_dvd_one hpgcd
  have hp_dvd_ab : (p : ℤ) ∣ a ^ 2 + b ^ 2 := by
    rw [← hNz]; exact Int.natCast_dvd.mpr hp_dvd
  have hp_mod1 : p % 4 = 1 := by
    have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp_ne2
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · exact h1
    · exfalso
      have : Fact p.Prime := ⟨hp_prime⟩
      have hsq_zero : ((a : ZMod p) ^ 2 + (b : ZMod p) ^ 2) = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) p).mpr hp_dvd_ab
      have hb_ne : (b : ZMod p) ≠ 0 := fun hb0 ↦
        hp_ndvd_b (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0))
      have hroot : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -1 := by
        calc ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2
            = (a : ZMod p) ^ 2 * (b : ZMod p)⁻¹ ^ 2 := by ring
          _ = -((b : ZMod p) ^ 2) * (b : ZMod p)⁻¹ ^ 2 := by
            rw [eq_neg_of_add_eq_zero_left hsq_zero]
          _ = -(((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hb_ne, one_pow]
      exact not_exists_sq_eq_neg_one_of_mod_four_eq_three hp_prime h3 ⟨_, hroot⟩
  have hp14 : IsPrimeOneModFour p := isPrimeOneModFour_iff.mpr ⟨hp_prime, hp_mod1⟩
  let x : ℕ := stormerFun p
  have hx_pair : IsStormerPair p x := stormerFun_spec hp14
  have hp_dvd_x : (p : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hx_pair.dvd_sq_add_one
  have hp_dvd_prod : (p : ℤ) ∣ (a - b * x) * (a + b * x) := by
    rw [show (a - b * x) * (a + b * x) = (a ^ 2 + b ^ 2) - b ^ 2 * ((x : ℤ) ^ 2 + 1) by ring]
    exact dvd_sub hp_dvd_ab (dvd_mul_of_dvd_right hp_dvd_x _)
  have hs_exists : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (p : ℤ) ∣ ((⟨a, b⟩ : GaussianInt) * ⟨x, s⟩).re ∧
      (p : ℤ) ∣ ((⟨a, b⟩ : GaussianInt) * ⟨x, s⟩).im := by
    rcases (Nat.prime_iff_prime_int.mp hp_prime).dvd_or_dvd hp_dvd_prod with hd_sub | hd_add
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · rw [Zsqrtd.re_mul, show a * x + (-1) * b * (-1) =
            (a - b * x) * x + b * ((x : ℤ) ^ 2 + 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hd_sub _) (dvd_mul_of_dvd_right hp_dvd_x _)
      · rw [Zsqrtd.im_mul, show a * (-1) + b * x = -(a - b * x) by ring]
        exact dvd_neg.mpr hd_sub
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [Zsqrtd.re_mul, show a * x + (-1) * b * 1 =
            (a + b * x) * x - b * ((x : ℤ) ^ 2 + 1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left hd_add _) (dvd_mul_of_dvd_right hp_dvd_x _)
      · rw [Zsqrtd.im_mul]; simpa using hd_add
  rcases hs_exists with ⟨s, hs, ⟨wre, hwre⟩, ⟨wim, hwim⟩⟩
  let w : GaussianInt := ⟨wre, wim⟩
  have hmul : (⟨a, b⟩ : GaussianInt) * ⟨x, s⟩ = (p : GaussianInt) * w := by
    ext <;> [simpa [w] using hwre; simpa [w] using hwim]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
  have hnorm_ab : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hnorm_xs : (⟨(x : ℤ), s⟩ : GaussianInt).norm = (x : ℤ) ^ 2 + 1 := by
    rw [Zsqrtd.norm_def]; linear_combination hs2
  have hnorm_eq : (a ^ 2 + b ^ 2) * ((x : ℤ) ^ 2 + 1) = (p : ℤ) ^ 2 * w.norm := by
    have h := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hnorm_ab, hnorm_xs] at h; linarith
  have hw_pos : 0 < w.norm := pos_of_mul_pos_right
    (hnorm_eq ▸ mul_pos (add_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hb)) (by positivity))
    (sq_nonneg (p : ℤ))
  have hx_lt_p : (x : ℤ) ^ 2 + 1 < (p : ℤ) ^ 2 := by
    have h2x := hx_pair.two_mul_add_one_le; have hx1 := hx_pair.one_lt
    have : (x : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast (by omega : x + 1 ≤ p)
    have : (1 : ℤ) < x := by exact_mod_cast hx1
    nlinarith
  have hw_lt : w.norm < (⟨a, b⟩ : GaussianInt).norm := by
    rw [hnorm_ab]; have : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hp_prime.pos)
    nlinarith
  exact ⟨p, x, s, w, hx_pair, hs, GaussianInt.norm_pos.mp hw_pos, hmul, hw_lt⟩

private lemma arg_gaussianInt_i_angle :
    (Complex.arg ((⟨0, 1⟩ : GaussianInt) : ℂ) : Real.Angle) = 2 • (gregory 1 : Real.Angle) := by
  have hid : (⟨1, 1⟩ : GaussianInt) ^ 2 = ((2 : ℕ) : GaussianInt) * ⟨0, 1⟩ := by decide
  have h := congrArg (fun z : GaussianInt ↦ (Complex.arg (z : ℂ) : Real.Angle)) hid
  rw [arg_gaussianInt_pow_coe_angle, arg_gaussianInt_int_add_one one_pos,
    arg_gaussianInt_pos_nat_mul two_pos] at h
  push_cast at h; exact h.symm

private lemma exists_rotate_pos_re (z : GaussianInt) (hz : z ≠ 0) :
    ∃ (k : ℕ) (z₁ : GaussianInt), z = ⟨0, 1⟩ ^ k * z₁ ∧ 0 < z₁.re ∧ z₁.norm = z.norm ∧
      (Nat.Coprime z.re.natAbs z.im.natAbs → Nat.Coprime z₁.re.natAbs z₁.im.natAbs) := by
  by_cases hre_pos : 0 < z.re
  · exact ⟨0, z, by simp, hre_pos, rfl, id⟩
  · by_cases hre_neg : z.re < 0
    · refine ⟨2, -z, ?_, by simp; omega, Zsqrtd.norm_neg z, fun h ↦ by simpa using h⟩
      rw [show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, neg_one_mul, neg_neg]
    · have hre0 : z.re = 0 := by omega
      have him_ne : z.im ≠ 0 := fun him0 ↦ hz (by ext <;> simp [hre0, him0])
      rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
      · refine ⟨3, ⟨-z.im, 0⟩, ?_, by simp; omega, by simp [Zsqrtd.norm_def, hre0], fun h ↦ ?_⟩
        · ext <;> simp [pow_succ, hre0, Zsqrtd.re_mul, Zsqrtd.im_mul]
        · have : z.im.natAbs = 1 := by simpa [hre0] using h
          simp [this]
      · refine ⟨1, ⟨z.im, 0⟩, ?_, by simp; omega, by simp [Zsqrtd.norm_def, hre0], fun h ↦ ?_⟩
        · ext <;> simp [pow_one, hre0, Zsqrtd.re_mul, Zsqrtd.im_mul]
        · have : z.im.natAbs = 1 := by simpa [hre0] using h
          simp [this]

private lemma exists_gregory_expansion_small_norm {z₁ : GaussianInt}
    (hre : 0 < z₁.re) (hle : z₁.norm ≤ 2) :
    ∃ c : ℕ →₀ ℤ, (∀ n ∈ c.support, n = 1) ∧
      (Complex.arg (z₁ : ℂ) : Real.Angle) =
        ((c.sum fun n k ↦ (k : ℝ) * gregory n : ℝ) : Real.Angle) := by
  have hnorm_def : z₁.norm = z₁.re ^ 2 + z₁.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hre_eq : z₁.re = 1 := by nlinarith [sq_nonneg z₁.im]
  have him_sq : z₁.im ^ 2 ≤ 1 := by rw [hre_eq, one_pow] at hnorm_def; linarith
  have him_cases : z₁.im = 0 ∨ z₁.im = 1 ∨ z₁.im = -1 := by
    have : -1 ≤ z₁.im ∧ z₁.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
  rcases him_cases with h | h | h
  · refine ⟨0, fun n hn ↦ by simp at hn, ?_⟩
    rw [show z₁ = 1 by ext <;> simp [hre_eq, h], GaussianInt.toComplex_one, Complex.arg_one,
      Finsupp.sum_zero_index, Real.Angle.coe_zero]
  · refine ⟨Finsupp.single 1 1, fun n hn ↦
      Finset.mem_singleton.mp (Finsupp.support_single_subset hn), ?_⟩
    rw [show z₁ = ⟨1, 1⟩ by ext <;> simp [hre_eq, h],
      arg_gaussianInt_int_add_one one_pos, finsupp_sum_mul_single]; simp
  · refine ⟨Finsupp.single 1 (-1), fun n hn ↦
      Finset.mem_singleton.mp (Finsupp.support_single_subset hn), ?_⟩
    rw [show z₁ = ⟨1, -1⟩ by ext <;> simp [hre_eq, h],
      arg_gaussianInt_int_sub_one one_pos, finsupp_sum_mul_single]; simp

private lemma gaussianInt_gcd_reduce {z : GaussianInt} (hz : z ≠ 0) :
    ∃ z₀ : GaussianInt, z₀ ≠ 0 ∧ Nat.Coprime z₀.re.natAbs z₀.im.natAbs ∧
      z₀.norm.natAbs ∣ z.norm.natAbs ∧
      (Complex.arg (z : ℂ) : Real.Angle) = (Complex.arg (z₀ : ℂ) : Real.Angle) := by
  let g : ℕ := Nat.gcd z.re.natAbs z.im.natAbs
  have hg_pos : 0 < g := by
    by_contra hg0; have hg_eq : g = 0 := by omega
    exact hz (by ext <;> simp [Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg_eq).1,
      Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg_eq).2])
  have hg_re : (g : ℤ) ∣ z.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_im : (g : ℤ) ∣ z.im := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  let z₀ : GaussianInt := ⟨z.re / g, z.im / g⟩
  have hz_mul : z = (g : GaussianInt) * z₀ := by
    ext <;> simp [z₀, Int.mul_ediv_cancel' hg_re, Int.mul_ediv_cancel' hg_im]
  have hcop_z₀ : Nat.Coprime z₀.re.natAbs z₀.im.natAbs := by
    have hg_abs : (g : ℤ).natAbs = g := Int.natAbs_natCast g
    have hre : z₀.re.natAbs = z.re.natAbs / g := by
      dsimp only [z₀]; rw [Int.natAbs_ediv_of_dvd hg_re, hg_abs]
    have him : z₀.im.natAbs = z.im.natAbs / g := by
      dsimp only [z₀]; rw [Int.natAbs_ediv_of_dvd hg_im, hg_abs]
    rw [hre, him]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  exact ⟨z₀, fun h0 ↦ hz (by rw [hz_mul, h0, mul_zero]), hcop_z₀,
    by rw [hz_mul, Zsqrtd.norm_mul, Zsqrtd.norm_natCast, Int.natAbs_mul]; exact dvd_mul_left _ _,
    by rw [hz_mul, arg_gaussianInt_pos_nat_mul hg_pos]⟩

private lemma exists_gregory_expansion_coprime_of_norm_natAbs :
    ∀ N : ℕ, ∀ z : GaussianInt, z.norm.natAbs = N → z ≠ 0 →
      Nat.Coprime z.re.natAbs z.im.natAbs →
      ∀ M : ℕ, 1 < M → (∀ q : ℕ, q.Prime → q ∣ z.norm.natAbs → q < 2 * M) →
      ∃ c : ℕ →₀ ℤ, (∀ n ∈ c.support, n ∈ Nat.stormerNumbers ∧ n < M) ∧
        (Complex.arg (z : ℂ) : Real.Angle) =
          ((c.sum fun n k ↦ (k : ℝ) * gregory n : ℝ) : Real.Angle) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro z hN hz hcop M hM hprime_lt
    obtain ⟨k, z₁, hz_rot, hz₁_re, hz₁_norm, hcop_fn⟩ := exists_rotate_pos_re z hz
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hz (by rw [hz_rot, h0, mul_zero])
    have hcop_z₁ : Nat.Coprime z₁.re.natAbs z₁.im.natAbs := hcop_fn hcop
    have harg_z : (Complex.arg (z : ℂ) : Real.Angle) =
        ((((2 * (k : ℤ) : ℤ) : ℝ) * gregory 1 : ℝ) : Real.Angle) +
          (Complex.arg (z₁ : ℂ) : Real.Angle) := by
      have hi_pow_ne : (⟨0, 1⟩ : GaussianInt) ^ k ≠ 0 := pow_ne_zero k (by decide)
      rw [hz_rot, arg_gaussianInt_mul_coe_angle hi_pow_ne hz₁_ne,
        arg_gaussianInt_pow_coe_angle, arg_gaussianInt_i_angle]
      congr 1
      have hcast : ((2 * (k : ℤ) : ℤ) : ℝ) * gregory 1 = ((2 * k : ℕ) : ℝ) * gregory 1 := by
        push_cast; ring
      rw [hcast, Real.Angle.natCast_mul_eq_nsmul, mul_comm 2 k, mul_nsmul']
    by_cases hsmall : z₁.norm ≤ 2
    · obtain ⟨c₁, hc₁_supp, hc₁_arg⟩ := exists_gregory_expansion_small_norm hz₁_re hsmall
      refine ⟨Finsupp.single 1 (2 * (k : ℤ)) + c₁, fun n hn ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
        · have heq : n = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
          subst heq; exact ⟨Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one, hM⟩
        · have heq := hc₁_supp n h
          subst heq; exact ⟨Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one, hM⟩
      · rw [harg_z, hc₁_arg, finsupp_sum_mul_add, finsupp_sum_mul_single, Real.Angle.coe_add]
        simp
    · have him_ne : z₁.im ≠ 0 := by
        intro him0; have ha1 : z₁.re.natAbs = 1 := by simpa [him0] using hcop_z₁
        have : z₁.norm = 1 := by rw [Zsqrtd.norm_def, him0, show z₁.re = 1 by omega]; simp
        omega
      have hnorm_gt2 : 2 < z₁.re ^ 2 + z₁.im ^ 2 := by
        have hdef : z₁.norm = z₁.re ^ 2 + z₁.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
        omega
      obtain ⟨p, x, s, w, hx_pair, hs, hw_ne, hmul, hw_lt⟩ :=
        stormer_gaussian_reduction hz₁_re him_ne hcop_z₁ hnorm_gt2
      obtain ⟨m, hm⟩ := hx_pair.dvd_sq_add_one
      obtain ⟨hcancel, hm_pos, hm_lt_x, _, hp_dvd_z₁⟩ :=
        stormerPair_mul_norm_cancel hx_pair hs hmul hm
      have hp_lt_2M : p < 2 * M :=
        hprime_lt p hx_pair.isPrimeOneModFour.prime (hz₁_norm ▸ hp_dvd_z₁)
      have hx_lt_M : x < M := by have := hx_pair.two_mul_add_one_le; omega
      have hx_mem : x ∈ Nat.stormerNumbers := by
        rw [← conwayGuyStormerSet_eq_stormerNumbers]
        exact mem_conwayGuyStormerSet_of_mem_stormerSet (mem_stormerSet_iff.mpr ⟨p, hx_pair⟩)
      have hw_nat_lt : w.norm.natAbs < N := by
        change w.norm < z₁.norm at hw_lt
        have hw_abs : (w.norm.natAbs : ℤ) = w.norm := GaussianInt.abs_natCast_norm w
        have hz_abs : (z₁.norm.natAbs : ℤ) = z₁.norm := GaussianInt.abs_natCast_norm z₁
        have hz₁_nat : z₁.norm.natAbs = N := by rw [← hN, hz₁_norm]
        omega
      have hw_prime_lt : ∀ q : ℕ, q.Prime → q ∣ w.norm.natAbs → q < 2 * M := by
        intro q hq hqdvd
        rcases hq.dvd_mul.mp (hcancel ▸ dvd_mul_of_dvd_right hqdvd p) with hqz | hqm
        · exact hprime_lt q hq (hz₁_norm ▸ hqz)
        · have := Nat.le_of_dvd hm_pos hqm; omega
      obtain ⟨w₀, hw₀_ne, hw₀_cop, hw₀_dvd, hw₀_arg⟩ := gaussianInt_gcd_reduce hw_ne
      have hw₀_lt_N : w₀.norm.natAbs < N := lt_of_le_of_lt
        (Nat.le_of_dvd (Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hw_ne)) hw₀_dvd)
        hw_nat_lt
      obtain ⟨cw, hcw_supp, hcw_arg⟩ := ih w₀.norm.natAbs hw₀_lt_N w₀ rfl hw₀_ne hw₀_cop M hM
        (fun q hq hqdvd ↦ hw_prime_lt q hq (hqdvd.trans hw₀_dvd))
      refine ⟨Finsupp.single 1 (2 * (k : ℤ)) + cw - Finsupp.single x s, fun n hn ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_sub hn) with hn1 | hnx
        · rcases Finset.mem_union.mp (Finsupp.support_add hn1) with hn_one | hn_cw
          · have heq : n = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hn_one)
            subst heq; exact ⟨Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one, hM⟩
          · exact hcw_supp n hn_cw
        · have heq : n = x := Finset.mem_singleton.mp (Finsupp.support_single_subset hnx)
          subst heq; exact ⟨hx_mem, hx_lt_M⟩
      · have hxs_ne : (⟨(x : ℤ), s⟩ : GaussianInt) ≠ 0 := by
          intro h; have hre := congrArg Zsqrtd.re h; have := hx_pair.one_lt; simp at hre; omega
        have hxs_arg : Complex.arg ((⟨(x : ℤ), s⟩ : GaussianInt) : ℂ) = (s : ℝ) * gregory x := by
          have hx_pos : 0 < x := lt_trans zero_lt_one hx_pair.one_lt
          rcases hs with rfl | rfl
          · simpa using arg_gaussianInt_nat_add_one hx_pos
          · simpa using arg_gaussianInt_nat_sub_one hx_pos
        have hangle_mul : (Complex.arg (z₁ : ℂ) : Real.Angle) +
            ((s : ℝ) * gregory x : Real.Angle) = (Complex.arg (w : ℂ) : Real.Angle) := by
          have hL := arg_gaussianInt_mul_coe_angle hz₁_ne hxs_ne
          rw [hmul, arg_gaussianInt_pos_nat_mul hx_pair.isPrimeOneModFour.prime.pos, hxs_arg]
            at hL
          exact hL.symm
        rw [harg_z, eq_sub_of_add_eq hangle_mul, hw₀_arg, hcw_arg, finsupp_sum_mul_sub,
          finsupp_sum_mul_add, finsupp_sum_mul_single, finsupp_sum_mul_single,
          Real.Angle.coe_sub, Real.Angle.coe_add]
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Nat.cast_one]
        abel_nf

/-- **Prime-bounded Gregory expansion**: for any nonzero `z : GaussianInt` and `M > 1` such that
every prime dividing `z.norm.natAbs` is `< 2 * M`, `arg z` equals a `ℤ`-linear combination of
`gregory n` (`n ∈ Nat.stormerNumbers`, `n < M`) modulo `2 * π`. -/
theorem exists_gregory_expansion_of_gaussianInt_prime_bound {z : GaussianInt} (hz : z ≠ 0)
    {M : ℕ} (hM : 1 < M) (hp : ∀ q : ℕ, q.Prime → q ∣ z.norm.natAbs → q < 2 * M) :
    ∃ c : ℕ →₀ ℤ, (∀ n ∈ c.support, n ∈ Nat.stormerNumbers ∧ n < M) ∧
      (Complex.arg (z : ℂ) : Real.Angle) =
        ((c.sum fun n k ↦ (k : ℝ) * gregory n : ℝ) : Real.Angle) := by
  obtain ⟨z₀, hz₀_ne, hz₀_cop, hz₀_dvd, hz₀_arg⟩ := gaussianInt_gcd_reduce hz
  obtain ⟨c, hc_supp, hc_arg⟩ := exists_gregory_expansion_coprime_of_norm_natAbs
    z₀.norm.natAbs z₀ rfl hz₀_ne hz₀_cop M hM (fun q hq hqdvd ↦ hp q hq (hqdvd.trans hz₀_dvd))
  exact ⟨c, hc_supp, hz₀_arg.trans hc_arg⟩

/-- **Størmer existence for Gaussian integers**: for every `z ≠ 0` in `GaussianInt`,
`(Complex.arg (z : ℂ) : Real.Angle)` equals an integer linear combination of `gregory n` with
`n ∈ Nat.stormerNumbers`. -/
theorem exists_gregory_expansion_of_gaussianInt {z : GaussianInt} (hz : z ≠ 0) :
    ∃ c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      (Complex.arg (z : ℂ) : Real.Angle) =
        ((c.sum fun n k ↦ (k : ℝ) * gregory n : ℝ) : Real.Angle) := by
  have hnorm_pos : 0 < z.norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz)
  obtain ⟨c, hsupp, harg⟩ := exists_gregory_expansion_of_gaussianInt_prime_bound hz
    (M := z.norm.natAbs + 2) (by omega)
    (fun q _ hqdvd ↦ by have := Nat.le_of_dvd hnorm_pos hqdvd; omega)
  exact ⟨c, fun n hn ↦ (hsupp n hn).1, harg⟩

private lemma lift_angle_gregory_expansion {α : ℝ} {c₀ : ℕ →₀ ℤ}
    (harg : (α : Real.Angle) = ((c₀.sum fun n k ↦ (k : ℝ) * gregory n : ℝ) : Real.Angle)) :
    ∃ c : ℕ →₀ ℤ, (∀ n ∈ c.support, n = 1 ∨ n ∈ c₀.support) ∧
      α = c.sum fun n m ↦ (m : ℝ) * gregory n := by
  obtain ⟨k, hk⟩ := coe_angle_eq_iff_exists_int_eight_mul_gregory_one.mp harg
  refine ⟨c₀ + Finsupp.single 1 (8 * k), fun n hn ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_add hn) with h | h
    · exact Or.inr h
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
  · rw [finsupp_sum_mul_add, finsupp_sum_mul_single]
    simp only [Nat.cast_one] at hk ⊢; linarith

private lemma exists_gregory_expansion_of_coprime_gaussianInt {a : ℕ} {b : ℤ}
    (ha : 0 < a) (hz : (⟨a, b⟩ : GaussianInt) ≠ 0)
    (hcop : Nat.Coprime (⟨a, b⟩ : GaussianInt).re.natAbs (⟨a, b⟩ : GaussianInt).im.natAbs) :
    ∃ c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      Real.arctan ((b : ℝ) / a) = c.sum fun n k ↦ (k : ℝ) * gregory n := by
  let z : GaussianInt := ⟨a, b⟩
  have hnorm_pos : 0 < z.norm.natAbs := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr hz)
  obtain ⟨c₀, hsupp, harg⟩ := exists_gregory_expansion_coprime_of_norm_natAbs
    z.norm.natAbs z rfl hz hcop (z.norm.natAbs + 2) (by omega)
    (fun q _ hqdvd ↦ by have := Nat.le_of_dvd hnorm_pos hqdvd; omega)
  rw [show Complex.arg (z : ℂ) = Real.arctan ((b : ℝ) / a) from
    by simpa [z] using arg_gaussianInt_of_re_pos (Int.natCast_pos.mpr ha)] at harg
  obtain ⟨c, hc_supp, hc_sum⟩ := lift_angle_gregory_expansion harg
  refine ⟨c, fun n hn ↦ ?_, hc_sum⟩
  rcases hc_supp n hn with rfl | h
  · exact Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one
  · exact (hsupp n h).1

/-- **Størmer existence in `ℝ` for `arctan (b / a)`**: for `0 < a` and `Nat.Coprime a b.natAbs`,
`Real.arctan (b / a)` is a finite integer linear combination of `gregory n` with
`n ∈ Nat.stormerNumbers`. -/
theorem exists_gregory_expansion_arctan {a : ℕ} {b : ℤ} (ha : 0 < a)
    (hcop : Nat.Coprime a b.natAbs) :
    ∃ c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      Real.arctan ((b : ℝ) / a) = c.sum fun n k ↦ (k : ℝ) * gregory n :=
  exists_gregory_expansion_of_coprime_gaussianInt ha
    (fun h0 ↦ by have hre := congrArg Zsqrtd.re h0; simp at hre; omega) (by simpa using hcop)

/-- **Bounded Størmer expansion for non-Størmer `n > 1`**: if `1 < n` and
`n ∉ Nat.stormerNumbers`, then `gregory n` is an integer linear combination of `gregory m` over
Størmer numbers `m < n`. -/
theorem exists_gregory_expansion_bounded {n : ℕ} (hn : 1 < n) (hnot : n ∉ Nat.stormerNumbers) :
    ∃ c : ℕ →₀ ℤ, (∀ m ∈ c.support, m ∈ Nat.stormerNumbers ∧ m < n) ∧
      gregory n = c.sum fun m k ↦ (k : ℝ) * gregory m := by
  let z : GaussianInt := ⟨n, 1⟩
  have hz : z ≠ 0 := by intro h0; have hre := congrArg Zsqrtd.re h0; simp [z] at hre; omega
  have hp_lt : ∀ q : ℕ, q.Prime → q ∣ z.norm.natAbs → q < 2 * n := by
    intro q hq hqdvd
    rw [gaussianInt_norm_natAbs_eq] at hqdvd
    simp only [z, Int.natAbs_natCast, Int.natAbs_one, one_pow] at hqdvd
    by_contra hge
    exact hnot (Nat.mem_stormerNumbers_iff.mpr
      (Nat.isStormerNumber_iff.mpr ⟨by omega, q, hq, hqdvd, by omega⟩))
  obtain ⟨c₀, hsupp, harg⟩ := exists_gregory_expansion_coprime_of_norm_natAbs
    z.norm.natAbs z rfl hz (by simp [z]) n hn hp_lt
  rw [arg_gaussianInt_nat_add_one (by omega)] at harg
  obtain ⟨c, hc_supp, hc_sum⟩ := lift_angle_gregory_expansion harg
  refine ⟨c, fun m hm ↦ ?_, hc_sum⟩
  rcases hc_supp m hm with rfl | h
  · exact ⟨Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one, hn⟩
  · exact hsupp m h

end ReductionAndExistence

/-! ### Linear Independence and Størmer's Theorem (Theorem 5.1, L561–571) -/

section LinearIndependenceAndStormer

private lemma not_associated_conj_of_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    ¬ Associated (⟨a, b⟩ : GaussianInt) (star (⟨a, b⟩ : GaussianInt)) := by
  rintro ⟨u, hu⟩
  have hnorm_u : (u : GaussianInt).norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  rw [gaussianInt_norm_natAbs_eq] at hnorm_u
  have hre_le : (u : GaussianInt).re.natAbs ≤ 1 := by nlinarith
  have him_le : (u : GaussianInt).im.natAbs ≤ 1 := by nlinarith
  have hu_re : (a : ℤ) * (u : GaussianInt).re - (b : ℤ) * (u : GaussianInt).im = a := by
    simpa [Zsqrtd.re_mul, sub_eq_add_neg] using congrArg Zsqrtd.re hu
  have hu_im : (a : ℤ) * (u : GaussianInt).im + (b : ℤ) * (u : GaussianInt).re = -b := by
    simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hu
  rcases (by omega : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1) with hr | hr | hr <;>
    rcases (by omega : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1) with hi | hi | hi <;>
    rw [hr, hi] at hu_re hu_im <;> omega

private lemma prime_dvd_of_prime_norm_dvd_sq_add_one {π z : GaussianInt} {P : ℕ}
    (hP_prime : P.Prime) (hπ : Prime π) (hπ_norm : π.norm.natAbs = P)
    (hstar_not_assoc : ¬ Associated π (star π)) (hprod : π * star π = (P : GaussianInt))
    (hz_norm : (P : ℤ) ∣ z.norm) (hP_ndvd : ¬ (P : GaussianInt) ∣ z) :
    ∃ q : GaussianInt, (q = π ∨ q = star π) ∧ q ∣ z ∧ ¬ star q ∣ z := by
  have hstar_prime : Prime (star π) :=
    gaussianInt_prime_of_prime_norm (by rw [Zsqrtd.norm_conj, hπ_norm]; exact hP_prime)
  have hnot_both : ¬ (π ∣ z ∧ star π ∣ z) := by
    rintro ⟨⟨w, rfl⟩, hsw⟩
    rcases hstar_prime.dvd_or_dvd hsw with ⟨u, hu⟩ | ⟨w', rfl⟩
    · rcases (hπ.irreducible.isUnit_or_isUnit hu).resolve_left hstar_prime.not_isUnit with
        ⟨u', rfl⟩
      exact hstar_not_assoc (Associated.symm ⟨u', hu.symm⟩)
    · exact hP_ndvd ⟨w', by rw [← hprod]; ring⟩
  have hP_dvd_mul : (P : GaussianInt) ∣ z * star z := by
    rcases hz_norm with ⟨k, hk⟩
    exact ⟨(k : GaussianInt), by rw [← Zsqrtd.norm_eq_mul_conj, hk]; push_cast; rfl⟩
  rcases hπ.dvd_or_dvd (dvd_trans ⟨star π, hprod.symm⟩ hP_dvd_mul) with h1 | h2
  · exact ⟨π, Or.inl rfl, h1, fun hs ↦ hnot_both ⟨h1, hs⟩⟩
  · have hs : star π ∣ z := by
      rcases h2 with ⟨w, hw⟩
      exact ⟨star w, by
        have hst := congrArg star hw; rw [star_star, star_mul, mul_comm] at hst; exact hst⟩
    exact ⟨star π, Or.inr rfl, hs, by rw [star_star]; exact fun h1 ↦ hnot_both ⟨h1, hs⟩⟩

private lemma not_prime_dvd_finset_prod {q : GaussianInt} (hq : Prime q)
    {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) (hf : ∀ i ∈ s, ¬ q ∣ f i) :
    ¬ q ∣ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun hdvd ↦ hq.not_isUnit (isUnit_of_dvd_one (by simpa using hdvd))
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]; intro hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact hf a (Finset.mem_insert_self a s) h1
      · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) h2

private lemma not_prime_dvd_pow {q z : GaussianInt} (hq : Prime q) (k : ℕ) (hnd : ¬ q ∣ z) :
    ¬ q ∣ z ^ k := by
  induction k with
  | zero => exact fun hdvd ↦ hq.not_isUnit (isUnit_of_dvd_one (by simpa using hdvd))
  | succ k ih => rw [pow_succ]; intro hdvd; exact (hq.dvd_mul.mp hdvd).elim ih hnd

private lemma arg_prod_add_one_angle (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (e : ℕ → ℕ) :
    (∏ n ∈ s, (⟨(n : ℤ), 1⟩ : GaussianInt) ^ e n) ≠ 0 ∧
      (Complex.arg ((∏ n ∈ s, (⟨(n : ℤ), 1⟩ : GaussianInt) ^ e n : GaussianInt) : ℂ) :
          Real.Angle) =
        ((∑ n ∈ s, (e n : ℝ) * gregory n : ℝ) : Real.Angle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GaussianInt.toComplex_one, Complex.arg_one]
  | @insert a s ha ih =>
      obtain ⟨ih_ne, ih_arg⟩ := ih (fun n hn ↦ hs n (Finset.mem_insert_of_mem hn))
      have ha_pos := hs a (Finset.mem_insert_self a s)
      have ha_ne : (⟨(a : ℤ), 1⟩ : GaussianInt) ≠ 0 := by
        intro h0; have hre := congrArg Zsqrtd.re h0; simp at hre; omega
      have hapow_ne : (⟨(a : ℤ), 1⟩ : GaussianInt) ^ e a ≠ 0 := pow_ne_zero _ ha_ne
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      refine ⟨mul_ne_zero hapow_ne ih_ne, ?_⟩
      rw [arg_gaussianInt_mul_coe_angle hapow_ne ih_ne, arg_gaussianInt_pow_coe_angle,
        arg_gaussianInt_nat_add_one ha_pos, ih_arg, Real.Angle.coe_add,
        ← Real.Angle.natCast_mul_eq_nsmul]

private lemma star_eq_self_of_arg_coe_angle_zero {z : GaussianInt}
    (harg : (Complex.arg (z : ℂ) : Real.Angle) = 0) : star z = z := by
  have harg0 : Complex.arg (z : ℂ) = 0 := by
    have htoReal : (Complex.arg (z : ℂ) : Real.Angle).toReal = Complex.arg (z : ℂ) :=
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    rw [← htoReal, harg, Real.Angle.toReal_zero]
  have hzim : z.im = 0 := by
    have hcast : ((z.im : ℤ) : ℝ) = 0 := by
      simpa [GaussianInt.intCast_im] using (Complex.arg_eq_zero_iff.mp harg0).2
    exact_mod_cast hcast
  ext <;> simp [hzim]

/-- **Linear independence of Gregory numbers over `Nat.stormerNumbers`**: any finite
`ℤ`-linear combination of `gregory n` (`n ∈ Nat.stormerNumbers`) equal to `0` must be `0`. -/
theorem gregory_linearIndependentOn_stormerNumbers (c : ℕ →₀ ℤ)
    (hc : (c.support : Set ℕ) ⊆ Nat.stormerNumbers)
    (hsum : c.sum (fun n k ↦ (k : ℝ) * gregory n) = 0) : c = 0 := by
  by_contra hc_ne
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
  by_cases hgt1 : ∃ n ∈ c.support, 1 < n
  · let N : ℕ := c.support.max' hne
    have hN_mem : N ∈ c.support := Finset.max'_mem c.support hne
    have hN1 : 1 < N := by
      rcases hgt1 with ⟨n, hn, hn1⟩; exact lt_of_lt_of_le hn1 (Finset.le_max' c.support n hn)
    have hN_stormer : N ∈ stormerSet := by
      rw [stormerSet_eq_stormerNumbers_sdiff_one]; exact ⟨hc hN_mem, hN1.ne'⟩
    let P : ℕ := (N ^ 2 + 1).maxPrimeFac
    have hP_le : 2 * N + 1 ≤ P := (mem_stormerSet_iff_maxPrimeFac.mp hN_stormer).2
    have hP_1mod4 := maxPrimeFac_sq_add_one_isPrimeOneModFour hN1
    have hP_pair : IsStormerPair P N := isStormerPair_iff_half_dvd.mpr
      ⟨hP_1mod4, hN1, by have := hP_1mod4.mod_four; have := hP_1mod4.five_le; omega,
        Nat.maxPrimeFac_dvd⟩
    have hP_prime : P.Prime := hP_1mod4.prime
    obtain ⟨⟨a, b⟩, ⟨ha_pos, hab_lt, hP_sq⟩, _⟩ :=
      fermat_two_squares_unique hP_prime hP_1mod4.mod_four
    dsimp only at ha_pos hab_lt hP_sq
    let π : GaussianInt := ⟨a, b⟩
    have hπ_norm : π.norm.natAbs = P := by
      rw [gaussianInt_norm_natAbs_eq]; simpa [π] using hP_sq.symm
    have hπ_prime : Prime π := gaussianInt_prime_of_prime_norm (hπ_norm ▸ hP_prime)
    have hstar_prime : Prime (star π) :=
      gaussianInt_prime_of_prime_norm (by rw [Zsqrtd.norm_conj, hπ_norm]; exact hP_prime)
    have hstar_not_assoc : ¬ Associated π (star π) := not_associated_conj_of_lt ha_pos hab_lt
    have hπ_prod : π * star π = (P : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      have hPz : π.norm = (P : ℤ) := by
        rw [Zsqrtd.norm_def]
        have : P = a * a + b * b := by simpa [sq] using hP_sq
        zify at this; simp only [π]; linarith
      rw [hPz]; push_cast; rfl
    let sPos := c.support.filter (fun n ↦ 0 < c n)
    let sNeg := c.support.filter (fun n ↦ c n < 0)
    let ZPos : GaussianInt := ∏ n ∈ sPos, (⟨(n : ℤ), 1⟩ : GaussianInt) ^ (c n).natAbs
    let ZNeg : GaussianInt := ∏ n ∈ sNeg, (⟨(n : ℤ), 1⟩ : GaussianInt) ^ (c n).natAbs
    obtain ⟨hZPos_ne, hZPos_arg⟩ := arg_prod_add_one_angle sPos
      (fun n hn ↦ (Nat.mem_stormerNumbers_iff.mp (hc (Finset.mem_filter.mp hn).1)).pos)
      (fun n ↦ (c n).natAbs)
    obtain ⟨hZNeg_ne, hZNeg_arg⟩ := arg_prod_add_one_angle sNeg
      (fun n hn ↦ (Nat.mem_stormerNumbers_iff.mp (hc (Finset.mem_filter.mp hn).1)).pos)
      (fun n ↦ (c n).natAbs)
    have hstarZNeg_ne : star ZNeg ≠ 0 :=
      fun h0 ↦ hZNeg_ne (by have h := congrArg star h0; rwa [star_star, star_zero] at h)
    let Z : GaussianInt := ZPos * star ZNeg
    have hstarZNeg_arg : (Complex.arg ((star ZNeg : GaussianInt) : ℂ) : Real.Angle) =
        -(Complex.arg (ZNeg : ℂ) : Real.Angle) := by
      have hmul := arg_gaussianInt_mul_coe_angle hZNeg_ne hstarZNeg_ne
      have hcast_norm : ((ZNeg.norm : GaussianInt) : ℂ) = ((ZNeg.norm : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      have hnorm_nn : (0 : ℝ) ≤ (ZNeg.norm : ℝ) := by
        exact_mod_cast (GaussianInt.norm_pos.mpr hZNeg_ne).le
      rw [← Zsqrtd.norm_eq_mul_conj, hcast_norm, Complex.arg_ofReal_of_nonneg hnorm_nn,
        Real.Angle.coe_zero] at hmul
      exact eq_neg_of_add_eq_zero_right hmul.symm
    have hsum_split : (∑ n ∈ sPos, ((c n).natAbs : ℝ) * gregory n) -
        (∑ n ∈ sNeg, ((c n).natAbs : ℝ) * gregory n) = 0 := by
      have hpos_eq : ∑ n ∈ sPos, ((c n).natAbs : ℝ) * gregory n =
          ∑ n ∈ sPos, (c n : ℝ) * gregory n := Finset.sum_congr rfl fun n hn ↦ by
        rw [← Int.cast_natCast (c n).natAbs, Int.natAbs_of_nonneg (Finset.mem_filter.mp hn).2.le]
      have hneg_eq : ∑ n ∈ sNeg, ((c n).natAbs : ℝ) * gregory n =
          -(∑ n ∈ sNeg, (c n : ℝ) * gregory n) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun n hn ↦ by
          rw [← Int.cast_natCast (c n).natAbs,
            Int.ofNat_natAbs_of_nonpos (Finset.mem_filter.mp hn).2.le]
          push_cast; ring
      have hsPos_def : sPos = c.support.filter (fun n ↦ 0 < c n) := rfl
      have hsNeg_eq : sNeg = c.support.filter (fun n ↦ ¬ 0 < c n) := by
        ext n; simp only [sNeg, Finset.mem_filter, Finsupp.mem_support_iff, not_lt]
        exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, hlt.le⟩, fun ⟨h, hle⟩ ↦ ⟨h, lt_of_le_of_ne hle h⟩⟩
      have hpart := Finset.sum_filter_add_sum_filter_not c.support (fun n ↦ 0 < c n)
        (fun n ↦ (c n : ℝ) * gregory n)
      rw [← hsPos_def, ← hsNeg_eq] at hpart
      rw [hpos_eq, hneg_eq, sub_neg_eq_add, hpart]; exact hsum
    have hZ_star : star Z = Z := star_eq_self_of_arg_coe_angle_zero (by
      dsimp only [Z]
      rw [arg_gaussianInt_mul_coe_angle hZPos_ne hstarZNeg_ne, hZPos_arg, hstarZNeg_arg,
        hZNeg_arg, ← Real.Angle.coe_neg, ← Real.Angle.coe_add, ← sub_eq_add_neg, hsum_split,
        Real.Angle.coe_zero])
    have hndvd_lt : ∀ n : ℕ, n < N → ∀ q : GaussianInt, (q = π ∨ q = star π) →
        ∀ s : ℤ, (s = 1 ∨ s = -1) → ¬ q ∣ (⟨(n : ℤ), s⟩ : GaussianInt) := by
      intro n hn_lt q hq s hs ⟨w, hw⟩
      have hP_ndvd_n : ¬ P ∣ n ^ 2 + 1 := by
        intro hdvd
        have hsub : P ∣ (N ^ 2 + 1) - (n ^ 2 + 1) := Nat.dvd_sub hP_pair.dvd_sq_add_one hdvd
        have hfac : (N ^ 2 + 1) - (n ^ 2 + 1) = (N - n) * (N + n) := by
          zify [show n ^ 2 + 1 ≤ N ^ 2 + 1 by nlinarith, hn_lt.le]; ring
        rw [hfac] at hsub
        rcases hP_prime.dvd_mul.mp hsub with hd1 | hd2
        · have := Nat.le_of_dvd (by omega) hd1; omega
        · have := Nat.le_of_dvd (by omega) hd2; omega
      have hq_norm : q.norm.natAbs = P := by
        rcases hq with rfl | rfl
        · exact hπ_norm
        · rw [Zsqrtd.norm_conj, hπ_norm]
      have hs_abs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> decide
      have hnat := congrArg Int.natAbs (congrArg Zsqrtd.norm hw)
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hq_norm, gaussianInt_norm_natAbs_eq] at hnat
      simp only [Int.natAbs_natCast, hs_abs, one_pow] at hnat
      exact hP_ndvd_n ⟨w.norm.natAbs, hnat⟩
    have hP_ndvd_Npm : ∀ s : ℤ, s = 1 ∨ s = -1 →
        ¬ (P : GaussianInt) ∣ (⟨(N : ℤ), s⟩ : GaussianInt) := by
      intro s hs ⟨w, hw⟩
      have hdiv : (P : ℤ) ∣ s := ⟨w.im, by simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hw⟩
      have hdiv1 : (P : ℤ) ∣ 1 := by
        rcases hs with rfl | rfl
        · exact hdiv
        · exact dvd_neg.mp hdiv
      have := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hdiv1)
      have := hP_1mod4.five_le; omega
    have hP_dvd_Npm_norm : ∀ s : ℤ, s = 1 ∨ s = -1 →
        (P : ℤ) ∣ (⟨(N : ℤ), s⟩ : GaussianInt).norm := by
      intro s hs
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
      rw [show (⟨(N : ℤ), s⟩ : GaussianInt).norm = (N : ℤ) ^ 2 + 1 by
        rw [Zsqrtd.norm_def]; linear_combination hs2]
      exact_mod_cast hP_pair.dvd_sq_add_one
    have hstarZNeg_eq : star ZNeg =
        ∏ n ∈ sNeg, (⟨(n : ℤ), -1⟩ : GaussianInt) ^ (c n).natAbs := by
      dsimp only [ZNeg]; rw [star_prod]
      exact Finset.prod_congr rfl fun n _ ↦ by rw [star_pow]; congr 1
    have hfinish : ∀ q : GaussianInt, (q = π ∨ q = star π) → q ∣ Z →
        (∀ n ∈ sPos, ¬ star q ∣ (⟨(n : ℤ), 1⟩ : GaussianInt)) →
        (∀ n ∈ sNeg, ¬ star q ∣ (⟨(n : ℤ), -1⟩ : GaussianInt)) → False := by
      intro q hq hq_dvd hsPos_nd hsNeg_nd
      have hsq_eq : star q = π ∨ star q = star π := by
        rcases hq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (star_star π)
      have hsq_prime : Prime (star q) := by
        rcases hsq_eq with h | h <;> rw [h]
        · exact hπ_prime
        · exact hstar_prime
      have hsq_dvd_Z : star q ∣ Z := by
        rw [← hZ_star]; rcases hq_dvd with ⟨w, hw⟩; exact ⟨star w, by rw [hw, star_mul, mul_comm]⟩
      exact (hsq_prime.dvd_mul.mp hsq_dvd_Z).elim
        (not_prime_dvd_finset_prod hsq_prime sPos _
          (fun n hn ↦ not_prime_dvd_pow hsq_prime _ (hsPos_nd n hn)))
        (by
          rw [hstarZNeg_eq]
          exact not_prime_dvd_finset_prod hsq_prime sNeg _
            (fun n hn ↦ not_prime_dvd_pow hsq_prime _ (hsNeg_nd n hn)))
    have hN_nz : c N ≠ 0 := Finsupp.mem_support_iff.mp hN_mem
    rcases lt_or_gt_of_ne hN_nz with hN_neg | hN_pos
    · obtain ⟨q, hq, hq_dvd, hsq_ndvd⟩ := prime_dvd_of_prime_norm_dvd_sq_add_one hP_prime
        hπ_prime hπ_norm hstar_not_assoc hπ_prod (hP_dvd_Npm_norm (-1) (Or.inr rfl))
        (hP_ndvd_Npm (-1) (Or.inr rfl))
      have hsq_mem : star q = π ∨ star q = star π := by
        rcases hq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (star_star π)
      refine hfinish q hq
        (dvd_mul_of_dvd_right ((dvd_pow hq_dvd (Int.natAbs_pos.mpr hN_nz).ne').trans
          (show (⟨(N : ℤ), -1⟩ : GaussianInt) ^ (c N).natAbs ∣ star ZNeg from by
            rw [hstarZNeg_eq]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hN_mem, hN_neg⟩))) ZPos)
        (fun n hn ↦ hndvd_lt n (lt_of_le_of_ne
          (Finset.le_max' c.support n (Finset.mem_filter.mp hn).1)
          (fun h ↦ by have := (Finset.mem_filter.mp hn).2; subst h; omega))
          (star q) hsq_mem 1 (Or.inl rfl))
        (fun n hn ↦ (eq_or_ne n N).elim (fun h ↦ h ▸ hsq_ndvd) (fun hne_N ↦
          hndvd_lt n
            (lt_of_le_of_ne (Finset.le_max' c.support n (Finset.mem_filter.mp hn).1) hne_N)
            (star q) hsq_mem (-1) (Or.inr rfl)))
    · obtain ⟨q, hq, hq_dvd, hsq_ndvd⟩ := prime_dvd_of_prime_norm_dvd_sq_add_one hP_prime
        hπ_prime hπ_norm hstar_not_assoc hπ_prod (hP_dvd_Npm_norm 1 (Or.inl rfl))
        (hP_ndvd_Npm 1 (Or.inl rfl))
      have hsq_mem : star q = π ∨ star q = star π := by
        rcases hq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (star_star π)
      refine hfinish q hq
        (dvd_mul_of_dvd_left ((dvd_pow hq_dvd (Int.natAbs_pos.mpr hN_nz).ne').trans
          (show (⟨(N : ℤ), 1⟩ : GaussianInt) ^ (c N).natAbs ∣ ZPos from
            Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hN_mem, hN_pos⟩))) (star ZNeg))
        (fun n hn ↦ (eq_or_ne n N).elim (fun h ↦ h ▸ hsq_ndvd) (fun hne_N ↦
          hndvd_lt n
            (lt_of_le_of_ne (Finset.le_max' c.support n (Finset.mem_filter.mp hn).1) hne_N)
            (star q) hsq_mem 1 (Or.inl rfl)))
        (fun n hn ↦ hndvd_lt n (lt_of_le_of_ne
          (Finset.le_max' c.support n (Finset.mem_filter.mp hn).1)
          (fun h ↦ by have := (Finset.mem_filter.mp hn).2; subst h; omega))
          (star q) hsq_mem (-1) (Or.inr rfl))
  · have hsub1 : c.support ⊆ {1} := fun n hn ↦ by
      have := (Nat.mem_stormerNumbers_iff.mp (hc hn)).one_le
      have : ¬ 1 < n := fun h ↦ hgt1 ⟨n, hn, h⟩
      exact Finset.mem_singleton.mpr (by omega)
    have hsum1 : (c 1 : ℝ) * gregory 1 = 0 := by
      have hs : c.sum (fun n k ↦ (k : ℝ) * gregory n) = (c 1 : ℝ) * gregory 1 := by
        rw [Finsupp.sum_of_support_subset c hsub1 _ (fun _ _ ↦ by
          simp only [Int.cast_zero, zero_mul]), Finset.sum_singleton]; simp
      rw [← hs, hsum]
    have hc1_z : c 1 = 0 := by
      exact_mod_cast (mul_eq_zero.mp hsum1).resolve_right (gregory_pos_of_pos one_pos).ne'
    obtain ⟨n, hn⟩ := hne
    have hn1 : n = 1 := Finset.mem_singleton.mp (hsub1 hn)
    subst hn1; exact Finsupp.mem_support_iff.mp hn hc1_z

private lemma unique_stormer_expansion {x : ℝ} {c : ℕ →₀ ℤ}
    (hc : (c.support : Set ℕ) ⊆ Nat.stormerNumbers)
    (hx : x = c.sum fun n k ↦ (k : ℝ) * gregory n) :
    ∃! c' : ℕ →₀ ℤ, (c'.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      x = c'.sum fun n k ↦ (k : ℝ) * gregory n := by
  refine ⟨c, ⟨hc, hx⟩, fun c' ⟨hc', hx'⟩ ↦ ?_⟩
  have hdiff_supp : ((c' - c).support : Set ℕ) ⊆ Nat.stormerNumbers := fun n hn ↦
    (Finset.mem_union.mp (Finsupp.support_sub hn)).elim (fun h ↦ hc' h) (fun h ↦ hc h)
  have hdiff_sum : (c' - c).sum (fun n k ↦ (k : ℝ) * gregory n) = 0 := by
    rw [finsupp_sum_mul_sub, ← hx', ← hx, sub_self]
  exact sub_eq_zero.mp (gregory_linearIndependentOn_stormerNumbers (c' - c) hdiff_supp hdiff_sum)

/-- **Størmer's Theorem (Theorem 5.1)**: for coprime positive integers `a, b`, `gregory (a / b)`
admits a unique representation as a finite `ℤ`-linear combination of `gregory n` with
`n ∈ Nat.stormerNumbers`. -/
theorem stormer_theorem {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∃! c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      gregory ((a : ℝ) / b) = c.sum fun n k ↦ (k : ℝ) * gregory n := by
  have hz : (⟨a, (b : ℤ)⟩ : GaussianInt) ≠ 0 := by
    intro h0; have him := congrArg Zsqrtd.im h0; simp at him; omega
  obtain ⟨c, hc, hsum⟩ :=
    exists_gregory_expansion_of_coprime_gaussianInt (b := (b : ℤ)) ha hz (by simpa using hcop)
  rw [gregory_div]
  exact unique_stormer_expansion hc hsum

/-- **Størmer's Theorem over `conwayGuyStormerSet`**: equivalent statement using the Conway–Guy
Størmer set `insert 1 stormerSet`. -/
theorem stormer_theorem_conwayGuy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ∃! c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ conwayGuyStormerSet ∧
      gregory ((a : ℝ) / b) = c.sum fun n k ↦ (k : ℝ) * gregory n := by
  simpa only [conwayGuyStormerSet_eq_stormerNumbers] using stormer_theorem ha hb hcop

/-- **Størmer's Theorem for `Real.arctan (b / a)` (`b : ℤ`)**: for `0 < a` and
`Nat.Coprime a b.natAbs`, `Real.arctan (b / a)` has a unique expansion over
`Nat.stormerNumbers`. -/
theorem stormer_theorem_arctan {a : ℕ} {b : ℤ} (ha : 0 < a) (hcop : Nat.Coprime a b.natAbs) :
    ∃! c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ Nat.stormerNumbers ∧
      Real.arctan ((b : ℝ) / a) = c.sum fun n k ↦ (k : ℝ) * gregory n := by
  obtain ⟨c, hsupp, hsum⟩ := exists_gregory_expansion_arctan ha hcop
  exact unique_stormer_expansion hsupp hsum

/-- `1` is strictly required in the spanning set: `gregory 1` cannot be written as an integer
linear combination of `gregory n` with `n ∈ stormerSet`. -/
theorem not_exists_gregory_one_span_stormerSet :
    ¬ ∃ c : ℕ →₀ ℤ, (c.support : Set ℕ) ⊆ stormerSet ∧
      gregory 1 = c.sum fun n k ↦ (k : ℝ) * gregory n := by
  rintro ⟨c, hsupp, hsum⟩
  let c' : ℕ →₀ ℤ := c - Finsupp.single 1 1
  have hsupp' : (c'.support : Set ℕ) ⊆ Nat.stormerNumbers := fun n hn ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_sub hn) with h | h
    · rw [← conwayGuyStormerSet_eq_stormerNumbers]
      exact mem_conwayGuyStormerSet_of_mem_stormerSet (hsupp h)
    · have hn1 : n = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst hn1; exact Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one
  have hsum' : c'.sum (fun n k ↦ (k : ℝ) * gregory n) = 0 := by
    dsimp only [c']; rw [finsupp_sum_mul_sub, finsupp_sum_mul_single, ← hsum]; simp
  have hc_eq : c = Finsupp.single 1 1 :=
    sub_eq_zero.mp (gregory_linearIndependentOn_stormerNumbers c' hsupp' hsum')
  exact one_not_mem_stormerSet (hsupp (by rw [hc_eq]; simp))

/-- **Uniqueness of prime elimination (L561–571)**: if `p ≡ 1 [MOD 4]` is prime and
`y ∈ stormerSet` satisfies `p ∣ y ^ 2 + 1`, then either `y = stormerFun p` or the prime
associated to `y` is strictly greater than `p`. -/
theorem stormer_uniqueness_prime_factor {p y : ℕ} (hp : IsPrimeOneModFour p)
    (hy : y ∈ stormerSet) (hdvd : p ∣ y ^ 2 + 1) :
    y = stormerFun p ∨ ∃ q : ℕ, IsStormerPair q y ∧ p < q := by
  obtain ⟨q, hq⟩ := mem_stormerSet_iff.mp hy
  by_cases hpq : p = q
  · subst hpq; exact Or.inl hq.stormerFun_eq.symm
  · have hp_le : p ≤ q := by
      rw [stormerPair_prime_eq_maxPrimeFac hq]
      exact Nat.le_maxPrimeFac (Nat.succ_ne_zero _) hp.prime hdvd
    exact Or.inr ⟨q, hq, lt_of_le_of_ne hp_le hpq⟩

/-- Repaired prime-divisor claim from the proof of Theorem 5.1 (L548): if `Nat.Coprime a b`, then
every odd prime divisor `p` of `a ^ 2 + b ^ 2` satisfies `p % 4 = 1`. -/
theorem coprime_sq_add_sq_odd_prime_mod_four {a b p : ℕ} (hcop : Nat.Coprime a b)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ a ^ 2 + b ^ 2) : p % 4 = 1 := by
  have hb_ndvd : ¬ p ∣ b := by
    intro hpb
    have hpa2 : p ∣ a ^ 2 := by
      have hpb2 : p ∣ b ^ 2 := dvd_pow hpb (by decide)
      exact (Nat.dvd_add_left hpb2).mp hdvd
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro hb
    exact hb_ndvd ((ZMod.natCast_eq_zero_iff b p).mp hb)
  have hsum0 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    have hz : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa using hz
  have hsq : ((a : ZMod p) * (b : ZMod p)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, eq_neg_of_add_eq_zero_left hsum0, neg_mul, ← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · exact h1
  · exact absurd ⟨_, hsq⟩ (not_exists_sq_eq_neg_one_of_mod_four_eq_three hp h3)

/-- Erratum witness for the proof of Theorem 5.1 (L548): the claim that *all* prime divisors of
`a ^ 2 + b ^ 2` are congruent to `1 (mod 4)` whenever `gcd(a, b) = 1` omits *odd*, failing at
`a = 1, b = 1` where `2 ∣ 1 ^ 2 + 1 ^ 2`. -/
theorem stormer_theorem_prime_divisors_erratum :
    Nat.Coprime 1 1 ∧ Nat.Prime 2 ∧ 2 ∣ 1 ^ 2 + 1 ^ 2 ∧ 2 % 4 ≠ 1 := by
  exact ⟨by decide, Nat.prime_two, by decide, by decide⟩

/-- Boundary witness for Theorem 5.1 (L540): `gcd(a, b) = 1` allows `a = 0, b = 1` (zero
denominator in `t_{a/b} = arctan (b / a)`, where `Real.arctan (1 / 0) = 0`) and `a = 1, b = 0`
(`arctan (0 / 1) = 0`). -/
theorem stormer_theorem_boundary_witness :
    Nat.Coprime 0 1 ∧ Nat.Coprime 1 0 ∧ Real.arctan ((1 : ℝ) / 0) = 0 := by
  exact ⟨by decide, by decide, by simp⟩

end LinearIndependenceAndStormer

/-! ### Concrete Størmer and Non-Størmer Memberships (L573, Example 5.4 L689) -/

section ConcreteMemberships

/-- `1` is a Størmer number in `Nat.stormerNumbers`. -/
theorem one_mem_stormerNumbers : 1 ∈ Nat.stormerNumbers :=
  Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one

/-- `2` is a Størmer number in `Nat.stormerNumbers`. -/
theorem two_mem_stormerNumbers : 2 ∈ Nat.stormerNumbers :=
  Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_two

/-- `2` belongs to `stormerSet`. -/
theorem two_mem_stormerSet : 2 ∈ stormerSet :=
  mem_stormerSet_iff_stormerFun.mpr ⟨5, isPrimeOneModFour_iff.mpr ⟨by decide, by decide⟩,
    stormerFun_five⟩

/-- `5` belongs to `stormerSet`. -/
theorem five_mem_stormerSet : 5 ∈ stormerSet :=
  mem_stormerSet_iff_stormerFun.mpr ⟨13, isPrimeOneModFour_iff.mpr ⟨by decide, by decide⟩,
    stormerFun_thirteen⟩

/-- `5` belongs to `Nat.stormerNumbers`. -/
theorem five_mem_stormerNumbers : 5 ∈ Nat.stormerNumbers := by
  rw [← conwayGuyStormerSet_eq_stormerNumbers]
  exact mem_conwayGuyStormerSet_of_mem_stormerSet five_mem_stormerSet

private lemma not_mem_stormerNumbers_of_prime_bound {n : ℕ}
    (hbound : ∀ p : ℕ, p.Prime → p ∣ n ^ 2 + 1 → p < 2 * n) : n ∉ Nat.stormerNumbers := by
  rw [Nat.mem_stormerNumbers_iff, Nat.isStormerNumber_iff]
  rintro ⟨_, p, hp, hdvd, hle⟩
  exact absurd (hbound p hp hdvd) (by omega)

private lemma not_mem_conwayGuy_and_stormerSet {n : ℕ} (h : n ∉ Nat.stormerNumbers) :
    n ∉ conwayGuyStormerSet ∧ n ∉ stormerSet := by
  rw [← conwayGuyStormerSet_eq_stormerNumbers] at h
  exact ⟨h, fun hm ↦ h (mem_conwayGuyStormerSet_of_mem_stormerSet hm)⟩

/-- `57` is not a Størmer number (`57 ^ 2 + 1 = 2 * 5 ^ 3 * 13`). -/
theorem not_mem_stormerNumbers_57 : 57 ∉ Nat.stormerNumbers := by
  refine not_mem_stormerNumbers_of_prime_bound fun p hp hdvd ↦ ?_
  rw [show (57 : ℕ) ^ 2 + 1 = 2 * (5 ^ 3 * 13) by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd2 | h1
  · have := Nat.le_of_dvd (by decide) hd2; omega
  · rcases hp.dvd_mul.mp h1 with hd5 | hd13
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd5); omega
    · have := Nat.le_of_dvd (by decide) hd13; omega

/-- `57` does not belong to `stormerSet`. -/
theorem not_mem_stormerSet_57 : 57 ∉ stormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_57).2

/-- `57` does not belong to `conwayGuyStormerSet`. -/
theorem not_mem_conwayGuyStormerSet_57 : 57 ∉ conwayGuyStormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_57).1

/-- `70` is not a Størmer number (`70 ^ 2 + 1 = 13 ^ 2 * 29`, Example 5.4). -/
theorem not_mem_stormerNumbers_70 : 70 ∉ Nat.stormerNumbers := by
  refine not_mem_stormerNumbers_of_prime_bound fun p hp hdvd ↦ ?_
  rw [show (70 : ℕ) ^ 2 + 1 = 13 ^ 2 * 29 by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd13 | hd29
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd13); omega
  · have := Nat.le_of_dvd (by decide) hd29; omega

/-- `70` does not belong to `stormerSet`. -/
theorem not_mem_stormerSet_70 : 70 ∉ stormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_70).2

/-- `70` does not belong to `conwayGuyStormerSet`. -/
theorem not_mem_conwayGuyStormerSet_70 : 70 ∉ conwayGuyStormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_70).1

/-- `239` is not a Størmer number (`239 ^ 2 + 1 = 2 * 13 ^ 4`). -/
theorem not_mem_stormerNumbers_239 : 239 ∉ Nat.stormerNumbers := by
  refine not_mem_stormerNumbers_of_prime_bound fun p hp hdvd ↦ ?_
  rw [show (239 : ℕ) ^ 2 + 1 = 2 * 13 ^ 4 by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd2 | hd13
  · have := Nat.le_of_dvd (by decide) hd2; omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd13); omega

/-- `239` does not belong to `stormerSet`. -/
theorem not_mem_stormerSet_239 : 239 ∉ stormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_239).2

/-- `239` does not belong to `conwayGuyStormerSet`. -/
theorem not_mem_conwayGuyStormerSet_239 : 239 ∉ conwayGuyStormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_239).1

/-- `682` is not a Størmer number (`682 ^ 2 + 1 = 5 ^ 3 * 61 ^ 2`). -/
theorem not_mem_stormerNumbers_682 : 682 ∉ Nat.stormerNumbers := by
  refine not_mem_stormerNumbers_of_prime_bound fun p hp hdvd ↦ ?_
  rw [show (682 : ℕ) ^ 2 + 1 = 5 ^ 3 * 61 ^ 2 by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd5 | hd61
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd5); omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd61); omega

/-- `682` does not belong to `stormerSet`. -/
theorem not_mem_stormerSet_682 : 682 ∉ stormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_682).2

/-- `682` does not belong to `conwayGuyStormerSet`. -/
theorem not_mem_conwayGuyStormerSet_682 : 682 ∉ conwayGuyStormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_682).1

/-- `12943` is not a Størmer number (`12943 ^ 2 + 1 = 2 * 5 ^ 4 * 13 ^ 3 * 61`). -/
theorem not_mem_stormerNumbers_12943 : 12943 ∉ Nat.stormerNumbers := by
  refine not_mem_stormerNumbers_of_prime_bound fun p hp hdvd ↦ ?_
  rw [show (12943 : ℕ) ^ 2 + 1 = 2 * (5 ^ 4 * (13 ^ 3 * 61)) by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd2 | h1
  · have := Nat.le_of_dvd (by decide) hd2; omega
  · rcases hp.dvd_mul.mp h1 with hd5 | h2
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd5); omega
    · rcases hp.dvd_mul.mp h2 with hd13 | hd61
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd13); omega
      · have := Nat.le_of_dvd (by decide) hd61; omega

/-- `12943` does not belong to `stormerSet`. -/
theorem not_mem_stormerSet_12943 : 12943 ∉ stormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_12943).2

/-- `12943` does not belong to `conwayGuyStormerSet`. -/
theorem not_mem_conwayGuyStormerSet_12943 : 12943 ∉ conwayGuyStormerSet :=
  (not_mem_conwayGuy_and_stormerSet not_mem_stormerNumbers_12943).1

end ConcreteMemberships

/-! ### Todd's Theorem B (Theorem 5.2, L641–650) -/

section ToddsTheoremB

/-- Todd's notation `(n) := arctan n` for a natural number `n`. -/
noncomputable def toddVal (n : ℕ) : ℝ :=
  Real.arctan (n : ℝ)

/-- Explicit definition of `toddVal`. -/
theorem toddVal_def : toddVal = fun n : ℕ ↦ Real.arctan (n : ℝ) := by
  rfl

/-- Simplification formula for `toddVal`. -/
@[simp, grind =]
theorem toddVal_apply (n : ℕ) : toddVal n = Real.arctan (n : ℝ) := by
  rfl

/-- `(1) = π / 4`. -/
theorem toddVal_one : toddVal 1 = Real.pi / 4 := by
  simp

/-- Complementary arctangent identity: `toddVal n + gregory n = 2 * gregory 1` for `1 ≤ n`. -/
theorem toddVal_add_gregory {n : ℕ} (hn : 1 ≤ n) :
    toddVal n + gregory n = 2 * gregory 1 := by
  have hinv := Real.arctan_inv_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  rw [toddVal_apply, gregory_apply, gregory_one]; linarith

/-- Predicate stating that `n` is **Todd irreducible**: `1 ≤ n` and `toddVal n` cannot be
expressed as a finite `ℤ`-linear combination of `toddVal m` with `1 ≤ m < n`. -/
def IsToddIrreducible (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ ∃ c : ℕ →₀ ℤ, (∀ m ∈ c.support, 1 ≤ m ∧ m < n) ∧
    toddVal n = c.sum fun m k ↦ (k : ℝ) * toddVal m

/-- Explicit definition of `IsToddIrreducible`. -/
theorem isToddIrreducible_def :
    IsToddIrreducible = fun n : ℕ ↦
      1 ≤ n ∧ ¬ ∃ c : ℕ →₀ ℤ, (∀ m ∈ c.support, 1 ≤ m ∧ m < n) ∧
        toddVal n = c.sum fun m k ↦ (k : ℝ) * toddVal m := by
  rfl

/-- Equivalence characterization of `IsToddIrreducible`. -/
@[grind =]
theorem isToddIrreducible_iff {n : ℕ} :
    IsToddIrreducible n ↔
      1 ≤ n ∧ ¬ ∃ c : ℕ →₀ ℤ, (∀ m ∈ c.support, 1 ≤ m ∧ m < n) ∧
        toddVal n = c.sum fun m k ↦ (k : ℝ) * toddVal m := by
  rfl

/-- Todd's example (L650): `(3) = 3(1) - (2)`. -/
theorem todd_example_three : toddVal 3 = 3 * toddVal 1 - toddVal 2 := by
  have h1 := toddVal_add_gregory (by omega : 1 ≤ 1)
  have h2 := toddVal_add_gregory (by omega : 1 ≤ 2)
  have h3 := toddVal_add_gregory (by omega : 1 ≤ 3)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  linarith [gregory_three]

/-- Erratum witness for L641–645 omitting `n_j < n`: the Størmer number `2` satisfies
`(2) = 3(1) - (3)`. -/
theorem todd_erratum_two_eq : toddVal 2 = 3 * toddVal 1 - toddVal 3 := by
  linarith [todd_example_three]

/-- Without the bound `m < n`, even the Størmer number `2` can be expressed as a finite
`ℤ`-linear combination of `toddVal m` with `1 ≤ m` and `m ≠ 2`. -/
theorem todd_erratum_two_reducible :
    2 ∈ stormerSet ∧ 2 ∈ Nat.stormerNumbers ∧
      ∃ c : ℕ →₀ ℤ, (∀ m ∈ c.support, 1 ≤ m ∧ m ≠ 2) ∧
        toddVal 2 = c.sum fun m k ↦ (k : ℝ) * toddVal m := by
  refine ⟨two_mem_stormerSet, two_mem_stormerNumbers,
    Finsupp.single 1 3 - Finsupp.single 3 1, fun m hm ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (Finsupp.support_sub hm) with h | h
    · have hm1 : m = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst hm1; exact ⟨le_rfl, by decide⟩
    · have hm3 : m = 3 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      subst hm3; exact ⟨by decide, by decide⟩
  · rw [finsupp_sum_mul_sub, finsupp_sum_mul_single, finsupp_sum_mul_single]
    simp only [Int.cast_ofNat, Int.cast_one, one_mul]
    exact todd_erratum_two_eq

private lemma sum_toddVal_eq_of_support_one_le (c : ℕ →₀ ℤ)
    (hc : ∀ m ∈ c.support, 1 ≤ m) :
    c.sum (fun m k ↦ (k : ℝ) * toddVal m) =
      2 * ((c.sum fun _ k ↦ k : ℤ) : ℝ) * gregory 1 -
        c.sum (fun m k ↦ (k : ℝ) * gregory m) := by
  have hterm : c.sum (fun m k ↦ (k : ℝ) * toddVal m) =
      ∑ m ∈ c.support, ((c m : ℝ) * (2 * gregory 1) - (c m : ℝ) * gregory m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    linear_combination (c m : ℝ) * toddVal_add_gregory (hc m hm)
  rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [Finsupp.sum, Int.cast_sum]; ring

private lemma exists_bounded_stormer_expansion_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ e : ℕ →₀ ℤ, (∀ k ∈ e.support, k ∈ Nat.stormerNumbers ∧ k ≤ m) ∧
      gregory m = e.sum fun k j ↦ (j : ℝ) * gregory k := by
  by_cases hm_mem : m ∈ Nat.stormerNumbers
  · refine ⟨Finsupp.single m 1, fun k hk ↦ ?_, by rw [finsupp_sum_mul_single]; simp⟩
    have hkm : k = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
    subst hkm; exact ⟨hm_mem, le_rfl⟩
  · have hm1 : 1 < m := (eq_or_lt_of_le hm).resolve_left
      (fun h ↦ hm_mem (h ▸ one_mem_stormerNumbers))
    obtain ⟨e, he_supp, he_sum⟩ := exists_gregory_expansion_bounded hm1 hm_mem
    exact ⟨e, fun k hk ↦ ⟨(he_supp k hk).1, (he_supp k hk).2.le⟩, he_sum⟩

/-- **Todd's Theorem B (Theorem 5.2, L646–649)**: for `1 ≤ n`, `n` is Todd irreducible if and
only if `n` belongs to `Nat.stormerNumbers`. -/
theorem isToddIrreducible_iff_mem_stormerNumbers {n : ℕ} (hn : 1 ≤ n) :
    IsToddIrreducible n ↔ n ∈ Nat.stormerNumbers := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · refine iff_of_true (isToddIrreducible_iff.mpr ⟨le_rfl, ?_⟩) one_mem_stormerNumbers
    rintro ⟨c, hc_supp, hc_sum⟩
    have hc0 : c = 0 := Finsupp.support_eq_empty.mp
      (Finset.eq_empty_of_forall_notMem fun m hm ↦ by have := hc_supp m hm; omega)
    rw [hc0, Finsupp.sum_zero_index, toddVal_one] at hc_sum; linarith [Real.pi_pos]
  · constructor
    · intro hirr; by_contra hnot
      obtain ⟨c₀, hc₀_supp, hc₀_sum⟩ := exists_gregory_expansion_bounded hn1 hnot
      let S : ℤ := c₀.sum fun _ k ↦ k
      let c : ℕ →₀ ℤ := Finsupp.single 1 (2 - 2 * S) + c₀
      have hc_supp : ∀ m ∈ c.support, 1 ≤ m ∧ m < n := fun m hm ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hm) with h | h
        · have hm1 : m = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
          subst hm1; exact ⟨le_rfl, hn1⟩
        · exact ⟨(Nat.mem_stormerNumbers_iff.mp (hc₀_supp m h).1).one_le, (hc₀_supp m h).2⟩
      have hc_sum : toddVal n = c.sum fun m k ↦ (k : ℝ) * toddVal m := by
        dsimp only [c]
        rw [finsupp_sum_mul_add, finsupp_sum_mul_single,
          sum_toddVal_eq_of_support_one_le c₀
            (fun m hm ↦ (Nat.mem_stormerNumbers_iff.mp (hc₀_supp m hm).1).one_le),
          show toddVal 1 = gregory 1 by rw [toddVal_one, gregory_one],
          Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        have hadd := toddVal_add_gregory hn
        dsimp only [S]; linarith
      exact (isToddIrreducible_iff.mp hirr).2 ⟨c, hc_supp, hc_sum⟩
    · intro hn_mem; rw [isToddIrreducible_iff]; refine ⟨hn, ?_⟩
      rintro ⟨c, hc_supp, hc_sum⟩
      let S : ℤ := c.sum fun _ k ↦ k
      have hg_n : gregory n =
          ((2 - 2 * S : ℤ) : ℝ) * gregory 1 + c.sum fun m k ↦ (k : ℝ) * gregory m := by
        have h1 := toddVal_add_gregory hn
        have h2 := sum_toddVal_eq_of_support_one_le c (fun m hm ↦ (hc_supp m hm).1)
        rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; dsimp only [S]; linarith
      let e : ℕ → ℕ →₀ ℤ := fun m ↦
        if hm : 1 ≤ m then Classical.choose (exists_bounded_stormer_expansion_le hm) else 0
      have he_spec : ∀ m ∈ c.support,
          (∀ k ∈ (e m).support, k ∈ Nat.stormerNumbers ∧ k < n) ∧
            gregory m = (e m).sum fun k j ↦ (j : ℝ) * gregory k := by
        intro m hm
        have hm1 : 1 ≤ m := (hc_supp m hm).1
        have hspec := Classical.choose_spec (exists_bounded_stormer_expansion_le hm1)
        have he_eq : e m = Classical.choose (exists_bounded_stormer_expansion_le hm1) := by
          dsimp only [e]; exact dite_eq_left hm1
        rw [he_eq]
        exact ⟨fun k hk ↦ ⟨(hspec.1 k hk).1, lt_of_le_of_lt (hspec.1 k hk).2 (hc_supp m hm).2⟩,
          hspec.2⟩
      let c' : ℕ →₀ ℤ := Finsupp.single 1 (2 - 2 * S) + ∑ m ∈ c.support, (c m) • e m
      have hc'_supp : ∀ k ∈ c'.support, k ∈ Nat.stormerNumbers ∧ k < n := by
        intro k hk
        rcases Finset.mem_union.mp (Finsupp.support_add hk) with h1 | hsum
        · have hk1 : k = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
          subst hk1; exact ⟨one_mem_stormerNumbers, hn1⟩
        · obtain ⟨m, hm, hkm⟩ := exists_mem_support_of_mem_support_finset_sum c.support
            (fun m ↦ (c m) • e m) hsum
          exact (he_spec m hm).1 k (Finsupp.support_smul hkm)
      have hc'_sum : gregory n = c'.sum fun k j ↦ (j : ℝ) * gregory k := by
        dsimp only [c']
        rw [finsupp_sum_mul_add, finsupp_sum_mul_single, finsupp_sum_mul_finset_sum]
        have hsum_eq : ∑ m ∈ c.support, ((c m) • e m).sum (fun k j ↦ (j : ℝ) * gregory k) =
            c.sum fun m k ↦ (k : ℝ) * gregory m := Finset.sum_congr rfl fun m hm ↦ by
          rw [finsupp_sum_mul_smul, ← (he_spec m hm).2]
        simp only [Nat.cast_one] at hg_n ⊢; rw [hsum_eq, ← hg_n]
      let d : ℕ →₀ ℤ := c' - Finsupp.single n 1
      have hd_supp : (d.support : Set ℕ) ⊆ Nat.stormerNumbers := fun k hk ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_sub hk) with h | h
        · exact (hc'_supp k h).1
        · have hkn : k = n := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
          subst hkn; exact hn_mem
      have hd_sum : d.sum (fun k j ↦ (j : ℝ) * gregory k) = 0 := by
        dsimp only [d]; rw [finsupp_sum_mul_sub, finsupp_sum_mul_single, ← hc'_sum]; simp
      have hc'_eq : c' = Finsupp.single n 1 :=
        sub_eq_zero.mp (gregory_linearIndependentOn_stormerNumbers d hd_supp hd_sum)
      exact (hc'_supp n (by rw [hc'_eq]; simp)).2.ne rfl

/-- **Todd's Theorem B over `conwayGuyStormerSet`**: for `1 ≤ n`, `n` is Todd irreducible if and
only if `n ∈ conwayGuyStormerSet`. -/
theorem isToddIrreducible_iff_mem_conwayGuyStormerSet {n : ℕ} (hn : 1 ≤ n) :
    IsToddIrreducible n ↔ n ∈ conwayGuyStormerSet := by
  simpa only [conwayGuyStormerSet_eq_stormerNumbers] using
    isToddIrreducible_iff_mem_stormerNumbers hn

end ToddsTheoremB

/-! ### Todd's Theorem A (Theorem 5.3, L652–655) and Counterexamples -/

section ToddsTheoremA

/-- **Todd's Theorem A (repaired Theorem 5.3)**: for `1 ≤ n`, `n` is NOT a Størmer number if and
only if every prime divisor `p` of `n ^ 2 + 1` divides `m ^ 2 + 1` for some `1 ≤ m < n`. -/
theorem not_isStormerNumber_iff_prime_dvd_occurs_lt {n : ℕ} (hn : 1 ≤ n) :
    ¬ Nat.IsStormerNumber n ↔
      ∀ p : ℕ, p.Prime → p ∣ n ^ 2 + 1 → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ p ∣ m ^ 2 + 1 := by
  constructor
  · intro hnot p hp hdvd
    have hn1 : 1 < n := (eq_or_lt_of_le hn).resolve_left
      (fun h ↦ hnot (h ▸ Nat.isStormerNumber_one))
    have hp_lt : p < 2 * n := by
      by_contra hge; exact hnot (Nat.isStormerNumber_iff.mpr ⟨hn, p, hp, hdvd, by omega⟩)
    by_cases hp2 : p = 2
    · subst hp2; exact ⟨1, le_rfl, hn1, by decide⟩
    · have hm_pair := stormerFun_spec (odd_prime_dvd_sq_add_one_isPrimeOneModFour hp hp2 hdvd)
      have h2m := hm_pair.two_mul_add_one_le
      exact ⟨stormerFun p, hm_pair.one_lt.le, by omega, hm_pair.dvd_sq_add_one⟩
  · intro hocc hst
    rcases eq_or_lt_of_le hn with rfl | hn1
    · obtain ⟨m, hm1, hm_lt, _⟩ := hocc 2 Nat.prime_two dvd_rfl; omega
    · let p := (n ^ 2 + 1).maxPrimeFac
      have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt (by nlinarith)
      have hp_dvd : p ∣ n ^ 2 + 1 := Nat.maxPrimeFac_dvd
      have h2n_le : 2 * n ≤ p := (Nat.isStormerNumber_iff_two_mul_le_maxPrimeFac.mp hst).2
      have hp14 := odd_prime_dvd_sq_add_one_isPrimeOneModFour hp_prime (by omega) hp_dvd
      have hmod4 : p % 4 = 1 := hp14.mod_four; have h5 : 5 ≤ p := hp14.five_le
      have hn_pair : IsStormerPair p n :=
        isStormerPair_iff_half_dvd.mpr ⟨hp14, hn1, by omega, hp_dvd⟩
      obtain ⟨m, hm1, hmn, hm_dvd⟩ := hocc p hp_prime hp_dvd
      rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
      · have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hm_dvd; omega
      · have hm_pair : IsStormerPair p m :=
          isStormerPair_iff_half_dvd.mpr ⟨hp14, hm_gt1, by omega, hm_dvd⟩
        have hmeq : m = n := (existsUnique_stormerPair hp14).unique hm_pair hn_pair
        omega

/-- **Todd's Theorem A (positive formulation)**: for `1 ≤ n`, `n` is a Størmer number if and
only if `n ^ 2 + 1` has a prime divisor `p` dividing no `m ^ 2 + 1` with `1 ≤ m < n`. -/
theorem isStormerNumber_iff_exists_prime_dvd_not_lt {n : ℕ} (hn : 1 ≤ n) :
    Nat.IsStormerNumber n ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ m ^ 2 + 1 := by
  have h := not_iff_not.mpr (not_isStormerNumber_iff_prime_dvd_occurs_lt hn)
  rw [not_not] at h; push Not at h; exact h

/-- Counterexample to the inverted statement of Theorem 5.3 at `n = 1`. -/
theorem todd_theorem_a_erratum_one :
    Nat.IsStormerNumber 1 ∧
      ¬ (∀ p : ℕ, p.Prime → p ∣ 1 ^ 2 + 1 → ∃ m : ℕ, 1 ≤ m ∧ m < 1 ∧ p ∣ m ^ 2 + 1) := by
  refine ⟨Nat.isStormerNumber_one, fun h ↦ ?_⟩
  obtain ⟨m, hm1, hm_lt, _⟩ := h 2 Nat.prime_two dvd_rfl; omega

/-- Counterexample to the inverted statement of Theorem 5.3 at `n = 2`. -/
theorem todd_theorem_a_erratum_two :
    Nat.IsStormerNumber 2 ∧
      ¬ (∀ p : ℕ, p.Prime → p ∣ 2 ^ 2 + 1 → ∃ m : ℕ, 1 ≤ m ∧ m < 2 ∧ p ∣ m ^ 2 + 1) := by
  refine ⟨Nat.isStormerNumber_two, fun h ↦ ?_⟩
  obtain ⟨m, hm1, hm_lt, hdvd⟩ := h 5 (by decide) (by decide)
  have hm_eq : m = 1 := by omega
  subst hm_eq; norm_num at hdvd

/-- Counterexample to the inverted statement of Theorem 5.3 at `n = 3`. -/
theorem todd_theorem_a_erratum_three :
    ¬ Nat.IsStormerNumber 3 ∧
      ∀ p : ℕ, p.Prime → p ∣ 3 ^ 2 + 1 → ∃ m : ℕ, 1 ≤ m ∧ m < 3 ∧ p ∣ m ^ 2 + 1 := by
  refine ⟨Nat.not_isStormerNumber_three, fun p hp hdvd ↦ ?_⟩
  rw [show (3 : ℕ) ^ 2 + 1 = 2 * 5 by norm_num] at hdvd
  rcases hp.dvd_mul.mp hdvd with hd2 | hd5
  · rcases (Nat.dvd_prime (by decide)).mp hd2 with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact ⟨1, le_rfl, by decide, by decide⟩
  · rcases (Nat.dvd_prime (by decide)).mp hd5 with rfl | rfl
    · exact absurd rfl hp.ne_one
    · exact ⟨2, by decide, by decide, by decide⟩

end ToddsTheoremA

end Papers.arxiv_2511_03030
