module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.Averages
public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Ramanujan-Sum Expansion of the Selberg Prime Majorant

This module constructs the integer-periodic Ramanujan sums $c_q(n)$ and the Selberg-sieve prime
majorant $\tilde{\Lambda}_R(n)$, establishing its prime lower bound, squarefree Ramanujan
expansion, and coefficient estimates under standard Lean axioms.

## Main declarations

* `ramZ`: real-valued Ramanujan sum $c_q(n)$ extended periodically to $n \in \mathbb{Z}$.
* `selbergMajorant`: Selberg-sieve prime majorant $\tilde{\Lambda}_R : \mathbb{Z} \to \mathbb{R}$.
* `selbergCoeff`: squarefree Ramanujan expansion coefficients $c_q$ of $\tilde{\Lambda}_R$.
* `selbergMajorant_eq_sum_ramZ`: exact expansion
  $\tilde{\Lambda}_R(n) = \sum_{q \le R^2} c_q c_q(n)$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 4: `ramZ`, `selbergMajorant`,
`selbergCoeff`,
`selbergMajorant_eq_sum_ramZ`, `abs_selbergCoeff_le`, `abs_selbergCoeff_le_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### 1. Integer Ramanujan Sums and Multiplicativity -/

/-- Real-valued Ramanujan sum $c_q(n)$ extended to $n \in \mathbb{Z}$ via $|n|$. -/
noncomputable def ramZ (q : ℕ) (n : ℤ) : ℝ :=
  (Nat.ramanujanSum q n.natAbs : ℝ)

/-- Definitional equality for `ramZ`. -/
theorem ramZ_def (q : ℕ) (n : ℤ) : ramZ q n = (Nat.ramanujanSum q n.natAbs : ℝ) := by
  rfl

/-- Coprime residue representatives in $\{1, \dots, q\}$. -/
def coprimeIcc (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (·.Coprime q)

/-- Definitional equality for `coprimeIcc`. -/
theorem coprimeIcc_def (q : ℕ) : coprimeIcc q = (Finset.Icc 1 q).filter (·.Coprime q) := by
  rfl

/-- Membership characterization for `coprimeIcc`. -/
@[simp, grind =]
theorem mem_coprimeIcc {q a : ℕ} : a ∈ coprimeIcc q ↔ 1 ≤ a ∧ a ≤ q ∧ a.Coprime q := by
  rw [coprimeIcc_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Evaluation of `ramZ` at modulus $q = 1$. -/
@[simp]
theorem ramZ_one (n : ℤ) : ramZ 1 n = 1 := by
  simp [ramZ]

private lemma ramZ_eq_of_gcd_eq {q r₁ r₂ : ℕ} (h : q.gcd r₁ = q.gcd r₂) :
    Nat.ramanujanSum q r₁ = Nat.ramanujanSum q r₂ := by
  rw [Nat.ramanujanSum_def, Nat.ramanujanSum_def, h]

private lemma gcd_natAbs_add_of_dvd {q : ℕ} {n m : ℤ} (hm : (q : ℤ) ∣ m) :
    q.gcd (n + m).natAbs = q.gcd n.natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    rw [← Int.ofNat_dvd_left]
    have hdn : (q.gcd (n + m).natAbs : ℤ) ∣ n + m :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hdm : (q.gcd (n + m).natAbs : ℤ) ∣ m :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) hm
    exact (dvd_add_left hdm).mp hdn
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    rw [← Int.ofNat_dvd_left]
    have hdn : (q.gcd n.natAbs : ℤ) ∣ n :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
    have hdm : (q.gcd n.natAbs : ℤ) ∣ m :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) hm
    exact dvd_add hdn hdm

/-- Periodicity of `ramZ q` under integer shifts divisible by $q$. -/
theorem ramZ_add_of_dvd {q : ℕ} {n m : ℤ} (hm : (q : ℤ) ∣ m) :
    ramZ q (n + m) = ramZ q n := by
  simp only [ramZ]
  rw [ramZ_eq_of_gcd_eq (gcd_natAbs_add_of_dvd hm)]

/-- Cardinality of `coprimeIcc q` equals Euler's totient $\varphi(q)$ for $q \ge 1$. -/
theorem card_coprimeIcc {q : ℕ} (hq : 1 ≤ q) :
    (coprimeIcc q).card = q.totient := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [coprimeIcc]
  · rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [coprimeIcc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, haq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨haq, hcop⟩ ↦ ⟨⟨?_, haq.le⟩, hcop⟩⟩
    · rcases eq_or_lt_of_le haq with rfl | hlt
      · exfalso
        rw [Nat.coprime_self] at hcop
        omega
      · exact hlt
    · rcases eq_or_ne a 0 with rfl | ha0
      · exfalso
        rw [Nat.coprime_zero_right] at hcop
        omega
      · omega

/-- Exponential-sum representation $c_q(n) = \sum_{(a,q)=1} e(an/q)$ for $q \ge 1$ and
$n \in \mathbb{Z}$. -/
theorem ramZ_coe_complex_eq_sum_stdExp {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    (ramZ q n : ℂ) =
      ∑ a ∈ coprimeIcc q, CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ)) := by
  let k : ℤ := n.natAbs
  let m : ℤ := k * (q : ℤ)
  have hm_dvd : (q : ℤ) ∣ m := ⟨k, mul_comm _ _⟩
  have hnonneg : 0 ≤ n + m := by
    have h1 : k ≤ m := by
      calc k = k * 1 := (mul_one k).symm
        _ ≤ k * (q : ℤ) := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by positivity)
    have h2 : -n ≤ k := by dsimp [k]; omega
    linarith
  let r : ℕ := (n + m).toNat
  have hr_cast : (r : ℤ) = n + m := Int.toNat_of_nonneg hnonneg
  have hram : ramZ q n = (Nat.ramanujanSum q r : ℝ) := by
    rw [← ramZ_add_of_dvd hm_dvd]
    simp [ramZ, ← hr_cast]
  rw [hram, Complex.ofReal_intCast, ← Complex.ramanujanExpSum_eq_ramanujanSum,
    Complex.ramanujanExpSum_def, ← coprimeIcc_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.exp_nat_mul]
  have hexp : ((a * r : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) =
      2 * ↑Real.pi * Complex.I * (((a : ℝ) * (r : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, ← CircleMethod.stdExp_def]
  have hshift : (a : ℝ) * (r : ℝ) / (q : ℝ) =
      (a : ℝ) * (n : ℝ) / (q : ℝ) + ((a : ℤ) * k : ℤ) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrc : (r : ℝ) = (n : ℝ) + (k : ℝ) * (q : ℝ) := by
      have h1 : ((r : ℤ) : ℝ) = ((n + k * (q : ℤ) : ℤ) : ℝ) := congrArg Int.cast hr_cast
      simpa using h1
    rw [hrc]
    simp only [Int.cast_mul, Int.cast_natCast]
    field_simp [hq0]
  rw [hshift, CircleMethod.stdExp_add_intCast]

/-- Trivial upper bound $|c_q(n)| \le \varphi(q)$ for $q \ge 1$. -/
theorem abs_ramZ_le_totient {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    |ramZ q n| ≤ (q.totient : ℝ) := by
  have h := congrArg Norm.norm (ramZ_coe_complex_eq_sum_stdExp hq n)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  rw [h]
  calc ‖∑ a ∈ coprimeIcc q, CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))‖
      ≤ ∑ a ∈ coprimeIcc q, ‖CircleMethod.stdExp ((a : ℝ) * (n : ℝ) / (q : ℝ))‖ :=
        norm_sum_le _ _
    _ = (coprimeIcc q).card := by simp [CircleMethod.norm_stdExp]
    _ = (q.totient : ℝ) := by rw [card_coprimeIcc hq]

private lemma ramZ_of_coprime {q : ℕ} {n : ℤ} (hcop : Nat.Coprime q n.natAbs) :
    ramZ q n = (μ q : ℝ) := by
  simp [ramZ, Nat.ramanujanSum_def, hcop.gcd_eq_one]

private def dvdIdArith (r : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if m = 0 then 0 else if m ∣ r then (m : ℤ) else 0, by simp⟩

private lemma isMultiplicative_dvdIdArith (r : ℕ) :
    (dvdIdArith r).IsMultiplicative := by
  refine ⟨by simp [dvdIdArith], ?_⟩
  intro m n hcop
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [dvdIdArith]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [dvdIdArith]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
  have hdvd : m * n ∣ r ↔ m ∣ r ∧ n ∣ r :=
    ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right m n) h, dvd_trans (dvd_mul_left n m) h⟩,
      fun ⟨hm, hn⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd hm hn⟩
  simp only [dvdIdArith, ArithmeticFunction.coe_mk, hm0, hn0, hmn0, ↓reduceIte, hdvd]
  by_cases hm : m ∣ r <;> by_cases hn : n ∣ r <;> simp [hm, hn, Nat.cast_mul]

private lemma ramanujanSum_eq_dvdIdArith_mul_moebius (m r : ℕ) :
    Nat.ramanujanSum m r =
      ((dvdIdArith r * (μ : ArithmeticFunction ℤ)) : ArithmeticFunction ℤ) m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.ramanujanSum_zero_left]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y ↦ dvdIdArith r x * μ y), Nat.ramanujanSum_def]
  simp only [dvdIdArith, ArithmeticFunction.coe_mk]
  have hsub : (m.gcd r).divisors ⊆ m.divisors :=
    Nat.divisors_subset_of_dvd hm0 (Nat.gcd_dvd_left m r)
  have h1 : ∑ d ∈ (m.gcd r).divisors, (d : ℤ) * μ (m / d) =
      ∑ d ∈ (m.gcd r).divisors,
        (if d = 0 then (0 : ℤ) else if d ∣ r then (d : ℤ) else 0) * μ (m / d) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hdr : d ∣ r := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_right m r)
    simp [hd0, hdr]
  rw [h1]
  refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hndvd : ¬ d ∣ r := fun hdr ↦
    hnot (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd) hdr, Nat.gcd_ne_zero_left hm0⟩)
  simp [hd0, hndvd]

private lemma ramZ_mul {a b : ℕ} (hcop : Nat.Coprime a b) (n : ℤ) :
    ramZ (a * b) n = ramZ a n * ramZ b n := by
  have hmul : (dvdIdArith n.natAbs * (μ : ArithmeticFunction ℤ)).IsMultiplicative :=
    (isMultiplicative_dvdIdArith n.natAbs).mul ArithmeticFunction.isMultiplicative_moebius
  simp only [ramZ, ramanujanSum_eq_dvdIdArith_mul_moebius]
  exact_mod_cast hmul.2 hcop

private lemma ramZ_prime {p : ℕ} (hp : p.Prime) (n : ℤ) :
    ramZ p n = if p ∣ n.natAbs then (p : ℝ) - 1 else -1 := by
  by_cases hdvd : p ∣ n.natAbs
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    simp only [ramZ, Nat.ramanujanSum_def, Nat.gcd_eq_left hdvd, hp.divisors,
      Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
      ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    rw [ramZ_of_coprime (hp.coprime_iff_not_dvd.mpr hdvd),
      ArithmeticFunction.moebius_apply_prime hp]
    norm_num

private noncomputable def psi2 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)

private lemma psi2_one : psi2 1 = 1 := by simp [psi2]

private lemma psi2_prime {p : ℕ} (hp : p.Prime) : psi2 p = (p : ℝ) - 2 := by
  simp [psi2, hp.primeFactors]

private lemma psi2_mul {a b : ℕ} (hcop : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    psi2 (a * b) = psi2 a * psi2 b := by
  simp only [psi2, Nat.primeFactors_mul ha hb]
  exact Finset.prod_union hcop.disjoint_primeFactors

private lemma psi2_nonneg (d : ℕ) : 0 ≤ psi2 d := by
  refine Finset.prod_nonneg fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  linarith

private lemma psi2_le_totient {d : ℕ} (hd : Squarefree d) : psi2 d ≤ (d.totient : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd_prod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have hdiv := Nat.div_totient_eq_prod_primeFactors hd0
  rw [Finset.prod_div_distrib, hd_prod] at hdiv
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have htot_ne : (d.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)).ne'
  have hp_ne : (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [div_eq_div_iff htot_ne hp_ne] at hdiv
  have htot_eq : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) :=
    mul_left_cancel₀ hd_ne (by linarith)
  rw [htot_eq, psi2]
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ by linarith)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  linarith

private lemma ramZ_prime_sq {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (ramZ p n) ^ 2 = ∑ d ∈ p.divisors, ((p / d).totient : ℝ) * psi2 d * ramZ d n := by
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.div_one, Nat.div_self hp.pos,
    Nat.totient_prime hp, Nat.totient_one, psi2_one, psi2_prime hp, ramZ_one, ramZ_prime hp]
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp.one_le
  rw [hp1]
  split_ifs <;> ring

private lemma ramZ_sq_of_squarefree {g : ℕ} (hg : Squarefree g) (n : ℤ) :
    (ramZ g n) ^ 2 = ∑ d ∈ g.divisors, ((g / d).totient : ℝ) * psi2 d * ramZ d n := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rcases eq_or_ne g 1 with rfl | hg1
    · simp [psi2_one, ramZ_one]
    have hg0 : g ≠ 0 := hg.ne_zero
    have hg2 : 2 ≤ g := by omega
    let p : ℕ := g.minFac
    let m : ℕ := g / p
    have hp : p.Prime := Nat.minFac_prime hg1
    have hdvd : p ∣ g := Nat.minFac_dvd g
    have hpm : p * m = g := Nat.mul_div_cancel' hdvd
    have hm_sq : Squarefree m := hg.squarefree_of_dvd ⟨p, by rw [mul_comm, hpm]⟩
    have hcop : Nat.Coprime p m := by
      refine hp.coprime_iff_not_dvd.mpr fun hpm_dvd ↦ ?_
      obtain ⟨k, hk⟩ := hpm_dvd
      have hu : IsUnit p := hg p ⟨k, by rw [← hpm, hk]; ring⟩
      exact hp.ne_one (Nat.isUnit_iff.mp hu)
    have hm_lt : m < g := Nat.div_lt_self (by omega) hp.one_lt
    rw [← hpm, ramZ_mul hcop, mul_pow, ramZ_prime_sq hp n, ih m hm_lt hm_sq, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_bij (fun x _ ↦ x.1 * x.2) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun d hd ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hp.ne_zero hm_sq.ne_zero⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx₁ hx₂
      have h1 : x₁.1 = x₂.1 := Nat.dvd_antisymm
        (((hcop.coprime_dvd_left hx₁.1.1).coprime_dvd_right hx₂.2.1).dvd_of_dvd_mul_right
          ⟨x₁.2, heq.symm⟩)
        (((hcop.coprime_dvd_left hx₂.1.1).coprime_dvd_right hx₁.2.1).dvd_of_dvd_mul_right
          ⟨x₂.2, heq⟩)
      have hx₁_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hx₁.1.1 hp.pos
      have h2 : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx₁_pos (by rw [heq, h1])
      exact Prod.ext h1 h2
    · rw [Nat.mem_divisors] at hd
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd.1
      exact ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, hp.ne_zero⟩, Nat.mem_divisors.mpr ⟨hd₂, hm_sq.ne_zero⟩⟩, rfl⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hx
      have hd₁0 : x.1 ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hx.1.1 hp.pos)
      have hd₂0 : x.2 ≠ 0 :=
        ne_of_gt (Nat.pos_of_dvd_of_pos hx.2.1 (Nat.pos_of_ne_zero hm_sq.ne_zero))
      have hcop_d : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left hx.1.1).coprime_dvd_right hx.2.1
      have hcop_q : Nat.Coprime (p / x.1) (m / x.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hx.1.1)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hx.2.1)
      have hdiv_eq : (p * m) / (x.1 * x.2) = (p / x.1) * (m / x.2) :=
        (Nat.div_mul_div_comm hx.1.1 hx.2.1).symm
      rw [hdiv_eq, Nat.totient_mul hcop_q, Nat.cast_mul, psi2_mul hcop_d hd₁0 hd₂0,
        ramZ_mul hcop_d]
      ring

/-! ### 2. Selberg Sieve Majorant and Coefficient Bounds -/

/-- Squarefree natural numbers in $\{1, \dots, M\}$. -/
def sqfreeIcc (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Squarefree

/-- Definitional equality for `sqfreeIcc`. -/
theorem sqfreeIcc_def (M : ℕ) : sqfreeIcc M = (Finset.Icc 1 M).filter Squarefree := by
  rfl

/-- Membership characterization for `sqfreeIcc`. -/
@[simp, grind =]
theorem mem_sqfreeIcc {M q : ℕ} : q ∈ sqfreeIcc M ↔ 1 ≤ q ∧ q ≤ M ∧ Squarefree q := by
  rw [sqfreeIcc_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Selberg sieve normalizing sum $S_R = \sum_{q \le R,\,\mu^2(q)=1} \varphi(q)^{-1}$. -/
noncomputable def selbergS (R : ℕ) : ℝ :=
  ∑ q ∈ sqfreeIcc R, ((q.totient : ℝ)⁻¹)

private noncomputable def selbergF (R : ℕ) (n : ℤ) : ℝ :=
  ∑ q ∈ sqfreeIcc R, ((μ q : ℝ) / (q.totient : ℝ)) * ramZ q n

/-- Selberg-sieve prime majorant $\tilde{\Lambda}_R(n) = S_R^{-1} F_R(n)^2$. -/
noncomputable def selbergMajorant (R : ℕ) (n : ℤ) : ℝ :=
  (selbergS R)⁻¹ * (selbergF R n) ^ 2

/-- Lower bound $1 \le S_R$ for $R \ge 1$. -/
theorem one_le_selbergS {R : ℕ} (hR : 1 ≤ R) : 1 ≤ selbergS R := by
  have h1 : 1 ∈ sqfreeIcc R := mem_sqfreeIcc.mpr ⟨le_rfl, hR, squarefree_one⟩
  rw [selbergS]
  calc (1 : ℝ) = ((Nat.totient 1 : ℝ)⁻¹) := by simp
    _ ≤ ∑ q ∈ sqfreeIcc R, ((q.totient : ℝ)⁻¹) :=
      Finset.single_le_sum (f := fun q : ℕ ↦ ((q.totient : ℝ)⁻¹)) (fun _ _ ↦ by positivity) h1

/-- Non-negativity of `selbergMajorant`. -/
theorem selbergMajorant_nonneg (R : ℕ) (n : ℤ) : 0 ≤ selbergMajorant R n := by
  have hS : 0 ≤ selbergS R := Finset.sum_nonneg fun _ _ ↦ by positivity
  exact mul_nonneg (inv_nonneg.mpr hS) (sq_nonneg _)

private lemma exists_sqfree_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃ q m : ℕ, Squarefree q ∧ 1 ≤ q ∧ 1 ≤ m ∧ n = q * m ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, hn, le_rfl, by simp⟩
    · simp only [Squarefree, not_forall] at hsq
      obtain ⟨k, hk_dvd, hk_unit⟩ := hsq
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk_dvd; omega
        · exact absurd isUnit_one hk_unit
        · omega
      have hkk_gt : 1 < k * k := by nlinarith
      let n' := n / (k * k)
      have hn'_mul : n' * (k * k) = n := Nat.div_mul_cancel hk_dvd
      have hn'_pos : 1 ≤ n' := by
        by_contra! h0
        have hzero : n' = 0 := Nat.lt_one_iff.mp h0
        rw [hzero, zero_mul] at hn'_mul
        omega
      have hn'_lt : n' < n := Nat.div_lt_self hn hkk_gt
      obtain ⟨q, m₀, hq_sq, hq1, hm₀1, hdecomp⟩ := ih n' hn'_lt hn'_pos
      refine ⟨q, m₀ * k, hq_sq, hq1, Nat.mul_pos hm₀1 (by omega), ?_⟩
      rw [← hn'_mul, hdecomp]
      ring

/-- Logarithmic lower bound $\frac{1}{2} \log R \le S_R$ for $R \ge 1$. -/
theorem log_div_two_le_selbergS {R : ℕ} (hR : 1 ≤ R) :
    (1 / 2 : ℝ) * Real.log (R : ℝ) ≤ selbergS R := by
  let mulSq : ℕ × ℕ → ℕ := fun p ↦ p.1 * p.2 ^ 2
  have hsub : Finset.Icc 1 R ⊆ (sqfreeIcc R ×ˢ Finset.Icc 1 R).image mulSq := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    obtain ⟨q, m, hq_sq, hq1, hm1, rfl⟩ := exists_sqfree_mul_sq hn.1
    have hqR : q ≤ R := (Nat.le_mul_of_pos_right q (pow_pos hm1 2)).trans hn.2
    have hmR : m ≤ R := by
      have hm2 : m ≤ m ^ 2 := by nlinarith
      exact (hm2.trans (Nat.le_mul_of_pos_left (m ^ 2) hq1)).trans hn.2
    exact Finset.mem_image.mpr ⟨(q, m), Finset.mem_product.mpr
      ⟨mem_sqfreeIcc.mpr ⟨hq1, hqR, hq_sq⟩, Finset.mem_Icc.mpr ⟨hm1, hmR⟩⟩, rfl⟩
  have hharm : Real.log (R : ℝ) ≤ ∑ n ∈ Finset.Icc 1 R, ((n : ℝ)⁻¹) := by
    have h := log_le_harmonicSum (m := (R : ℝ)) (by exact_mod_cast hR)
    rwa [harmonicSum_def, Nat.floor_natCast] at h
  have himg : ∑ n ∈ Finset.Icc 1 R, ((n : ℝ)⁻¹) ≤
      (∑ q ∈ sqfreeIcc R, ((q : ℝ)⁻¹)) * ∑ m ∈ Finset.Icc 1 R, (((m : ℝ) ^ 2)⁻¹) := by
    calc ∑ n ∈ Finset.Icc 1 R, ((n : ℝ)⁻¹)
        ≤ ∑ n ∈ (sqfreeIcc R ×ˢ Finset.Icc 1 R).image mulSq, ((n : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ p ∈ sqfreeIcc R ×ˢ Finset.Icc 1 R, ((mulSq p : ℝ)⁻¹) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
      _ = ∑ q ∈ sqfreeIcc R, ∑ m ∈ Finset.Icc 1 R, ((q : ℝ)⁻¹ * ((m : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [mulSq]; push_cast; rw [mul_inv]
      _ = (∑ q ∈ sqfreeIcc R, ((q : ℝ)⁻¹)) * ∑ m ∈ Finset.Icc 1 R, (((m : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_mul_sum]
  have hsq_sum : ∑ m ∈ Finset.Icc 1 R, (((m : ℝ) ^ 2)⁻¹) ≤ 2 := by
    have hsplit : Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hle : ∑ m ∈ Finset.Icc 2 R, (((m : ℝ) ^ 2)⁻¹) ≤
        ∑ m ∈ Finset.Icc 2 R, ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm1p : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show m = m - 1 + 1 by omega)
      have hdiff : (((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹) =
          1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
        field_simp [hmp.ne', hm1p.ne']; rw [hcast]; ring
      rw [hdiff, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel_eq : ∀ N : ℕ, 1 ≤ N →
        ∑ m ∈ Finset.Icc 2 N, ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) = 1 - ((N : ℝ)⁻¹) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
          have hIj : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIj, Finset.sum_insert (by simp), ihj, Nat.add_sub_cancel]
          ring
    have htel : ∑ m ∈ Finset.Icc 2 R, ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) ≤ 1 := by
      rw [htel_eq R hR]
      have : (0 : ℝ) ≤ ((R : ℝ)⁻¹) := by positivity
      linarith
    have h1 : (((1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num
    linarith
  have htot_le : ∑ q ∈ sqfreeIcc R, ((q : ℝ)⁻¹) ≤ selbergS R := by
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (mem_sqfreeIcc.mp hq).1
    have htpos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
    exact inv_anti₀ htpos (by exact_mod_cast Nat.totient_le q)
  have hnn : 0 ≤ ∑ q ∈ sqfreeIcc R, ((q : ℝ)⁻¹) := Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

/-- Evaluation $\tilde{\Lambda}_R(p) = S_R$ on primes $p > R$. -/
theorem selbergMajorant_prime_eq {R p : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hRp : R < p) :
    selbergMajorant R (p : ℤ) = selbergS R := by
  have hS_pos : 0 < selbergS R := lt_of_lt_of_le zero_lt_one (one_le_selbergS hR)
  have hF : selbergF R (p : ℤ) = selbergS R := by
    simp only [selbergF, selbergS]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq1, hqR, hq_sq⟩ := mem_sqfreeIcc.mp hq
    have hcop : Nat.Coprime q p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 (hqR.trans_lt hRp))).symm
    have hcopZ : Nat.Coprime q (p : ℤ).natAbs := by simpa using hcop
    rw [ramZ_of_coprime hcopZ]
    have hmu2 : (μ q : ℝ) * (μ q : ℝ) = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hq_sq]
      push_cast
      rw [← mul_pow]
      norm_num
    calc ((μ q : ℝ) / (q.totient : ℝ)) * (μ q : ℝ)
        = ((μ q : ℝ) * (μ q : ℝ)) / (q.totient : ℝ) := by ring
      _ = (q.totient : ℝ)⁻¹ := by rw [hmu2, one_div]
  rw [selbergMajorant, hF]
  field_simp [hS_pos.ne']

private lemma div_totient_le_card_divisors {q : ℕ} (hq : q ≠ 0) :
    (q : ℝ) / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) := by
  rw [Nat.div_totient_eq_prod_primeFactors hq]
  calc ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by positivity) (by linarith)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [div_le_iff₀ (by linarith)]
          linarith
    _ = (2 : ℝ) ^ q.primeFactors.card := by simp
    _ ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hq

/-- Elementary divisor-count bound $\tau(q)^2 \le 4q$ for all $q \in \mathbb{N}$. -/
theorem card_divisors_sq_le_four_mul (q : ℕ) :
    (q.divisors.card : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  let s : ℕ := q.sqrt
  let A : Finset ℕ := q.divisors.filter (· ≤ s)
  let B : Finset ℕ := q.divisors.filter (fun d ↦ ¬ d ≤ s)
  have hpart : q.divisors.card = A.card + B.card := by
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hunion : A ∪ B = q.divisors := by
      ext d
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hA : A.card ≤ s := by
    refine (Finset.card_le_card (show A ⊆ Finset.Icc 1 s from fun d hd ↦ ?_)).trans
      (by simp)
    obtain ⟨hd_div, hds⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, hds⟩
  have hB : B.card ≤ s := by
    have hinj : Set.InjOn (fun d ↦ q / d) ↑B := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 : d₁ ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have h2 : d₂ ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      rw [← Nat.div_div_self h1 hq0, heq, Nat.div_div_self h2 hq0]
    have hmaps : B.image (fun d ↦ q / d) ⊆ Finset.Icc 1 s := by
      intro k hk
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hd_div, hds⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd_div).1
      have hd_le : d ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hd_dvd
      have hqd_pos : 1 ≤ q / d := Nat.div_pos hd_le (Nat.pos_of_mem_divisors hd_div)
      have hqd_le : q / d ≤ s := by
        by_contra! hgt
        have hlt : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
        have hge : (s + 1) * (s + 1) ≤ d * (q / d) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.mul_div_cancel' hd_dvd] at hge
        omega
      exact Finset.mem_Icc.mpr ⟨hqd_pos, hqd_le⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans (by simp)
  have hcard : q.divisors.card ≤ 2 * s := by omega
  have hsq : s * s ≤ q := Nat.sqrt_le q
  have hc_real : (q.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  have hsq_real : (s : ℝ) * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hsq
  nlinarith [Nat.cast_nonneg (α := ℝ) q.divisors.card]

private def selbergTriples (R : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((sqfreeIcc R ×ˢ sqfreeIcc R) ×ˢ Finset.Icc 1 R).filter (fun t ↦ t.2 ∣ t.1.1.gcd t.1.2)

private lemma mem_selbergTriples {R : ℕ} {t : (ℕ × ℕ) × ℕ} :
    t ∈ selbergTriples R ↔
      t.1.1 ∈ sqfreeIcc R ∧ t.1.2 ∈ sqfreeIcc R ∧ t.2 ∈ Finset.Icc 1 R ∧
        t.2 ∣ t.1.1.gcd t.1.2 := by
  simp only [selbergTriples, Finset.mem_filter, Finset.mem_product]
  tauto

private def selbergMod (t : (ℕ × ℕ) × ℕ) : ℕ :=
  (t.1.1 / t.1.1.gcd t.1.2) * (t.1.2 / t.1.1.gcd t.1.2) * t.2

private noncomputable def selbergWeight (t : (ℕ × ℕ) × ℕ) : ℝ :=
  ((μ t.1.1 : ℝ) / (t.1.1.totient : ℝ)) * ((μ t.1.2 : ℝ) / (t.1.2.totient : ℝ)) *
    (((t.1.1.gcd t.1.2) / t.2).totient : ℝ) * psi2 t.2

/-- Squarefree Ramanujan expansion coefficient $c_q$ of `selbergMajorant R`. -/
noncomputable def selbergCoeff (R q : ℕ) : ℝ :=
  (selbergS R)⁻¹ *
    ∑ t ∈ (selbergTriples R).filter (fun t ↦ selbergMod t = q), selbergWeight t

private lemma squarefree_coprime_div {q d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    Nat.Coprime (q / d) d ∧ Squarefree (q / d) ∧ Squarefree d := by
  have hmul : (q / d) * d = q := Nat.div_mul_cancel hd
  exact Nat.squarefree_mul_iff.mp (hmul.symm ▸ hq)

private lemma selbergMod_mem_sqfreeIcc {R : ℕ} {t : (ℕ × ℕ) × ℕ} (ht : t ∈ selbergTriples R) :
    selbergMod t ∈ sqfreeIcc (R ^ 2) := by
  obtain ⟨hq₁, hq₂, _, hd_dvd⟩ := mem_selbergTriples.mp ht
  obtain ⟨_, hq₁_le, hq₁_sq⟩ := mem_sqfreeIcc.mp hq₁
  obtain ⟨_, hq₂_le, hq₂_sq⟩ := mem_sqfreeIcc.mp hq₂
  let g := t.1.1.gcd t.1.2
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_left t.1.2 (Nat.pos_of_ne_zero hq₁_sq.ne_zero)
  obtain ⟨hcop_u₁_g, hsq_u₁, hsq_g⟩ :=
    squarefree_coprime_div hq₁_sq (Nat.gcd_dvd_left t.1.1 t.1.2)
  obtain ⟨hcop_u₂_g, hsq_u₂, _⟩ :=
    squarefree_coprime_div hq₂_sq (Nat.gcd_dvd_right t.1.1 t.1.2)
  have hcop_u₁_u₂ : Nat.Coprime (t.1.1 / g) (t.1.2 / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hsq_d : Squarefree t.2 := hsq_g.squarefree_of_dvd hd_dvd
  have hcop_d : Nat.Coprime ((t.1.1 / g) * (t.1.2 / g)) t.2 :=
    (hcop_u₁_g.coprime_dvd_right hd_dvd).mul_left (hcop_u₂_g.coprime_dvd_right hd_dvd)
  have hsq_mod : Squarefree (selbergMod t) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_d,
      Nat.squarefree_mul_iff.mpr ⟨hcop_u₁_u₂, hsq_u₁, hsq_u₂⟩, hsq_d⟩
  have hle_R2 : selbergMod t ≤ R ^ 2 := by
    have hd_le_g : t.2 ≤ g := Nat.le_of_dvd hg_pos hd_dvd
    calc (t.1.1 / g) * (t.1.2 / g) * t.2
        = ((t.1.1 / g) * t.2) * (t.1.2 / g) := by ring
      _ ≤ ((t.1.1 / g) * g) * t.1.2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hd_le_g) (Nat.div_le_self _ _)
      _ = t.1.1 * t.1.2 := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ ≤ R * R := Nat.mul_le_mul hq₁_le hq₂_le
      _ = R ^ 2 := (sq R).symm
  exact mem_sqfreeIcc.mpr ⟨Nat.pos_of_ne_zero hsq_mod.ne_zero, hle_R2, hsq_mod⟩

/-- Exact squarefree Ramanujan expansion
$\tilde{\Lambda}_R(n) = \sum_{q \le R^2,\,\mu^2(q)=1} c_q\,c_q(n)$. -/
theorem selbergMajorant_eq_sum_ramZ (R : ℕ) (n : ℤ) :
    selbergMajorant R n = ∑ q ∈ sqfreeIcc (R ^ 2), selbergCoeff R q * ramZ q n := by
  have hexp : (selbergF R n) ^ 2 =
      ∑ t ∈ selbergTriples R, selbergWeight t * ramZ (selbergMod t) n := by
    rw [sq, selbergF, Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod : ∀ p ∈ sqfreeIcc R ×ˢ sqfreeIcc R,
        (((μ p.1 : ℝ) / (p.1.totient : ℝ)) * ramZ p.1 n) *
          (((μ p.2 : ℝ) / (p.2.totient : ℝ)) * ramZ p.2 n) =
        ∑ d ∈ (Finset.Icc 1 R).filter (· ∣ p.1.gcd p.2),
          selbergWeight (p, d) * ramZ (selbergMod (p, d)) n := by
      intro p hp
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hp
      obtain ⟨hq₁_1, hq₁_R, hq₁_sq⟩ := mem_sqfreeIcc.mp hq₁
      obtain ⟨_, _, hq₂_sq⟩ := mem_sqfreeIcc.mp hq₂
      let g := p.1.gcd p.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hq₁_1
      obtain ⟨hcop_u₁_g, _, hsq_g⟩ := squarefree_coprime_div hq₁_sq (Nat.gcd_dvd_left p.1 p.2)
      obtain ⟨hcop_u₂_g, _, _⟩ := squarefree_coprime_div hq₂_sq (Nat.gcd_dvd_right p.1 p.2)
      have hcop_u₁_u₂ : Nat.Coprime (p.1 / g) (p.2 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hdiv_eq : g.divisors = (Finset.Icc 1 R).filter (· ∣ g) := by
        ext d
        simp only [Nat.mem_divisors, hg_pos.ne', Ne, not_false_eq_true, and_true,
          Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun hd ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hg_pos, ?_⟩, hd⟩, fun ⟨_, hd⟩ ↦ hd⟩
        exact (Nat.le_of_dvd hg_pos hd).trans
          ((Nat.le_of_dvd hq₁_1 (Nat.gcd_dvd_left p.1 p.2)).trans hq₁_R)
      have hp1 : p.1 = (p.1 / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)).symm
      have hp2 : p.2 = (p.2 / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)).symm
      have hram_prod : ramZ p.1 n * ramZ p.2 n =
          ramZ (p.1 / g) n * ramZ (p.2 / g) n * (ramZ g n) ^ 2 := by
        conv_lhs => rw [hp1, hp2]
        rw [ramZ_mul hcop_u₁_g, ramZ_mul hcop_u₂_g]
        ring
      calc (((μ p.1 : ℝ) / (p.1.totient : ℝ)) * ramZ p.1 n) *
              (((μ p.2 : ℝ) / (p.2.totient : ℝ)) * ramZ p.2 n)
          = ((μ p.1 : ℝ) / (p.1.totient : ℝ)) * ((μ p.2 : ℝ) / (p.2.totient : ℝ)) *
              (ramZ (p.1 / g) n * ramZ (p.2 / g) n * (ramZ g n) ^ 2) := by
            rw [← hram_prod]; ring
        _ = ∑ d ∈ g.divisors, selbergWeight (p, d) * ramZ (selbergMod (p, d)) n := by
            rw [ramZ_sq_of_squarefree hsq_g n, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd_dvd : d ∣ g := (Nat.mem_divisors.mp hd).1
            have hcop_d : Nat.Coprime ((p.1 / g) * (p.2 / g)) d :=
              (hcop_u₁_g.coprime_dvd_right hd_dvd).mul_left (hcop_u₂_g.coprime_dvd_right hd_dvd)
            have hram3 : ramZ (selbergMod (p, d)) n =
                ramZ (p.1 / g) n * ramZ (p.2 / g) n * ramZ d n := by
              dsimp [selbergMod]
              rw [ramZ_mul hcop_d, ramZ_mul hcop_u₁_u₂]
            dsimp [selbergWeight]
            rw [hram3]
            ring
        _ = ∑ d ∈ (Finset.Icc 1 R).filter (· ∣ g),
              selbergWeight (p, d) * ramZ (selbergMod (p, d)) n := by
            rw [hdiv_eq]
    rw [Finset.sum_congr rfl hprod]
    simp only [selbergTriples, Finset.sum_filter, Finset.sum_product]
  rw [selbergMajorant, hexp,
    ← Finset.sum_fiberwise_of_maps_to (fun _ ht ↦ selbergMod_mem_sqfreeIcc ht), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hinner : ∑ t ∈ (selbergTriples R).filter (fun t ↦ selbergMod t = q),
        selbergWeight t * ramZ (selbergMod t) n =
      (∑ t ∈ (selbergTriples R).filter (fun t ↦ selbergMod t = q), selbergWeight t) * ramZ q n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [hinner, selbergCoeff, mul_assoc]

/-- Principal coefficient $c_1 = 1$ for $R \ge 1$. -/
theorem selbergCoeff_one {R : ℕ} (hR : 1 ≤ R) : selbergCoeff R 1 = 1 := by
  have hS_pos : 0 < selbergS R := lt_of_lt_of_le zero_lt_one (one_le_selbergS hR)
  rw [selbergCoeff]
  have hsum : ∑ t ∈ (selbergTriples R).filter (fun t ↦ selbergMod t = 1), selbergWeight t =
      selbergS R := by
    rw [selbergS]
    symm
    refine Finset.sum_bij (fun q _ ↦ ((q, q), 1)) (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ heq ↦ by simpa using heq) (fun t ht ↦ ?_) (fun q hq ↦ ?_)
    · have hq1 : 1 ≤ q := (mem_sqfreeIcc.mp hq).1
      refine Finset.mem_filter.mpr ⟨mem_selbergTriples.mpr
        ⟨hq, hq, Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, one_dvd _⟩, ?_⟩
      simp [selbergMod, Nat.div_self hq1]
    · obtain ⟨ht_mem, hmod⟩ := Finset.mem_filter.mp ht
      obtain ⟨hq₁, _, _, _⟩ := mem_selbergTriples.mp ht_mem
      dsimp [selbergMod] at hmod
      have hd1 : t.2 = 1 := Nat.eq_one_of_mul_eq_one_left hmod
      have hprod1 : (t.1.1 / t.1.1.gcd t.1.2) * (t.1.2 / t.1.1.gcd t.1.2) = 1 := by
        rw [hd1, mul_one] at hmod; exact hmod
      have hu1 : t.1.1 / t.1.1.gcd t.1.2 = 1 := Nat.eq_one_of_mul_eq_one_right hprod1
      have hu2 : t.1.2 / t.1.1.gcd t.1.2 = 1 := Nat.eq_one_of_mul_eq_one_left hprod1
      have heq1 : t.1.1 = t.1.1.gcd t.1.2 := by
        have h := Nat.div_mul_cancel (Nat.gcd_dvd_left t.1.1 t.1.2)
        rw [hu1, one_mul] at h; exact h.symm
      have heq2 : t.1.2 = t.1.1.gcd t.1.2 := by
        have h := Nat.div_mul_cancel (Nat.gcd_dvd_right t.1.1 t.1.2)
        rw [hu2, one_mul] at h; exact h.symm
      refine ⟨t.1.1, hq₁, ?_⟩
      ext
      · rfl
      · exact (heq2.trans heq1.symm).symm
      · exact hd1.symm
    · obtain ⟨hq1, _, hq_sq⟩ := mem_sqfreeIcc.mp hq
      have htot_ne : (q.totient : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq1).ne'
      have hmu2 : (μ q : ℝ) * (μ q : ℝ) = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hq_sq]
        push_cast; rw [← mul_pow]; norm_num
      dsimp [selbergWeight]
      rw [Nat.gcd_self, Nat.div_one, psi2_one, mul_one]
      symm
      calc ((μ q : ℝ) / (q.totient : ℝ)) * ((μ q : ℝ) / (q.totient : ℝ)) * (q.totient : ℝ)
          = ((μ q : ℝ) * (μ q : ℝ)) * (q.totient : ℝ)⁻¹ := by field_simp [htot_ne]
        _ = (q.totient : ℝ)⁻¹ := by rw [hmu2, one_mul]
  rw [hsum, inv_mul_cancel₀ hS_pos.ne']

/-- Totient-denominator bound $|c_q| \le \tau(q)^2 / \varphi(q)$ for $R \ge 1$ and $q \ge 1$. -/
theorem abs_selbergCoeff_le {R q : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q) :
    |selbergCoeff R q| ≤ (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) := by
  have hS_pos : 0 < selbergS R := lt_of_lt_of_le zero_lt_one (one_le_selbergS hR)
  let Fq := (selbergTriples R).filter (fun t ↦ selbergMod t = q)
  let φ : ((ℕ × ℕ) × ℕ) → (ℕ × ℕ) × ℕ :=
    fun t ↦ ((t.1.1 / t.1.1.gcd t.1.2, t.1.2 / t.1.1.gcd t.1.2), t.1.1.gcd t.1.2 / t.2)
  have hinj : Set.InjOn φ ↑Fq := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨ht₁_mem, hm₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂_mem, hm₂⟩ := Finset.mem_filter.mp ht₂
    obtain ⟨_, _, _, hd₁_dvd⟩ := mem_selbergTriples.mp ht₁_mem
    obtain ⟨_, _, _, hd₂_dvd⟩ := mem_selbergTriples.mp ht₂_mem
    have hu1 : t₁.1.1 / t₁.1.1.gcd t₁.1.2 = t₂.1.1 / t₂.1.1.gcd t₂.1.2 :=
      congrArg (fun x ↦ x.1.1) heq
    have hu2 : t₁.1.2 / t₁.1.1.gcd t₁.1.2 = t₂.1.2 / t₂.1.1.gcd t₂.1.2 :=
      congrArg (fun x ↦ x.1.2) heq
    have hm_eq : t₁.1.1.gcd t₁.1.2 / t₁.2 = t₂.1.1.gcd t₂.1.2 / t₂.2 :=
      congrArg Prod.snd heq
    dsimp [selbergMod] at hm₁ hm₂
    have hprod_pos : 0 < (t₁.1.1 / t₁.1.1.gcd t₁.1.2) * (t₁.1.2 / t₁.1.1.gcd t₁.1.2) := by
      by_contra! h0
      rw [Nat.le_zero.mp h0, zero_mul] at hm₁
      omega
    have hd_eq : t₁.2 = t₂.2 := by
      have h12 : (t₁.1.1 / t₁.1.1.gcd t₁.1.2) * (t₁.1.2 / t₁.1.1.gcd t₁.1.2) * t₁.2 =
          (t₁.1.1 / t₁.1.1.gcd t₁.1.2) * (t₁.1.2 / t₁.1.1.gcd t₁.1.2) * t₂.2 := by
        rw [hm₁, ← hm₂, hu1, hu2]
      exact Nat.eq_of_mul_eq_mul_left hprod_pos h12
    have hg_eq : t₁.1.1.gcd t₁.1.2 = t₂.1.1.gcd t₂.1.2 := by
      rw [← Nat.div_mul_cancel hd₁_dvd, hm_eq, hd_eq, Nat.div_mul_cancel hd₂_dvd]
    have hq₁_eq : t₁.1.1 = t₂.1.1 := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left t₁.1.1 t₁.1.2), hu1, hg_eq,
        Nat.div_mul_cancel (Nat.gcd_dvd_left t₂.1.1 t₂.1.2)]
    have hq₂_eq : t₁.1.2 = t₂.1.2 := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right t₁.1.1 t₁.1.2), hu2, hg_eq,
        Nat.div_mul_cancel (Nat.gcd_dvd_right t₂.1.1 t₂.1.2)]
    ext
    · exact hq₁_eq
    · exact hq₂_eq
    · exact hd_eq
  have hmaps : Fq.image φ ⊆ (q.divisors ×ˢ q.divisors) ×ˢ sqfreeIcc R := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht_mem, hm⟩ := Finset.mem_filter.mp ht
    obtain ⟨hq₁, _, _, hd_dvd⟩ := mem_selbergTriples.mp ht_mem
    obtain ⟨hq₁_1, hq₁_R, hq₁_sq⟩ := mem_sqfreeIcc.mp hq₁
    dsimp [selbergMod] at hm
    have hu1_dvd : t.1.1 / t.1.1.gcd t.1.2 ∣ q := ⟨(t.1.2 / t.1.1.gcd t.1.2) * t.2, by
      rw [← hm]; ring⟩
    have hu2_dvd : t.1.2 / t.1.1.gcd t.1.2 ∣ q := ⟨(t.1.1 / t.1.1.gcd t.1.2) * t.2, by
      rw [← hm]; ring⟩
    have hm_dvd_q₁ : t.1.1.gcd t.1.2 / t.2 ∣ t.1.1 :=
      dvd_trans (Nat.div_dvd_of_dvd hd_dvd) (Nat.gcd_dvd_left _ _)
    have hm_sq : Squarefree (t.1.1.gcd t.1.2 / t.2) := hq₁_sq.squarefree_of_dvd hm_dvd_q₁
    have hm_le : t.1.1.gcd t.1.2 / t.2 ≤ R :=
      (Nat.le_of_dvd hq₁_1 hm_dvd_q₁).trans hq₁_R
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu1_dvd, by omega⟩, Nat.mem_divisors.mpr ⟨hu2_dvd, by omega⟩⟩,
      mem_sqfreeIcc.mpr ⟨Nat.pos_of_ne_zero hm_sq.ne_zero, hm_le, hm_sq⟩⟩
  have hwt : ∀ t ∈ Fq,
      |selbergWeight t| ≤ (q.totient : ℝ)⁻¹ * (((φ t).2.totient : ℝ)⁻¹) := by
    intro t ht
    obtain ⟨ht_mem, hm⟩ := Finset.mem_filter.mp ht
    obtain ⟨hq₁, hq₂, _, hd_dvd⟩ := mem_selbergTriples.mp ht_mem
    obtain ⟨hq₁_1, _, hq₁_sq⟩ := mem_sqfreeIcc.mp hq₁
    obtain ⟨hq₂_1, _, hq₂_sq⟩ := mem_sqfreeIcc.mp hq₂
    let g := t.1.1.gcd t.1.2
    let u₁ := t.1.1 / g
    let u₂ := t.1.2 / g
    let d := t.2
    let m := g / d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t.1.2 hq₁_1
    obtain ⟨hcop_u₁_g, _, hsq_g⟩ := squarefree_coprime_div hq₁_sq (Nat.gcd_dvd_left t.1.1 t.1.2)
    obtain ⟨hcop_u₂_g, _, _⟩ := squarefree_coprime_div hq₂_sq (Nat.gcd_dvd_right t.1.1 t.1.2)
    obtain ⟨hcop_m_d, hsq_m, hsq_d⟩ := squarefree_coprime_div hsq_g hd_dvd
    have hcop_u₁_u₂ : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
    have hq₁_tot : t.1.1.totient = u₁.totient * (m.totient * d.totient) := by
      have heq : t.1.1 = u₁ * (m * d) := by
        rw [Nat.div_mul_cancel hd_dvd, Nat.div_mul_cancel (Nat.gcd_dvd_left t.1.1 t.1.2)]
      conv_lhs => rw [heq]
      rw [Nat.totient_mul (by rwa [Nat.div_mul_cancel hd_dvd]), Nat.totient_mul hcop_m_d]
    have hq₂_tot : t.1.2.totient = u₂.totient * (m.totient * d.totient) := by
      have heq : t.1.2 = u₂ * (m * d) := by
        rw [Nat.div_mul_cancel hd_dvd, Nat.div_mul_cancel (Nat.gcd_dvd_right t.1.1 t.1.2)]
      conv_lhs => rw [heq]
      rw [Nat.totient_mul (by rwa [Nat.div_mul_cancel hd_dvd]), Nat.totient_mul hcop_m_d]
    have hq_tot : q.totient = u₁.totient * u₂.totient * d.totient := by
      have hcop_d : Nat.Coprime (u₁ * u₂) d :=
        (hcop_u₁_g.coprime_dvd_right hd_dvd).mul_left (hcop_u₂_g.coprime_dvd_right hd_dvd)
      rw [← hm, selbergMod, Nat.totient_mul hcop_d, Nat.totient_mul hcop_u₁_u₂]
    have hmu1 : |(μ t.1.1 : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hq₁_sq]; simp
    have hmu2 : |(μ t.1.2 : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hq₂_sq]; simp
    have hpsi_le : psi2 d ≤ (d.totient : ℝ) := psi2_le_totient hsq_d
    have hpsi_nn : 0 ≤ psi2 d := psi2_nonneg d
    have hd_tot_pos : (0 : ℝ) < d.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq_d.ne_zero))
    have hm_tot_pos : (0 : ℝ) < m.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq_m.ne_zero))
    have hq_tot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hq₁_tot_pos : (0 : ℝ) < t.1.1.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₁_1)
    have hq₂_tot_pos : (0 : ℝ) < t.1.2.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₂_1)
    dsimp [selbergWeight, φ]
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_of_pos hq₁_tot_pos,
      abs_of_pos hq₂_tot_pos, abs_of_pos hm_tot_pos, abs_of_nonneg hpsi_nn]
    calc (|(μ t.1.1 : ℝ)| / (t.1.1.totient : ℝ)) * (|(μ t.1.2 : ℝ)| / (t.1.2.totient : ℝ)) *
            (m.totient : ℝ) * psi2 d
        ≤ (1 / (t.1.1.totient : ℝ)) * (1 / (t.1.2.totient : ℝ)) *
            (m.totient : ℝ) * (d.totient : ℝ) := by
          gcongr
      _ = (q.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
          have ht1 : (t.1.1.totient : ℝ) =
              (u₁.totient : ℝ) * ((m.totient : ℝ) * (d.totient : ℝ)) := by exact_mod_cast hq₁_tot
          have ht2 : (t.1.2.totient : ℝ) =
              (u₂.totient : ℝ) * ((m.totient : ℝ) * (d.totient : ℝ)) := by exact_mod_cast hq₂_tot
          have htq : (q.totient : ℝ) =
              (u₁.totient : ℝ) * (u₂.totient : ℝ) * (d.totient : ℝ) := by exact_mod_cast hq_tot
          have hu1_ne : (u₁.totient : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at ht1; linarith
          have hu2_ne : (u₂.totient : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at ht2; linarith
          rw [ht1, ht2, htq]
          field_simp [hu1_ne, hu2_ne, hm_tot_pos.ne', hd_tot_pos.ne']
  rw [selbergCoeff, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
  calc (selbergS R)⁻¹ * |∑ t ∈ Fq, selbergWeight t|
      ≤ (selbergS R)⁻¹ * ∑ t ∈ Fq, |selbergWeight t| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ (selbergS R)⁻¹ * ∑ t ∈ Fq, (q.totient : ℝ)⁻¹ * (((φ t).2.totient : ℝ)⁻¹) := by
        gcongr with t ht; exact hwt t ht
    _ = (selbergS R)⁻¹ * ∑ y ∈ Fq.image φ, (q.totient : ℝ)⁻¹ * ((y.2.totient : ℝ)⁻¹) := by
        rw [Finset.sum_image hinj]
    _ ≤ (selbergS R)⁻¹ *
          ∑ y ∈ (q.divisors ×ˢ q.divisors) ×ˢ sqfreeIcc R,
            (q.totient : ℝ)⁻¹ * ((y.2.totient : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity) (by positivity)
    _ = (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) := by
        rw [Finset.sum_product]
        dsimp only
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, ← Finset.mul_sum, ← selbergS]
        push_cast
        field_simp [hS_pos.ne']

/-- Divisor-power bound $|c_q| \le \tau(q)^3 / q$ for $R \ge 1$ and $q \ge 1$. -/
theorem abs_selbergCoeff_le_div {R q : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q) :
    |selbergCoeff R q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ht0 : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have h1 := abs_selbergCoeff_le hR hq
  have h2 := div_totient_le_card_divisors (by omega : q ≠ 0)
  rw [div_le_iff₀ ht0] at h2
  calc |selbergCoeff R q|
      ≤ (q.divisors.card : ℝ) ^ 2 / (q.totient : ℝ) := h1
    _ = (q.divisors.card : ℝ) ^ 2 * ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) := by
        field_simp [hq0.ne', ht0.ne']
    _ ≤ (q.divisors.card : ℝ) ^ 2 * (q.divisors.card : ℝ) / (q : ℝ) := by
        gcongr
        exact (div_le_iff₀ ht0).mpr h2
    _ = (q.divisors.card : ℝ) ^ 3 / (q : ℝ) := by ring

/-! ### 5. High-Moment Estimates for Ramanujan-Sum Linear Combinations -/

/-- Cardinality bounds $1 \le |[X, 2X)|$ and $X/2 \le |[X, 2X)| \le 2X$ for $X \ge 2$. -/
theorem card_dyadicInterval_bounds {X : ℝ} (hX : 2 ≤ X) :
    1 ≤ (dyadicInterval X).card ∧
      X / 2 ≤ ((dyadicInterval X).card : ℝ) ∧ ((dyadicInterval X).card : ℝ) ≤ 2 * X := by
  have hc1_lo : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hc1_hi : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc2_lo : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := Nat.le_ceil (2 * X)
  have hc2_hi : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlt : ⌈X⌉₊ < ⌈2 * X⌉₊ := Nat.lt_ceil.mpr (by linarith)
  have hcard_eq : (dyadicInterval X).card = ⌈2 * X⌉₊ - ⌈X⌉₊ := by
    rw [dyadicInterval_def, Nat.card_Ico]
  have hcard_cast : ((dyadicInterval X).card : ℝ) = (⌈2 * X⌉₊ : ℝ) - (⌈X⌉₊ : ℝ) := by
    rw [hcard_eq, Nat.cast_sub hlt.le]
  refine ⟨by omega, ?_, ?_⟩ <;> linarith

private noncomputable def dvdDivisorSum (Z k : ℕ) (n : ℤ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 Z, if (d : ℤ) ∣ n then (d.divisors.card : ℝ) ^ k else 0

private lemma dvdDivisorSum_nonneg (Z k : ℕ) (n : ℤ) : 0 ≤ dvdDivisorSum Z k n :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma abs_sum_ramZ_le_dvdDivisorSum {Z : ℕ} (hZ : 1 ≤ Z) {w : ℕ → ℝ}
    (hw : ∀ q ∈ Finset.Icc 1 Z, |w q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ)) (n : ℤ) :
    |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ≤
      (Real.log (Z : ℝ) + 1) ^ 8 * dvdDivisorSum Z 3 n := by
  have hkluyver : ∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n =
      ∑ d ∈ Finset.Icc 1 Z,
        if (d : ℤ) ∣ n then
          (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q
        else 0 := by
    have hq_exp : ∀ q ∈ Finset.Icc 1 Z,
        w q * ramZ q n =
          ∑ d ∈ Finset.Icc 1 Z,
            if (d : ℤ) ∣ n ∧ d ∣ q then w q * ((d : ℝ) * (μ (q / d) : ℝ)) else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqZ : q ≤ Z := (Finset.mem_Icc.mp hq).2
      rw [ramZ_def, Nat.ramanujanSum_def, Int.cast_sum, Finset.mul_sum]
      have hsub : (q.gcd n.natAbs).divisors ⊆ Finset.Icc 1 Z := fun d hd ↦ by
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hd_q : d ∣ q := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left _ _)
        exact Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hq1 hd_q).trans hqZ⟩
      have hrew : ∑ d ∈ (q.gcd n.natAbs).divisors, w q * ↑((d : ℤ) * μ (q / d)) =
          ∑ d ∈ (q.gcd n.natAbs).divisors,
            if (d : ℤ) ∣ n ∧ d ∣ q then w q * ((d : ℝ) * (μ (q / d) : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdg : d ∣ q.gcd n.natAbs := (Nat.mem_divisors.mp hd).1
        have hdn : (d : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (dvd_trans hdg (Nat.gcd_dvd_right _ _))
        have hdq : d ∣ q := dvd_trans hdg (Nat.gcd_dvd_left _ _)
        simp [hdn, hdq]
      rw [hrew]
      refine Finset.sum_subset hsub fun d _ hnot ↦ ?_
      have hnd : ¬ ((d : ℤ) ∣ n ∧ d ∣ q) := fun ⟨hdn, hdq⟩ ↦
        hnot (Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd hdq (Int.ofNat_dvd_left.mp hdn), Nat.gcd_ne_zero_left (by omega)⟩)
      simp [hnd]
    rw [Finset.sum_congr rfl hq_exp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hdn : (d : ℤ) ∣ n
    · simp only [hdn, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    · simp [hdn]
  rw [hkluyver]
  calc |∑ d ∈ Finset.Icc 1 Z,
          if (d : ℤ) ∣ n then
            (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q
          else 0|
      ≤ ∑ d ∈ Finset.Icc 1 Z,
          |if (d : ℤ) ∣ n then
            (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q
          else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Z,
          if (d : ℤ) ∣ n then (Real.log (Z : ℝ) + 1) ^ 8 * (d.divisors.card : ℝ) ^ 3 else 0 := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        by_cases hdn : (d : ℤ) ∣ n
        · simp only [hdn, ↓reduceIte]
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          rw [abs_mul, abs_of_pos hd_pos]
          have hinner : (d : ℝ) * |∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q| ≤
              (d.divisors.card : ℝ) ^ 3 *
                ∑ k ∈ Finset.Icc 1 Z, (k.divisors.card : ℝ) ^ 3 / (k : ℝ) := by
            have hinj : Set.InjOn (fun q ↦ q / d) ↑((Finset.Icc 1 Z).filter (d ∣ ·)) := by
              intro q₁ hq₁ q₂ hq₂ heq
              dsimp only at heq
              have h1 : d ∣ q₁ := (Finset.mem_filter.mp hq₁).2
              have h2 : d ∣ q₂ := (Finset.mem_filter.mp hq₂).2
              rw [← Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
            have hmaps : ((Finset.Icc 1 Z).filter (d ∣ ·)).image (fun q ↦ q / d) ⊆
                Finset.Icc 1 Z := by
              intro k hk
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
              obtain ⟨hqI, hdq⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, hqZ⟩ := Finset.mem_Icc.mp hqI
              exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq1 hdq) hd1,
                (Nat.div_le_self q d).trans hqZ⟩
            have hterm : ∀ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·),
                (d : ℝ) * |(μ (q / d) : ℝ) * w q| ≤
                  (d.divisors.card : ℝ) ^ 3 *
                    (((q / d).divisors.card : ℝ) ^ 3 / ((q / d : ℕ) : ℝ)) := by
              intro q hq
              obtain ⟨hqI, hdq⟩ := Finset.mem_filter.mp hq
              obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hqI
              have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
              have hmu_le : |(μ (q / d) : ℝ)| ≤ 1 := by
                by_cases hsq : Squarefree (q / d)
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
              have hk_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq1 hdq) hd1
              have hk_pos_r : (0 : ℝ) < ((q / d : ℕ) : ℝ) := Nat.cast_pos.mpr hk_pos
              have hdiv_mul : (q.divisors.card : ℝ) ^ 3 ≤
                  (d.divisors.card : ℝ) ^ 3 * ((q / d).divisors.card : ℝ) ^ 3 := by
                conv_lhs => rw [hq_eq]
                rw [← mul_pow]
                exact pow_le_pow_left₀ (Nat.cast_nonneg _)
                  (by exact_mod_cast Nat.card_divisors_mul_le d (q / d)) 3
              rw [abs_mul]
              calc (d : ℝ) * (|(μ (q / d) : ℝ)| * |w q|)
                  ≤ (d : ℝ) * (1 * ((q.divisors.card : ℝ) ^ 3 / (q : ℝ))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul hmu_le (hw q hqI) (abs_nonneg _)
                      zero_le_one) hd_pos.le
                _ = (q.divisors.card : ℝ) ^ 3 / ((q / d : ℕ) : ℝ) := by
                    have hq_cast : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hq_eq
                    rw [hq_cast, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ hd_pos.ne']
                _ ≤ (d.divisors.card : ℝ) ^ 3 *
                      (((q / d).divisors.card : ℝ) ^ 3 / ((q / d : ℕ) : ℝ)) := by
                    rw [← mul_div_assoc]; gcongr
            calc (d : ℝ) * |∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q|
                ≤ (d : ℝ) * ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), |(μ (q / d) : ℝ) * w q| :=
                  mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hd_pos.le
              _ = ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (d : ℝ) * |(μ (q / d) : ℝ) * w q| :=
                  Finset.mul_sum _ _ _
              _ ≤ ∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·),
                    (d.divisors.card : ℝ) ^ 3 *
                      (((q / d).divisors.card : ℝ) ^ 3 / ((q / d : ℕ) : ℝ)) :=
                  Finset.sum_le_sum hterm
              _ = (d.divisors.card : ℝ) ^ 3 *
                    ∑ k ∈ ((Finset.Icc 1 Z).filter (d ∣ ·)).image (fun q ↦ q / d),
                      (k.divisors.card : ℝ) ^ 3 / (k : ℝ) := by
                  rw [Finset.sum_image hinj, ← Finset.mul_sum]
              _ ≤ (d.divisors.card : ℝ) ^ 3 *
                    ∑ k ∈ Finset.Icc 1 Z, (k.divisors.card : ℝ) ^ 3 / (k : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity)
                    (by positivity)
          have hmom := Nat.sum_Icc_card_divisors_pow_div_le hZ 3
          have hpow8 : (2 : ℕ) ^ 3 = 8 := by norm_num
          rw [hpow8] at hmom
          calc (d : ℝ) * |∑ q ∈ (Finset.Icc 1 Z).filter (d ∣ ·), (μ (q / d) : ℝ) * w q|
              ≤ (d.divisors.card : ℝ) ^ 3 *
                  ∑ k ∈ Finset.Icc 1 Z, (k.divisors.card : ℝ) ^ 3 / (k : ℝ) := hinner
            _ ≤ (d.divisors.card : ℝ) ^ 3 * (Real.log (Z : ℝ) + 1) ^ 8 :=
                mul_le_mul_of_nonneg_left hmom (by positivity)
            _ = (Real.log (Z : ℝ) + 1) ^ 8 * (d.divisors.card : ℝ) ^ 3 := mul_comm _ _
        · simp [hdn]
    _ = (Real.log (Z : ℝ) + 1) ^ 8 * dvdDivisorSum Z 3 n := by
        rw [dvdDivisorSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring

private lemma mul_dvdDivisorSum_le (Z₁ Z₂ a b : ℕ) (n : ℤ) :
    dvdDivisorSum Z₁ a n * dvdDivisorSum Z₂ b n ≤ dvdDivisorSum (Z₁ * Z₂) (a + b + 2) n := by
  rw [dvdDivisorSum, dvdDivisorSum, Finset.sum_mul_sum, ← Finset.sum_product']
  let lcmPair : ℕ × ℕ → ℕ := fun p ↦ Nat.lcm p.1 p.2
  have hmaps : ∀ p ∈ Finset.Icc 1 Z₁ ×ˢ Finset.Icc 1 Z₂, lcmPair p ∈ Finset.Icc 1 (Z₁ * Z₂) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1_lo, h1_hi⟩ := Finset.mem_Icc.mp hp1
    obtain ⟨h2_lo, h2_hi⟩ := Finset.mem_Icc.mp hp2
    have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos h1_lo h2_lo
    have hlcm_pos : 1 ≤ Nat.lcm p.1 p.2 :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_le : Nat.lcm p.1 p.2 ≤ Z₁ * Z₂ :=
      (Nat.le_of_dvd hmul_pos (Nat.lcm_dvd_mul p.1 p.2)).trans (Nat.mul_le_mul h1_hi h2_hi)
    exact Finset.mem_Icc.mpr ⟨hlcm_pos, hlcm_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  by_cases hdn : (d : ℤ) ∣ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn h]
    have hsub : (Finset.Icc 1 Z₁ ×ˢ Finset.Icc 1 Z₂).filter (fun p ↦ lcmPair p = d) ⊆
        d.divisors ×ˢ d.divisors := by
      intro p hp
      obtain ⟨_, hlcm⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left p.1 p.2, by omega⟩,
          Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right p.1 p.2, by omega⟩⟩
    have hterm : ∀ p ∈ (Finset.Icc 1 Z₁ ×ˢ Finset.Icc 1 Z₂).filter (fun p ↦ lcmPair p = d),
        (if (p.1 : ℤ) ∣ n then (p.1.divisors.card : ℝ) ^ a else 0) *
          (if (p.2 : ℤ) ∣ n then (p.2.divisors.card : ℝ) ^ b else 0) ≤
        (d.divisors.card : ℝ) ^ (a + b) := by
      intro p hp
      obtain ⟨_, hlcm⟩ := Finset.mem_filter.mp hp
      have hc1 : p.1.divisors.card ≤ d.divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (hlcm ▸ Nat.dvd_lcm_left _ _))
      have hc2 : p.2.divisors.card ≤ d.divisors.card :=
        Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) (hlcm ▸ Nat.dvd_lcm_right _ _))
      have hp1_le : (if (p.1 : ℤ) ∣ n then (p.1.divisors.card : ℝ) ^ a else 0) ≤
          (d.divisors.card : ℝ) ^ a := by
        split_ifs
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc1) a
        · positivity
      have hp2_le : (if (p.2 : ℤ) ∣ n then (p.2.divisors.card : ℝ) ^ b else 0) ≤
          (d.divisors.card : ℝ) ^ b := by
        split_ifs
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc2) b
        · positivity
      calc _ ≤ (d.divisors.card : ℝ) ^ a * (d.divisors.card : ℝ) ^ b :=
            mul_le_mul hp1_le hp2_le (by split_ifs <;> positivity) (by positivity)
        _ = (d.divisors.card : ℝ) ^ (a + b) := (pow_add _ a b).symm
    calc ∑ p ∈ (Finset.Icc 1 Z₁ ×ˢ Finset.Icc 1 Z₂).filter (fun p ↦ lcmPair p = d),
            (if (p.1 : ℤ) ∣ n then (p.1.divisors.card : ℝ) ^ a else 0) *
              (if (p.2 : ℤ) ∣ n then (p.2.divisors.card : ℝ) ^ b else 0)
        ≤ ∑ _p ∈ (Finset.Icc 1 Z₁ ×ˢ Finset.Icc 1 Z₂).filter (fun p ↦ lcmPair p = d),
            (d.divisors.card : ℝ) ^ (a + b) := Finset.sum_le_sum hterm
      _ ≤ ∑ _p ∈ d.divisors ×ˢ d.divisors, (d.divisors.card : ℝ) ^ (a + b) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (d.divisors.card : ℝ) ^ (a + b + 2) := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
          push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn]
    refine le_of_eq (Finset.sum_eq_zero fun p hp ↦ ?_)
    obtain ⟨_, hlcm⟩ := Finset.mem_filter.mp hp
    have hnot : ¬ ((p.1 : ℤ) ∣ n ∧ (p.2 : ℤ) ∣ n) := by
      rintro ⟨h1, h2⟩
      apply hdn
      rw [← hlcm, Int.ofNat_dvd_left]
      exact Nat.lcm_dvd (Int.ofNat_dvd_left.mp h1) (Int.ofNat_dvd_left.mp h2)
    by_cases h1 : (p.1 : ℤ) ∣ n <;> by_cases h2 : (p.2 : ℤ) ∣ n
    · exact absurd ⟨h1, h2⟩ hnot
    · simp [h2]
    · simp [h1]
    · simp [h1]

private lemma pow_dvdDivisorSum_le {Z m : ℕ} (hm : 1 ≤ m) (n : ℤ) :
    (dvdDivisorSum Z 3 n) ^ m ≤ dvdDivisorSum (Z ^ m) (5 * m) n := by
  induction m, hm using Nat.le_induction with
  | base =>
      simp only [pow_one, mul_one, dvdDivisorSum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hcard1 : 1 ≤ d.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      split_ifs
      · exact pow_le_pow_right₀ (by exact_mod_cast hcard1) (by omega)
      · exact le_rfl
  | succ k hk ih =>
      calc (dvdDivisorSum Z 3 n) ^ (k + 1)
          = (dvdDivisorSum Z 3 n) ^ k * dvdDivisorSum Z 3 n := pow_succ _ k
        _ ≤ dvdDivisorSum (Z ^ k) (5 * k) n * dvdDivisorSum Z 3 n :=
            mul_le_mul_of_nonneg_right ih (dvdDivisorSum_nonneg Z 3 n)
        _ ≤ dvdDivisorSum (Z ^ k * Z) (5 * k + 3 + 2) n := mul_dvdDivisorSum_le _ _ _ _ n
        _ = dvdDivisorSum (Z ^ (k + 1)) (5 * (k + 1)) n := by
            ring_nf

private lemma card_Ico_dvd_le (a : ℤ) (L d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ico a (a + (L : ℤ))).filter (fun n ↦ (d : ℤ) ∣ n)).card ≤ L / d + 1 := by
  let S := (Finset.Ico a (a + (L : ℤ))).filter (fun n ↦ (d : ℤ) ∣ n)
  change S.card ≤ L / d + 1
  by_cases hS : S = ∅
  · simp [hS]
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let n₀ : ℤ := S.min' hne
  have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hne
  obtain ⟨hn₀_Ico, hn₀_dvd⟩ := Finset.mem_filter.mp hn₀_mem
  have hd_pos : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
  let quotFn : ℤ → ℕ := fun n ↦ ((n - n₀) / (d : ℤ)).toNat
  have hinj : Set.InjOn quotFn ↑S := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only [quotFn] at heq
    obtain ⟨_, h1_dvd⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨_, h2_dvd⟩ := Finset.mem_filter.mp hn₂
    have h1_ge : n₀ ≤ n₁ := Finset.min'_le S n₁ hn₁
    have h2_ge : n₀ ≤ n₂ := Finset.min'_le S n₂ hn₂
    have h1_sub : (d : ℤ) ∣ n₁ - n₀ := dvd_sub h1_dvd hn₀_dvd
    have h2_sub : (d : ℤ) ∣ n₂ - n₀ := dvd_sub h2_dvd hn₀_dvd
    have hq1_nn : 0 ≤ (n₁ - n₀) / (d : ℤ) := Int.ediv_nonneg (by omega) hd_pos.le
    have hq2_nn : 0 ≤ (n₂ - n₀) / (d : ℤ) := Int.ediv_nonneg (by omega) hd_pos.le
    have hq_eq : (n₁ - n₀) / (d : ℤ) = (n₂ - n₀) / (d : ℤ) := by
      have hc := congrArg (Nat.cast : ℕ → ℤ) heq
      rwa [Int.toNat_of_nonneg hq1_nn, Int.toNat_of_nonneg hq2_nn] at hc
    have hsub_eq : n₁ - n₀ = n₂ - n₀ := by
      rw [← Int.ediv_mul_cancel h1_sub, hq_eq, Int.ediv_mul_cancel h2_sub]
    omega
  have hmaps : S.image quotFn ⊆ Finset.range (L / d + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hn_Ico, _⟩ := Finset.mem_filter.mp hn
    have hn_ge : n₀ ≤ n := Finset.min'_le S n hn
    have hn₀_lo : a ≤ n₀ := (Finset.mem_Ico.mp hn₀_Ico).1
    have hn_hi : n < a + (L : ℤ) := (Finset.mem_Ico.mp hn_Ico).2
    have hsub_lt : n - n₀ < (L : ℤ) := by omega
    have hdiv_le : (n - n₀) / (d : ℤ) ≤ ((L / d : ℕ) : ℤ) := by
      rw [Int.natCast_ediv]
      exact Int.ediv_le_ediv hd_pos (by omega)
    rw [Finset.mem_range]
    have hq_nn : 0 ≤ (n - n₀) / (d : ℤ) := Int.ediv_nonneg (by omega) hd_pos.le
    have hq_le : ((n - n₀) / (d : ℤ)).toNat ≤ L / d := by
      have hc : (((n - n₀) / (d : ℤ)).toNat : ℤ) ≤ ((L / d : ℕ) : ℤ) := by
        rwa [Int.toNat_of_nonneg hq_nn]
      exact_mod_cast hc
    dsimp only [quotFn]
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hmaps).trans (by simp)

/-- Logarithmic exponent $8m + 2^{5m}$ in the $m$-th moment estimate. -/
def momentExp (m : ℕ) : ℕ := 8 * m + 2 ^ (5 * m)

/-- Definitional equality for `momentExp`. -/
theorem momentExp_def (m : ℕ) : momentExp m = 8 * m + 2 ^ (5 * m) := by rfl

/-- Leading constant $2 m^{2^{5m}}$ in the $m$-th moment estimate. -/
noncomputable def momentConst (m : ℕ) : ℝ := 2 * (m : ℝ) ^ (2 ^ (5 * m))

/-- Positivity of `momentConst m` for $m \ge 1$. -/
theorem momentConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < momentConst m := by
  dsimp [momentConst]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

/-- The $m$-th moment of a Ramanujan-sum linear combination on an interval $[a, a + L)$ with
$L \ge Z^m$. -/
theorem ico_moment_ramZ_le (a : ℤ) {L Z m : ℕ} (hZ : 1 ≤ Z) (hm : 1 ≤ m) (hZL : Z ^ m ≤ L)
    {w : ℕ → ℝ} (hw : ∀ q ∈ Finset.Icc 1 Z, |w q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ)) :
    (unifAvg (Finset.Ico a (a + (L : ℤ)))
      (fun n ↦ ((|∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m : ℝ) : ℂ))).re ≤
      momentConst m * (Real.log (Z : ℝ) + 1) ^ (momentExp m) := by
  have hL_pos : 1 ≤ L := (Nat.one_le_pow m Z hZ).trans hZL
  have hL_pos_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hcard_Ico : ((Finset.Ico a (a + (L : ℤ))).card : ℝ) = (L : ℝ) := by
    simp [Int.card_Ico]
  rw [unifAvg_ofReal_re, hcard_Ico]
  let I := Finset.Ico a (a + (L : ℤ))
  have hpt : ∀ n ∈ I,
      |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m ≤
        (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n := fun n _ ↦ by
    calc |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m
        ≤ ((Real.log (Z : ℝ) + 1) ^ 8 * dvdDivisorSum Z 3 n) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sum_ramZ_le_dvdDivisorSum hZ hw n) m
      _ = (Real.log (Z : ℝ) + 1) ^ (8 * m) * (dvdDivisorSum Z 3 n) ^ m := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n :=
          mul_le_mul_of_nonneg_left (pow_dvdDivisorSum_le hm n) (by positivity)
  have hsum_dvd : (L : ℝ)⁻¹ * ∑ n ∈ I, dvdDivisorSum (Z ^ m) (5 * m) n ≤
      2 * (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) := by
    simp only [dvdDivisorSum]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ d ∈ Finset.Icc 1 (Z ^ m),
            (L : ℝ)⁻¹ * ∑ n ∈ I, (if (d : ℤ) ∣ n then (d.divisors.card : ℝ) ^ (5 * m) else 0)
        ≤ ∑ d ∈ Finset.Icc 1 (Z ^ m), 2 * ((d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨hd1, hdZm⟩ := Finset.mem_Icc.mp hd
          have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hdL : d ≤ L := hdZm.trans hZL
          have hcard_le :
              ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) ≤ 2 * ((L : ℝ) / (d : ℝ)) := by
            have hc1 : ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) ≤ ((L / d + 1 : ℕ) : ℝ) := by
              exact_mod_cast card_Ico_dvd_le a L d hd1
            have hc2 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := Nat.cast_div_le
            have hc3 : (1 : ℝ) ≤ (L : ℝ) / (d : ℝ) :=
              (one_le_div hd_pos_r).mpr (by exact_mod_cast hdL)
            push_cast at hc1
            linarith
          have hfilter_sum : ∑ n ∈ I, (if (d : ℤ) ∣ n then (d.divisors.card : ℝ) ^ (5 * m) else 0) =
              ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) * (d.divisors.card : ℝ) ^ (5 * m) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hfilter_sum]
          calc (L : ℝ)⁻¹ * (((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) *
                  (d.divisors.card : ℝ) ^ (5 * m))
              ≤ (L : ℝ)⁻¹ * ((2 * ((L : ℝ) / (d : ℝ))) * (d.divisors.card : ℝ) ^ (5 * m)) := by
                gcongr
            _ = 2 * ((d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ)) := by
                field_simp [hL_pos_r.ne', hd_pos_r.ne']
      _ = 2 * ∑ d ∈ Finset.Icc 1 (Z ^ m), (d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) := by
          have hmom := Nat.sum_Icc_card_divisors_pow_div_le (Nat.one_le_pow m Z hZ) (5 * m)
          exact mul_le_mul_of_nonneg_left hmom (by norm_num)
  have hlogZm : (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) ≤
      (m : ℝ) ^ (2 ^ (5 * m)) * (Real.log (Z : ℝ) + 1) ^ (2 ^ (5 * m)) := by
    have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_natCast_nonneg Z
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlin : Real.log ((Z ^ m : ℕ) : ℝ) + 1 ≤ (m : ℝ) * (Real.log (Z : ℝ) + 1) := by
      rw [Nat.cast_pow, Real.log_pow]
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin _
  calc (L : ℝ)⁻¹ * ∑ n ∈ I, |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m
      ≤ (L : ℝ)⁻¹ * ∑ n ∈ I,
          (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (Real.log (Z : ℝ) + 1) ^ (8 * m) *
          ((L : ℝ)⁻¹ * ∑ n ∈ I, dvdDivisorSum (Z ^ m) (5 * m) n) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Real.log (Z : ℝ) + 1) ^ (8 * m) *
          (2 * ((m : ℝ) ^ (2 ^ (5 * m)) * (Real.log (Z : ℝ) + 1) ^ (2 ^ (5 * m)))) :=
        mul_le_mul_of_nonneg_left
          (hsum_dvd.trans (mul_le_mul_of_nonneg_left hlogZm (by norm_num))) (by positivity)
    _ = momentConst m * (Real.log (Z : ℝ) + 1) ^ (momentExp m) := by
        dsimp [momentConst, momentExp]
        rw [pow_add]
        ring

/-- Unconditional $m$-th moment estimate for a Ramanujan-sum linear combination on
$[X, 2X)$ for any $X \ge 2$ and $Z, m \ge 1$. -/
theorem dyadic_moment_ramZ_le {X : ℝ} (hX : 2 ≤ X) {Z m : ℕ} (hZ : 1 ≤ Z) (hm : 1 ≤ m)
    {w : ℕ → ℝ} (hw : ∀ q ∈ Finset.Icc 1 Z, |w q| ≤ (q.divisors.card : ℝ) ^ 3 / (q : ℝ)) :
    (unifAvg (dyadicInterval X)
      (fun x ↦ ((|∑ q ∈ Finset.Icc 1 Z, w q * ramZ q (x : ℤ)| ^ m : ℝ) : ℂ))).re ≤
      (3 / 2 : ℝ) * momentConst m * (Real.log (Z : ℝ) + 1) ^ (momentExp m) := by
  let a : ℤ := (⌈X⌉₊ : ℤ)
  let L : ℕ := (dyadicInterval X).card
  obtain ⟨hL_pos, _, _⟩ := card_dyadicInterval_bounds hX
  have hL_pos_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hceil_le_L1 : ⌈X⌉₊ ≤ L + 1 := by
    have hc1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hc2 : 2 * X ≤ (⌈2 * X⌉₊ : ℝ) := by linarith [Nat.le_ceil (2 * X)]
    have hlt : 2 * ⌈X⌉₊ < ⌈2 * X⌉₊ + 2 := by
      have : ((2 * ⌈X⌉₊ : ℕ) : ℝ) < ((⌈2 * X⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hL_eq : L = ⌈2 * X⌉₊ - ⌈X⌉₊ := by dsimp [L]; rw [dyadicInterval_def, Nat.card_Ico]
    omega
  let I := Finset.Ico a (a + (L : ℤ))
  have hcard_Ico_c : ((I.card : ℂ)) = (((dyadicInterval X).card : ℂ)) := by
    simp [I, Int.card_Ico, L]
  have heq : unifAvg (dyadicInterval X)
        (fun x ↦ ((|∑ q ∈ Finset.Icc 1 Z, w q * ramZ q (x : ℤ)| ^ m : ℝ) : ℂ)) =
      unifAvg I (fun n ↦ ((|∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m : ℝ) : ℂ)) := by
    rw [unifAvg_def, unifAvg_def, hcard_Ico_c]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ (x : ℤ)) (fun x hx ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun n hn ↦ ⟨n.toNat, ?_, by rw [Finset.mem_Ico] at hn; dsimp [I, a] at hn; omega⟩)
      (fun _ _ ↦ rfl)
    · rw [dyadicInterval_def, Finset.mem_Ico] at hx
      rw [Finset.mem_Ico]; dsimp [I, a, L]; rw [dyadicInterval_def, Nat.card_Ico]; omega
    · rw [Finset.mem_Ico] at hn; rw [dyadicInterval_def, Finset.mem_Ico]
      dsimp [I, a, L] at hn; rw [dyadicInterval_def, Nat.card_Ico] at hn; omega
  have hcard_Ico_L : (I.card : ℝ) = (L : ℝ) := by simp [I, Int.card_Ico]
  rw [heq, unifAvg_ofReal_re, hcard_Ico_L]
  have hpt : ∀ n ∈ I,
      |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m ≤
        (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n := fun n _ ↦ by
    calc |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m
        ≤ ((Real.log (Z : ℝ) + 1) ^ 8 * dvdDivisorSum Z 3 n) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sum_ramZ_le_dvdDivisorSum hZ hw n) m
      _ = (Real.log (Z : ℝ) + 1) ^ (8 * m) * (dvdDivisorSum Z 3 n) ^ m := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n :=
          mul_le_mul_of_nonneg_left (pow_dvdDivisorSum_le hm n) (by positivity)
  have hsum_dvd : (L : ℝ)⁻¹ * ∑ n ∈ I, dvdDivisorSum (Z ^ m) (5 * m) n ≤
      3 * (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) := by
    simp only [dvdDivisorSum]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ d ∈ Finset.Icc 1 (Z ^ m),
            (L : ℝ)⁻¹ * ∑ n ∈ I, (if (d : ℤ) ∣ n then (d.divisors.card : ℝ) ^ (5 * m) else 0)
        ≤ ∑ d ∈ Finset.Icc 1 (Z ^ m), 3 * ((d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
          have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
          have hcard_le :
              ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) ≤ 3 * ((L : ℝ) / (d : ℝ)) := by
            by_cases hd2L : 2 * L < d
            · have hemp : I.filter (fun n ↦ (d : ℤ) ∣ n) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro n hn hdn
                rw [Finset.mem_Ico] at hn
                have hn_pos : 1 ≤ n.toNat := by
                  have : 1 ≤ ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
                  dsimp [a, L] at hn ⊢; omega
                have hn_lt : n.toNat < d := by
                  have hL_eq : L = ⌈2 * X⌉₊ - ⌈X⌉₊ := by
                    dsimp [L]; rw [dyadicInterval_def, Nat.card_Ico]
                  dsimp [a] at hn; omega
                have hd_nat : d ∣ n.toNat := by
                  have hnc : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by dsimp [a] at hn; omega)
                  rw [← hnc, Int.ofNat_dvd] at hdn
                  exact hdn
                exact Nat.not_dvd_of_pos_of_lt hn_pos hn_lt hd_nat
              rw [hemp, Finset.card_empty, Nat.cast_zero]
              positivity
            · push Not at hd2L
              have hc1 : ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) ≤ ((L / d + 1 : ℕ) : ℝ) := by
                exact_mod_cast card_Ico_dvd_le a L d hd1
              have hc2 : ((L / d : ℕ) : ℝ) ≤ (L : ℝ) / (d : ℝ) := Nat.cast_div_le
              have hc3 : (1 : ℝ) ≤ 2 * ((L : ℝ) / (d : ℝ)) := by
                rw [← mul_div_assoc, one_le_div hd_pos_r]
                exact_mod_cast hd2L
              push_cast at hc1
              linarith
          have hfilter_sum : ∑ n ∈ I, (if (d : ℤ) ∣ n then (d.divisors.card : ℝ) ^ (5 * m) else 0) =
              ((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) * (d.divisors.card : ℝ) ^ (5 * m) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hfilter_sum]
          calc (L : ℝ)⁻¹ * (((I.filter (fun n ↦ (d : ℤ) ∣ n)).card : ℝ) *
                  (d.divisors.card : ℝ) ^ (5 * m))
              ≤ (L : ℝ)⁻¹ * ((3 * ((L : ℝ) / (d : ℝ))) * (d.divisors.card : ℝ) ^ (5 * m)) := by
                gcongr
            _ = 3 * ((d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ)) := by
                field_simp [hL_pos_r.ne', hd_pos_r.ne']
      _ = 3 * ∑ d ∈ Finset.Icc 1 (Z ^ m), (d.divisors.card : ℝ) ^ (5 * m) / (d : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) := by
          have hmom := Nat.sum_Icc_card_divisors_pow_div_le (Nat.one_le_pow m Z hZ) (5 * m)
          exact mul_le_mul_of_nonneg_left hmom (by norm_num)
  have hlogZm : (Real.log ((Z ^ m : ℕ) : ℝ) + 1) ^ (2 ^ (5 * m)) ≤
      (m : ℝ) ^ (2 ^ (5 * m)) * (Real.log (Z : ℝ) + 1) ^ (2 ^ (5 * m)) := by
    have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr hZ
    have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_natCast_nonneg Z
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlin : Real.log ((Z ^ m : ℕ) : ℝ) + 1 ≤ (m : ℝ) * (Real.log (Z : ℝ) + 1) := by
      rw [Nat.cast_pow, Real.log_pow]
      nlinarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin _
  calc (L : ℝ)⁻¹ * ∑ n ∈ I, |∑ q ∈ Finset.Icc 1 Z, w q * ramZ q n| ^ m
      ≤ (L : ℝ)⁻¹ * ∑ n ∈ I,
          (Real.log (Z : ℝ) + 1) ^ (8 * m) * dvdDivisorSum (Z ^ m) (5 * m) n :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (Real.log (Z : ℝ) + 1) ^ (8 * m) *
          ((L : ℝ)⁻¹ * ∑ n ∈ I, dvdDivisorSum (Z ^ m) (5 * m) n) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (Real.log (Z : ℝ) + 1) ^ (8 * m) *
          (3 * ((m : ℝ) ^ (2 ^ (5 * m)) * (Real.log (Z : ℝ) + 1) ^ (2 ^ (5 * m)))) :=
        mul_le_mul_of_nonneg_left
          (hsum_dvd.trans (mul_le_mul_of_nonneg_left hlogZm (by norm_num))) (by positivity)
    _ = (3 / 2 : ℝ) * momentConst m * (Real.log (Z : ℝ) + 1) ^ (momentExp m) := by
        dsimp [momentConst, momentExp]
        rw [pow_add]
        ring

end Papers.arxiv_2511_09365
