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

public import Papers.arxiv_2511_23308.DoubleHarmonicLift

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Floor-Weighted Power-Harmonic Congruences and Residue-Restricted Double Sums

Mod-$p$ congruences for $\sum_{a=1, (a,p)=1}^{np-1} a^{-k} \lfloor am/p \rfloor$ ($k = 0$,
$1 \le k \le p - 2$, and uniform $k = 3$ for every odd prime $p \ge 3$) together with mod-$p$ and
mod-$p^\alpha$ congruences for $T(m, n p^\alpha; p)$ from Jiaqi Wang and Rong Ma, *On a kind of
generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.coprimeFloorHarmonic_zero_modEq`
* `Papers.arxiv_2511_23308.coprimeFloorHarmonic_even_modEq_zero`
* `Papers.arxiv_2511_23308.coprimeFloorHarmonic_odd_modEq`
* `Papers.arxiv_2511_23308.coprimeFloorHarmonic_three_modEq`
* `Papers.arxiv_2511_23308.tSum_modEq_bernoulli`
* `Papers.arxiv_2511_23308.tSum_pow_modEq_bernoulli`
* `Papers.arxiv_2511_23308.coprimeFloorHarmonic_zero_counterexample`

## Source correspondence

* `main__3_.tex` Section 2, Lemma 2.4 (lines 451–484): `coprimeFloorHarmonic_zero_modEq`,
  `coprimeFloorHarmonic_even_modEq_zero`, `coprimeFloorHarmonic_odd_modEq`,
  `coprimeFloorHarmonic_three_modEq`, `coprimeFloorHarmonic_zero_counterexample`.
* `main__3_.tex` Section 2, Note after Lemma 2.4, Eq. (2.12) (lines 485–488):
  `tSum_modEq_bernoulli`.
* `main__3_.tex` Section 2, Lemma 2.5 (lines 490–522): `tSum_pow_modEq_bernoulli`.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

/-! ### Section A: Floor-Weighted Power-Harmonic Congruences -/

private lemma div_add_sub_prime_eq_pred {p m r : ℕ} (hp : p.Prime) (hm : m.Coprime p)
    (hr0 : 0 < r) (hrp : r < p) :
    r * m / p + (p - r) * m / p = m - 1 := by
  have hndvd : ¬ p ∣ r * m := fun hd ↦ by
    rcases hp.dvd_mul.mp hd with hpr | hpm
    · have := Nat.le_of_dvd hr0 hpr; omega
    · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
  have hModPos : 0 < r * m % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hModLt : r * m % p < p := Nat.mod_lt _ hp.pos
  have hndvd2 : ¬ p ∣ (p - r) * m := fun hd ↦ by
    rcases hp.dvd_mul.mp hd with hpr | hpm
    · have := Nat.le_of_dvd (by omega) hpr; omega
    · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
  have hModPos2 : 0 < (p - r) * m % p :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd2 (Nat.dvd_of_mod_eq_zero h0)
  have hModLt2 : (p - r) * m % p < p := Nat.mod_lt _ hp.pos
  have hSum : r * m + (p - r) * m = p * m := by
    rw [← add_mul, Nat.add_sub_cancel' hrp.le, mul_comm]
  have hDivMod1 := Nat.div_add_mod (r * m) p
  have hDivMod2 := Nat.div_add_mod ((p - r) * m) p
  have hEq : p * (r * m / p + (p - r) * m / p) + (r * m % p + (p - r) * m % p) = p * m := by
    linarith
  have hModDvd : p ∣ r * m % p + (p - r) * m % p := by
    refine (Nat.dvd_add_left (dvd_mul_right p (r * m / p + (p - r) * m / p))).mp ?_
    rw [add_comm, hEq]; exact dvd_mul_right p m
  obtain ⟨k, hk⟩ := hModDvd
  have hkEq : k = 1 := by nlinarith
  rw [hkEq, mul_one] at hk
  have hMul : p * (r * m / p + (p - r) * m / p) = p * (m - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  exact Nat.eq_of_mul_eq_mul_left hp.pos hMul

/-- For any odd prime $p$ and $n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$,
$$\sum_{\substack{a=1 \\ (a,p)=1}}^{np - 1} \lfloor \tfrac{am}{p} \rfloor
  \equiv -\frac{n(m - 1) + n(n - 1)m}{2} \pmod{p}.$$ -/
theorem coprimeFloorHarmonic_zero_modEq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n m : ℕ)
    (hm : m.Coprime p) :
    Rat.QModEq p (coprimeFloorHarmonic n m p 0)
      (-((n : ℚ) * ((m : ℚ) - 1) + (n : ℚ) * ((n : ℚ) - 1) * (m : ℚ)) / 2) := by
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hodd; have := hp.two_le; omega
  rcases eq_or_ne m 0 with rfl | hm0
  · exfalso; exact hp.ne_one (by simpa using hm)
  have hIntL := isModIntegral_coprimeFloorHarmonic n m p 0
  have h2Cop : (2 : ℕ).Coprime p := natCast_coprime_of_lt (k := 2) hp (by decide) (by omega)
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := isUnit_zmod_of_coprime h2Cop
  have hIntR : Rat.IsModIntegral p
      (-((n : ℚ) * ((m : ℚ) - 1) + (n : ℚ) * ((n : ℚ) - 1) * (m : ℚ)) / 2) := by
    have hNum : Rat.IsModIntegral p
        (((-(((n : ℤ) * ((m : ℤ) - 1) + (n : ℤ) * ((n : ℤ) - 1) * (m : ℤ))) : ℤ) : ℚ)) :=
      Rat.isModIntegral_intCast p _
    simpa [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using
      hNum.div_natCast (by decide) h2Cop
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR]
  have hRVal : Rat.zmodOf p
      (-((n : ℚ) * ((m : ℚ) - 1) + (n : ℚ) * ((n : ℚ) - 1) * (m : ℚ)) / 2) =
      -(((n : ZMod p) * ((m : ZMod p) - 1) + (n : ZMod p) * ((n : ZMod p) - 1) * (m : ZMod p)) *
        ((2 : ℕ) : ZMod p)⁻¹) := by
    have hEq : -((n : ℚ) * ((m : ℚ) - 1) + (n : ℚ) * ((n : ℚ) - 1) * (m : ℚ)) / 2 =
        ((-(((n : ℤ) * ((m : ℤ) - 1) + (n : ℤ) * ((n : ℤ) - 1) * (m : ℤ))) : ℤ) : ℚ) /
          ((2 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hEq, zmodOf_div_of_coprime (by decide) h2Cop]; push_cast; ring
  have hLVal : Rat.zmodOf p (coprimeFloorHarmonic n m p 0) =
      ∑ a ∈ coprimeIoo (n * p) p, ((a * m / p : ℕ) : ZMod p) := by
    rw [coprimeFloorHarmonic_def, Rat.zmodOf_sum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [pow_zero, inv_one, one_mul, Rat.zmodOf_natCast]
    · intro a _; simp [pow_zero, inv_one, one_mul]
  rw [hLVal, hRVal, coprimeIoo_mul_prime_sum_eq hp n]
  have hTerm : ∀ r ∈ Finset.Ioo 0 p, ∀ b ∈ Finset.range n,
      (((r + b * p) * m / p : ℕ) : ZMod p) = ((r * m / p : ℕ) : ZMod p) + (b * m : ZMod p) := by
    intro r _ b _
    have hNat : (r + b * p) * m / p = r * m / p + b * m := by
      rw [add_mul, mul_assoc b p m, mul_comm p m, ← mul_assoc b m p,
        Nat.add_mul_div_right _ _ hp.pos]
    rw [hNat, Nat.cast_add, Nat.cast_mul]
  have hInner : ∀ r ∈ Finset.Ioo 0 p,
      (∑ b ∈ Finset.range n, (((r + b * p) * m / p : ℕ) : ZMod p)) =
        (n : ZMod p) * ((r * m / p : ℕ) : ZMod p) +
          (∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p) := by
    intro r hr
    rw [Finset.sum_congr rfl (hTerm r hr), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Ioo]
  refine hu2.mul_left_cancel ?_
  have h2SumR : ((2 : ℕ) : ZMod p) * ∑ r ∈ Finset.Ioo 0 p, ((r * m / p : ℕ) : ZMod p) =
      -((m : ZMod p) - 1) := by
    rw [show ((2 : ℕ) : ZMod p) = 1 + 1 by norm_num, add_mul, one_mul]
    have hFlip : (∑ r ∈ Finset.Ioo 0 p, ((r * m / p : ℕ) : ZMod p)) =
        ∑ r ∈ Finset.Ioo 0 p, (((p - r) * m / p : ℕ) : ZMod p) := by
      refine Finset.sum_bij' (fun r _ ↦ p - r) (fun r _ ↦ p - r)
        (fun r hr ↦ by rw [Finset.mem_Ioo] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ioo] at hr ⊢; omega)
        (fun r hr ↦ by rw [Finset.mem_Ioo] at hr; omega)
        (fun r hr ↦ by rw [Finset.mem_Ioo] at hr; omega)
        (fun r hr ↦ by rw [Finset.mem_Ioo] at hr; rw [Nat.sub_sub_self hr.2.le])
    conv_lhs => rhs; rw [hFlip]
    rw [← Finset.sum_add_distrib]
    have hPair : ∀ r ∈ Finset.Ioo 0 p,
        ((r * m / p : ℕ) : ZMod p) + (((p - r) * m / p : ℕ) : ZMod p) = (m : ZMod p) - 1 := by
      intro r hr
      rw [← Nat.cast_add, div_add_sub_prime_eq_pred hp hm (Finset.mem_Ioo.mp hr).1
        (Finset.mem_Ioo.mp hr).2, Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_congr rfl hPair, Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p,
      Nat.cast_zero, sub_zero, Nat.cast_one]
    ring
  have h2SumB : ((2 : ℕ) : ZMod p) * ∑ b ∈ Finset.range n, (b : ZMod p) =
      (n : ZMod p) * ((n : ZMod p) - 1) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hNat : 2 * ∑ b ∈ Finset.range n, b = n * (n - 1) := by
        rw [Finset.sum_range_id]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hCast := congrArg (Nat.cast : ℕ → ZMod p) hNat
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hCast
      exact hCast
  have hCard : ((p - 0 - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p,
      Nat.cast_zero, sub_zero, Nat.cast_one]; ring
  have hMul2Inv : ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  calc ((2 : ℕ) : ZMod p) * ((n : ZMod p) * ∑ x ∈ Finset.Ioo 0 p, ↑(x * m / p) +
        (p - 0 - 1) • ((∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p)))
      = (n : ZMod p) * (((2 : ℕ) : ZMod p) * ∑ x ∈ Finset.Ioo 0 p, ↑(x * m / p)) +
          ((p - 0 - 1 : ℕ) : ZMod p) * (((2 : ℕ) : ZMod p) * ∑ b ∈ Finset.range n, (b : ZMod p)) *
            (m : ZMod p) := by
        rw [nsmul_eq_mul]; ring
    _ = (n : ZMod p) * (-((m : ZMod p) - 1)) +
          (-1) * ((n : ZMod p) * ((n : ZMod p) - 1)) * (m : ZMod p) := by
        rw [h2SumR, hCard, h2SumB]
    _ = -((n : ZMod p) * ((m : ZMod p) - 1) + (n : ZMod p) * ((n : ZMod p) - 1) * (m : ZMod p)) *
          (((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p)⁻¹) := by
        rw [hMul2Inv, mul_one]; ring
    _ = ((2 : ℕ) : ZMod p) * -(((n : ZMod p) * ((m : ZMod p) - 1) +
          (n : ZMod p) * ((n : ZMod p) - 1) * (m : ZMod p)) * ((2 : ℕ) : ZMod p)⁻¹) := by
        ring

private lemma coprimeFloorHarmonic_single_prime_zmod {p k : ℕ} (hp : p.Prime)
    (n m : ℕ) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    Rat.zmodOf p (coprimeFloorHarmonic n m p k) =
      (n : ZMod p) * ∑ r ∈ Finset.Ioo 0 p, ((r : ZMod p)⁻¹) ^ k * ((r * m / p : ℕ) : ZMod p) := by
  have hp3 : 3 ≤ p := by omega
  rw [coprimeFloorHarmonic_def, Rat.zmodOf_sum]
  swap
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    exact (((Rat.isModIntegral_one p).div_natCast ha0 (mem_coprimeIoo.mp ha).2.2).pow k |>.congr
      (by ring)).mul (Rat.isModIntegral_natCast p _)
  have hTermZ : (∑ a ∈ coprimeIoo (n * p) p,
      Rat.zmodOf p (((a : ℚ) ^ k)⁻¹ * ((a * m / p : ℕ) : ℚ))) =
      ∑ a ∈ coprimeIoo (n * p) p, ((a : ZMod p)⁻¹) ^ k * ((a * m / p : ℕ) : ZMod p) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    have hAInt : Rat.IsModIntegral p (((a : ℚ) ^ k)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one p).div_natCast ha0 haC).pow k
    rw [zmodOf_mul hAInt (Rat.isModIntegral_natCast p _), Rat.zmodOf_natCast]
    congr 1
    simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum p k {a} fun _ hx ↦ by
      rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haC⟩
  rw [hTermZ, coprimeIoo_mul_prime_sum_eq hp n]
  have hBlock : ∀ r ∈ Finset.Ioo 0 p,
      (∑ b ∈ Finset.range n,
        (((r + b * p : ℕ) : ZMod p)⁻¹) ^ k * (((r + b * p) * m / p : ℕ) : ZMod p)) =
      (n : ZMod p) * ((r : ZMod p)⁻¹) ^ k * ((r * m / p : ℕ) : ZMod p) +
        ((r : ZMod p)⁻¹) ^ k * (∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p) := by
    intro r _
    have hEach : ∀ b ∈ Finset.range n,
        (((r + b * p : ℕ) : ZMod p)⁻¹) ^ k * (((r + b * p) * m / p : ℕ) : ZMod p) =
        ((r : ZMod p)⁻¹) ^ k * ((r * m / p : ℕ) : ZMod p) +
          ((r : ZMod p)⁻¹) ^ k * (b : ZMod p) * (m : ZMod p) := fun b _ ↦ by
      have hCast : ((r + b * p : ℕ) : ZMod p) = (r : ZMod p) := by
        push_cast; simp [CharP.cast_eq_zero]
      have hDiv : (r + b * p) * m / p = r * m / p + b * m := by
        rw [add_mul, mul_assoc b p m, mul_comm p m, ← mul_assoc b m p,
          Nat.add_mul_div_right _ _ hp.pos]
      rw [hCast, hDiv, Nat.cast_add, Nat.cast_mul]; ring
    rw [Finset.sum_congr rfl hEach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl hBlock, Finset.sum_add_distrib]
  have hVanish : (∑ r ∈ Finset.Ioo 0 p,
      ((r : ZMod p)⁻¹) ^ k * (∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p)) = 0 := by
    have hOut : (∑ r ∈ Finset.Ioo 0 p,
        ((r : ZMod p)⁻¹) ^ k * (∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p)) =
        ((∑ b ∈ Finset.range n, (b : ZMod p)) * (m : ZMod p)) *
          ∑ r ∈ Finset.Ioo 0 p, ((r : ZMod p)⁻¹) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hOut, zmod_sum_Ioo_inv_pow_eq_zero hp hk1 (by omega), mul_zero]
  rw [hVanish, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma faulhaber_mod_prime_sq {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs2 : 2 ≤ s) (hsLt : s ≤ p - 1) :
    Rat.QModEq (p ^ 2) (∑ r ∈ Finset.Ioo 0 p, (r : ℚ) ^ s) ((p : ℚ) * bernoulli s) := by
  have hRange : (∑ r ∈ Finset.Ioo 0 p, (r : ℚ) ^ s) = ∑ r ∈ Finset.range p, (r : ℚ) ^ s := by
    symm
    have hEq : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hEq, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  rw [hRange, sum_range_pow, Finset.sum_range_succ]
  have hLast : bernoulli s * ((s + 1).choose s : ℚ) * (p : ℚ) ^ (s + 1 - s) / ((s : ℚ) + 1) =
      (p : ℚ) * bernoulli s := by
    have hChoose : (s + 1).choose s = s + 1 := Nat.choose_succ_self_right s
    rw [hChoose, Nat.add_sub_cancel_left, pow_one]
    have hsNe : (s : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hsNe]
  rw [hLast]
  have hpNe : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hTerm : ∀ i ∈ Finset.range s,
      Rat.IsModIntegral (p ^ 2)
        (bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
          ((s : ℚ) + 1) / ((p ^ 2 : ℕ) : ℚ)) ∧
      Rat.QModEq (p ^ 2)
        (bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1)) 0 := by
    intro i hi
    have hiLt : i < s := Finset.mem_range.mp hi
    have hiP : i < p - 1 := by omega
    have hBi : Rat.IsModIntegral (p ^ 2) (bernoulli i) :=
      (isModIntegral_bernoulli_of_lt hp hiP).pow_right 2
    have hpPow : (p : ℚ) ^ (s + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (s - 1 - i) := by
      rw [← pow_add, show 2 + (s - 1 - i) = s + 1 - i by omega]
    have hDivInt : Rat.IsModIntegral (p ^ 2)
        (((s + 1).choose i : ℚ) / ((s : ℚ) + 1) * (p : ℚ) ^ (s + 1 - i) / ((p ^ 2 : ℕ) : ℚ)) := by
      rcases eq_or_ne s (p - 1) with rfl | hsNe
      · have hs1 : (p - 1 : ℕ) + 1 = p := by omega
        have hs1Q : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hs1
        rw [hs1, hs1Q]
        rcases eq_or_ne i 0 with rfl | hi0
        · have hEq : ((p.choose 0 : ℚ) / (p : ℚ) * (p : ℚ) ^ (p - 0) /
                ((p ^ 2 : ℕ) : ℚ)) = (p : ℚ) ^ (p - 3) := by
            rw [Nat.choose_zero_right, Nat.cast_one, show p - 0 = (p - 3) + 3 by omega, pow_add]
            push_cast; field_simp [hpNe]
          rw [hEq]; exact (Rat.isModIntegral_natCast _ p).pow _
        · have hDvd : p ∣ p.choose i := hp.dvd_choose_self hi0 (by omega)
          obtain ⟨q, hq⟩ := hDvd
          have hEq : ((p.choose i : ℚ) / (p : ℚ) * (p : ℚ) ^ (p - i) /
                ((p ^ 2 : ℕ) : ℚ)) = (q : ℚ) * (p : ℚ) ^ (p - 2 - i) := by
            have hCast : (p.choose i : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hq
            have hSub : p - i = (p - 2 - i) + 2 := by omega
            rw [hCast, hSub, pow_add]; push_cast; field_simp [hpNe]
          rw [hEq]
          exact (Rat.isModIntegral_natCast _ q).mul ((Rat.isModIntegral_natCast _ p).pow _)
      · have hs1C : (s + 1).Coprime p := natCast_coprime_of_lt hp (by positivity) (by omega)
        have hEq : (((s + 1).choose i : ℚ) / ((s : ℚ) + 1) * (p : ℚ) ^ (s + 1 - i) /
              ((p ^ 2 : ℕ) : ℚ)) =
            (((s + 1).choose i : ℚ) / ((s + 1 : ℕ) : ℚ)) * (p : ℚ) ^ (s - 1 - i) := by
          rw [hpPow]; push_cast; field_simp [hpNe]
        rw [hEq]
        exact ((Rat.isModIntegral_natCast _ _).div_natCast (by omega) (hs1C.pow_right 2)).mul
          ((Rat.isModIntegral_natCast _ p).pow _)
    have hMulInt : Rat.IsModIntegral (p ^ 2)
        (bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1) /
          ((p ^ 2 : ℕ) : ℚ)) := by
      have hEq : bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1) /
            ((p ^ 2 : ℕ) : ℚ) =
          bernoulli i * (((s + 1).choose i : ℚ) / ((s : ℚ) + 1) * (p : ℚ) ^ (s + 1 - i) /
            ((p ^ 2 : ℕ) : ℚ)) := by ring
      rw [hEq]; exact hBi.mul hDivInt
    refine ⟨hMulInt, ?_⟩
    have hMod : Rat.QModEq (p ^ 2)
        (((p ^ 2 : ℕ) : ℚ) * (bernoulli i * ((s + 1).choose i : ℚ) *
          (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1) / ((p ^ 2 : ℕ) : ℚ)))
        (((p ^ 2 : ℕ) : ℚ) * 0) :=
      (Rat.QModEq.refl (p ^ 2) _).congr rfl rfl |>.trans (by
        have hInt := (Rat.isModIntegral_natCast (p ^ 2) (p ^ 2))
        rw [Rat.qModEq_iff_zmodOf_eq (hInt.mul hMulInt) (hInt.mul (Rat.isModIntegral_zero _)),
          zmodOf_mul hInt hMulInt, Rat.zmodOf_natCast, ZMod.natCast_self, zero_mul,
          zmodOf_mul hInt (Rat.isModIntegral_zero _), Rat.zmodOf_natCast, ZMod.natCast_self,
          zero_mul])
    refine hMod.congr ?_ (by ring)
    push_cast; field_simp [hpNe]
  have hSum0 : Rat.QModEq (p ^ 2)
      (∑ i ∈ Finset.range s, bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
        ((s : ℚ) + 1)) 0 := by
    have hS := Rat.QModEq.sum (s := Finset.range s) (fun i hi ↦ (hTerm i hi).2)
    simpa using hS
  have hSumInt : Rat.IsModIntegral (p ^ 2)
      (∑ i ∈ Finset.range s, bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
        ((s : ℚ) + 1)) :=
    Rat.isModIntegral_sum _ _ fun i hi ↦ by
      have hEq : bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1) =
          ((p ^ 2 : ℕ) : ℚ) * (bernoulli i * ((s + 1).choose i : ℚ) *
            (p : ℚ) ^ (s + 1 - i) / ((s : ℚ) + 1) / ((p ^ 2 : ℕ) : ℚ)) := by
        push_cast; field_simp [hpNe]
      rw [hEq]
      exact (Rat.isModIntegral_natCast _ (p ^ 2)).mul (hTerm i hi).1
  have hLHSNat : Rat.IsModIntegral (p ^ 2)
      (∑ i ∈ Finset.range s, bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
        ((s : ℚ) + 1) + (p : ℚ) * bernoulli s) := by
    rw [← hLast, ← Finset.sum_range_succ, ← sum_range_pow]
    exact Rat.isModIntegral_sum _ _ fun r _ ↦ (Rat.isModIntegral_natCast _ r).pow s
  have hPBInt : Rat.IsModIntegral (p ^ 2) ((p : ℚ) * bernoulli s) := by
    have hSub : (p : ℚ) * bernoulli s =
        (∑ i ∈ Finset.range s, bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
          ((s : ℚ) + 1) + (p : ℚ) * bernoulli s) -
        ∑ i ∈ Finset.range s, bernoulli i * ((s + 1).choose i : ℚ) * (p : ℚ) ^ (s + 1 - i) /
          ((s : ℚ) + 1) := by ring
    rw [hSub]; exact hLHSNat.sub hSumInt
  exact (hSum0.add (Rat.QModEq.refl (p ^ 2) ((p : ℚ) * bernoulli s))).congr (by ring) (by ring)

private lemma zmod_sum_Ioo_inv_pow_mul_floor {p k : ℕ} (hp : p.Prime) (m : ℕ) (hm : m.Coprime p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    (∑ r ∈ Finset.Ioo 0 p, ((r : ZMod p)⁻¹) ^ k * ((r * m / p : ℕ) : ZMod p)) =
      Rat.zmodOf p ((((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) := by
  have hp3 : 3 ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  set s := p - k
  have hs2 : 2 ≤ s := by omega
  have hsLt : s ≤ p - 1 := by omega
  have hBinom : ∀ r ∈ Finset.Ioo 0 p,
      Rat.QModEq (p ^ 2) (((r * m % p : ℕ) : ℚ) ^ s)
        (((r * m : ℕ) : ℚ) ^ s - (s : ℚ) * (p : ℚ) * ((r * m / p : ℕ) : ℚ) *
          ((r * m : ℕ) : ℚ) ^ (s - 1)) := by
    intro r _
    have hdm : p * (r * m / p) + r * m % p = r * m := Nat.div_add_mod (r * m) p
    have hLe : p * (r * m / p) ≤ r * m := by omega
    have hNat : r * m % p = r * m - p * (r * m / p) := by omega
    have hQ : ((r * m % p : ℕ) : ℚ) = ((r * m : ℕ) : ℚ) - (p : ℚ) * ((r * m / p : ℕ) : ℚ) := by
      rw [hNat, Nat.cast_sub hLe, Nat.cast_mul, Nat.cast_mul]
    rw [hQ]
    have hZmod : Rat.zmodOf (p ^ 2)
        ((((r * m : ℕ) : ℚ) - (p : ℚ) * ((r * m / p : ℕ) : ℚ)) ^ s) =
        Rat.zmodOf (p ^ 2)
          (((r * m : ℕ) : ℚ) ^ s - (s : ℚ) * (p : ℚ) * ((r * m / p : ℕ) : ℚ) *
            ((r * m : ℕ) : ℚ) ^ (s - 1)) := by
      have hP0 : ((p : ZMod (p ^ 2))) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have hSubZ : Rat.zmodOf (p ^ 2)
          ((((r * m : ℕ) : ℚ) - (p : ℚ) * ((r * m / p : ℕ) : ℚ)) ^ s) =
          (((r * m : ℕ) : ZMod (p ^ 2)) - (p : ZMod (p ^ 2)) *
            ((r * m / p : ℕ) : ZMod (p ^ 2))) ^ s := by
        rw [zmodOf_pow ((Rat.isModIntegral_natCast _ _).sub
          ((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _))),
          zmodOf_sub (Rat.isModIntegral_natCast _ _)
            ((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)),
          zmodOf_mul (Rat.isModIntegral_natCast _ _) (Rat.isModIntegral_natCast _ _),
          Rat.zmodOf_natCast, Rat.zmodOf_natCast, Rat.zmodOf_natCast]
      have hRhsZ : Rat.zmodOf (p ^ 2)
          (((r * m : ℕ) : ℚ) ^ s - (s : ℚ) * (p : ℚ) * ((r * m / p : ℕ) : ℚ) *
            ((r * m : ℕ) : ℚ) ^ (s - 1)) =
          ((r * m : ℕ) : ZMod (p ^ 2)) ^ s -
            (s : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((r * m / p : ℕ) : ZMod (p ^ 2)) *
              ((r * m : ℕ) : ZMod (p ^ 2)) ^ (s - 1) := by
        rw [zmodOf_sub ((Rat.isModIntegral_natCast _ _).pow _)
          ((((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)).mul
            (Rat.isModIntegral_natCast _ _)).mul ((Rat.isModIntegral_natCast _ _).pow _)),
          zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast,
          zmodOf_mul (((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)).mul
            (Rat.isModIntegral_natCast _ _)) ((Rat.isModIntegral_natCast _ _).pow _),
          zmodOf_mul ((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _))
            (Rat.isModIntegral_natCast _ _),
          zmodOf_mul (Rat.isModIntegral_natCast _ _) (Rat.isModIntegral_natCast _ _),
          zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast, Rat.zmodOf_natCast,
          Rat.zmodOf_natCast, Rat.zmodOf_natCast]
      rw [hSubZ, hRhsZ, sub_eq_add_neg, add_comm, add_pow]
      have hBinomZ : ∀ i ∈ Finset.range (s + 1), i ≠ 0 → i ≠ 1 →
          (-((p : ZMod (p ^ 2)) * ((r * m / p : ℕ) : ZMod (p ^ 2)))) ^ i *
            ((r * m : ℕ) : ZMod (p ^ 2)) ^ (s - i) *
              ((s.choose i : ℕ) : ZMod (p ^ 2)) = 0 := by
        intro i _ hi0 hi1
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rw [pow_add, neg_sq, mul_pow, hP0, zero_mul, mul_zero, zero_mul, zero_mul]
      rw [Finset.sum_eq_add 0 1 (by decide) (fun i hi h0 ↦ hBinomZ i hi h0.1 h0.2)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
        mul_one, pow_one, Nat.choose_one_right]
      ring
    exact (Rat.qModEq_iff_zmodOf_eq
      (((Rat.isModIntegral_natCast _ _).sub
        ((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _))).pow _)
      (((Rat.isModIntegral_natCast _ _).pow _).sub
        ((((Rat.isModIntegral_natCast _ _).mul (Rat.isModIntegral_natCast _ _)).mul
          (Rat.isModIntegral_natCast _ _)).mul ((Rat.isModIntegral_natCast _ _).pow _)))).mpr hZmod
  have hModPerm : (∑ r ∈ Finset.Ioo 0 p, ((r * m % p : ℕ) : ℚ) ^ s) =
      ∑ u ∈ Finset.Ioo 0 p, (u : ℚ) ^ s := by
    have huM : IsUnit (m : ZMod p) := isUnit_zmod_of_coprime hm
    refine Finset.sum_bij' (fun r _ ↦ r * m % p)
      (fun u _ ↦ (u * ((m : ZMod p)⁻¹).val) % p)
      (fun r hr ↦ ?_) (fun u hu ↦ ?_) (fun r hr ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · have hr0 : 0 < r := (Finset.mem_Ioo.mp hr).1
      have hrp : r < p := (Finset.mem_Ioo.mp hr).2
      have hndvd : ¬ p ∣ r * m := fun hd ↦ by
        rcases hp.dvd_mul.mp hd with hpr | hpm
        · have := Nat.le_of_dvd hr0 hpr; omega
        · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
      exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0),
        Nat.mod_lt _ hp.pos⟩
    · have hu0 : 0 < u := (Finset.mem_Ioo.mp hu).1
      have hup : u < p := (Finset.mem_Ioo.mp hu).2
      have hInvNe : ((m : ZMod p)⁻¹).val ≠ 0 := fun h0 ↦ by
        have hEq0 : (m : ZMod p)⁻¹ = 0 := by
          rw [← ZMod.natCast_zmod_val (m : ZMod p)⁻¹, h0, Nat.cast_zero]
        have h1 := ZMod.mul_inv_of_unit _ huM
        rw [hEq0, mul_zero] at h1
        exact one_ne_zero h1.symm
      have hInvLt : ((m : ZMod p)⁻¹).val < p := ZMod.val_lt _
      have hndvd : ¬ p ∣ u * ((m : ZMod p)⁻¹).val := fun hd ↦ by
        rcases hp.dvd_mul.mp hd with hpu | hpi
        · have := Nat.le_of_dvd hu0 hpu; omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hInvNe) hpi; omega
      exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0),
        Nat.mod_lt _ hp.pos⟩
    · have hrLt : r < p := (Finset.mem_Ioo.mp hr).2
      have hZ : (((r * m % p) * ((m : ZMod p)⁻¹).val : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
          ZMod.mul_inv_of_unit _ huM, mul_one]
      have hVal := congrArg ZMod.val hZ
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hrLt] at hVal
      exact hVal
    · have huLt : u < p := (Finset.mem_Ioo.mp hu).2
      have hZ : (((u * ((m : ZMod p)⁻¹).val % p) * m : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc,
          mul_comm ((m : ZMod p)⁻¹) (m : ZMod p), ZMod.mul_inv_of_unit _ huM, mul_one]
      have hVal := congrArg ZMod.val hZ
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt huLt] at hVal
      exact hVal
  set A : ℚ := ∑ r ∈ Finset.Ioo 0 p, (r : ℚ) ^ s
  set C : ℚ := ∑ r ∈ Finset.Ioo 0 p, (r : ℚ) ^ (s - 1) * ((r * m / p : ℕ) : ℚ)
  have hRelModSq : Rat.QModEq (p ^ 2) (((m : ℚ) ^ s - 1) * A)
      ((p : ℚ) * ((s : ℚ) * (m : ℚ) ^ (s - 1) * C)) := by
    have hSum := Rat.QModEq.sum (s := Finset.Ioo 0 p) hBinom
    rw [hModPerm] at hSum
    have hRhsEq : (∑ r ∈ Finset.Ioo 0 p,
          (((r * m : ℕ) : ℚ) ^ s - (s : ℚ) * (p : ℚ) * ((r * m / p : ℕ) : ℚ) *
            ((r * m : ℕ) : ℚ) ^ (s - 1))) =
        (m : ℚ) ^ s * A - (p : ℚ) * ((s : ℚ) * (m : ℚ) ^ (s - 1) * C) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
    rw [hRhsEq] at hSum
    have hAInt : Rat.IsModIntegral (p ^ 2) A :=
      Rat.isModIntegral_sum _ _ fun _ _ ↦ (Rat.isModIntegral_natCast _ _).pow _
    have hCInt : Rat.IsModIntegral (p ^ 2) C :=
      Rat.isModIntegral_sum _ _ fun _ _ ↦
        ((Rat.isModIntegral_natCast _ _).pow _).mul (Rat.isModIntegral_natCast _ _)
    have hRInt : Rat.IsModIntegral (p ^ 2)
        ((m : ℚ) ^ s * A - (p : ℚ) * ((s : ℚ) * (m : ℚ) ^ (s - 1) * C)) :=
      (((Rat.isModIntegral_natCast _ _).pow _).mul hAInt).sub
        ((Rat.isModIntegral_natCast _ _).mul
          (((Rat.isModIntegral_natCast _ _).mul ((Rat.isModIntegral_natCast _ _).pow _)).mul hCInt))
    have hZ := (Rat.qModEq_iff_zmodOf_eq hAInt hRInt).mp hSum
    have hTargetInt : Rat.IsModIntegral (p ^ 2) (((m : ℚ) ^ s - 1) * A) :=
      (((Rat.isModIntegral_natCast _ _).pow _).sub (Rat.isModIntegral_one _)).mul hAInt
    have hTargetRInt : Rat.IsModIntegral (p ^ 2) ((p : ℚ) * ((s : ℚ) * (m : ℚ) ^ (s - 1) * C)) :=
      (Rat.isModIntegral_natCast _ _).mul
        (((Rat.isModIntegral_natCast _ _).mul ((Rat.isModIntegral_natCast _ _).pow _)).mul hCInt)
    rw [Rat.qModEq_iff_zmodOf_eq hTargetInt hTargetRInt,
      zmodOf_mul (((Rat.isModIntegral_natCast _ _).pow _).sub (Rat.isModIntegral_one _)) hAInt,
      zmodOf_sub ((Rat.isModIntegral_natCast _ _).pow _) (Rat.isModIntegral_one _),
      zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast,
      show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_one]
    rw [zmodOf_sub (((Rat.isModIntegral_natCast _ _).pow _).mul hAInt) hTargetRInt,
      zmodOf_mul ((Rat.isModIntegral_natCast _ _).pow _) hAInt,
      zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast] at hZ
    linear_combination -hZ
  have hFaulhaber := faulhaber_mod_prime_sq hp hp3 hs2 hsLt
  have hP1 : Rat.QModEq (p ^ 2) (((m : ℚ) ^ s - 1) * A)
      (((m : ℚ) ^ s - 1) * ((p : ℚ) * bernoulli s)) := by
    have hMInt : Rat.IsModIntegral (p ^ 2) ((m : ℚ) ^ s - 1) :=
      ((Rat.isModIntegral_natCast _ _).pow _).sub (Rat.isModIntegral_one _)
    exact hFaulhaber.mul_left hMInt
  have hRel2 : Rat.QModEq (p ^ 2)
      ((p : ℚ) * (((m : ℚ) ^ s - 1) * bernoulli s))
      ((p : ℚ) * ((s : ℚ) * (m : ℚ) ^ (s - 1) * C)) := by
    have h1 := hP1.symm.trans hRelModSq
    refine h1.congr ?_ rfl
    ring
  have hpBInt : Rat.IsModIntegral p ((p : ℚ) * bernoulli s) := by
    have hF1 := hFaulhaber.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    have hAIntP : Rat.IsModIntegral p A :=
      Rat.isModIntegral_sum _ _ fun _ _ ↦ (Rat.isModIntegral_natCast _ _).pow _
    exact hF1.isModIntegral_right hAIntP
  have hLHSInt : Rat.IsModIntegral p (((m : ℚ) ^ s - 1) * bernoulli s) := by
    rcases eq_or_ne k 1 with rfl | hkNe1
    · have hmZ : (m : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one
        (hm ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp h0) (dvd_refl p))
      have hFerm : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hmZ
      have hdvd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hFerm, sub_self]
      obtain ⟨qm, hqm⟩ := hdvd
      have hEq : ((m : ℚ) ^ (p - 1) - 1) * bernoulli (p - 1) =
          (qm : ℚ) * ((p : ℚ) * bernoulli (p - 1)) := by
        have hqmQ : (m : ℚ) ^ (p - 1) - 1 = (p : ℚ) * (qm : ℚ) := by exact_mod_cast hqm
        change ((m : ℚ) ^ (p - 1) - 1) * bernoulli (p - 1) =
          (qm : ℚ) * ((p : ℚ) * bernoulli (p - 1))
        rw [hqmQ]; ring
      change Rat.IsModIntegral p (((m : ℚ) ^ (p - 1) - 1) * bernoulli (p - 1))
      rw [hEq]
      exact (Rat.isModIntegral_intCast _ qm).mul hpBInt
    · have hsLt1 : s < p - 1 := by omega
      exact (((Rat.isModIntegral_natCast _ _).pow _).sub (Rat.isModIntegral_one _)).mul
        (isModIntegral_bernoulli_of_lt hp hsLt1)
  have hCIntP : Rat.IsModIntegral p C :=
    Rat.isModIntegral_sum _ _ fun _ _ ↦
      ((Rat.isModIntegral_natCast _ _).pow _).mul (Rat.isModIntegral_natCast _ _)
  have hRHSInt : Rat.IsModIntegral p ((s : ℚ) * (m : ℚ) ^ (s - 1) * C) :=
    ((Rat.isModIntegral_natCast _ _).mul ((Rat.isModIntegral_natCast _ _).pow _)).mul hCIntP
  have hCancel : Rat.QModEq p (((m : ℚ) ^ s - 1) * bernoulli s)
      ((s : ℚ) * (m : ℚ) ^ (s - 1) * C) := by
    rw [sq] at hRel2
    exact Rat.QModEq.cancel_natCast_modulus hp.ne_zero hLHSInt hRHSInt hRel2
  have hEqZ := (Rat.qModEq_iff_zmodOf_eq hLHSInt hRHSInt).mp hCancel
  have hkC : k.Coprime p := natCast_coprime_of_lt hp hk1 (by omega)
  have huK := isUnit_zmod_of_coprime hkC
  have huM := isUnit_zmod_of_coprime hm
  have hKInvInt : Rat.IsModIntegral p (((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ) * bernoulli s) := by
    rcases eq_or_ne k 1 with rfl | hkNe1
    · have hmZ : (m : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one
        (hm ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp h0) (dvd_refl p))
      have hFerm : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hmZ
      have hdvd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hFerm, sub_self]
      obtain ⟨qm, hqm⟩ := hdvd
      have hEq : (((m : ℚ) ^ 1 - (m : ℚ) ^ p) / ((1 : ℕ) : ℚ)) * bernoulli (p - 1) =
          -((m : ℚ) * (qm : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) := by
        have hqmQ : (m : ℚ) ^ (p - 1) - 1 = (p : ℚ) * (qm : ℚ) := by exact_mod_cast hqm
        have hpEq : (m : ℚ) ^ 1 - (m : ℚ) ^ p = -(m : ℚ) * ((m : ℚ) ^ (p - 1) - 1) := by
          have hPow : (m : ℚ) * (m : ℚ) ^ (p - 1) = (m : ℚ) ^ p := by
            rw [← pow_succ', show p - 1 + 1 = p by omega]
          rw [← hPow, pow_one]; ring
        rw [Nat.cast_one, div_one, hpEq, hqmQ]; ring
      change Rat.IsModIntegral p ((((m : ℚ) ^ 1 - (m : ℚ) ^ p) / ((1 : ℕ) : ℚ)) * bernoulli (p - 1))
      rw [hEq]
      exact ((Rat.isModIntegral_natCast _ m).mul (Rat.isModIntegral_intCast _ qm)).neg.mul hpBInt
    · have hsLt1 : s < p - 1 := by omega
      have hNum : Rat.IsModIntegral p ((m : ℚ) ^ k - (m : ℚ) ^ p) :=
        ((Rat.isModIntegral_natCast _ _).pow _).sub ((Rat.isModIntegral_natCast _ _).pow _)
      exact (hNum.div_natCast (by omega) hkC).mul (isModIntegral_bernoulli_of_lt hp hsLt1)
  have hRelZ : (s : ZMod p) * (m : ZMod p) ^ (s - 1) * Rat.zmodOf p C =
      Rat.zmodOf p (((m : ℚ) ^ s - 1) * bernoulli s) := by
    rw [hEqZ, zmodOf_mul ((Rat.isModIntegral_natCast _ _).mul
      ((Rat.isModIntegral_natCast _ _).pow _)) hCIntP,
      zmodOf_mul (Rat.isModIntegral_natCast _ _) ((Rat.isModIntegral_natCast _ _).pow _),
      zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast, Rat.zmodOf_natCast]
  have hCZ : Rat.zmodOf p C =
      ∑ r ∈ Finset.Ioo 0 p, ((r : ZMod p)⁻¹) ^ k * ((r * m / p : ℕ) : ZMod p) := by
    dsimp only [C]
    rw [Rat.zmodOf_sum]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : 0 < r := (Finset.mem_Ioo.mp hr).1
      have hrp : r < p := (Finset.mem_Ioo.mp hr).2
      have huR := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp hr0 hrp)
      rw [zmodOf_mul ((Rat.isModIntegral_natCast _ _).pow _) (Rat.isModIntegral_natCast _ _),
        zmodOf_pow (Rat.isModIntegral_natCast _ _), Rat.zmodOf_natCast, Rat.zmodOf_natCast]
      congr 1
      have hFerm : (r : ZMod p) ^ (p - 1) = 1 :=
        ZMod.pow_card_sub_one_eq_one huR.ne_zero
      refine (huR.pow k).mul_right_cancel ?_
      have hInvK : (r : ZMod p)⁻¹ ^ k * (r : ZMod p) ^ k = 1 := by
        rw [← mul_pow, ZMod.inv_mul_of_unit _ huR, one_pow]
      rw [hInvK, ← pow_add, show s - 1 + k = p - 1 by omega, hFerm]
    · exact fun _ _ ↦ ((Rat.isModIntegral_natCast _ _).pow _).mul (Rat.isModIntegral_natCast _ _)
  rw [← hCZ]
  have hSMod : (s : ZMod p) = -(k : ZMod p) := by
    dsimp only [s]; rw [Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p, zero_sub]
  have hFermM : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one huM.ne_zero
  have hMSub : (m : ZMod p) ^ (s - 1) * (m : ZMod p) ^ k = 1 := by
    rw [← pow_add, show s - 1 + k = p - 1 by omega, hFermM]
  have hKMInt : Rat.IsModIntegral p (((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ) * bernoulli s) :=
    hKInvInt
  have hLeft : (k : ZMod p) * Rat.zmodOf p C =
      -(m : ZMod p) ^ k * Rat.zmodOf p (((m : ℚ) ^ s - 1) * bernoulli s) := by
    calc (k : ZMod p) * Rat.zmodOf p C
        = (k : ZMod p) * ((m : ZMod p) ^ (s - 1) * (m : ZMod p) ^ k) * Rat.zmodOf p C := by
            rw [hMSub, mul_one]
      _ = -((-(k : ZMod p)) * (m : ZMod p) ^ (s - 1) * Rat.zmodOf p C) * (m : ZMod p) ^ k := by
            ring
      _ = -((s : ZMod p) * (m : ZMod p) ^ (s - 1) * Rat.zmodOf p C) * (m : ZMod p) ^ k := by
            rw [← hSMod]
      _ = -Rat.zmodOf p (((m : ℚ) ^ s - 1) * bernoulli s) * (m : ZMod p) ^ k := by
            rw [hRelZ]
      _ = -(m : ZMod p) ^ k * Rat.zmodOf p (((m : ℚ) ^ s - 1) * bernoulli s) := by ring
  have hRight : (k : ZMod p) *
        Rat.zmodOf p ((((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) =
      -(m : ZMod p) ^ k * Rat.zmodOf p (((m : ℚ) ^ s - 1) * bernoulli s) := by
    have hkCastInt : Rat.IsModIntegral p (k : ℚ) := Rat.isModIntegral_natCast p k
    have hmPowInt : Rat.IsModIntegral p ((m : ℚ) ^ k) := (Rat.isModIntegral_natCast p m).pow k
    have hProd : (k : ℚ) * ((((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) =
        -((m : ℚ) ^ k) * (((m : ℚ) ^ s - 1) * bernoulli s) := by
      have hkNe : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPowAdd : (m : ℚ) ^ k * (m : ℚ) ^ s = (m : ℚ) ^ p := by
        rw [← pow_add, show k + s = p by omega]
      field_simp [hkNe]
      dsimp only [s]
      linear_combination bernoulli (p - k) * hPowAdd
    have hZ := congrArg (Rat.zmodOf p) hProd
    rw [zmodOf_mul hkCastInt hKMInt, Rat.zmodOf_natCast,
      zmodOf_mul hmPowInt.neg hLHSInt, zmodOf_neg hmPowInt,
      zmodOf_pow (Rat.isModIntegral_natCast p m), Rat.zmodOf_natCast] at hZ
    exact hZ
  exact huK.mul_left_cancel (by rw [hLeft, hRight])

/-- For any prime $p$, $n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$, and even $k$ with
$1 \le k \le p - 2$,
$$\sum_{\substack{a=1 \\ (a,p)=1}}^{np - 1} \frac{1}{a^k} \lfloor \tfrac{am}{p} \rfloor
  \equiv 0 \pmod{p}.$$ -/
theorem coprimeFloorHarmonic_even_modEq_zero {p k : ℕ} (hp : p.Prime) (n m : ℕ)
    (hm : m.Coprime p) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) (hk_even : Even k) :
    Rat.QModEq p (coprimeFloorHarmonic n m p k) 0 := by
  have hpOdd : Odd p := hp.odd_of_ne_two (by rintro rfl; omega)
  have hOddSub : Odd (p - k) := by
    obtain ⟨t, ht⟩ := hpOdd; obtain ⟨u, hu⟩ := hk_even
    exact ⟨t - u, by omega⟩
  have h1Lt : 1 < p - k := by
    rcases eq_or_ne (p - k) 1 with h | h
    · omega
    · have : p - k ≥ 2 := by omega
      obtain ⟨t, ht⟩ := hOddSub; omega
  have hB0 : bernoulli (p - k) = 0 := bernoulli_eq_zero_of_odd hOddSub h1Lt
  have hIntL := isModIntegral_coprimeFloorHarmonic n m p k
  rw [Rat.qModEq_iff_zmodOf_eq hIntL (Rat.isModIntegral_zero p),
    coprimeFloorHarmonic_single_prime_zmod hp n m hk1 hkp,
    zmod_sum_Ioo_inv_pow_mul_floor hp m hm hk1 hkp, hB0, mul_zero,
    show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero, mul_zero]

private lemma isModIntegral_diff_pow_div_mul_bernoulli {p k : ℕ} (hp : p.Prime) (m : ℕ)
    (hm : m.Coprime p) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    Rat.IsModIntegral p ((((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have hkC : k.Coprime p := natCast_coprime_of_lt hp hk1 (by omega)
  rcases eq_or_ne k 1 with rfl | hkNe1
  · have hmZ : (m : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one
      (hm ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp h0) (dvd_refl p))
    have hFerm : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hmZ
    have hdvd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hFerm, sub_self]
    obtain ⟨qm, hqm⟩ := hdvd
    have hPB : Rat.IsModIntegral p ((p : ℚ) * bernoulli (p - 1)) := by
      have hF := faulhaber_mod_prime_sq hp hp3 (by omega : 2 ≤ p - 1) le_rfl
      have hF1 := hF.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
      exact hF1.isModIntegral_right
        (Rat.isModIntegral_sum _ _ fun _ _ ↦ (Rat.isModIntegral_natCast _ _).pow _)
    have hEq : (((m : ℚ) ^ 1 - (m : ℚ) ^ p) / ((1 : ℕ) : ℚ)) * bernoulli (p - 1) =
        -((m : ℚ) * (qm : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) := by
      have hqmQ : (m : ℚ) ^ (p - 1) - 1 = (p : ℚ) * (qm : ℚ) := by exact_mod_cast hqm
      have hpEq : (m : ℚ) ^ 1 - (m : ℚ) ^ p = -(m : ℚ) * ((m : ℚ) ^ (p - 1) - 1) := by
        have hPow : (m : ℚ) * (m : ℚ) ^ (p - 1) = (m : ℚ) ^ p := by
          rw [← pow_succ', show p - 1 + 1 = p by omega]
        rw [← hPow, pow_one]; ring
      rw [Nat.cast_one, div_one, hpEq, hqmQ]; ring
    rw [show (((m : ℚ) ^ 1 - (m : ℚ) ^ p) / ((1 : ℕ) : ℚ)) * bernoulli (p - 1) =
        -((m : ℚ) * (qm : ℚ)) * ((p : ℚ) * bernoulli (p - 1)) from hEq]
    exact ((Rat.isModIntegral_natCast _ m).mul (Rat.isModIntegral_intCast _ qm)).neg.mul hPB
  · have hsLt1 : p - k < p - 1 := by omega
    have hNum : Rat.IsModIntegral p ((m : ℚ) ^ k - (m : ℚ) ^ p) :=
      ((Rat.isModIntegral_natCast _ _).pow _).sub ((Rat.isModIntegral_natCast _ _).pow _)
    exact (hNum.div_natCast (by omega) hkC).mul (isModIntegral_bernoulli_of_lt hp hsLt1)

/-- For any prime $p$, $n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$, and $1 \le k \le p - 2$,
$$\sum_{\substack{a=1 \\ (a,p)=1}}^{np - 1} \frac{1}{a^k} \lfloor \tfrac{am}{p} \rfloor
  \equiv n \frac{m^k - m^p}{k} B_{p - k} \pmod{p}.$$ -/
theorem coprimeFloorHarmonic_odd_modEq {p k : ℕ} (hp : p.Prime) (n m : ℕ)
    (hm : m.Coprime p) (hk1 : 1 ≤ k) (hkp : k ≤ p - 2) :
    Rat.QModEq p (coprimeFloorHarmonic n m p k)
      ((n : ℚ) * (((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) := by
  have hIntL := isModIntegral_coprimeFloorHarmonic n m p k
  have hIntR1 := isModIntegral_diff_pow_div_mul_bernoulli hp m hm hk1 hkp
  have hIntR : Rat.IsModIntegral p
      ((n : ℚ) * (((m : ℚ) ^ k - (m : ℚ) ^ p) / (k : ℚ)) * bernoulli (p - k)) := by
    rw [mul_assoc]; exact (Rat.isModIntegral_natCast p n).mul hIntR1
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR,
    coprimeFloorHarmonic_single_prime_zmod hp n m hk1 hkp,
    zmod_sum_Ioo_inv_pow_mul_floor hp m hm hk1 hkp,
    mul_assoc (n : ℚ), zmodOf_mul (Rat.isModIntegral_natCast p n) hIntR1, Rat.zmodOf_natCast]

/-- Uniform $k = 3$ floor-weighted congruence for every odd prime $p \ge 3$ and
$n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$:
$$\sum_{\substack{a=1 \\ (a,p)=1}}^{np - 1} \frac{1}{a^3} \lfloor \tfrac{am}{p} \rfloor
  \equiv n \frac{m^3 - m}{3} B_{p - 3} \pmod{p}.$$ -/
theorem coprimeFloorHarmonic_three_modEq {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n m : ℕ)
    (hm : m.Coprime p) :
    Rat.QModEq p (coprimeFloorHarmonic n m p 3)
      ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / 3) * bernoulli (p - 3)) := by
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hodd; have := hp.two_le; omega
  rcases eq_or_ne p 3 with rfl | hpNe3
  · have hIntL := isModIntegral_coprimeFloorHarmonic n m 3 3
    have hDvd3 : 3 ∣ m ^ 3 - m := by
      have hMod : m % 3 = 1 ∨ m % 3 = 2 := by
        have hndvd : ¬ 3 ∣ m :=
          fun hd ↦ (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hm.symm hd
        omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm
      have hMul : m ^ 3 - m = (m - 1) * m * (m + 1) := by
        have hLe : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
        zify [hLe, hm1]; ring
      rcases hMod with h1 | h2
      · have h3 : 3 ∣ m - 1 := by omega
        rw [hMul]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 m) (m + 1)
      · have h3 : 3 ∣ m + 1 := by omega
        rw [hMul]; exact dvd_mul_of_dvd_right h3 ((m - 1) * m)
    have hIntR : Rat.IsModIntegral 3
        ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / 3) * bernoulli (3 - 3)) := by
      obtain ⟨q, hq⟩ := hDvd3
      have hmLe : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
      have hqQ : ((m : ℚ) ^ 3 - (m : ℚ)) / 3 = (q : ℚ) := by
        have hEq : (m : ℚ) ^ 3 - (m : ℚ) = 3 * (q : ℚ) := by
          have : (m ^ 3 - m : ℕ) = 3 * q := hq
          zify [hmLe] at this
          exact_mod_cast this
        rw [hEq]; ring
      rw [hqQ, show 3 - 3 = 0 by rfl, bernoulli_zero]
      simpa using (Rat.isModIntegral_natCast 3 n).mul (Rat.isModIntegral_natCast 3 q)
    rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR]
    have hLVal : Rat.zmodOf 3 (coprimeFloorHarmonic n m 3 3) =
        ∑ a ∈ coprimeIoo (n * 3) 3, ((a : ZMod 3)⁻¹) ^ 3 * ((a * m / 3 : ℕ) : ZMod 3) := by
      rw [coprimeFloorHarmonic_def, Rat.zmodOf_sum]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
        have haC := (mem_coprimeIoo.mp ha).2.2
        have hAInt : Rat.IsModIntegral 3 (((a : ℚ) ^ 3)⁻¹) := by
          simpa [inv_pow] using ((Rat.isModIntegral_one 3).div_natCast ha0 haC).pow 3
        rw [zmodOf_mul hAInt (Rat.isModIntegral_natCast 3 _), Rat.zmodOf_natCast]
        congr 1
        simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum 3 3 {a} fun _ hx ↦ by
          rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haC⟩
      · intro a ha
        have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
        exact (((Rat.isModIntegral_one 3).div_natCast ha0 (mem_coprimeIoo.mp ha).2.2).pow 3 |>.congr
          (by ring)).mul (Rat.isModIntegral_natCast 3 _)
    rw [hLVal, coprimeIoo_mul_prime_sum_eq (by decide : Nat.Prime 3) n]
    have hIoo3 : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
    rw [hIoo3, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have hInv1 : ((1 : ZMod 3)⁻¹) ^ 3 = 1 := by simp
    have hInv2 : ((2 : ZMod 3)⁻¹) ^ 3 = (2 : ZMod 3) := by
      have hu2 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      rw [ZMod.inv_eq_of_mul_eq_one 3 2 2 hu2]; decide
    have hSum : (∑ b ∈ Finset.range n, (((1 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 3 *
          (((1 + b * 3) * m / 3 : ℕ) : ZMod 3)) +
        ∑ b ∈ Finset.range n, (((2 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 3 *
          (((2 + b * 3) * m / 3 : ℕ) : ZMod 3) =
        (n : ZMod 3) * (((m / 3 : ℕ) : ZMod 3) - ((2 * m / 3 : ℕ) : ZMod 3)) := by
      have hB1 : ∀ b ∈ Finset.range n,
          (((1 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 3 * (((1 + b * 3) * m / 3 : ℕ) : ZMod 3) =
          ((m / 3 : ℕ) : ZMod 3) + (b : ZMod 3) * (m : ZMod 3) := fun b _ ↦ by
        have hCast : ((1 + b * 3 : ℕ) : ZMod 3) = (1 : ZMod 3) := by
          rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, mul_zero,
            add_zero, Nat.cast_one]
        have hDiv : (1 + b * 3) * m / 3 = m / 3 + b * m := by
          rw [add_mul, one_mul, mul_assoc b 3 m, mul_comm 3 m, ← mul_assoc b m 3,
            Nat.add_mul_div_right _ _ (by decide)]
        rw [hCast, hInv1, hDiv, one_mul, Nat.cast_add, Nat.cast_mul]
      have hB2 : ∀ b ∈ Finset.range n,
          (((2 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 3 * (((2 + b * 3) * m / 3 : ℕ) : ZMod 3) =
          -((2 * m / 3 : ℕ) : ZMod 3) - (b : ZMod 3) * (m : ZMod 3) := fun b _ ↦ by
        have hCast : ((2 + b * 3 : ℕ) : ZMod 3) = (2 : ZMod 3) := by
          rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, mul_zero,
            add_zero]; rfl
        have hDiv : (2 + b * 3) * m / 3 = 2 * m / 3 + b * m := by
          rw [add_mul, mul_assoc b 3 m, mul_comm 3 m, ← mul_assoc b m 3,
            Nat.add_mul_div_right _ _ (by decide)]
        have hNeg1 : (2 : ZMod 3) = -1 := by decide
        rw [hCast, hInv2, hDiv, hNeg1, Nat.cast_add, Nat.cast_mul]; ring
      rw [Finset.sum_congr rfl hB1, Finset.sum_congr rfl hB2, ← Finset.sum_add_distrib]
      have hEach : ∀ b ∈ Finset.range n,
          (((m / 3 : ℕ) : ZMod 3) + (b : ZMod 3) * (m : ZMod 3)) +
            (-((2 * m / 3 : ℕ) : ZMod 3) - (b : ZMod 3) * (m : ZMod 3)) =
          ((m / 3 : ℕ) : ZMod 3) - ((2 * m / 3 : ℕ) : ZMod 3) := fun b _ ↦ by ring
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hSum]
    obtain ⟨q, hq⟩ := hDvd3
    have hmLe : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
    have hqQ : ((m : ℚ) ^ 3 - (m : ℚ)) / 3 = (q : ℚ) := by
      have hEq : (m : ℚ) ^ 3 - (m : ℚ) = 3 * (q : ℚ) := by
        have : (m ^ 3 - m : ℕ) = 3 * q := hq
        zify [hmLe] at this
        exact_mod_cast this
      rw [hEq]; ring
    rw [hqQ, show 3 - 3 = 0 by rfl, bernoulli_zero, mul_one,
      zmodOf_mul (Rat.isModIntegral_natCast 3 n) (Rat.isModIntegral_natCast 3 q),
      Rat.zmodOf_natCast, Rat.zmodOf_natCast]
    congr 1
    have hDivMod : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hMod : m % 3 = 1 ∨ m % 3 = 2 := by
      have hndvd : ¬ 3 ∣ m := fun hd ↦ (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hm.symm hd
      omega
    rcases hMod with h1 | h2
    · have h2m : 2 * m / 3 = 2 * (m / 3) := by omega
      have hMVal : m = 3 * (m / 3) + 1 := by omega
      have hQEq : 3 * q = (3 * (m / 3) + 1) ^ 3 - (3 * (m / 3) + 1) := by
        have hSub : m ^ 3 - m = 3 * q := hq
        rw [hMVal] at hSub; exact hSub.symm
      have h3Q : 3 * q = 3 * (9 * (m / 3) ^ 3 + 9 * (m / 3) ^ 2 + 2 * (m / 3)) := by
        have hGe : 3 * (m / 3) + 1 ≤ (3 * (m / 3) + 1) ^ 3 := Nat.le_self_pow (by decide) _
        zify [hGe] at hQEq; zify; linarith
      have hQMod : q = 9 * (m / 3) ^ 3 + 9 * (m / 3) ^ 2 + 2 * (m / 3) := by omega
      rw [h2m, hQMod]; push_cast
      have hZ3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (-(m / 3 : ℕ) : ZMod 3) * (1 + 3 * ((m / 3 : ℕ) : ZMod 3) ^ 2 +
        3 * ((m / 3 : ℕ) : ZMod 3)) * hZ3
    · have h2m : 2 * m / 3 = 2 * (m / 3) + 1 := by omega
      have hMVal : m = 3 * (m / 3) + 2 := by omega
      have hQEq : 3 * q = (3 * (m / 3) + 2) ^ 3 - (3 * (m / 3) + 2) := by
        have hSub : m ^ 3 - m = 3 * q := hq
        rw [hMVal] at hSub; exact hSub.symm
      have h3Q : 3 * q = 3 * (9 * (m / 3) ^ 3 + 18 * (m / 3) ^ 2 + 11 * (m / 3) + 2) := by
        have hGe : 3 * (m / 3) + 2 ≤ (3 * (m / 3) + 2) ^ 3 := Nat.le_self_pow (by decide) _
        zify [hGe] at hQEq; zify; linarith
      have hQMod : q = 9 * (m / 3) ^ 3 + 18 * (m / 3) ^ 2 + 11 * (m / 3) + 2 := by omega
      rw [h2m, hQMod]; push_cast
      have hZ3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (-1 - 3 * ((m / 3 : ℕ) : ZMod 3) ^ 3 -
        6 * ((m / 3 : ℕ) : ZMod 3) ^ 2 - 4 * ((m / 3 : ℕ) : ZMod 3)) * hZ3
  · have hp5 : 5 ≤ p := by obtain ⟨k, rfl⟩ := hodd; omega
    have hOdd := coprimeFloorHarmonic_odd_modEq hp n m hm (k := 3) (by decide) (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hmZ : (m : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one
      (hm ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff m p).mp h0) (dvd_refl p))
    have hFerm : (m : ZMod p) ^ p = (m : ZMod p) := ZMod.pow_card (m : ZMod p)
    have hDvdP : (p : ℤ) ∣ (m : ℤ) ^ p - (m : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hFerm, sub_self]
    obtain ⟨qm, hqm⟩ := hDvdP
    have h3Cop : (3 : ℕ).Coprime p := natCast_coprime_of_lt (k := 3) hp (by decide) (by omega)
    have hBInt := isModIntegral_bernoulli_sub_three hp hodd
    have hDiffMod : Rat.QModEq p ((((m : ℚ) ^ 3 - (m : ℚ) ^ p) / 3))
        (((m : ℚ) ^ 3 - (m : ℚ)) / 3) := by
      have hNum : Rat.QModEq p ((m : ℚ) ^ 3 - (m : ℚ) ^ p) ((m : ℚ) ^ 3 - (m : ℚ)) := by
        have hEq : ((m : ℚ) ^ 3 - (m : ℚ) ^ p) - ((m : ℚ) ^ 3 - (m : ℚ)) =
            -((p : ℚ) * (qm : ℚ)) := by
          have hqmQ : (m : ℚ) ^ p - (m : ℚ) = (p : ℚ) * (qm : ℚ) := by exact_mod_cast hqm
          linarith
        rw [Rat.qModEq_iff_zmodOf_eq
          (((Rat.isModIntegral_natCast _ _).pow 3).sub ((Rat.isModIntegral_natCast _ _).pow p))
          (((Rat.isModIntegral_natCast _ _).pow 3).sub (Rat.isModIntegral_natCast _ _))]
        have hInt1 :=
          ((Rat.isModIntegral_natCast p m).pow 3).sub ((Rat.isModIntegral_natCast p m).pow p)
        have hInt2 := ((Rat.isModIntegral_natCast p m).pow 3).sub (Rat.isModIntegral_natCast p m)
        have hZ := congrArg (Rat.zmodOf p) hEq
        rw [zmodOf_sub hInt1 hInt2, zmodOf_neg ((Rat.isModIntegral_natCast p p).mul
          (Rat.isModIntegral_intCast p qm)),
          zmodOf_mul (Rat.isModIntegral_natCast p p) (Rat.isModIntegral_intCast p qm),
          Rat.zmodOf_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul, neg_zero] at hZ
        exact sub_eq_zero.mp hZ
      have hInv3 : Rat.IsModIntegral p ((3 : ℚ)⁻¹) :=
        by simpa using (Rat.isModIntegral_one p).div_natCast (by decide) h3Cop
      simpa [div_eq_mul_inv] using hNum.mul_right hInv3
    refine hOdd.trans (((hDiffMod.mul_left (Rat.isModIntegral_natCast p n)).mul_right hBInt).congr
      ?_ ?_)
    · push_cast; ring
    · ring

/-! ### Section B: Mod-$p$ and Prime-Power Congruences for `tSum` -/

private lemma modFilter_eq_image_range {p a m : ℕ} (hp : p.Prime) (haC : a.Coprime p)
    (hm : m.Coprime p) :
    (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]) =
      (Finset.range (a * m / p)).image (fun j ↦ (a * m) % p + j * p) := by
  have hndvd : ¬ p ∣ a * m := fun hd ↦ by
    rcases hp.dvd_mul.mp hd with hpa | hpm
    · exact hp.not_dvd_one (haC ▸ Nat.dvd_gcd hpa (dvd_refl p))
    · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
  have hRemPos : 0 < (a * m) % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hRemLt : (a * m) % p < p := Nat.mod_lt _ hp.pos
  have hdm := Nat.div_add_mod (a * m) p
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi0, hiLt⟩, hiMod⟩
    refine ⟨i / p, ?_, ?_⟩
    · have hDiv : p * (i / p) + i % p = i := Nat.div_add_mod i p
      have hMod : i % p = (a * m) % p := hiMod
      nlinarith
    · have hDiv : p * (i / p) + i % p = i := Nat.div_add_mod i p
      have hMod : i % p = (a * m) % p := hiMod
      linarith
  · rintro ⟨j, hjLt, rfl⟩
    refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
    rw [Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mod_mod]

/-- For any odd prime $p \ge 3$ and $n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$,
$$T(m, np; p) \equiv n \frac{m^3 - m}{3m} B_{p - 3} \pmod{p}.$$ -/
theorem tSum_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n m : ℕ) (hm : m.Coprime p) :
    Rat.QModEq p (tSum m (n * p) p)
      ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) * bernoulli (p - 3)) := by
  have hp3 : 3 ≤ p := by obtain ⟨t, rfl⟩ := hodd; have := hp.two_le; omega
  rcases eq_or_ne m 0 with rfl | hm0
  · exfalso; exact hp.ne_one (by simpa using hm)
  have hIntT := isModIntegral_tSum (m := m) (n := n * p) (p := p) hm
  have huM := isUnit_zmod_of_coprime hm
  have hFloor3 := coprimeFloorHarmonic_three_modEq hp hodd n m hm
  have hMInvInt : Rat.IsModIntegral p ((m : ℚ)⁻¹) :=
    by simpa using (Rat.isModIntegral_one p).div_natCast hm0 hm
  have hScaled := hFloor3.mul_right hMInvInt
  have hRhsEq : ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / 3) * bernoulli (p - 3)) * (m : ℚ)⁻¹ =
      (n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) * bernoulli (p - 3) := by
    have hmNe : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    field_simp [hmNe]
  rw [hRhsEq] at hScaled
  refine Rat.QModEq.trans ?_ hScaled
  have hFloorInt := isModIntegral_coprimeFloorHarmonic n m p 3
  rw [Rat.qModEq_iff_zmodOf_eq hIntT (hFloorInt.mul hMInvInt)]
  have hpQ : ∀ q, q.Prime → q ∣ p → q = p := fun q hq hqd ↦
    (hp.dvd_iff_eq hq.ne_one).mp hqd |>.symm
  rw [zmodOf_tSum_eq hp hm hpQ, zmodOf_mul hFloorInt hMInvInt,
    coprimeFloorHarmonic_def, Rat.zmodOf_sum]
  swap
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    exact (((Rat.isModIntegral_one p).div_natCast ha0 (mem_coprimeIoo.mp ha).2.2).pow 3 |>.congr
      (by ring)).mul (Rat.isModIntegral_natCast p _)
  have hSumZ : (∑ a ∈ coprimeIoo (n * p) p,
        Rat.zmodOf p (((a : ℚ) ^ 3)⁻¹ * ((a * m / p : ℕ) : ℚ))) *
      Rat.zmodOf p ((m : ℚ)⁻¹) =
      ∑ a ∈ coprimeIoo (n * p) p,
        ((a : ZMod p)⁻¹) ^ 2 * ((a * m / p : ℕ) : ZMod p) * ((a : ZMod p)⁻¹ * (m : ZMod p)⁻¹) := by
    rw [Rat.zmodOf_natCast_inv hm0 hm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    have hAInt : Rat.IsModIntegral p (((a : ℚ) ^ 3)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one p).div_natCast ha0 haC).pow 3
    rw [zmodOf_mul hAInt (Rat.isModIntegral_natCast p _), Rat.zmodOf_natCast]
    have hA3 : Rat.zmodOf p (((a : ℚ) ^ 3)⁻¹) = ((a : ZMod p)⁻¹) ^ 3 := by
      simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum p 3 {a} fun _ hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haC⟩
    rw [hA3]; ring
  rw [hSumZ]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haC := (mem_coprimeIoo.mp ha).2.2
  have huA := isUnit_zmod_of_coprime haC
  rw [modFilter_eq_image_range hp haC hm, Finset.sum_image]
  swap
  · intro x _ y _ hxy
    have hEq : (a * m) % p + x * p = (a * m) % p + y * p := hxy
    have hMul : x * p = y * p := Nat.add_left_cancel hEq
    exact Nat.eq_of_mul_eq_mul_right hp.pos hMul
  have hConst : ∀ j ∈ Finset.range (a * m / p),
      (((a * m) % p + j * p : ℕ) : ZMod p)⁻¹ = (a : ZMod p)⁻¹ * (m : ZMod p)⁻¹ := fun j _ ↦ by
    have hCast : (((a * m) % p + j * p : ℕ) : ZMod p) = (a : ZMod p) * (m : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, CharP.cast_eq_zero (ZMod p) p,
        mul_zero, add_zero, Nat.cast_mul]
    rw [hCast]
    exact ZMod.inv_eq_of_mul_eq_one p _ _ (by
      calc ((a : ZMod p) * (m : ZMod p)) * ((a : ZMod p)⁻¹ * (m : ZMod p)⁻¹)
          = ((a : ZMod p) * (a : ZMod p)⁻¹) * ((m : ZMod p) * (m : ZMod p)⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ huA, ZMod.mul_inv_of_unit _ huM, one_mul])
  rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma zmod_sum_t_add_mul_step {p α L m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hα : 1 ≤ α) (hpL : p ^ α ∣ L) (hm : m.Coprime p) :
    (∑ a ∈ coprimeIoo (p * L) p,
        ((a : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
          ∑ i ∈ (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]),
            (i : ZMod (p ^ (α + 1)))⁻¹) =
      (p : ZMod (p ^ (α + 1))) *
        ∑ s ∈ coprimeIoo L p,
          ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
            ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
              (j : ZMod (p ^ (α + 1)))⁻¹ := by
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero (α + 1) hp.ne_zero⟩
  have hp1 : p ∣ L := dvd_trans (dvd_pow_self p (by omega)) hpL
  rw [coprimeIoo_mul_block_sum_eq hp hp1 p]
  have hLsq : ((L : ZMod (p ^ (α + 1)))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    calc p ^ (α + 1) ∣ p ^ (2 * α) := Nat.pow_dvd_pow p (by omega)
      _ = (p ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ∣ L ^ 2 := pow_dvd_pow_of_dvd hpL 2
  have hPrefixBlock : ∀ s : ℕ, s ∈ coprimeIoo L p → ∀ t : ℕ,
      (∑ i ∈ (Finset.Ioo 0 (t * (L * m))).filter (fun i ↦ i ≡ s * m [MOD p]),
          (i : ZMod (p ^ (α + 1)))⁻¹) =
        (t : ZMod (p ^ (α + 1))) *
          (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            (j : ZMod (p ^ (α + 1)))⁻¹) -
          ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) *
            (m : ZMod (p ^ (α + 1))) *
            (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
              ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) := by
    intro s hs t
    have hsC := (mem_coprimeIoo.mp hs).2.2
    have hndvdSM : ¬ p ∣ s * m := fun hd ↦ by
      rcases hp.dvd_mul.mp hd with hps | hpm
      · exact hp.not_dvd_one (hsC ▸ Nat.dvd_gcd hps (dvd_refl p))
      · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
    have copOfFilter : ∀ N' : ℕ, ∀ j ∈ (Finset.Ioo 0 N').filter (fun j ↦ j ≡ s * m [MOD p]),
        j.Coprime (p ^ (α + 1)) := fun _ j hj ↦ by
      have hjMod := (Finset.mem_filter.mp hj).2
      have hndvdJ : ¬ p ∣ j := fun hd ↦ by
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at hjMod
        exact hndvdSM (Nat.dvd_of_mod_eq_zero hjMod.symm)
      exact (hp.coprime_iff_not_dvd.mpr hndvdJ).symm.pow_right (α + 1)
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * (L * m) = L * m + t * (L * m) by ring,
        modFilter_add_mul_eq_union (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp1 m) t) hndvdSM,
        ih]
      have hShift : (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹) =
          (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            (j : ZMod (p ^ (α + 1)))⁻¹) -
            (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
              (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
                ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) := by
        have hEach : ∀ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹ =
              (j : ZMod (p ^ (α + 1)))⁻¹ -
                (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
                  ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2 := fun j hj ↦ by
          have huJ := isUnit_zmod_of_coprime (copOfFilter _ j hj)
          have hδ : ((t * (L * m) : ℕ) : ZMod (p ^ (α + 1))) ^ 2 = 0 := by
            rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow, hLsq]; ring
          rw [Nat.cast_add]
          simpa [Nat.cast_mul, mul_assoc] using inv_add_mul_sq_zero huJ hδ
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hShift]
      have hCh : (t + 1).choose 2 = t.choose 2 + t := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hCh, Nat.cast_add, Nat.cast_add]; ring
  let φα : ZMod (p ^ (α + 1)) →+* ZMod (p ^ α) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ α)) (ZMod (p ^ α))
  let φ1 : ZMod (p ^ (α + 1)) →+* ZMod p :=
    ZMod.castHom (dvd_trans (dvd_pow_self p (by omega : α ≠ 0)) (pow_dvd_pow p (Nat.le_succ α)))
      (ZMod p)
  have hSumT_mod_p : φ1 (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) = 0 := by
    rw [map_sum]; simp_rw [map_natCast]; exact sum_range_id_eq_zero_zmod hp (by omega)
  have hSumT2_mod_p : φ1 (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) = 0 := by
    rw [map_sum]; simp_rw [map_pow, map_natCast]; exact zmod_sum_range_sq_eq_zero hp hp5
  have hSumCh2_mod_p : φ1 (∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) = 0 := by
    rw [map_sum]; simp_rw [map_natCast]; exact zmod_sum_range_choose_two_eq_zero hp hp5
  have hLmulSumT :
      (L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) = 0 :=
    zmod_mul_nat_cast_eq_zero_of_mod_p_zero hp hα L hpL _ hSumT_mod_p
  have hLmulSumCh2 :
      (L : ZMod (p ^ (α + 1))) *
        ∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) = 0 :=
    zmod_mul_nat_cast_eq_zero_of_mod_p_zero hp hα L hpL _ hSumCh2_mod_p
  have hLmulSumT2 :
      (L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2 = 0 :=
    zmod_mul_nat_cast_eq_zero_of_mod_p_zero hp hα L hpL _ hSumT2_mod_p
  let S_B1 : ZMod (p ^ (α + 1)) :=
    ∑ s ∈ coprimeIoo L p,
      ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
        ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          (j : ZMod (p ^ (α + 1)))⁻¹
  have hS_B1_alpha : φα S_B1 = 0 := by
    have hMapS : φα S_B1 =
        ∑ s ∈ coprimeIoo L p,
          ((s : ZMod (p ^ α))⁻¹) ^ 2 *
            ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
              (j : ZMod (p ^ α))⁻¹ := by
      dsimp only [S_B1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsC := (mem_coprimeIoo.mp hs).2.2
      have hndvdSM : ¬ p ∣ s * m := fun hd ↦ by
        rcases hp.dvd_mul.mp hd with hps | hpm
        · exact hp.not_dvd_one (hsC ▸ Nat.dvd_gcd hps (dvd_refl p))
        · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
      have hMapSInv : φα ((s : ZMod (p ^ (α + 1)))⁻¹) = (s : ZMod (p ^ α))⁻¹ := by
        have hu := isUnit_zmod_of_coprime (hsC.pow_right (α + 1))
        have h1 := congrArg φα (ZMod.mul_inv_of_unit _ hu)
        rw [map_mul, map_one, map_natCast] at h1
        exact (ZMod.inv_eq_of_mul_eq_one (p ^ α) (s : ZMod (p ^ α)) _ h1).symm
      rw [map_mul, map_pow, hMapSInv, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjMod := (Finset.mem_filter.mp hj).2
      have hndvdJ : ¬ p ∣ j := fun hd ↦ by
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at hjMod
        exact hndvdSM (Nat.dvd_of_mod_eq_zero hjMod.symm)
      have huJ :=
        isUnit_zmod_of_coprime ((hp.coprime_iff_not_dvd.mpr hndvdJ).symm.pow_right (α + 1))
      have h1 := congrArg φα (ZMod.mul_inv_of_unit _ huJ)
      rw [map_mul, map_one, map_natCast] at h1
      exact (ZMod.inv_eq_of_mul_eq_one (p ^ α) (j : ZMod (p ^ α)) _ h1).symm
    rw [hMapS]
    have hL0 : (L : ZMod (p ^ α)) = 0 := (ZMod.natCast_eq_zero_iff L (p ^ α)).mpr hpL
    have hLm0 : ((L * m : ℕ) : ZMod (p ^ α)) = 0 :=
      (ZMod.natCast_eq_zero_iff (L * m) (p ^ α)).mpr (dvd_mul_of_dvd_left hpL m)
    have hFlip : (∑ s ∈ coprimeIoo L p, ((s : ZMod (p ^ α))⁻¹) ^ 2 *
          ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            (j : ZMod (p ^ α))⁻¹) =
        -∑ s ∈ coprimeIoo L p, ((s : ZMod (p ^ α))⁻¹) ^ 2 *
          ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            (j : ZMod (p ^ α))⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij' (fun s _ ↦ L - s) (fun s _ ↦ L - s)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨hs0, hsLt, hsC⟩ := mem_coprimeIoo.mp hs
        refine mem_coprimeIoo.mpr ⟨by omega, by omega, ?_⟩
        refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
        apply hp.coprime_iff_not_dvd.mp hsC.symm
        exact (Nat.dvd_add_right hd).mp ((Nat.sub_add_cancel hsLt.le).symm ▸ hp1)
      · obtain ⟨hs0, hsLt, hsC⟩ := mem_coprimeIoo.mp hs
        refine mem_coprimeIoo.mpr ⟨by omega, by omega, ?_⟩
        refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
        apply hp.coprime_iff_not_dvd.mp hsC.symm
        exact (Nat.dvd_add_right hd).mp ((Nat.sub_add_cancel hsLt.le).symm ▸ hp1)
      · obtain ⟨_, hsLt, _⟩ := mem_coprimeIoo.mp hs; omega
      · obtain ⟨_, hsLt, _⟩ := mem_coprimeIoo.mp hs; omega
      · obtain ⟨hs0, hsLt, hsC⟩ := mem_coprimeIoo.mp hs
        have hSInv : (((L - s : ℕ) : ZMod (p ^ α))⁻¹) ^ 2 = ((s : ZMod (p ^ α))⁻¹) ^ 2 := by
          rw [inv_neg_sub_zmod hL0 hsLt (hsC.pow_right α)]; ring
        have hInnerNeg :
            (∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ (L - s) * m [MOD p]),
              (j : ZMod (p ^ α))⁻¹) =
            -∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
              (j : ZMod (p ^ α))⁻¹ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij' (fun j _ ↦ L * m - j) (fun j _ ↦ L * m - j)
            (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
            (fun j hj ↦ ?_)
          · rw [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hLmZ : ((L * m : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff (L * m) p).mpr (dvd_mul_of_dvd_left hp1 m)
            have hMZ : (((L - s) * m : ℕ) : ZMod p) = -((s * m : ℕ) : ZMod p) := by
              rw [Nat.cast_mul, Nat.cast_sub hsLt.le,
                (ZMod.natCast_eq_zero_iff L p).mpr hp1, zero_sub, Nat.cast_mul]; ring
            have hjZ : (j : ZMod p) = -((s * m : ℕ) : ZMod p) := by
              have hEq := (ZMod.natCast_eq_natCast_iff j ((L - s) * m) p).mpr hj.2
              rwa [hMZ] at hEq
            rw [← ZMod.natCast_eq_natCast_iff (L * m - j) (s * m) p, Nat.cast_sub hj.1.2.le,
              hLmZ, zero_sub, hjZ, neg_neg]
          · rw [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have hLmZ : ((L * m : ℕ) : ZMod p) = 0 :=
              (ZMod.natCast_eq_zero_iff (L * m) p).mpr (dvd_mul_of_dvd_left hp1 m)
            have hMZ : (((L - s) * m : ℕ) : ZMod p) = -((s * m : ℕ) : ZMod p) := by
              rw [Nat.cast_mul, Nat.cast_sub hsLt.le,
                (ZMod.natCast_eq_zero_iff L p).mpr hp1, zero_sub, Nat.cast_mul]; ring
            have hjZ : (j : ZMod p) = ((s * m : ℕ) : ZMod p) :=
              (ZMod.natCast_eq_natCast_iff j (s * m) p).mpr hj.2
            rw [← ZMod.natCast_eq_natCast_iff (L * m - j) ((L - s) * m) p, Nat.cast_sub hj.1.2.le,
              hLmZ, zero_sub, hjZ, hMZ]
          · rw [Finset.mem_filter, Finset.mem_Ioo] at hj; omega
          · rw [Finset.mem_filter, Finset.mem_Ioo] at hj; omega
          · rw [Finset.mem_filter, Finset.mem_Ioo] at hj
            have hndvdSM : ¬ p ∣ (L - s) * m := fun hd ↦ by
              rcases hp.dvd_mul.mp hd with hps | hpm
              · apply hp.coprime_iff_not_dvd.mp hsC.symm
                exact (Nat.dvd_add_right hps).mp ((Nat.sub_add_cancel hsLt.le).symm ▸ hp1)
              · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
            have hndvdJ : ¬ p ∣ j := fun hd ↦ by
              rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at hj
              exact hndvdSM (Nat.dvd_of_mod_eq_zero hj.2.symm)
            have hjC := (hp.coprime_iff_not_dvd.mpr hndvdJ).symm.pow_right α
            rw [inv_neg_sub_zmod hLm0 hj.1.2 hjC, neg_neg]
        rw [hSInv, hInnerNeg]; ring
    have h2Cop : (2 : ℕ).Coprime (p ^ α) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦ by
        have hEq := (Nat.Prime.dvd_iff_eq hp (by decide)).mp hd
        omega).pow_right α
    have hu2 := isUnit_zmod_of_coprime h2Cop
    exact hu2.mul_left_cancel (by
      rw [mul_zero, show ((2 : ℕ) : ZMod (p ^ α)) = 1 + 1 by norm_num, add_mul, one_mul]
      conv_lhs => rhs; rw [hFlip]
      ring)
  have hPmulS_B1 : (p : ZMod (p ^ (α + 1))) * S_B1 = 0 :=
    zmod_cast_mul_eq_zero_of_zmod_pow_eq_zero hp S_B1 hS_B1_alpha
  have hSumT_mul_S_B1 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * S_B1 = 0 := by
    have hDvd : p ∣ (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))).val := by
      have hZ := hSumT_mod_p
      rw [← ZMod.natCast_zmod_val (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))),
        map_natCast, ZMod.natCast_eq_zero_iff] at hZ
      exact hZ
    obtain ⟨k, hk⟩ := hDvd
    rw [← ZMod.natCast_zmod_val (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))), hk,
      Nat.cast_mul, mul_comm (p : ZMod (p ^ (α + 1))) (k : ZMod (p ^ (α + 1))), mul_assoc,
      hPmulS_B1, mul_zero]
  have hPerS : ∀ s ∈ coprimeIoo L p,
      (∑ t ∈ Finset.range p,
          (((s + t * L : ℕ) : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
            ∑ i ∈ (Finset.Ioo 0 ((s + t * L) * m)).filter
              (fun i ↦ i ≡ (s + t * L) * m [MOD p]), (i : ZMod (p ^ (α + 1)))⁻¹) =
        (p : ZMod (p ^ (α + 1))) * (((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
          ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            (j : ZMod (p ^ (α + 1)))⁻¹) +
          (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
            (((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
              ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
                (j : ZMod (p ^ (α + 1)))⁻¹) := by
    intro s hs
    have hsC := (mem_coprimeIoo.mp hs).2.2
    have huS := isUnit_zmod_of_coprime (hsC.pow_right (α + 1))
    have hndvdSM : ¬ p ∣ s * m := fun hd ↦ by
      rcases hp.dvd_mul.mp hd with hps | hpm
      · exact hp.not_dvd_one (hsC ▸ Nat.dvd_gcd hps (dvd_refl p))
      · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
    have hModEqSM : ∀ t : ℕ, ∀ i : ℕ, (i ≡ (s + t * L) * m [MOD p] ↔ i ≡ s * m [MOD p]) := by
      intro t i
      have hSame : (s + t * L) * m ≡ s * m [MOD p] := by
        rw [Nat.ModEq, add_mul, Nat.add_mod, mul_assoc t L m,
          show t * (L * m) = (t * m) * L by ring, Nat.mul_mod (t * m) L p,
          Nat.mod_eq_zero_of_dvd hp1, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
      exact ⟨fun h ↦ h.trans hSame, fun h ↦ h.trans hSame.symm⟩
    let A1 : ZMod (p ^ (α + 1)) := ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2
    let A2 : ZMod (p ^ (α + 1)) :=
      2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3
    let B1 : ZMod (p ^ (α + 1)) :=
      ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
        (j : ZMod (p ^ (α + 1)))⁻¹
    let B2 : ZMod (p ^ (α + 1)) :=
      (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
        ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2
    let C1 : ZMod (p ^ (α + 1)) :=
      ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
        (j : ZMod (p ^ (α + 1)))⁻¹
    let C2 : ZMod (p ^ (α + 1)) :=
      (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
        ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2
    have hInnerTerm : ∀ t ∈ Finset.range p,
        (((s + t * L : ℕ) : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
          ∑ i ∈ (Finset.Ioo 0 ((s + t * L) * m)).filter
            (fun i ↦ i ≡ (s + t * L) * m [MOD p]), (i : ZMod (p ^ (α + 1)))⁻¹ =
        (A1 - (t : ZMod (p ^ (α + 1))) * A2) *
          ((t : ZMod (p ^ (α + 1))) * B1 - ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * B2 +
            C1 - (t : ZMod (p ^ (α + 1))) * C2) := by
      intro t _
      have hδS : ((t * L : ℕ) : ZMod (p ^ (α + 1))) ^ 2 = 0 := by
        rw [Nat.cast_mul, mul_pow, hLsq, mul_zero]
      have hInvSq : (((s + t * L : ℕ) : ZMod (p ^ (α + 1)))⁻¹) ^ 2 =
          A1 - (t : ZMod (p ^ (α + 1))) * A2 := by
        rw [Nat.cast_add]
        dsimp only [A1, A2]
        simpa [Nat.cast_mul, mul_assoc, mul_left_comm] using inv_sq_add_mul_sq_zero huS hδS
      have hFilter : (Finset.Ioo 0 ((s + t * L) * m)).filter (fun i ↦ i ≡ (s + t * L) * m [MOD p]) =
          (Finset.Ioo 0 (s * m + t * (L * m))).filter (fun i ↦ i ≡ s * m [MOD p]) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Ioo]
        rw [show (s + t * L) * m = s * m + t * (L * m) by ring, and_congr_right_iff]
        intro _
        rw [show s * m + t * (L * m) = (s + t * L) * m by ring]
        exact hModEqSM t i
      rw [hInvSq, hFilter,
        modFilter_add_mul_eq_union (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp1 m) t) hndvdSM,
        hPrefixBlock s hs t]
      have hTailShift : (∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹) =
          C1 - (t : ZMod (p ^ (α + 1))) * C2 := by
        have hEach : ∀ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
            ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹ =
              (j : ZMod (p ^ (α + 1)))⁻¹ -
                (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
                  ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2 := fun j hj ↦ by
          have hjMod := (Finset.mem_filter.mp hj).2
          have hndvdJ : ¬ p ∣ j := fun hd ↦ by
            rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at hjMod
            exact hndvdSM (Nat.dvd_of_mod_eq_zero hjMod.symm)
          have huJ := isUnit_zmod_of_coprime
            ((hp.coprime_iff_not_dvd.mpr hndvdJ).symm.pow_right (α + 1))
          have hδJ : ((t * (L * m) : ℕ) : ZMod (p ^ (α + 1))) ^ 2 = 0 := by
            rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow, hLsq]; ring
          rw [Nat.cast_add]
          simpa [Nat.cast_mul, mul_assoc] using inv_add_mul_sq_zero huJ hδJ
        dsimp only [C1, C2]
        rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      rw [hTailShift]; ring
    rw [Finset.sum_congr rfl hInnerTerm]
    have hExpand : ∀ t ∈ Finset.range p,
        (A1 - (t : ZMod (p ^ (α + 1))) * A2) *
          ((t : ZMod (p ^ (α + 1))) * B1 - ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * B2 +
            C1 - (t : ZMod (p ^ (α + 1))) * C2) =
        A1 * C1 + (t : ZMod (p ^ (α + 1))) * (A1 * B1) -
          (t : ZMod (p ^ (α + 1))) * (A1 * C2 + A2 * C1) -
          ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * (A1 * B2) -
          (t : ZMod (p ^ (α + 1))) ^ 2 * (A2 * B1) +
          ((t : ZMod (p ^ (α + 1))) * ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) * (A2 * B2) +
          (t : ZMod (p ^ (α + 1))) ^ 2 * (A2 * C2) := fun t _ ↦ by ring
    rw [Finset.sum_congr rfl hExpand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hA2B2 : A2 * B2 = 0 := by
      dsimp [A2, B2]
      linear_combination (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * (m : ZMod (p ^ (α + 1))) *
        ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) * hLsq
    have hA2C2 : A2 * C2 = 0 := by
      dsimp [A2, C2]
      linear_combination (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * (m : ZMod (p ^ (α + 1))) *
        ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) * hLsq
    have hT_AC : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A1 * C2 + A2 * C1) = 0 := by
      have h1 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A1 * C2) = 0 := by
        dsimp only [C2]
        rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
            (A1 * ((L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
              ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
                ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) =
            ((L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
              (A1 * (m : ZMod (p ^ (α + 1))) *
                ∑ j ∈ (Finset.Ioo 0 (s * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
                  ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) by ring,
          hLmulSumT, zero_mul]
      have h2 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A2 * C1) = 0 := by
        dsimp only [A2]
        rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
            ((2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3) * C1) =
            ((L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
              (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * C1) by ring,
          hLmulSumT, zero_mul]
      rw [mul_add, h1, h2, add_zero]
    have hCh_B2 : (∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) * (A1 * B2) =
        0 := by
      dsimp only [B2]
      rw [show (∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) *
          (A1 * ((L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
            ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
              ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) =
          ((L : ZMod (p ^ (α + 1))) *
            ∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) *
            (A1 * (m : ZMod (p ^ (α + 1))) *
              ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
                ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) by ring,
        hLmulSumCh2, zero_mul]
    have hT2_B1 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) * (A2 * B1) = 0 := by
      dsimp only [A2]
      rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) *
          ((2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3) * B1) =
          ((L : ZMod (p ^ (α + 1))) *
            ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) *
            (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * B1) by ring,
        hLmulSumT2, zero_mul]
    rw [hA2B2, hA2C2, mul_zero, mul_zero, add_zero, add_zero, hT_AC, hCh_B2, hT2_B1,
      sub_zero, sub_zero, sub_zero]
  rw [Finset.sum_congr rfl hPerS, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show ∑ s ∈ coprimeIoo L p, ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
        ∑ j ∈ (Finset.Ioo 0 (L * m)).filter (fun j ↦ j ≡ s * m [MOD p]),
          (j : ZMod (p ^ (α + 1)))⁻¹ = S_B1 from rfl,
    hSumT_mul_S_B1, add_zero, Finset.mul_sum]

/-- For any prime $p \ge 5$, $\alpha \ge 1$, and $n, m \in \mathbb{N}$ with $\gcd(m, p) = 1$,
$$T(m, n p^\alpha; p) \equiv n \frac{m^3 - m}{3m} p^{\alpha - 1} B_{p - 3} \pmod{p^\alpha}.$$ -/
theorem tSum_pow_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n m : ℕ)
    (hm : m.Coprime p) {α : ℕ} (hα : 1 ≤ α) :
    Rat.QModEq (p ^ α) (tSum m (n * p ^ α) p)
      ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
        (p : ℚ) ^ (α - 1) * bernoulli (p - 3)) := by
  have hpOdd := hp.odd_of_ne_two (by omega)
  rcases eq_or_ne m 0 with rfl | hm0
  · exfalso; exact hp.ne_one (by simpa using hm)
  induction α, hα using Nat.le_induction with
  | base =>
    simpa [pow_one] using tSum_modEq_bernoulli hp hpOdd n m hm
  | succ α hα1 ih =>
    have hBInt : Rat.IsModIntegral (p ^ α) (bernoulli (p - 3)) :=
      (isModIntegral_bernoulli_sub_three hp hpOdd).pow_right α
    have hTInt : Rat.IsModIntegral (p ^ (α + 1)) (tSum m (n * p ^ (α + 1)) p) :=
      (isModIntegral_tSum hm).pow_right (α + 1)
    have hPrevInt : Rat.IsModIntegral (p ^ α) (tSum m (n * p ^ α) p) :=
      (isModIntegral_tSum hm).pow_right α
    have h3Cop : (3 : ℕ).Coprime p := natCast_coprime_of_lt (k := 3) hp (by decide) (by omega)
    have h3mCop : (3 * m).Coprime (p ^ α) := (h3Cop.mul_left hm).pow_right α
    have hFracInt : Rat.IsModIntegral (p ^ α)
        (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) := by
      have hNum : Rat.IsModIntegral (p ^ α) ((m : ℚ) ^ 3 - (m : ℚ)) :=
        ((Rat.isModIntegral_natCast _ m).pow 3).sub (Rat.isModIntegral_natCast _ m)
      simpa [Nat.cast_mul] using hNum.div_natCast (mul_ne_zero (by decide) hm0) h3mCop
    have hRInt : Rat.IsModIntegral (p ^ α)
        ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
          (p : ℚ) ^ (α - 1) * bernoulli (p - 3)) :=
      (((Rat.isModIntegral_natCast _ n).mul hFracInt).mul
        ((Rat.isModIntegral_natCast _ p).pow (α - 1))).mul hBInt
    have hpRhs : Rat.QModEq (p ^ (α + 1))
        ((p : ℚ) * tSum m (n * p ^ α) p)
        ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
          (p : ℚ) ^ α * bernoulli (p - 3)) := by
      have hpPow : (tSum m (n * p ^ α) p -
          (n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
            (p : ℚ) ^ (α - 1) * bernoulli (p - 3)).den.Coprime p :=
        ((hPrevInt.sub hRInt).symm.coprime_dvd_left (dvd_pow_self p (by omega))).symm
      have hMul := ih.mul_natCast_modulus (p := p) hpPow
      rw [show p * p ^ α = p ^ (α + 1) by rw [pow_succ']] at hMul
      have hEqR : (p : ℚ) * ((n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
            (p : ℚ) ^ (α - 1) * bernoulli (p - 3)) =
          (n : ℚ) * (((m : ℚ) ^ 3 - (m : ℚ)) / (3 * (m : ℚ))) *
            (p : ℚ) ^ α * bernoulli (p - 3) := by
        rw [show α = (α - 1) + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]; ring
      rwa [hEqR] at hMul
    refine Rat.QModEq.trans ?_ hpRhs
    have hpTInt : Rat.IsModIntegral (p ^ (α + 1)) ((p : ℚ) * tSum m (n * p ^ α) p) :=
      (Rat.isModIntegral_natCast _ p).mul ((isModIntegral_tSum hm).pow_right (α + 1))
    rw [Rat.qModEq_iff_zmodOf_eq hTInt hpTInt]
    have hpQ : ∀ q, q.Prime → q ∣ p ^ (α + 1) → q = p := fun q hq hqd ↦
      (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd) |>.symm
    rw [zmodOf_tSum_eq hp hm hpQ, zmodOf_mul (Rat.isModIntegral_natCast _ p)
      ((isModIntegral_tSum hm).pow_right (α + 1)), Rat.zmodOf_natCast,
      zmodOf_tSum_eq hp hm hpQ, show n * p ^ (α + 1) = p * (n * p ^ α) by rw [pow_succ']; ring]
    exact zmod_sum_t_add_mul_step hp hp5 hα1 (dvd_mul_left (p ^ α) n) hm

/-! ### Section C: Counterexample for the Printed $k = 0$ Floor Formula -/

/-- At $p = 5$, $n = 1$, $m = 1$, $k = 0$, all odd-prime and coprimality hypotheses hold and
$\sum_{a=1, (a,5)=1}^{4} \lfloor a / 5 \rfloor = 0$, whereas $-\frac{m + 1}{2} n = -1 \not\equiv 0
\pmod{5}$. -/
theorem coprimeFloorHarmonic_zero_counterexample :
    Nat.Prime 5 ∧ Odd 5 ∧ (1 : ℕ).Coprime 5 ∧ (1 : ℕ).Coprime 5 ∧
      coprimeFloorHarmonic 1 1 5 0 = 0 ∧
      ¬ Rat.QModEq 5 (coprimeFloorHarmonic 1 1 5 0) (-(((1 : ℚ) + 1) / 2) * (1 : ℚ)) := by
  have hZero : coprimeFloorHarmonic 1 1 5 0 = 0 := by
    rw [coprimeFloorHarmonic_def, one_mul]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have haLt : a < 5 := (mem_coprimeIoo.mp ha).2.1
    rw [mul_one, Nat.div_eq_of_lt haLt]; simp
  refine ⟨by decide, by decide, by decide, by decide, hZero, ?_⟩
  rw [hZero]
  norm_num [Rat.qModEq_iff]

end Papers.arxiv_2511_23308
