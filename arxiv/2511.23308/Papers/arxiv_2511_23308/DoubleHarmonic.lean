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

public import Papers.arxiv_2511_23308.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double Harmonic Sum Mod-$p$ Congruence and Prime Multi-Harmonic Base Case

Shared modular arithmetic helpers in `ZMod p` and `ZMod M` (including `zmodOf_div_of_coprime`),
block-splitting identities, and formalizations of the mod-$p$ congruence for $S(m, np; p)$
(`sSum_modEq_bernoulli`) and Zhao's prime multi-harmonic congruence (`zSum_prime_modEq_bernoulli`)
from Jiaqi Wang and Rong Ma, *On a kind of generalized multiharmonic sums* (`arXiv:2511.23308v2`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.sSum_modEq_bernoulli`
* `Papers.arxiv_2511_23308.zSum_prime_modEq_bernoulli`
* `Papers.arxiv_2511_23308.isUnit_zmod_of_coprime`
* `Papers.arxiv_2511_23308.zmodOf_div_of_coprime`

## Source correspondence

* `main__3_.tex` Section 1, Eq. (1.1) (`\label{PNT:weak}`, lines 210–213):
  `zSum_prime_modEq_bernoulli`.
* `main__3_.tex` Section 2, Lemma 2.2 (lines 383–408): `sSum_modEq_bernoulli`.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

/-- Every positive integer strictly less than a prime $p$ is coprime to $p$. -/
lemma natCast_coprime_of_lt {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    k.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd hk0 hd; omega).symm

/-- For a prime $p$, `coprimeIoo p p` coincides with `Finset.Ioo 0 p`. -/
lemma coprimeIoo_prime_eq_Ioo (p : ℕ) (hp : p.Prime) :
    coprimeIoo p p = Finset.Ioo 0 p := by
  ext k; simp only [mem_coprimeIoo, Finset.mem_Ioo]
  exact ⟨fun ⟨h0, hk, _⟩ ↦ ⟨h0, hk⟩, fun ⟨h0, hk⟩ ↦ ⟨h0, hk, natCast_coprime_of_lt hp h0 hk⟩⟩

/-- Any integer $k$ coprime to $M$ projects to a unit in `ZMod M`. -/
lemma isUnit_zmod_of_coprime {M k : ℕ} (hkC : k.Coprime M) : IsUnit (k : ZMod M) := by
  rw [← ZMod.coe_unitOfCoprime k hkC]; exact Units.isUnit _

/-- Power sum $\sum_{0 < a < p} a^s = 0$ in `ZMod p` for $0 < s < p - 1$. -/
lemma zmod_sum_Ioo_pow_eq_zero {p s : ℕ} (hp : p.Prime) (hs0 : 0 < s) (hsp : s < p - 1) :
    ∑ a ∈ Finset.Ioo 0 p, (a : ZMod p) ^ s = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hBij : (∑ a ∈ Finset.Ioo 0 p, (a : ZMod p) ^ s) = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ s :=
    Finset.sum_bij' (fun a ha ↦ ZMod.unitOfCoprime a (natCast_coprime_of_lt hp
        (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp ha).2))
      (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _⟩)
      (fun a ha ↦ ZMod.val_natCast_of_lt (Finset.mem_Ioo.mp ha).2)
      (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val (u : ZMod p)))
      (fun _ _ ↦ by rw [ZMod.coe_unitOfCoprime])
  rw [hBij]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hOrd : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient p, Nat.totient_prime hp]
  have hndvd : ¬ (p - 1 ∣ s) := fun hd ↦ by have := Nat.le_of_dvd hs0 hd; omega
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

/-- Inverse power sum $\sum_{0 < a < p} a^{-s} = 0$ in `ZMod p` for $0 < s < p - 1$. -/
lemma zmod_sum_Ioo_inv_pow_eq_zero {p s : ℕ} (hp : p.Prime) (hs0 : 0 < s)
    (hsp : s < p - 1) : ∑ a ∈ Finset.Ioo 0 p, ((a : ZMod p)⁻¹) ^ s = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hBij : (∑ a ∈ Finset.Ioo 0 p, ((a : ZMod p)⁻¹) ^ s) =
      ∑ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s :=
    Finset.sum_bij' (fun a ha ↦ ZMod.unitOfCoprime a (natCast_coprime_of_lt hp
        (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp ha).2))
      (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _⟩)
      (fun a ha ↦ ZMod.val_natCast_of_lt (Finset.mem_Ioo.mp ha).2)
      (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val (u : ZMod p)))
      (fun _ _ ↦ by rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime])
  rw [hBij, Fintype.sum_equiv (Equiv.inv (ZMod p)ˣ)
    (fun u : (ZMod p)ˣ ↦ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) ^ s)
    (fun u : (ZMod p)ˣ ↦ (u : ZMod p) ^ s) fun _ ↦ rfl]
  have hBij2 : (∑ u : (ZMod p)ˣ, (u : ZMod p) ^ s) = ∑ a ∈ Finset.Ioo 0 p, (a : ZMod p) ^ s :=
    (Finset.sum_bij' (fun a ha ↦ ZMod.unitOfCoprime a (natCast_coprime_of_lt hp
        (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp ha).2))
      (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ Finset.mem_univ _)
      (fun u _ ↦ Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr u.ne_zero, ZMod.val_lt _⟩)
      (fun a ha ↦ ZMod.val_natCast_of_lt (Finset.mem_Ioo.mp ha).2)
      (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val (u : ZMod p)))
      (fun _ _ ↦ by rw [ZMod.coe_unitOfCoprime])).symm
  rw [hBij2]; exact zmod_sum_Ioo_pow_eq_zero hp hs0 hsp

private lemma zmod_inv_eq_pow_sub_two {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (haC : a.Coprime p) : (a : ZMod p)⁻¹ = (a : ZMod p) ^ (p - 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦
    hp.not_dvd_one (haC ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp h0) (dvd_refl p))
  have hFermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  exact ZMod.inv_eq_of_mul_eq_one p (a : ZMod p) ((a : ZMod p) ^ (p - 2)) (by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hFermat])

/-- Decomposition of a sum over `coprimeIoo (n * p) p` into $n$ residue blocks of length $p$. -/
lemma coprimeIoo_mul_prime_sum_eq {α : Type*} [AddCommMonoid α] {p : ℕ} (hp : p.Prime)
    (n : ℕ) (f : ℕ → α) :
    (∑ a ∈ coprimeIoo (n * p) p, f a) =
      ∑ r ∈ Finset.Ioo 0 p, ∑ b ∈ Finset.range n, f (r + b * p) := by
  have hPowPos : 0 < p := hp.pos
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun a _ ↦ (a % p, a / p)) (fun rb _ ↦ rb.1 + rb.2 * p)
    (fun a ha ↦ ?_) (fun rb hrb ↦ ?_) (fun a _ ↦ by simp [mul_comm _ p, Nat.mod_add_div])
    (fun rb hrb ↦ ?_) (fun a _ ↦ by congr 1; simp [mul_comm _ p, Nat.mod_add_div])
  · obtain ⟨_, haLt, haC⟩ := mem_coprimeIoo.mp ha
    have hndvd : ¬ p ∣ a % p := fun hd ↦ (hp.coprime_iff_not_dvd.mp haC.symm) <|
      Nat.mod_add_div a p ▸ dvd_add hd (dvd_mul_right p _)
    have hr0 : 0 < a % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hr0, Nat.mod_lt a hPowPos⟩,
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))⟩
  · rw [Finset.mem_product, Finset.mem_Ioo, Finset.mem_range] at hrb
    obtain ⟨⟨hr0, hrLt⟩, hbLt⟩ := hrb
    have hrC := natCast_coprime_of_lt hp hr0 hrLt
    have hndvd : ¬ p ∣ rb.1 + rb.2 * p := fun hd ↦ (hp.coprime_iff_not_dvd.mp hrC.symm) <|
      (Nat.dvd_add_iff_left (dvd_mul_left p rb.2)).mpr hd
    have hle : (rb.2 + 1) * p ≤ n * p := Nat.mul_le_mul_right p hbLt
    exact mem_coprimeIoo.mpr ⟨by omega, by linarith, (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
  · have hrLt := (Finset.mem_Ioo.mp (Finset.mem_product.mp hrb).1).2
    ext
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
    · rw [Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hrLt, zero_add]

/-- Multiplicativity of `Rat.zmodOf M` on $M$-integral rationals. -/
lemma zmodOf_mul {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) : Rat.zmodOf M (x * y) = Rat.zmodOf M x * Rat.zmodOf M y := by
  have hEq : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast; ring
  rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (mul_ne_zero x.den_ne_zero y.den_ne_zero)
    (hx.mul_left hy) hEq]
  have huX := isUnit_zmod_of_coprime hx
  have huY := isUnit_zmod_of_coprime hy
  have hInv : ((x.den * y.den : ℕ) : ZMod M)⁻¹ = (x.den : ZMod M)⁻¹ * (y.den : ZMod M)⁻¹ :=
    ZMod.inv_eq_of_mul_eq_one M _ _ (by
      rw [Nat.cast_mul]
      linear_combination (y.den : ZMod M) * (y.den : ZMod M)⁻¹ * ZMod.mul_inv_of_unit _ huX +
        ZMod.mul_inv_of_unit _ huY)
  rw [hInv, Rat.zmodOf_def, Rat.zmodOf_def, Int.cast_mul]; ring

/-- Evaluation of `Rat.zmodOf M (a / b)` when $\gcd(b, M) = 1$. -/
lemma zmodOf_div_of_coprime {M : ℕ} {a : ℤ} {b : ℕ} (hb0 : b ≠ 0) (hbC : b.Coprime M) :
    Rat.zmodOf M ((a : ℚ) / (b : ℚ)) = (a : ZMod M) * (b : ZMod M)⁻¹ :=
  Rat.zmodOf_eq_intCast_mul_inv_of_eq_div hb0 hbC rfl

/-- Reduction of $\sum_{i \in t} i^{-s}$ under `Rat.zmodOf M` for positive $M$-coprime indices. -/
lemma zmodOf_coprimeIoo_pow_inv_sum (M s : ℕ) (t : Finset ℕ)
    (ht : ∀ i ∈ t, 0 < i ∧ i.Coprime M) :
    Rat.zmodOf M (∑ i ∈ t, ((i : ℚ) ^ s)⁻¹) = ∑ i ∈ t, ((i : ZMod M)⁻¹) ^ s := by
  rw [Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi0, hiC⟩ := ht i hi
    have hu := isUnit_zmod_of_coprime hiC
    rw [show ((i : ℚ) ^ s)⁻¹ = (((i ^ s : ℕ) : ℚ))⁻¹ by push_cast; rfl,
      Rat.zmodOf_natCast_inv (pow_ne_zero s (by omega)) (hiC.pow_left s), Nat.cast_pow]
    exact ZMod.inv_eq_of_mul_eq_one M _ _ (by rw [← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow])
  · intro i hi
    obtain ⟨hi0, hiC⟩ := ht i hi
    simpa [inv_pow] using ((Rat.isModIntegral_one M).div_natCast (by omega) hiC).pow s

/-- Subtraction preservation for `Rat.zmodOf M` on $M$-integral rationals. -/
lemma zmodOf_sub {M : ℕ} {x y : ℚ} (hx : Rat.IsModIntegral M x)
    (hy : Rat.IsModIntegral M y) : Rat.zmodOf M (x - y) = Rat.zmodOf M x - Rat.zmodOf M y := by
  rw [sub_eq_add_neg, Rat.zmodOf_add hx hy.neg]
  have hNeg : Rat.zmodOf M (-y) = -Rat.zmodOf M y := by
    have h0 := (Rat.zmodOf_add hy.neg hy).symm
    rw [neg_add_cancel, show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast,
      Nat.cast_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [hNeg, sub_eq_add_neg]

/-- Negation preservation for `Rat.zmodOf M` on $M$-integral rationals. -/
lemma zmodOf_neg {M : ℕ} {x : ℚ} (hx : Rat.IsModIntegral M x) :
    Rat.zmodOf M (-x) = -Rat.zmodOf M x := by
  have h := zmodOf_sub (Rat.isModIntegral_zero M) hx
  rw [zero_sub, show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero,
    zero_sub] at h
  exact h

/-- Power preservation for `Rat.zmodOf M` on $M$-integral rationals. -/
lemma zmodOf_pow {M : ℕ} {x : ℚ} (hx : Rat.IsModIntegral M x) (k : ℕ) :
    Rat.zmodOf M (x ^ k) = (Rat.zmodOf M x) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_one]
  | succ k ih => rw [pow_succ, pow_succ, zmodOf_mul (hx.pow k) hx, ih]

private lemma isModIntegral_choose_div {p m : ℕ} (k : ℕ) (hp : p.Prime) (hm : m < p - 1) :
    Rat.IsModIntegral p (((m + 1).choose k : ℚ) / ((m : ℚ) + 1)) := by
  have hCop : (m + 1).Coprime p := natCast_coprime_of_lt hp (by positivity) (by omega)
  simpa using (Rat.isModIntegral_natCast p ((m + 1).choose k)).div_natCast (by omega) hCop

private lemma zmodOf_sum_range_pow_mod_prime {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m)
    (hm1 : m < p - 1) (N : ℕ) :
    Rat.zmodOf p (∑ i ∈ Finset.range N, (i : ℚ) ^ m) =
      ∑ k ∈ Finset.range (m + 1),
        Rat.zmodOf p (bernoulli k) * ((m + 1).choose k : ZMod p) *
          ((m + 1 : ℕ) : ZMod p)⁻¹ * (N : ZMod p) ^ (m + 1 - k) := by
  rw [sum_range_pow, Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkLt : k < m + 1 := Finset.mem_range.mp hk
    have hkP : k < p - 1 := by omega
    have hBk := isModIntegral_bernoulli_of_lt hp hkP
    have hm1C : (m + 1).Coprime p := natCast_coprime_of_lt hp (by positivity) (by omega)
    have hm1Inv : Rat.IsModIntegral p (((m + 1 : ℕ) : ℚ)⁻¹) :=
      by simpa using (Rat.isModIntegral_one p).div_natCast (by omega) hm1C
    have hTerm : bernoulli k * ((m + 1).choose k : ℚ) * (N : ℚ) ^ (m + 1 - k) /
          ((m + 1 : ℕ) : ℚ) =
        bernoulli k * ((m + 1).choose k : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ * (N : ℚ) ^ (m + 1 - k) := by
      ring
    rw [show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; rfl, hTerm,
      zmodOf_mul ((hBk.mul (Rat.isModIntegral_natCast p _)).mul hm1Inv)
        ((Rat.isModIntegral_natCast p N).pow _),
      zmodOf_mul (hBk.mul (Rat.isModIntegral_natCast p _)) hm1Inv,
      zmodOf_mul hBk (Rat.isModIntegral_natCast p _),
      Rat.zmodOf_natCast, Rat.zmodOf_natCast_inv (by omega) hm1C,
      zmodOf_pow (Rat.isModIntegral_natCast p N), Rat.zmodOf_natCast]
  · intro k hk
    have hkLt : k < m + 1 := Finset.mem_range.mp hk
    have hBk : Rat.IsModIntegral p (bernoulli k) := isModIntegral_bernoulli_of_lt hp (by omega)
    have hDiv := isModIntegral_choose_div k hp hm1
    have hTerm : bernoulli k * ((m + 1).choose k : ℚ) * (N : ℚ) ^ (m + 1 - k) / ((m : ℚ) + 1) =
        bernoulli k * (((m + 1).choose k : ℚ) / ((m : ℚ) + 1)) * (N : ℚ) ^ (m + 1 - k) := by
      ring
    rw [hTerm]
    exact (hBk.mul hDiv).mul ((Rat.isModIntegral_natCast p N).pow (m + 1 - k))

private lemma zmod3_sum_coprimeIoo_inv (N : ℕ) :
    ∑ i ∈ coprimeIoo N 3, (i : ZMod 3)⁻¹ = if N % 3 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · by_cases hCop : N.Coprime 3
      · have hIns : coprimeIoo (N + 1) 3 = insert N (coprimeIoo N 3) := by
          ext x; simp only [mem_coprimeIoo, Finset.mem_insert]
          constructor
          · rintro ⟨hx0, hxLt, hxC⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxLt) with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hx0, hlt, hxC⟩
          · rintro (rfl | ⟨hx0, hxLt, hxC⟩)
            · exact ⟨Nat.pos_of_ne_zero hN0, Nat.lt_succ_self x, hCop⟩
            · exact ⟨hx0, Nat.lt_succ_of_lt hxLt, hxC⟩
        have hNotMem : N ∉ coprimeIoo N 3 := by simp [mem_coprimeIoo]
        rw [hIns, Finset.sum_insert hNotMem, ih]
        have hMod : N % 3 = 1 ∨ N % 3 = 2 := by
          have hndvd : ¬ 3 ∣ N :=
            fun hd ↦ (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hCop.symm hd
          omega
        rcases hMod with h1 | h2
        · have hCast : (N : ZMod 3) = 1 := by rw [← ZMod.natCast_mod N 3, h1]; rfl
          have hNext : (N + 1) % 3 = 2 := by omega
          rw [hCast, inv_one, h1, hNext]; decide
        · have hCast : (N : ZMod 3) = 2 := by rw [← ZMod.natCast_mod N 3, h2]; rfl
          have hInv2 : (2 : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
          have hNext : (N + 1) % 3 = 0 := by omega
          rw [hCast, hInv2, h2, hNext]; decide
      · have hSame : coprimeIoo (N + 1) 3 = coprimeIoo N 3 := by
          ext x; simp only [mem_coprimeIoo]
          refine ⟨fun ⟨hx0, hxLt, hxC⟩ ↦ ⟨hx0, ?_, hxC⟩,
            fun ⟨hx0, hxLt, hxC⟩ ↦ ⟨hx0, Nat.lt_succ_of_lt hxLt, hxC⟩⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxLt) with rfl | hlt
          · exact absurd hxC hCop
          · exact hlt
        have hdvd : 3 ∣ N := by
          by_contra hndvd
          exact hCop ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd).symm
        have h0 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hNext : (N + 1) % 3 = 1 := by omega
        rw [hSame, ih, h0, hNext]; simp

private lemma sSum_modEq_bernoulli_three (n m : ℕ) :
    Rat.QModEq 3 (sSum m (n * 3) 3) ((n : ℚ) * (m : ℚ) ^ 2 * bernoulli 0) := by
  have hIntL := isModIntegral_sSum m (n * 3) 3
  have hIntR : Rat.IsModIntegral 3 ((n : ℚ) * (m : ℚ) ^ 2 * bernoulli 0) := by
    rw [bernoulli_zero, mul_one]
    exact (Rat.isModIntegral_natCast 3 n).mul ((Rat.isModIntegral_natCast 3 m).pow 2)
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR, bernoulli_zero, mul_one,
    zmodOf_mul (Rat.isModIntegral_natCast 3 n) ((Rat.isModIntegral_natCast 3 m).pow 2),
    Rat.zmodOf_natCast, zmodOf_pow (Rat.isModIntegral_natCast 3 m), Rat.zmodOf_natCast,
    sSum_def, Rat.zmodOf_sum]
  swap
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    refine (((Rat.isModIntegral_one 3).div_natCast ha0 haC).pow 2 |>.congr (by ring)).mul ?_
    exact Rat.isModIntegral_sum _ _ fun i hi ↦ by
      have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
      simpa using (Rat.isModIntegral_one 3).div_natCast hi0 (mem_coprimeIoo.mp hi).2.2
  have hEach : ∀ a ∈ coprimeIoo (n * 3) 3,
      Rat.zmodOf 3 (((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * m) 3, (i : ℚ)⁻¹) =
        (((a : ZMod 3)⁻¹) ^ 2) * (if (a * m) % 3 = 2 then 1 else 0) := fun a ha ↦ by
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    have hAInt : Rat.IsModIntegral 3 (((a : ℚ) ^ 2)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one 3).div_natCast ha0 haC).pow 2
    have hIInt : Rat.IsModIntegral 3 (∑ i ∈ coprimeIoo (a * m) 3, (i : ℚ)⁻¹) :=
      Rat.isModIntegral_sum _ _ fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
        simpa using (Rat.isModIntegral_one 3).div_natCast hi0 (mem_coprimeIoo.mp hi).2.2
    rw [zmodOf_mul hAInt hIInt]
    congr 1
    · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum 3 2 {a} fun _ hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haC⟩
    · have h1 := zmodOf_coprimeIoo_pow_inv_sum 3 1 (coprimeIoo (a * m) 3) fun i hi ↦
        ⟨(mem_coprimeIoo.mp hi).1, (mem_coprimeIoo.mp hi).2.2⟩
      simpa [pow_one, zmod3_sum_coprimeIoo_inv] using h1
  rw [Finset.sum_congr rfl hEach, coprimeIoo_mul_prime_sum_eq (by decide : Nat.Prime 3) n]
  have hIoo3 : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  rw [hIoo3, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
  have hB1 : ∀ b ∈ Finset.range n,
      (((1 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 2 * (if ((1 + b * 3) * m) % 3 = 2 then (1 : ZMod 3) else 0) =
        if m % 3 = 2 then 1 else 0 := fun b _ ↦ by
    have hCast : ((1 + b * 3 : ℕ) : ZMod 3) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, mul_zero,
        add_zero, Nat.cast_one]
    have hMod : ((1 + b * 3) * m) % 3 = m % 3 := by
      rw [add_mul, one_mul, mul_assoc b 3 m, mul_comm 3 m, ← mul_assoc b m 3,
        Nat.add_mul_mod_self_right]
    rw [hCast, hMod]; simp
  have hB2 : ∀ b ∈ Finset.range n,
      (((2 + b * 3 : ℕ) : ZMod 3)⁻¹) ^ 2 * (if ((2 + b * 3) * m) % 3 = 2 then (1 : ZMod 3) else 0) =
        if (2 * m) % 3 = 2 then 1 else 0 := fun b _ ↦ by
    have hCast : ((2 + b * 3 : ℕ) : ZMod 3) = 2 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : ZMod 3) = 0 by decide, mul_zero, add_zero]
      rfl
    have hInv2 : ((2 : ZMod 3)⁻¹) ^ 2 = 1 := by
      rw [ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)]; decide
    have hMod : ((2 + b * 3) * m) % 3 = (2 * m) % 3 := by
      rw [add_mul, mul_assoc b 3 m, mul_comm 3 m, ← mul_assoc b m 3,
        Nat.add_mul_mod_self_right]
    rw [hCast, hInv2, one_mul, hMod]
  rw [Finset.sum_congr rfl hB1, Finset.sum_congr rfl hB2, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_add]
  congr 1
  have hModCases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rw [← ZMod.natCast_mod m 3]
  rcases hModCases with h0 | h1 | h2
  · have h20 : (2 * m) % 3 = 0 := by rw [Nat.mul_mod, h0]
    rw [h0, h20]; decide
  · have h21 : (2 * m) % 3 = 2 := by rw [Nat.mul_mod, h1]
    rw [h1, h21]; decide
  · have h22 : (2 * m) % 3 = 1 := by rw [Nat.mul_mod, h2]
    rw [h2, h22]; decide

private lemma sSum_modEq_bernoulli_of_five_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n m : ℕ) :
    Rat.QModEq p (sSum m (n * p) p) ((n : ℚ) * (m : ℚ) ^ 2 * bernoulli (p - 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hIntL := isModIntegral_sSum m (n * p) p
  have hIntR : Rat.IsModIntegral p ((n : ℚ) * (m : ℚ) ^ 2 * bernoulli (p - 3)) :=
    ((Rat.isModIntegral_natCast p n).mul ((Rat.isModIntegral_natCast p m).pow 2)).mul
      (isModIntegral_bernoulli_sub_three hp (hp.odd_of_ne_two (by omega)))
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR, sSum_def, Rat.zmodOf_sum,
    zmodOf_mul ((Rat.isModIntegral_natCast p n).mul ((Rat.isModIntegral_natCast p m).pow 2))
      (isModIntegral_bernoulli_sub_three hp (hp.odd_of_ne_two (by omega))),
    zmodOf_mul (Rat.isModIntegral_natCast p n) ((Rat.isModIntegral_natCast p m).pow 2),
    Rat.zmodOf_natCast, zmodOf_pow (Rat.isModIntegral_natCast p m), Rat.zmodOf_natCast]
  swap
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    refine (((Rat.isModIntegral_one p).div_natCast ha0 haC).pow 2 |>.congr (by ring)).mul ?_
    refine Rat.isModIntegral_sum _ _ fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
    simpa using (Rat.isModIntegral_one p).div_natCast hi0 (mem_coprimeIoo.mp hi).2.2
  have hLHS : (∑ a ∈ coprimeIoo (n * p) p,
      Rat.zmodOf p (((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹)) =
      ∑ a ∈ coprimeIoo (n * p) p,
        ∑ k ∈ Finset.range (p - 1),
          ((a : ZMod p)⁻¹) ^ 2 *
            (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
              ((p - 1 : ℕ) : ZMod p)⁻¹ * ((a * m : ℕ) : ZMod p) ^ (p - 1 - k)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haC := (mem_coprimeIoo.mp ha).2.2
    have hInvSqInt : Rat.IsModIntegral p (((a : ℚ) ^ 2)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one p).div_natCast ha0 haC).pow 2
    have hInnerInt : Rat.IsModIntegral p (∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹) :=
      Rat.isModIntegral_sum _ _ fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
        simpa using (Rat.isModIntegral_one p).div_natCast hi0 (mem_coprimeIoo.mp hi).2.2
    rw [zmodOf_mul hInvSqInt hInnerInt]
    have hA2 : Rat.zmodOf p (((a : ℚ) ^ 2)⁻¹) = ((a : ZMod p)⁻¹) ^ 2 := by
      simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum p 2 {a} fun _ hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haC⟩
    rw [hA2]
    have hInnerSum : Rat.zmodOf p (∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹) =
        ∑ i ∈ coprimeIoo (a * m) p, (i : ZMod p) ^ (p - 2) := by
      rw [Rat.zmodOf_sum]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
        have hiC := (mem_coprimeIoo.mp hi).2.2
        rw [show (i : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / (i : ℚ) by simp,
          zmodOf_div_of_coprime hi0 hiC, Int.cast_one, one_mul,
          zmod_inv_eq_pow_sub_two hp (by omega) hiC]
      · intro i hi
        have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
        simpa using (Rat.isModIntegral_one p).div_natCast hi0 (mem_coprimeIoo.mp hi).2.2
    have hAllSum : (∑ i ∈ coprimeIoo (a * m) p, (i : ZMod p) ^ (p - 2)) =
        ∑ i ∈ Finset.range (a * m), (i : ZMod p) ^ (p - 2) := by
      have hSub : (∑ i ∈ Finset.range (a * m), (i : ZMod p) ^ (p - 2)) =
          ∑ i ∈ (Finset.range (a * m)).filter (fun i ↦ 0 < i ∧ i.Coprime p),
            (i : ZMod p) ^ (p - 2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hNot ↦ ?_
        rw [Finset.mem_filter, not_and] at hNot
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [zero_pow (by omega : p - 2 ≠ 0)]
        · have hNotC : ¬ i.Coprime p := fun hc ↦ hNot hi ⟨Nat.pos_of_ne_zero hi0, hc⟩
          have hd : p ∣ i := (hp.coprime_iff_not_dvd.not_left.mp fun hc ↦ hNotC hc.symm)
          rw [(ZMod.natCast_eq_zero_iff i p).mpr hd, zero_pow (by omega : p - 2 ≠ 0)]
      have hSetEq : (Finset.range (a * m)).filter (fun i ↦ 0 < i ∧ i.Coprime p) =
          coprimeIoo (a * m) p := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, mem_coprimeIoo]; tauto
      rw [hSub, hSetEq]
    have hRangeQ : (∑ i ∈ Finset.range (a * m), (i : ZMod p) ^ (p - 2)) =
        Rat.zmodOf p (∑ i ∈ Finset.range (a * m), (i : ℚ) ^ (p - 2)) := by
      rw [Rat.zmodOf_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zmodOf_pow (Rat.isModIntegral_natCast p i), Rat.zmodOf_natCast]
      · exact fun i _ ↦ (Rat.isModIntegral_natCast p i).pow _
    have hEq := hInnerSum.trans (hAllSum.trans (hRangeQ.trans
      (zmodOf_sum_range_pow_mod_prime hp (by omega) (by omega) (a * m))))
    simp only [show p - 2 + 1 = p - 1 by omega] at hEq
    rw [hEq, Finset.mul_sum]
  rw [hLHS, Finset.sum_comm]
  have hTermVanish : ∀ k ∈ Finset.range (p - 1), k ≠ p - 3 →
      (∑ a ∈ coprimeIoo (n * p) p, ((a : ZMod p)⁻¹) ^ 2 *
        (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
          ((p - 1 : ℕ) : ZMod p)⁻¹ * ((a * m : ℕ) : ZMod p) ^ (p - 1 - k))) = 0 := by
    intro k hk hkNe
    have hkLt : k < p - 1 := Finset.mem_range.mp hk
    rcases lt_trichotomy k (p - 3) with hkLt3 | rfl | hkGt3
    · rw [coprimeIoo_mul_prime_sum_eq hp n]
      have hOuter : ∑ r ∈ Finset.Ioo 0 p, ∑ b ∈ Finset.range n,
          (((r + b * p : ℕ) : ZMod p)⁻¹) ^ 2 *
            (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
              ((p - 1 : ℕ) : ZMod p)⁻¹ * (((r + b * p) * m : ℕ) : ZMod p) ^ (p - 1 - k)) =
          (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
            ((p - 1 : ℕ) : ZMod p)⁻¹ * (n : ZMod p) * (m : ZMod p) ^ (p - 1 - k)) *
            ∑ r ∈ Finset.Ioo 0 p, (r : ZMod p) ^ (p - 3 - k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr0 : 0 < r := (Finset.mem_Ioo.mp hr).1
        have hrLt : r < p := (Finset.mem_Ioo.mp hr).2
        have huR := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp hr0 hrLt)
        have hBlock : ∀ b ∈ Finset.range n,
            (((r + b * p : ℕ) : ZMod p)⁻¹) ^ 2 *
              (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
                ((p - 1 : ℕ) : ZMod p)⁻¹ * (((r + b * p) * m : ℕ) : ZMod p) ^ (p - 1 - k)) =
            Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
              ((p - 1 : ℕ) : ZMod p)⁻¹ * (m : ZMod p) ^ (p - 1 - k) *
              (r : ZMod p) ^ (p - 3 - k) := fun b _ ↦ by
          have hCast : ((r + b * p : ℕ) : ZMod p) = (r : ZMod p) := by
            push_cast; simp [CharP.cast_eq_zero]
          rw [hCast, Nat.cast_mul, hCast, mul_pow,
            show (r : ZMod p) ^ (p - 1 - k) = (r : ZMod p) ^ 2 * (r : ZMod p) ^ (p - 3 - k) by
              rw [← pow_add, show 2 + (p - 3 - k) = p - 1 - k by omega]]
          have hInvSq : ((r : ZMod p)⁻¹) ^ 2 * (r : ZMod p) ^ 2 = 1 := by
            rw [← mul_pow, ZMod.inv_mul_of_unit _ huR, one_pow]
          calc ((r : ZMod p)⁻¹) ^ 2 * (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
                ((p - 1 : ℕ) : ZMod p)⁻¹ * (((r : ZMod p) ^ 2 * (r : ZMod p) ^ (p - 3 - k)) *
                  (m : ZMod p) ^ (p - 1 - k)))
              = (Rat.zmodOf p (bernoulli k) * ((p - 1).choose k : ZMod p) *
                  ((p - 1 : ℕ) : ZMod p)⁻¹ * (m : ZMod p) ^ (p - 1 - k) *
                  (r : ZMod p) ^ (p - 3 - k)) * (((r : ZMod p)⁻¹) ^ 2 * (r : ZMod p) ^ 2) := by
                    ring
            _ = _ := by rw [hInvSq, mul_one]
        rw [Finset.sum_congr rfl hBlock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [hOuter, zmod_sum_Ioo_pow_eq_zero hp (by omega) (by omega), mul_zero]
    · exact absurd rfl hkNe
    · have hkEq : k = p - 2 := by omega
      have hOdd : Odd (p - 2) := by
        have hpOdd := hp.odd_of_ne_two (by omega); obtain ⟨t, ht⟩ := hpOdd
        exact ⟨t - 1, by omega⟩
      have hB0 : bernoulli (p - 2) = 0 := bernoulli_eq_zero_of_odd hOdd (by omega)
      have hz0 : Rat.zmodOf p (bernoulli (p - 2)) = 0 := by
        rw [hB0, show (0 : ℚ) = ((0 : ℕ) : ℚ) by rfl, Rat.zmodOf_natCast, Nat.cast_zero]
      simp [hkEq, hz0]
  rw [Finset.sum_eq_single (p - 3) (fun k hk hne ↦ hTermVanish k hk hne)
    (fun hNot ↦ absurd (Finset.mem_range.mpr (by omega)) hNot)]
  rw [coprimeIoo_mul_prime_sum_eq hp n]
  have hP1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), CharP.cast_eq_zero (ZMod p) p, Nat.cast_one, zero_sub]
  have hInvNeg1 : (-1 : ZMod p)⁻¹ = -1 := ZMod.inv_eq_of_mul_eq_one p _ _ (by ring)
  have hChoose : ((p - 1).choose (p - 3) : ZMod p) = 1 := by
    have hSym := Nat.choose_symm (by omega : p - 3 ≤ p - 1)
    rw [show p - 1 - (p - 3) = 2 by omega] at hSym
    rw [← hSym, Nat.choose_two_right]
    have h2Div : 2 ∣ (p - 1) * (p - 2) := by
      have hpOdd := hp.odd_of_ne_two (by omega); obtain ⟨t, ht⟩ := hpOdd
      rw [show p - 1 = 2 * t by omega]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 t) _
    have hu2 := isUnit_zmod_of_coprime (natCast_coprime_of_lt (k := 2) hp (by decide) (by omega))
    have hZ2 : ((2 : ℕ) : ZMod p) * (((p - 1) * (p - 1 - 1) / 2 : ℕ) : ZMod p) =
        ((2 : ℕ) : ZMod p) := by
      have hNat : 2 * ((p - 1) * (p - 1 - 1) / 2) = (p - 1) * (p - 2) := by
        rw [show p - 1 - 1 = p - 2 by omega]; exact Nat.mul_div_cancel' h2Div
      have hCast := congrArg (Nat.cast : ℕ → ZMod p) hNat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        CharP.cast_eq_zero (ZMod p) p] at hCast
      rw [hCast]; push_cast; ring
    exact hu2.mul_left_cancel (by simpa using hZ2)
  have hPow2 : p - 1 - (p - 3) = 2 := by omega
  have hInnerConst : ∀ r ∈ Finset.Ioo 0 p, ∑ b ∈ Finset.range n,
      (((r + b * p : ℕ) : ZMod p)⁻¹) ^ 2 *
        (Rat.zmodOf p (bernoulli (p - 3)) * ((p - 1).choose (p - 3) : ZMod p) *
          ((p - 1 : ℕ) : ZMod p)⁻¹ * (((r + b * p) * m : ℕ) : ZMod p) ^ (p - 1 - (p - 3))) =
      -(Rat.zmodOf p (bernoulli (p - 3)) * (m : ZMod p) ^ 2) * (n : ZMod p) := by
    intro r hr
    have huR := isUnit_zmod_of_coprime
      (natCast_coprime_of_lt hp (Finset.mem_Ioo.mp hr).1 (Finset.mem_Ioo.mp hr).2)
    have hEach : ∀ b ∈ Finset.range n,
        (((r + b * p : ℕ) : ZMod p)⁻¹) ^ 2 *
          (Rat.zmodOf p (bernoulli (p - 3)) * ((p - 1).choose (p - 3) : ZMod p) *
            ((p - 1 : ℕ) : ZMod p)⁻¹ * (((r + b * p) * m : ℕ) : ZMod p) ^ (p - 1 - (p - 3))) =
        -(Rat.zmodOf p (bernoulli (p - 3)) * (m : ZMod p) ^ 2) := fun b _ ↦ by
      have hCast : ((r + b * p : ℕ) : ZMod p) = (r : ZMod p) := by
        push_cast; simp [CharP.cast_eq_zero]
      rw [hPow2, hP1, hInvNeg1, hChoose, hCast, Nat.cast_mul, hCast, mul_pow]
      have hInvSq : ((r : ZMod p)⁻¹) ^ 2 * (r : ZMod p) ^ 2 = 1 := by
        rw [← mul_pow, ZMod.inv_mul_of_unit _ huR, one_pow]
      calc ((r : ZMod p)⁻¹) ^ 2 * (Rat.zmodOf p (bernoulli (p - 3)) * 1 * (-1) *
            ((r : ZMod p) ^ 2 * (m : ZMod p) ^ 2))
          = -(Rat.zmodOf p (bernoulli (p - 3)) * (m : ZMod p) ^ 2) *
              (((r : ZMod p)⁻¹) ^ 2 * (r : ZMod p) ^ 2) := by ring
        _ = _ := by rw [hInvSq, mul_one]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hInnerConst, Finset.sum_const, Nat.card_Ioo]
  rw [nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    CharP.cast_eq_zero (ZMod p) p, Nat.cast_zero, sub_zero, Nat.cast_one]; ring

/-- For any odd prime $p$ and any natural numbers $n, m$,
$S(m, np; p) \equiv n m^2 B_{p-3} \pmod{p}$. -/
theorem sSum_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hodd : Odd p) (n m : ℕ) :
    Rat.QModEq p (sSum m (n * p) p) ((n : ℚ) * (m : ℚ) ^ 2 * bernoulli (p - 3)) := by
  rcases eq_or_ne p 3 with rfl | hpNe3
  · simpa using sSum_modEq_bernoulli_three n m
  · obtain ⟨k, hk⟩ := hodd
    have hp2 : p ≠ 2 := by omega
    exact sSum_modEq_bernoulli_of_five_le hp (by have := hp.two_le; omega) n m

/-- For every odd prime $p \ge 3$, $Z(p) \equiv -2 B_{p-3} \pmod{p}$. -/
theorem zSum_prime_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (zSum p) (-2 * bernoulli (p - 3)) := by
  rcases eq_or_ne p 3 with rfl | hpNe3
  · rw [zSum_three]; norm_num [bernoulli_zero, Rat.qModEq_iff]
  · have hp5 : 5 ≤ p := by obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by omega); omega
    have hIntZ := isModIntegral_zSum (dvd_refl p)
    have hIntS := isModIntegral_sSum 1 p p
    have hInt2S : Rat.IsModIntegral p (-2 * sSum 1 p p) := by
      rw [show (-2 : ℚ) * sSum 1 p p = (-((2 : ℕ) : ℚ)) * sSum 1 p p by norm_num]
      exact (Rat.isModIntegral_natCast p 2).neg.mul hIntS
    have hZS : Rat.QModEq p (zSum p) (-2 * sSum 1 p p) := by
      rw [Rat.qModEq_iff_zmodOf_eq hIntZ hInt2S,
        zSum_prime_eq_sum_Ioo hp, sSum_def, coprimeIoo_prime_eq_Ioo p hp]
      have h2Div : Rat.zmodOf p (-2 * ∑ a ∈ Finset.Ioo 0 p,
          ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * 1) p, (i : ℚ)⁻¹) =
          (-2 : ZMod p) * ∑ a ∈ Finset.Ioo 0 p, ((a : ZMod p)⁻¹) ^ 2 *
            ∑ i ∈ Finset.Ioo 0 a, (i : ZMod p)⁻¹ := by
        rw [show (-2 : ℚ) * ∑ a ∈ Finset.Ioo 0 p,
              ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * 1) p, (i : ℚ)⁻¹ =
            (-((2 : ℕ) : ℚ)) * ∑ a ∈ Finset.Ioo 0 p,
              ((a : ℚ) ^ 2)⁻¹ * ∑ i ∈ coprimeIoo (a * 1) p, (i : ℚ)⁻¹ by norm_num,
          zmodOf_mul (Rat.isModIntegral_natCast p 2).neg
            (by simpa [sSum_def, coprimeIoo_prime_eq_Ioo p hp] using hIntS),
          zmodOf_neg (Rat.isModIntegral_natCast p 2), Rat.zmodOf_natCast, Rat.zmodOf_sum]
        · congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha0 : 0 < a := (Finset.mem_Ioo.mp ha).1
          have haLt : a < p := (Finset.mem_Ioo.mp ha).2
          have haC := natCast_coprime_of_lt hp ha0 haLt
          have hA2 : Rat.IsModIntegral p (((a : ℚ) ^ 2)⁻¹) := by
            simpa [inv_pow] using ((Rat.isModIntegral_one p).div_natCast (by omega) haC).pow 2
          have hInner : Rat.IsModIntegral p (∑ i ∈ coprimeIoo (a * 1) p, (i : ℚ)⁻¹) :=
            Rat.isModIntegral_sum _ _ fun i hi ↦ by
              have hi0 : 0 < i := (mem_coprimeIoo.mp hi).1
              simpa using (Rat.isModIntegral_one p).div_natCast (by omega)
                (mem_coprimeIoo.mp hi).2.2
          rw [zmodOf_mul hA2 hInner]
          congr 1
          · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum p 2 {a} fun _ hx ↦ by
              rw [Finset.mem_singleton.mp hx]; exact ⟨ha0, haC⟩
          · have hCopA : coprimeIoo (a * 1) p = Finset.Ioo 0 a := by
              ext i; simp only [mem_coprimeIoo, Finset.mem_Ioo, mul_one]
              exact ⟨fun ⟨h0, hi, _⟩ ↦ ⟨h0, hi⟩,
                fun ⟨h0, hi⟩ ↦ ⟨h0, hi, natCast_coprime_of_lt hp h0 (by omega)⟩⟩
            rw [hCopA]
            simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum p 1 (Finset.Ioo 0 a) fun i hi ↦
              ⟨(Finset.mem_Ioo.mp hi).1, natCast_coprime_of_lt hp (Finset.mem_Ioo.mp hi).1
                (by have := (Finset.mem_Ioo.mp hi).2; omega)⟩
        · intro a ha
          have ha0 : 0 < a := (Finset.mem_Ioo.mp ha).1
          have haLt : a < p := (Finset.mem_Ioo.mp ha).2
          have haC := natCast_coprime_of_lt hp ha0 haLt
          refine (((Rat.isModIntegral_one p).div_natCast (by omega) haC).pow 2 |>.congr
            (by ring)).mul ?_
          exact Rat.isModIntegral_sum _ _ fun i hi ↦ by
            have hi0 : 0 < i := (mem_coprimeIoo.mp hi).1
            simpa using (Rat.isModIntegral_one p).div_natCast (by omega)
              (mem_coprimeIoo.mp hi).2.2
      rw [h2Div, Rat.zmodOf_sum]
      swap
      · intro i hi
        have hi0 : 0 < i := (Finset.mem_Ioo.mp hi).1
        have hiLt : i < p := (Finset.mem_Ioo.mp hi).2
        refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
        have hj0 : 0 < j := (Finset.mem_Ioo.mp hj).1
        have hjLt : j < p - i := (Finset.mem_Ioo.mp hj).2
        have hc : (i * j * (p - i - j)).Coprime p :=
          ((natCast_coprime_of_lt hp hi0 hiLt).mul_left
            (natCast_coprime_of_lt hp hj0 (by omega))).mul_left
            (natCast_coprime_of_lt hp (by omega) (by omega))
        simpa [Nat.cast_mul] using (Rat.isModIntegral_one p).div_natCast
          (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) hc
      have hLHS : (∑ i ∈ Finset.Ioo 0 p, Rat.zmodOf p (∑ j ∈ Finset.Ioo 0 (p - i),
          ((i : ℚ) * (j : ℚ) * ((p - i - j : ℕ) : ℚ))⁻¹)) =
          ∑ i ∈ Finset.Ioo 0 p, ∑ j ∈ Finset.Ioo 0 (p - i),
            (i : ZMod p)⁻¹ * (j : ZMod p)⁻¹ * ((-(i + j : ℕ) : ZMod p)⁻¹) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : 0 < i := (Finset.mem_Ioo.mp hi).1
        have hiLt : i < p := (Finset.mem_Ioo.mp hi).2
        rw [Rat.zmodOf_sum]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj0 : 0 < j := (Finset.mem_Ioo.mp hj).1
          have hjLt : j < p - i := (Finset.mem_Ioo.mp hj).2
          have hiC := natCast_coprime_of_lt hp hi0 hiLt
          have hjC := natCast_coprime_of_lt hp hj0 (by omega)
          have hkC := natCast_coprime_of_lt hp (by omega : 0 < p - i - j) (by omega)
          have huI := isUnit_zmod_of_coprime hiC
          have huJ := isUnit_zmod_of_coprime hjC
          have huK := isUnit_zmod_of_coprime hkC
          rw [show ((i : ℚ) * (j : ℚ) * ((p - i - j : ℕ) : ℚ))⁻¹ =
              (((i * j * (p - i - j) : ℕ) : ℚ))⁻¹ by push_cast; rfl,
            Rat.zmodOf_natCast_inv (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega))
              ((hiC.mul_left hjC).mul_left hkC)]
          have hK : ((p - i - j : ℕ) : ZMod p) = -((i + j : ℕ) : ZMod p) := by
            rw [Nat.cast_sub (by omega : j ≤ p - i), Nat.cast_sub (by omega : i ≤ p),
              CharP.cast_eq_zero (ZMod p) p, Nat.cast_add]; ring
          refine ZMod.inv_eq_of_mul_eq_one p _ _ ?_
          rw [Nat.cast_mul, Nat.cast_mul, hK]
          calc ((i : ZMod p) * (j : ZMod p) * -(↑(i + j) : ZMod p)) *
                ((i : ZMod p)⁻¹ * (j : ZMod p)⁻¹ * (-(↑(i + j) : ZMod p))⁻¹)
              = ((i : ZMod p) * (i : ZMod p)⁻¹) * ((j : ZMod p) * (j : ZMod p)⁻¹) *
                  (((p - i - j : ℕ) : ZMod p) * ((p - i - j : ℕ) : ZMod p)⁻¹) := by
                    rw [hK]; ring
            _ = 1 := by
                rw [ZMod.mul_inv_of_unit _ huI, ZMod.mul_inv_of_unit _ huJ,
                  ZMod.mul_inv_of_unit _ huK]; ring
        · intro j hj
          have hj0 : 0 < j := (Finset.mem_Ioo.mp hj).1
          have hjLt : j < p - i := (Finset.mem_Ioo.mp hj).2
          have hc : (i * j * (p - i - j)).Coprime p :=
            ((natCast_coprime_of_lt hp hi0 hiLt).mul_left
              (natCast_coprime_of_lt hp hj0 (by omega))).mul_left
              (natCast_coprime_of_lt hp (by omega) (by omega))
          simpa [Nat.cast_mul] using (Rat.isModIntegral_one p).div_natCast
            (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) hc
      rw [hLHS]
      have hBij : (∑ i ∈ Finset.Ioo 0 p, ∑ j ∈ Finset.Ioo 0 (p - i),
            (i : ZMod p)⁻¹ * (j : ZMod p)⁻¹ * ((-(i + j : ℕ) : ZMod p)⁻¹)) =
          ∑ a ∈ Finset.Ioo 0 p, ∑ i ∈ Finset.Ioo 0 a,
            (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹ * (-(a : ZMod p))⁻¹ := by
        simp_rw [← Finset.sum_sigma (Finset.Ioo 0 p) (fun i ↦ Finset.Ioo 0 (p - i))
          (fun q ↦ (q.1 : ZMod p)⁻¹ * (q.2 : ZMod p)⁻¹ * ((-(q.1 + q.2 : ℕ) : ZMod p)⁻¹))]
        simp_rw [← Finset.sum_sigma (Finset.Ioo 0 p) (fun a ↦ Finset.Ioo 0 a)
          (fun r ↦ (r.2 : ZMod p)⁻¹ * ((r.1 - r.2 : ℕ) : ZMod p)⁻¹ * (-(r.1 : ZMod p))⁻¹)]
        refine Finset.sum_bij' (fun q _ ↦ ⟨q.1 + q.2, q.1⟩) (fun r _ ↦ ⟨r.2, r.1 - r.2⟩)
          (fun q hq ↦ ?_) (fun r hr ↦ ?_) (fun q hq ↦ ?_) (fun r hr ↦ ?_) (fun q hq ↦ ?_)
        · rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ioo] at hq ⊢
          rcases q with ⟨i, j⟩; dsimp only at hq ⊢
          exact ⟨⟨by omega, by omega⟩, ⟨hq.1.1, by omega⟩⟩
        · rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ioo] at hr ⊢
          rcases r with ⟨a, i⟩; dsimp only at hr ⊢
          exact ⟨⟨hr.2.1, by omega⟩, ⟨by omega, by omega⟩⟩
        · simp
        · rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ioo] at hr
          rcases r with ⟨a, i⟩; dsimp only at hr ⊢
          have : i + (a - i) = a := by omega
          simp [this]
        · rw [Finset.mem_sigma, Finset.mem_Ioo, Finset.mem_Ioo] at hq
          rcases q with ⟨i, j⟩; dsimp only at hq ⊢
          have : i + j - i = j := by omega
          simp [this]
      rw [hBij]
      have hNegOut : (∑ a ∈ Finset.Ioo 0 p, ∑ i ∈ Finset.Ioo 0 a,
            (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹ * (-(a : ZMod p))⁻¹) =
          -(∑ a ∈ Finset.Ioo 0 p, ∑ i ∈ Finset.Ioo 0 a,
            (a : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have huA := isUnit_zmod_of_coprime
          (natCast_coprime_of_lt hp (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp ha).2)
        have hInvNeg : (-(a : ZMod p))⁻¹ = -(a : ZMod p)⁻¹ :=
          ZMod.inv_eq_of_mul_eq_one p _ _ (by linear_combination ZMod.mul_inv_of_unit _ huA)
        rw [hInvNeg]; ring
      rw [hNegOut]
      have hDouble : (∑ a ∈ Finset.Ioo 0 p, ∑ i ∈ Finset.Ioo 0 a,
            (a : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) =
          (2 : ZMod p) * ∑ a ∈ Finset.Ioo 0 p, ((a : ZMod p)⁻¹) ^ 2 *
            ∑ i ∈ Finset.Ioo 0 a, (i : ZMod p)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha0 : 0 < a := (Finset.mem_Ioo.mp ha).1
        have haLt : a < p := (Finset.mem_Ioo.mp ha).2
        have huA := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp ha0 haLt)
        have hPart : (∑ i ∈ Finset.Ioo 0 a,
              (a : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) =
            ((a : ZMod p)⁻¹) ^ 2 * ∑ i ∈ Finset.Ioo 0 a,
              ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi0 : 0 < i := (Finset.mem_Ioo.mp hi).1
          have hiLt : i < a := (Finset.mem_Ioo.mp hi).2
          have huI := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp hi0 (by omega))
          have huJI := isUnit_zmod_of_coprime
            (natCast_coprime_of_lt hp (by omega : 0 < a - i) (by omega))
          have hAdd : (i : ZMod p) + ((a - i : ℕ) : ZMod p) = (a : ZMod p) := by
            rw [← Nat.cast_add, show i + (a - i) = a by omega]
          have hFrac : (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹ =
              (a : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹) := by
            calc (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹
                = ((i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) *
                    ((a : ZMod p) * (a : ZMod p)⁻¹) := by
                      rw [ZMod.mul_inv_of_unit _ huA, mul_one]
              _ = ((i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) *
                    (((i : ZMod p) + ((a - i : ℕ) : ZMod p)) * (a : ZMod p)⁻¹) := by
                      rw [hAdd]
              _ = (a : ZMod p)⁻¹ * (((i : ZMod p) * (i : ZMod p)⁻¹) *
                    ((a - i : ℕ) : ZMod p)⁻¹ +
                    (i : ZMod p)⁻¹ * (((a - i : ℕ) : ZMod p) * ((a - i : ℕ) : ZMod p)⁻¹)) := by
                      ring
              _ = (a : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹) := by
                  rw [ZMod.mul_inv_of_unit _ huI, ZMod.mul_inv_of_unit _ huJI]; ring
          calc (a : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹
              = (a : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ * ((a - i : ℕ) : ZMod p)⁻¹) := by ring
            _ = (a : ZMod p)⁻¹ * ((a : ZMod p)⁻¹ *
                  ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹)) := by rw [hFrac]
            _ = ((a : ZMod p)⁻¹) ^ 2 * ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹) := by ring
        have hSym : (∑ i ∈ Finset.Ioo 0 a, ((i : ZMod p)⁻¹ + ((a - i : ℕ) : ZMod p)⁻¹)) =
            2 * ∑ i ∈ Finset.Ioo 0 a, (i : ZMod p)⁻¹ := by
          rw [Finset.sum_add_distrib, two_mul]; congr 1
          refine Finset.sum_bij' (fun i _ ↦ a - i) (fun i _ ↦ a - i)
            (fun i hi ↦ by rw [Finset.mem_Ioo] at hi ⊢; omega)
            (fun i hi ↦ by rw [Finset.mem_Ioo] at hi ⊢; omega)
            (fun i hi ↦ by rw [Finset.mem_Ioo] at hi; omega)
            (fun i hi ↦ by rw [Finset.mem_Ioo] at hi; omega)
            (fun _ _ ↦ rfl)
        rw [hPart, hSym]; ring
      rw [hDouble]; ring
    have hS1 := sSum_modEq_bernoulli hp (hp.odd_of_ne_two (by omega)) 1 1
    rw [one_mul] at hS1
    exact hZS.trans ((hS1.mul_left (Rat.isModIntegral_natCast p 2).neg).congr rfl
      (by push_cast; ring))

end Papers.arxiv_2511_23308
