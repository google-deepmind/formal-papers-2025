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

public import Papers.arxiv_2511_23308.DoubleHarmonic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Congruences for Double Coprime Harmonic Sums

Prime-power lifting infrastructure in `ZMod (p ^ α)` (block splitting, first-order Taylor
inverses, and reflection cancellation), the prime-power congruence for $S(m, n p^\alpha; p)$
(`sSum_pow_modEq_bernoulli`), and boundary counterexamples at $p = 3, \alpha = 2$ from Jiaqi Wang
and Rong Ma, *On a kind of generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.sSum_pow_modEq_bernoulli`
* `Papers.arxiv_2511_23308.sSum_three_nine_counterexample`
* `Papers.arxiv_2511_23308.tSum_three_nine_counterexample`
* `Papers.arxiv_2511_23308.inv_add_mul_sq_zero`

## Source correspondence

* `main__3_.tex` Section 2, Lemma 2.3 (lines 410–449): `sSum_pow_modEq_bernoulli`,
  `sSum_three_nine_counterexample`.
* `main__3_.tex` Section 2, Lemma 2.5 (lines 490–522): `zmodOf_tSum_eq`,
  `modFilter_add_mul_eq_union`, `tSum_three_nine_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

/-! ### Section A: Shared `ZMod (p ^ α)` Block-Sum and Reflection Helpers -/

/-- For a prime $p \ge 5$, $\sum_{t=0}^{p-1} t^2 = 0$ in `ZMod p`. -/
lemma zmod_sum_range_sq_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ t ∈ Finset.range p, (t : ZMod p) ^ 2 = 0 := by
  have hRange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hRange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by decide), zero_add]
  exact zmod_sum_Ioo_pow_eq_zero hp (by decide) (by omega)

/-- For a prime $p \ge 5$, $\sum_{t=0}^{p-1} \binom{t}{2} = 0$ in `ZMod p`. -/
lemma zmod_sum_range_choose_two_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod p) = 0 := by
  have hu2 := isUnit_zmod_of_coprime (natCast_coprime_of_lt (k := 2) hp (by decide) (by omega))
  have hMul2 : ((2 : ℕ) : ZMod p) * ∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod p) = 0 := by
    rw [Finset.mul_sum]
    have hTerm : ∀ t ∈ Finset.range p,
        ((2 : ℕ) : ZMod p) * ((t.choose 2 : ℕ) : ZMod p) = (t : ZMod p) ^ 2 - (t : ZMod p) :=
      fun t _ ↦ by
      have hNat : 2 * t.choose 2 = t * (t - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
      rcases t with _ | t
      · simp
      · have hNat' : 2 * (t + 1).choose 2 = (t + 1) * t := by
          simpa [Nat.add_sub_cancel] using hNat
        have hCast := congrArg (Nat.cast : ℕ → ZMod p) hNat'
        rw [Nat.cast_mul, Nat.cast_mul] at hCast
        rw [hCast]; push_cast; ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_sub_distrib, zmod_sum_range_sq_eq_zero hp hp5]
    have hRange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hRange, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
    have hPow1 : (∑ t ∈ Finset.Ioo 0 p, (t : ZMod p)) = 0 := by
      simpa using zmod_sum_Ioo_pow_eq_zero hp one_pos (by omega)
    rw [hPow1, sub_zero]
  exact hu2.mul_right_eq_zero.mp hMul2

/-- For an odd prime $p \ge 3$, $\sum_{t=0}^{p-1} t = 0$ in `ZMod p`. -/
lemma sum_range_id_eq_zero_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ t ∈ Finset.range p, (t : ZMod p) = 0 := by
  have hRange : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hRange, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  simpa using zmod_sum_Ioo_pow_eq_zero hp one_pos (by omega)

/-- Block decomposition of a sum over `coprimeIoo (b * L) p` when $p \mid L$. -/
lemma coprimeIoo_mul_block_sum_eq {α : Type*} [AddCommMonoid α] {p : ℕ} (hp : p.Prime)
    {L : ℕ} (hpL : p ∣ L) (b : ℕ) (f : ℕ → α) :
    (∑ a ∈ coprimeIoo (b * L) p, f a) =
      ∑ r ∈ coprimeIoo L p, ∑ t ∈ Finset.range b, f (r + t * L) := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · have hLPos : 0 < L := Nat.pos_of_ne_zero hL0
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun a _ ↦ (a % L, a / L)) (fun rt _ ↦ rt.1 + rt.2 * L)
      (fun a ha ↦ ?_) (fun rt hrt ↦ ?_) (fun a _ ↦ by simp [mul_comm _ L, Nat.mod_add_div])
      (fun rb hrb ↦ ?_) (fun a _ ↦ by congr 1; simp [mul_comm _ L, Nat.mod_add_div])
    · obtain ⟨_, haLt, haC⟩ := mem_coprimeIoo.mp ha
      have hndvd : ¬ p ∣ a % L := fun hd ↦ (hp.coprime_iff_not_dvd.mp haC.symm) <|
        Nat.mod_add_div a L ▸ dvd_add hd (dvd_mul_of_dvd_left hpL _)
      have hr0 : 0 < a % L := Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
      exact Finset.mem_product.mpr ⟨mem_coprimeIoo.mpr ⟨hr0, Nat.mod_lt a hLPos,
        (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩,
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith))⟩
    · rw [Finset.mem_product, mem_coprimeIoo, Finset.mem_range] at hrt
      obtain ⟨⟨hr0, hrLt, hrC⟩, htLt⟩ := hrt
      have hndvd : ¬ p ∣ rt.1 + rt.2 * L := fun hd ↦ (hp.coprime_iff_not_dvd.mp hrC.symm) <|
        (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpL rt.2)).mpr hd
      have hle : (rt.2 + 1) * L ≤ b * L := Nat.mul_le_mul_right L htLt
      exact mem_coprimeIoo.mpr ⟨by omega, by linarith, (hp.coprime_iff_not_dvd.mpr hndvd).symm⟩
    · have hrLt := (mem_coprimeIoo.mp (Finset.mem_product.mp hrb).1).2.1
      ext
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrLt]
      · rw [Nat.add_mul_div_right _ _ hLPos, Nat.div_eq_of_lt hrLt, zero_add]

private lemma coprimeIoo_add_mul_eq_union {M p : ℕ} (hp : p.Prime) {A B : ℕ} (hpB : p ∣ B) :
    (∑ i ∈ coprimeIoo (A + B) p, (i : ZMod M)⁻¹) =
      (∑ i ∈ coprimeIoo B p, (i : ZMod M)⁻¹) +
        ∑ j ∈ coprimeIoo A p, ((j + B : ℕ) : ZMod M)⁻¹ := by
  have hDisj : Disjoint (coprimeIoo B p) ((coprimeIoo A p).image (· + B)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [mem_coprimeIoo] at hx1; rw [Finset.mem_image] at hx2
    obtain ⟨j, _, rfl⟩ := hx2; omega
  have hUnion : coprimeIoo (A + B) p = coprimeIoo B p ∪ (coprimeIoo A p).image (· + B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, mem_coprimeIoo]
    constructor
    · rintro ⟨hx0, hxLt, hxC⟩
      rcases lt_trichotomy x B with hlt | rfl | hgt
      · exact Or.inl ⟨hx0, hlt, hxC⟩
      · exact absurd hpB (hp.coprime_iff_not_dvd.mp hxC.symm)
      · refine Or.inr ⟨x - B, ⟨by omega, by omega, ?_⟩, by omega⟩
        refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
        exact hp.coprime_iff_not_dvd.mp hxC.symm ((show x = (x - B) + B by omega) ▸ dvd_add hd hpB)
    · rintro (⟨hx0, hxLt, hxC⟩ | ⟨j, ⟨hj0, hjLt, hjC⟩, rfl⟩)
      · exact ⟨hx0, by omega, hxC⟩
      · refine ⟨by omega, by omega, (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm⟩
        exact hp.coprime_iff_not_dvd.mp hjC.symm ((Nat.dvd_add_iff_left hpB).mpr hd)
  rw [hUnion, Finset.sum_union hDisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Interval-shift decomposition of reciprocal sums over a residue class modulo $p$ when $p \mid B$
and $p \nmid c$. -/
lemma modFilter_add_mul_eq_union {M p : ℕ} {A B c : ℕ} (hpB : p ∣ B) (hpC : ¬ p ∣ c) :
    (∑ i ∈ (Finset.Ioo 0 (A + B)).filter (fun i ↦ i ≡ c [MOD p]), (i : ZMod M)⁻¹) =
      (∑ i ∈ (Finset.Ioo 0 B).filter (fun i ↦ i ≡ c [MOD p]), (i : ZMod M)⁻¹) +
        ∑ j ∈ (Finset.Ioo 0 A).filter (fun j ↦ j ≡ c [MOD p]), ((j + B : ℕ) : ZMod M)⁻¹ := by
  have hDisj : Disjoint ((Finset.Ioo 0 B).filter (fun i ↦ i ≡ c [MOD p]))
      (((Finset.Ioo 0 A).filter (fun j ↦ j ≡ c [MOD p])).image (· + B)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter, Finset.mem_Ioo] at hx1; rw [Finset.mem_image] at hx2
    obtain ⟨j, _, rfl⟩ := hx2; omega
  have hUnion : (Finset.Ioo 0 (A + B)).filter (fun i ↦ i ≡ c [MOD p]) =
      (Finset.Ioo 0 B).filter (fun i ↦ i ≡ c [MOD p]) ∪
        ((Finset.Ioo 0 A).filter (fun j ↦ j ≡ c [MOD p])).image (· + B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hx0, hxLt⟩, hxMod⟩
      rcases lt_trichotomy x B with hlt | rfl | hgt
      · exact Or.inl ⟨⟨hx0, hlt⟩, hxMod⟩
      · exfalso; apply hpC
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hpB] at hxMod
        exact Nat.dvd_of_mod_eq_zero hxMod.symm
      · refine Or.inr ⟨x - B, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [Nat.ModEq] at hxMod ⊢
        have hB0 : B % p = 0 := Nat.mod_eq_zero_of_dvd hpB
        have hSub : (x - B) % p = x % p := by
          conv_rhs => rw [show x = (x - B) + B by omega, Nat.add_mod, hB0, add_zero, Nat.mod_mod]
        exact hSub.trans hxMod
    · rintro (⟨⟨hx0, hxLt⟩, hxMod⟩ | ⟨j, ⟨⟨hj0, hjLt⟩, hjMod⟩, rfl⟩)
      · exact ⟨⟨hx0, by omega⟩, hxMod⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.ModEq] at hjMod ⊢
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpB, add_zero, Nat.mod_mod, hjMod]
  rw [hUnion, Finset.sum_union hDisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- First-order inverse expansion $(u + \delta)^{-1} = u^{-1} - \delta u^{-2}$ in `ZMod M` when
$u$ is a unit and $\delta^2 = 0$. -/
lemma inv_add_mul_sq_zero {M : ℕ} {u δ : ZMod M} (hu : IsUnit u) (hδ : δ ^ 2 = 0) :
    (u + δ)⁻¹ = u⁻¹ - δ * (u⁻¹) ^ 2 :=
  ZMod.inv_eq_of_mul_eq_one M (u + δ) _
    (by linear_combination (1 - δ * u⁻¹) * ZMod.mul_inv_of_unit u hu - (u⁻¹) ^ 2 * hδ)

/-- First-order inverse-square expansion $(u + \delta)^{-2} = u^{-2} - 2 \delta u^{-3}$ in `ZMod M`
when $u$ is a unit and $\delta^2 = 0$. -/
lemma inv_sq_add_mul_sq_zero {M : ℕ} {u δ : ZMod M} (hu : IsUnit u) (hδ : δ ^ 2 = 0) :
    ((u + δ)⁻¹) ^ 2 = (u⁻¹) ^ 2 - 2 * δ * (u⁻¹) ^ 3 := by
  rw [inv_add_mul_sq_zero hu hδ]
  linear_combination (u⁻¹) ^ 4 * hδ

/-- Reflection identity $(A - x)^{-1} = -x^{-1}$ in `ZMod M` when $A \equiv 0 \pmod{M}$ and
$\gcd(x, M) = 1$. -/
lemma inv_neg_sub_zmod {M A x : ℕ} (hMA : (A : ZMod M) = 0) (hxA : x < A)
    (hxC : x.Coprime M) : ((A - x : ℕ) : ZMod M)⁻¹ = -(x : ZMod M)⁻¹ := by
  have hu := isUnit_zmod_of_coprime hxC
  have hSub : ((A - x : ℕ) : ZMod M) = -(x : ZMod M) := by
    rw [Nat.cast_sub hxA.le, hMA, zero_sub]
  rw [hSub]
  exact ZMod.inv_eq_of_mul_eq_one M _ _ (by linear_combination ZMod.mul_inv_of_unit _ hu)

private lemma coprimeIoo_sum_inv_eq_zero_mod_prime_pow {p α B : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hα : 1 ≤ α) (hpB : p ^ α ∣ B) :
    ∑ j ∈ coprimeIoo B p, (j : ZMod (p ^ α))⁻¹ = 0 := by
  have hB0 : (B : ZMod (p ^ α)) = 0 := (ZMod.natCast_eq_zero_iff B (p ^ α)).mpr hpB
  have hFlip : (∑ j ∈ coprimeIoo B p, (j : ZMod (p ^ α))⁻¹) =
      -∑ j ∈ coprimeIoo B p, (j : ZMod (p ^ α))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun j _ ↦ B - j) (fun j _ ↦ B - j)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · obtain ⟨hj0, hjLt, hjC⟩ := mem_coprimeIoo.mp hj
      refine mem_coprimeIoo.mpr ⟨by omega, by omega, (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm⟩
      apply hp.coprime_iff_not_dvd.mp hjC.symm
      have hpB1 : p ∣ B := dvd_trans (dvd_pow_self p (by omega)) hpB
      have hpSum : p ∣ (B - j) + j := (Nat.sub_add_cancel hjLt.le).symm ▸ hpB1
      exact (Nat.dvd_add_right hd).mp hpSum
    · obtain ⟨hj0, hjLt, hjC⟩ := mem_coprimeIoo.mp hj
      refine mem_coprimeIoo.mpr ⟨by omega, by omega, (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm⟩
      apply hp.coprime_iff_not_dvd.mp hjC.symm
      have hpB1 : p ∣ B := dvd_trans (dvd_pow_self p (by omega)) hpB
      have hpSum : p ∣ (B - j) + j := (Nat.sub_add_cancel hjLt.le).symm ▸ hpB1
      exact (Nat.dvd_add_right hd).mp hpSum
    · obtain ⟨_, hjLt, _⟩ := mem_coprimeIoo.mp hj; omega
    · obtain ⟨_, hjLt, _⟩ := mem_coprimeIoo.mp hj; omega
    · obtain ⟨_, hjLt, hjC⟩ := mem_coprimeIoo.mp hj
      have hjCopPow : j.Coprime (p ^ α) := hjC.pow_right α
      have hNeg := inv_neg_sub_zmod hB0 hjLt hjCopPow
      rw [hNeg, neg_neg]
  have h2Cop : (2 : ℕ).Coprime (p ^ α) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd ↦
      by have := (Nat.odd_iff.mp hodd); omega).pow_right α
  have hu2 := isUnit_zmod_of_coprime h2Cop
  exact hu2.mul_left_cancel (by
    rw [mul_zero, show ((2 : ℕ) : ZMod (p ^ α)) = 1 + 1 by norm_num, add_mul, one_mul]
    conv_lhs => rhs; rw [hFlip]
    ring)

/-- Projection of `sSum m N p` into `ZMod M` when every prime factor of $M$ equals $p$. -/
lemma zmodOf_sSum_eq {M p m N : ℕ} (hpM : ∀ q, q.Prime → q ∣ M → q = p) :
    Rat.zmodOf M (sSum m N p) =
      ∑ a ∈ coprimeIoo N p, ((a : ZMod M)⁻¹) ^ 2 * ∑ i ∈ coprimeIoo (a * m) p, (i : ZMod M)⁻¹ := by
  have copOfP : ∀ k : ℕ, k.Coprime p → k.Coprime M := fun k hk ↦
    Nat.coprime_of_dvd fun q hqp hqk hqM ↦
      (hqp.coprime_iff_not_dvd.mp ((hpM q hqp hqM) ▸ hk.symm)) hqk
  rw [sSum_def, Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haCM := copOfP a (mem_coprimeIoo.mp ha).2.2
    have hAInt : Rat.IsModIntegral M (((a : ℚ) ^ 2)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one M).div_natCast ha0 haCM).pow 2
    have hIInt : Rat.IsModIntegral M (∑ i ∈ coprimeIoo (a * m) p, (i : ℚ)⁻¹) :=
      Rat.isModIntegral_sum _ _ fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
        simpa using (Rat.isModIntegral_one M).div_natCast hi0 (copOfP i (mem_coprimeIoo.mp hi).2.2)
    rw [zmodOf_mul hAInt hIInt]
    congr 1
    · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum M 2 {a} fun _ hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haCM⟩
    · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum M 1 (coprimeIoo (a * m) p) fun i hi ↦
        ⟨(mem_coprimeIoo.mp hi).1, copOfP i (mem_coprimeIoo.mp hi).2.2⟩
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haCM := copOfP a (mem_coprimeIoo.mp ha).2.2
    refine (((Rat.isModIntegral_one M).div_natCast ha0 haCM).pow 2 |>.congr (by ring)).mul ?_
    exact Rat.isModIntegral_sum _ _ fun i hi ↦ by
      have hi0 : i ≠ 0 := by have := (mem_coprimeIoo.mp hi).1; omega
      simpa using (Rat.isModIntegral_one M).div_natCast hi0 (copOfP i (mem_coprimeIoo.mp hi).2.2)

/-- Projection of `tSum m N p` into `ZMod M` when $\gcd(m, p) = 1$ and every prime factor of $M$
equals $p$. -/
lemma zmodOf_tSum_eq {M p m N : ℕ} (hp : p.Prime) (hm : m.Coprime p)
    (hpM : ∀ q, q.Prime → q ∣ M → q = p) :
    Rat.zmodOf M (tSum m N p) =
      ∑ a ∈ coprimeIoo N p, ((a : ZMod M)⁻¹) ^ 2 *
        ∑ i ∈ (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]), (i : ZMod M)⁻¹ := by
  have copOfP : ∀ k : ℕ, k.Coprime p → k.Coprime M := fun k hk ↦
    Nat.coprime_of_dvd fun q hqp hqk hqM ↦
      (hqp.coprime_iff_not_dvd.mp ((hpM q hqp hqM) ▸ hk.symm)) hqk
  have copFilter : ∀ a ∈ coprimeIoo N p, ∀ i ∈ (Finset.Ioo 0 (a * m)).filter
      (fun i ↦ i ≡ a * m [MOD p]), i.Coprime M := fun a ha i hi ↦ by
    have hMod := (Finset.mem_filter.mp hi).2
    have haC := (mem_coprimeIoo.mp ha).2.2
    have hndvd : ¬ p ∣ i := fun hd ↦ by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd] at hMod
      have hpa : p ∣ a * m := Nat.dvd_of_mod_eq_zero hMod.symm
      rcases hp.dvd_mul.mp hpa with hpa' | hpm
      · exact hp.not_dvd_one (haC ▸ Nat.dvd_gcd hpa' (dvd_refl p))
      · exact hp.not_dvd_one (hm ▸ Nat.dvd_gcd hpm (dvd_refl p))
    exact copOfP i (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [tSum_def, Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haCM := copOfP a (mem_coprimeIoo.mp ha).2.2
    have hAInt : Rat.IsModIntegral M (((a : ℚ) ^ 2)⁻¹) := by
      simpa [inv_pow] using ((Rat.isModIntegral_one M).div_natCast ha0 haCM).pow 2
    have hIInt : Rat.IsModIntegral M
        (∑ i ∈ (Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p]), (i : ℚ)⁻¹) :=
      Rat.isModIntegral_sum _ _ fun i hi ↦ by
        have hi0 : i ≠ 0 := by
          have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1).1; omega
        simpa using (Rat.isModIntegral_one M).div_natCast hi0 (copFilter a ha i hi)
    rw [zmodOf_mul hAInt hIInt]
    congr 1
    · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum M 2 {a} fun _ hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact ⟨Nat.pos_of_ne_zero ha0, haCM⟩
    · simpa [pow_one] using zmodOf_coprimeIoo_pow_inv_sum M 1
        ((Finset.Ioo 0 (a * m)).filter (fun i ↦ i ≡ a * m [MOD p])) fun i hi ↦
          ⟨(Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1).1, copFilter a ha i hi⟩
  · intro a ha
    have ha0 : a ≠ 0 := by have := (mem_coprimeIoo.mp ha).1; omega
    have haCM := copOfP a (mem_coprimeIoo.mp ha).2.2
    refine (((Rat.isModIntegral_one M).div_natCast ha0 haCM).pow 2 |>.congr (by ring)).mul ?_
    exact Rat.isModIntegral_sum _ _ fun i hi ↦ by
      have hi0 : i ≠ 0 := by
        have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1).1; omega
      simpa using (Rat.isModIntegral_one M).div_natCast hi0 (copFilter a ha i hi)

/-- Multiplying by $p$ annihilates any element of `ZMod (p ^ (α + 1))` whose projection to
`ZMod (p ^ α)` is zero. -/
lemma zmod_cast_mul_eq_zero_of_zmod_pow_eq_zero {p α : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ (α + 1)))
    (hx : ZMod.castHom (pow_dvd_pow p (Nat.le_succ α)) (ZMod (p ^ α)) x = 0) :
    (p : ZMod (p ^ (α + 1))) * x = 0 := by
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero (α + 1) hp.ne_zero⟩
  have hxDvd : p ^ α ∣ x.val := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  obtain ⟨k, hk⟩ := hxDvd
  have hkEq : p * x.val = p ^ (α + 1) * k := by
    rw [hk, ← mul_assoc, mul_comm p (p ^ α), ← pow_succ]
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, hkEq, Nat.cast_mul, ZMod.natCast_self,
    zero_mul]

/-- Multiplying by $L$ with $p^\alpha \mid L$ annihilates any element of `ZMod (p ^ (α + 1))`
whose projection to `ZMod p` is zero. -/
lemma zmod_mul_nat_cast_eq_zero_of_mod_p_zero {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (L : ℕ) (hpL : p ^ α ∣ L) (x : ZMod (p ^ (α + 1)))
    (hx : ZMod.castHom (dvd_trans (dvd_pow_self p (by omega : α ≠ 0))
      (pow_dvd_pow p (Nat.le_succ α))) (ZMod p) x = 0) :
    (L : ZMod (p ^ (α + 1))) * x = 0 := by
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero (α + 1) hp.ne_zero⟩
  have hxDvd : p ∣ x.val := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    exact hx
  obtain ⟨k, hk⟩ := hxDvd
  rw [← ZMod.natCast_zmod_val x, hk, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ]
  exact Nat.mul_dvd_mul hpL (dvd_mul_right p k)

/-! ### Section B: Prime-Power Congruence for `sSum` -/

private lemma zmod_sum_coprime_add_mul_step {p α L m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hα : 1 ≤ α) (hpL : p ^ α ∣ L) :
    (∑ a ∈ coprimeIoo (p * L) p,
        ((a : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
          ∑ i ∈ coprimeIoo (a * m) p, (i : ZMod (p ^ (α + 1)))⁻¹) =
      (p : ZMod (p ^ (α + 1))) *
        ∑ s ∈ coprimeIoo L p,
          ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
            ∑ j ∈ coprimeIoo (s * m) p, (j : ZMod (p ^ (α + 1)))⁻¹ := by
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero (α + 1) hp.ne_zero⟩
  have hp1 : p ∣ L := dvd_trans (dvd_pow_self p (by omega)) hpL
  rw [coprimeIoo_mul_block_sum_eq hp hp1 p]
  have hLsq : ((L : ZMod (p ^ (α + 1)))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    calc p ^ (α + 1) ∣ p ^ (2 * α) := Nat.pow_dvd_pow p (by omega)
      _ = (p ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ∣ L ^ 2 := pow_dvd_pow_of_dvd hpL 2
  have hPreStep : ∀ u : ℕ,
      (∑ i ∈ coprimeIoo ((u + 1) * (L * m)) p, (i : ZMod (p ^ (α + 1)))⁻¹) =
        (∑ i ∈ coprimeIoo (u * (L * m)) p, (i : ZMod (p ^ (α + 1)))⁻¹) +
          ∑ j ∈ coprimeIoo (L * m) p, ((j + u * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹ := by
    intro u
    rw [show (u + 1) * (L * m) = L * m + u * (L * m) by ring]
    exact coprimeIoo_add_mul_eq_union hp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp1 m) u)
  have hPrefixBlock : ∀ t : ℕ,
      (∑ i ∈ coprimeIoo (t * (L * m)) p, (i : ZMod (p ^ (α + 1)))⁻¹) =
        (t : ZMod (p ^ (α + 1))) * (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) -
          ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) *
            (m : ZMod (p ^ (α + 1))) *
            (∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hPreStep t, ih]
      have hShift : (∑ j ∈ coprimeIoo (L * m) p, ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹) =
          (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) -
            (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
              (∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) := by
        have hEach : ∀ j ∈ coprimeIoo (L * m) p,
            ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹ =
              (j : ZMod (p ^ (α + 1)))⁻¹ -
                (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
                  ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2 := fun j hj ↦ by
          have hjC := (mem_coprimeIoo.mp hj).2.2.pow_right (α + 1)
          have huJ := isUnit_zmod_of_coprime hjC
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
  have hMapInvPow : ∀ (k : ℕ) (hk : k.Coprime p),
      φα ((k : ZMod (p ^ (α + 1)))⁻¹) = (k : ZMod (p ^ α))⁻¹ := fun k hk ↦ by
    have hu := isUnit_zmod_of_coprime (hk.pow_right (α + 1))
    have h1 := congrArg φα (ZMod.mul_inv_of_unit _ hu)
    rw [map_mul, map_one, map_natCast] at h1
    exact (ZMod.inv_eq_of_mul_eq_one (p ^ α) (k : ZMod (p ^ α)) _ h1).symm
  have hSumInvAlpha0 :
      φα (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) = 0 := by
    rw [map_sum]
    have hEq : ∑ j ∈ coprimeIoo (L * m) p, φα ((j : ZMod (p ^ (α + 1)))⁻¹) =
        ∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ α))⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ hMapInvPow j (mem_coprimeIoo.mp hj).2.2
    rw [hEq]
    exact coprimeIoo_sum_inv_eq_zero_mod_prime_pow hp (hp.odd_of_ne_two (by omega)) hα
      (dvd_mul_of_dvd_left hpL m)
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
  have hPmulSumInv : (p : ZMod (p ^ (α + 1))) *
      (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) = 0 :=
    zmod_cast_mul_eq_zero_of_zmod_pow_eq_zero hp _ hSumInvAlpha0
  have hSumT_mul_SumInv : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
      (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) = 0 := by
    have hDvd : p ∣ (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))).val := by
      have hZ := hSumT_mod_p
      rw [← ZMod.natCast_zmod_val (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))),
        map_natCast, ZMod.natCast_eq_zero_iff] at hZ
      exact hZ
    obtain ⟨k, hk⟩ := hDvd
    rw [← ZMod.natCast_zmod_val (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))), hk, Nat.cast_mul,
      mul_comm (p : ZMod (p ^ (α + 1))) (k : ZMod (p ^ (α + 1))), mul_assoc, hPmulSumInv, mul_zero]
  have hInnerTerm : ∀ s ∈ coprimeIoo L p, ∀ t ∈ Finset.range p,
      (((s + t * L : ℕ) : ZMod (p ^ (α + 1)))⁻¹) ^ 2 *
        (∑ i ∈ coprimeIoo ((s + t * L) * m) p, (i : ZMod (p ^ (α + 1)))⁻¹) =
      (((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 -
          2 * (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) *
            ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3) *
        ((t : ZMod (p ^ (α + 1))) * (∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) -
          ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) *
            (m : ZMod (p ^ (α + 1))) *
            (∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) +
          (∑ j ∈ coprimeIoo (s * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) -
          (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
            (∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) := by
    intro s hs t _
    have hsC := (mem_coprimeIoo.mp hs).2.2.pow_right (α + 1)
    have huS := isUnit_zmod_of_coprime hsC
    have hδS : ((t * L : ℕ) : ZMod (p ^ (α + 1))) ^ 2 = 0 := by
      rw [Nat.cast_mul, mul_pow, hLsq, mul_zero]
    have hInvSq : (((s + t * L : ℕ) : ZMod (p ^ (α + 1)))⁻¹) ^ 2 =
        ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2 -
          2 * (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) *
            ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 := by
      rw [Nat.cast_add]
      simpa [Nat.cast_mul, mul_assoc] using inv_sq_add_mul_sq_zero huS hδS
    rw [hInvSq]; congr 1
    rw [add_mul, show s * m + t * L * m = s * m + t * (L * m) by ring,
      coprimeIoo_add_mul_eq_union hp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp1 m) t),
      hPrefixBlock t]
    have hTailShift : (∑ j ∈ coprimeIoo (s * m) p,
          ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹) =
        (∑ j ∈ coprimeIoo (s * m) p, (j : ZMod (p ^ (α + 1)))⁻¹) -
          (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
            (∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) := by
      have hEach : ∀ j ∈ coprimeIoo (s * m) p,
          ((j + t * (L * m) : ℕ) : ZMod (p ^ (α + 1)))⁻¹ =
            (j : ZMod (p ^ (α + 1)))⁻¹ -
              (t : ZMod (p ^ (α + 1))) * (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
                ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2 := fun j hj ↦ by
        have hjC := (mem_coprimeIoo.mp hj).2.2.pow_right (α + 1)
        have huJ := isUnit_zmod_of_coprime hjC
        have hδJ : ((t * (L * m) : ℕ) : ZMod (p ^ (α + 1))) ^ 2 = 0 := by
          rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow, hLsq]; ring
        rw [Nat.cast_add]
        simpa [Nat.cast_mul, mul_assoc] using inv_add_mul_sq_zero huJ hδJ
      rw [Finset.sum_congr rfl hEach, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hTailShift]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.sum_congr rfl (hInnerTerm s hs)]
  let A1 : ZMod (p ^ (α + 1)) := ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 2
  let A2 : ZMod (p ^ (α + 1)) := 2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3
  let B1 : ZMod (p ^ (α + 1)) := ∑ j ∈ coprimeIoo (L * m) p, (j : ZMod (p ^ (α + 1)))⁻¹
  let B2 : ZMod (p ^ (α + 1)) :=
    (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
      (∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)
  let C1 : ZMod (p ^ (α + 1)) := ∑ j ∈ coprimeIoo (s * m) p, (j : ZMod (p ^ (α + 1)))⁻¹
  let C2 : ZMod (p ^ (α + 1)) :=
    (L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
      (∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)
  have hExpand : ∀ t ∈ Finset.range p,
      (A1 - (t : ZMod (p ^ (α + 1))) * A2) *
        ((t : ZMod (p ^ (α + 1))) * B1 - ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * B2 +
          C1 - (t : ZMod (p ^ (α + 1))) * C2) =
      A1 * C1 + (t : ZMod (p ^ (α + 1))) * (A1 * B1 - A1 * C2 - A2 * C1) -
        ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * (A1 * B2) -
        (t : ZMod (p ^ (α + 1))) ^ 2 * (A2 * B1) +
        ((t : ZMod (p ^ (α + 1))) * ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) * (A2 * B2) +
        (t : ZMod (p ^ (α + 1))) ^ 2 * (A2 * C2) := fun t _ ↦ by ring
  suffices hSuff : (∑ x ∈ Finset.range p, (A1 - (x : ZMod (p ^ (α + 1))) * A2) *
      ((x : ZMod (p ^ (α + 1))) * B1 - ((x.choose 2 : ℕ) : ZMod (p ^ (α + 1))) * B2 +
        C1 - (x : ZMod (p ^ (α + 1))) * C2)) = (p : ZMod (p ^ (α + 1))) * (A1 * C1) by
    rw [← hSuff]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [A1, A2, B1, B2, C1, C2]; ring
  rw [Finset.sum_congr rfl hExpand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul]
  have hA2B2 : A2 * B2 = 0 := by
    dsimp [A2, B2]
    linear_combination (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * (m : ZMod (p ^ (α + 1))) *
      (∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) * hLsq
  have hA2C2 : A2 * C2 = 0 := by
    dsimp [A2, C2]
    linear_combination (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * (m : ZMod (p ^ (α + 1))) *
      (∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) * hLsq
  have hT_AB : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A1 * B1 - A1 * C2 - A2 * C1) =
      0 := by
    have h1 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A1 * B1) = 0 := by
      rw [mul_comm A1 B1, ← mul_assoc, hSumT_mul_SumInv, zero_mul]
    have h2 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A1 * C2) = 0 := by
      dsimp only [C2]
      rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
          (A1 * ((L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
            ∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) =
          ((L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
            (A1 * (m : ZMod (p ^ (α + 1))) *
              ∑ j ∈ coprimeIoo (s * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) by ring,
        hLmulSumT, zero_mul]
    have h3 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) * (A2 * C1) = 0 := by
      dsimp only [A2]
      rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
          ((2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3) * C1) =
          ((L : ZMod (p ^ (α + 1))) * ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1)))) *
            (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * C1) by ring,
        hLmulSumT, zero_mul]
    rw [mul_sub, mul_sub, h1, h2, h3, sub_zero, sub_zero]
  have hCh_B2 : (∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) * (A1 * B2) =
      0 := by
    dsimp only [B2]
    rw [show (∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) *
        (A1 * ((L : ZMod (p ^ (α + 1))) * (m : ZMod (p ^ (α + 1))) *
          ∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2)) =
        ((L : ZMod (p ^ (α + 1))) *
          ∑ t ∈ Finset.range p, ((t.choose 2 : ℕ) : ZMod (p ^ (α + 1)))) *
          (A1 * (m : ZMod (p ^ (α + 1))) *
            ∑ j ∈ coprimeIoo (L * m) p, ((j : ZMod (p ^ (α + 1)))⁻¹) ^ 2) by ring,
      hLmulSumCh2, zero_mul]
  have hT2_B1 : (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) * (A2 * B1) = 0 := by
    dsimp only [A2]
    rw [show (∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) *
        ((2 * (L : ZMod (p ^ (α + 1))) * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3) * B1) =
        ((L : ZMod (p ^ (α + 1))) *
          ∑ t ∈ Finset.range p, (t : ZMod (p ^ (α + 1))) ^ 2) *
          (2 * ((s : ZMod (p ^ (α + 1)))⁻¹) ^ 3 * B1) by ring,
      hLmulSumT2, zero_mul]
  rw [hA2B2, hA2C2, mul_zero, mul_zero, add_zero, add_zero, hT_AB, hCh_B2, hT2_B1, add_zero,
    sub_zero, sub_zero]

/-- For any prime $p \ge 5$, $\alpha \ge 1$, and $n, m \in \mathbb{N}$,
$$S(m, n p^\alpha; p) \equiv n p^{\alpha - 1} m^2 B_{p - 3} \pmod{p^\alpha}.$$ -/
theorem sSum_pow_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n m : ℕ)
    {α : ℕ} (hα : 1 ≤ α) :
    Rat.QModEq (p ^ α) (sSum m (n * p ^ α) p)
      ((n : ℚ) * (p : ℚ) ^ (α - 1) * (m : ℚ) ^ 2 * bernoulli (p - 3)) := by
  induction α, hα using Nat.le_induction with
  | base =>
    simpa [pow_one] using sSum_modEq_bernoulli hp (hp.odd_of_ne_two (by omega)) n m
  | succ α hα1 ih =>
    have hpOdd := hp.odd_of_ne_two (by omega)
    have hBInt : Rat.IsModIntegral (p ^ α) (bernoulli (p - 3)) :=
      (isModIntegral_bernoulli_sub_three hp hpOdd).pow_right α
    have hSInt : Rat.IsModIntegral (p ^ (α + 1)) (sSum m (n * p ^ (α + 1)) p) :=
      (isModIntegral_sSum m (n * p ^ (α + 1)) p).pow_right (α + 1)
    have hPrevInt : Rat.IsModIntegral (p ^ α) (sSum m (n * p ^ α) p) :=
      (isModIntegral_sSum m (n * p ^ α) p).pow_right α
    have hRInt : Rat.IsModIntegral (p ^ α)
        ((n : ℚ) * (p : ℚ) ^ (α - 1) * (m : ℚ) ^ 2 * bernoulli (p - 3)) :=
      (((Rat.isModIntegral_natCast _ n).mul ((Rat.isModIntegral_natCast _ p).pow (α - 1))).mul
        ((Rat.isModIntegral_natCast _ m).pow 2)).mul hBInt
    have hpRhs : Rat.QModEq (p ^ (α + 1))
        ((p : ℚ) * sSum m (n * p ^ α) p)
        ((n : ℚ) * (p : ℚ) ^ α * (m : ℚ) ^ 2 * bernoulli (p - 3)) := by
      have hpPow : (sSum m (n * p ^ α) p -
          (n : ℚ) * (p : ℚ) ^ (α - 1) * (m : ℚ) ^ 2 * bernoulli (p - 3)).den.Coprime p :=
        ((hPrevInt.sub hRInt).symm.coprime_dvd_left (dvd_pow_self p (by omega))).symm
      have hMul := ih.mul_natCast_modulus (p := p) hpPow
      rw [show p * p ^ α = p ^ (α + 1) by rw [pow_succ']] at hMul
      have hEqR : (p : ℚ) * ((n : ℚ) * (p : ℚ) ^ (α - 1) * (m : ℚ) ^ 2 * bernoulli (p - 3)) =
          (n : ℚ) * (p : ℚ) ^ α * (m : ℚ) ^ 2 * bernoulli (p - 3) := by
        rw [show α = (α - 1) + 1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel]; ring
      rwa [hEqR] at hMul
    refine Rat.QModEq.trans ?_ hpRhs
    have hpSInt : Rat.IsModIntegral (p ^ (α + 1)) ((p : ℚ) * sSum m (n * p ^ α) p) :=
      (Rat.isModIntegral_natCast _ p).mul ((isModIntegral_sSum m (n * p ^ α) p).pow_right (α + 1))
    rw [Rat.qModEq_iff_zmodOf_eq hSInt hpSInt]
    have hpQ : ∀ q, q.Prime → q ∣ p ^ (α + 1) → q = p := fun q hq hqd ↦
      (hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqd) |>.symm
    rw [zmodOf_sSum_eq hpQ, zmodOf_mul (Rat.isModIntegral_natCast _ p)
      ((isModIntegral_sSum m (n * p ^ α) p).pow_right (α + 1)), Rat.zmodOf_natCast,
      zmodOf_sSum_eq hpQ, show n * p ^ (α + 1) = p * (n * p ^ α) by rw [pow_succ']; ring]
    exact zmod_sum_coprime_add_mul_step hp hp5 hα1 (dvd_mul_left (p ^ α) n)

/-! ### Section C: Boundary Counterexamples at $p = 3, \alpha = 2$ -/

/-- At $p = 3$, $\alpha = 2$, $n = 1$, $m = 1$, all odd-prime and coprimality hypotheses hold,
yet $n p^{\alpha - 1} m^2 B_{p - 3} = 3$ while
$S(1, 9; 3) = \frac{152487}{313600} \equiv 0 \not\equiv 3 \pmod{9}$. -/
theorem sSum_three_nine_counterexample :
    Nat.Prime 3 ∧ Odd 3 ∧ (1 : ℕ).Coprime 3 ∧ 1 ≤ 2 ∧
      ¬ Rat.QModEq (3 ^ 2) (sSum 1 (1 * 3 ^ 2) 3)
        ((1 : ℚ) * (3 : ℚ) ^ (2 - 1) * (1 : ℚ) ^ 2 * bernoulli (3 - 3)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hVal : sSum 1 (1 * 3 ^ 2) 3 = 152487 / 313600 := by
    have hCop9 : coprimeIoo 9 3 = ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by decide
    have hCop1 : coprimeIoo 1 3 = (∅ : Finset ℕ) := by decide
    have hCop2 : coprimeIoo 2 3 = ({1} : Finset ℕ) := by decide
    have hCop4 : coprimeIoo 4 3 = ({1, 2} : Finset ℕ) := by decide
    have hCop5 : coprimeIoo 5 3 = ({1, 2, 4} : Finset ℕ) := by decide
    have hCop7 : coprimeIoo 7 3 = ({1, 2, 4, 5} : Finset ℕ) := by decide
    have hCop8 : coprimeIoo 8 3 = ({1, 2, 4, 5, 7} : Finset ℕ) := by decide
    rw [sSum_def, one_mul, show (3 : ℕ) ^ 2 = 9 by decide, hCop9]
    simp only [mul_one, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
    norm_num [hCop1, hCop2, hCop4, hCop5, hCop7, hCop8,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ))]
  rw [hVal, show 3 - 3 = 0 by rfl, bernoulli_zero]
  norm_num [Rat.qModEq_iff]

/-- At $p = 3$, $\alpha = 2$, $n = 1$, $m = 2$, all odd-prime and coprimality hypotheses hold,
yet $n \frac{m^3 - m}{3m} p^{\alpha - 1} B_{p - 3} = 3$ while
$T(2, 9; 3) = \frac{17609841}{44844800} \equiv 0 \not\equiv 3 \pmod{9}$. -/
theorem tSum_three_nine_counterexample :
    Nat.Prime 3 ∧ Odd 3 ∧ (1 : ℕ).Coprime 3 ∧ (2 : ℕ).Coprime 3 ∧ 1 ≤ 2 ∧
      ¬ Rat.QModEq (3 ^ 2) (tSum 2 (1 * 3 ^ 2) 3)
        ((1 : ℚ) * (((2 : ℚ) ^ 3 - 2) / (3 * 2)) *
          (3 : ℚ) ^ (2 - 1) * bernoulli (3 - 3)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hVal : tSum 2 (1 * 3 ^ 2) 3 = 17609841 / 44844800 := by
    have hCop9 : coprimeIoo 9 3 = ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by decide
    have hF1 : (Finset.Ioo 0 (1 * 2)).filter (fun i ↦ i ≡ 1 * 2 [MOD 3]) = ∅ := by decide
    have hF2 : (Finset.Ioo 0 (2 * 2)).filter (fun i ↦ i ≡ 2 * 2 [MOD 3]) = {1} := by decide
    have hF4 : (Finset.Ioo 0 (4 * 2)).filter (fun i ↦ i ≡ 4 * 2 [MOD 3]) = {2, 5} := by decide
    have hF5 : (Finset.Ioo 0 (5 * 2)).filter (fun i ↦ i ≡ 5 * 2 [MOD 3]) = {1, 4, 7} := by decide
    have hF7 : (Finset.Ioo 0 (7 * 2)).filter (fun i ↦ i ≡ 7 * 2 [MOD 3]) =
        {2, 5, 8, 11} := by decide
    have hF8 : (Finset.Ioo 0 (8 * 2)).filter (fun i ↦ i ≡ 8 * 2 [MOD 3]) =
        {1, 4, 7, 10, 13} := by decide
    rw [tSum_def, one_mul, show (3 : ℕ) ^ 2 = 9 by decide, hCop9]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)), Finset.sum_singleton]
    norm_num [hF1, hF2, hF4, hF5, hF7, hF8,
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({5} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({4, 7} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({7} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({5, 8, 11} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({8, 11} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({11} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({4, 7, 10, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({7, 10, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({10, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (10 : ℕ) ∉ ({13} : Finset ℕ))]
  rw [hVal, show 3 - 3 = 0 by rfl, bernoulli_zero]
  norm_num [Rat.qModEq_iff]

end Papers.arxiv_2511_23308
