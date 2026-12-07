module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sums of Two Powers in Finite Fields

This module formalizes and proves Small's criterion (1977) for every element of a finite field
$\mathbb{F}_q$ to be representable as a sum of two $k$-th powers, under standard Lean axioms.
Specifically, if $k > 0$, $\delta = \gcd(q - 1, k)$, and $q > (\delta - 1)^4$, then for every
$z \in \mathbb{F}_q$ there exist $x, y \in \mathbb{F}_q$ such that $x^k + y^k = z$.

The proof reduces $k$-th powers to $\delta$-th powers via Bézout's identity in
$\mathbb{F}_q^\times$, expresses the point-count indicator of $\delta$-th powers using a complex
multiplicative character of exact order $\delta$, expands the number of solutions
$x^\delta + y^\delta = z$ in terms of Jacobi sums, and applies the classical norm bounds
$|J(\chi^i, \chi^{-i})| = 1$ and $|J(\chi^i, \chi^j)| = \sqrt{q}$ for
$i + j \not\equiv 0 \pmod{\delta}$. We also prove sharpness on $\mathbb{F}_5$ with $k = 4$, where
$\delta = 4$, $(\delta - 1)^4 = 81 \ge 5$, and $3$ is not a sum of two fourth powers.

## Main declarations

* `Papers.arxiv_2501_00577.exists_add_pow_eq_of_gt_gcd_sub_one_pow_four`: every element of a
  finite field `F` of cardinality `q` is a sum of two `k`-th powers whenever `0 < k` and
  `((q - 1).gcd k - 1) ^ 4 < q`.
* `Papers.arxiv_2501_00577.not_exists_add_pow_four_eq_three_zmod_five`: `(3 : ZMod 5)` is not a
  sum of two fourth powers.
* `Papers.arxiv_2501_00577.exists_not_sum_two_fourth_powers_zmod_five`: over `ZMod 5` with
  `k = 4`, the lower bound `((q - 1).gcd 4 - 1) ^ 4 < q` fails and there exists an element not
  expressible as a sum of two fourth powers.

## Source correspondence

* Theorem 5.10 (`\label{theoremksum}`, citing Small 1977) in
  `main.tex` -> `exists_add_pow_eq_of_gt_gcd_sub_one_pow_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00577

private lemma exists_pow_eq_pow_gcd_card_sub_one
    {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 0 < k) (u : F) :
    ∃ x : F, x ^ k = u ^ ((Fintype.card F - 1).gcd k) := by
  classical
  set q1 := Fintype.card F - 1
  rcases eq_or_ne u 0 with rfl | hu
  · refine ⟨0, ?_⟩
    rw [zero_pow hk.ne', zero_pow (Nat.gcd_pos_of_pos_right q1 hk).ne']
  · let u₀ : Fˣ := Units.mk0 u hu
    have hbez : ((q1.gcd k : ℕ) : ℤ) = (q1 : ℤ) * q1.gcdA k + (k : ℤ) * q1.gcdB k :=
      Nat.gcd_eq_gcd_ab q1 k
    have hu_card : u₀ ^ q1 = 1 := by
      rw [show q1 = Fintype.card Fˣ from (Fintype.card_units (α := F)).symm]
      exact pow_card_eq_one
    have hunit : (u₀ ^ q1.gcdB k) ^ k = u₀ ^ q1.gcd k := by
      rw [← zpow_natCast _ k, ← zpow_natCast _ (q1.gcd k), hbez, zpow_add, zpow_mul,
        zpow_natCast u₀ q1, hu_card, one_zpow, one_mul, ← zpow_mul, mul_comm]
    refine ⟨((u₀ ^ q1.gcdB k : Fˣ) : F), ?_⟩
    simpa [u₀] using congrArg ((↑) : Fˣ → F) hunit

private lemma card_units_pow_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {δ : ℕ}
    (hδ : 0 < δ) (hdvd : δ ∣ Fintype.card F - 1) :
    (Finset.univ.filter fun w : Fˣ ↦ w ^ δ = 1).card = δ := by
  apply le_antisymm (IsCyclic.card_pow_eq_one_le hδ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨d, hd⟩ := hdvd
  have hq1_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ hq1_pos)
  nth_rw 1 [← Finset.card_range δ]
  refine Finset.card_le_card_of_injOn (fun t ↦ g ^ (d * t))
    (fun t _ ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      (g ^ (d * t)) ^ δ = g ^ (d * t * δ) := (pow_mul g (d * t) δ).symm
      _ = g ^ ((δ * d) * t) := by ring_nf
      _ = (g ^ orderOf g) ^ t := by rw [pow_mul, hg_ord, hd]
      _ = 1 := by rw [pow_orderOf_eq_one, one_pow]
  · simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
    have hlt₁ : d * t₁ < orderOf g := by
      rw [hg_ord, hd, mul_comm δ d]
      exact Nat.mul_lt_mul_of_pos_left ht₁ hd_pos
    have hlt₂ : d * t₂ < orderOf g := by
      rw [hg_ord, hd, mul_comm δ d]
      exact Nat.mul_lt_mul_of_pos_left ht₂ hd_pos
    exact Nat.eq_of_mul_eq_mul_left hd_pos (pow_injOn_Iio_orderOf hlt₁ hlt₂ h)

private lemma card_pow_eq_of_exists_units_pow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {δ : ℕ}
    (hδ : 0 < δ) (hdvd : δ ∣ Fintype.card F - 1) {u v₀ : Fˣ} (hv₀ : v₀ ^ δ = u) :
    (Finset.univ.filter fun x : F ↦ x ^ δ = (u : F)).card = δ := by
  refine Eq.trans ?_ (card_units_pow_eq_one hδ hdvd)
  symm
  refine Finset.card_bij (fun w _ ↦ ((v₀ * w : Fˣ) : F)) (fun w hw ↦ ?_)
    (fun w₁ _ w₂ _ h ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [← Units.val_pow_eq_pow_val, mul_pow, hv₀, hw, mul_one]
  · exact mul_left_cancel (Units.val_injective h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow hδ.ne'] at hx
      exact u.ne_zero hx.symm
    let x₀ : Fˣ := Units.mk0 x hx0
    have hx₀_pow : x₀ ^ δ = u := Units.ext (by simpa [x₀] using hx)
    refine ⟨v₀⁻¹ * x₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_pow, inv_pow, hv₀, hx₀_pow, inv_mul_cancel]
    · simp [x₀]

private lemma exists_units_pow_of_mulChar_eq_one
    {F : Type*} [Field F] [Finite F] {δ : ℕ}
    {χ : MulChar F ℂ} (hχ : orderOf χ = δ) {u : Fˣ} (hu : χ (u : F) = 1) :
    ∃ v : Fˣ, v ^ δ = u := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨m, rfl⟩ : u ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg u)
  have hχm : χ ^ m = 1 := by
    rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, MulChar.one_apply_coe]
    simpa [Units.val_pow_eq_pow_val, map_pow] using hu
  have hdvd : δ ∣ m := hχ ▸ orderOf_dvd_of_pow_eq_one hχm
  obtain ⟨c, rfl⟩ := hdvd
  exact ⟨g ^ c, by rw [← pow_mul, mul_comm]⟩

private lemma card_pow_eq_eq_one_add_sum_mulChar
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {δ : ℕ}
    (hδ : 0 < δ) {χ : MulChar F ℂ} (hχ : orderOf χ = δ) (a : F) :
    ((Finset.univ.filter fun x : F ↦ x ^ δ = a).card : ℂ) =
      1 + ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a := by
  have hdvd : δ ∣ Fintype.card F - 1 := hχ ▸ MulChar.orderOf_dvd_card_sub_one F χ
  have hχ_pow : χ ^ δ = 1 := hχ ▸ pow_orderOf_eq_one χ
  rcases eq_or_ne a 0 with rfl | ha
  · have hfilter : (Finset.univ.filter fun x : F ↦ x ^ δ = 0) = {0} := by
      ext x
      simp [hδ.ne']
    rw [hfilter, Finset.card_singleton, Nat.cast_one]
    have hsum : ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) (0 : F) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (χ ^ i).map_zero
    rw [hsum, add_zero]
  · let u : Fˣ := Units.mk0 a ha
    have ha_coe : (u : F) = a := Units.val_mk0 ha
    have hrhs : 1 + ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a = ∑ i ∈ Finset.range δ, (χ u) ^ i := by
      rw [← ha_coe]
      have hcongr : ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) (u : F) = ∑ i ∈ Finset.Ico 1 δ, (χ u) ^ i :=
        Finset.sum_congr rfl fun i _ ↦ χ.pow_apply_coe i u
      rw [hcongr, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hδ, pow_zero]
    rw [hrhs]
    by_cases hex : ∃ v : Fˣ, v ^ δ = u
    · obtain ⟨v₀, hv₀⟩ := hex
      rw [← ha_coe, card_pow_eq_of_exists_units_pow hδ hdvd hv₀]
      have hχu : χ (u : F) = 1 := by
        rw [← hv₀, Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply_coe, hχ_pow,
          MulChar.one_apply_coe]
      simp [hχu]
    · have hempty : (Finset.univ.filter fun x : F ↦ x ^ δ = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact ha (by simpa [zero_pow hδ.ne'] using hx.symm)
        exact hex ⟨Units.mk0 x hx0, Units.ext (by simpa [u] using hx)⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hχu_ne : χ (u : F) ≠ 1 := fun h1 ↦ hex (exists_units_pow_of_mulChar_eq_one hχ h1)
      have hχu_pow : (χ (u : F)) ^ δ = 1 := by
        rw [← χ.pow_apply_coe, hχ_pow, MulChar.one_apply_coe]
      have hgeom := geom_sum_mul (χ (u : F)) δ
      rw [hχu_pow, sub_self] at hgeom
      exact ( (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hχu_ne) ).symm

private lemma card_add_pow_eq_sum_mul_card
    {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F] (f : F → F) (z : F) :
    ((Finset.univ : Finset (F × F)).filter fun p ↦ f p.1 + f p.2 = z).card =
      ∑ a : F, (Finset.univ.filter fun x : F ↦ f x = a).card *
        (Finset.univ.filter fun y : F ↦ f y = z - a).card := by
  calc
    ((Finset.univ : Finset (F × F)).filter fun p ↦ f p.1 + f p.2 = z).card
      = ∑ x : F, ∑ y : F, if f x + f y = z then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ x : F, ∑ y : F, ∑ a : F,
          (if f x = a then 1 else 0) * (if f y = z - a then 1 else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          eq_sub_iff_add_eq']
    _ = ∑ a : F, (Finset.univ.filter fun x : F ↦ f x = a).card *
          (Finset.univ.filter fun y : F ↦ f y = z - a).card := by
        simp only [Finset.card_filter, Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm]
        exact Finset.sum_comm

private lemma sum_mulChar_mul_sub_eq_jacobiSum
    {F : Type*} [Field F] [Fintype F] (ψ₁ ψ₂ : MulChar F ℂ) {z : F} (hz : z ≠ 0) :
    ∑ a : F, ψ₁ a * ψ₂ (z - a) = (ψ₁ * ψ₂) z * jacobiSum ψ₁ ψ₂ := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ z hz)]
  simp only [Equiv.mulLeft₀_apply, ← mul_one_sub, map_mul, MulChar.mul_apply, jacobiSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma card_add_pow_eq_card_add_sum_jacobiSum
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {δ : ℕ}
    (hδ : 0 < δ) {χ : MulChar F ℂ} (hχ : orderOf χ = δ) {z : F} (hz : z ≠ 0) :
    (((Finset.univ : Finset (F × F)).filter fun p ↦ p.1 ^ δ + p.2 ^ δ = z).card : ℂ) =
      (Fintype.card F : ℂ) +
        ∑ p ∈ Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ,
          (χ ^ p.1 * χ ^ p.2) z * jacobiSum (χ ^ p.1) (χ ^ p.2) := by
  rw [card_add_pow_eq_sum_mul_card (fun x : F ↦ x ^ δ) z, Nat.cast_sum]
  have hstep : ∀ a : F,
      (((Finset.univ.filter fun x : F ↦ x ^ δ = a).card *
        (Finset.univ.filter fun y : F ↦ y ^ δ = z - a).card : ℕ) : ℂ) =
      (1 + ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a) *
        (1 + ∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a)) := by
    intro a
    rw [Nat.cast_mul, card_pow_eq_eq_one_add_sum_mulChar hδ hχ a,
      card_pow_eq_eq_one_add_sum_mulChar hδ hχ (z - a)]
  simp_rw [hstep]
  have hexpand : ∀ a : F,
      (1 + ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a) * (1 + ∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a)) =
        (1 : ℂ) + (∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a) +
          (∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a)) +
          (∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a) * (∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a)) := by
    intro a
    ring
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hne_one : ∀ {i : ℕ}, i ∈ Finset.Ico 1 δ → χ ^ i ≠ 1 := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    exact pow_ne_one_of_lt_orderOf (by lia) (hχ ▸ hi.2)
  have hcross₁ : ∑ a : F, ∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i hi ↦ MulChar.sum_eq_zero_of_ne_one (hne_one hi)
  have hcross₂ : ∑ a : F, ∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hcomp : ∑ a : F, (χ ^ j) (z - a) = ∑ a : F, (χ ^ j) a :=
      (Equiv.subLeft z).sum_comp (χ ^ j)
    rw [hcomp, MulChar.sum_eq_zero_of_ne_one (hne_one hj)]
  have hconst : ∑ _a : F, (1 : ℂ) = (Fintype.card F : ℂ) := by
    simp
  rw [hconst, hcross₁, hcross₂, add_zero, add_zero]
  congr 1
  have hprod : ∀ a : F,
      (∑ i ∈ Finset.Ico 1 δ, (χ ^ i) a) * (∑ j ∈ Finset.Ico 1 δ, (χ ^ j) (z - a)) =
        ∑ p ∈ Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ, (χ ^ p.1) a * (χ ^ p.2) (z - a) := by
    intro a
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [hprod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact sum_mulChar_mul_sub_eq_jacobiSum (χ ^ p.1) (χ ^ p.2) hz

private lemma norm_mulChar_eq_one_of_ne_zero
    {F : Type*} [Field F] [Finite F] (ψ : MulChar F ℂ) {z : F} (hz : z ≠ 0) :
    ‖ψ z‖ = 1 := by
  classical
  cases nonempty_fintype F
  have : NeZero (Fintype.card Fˣ) := ⟨Fintype.card_ne_zero⟩
  let u : Fˣ := Units.mk0 z hz
  have hmem := ψ.apply_mem_rootsOfUnity u
  simpa [u] using Complex.norm_eq_one_of_mem_rootsOfUnity hmem

private lemma norm_jacobiSum_pow_eq_one_of_add_eq
    {F : Type*} [Field F] [Fintype F] {δ i j : ℕ}
    {χ : MulChar F ℂ} (hχ : orderOf χ = δ)
    (hi : i ∈ Finset.Ico 1 δ) (hij : i + j = δ) :
    ‖jacobiSum (χ ^ i) (χ ^ j)‖ = 1 := by
  simp only [Finset.mem_Ico] at hi
  have hχi : χ ^ i ≠ 1 := pow_ne_one_of_lt_orderOf (by lia) (hχ ▸ hi.2)
  have hmul : χ ^ i * χ ^ j = 1 := by
    rw [← pow_add, hij, ← hχ, pow_orderOf_eq_one]
  have hj_inv : χ ^ j = (χ ^ i)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [hj_inv, jacobiSum_nontrivial_inv hχi, norm_neg]
  exact norm_mulChar_eq_one_of_ne_zero (χ ^ i) (neg_ne_zero.mpr one_ne_zero)

private lemma norm_jacobiSum_pow_eq_sqrt_of_add_ne
    {F : Type*} [Field F] [Fintype F] {δ i j : ℕ}
    {χ : MulChar F ℂ} (hχ : orderOf χ = δ)
    (hi : i ∈ Finset.Ico 1 δ) (hj : j ∈ Finset.Ico 1 δ) (hij : i + j ≠ δ) :
    ‖jacobiSum (χ ^ i) (χ ^ j)‖ = Real.sqrt (Fintype.card F) := by
  simp only [Finset.mem_Ico] at hi hj
  have hχi : χ ^ i ≠ 1 := pow_ne_one_of_lt_orderOf (by lia) (hχ ▸ hi.2)
  have hχj : χ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf (by lia) (hχ ▸ hj.2)
  have hχij : χ ^ i * χ ^ j ≠ 1 := by
    intro h1
    rw [← pow_add] at h1
    have hdvd : δ ∣ i + j := hχ ▸ orderOf_dvd_of_pow_eq_one h1
    obtain ⟨c, hc⟩ := hdvd
    rcases c with _ | _ | c
    · lia
    · exact hij (by simpa using hc)
    · have hge : 2 * δ ≤ δ * (c + 2) := by ring_nf; lia
      lia
  obtain ⟨_, hp, _⟩ := FiniteField.card F (ringChar F)
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact hp.ne_zero.symm
  have hprod := jacobiSum_mul_jacobiSum_inv hchar hχi hχj hχij
  have hconj : jacobiSum (χ ^ i)⁻¹ (χ ^ j)⁻¹ = star (jacobiSum (χ ^ i) (χ ^ j)) := by
    rw [← MulChar.star_eq_inv (χ ^ i), ← MulChar.star_eq_inv (χ ^ j)]
    exact jacobiSum_ringHomComp (χ ^ i) (χ ^ j) (starRingEnd ℂ)
  rw [hconj] at hprod
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_star, ← sq, Complex.norm_natCast] at hnorm
  rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]

private lemma card_filter_add_eq_and_ne
    {δ : ℕ} (hδ2 : 2 ≤ δ) :
    ((Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ).filter fun p ↦ p.1 + p.2 = δ).card = δ - 1 ∧
      ((Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ).filter fun p ↦ ¬p.1 + p.2 = δ).card =
        (δ - 1) * (δ - 2) := by
  set P := Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ
  have hP1 : (P.filter fun p ↦ p.1 + p.2 = δ).card = δ - 1 := by
    have hIco : (Finset.Ico 1 δ).card = δ - 1 := Nat.card_Ico 1 δ
    rw [← hIco]
    symm
    refine Finset.card_bij (fun i _ ↦ (i, δ - i)) (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1) (fun p hp ↦ ?_)
    · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hi ⊢
      lia
    · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      exact ⟨p.1, Finset.mem_Ico.mpr hp.1.1, Prod.ext rfl (by lia)⟩
  refine ⟨hP1, ?_⟩
  have htot : P.card = (δ - 1) * (δ - 1) := by
    simp [P, Finset.card_product, Nat.card_Ico]
  have hsum := Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 + p.2 = δ) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hP1, htot] at hsum
  have hsplit : (δ - 1) * (δ - 1) = (δ - 1) + (δ - 1) * (δ - 2) := by
    have h1 : δ - 1 = 1 + (δ - 2) := by lia
    conv_lhs => rw [
      show (δ - 1) * (δ - 1) = (δ - 1) * (1 + (δ - 2)) by rw [← h1]]
    ring
  lia

private lemma pos_of_sqrt_gt_sq
    {q δ : ℕ} (hδ2 : 2 ≤ δ) (hq : (δ - 1) ^ 4 < q) :
    0 < (q : ℝ) - ((δ - 1 : ℕ) : ℝ) -
      ((δ - 1 : ℕ) : ℝ) * ((δ - 2 : ℕ) : ℝ) * Real.sqrt q := by
  have hm1_nat : 1 ≤ δ - 1 := by lia
  have hm1 : (1 : ℝ) ≤ ((δ - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr hm1_nat
  have hq_cast : (((δ - 1 : ℕ) : ℝ)) ^ 4 < (q : ℝ) := by
    simpa only [Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr hq
  set m : ℝ := ((δ - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt q
  have hm2 : ((δ - 2 : ℕ) : ℝ) = m - 1 := by
    have hsub : δ - 1 = (δ - 2) + 1 := by lia
    simp [m, hsub]
  rw [hm2]
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg q
  have hsq : s ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  rw [← hsq] at hq_cast ⊢
  have hm_sq_lt_s : m ^ 2 < s := by
    by_contra! hle
    have hpow : s ^ 2 ≤ (m ^ 2) ^ 2 := pow_le_pow_left₀ hs_nonneg hle 2
    linarith [show (m ^ 2) ^ 2 = m ^ 4 by ring]
  have hid : s ^ 2 - m - m * (m - 1) * s = (s - m ^ 2) * (s + m) + m * (m ^ 2 - 1) := by ring
  rw [hid]
  have hterm1 : 0 < (s - m ^ 2) * (s + m) :=
    mul_pos (sub_pos.mpr hm_sq_lt_s) (by linarith)
  have hterm2 : 0 ≤ m * (m ^ 2 - 1) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (by nlinarith))
  linarith

/-- In any finite field `F` of cardinality `q`, if `k` is a positive integer,
`δ = gcd(q - 1, k)`, and `q > (δ - 1) ^ 4`, then every element of `F` is a sum of two `k`-th
powers. -/
theorem exists_add_pow_eq_of_gt_gcd_sub_one_pow_four
    (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 0 < k)
    (hq : ((Fintype.card F - 1).gcd k - 1) ^ 4 < Fintype.card F) (z : F) :
    ∃ x y : F, x ^ k + y ^ k = z := by
  classical
  set q := Fintype.card F
  set δ := (q - 1).gcd k
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_right (q - 1) hk
  suffices hδ_sum : ∃ u v : F, u ^ δ + v ^ δ = z by
    obtain ⟨u, v, huv⟩ := hδ_sum
    obtain ⟨x, hx⟩ := exists_pow_eq_pow_gcd_card_sub_one hk u
    obtain ⟨y, hy⟩ := exists_pow_eq_pow_gcd_card_sub_one hk v
    exact ⟨x, y, by rw [hx, hy, huv]⟩
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, 0, by simp [zero_pow hδ_pos.ne']⟩
  rcases lt_or_ge δ 2 with hδ1 | hδ2
  · have hδ_eq : δ = 1 := by lia
    exact ⟨z, 0, by simp [hδ_eq]⟩
  have hdvd : δ ∣ q - 1 := Nat.gcd_dvd_left (q - 1) k
  obtain ⟨χ, hχ⟩ :=
    MulChar.exists_mulChar_orderOf F hdvd (Complex.isPrimitiveRoot_exp δ hδ_pos.ne')
  set N := ((Finset.univ : Finset (F × F)).filter fun p ↦ p.1 ^ δ + p.2 ^ δ = z).card
  set P := Finset.Ico 1 δ ×ˢ Finset.Ico 1 δ
  let f : ℕ × ℕ → ℂ := fun p ↦ (χ ^ p.1 * χ ^ p.2) z * jacobiSum (χ ^ p.1) (χ ^ p.2)
  have hN_eq : (N : ℂ) = (q : ℂ) + ∑ p ∈ P, f p :=
    card_add_pow_eq_card_add_sum_jacobiSum hδ_pos hχ hz
  have hN_re : (N : ℝ) = (q : ℝ) + (∑ p ∈ P, f p).re := by
    simpa using congrArg Complex.re hN_eq
  have hre_ge : -‖∑ p ∈ P, f p‖ ≤ (∑ p ∈ P, f p).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hnorm_sum_le : ‖∑ p ∈ P, f p‖ ≤ ∑ p ∈ P, ‖f p‖ := norm_sum_le P f
  have hnorm_f : ∀ p ∈ P, ‖f p‖ = ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖ := by
    intro p _
    simp only [f, norm_mul, norm_mulChar_eq_one_of_ne_zero _ hz, one_mul]
  rw [Finset.sum_congr rfl hnorm_f] at hnorm_sum_le
  have hsplit_sum :=
    (Finset.sum_filter_add_sum_filter_not P (fun p ↦ p.1 + p.2 = δ)
      (fun p ↦ ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖)).symm
  obtain ⟨hcard₁, hcard₂⟩ := card_filter_add_eq_and_ne hδ2
  have hsum₁ : ∑ p ∈ P.filter (fun p ↦ p.1 + p.2 = δ), ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖ =
      ((δ - 1 : ℕ) : ℝ) := by
    have h1 : ∀ p ∈ P.filter (fun p ↦ p.1 + p.2 = δ), ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖ = 1 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      exact norm_jacobiSum_pow_eq_one_of_add_eq hχ hp.1.1 hp.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard₁, nsmul_eq_mul, mul_one]
  have hsum₂ : ∑ p ∈ P.filter (fun p ↦ ¬p.1 + p.2 = δ), ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖ =
      ((δ - 1 : ℕ) : ℝ) * ((δ - 2 : ℕ) : ℝ) * Real.sqrt q := by
    have h2 : ∀ p ∈ P.filter (fun p ↦ ¬p.1 + p.2 = δ),
        ‖jacobiSum (χ ^ p.1) (χ ^ p.2)‖ = Real.sqrt q := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      exact norm_jacobiSum_pow_eq_sqrt_of_add_ne hχ hp.1.1 hp.1.2 hp.2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hcard₂, nsmul_eq_mul, Nat.cast_mul]
  rw [hsplit_sum, hsum₁, hsum₂] at hnorm_sum_le
  have hpos := pos_of_sqrt_gt_sq hδ2 hq
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_pos_real
  obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hN_pos
  exact ⟨u, v, (Finset.mem_filter.mp huv).2⟩

/-- In `ZMod 5`, the element `3` is not a sum of two fourth powers, witnessing that the lower
bound `q > (gcd(q - 1, k) - 1) ^ 4` in `exists_add_pow_eq_of_gt_gcd_sub_one_pow_four` cannot be
dropped (here `δ = gcd(5 - 1, 4) = 4` and `(δ - 1) ^ 4 = 81 ≥ 5`). -/
theorem not_exists_add_pow_four_eq_three_zmod_five :
    ¬∃ x y : ZMod 5, x ^ 4 + y ^ 4 = (3 : ZMod 5) := by
  decide

/-- Over `ZMod 5` with `k = 4`, the divisor `δ = gcd(5 - 1, 4) = 4` satisfies
`(δ - 1) ^ 4 = 81 ≥ 5`, and `(3 : ZMod 5)` is not of the form `x ^ 4 + y ^ 4`. -/
theorem exists_not_sum_two_fourth_powers_zmod_five :
    Fintype.card (ZMod 5) ≤ ((Fintype.card (ZMod 5) - 1).gcd 4 - 1) ^ 4 ∧
      ∃ z : ZMod 5, z = 3 ∧ ¬∃ x y : ZMod 5, x ^ 4 + y ^ 4 = z :=
  ⟨by decide, 3, rfl, not_exists_add_pow_four_eq_three_zmod_five⟩

end Papers.arxiv_2501_00577
