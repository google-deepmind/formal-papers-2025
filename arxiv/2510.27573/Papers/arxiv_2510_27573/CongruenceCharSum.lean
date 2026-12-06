module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Kowalska, "Sárközy's theorem
   in $\mathbf{F}_2[x]$", arXiv:2510.27573, https://arxiv.org/abs/2510.27573. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27573.AppendixArith
public import Papers.arxiv_2510_27573.FourierDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congruence Character Sum Bound (`\label{main_lemma_for_34}`)

This module formalizes Lemma `\label{main_lemma_for_34}` (Section 9) of Aleksandra Kowalska,
*"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`), proving the bound
$|S| \le \tau(r)$ via Chinese Remainder Theorem splitting over squarefree factors.
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

section CongruenceCharSum

private theorem mul_divByMonic_self_cs {d f : (ZMod 2)[X]} (hd : d ≠ 0) (hdf : d ∣ f) :
    d * (f /ₘ d) = f := by
  have h := Polynomial.modByMonic_add_div f d
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hd)).mpr hdf, zero_add] at h

private theorem isCoprime_div_gcd_cs {a b : (ZMod 2)[X]} (hg : EuclideanDomain.gcd a b ≠ 0) :
    IsCoprime (a /ₘ EuclideanDomain.gcd a b) (b /ₘ EuclideanDomain.gcd a b) := by
  have ha := mul_divByMonic_self_cs hg (EuclideanDomain.gcd_dvd_left a b)
  have hb := mul_divByMonic_self_cs hg (EuclideanDomain.gcd_dvd_right a b)
  refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ hg ?_⟩
  have hbez := (EuclideanDomain.gcd_eq_gcd_ab a b).symm
  linear_combination ha * EuclideanDomain.gcdA a b + hb * EuclideanDomain.gcdB a b + hbez

private theorem modByMonic_mem_filter_isCoprime_cs {u s : (ZMod 2)[X]}
    (hs : s ≠ 0) (hcop : IsCoprime u s) [DecidablePred (IsCoprime s)] :
    u %ₘ s ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) :=
  Finset.mem_filter.mpr ⟨by
    rw [mem_polyDegreeLt, ← Polynomial.degree_eq_natDegree hs]
    exact Polynomial.degree_modByMonic_lt u (monic_of_ne_zero hs), by
    obtain ⟨a, b, hab⟩ := hcop.symm
    exact ⟨a + b * (u /ₘ s), b, by
      have hdiv := Polynomial.modByMonic_add_div u s; linear_combination hab + b * hdiv⟩⟩

private theorem polyDivisorCount_le_of_dvd_cs {a b : (ZMod 2)[X]} (hb : b ≠ 0) (hab : a ∣ b) :
    (Polynomial.polyDivisorCount a : ℝ) ≤ (Polynomial.polyDivisorCount b : ℝ) := by
  rw [Polynomial.polyDivisorCount_def, Polynomial.polyDivisorCount_def]
  exact Nat.cast_le.mpr (Finset.card_le_card fun d hd ↦
    let ⟨_, hdm, hda⟩ := Polynomial.mem_monicDivisors_iff.mp hd
    Polynomial.mem_monicDivisors_iff.mpr ⟨hb, hdm, dvd_trans hda hab⟩)

private theorem isCoprime_of_squarefree_mul {a b c : (ZMod 2)[X]}
    (hsq : Squarefree c) (hab : a * b = c) : IsCoprime a b := by
  rw [← isRelPrime_iff_isCoprime]; intro p hpa hpb; exact hsq p (hab ▸ mul_dvd_mul hpa hpb)

private theorem eq_of_mem_polyDegreeLt_dvd_sub {t a b : (ZMod 2)[X]} (ht : t ≠ 0)
    (ha : a ∈ polyDegreeLt t.natDegree) (hb : b ∈ polyDegreeLt t.natDegree)
    (hdvd : t ∣ a - b) : a = b := by
  by_contra hne
  have hlt : (a - b).degree < t.degree := by
    rw [Polynomial.degree_eq_natDegree ht]; exact mem_polyDegreeLt.mp (sub_mem_polyDegreeLt ha hb)
  exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)) hlt

private theorem dvd_iff_of_dvd_sub {a b m : (ZMod 2)[X]} (h : m ∣ a - b) :
    m ∣ a ↔ m ∣ b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q - k, by linear_combination hq - hk⟩,
    fun ⟨q, hq⟩ ↦ ⟨q + k, by linear_combination hq + hk⟩⟩

private theorem isCoprime_iff_of_dvd_sub {x y m : (ZMod 2)[X]} (hdvd : m ∣ x - y) :
    IsCoprime x m ↔ IsCoprime y m := by
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b + a * k, by linear_combination hab - a * hk⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨a, b - a * k, by linear_combination hab + a * hk⟩⟩

private theorem sum_a₂_congr_eq_ite_gcd {r q₁ q₂ b a₁ : (ZMod 2)[X]}
    (hr : r ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hsqr : Squarefree r) (hcop_b : IsCoprime r b) (hcop_a₁ : IsCoprime q₁ a₁)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    let d := EuclideanDomain.gcd r q₁
    let r' := r /ₘ d
    let q₁' := q₁ /ₘ d
    ∑ a₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
      (if q₁ * q₂ * r ∣ (a₁ * q₂ + a₂ * q₁) * r - b * (q₁ * q₂) then
        addCharInf (fracToLaurentInf a₁ q₁) else 0) =
    if q₂ * EuclideanDomain.gcd (a₁ * r' - b * q₁') d = d * r' * q₁' then
      addCharInf (fracToLaurentInf a₁ q₁) else 0 := by
  classical
  intro d r' q₁'
  have hd0 : d ≠ 0 := fun h0 ↦ hr (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hr_eq : d * r' = r := mul_divByMonic_self_cs hd0 (EuclideanDomain.gcd_dvd_left r q₁)
  have hq₁_eq : d * q₁' = q₁ := mul_divByMonic_self_cs hd0 (EuclideanDomain.gcd_dvd_right r q₁)
  have hr'0 : r' ≠ 0 := fun h0 ↦ hr (by rw [← hr_eq, h0, mul_zero])
  have hq₁'0 : q₁' ≠ 0 := fun h0 ↦ hq₁ (by rw [← hq₁_eq, h0, mul_zero])
  have hcop_r'q₁' : IsCoprime r' q₁' := isCoprime_div_gcd_cs hd0
  have hcop_num_rq : IsCoprime (b * q₁' - a₁ * r') (r' * q₁') :=
    IsCoprime.mul_right
      (by obtain ⟨x, y, hxy⟩ := (hcop_b.symm.of_isCoprime_of_dvd_right
            (hr_eq ▸ dvd_mul_left r' d)).mul_left hcop_r'q₁'.symm
          exact ⟨x, y + x * a₁, by linear_combination hxy⟩)
      (by obtain ⟨x, y, hxy⟩ := (hcop_a₁.symm.of_isCoprime_of_dvd_right
            (hq₁_eq ▸ dvd_mul_left q₁' d)).mul_left hcop_r'q₁'
          exact ⟨-x, y + x * b, by linear_combination hxy⟩)
  have hdiv_red : ∀ a₂ : (ZMod 2)[X],
      (q₁ * q₂ * r ∣ (a₁ * q₂ + a₂ * q₁) * r - b * (q₁ * q₂)) ↔
      (d * r' * q₁') * q₂ ∣ (b * q₁' - a₁ * r') * q₂ - a₂ * (d * r' * q₁') := fun a₂ ↦ by
    have hdiff : ((a₁ * q₂ + a₂ * q₁) * r - b * (q₁ * q₂)) =
        d * ((b * q₁' - a₁ * r') * q₂ - a₂ * (d * r' * q₁')) := by
      refine CharTwo.add_eq_zero.mp ?_; rw [← hr_eq, ← hq₁_eq]; ring
    rw [show q₁ * q₂ * r = d * ((d * r' * q₁') * q₂) by rw [← hr_eq, ← hq₁_eq]; ring,
      hdiff, mul_dvd_mul_iff_left hd0]
  set g : (ZMod 2)[X] := EuclideanDomain.gcd (a₁ * r' - b * q₁') d
  have hg0 : g ≠ 0 := fun h0 ↦ hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgd : g ∣ d := EuclideanDomain.gcd_dvd_right _ _
  set m : (ZMod 2)[X] := d /ₘ g; have hgm : g * m = d := mul_divByMonic_self_cs hg0 hgd
  have hnum_neg : a₁ * r' - b * q₁' = b * q₁' - a₁ * r' := by
    rw [CharTwo.sub_eq_add, add_comm, ← CharTwo.sub_eq_add]
  have hg_num : g ∣ b * q₁' - a₁ * r' := hnum_neg ▸ EuclideanDomain.gcd_dvd_left _ d
  set num' : (ZMod 2)[X] := (b * q₁' - a₁ * r') /ₘ g
  have hnum'_eq : g * num' = b * q₁' - a₁ * r' := mul_divByMonic_self_cs hg0 hg_num
  have hcop_num'_m : IsCoprime num' m := by
    simpa only [g, m, num', hnum_neg] using isCoprime_div_gcd_cs hg0
  by_cases hcond : q₂ * g = d * r' * q₁'
  · rw [ite_eq_left hcond]
    have hq₂_eq : q₂ = (r' * q₁') * m := mul_left_cancel₀ hg0 (by
      rw [mul_comm g q₂, hcond, ← hgm]; ring)
    have hiff_q₂ : ∀ a₂ : (ZMod 2)[X],
        (q₁ * q₂ * r ∣ (a₁ * q₂ + a₂ * q₁) * r - b * (q₁ * q₂)) ↔ q₂ ∣ num' - a₂ := fun a₂ ↦ by
      rw [hdiv_red a₂, show d * r' * q₁' = g * q₂ by rw [← hcond, mul_comm], ← hnum'_eq,
        show (g * num') * q₂ - a₂ * (g * q₂) = (g * q₂) * (num' - a₂) by ring,
        mul_dvd_mul_iff_left (mul_ne_zero hg0 hq₂)]
    set a₂₀ : (ZMod 2)[X] := num' %ₘ q₂
    have ha₂₀_mem := modByMonic_mem_filter_isCoprime_cs hq₂ (hq₂_eq ▸
      (hcop_num_rq.of_isCoprime_of_dvd_left ⟨g, by linear_combination -hnum'_eq⟩).mul_right
        hcop_num'_m)
    refine (Finset.sum_eq_single a₂₀ (fun a₂ ha₂ ha₂_ne ↦ ite_eq_right fun hP ↦ ?_)
      (fun hnot ↦ absurd ha₂₀_mem hnot)).trans (ite_eq_left ((hiff_q₂ a₂₀).mpr ⟨num' /ₘ q₂, by
        have hmod := Polynomial.modByMonic_add_div num' q₂; linear_combination -hmod⟩))
    obtain ⟨k, hk⟩ := (hiff_q₂ a₂).mp hP; have hmod := Polynomial.modByMonic_add_div num' q₂
    exact ha₂_ne (eq_of_mem_polyDegreeLt_dvd_sub hq₂
      (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂₀_mem).1
      ⟨num' /ₘ q₂ - k, by linear_combination -hk - hmod⟩)
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ite_eq_right fun hP ↦ hcond ?_
    rw [hdiv_red a₂] at hP; obtain ⟨k, hk⟩ := hP
    have hcop_a₂_q₂ : IsCoprime a₂ q₂ := (Finset.mem_filter.mp ha₂).2.symm
    obtain ⟨t', ht'⟩ : r' * q₁' ∣ q₂ := hcop_num_rq.symm.dvd_of_dvd_mul_left
      ⟨a₂ * d + (d * q₂) * k, by linear_combination hk⟩
    rw [ht'] at hk
    have hk_red : (b * q₁' - a₁ * r') * t' - a₂ * d = d * (r' * q₁') * t' * k :=
      mul_left_cancel₀ (mul_ne_zero hr'0 hq₁'0) (by linear_combination hk)
    have hcop_gt' : IsCoprime g t' := by
      rw [← isRelPrime_iff_isCoprime]; intro c hcg hct'
      have hcd : c ∣ d := dvd_trans hcg hgd
      have hc0 : c ≠ 0 := fun h0 ↦ hd0 (zero_dvd_iff.mp (h0 ▸ hcd))
      have ⟨u₁, hu₁⟩ := dvd_trans hcg hg_num; have ⟨u₂, hu₂⟩ := hct'; have ⟨u₃, hu₃⟩ := hcd
      have hc_a₂ : c ∣ a₂ := (isCoprime_of_squarefree_mul
        (hsqr.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left r q₁))
        (mul_divByMonic_self_cs hc0 hcd)).dvd_of_dvd_mul_right
        ⟨u₁ * u₂ - u₃ * (r' * q₁') * u₂ * k, mul_left_cancel₀ hc0 (by
          rw [mul_left_comm c a₂, mul_divByMonic_self_cs hc0 hcd]
          linear_combination -hk_red + t' * hu₁ + (c * u₁) * hu₂ -
            (r' * q₁' * t' * k) * hu₃ - (c * u₃ * (r' * q₁') * k) * hu₂)⟩
      exact hcop_a₂_q₂.isUnit_of_dvd' hc_a₂ (ht' ▸ dvd_mul_of_dvd_right hct' _)
    obtain rfl : t' = m := eq_of_associated (associated_of_dvd_dvd
      (hcop_gt'.symm.dvd_of_dvd_mul_left (hgm ▸ (hcop_a₂_q₂.of_isCoprime_of_dvd_right
        (ht' ▸ dvd_mul_left t' _)).symm.dvd_of_dvd_mul_left
        ⟨(b * q₁' - a₁ * r') - d * (r' * q₁') * k, by linear_combination -hk_red⟩))
      (hcop_num'_m.symm.dvd_of_dvd_mul_left ⟨a₂ + (r' * q₁') * t' * k, mul_left_cancel₀ hg0 (by
        rw [← mul_assoc, hnum'_eq, ← mul_assoc g m, hgm]; linear_combination hk_red)⟩))
    rw [ht', ← hgm]; ring

private theorem gcd_eq_s_iff_coprime {d s t y : (ZMod 2)[X]}
    (_hd : d ≠ 0) (hst : s * t = d) (hcop_st : IsCoprime s t) :
    EuclideanDomain.gcd y d = s ↔ s ∣ y ∧ IsCoprime y t := by
  refine ⟨fun hgcd ↦ ⟨hgcd ▸ EuclideanDomain.gcd_dvd_left y d, ?_⟩, fun ⟨hsy, hyt⟩ ↦ ?_⟩
  · rw [← isRelPrime_iff_isCoprime]
    intro p hpy hpt
    have hps : p ∣ s := hgcd ▸ EuclideanDomain.dvd_gcd hpy (dvd_trans hpt (hst ▸ dvd_mul_left t s))
    exact (isRelPrime_iff_isCoprime.mpr hcop_st) hps hpt
  · have hcop_gt : IsCoprime (EuclideanDomain.gcd y d) t :=
      hyt.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_left y d)
    exact eq_of_associated (associated_of_dvd_dvd
      (hcop_gt.dvd_of_dvd_mul_right (hst ▸ EuclideanDomain.gcd_dvd_right y d))
      (EuclideanDomain.dvd_gcd hsy (hst ▸ dvd_mul_right s t)))

private theorem sum_coprime_crt_split {a b : (ZMod 2)[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (f : (ZMod 2)[X] → ℝ) (hf : ∀ x y, a * b ∣ x - y → f x = f y)
    [DecidablePred (IsCoprime a)] [DecidablePred (IsCoprime b)]
    [DecidablePred (IsCoprime (a * b))] :
    ∑ z ∈ (polyDegreeLt (a * b).natDegree).filter (IsCoprime (a * b)), f z =
      ∑ u₁ ∈ (polyDegreeLt a.natDegree).filter (IsCoprime a),
        ∑ u₂ ∈ (polyDegreeLt b.natDegree).filter (IsCoprime b), f (u₁ * b + u₂ * a) := by
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  obtain ⟨x, y, hxy⟩ := hab.symm
  rw [← Finset.sum_product']
  refine (Finset.sum_bij'
    (fun (p : (ZMod 2)[X] × (ZMod 2)[X]) _ ↦ (p.1 * b + p.2 * a) %ₘ (a * b))
    (fun z _ ↦ ((z * x) %ₘ a, (z * y) %ₘ b))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨u₁, u₂⟩ hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    have hcop_a : IsCoprime (u₁ * b + u₂ * a) a := by
      obtain ⟨c, d, hcd⟩ := (Finset.mem_filter.mp hu₁).2.symm.mul_left hab.symm
      exact ⟨c, d - c * u₂, by linear_combination hcd⟩
    have hcop_b : IsCoprime (u₁ * b + u₂ * a) b := by
      obtain ⟨c, d, hcd⟩ := (Finset.mem_filter.mp hu₂).2.symm.mul_left hab
      exact ⟨c, d - c * u₁, by linear_combination hcd⟩
    exact modByMonic_mem_filter_isCoprime_cs hab0 (hcop_a.mul_right hcop_b)
  · intro z hz
    have hcop_z : IsCoprime z (a * b) := (Finset.mem_filter.mp hz).2.symm
    exact Finset.mem_product.mpr
      ⟨modByMonic_mem_filter_isCoprime_cs ha
          ((hcop_z.of_isCoprime_of_dvd_right (dvd_mul_right a b)).mul_left
            ⟨b, y, by linear_combination hxy⟩),
       modByMonic_mem_filter_isCoprime_cs hb
          ((hcop_z.of_isCoprime_of_dvd_right (dvd_mul_left b a)).mul_left
            ⟨a, x, by linear_combination hxy⟩)⟩
  · rintro ⟨u₁, u₂⟩ hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hu
    set S := (u₁ * b + u₂ * a) %ₘ (a * b)
    have hS_mod := Polynomial.modByMonic_add_div (u₁ * b + u₂ * a) (a * b)
    have h1 : a ∣ (S * x) %ₘ a - u₁ := by
      have hm1 := Polynomial.modByMonic_add_div (S * x) a
      refine ⟨-((S * x) /ₘ a) - b * x * ((u₁ * b + u₂ * a) /ₘ (a * b)) + u₂ * x - u₁ * y, ?_⟩
      linear_combination hm1 + x * hS_mod + u₁ * hxy
    have h2 : b ∣ (S * y) %ₘ b - u₂ := by
      have hm2 := Polynomial.modByMonic_add_div (S * y) b
      refine ⟨-((S * y) /ₘ b) - a * y * ((u₁ * b + u₂ * a) /ₘ (a * b)) + u₁ * y - u₂ * x, ?_⟩
      linear_combination hm2 + y * hS_mod + u₂ * hxy
    exact Prod.ext
      (eq_of_mem_polyDegreeLt_dvd_sub ha
        (mem_polyDegreeLt.mpr (by rw [← Polynomial.degree_eq_natDegree ha]
                                  exact Polynomial.degree_modByMonic_lt _ (monic_of_ne_zero ha)))
        (Finset.mem_filter.mp hu₁).1 h1)
      (eq_of_mem_polyDegreeLt_dvd_sub hb
        (mem_polyDegreeLt.mpr (by rw [← Polynomial.degree_eq_natDegree hb]
                                  exact Polynomial.degree_modByMonic_lt _ (monic_of_ne_zero hb)))
        (Finset.mem_filter.mp hu₂).1 h2)
  · intro z hz
    set hx := (z * x) %ₘ a; set hy := (z * y) %ₘ b
    have hx_mod := Polynomial.modByMonic_add_div (z * x) a
    have hy_mod := Polynomial.modByMonic_add_div (z * y) b
    have hS_mod := Polynomial.modByMonic_add_div (hx * b + hy * a) (a * b)
    have hdvd : a * b ∣ (hx * b + hy * a) %ₘ (a * b) - z :=
      ⟨-((hx * b + hy * a) /ₘ (a * b) + (z * x) /ₘ a + (z * y) /ₘ b),
        by linear_combination hS_mod + b * hx_mod + a * hy_mod + z * hxy⟩
    exact eq_of_mem_polyDegreeLt_dvd_sub hab0
      (mem_polyDegreeLt.mpr (by rw [← Polynomial.degree_eq_natDegree hab0]
                                exact Polynomial.degree_modByMonic_lt _ (monic_of_ne_zero hab0)))
      (Finset.mem_filter.mp hz).1 hdvd
  · rintro ⟨u₁, u₂⟩ _
    exact hf _ _ ⟨(u₁ * b + u₂ * a) /ₘ (a * b), by
      have hm := Polynomial.modByMonic_add_div (u₁ * b + u₂ * a) (a * b)
      linear_combination -hm⟩

private theorem abs_sum_isCoprime_mul_sub_le_irreducible {p w b₀ : (ZMod 2)[X]}
    (hp : Irreducible p) (hpb : IsCoprime b₀ p)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    |∑ u ∈ (polyDegreeLt p.natDegree).filter (IsCoprime p),
      if IsCoprime (u * w - b₀) p then addCharInf (fracToLaurentInf u p) else 0| ≤ 2 := by
  classical
  have hcop_iff : ∀ z : (ZMod 2)[X], IsCoprime z p ↔ ¬ p ∣ z := fun z ↦
    ⟨fun hcop hpz ↦ hp.not_isUnit (hcop.isUnit_of_dvd' hpz dvd_rfl), fun hnp ↦ by
      rw [← isRelPrime_iff_isCoprime]; intro c hcz hcp
      obtain ⟨q, hq⟩ := hcp
      rcases hp.isUnit_or_isUnit hq with hu | hqu
      · exact hu
      · exfalso; apply hnp; obtain ⟨u, hu⟩ := hqu
        exact dvd_trans ⟨(u⁻¹ : (ZMod 2)[X]ˣ).1,
          by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hcz⟩
  let U := (polyDegreeLt p.natDegree).filter (IsCoprime p)
  have hsplit : ∑ u ∈ U, (if IsCoprime (u * w - b₀) p then
        addCharInf (fracToLaurentInf u p) else 0) =
      (∑ u ∈ U, addCharInf (fracToLaurentInf u p)) -
        ∑ u ∈ U.filter (fun u ↦ p ∣ u * w - b₀), addCharInf (fracToLaurentInf u p) := by
    rw [Finset.sum_filter (s := U), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [hcop_iff]
    by_cases hd : p ∣ u * w - b₀ <;> simp [hd]
  have h1 : |∑ u ∈ U, addCharInf (fracToLaurentInf u p)| ≤ 1 := by
    have hram : ∑ u ∈ U, addCharInf (fracToLaurentInf u p) = ramanujanSumReal p 1 := by
      rw [ramanujanSumReal_def]
      refine Finset.sum_congr (by ext x; simp [U]) fun u _ ↦ by rw [mul_one]
    rw [hram, ramanujanSumReal_eq_moebius_of_isCoprime hp.ne_zero isCoprime_one_left]
    exact_mod_cast abs_moebius_le_one p
  have hcard : (U.filter (fun u ↦ p ∣ u * w - b₀)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨hu₁U, hd₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨hu₂U, hd₂⟩ := Finset.mem_filter.mp hu₂
    have hsub : p ∣ (u₁ - u₂) * w := by
      rw [show (u₁ - u₂) * w = (u₁ * w - b₀) - (u₂ * w - b₀) by ring]
      exact dvd_sub hd₁ hd₂
    rcases hp.prime.dvd_or_dvd hsub with hpu | hpw
    · exact eq_of_mem_polyDegreeLt_dvd_sub hp.ne_zero
        (Finset.mem_filter.mp hu₁U).1 (Finset.mem_filter.mp hu₂U).1 hpu
    · exfalso; apply hp.not_isUnit
      have hpb0 : p ∣ b₀ := by
        rw [show b₀ = u₁ * w - (u₁ * w - b₀) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hpw u₁) hd₁
      exact hpb.isUnit_of_dvd' hpb0 dvd_rfl
  have h2 : |∑ u ∈ U.filter (fun u ↦ p ∣ u * w - b₀), addCharInf (fracToLaurentInf u p)| ≤ 1 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦
      (abs_addCharInf _).le).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard))
  rw [hsplit]
  calc |∑ u ∈ U, addCharInf (fracToLaurentInf u p) -
        ∑ u ∈ U.filter (fun u ↦ p ∣ u * w - b₀), addCharInf (fracToLaurentInf u p)|
      ≤ |∑ u ∈ U, addCharInf (fracToLaurentInf u p)| +
        |∑ u ∈ U.filter (fun u ↦ p ∣ u * w - b₀), addCharInf (fracToLaurentInf u p)| :=
        abs_sub _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

private theorem abs_sum_isCoprime_mul_sub_le {t : (ZMod 2)[X]}
    (ht : t ≠ 0) (hsq : Squarefree t) :
    ∀ {w b₀ : (ZMod 2)[X]} [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)], IsCoprime b₀ t →
      |∑ u ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
        if IsCoprime (u * w - b₀) t then addCharInf (fracToLaurentInf u t) else 0| ≤
      (Polynomial.polyDivisorCount t : ℝ) := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun g ↦ g ≠ 0 → Squarefree g →
      ∀ {w b₀ : (ZMod 2)[X]} [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)], IsCoprime b₀ g →
        |∑ u ∈ (polyDegreeLt g.natDegree).filter (IsCoprime g),
          if IsCoprime (u * w - b₀) g then addCharInf (fracToLaurentInf u g) else 0| ≤
        (Polynomial.polyDivisorCount g : ℝ))
    t (fun h0 ↦ absurd rfl h0) ?_ ?_ ?_ ht hsq
  · intro u hu _ _ w b₀ _ _
    obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu
    have hcard : ((polyDegreeLt (1 : (ZMod 2)[X]).natDegree).filter
        (IsCoprime (1 : (ZMod 2)[X]))).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_).trans ?_)
    · split_ifs <;> simp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Polynomial.polyDivisorCount_one]
      exact_mod_cast hcard
  · intro p k hpp hpk0 hsq_pk w b₀ _ hpb₀
    rcases k with _ | k
    · rw [pow_zero] at hpb₀ ⊢
      have hcard : ((polyDegreeLt (1 : (ZMod 2)[X]).natDegree).filter
          (IsCoprime (1 : (ZMod 2)[X]))).card ≤ 1 :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun a _ ↦ ?_).trans ?_)
      · split_ifs <;> simp
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Polynomial.polyDivisorCount_one]
        exact_mod_cast hcard
    · rcases k with _ | k
      · rw [pow_one] at hpb₀ ⊢
        refine (abs_sum_isCoprime_mul_sub_le_irreducible hpp.irreducible hpb₀).trans_eq ?_
        rw [← pow_one p, Polynomial.polyDivisorCount_prime_pow hpp.irreducible 1]; norm_num
      · exact absurd (hsq_pk p ⟨p ^ k, by
          rw [← pow_two, ← pow_add, show 2 + k = k + 1 + 1 by omega]⟩) hpp.not_isUnit
  · intro a b hrel ha_ih hb_ih hab0 hsq_ab w b₀ _ hpb₀
    have hab : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hsq_a : Squarefree a := hsq_ab.squarefree_of_dvd (dvd_mul_right a b)
    have hsq_b : Squarefree b := hsq_ab.squarefree_of_dvd (dvd_mul_left b a)
    have hpb₀_a : IsCoprime b₀ a := hpb₀.of_isCoprime_of_dvd_right (dvd_mul_right a b)
    have hpb₀_b : IsCoprime b₀ b := hpb₀.of_isCoprime_of_dvd_right (dvd_mul_left b a)
    let f : (ZMod 2)[X] → ℝ := fun u ↦
      if IsCoprime (u * w - b₀) (a * b) then addCharInf (fracToLaurentInf u (a * b)) else 0
    have hf : ∀ x y, a * b ∣ x - y → f x = f y := fun x y hxy ↦ by
      dsimp only [f]
      have hcongr_cop : IsCoprime (x * w - b₀) (a * b) ↔ IsCoprime (y * w - b₀) (a * b) :=
        isCoprime_iff_of_dvd_sub (by
          rw [show (x * w - b₀) - (y * w - b₀) = (x - y) * w by ring]
          exact dvd_mul_of_dvd_left hxy w)
      simp only [hcongr_cop, addCharInf_fracToLaurentInf_congr hxy]
    have hsplit := sum_coprime_crt_split ha0 hb0 hab f hf
    have hprod : ∀ u₁ u₂ : (ZMod 2)[X],
        f (u₁ * b + u₂ * a) =
          (if IsCoprime (u₁ * (b * w) - b₀) a then addCharInf (fracToLaurentInf u₁ a) else 0) *
          (if IsCoprime (u₂ * (a * w) - b₀) b then addCharInf (fracToLaurentInf u₂ b) else 0) :=
      fun u₁ u₂ ↦ by
        dsimp only [f]
        have hcop_iff : IsCoprime ((u₁ * b + u₂ * a) * w - b₀) (a * b) ↔
            IsCoprime (u₁ * (b * w) - b₀) a ∧ IsCoprime (u₂ * (a * w) - b₀) b := by
          rw [IsCoprime.mul_right_iff]
          refine and_congr
            (isCoprime_iff_of_dvd_sub ⟨u₂ * w, by ring⟩)
            (isCoprime_iff_of_dvd_sub ⟨u₁ * w, by ring⟩)
        have hchar : addCharInf (fracToLaurentInf (u₁ * b + u₂ * a) (a * b)) =
            addCharInf (fracToLaurentInf u₁ a) * addCharInf (fracToLaurentInf u₂ b) := by
          rw [fracToLaurentInf_add_left,
            show u₁ * b = b * u₁ by ring, mul_comm a b, fracToLaurentInf_mul_cancel hb0,
            mul_comm b a, show u₂ * a = a * u₂ by ring, fracToLaurentInf_mul_cancel ha0,
            addCharInf_add]
        simp only [hcop_iff, hchar]; by_cases h1 : IsCoprime (u₁ * (b * w) - b₀) a <;>
          by_cases h2 : IsCoprime (u₂ * (a * w) - b₀) b <;> simp [h1, h2]
    rw [show ∑ u ∈ (polyDegreeLt (a * b).natDegree).filter (IsCoprime (a * b)),
        (if IsCoprime (u * w - b₀) (a * b) then addCharInf (fracToLaurentInf u (a * b)) else 0) =
        ∑ u ∈ (polyDegreeLt (a * b).natDegree).filter (IsCoprime (a * b)), f u from
      Finset.sum_congr rfl fun _ _ ↦ rfl, hsplit]
    simp_rw [hprod]
    rw [← Finset.sum_mul_sum, abs_mul, Polynomial.polyDivisorCount_mul_of_isCoprime hab,
      Nat.cast_mul]
    exact mul_le_mul (ha_ih ha0 hsq_a hpb₀_a) (hb_ih hb0 hsq_b hpb₀_b) (abs_nonneg _)
      (Nat.cast_nonneg _)

/-- Lemma `\label{main_lemma_for_34}` (Section 9, congruence character sum bound): for squarefree
nonzero $r, q_1 \in \mathbf{F}_2[x]$, $q_2 \neq 0$, and $b \in (\mathbf{F}_2[x]/(r))^\times$,
$$\bigg| \sum_{\substack{a_i \in (\mathbf{F}_2[x]/(q_i))^\times, \\
  \frac{a_1}{q_1} + \frac{a_2}{q_2} \equiv \frac{b}{r} \pmod{\mathbf{F}_2[x]}}}
  e\Big(\frac{a_1}{q_1}\Big) \bigg| \le \tau(r).$$ -/
theorem abs_sum_addCharInf_congr_le {r q₁ q₂ b : (ZMod 2)[X]}
    (hr : r ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hsqr : Squarefree r) (hsq₁ : Squarefree q₁)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)]
    (hb : b ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r)) :
    |∑ a₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
      ∑ a₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
        if q₁ * q₂ * r ∣ (a₁ * q₂ + a₂ * q₁) * r - b * (q₁ * q₂) then
          addCharInf (fracToLaurentInf a₁ q₁) else 0| ≤
      (Polynomial.polyDivisorCount r : ℝ) := by
  classical
  let U₁ := (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁)
  set d : (ZMod 2)[X] := EuclideanDomain.gcd r q₁
  set r' : (ZMod 2)[X] := r /ₘ d; set q₁' : (ZMod 2)[X] := q₁ /ₘ d
  rw [Finset.sum_congr rfl fun a₁ ha₁ ↦ sum_a₂_congr_eq_ite_gcd hr hq₁ hq₂ hsqr
    (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha₁).2]
  by_cases hex : ∃ a₀ ∈ U₁, q₂ * EuclideanDomain.gcd (a₀ * r' - b * q₁') d = d * r' * q₁'
  · obtain ⟨a₀, _, hcond₀⟩ := hex
    have hd0 : d ≠ 0 := fun h0 ↦ hr (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hr_eq : d * r' = r := mul_divByMonic_self_cs hd0 (EuclideanDomain.gcd_dvd_left r q₁)
    have hq₁_eq : d * q₁' = q₁ := mul_divByMonic_self_cs hd0 (EuclideanDomain.gcd_dvd_right r q₁)
    have hq₁'0 : q₁' ≠ 0 := fun h0 ↦ hq₁ (by rw [← hq₁_eq, h0, mul_zero])
    have hsqd : Squarefree d := hsqr.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left r q₁)
    have hcop_dq₁' : IsCoprime d q₁' := isCoprime_of_squarefree_mul hsq₁ hq₁_eq
    set s : (ZMod 2)[X] := EuclideanDomain.gcd (a₀ * r' - b * q₁') d
    have hs0 : s ≠ 0 := fun h0 ↦ hd0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    set t : (ZMod 2)[X] := d /ₘ s
    have hst : s * t = d := mul_divByMonic_self_cs hs0 (EuclideanDomain.gcd_dvd_right _ _)
    have ht0 : t ≠ 0 := fun h0 ↦ hd0 (by rw [← hst, h0, mul_zero])
    have hsqt : Squarefree t := hsqd.squarefree_of_dvd (hst ▸ dvd_mul_left t s)
    have hcop_st : IsCoprime s t := isCoprime_of_squarefree_mul hsqd hst
    have hcop_sq₁' : IsCoprime s q₁' := hcop_dq₁'.of_isCoprime_of_dvd_left (hst ▸ dvd_mul_right s t)
    have hcop_tq₁' : IsCoprime t q₁' := hcop_dq₁'.of_isCoprime_of_dvd_left (hst ▸ dvd_mul_left t s)
    have hcop_str' : IsCoprime s (t * r') :=
      isCoprime_of_squarefree_mul hsqr (by rw [← mul_assoc, hst, hr_eq])
    have hcop_bt : IsCoprime b t :=
      (Finset.mem_filter.mp hb).2.symm.of_isCoprime_of_dvd_right
        (dvd_trans (show t ∣ d from hst ▸ dvd_mul_left t s) (EuclideanDomain.gcd_dvd_left r q₁))
    let f : (ZMod 2)[X] → ℝ := fun a₁ ↦
      if s ∣ a₁ * r' - b * q₁' ∧ IsCoprime (a₁ * r' - b * q₁') t then
        addCharInf (fracToLaurentInf a₁ q₁) else 0
    have hrew1 : ∑ a₁ ∈ U₁, (if q₂ * EuclideanDomain.gcd (a₁ * r' - b * q₁') d = d * r' * q₁'
        then addCharInf (fracToLaurentInf a₁ q₁) else 0) = ∑ a₁ ∈ U₁, f a₁ := by
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      have hcond_eq : q₂ * EuclideanDomain.gcd (a₁ * r' - b * q₁') d = d * r' * q₁' ↔
          s ∣ a₁ * r' - b * q₁' ∧ IsCoprime (a₁ * r' - b * q₁') t :=
        ⟨fun h ↦ (gcd_eq_s_iff_coprime hd0 hst hcop_st).mp
          (mul_left_cancel₀ hq₂ (h.trans hcond₀.symm)),
         fun h ↦ by rw [(gcd_eq_s_iff_coprime hd0 hst hcop_st).mpr h, hcond₀]⟩
      simp only [f, hcond_eq]
    have hf_congr : ∀ x y, d * q₁' ∣ x - y → f x = f y := fun x y hxy ↦ by
      dsimp only [f]; rw [hq₁_eq] at hxy
      have hd_dvd : d ∣ x - y := dvd_trans (hq₁_eq ▸ dvd_mul_right d q₁') hxy
      have hs_dvd : s ∣ (x * r' - b * q₁') - (y * r' - b * q₁') := by
        rw [show (x * r' - b * q₁') - (y * r' - b * q₁') = (x - y) * r' by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (hst ▸ dvd_mul_right s t) hd_dvd) r'
      have ht_dvd : t ∣ (x * r' - b * q₁') - (y * r' - b * q₁') := by
        rw [show (x * r' - b * q₁') - (y * r' - b * q₁') = (x - y) * r' by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (hst ▸ dvd_mul_left t s) hd_dvd) r'
      simp only [addCharInf_fracToLaurentInf_congr hxy, dvd_iff_of_dvd_sub hs_dvd,
        isCoprime_iff_of_dvd_sub ht_dvd]
    have hsplit1 : ∑ a₁ ∈ U₁, f a₁ =
        (∑ u_d ∈ (polyDegreeLt d.natDegree).filter (IsCoprime d),
          if s ∣ u_d * r' - b ∧ IsCoprime (u_d * r' - b) t then
            addCharInf (fracToLaurentInf u_d d) else 0) *
        ramanujanSumReal q₁' 1 := by
      have hq₁_cast : ∑ a₁ ∈ U₁, f a₁ =
          ∑ a₁ ∈ (polyDegreeLt (d * q₁').natDegree).filter (IsCoprime (d * q₁')), f a₁ := by
        refine Finset.sum_congr (by simp [U₁, hq₁_eq]) fun _ _ ↦ rfl
      rw [hq₁_cast, sum_coprime_crt_split hd0 hq₁'0 hcop_dq₁' f hf_congr]
      have hterm1 : ∀ u_d v : (ZMod 2)[X],
          f (u_d * q₁' + v * d) =
            (if s ∣ u_d * r' - b ∧ IsCoprime (u_d * r' - b) t then
              addCharInf (fracToLaurentInf u_d d) else 0) *
            addCharInf (fracToLaurentInf (v * 1) q₁') := fun u_d v ↦ by
        dsimp only [f]
        have hrem : (u_d * q₁' + v * d) * r' - b * q₁' = (u_d * r' - b) * q₁' + v * r' * d := by
          ring
        have hs_iff : s ∣ (u_d * q₁' + v * d) * r' - b * q₁' ↔ s ∣ u_d * r' - b := by
          rw [hrem, dvd_add_left (dvd_mul_of_dvd_right (hst ▸ dvd_mul_right s t) _)]
          exact ⟨fun h ↦ hcop_sq₁'.dvd_of_dvd_mul_right h, fun h ↦ dvd_mul_of_dvd_left h q₁'⟩
        have ht_iff : IsCoprime ((u_d * q₁' + v * d) * r' - b * q₁') t ↔
            IsCoprime (u_d * r' - b) t := by
          rw [hrem]
          refine (isCoprime_iff_of_dvd_sub ⟨v * r' * s, by
            rw [show (u_d * r' - b) * q₁' + v * r' * d - (u_d * r' - b) * q₁' =
              v * r' * d by ring, ← hst]; ring⟩).trans ?_
          rw [IsCoprime.mul_left_iff]
          exact and_iff_left hcop_tq₁'.symm
        have hchar : addCharInf (fracToLaurentInf (u_d * q₁' + v * d) q₁) =
            addCharInf (fracToLaurentInf u_d d) * addCharInf (fracToLaurentInf (v * 1) q₁') := by
          rw [← hq₁_eq, fracToLaurentInf_add_left, mul_one,
            show u_d * q₁' = q₁' * u_d by ring, mul_comm d q₁', fracToLaurentInf_mul_cancel hq₁'0,
            mul_comm q₁' d, show v * d = d * v by ring, fracToLaurentInf_mul_cancel hd0,
            addCharInf_add]
        simp only [hs_iff, ht_iff, hchar]; split_ifs <;> ring
      simp_rw [hterm1]
      rw [← Finset.sum_mul_sum, ramanujanSumReal_def]
    let g : (ZMod 2)[X] → ℝ := fun u_d ↦
      if s ∣ u_d * r' - b ∧ IsCoprime (u_d * r' - b) t then
        addCharInf (fracToLaurentInf u_d d) else 0
    have hg_congr : ∀ x y, s * t ∣ x - y → g x = g y := fun x y hxy ↦ by
      dsimp only [g]
      have hxy' : d ∣ x - y := hst ▸ hxy
      have hs_dvd : s ∣ (x * r' - b) - (y * r' - b) := by
        rw [show (x * r' - b) - (y * r' - b) = (x - y) * r' by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (hst ▸ dvd_mul_right s t) hxy') r'
      have ht_dvd : t ∣ (x * r' - b) - (y * r' - b) := by
        rw [show (x * r' - b) - (y * r' - b) = (x - y) * r' by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (hst ▸ dvd_mul_left t s) hxy') r'
      simp only [addCharInf_fracToLaurentInf_congr hxy', dvd_iff_of_dvd_sub hs_dvd,
        isCoprime_iff_of_dvd_sub ht_dvd]
    have hsplit2 : ∑ u_d ∈ (polyDegreeLt d.natDegree).filter (IsCoprime d), g u_d =
        (∑ u_s ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          if s ∣ u_s * (t * r') - b then addCharInf (fracToLaurentInf u_s s) else 0) *
        (∑ u_t ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
          if IsCoprime (u_t * (s * r') - b) t then
            addCharInf (fracToLaurentInf u_t t) else 0) := by
      have hd_cast : ∑ u_d ∈ (polyDegreeLt d.natDegree).filter (IsCoprime d), g u_d =
          ∑ u_d ∈ (polyDegreeLt (s * t).natDegree).filter (IsCoprime (s * t)), g u_d := by
        refine Finset.sum_congr (by simp [hst]) fun _ _ ↦ rfl
      rw [hd_cast, sum_coprime_crt_split hs0 ht0 hcop_st g hg_congr]
      have hterm2 : ∀ u_s u_t : (ZMod 2)[X],
          g (u_s * t + u_t * s) =
            (if s ∣ u_s * (t * r') - b then addCharInf (fracToLaurentInf u_s s) else 0) *
            (if IsCoprime (u_t * (s * r') - b) t then
              addCharInf (fracToLaurentInf u_t t) else 0) := fun u_s u_t ↦ by
        dsimp only [g]
        have hs_iff : s ∣ (u_s * t + u_t * s) * r' - b ↔ s ∣ u_s * (t * r') - b := by
          rw [show (u_s * t + u_t * s) * r' - b = (u_s * (t * r') - b) + u_t * r' * s by ring,
            dvd_add_left (dvd_mul_left s _)]
        have ht_iff : IsCoprime ((u_s * t + u_t * s) * r' - b) t ↔
            IsCoprime (u_t * (s * r') - b) t :=
          isCoprime_iff_of_dvd_sub ⟨u_s * r', by ring⟩
        have hchar : addCharInf (fracToLaurentInf (u_s * t + u_t * s) d) =
            addCharInf (fracToLaurentInf u_s s) * addCharInf (fracToLaurentInf u_t t) := by
          rw [← hst, fracToLaurentInf_add_left,
            show u_s * t = t * u_s by ring, mul_comm s t, fracToLaurentInf_mul_cancel ht0,
            mul_comm t s, show u_t * s = s * u_t by ring, fracToLaurentInf_mul_cancel hs0,
            addCharInf_add]
        simp only [hs_iff, ht_iff, hchar]; by_cases h1 : s ∣ u_s * (t * r') - b <;>
          by_cases h2 : IsCoprime (u_t * (s * r') - b) t <;> simp [h1, h2]
      simp_rw [hterm2]; exact (Finset.sum_mul_sum _ _ _ _).symm
    have hs_card : (((polyDegreeLt s.natDegree).filter (IsCoprime s)).filter
        (fun u_s ↦ s ∣ u_s * (t * r') - b)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
      obtain ⟨hu₁s, hd₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hu₂s, hd₂⟩ := Finset.mem_filter.mp hu₂
      have hsub : s ∣ (u₁ - u₂) * (t * r') := by
        rw [show (u₁ - u₂) * (t * r') = (u₁ * (t * r') - b) - (u₂ * (t * r') - b) by ring]
        exact dvd_sub hd₁ hd₂
      exact eq_of_mem_polyDegreeLt_dvd_sub hs0
        (Finset.mem_filter.mp hu₁s).1 (Finset.mem_filter.mp hu₂s).1
        (hcop_str'.dvd_of_dvd_mul_right hsub)
    have hS_s : |∑ u_s ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
        if s ∣ u_s * (t * r') - b then addCharInf (fracToLaurentInf u_s s) else 0| ≤ 1 := by
      rw [← Finset.sum_filter]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦
        (abs_addCharInf _).le).trans (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hs_card))
    have hS_t : |∑ u_t ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
        if IsCoprime (u_t * (s * r') - b) t then addCharInf (fracToLaurentInf u_t t) else 0| ≤
        (Polynomial.polyDivisorCount r : ℝ) :=
      (abs_sum_isCoprime_mul_sub_le ht0 hsqt hcop_bt).trans
        (polyDivisorCount_le_of_dvd_cs hr (dvd_trans (show t ∣ d from hst ▸ dvd_mul_left t s)
          (EuclideanDomain.gcd_dvd_left r q₁)))
    have hS_q₁' : |ramanujanSumReal q₁' 1| ≤ 1 := by
      rw [ramanujanSumReal_eq_moebius_of_isCoprime hq₁'0 isCoprime_one_left]
      exact_mod_cast abs_moebius_le_one q₁'
    rw [hrew1, hsplit1]; dsimp only [g] at hsplit2; rw [hsplit2, abs_mul, abs_mul]
    calc _ ≤ 1 * (Polynomial.polyDivisorCount r : ℝ) * 1 :=
          mul_le_mul (mul_le_mul hS_s hS_t (abs_nonneg _) zero_le_one) hS_q₁'
            (abs_nonneg _) (by positivity)
      _ = (Polynomial.polyDivisorCount r : ℝ) := by ring
  · push Not at hex
    rw [Finset.sum_eq_zero fun a₁ ha₁ ↦ ite_eq_right (hex a₁ ha₁), abs_zero]; positivity

end CongruenceCharSum

end Papers.arxiv_2510_27573
