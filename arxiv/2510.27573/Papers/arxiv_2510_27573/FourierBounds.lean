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
public import Papers.arxiv_2510_27573.LocalWeights

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Torus Convolution and Fourier Class Bounds in $\mathbf{F}_2[x]$

This module formalizes Section 4.4 (`\label{beta_trunc_def}`, `\label{beta_def}`) and Section 5
(`\label{section_fourier_bounds}`, `\label{original_4_2}`) of Aleksandra Kowalska, *"Sárközy's
theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`):

1. **Torus convolution and Fourier expansions of $\beta^{\mathrm{trunc}}, \beta$**:
   - `torusConvOver`: reduced-fraction convolution on $(\mathbf{F}_2[x]/(s))^\times$;
   - `betaTrunc` (`\label{beta_trunc_def}`) and `betaCoeff` (`\label{beta_def}`) with
     multiplication identities `lambdaTrunc_mul_hTrunc_eq_sum_betaTrunc` and
     `lambdaTilde_mul_hTilde_eq_sum_betaCoeff`.
2. **Fourier class $\mathcal{C}_B(X)$ and Product Bound (`\label{original_4_2}`)**:
   - `InFourierClass`, `fourierConv`, `fourierConvExp`, `fourierConvConst`;
   - `fourierConv_inFourierClass` (`\label{original_4_2}`): if $F \in \mathcal{C}_{B_1}(X)$ and
     $G \in \mathcal{C}_{B_2}(Y)$, then $F \cdot G \in C_0(B_1, B_2) (X + 1)^{k_0(B_1, B_2)}
     \mathcal{C}_{B_1 + 2 B_2 + 3}(X + Y)$;
   - `betaTrunc_inFourierClass`: $\Lambda_R(f+1) H_Q(f) \in O(R^{k_0(2,2)}) \mathcal{C}_9(R+Q)$.
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

/-! ### 1. Torus convolution and Fourier coefficients $\beta^{\mathrm{trunc}}, \beta$ -/

section TorusConvAndBeta

private theorem mul_divByMonic_self {d f : (ZMod 2)[X]} (hd : d ≠ 0) (hdf : d ∣ f) :
    d * (f /ₘ d) = f := by
  have h := Polynomial.modByMonic_add_div f d
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hd)).mpr hdf, zero_add] at h

private theorem isCoprime_div_gcd {a b : (ZMod 2)[X]} (hg : EuclideanDomain.gcd a b ≠ 0) :
    IsCoprime (a /ₘ EuclideanDomain.gcd a b) (b /ₘ EuclideanDomain.gcd a b) := by
  set g := EuclideanDomain.gcd a b
  have ha : g * (a /ₘ g) = a := mul_divByMonic_self hg (EuclideanDomain.gcd_dvd_left a b)
  have hb : g * (b /ₘ g) = b := mul_divByMonic_self hg (EuclideanDomain.gcd_dvd_right a b)
  refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ hg ?_⟩
  calc g * (EuclideanDomain.gcdA a b * (a /ₘ g) + EuclideanDomain.gcdB a b * (b /ₘ g))
      = (g * (a /ₘ g)) * EuclideanDomain.gcdA a b +
          (g * (b /ₘ g)) * EuclideanDomain.gcdB a b := by ring
    _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [ha, hb]
    _ = g := (EuclideanDomain.gcd_eq_gcd_ab a b).symm
    _ = g * 1 := (mul_one g).symm

private noncomputable def ratFrac (u s : (ZMod 2)[X]) : RatFunc (ZMod 2) :=
  algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u /
    algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s

private theorem ratFrac_add_ratFrac {u₁ s₁ u₂ s₂ : (ZMod 2)[X]} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    ratFrac u₁ s₁ + ratFrac u₂ s₂ = ratFrac (u₁ * s₂ + u₂ * s₁) (s₁ * s₂) := by
  have hd₁ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs₁
  have hd₂ : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs₂
  rw [ratFrac, ratFrac, ratFrac, div_add_div _ _ hd₁ hd₂, map_add, map_mul, map_mul, map_mul]
  ring

private theorem ratFrac_eq_ratFrac_add_algebraMap_iff {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    (∃ p : (ZMod 2)[X], ratFrac u₁ s₁ = ratFrac u₂ s₂ +
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p) ↔
    s₁ * s₂ ∣ u₁ * s₂ - u₂ * s₁ := by
  have h1 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs₁
  have h2 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs₂
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)) ?_⟩
    dsimp only [ratFrac] at hp
    field_simp [h1, h2] at hp
    rw [map_sub, map_mul, map_mul, map_mul, map_mul]
    linear_combination hp
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    have hmap := congrArg (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2))) hp
    rw [map_sub, map_mul, map_mul, map_mul, map_mul] at hmap
    dsimp only [ratFrac]
    field_simp [h1, h2]
    linear_combination hmap

private theorem torus_rep_eq_of_ratFrac_eq_add_algebraMap {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    [DecidablePred (IsCoprime s₁)] [DecidablePred (IsCoprime s₂)]
    (hu₁ : u₁ ∈ (polyDegreeLt s₁.natDegree).filter (IsCoprime s₁))
    (hu₂ : u₂ ∈ (polyDegreeLt s₂.natDegree).filter (IsCoprime s₂))
    {p : (ZMod 2)[X]}
    (hp : ratFrac u₁ s₁ = ratFrac u₂ s₂ + algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p) :
    u₁ = u₂ ∧ s₁ = s₂ := by
  obtain ⟨hu₁_lt, hu₁_cop⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨hu₂_lt, hu₂_cop⟩ := Finset.mem_filter.mp hu₂
  have hs_eq : s₁ = s₂ := by
    have hd1 : ratDenom (ratFrac u₁ s₁) = s₁ := ratDenom_div_of_isCoprime hs₁ hu₁_cop.symm
    have hd2 : ratDenom (ratFrac u₂ s₂) = s₂ := ratDenom_div_of_isCoprime hs₂ hu₂_cop.symm
    have hd12 : s₁ ∣ s₂ := by
      have h := ratDenom_add_dvd (ratFrac u₂ s₂) (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p)
      rwa [← hp, hd1, hd2, ratDenom_algebraMap, mul_one] at h
    have hd21 : s₂ ∣ s₁ := by
      have hp' : ratFrac u₂ s₂ = ratFrac u₁ s₁ +
          algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (-p) := by rw [map_neg, hp]; ring
      have h := ratDenom_add_dvd (ratFrac u₁ s₁) (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (-p))
      rwa [← hp', hd1, hd2, ratDenom_algebraMap, mul_one] at h
    exact eq_of_associated (associated_of_dvd_dvd hd12 hd21)
  subst hs_eq
  refine ⟨?_, rfl⟩
  obtain ⟨q, hq⟩ := (ratFrac_eq_ratFrac_add_algebraMap_iff hs₁ hs₁).mp ⟨p, hp⟩
  have hdvd : s₁ ∣ u₁ - u₂ := ⟨q, mul_left_cancel₀ hs₁ (by
    calc s₁ * (u₁ - u₂) = u₁ * s₁ - u₂ * s₁ := by ring
      _ = s₁ * s₁ * q := hq
      _ = s₁ * (s₁ * q) := by ring)⟩
  by_contra hne
  have hlt : (u₁ - u₂).degree < s₁.degree := by
    rw [Polynomial.degree_eq_natDegree hs₁]
    exact mem_polyDegreeLt.mp (sub_mem_polyDegreeLt hu₁_lt hu₂_lt)
  exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)) hlt

private theorem exists_torus_rep_ratDenom (L : RatFunc (ZMod 2))
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    ∃ u ∈ (polyDegreeLt (ratDenom L).natDegree).filter (IsCoprime (ratDenom L)),
      ∃ p : (ZMod 2)[X], L = ratFrac u (ratDenom L) +
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p := by
  set s : (ZMod 2)[X] := ratDenom L
  have hs : s ≠ 0 := ratDenom_ne_zero L
  have hsm : s.Monic := ratDenom_monic L
  set u : (ZMod 2)[X] := ratNum L %ₘ s
  set q : (ZMod 2)[X] := ratNum L /ₘ s
  have hdiv : u + s * q = ratNum L := Polynomial.modByMonic_add_div (ratNum L) s
  have hu_lt : u ∈ polyDegreeLt s.natDegree := by
    rw [mem_polyDegreeLt, ← Polynomial.degree_eq_natDegree hs]
    exact Polynomial.degree_modByMonic_lt (ratNum L) hsm
  have hu_cop : IsCoprime s u := by
    have hcop := (isCoprime_ratNum_ratDenom L).symm
    rw [← hdiv] at hcop
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b * q, b, by calc (a + b * q) * s + b * u = a * s + b * (u + s * q) := by ring
      _ = 1 := hab⟩
  have hL : L = ratFrac u s + algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q := by
    have hs0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs
    rw [← RatFunc.num_div_denom L, ← ratNum_def, ← ratDenom_def, ratFrac, div_eq_iff hs0,
      add_mul, div_mul_cancel₀ _ hs0, ← map_mul, ← map_add, mul_comm q s, hdiv]
  exact ⟨u, Finset.mem_filter.mpr ⟨hu_lt, hu_cop⟩, q, hL⟩

private theorem existsUnique_torus_rep (L : RatFunc (ZMod 2))
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    ∃! su : (ZMod 2)[X] × (ZMod 2)[X],
      su.2 ≠ 0 ∧ su.1 ∈ (polyDegreeLt su.2.natDegree).filter (IsCoprime su.2) ∧
      ∃ p : (ZMod 2)[X], L = ratFrac su.1 su.2 +
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p := by
  obtain ⟨u, hu, q, hL⟩ := exists_torus_rep_ratDenom L
  refine ⟨(u, ratDenom L), ⟨ratDenom_ne_zero L, hu, q, hL⟩, ?_⟩
  rintro ⟨u', s'⟩ ⟨hs', hu', p', hL'⟩
  have hrel : ratFrac u' s' = ratFrac u (ratDenom L) +
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (q - p') := by
    rw [map_sub]; linear_combination hL - hL'
  obtain ⟨rfl, rfl⟩ := torus_rep_eq_of_ratFrac_eq_add_algebraMap
    hs' (ratDenom_ne_zero L) hu' hu hrel
  rfl

/-- Torus convolution of two Fourier-coefficient functions $a(t_1, q_1)$ and $b(t_2, q_2)$
restricted to $q_1 \in S_1$ and $q_2 \in S_2$:
$$\sum_{q_1 \in S_1} \sum_{q_2 \in S_2}
  \sum_{\substack{t_1 \in (\mathbf{F}_2[x]/(q_1))^\times,\,
    t_2 \in (\mathbf{F}_2[x]/(q_2))^\times \\
    t_1/q_1 + t_2/q_2 \equiv u/s \pmod{\mathbf{F}_2[x]}}} a(t_1, q_1) b(t_2, q_2).$$ -/
noncomputable def torusConvOver (S₁ S₂ : Finset (ZMod 2)[X])
    (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) (u s : (ZMod 2)[X]) : ℝ := by
  classical
  exact ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
    ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
      ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
        if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then
          a t₁ q₁ * b t₂ q₂
        else 0

lemma torusConvOver_def (S₁ S₂ : Finset (ZMod 2)[X])
    (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) (u s : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    torusConvOver S₁ S₂ a b u s =
      ∑ q₁ ∈ S₁, ∑ q₂ ∈ S₂,
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then
              a t₁ q₁ * b t₂ q₂
            else 0 := by
  unfold torusConvOver; convert rfl

private theorem filter_isCoprime_zero_eq_empty
    [DecidablePred (IsCoprime (0 : (ZMod 2)[X]))] :
    (polyDegreeLt 0).filter (IsCoprime (0 : (ZMod 2)[X])) = ∅ := by
  ext a
  simp only [Finset.mem_filter, mem_polyDegreeLt, Nat.cast_zero,
    Finset.notMem_empty, iff_false, not_and]
  intro ha hcop
  obtain rfl : a = 1 := isUnit_iff_eq_one.mp (isCoprime_zero_left.mp hcop)
  simp at ha

private theorem squarefree_ratDenom_add {q₁ q₂ t₁ t₂ : (ZMod 2)[X]}
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hsq₁ : Squarefree q₁) (hsq₂ : Squarefree q₂) :
    Squarefree (ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂)) := by
  set d : (ZMod 2)[X] := EuclideanDomain.gcd q₁ q₂
  have hd0 : d ≠ 0 := fun h0 ↦ hq₁0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  set q₁' : (ZMod 2)[X] := q₁ /ₘ d
  set q₂' : (ZMod 2)[X] := q₂ /ₘ d
  have hq₁_eq : d * q₁' = q₁ := mul_divByMonic_self hd0 (EuclideanDomain.gcd_dvd_left q₁ q₂)
  have hq₂_eq : d * q₂' = q₂ := mul_divByMonic_self hd0 (EuclideanDomain.gcd_dvd_right q₁ q₂)
  have hq₁'0 : q₁' ≠ 0 := fun h0 ↦ hq₁0 (by rw [← hq₁_eq, h0, mul_zero])
  have hq₂'0 : q₂' ≠ 0 := fun h0 ↦ hq₂0 (by rw [← hq₂_eq, h0, mul_zero])
  have hcop_dq₁' : IsCoprime d q₁' := by
    rw [← isRelPrime_iff_isCoprime]; intro c hcd hcq₁'
    exact hsq₁ c (hq₁_eq ▸ mul_dvd_mul hcd hcq₁')
  have hcop_dq₂' : IsCoprime d q₂' := by
    rw [← isRelPrime_iff_isCoprime]; intro c hcd hcq₂'
    exact hsq₂ c (hq₂_eq ▸ mul_dvd_mul hcd hcq₂')
  have hcop_q₁'q₂' : IsCoprime q₁' q₂' := isCoprime_div_gcd hd0
  have hsq_d : Squarefree d := hsq₁.squarefree_of_dvd (hq₁_eq ▸ dvd_mul_right d q₁')
  have hsq_q₁' : Squarefree q₁' := hsq₁.squarefree_of_dvd (hq₁_eq ▸ dvd_mul_left q₁' d)
  have hsq_q₂' : Squarefree q₂' := hsq₂.squarefree_of_dvd (hq₂_eq ▸ dvd_mul_left q₂' d)
  have hsq_lcm : Squarefree (d * q₁' * q₂') := by
    have h1 : Squarefree (d * q₁') :=
      (squarefree_mul_iff_of_isCoprime hd0 hq₁'0 hcop_dq₁').mpr ⟨hsq_d, hsq_q₁'⟩
    exact (squarefree_mul_iff_of_isCoprime (mul_ne_zero hd0 hq₁'0) hq₂'0
      (hcop_dq₂'.mul_left hcop_q₁'q₂')).mpr ⟨h1, hsq_q₂'⟩
  have hfrac : ratFrac t₁ q₁ + ratFrac t₂ q₂ =
      ratFrac (t₁ * q₂' + t₂ * q₁') (d * q₁' * q₂') := by
    rw [ratFrac_add_ratFrac hq₁0 hq₂0, ← hq₁_eq, ← hq₂_eq, ratFrac, ratFrac]
    have hd_map : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hd0
    rw [show t₁ * (d * q₂') + t₂ * (d * q₁') = d * (t₁ * q₂' + t₂ * q₁') by ring,
      show d * q₁' * (d * q₂') = d * (d * q₁' * q₂') by ring,
      map_mul, map_mul, mul_div_mul_left _ _ hd_map]
  rw [hfrac]
  exact hsq_lcm.squarefree_of_dvd
    (ratDenom_div_dvd (mul_ne_zero (mul_ne_zero hd0 hq₁'0) hq₂'0))

private theorem sum_torusConvOver_eq_mul {S₁ S₂ T : Finset (ZMod 2)[X]}
    (hT : ∀ {q₁ q₂ t₁ t₂ : (ZMod 2)[X]}, q₁ ∈ S₁ → q₂ ∈ S₂ → q₁ ≠ 0 → q₂ ≠ 0 →
      ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) ∈ T)
    (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) (f : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    ∑ s ∈ T, ∑ u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
        torusConvOver S₁ S₂ a b u s * addCharInf (fracToLaurentInf (u * f) s) =
      (∑ q₁ ∈ S₁, ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          a t₁ q₁ * addCharInf (fracToLaurentInf (f * t₁) q₁)) *
        (∑ q₂ ∈ S₂, ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          b t₂ q₂ * addCharInf (fracToLaurentInf (f * t₂) q₂)) := by
  classical
  simp_rw [torusConvOver_def, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul]
  conv_lhs => enter [2, s]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
  rcases eq_or_ne q₁ 0 with rfl | hq₁0
  · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
  conv_lhs => enter [2, s]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ hq₂ ↦ ?_
  rcases eq_or_ne q₂ 0 with rfl | hq₂0
  · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
  conv_lhs => enter [2, s]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
  conv_lhs => enter [2, s]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
  set L : RatFunc (ZMod 2) := ratFrac t₁ q₁ + ratFrac t₂ q₂
  obtain ⟨⟨u₀, s₀⟩, ⟨hs₀, hu₀, p₀, hL₀⟩, huniq⟩ := existsUnique_torus_rep L
  dsimp only at hs₀ hu₀ hL₀
  obtain ⟨u₁, hu₁, p₁, hL₁⟩ := exists_torus_rep_ratDenom L
  have hs₀_eq : s₀ = ratDenom L :=
    (congrArg Prod.snd (huniq (u₁, ratDenom L) ⟨ratDenom_ne_zero L, hu₁, p₁, hL₁⟩)).symm
  have hs₀_mem : s₀ ∈ T := hs₀_eq ▸ hT (t₁ := t₁) (t₂ := t₂) hq₁ hq₂ hq₁0 hq₂0
  have hcond_iff : ∀ (u s : (ZMod 2)[X]),
      s ≠ 0 → u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) →
      (q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) ↔ u = u₀ ∧ s = s₀) := by
    intro u s hs hu
    rw [← ratFrac_eq_ratFrac_add_algebraMap_iff (mul_ne_zero hq₁0 hq₂0) hs,
      ← ratFrac_add_ratFrac hq₁0 hq₂0]
    refine ⟨fun h ↦ ?_, ?_⟩
    · have heq := huniq (u, s) ⟨hs, hu, h⟩
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨p₀, hL₀⟩
  have hphase : addCharInf (fracToLaurentInf (u₀ * f) s₀) =
      addCharInf (fracToLaurentInf (f * t₁) q₁) *
        addCharInf (fracToLaurentInf (f * t₂) q₂) := by
    have hL_laur : fracToLaurentInf t₁ q₁ + fracToLaurentInf t₂ q₂ =
        fracToLaurentInf u₀ s₀ + polyToLaurentInf p₀ := by
      have h := congrArg ratToLaurentInf hL₀
      dsimp only [L] at h; simp only [ratFrac] at h
      rwa [map_add, map_add, ← fracToLaurentInf_eq_ratToLaurentInf,
        ← fracToLaurentInf_eq_ratToLaurentInf, ← fracToLaurentInf_eq_ratToLaurentInf,
        ratToLaurentInf_algebraMap] at h
    have hmul_f := congrArg (polyToLaurentInf f * ·) hL_laur
    rw [mul_add, mul_add, fracToLaurentInf_mul_left, fracToLaurentInf_mul_left,
      fracToLaurentInf_mul_left, ← map_mul] at hmul_f
    have he := congrArg addCharInf hmul_f
    rw [addCharInf_add, addCharInf_add, addCharInf_polyToLaurentInf, mul_one, mul_comm f u₀] at he
    exact he.symm
  rw [Finset.sum_eq_single s₀, Finset.sum_eq_single u₀]
  · rw [ite_eq_left ((hcond_iff u₀ s₀ hs₀ hu₀).mpr ⟨rfl, rfl⟩), hphase]; ring
  · intro u hu hu_ne; rw [ite_eq_right (fun h ↦ hu_ne ((hcond_iff u s₀ hs₀ hu).mp h).1)]
  · intro hnot; exact absurd hu₀ hnot
  · intro s hs hs_ne
    by_cases hs0 : s = 0
    · subst hs0; simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
    · refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [ite_eq_right (fun h ↦ hs_ne ((hcond_iff u s hs0 hu).mp h).2)]
  · intro hnot; exact absurd hs₀_mem hnot

/-- Fourier coefficient $\beta^{\mathrm{trunc}}(u/s)$ of $\Lambda_R(f+1) H_Q(f)$
(`\label{beta_trunc_def}`). -/
noncomputable def betaTrunc (R Q : ℕ) (u s : (ZMod 2)[X]) : ℝ :=
  torusConvOver (polyDegreeLt R) (polyDegreeLt Q)
    (fun t₁ q₁ ↦ alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁))
    (fun _ q₂ ↦ alphaPrimeCoeff q₂) u s

lemma betaTrunc_def (R Q : ℕ) (u s : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    betaTrunc R Q u s =
      ∑ q₁ ∈ polyDegreeLt R, ∑ q₂ ∈ polyDegreeLt Q,
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then
              alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁) * alphaPrimeCoeff q₂
            else 0 := by
  unfold betaTrunc; rw [torusConvOver_def]

/-- Fourier coefficient $\beta(u/s)$ of $\widetilde{\Lambda}_R(f+1) \widetilde{H}_R(f)$
(`\label{beta_def}`). -/
noncomputable def betaCoeff (R : ℕ) (u s : (ZMod 2)[X]) : ℝ :=
  torusConvOver (Polynomial.monicDivisors (prodPrimesLt R))
    (Polynomial.monicDivisors (prodPrimesLt R))
    (fun t₁ q₁ ↦ alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁))
    (fun _ q₂ ↦ alphaPrimeCoeff q₂) u s

lemma betaCoeff_def (R : ℕ) (u s : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    betaCoeff R u s =
      ∑ q₁ ∈ Polynomial.monicDivisors (prodPrimesLt R),
        ∑ q₂ ∈ Polynomial.monicDivisors (prodPrimesLt R),
          ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
            ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
              if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then
                alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁) * alphaPrimeCoeff q₂
              else 0 := by
  unfold betaCoeff; rw [torusConvOver_def]

/-- Fourier expansion of $\Lambda_R(f+1) H_Q(f)$ in terms of $\beta^{\mathrm{trunc}}$
(`\label{beta_trunc_def}`). -/
theorem lambdaTrunc_mul_hTrunc_eq_sum_betaTrunc (R Q : ℕ) (f : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    lambdaTrunc R (f + 1) * hTrunc Q f =
      ∑ s ∈ polyDegreeLt (R + Q),
        ∑ u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          betaTrunc R Q u s * addCharInf (fracToLaurentInf (u * f) s) := by
  classical
  have hT : ∀ {q₁ q₂ t₁ t₂ : (ZMod 2)[X]}, q₁ ∈ polyDegreeLt R → q₂ ∈ polyDegreeLt Q →
      q₁ ≠ 0 → q₂ ≠ 0 → ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) ∈ polyDegreeLt (R + Q) := by
    intro q₁ q₂ t₁ t₂ hq₁ hq₂ hq₁0 hq₂0
    set s := ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂)
    have hs_dvd : s ∣ q₁ * q₂ := dvd_trans (ratDenom_add_dvd _ _)
      (mul_dvd_mul (ratDenom_div_dvd hq₁0) (ratDenom_div_dvd hq₂0))
    have h1 := (mem_polyDegreeLt_iff_natDegree_lt hq₁0).mp hq₁
    have h2 := (mem_polyDegreeLt_iff_natDegree_lt hq₂0).mp hq₂
    have h3 := Polynomial.natDegree_le_of_dvd hs_dvd (mul_ne_zero hq₁0 hq₂0)
    rw [Polynomial.natDegree_mul hq₁0 hq₂0] at h3
    exact (mem_polyDegreeLt_iff_natDegree_lt (ratDenom_ne_zero _)).mpr
      (show s.natDegree < R + Q by omega)
  have h1 : lambdaTrunc R (f + 1) =
      ∑ q₁ ∈ polyDegreeLt R,
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          (alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁)) *
            addCharInf (fracToLaurentInf (f * t₁) q₁) := by
    rw [lambdaTrunc_def]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [add_mul, one_mul, fracToLaurentInf_add_left, addCharInf_add]; ring
  have h2 : hTrunc Q f =
      ∑ q₂ ∈ polyDegreeLt Q,
        ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          alphaPrimeCoeff q₂ * addCharInf (fracToLaurentInf (f * t₂) q₂) := by
    rw [hTrunc_def]; simp_rw [Finset.mul_sum]
  rw [h1, h2]
  exact (sum_torusConvOver_eq_mul hT
    (fun t₁ q₁ ↦ alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁))
    (fun _ q₂ ↦ alphaPrimeCoeff q₂) f).symm

/-- Fourier expansion of $\widetilde{\Lambda}_R(f+1) \widetilde{H}_R(f)$ in terms of $\beta$
(`\label{beta_def}`). -/
theorem lambdaTilde_mul_hTilde_eq_sum_betaCoeff (R : ℕ) (f : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    lambdaTilde R (f + 1) * hTilde R f =
      ∑ s ∈ Polynomial.monicDivisors (prodPrimesLt R),
        ∑ u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          betaCoeff R u s * addCharInf (fracToLaurentInf (u * f) s) := by
  classical
  have hT : ∀ {q₁ q₂ t₁ t₂ : (ZMod 2)[X]},
      q₁ ∈ Polynomial.monicDivisors (prodPrimesLt R) →
      q₂ ∈ Polynomial.monicDivisors (prodPrimesLt R) →
      q₁ ≠ 0 → q₂ ≠ 0 →
      ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) ∈ Polynomial.monicDivisors (prodPrimesLt R) := by
    intro q₁ q₂ t₁ t₂ hq₁ hq₂ hq₁0 hq₂0
    obtain ⟨_, _, hq₁_dvd⟩ := Polynomial.mem_monicDivisors_iff.mp hq₁
    obtain ⟨_, _, hq₂_dvd⟩ := Polynomial.mem_monicDivisors_iff.mp hq₂
    set s := ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂)
    have hs_sq : Squarefree s := squarefree_ratDenom_add hq₁0 hq₂0
      ((squarefree_prod_primesLt R).squarefree_of_dvd hq₁_dvd)
      ((squarefree_prod_primesLt R).squarefree_of_dvd hq₂_dvd)
    have hs_dvd12 : s ∣ q₁ * q₂ := dvd_trans (ratDenom_add_dvd _ _)
      (mul_dvd_mul (ratDenom_div_dvd hq₁0) (ratDenom_div_dvd hq₂0))
    refine Polynomial.mem_monicDivisors_iff.mpr ⟨prodPrimesLt_ne_zero R, ratDenom_monic _, ?_⟩
    refine UniqueFactorizationMonoid.induction_on_coprime
      (P := fun g ↦ Squarefree g → g ∣ q₁ * q₂ → g ∣ prodPrimesLt R)
      s (fun h0 ↦ absurd h0 not_squarefree_zero) ?_ ?_ ?_ hs_sq hs_dvd12
    · intro u hu _ _; obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu; exact one_dvd _
    · intro r k hrp hsq_rk hrk_dvd
      have hr : Irreducible r := hrp.irreducible
      rcases k with _ | _ | m
      · exact one_dvd _
      · rw [pow_one] at hrk_dvd ⊢
        rcases hr.prime.dvd_or_dvd hrk_dvd with hr1 | hr2
        · exact dvd_trans hr1 hq₁_dvd
        · exact dvd_trans hr2 hq₂_dvd
      · exfalso; exact hr.not_isUnit
          (hsq_rk r ⟨r ^ m, by rw [← pow_two, ← pow_add, show 2 + m = m + 2 by omega]⟩)
    · intro a b hrel ha hb hsq_ab hab_dvd
      have hcop := isRelPrime_iff_isCoprime.mp hrel
      rcases eq_or_ne a 0 with rfl | ha0; · simp at hsq_ab
      rcases eq_or_ne b 0 with rfl | hb0; · simp at hsq_ab
      have hsq_pair := (squarefree_mul_iff_of_isCoprime ha0 hb0 hcop).mp hsq_ab
      exact hcop.mul_dvd (ha hsq_pair.1 (dvd_trans (dvd_mul_right a b) hab_dvd))
        (hb hsq_pair.2 (dvd_trans (dvd_mul_left b a) hab_dvd))
  have h1 : lambdaTilde R (f + 1) =
      ∑ q₁ ∈ Polynomial.monicDivisors (prodPrimesLt R),
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          (alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁)) *
            addCharInf (fracToLaurentInf (f * t₁) q₁) := by
    rw [lambdaTilde_eq_sum_divisors]; refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
    rw [add_mul, one_mul, fracToLaurentInf_add_left, addCharInf_add]; ring
  have h2 : hTilde R f =
      ∑ q₂ ∈ Polynomial.monicDivisors (prodPrimesLt R),
        ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          alphaPrimeCoeff q₂ * addCharInf (fracToLaurentInf (f * t₂) q₂) := by
    rw [hTilde_eq_sum_divisors]; simp_rw [Finset.mul_sum]
  rw [h1, h2]
  exact (sum_torusConvOver_eq_mul hT
    (fun t₁ q₁ ↦ alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁))
    (fun _ q₂ ↦ alphaPrimeCoeff q₂) f).symm

end TorusConvAndBeta

/-! ### 2. Fourier class $\mathcal{C}_B(X)$ and Product Bound (`\label{original_4_2}`) -/

section FourierClassBounds

/-- Membership $F \in \mathcal{C}_B(X)$ of a function with Fourier coefficients $c(u, s)$
(Section 5, Definition 5.1, line 378): for every nonzero $s \in \mathbf{F}_2[x]$ and
$u \in (\mathbf{F}_2[x]/(s))^\times$,
- $c(u, s) = 0$ whenever $s$ is not squarefree or $\deg s > X$;
- $|c(u, s)| \le C \cdot \tau(s)^B / 2^{\deg s}$. -/
def InFourierClass (B X : ℕ) (C : ℝ) (c : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) : Prop := by
  classical
  exact ∀ {s u : (ZMod 2)[X]}, s ≠ 0 →
    u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) →
    (¬ Squarefree s ∨ X < s.natDegree → c u s = 0) ∧
    |c u s| ≤ C * (Polynomial.polyDivisorCount s : ℝ) ^ B / (2 : ℝ) ^ s.natDegree

lemma inFourierClass_iff (B X : ℕ) (C : ℝ) (c : (ZMod 2)[X] → (ZMod 2)[X] → ℝ)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    InFourierClass B X C c ↔
      ∀ {s u : (ZMod 2)[X]}, s ≠ 0 →
        u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) →
        (¬ Squarefree s ∨ X < s.natDegree → c u s = 0) ∧
        |c u s| ≤ C * (Polynomial.polyDivisorCount s : ℝ) ^ B / (2 : ℝ) ^ s.natDegree := by
  unfold InFourierClass
  refine forall₂_congr fun s u ↦ imp_congr_right fun _ ↦
    imp_congr_left (by simp only [Finset.mem_filter])

/-- Dirichlet/torus convolution `(a * b) u s` of Fourier coefficients supported on $G_{X+1}$ and
$G_{Y+1}$ (Section 5, line 391). -/
noncomputable def fourierConv (X Y : ℕ) (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ)
    (u s : (ZMod 2)[X]) : ℝ :=
  torusConvOver (polyDegreeLt (X + 1)) (polyDegreeLt (Y + 1)) a b u s

lemma fourierConv_def (X Y : ℕ) (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) (u s : (ZMod 2)[X])
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    fourierConv X Y a b u s =
      ∑ q₁ ∈ polyDegreeLt (X + 1), ∑ q₂ ∈ polyDegreeLt (Y + 1),
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then
              a t₁ q₁ * b t₂ q₂
            else 0 := by
  unfold fourierConv; rw [torusConvOver_def]

/-- Degree exponent $k_0(B_1, B_2) = 2^{B_1 + B_2 + 1}$ in Lemma `\label{original_4_2}`. -/
def fourierConvExp (B₁ B₂ : ℕ) : ℕ := 2 ^ (B₁ + B₂ + 1)

/-- Explicit multiplicative constant $C_0(B_1, B_2) > 0$ in Lemma `\label{original_4_2}`. -/
noncomputable def fourierConvConst (B₁ B₂ : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc 1 (2 ^ (B₁ + B₂ + 1)),
    (1 + (2 : ℝ) ^ (B₁ + B₂ + 1) / (2 : ℝ) ^ n) ^ (2 ^ n)

theorem fourierConvConst_pos (B₁ B₂ : ℕ) : 0 < fourierConvConst B₁ B₂ :=
  Finset.prod_pos fun _ _ ↦ pow_pos (by positivity) _

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem prod_le_prod_of_subset_one_le_real {ι : Type*}
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun i hi ↦ zero_le_one.trans (hf i (hst hi)))
    (Finset.prod_const_one.symm.trans_le (prod_le_prod_real _ _ _
      (fun _ _ ↦ zero_le_one) (fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1)))

private theorem inFourierClass_const_nonneg {B X : ℕ} {C : ℝ}
    {c : (ZMod 2)[X] → (ZMod 2)[X] → ℝ} (hc : InFourierClass B X C c) : 0 ≤ C := by
  classical
  have h1X : (1 : (ZMod 2)[X]) ∈
      (polyDegreeLt (Polynomial.X : (ZMod 2)[X]).natDegree).filter
        (IsCoprime (Polynomial.X : (ZMod 2)[X])) :=
    Finset.mem_filter.mpr ⟨by
      rw [Polynomial.natDegree_X, mem_polyDegreeLt, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr zero_lt_one, isCoprime_one_right⟩
  have h := ((inFourierClass_iff B X C c).mp hc Polynomial.X_ne_zero h1X).2
  have hpos : (0 : ℝ) < (Polynomial.polyDivisorCount (Polynomial.X : (ZMod 2)[X]) : ℝ) ^ B /
      (2 : ℝ) ^ (Polynomial.X : (ZMod 2)[X]).natDegree := by
    have hd : 0 < Polynomial.polyDivisorCount (Polynomial.X : (ZMod 2)[X]) := by
      have h1 : 0 < Polynomial.polyDivisorCount ((Polynomial.X : (ZMod 2)[X]) ^ 1) := by
        rw [Polynomial.polyDivisorCount_prime_pow Polynomial.irreducible_X 1]; omega
      simpa using h1
    positivity
  have hle : 0 ≤ C * ((Polynomial.polyDivisorCount (Polynomial.X : (ZMod 2)[X]) : ℝ) ^ B /
      (2 : ℝ) ^ (Polynomial.X : (ZMod 2)[X]).natDegree) := by
    calc (0 : ℝ) ≤ |c 1 Polynomial.X| := abs_nonneg _
      _ ≤ C * (Polynomial.polyDivisorCount (Polynomial.X : (ZMod 2)[X]) : ℝ) ^ B /
            (2 : ℝ) ^ (Polynomial.X : (ZMod 2)[X]).natDegree := h
      _ = _ := by ring
  exact nonneg_of_mul_nonneg_left hle hpos

private theorem polyDivisorCount_squarefree_eq_two_pow {s : (ZMod 2)[X]}
    (hs0 : s ≠ 0) (hsq : Squarefree s) [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    (Polynomial.polyDivisorCount s : ℝ) =
      (2 : ℝ) ^ ((Polynomial.monicDivisors s).filter Irreducible).card := by
  have hnat : Polynomial.polyDivisorCount s =
      2 ^ ((Polynomial.monicDivisors s).filter Irreducible).card := by
    refine UniqueFactorizationMonoid.induction_on_coprime
      (P := fun q ↦ q ≠ 0 → Squarefree q →
        Polynomial.polyDivisorCount q = 2 ^ ((Polynomial.monicDivisors q).filter Irreducible).card)
      s (fun h0 ↦ absurd rfl h0) ?_ ?_ ?_ hs0 hsq
    · intro u hu _ _; obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu
      rw [Polynomial.polyDivisorCount_one, Polynomial.monicDivisors_one, Finset.filter_singleton,
        ite_eq_right not_irreducible_one, Finset.card_empty, pow_zero]
    · intro r k hrp _ hsq_rk
      have hr : Irreducible r := hrp.irreducible
      rcases k with _ | _ | m
      · rw [pow_zero, Polynomial.polyDivisorCount_one, Polynomial.monicDivisors_one,
          Finset.filter_singleton, ite_eq_right not_irreducible_one, Finset.card_empty, pow_zero]
      · rw [Polynomial.polyDivisorCount_prime_pow hr 1, pow_one,
          filter_irreducible_monicDivisors_irreducible hr, Finset.card_singleton, pow_one]
      · exfalso; exact hr.not_isUnit
          (hsq_rk r ⟨r ^ m, by rw [← pow_two, ← pow_add, show 2 + m = m + 2 by omega]⟩)
    · intro a b hrel ha hb hab0 hsq_ab
      have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
      have ha0 := left_ne_zero_of_mul hab0; have hb0 := right_ne_zero_of_mul hab0
      have hpair := (squarefree_mul_iff_of_isCoprime ha0 hb0 hcop).mp hsq_ab
      rw [Polynomial.polyDivisorCount_mul_of_isCoprime hcop, ha ha0 hpair.1, hb hb0 hpair.2,
        filter_irreducible_monicDivisors_mul ha0 hb0,
        Finset.card_union_of_disjoint (disjoint_filter_irreducible_monicDivisors hcop), pow_add]
  exact_mod_cast hnat

private theorem gcd_mul_of_isCoprime {a b s : (ZMod 2)[X]} (_ha : a ≠ 0) (_hb : b ≠ 0)
    (hab : IsCoprime a b) :
    EuclideanDomain.gcd (a * b) s = EuclideanDomain.gcd a s * EuclideanDomain.gcd b s := by
  have hcop_g : IsCoprime (EuclideanDomain.gcd a s) (EuclideanDomain.gcd b s) :=
    (hab.of_isCoprime_of_dvd_left (EuclideanDomain.gcd_dvd_left a s)).of_isCoprime_of_dvd_right
      (EuclideanDomain.gcd_dvd_left b s)
  refine eq_of_associated (associated_of_dvd_dvd ?_ ?_)
  · have hprod : EuclideanDomain.gcd a s * EuclideanDomain.gcd b s =
        (a * b) * (EuclideanDomain.gcdA a s * EuclideanDomain.gcdA b s) +
        s * (a * EuclideanDomain.gcdA a s * EuclideanDomain.gcdB b s +
          EuclideanDomain.gcdB a s * b * EuclideanDomain.gcdA b s +
          s * EuclideanDomain.gcdB a s * EuclideanDomain.gcdB b s) := by
      rw [EuclideanDomain.gcd_eq_gcd_ab a s, EuclideanDomain.gcd_eq_gcd_ab b s]; ring
    rw [hprod]
    exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left (a * b) s) _)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right (a * b) s) _)
  · exact EuclideanDomain.dvd_gcd
      (mul_dvd_mul (EuclideanDomain.gcd_dvd_left a s) (EuclideanDomain.gcd_dvd_left b s))
      (hcop_g.mul_dvd (EuclideanDomain.gcd_dvd_right a s) (EuclideanDomain.gcd_dvd_right b s))

private theorem fourierConv_eq_zero_of_not_support {B₁ B₂ X Y : ℕ} {C₁ C₂ : ℝ}
    {a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ}
    (ha : InFourierClass B₁ X C₁ a) (hb : InFourierClass B₂ Y C₂ b)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    {s u : (ZMod 2)[X]} (hs : s ≠ 0) (hu : u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s))
    (hnsupp : ¬ Squarefree s ∨ X + Y < s.natDegree) :
    fourierConv X Y a b u s = 0 := by
  classical
  rw [fourierConv_def]
  have hucop : IsCoprime s u := (Finset.mem_filter.mp hu).2
  refine Finset.sum_eq_zero fun q₁ _ ↦ Finset.sum_eq_zero fun q₂ _ ↦ ?_
  rcases eq_or_ne q₁ 0 with rfl | hq₁0
  · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
  rcases eq_or_ne q₂ 0 with rfl | hq₂0
  · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
  refine Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
  split_ifs with hdiv
  · by_cases hq₁_bad : ¬ Squarefree q₁ ∨ X < q₁.natDegree
    · rw [(((inFourierClass_iff B₁ X C₁ a).mp ha) hq₁0 ht₁).1 hq₁_bad, zero_mul]
    · by_cases hq₂_bad : ¬ Squarefree q₂ ∨ Y < q₂.natDegree
      · rw [(((inFourierClass_iff B₂ Y C₂ b).mp hb) hq₂0 ht₂).1 hq₂_bad, mul_zero]
      · exfalso; push Not at hq₁_bad hq₂_bad
        have hsq_s : Squarefree s := by
          obtain ⟨p, hp⟩ := (ratFrac_eq_ratFrac_add_algebraMap_iff
            (mul_ne_zero hq₁0 hq₂0) hs).mpr hdiv
          rw [← ratFrac_add_ratFrac hq₁0 hq₂0] at hp
          have hd_eq : s = ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) := by
            have hd1 : ratDenom (ratFrac u s) = s := ratDenom_div_of_isCoprime hs hucop.symm
            have h12 : ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) ∣ s := by
              have h := ratDenom_add_dvd (ratFrac u s)
                (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) p)
              rwa [← hp, hd1, ratDenom_algebraMap, mul_one] at h
            have h21 : s ∣ ratDenom (ratFrac t₁ q₁ + ratFrac t₂ q₂) := by
              have hp' : ratFrac u s = (ratFrac t₁ q₁ + ratFrac t₂ q₂) +
                  algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (-p) := by rw [map_neg, hp]; ring
              have h := ratDenom_add_dvd (ratFrac t₁ q₁ + ratFrac t₂ q₂)
                (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (-p))
              rwa [← hp', hd1, ratDenom_algebraMap, mul_one] at h
            exact eq_of_associated (associated_of_dvd_dvd h21 h12)
          rw [hd_eq]; exact squarefree_ratDenom_add hq₁0 hq₂0 hq₁_bad.1 hq₂_bad.1
        have hs_dvd_q12 : s ∣ q₁ * q₂ := by
          refine hucop.dvd_of_dvd_mul_left ?_
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨(t₁ * q₂ + t₂ * q₁) - (q₁ * q₂) * k, ?_⟩
          calc u * (q₁ * q₂) = (t₁ * q₂ + t₂ * q₁) * s - ((t₁ * q₂ + t₂ * q₁) * s -
                u * (q₁ * q₂)) := by ring
            _ = (t₁ * q₂ + t₂ * q₁) * s - (q₁ * q₂ * s) * k := by rw [hk]
            _ = s * ((t₁ * q₂ + t₂ * q₁) - (q₁ * q₂) * k) := by ring
        have hdeg_s : s.natDegree ≤ X + Y := by
          have hle := Polynomial.natDegree_le_of_dvd hs_dvd_q12 (mul_ne_zero hq₁0 hq₂0)
          rw [Polynomial.natDegree_mul hq₁0 hq₂0] at hle; omega
        rcases hnsupp with hnsq | hgt
        · exact hnsq hsq_s
        · omega
  · rfl

private theorem card_torus_conv_fiber_le {s u q₁ q₂ : (ZMod 2)[X]}
    (hs : s ≠ 0) (hsq_s : Squarefree s) (hucop : IsCoprime s u)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)] :
    ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
      ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
        (if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then (1 : ℝ) else 0) ≤
      if q₂ ∣ s * q₁ then
        (2 : ℝ) ^ q₂.natDegree *
          ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree)
      else 0 := by
  classical
  by_cases hq₂_dvd : q₂ ∣ s * q₁
  · rw [ite_eq_left hq₂_dvd]
    let U₁ := (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁)
    let U₂ := (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂)
    let P : (ZMod 2)[X] → (ZMod 2)[X] → Prop :=
      fun t₁ t₂ ↦ q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂)
    by_cases hex : ∃ t₁ ∈ U₁, ∃ t₂ ∈ U₂, P t₁ t₂
    · obtain ⟨t₁₀, ht₁₀, t₂₀, ht₂₀, hP₀⟩ := hex
      set D : (ZMod 2)[X] := EuclideanDomain.gcd q₁ s
      have hD0 : D ≠ 0 := fun h0 ↦ hq₁ (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      set Q₁ : (ZMod 2)[X] := q₁ /ₘ D; set S₁ : (ZMod 2)[X] := s /ₘ D
      have hq₁_eq : D * Q₁ = q₁ := mul_divByMonic_self hD0 (EuclideanDomain.gcd_dvd_left q₁ s)
      have hs_eq : D * S₁ = s := mul_divByMonic_self hD0 (EuclideanDomain.gcd_dvd_right q₁ s)
      have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hq₁ (by rw [← hq₁_eq, h0, mul_zero])
      have hS₁0 : S₁ ≠ 0 := fun h0 ↦ hs (by rw [← hs_eq, h0, mul_zero])
      have hcop_DS₁ : IsCoprime D S₁ := by
        rw [← isRelPrime_iff_isCoprime]
        exact fun c hcD hcS₁ ↦ hsq_s c (hs_eq ▸ mul_dvd_mul hcD hcS₁)
      have hcop_Q₁S₁ : IsCoprime Q₁ S₁ := isCoprime_div_gcd hD0
      have hQ₁_q₂ : Q₁ ∣ q₂ := by
        have hcop_Q₁_t₁₀ : IsCoprime Q₁ t₁₀ :=
          (Finset.mem_filter.mp ht₁₀).2.of_isCoprime_of_dvd_left (hq₁_eq ▸ dvd_mul_left Q₁ D)
        have hdvd1 : Q₁ ∣ t₁₀ * q₂ * S₁ := by
          obtain ⟨k, hk⟩ := hP₀; refine ⟨(q₂ * s) * k - t₂₀ * D * S₁ + u * q₂, ?_⟩
          have hk' : (t₁₀ * q₂ + t₂₀ * (D * Q₁)) * (D * S₁) - u * ((D * Q₁) * q₂) =
              ((D * Q₁) * q₂ * (D * S₁)) * k := by rwa [hq₁_eq, hs_eq]
          apply mul_left_cancel₀ hD0
          calc D * (t₁₀ * q₂ * S₁) = (t₁₀ * q₂ + t₂₀ * (D * Q₁)) * (D * S₁) -
                u * ((D * Q₁) * q₂) - Q₁ * D * (t₂₀ * D * S₁ - u * q₂) := by ring
            _ = D * (Q₁ * ((q₂ * s) * k - t₂₀ * D * S₁ + u * q₂)) := by rw [hk', ← hs_eq]; ring
        exact hcop_Q₁S₁.dvd_of_dvd_mul_right (hcop_Q₁_t₁₀.dvd_of_dvd_mul_left
          (by rwa [mul_assoc t₁₀ q₂ S₁] at hdvd1))
      have hS₁_q₂ : S₁ ∣ q₂ := by
        have hS₁_s : S₁ ∣ s := ⟨D, by rw [mul_comm, hs_eq]⟩
        have hS₁_q12 : S₁ ∣ q₁ * q₂ := by
          refine (hucop.of_isCoprime_of_dvd_left hS₁_s).dvd_of_dvd_mul_left ?_
          obtain ⟨k, hk⟩ := hP₀; obtain ⟨d, hd⟩ := hS₁_s
          refine ⟨(t₁₀ * q₂ + t₂₀ * q₁) * d - q₁ * q₂ * d * k, ?_⟩
          calc u * (q₁ * q₂) = (t₁₀ * q₂ + t₂₀ * q₁) * s -
                ((t₁₀ * q₂ + t₂₀ * q₁) * s - u * (q₁ * q₂)) := by ring
            _ = (t₁₀ * q₂ + t₂₀ * q₁) * (S₁ * d) - (q₁ * q₂ * (S₁ * d)) * k := by rw [hk, hd]
            _ = S₁ * ((t₁₀ * q₂ + t₂₀ * q₁) * d - q₁ * q₂ * d * k) := by ring
        exact (hq₁_eq ▸ hcop_DS₁.symm.mul_right hcop_Q₁S₁.symm).dvd_of_dvd_mul_left hS₁_q12
      set T : (ZMod 2)[X] := q₂ /ₘ (Q₁ * S₁)
      have hq₂_eq : (Q₁ * S₁) * T = q₂ :=
        mul_divByMonic_self (mul_ne_zero hQ₁0 hS₁0) (hcop_Q₁S₁.mul_dvd hQ₁_q₂ hS₁_q₂)
      have hT0 : T ≠ 0 := fun h0 ↦ hq₂ (by rw [← hq₂_eq, h0, mul_zero])
      set G : (ZMod 2)[X] := EuclideanDomain.gcd D T
      have hG0 : G ≠ 0 := fun h0 ↦ hD0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      set D' : (ZMod 2)[X] := D /ₘ G; set T' : (ZMod 2)[X] := T /ₘ G
      have hD_eq : G * D' = D := mul_divByMonic_self hG0 (EuclideanDomain.gcd_dvd_left D T)
      have hT_eq : G * T' = T := mul_divByMonic_self hG0 (EuclideanDomain.gcd_dvd_right D T)
      have hD'0 : D' ≠ 0 := fun h0 ↦ hD0 (by rw [← hD_eq, h0, mul_zero])
      have hT'0 : T' ≠ 0 := fun h0 ↦ hT0 (by rw [← hT_eq, h0, mul_zero])
      have hcop_D'T' : IsCoprime D' T' := isCoprime_div_gcd hG0
      set M : (ZMod 2)[X] := q₁ /ₘ D'
      have hq₁_eq2 : D' * M = q₁ := mul_divByMonic_self hD'0
        (dvd_trans ⟨G, by rw [mul_comm, hD_eq]⟩ (hq₁_eq ▸ dvd_mul_right D Q₁))
      have hM0 : M ≠ 0 := fun h0 ↦ hq₁ (by rw [← hq₁_eq2, h0, mul_zero])
      have hinner_le : ∀ t₁ ∈ U₁,
          ∑ t₂ ∈ U₂, (if P t₁ t₂ then (1 : ℝ) else 0) ≤ if D' ∣ t₁ - t₁₀ then 1 else 0 := by
        intro t₁ _; by_cases hD't₁ : D' ∣ t₁ - t₁₀
        · rw [ite_eq_left hD't₁]
          by_cases hex2 : ∃ t₂ ∈ U₂, P t₁ t₂
          · obtain ⟨t₂', ht₂', hPt₂'⟩ := hex2
            rw [Finset.sum_eq_single t₂', ite_eq_left hPt₂']
            · intro t₂ ht₂ ht₂_ne; rw [ite_eq_right]; intro hPt₂; apply ht₂_ne
              have hdvd_diff : q₂ ∣ t₂ - t₂' := by
                obtain ⟨k₁, hk₁⟩ := hPt₂; obtain ⟨k₂, hk₂⟩ := hPt₂'
                refine ⟨k₁ - k₂, mul_left_cancel₀ (mul_ne_zero hq₁ hs) ?_⟩
                calc (q₁ * s) * (t₂ - t₂') = ((t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂)) -
                      ((t₁ * q₂ + t₂' * q₁) * s - u * (q₁ * q₂)) := by ring
                  _ = (q₁ * s) * (q₂ * (k₁ - k₂)) := by rw [hk₁, hk₂]; ring
              by_contra hne
              have hlt : (t₂ - t₂').degree < q₂.degree := by
                rw [Polynomial.degree_eq_natDegree hq₂]
                exact mem_polyDegreeLt.mp (sub_mem_polyDegreeLt
                  (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₂').1)
              exact not_lt_of_ge (Polynomial.degree_le_of_dvd hdvd_diff (sub_ne_zero.mpr hne)) hlt
            · intro hnot; exact absurd ht₂' hnot
          · push Not at hex2
            rw [Finset.sum_eq_zero fun t₂ ht₂ ↦ ite_eq_right (hex2 t₂ ht₂)]; exact zero_le_one
        · rw [ite_eq_right hD't₁]
          refine le_of_eq (Finset.sum_eq_zero fun t₂ _ ↦ ite_eq_right fun hP12 ↦ hD't₁ ?_)
          have hdvd_q12 : q₁ * q₂ ∣ (t₁ - t₁₀) * q₂ + (t₂ - t₂₀) * q₁ := by
            obtain ⟨k, hk⟩ := hP12; obtain ⟨k₀, hk₀⟩ := hP₀
            refine ⟨k - k₀, mul_left_cancel₀ hs ?_⟩
            calc s * ((t₁ - t₁₀) * q₂ + (t₂ - t₂₀) * q₁) = ((t₁ * q₂ + t₂ * q₁) * s -
                  u * (q₁ * q₂)) - ((t₁₀ * q₂ + t₂₀ * q₁) * s - u * (q₁ * q₂)) := by ring
              _ = s * ((q₁ * q₂) * (k - k₀)) := by rw [hk, hk₀]; ring
          have hq₁_dvd : q₁ ∣ (t₁ - t₁₀) * q₂ := by
            obtain ⟨c, hc⟩ := hdvd_q12; refine ⟨q₂ * c - (t₂ - t₂₀), ?_⟩
            calc (t₁ - t₁₀) * q₂ = ((t₁ - t₁₀) * q₂ + (t₂ - t₂₀) * q₁) -
                  (t₂ - t₂₀) * q₁ := by ring
              _ = q₁ * (q₂ * c - (t₂ - t₂₀)) := by rw [hc]; ring
          have hDT : D ∣ (t₁ - t₁₀) * T := hcop_DS₁.dvd_of_dvd_mul_right <| by
            obtain ⟨c, hc⟩ := hq₁_dvd; refine ⟨c, mul_left_cancel₀ hQ₁0 ?_⟩
            calc Q₁ * ((t₁ - t₁₀) * T * S₁) = (t₁ - t₁₀) * ((Q₁ * S₁) * T) := by ring
              _ = (D * Q₁) * c := by rw [hq₂_eq, hc, ← hq₁_eq]
              _ = Q₁ * (D * c) := by ring
          have hD'T' : D' ∣ (t₁ - t₁₀) * T' := by
            obtain ⟨c, hc⟩ := hDT; refine ⟨c, mul_left_cancel₀ hG0 ?_⟩
            calc G * ((t₁ - t₁₀) * T') = (G * T') * (t₁ - t₁₀) := by ring
              _ = G * (D' * c) := by rw [hT_eq, mul_comm, hc, ← hD_eq]; ring
          exact hcop_D'T'.dvd_of_dvd_mul_right hD'T'
      have hdeg_q₁ : q₁.natDegree = D'.natDegree + M.natDegree := by
        rw [← hq₁_eq2, Polynomial.natDegree_mul hD'0 hM0]
      have ht₁₀_lt : t₁₀ ∈ polyDegreeLt q₁.natDegree := (Finset.mem_filter.mp ht₁₀).1
      have hcard_mul :
          ((polyDegreeLt q₁.natDegree).filter (fun t₁ ↦ D' ∣ t₁ - t₁₀)).card =
            2 ^ M.natDegree := by
        symm; rw [← card_polyDegreeLt M.natDegree]
        refine Finset.card_bij (fun m _ ↦ t₁₀ + D' * m) ?_ ?_ ?_
        · intro m hm; refine Finset.mem_filter.mpr ⟨?_, ⟨m, by ring⟩⟩
          have hDm_lt : D' * m ∈ polyDegreeLt q₁.natDegree := by
            rcases eq_or_ne m 0 with rfl | hm0
            · simp
            · have hm_lt := (mem_polyDegreeLt_iff_natDegree_lt hm0).mp hm
              refine (mem_polyDegreeLt_iff_natDegree_lt (mul_ne_zero hD'0 hm0)).mpr ?_
              rw [Polynomial.natDegree_mul hD'0 hm0]; omega
          have h2 : (2 : (ZMod 2)[X]) = 0 := by
            rw [← Polynomial.C_ofNat, ← map_zero Polynomial.C]
            exact congrArg Polynomial.C (by decide : (2 : ZMod 2) = 0)
          rw [show t₁₀ + D' * m = t₁₀ - D' * m from by
            calc t₁₀ + D' * m = t₁₀ - D' * m + 2 * (D' * m) := by ring
              _ = t₁₀ - D' * m := by rw [h2, zero_mul, add_zero]]
          exact sub_mem_polyDegreeLt ht₁₀_lt hDm_lt
        · intro m₁ _ m₂ _ heq; exact mul_left_cancel₀ hD'0 (add_left_cancel heq)
        · intro t₁ ht₁; obtain ⟨ht₁_lt, ht₁_dvd⟩ := Finset.mem_filter.mp ht₁
          refine ⟨(t₁ - t₁₀) /ₘ D', ?_, by rw [mul_divByMonic_self hD'0 ht₁_dvd]; ring⟩
          set diff := t₁ - t₁₀
          rcases eq_or_ne (diff /ₘ D') 0 with hm0 | hm0
          · rw [hm0]; exact zero_mem_polyDegreeLt M.natDegree
          · have hdiff0 : diff ≠ 0 := fun h0 ↦ hm0 (by rw [h0, Polynomial.zero_divByMonic])
            have := (mem_polyDegreeLt_iff_natDegree_lt hdiff0).mp
              (sub_mem_polyDegreeLt ht₁_lt ht₁₀_lt)
            have := (Polynomial.natDegree_mul hD'0 hm0).symm.trans
              (congrArg Polynomial.natDegree (mul_divByMonic_self hD'0 ht₁_dvd))
            exact (mem_polyDegreeLt_iff_natDegree_lt hm0).mpr (by omega)
      have hexp_le : M.natDegree ≤ q₂.natDegree + D.natDegree - s.natDegree := by
        have hd1 := Polynomial.natDegree_mul hD0 hQ₁0; rw [hq₁_eq] at hd1
        have hd2 := Polynomial.natDegree_mul hG0 hD'0; rw [hD_eq] at hd2
        have hd3 := Polynomial.natDegree_mul (mul_ne_zero hQ₁0 hS₁0) hT0
        rw [hq₂_eq, Polynomial.natDegree_mul hQ₁0 hS₁0, ← hT_eq,
          Polynomial.natDegree_mul hG0 hT'0] at hd3
        have hd4 := Polynomial.natDegree_mul hD0 hS₁0; rw [hs_eq] at hd4; omega
      have hs_le_sum : s.natDegree ≤ q₂.natDegree + D.natDegree := by
        have hd3 : q₂.natDegree = (Q₁.natDegree + S₁.natDegree) + T.natDegree := by
          rw [← hq₂_eq, Polynomial.natDegree_mul (mul_ne_zero hQ₁0 hS₁0) hT0,
            Polynomial.natDegree_mul hQ₁0 hS₁0]
        have hd4 : s.natDegree = D.natDegree + S₁.natDegree := by
          rw [← hs_eq, Polynomial.natDegree_mul hD0 hS₁0]
        omega
      calc ∑ t₁ ∈ U₁, ∑ t₂ ∈ U₂, (if P t₁ t₂ then (1 : ℝ) else 0)
          ≤ ∑ t₁ ∈ U₁, (if D' ∣ t₁ - t₁₀ then (1 : ℝ) else 0) := Finset.sum_le_sum hinner_le
        _ ≤ ∑ t₁ ∈ polyDegreeLt q₁.natDegree, (if D' ∣ t₁ - t₁₀ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              split_ifs <;> norm_num
        _ = (2 : ℝ) ^ M.natDegree := by
            rw [← Finset.sum_filter, Finset.sum_const, hcard_mul, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ (q₂.natDegree + D.natDegree - s.natDegree) :=
            pow_le_pow_right₀ (by norm_num) hexp_le
        _ = (2 : ℝ) ^ q₂.natDegree * ((2 : ℝ) ^ D.natDegree / (2 : ℝ) ^ s.natDegree) := by
            have hpow : (2 : ℝ) ^ (q₂.natDegree + D.natDegree - s.natDegree) *
                (2 : ℝ) ^ s.natDegree = (2 : ℝ) ^ q₂.natDegree * (2 : ℝ) ^ D.natDegree := by
              rw [← pow_add, Nat.sub_add_cancel hs_le_sum, pow_add]
            field_simp; linarith
    · push Not at hex
      rw [Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦
        ite_eq_right (hex t₁ ht₁ t₂ ht₂)]
      positivity
  · rw [ite_eq_right hq₂_dvd]
    have hzero : ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
        ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          (if q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦
        ite_eq_right fun hdiv ↦ ?_
      apply hq₂_dvd
      refine (Finset.mem_filter.mp ht₂).2.dvd_of_dvd_mul_left ?_
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨q₁ * s * k - t₁ * s + u * q₁, ?_⟩
      calc t₂ * (s * q₁)
          = ((t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂)) - q₂ * (t₁ * s - u * q₁) := by ring
        _ = (q₁ * q₂ * s) * k - q₂ * (t₁ * s - u * q₁) := by rw [hk]
        _ = q₂ * (q₁ * s * k - t₁ * s + u * q₁) := by ring
    exact hzero.le

private theorem sum_torusConv_abs_le {B₁ B₂ X Y : ℕ} {C₁ C₂ : ℝ}
    {a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ}
    (ha : InFourierClass B₁ X C₁ a) (hb : InFourierClass B₂ Y C₂ b)
    {s u : (ZMod 2)[X]} (hs : s ≠ 0) (hsq_s : Squarefree s) (hucop : IsCoprime s u)
    [DecidablePred (Squarefree : (ZMod 2)[X] → Prop)] :
    |fourierConv X Y a b u s| ≤
      C₁ * C₂ * ((Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) / (2 : ℝ) ^ s.natDegree) *
        ∑ q₁ ∈ (polyDegreeLt (X + 1)).filter Squarefree,
          (Polynomial.polyDivisorCount q₁ : ℝ) ^ (B₁ + B₂ + 1) *
            ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ q₁.natDegree) := by
  classical
  have hC₁ : 0 ≤ C₁ := inFourierClass_const_nonneg ha
  have hC₂ : 0 ≤ C₂ := inFourierClass_const_nonneg hb
  rw [fourierConv_def]
  let P : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → Prop :=
    fun q₁ q₂ t₁ t₂ ↦ q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂)
  have htri : |∑ q₁ ∈ polyDegreeLt (X + 1), ∑ q₂ ∈ polyDegreeLt (Y + 1),
      ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
        ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| ≤
      ∑ q₁ ∈ polyDegreeLt (X + 1), ∑ q₂ ∈ polyDegreeLt (Y + 1),
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)))
  have hsub₁ : (polyDegreeLt (X + 1)).filter Squarefree ⊆ polyDegreeLt (X + 1) :=
    Finset.filter_subset _ _
  have hq₁_zero : ∀ q₁ ∈ polyDegreeLt (X + 1), q₁ ∉ (polyDegreeLt (X + 1)).filter Squarefree →
      ∑ q₂ ∈ polyDegreeLt (Y + 1),
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| = 0 := by
    intro q₁ _ hnot
    rcases eq_or_ne q₁ 0 with rfl | hq₁0
    · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
    · have hbad : ¬ Squarefree q₁ ∨ X < q₁.natDegree := by
        rw [Finset.mem_filter, mem_polyDegreeLt_iff_natDegree_lt hq₁0, not_and_or, not_lt] at hnot
        exact hnot.symm.imp_right (by omega)
      refine Finset.sum_eq_zero fun q₂ _ ↦ Finset.sum_eq_zero fun t₁ ht₁ ↦
        Finset.sum_eq_zero fun t₂ _ ↦ ?_
      rw [(((inFourierClass_iff B₁ X C₁ a).mp ha) hq₁0 ht₁).1 hbad, zero_mul]
      split_ifs <;> simp
  rw [← Finset.sum_subset hsub₁ hq₁_zero] at htri
  refine htri.trans ((Finset.sum_le_sum fun q₁ hq₁ ↦ ?_).trans
    (Finset.mul_sum _ _ _).ge)
  · obtain ⟨hq₁_lt, hsq_q₁⟩ := Finset.mem_filter.mp hq₁
    have hq₁0 : q₁ ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ hsq_q₁)
    let S₂ := ((polyDegreeLt (Y + 1)).filter Squarefree).filter (· ∣ s * q₁)
    have hsub₂ : S₂ ⊆ polyDegreeLt (Y + 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hq₂_zero : ∀ q₂ ∈ polyDegreeLt (Y + 1), q₂ ∉ S₂ →
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| = 0 := by
      intro q₂ _ hnot
      rcases eq_or_ne q₂ 0 with rfl | hq₂0
      · simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
      · by_cases hbad : ¬ Squarefree q₂ ∨ Y < q₂.natDegree
        · refine Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦ ?_
          rw [(((inFourierClass_iff B₂ Y C₂ b).mp hb) hq₂0 ht₂).1 hbad, mul_zero]
          split_ifs <;> simp
        · push Not at hbad
          have hndvd : ¬ q₂ ∣ s * q₁ := fun hdvd ↦ hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨(mem_polyDegreeLt_iff_natDegree_lt hq₂0).mpr (by omega), hbad.1⟩, hdvd⟩)
          have hfib0 := card_torus_conv_fiber_le (u := u) hs hsq_s hucop hq₁0 hq₂0
          rw [ite_eq_right hndvd] at hfib0
          have hfib_eq0 : ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
              ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
                (if P q₁ q₂ t₁ t₂ then (1 : ℝ) else 0) = 0 :=
            le_antisymm hfib0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
              split_ifs <;> norm_num)
          refine Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun t₂ _ ↦ ?_
          by_cases hP : P q₁ q₂ t₁ t₂
          · exfalso
            have h1le : (1 : ℝ) ≤ ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
                ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
                  (if P q₁ q₂ t₁ t₂ then (1 : ℝ) else 0) := by
              have hinner : (1 : ℝ) ≤ ∑ t₂' ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
                  (if P q₁ q₂ t₁ t₂' then (1 : ℝ) else 0) :=
                (ite_eq_left hP).symm.trans_le (Finset.single_le_sum
                  (f := fun t₂' ↦ if P q₁ q₂ t₁ t₂' then (1 : ℝ) else 0)
                  (fun _ _ ↦ by split_ifs <;> norm_num) ‹_›)
              exact hinner.trans (Finset.single_le_sum
                (f := fun t₁' ↦ ∑ t₂' ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
                  if P q₁ q₂ t₁' t₂' then (1 : ℝ) else 0)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) ‹_›)
            linarith
          · simp [hP]
    rw [← Finset.sum_subset hsub₂ hq₂_zero]
    have hq₂_bound : ∀ q₂ ∈ S₂,
        ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| ≤
          (C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) *
            (C₂ * (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ *
              ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree)) := by
      intro q₂ hq₂
      obtain ⟨hq₂_filt, hq₂_dvd⟩ := Finset.mem_filter.mp hq₂
      have hsq_q₂ := (Finset.mem_filter.mp hq₂_filt).2
      have hq₂0 : q₂ ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ hsq_q₂)
      have hterm : ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0| ≤
          ((C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) *
            (C₂ * (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ / (2 : ℝ) ^ q₂.natDegree)) *
          ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
            ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
              (if P q₁ q₂ t₁ t₂ then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t₁ ht₁ ↦ Finset.sum_le_sum fun t₂ ht₂ ↦ ?_
        split_ifs with hP
        · rw [abs_mul, mul_one]
          exact mul_le_mul ((((inFourierClass_iff B₁ X C₁ a).mp ha) hq₁0 ht₁).2)
            ((((inFourierClass_iff B₂ Y C₂ b).mp hb) hq₂0 ht₂).2) (abs_nonneg _) (by positivity)
        · simp
      have hfib := card_torus_conv_fiber_le (u := u) hs hsq_s hucop hq₁0 hq₂0
      rw [ite_eq_left hq₂_dvd] at hfib
      calc ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
            ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
              |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0|
          ≤ ((C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) *
              (C₂ * (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ / (2 : ℝ) ^ q₂.natDegree)) *
              ((2 : ℝ) ^ q₂.natDegree *
                ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree)) :=
            hterm.trans (mul_le_mul_of_nonneg_left hfib (by positivity))
        _ = (C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) *
              (C₂ * (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ *
                ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree /
                  (2 : ℝ) ^ s.natDegree)) := by
            have h2ne : (2 : ℝ) ^ q₂.natDegree ≠ 0 := by positivity
            field_simp [h2ne]
    have hS₂_sub : S₂ ⊆ Polynomial.monicDivisors (s * q₁) := by
      intro q₂ hq₂
      obtain ⟨hq₂_filt, hq₂_dvd⟩ := Finset.mem_filter.mp hq₂
      have hq₂0 : q₂ ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ (Finset.mem_filter.mp hq₂_filt).2)
      exact Polynomial.mem_monicDivisors_iff.mpr
        ⟨mul_ne_zero hs hq₁0, monic_of_ne_zero hq₂0, hq₂_dvd⟩
    have hτ_prod : (Polynomial.polyDivisorCount (s * q₁) : ℝ) ≤
        (Polynomial.polyDivisorCount s : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ) := by
      exact_mod_cast polyDivisorCount_mul_le s q₁
    have hS₂_card : (S₂.card : ℝ) ≤
        (Polynomial.polyDivisorCount s : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ) := by
      have h1 : (S₂.card : ℝ) ≤ (Polynomial.polyDivisorCount (s * q₁) : ℝ) := by
        rw [Polynomial.polyDivisorCount_def]
        exact Nat.cast_le.mpr (Finset.card_le_card hS₂_sub)
      exact h1.trans hτ_prod
    have hq₂_sum : ∑ q₂ ∈ S₂, (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ ≤
        (Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) *
          (Polynomial.polyDivisorCount q₁ : ℝ) ^ (B₂ + 1) := by
      set Mτ : ℝ := (Polynomial.polyDivisorCount s : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ)
      calc ∑ q₂ ∈ S₂, (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂
          ≤ ∑ _q₂ ∈ S₂, Mτ ^ B₂ := by
            refine Finset.sum_le_sum fun q₂ hq₂ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ B₂
            have h1 : (Polynomial.polyDivisorCount q₂ : ℝ) ≤
                (Polynomial.polyDivisorCount (s * q₁) : ℝ) := by
              rw [Polynomial.polyDivisorCount_def, Polynomial.polyDivisorCount_def]
              refine Nat.cast_le.mpr (Finset.card_le_card fun d hd ↦ ?_)
              exact Polynomial.mem_monicDivisors_iff.mpr ⟨mul_ne_zero hs hq₁0,
                (Polynomial.mem_monicDivisors_iff.mp hd).2.1,
                dvd_trans (Polynomial.mem_monicDivisors_iff.mp hd).2.2
                  (Finset.mem_filter.mp hq₂).2⟩
            exact h1.trans hτ_prod
        _ = (S₂.card : ℝ) * Mτ ^ B₂ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Mτ * Mτ ^ B₂ := mul_le_mul_of_nonneg_right hS₂_card (by positivity)
        _ = (Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) *
              (Polynomial.polyDivisorCount q₁ : ℝ) ^ (B₂ + 1) := by dsimp only [Mτ]; ring
    calc ∑ q₂ ∈ S₂, ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
          ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
            |if P q₁ q₂ t₁ t₂ then a t₁ q₁ * b t₂ q₂ else 0|
        ≤ ∑ q₂ ∈ S₂,
            (C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) *
              (C₂ * (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ *
                ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree)) :=
          Finset.sum_le_sum hq₂_bound
      _ = (C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) * C₂ *
            ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree) *
              ∑ q₂ ∈ S₂, (Polynomial.polyDivisorCount q₂ : ℝ) ^ B₂ :=
          (Finset.sum_congr rfl fun _ _ ↦ by ring).trans (Finset.mul_sum _ _ _).symm
      _ ≤ (C₁ * (Polynomial.polyDivisorCount q₁ : ℝ) ^ B₁ / (2 : ℝ) ^ q₁.natDegree) * C₂ *
            ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree / (2 : ℝ) ^ s.natDegree) *
              ((Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) *
                (Polynomial.polyDivisorCount q₁ : ℝ) ^ (B₂ + 1)) :=
          mul_le_mul_of_nonneg_left hq₂_sum (by positivity)
      _ = C₁ * C₂ *
            ((Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) / (2 : ℝ) ^ s.natDegree) *
              ((Polynomial.polyDivisorCount q₁ : ℝ) ^ (B₁ + B₂ + 1) *
                ((2 : ℝ) ^ (EuclideanDomain.gcd q₁ s).natDegree /
                  (2 : ℝ) ^ q₁.natDegree)) := by
          rw [show B₁ + B₂ + 1 = B₁ + (B₂ + 1) by omega, pow_add]; ring

private theorem sum_squarefree_polyDivisorCount_gcd_le (B X : ℕ) {s : (ZMod 2)[X]}
    (hs : s ≠ 0) (hsq_s : Squarefree s) [DecidablePred (Squarefree : (ZMod 2)[X] → Prop)] :
    ∑ h ∈ (polyDegreeLt (X + 1)).filter Squarefree,
      (Polynomial.polyDivisorCount h : ℝ) ^ B *
        ((2 : ℝ) ^ (EuclideanDomain.gcd h s).natDegree / (2 : ℝ) ^ h.natDegree) ≤
      (Polynomial.polyDivisorCount s : ℝ) ^ (B + 1) *
        ((∏ n ∈ Finset.Icc 1 (2 ^ B), (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n)) *
          ((X + 1 : ℝ) ^ (2 ^ B))) := by
  classical
  let w : (ZMod 2)[X] → ℝ := fun h ↦
    (Polynomial.polyDivisorCount h : ℝ) ^ B *
      ((2 : ℝ) ^ (EuclideanDomain.gcd h s).natDegree / (2 : ℝ) ^ h.natDegree)
  have hw1 : w 1 = 1 := by
    have hg1 : EuclideanDomain.gcd (1 : (ZMod 2)[X]) s = 1 :=
      isUnit_iff_eq_one.mp (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_left 1 s))
    simp [w, hg1]
  have hw_mul : ∀ {a b : (ZMod 2)[X]}, a ≠ 0 → b ≠ 0 → IsCoprime a b → w (a * b) = w a * w b := by
    intro a b ha hb hab; dsimp only [w]
    rw [Polynomial.polyDivisorCount_mul_of_isCoprime hab, gcd_mul_of_isCoprime ha hb hab,
      Polynomial.natDegree_mul ha hb,
      Polynomial.natDegree_mul (fun h0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
        (fun h0 ↦ hb (EuclideanDomain.gcd_eq_zero_iff.mp h0).1), pow_add, pow_add]
    push_cast; ring
  have hsub : (polyDegreeLt (X + 1)).filter Squarefree ⊆
      (primesLt (X + 1)).powerset.image (fun T : Finset (ZMod 2)[X] ↦ ∏ r ∈ T, r) := by
    intro h hh; obtain ⟨hh_lt, hsq_h⟩ := Finset.mem_filter.mp hh
    have hh0 : h ≠ 0 := fun h0 ↦ not_squarefree_zero (h0 ▸ hsq_h)
    refine Finset.mem_image.mpr ⟨(Polynomial.monicDivisors h).filter Irreducible,
      Finset.mem_powerset.mpr fun r hr ↦ ?_, prod_irreducible_monicDivisors_eq hh0 hsq_h⟩
    obtain ⟨hdr, hri⟩ := Finset.mem_filter.mp hr
    exact mem_primesLt.mpr ⟨dvd_mem_polyDegreeLt_of_mem hh0 hh_lt
      (Polynomial.mem_monicDivisors_iff.mp hdr).2.2, hri⟩
  have hsum_le : ∑ h ∈ (polyDegreeLt (X + 1)).filter Squarefree, w h ≤
      ∏ r ∈ primesLt (X + 1), (1 + w r) := by
    calc ∑ h ∈ (polyDegreeLt (X + 1)).filter Squarefree, w h
        ≤ ∑ h ∈ (primesLt (X + 1)).powerset.image (fun T : Finset (ZMod 2)[X] ↦ ∏ r ∈ T, r), w h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by dsimp only [w]; positivity
      _ = ∑ T ∈ (primesLt (X + 1)).powerset, w (∏ r ∈ T, r) :=
          Finset.sum_image (injOn_prod_primesLt (X + 1))
      _ = ∑ T ∈ (primesLt (X + 1)).powerset, ∏ r ∈ T, w r := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_; revert hT
          induction T using Finset.induction with
          | empty => intro _; simp [hw1]
          | insert p T hp ih =>
            intro hT; have hT_sub := Finset.mem_powerset.mp hT
            have hT' : T ⊆ primesLt (X + 1) := fun r hr ↦ hT_sub (Finset.mem_insert_of_mem hr)
            have hpi := (mem_primesLt.mp (hT_sub (Finset.mem_insert_self p T))).2
            have hprod0 : ∏ r ∈ T, r ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun r hr ↦ (mem_primesLt.mp (hT' hr)).2.ne_zero
            have hcop : IsCoprime p (∏ r ∈ T, r) := by
              refine Finset.prod_induction _ (fun q ↦ IsCoprime p q)
                (fun _ _ h₁ h₂ ↦ h₁.mul_right h₂) isCoprime_one_right fun r hr ↦ ?_
              have hri := (mem_primesLt.mp (hT' hr)).2
              exact isCoprime_of_irreducible_not_dvd hri fun hrp ↦ by
                obtain ⟨c, hc⟩ := hrp
                rcases hpi.isUnit_or_isUnit hc with hur | huc
                · exact hri.not_isUnit hur
                · obtain rfl : c = 1 := isUnit_iff_eq_one.mp huc
                  rw [mul_one] at hc; exact hp (hc ▸ hr)
            rw [Finset.prod_insert hp, Finset.prod_insert hp, hw_mul hpi.ne_zero hprod0 hcop,
              ih (Finset.mem_powerset.mpr hT')]
      _ = ∏ r ∈ primesLt (X + 1), (1 + w r) := (Finset.prod_one_add _).symm
  rw [← Finset.prod_filter_mul_prod_filter_not (primesLt (X + 1)) (· ∣ s)] at hsum_le
  have hpart1 : ∏ r ∈ (primesLt (X + 1)).filter (· ∣ s), (1 + w r) ≤
      (Polynomial.polyDivisorCount s : ℝ) ^ (B + 1) := by
    have hfac : ∀ r ∈ (primesLt (X + 1)).filter (· ∣ s), 1 + w r ≤ (2 : ℝ) ^ (B + 1) := by
      intro r hr; obtain ⟨hrp, hrs⟩ := Finset.mem_filter.mp hr
      have hri := (mem_primesLt.mp hrp).2
      have hτr : Polynomial.polyDivisorCount r = 2 := by
        simpa using Polynomial.polyDivisorCount_prime_pow hri 1
      have hgcd : EuclideanDomain.gcd r s = r :=
        eq_of_associated (associated_of_dvd_dvd (EuclideanDomain.gcd_dvd_left r s)
          (EuclideanDomain.dvd_gcd dvd_rfl hrs))
      have hdiv2 : (2 : ℝ) ^ r.natDegree / (2 : ℝ) ^ r.natDegree = 1 := div_self (by positivity)
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
      dsimp only [w]; rw [hgcd, hτr, hdiv2]; push_cast; rw [mul_one, pow_succ']; linarith
    have hsub_s :
        (primesLt (X + 1)).filter (· ∣ s) ⊆ (Polynomial.monicDivisors s).filter Irreducible := by
      intro r hr; obtain ⟨hrp, hrs⟩ := Finset.mem_filter.mp hr
      have hri := (mem_primesLt.mp hrp).2
      exact Finset.mem_filter.mpr
        ⟨Polynomial.mem_monicDivisors_iff.mpr ⟨hs, monic_of_ne_zero hri.ne_zero, hrs⟩, hri⟩
    calc ∏ r ∈ (primesLt (X + 1)).filter (· ∣ s), (1 + w r)
        ≤ ∏ _r ∈ (primesLt (X + 1)).filter (· ∣ s), (2 : ℝ) ^ (B + 1) :=
          prod_le_prod_real _ _ _ (fun _ _ ↦ by positivity) hfac
      _ = ((2 : ℝ) ^ (B + 1)) ^ ((primesLt (X + 1)).filter (· ∣ s)).card := by
          rw [Finset.prod_const]
      _ ≤ ((2 : ℝ) ^ (B + 1)) ^ ((Polynomial.monicDivisors s).filter Irreducible).card :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Finset.card_le_card hsub_s)
      _ = ((2 : ℝ) ^ ((Polynomial.monicDivisors s).filter Irreducible).card) ^ (B + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
      _ = (Polynomial.polyDivisorCount s : ℝ) ^ (B + 1) := by
          rw [polyDivisorCount_squarefree_eq_two_pow hs hsq_s]
  have hpart2_rew : ∏ r ∈ (primesLt (X + 1)).filter (fun r ↦ ¬ r ∣ s), (1 + w r) ≤
      ∏ r ∈ primesLt (X + 1), (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ r.natDegree) := by
    have heq : ∏ r ∈ (primesLt (X + 1)).filter (fun r ↦ ¬ r ∣ s), (1 + w r) =
        ∏ r ∈ (primesLt (X + 1)).filter (fun r ↦ ¬ r ∣ s),
          (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ r.natDegree) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      obtain ⟨hrp, hndvd⟩ := Finset.mem_filter.mp hr
      have hri := (mem_primesLt.mp hrp).2
      have hτr : Polynomial.polyDivisorCount r = 2 := by
        simpa using Polynomial.polyDivisorCount_prime_pow hri 1
      have hcop : IsCoprime r s := (isCoprime_of_irreducible_not_dvd hri hndvd).symm
      have hgcd : EuclideanDomain.gcd r s = 1 :=
        isUnit_iff_eq_one.mp (hcop.isUnit_of_dvd'
          (EuclideanDomain.gcd_dvd_left r s) (EuclideanDomain.gcd_dvd_right r s))
      dsimp only [w]; rw [hgcd, hτr, Polynomial.natDegree_one, pow_zero]; push_cast; ring
    rw [heq]
    exact prod_le_prod_of_subset_one_le_real (Finset.filter_subset _ _) _ fun _ _ ↦
      le_add_of_nonneg_right (by positivity)
  have hfiber : ∏ r ∈ primesLt (X + 1), (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ r.natDegree) =
      ∏ n ∈ Finset.Icc 1 X,
        (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
          ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card := by
    have hmaps : ∀ r ∈ primesLt (X + 1), r.natDegree ∈ Finset.Icc 1 X := by
      intro r hr; obtain ⟨hr_lt, hri⟩ := mem_primesLt.mp hr
      have hdeg := (mem_polyDegreeLt_iff_natDegree_lt hri.ne_zero).mp hr_lt
      exact Finset.mem_Icc.mpr ⟨hri.natDegree_pos, Nat.lt_succ_iff.mp hdeg⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_eq_pow_card]; intro r hr; rw [(Finset.mem_filter.mp hr).2]
  set K : ℕ := 2 ^ B
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 (min X K) ∪ Finset.Icc (K + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min X K)) (Finset.Icc (K + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hcard_le_div : ∀ n ∈ Finset.Icc 1 X,
      (((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := by
    intro n hn; have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsub_n : (primesLt (X + 1)).filter (fun r ↦ r.natDegree = n) ⊆
        (polyDegreeLt (n + 1)).filter (fun r ↦ Irreducible r ∧ r.natDegree = n) := by
      intro r hr; obtain ⟨hrp, hdeg⟩ := Finset.mem_filter.mp hr
      have hri := (mem_primesLt.mp hrp).2
      exact Finset.mem_filter.mpr
        ⟨(mem_polyDegreeLt_iff_natDegree_lt hri.ne_zero).mpr (by omega), hri, hdeg⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub_n)).trans
      (card_irreducible_natDegree_le_div hn1)
  have hlow : ∏ n ∈ Finset.Icc 1 (min X K),
      (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
        ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card ≤
      ∏ n ∈ Finset.Icc 1 K, (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n) := by
    calc ∏ n ∈ Finset.Icc 1 (min X K),
          (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
            ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card
        ≤ ∏ n ∈ Finset.Icc 1 (min X K), (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n) := by
          refine prod_le_prod_real _ _ _ (fun _ _ ↦ pow_nonneg (by positivity) _) fun n hn ↦ ?_
          have hnX : n ∈ Finset.Icc 1 X := by simp only [Finset.mem_Icc] at hn ⊢; omega
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnX).1
          have hcard_nat : ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card ≤ 2 ^ n := by
            have hle := hcard_le_div n hnX
            have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have h1 : (((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card : ℝ) * (n : ℝ) ≤
                (2 : ℝ) ^ n := (le_div_iff₀ hpos).mp hle
            have h2 : (((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card : ℝ) ≤
                (2 : ℝ) ^ n := by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
            exact_mod_cast h2
          exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard_nat
      _ ≤ ∏ n ∈ Finset.Icc 1 K, (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n) :=
          prod_le_prod_of_subset_one_le_real
            (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) _ fun n _ ↦
            one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hhigh : ∏ n ∈ Finset.Icc (K + 1) X,
      (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
        ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card ≤
      (X + 1 : ℝ) ^ K := by
    have hterm_exp : ∀ n ∈ Finset.Icc (K + 1) X,
        (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
          ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card ≤
        Real.exp ((K : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) := by
      intro n hn
      have hnX : n ∈ Finset.Icc 1 X := by simp only [Finset.mem_Icc] at hn ⊢; omega
      have hn2 : 2 ≤ n := by simp only [Finset.mem_Icc] at hn; omega
      have h1le : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n := le_add_of_nonneg_right (by positivity)
      have hexp1 : 1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n ≤ Real.exp ((2 : ℝ) ^ B / (2 : ℝ) ^ n) := by
        linarith [Real.add_one_le_exp ((2 : ℝ) ^ B / (2 : ℝ) ^ n)]
      have hlog_step : 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        have hsub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (- (1 / (n : ℝ))) := by
          have h := Real.add_one_le_exp (- (1 / (n : ℝ)))
          have heq : - (1 / (n : ℝ)) + 1 = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [hnm1_eq]; field_simp [hn_pos.ne']; ring
          rwa [heq] at h
        have hlog := Real.log_le_log (div_pos hnm1_pos hn_pos) hsub
        rw [Real.log_div hnm1_pos.ne' hn_pos.ne', Real.log_exp] at hlog; linarith
      calc (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
              ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card
          = (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
              (((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card : ℝ) :=
            (Real.rpow_natCast _ _).symm
        _ ≤ (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ ((2 : ℝ) ^ n / (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1le (hcard_le_div n hnX)
        _ ≤ (Real.exp ((2 : ℝ) ^ B / (2 : ℝ) ^ n)) ^ ((2 : ℝ) ^ n / (n : ℝ)) :=
            Real.rpow_le_rpow (zero_le_one.trans h1le) hexp1 (by positivity)
        _ = Real.exp (((2 : ℝ) ^ B / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n / (n : ℝ))) :=
            (Real.exp_mul _ _).symm
        _ = Real.exp ((K : ℝ) * (1 / (n : ℝ))) := by
            congr 1; dsimp only [K]; push_cast
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2ne]
        _ ≤ Real.exp ((K : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_step (Nat.cast_nonneg K))
    by_cases hKX : K + 1 ≤ X
    · have htel : ∑ n ∈ Finset.Icc (K + 1) X,
          (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
          Real.log (X : ℝ) - Real.log (K : ℝ) := by
        suffices hgen : ∀ N, K + 1 ≤ N →
            ∑ n ∈ Finset.Icc (K + 1) N,
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
              Real.log (N : ℝ) - Real.log (K : ℝ) from hgen X hKX
        intro N hKN
        induction N, hKN using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIcc : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          exact sub_add_sub_cancel _ _ _
      calc ∏ n ∈ Finset.Icc (K + 1) X,
              (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
                ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card
          ≤ ∏ n ∈ Finset.Icc (K + 1) X,
              Real.exp ((K : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) :=
            prod_le_prod_real _ _ _ (fun _ _ ↦ pow_nonneg (by positivity) _) hterm_exp
        _ = Real.exp (∑ n ∈ Finset.Icc (K + 1) X,
              (K : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp ((K : ℝ) * (Real.log (X : ℝ) - Real.log (K : ℝ))) := by
            rw [← Finset.mul_sum, htel]
        _ ≤ Real.exp ((K : ℝ) * Real.log (X + 1 : ℝ)) := by
            refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
            have hlogK : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
            have hlogX : Real.log (X : ℝ) ≤ Real.log (X + 1 : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
            linarith
        _ = (X + 1 : ℝ) ^ K := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    · have hemp : Finset.Icc (K + 1) X = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty]
      exact one_le_pow₀ (by linarith [show (0 : ℝ) ≤ (X : ℝ) by positivity])
  have hpart2 : ∏ r ∈ (primesLt (X + 1)).filter (fun r ↦ ¬ r ∣ s), (1 + w r) ≤
      (∏ n ∈ Finset.Icc 1 K, (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n)) *
        (X + 1 : ℝ) ^ K := by
    calc ∏ r ∈ (primesLt (X + 1)).filter (fun r ↦ ¬ r ∣ s), (1 + w r)
        ≤ ∏ n ∈ Finset.Icc 1 X,
            (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
              ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card :=
          hpart2_rew.trans_eq hfiber
      _ = (∏ n ∈ Finset.Icc 1 (min X K),
            (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
              ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card) *
          (∏ n ∈ Finset.Icc (K + 1) X,
            (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^
              ((primesLt (X + 1)).filter (fun r ↦ r.natDegree = n)).card) := by
          rw [hsplit, Finset.prod_union hdisj]
      _ ≤ (∏ n ∈ Finset.Icc 1 K, (1 + (2 : ℝ) ^ B / (2 : ℝ) ^ n) ^ (2 ^ n)) *
            (X + 1 : ℝ) ^ K :=
          mul_le_mul hlow hhigh (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
  exact hsum_le.trans (mul_le_mul hpart1 hpart2 (Finset.prod_nonneg fun _ _ ↦ by positivity)
    (by positivity))

/-- Lemma `\label{original_4_2}`: if $F \in \mathcal{C}_{B_1}(X)$ and $G \in \mathcal{C}_{B_2}(Y)$,
then their convolution product lies in
$C_0(B_1, B_2) (X + 1)^{k_0(B_1, B_2)} \mathcal{C}_{B_1 + 2 B_2 + 3}(X + Y)$. -/
theorem fourierConv_inFourierClass {B₁ B₂ X Y : ℕ} {C₁ C₂ : ℝ}
    {a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ}
    (ha : InFourierClass B₁ X C₁ a) (hb : InFourierClass B₂ Y C₂ b) :
    InFourierClass (B₁ + 2 * B₂ + 3) (X + Y)
      (C₁ * C₂ * fourierConvConst B₁ B₂ * ((X + 1 : ℝ) ^ (fourierConvExp B₁ B₂)))
      (fourierConv X Y a b) := by
  classical
  intro s u hs hu
  refine ⟨fun hnsupp ↦ fourierConv_eq_zero_of_not_support ha hb hs hu hnsupp, ?_⟩
  have hC₁ := inFourierClass_const_nonneg ha; have hC₂ := inFourierClass_const_nonneg hb
  by_cases hsq_s : Squarefree s
  · have h1 := sum_torusConv_abs_le ha hb (u := u) hs hsq_s (Finset.mem_filter.mp hu).2
    have h2 := sum_squarefree_polyDivisorCount_gcd_le (B₁ + B₂ + 1) X hs hsq_s
    calc |fourierConv X Y a b u s|
        ≤ C₁ * C₂ * ((Polynomial.polyDivisorCount s : ℝ) ^ (B₂ + 1) / (2 : ℝ) ^ s.natDegree) *
            ((Polynomial.polyDivisorCount s : ℝ) ^ ((B₁ + B₂ + 1) + 1) *
              (fourierConvConst B₁ B₂ * ((X + 1 : ℝ) ^ (fourierConvExp B₁ B₂)))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (C₁ * C₂ * fourierConvConst B₁ B₂ * ((X + 1 : ℝ) ^ (fourierConvExp B₁ B₂))) *
            (Polynomial.polyDivisorCount s : ℝ) ^ (B₁ + 2 * B₂ + 3) / (2 : ℝ) ^ s.natDegree := by
          rw [show B₁ + 2 * B₂ + 3 = (B₂ + 1) + ((B₁ + B₂ + 1) + 1) by omega, pow_add]; ring
  · rw [fourierConv_eq_zero_of_not_support ha hb hs hu (Or.inl hsq_s), abs_zero]
    have hpos := (fourierConvConst_pos B₁ B₂).le; positivity

private theorem betaTrunc_eq_zero_of_zero_or {R Q : ℕ} (h : R = 0 ∨ Q = 0)
    (u s : (ZMod 2)[X]) : betaTrunc R Q u s = 0 := by
  classical
  rw [betaTrunc_def]
  rcases h with rfl | rfl
  · refine Finset.sum_eq_zero fun q₁ hq₁ ↦ ?_
    obtain rfl : q₁ = 0 := by
      by_contra h0; exact absurd ((mem_polyDegreeLt_iff_natDegree_lt h0).mp hq₁) (by omega)
    simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
  · refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
    obtain rfl : q₂ = 0 := by
      by_contra h0; exact absurd ((mem_polyDegreeLt_iff_natDegree_lt h0).mp hq₂) (by omega)
    simp [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]

private theorem betaTrunc_eq_fourierConv {R Q : ℕ} (hR : 1 ≤ R) (hQ : 1 ≤ Q) :
    let a : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun t₁ q₁ ↦
      if q₁ ∈ polyDegreeLt R then alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁) else 0
    let b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun _ q₂ ↦
      if q₂ ∈ polyDegreeLt Q then alphaPrimeCoeff q₂ else 0
    InFourierClass 2 (R - 1) 1 a ∧ InFourierClass 2 (Q - 1) 1 b ∧
      fourierConv (R - 1) (Q - 1) a b = betaTrunc R Q := by
  classical
  refine ⟨fun {q _} hq _ ↦ ⟨fun hns ↦ ?_, ?_⟩, fun {q _} hq _ ↦ ⟨fun hns ↦ ?_, ?_⟩, ?_⟩
  · dsimp only
    rcases hns with hnsq | hdeg
    · split_ifs <;> simp [alphaCoeff_of_not_squarefree hnsq]
    · have hnot : q ∉ polyDegreeLt R := by rw [mem_polyDegreeLt_iff_natDegree_lt hq]; omega
      simp only [hnot, ↓reduceIte]
  · dsimp only
    split_ifs
    · rw [abs_mul, abs_addCharInf, mul_one, one_mul]; exact abs_alphaCoeff_le q
    · rw [abs_zero]; positivity
  · dsimp only
    rcases hns with hnsq | hdeg
    · split_ifs <;> simp [alphaPrimeCoeff_of_not_squarefree hnsq]
    · have hnot : q ∉ polyDegreeLt Q := by rw [mem_polyDegreeLt_iff_natDegree_lt hq]; omega
      simp only [hnot, ↓reduceIte]
  · dsimp only
    split_ifs
    · rw [one_mul]; exact abs_alphaPrimeCoeff_le q
    · rw [abs_zero]; positivity
  · ext u s
    rw [fourierConv_def, betaTrunc_def, show R - 1 + 1 = R by omega, show Q - 1 + 1 = Q by omega]
    exact Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ hq₂ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [hq₁, hq₂, ↓reduceIte]

/-- Support vanishing of $\beta^{\mathrm{trunc}}(u/s)$ whenever $s$ is not squarefree or
$\deg s \ge R + Q$. -/
theorem betaTrunc_eq_zero_of_not_support {R Q : ℕ} {s u : (ZMod 2)[X]} (hs : s ≠ 0)
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)]
    (hu : u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s))
    (hnsupp : ¬ Squarefree s ∨ R + Q ≤ s.natDegree) : betaTrunc R Q u s = 0 := by
  by_cases hRQ : 1 ≤ R ∧ 1 ≤ Q
  · obtain ⟨ha, hb, heq⟩ := betaTrunc_eq_fourierConv hRQ.1 hRQ.2
    rw [← heq]
    exact fourierConv_eq_zero_of_not_support ha hb hs hu
      (hnsupp.imp_right fun h ↦ by omega)
  · exact betaTrunc_eq_zero_of_zero_or (by omega) u s

/-- Application of Lemma `\label{original_4_2}` to $\Lambda_R(f + 1) H_Q(f)$
(Section 5, line 423): $\beta^{\mathrm{trunc}} \in C_0(2, 2) (R + 1)^{k_0(2, 2)}
\mathcal{C}_9(R + Q)$. -/
theorem betaTrunc_inFourierClass (R Q : ℕ) :
    InFourierClass 9 (R + Q)
      (fourierConvConst 2 2 * ((R + 1 : ℝ) ^ (fourierConvExp 2 2))) (betaTrunc R Q) := by
  classical
  intro s u hs hu
  refine ⟨fun hnsupp ↦ betaTrunc_eq_zero_of_not_support hs hu (hnsupp.imp_right le_of_lt), ?_⟩
  by_cases hRQ : 1 ≤ R ∧ 1 ≤ Q
  · obtain ⟨ha, hb, heq⟩ := betaTrunc_eq_fourierConv hRQ.1 hRQ.2
    have h := (fourierConv_inFourierClass ha hb hs hu).2
    rw [show 2 + 2 * 2 + 3 = 9 by omega, heq] at h
    have hconst : (1 : ℝ) * 1 * fourierConvConst 2 2 *
          ((R - 1 + 1 : ℕ) : ℝ) ^ fourierConvExp 2 2 ≤
        fourierConvConst 2 2 * ((R + 1 : ℝ) ^ fourierConvExp 2 2) := by
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : R - 1 + 1 ≤ R + 1)) _) (fourierConvConst_pos 2 2).le
    rw [← show ((R - 1 + 1 : ℕ) : ℝ) = ((R - 1 : ℕ) : ℝ) + 1 by push_cast; rfl] at h
    exact h.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity))
  · rw [betaTrunc_eq_zero_of_zero_or (by omega) u s, abs_zero]
    have hpos := (fourierConvConst_pos 2 2).le; positivity

end FourierClassBounds

end Papers.arxiv_2510_27573
