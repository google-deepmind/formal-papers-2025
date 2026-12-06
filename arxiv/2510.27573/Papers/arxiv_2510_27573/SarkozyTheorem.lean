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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_27573.AppendixArith
public import Papers.arxiv_2510_27573.FourierDefs
public import Papers.arxiv_2510_27573.HayesCurveBound
public import Papers.arxiv_2510_27573.HayesPrimeSum
public import Papers.arxiv_2510_27573.LocalWeights
public import Papers.arxiv_2510_27573.MajorMinorArcs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sárközy's Theorem in $\mathbf{F}_2[x]$

This module formalizes Section 6 (`\label{section_3_1}`, Proposition `\label{original_3_1}`),
Section 3 (`\label{section_van_der_corput}`, Theorem `\label{original_2_1}` and its reduction),
and Section 1 (`\label{section_introduction}`, Theorem `\label{original_1_1}`) of Aleksandra
Kowalska, *"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 6 (`\label{section_3_1}`) — Exponential sum comparison for $\Psi - \Psi'$**:
   - `two_pow_natDegree_div_polyTotient_le`: $2^{\deg s} / \phi(s) \le \tau(s)$ for nonzero
     $s \in \mathbf{F}_2[x]$;
   - `sum_polyDegreeLt_lambdaTrunc_eq` and `abs_sum_vonMangoldt_sub_lambdaTrunc_le`: comparison
     of $\sum_{f \in G_N} \Lambda'(f) e(f\theta)$ and $\sum_{f \in G_N} \Lambda_R(f) e(f\theta)$
     using Dirichlet approximation and Hayes's bound (`hayes_prime_exp_sum_bound`);
   - `abs_sum_psiFun_sub_psiPrimeFun_le_of_sup` and `abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform`
     (Lemma 6.1, shifted-frequency $H_Q$ transfer) and `abs_sum_psiFun_sub_psiPrimeFun_le`
     (Proposition 4.1).
2. **Section 3 (Van der Corput properties) — Van der Corput weight & reduction**:
   - `exists_vanDerCorput_weight` (Theorem 3.1): construction of $\Psi$
     satisfying the prime-shifted support, lower Fourier bound $\ge -2^{N - K}$, and mean bound
     $\sum_{f \in G_N} \Psi(f) \ge \frac{7}{15} 2^N$;
   - `sarkozy_of_vanDerCorput`: deduction of the density bound for difference-avoiding sets from
     the van der Corput weight via the cosine-like polynomial $T(\theta)$.
3. **Section 1 (Introduction) — Main Theorem**:
   - `sarkozy_f2_poly` (Theorem 1.1): for every $\varepsilon > 0$, any subset
     $A \subseteq G_N$ avoiding $\{r - 1 : r \in \mathbf{F}_2[x] \text{ irreducible}\}$ in
     $A - A$ satisfies $|A| \ll_\varepsilon 2^{(\frac{7}{8} + \varepsilon) N}$.

## Main declarations

- `abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform` (Lemma 6.1)
- `abs_sum_psiFun_sub_psiPrimeFun_le` (Proposition 4.1)
- `exists_vanDerCorput_weight` (Theorem 3.1)
- `sarkozy_of_vanDerCorput`
- `sarkozy_f2_poly` (Theorem 1.1)

## Source correspondence

In `main.tex` (`arXiv:2510.27573`):
- Section 6: `abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform` (Lemma 6.1, uniform shifted-frequency
  form), `abs_sum_psiFun_sub_psiPrimeFun_le` (Proposition 4.1).
- Section 3: `exists_vanDerCorput_weight` (Theorem 3.1), `sarkozy_of_vanDerCorput` (lines 221–238).
- Section 1: `sarkozy_f2_poly` (Theorem 1.1).
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

section Helpers

private theorem poly_pow_le_rpow {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ k ≤ (2 : ℝ) ^ (δ * (N : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := δ * Real.log 2 / ((k + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := by positivity
  have hck_pos : 0 < c ^ (k + 1) := pow_pos hc_pos (k + 1)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (C / c ^ (k + 1))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hcN_le : c * (N : ℝ) ≤ (2 : ℝ) ^ ((δ / ((k + 1 : ℕ) : ℝ)) * (N : ℝ)) := by
    have h1 := Real.add_one_le_exp (c * (N : ℝ))
    have h2 : c * (N : ℝ) ≤ Real.exp (c * (N : ℝ)) := by linarith
    refine h2.trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; dsimp only [c]; ring
  have hpow : c ^ (k + 1) * (N : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (δ * (N : ℝ)) := by
    calc c ^ (k + 1) * (N : ℝ) ^ (k + 1)
        = (c * (N : ℝ)) ^ (k + 1) := (mul_pow _ _ _).symm
      _ ≤ ((2 : ℝ) ^ ((δ / ((k + 1 : ℕ) : ℝ)) * (N : ℝ))) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) hcN_le (k + 1)
      _ = (2 : ℝ) ^ (((δ / ((k + 1 : ℕ) : ℝ)) * (N : ℝ)) * ((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (δ * (N : ℝ)) := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          congr 1; field_simp [hk1]
  have hCN : C ≤ c ^ (k + 1) * (N : ℝ) := by
    have hle := hN₀.trans (Nat.cast_le.mpr hN)
    have hmul := mul_le_mul_of_nonneg_left hle hck_pos.le
    rwa [mul_div_cancel₀ _ hck_pos.ne'] at hmul
  calc C * (N : ℝ) ^ k
      ≤ (c ^ (k + 1) * (N : ℝ)) * (N : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hCN (pow_nonneg (Nat.cast_nonneg N) k)
    _ = c ^ (k + 1) * (N : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
    _ ≤ (2 : ℝ) ^ (δ * (N : ℝ)) := hpow

private theorem addCharInf_polyToLaurentInf_mul_eq_infFracPart
    (f : (ZMod 2)[X]) (θ : LaurentSeries (ZMod 2)) :
    addCharInf (polyToLaurentInf f * θ) =
      addCharInf (polyToLaurentInf f * LaurentSeries.infFracPart (ZMod 2) θ) := by
  have hsplit := LaurentSeries.toLaurentInf_infPolyPart_add_infFracPart θ
  have hmul := congrArg (polyToLaurentInf f * ·) hsplit
  rw [mul_add, ← polyToLaurentInf_apply, ← map_mul] at hmul
  have he := congrArg addCharInf hmul
  rw [addCharInf_add, addCharInf_polyToLaurentInf, one_mul] at he
  exact he.symm

private theorem fracToLaurentInf_neg_left' (u s : (ZMod 2)[X]) :
    fracToLaurentInf (-u) s = -fracToLaurentInf u s := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, map_neg, neg_div]

private theorem fracToLaurentInf_eq_neg' (u s : (ZMod 2)[X]) :
    -fracToLaurentInf u s = fracToLaurentInf u s := by
  rw [← fracToLaurentInf_neg_left', CharTwo.neg_eq]

private theorem degree_lt_of_fracToLaurentInf_mem_torusInf {u s : (ZMod 2)[X]}
    (hs : s ≠ 0) (hm : fracToLaurentInf u s ∈ torusInf) : u.degree < s.degree := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hs]; exact WithBot.bot_lt_coe _
  · have hlt := mem_torusInf_iff_infNorm_lt_one.mp hm
    rw [fracToLaurentInf_def, LaurentSeries.infNorm_div (by norm_num),
      infNorm_polyToLaurentInf hu, infNorm_polyToLaurentInf hs,
      div_lt_one (pow_pos (by norm_num) _)] at hlt
    have hnat : u.natDegree < s.natDegree := by
      by_contra hle; exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) (not_lt.mp hle)) hlt
    rw [Polynomial.degree_eq_natDegree hu, Polynomial.degree_eq_natDegree hs]
    exact Nat.cast_lt.mpr hnat

private theorem ratFrac_eq_of_fracToLaurentInf_eq {u₁ s₁ u₂ s₂ : (ZMod 2)[X]}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hc₁ : IsCoprime u₁ s₁) (hc₂ : IsCoprime u₂ s₂)
    (heq : fracToLaurentInf u₁ s₁ = fracToLaurentInf u₂ s₂) :
    u₁ = u₂ ∧ s₁ = s₂ := by
  rw [fracToLaurentInf_eq_ratToLaurentInf, fracToLaurentInf_eq_ratToLaurentInf] at heq
  have hrat := ratToLaurentInf_injective heq
  have hd1 : ratDenom (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u₁ /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₁) = s₁ :=
    ratDenom_div_of_isCoprime hs₁ hc₁
  have hd2 : ratDenom (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) u₂ /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₂) = s₂ :=
    ratDenom_div_of_isCoprime hs₂ hc₂
  have hs_eq : s₁ = s₂ := by rw [← hd1, hrat, hd2]
  subst hs_eq
  refine ⟨?_, rfl⟩
  have hs₁0 : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2)))).mpr hs₁
  exact IsFractionRing.injective (ZMod 2)[X] (RatFunc (ZMod 2))
    (by simpa only [div_left_inj₀ hs₁0] using hrat)

private theorem betaTrunc_mod_left' (R Q : ℕ) (u s : (ZMod 2)[X]) :
    betaTrunc R Q (u %ₘ s) s = betaTrunc R Q u s := by
  classical
  rw [betaTrunc_def, betaTrunc_def]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hdiv : u %ₘ s + s * (u /ₘ s) = u := Polynomial.modByMonic_add_div u s
  have hsub : (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) =
      ((t₁ * q₂ + t₂ * q₁) * s - (u %ₘ s) * (q₁ * q₂)) - (q₁ * q₂ * s) * (u /ₘ s) := by
    conv_lhs => rw [← hdiv]
    ring
  rw [hsub, dvd_sub_left ⟨u /ₘ s, rfl⟩]

private theorem betaCoeff_mod_left' (R : ℕ) (u s : (ZMod 2)[X]) :
    betaCoeff R (u %ₘ s) s = betaCoeff R u s := by
  classical
  rw [betaCoeff_def, betaCoeff_def]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hdiv : u %ₘ s + s * (u /ₘ s) = u := Polynomial.modByMonic_add_div u s
  have hsub : (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) =
      ((t₁ * q₂ + t₂ * q₁) * s - (u %ₘ s) * (q₁ * q₂)) - (q₁ * q₂ * s) * (u /ₘ s) := by
    conv_lhs => rw [← hdiv]
    ring
  rw [hsub, dvd_sub_left ⟨u /ₘ s, rfl⟩]

private theorem polyTotient_pos' {s : (ZMod 2)[X]} (hs : s ≠ 0) :
    0 < Polynomial.polyTotient s := by
  let _ : Fintype ((ZMod 2)[X] ⧸ Ideal.span {s}) :=
    Fintype.ofEquiv _ (polyDegreeLtEquivQuotient hs)
  have _ : Finite ((ZMod 2)[X] ⧸ Ideal.span {s})ˣ :=
    Finite.of_injective Units.val Units.val_injective
  rw [Polynomial.polyTotient_of_ne_zero hs]
  exact Nat.card_pos

private theorem torus_approx_deg_lt {θ η : LaurentSeries (ZMod 2)} {u s : (ZMod 2)[X]}
    {k : ℕ} (hk : 1 ≤ k) (hs : s ≠ 0) (hθ_torus : θ ∈ torusInf)
    (hθ : θ = -fracToLaurentInf u s + η)
    (hη : LaurentSeries.infNorm 2 η ≤ (2 : ℝ) ^ (-((k : ℤ) + (s.natDegree : ℤ)))) :
    η ∈ torusInf ∧ u.degree < s.degree := by
  have hη_torus : η ∈ torusInf := mem_torusInf_iff_infNorm_lt_one.mpr <|
    hη.trans_lt ((zpow_zero (2 : ℝ)) ▸
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
  have hus_torus : fracToLaurentInf u s ∈ torusInf := by
    rw [mem_torusInf_iff_infNorm_lt_one,
      show fracToLaurentInf u s = θ - η by rw [hθ, fracToLaurentInf_eq_neg']; ring]
    exact (LaurentSeries.infNorm_sub_le_max (by norm_num : (1 : ℝ) < 2) θ η).trans_lt
      (max_lt (mem_torusInf_iff_infNorm_lt_one.mp hθ_torus)
        (mem_torusInf_iff_infNorm_lt_one.mp hη_torus))
  exact ⟨hη_torus, degree_lt_of_fracToLaurentInf_mem_torusInf hs hus_torus⟩

end Helpers

/-! ### 1. Section 6 (`\label{section_3_1}`): Proof of Proposition `\label{original_3_1}` -/

section Prop31

/-- Shifted-frequency transfer step from Lemma 6.1 (Section 6, lines 445–449): a uniform bound on
$\bigl|\sum_{f \in G_N} (\Lambda'(f) - \Lambda_R(f)) e(f(\theta + t/s))\bigr|$ for
$s \in G_Q$, $t \in (\mathbf{F}_2[x]/(s))^\times$ yields the corresponding bound for
$\Psi - \Psi'$ multiplied by $\sum_{0 \neq s \in G_Q} \tau(s)^2$. -/
theorem abs_sum_psiFun_sub_psiPrimeFun_le_of_sup {N R Q : ℕ} (hN : 1 ≤ N)
    (θ : LaurentSeries (ZMod 2)) {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ s ∈ polyDegreeLt Q, ∀ t ∈ polyDegreeLt s.natDegree, IsCoprime s t →
      |∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) *
        addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s))| ≤ B) :
    |∑ f ∈ polyDegreeLt N,
        (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ)| ≤
      B * ∑ s ∈ (polyDegreeLt Q).filter (· ≠ 0), (Polynomial.polyDivisorCount s : ℝ) ^ 2 := by
  classical
  have h1_mem : (1 : (ZMod 2)[X]) ∈ polyDegreeLt N := by
    rw [mem_polyDegreeLt, Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr hN
  have hshift (α : LaurentSeries (ZMod 2)) :
      |∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
          addCharInf (polyToLaurentInf f * α)| =
        |∑ g ∈ polyDegreeLt N, ((vonMangoldtDeg g : ℝ) - lambdaTrunc R g) *
          addCharInf (polyToLaurentInf g * α)| := by
    have hbij : ∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
          addCharInf (polyToLaurentInf f * α) =
        addCharInf α * ∑ g ∈ polyDegreeLt N, ((vonMangoldtDeg g : ℝ) - lambdaTrunc R g) *
          addCharInf (polyToLaurentInf g * α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun f _ ↦ f + 1)
        (fun f hf ↦ add_mem_polyDegreeLt hf h1_mem)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun g hg ↦ ⟨g - 1, sub_mem_polyDegreeLt hg h1_mem, sub_add_cancel g 1⟩)
        (fun f _ ↦ ?_)
      have hf1 : polyToLaurentInf (f + 1) * α = polyToLaurentInf f * α + α := by
        rw [map_add, map_one, add_mul, one_mul]
      rw [hf1, addCharInf_add]
      calc ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
              addCharInf (polyToLaurentInf f * α)
          = ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
              (addCharInf (polyToLaurentInf f * α) * (addCharInf α * addCharInf α)) := by
            rw [addCharInf_mul_self, mul_one]
        _ = addCharInf α * (((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
              (addCharInf (polyToLaurentInf f * α) * addCharInf α)) := by ring
    rw [hbij, abs_mul, abs_addCharInf, one_mul]
  have hexpand : ∑ f ∈ polyDegreeLt N,
        (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ) =
      ∑ s ∈ polyDegreeLt Q, alphaPrimeCoeff s *
        ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          ∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
            addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s)) := by
    have hterm : ∀ f ∈ polyDegreeLt N,
        (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ) =
          ∑ s ∈ polyDegreeLt Q, alphaPrimeCoeff s *
            ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
              ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
                addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s)) := by
      intro f hf
      rw [psiFun_of_mem hf, psiPrimeFun_of_mem hf, hTrunc_def, ← sub_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [mul_assoc]
      rw [mul_left_comm _ (alphaPrimeCoeff s)]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      rw [mul_add, addCharInf_add, fracToLaurentInf_mul_left, mul_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hexpand]
  calc |∑ s ∈ polyDegreeLt Q, alphaPrimeCoeff s *
          ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
            ∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
              addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s))|
      ≤ ∑ s ∈ polyDegreeLt Q, |alphaPrimeCoeff s| *
          ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
            |∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg (f + 1) : ℝ) - lambdaTrunc R (f + 1)) *
              addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ s ∈ polyDegreeLt Q, |alphaPrimeCoeff s| *
          ∑ _t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s), B := by
          refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t ht ↦ ?_) (abs_nonneg _)
          rw [hshift]
          exact hsup s hs t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
    _ ≤ ∑ s ∈ (polyDegreeLt Q).filter (· ≠ 0),
          B * (Polynomial.polyDivisorCount s : ℝ) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          by_cases hs0 : s = 0
          · subst hs0; simp [alphaPrimeCoeff_zero]
          · rw [ite_eq_left hs0, Finset.sum_const, nsmul_eq_mul]
            have hcard : (((polyDegreeLt s.natDegree).filter (IsCoprime s)).card : ℝ) ≤
                (2 : ℝ) ^ s.natDegree := by
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_polyDegreeLt s.natDegree)
            have hα : |alphaPrimeCoeff s| *
                  (((polyDegreeLt s.natDegree).filter (IsCoprime s)).card : ℝ) ≤
                (Polynomial.polyDivisorCount s : ℝ) ^ 2 := by
              calc |alphaPrimeCoeff s| *
                    (((polyDegreeLt s.natDegree).filter (IsCoprime s)).card : ℝ)
                  ≤ ((Polynomial.polyDivisorCount s : ℝ) ^ 2 / (2 : ℝ) ^ s.natDegree) *
                      (2 : ℝ) ^ s.natDegree :=
                    mul_le_mul (abs_alphaPrimeCoeff_le s) hcard (Nat.cast_nonneg _) (by positivity)
                _ = (Polynomial.polyDivisorCount s : ℝ) ^ 2 := by
                    field_simp [show (2 : ℝ) ^ s.natDegree ≠ 0 by positivity]
            calc |alphaPrimeCoeff s| *
                  ((((polyDegreeLt s.natDegree).filter (IsCoprime s)).card : ℝ) * B)
                = B * (|alphaPrimeCoeff s| *
                    (((polyDegreeLt s.natDegree).filter (IsCoprime s)).card : ℝ)) := by ring
              _ ≤ B * (Polynomial.polyDivisorCount s : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hα hB
    _ = B * ∑ s ∈ (polyDegreeLt Q).filter (· ≠ 0), (Polynomial.polyDivisorCount s : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm

/-- Lemma 6.1 (Section 6, shifted-frequency Fourier transfer): there exist absolute constants
$C > 0$ and $k \in \mathbb{N}$ such that whenever $N \ge 1$, $Q \ge 1$, $B \ge 0$, and
$\theta \in \mathbf{K}_\infty$ satisfy the uniform shifted-frequency bound
$\bigl|\sum_{f \in G_N} (\Lambda'(f) - \Lambda_R(f)) e(f(\theta + t/s))\bigr| \le B$
for all $s \in G_Q$ and $t \in (\mathbf{F}_2[x]/(s))^\times$, we have
$\bigl|\sum_{f \in G_N} (\Psi(f) - \Psi'(f)) e(f\theta)\bigr| \le C \cdot B \cdot 2^Q \cdot Q^k$. -/
theorem abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform :
    ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
      ∀ {N R Q : ℕ}, 1 ≤ N → 1 ≤ Q → ∀ θ : LaurentSeries (ZMod 2), ∀ {B : ℝ}, 0 ≤ B →
        (∀ s ∈ polyDegreeLt Q, ∀ t ∈ polyDegreeLt s.natDegree, IsCoprime s t →
          |∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) *
            addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s))| ≤ B) →
        |∑ f ∈ polyDegreeLt N,
            (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ)| ≤
          C * B * (2 : ℝ) ^ Q * (Q : ℝ) ^ k := by
  obtain ⟨C₂, k₂, hC₂_pos, hsum_div⟩ := exists_sum_polyDivisorCount_pow_le (ZMod 2) 2
  simp only [polyDegreeLtOf_zmod2, Nat.card_zmod, Nat.cast_ofNat] at hsum_div
  refine ⟨C₂, k₂, hC₂_pos, fun {N R Q} hN hQ θ {B} hB hsup ↦ ?_⟩
  calc _ ≤ B * (C₂ * (2 : ℝ) ^ Q * (Q : ℝ) ^ k₂) :=
        (abs_sum_psiFun_sub_psiPrimeFun_le_of_sup hN θ hB hsup).trans
          (mul_le_mul_of_nonneg_left (hsum_div hQ) hB)
    _ = C₂ * B * (2 : ℝ) ^ Q * (Q : ℝ) ^ k₂ := by ring

/-- Elementary lower bound on the polynomial totient over $\mathbf{F}_2$:
$2^{\deg s} / \phi(s) \le \tau(s)$ for every nonzero $s \in \mathbf{F}_2[x]$. -/
theorem two_pow_natDegree_div_polyTotient_le {s : (ZMod 2)[X]} (hs : s ≠ 0) :
    (2 : ℝ) ^ s.natDegree / (Polynomial.polyTotient s : ℝ) ≤
      (Polynomial.polyDivisorCount s : ℝ) := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun q ↦ q ≠ 0 →
      (2 : ℝ) ^ q.natDegree / (Polynomial.polyTotient q : ℝ) ≤
        (Polynomial.polyDivisorCount q : ℝ))
    s (fun h0 ↦ absurd rfl h0) ?_ ?_ ?_ hs
  · intro u hu _; obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu; simp
  · intro r k hrp hrk0
    have hr : Irreducible r := hrp.irreducible
    rcases k with _ | k
    · simp
    · have hk : 1 ≤ k + 1 := Nat.succ_pos k
      have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
      rw [Polynomial.polyTotient_prime_pow hr hk, Polynomial.polyNorm_of_ne_zero hr.ne_zero, hcard,
        Polynomial.polyDivisorCount_prime_pow hr (k + 1), Polynomial.natDegree_pow,
        Nat.add_sub_cancel]
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ r.natDegree := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ r.natDegree := pow_le_pow_right₀ (by norm_num) hr.natDegree_pos
      have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ r.natDegree - 1 := by linarith
      have hfrac : (2 : ℝ) ^ ((k + 1) * r.natDegree) /
          (((2 ^ r.natDegree) ^ (k + 1) - (2 ^ r.natDegree) ^ k : ℕ) : ℝ) =
          (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree - 1) := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by positivity) (by omega))]
        push_cast
        rw [show ((2 : ℝ) ^ r.natDegree) ^ (k + 1) =
              (2 : ℝ) ^ (k * r.natDegree) * (2 : ℝ) ^ r.natDegree by
            rw [← pow_mul, show r.natDegree * (k + 1) = k * r.natDegree + r.natDegree by ring,
              pow_add],
          show ((2 : ℝ) ^ r.natDegree) ^ k = (2 : ℝ) ^ (k * r.natDegree) by
            rw [← pow_mul, mul_comm r.natDegree],
          show (k + 1) * r.natDegree = k * r.natDegree + r.natDegree by ring, pow_add]
        have hkd : (0 : ℝ) < (2 : ℝ) ^ (k * r.natDegree) := by positivity
        have hden_ne : (2 : ℝ) ^ (k * r.natDegree) * (2 : ℝ) ^ r.natDegree -
            (2 : ℝ) ^ (k * r.natDegree) ≠ 0 := by nlinarith
        field_simp [hsub_pos.ne', hden_ne]
      rw [hfrac]
      have hk_ge2 : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
      calc (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree - 1)
          ≤ 2 := by rw [div_le_iff₀ hsub_pos]; linarith
        _ ≤ ((k + 1 + 1 : ℕ) : ℝ) := hk_ge2
  · intro a b hrel ha hb hab0
    have hcop := isRelPrime_iff_isCoprime.mp hrel
    have ha0 := left_ne_zero_of_mul hab0; have hb0 := right_ne_zero_of_mul hab0
    rw [Polynomial.natDegree_mul ha0 hb0, pow_add, Polynomial.polyTotient_mul_of_isCoprime hcop,
      Polynomial.polyDivisorCount_mul_of_isCoprime hcop]
    push_cast
    rw [mul_div_mul_comm]
    exact mul_le_mul (ha ha0) (hb hb0) (by positivity) (by positivity)

private theorem inv_polyTotient_le_polyDivisorCount_div {s : (ZMod 2)[X]} (hs : s ≠ 0) :
    (Polynomial.polyTotient s : ℝ)⁻¹ ≤
      (Polynomial.polyDivisorCount s : ℝ) / (2 : ℝ) ^ s.natDegree := by
  rw [le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (Nat.cast_pos.mpr (polyTotient_pos' hs))]
  have ht := two_pow_natDegree_div_polyTotient_le hs
  rwa [div_le_iff₀ (Nat.cast_pos.mpr (polyTotient_pos' hs))] at ht

private theorem alphaCoeff_eq_moebius_div_totient (s : (ZMod 2)[X]) (hs : s ≠ 0) :
    alphaCoeff s =
      (UniqueFactorizationMonoid.moebius s : ℝ) / (Polynomial.polyTotient s : ℝ) := by
  classical
  rw [alphaCoeff_def]
  by_cases hsq : Squarefree s
  · rw [ite_eq_left ⟨hs, hsq⟩]
  · rw [ite_eq_right (fun h ↦ hsq h.2), UniqueFactorizationMonoid.moebius_of_not_squarefree hsq,
      Int.cast_zero, zero_div]

private theorem abs_alphaCoeff_le_one {s : (ZMod 2)[X]} (hs : s ≠ 0) :
    |alphaCoeff s| ≤ 1 := by
  rw [alphaCoeff_eq_moebius_div_totient s hs, abs_div,
    abs_of_pos (Nat.cast_pos.mpr (polyTotient_pos' hs) :
      (0 : ℝ) < (Polynomial.polyTotient s : ℝ)),
    div_le_one (Nat.cast_pos.mpr (polyTotient_pos' hs))]
  exact (by exact_mod_cast abs_moebius_le_one s :
      |(UniqueFactorizationMonoid.moebius s : ℝ)| ≤ 1).trans
    (by exact_mod_cast polyTotient_pos' hs)

/-- Exact evaluation of $S_2 = \sum_{f \in G_N} \Lambda_R(f) e(f \theta)$ on a torus point
$\theta \in \mathbf{T}$ approximated by $-u/s + \eta$ with $\deg s < \frac{N}{2} - Q$
(Section 6, line 491). -/
theorem sum_polyDegreeLt_lambdaTrunc_eq {N : ℕ} (hN : 16 ≤ N) {θ η : LaurentSeries (ZMod 2)}
    (hθ_torus : θ ∈ torusInf) {s u : (ZMod 2)[X]} (hs : s ≠ 0) (hcop : IsCoprime u s)
    (hs_deg : s.natDegree < N / 2 - N / 8) (hθ : θ = -fracToLaurentInf u s + η)
    (hη_le : LaurentSeries.infNorm 2 η ≤
      (2 : ℝ) ^ (-(((N / 2 - N / 8 : ℕ) : ℤ) + (s.natDegree : ℤ)))) :
    ∑ f ∈ polyDegreeLt N, lambdaTrunc (N / 4) f * addCharInf (polyToLaurentInf f * θ) =
      if s.natDegree < N / 4 ∧ LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ)) then
        alphaCoeff s * (2 : ℝ) ^ N
      else 0 := by
  classical
  set R : ℕ := N / 4; set Q : ℕ := N / 8; set M : ℕ := N / 2 - Q
  have hRM : R < M := by dsimp only [R, Q, M]; omega
  have hRM_N : R + M ≤ N := by dsimp only [R, Q, M]; omega
  obtain ⟨hη_torus, hu_deg⟩ :=
    torus_approx_deg_lt (by dsimp only [M, Q]; omega) hs hθ_torus hθ hη_le
  have hu_mem : u ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) :=
    Finset.mem_filter.mpr
      ⟨mem_polyDegreeLt.mpr (by rwa [← Polynomial.degree_eq_natDegree hs]), hcop.symm⟩
  have hswap : ∑ f ∈ polyDegreeLt N, lambdaTrunc R f * addCharInf (polyToLaurentInf f * θ) =
      ∑ t ∈ polyDegreeLt R, alphaCoeff t *
        ∑ v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
          ∑ f ∈ polyDegreeLt N,
            addCharInf (polyToLaurentInf f * (fracToLaurentInf v t + θ)) := by
    simp_rw [lambdaTrunc_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mul_add, addCharInf_add, fracToLaurentInf_mul_left]
  have hinner_ne : ∀ t ∈ polyDegreeLt R,
      ∀ v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
        ¬ (t = s ∧ v = u) →
        ∑ f ∈ polyDegreeLt N,
          addCharInf (polyToLaurentInf f * (fracToLaurentInf v t + θ)) = 0 := by
    intro t ht v hv hne
    have ht0 : t ≠ 0 := by
      intro h0; subst h0
      have hv0 := (Finset.mem_filter.mp hv).1
      rw [Polynomial.natDegree_zero, mem_polyDegreeLt, Nat.cast_zero] at hv0
      rcases eq_or_ne v 0 with rfl | hv_ne
      · exact absurd (isCoprime_zero_left.mp (Finset.mem_filter.mp hv).2) not_isUnit_zero
      · exact not_lt_of_ge (Nat.cast_nonneg _ : (0 : WithBot ℕ) ≤ v.natDegree)
          (by rwa [Polynomial.degree_eq_natDegree hv_ne] at hv0)
    have ht_deg : t.natDegree < R := (mem_polyDegreeLt_iff_natDegree_lt ht0).mp ht
    have hv_deg : v.degree < t.degree := by
      rw [Polynomial.degree_eq_natDegree ht0]
      exact mem_polyDegreeLt.mp (Finset.mem_filter.mp hv).1
    have hcop_vt : IsCoprime v t := (Finset.mem_filter.mp hv).2.symm
    have hfrac_ne : fracToLaurentInf v t ≠ fracToLaurentInf u s := fun heq ↦
      hne (ratFrac_eq_of_fracToLaurentInf_eq ht0 hs hcop_vt hcop heq).symm
    have hsep := infNorm_frac_sub_ge_of_ne' ht0 hs hv_deg hu_deg hfrac_ne
    have hη_strict : LaurentSeries.infNorm 2 η <
        LaurentSeries.infNorm 2 (fracToLaurentInf v t - fracToLaurentInf u s) := by
      have hlt_pow : (2 : ℝ) ^ (-((M : ℤ) + (s.natDegree : ℤ))) <
          (2 : ℝ) ^ (-((t.natDegree : ℤ) + (s.natDegree : ℤ))) :=
        (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
      exact (hη_le.trans_lt hlt_pow).trans_le hsep
    have hsum_eq : fracToLaurentInf v t + θ =
        (fracToLaurentInf v t - fracToLaurentInf u s) + η := by
      rw [hθ, sub_eq_add_neg, fracToLaurentInf_eq_neg']; ring
    have hnorm_ge : (2 : ℝ) ^ (-(N : ℤ)) ≤
        LaurentSeries.infNorm 2 (fracToLaurentInf v t + θ) := by
      rw [hsum_eq, LaurentSeries.infNorm_add_eq_max_of_ne (by norm_num) hη_strict.ne',
        max_eq_left hη_strict.le]
      have hpow_le : (2 : ℝ) ^ (-(N : ℤ)) ≤
          (2 : ℝ) ^ (-((t.natDegree : ℤ) + (s.natDegree : ℤ))) :=
        (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
      exact hpow_le.trans hsep
    have hsum_torus : fracToLaurentInf v t + θ ∈ torusInf := by
      have hvt_torus : fracToLaurentInf v t ∈ torusInf := by
        rw [mem_torusInf_iff_infNorm_lt_one, fracToLaurentInf_def,
          LaurentSeries.infNorm_div (by norm_num), infNorm_polyToLaurentInf ht0]
        rcases eq_or_ne v 0 with rfl | hv0
        · simp
        · rw [infNorm_polyToLaurentInf hv0, div_lt_one (pow_pos (by norm_num) _)]
          have hnat : v.natDegree < t.natDegree := by
            rw [Polynomial.degree_eq_natDegree hv0, Polynomial.degree_eq_natDegree ht0,
              Nat.cast_lt] at hv_deg
            exact hv_deg
          exact pow_lt_pow_right₀ (by norm_num) hnat
      exact add_mem_torusInf hvt_torus hθ_torus
    rw [sum_polyDegreeLt_addCharInf, mem_torusInf_iff_infFracPart.mp hsum_torus,
      ite_eq_right (not_lt.mpr hnorm_ge)]
  rw [hswap]
  by_cases hsR : s.natDegree < R
  · have hs_mem : s ∈ polyDegreeLt R := (mem_polyDegreeLt_iff_natDegree_lt hs).mpr hsR
    rw [Finset.sum_eq_single s, Finset.sum_eq_single u]
    · have hus_add : fracToLaurentInf u s + θ = η := by rw [hθ]; ring
      rw [hus_add, sum_polyDegreeLt_addCharInf, mem_torusInf_iff_infFracPart.mp hη_torus]
      by_cases hlt : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ))
      · rw [ite_eq_left hlt, ite_eq_left ⟨hsR, hlt⟩]
      · rw [ite_eq_right hlt, ite_eq_right (fun h ↦ hlt h.2), mul_zero]
    · intro v hv hv_ne; rw [hinner_ne s hs_mem v hv (fun h ↦ hv_ne h.2)]
    · exact fun hnot ↦ absurd hu_mem hnot
    · intro t ht ht_ne
      rw [Finset.sum_eq_zero fun v hv ↦ hinner_ne t ht v hv (fun h ↦ ht_ne h.1), mul_zero]
    · exact fun hnot ↦ absurd hs_mem hnot
  · rw [ite_eq_right (fun h ↦ hsR h.1)]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.sum_eq_zero fun v hv ↦ hinner_ne t ht v hv (fun h ↦ hsR (by
      obtain ⟨rfl, _⟩ := h
      exact (mem_polyDegreeLt_iff_natDegree_lt hs).mp ht)), mul_zero]

private theorem abs_sum_vonMangoldt_sub_lambdaTrunc_torus_le {ε : ℝ}
    (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 16 ≤ N → ∀ θ ∈ torusInf,
      |∑ f ∈ polyDegreeLt N,
          ((vonMangoldtDeg f : ℝ) - lambdaTrunc (N / 4) f) *
            addCharInf (polyToLaurentInf f * θ)| ≤
        C * ((N : ℝ) ^ 2 * (2 : ℝ) ^ (((N : ℝ) - 2 * ((N / 8 : ℕ) : ℝ)) +
          ε * ((N / 4 : ℕ) : ℝ))) := by
  classical
  obtain ⟨C_div1, hCdiv1_pos, hdiv1⟩ :=
    exists_polyDivisorCount_le_rpow (ZMod 2) (show (0 : ℝ) < 1 / 16 by norm_num)
  simp only [Nat.card_zmod, Nat.cast_ofNat] at hdiv1
  obtain ⟨C_div2, hCdiv2_pos, hdiv2⟩ := exists_polyDivisorCount_le_rpow (ZMod 2) hε
  simp only [Nat.card_zmod, Nat.cast_ofNat] at hdiv2
  set C : ℝ := 12 + C_div1 + C_div2
  refine ⟨C, by positivity, fun {N} hN θ hθ_torus ↦ ?_⟩
  set R : ℕ := N / 4; set Q : ℕ := N / 8; set M : ℕ := N / 2 - Q
  have hM_pos : 1 ≤ M := by dsimp only [M, Q]; omega
  have h2M_le : 2 * M ≤ N - 2 * Q := by dsimp only [M, Q]; omega
  have hRM : R < M := by dsimp only [R, Q, M]; omega
  obtain ⟨s, u, η, hs, hcop, hs_lt, hθ, hη_le⟩ :=
    exists_dirichlet_approx_neg (n := M) hM_pos θ
  rw [fracToLaurentInfOf_zmod2] at hθ
  rw [Nat.card_zmod, Nat.cast_ofNat] at hη_le
  obtain ⟨hη_torus, hu_deg⟩ := torus_approx_deg_lt hM_pos hs hθ_torus hθ hη_le
  set S₁ : ℝ := ∑ f ∈ polyDegreeLt N, (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)
  set S₂ : ℝ := ∑ f ∈ polyDegreeLt N, lambdaTrunc R f * addCharInf (polyToLaurentInf f * θ)
  have hsplit_eq : ∑ f ∈ polyDegreeLt N,
        ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) * addCharInf (polyToLaurentInf f * θ) =
      S₁ - S₂ := by
    dsimp only [S₁, S₂]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS₂_eq : S₂ = if s.natDegree < R ∧ LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ)) then
      alphaCoeff s * (2 : ℝ) ^ N else 0 :=
    sum_polyDegreeLt_lambdaTrunc_eq hN hθ_torus hs hcop hs_lt hθ hη_le
  have hpart_split : polyDegreeLt N = polyDegreeLt (N - 2 * Q) ∪
      (Finset.Ico (N - 2 * Q) N).biUnion
        (fun n ↦ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n)) := by
    ext f
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · rcases eq_or_ne f 0 with rfl | hf0
      · exact Or.inl (zero_mem_polyDegreeLt _)
      · have hfn : f.natDegree < N := (mem_polyDegreeLt_iff_natDegree_lt hf0).mp hf
        by_cases hlt : f.natDegree < N - 2 * Q
        · exact Or.inl ((mem_polyDegreeLt_iff_natDegree_lt hf0).mpr hlt)
        · exact Or.inr ⟨f.natDegree, ⟨by omega, hfn⟩,
            (mem_polyDegreeLt_iff_natDegree_lt hf0).mpr (by omega), rfl⟩
    · rintro (hf | ⟨n, ⟨_, hnN⟩, _, rfl⟩)
      · exact polyDegreeLt_mono (by omega) hf
      · by_cases hf0 : f = 0
        · subst hf0; exact zero_mem_polyDegreeLt _
        · exact (mem_polyDegreeLt_iff_natDegree_lt hf0).mpr hnN
  have hpart_disj : Disjoint (polyDegreeLt (N - 2 * Q))
      ((Finset.Ico (N - 2 * Q) N).biUnion
        (fun n ↦ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n))) := by
    rw [Finset.disjoint_left]; intro f hf1 hf2
    obtain ⟨n, hn, hf_mem⟩ := Finset.mem_biUnion.mp hf2
    obtain ⟨_, hfd⟩ := Finset.mem_filter.mp hf_mem
    have hn_lo : N - 2 * Q ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : 1 ≤ n := by dsimp only [Q] at *; omega
    have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hfd; omega
    have hf_deg : f.natDegree < N - 2 * Q := (mem_polyDegreeLt_iff_natDegree_lt hf0).mp hf1
    omega
  have hS₁_decomp : S₁ =
      (∑ f ∈ polyDegreeLt (N - 2 * Q),
        (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) +
      ∑ n ∈ Finset.Ico (N - 2 * Q) N,
        ∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
          (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ) := by
    dsimp only [S₁]; rw [hpart_split, Finset.sum_union hpart_disj]
    congr 1
    refine Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ Finset.disjoint_left.mpr fun f h1 h2 ↦ ?_
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hlow_bound :
      |∑ f ∈ polyDegreeLt (N - 2 * Q),
        (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)| ≤
      (N : ℝ) * (2 : ℝ) ^ (N - 2 * Q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ f ∈ polyDegreeLt (N - 2 * Q),
        |(vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)| ≤ (N : ℝ) := fun f hf ↦ by
      rw [abs_mul, abs_addCharInf, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have := (mem_polyDegreeLt_iff_natDegree_lt hf0).mp hf
        exact_mod_cast (vonMangoldtDeg_le_natDegree f).trans (by omega : f.natDegree ≤ N)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, card_polyDegreeLt, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hslice_err : ∀ n ∈ Finset.Ico (N - 2 * Q) N,
      |(∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
          (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) -
        alphaCoeff s * (2 : ℝ) ^ n * cTail n η| ≤
      (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
        C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) := by
    intro n hn
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
    have hn_pos : 1 ≤ n := by dsimp only [Q] at *; omega
    obtain ⟨s_n, u_n, η_n, hs_n, hcop_n, hs_n_lt, hθ_n, hη_n_le⟩ :=
      exists_dirichlet_approx_neg (n := n / 2 + 1) (by omega) θ
    rw [fracToLaurentInfOf_zmod2] at hθ_n
    rw [Nat.card_zmod, Nat.cast_ofNat] at hη_n_le
    have hη_n_lt : LaurentSeries.infNorm 2 η_n <
        (2 : ℝ) ^ (-((s_n.natDegree : ℤ) + ((n / 2 : ℕ) : ℤ))) :=
      hη_n_le.trans_lt ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
    have hθ_n_pos : θ = fracToLaurentInf u_n s_n + η_n := by
      rwa [fracToLaurentInf_eq_neg'] at hθ_n
    have hhayes := hayes_prime_exp_sum_bound hn_pos hs_n hcop_n (by omega) hη_n_lt
    rw [← hθ_n_pos, ← alphaCoeff_eq_moebius_div_totient s_n hs_n] at hhayes
    obtain ⟨hη_n_torus, hu_n_deg⟩ := torus_approx_deg_lt (by omega) hs_n hθ_torus hθ_n hη_n_le
    by_cases heq : fracToLaurentInf u_n s_n = fracToLaurentInf u s
    · obtain ⟨_, hs_eq⟩ := ratFrac_eq_of_fracToLaurentInf_eq hs_n hs hcop_n hcop heq
      have hη_eq : η_n = η := by
        have h1 : θ = fracToLaurentInf u s + η := by
          rw [hθ, fracToLaurentInf_eq_neg']
        linear_combination (hθ_n_pos.symm.trans h1) - heq
      rw [hs_eq, hη_eq] at hhayes
      exact hhayes.le.trans (le_add_of_nonneg_right (by positivity))
    · have hsep := infNorm_frac_sub_ge_of_ne' hs_n hs hu_n_deg hu_deg heq
      have hs_lt_half : s.natDegree < n / 2 + 1 := by omega
      have hη_n_small : LaurentSeries.infNorm 2 η_n <
          LaurentSeries.infNorm 2 (fracToLaurentInf u_n s_n - fracToLaurentInf u s) := by
        have hlt_pow : (2 : ℝ) ^ (-(((n / 2 + 1 : ℕ) : ℤ) + (s_n.natDegree : ℤ))) <
            (2 : ℝ) ^ (-((s_n.natDegree : ℤ) + (s.natDegree : ℤ))) :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
        exact (hη_n_le.trans_lt hlt_pow).trans_le hsep
      have hdiff_eq : fracToLaurentInf u_n s_n - fracToLaurentInf u s = η - η_n := by
        have h1 : θ = fracToLaurentInf u s + η := by rw [hθ, fracToLaurentInf_eq_neg']
        linear_combination -hθ_n_pos + h1
      have hsep_le_η : LaurentSeries.infNorm 2 (fracToLaurentInf u_n s_n - fracToLaurentInf u s) ≤
          LaurentSeries.infNorm 2 η := by
        have hmax := LaurentSeries.infNorm_sub_le_max (by norm_num : (1 : ℝ) < 2) η η_n
        rw [← hdiff_eq] at hmax
        rcases le_max_iff.mp hmax with h1 | h2
        · exact h1
        · exact absurd (lt_of_le_of_lt h2 hη_n_small) (lt_irrefl _)
      have hM_le_sn : M ≤ s_n.natDegree := by
        have hpow_le : (2 : ℝ) ^ (-((s_n.natDegree : ℤ) + (s.natDegree : ℤ))) ≤
            (2 : ℝ) ^ (-((M : ℤ) + (s.natDegree : ℤ))) :=
          (hsep.trans hsep_le_η).trans hη_le
        rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hpow_le
        omega
      have hcTail_zero : cTail n η = 0 := by
        have hpow_lt : (2 : ℝ) ^ (-((n : ℤ) + 1)) < LaurentSeries.infNorm 2 η := by
          have hdeg_sum : s_n.natDegree + s.natDegree < n + 1 := by omega
          exact ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)).trans_le
            (hsep.trans hsep_le_η)
        rw [cTail_def, ite_eq_right (not_lt.mpr hpow_lt.le), ite_eq_right hpow_lt.ne']
      rw [hcTail_zero, mul_zero, sub_zero]
      have hmain_sn : |alphaCoeff s_n * (2 : ℝ) ^ n * cTail n η_n| ≤
          C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
          alphaCoeff_eq_moebius_div_totient _ hs_n, abs_div,
          abs_of_pos (Nat.cast_pos.mpr (polyTotient_pos' hs_n) :
            (0 : ℝ) < (Polynomial.polyTotient s_n : ℝ))]
        have hmoeb1 : |(UniqueFactorizationMonoid.moebius s_n : ℝ)| ≤ 1 := by
          exact_mod_cast abs_moebius_le_one s_n
        have hct1 : |cTail n η_n| ≤ 1 := abs_cTail_le_one n η_n
        have hinv_tot := inv_polyTotient_le_polyDivisorCount_div hs_n
        have hdiv_sn := hdiv1 hs_n
        have hM_real : (M : ℝ) ≤ (s_n.natDegree : ℝ) := Nat.cast_le.mpr hM_le_sn
        calc |(UniqueFactorizationMonoid.moebius s_n : ℝ)| / (Polynomial.polyTotient s_n : ℝ) *
                (2 : ℝ) ^ n * |cTail n η_n|
            ≤ 1 / (Polynomial.polyTotient s_n : ℝ) * (2 : ℝ) ^ n * 1 := by gcongr
          _ = (Polynomial.polyTotient s_n : ℝ)⁻¹ * (2 : ℝ) ^ n := by ring
          _ ≤ (C_div1 * (2 : ℝ) ^ ((1 / 16 : ℝ) * (s_n.natDegree : ℝ)) /
                (2 : ℝ) ^ s_n.natDegree) * (2 : ℝ) ^ n := by
              refine mul_le_mul_of_nonneg_right (hinv_tot.trans ?_) (by positivity)
              exact div_le_div_of_nonneg_right hdiv_sn (by positivity)
          _ = C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (s_n.natDegree : ℝ)) := by
              rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 s_n.natDegree, mul_div_assoc,
                mul_assoc C_div1, ← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 2; ring
          _ ≤ C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hCdiv1_pos.le
      calc |∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
              (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)|
          ≤ |∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
                (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ) -
              alphaCoeff s_n * (2 : ℝ) ^ n * cTail n η_n| +
            |alphaCoeff s_n * (2 : ℝ) ^ n * cTail n η_n| := by
              linarith [abs_sub_abs_le_abs_sub
                (∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
                  (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ))
                (alphaCoeff s_n * (2 : ℝ) ^ n * cTail n η_n)]
        _ ≤ (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
            C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) :=
            add_le_add hhayes.le hmain_sn
  have hmain_diff :
      |alphaCoeff s * (∑ n ∈ Finset.range N, (2 : ℝ) ^ n * cTail n η) - S₂| ≤
        1 + C_div2 * (2 : ℝ) ^ ((N : ℝ) - (1 - ε) * (R : ℝ)) := by
    rw [sum_two_pow_mul_cTail hη_torus, hS₂_eq]
    have hα_le1 := abs_alphaCoeff_le_one hs
    by_cases hsR : s.natDegree < R
    · by_cases hηN : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ))
      · rw [ite_eq_left hηN, ite_eq_left ⟨hsR, hηN⟩,
          show alphaCoeff s * ((2 : ℝ) ^ N - 1) - alphaCoeff s * (2 : ℝ) ^ N =
            -alphaCoeff s by ring,
          abs_neg]
        exact hα_le1.trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right hηN, ite_eq_right (fun h ↦ hηN h.2), mul_neg_one, sub_zero, abs_neg]
        exact hα_le1.trans (le_add_of_nonneg_right (by positivity))
    · have hnot : ¬ (s.natDegree < R ∧ LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ))) :=
        fun h ↦ hsR h.1
      rw [ite_eq_right hnot, sub_zero]
      have hsR' : (R : ℝ) ≤ (s.natDegree : ℝ) := Nat.cast_le.mpr (not_lt.mp hsR)
      have htail_le : |(if LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ))
          then (2 : ℝ) ^ N - 1 else -1 : ℝ)| ≤ (2 : ℝ) ^ N := by
        split_ifs
        · rw [abs_of_nonneg (by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num); linarith)]
          linarith
        · norm_num; exact one_le_pow₀ (by norm_num)
      have hα_bound : |alphaCoeff s| ≤ C_div2 * (2 : ℝ) ^ ((ε - 1) * (R : ℝ)) := by
        rw [alphaCoeff_eq_moebius_div_totient s hs, abs_div,
          abs_of_pos (Nat.cast_pos.mpr (polyTotient_pos' hs) :
            (0 : ℝ) < (Polynomial.polyTotient s : ℝ))]
        have hm1 : |(UniqueFactorizationMonoid.moebius s : ℝ)| ≤ 1 := by
          exact_mod_cast abs_moebius_le_one s
        have htot_inv := inv_polyTotient_le_polyDivisorCount_div hs
        calc |(UniqueFactorizationMonoid.moebius s : ℝ)| / (Polynomial.polyTotient s : ℝ)
            ≤ 1 / (Polynomial.polyTotient s : ℝ) :=
              div_le_div_of_nonneg_right hm1 (Nat.cast_nonneg _)
          _ = (Polynomial.polyTotient s : ℝ)⁻¹ := one_div _
          _ ≤ C_div2 * (2 : ℝ) ^ (ε * (s.natDegree : ℝ)) / (2 : ℝ) ^ s.natDegree :=
              htot_inv.trans (div_le_div_of_nonneg_right (hdiv2 hs) (by positivity))
          _ = C_div2 * (2 : ℝ) ^ ((ε - 1) * (s.natDegree : ℝ)) := by
              rw [← Real.rpow_natCast 2 s.natDegree, mul_div_assoc, ← Real.rpow_sub (by norm_num)]
              congr 2; ring
          _ ≤ C_div2 * (2 : ℝ) ^ ((ε - 1) * (R : ℝ)) := by
              refine mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) hCdiv2_pos.le
      have hmul_le := mul_le_mul hα_bound htail_le (abs_nonneg _) (by positivity)
      rw [← abs_mul] at hmul_le
      refine hmul_le.trans (le_add_of_le_of_nonneg ?_ zero_le_one |>.trans_eq (add_comm _ _))
      rw [mul_assoc, ← Real.rpow_natCast 2 N, ← Real.rpow_add (by norm_num),
        show (ε - 1) * (R : ℝ) + (N : ℝ) = (N : ℝ) - (1 - ε) * (R : ℝ) by ring]
  have hsum_split : ∑ n ∈ Finset.range N, (2 : ℝ) ^ n * cTail n η =
      (∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η) +
      ∑ n ∈ Finset.Ico (N - 2 * Q) N, (2 : ℝ) ^ n * cTail n η := by
    have hu_eq : Finset.range N = Finset.range (N - 2 * Q) ∪ Finset.Ico (N - 2 * Q) N := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - 2 * Q)) (Finset.Ico (N - 2 * Q) N) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega
    rw [hu_eq, Finset.sum_union hdisj]
  have hhead_main :
      |alphaCoeff s * ∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η| ≤
        (2 : ℝ) ^ (N - 2 * Q) := by
    have hα_le1 := abs_alphaCoeff_le_one hs
    have hsum_abs : |∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η| ≤
        (2 : ℝ) ^ (N - 2 * Q) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ n ∈ Finset.range (N - 2 * Q), |(2 : ℝ) ^ n * cTail n η| ≤ (2 : ℝ) ^ n :=
        fun n _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _)]
          exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (abs_cTail_le_one n η)
      refine (Finset.sum_le_sum hterm).trans ?_
      have hgeom : ∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n = (2 : ℝ) ^ (N - 2 * Q) - 1 := by
        induction (N - 2 * Q) with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
      rw [hgeom]; linarith
    rw [abs_mul]
    exact (mul_le_mul hα_le1 hsum_abs (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hS_decomp : S₁ - S₂ =
      (∑ f ∈ polyDegreeLt (N - 2 * Q),
        (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) +
      (∑ n ∈ Finset.Ico (N - 2 * Q) N,
        ((∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
            (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) -
          alphaCoeff s * (2 : ℝ) ^ n * cTail n η)) -
      (alphaCoeff s * ∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η) +
      (alphaCoeff s * (∑ n ∈ Finset.range N, (2 : ℝ) ^ n * cTail n η) - S₂) := by
    rw [hS₁_decomp, hsum_split, mul_add, Finset.sum_sub_distrib]
    have hmul_ico : ∑ n ∈ Finset.Ico (N - 2 * Q) N, alphaCoeff s * (2 : ℝ) ^ n * cTail n η =
        alphaCoeff s * ∑ n ∈ Finset.Ico (N - 2 * Q) N, (2 : ℝ) ^ n * cTail n η := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hmul_ico]; ring
  set E : ℝ := (N : ℝ) ^ 2 *
      (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))
  have hE_ge1 : (1 : ℝ) ≤ E := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hexp_pos : 0 ≤ ((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ) := by
      have : (2 : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show 2 * Q ≤ N by dsimp only [Q]; omega)
      nlinarith
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)) :=
      Real.one_le_rpow (by norm_num) hexp_pos
    calc (1 : ℝ) = 1 ^ 2 * 1 := by norm_num
      _ ≤ (N : ℝ) ^ 2 * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ zero_le_one hN1 2) hpow zero_le_one (by positivity)
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_cast : ((N - 2 * Q : ℕ) : ℝ) = (N : ℝ) - 2 * (Q : ℝ) := by
    have hle : 2 * Q ≤ N := by dsimp only [Q]; omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  have hp1 : (N : ℝ) * (2 : ℝ) ^ (N - 2 * Q) ≤ E := by
    rw [← Real.rpow_natCast 2 (N - 2 * Q), hQ_cast]
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ 2 := le_self_pow₀ hN_ge_one (by omega)
    have h2 : (2 : ℝ) ^ ((N : ℝ) - 2 * (Q : ℝ)) ≤
        (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show 0 ≤ ε * (R : ℝ) by positivity])
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hp2 : (2 : ℝ) ^ (N - 2 * Q) ≤ E := by
    calc (2 : ℝ) ^ (N - 2 * Q) ≤ (N : ℝ) * (2 : ℝ) ^ (N - 2 * Q) :=
          le_mul_of_one_le_left (by positivity) hN_ge_one
      _ ≤ E := hp1
  have hp3 : (N : ℝ) - 2 * (Q : ℝ) = (N : ℝ) - 2 * ((N / 8 : ℕ) : ℝ) := rfl
  have hico_le : ∑ n ∈ Finset.Ico (N - 2 * Q) N,
        ((n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
          C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ))) ≤
      (9 + C_div1) * E := by
    have hterm : ∀ n ∈ Finset.Ico (N - 2 * Q) N,
        (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
          C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) ≤
        (9 + C_div1) * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ico.mp hn).2.le
      have hn_real : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hnN
      have h34_le : (3 * (n : ℝ) + 5) / 4 ≤ ((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ) + 3 := by
        have hQ_le : 8 * (Q : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (show 8 * Q ≤ N by dsimp only [Q]; omega)
        have hR_nonneg : 0 ≤ ε * (R : ℝ) := by positivity
        linarith
      have h58_le : (n : ℝ) - (15 / 16 : ℝ) * (M : ℝ) ≤
          ((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ) := by
        have hQM : 2 * (Q : ℝ) ≤ (15 / 16 : ℝ) * (M : ℝ) := by
          have : 8 * Q ≤ N := by dsimp only [Q]; omega
          have : 3 * Q ≤ M := by dsimp only [Q, M]; omega
          have h1 : (3 : ℝ) * (Q : ℝ) ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have hR_nonneg : 0 ≤ ε * (R : ℝ) := by positivity
        linarith
      have ht1 : (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) ≤
          8 * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) := by
        calc (n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4)
            ≤ (N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ) + 3) :=
              mul_le_mul hn_real (Real.rpow_le_rpow_of_exponent_le (by norm_num) h34_le)
                (by positivity) (by positivity)
          _ = 8 * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) := by
              rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]; ring
      have ht2 : C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)) ≤
          C_div1 * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) := by
        calc C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ))
            ≤ C_div1 * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h58_le)
                hCdiv1_pos.le
          _ ≤ C_div1 * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hN_ge_one)
                hCdiv1_pos.le
      have hNpos : 0 ≤ (N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)) := by
        positivity
      linarith
    calc ∑ n ∈ Finset.Ico (N - 2 * Q) N,
          ((n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
            C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)))
        ≤ ∑ _n ∈ Finset.Ico (N - 2 * Q) N,
            (9 + C_div1) * ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ))) :=
          Finset.sum_le_sum hterm
      _ ≤ (N : ℝ) * ((9 + C_div1) *
            ((N : ℝ) * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.Ico_subset_Ico_left (Nat.zero_le _))).trans_eq
            (Nat.card_Ico 0 N |>.trans (Nat.sub_zero N))
      _ = (9 + C_div1) * E := by dsimp only [E]; ring
  have hp4 : C_div2 * (2 : ℝ) ^ ((N : ℝ) - (1 - ε) * (R : ℝ)) ≤ C_div2 * E := by
    refine mul_le_mul_of_nonneg_left ?_ hCdiv2_pos.le
    have hR2Q : (N : ℝ) - (1 - ε) * (R : ℝ) ≤ ((N : ℝ) - 2 * (Q : ℝ)) + ε * (R : ℝ) := by
      have h2Q_le_R : 2 * Q ≤ R := by dsimp only [Q, R]; omega
      have : (2 : ℝ) * (Q : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2Q_le_R
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hR2Q).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN_ge_one))
  rw [hsplit_eq, hS_decomp]
  calc |∑ f ∈ polyDegreeLt (N - 2 * Q),
          (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ) +
        ∑ n ∈ Finset.Ico (N - 2 * Q) N,
          ((∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
              (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) -
            alphaCoeff s * (2 : ℝ) ^ n * cTail n η) -
        alphaCoeff s * ∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η +
        (alphaCoeff s * ∑ n ∈ Finset.range N, (2 : ℝ) ^ n * cTail n η - S₂)|
      ≤ |∑ f ∈ polyDegreeLt (N - 2 * Q),
            (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)| +
          |∑ n ∈ Finset.Ico (N - 2 * Q) N,
            ((∑ f ∈ (polyDegreeLt (n + 1)).filter (fun f ↦ f.natDegree = n),
                (vonMangoldtDeg f : ℝ) * addCharInf (polyToLaurentInf f * θ)) -
              alphaCoeff s * (2 : ℝ) ^ n * cTail n η)| +
          |alphaCoeff s * ∑ n ∈ Finset.range (N - 2 * Q), (2 : ℝ) ^ n * cTail n η| +
          |alphaCoeff s * ∑ n ∈ Finset.range N, (2 : ℝ) ^ n * cTail n η - S₂| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (N : ℝ) * (2 : ℝ) ^ (N - 2 * Q) +
          (∑ n ∈ Finset.Ico (N - 2 * Q) N,
            ((n : ℝ) * (2 : ℝ) ^ ((3 * (n : ℝ) + 5) / 4) +
              C_div1 * (2 : ℝ) ^ ((n : ℝ) - (15 / 16 : ℝ) * (M : ℝ)))) +
          (2 : ℝ) ^ (N - 2 * Q) +
          (1 + C_div2 * (2 : ℝ) ^ ((N : ℝ) - (1 - ε) * (R : ℝ))) := by
        refine add_le_add (add_le_add (add_le_add hlow_bound ?_) hhead_main) hmain_diff
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hslice_err)
    _ ≤ E + (9 + C_div1) * E + E + (E + C_div2 * E) := by
        linarith [hp1, hp2, hico_le, hE_ge1, hp4]
    _ = C * E := by dsimp only [C]; ring

private theorem abs_sum_psiFun_sub_psiPrimeFun_le_lt {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ θ ∈ torusInf,
      |∑ f ∈ polyDegreeLt N,
          (psiFun N (N / 8) f - psiPrimeFun N (N / 4) (N / 8) f) *
            addCharInf (polyToLaurentInf f * θ)| ≤
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ)) := by
  classical
  set ε₁ : ℝ := ε / 2
  obtain ⟨C₁, hC₁_pos, htorus⟩ :=
    abs_sum_vonMangoldt_sub_lambdaTrunc_torus_le (show 0 < ε₁ by positivity)
      (by dsimp only [ε₁]; linarith)
  obtain ⟨C₂, k₂, hC₂_pos, htr_unif⟩ := abs_sum_psiFun_sub_psiPrimeFun_le_of_uniform
  set δ : ℝ := ε / 2
  obtain ⟨N_poly, hpoly⟩ := poly_pow_le_rpow (k := k₂ + 2) (show 0 < δ by positivity)
    (3 * (C₁ * C₂))
  obtain ⟨N_eps, hN_eps⟩ := exists_nat_ge (3 / ε)
  refine ⟨max (max N_poly N_eps) 16, fun {N} hN θ _ ↦ ?_⟩
  have hN16 : 16 ≤ N := (le_max_right (max N_poly N_eps) 16).trans hN
  have hN_poly : N_poly ≤ N :=
    (le_max_left N_poly N_eps).trans ((le_max_left _ 16).trans hN)
  have hN_eps_le : N_eps ≤ N :=
    (le_max_right N_poly N_eps).trans ((le_max_left _ 16).trans hN)
  set R : ℕ := N / 4; set Q : ℕ := N / 8
  have hQ_pos : 1 ≤ Q := by dsimp only [Q]; omega
  set B : ℝ := C₁ * ((N : ℝ) ^ 2 * (2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)))
  have hsup : ∀ s ∈ polyDegreeLt Q, ∀ t ∈ polyDegreeLt s.natDegree, IsCoprime s t →
      |∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) *
        addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s))| ≤ B := by
    intro s _ t _ _
    have hsum_eq : ∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) *
          addCharInf (polyToLaurentInf f * (θ + fracToLaurentInf t s)) =
        ∑ f ∈ polyDegreeLt N, ((vonMangoldtDeg f : ℝ) - lambdaTrunc R f) *
          addCharInf (polyToLaurentInf f * LaurentSeries.infFracPart (ZMod 2)
            (θ + fracToLaurentInf t s)) :=
      Finset.sum_congr rfl fun f _ ↦ by rw [addCharInf_polyToLaurentInf_mul_eq_infFracPart]
    rw [hsum_eq]
    exact htorus hN16 _ (infFracPart_mem_torusInf _)
  have htr := htr_unif (by omega : 1 ≤ N) hQ_pos θ (by positivity : 0 ≤ B) hsup
  have hpoly_N := hpoly N hN_poly
  have hQ_le_N : (Q : ℝ) ^ k₂ ≤ (N : ℝ) ^ k₂ :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) (Nat.cast_le.mpr (by dsimp only [Q]; omega)) k₂
  have hexp_le : (((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) + (Q : ℝ) + δ * (N : ℝ) ≤
      (N : ℝ) - (1 / 8 - ε) * (N : ℝ) := by
    have h1 : (N : ℝ) ≤ 8 * (Q : ℝ) + 7 := by
      exact_mod_cast (show N ≤ 8 * Q + 7 by dsimp only [Q]; omega)
    have h2 : 4 * (R : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 4 * R ≤ N by dsimp only [R]; omega)
    have h3 : (3 : ℝ) ≤ ε * (N : ℝ) := by
      have hle : 3 / ε ≤ (N : ℝ) := hN_eps.trans (Nat.cast_le.mpr hN_eps_le)
      linarith [(div_le_iff₀ hε).mp hle]
    have h4 : ε₁ * (R : ℝ) ≤ ε₁ * ((N : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp only [ε₁, δ] at h4 ⊢
    linarith
  calc |∑ f ∈ polyDegreeLt N,
          (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ)|
      ≤ C₂ * B * (2 : ℝ) ^ Q * (Q : ℝ) ^ k₂ := htr
    _ ≤ (C₁ * C₂) * (N : ℝ) ^ (k₂ + 2) *
          (2 : ℝ) ^ ((((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) + (Q : ℝ)) := by
        calc C₂ * B * (2 : ℝ) ^ Q * (Q : ℝ) ^ k₂
            ≤ C₂ * B * (2 : ℝ) ^ Q * (N : ℝ) ^ k₂ := by gcongr
          _ = (C₁ * C₂) * ((N : ℝ) ^ 2 * (N : ℝ) ^ k₂) *
                ((2 : ℝ) ^ (((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) * (2 : ℝ) ^ Q) := by
              dsimp only [B]; ring
          _ = (C₁ * C₂) * (N : ℝ) ^ (k₂ + 2) *
                (2 : ℝ) ^ ((((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) + (Q : ℝ)) := by
              rw [← pow_add, show 2 + k₂ = k₂ + 2 by omega, ← Real.rpow_natCast 2 Q,
                ← Real.rpow_add (by norm_num)]
    _ ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ (δ * (N : ℝ)) *
          (2 : ℝ) ^ ((((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) + (Q : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = (1 / 3 : ℝ) *
          (2 : ℝ) ^ ((((N : ℝ) - 2 * (Q : ℝ)) + ε₁ * (R : ℝ)) + (Q : ℝ) + δ * (N : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
    _ ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by norm_num)

/-- Proposition `\label{original_3_1}` (Section 6): for every $\varepsilon > 0$,
for all sufficiently large $N$, and all $\theta \in \mathbf{T}$,
$$\left|\sum_{f \in G_N} (\Psi(f) - \Psi'(f)) e(f\theta)\right| \le \frac{1}{3} 2^{N - K}$$
where $R = \lfloor N/4 \rfloor$, $Q = \lfloor N/8 \rfloor$, and
$K = (\frac{1}{8} - \varepsilon) N$. -/
theorem abs_sum_psiFun_sub_psiPrimeFun_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N → ∀ θ ∈ torusInf,
      |∑ f ∈ polyDegreeLt N,
          (psiFun N (N / 8) f - psiPrimeFun N (N / 4) (N / 8) f) *
            addCharInf (polyToLaurentInf f * θ)| ≤
        (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ)) := by
  set ε' : ℝ := min ε (1 / 16)
  obtain ⟨N₀, hN₀⟩ := abs_sum_psiFun_sub_psiPrimeFun_le_lt (lt_min hε (by norm_num))
    (lt_of_le_of_lt (min_le_right ε (1 / 16)) (by norm_num))
  refine ⟨N₀, fun {N} hN θ hθ ↦ (hN₀ hN θ hθ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    nlinarith [min_le_left ε (1 / 16), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) (by positivity)

end Prop31

/-! ### 2. Section 3 (`\label{section_van_der_corput}`): Van der Corput Property & Reduction -/

section VanDerCorput

private theorem modByMonic_mem_filter_isCoprime' {u s : (ZMod 2)[X]}
    (hs : s ≠ 0) (hcop : IsCoprime u s) [DecidablePred (IsCoprime s)] :
    u %ₘ s ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) :=
  Finset.mem_filter.mpr ⟨by
    rw [mem_polyDegreeLt, ← Polynomial.degree_eq_natDegree hs]
    exact Polynomial.degree_modByMonic_lt u (monic_of_ne_zero hs), by
    obtain ⟨a, b, hab⟩ := hcop.symm
    exact ⟨a + b * (u /ₘ s), b, by
      have hdiv := Polynomial.modByMonic_add_div u s; linear_combination hab + b * hdiv⟩⟩

private theorem log_add_two_le_sixteenth (C₁ C₂ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |C₁| * Real.log ((N : ℝ) + 2) + |C₂| ≤ (1 / 16 : ℝ) * (N : ℝ) := by
  set M : ℝ := 128 * |C₁|
  obtain ⟨N_a, hNa⟩ := exists_nat_ge (M ^ 2 + 2)
  obtain ⟨N_b, hNb⟩ := exists_nat_ge (32 * |C₂|)
  refine ⟨max N_a N_b, fun N hN ↦ ?_⟩
  have hN_a : M ^ 2 + 2 ≤ (N : ℝ) :=
    hNa.trans (Nat.cast_le.mpr ((le_max_left N_a N_b).trans hN))
  have hN_b : 32 * |C₂| ≤ (N : ℝ) :=
    hNb.trans (Nat.cast_le.mpr ((le_max_right N_a N_b).trans hN))
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith [sq_nonneg M]
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ 2 * Real.sqrt ((N : ℝ) + 2) := by
    have hsq : Real.log ((N : ℝ) + 2) = 2 * Real.log (Real.sqrt ((N : ℝ) + 2)) := by
      conv_lhs => rw [← Real.sq_sqrt hN_pos.le, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)]
  have hsqrt_le : Real.sqrt ((N : ℝ) + 2) ≤ 2 * Real.sqrt (N : ℝ) := by
    have h4 : (N : ℝ) + 2 ≤ 4 * (N : ℝ) := by linarith
    calc Real.sqrt ((N : ℝ) + 2) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt h4
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num]
      _ = 2 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hM_sqrt : 128 * |C₁| ≤ Real.sqrt (N : ℝ) := by
    have hM_sq : M ^ 2 ≤ (N : ℝ) := by linarith
    exact (Real.sqrt_sq (by positivity : 0 ≤ M)).symm.trans_le (Real.sqrt_le_sqrt hM_sq)
  have hsqrt_mul : 4 * |C₁| * Real.sqrt (N : ℝ) ≤ (1 / 32 : ℝ) * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hM_sqrt (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at hmul
    linarith
  have hC₁_term : |C₁| * Real.log ((N : ℝ) + 2) ≤ (1 / 32 : ℝ) * (N : ℝ) :=
    (mul_le_mul_of_nonneg_left (hlog_le.trans (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)))
      (abs_nonneg C₁)).trans (by linarith)
  linarith

/-- Theorem `\label{original_2_1}` (Section 3, van der Corput property): for every
$\varepsilon > 0$, there exists an absolute constant $c > 0$ (namely $c = \frac{7}{15}$)
and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$, there exists a weight function
$\Psi : \mathbf{F}_2[x] \to \mathbb{R}$ supported on $\{r - 1 : r \in G_N,\, r \text{ prime}\}$
satisfying $\sum_{f \in G_N} \Psi(f) e(f\theta) \ge -2^{(7/8 + \varepsilon) N}$ for all
$\theta \in \mathbf{T}$ and $\sum_{f \in G_N} \Psi(f) \ge c \cdot 2^N$. -/
theorem exists_vanDerCorput_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∃ Ψ : (ZMod 2)[X] → ℝ,
        (∀ f : (ZMod 2)[X],
          (¬ ∃ r ∈ polyDegreeLt N, Irreducible r ∧ f = r - 1) → Ψ f = 0) ∧
        (∀ θ ∈ torusInf,
          -((2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ))) ≤
            ∑ f ∈ polyDegreeLt N, Ψ f * addCharInf (polyToLaurentInf f * θ)) ∧
        c * (2 : ℝ) ^ N ≤ ∑ f ∈ polyDegreeLt N, Ψ f := by
  classical
  set ε' : ℝ := min ε (1 / 16)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'16 : ε' ≤ 1 / 16 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨N₁, hN₁⟩ := abs_sum_psiFun_sub_psiPrimeFun_le hε'
  obtain ⟨C₁, C₂, hmajor⟩ := exists_majorArc_of_large_expSum hε'
  obtain ⟨N₂, hN₂⟩ := abs_betaTrunc_sub_betaCoeff_le (C₁ := C₁) (C₂ := C₂) hε'
  obtain ⟨N₃, hN₃⟩ := log_add_two_le_sixteenth C₁ C₂
  refine ⟨7 / 15, by norm_num, max (max N₁ N₂) (max N₃ 16), fun {N} hN ↦ ?_⟩
  have hN_1 : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hN)
  have hN_2 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hN)
  have hN_3 : N₃ ≤ N := (le_max_left N₃ 16).trans ((le_max_right _ _).trans hN)
  have hN16 : 16 ≤ N := (le_max_right N₃ 16).trans ((le_max_right _ _).trans hN)
  set R : ℕ := N / 4; set Q : ℕ := N / 8
  set K : ℝ := (1 / 8 - ε') * (N : ℝ)
  refine ⟨psiFun N Q, ?_, ?_, ?_⟩
  · intro f hf
    rw [psiFun_def]
    by_cases hmem : f ∈ polyDegreeLt N
    · rw [ite_eq_left hmem]
      by_cases hirr : Irreducible (f + 1)
      · exfalso; apply hf
        have h1_mem : (1 : (ZMod 2)[X]) ∈ polyDegreeLt N := by
          rw [mem_polyDegreeLt, Polynomial.degree_one]
          exact WithBot.coe_lt_coe.mpr ((by decide : 0 < 16).trans_le hN16)
        exact ⟨f + 1, add_mem_polyDegreeLt hmem h1_mem, hirr, (add_sub_cancel_right f 1).symm⟩
      · rw [vonMangoldtDeg_of_not_irreducible hirr, Nat.cast_zero, zero_mul]
    · rw [ite_eq_right hmem]
  · intro θ hθ
    have hdiff := (abs_le.mp (hN₁ hN_1 θ hθ)).1
    have hsplit : ∑ f ∈ polyDegreeLt N,
          (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * θ) =
        (∑ f ∈ polyDegreeLt N, psiFun N Q f * addCharInf (polyToLaurentInf f * θ)) -
          (∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit] at hdiff
    have hε'_lb : -((2 : ℝ) ^ ((N : ℝ) - K)) ≤
        ∑ f ∈ polyDegreeLt N, psiFun N Q f * addCharInf (polyToLaurentInf f * θ) := by
      by_cases hsmall : |∑ f ∈ polyDegreeLt N,
          psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ)| <
          (1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - K)
      · have hS' := (abs_lt.mp hsmall).1
        have h2NK : 0 ≤ (2 : ℝ) ^ ((N : ℝ) - K) := by positivity
        linarith
      · push Not at hsmall
        have hsmall' : |(1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - K)| ≤
            |∑ f ∈ polyDegreeLt N,
              psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ)| := by
          rwa [abs_of_pos (by positivity)]
        obtain ⟨s, u, hs, _, hcop, hs_lt, hs_deg, hη_lt⟩ :=
          hmajor ((by decide : 1 ≤ 16).trans hN16) hsmall'
        set η : LaurentSeries (ZMod 2) := θ - fracToLaurentInf u s
        have hθ_eq : θ = -fracToLaurentInf u s + η := by
          rw [fracToLaurentInf_eq_neg']; dsimp only [η]; ring
        have hRQ_N : R + Q + (R + Q) ≤ N := by dsimp only [R, Q]; omega
        have hS'_eq := sum_psiPrimeFun_addCharInf_eq_majorArc hRQ_N hs hcop hs_lt.le hθ_eq hη_lt
        have hu_mem := modByMonic_mem_filter_isCoprime' hs hcop
        have hbeta_diff := (abs_le.mp (hN₂ hN_2 hs hu_mem hs_deg)).1
        rw [betaTrunc_mod_left', betaCoeff_mod_left'] at hbeta_diff
        have hbeta_nn := betaCoeff_nonneg R u s
        have hbeta_lb : -(1 / 5 : ℝ) * (2 : ℝ) ^ (-K) ≤ betaTrunc R Q u s := by linarith
        have h2N_pos : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
        have hmul := mul_le_mul_of_nonneg_right hbeta_lb h2N_pos
        have hpow_eq : -(1 / 5 : ℝ) * (2 : ℝ) ^ (-K) * (2 : ℝ) ^ N =
            -(1 / 5 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - K) := by
          rw [mul_assoc, ← Real.rpow_natCast 2 N, ← Real.rpow_add (by norm_num),
            show -K + (N : ℝ) = (N : ℝ) - K by ring]
        rw [hpow_eq, ← hS'_eq] at hmul
        have h2NK : 0 ≤ (2 : ℝ) ^ ((N : ℝ) - K) := by positivity
        linarith
    have hexp_le : (N : ℝ) - K ≤ (N : ℝ) - (1 / 8 - ε) * (N : ℝ) := by
      dsimp only [K]; nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    exact (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)).trans hε'_lb
  · have hsum_0 : ∑ f ∈ polyDegreeLt N, psiFun N Q f =
        ∑ f ∈ polyDegreeLt N, psiFun N Q f * addCharInf (polyToLaurentInf f * 0) := by
      simp [addCharInf_zero]
    have hsum'_0 : ∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f =
        ∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * 0) := by
      simp [addCharInf_zero]
    have hdiff := (abs_le.mp (hN₁ hN_1 0 zero_mem_torusInf)).1
    have hsplit : ∑ f ∈ polyDegreeLt N,
          (psiFun N Q f - psiPrimeFun N R Q f) * addCharInf (polyToLaurentInf f * 0) =
        (∑ f ∈ polyDegreeLt N, psiFun N Q f) -
          (∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← hsum_0, ← hsum'_0]
    rw [hsplit] at hdiff
    have hRQ_N : R + Q + (R + Q) ≤ N := by dsimp only [R, Q]; omega
    have h0_eq : (0 : LaurentSeries (ZMod 2)) = -fracToLaurentInf 0 1 + 0 := by simp
    have h0_norm : LaurentSeries.infNorm 2 (0 : LaurentSeries (ZMod 2)) <
        (2 : ℝ) ^ (-(N : ℤ)) := by
      rw [LaurentSeries.infNorm_zero]; positivity
    have hS'_eq := sum_psiPrimeFun_addCharInf_eq_majorArc hRQ_N one_ne_zero
      (isCoprime_zero_left.mpr isUnit_one) (by simp) h0_eq h0_norm
    rw [← hsum'_0] at hS'_eq
    have h0_mem : (0 : (ZMod 2)[X]) ∈
        (polyDegreeLt (1 : (ZMod 2)[X]).natDegree).filter (IsCoprime (1 : (ZMod 2)[X])) :=
      Finset.mem_filter.mpr ⟨zero_mem_polyDegreeLt _, isCoprime_one_left⟩
    have h1_deg : ((1 : (ZMod 2)[X]).natDegree : ℝ) ≤
        (1 + ε') * K + C₁ * Real.log ((N : ℝ) + 2) + C₂ := by
      rw [Polynomial.natDegree_one, Nat.cast_zero]
      have hlog_bnd := hN₃ N hN_3
      have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N])
      have hC_bnd : -(C₁ * Real.log ((N : ℝ) + 2) + C₂) ≤ (1 / 16 : ℝ) * (N : ℝ) := by
        have h1 := neg_le_abs (C₁ * Real.log ((N : ℝ) + 2))
        have h2 := neg_le_abs C₂
        rw [abs_mul, abs_of_nonneg hlog_nn] at h1
        linarith
      have hK_lb : (1 / 16 : ℝ) * (N : ℝ) ≤ (1 + ε') * K := by
        have hcoeff : (1 / 16 : ℝ) ≤ (1 + ε') * (1 / 8 - ε') := by
          nlinarith [hε'.le, hε'16, mul_nonneg hε'.le (sub_nonneg.mpr hε'16)]
        dsimp only [K]
        exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg N)).trans_eq (by ring)
      linarith
    have hbeta_diff := (abs_le.mp (hN₂ hN_2 one_ne_zero h0_mem h1_deg)).1
    have hbeta_1 := one_le_betaCoeff_zero_one R
    have hbeta_lb : 1 - (1 / 5 : ℝ) * (2 : ℝ) ^ (-K) ≤ betaTrunc R Q 0 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hbeta_lb (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)
    have hpow_eq : (1 - (1 / 5 : ℝ) * (2 : ℝ) ^ (-K)) * (2 : ℝ) ^ N =
        (2 : ℝ) ^ N - (1 / 5 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - K) := by
      rw [sub_mul, one_mul, mul_assoc, ← Real.rpow_natCast 2 N, ← Real.rpow_add (by norm_num),
        show -K + (N : ℝ) = (N : ℝ) - K by ring]
    rw [hpow_eq, ← hS'_eq] at hmul
    have hK_nn : 0 ≤ K := by
      dsimp only [K]
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    have h2NK_le : (2 : ℝ) ^ ((N : ℝ) - K) ≤ (2 : ℝ) ^ N := by
      rw [← Real.rpow_natCast 2 N]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith

/-- Deduction of Sárközy's density bound from the van der Corput weight (Section 3,
lines 221–238): given a weight $\Psi$ satisfying the three conditions of Theorem
`\label{original_2_1}`, any subset $A \subseteq G_N$ such that $A - A$ avoids $\{r - 1 :
r \text{ irreducible}\}$ satisfies $|A| \le \frac{1}{c} 2^{(\frac{7}{8} + \varepsilon) N}$. -/
theorem sarkozy_of_vanDerCorput {ε c : ℝ} (hc : 0 < c) {N : ℕ}
    {Ψ : (ZMod 2)[X] → ℝ}
    (hsupp : ∀ f : (ZMod 2)[X], (¬ ∃ r ∈ polyDegreeLt N, Irreducible r ∧ f = r - 1) → Ψ f = 0)
    (hlb : ∀ θ ∈ torusInf,
      -((2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ))) ≤
        ∑ f ∈ polyDegreeLt N, Ψ f * addCharInf (polyToLaurentInf f * θ))
    (hmean : c * (2 : ℝ) ^ N ≤ ∑ f ∈ polyDegreeLt N, Ψ f)
    {A : Finset (ZMod 2)[X]} (hA_sub : A ⊆ polyDegreeLt N)
    (hA_free : ∀ g₁ ∈ A, ∀ g₂ ∈ A, ∀ r : (ZMod 2)[X], Irreducible r → g₁ - g₂ ≠ r - 1) :
    (A.card : ℝ) ≤ (1 / c) * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) := by
  classical
  set K : ℝ := (1 / 8 - ε) * (N : ℝ)
  set D : ℝ := (2 : ℝ) ^ ((N : ℝ) - K) + ∑ f ∈ polyDegreeLt N, Ψ f
  have h2NK_pos : 0 < (2 : ℝ) ^ ((N : ℝ) - K) := Real.rpow_pos_of_pos (by norm_num) _
  have hD_lb : c * (2 : ℝ) ^ N ≤ D := by dsimp only [D]; linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hc (by positivity)) hD_lb
  set T : LaurentSeries (ZMod 2) → ℝ := fun θ ↦
    ((2 : ℝ) ^ ((N : ℝ) - K) + ∑ d ∈ polyDegreeLt N, Ψ d * addCharInf (polyToLaurentInf d * θ)) / D
  have hT_zero : T 0 = 1 := by
    dsimp only [T]
    simp only [mul_zero, addCharInf_zero, mul_one]
    exact div_self hD_pos.ne'
  have hT_nonneg : ∀ θ : LaurentSeries (ZMod 2), 0 ≤ T θ := fun θ ↦ by
    dsimp only [T]
    refine div_nonneg ?_ hD_pos.le
    have hθ_eq : ∑ d ∈ polyDegreeLt N, Ψ d * addCharInf (polyToLaurentInf d * θ) =
        ∑ d ∈ polyDegreeLt N,
          Ψ d * addCharInf (polyToLaurentInf d * LaurentSeries.infFracPart (ZMod 2) θ) :=
      Finset.sum_congr rfl fun d _ ↦ by rw [addCharInf_polyToLaurentInf_mul_eq_infFracPart]
    rw [hθ_eq]
    linarith [hlb (LaurentSeries.infFracPart (ZMod 2) θ) (infFracPart_mem_torusInf θ)]
  set a₀ : ℝ := (2 : ℝ) ^ ((N : ℝ) - K) / D
  have ha₀_nonneg : 0 ≤ a₀ := by positivity
  set S : ℝ := ∑ f ∈ polyDegreeLt N,
    (∑ g ∈ A, addCharInf (fracToLaurentInf (f * g) (Polynomial.X ^ N))) ^ 2 *
      T (fracToLaurentInf f (Polynomial.X ^ N))
  have hA_sq_le : (A.card : ℝ) ^ 2 ≤ S := by
    have h0_term : (A.card : ℝ) ^ 2 =
        (∑ g ∈ A, addCharInf (fracToLaurentInf (0 * g) (Polynomial.X ^ N))) ^ 2 *
          T (fracToLaurentInf 0 (Polynomial.X ^ N)) := by
      simp [hT_zero]
    rw [h0_term]
    exact Finset.single_le_sum
      (f := fun f ↦ (∑ g ∈ A, addCharInf (fracToLaurentInf (f * g) (Polynomial.X ^ N))) ^ 2 *
        T (fracToLaurentInf f (Polynomial.X ^ N)))
      (fun f _ ↦ mul_nonneg (sq_nonneg _) (hT_nonneg _)) (zero_mem_polyDegreeLt N)
  have hXN_ne : (Polynomial.X ^ N : (ZMod 2)[X]) ≠ 0 := pow_ne_zero N Polynomial.X_ne_zero
  have hXN_deg : (Polynomial.X ^ N : (ZMod 2)[X]).natDegree = N := Polynomial.natDegree_X_pow N
  have hdvd_eq_zero : ∀ w ∈ polyDegreeLt N, ((Polynomial.X ^ N ∣ w) ↔ w = 0) := fun w hw ↦ by
    refine ⟨fun hdvd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero _⟩
    by_contra hw0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hw0
    have hlt := (mem_polyDegreeLt_iff_natDegree_lt hw0).mp hw
    omega
  have horth_diff : ∀ g₁ ∈ A, ∀ g₂ ∈ A,
      ∑ f ∈ polyDegreeLt N,
        addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
          addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) =
      if g₁ = g₂ then (2 : ℝ) ^ N else 0 := fun g₁ hg₁ g₂ hg₂ ↦ by
    have hprod : ∀ f : (ZMod 2)[X],
        addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
          addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) =
        addCharInf (fracToLaurentInf ((g₁ - g₂) * f) (Polynomial.X ^ N)) := fun f ↦ by
      rw [← addCharInf_neg (fracToLaurentInf (f * g₂) _), ← addCharInf_add,
        ← fracToLaurentInf_neg_left', ← fracToLaurentInf_add_left]
      congr 2; ring
    simp_rw [hprod]
    have hsum := sum_addCharInf_polyDegreeLt_mul_inv_eq hXN_ne (g₁ - g₂)
    rw [hXN_deg] at hsum
    rw [hsum, hdvd_eq_zero (g₁ - g₂) (sub_mem_polyDegreeLt (hA_sub hg₁) (hA_sub hg₂)),
      sub_eq_zero]
    by_cases h : g₁ = g₂ <;> simp [h]
  have horth_shift : ∀ d ∈ polyDegreeLt N, Ψ d ≠ 0 → ∀ g₁ ∈ A, ∀ g₂ ∈ A,
      ∑ f ∈ polyDegreeLt N,
        addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
          addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
          addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N)) = 0 :=
    fun d hd hΨ g₁ hg₁ g₂ hg₂ ↦ by
    have hr_ex : ∃ r ∈ polyDegreeLt N, Irreducible r ∧ d = r - 1 := by
      by_contra hnot; exact hΨ (hsupp d hnot)
    obtain ⟨r, _, hr_irr, rfl⟩ := hr_ex
    have hprod : ∀ f : (ZMod 2)[X],
        addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
          addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
          addCharInf (polyToLaurentInf (r - 1) * fracToLaurentInf f (Polynomial.X ^ N)) =
        addCharInf (fracToLaurentInf ((g₁ - g₂ - (r - 1)) * f) (Polynomial.X ^ N)) := fun f ↦ by
      rw [fracToLaurentInf_mul_left,
        ← addCharInf_neg (fracToLaurentInf (f * g₂) _),
        ← addCharInf_neg (fracToLaurentInf ((r - 1) * f) _),
        ← addCharInf_add, ← addCharInf_add,
        ← fracToLaurentInf_neg_left', ← fracToLaurentInf_neg_left',
        ← fracToLaurentInf_add_left, ← fracToLaurentInf_add_left]
      congr 2; ring
    simp_rw [hprod]
    have hsum := sum_addCharInf_polyDegreeLt_mul_inv_eq hXN_ne (g₁ - g₂ - (r - 1))
    rw [hXN_deg] at hsum
    have hmem : g₁ - g₂ - (r - 1) ∈ polyDegreeLt N :=
      sub_mem_polyDegreeLt (sub_mem_polyDegreeLt (hA_sub hg₁) (hA_sub hg₂)) hd
    have hne0 : g₁ - g₂ - (r - 1) ≠ 0 :=
      sub_ne_zero.mpr (hA_free g₁ hg₁ g₂ hg₂ r hr_irr)
    rw [hsum, ite_eq_right ((hdvd_eq_zero _ hmem).not.mpr hne0)]
  have hS_eq : S = (2 : ℝ) ^ N * a₀ * (A.card : ℝ) := by
    have hterm_sq : ∀ f : (ZMod 2)[X],
        (∑ g ∈ A, addCharInf (fracToLaurentInf (f * g) (Polynomial.X ^ N))) ^ 2 *
          T (fracToLaurentInf f (Polynomial.X ^ N)) =
        a₀ * (∑ g₁ ∈ A, ∑ g₂ ∈ A,
          addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
            addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N))) +
        ∑ d ∈ polyDegreeLt N, (Ψ d / D) * (∑ g₁ ∈ A, ∑ g₂ ∈ A,
          addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
            addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
            addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N))) := fun f ↦ by
      rw [sq, Finset.sum_mul_sum]
      dsimp only [T, a₀]
      rw [add_div, mul_add]
      congr 1
      · rw [mul_comm]
      · rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        calc (∑ g₁ ∈ A, ∑ g₂ ∈ A,
                addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
                  addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N))) *
              (Ψ d * addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N))) / D
            = (Ψ d / D) * ((∑ g₁ ∈ A, ∑ g₂ ∈ A,
                addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
                  addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N))) *
                addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N))) := by
              ring
          _ = (Ψ d / D) * ∑ g₁ ∈ A, ∑ g₂ ∈ A,
                addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
                  addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
                  addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N)) := by
              congr 1; simp_rw [Finset.sum_mul]
    dsimp only [S]
    simp_rw [hterm_sq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmain_part : ∑ f ∈ polyDegreeLt N, ∑ g₁ ∈ A, ∑ g₂ ∈ A,
          addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
            addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) =
        (2 : ℝ) ^ N * (A.card : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ g₁ ∈ A, ∑ f ∈ polyDegreeLt N, ∑ g₂ ∈ A,
              addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
                addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N))
          = ∑ g₁ ∈ A, ∑ g₂ ∈ A, ∑ f ∈ polyDegreeLt N,
              addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
                addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ g₁ ∈ A, ∑ g₂ ∈ A, (if g₁ = g₂ then (2 : ℝ) ^ N else 0) :=
            Finset.sum_congr rfl fun g₁ hg₁ ↦
              Finset.sum_congr rfl fun g₂ hg₂ ↦ horth_diff g₁ hg₁ g₂ hg₂
        _ = ∑ g₁ ∈ A, (2 : ℝ) ^ N := by
            refine Finset.sum_congr rfl fun g₁ hg₁ ↦ ?_
            rw [Finset.sum_ite_eq, ite_eq_left hg₁]
        _ = (2 : ℝ) ^ N * (A.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have herr_part : ∑ f ∈ polyDegreeLt N, ∑ d ∈ polyDegreeLt N, (Ψ d / D) *
          (∑ g₁ ∈ A, ∑ g₂ ∈ A,
            addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
              addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
              addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [← Finset.mul_sum]
      by_cases hΨ : Ψ d = 0
      · simp [hΨ]
      · suffices h0 : ∑ f ∈ polyDegreeLt N, ∑ g₁ ∈ A, ∑ g₂ ∈ A,
            addCharInf (fracToLaurentInf (f * g₁) (Polynomial.X ^ N)) *
              addCharInf (fracToLaurentInf (f * g₂) (Polynomial.X ^ N)) *
              addCharInf (polyToLaurentInf d * fracToLaurentInf f (Polynomial.X ^ N)) = 0 by
          rw [h0, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun g₁ hg₁ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun g₂ hg₂ ↦ horth_shift d hd hΨ g₁ hg₁ g₂ hg₂
    rw [hmain_part, herr_part, add_zero]; ring
  have hA_le_mul : (A.card : ℝ) ≤ (2 : ℝ) ^ N * a₀ := by
    rcases Nat.eq_zero_or_pos A.card with hcard0 | hcard_pos
    · rw [hcard0, Nat.cast_zero]; positivity
    · have hcard_rpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have hsq_le := hA_sq_le.trans_eq hS_eq
      rw [sq] at hsq_le
      exact le_of_mul_le_mul_right hsq_le hcard_rpos
  have ha₀_le : a₀ ≤ (1 / c) * ((2 : ℝ) ^ ((N : ℝ) - K) / (2 : ℝ) ^ N) := by
    dsimp only [a₀]
    rw [show (1 / c) * ((2 : ℝ) ^ ((N : ℝ) - K) / (2 : ℝ) ^ N) =
        (2 : ℝ) ^ ((N : ℝ) - K) / (c * (2 : ℝ) ^ N) by ring]
    exact div_le_div_of_nonneg_left h2NK_pos.le (mul_pos hc (by positivity)) hD_lb
  have hfin : (2 : ℝ) ^ N * a₀ ≤ (1 / c) * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) := by
    calc (2 : ℝ) ^ N * a₀
        ≤ (2 : ℝ) ^ N * ((1 / c) * ((2 : ℝ) ^ ((N : ℝ) - K) / (2 : ℝ) ^ N)) :=
          mul_le_mul_of_nonneg_left ha₀_le (by positivity)
      _ = (1 / c) * (2 : ℝ) ^ ((N : ℝ) - K) := by
          field_simp [(by positivity : (2 : ℝ) ^ N ≠ 0)]
      _ = (1 / c) * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) := by
          congr 2; dsimp only [K]; ring
  exact hA_le_mul.trans hfin

end VanDerCorput

/-! ### 3. Section 1 (`\label{section_introduction}`): Main Theorem (`\label{original_1_1}`) -/

section MainTheorem

/-- Theorem `\label{original_1_1}` (Section 1, Sárközy's theorem in $\mathbf{F}_2[x]$):
for every $\varepsilon > 0$, there exists $C > 0$ (depending only on $\varepsilon$) such that for
all $N \in \mathbb{N}$ and every subset $A \subseteq G_N = \{f \in \mathbf{F}_2[x] :
\deg f < N\}$ such that $A - A$ contains no polynomial of the form $r - 1$ with
$r \in \mathbf{F}_2[x]$ irreducible,
$$|A| \le C \cdot 2^{(\frac{7}{8} + \varepsilon) N}.$$ -/
theorem sarkozy_f2_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {A : Finset (ZMod 2)[X]}, A ⊆ polyDegreeLt N →
      (∀ g₁ ∈ A, ∀ g₂ ∈ A, ∀ r : (ZMod 2)[X], Irreducible r → g₁ - g₂ ≠ r - 1) →
      (A.card : ℝ) ≤ C * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) := by
  obtain ⟨c, hc, N₀, hweight⟩ := exists_vanDerCorput_weight hε
  refine ⟨max ((2 : ℝ) ^ N₀) (1 / c), lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {N} {A} hA_sub hA_free ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · obtain ⟨Ψ, hsupp, hlb, hmean⟩ := hweight hN
    have hbound := sarkozy_of_vanDerCorput hc hsupp hlb hmean hA_sub hA_free
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · have hN_lt : N < N₀ := not_le.mp hN
    have hcard_le : (A.card : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Finset.card_le_card hA_sub).trans_eq (card_polyDegreeLt N)
    have h2_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ N₀ :=
      pow_le_pow_right₀ (by norm_num) hN_lt.le
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc (A.card : ℝ) ≤ (2 : ℝ) ^ N₀ := hcard_le.trans h2_le
      _ ≤ (2 : ℝ) ^ N₀ * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ ≤ max ((2 : ℝ) ^ N₀) (1 / c) * (2 : ℝ) ^ ((7 / 8 + ε) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end MainTheorem

end Papers.arxiv_2510_27573
