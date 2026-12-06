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
public import Papers.arxiv_2510_27573.CongruenceCharSum
public import Papers.arxiv_2510_27573.FourierBounds
public import Papers.arxiv_2510_27573.FourierDefs
public import Papers.arxiv_2510_27573.LocalWeights

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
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
# Major/Minor Arc Decomposition, Singular Series Approximation, and Positivity

This module formalizes Sections 7–10 (`\label{section_3_2}`–`\label{section_3_6}`) of Aleksandra
Kowalska, *"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`):

1. **Major-arc evaluation (`\label{section_3_3}`, Proposition `\label{original_3_3}`)**:
   - `sum_psiPrimeFun_addCharInf_eq_majorArc`: when $\theta = -u/s + \eta$ with $\deg s \le D$,
     $R + Q + D \le N$, and $|\eta|_\infty < 2^{-N}$, the surrogate exponential sum satisfies
     $\sum_{f \in G_N} \Psi'(f) e(f\theta) = \beta^{\mathrm{trunc}}(u/s) \cdot 2^N$.
2. **Major-arc localization (`\label{section_3_2}`, Proposition `\label{original_3_2}`)**:
   - `exists_majorArc_of_large_expSum`: if $\big|\sum_{f \in G_N} \Psi'(f) e(f\theta)\big| \ge
     \frac{1}{3} 2^{N - K}$ with $K = (\frac{1}{8} - \varepsilon) N$, $R = \lfloor N/4 \rfloor$,
     and $Q = \lfloor N/8 \rfloor$, then $\theta$ lies within $2^{-N}$ of a reduced fraction
     $u/s$ with $s$ squarefree and $\deg s \le (1 + \varepsilon) K + O_\varepsilon(\log(N + 2))$.
3. **Congruence character sum & singular series comparison (`\label{section_3_4}`)**:
   - `abs_sum_addCharInf_congr_le` (Lemma `\label{main_lemma_for_34}`, imported from
     `CongruenceCharSum`): for nonzero squarefree $r, q_1$, $q_2 \neq 0$, and
     $b \in (\mathbf{F}_2[x]/(r))^\times$, the constrained exponential sum satisfies
     $|S| \le \tau(r)$;
   - `abs_betaTrunc_sub_betaCoeff_le` (Proposition `\label{original_3_4}`): for sufficiently large
     $N$ and $\deg r \le (1 + \varepsilon) K + C_1 \log(N + 2) + C_2$,
     $|\beta^{\mathrm{trunc}}(u/r) - \beta(u/r)| \le \frac{1}{5} 2^{-K}$.
4. **Non-negativity and positive lower bound on $\beta$ (`\label{section_3_6}`,
   Proposition `\label{original_3_6}`)**:
   - `localBetaWeight`, `localBetaFourier`, `betaEulerNormConst`: normalized local prime factors
     and their Fourier transforms modulo $r$;
   - `betaCoeff_nonneg` and `one_le_betaCoeff_zero_one`: $\beta(u/s) \ge 0$ for all reduced
     fractions and $\beta(0) \ge 1$ uniformly in $R$.
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

section SharedHelpers

private theorem mul_divByMonic_self {d f : (ZMod 2)[X]} (hd : d ≠ 0) (hdf : d ∣ f) :
    d * (f /ₘ d) = f := by
  have h := Polynomial.modByMonic_add_div f d
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hd)).mpr hdf, zero_add] at h

private theorem isCoprime_div_gcd {a b : (ZMod 2)[X]} (hg : EuclideanDomain.gcd a b ≠ 0) :
    IsCoprime (a /ₘ EuclideanDomain.gcd a b) (b /ₘ EuclideanDomain.gcd a b) := by
  have ha := mul_divByMonic_self hg (EuclideanDomain.gcd_dvd_left a b)
  have hb := mul_divByMonic_self hg (EuclideanDomain.gcd_dvd_right a b)
  refine ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, mul_left_cancel₀ hg ?_⟩
  have hbez := (EuclideanDomain.gcd_eq_gcd_ab a b).symm
  linear_combination ha * EuclideanDomain.gcdA a b + hb * EuclideanDomain.gcdB a b + hbez

private theorem fracToLaurentInf_neg_left (a b : (ZMod 2)[X]) :
    fracToLaurentInf (-a) b = -fracToLaurentInf a b := by
  rw [fracToLaurentInf_def, fracToLaurentInf_def, map_neg, neg_div]

private theorem filter_isCoprime_zero_eq_empty [DecidablePred (IsCoprime (0 : (ZMod 2)[X]))] :
    (polyDegreeLt 0).filter (IsCoprime (0 : (ZMod 2)[X])) = ∅ := by
  ext a; simp only [Finset.mem_filter, mem_polyDegreeLt, Nat.cast_zero, Finset.notMem_empty,
    iff_false, not_and]
  intro ha hcop
  obtain rfl : a = 1 := isUnit_iff_eq_one.mp (isCoprime_zero_left.mp hcop); simp at ha

private theorem mem_filter_isCoprime_ne_zero {t v : (ZMod 2)[X]} [DecidablePred (IsCoprime t)]
    (hv : v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t)) : t ≠ 0 := by
  rintro rfl; rw [Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty] at hv
  exact Finset.notMem_empty v hv

private theorem modByMonic_mem_filter_isCoprime {u s : (ZMod 2)[X]}
    (hs : s ≠ 0) (hcop : IsCoprime u s) [DecidablePred (IsCoprime s)] :
    u %ₘ s ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s) :=
  Finset.mem_filter.mpr ⟨by
    rw [mem_polyDegreeLt, ← Polynomial.degree_eq_natDegree hs]
    exact Polynomial.degree_modByMonic_lt u (monic_of_ne_zero hs), by
    obtain ⟨a, b, hab⟩ := hcop.symm
    exact ⟨a + b * (u /ₘ s), b, by
      have hdiv := Polynomial.modByMonic_add_div u s; linear_combination hab + b * hdiv⟩⟩

private theorem fracToLaurentInf_sub_not_mem_range_of_ne {v t u s : (ZMod 2)[X]}
    (ht : t ≠ 0) (hs : s ≠ 0) (hcop_u : IsCoprime u s) [DecidablePred (IsCoprime t)]
    (hv : v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t)) (hne : ¬ (t = s ∧ v = u %ₘ s)) :
    fracToLaurentInf v t - fracToLaurentInf u s ∉ Set.range polyToLaurentInf := by
  rintro ⟨p, hp⟩; obtain ⟨hv_lt, hv_cop⟩ := Finset.mem_filter.mp hv
  have hsub : fracToLaurentInf (v * s - u * t) (t * s) = polyToLaurentInf p := by
    rw [← fracToLaurentInf_sub_fracToLaurentInf ht hs, hp]
  rw [fracToLaurentInf_def, div_eq_iff (polyToLaurentInf_ne_zero (mul_ne_zero ht hs)),
    ← map_mul] at hsub
  have hrel : v * s - u * t = p * (t * s) := polyToLaurentInf_injective hsub
  obtain rfl : t = s := eq_of_associated (associated_of_dvd_dvd
    (hv_cop.dvd_of_dvd_mul_left ⟨u + p * s, by linear_combination hrel⟩)
    (hcop_u.symm.dvd_of_dvd_mul_left ⟨v - p * t, by linear_combination -hrel⟩))
  apply hne ⟨rfl, ?_⟩
  have hmod_eq : (v - u) %ₘ t = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero ht)).mpr
      ⟨p, mul_left_cancel₀ ht (by linear_combination hrel)⟩
  have hv_mod : v %ₘ t = v := (Polynomial.modByMonic_eq_self_iff (monic_of_ne_zero ht)).mpr
    (by rw [Polynomial.degree_eq_natDegree ht]; exact mem_polyDegreeLt.mp hv_lt)
  rw [← hv_mod, ← sub_add_cancel v u, Polynomial.add_modByMonic, hmod_eq, zero_add]

private theorem torusConvOver_mod_left (S₁ S₂ : Finset (ZMod 2)[X])
    (a b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ) (u s : (ZMod 2)[X]) :
    torusConvOver S₁ S₂ a b (u %ₘ s) s = torusConvOver S₁ S₂ a b u s := by
  classical
  rw [torusConvOver_def, torusConvOver_def]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
    Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
  have hdiff : ((t₁ * q₂ + t₂ * q₁) * s - (u %ₘ s) * (q₁ * q₂)) -
      ((t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂)) = (q₁ * q₂ * s) * (u /ₘ s) := by
    have hmod := Polynomial.modByMonic_add_div u s; linear_combination -(q₁ * q₂) * hmod
  simp only [show q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - (u %ₘ s) * (q₁ * q₂) ↔
      q₁ * q₂ * s ∣ (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) from
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - u /ₘ s, by linear_combination hk - hdiff⟩,
     fun ⟨k, hk⟩ ↦ ⟨k + u /ₘ s, by linear_combination hk + hdiff⟩⟩]

private theorem betaTrunc_mod_left (R Q : ℕ) (u s : (ZMod 2)[X]) :
    betaTrunc R Q (u %ₘ s) s = betaTrunc R Q u s := torusConvOver_mod_left _ _ _ _ u s

private theorem betaCoeff_mod_left (R : ℕ) (u s : (ZMod 2)[X]) :
    betaCoeff R (u %ₘ s) s = betaCoeff R u s := torusConvOver_mod_left _ _ _ _ u s

private theorem squarefree_mem_monicDivisors_prodPrimesLt_of_dvd {R : ℕ} {s : (ZMod 2)[X]}
    (hs0 : s ≠ 0) (hsqr : Squarefree s)
    (hirr : ∀ p : (ZMod 2)[X], Irreducible p → p ∣ s → p ∣ prodPrimesLt R) :
    s ∈ Polynomial.monicDivisors (prodPrimesLt R) :=
  Polynomial.mem_monicDivisors_iff.mpr ⟨prodPrimesLt_ne_zero R, monic_of_ne_zero hs0,
    UniqueFactorizationMonoid.induction_on_coprime (P := fun g ↦ g ∣ s → g ∣ prodPrimesLt R)
      s (fun h0 ↦ absurd (zero_dvd_iff.mp h0) hs0) (fun hu _ ↦ hu.dvd)
      (fun {p} k hpp hpk ↦ match k with
        | 0 => one_dvd _
        | 1 => by rw [pow_one] at hpk ⊢; exact hirr p hpp.irreducible hpk
        | m + 2 => absurd (hsqr.squarefree_of_dvd hpk p
            ⟨p ^ m, by rw [← pow_two, ← pow_add, add_comm]⟩) hpp.irreducible.not_isUnit)
      (fun {a b} hrel ha hb hab ↦ (isRelPrime_iff_isCoprime.mp hrel).mul_dvd
        (ha (dvd_trans (dvd_mul_right a b) hab)) (hb (dvd_trans (dvd_mul_left b a) hab))) dvd_rfl⟩

private theorem polyDivisorCount_le_of_dvd {a b : (ZMod 2)[X]} (hb : b ≠ 0) (hab : a ∣ b) :
    (Polynomial.polyDivisorCount a : ℝ) ≤ (Polynomial.polyDivisorCount b : ℝ) := by
  rw [Polynomial.polyDivisorCount_def, Polynomial.polyDivisorCount_def]
  exact Nat.cast_le.mpr (Finset.card_le_card fun d hd ↦
    let ⟨_, hdm, hda⟩ := Polynomial.mem_monicDivisors_iff.mp hd
    Polynomial.mem_monicDivisors_iff.mpr ⟨hb, hdm, dvd_trans hda hab⟩)

end SharedHelpers
/-! ### 1. Major-Arc Evaluation (`\label{section_3_3}`) and Localization (`\label{section_3_2}`) -/

section MajorArcEvalAndLocalization

private theorem expSum_psiPrimeFun_eq_sum_betaTrunc (N R Q : ℕ) (θ : LaurentSeries (ZMod 2))
    [∀ q : (ZMod 2)[X], DecidablePred (IsCoprime q)] :
    ∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ) =
      ∑ t ∈ polyDegreeLt (R + Q), ∑ v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
        betaTrunc R Q v t *
          ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * (fracToLaurentInf v t + θ)) := by
  have h1 : ∀ f ∈ polyDegreeLt N,
      psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ) =
        ∑ t ∈ polyDegreeLt (R + Q), ∑ v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t),
          betaTrunc R Q v t *
            addCharInf (polyToLaurentInf f * (fracToLaurentInf v t + θ)) := fun f hf ↦ by
    rw [psiPrimeFun_of_mem hf, lambdaTrunc_mul_hTrunc_eq_sum_betaTrunc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [mul_assoc, ← addCharInf_add, mul_add, fracToLaurentInf_mul_left, mul_comm f v]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private theorem inner_expSum_eq_zero_of_ne {N R Q D : ℕ} (hN : R + Q + D ≤ N)
    {s u t v : (ZMod 2)[X]} (hs : s ≠ 0) (hcop : IsCoprime u s) (hsD : s.natDegree ≤ D)
    [DecidablePred (IsCoprime t)]
    (ht : t ∈ polyDegreeLt (R + Q)) (hv : v ∈ (polyDegreeLt t.natDegree).filter (IsCoprime t))
    (hne : ¬ (t = s ∧ v = u %ₘ s))
    {θ η : LaurentSeries (ZMod 2)} (hθ : θ = -fracToLaurentInf u s + η)
    (hη : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-((t.natDegree : ℤ) + (s.natDegree : ℤ)))) :
    ∑ f ∈ polyDegreeLt N, addCharInf (polyToLaurentInf f * (fracToLaurentInf v t + θ)) = 0 := by
  have ht0 : t ≠ 0 := mem_filter_isCoprime_ne_zero hv
  have ht_deg : t.natDegree < R + Q := (mem_polyDegreeLt_iff_natDegree_lt ht0).mp ht
  set w : LaurentSeries (ZMod 2) := fracToLaurentInf v t - fracToLaurentInf u s
  have hw_lb := infNorm_frac_sub_ge_of_ne ht0 hs
    (fracToLaurentInf_sub_not_mem_range_of_ne ht0 hs hcop hv hne)
  have hexp_gt : -(N : ℤ) < -((t.natDegree : ℤ) + (s.natDegree : ℤ)) := by omega
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hη_lt_fp := hη.trans_le hw_lb
  have hη_torus : η ∈ torusInf := mem_torusInf_iff_infNorm_lt_one.mpr
    (hη.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))
  have hnorm_ge : (2 : ℝ) ^ (-(N : ℤ)) ≤
      LaurentSeries.infNorm 2 (LaurentSeries.infFracPart (ZMod 2) (fracToLaurentInf v t + θ)) := by
    rw [show fracToLaurentInf v t + θ = w + η by
        rw [hθ]; dsimp only [w]; rw [sub_eq_add_neg, add_assoc],
      map_add, mem_torusInf_iff_infFracPart.mp hη_torus,
      LaurentSeries.infNorm_add_eq_max_of_ne h2_gt hη_lt_fp.ne', max_eq_left hη_lt_fp.le]
    exact ((zpow_le_zpow_iff_right₀ h2_gt).mpr hexp_gt.le).trans hw_lb
  rw [sum_polyDegreeLt_addCharInf, ite_eq_right (not_lt_of_ge hnorm_ge)]

private theorem infFracPart_mod_add_eq {u s : (ZMod 2)[X]} (hs : s ≠ 0)
    {θ η : LaurentSeries (ZMod 2)} (hθ : θ = -fracToLaurentInf u s + η) (hη_torus : η ∈ torusInf) :
    LaurentSeries.infFracPart (ZMod 2) (fracToLaurentInf (u %ₘ s) s + θ) = η := by
  have hsplit : fracToLaurentInf u s = fracToLaurentInf (u %ₘ s) s + polyToLaurentInf (u /ₘ s) := by
    conv_lhs => rw [(Polynomial.modByMonic_add_div u s).symm, fracToLaurentInf_add_left,
      fracToLaurentInf_def (s * (u /ₘ s)), map_mul,
      mul_div_cancel_left₀ _ (polyToLaurentInf_ne_zero hs)]
  rw [show fracToLaurentInf (u %ₘ s) s + θ = polyToLaurentInf (-(u /ₘ s)) + η by
      rw [hθ, hsplit, neg_add_rev, map_neg]; abel,
    map_add, infFracPart_polyToLaurentInf, zero_add, mem_torusInf_iff_infFracPart.mp hη_torus]

/-- Proposition `\label{original_3_3}` (Section 8, major-arc evaluation): when
$\theta = -u/s + \eta$ with $\gcd(u, s) = 1$, $\deg s \le D$, $R + Q + D \le N$, and
$|\eta|_\infty < 2^{-N}$,
$$\sum_{f \in G_N} \Psi'(f) e(f\theta) = \beta^{\mathrm{trunc}}(u/s) \cdot 2^N.$$ -/
theorem sum_psiPrimeFun_addCharInf_eq_majorArc
    {N R Q D : ℕ} (hN : R + Q + D ≤ N)
    {s u : (ZMod 2)[X]} (hs : s ≠ 0) (hcop : IsCoprime u s) (hsD : s.natDegree ≤ D)
    {θ η : LaurentSeries (ZMod 2)} (hθ : θ = -fracToLaurentInf u s + η)
    (hη : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ))) :
    ∑ f ∈ polyDegreeLt N, psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ) =
      betaTrunc R Q u s * (2 : ℝ) ^ N := by
  classical
  rw [expSum_psiPrimeFun_eq_sum_betaTrunc]
  have hη_bound : ∀ t : (ZMod 2)[X], t ≠ 0 → t ∈ polyDegreeLt (R + Q) →
      LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-((t.natDegree : ℤ) + (s.natDegree : ℤ))) :=
    fun t ht0 ht ↦
      have ht_deg : t.natDegree < R + Q := (mem_polyDegreeLt_iff_natDegree_lt ht0).mp ht
      hη.trans ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))
  by_cases hs_mem : s ∈ polyDegreeLt (R + Q)
  · have hu₀_mem := modByMonic_mem_filter_isCoprime hs hcop
    rw [Finset.sum_eq_single s, Finset.sum_eq_single (u %ₘ s)]
    · have hη_torus := mem_torusInf_iff_infNorm_lt_one.mpr
        (hη.trans_le (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)))
      rw [sum_polyDegreeLt_addCharInf, infFracPart_mod_add_eq hs hθ hη_torus,
        ite_eq_left hη, betaTrunc_mod_left R Q u s]
    · intro v hv hv_ne; rw [inner_expSum_eq_zero_of_ne hN hs hcop hsD hs_mem hv
        (fun h ↦ hv_ne h.2) hθ (hη_bound s hs hs_mem), mul_zero]
    · exact fun hnot ↦ absurd hu₀_mem hnot
    · intro t ht ht_ne; exact Finset.sum_eq_zero fun v hv ↦ by
        rw [inner_expSum_eq_zero_of_ne hN hs hcop hsD ht hv (fun h ↦ ht_ne h.1) hθ
          (hη_bound t (mem_filter_isCoprime_ne_zero hv) ht), mul_zero]
    · exact fun hnot ↦ absurd hs_mem hnot
  · rw [Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun v hv ↦ by
        rw [inner_expSum_eq_zero_of_ne hN hs hcop hsD ht hv (fun h ↦ hs_mem (h.1 ▸ ht)) hθ
          (hη_bound t (mem_filter_isCoprime_ne_zero hv) ht), mul_zero],
      ← betaTrunc_mod_left R Q u s,
      betaTrunc_eq_zero_of_not_support hs (modByMonic_mem_filter_isCoprime hs hcop)
        (Or.inr (by have hnot := mt (mem_polyDegreeLt_iff_natDegree_lt hs).mpr hs_mem; omega)),
      zero_mul]

/-- Proposition `\label{original_3_2}` (Section 7, major-arc localization): if
$$\bigg|\sum_{f \in G_N} \Psi'(f) e(f\theta)\bigg| \ge \frac{1}{3} 2^{N - K}$$
for $K = (\frac{1}{8} - \varepsilon) N$, $R = \lfloor N/4 \rfloor$, and $Q = \lfloor N/8 \rfloor$,
then $\theta$ lies within $2^{-N}$ of a reduced fraction $u/s$ with $s$ squarefree and
$\deg s \le (1 + \varepsilon) K + C_1 \log(N + 2) + C_2$. -/
theorem exists_majorArc_of_large_expSum {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ : ℝ, ∀ {N : ℕ} {θ : LaurentSeries (ZMod 2)}, 1 ≤ N →
      |(1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - (1 / 8 - ε) * (N : ℝ))| ≤
        |∑ f ∈ polyDegreeLt N,
          psiPrimeFun N (N / 4) (N / 8) f * addCharInf (polyToLaurentInf f * θ)| →
      ∃ s u : (ZMod 2)[X],
        s ≠ 0 ∧ Squarefree s ∧ IsCoprime u s ∧ s.natDegree < N / 4 + N / 8 ∧
        (s.natDegree : ℝ) ≤ (1 + ε) * ((1 / 8 - ε) * (N : ℝ)) + C₁ * Real.log ((N : ℝ) + 2) + C₂ ∧
        LaurentSeries.infNorm 2 (θ - fracToLaurentInf u s) < (2 : ℝ) ^ (-(N : ℤ)) := by
  classical
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  set ε' : ℝ := ε / (9 * (1 + ε))
  obtain ⟨C_div, _, hdiv_bound⟩ :=
    exists_polyDivisorCount_le_rpow (ZMod 2) (show 0 < ε' by positivity)
  simp only [Nat.card_zmod, Nat.cast_ofNat] at hdiv_bound
  set k₀ : ℕ := fourierConvExp 2 2; set C₀ : ℝ := fourierConvConst 2 2
  have hC₀_pos : 0 < C₀ := fourierConvConst_pos 2 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1 + ε) * (k₀ : ℝ) / Real.log 2, (1 + ε) * Real.log (3 * C₀ * C_div ^ 9) / Real.log 2,
    fun {N} {θ} hN hlarge ↦ ?_⟩
  set R : ℕ := N / 4; set Q : ℕ := N / 8; set K : ℝ := (1 / 8 - ε) * (N : ℝ)
  have h2NK_pos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) - K) := Real.rpow_pos_of_pos (by norm_num) _
  rw [abs_of_pos (by positivity)] at hlarge
  obtain ⟨s, u, η, hs, hcop, hs_lt, hθ, hη_le⟩ :=
    exists_dirichlet_approx_neg (n := R + Q + 1) (by omega) θ
  rw [fracToLaurentInfOf_zmod2] at hθ
  rw [Nat.card_zmod, Nat.cast_ofNat] at hη_le
  have hη_eq : θ - fracToLaurentInf (-u) s = η := by
    rw [hθ, fracToLaurentInf_neg_left, add_sub_cancel_left]
  have hD : R + Q + (R + Q) ≤ N := by dsimp only [R, Q]; omega
  have hsD : s.natDegree ≤ R + Q := by omega
  have hη_lt : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ)) := by
    by_contra hnot
    rw [show ∑ f ∈ polyDegreeLt N,
        psiPrimeFun N R Q f * addCharInf (polyToLaurentInf f * θ) = 0 by
      rw [expSum_psiPrimeFun_eq_sum_betaTrunc]
      refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun v hv ↦ ?_
      by_cases heq : t = s ∧ v = u %ₘ s
      · rcases heq with ⟨rfl, rfl⟩
        have hη_torus := mem_torusInf_iff_infNorm_lt_one.mpr
          (hη_le.trans_lt (zpow_lt_one_of_neg₀ (by norm_num) (by omega)))
        rw [sum_polyDegreeLt_addCharInf, infFracPart_mod_add_eq hs hθ hη_torus,
          ite_eq_right hnot, mul_zero]
      · have ht_deg := (mem_polyDegreeLt_iff_natDegree_lt (mem_filter_isCoprime_ne_zero hv)).mp ht
        rw [inner_expSum_eq_zero_of_ne hD hs hcop hsD ht hv heq hθ
          (hη_le.trans_lt ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))),
          mul_zero], abs_zero] at hlarge
    linarith
  rw [sum_psiPrimeFun_addCharInf_eq_majorArc hD hs hcop hsD hθ hη_lt, abs_mul,
    abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) N)] at hlarge
  have hbeta_ne : betaTrunc R Q u s ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero, zero_mul] at hlarge; linarith
  have hfc := ((inFourierClass_iff 9 (R + Q) _ (betaTrunc R Q)).mp
    (betaTrunc_inFourierClass R Q)) hs (modByMonic_mem_filter_isCoprime hs hcop)
  rw [← betaTrunc_mod_left R Q u s] at hbeta_ne hlarge
  refine ⟨s, -u, hs, by by_contra hnsq; exact hbeta_ne (hfc.1 (Or.inl hnsq)), hcop.neg_left,
    by by_contra hge; exact hbeta_ne (betaTrunc_eq_zero_of_not_support hs
      (modByMonic_mem_filter_isCoprime hs hcop) (Or.inr (not_lt.mp hge))), ?_, hη_eq ▸ hη_lt⟩
  have hbeta_ub : |betaTrunc R Q (u %ₘ s) s| ≤
      C₀ * ((N : ℝ) + 2) ^ k₀ * C_div ^ 9 * (2 : ℝ) ^ (-(1 / (1 + ε)) * (s.natDegree : ℝ)) := by
    have h1 := hfc.2; dsimp only [C₀, k₀] at h1 ⊢; rw [← Real.rpow_natCast 2 s.natDegree] at h1
    have h9ε : (9 : ℝ) * ε' - 1 = -(1 / (1 + ε)) := by dsimp only [ε']; field_simp [h1ε.ne']; ring
    have hR_le : (R : ℝ) + 1 ≤ (N : ℝ) + 2 := by
      exact_mod_cast (show R + 1 ≤ N + 2 by dsimp only [R]; omega)
    refine (h1.trans (div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR_le k₀) hC₀_pos.le)
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_bound hs) 9).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]))
      (by positivity) (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _).le)).trans_eq ?_
    rw [mul_div_assoc (C₀ * ((N : ℝ) + 2) ^ k₀), mul_div_assoc (C_div ^ 9),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      show ε' * (s.natDegree : ℝ) * (9 : ℕ) - (s.natDegree : ℝ) =
        (9 * ε' - 1) * (s.natDegree : ℝ) by push_cast; ring, h9ε]; ring
  set W : ℝ := 3 * (2 : ℝ) ^ (K - (N : ℝ) + (1 / (1 + ε)) * (s.natDegree : ℝ))
  have hmul2 := mul_le_mul_of_nonneg_left
    (hlarge.trans (mul_le_mul_of_nonneg_right hbeta_ub (by positivity)))
    (show 0 ≤ W by dsimp only [W]; positivity)
  have hW_lhs : W * ((1 / 3 : ℝ) * (2 : ℝ) ^ ((N : ℝ) - K)) =
      (2 : ℝ) ^ ((1 / (1 + ε)) * (s.natDegree : ℝ)) := by
    dsimp only [W]
    rw [mul_assoc, mul_left_comm ((2 : ℝ) ^ _), ← mul_assoc (3 : ℝ), ← Real.rpow_add (by norm_num)]
    norm_num; congr 1; ring
  have hW_rhs : W * ((C₀ * ((N : ℝ) + 2) ^ k₀ * C_div ^ 9 *
        (2 : ℝ) ^ (-(1 / (1 + ε)) * (s.natDegree : ℝ))) * (2 : ℝ) ^ (N : ℝ)) =
      (3 * C₀ * C_div ^ 9) * ((N : ℝ) + 2) ^ k₀ * (2 : ℝ) ^ K := by
    dsimp only [W]
    rw [show 3 * (2 : ℝ) ^ (K - (N : ℝ) + (1 / (1 + ε)) * (s.natDegree : ℝ)) *
        ((C₀ * ((N : ℝ) + 2) ^ k₀ * C_div ^ 9 * (2 : ℝ) ^ (-(1 / (1 + ε)) * (s.natDegree : ℝ))) *
          (2 : ℝ) ^ (N : ℝ)) = (3 * C₀ * C_div ^ 9) * ((N : ℝ) + 2) ^ k₀ *
        ((2 : ℝ) ^ (K - (N : ℝ) + (1 / (1 + ε)) * (s.natDegree : ℝ)) *
          (2 : ℝ) ^ (-(1 / (1 + ε)) * (s.natDegree : ℝ)) * (2 : ℝ) ^ (N : ℝ)) by ring,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2; ring
  rw [← Real.rpow_natCast 2 N, hW_lhs, hW_rhs] at hmul2
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hmul2
  rw [Real.log_rpow (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by norm_num)] at hlog
  have hdiv_log : (1 / (1 + ε)) * (s.natDegree : ℝ) ≤ K +
      ((k₀ : ℝ) / Real.log 2) * Real.log ((N : ℝ) + 2) +
        Real.log (3 * C₀ * C_div ^ 9) / Real.log 2 := by
    refine le_of_mul_le_mul_right (hlog.trans_eq ?_) hlog2_pos; field_simp [hlog2_pos.ne']; ring
  exact (show (s.natDegree : ℝ) = (1 + ε) * ((1 / (1 + ε)) * (s.natDegree : ℝ)) by
    field_simp [h1ε.ne']).trans_le ((mul_le_mul_of_nonneg_left hdiv_log h1ε.le).trans_eq (by ring))

end MajorArcEvalAndLocalization

/-! ### 2. Truncated $\beta$ Approximation (`\label{original_3_4}`) -/

section CongruenceSumAndBetaApprox

private theorem nonzero_squarefree_mem_monicDivisors_prodPrimesLt {R : ℕ} {q : (ZMod 2)[X]}
    (hq0 : q ≠ 0) (hsq : Squarefree q) (hqR : q ∈ polyDegreeLt R) :
    q ∈ Polynomial.monicDivisors (prodPrimesLt R) :=
  squarefree_mem_monicDivisors_prodPrimesLt_of_dvd hq0 hsq fun _ hp hpd ↦
    Finset.dvd_prod_of_mem _ (mem_primesLt.mpr ⟨dvd_mem_polyDegreeLt_of_mem hq0 hqR hpd, hp⟩)

private theorem betaCoeff_eq_zero_of_not_squarefree (R : ℕ) {u r : (ZMod 2)[X]}
    [DecidablePred (IsCoprime r)] (hr : r ≠ 0)
    (hu : u ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r))
    (hnsq : ¬ Squarefree r) : betaCoeff R u r = 0 := by
  classical
  set X := (prodPrimesLt R).natDegree + 1; set M_R := Polynomial.monicDivisors (prodPrimesLt R)
  let a : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun t₁ q₁ ↦
    if q₁ ∈ M_R then alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁) else 0
  let b : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun _ q₂ ↦ if q₂ ∈ M_R then alphaPrimeCoeff q₂ else 0
  have hsub : M_R ⊆ polyDegreeLt X := fun q hq ↦ by
    obtain ⟨_, hqm, hqd⟩ := Polynomial.mem_monicDivisors_iff.mp hq
    exact (mem_polyDegreeLt_iff_natDegree_lt hqm.ne_zero).mpr
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hqd (prodPrimesLt_ne_zero R)))
  have hdeg : ∀ {s : (ZMod 2)[X]}, s ≠ 0 → s ∈ M_R → s.natDegree < X := fun hs hm ↦
    (mem_polyDegreeLt_iff_natDegree_lt hs).mp (hsub hm)
  have ha : InFourierClass 2 X 1 a := fun {s _} hs _ ↦
    ⟨fun hns ↦ by
      dsimp only [a]; split_ifs with hmem
      · rw [hns.elim alphaCoeff_of_not_squarefree fun hd ↦ absurd (hdeg hs hmem) (by omega),
          zero_mul]
      · rfl,
     by dsimp only [a]; split_ifs
        · rw [abs_mul, abs_addCharInf, mul_one, one_mul]; exact abs_alphaCoeff_le s
        · rw [abs_zero]; positivity⟩
  have hb : InFourierClass 2 X 1 b := fun {s _} hs _ ↦
    ⟨fun hns ↦ by
      dsimp only [b]; split_ifs with hmem
      · exact hns.elim alphaPrimeCoeff_of_not_squarefree fun hd ↦ absurd (hdeg hs hmem) (by omega)
      · rfl,
     by dsimp only [b]; split_ifs
        · rw [one_mul]; exact abs_alphaPrimeCoeff_le s
        · rw [abs_zero]; positivity⟩
  have hsub1 : M_R ⊆ polyDegreeLt (X + 1) := fun q hq ↦ polyDegreeLt_mono (Nat.le_succ X) (hsub hq)
  rw [show betaCoeff R u r = fourierConv X X a b u r by
    rw [betaCoeff_def, fourierConv_def, ← Finset.sum_subset hsub1 fun q₁ _ hn ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [a, hn, ↓reduceIte, zero_mul, ite_self]]
    refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
    rw [← Finset.sum_subset hsub1 fun q₂ _ hn ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [b, hn, ↓reduceIte, mul_zero, ite_self]]
    exact Finset.sum_congr rfl fun q₂ hq₂ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [a, b, hq₁, hq₂, ↓reduceIte]]
  exact (((inFourierClass_iff _ _ _ _).mp (fourierConv_inFourierClass ha hb))
    hr (by convert hu)).1 (Or.inl hnsq)

private theorem log_add_two_le_linear {δ : ℝ} (hδ : 0 < δ) (C₁ C₂ : ℝ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 16 ≤ N ∧ C₁ * Real.log ((N : ℝ) + 2) + C₂ + 2 < δ * (N : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (4 * (|C₁| + 1) / δ + 2); set M : ℕ := max M₀ 2
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (4 * (|C₂| + 3) / δ + 2)
  refine ⟨max (4 * M ^ 2) (max K₀ 16), fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_right K₀ 16) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by have : 2 ≤ M := le_max_right _ _; positivity
  have hlog_sqrt : Real.log ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) / (M : ℝ) := by
    have h1 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.sqrt ((N : ℝ) + 2) := by
      have hsq : Real.log ((N : ℝ) + 2) = 2 * Real.log (Real.sqrt ((N : ℝ) + 2)) := by
        conv_lhs => rw [← Real.sq_sqrt hN_pos.le, Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)]
    have h4M : (4 : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) + 2 := by
      have := le_trans (le_max_left _ _) hN; exact_mod_cast (show 4 * M ^ 2 ≤ N + 2 by omega)
    have hsq : (2 * Real.sqrt ((N : ℝ) + 2)) ^ 2 ≤ (((N : ℝ) + 2) / (M : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le, div_pow, le_div_iff₀ (pow_pos hM_pos 2)]
      nlinarith [sq_nonneg ((N : ℝ) + 2 - 4 * (M : ℝ) ^ 2)]
    linarith [le_of_sq_le_sq hsq (by positivity)]
  have hM_div : (|C₁| + 1) / (M : ℝ) ≤ δ / 4 := by
    have hmul := mul_le_mul_of_nonneg_left (show 4 * (|C₁| + 1) / δ ≤ (M : ℝ) by
      linarith [hM₀, show (M₀ : ℝ) ≤ M from Nat.cast_le.mpr (le_max_left _ _)]) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at hmul; rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
  have hC₁_term : C₁ * Real.log ((N : ℝ) + 2) ≤ (δ / 4) * ((N : ℝ) + 2) :=
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁])
      (Real.log_nonneg (by linarith))).trans
      ((mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)).trans
        (((mul_div_assoc _ _ _).symm.trans (div_mul_eq_mul_div _ _ _).symm).trans_le
          (mul_le_mul_of_nonneg_right hM_div hN_pos.le)))
  have hC₂_term : C₂ + 3 ≤ (δ / 4) * (N : ℝ) := by
    have hNK : 4 * (|C₂| + 3) / δ + 2 ≤ (N : ℝ) :=
      hK₀.trans (Nat.cast_le.mpr (le_trans (le_max_left K₀ 16) (le_trans (le_max_right _ _) hN)))
    have := mul_le_mul_of_nonneg_left (show 4 * (|C₂| + 3) / δ ≤ (N : ℝ) by linarith) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this; linarith [le_abs_self C₂]
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hδ_quart : δ / 2 ≤ (δ / 4) * (N : ℝ) := by nlinarith
  exact ⟨hN16, by linarith⟩

private theorem sum_rpow_polyDivisorCount_tail_le {ε₁ C_m : ℝ}
    (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 10) (hCm : 0 < C_m)
    (hdiv_m : ∀ {f : (ZMod 2)[X]}, f ≠ 0 →
      (Polynomial.polyDivisorCount f : ℝ) ≤ C_m * (2 : ℝ) ^ (ε₁ * (f.natDegree : ℝ)))
    (S : Finset (ZMod 2)[X]) (hS0 : ∀ m ∈ S, m ≠ 0) (M R : ℕ)
    (hS_deg : ∀ m ∈ S, M ≤ m.natDegree ∧ m.natDegree ≤ R) :
    ∑ m ∈ S, (Polynomial.polyDivisorCount m : ℝ) ^ 5 / ((2 : ℝ) ^ m.natDegree) ^ 2 ≤
      (2 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) * (2 : ℝ) ^ ((5 * ε₁ - 1) * (M : ℝ)) := by
  classical
  set ρ : ℝ := (2 : ℝ) ^ (5 * ε₁ - 1); have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt1 : ρ < 1 := by
    rw [← Real.rpow_zero 2]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_Icc.mpr (hS_deg m hm))]
  have hslice : ∀ n ∈ Finset.Icc M R, ∑ m ∈ S.filter (fun m ↦ m.natDegree = n),
      (Polynomial.polyDivisorCount m : ℝ) ^ 5 / ((2 : ℝ) ^ m.natDegree) ^ 2 ≤
      (2 * C_m ^ 5) * ρ ^ n := fun n _ ↦ by
    have hcard : ((S.filter (fun m ↦ m.natDegree = n)).card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Finset.card_le_card fun m hm ↦ by
        obtain ⟨hmS, hmn⟩ := Finset.mem_filter.mp hm
        exact (mem_polyDegreeLt_iff_natDegree_lt (hS0 m hmS)).mpr (by omega)).trans_eq
        (card_polyDegreeLt _)
    have hterm : ∀ m ∈ S.filter (fun m ↦ m.natDegree = n),
        (Polynomial.polyDivisorCount m : ℝ) ^ 5 / ((2 : ℝ) ^ m.natDegree) ^ 2 ≤
          C_m ^ 5 * ((2 : ℝ) ^ (5 * ε₁ * (n : ℝ)) / (2 : ℝ) ^ (2 * n)) := fun m hm ↦ by
      obtain ⟨hmS, rfl⟩ := Finset.mem_filter.mp hm
      have h1 : (Polynomial.polyDivisorCount m : ℝ) ^ 5 ≤
          C_m ^ 5 * (2 : ℝ) ^ (5 * ε₁ * (m.natDegree : ℝ)) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_m (hS0 m hmS)) 5).trans_eq (by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          congr 2; ring)
      rw [show ((2 : ℝ) ^ m.natDegree) ^ 2 = (2 : ℝ) ^ (2 * m.natDegree) by ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    refine (((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq ?_
    dsimp only [ρ]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 * ε₁ - 1)) n, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast 2 (n + 1), ← Real.rpow_natCast 2 (2 * n), Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm ((2 : ℝ) ^ _), ← mul_div_assoc,
      mul_assoc (C_m ^ 5), mul_div_assoc (C_m ^ 5), ← Real.rpow_add (by norm_num),
      ← Real.rpow_sub (by norm_num),
      show (n : ℝ) + 1 + 5 * ε₁ * (n : ℝ) - 2 * (n : ℝ) = 1 + (5 * ε₁ - 1) * (n : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hgeom : ∑ n ∈ Finset.Icc M R, ρ ^ n ≤ ρ ^ M / (1 - ρ) := by
    by_cases hMR : M ≤ R
    · have hIcc : Finset.Icc M R = (Finset.range (R + 1 - M)).image (fun k ↦ M + k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨n - M, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
      simp_rw [pow_add, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (by
        rw [geom_sum_eq hρ_lt1.ne, inv_eq_one_div, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right
          (by linarith [pow_nonneg hρ_pos.le (R + 1 - M)]) (by linarith))
        (pow_nonneg hρ_pos.le M)).trans_eq (div_eq_mul_inv _ _).symm
    · rw [Finset.Icc_eq_empty hMR, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hρ_pos.le M) (by linarith)
  refine (((Finset.sum_le_sum hslice).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left hgeom (by positivity))).trans_eq ?_
  dsimp only [ρ]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 * ε₁ - 1)) M, ← Real.rpow_mul (by norm_num)]; ring

private theorem abs_betaTrunc_sub_betaCoeff_le_lt {ε C₁ C₂ : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {r u : (ZMod 2)[X]} [DecidablePred (IsCoprime r)], r ≠ 0 →
        u ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r) →
        (r.natDegree : ℝ) ≤ (1 + ε) * ((1 / 8 - ε) * (N : ℝ)) +
          C₁ * Real.log ((N : ℝ) + 2) + C₂ →
        |betaTrunc (N / 4) (N / 8) u r - betaCoeff (N / 4) u r| ≤
          (1 / 5 : ℝ) * (2 : ℝ) ^ (-((1 / 8 - ε) * (N : ℝ))) := by
  classical
  set δ : ℝ := ε * (7 / 8 + ε); set ε₁ : ℝ := min (1 / 10) (ε / 2)
  have hε₁ : 0 < ε₁ := lt_min (by norm_num) (by linarith)
  have hε₁_le10 : ε₁ ≤ 1 / 10 := min_le_left _ _; have hε₁_leε : ε₁ ≤ ε / 2 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := log_add_two_le_linear (show 0 < δ by positivity) C₁ C₂
  obtain ⟨C_m, hCm_pos, hdiv_m⟩ := exists_polyDivisorCount_le_rpow (ZMod 2) hε₁
  simp only [Nat.card_zmod, Nat.cast_ofNat] at hdiv_m
  set ε₂ : ℝ := ε / (22 * (1 + ε))
  obtain ⟨C_r, hCr_pos, hdiv_r⟩ := exists_polyDivisorCount_le_rpow (ZMod 2)
    (show 0 < ε₂ by positivity)
  simp only [Nat.card_zmod, Nat.cast_ofNat] at hdiv_r
  have hρ_lt1 : (2 : ℝ) ^ (5 * ε₁ - 1) < 1 := by
    rw [← Real.rpow_zero 2]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  set A_const : ℝ := 4 * C_r ^ 11 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))
  have hA_pos : 0 < A_const := div_pos (by positivity) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₂' : ℝ := (ε / (2 * (1 + ε))) * C₂ + 1 + Real.log (5 * A_const) / Real.log 2
  set C₁' : ℝ := (ε / (2 * (1 + ε))) * C₁
  obtain ⟨N₂, hN₂⟩ := log_add_two_le_linear (show (0 : ℝ) < (10 / 16) * ε by positivity) C₁' C₂'
  refine ⟨max N₁ N₂, fun {N} hN {r} {u} _ hr hu hr_deg ↦ ?_⟩
  obtain ⟨hN16, hlog_N₁⟩ := hN₁ N ((le_max_left N₁ N₂).trans hN)
  obtain ⟨_, hlog_N₂⟩ := hN₂ N ((le_max_right N₁ N₂).trans hN)
  set R : ℕ := N / 4; set Q : ℕ := N / 8; set K : ℝ := (1 / 8 - ε) * (N : ℝ)
  change (r.natDegree : ℝ) ≤ (1 + ε) * K + C₁ * Real.log ((N : ℝ) + 2) + C₂ at hr_deg
  have hQ_ge : (N : ℝ) / 8 - 1 ≤ (Q : ℝ) := by
    linarith [show (N : ℝ) ≤ 8 * (Q : ℝ) + 7 from by exact_mod_cast (show N ≤ 8 * Q + 7 by omega)]
  have hr_lt_Q : r.natDegree < Q := Nat.cast_lt.mp (show (r.natDegree : ℝ) < (Q : ℝ) by
    linarith [show (1 + ε) * K = (N : ℝ) / 8 - δ * (N : ℝ) by dsimp only [K, δ]; ring])
  have hQR : Q ≤ R := by dsimp only [Q, R]; omega
  by_cases hsqr : Squarefree r
  · have hM_R_sq : ∀ q ∈ Polynomial.monicDivisors (prodPrimesLt R), q ≠ 0 ∧ Squarefree q :=
      fun q hq ↦ let ⟨_, hqm, hqd⟩ := Polynomial.mem_monicDivisors_iff.mp hq
      ⟨hqm.ne_zero, (squarefree_prod_primesLt R).squarefree_of_dvd hqd⟩
    generalize hM_R : Polynomial.monicDivisors (prodPrimesLt R) = M_R; rw [hM_R] at hM_R_sq
    let inner : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun q₁ q₂ ↦
      ∑ t₁ ∈ (polyDegreeLt q₁.natDegree).filter (IsCoprime q₁),
        ∑ t₂ ∈ (polyDegreeLt q₂.natDegree).filter (IsCoprime q₂),
          if q₁ * q₂ * r ∣ (t₁ * q₂ + t₂ * q₁) * r - u * (q₁ * q₂) then
            alphaCoeff q₁ * addCharInf (fracToLaurentInf t₁ q₁) * alphaPrimeCoeff q₂ else 0
    have htrunc_eq : betaTrunc R Q u r = ∑ q₁ ∈ M_R.filter (· ∈ polyDegreeLt R),
        ∑ q₂ ∈ M_R.filter (· ∈ polyDegreeLt Q), inner q₁ q₂ := by
      rw [betaTrunc_def, ← Finset.sum_product', ← Finset.sum_product']
      refine (Finset.sum_subset (Finset.product_subset_product
        (fun _ hq ↦ (Finset.mem_filter.mp hq).2) (fun _ hq ↦ (Finset.mem_filter.mp hq).2))
        fun p hp hnot ↦ ?_).symm
      obtain ⟨hq₁R, hq₂Q⟩ := Finset.mem_product.mp hp
      have hbad : ∀ {B : ℕ} {q : (ZMod 2)[X]}, B ≤ R → q ∈ polyDegreeLt B →
          q ∉ M_R.filter (· ∈ polyDegreeLt B) → q = 0 ∨ ¬ Squarefree q := fun hBR hqB hn ↦
        or_iff_not_imp_left.mpr fun hq0 hsq ↦ hn (Finset.mem_filter.mpr ⟨hM_R ▸
          nonzero_squarefree_mem_monicDivisors_prodPrimesLt hq0 hsq (polyDegreeLt_mono hBR hqB),
          hqB⟩)
      by_cases h1 : p.1 ∈ M_R.filter (· ∈ polyDegreeLt R)
      · rcases hbad hQR hq₂Q (fun h2 ↦ hnot (Finset.mem_product.mpr ⟨h1, h2⟩)) with h0 | hnsq₂
        · simp [h0, Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [alphaPrimeCoeff_of_not_squarefree hnsq₂]
      · rcases hbad le_rfl hq₁R h1 with h0 | hnsq₁
        · simp [h0, Polynomial.natDegree_zero, filter_isCoprime_zero_eq_empty]
        · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [alphaCoeff_of_not_squarefree hnsq₁]
    let Bad := (M_R ×ˢ M_R).filter (fun p ↦ Q ≤ p.1.natDegree ∨ Q ≤ p.2.natDegree)
    have hdiff_sub : |betaTrunc R Q u r - betaCoeff R u r| ≤ ∑ p ∈ Bad, |inner p.1 p.2| := by
      rw [htrunc_eq, betaCoeff_def, hM_R, ← Finset.sum_product', ← Finset.sum_product']
      let Good := M_R.filter (· ∈ polyDegreeLt R) ×ˢ M_R.filter (· ∈ polyDegreeLt Q)
      rw [← Finset.sum_sdiff (Finset.product_subset_product
          (Finset.filter_subset (· ∈ polyDegreeLt R) M_R)
          (Finset.filter_subset (· ∈ polyDegreeLt Q) M_R)),
        show (∑ x ∈ Good, inner x.1 x.2) - (∑ x ∈ (M_R ×ˢ M_R) \ Good, inner x.1 x.2 +
          ∑ x ∈ Good, inner x.1 x.2) = -(∑ x ∈ (M_R ×ˢ M_R) \ Good, inner x.1 x.2) by ring, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ abs_nonneg _))
      obtain ⟨hpM, hpnot⟩ := Finset.mem_sdiff.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpM
      refine Finset.mem_filter.mpr ⟨hpM, ?_⟩; by_contra hlt; push Not at hlt
      exact hpnot (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,
        (mem_polyDegreeLt_iff_natDegree_lt (hM_R_sq p.1 h1).1).mpr (by omega)⟩,
        Finset.mem_filter.mpr ⟨h2,
          (mem_polyDegreeLt_iff_natDegree_lt (hM_R_sq p.2 h2).1).mpr hlt.2⟩⟩)
    let term : (ZMod 2)[X] → (ZMod 2)[X] → ℝ := fun q₁ q₂ ↦
      if q₁ ∣ r * q₂ ∧ q₂ ∣ r * q₁ then
        ((Polynomial.polyDivisorCount q₁ : ℝ) ^ 2 / (2 : ℝ) ^ q₁.natDegree) *
          ((Polynomial.polyDivisorCount q₂ : ℝ) ^ 2 / (2 : ℝ) ^ q₂.natDegree) else 0
    have hinner_bound : ∀ p ∈ M_R ×ˢ M_R, |inner p.1 p.2| ≤
        (Polynomial.polyDivisorCount r : ℝ) ^ 2 * term p.1 p.2 := fun p hp ↦ by
      obtain ⟨hp1M, hp2M⟩ := Finset.mem_product.mp hp; obtain ⟨hq₁0, hsq₁⟩ := hM_R_sq p.1 hp1M
      dsimp only [term]
      by_cases hdvd : p.1 ∣ r * p.2 ∧ p.2 ∣ r * p.1
      · rw [ite_eq_left hdvd, show inner p.1 p.2 = (alphaCoeff p.1 * alphaPrimeCoeff p.2) *
            ∑ t₁ ∈ (polyDegreeLt p.1.natDegree).filter (IsCoprime p.1),
              ∑ t₂ ∈ (polyDegreeLt p.2.natDegree).filter (IsCoprime p.2),
                if p.1 * p.2 * r ∣ (t₁ * p.2 + t₂ * p.1) * r - u * (p.1 * p.2) then
                  addCharInf (fracToLaurentInf t₁ p.1) else 0 by
          dsimp only [inner]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          split_ifs <;> ring, abs_mul, abs_mul]
        have hτ_sq : (Polynomial.polyDivisorCount r : ℝ) ≤
            (Polynomial.polyDivisorCount r : ℝ) ^ 2 :=
          le_self_pow₀ (by exact_mod_cast (show 1 ≤ Polynomial.polyDivisorCount r by
            rw [Polynomial.polyDivisorCount_def]
            exact Finset.card_pos.mpr ⟨1, Polynomial.mem_monicDivisors_iff.mpr
              ⟨hr, Polynomial.monic_one, one_dvd r⟩⟩)) (by norm_num)
        exact (mul_le_mul (mul_le_mul (abs_alphaCoeff_le p.1) (abs_alphaPrimeCoeff_le p.2)
          (abs_nonneg _) (by positivity))
          ((abs_sum_addCharInf_congr_le hr hq₁0 (hM_R_sq p.2 hp2M).1 hsqr hsq₁
            (by convert hu)).trans hτ_sq)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [ite_eq_right hdvd, mul_zero, abs_nonpos_iff]; dsimp only [inner]
        exact Finset.sum_eq_zero fun t₁ ht₁ ↦ Finset.sum_eq_zero fun t₂ ht₂ ↦
          ite_eq_right fun ⟨k, hk⟩ ↦ hdvd
            ⟨(Finset.mem_filter.mp ht₁).2.dvd_of_dvd_mul_left
                ⟨p.2 * r * k - t₂ * r + u * p.2, by linear_combination hk⟩,
              (Finset.mem_filter.mp ht₂).2.dvd_of_dvd_mul_left
                ⟨p.1 * r * k - t₁ * r + u * p.1, by linear_combination hk⟩⟩
    let Q₁_tail := M_R.filter (fun q ↦ Q ≤ q.natDegree)
    have hsym_bound : ∑ p ∈ Bad, term p.1 p.2 ≤ 2 * ∑ q₁ ∈ Q₁_tail, ∑ q₂ ∈ M_R, term q₁ q₂ := by
      have hsub_u : Bad ⊆ Q₁_tail ×ˢ M_R ∪ M_R ×ˢ Q₁_tail := fun p hp ↦ by
        obtain ⟨hpM, hQ⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpM
        exact hQ.elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨h1, h⟩, h2⟩))
          (fun h ↦ Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨h1, Finset.mem_filter.mpr ⟨h2, h⟩⟩))
      have hterm_nn : ∀ p : (ZMod 2)[X] × (ZMod 2)[X], 0 ≤ term p.1 p.2 := fun _ ↦ by
        dsimp only [term]; split_ifs <;> positivity
      have hterm_sym : ∀ q₁ q₂ : (ZMod 2)[X], term q₁ q₂ = term q₂ q₁ := fun q₁ q₂ ↦ by
        dsimp only [term]; simp only [and_comm (a := q₁ ∣ r * q₂)]; split_ifs <;> ring
      have h12 : ∑ p ∈ Bad, term p.1 p.2 ≤
          ∑ p ∈ Q₁_tail ×ˢ M_R, term p.1 p.2 + ∑ p ∈ M_R ×ˢ Q₁_tail, term p.1 p.2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun p _ _ ↦ hterm_nn p).trans
          (by rw [← Finset.sum_union_inter]
              exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hterm_nn p))
      refine h12.trans_eq ?_
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm (s := M_R)]
      simp_rw [hterm_sym]; ring
    have hinner_q₂ : ∀ q₁ ∈ Q₁_tail, ∑ q₂ ∈ M_R, term q₁ q₂ ≤
        (Polynomial.polyDivisorCount r : ℝ) ^ 3 * (Polynomial.polyDivisorCount q₁ : ℝ) ^ 5 *
          ((2 : ℝ) ^ (EuclideanDomain.gcd r q₁).natDegree / ((2 : ℝ) ^ q₁.natDegree) ^ 2) := by
      intro q₁ hq₁; obtain ⟨hq₁0, _⟩ := hM_R_sq q₁ (Finset.mem_filter.mp hq₁).1
      set g := EuclideanDomain.gcd r q₁; set q₁' := q₁ /ₘ g
      have hg0 : g ≠ 0 := fun h0 ↦ hr (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hq₁_eq : g * q₁' = q₁ := mul_divByMonic_self hg0 (EuclideanDomain.gcd_dvd_right r q₁)
      have hr_eq : g * (r /ₘ g) = r := mul_divByMonic_self hg0 (EuclideanDomain.gcd_dvd_left r q₁)
      have hq₁'0 : q₁' ≠ 0 := fun h0 ↦ hq₁0 (by rw [← hq₁_eq, h0, mul_zero])
      let D₂ := M_R.filter (fun q₂ ↦ q₁ ∣ r * q₂ ∧ q₂ ∣ r * q₁)
      have hτ_rq₁ : (Polynomial.polyDivisorCount (r * q₁) : ℝ) ≤
          (Polynomial.polyDivisorCount r : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ) := by
        exact_mod_cast polyDivisorCount_mul_le r q₁
      have hD₂_card : (D₂.card : ℝ) ≤
          (Polynomial.polyDivisorCount r : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ) :=
        (Nat.cast_le.mpr (by
          rw [Polynomial.polyDivisorCount_def]
          exact Finset.card_le_card fun q₂ hq₂ ↦
            let ⟨hq₂M, _, hdvd2⟩ := Finset.mem_filter.mp hq₂
            Polynomial.mem_monicDivisors_iff.mpr ⟨mul_ne_zero hr hq₁0,
              (Polynomial.mem_monicDivisors_iff.mp (hM_R ▸ hq₂M)).2.1, hdvd2⟩)).trans hτ_rq₁
      rw [← Finset.sum_subset (Finset.filter_subset _ _) fun q₂ _ hnot ↦ by
        dsimp only [term]; rw [ite_eq_right fun hdvd ↦ hnot (Finset.mem_filter.mpr ⟨‹_›, hdvd⟩)]]
      have hterm_q₂ : ∀ q₂ ∈ D₂, term q₁ q₂ ≤
          ((Polynomial.polyDivisorCount q₁ : ℝ) ^ 2 / (2 : ℝ) ^ q₁.natDegree) *
            (((Polynomial.polyDivisorCount r : ℝ) * (Polynomial.polyDivisorCount q₁ : ℝ)) ^ 2 *
              ((2 : ℝ) ^ g.natDegree / (2 : ℝ) ^ q₁.natDegree)) := fun q₂ hq₂ ↦ by
        obtain ⟨hq₂M, hdvd1, hdvd2⟩ := Finset.mem_filter.mp hq₂; obtain ⟨hq₂0, _⟩ := hM_R_sq q₂ hq₂M
        dsimp only [term]; rw [ite_eq_left ⟨hdvd1, hdvd2⟩]
        have hq₁'_q₂ : q₁' ∣ q₂ := (isCoprime_div_gcd hg0).symm.dvd_of_dvd_mul_left (by
          obtain ⟨c, hc⟩ := hdvd1
          exact ⟨c, mul_left_cancel₀ hg0 (by
            (conv_lhs => rw [← mul_assoc, hr_eq, hc, ← hq₁_eq]); ring)⟩)
        have hdeg_le : q₁.natDegree ≤ q₂.natDegree + g.natDegree := by
          have := Polynomial.natDegree_le_of_dvd hq₁'_q₂ hq₂0
          have := Polynomial.natDegree_mul hg0 hq₁'0; rw [hq₁_eq] at this; omega
        have hpow_le :
            ((2 : ℝ) ^ q₂.natDegree)⁻¹ ≤ (2 : ℝ) ^ g.natDegree / (2 : ℝ) ^ q₁.natDegree := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm,
            ← pow_add]; exact pow_le_pow_right₀ (by norm_num) hdeg_le
        rw [div_eq_mul_inv ((Polynomial.polyDivisorCount q₂ : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
          ((polyDivisorCount_le_of_dvd (mul_ne_zero hr hq₁0) hdvd2).trans hτ_rq₁) 2)
          hpow_le (by positivity) (by positivity)) (by positivity)
      exact (((Finset.sum_le_sum hterm_q₂).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hD₂_card (by positivity))).trans_eq (by ring)
    let D_r := Polynomial.monicDivisors r
    have hsum_q₁ : ∑ q₁ ∈ Q₁_tail, (Polynomial.polyDivisorCount q₁ : ℝ) ^ 5 *
          ((2 : ℝ) ^ (EuclideanDomain.gcd r q₁).natDegree / ((2 : ℝ) ^ q₁.natDegree) ^ 2) ≤
        (Polynomial.polyDivisorCount r : ℝ) ^ 6 *
          (2 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) * (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (fun q₁ _ ↦ Polynomial.mem_monicDivisors_iff.mpr
        ⟨hr, monic_of_ne_zero (fun h0 ↦ hr (EuclideanDomain.gcd_eq_zero_iff.mp h0).1),
          EuclideanDomain.gcd_dvd_left r q₁⟩)]
      have hfib_s : ∀ s ∈ D_r,
          ∑ q₁ ∈ Q₁_tail.filter (fun q ↦ EuclideanDomain.gcd r q = s),
            (Polynomial.polyDivisorCount q₁ : ℝ) ^ 5 *
              ((2 : ℝ) ^ (EuclideanDomain.gcd r q₁).natDegree / ((2 : ℝ) ^ q₁.natDegree) ^ 2) ≤
          (Polynomial.polyDivisorCount r : ℝ) ^ 5 *
            (2 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) * (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q : ℝ)) := by
        intro s hs; obtain ⟨_, hsm, hsr⟩ := Polynomial.mem_monicDivisors_iff.mp hs
        have hs0 : s ≠ 0 := hsm.ne_zero
        have hs_deg_lt : s.natDegree < Q := (Polynomial.natDegree_le_of_dvd hsr hr).trans_lt hr_lt_Q
        let F_s := Q₁_tail.filter (fun q ↦ EuclideanDomain.gcd r q = s)
        let M_s := F_s.image (· /ₘ s)
        have hsm_of : ∀ q ∈ F_s, s * (q /ₘ s) = q := fun q hq ↦
          mul_divByMonic_self hs0 ((Finset.mem_filter.mp hq).2 ▸ EuclideanDomain.gcd_dvd_right r q)
        have hMs0 : ∀ m ∈ M_s, m ≠ 0 := fun m hm ↦ by
          obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hm
          exact fun h0 ↦ (hM_R_sq q₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).1).1
            (by rw [← hsm_of q₁ hq₁, h0, mul_zero])
        have hrew_Fs : ∑ q₁ ∈ F_s, (Polynomial.polyDivisorCount q₁ : ℝ) ^ 5 *
              ((2 : ℝ) ^ (EuclideanDomain.gcd r q₁).natDegree / ((2 : ℝ) ^ q₁.natDegree) ^ 2) ≤
            ((Polynomial.polyDivisorCount r : ℝ) ^ 5 * ((2 : ℝ) ^ s.natDegree)⁻¹) *
              ∑ m ∈ M_s, (Polynomial.polyDivisorCount m : ℝ) ^ 5 / ((2 : ℝ) ^ m.natDegree) ^ 2 := by
          rw [Finset.sum_image (fun q₁ hq₁ q₂ hq₂ heq ↦ by
            rw [← hsm_of q₁ hq₁, ← hsm_of q₂ hq₂, heq]), Finset.mul_sum]
          refine Finset.sum_le_sum fun q₁ hq₁ ↦ ?_
          have hm0 : q₁ /ₘ s ≠ 0 := hMs0 _ (Finset.mem_image_of_mem _ hq₁)
          have hτ_sm : (Polynomial.polyDivisorCount q₁ : ℝ) ≤
              (Polynomial.polyDivisorCount r : ℝ) * (Polynomial.polyDivisorCount (q₁ /ₘ s) : ℝ) :=
            (show (Polynomial.polyDivisorCount q₁ : ℝ) ≤ (Polynomial.polyDivisorCount s : ℝ) *
                (Polynomial.polyDivisorCount (q₁ /ₘ s) : ℝ) by
              conv_lhs => rw [← hsm_of q₁ hq₁]
              exact_mod_cast polyDivisorCount_mul_le s (q₁ /ₘ s)).trans
              (mul_le_mul_of_nonneg_right (polyDivisorCount_le_of_dvd hr hsr) (Nat.cast_nonneg _))
          rw [(Finset.mem_filter.mp hq₁).2,
            show q₁.natDegree = s.natDegree + (q₁ /ₘ s).natDegree by
              conv_lhs => rw [← hsm_of q₁ hq₁]; exact Polynomial.natDegree_mul hs0 hm0, pow_add]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_sm 5)
            (by positivity)).trans_eq (by field_simp [(by positivity : (2 : ℝ) ^ s.natDegree ≠ 0)])
        have hsum_Ms := sum_rpow_polyDivisorCount_tail_le hε₁ hε₁_le10 hCm_pos hdiv_m
          M_s hMs0 (Q - s.natDegree) (prodPrimesLt R).natDegree fun m hm ↦ by
            obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨hq₁M, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1
            have hdeg_q₁ : q₁.natDegree = s.natDegree + (q₁ /ₘ s).natDegree := by
              conv_lhs => rw [← hsm_of q₁ hq₁]; exact Polynomial.natDegree_mul hs0 (hMs0 _ hm)
            obtain ⟨_, _, hq₁_dvd⟩ := Polynomial.mem_monicDivisors_iff.mp (hM_R ▸ hq₁M)
            exact ⟨by omega, Polynomial.natDegree_le_of_dvd
              (dvd_trans ⟨s, mul_comm s _ ▸ (hsm_of q₁ hq₁).symm⟩ hq₁_dvd) (prodPrimesLt_ne_zero R)⟩
        have hpow_q : ((2 : ℝ) ^ s.natDegree)⁻¹ *
            (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q - s.natDegree : ℕ)) ≤
            (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q : ℝ)) := by
          rw [Nat.cast_sub hs_deg_lt.le, ← Real.rpow_natCast 2 s.natDegree,
            ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
        exact ((hrew_Fs.trans (mul_le_mul_of_nonneg_left hsum_Ms (by positivity))).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_left hpow_q (by positivity))
      exact ((Finset.sum_le_sum hfib_s).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans_eq
        (by rw [← Polynomial.polyDivisorCount_def]; ring)
    have htotal : |betaTrunc R Q u r - betaCoeff R u r| ≤
        (4 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) *
          (Polynomial.polyDivisorCount r : ℝ) ^ 11 * (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q : ℝ)) := by
      have hbad1 : ∑ p ∈ Bad, |inner p.1 p.2| ≤
          (Polynomial.polyDivisorCount r : ℝ) ^ 2 * ∑ p ∈ Bad, term p.1 p.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p hp ↦ hinner_bound p (Finset.mem_filter.mp hp).1
      have hq₁₂ : ∑ q₁ ∈ Q₁_tail, ∑ q₂ ∈ M_R, term q₁ q₂ ≤
          (Polynomial.polyDivisorCount r : ℝ) ^ 9 * (2 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) *
            (2 : ℝ) ^ ((5 * ε₁ - 1) * (Q : ℝ)) :=
        (((Finset.sum_le_sum fun q₁ hq₁ ↦ (hinner_q₂ q₁ hq₁).trans_eq (mul_assoc _ _ _)).trans_eq
          (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsum_q₁ (by positivity))).trans_eq (by ring)
      exact (hdiff_sub.trans (hbad1.trans (mul_le_mul_of_nonneg_left (hsym_bound.trans
        (mul_le_mul_of_nonneg_left hq₁₂ (by norm_num))) (by positivity)))).trans_eq (by ring)
    have hexp_bound : 11 * ε₂ * (r.natDegree : ℝ) + (5 * ε₁ - 1) * (Q : ℝ) +
        Real.log (5 * A_const) / Real.log 2 ≤ -K := by
      have h1 : 11 * ε₂ * (r.natDegree : ℝ) ≤
          (ε / 2) * K + C₁' * Real.log ((N : ℝ) + 2) + (ε / (2 * (1 + ε))) * C₂ := by
        rw [show 11 * ε₂ = ε / (2 * (1 + ε)) by dsimp only [ε₂]; field_simp; norm_num]
        exact (mul_le_mul_of_nonneg_left hr_deg (by positivity)).trans_eq
          (by dsimp only [C₁']; field_simp)
      have h2 : (5 * ε₁ - 1) * (Q : ℝ) ≤ ((5 / 2) * ε - 1) * ((N : ℝ) / 8 - 1) := by
        have hN_sub : (0 : ℝ) ≤ (N : ℝ) / 8 - 1 := by
          linarith [show (8 : ℝ) ≤ (N : ℝ) from by exact_mod_cast (show 8 ≤ N by omega)]
        exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonpos_left hQ_ge (by linarith))
      have hK_eq : K = (1 / 8 - ε) * (N : ℝ) := rfl
      have hε_sq : 0 ≤ ε ^ 2 * (N : ℝ) := by positivity
      dsimp only [C₂'] at hlog_N₂; nlinarith
    have hA_eq : 5 * ((4 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) * C_r ^ 11) =
        (2 : ℝ) ^ (Real.log (5 * A_const) / Real.log 2) := by
      rw [show 5 * ((4 * C_m ^ 5 / (1 - (2 : ℝ) ^ (5 * ε₁ - 1))) * C_r ^ 11) = 5 * A_const by
          dsimp only [A_const]; ring, Real.rpow_def_of_pos (by norm_num),
        mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by positivity)]
    have hCr_pow : (Polynomial.polyDivisorCount r : ℝ) ^ 11 ≤
        C_r ^ 11 * (2 : ℝ) ^ (11 * ε₂ * (r.natDegree : ℝ)) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_r hr) 11).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          Nat.cast_ofNat]; congr 2; ring)
    refine ((htotal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      hCr_pow (by positivity)) (by positivity))).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound) (by norm_num))
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), ← hA_eq]; ring
  · rw [(((inFourierClass_iff 9 (R + Q) _ (betaTrunc R Q)).mp
        (betaTrunc_inFourierClass R Q)) hr (by convert hu)).1 (Or.inl hsqr),
      betaCoeff_eq_zero_of_not_squarefree R hr hu hsqr, sub_self, abs_zero]; positivity

/-- Proposition `\label{original_3_4}` (Section 9, singular series approximation): for
$\varepsilon > 0$ and $C_1, C_2 \in \mathbb{R}$, for all sufficiently large $N$
(with $R = \lfloor N/4 \rfloor$, $Q = \lfloor N/8 \rfloor$, $K = (\frac{1}{8} - \varepsilon) N$)
and any nonzero $r$ and $u \in (\mathbf{F}_2[x]/(r))^\times$ satisfying
$\deg r \le (1 + \varepsilon) K + C_1 \log(N + 2) + C_2$,
$$|\beta^{\mathrm{trunc}}(u/r) - \beta(u/r)| \le \frac{1}{5} 2^{-K}.$$ -/
theorem abs_betaTrunc_sub_betaCoeff_le {ε C₁ C₂ : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {r u : (ZMod 2)[X]} [DecidablePred (IsCoprime r)], r ≠ 0 →
        u ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r) →
        (r.natDegree : ℝ) ≤ (1 + ε) * ((1 / 8 - ε) * (N : ℝ)) +
          C₁ * Real.log ((N : ℝ) + 2) + C₂ →
        |betaTrunc (N / 4) (N / 8) u r - betaCoeff (N / 4) u r| ≤
          (1 / 5 : ℝ) * (2 : ℝ) ^ (-((1 / 8 - ε) * (N : ℝ))) := by
  rcases lt_trichotomy ε (1 / 8) with hlt | rfl | hgt
  · exact abs_betaTrunc_sub_betaCoeff_le_lt hε hlt
  · obtain ⟨N₀, hN₀⟩ := abs_betaTrunc_sub_betaCoeff_le_lt (C₁ := C₁) (C₂ := C₂)
      (show (0 : ℝ) < 1 / 16 by norm_num) (by norm_num)
    refine ⟨N₀, fun {N} hN {r} {u} _ hr hu hr_deg ↦ ?_⟩
    have hr_deg' : (r.natDegree : ℝ) ≤ (1 + (1 / 16 : ℝ)) * ((1 / 8 - 1 / 16) * (N : ℝ)) +
        C₁ * Real.log ((N : ℝ) + 2) + C₂ := by
      have hnonneg : (0 : ℝ) ≤ (1 + (1 / 16 : ℝ)) * ((1 / 8 - 1 / 16) * (N : ℝ)) := by positivity
      linarith
    refine (hN₀ hN hr hu hr_deg').trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      (by norm_num)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  · obtain ⟨N₁, hN₁⟩ :=
      log_add_two_le_linear (show 0 < (1 + ε) * (ε - 1 / 8) by nlinarith) C₁ C₂
    refine ⟨N₁, fun {N} hN {r} {u} _ _ _ hr_deg ↦ ?_⟩
    have hlog := (hN₁ N hN).2
    have hdeg0 : (0 : ℝ) ≤ (r.natDegree : ℝ) := Nat.cast_nonneg r.natDegree
    have hmul_eq : (1 + ε) * ((1 / 8 - ε) * (N : ℝ)) = -(((1 + ε) * (ε - 1 / 8)) * (N : ℝ)) := by
      ring
    rw [hmul_eq] at hr_deg
    exfalso; linarith

end CongruenceSumAndBetaApprox

/-! ### 3. Non-negativity and Lower Bound for $\beta(u/s)$ (`\label{section_3_6}`) -/

section BetaNonnegAndLowerBound

/-- Local normalized product factor $u_r(f) = (1 - 2^{-\deg r})(1 + 3 \cdot 2^{-\deg r})
\Lambda_r(f+1) \tau^2_r(f)$ (`\label{section_3_6}`). -/
noncomputable def localBetaWeight (r f : (ZMod 2)[X]) : ℝ :=
  (1 - (2 : ℝ) ^ (-(r.natDegree : ℤ))) * (1 + 3 * (2 : ℝ) ^ (-(r.natDegree : ℤ))) *
    lambdaPrimeMod r (f + 1) * tauSqMod r f

/-- Local Fourier coefficient $\widehat{u}_r(g)$ of $u_r$ modulo $r$:
$1 + 2 \cdot 2^{-\deg r}$ when $r \mid g$, and $2^{-\deg r}(3 - e(g r^{-1}))$ otherwise
(`\label{section_3_6}`). -/
noncomputable def localBetaFourier (r g : (ZMod 2)[X]) : ℝ := by
  classical
  exact if r ∣ g then 1 + 2 * (2 : ℝ) ^ (-(r.natDegree : ℤ))
    else (2 : ℝ) ^ (-(r.natDegree : ℤ)) * (3 - addCharInf (fracToLaurentInf g r))

theorem localBetaFourier_nonneg (r g : (ZMod 2)[X]) : 0 ≤ localBetaFourier r g := by
  classical
  dsimp only [localBetaFourier]
  split_ifs <;> [positivity; exact mul_nonneg (by positivity)
    (by linarith [(le_abs_self _).trans (abs_addCharInf (fracToLaurentInf g r)).le])]

private theorem localBetaWeight_eq_sum_localBetaFourier {r : (ZMod 2)[X]} (hr : Irreducible r)
    (f : (ZMod 2)[X]) : localBetaWeight r f =
      ∑ g ∈ polyDegreeLt r.natDegree,
        localBetaFourier r g * addCharInf (fracToLaurentInf (g * f) r) := by
  classical
  have h0_mem : (0 : (ZMod 2)[X]) ∈ polyDegreeLt r.natDegree := zero_mem_polyDegreeLt r.natDegree
  have hsum_h : ∀ h : (ZMod 2)[X],
      ∑ g ∈ (polyDegreeLt r.natDegree).erase 0, addCharInf (fracToLaurentInf (g * h) r) =
        (if r ∣ h then (2 : ℝ) ^ r.natDegree else 0) - 1 := fun h ↦ by
    have hfull : ∑ g ∈ polyDegreeLt r.natDegree, addCharInf (fracToLaurentInf (g * h) r) =
        if r ∣ h then (2 : ℝ) ^ r.natDegree else 0 := by
      simp_rw [mul_comm _ h]; exact sum_addCharInf_polyDegreeLt_mul_inv_eq hr.ne_zero h
    rw [← Finset.add_sum_erase _ _ h0_mem] at hfull
    simp only [zero_mul, fracToLaurentInf_zero_left, addCharInf_zero] at hfull; linarith
  have hterm : ∀ g ∈ (polyDegreeLt r.natDegree).erase 0,
      localBetaFourier r g * addCharInf (fracToLaurentInf (g * f) r) =
        (2 : ℝ) ^ (-(r.natDegree : ℤ)) * (3 * addCharInf (fracToLaurentInf (g * f) r) -
          addCharInf (fracToLaurentInf (g * (f + 1)) r)) := fun g hg ↦ by
    obtain ⟨hg0, hg_mem⟩ := Finset.mem_erase.mp hg
    have hndvd : ¬ r ∣ g := fun hrd ↦ not_lt_of_ge (Polynomial.natDegree_le_of_dvd hrd hg0)
      ((mem_polyDegreeLt_iff_natDegree_lt hg0).mp hg_mem)
    dsimp only [localBetaFourier]
    rw [ite_eq_right hndvd, mul_assoc, show g * (f + 1) = g + g * f by ring,
      fracToLaurentInf_add_left, addCharInf_add]; ring
  rw [← Finset.add_sum_erase _ _ h0_mem, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_h f, hsum_h (f + 1)]
  simp only [localBetaFourier, dvd_zero, ↓reduceIte, zero_mul, fracToLaurentInf_zero_left,
    addCharInf_zero, mul_one, zpow_neg, zpow_natCast, localBetaWeight]
  have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ r.natDegree :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) hr.natDegree_pos)
  by_cases hf1 : r ∣ f + 1
  · rw [lambdaPrimeMod_of_dvd hf1, ite_eq_left hf1, ite_eq_right fun hf ↦
      hr.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hf1 hf))]
    field_simp [(by positivity : (2 : ℝ) ^ r.natDegree ≠ 0)]; ring
  · have hne1 : (2 : ℝ) ^ r.natDegree - 1 ≠ 0 := by linarith
    rw [lambdaPrimeMod_of_not_dvd hf1, ite_eq_right hf1]
    by_cases hf : r ∣ f <;>
      [rw [tauSqMod_of_dvd hf, ite_eq_left hf]; rw [tauSqMod_of_not_dvd hf, ite_eq_right hf]] <;>
      (field_simp [(by positivity : (2 : ℝ) ^ r.natDegree ≠ 0), hne1,
        (by positivity : (2 : ℝ) ^ r.natDegree + 3 ≠ 0)]; ring)

/-- Euler-product normalization constant
$\prod_{r \in G_R,\, r \text{ prime}} (1 - 2^{-\deg r})^{-1} (1 + 3 \cdot 2^{-\deg r})^{-1}$
(`\label{section_3_6}`). -/
noncomputable def betaEulerNormConst (R : ℕ) : ℝ :=
  ∏ r ∈ primesLt R,
    ((1 - (2 : ℝ) ^ (-(r.natDegree : ℤ))) * (1 + 3 * (2 : ℝ) ^ (-(r.natDegree : ℤ))))⁻¹

private theorem local_factor_pos {r : (ZMod 2)[X]} (hr : Irreducible r) :
    0 < (1 - (2 : ℝ) ^ (-(r.natDegree : ℤ))) * (1 + 3 * (2 : ℝ) ^ (-(r.natDegree : ℤ))) :=
  mul_pos (sub_pos.mpr ((zpow_le_zpow_right₀ (by norm_num) (show -(r.natDegree : ℤ) ≤ -1 by
    have := hr.natDegree_pos; omega)).trans_lt (by norm_num : (2 : ℝ) ^ (-1 : ℤ) < 1)))
    (by positivity)

private theorem betaEulerNormConst_pos (R : ℕ) : 0 < betaEulerNormConst R :=
  Finset.prod_pos fun _ hr ↦ inv_pos.mpr (local_factor_pos (mem_primesLt.mp hr).2)

private theorem lambdaTilde_mul_hTilde_eq_norm_prod (R : ℕ) (f : (ZMod 2)[X]) :
    lambdaTilde R (f + 1) * hTilde R f =
      betaEulerNormConst R * ∏ r ∈ primesLt R, localBetaWeight r f := by
  rw [lambdaTilde_def, hTilde_def, betaEulerNormConst, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_; dsimp only [localBetaWeight]
  rw [← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (local_factor_pos (mem_primesLt.mp hr).2).ne', one_mul]

private noncomputable def tupleNumerator (R : ℕ)
    (g : ∀ r : primesLt R, polyDegreeLt r.1.natDegree) : (ZMod 2)[X] :=
  ∑ r : primesLt R, (g r).1 * (prodPrimesLt R /ₘ r.1)

private theorem betaCoeff_eq_sum_tuple (R : ℕ) {s₀ u₀ : (ZMod 2)[X]}
    [DecidablePred (IsCoprime s₀)] [∀ x y : (ZMod 2)[X], Decidable (x ∣ y)]
    (hs₀ : s₀ ∈ Polynomial.monicDivisors (prodPrimesLt R))
    (hu₀ : u₀ ∈ (polyDegreeLt s₀.natDegree).filter (IsCoprime s₀)) :
    betaCoeff R u₀ s₀ = betaEulerNormConst R *
      ∑ g : ∀ r : primesLt R, polyDegreeLt r.1.natDegree,
        if prodPrimesLt R ∣ tupleNumerator R g + u₀ * (prodPrimesLt R /ₘ s₀) then
          ∏ r : primesLt R, localBetaFourier r.1 (g r).1 else 0 := by
  classical
  set P := prodPrimesLt R; have hP0 : P ≠ 0 := prodPrimesLt_ne_zero R
  obtain ⟨_, hs₀m, _⟩ := Polynomial.mem_monicDivisors_iff.mp hs₀; have hs₀0 : s₀ ≠ 0 := hs₀m.ne_zero
  have hu₀' : u₀ ∈ (polyDegreeLt s₀.natDegree).filter (IsCoprime s₀) := by convert hu₀
  have hscale : ∀ {s u : (ZMod 2)[X]}, s ∈ Polynomial.monicDivisors P → ∀ f : (ZMod 2)[X],
      fracToLaurentInf (u * f) s = fracToLaurentInf (u * (P /ₘ s) * f) P := fun {s u} hs f ↦ by
    obtain ⟨_, hsm, hs_dvd⟩ := Polynomial.mem_monicDivisors_iff.mp hs
    have hs_eq := mul_divByMonic_self hsm.ne_zero hs_dvd; conv_rhs => enter [2]; rw [← hs_eq]
    rw [show u * (P /ₘ s) * f = (P /ₘ s) * (u * f) by ring, mul_comm s _,
      fracToLaurentInf_mul_cancel fun h0 ↦ hP0 (by rw [← hs_eq, h0, mul_zero])]
  have hfrac_add_s : ∀ {s u : (ZMod 2)[X]}, s ∈ Polynomial.monicDivisors P →
      ∀ f : (ZMod 2)[X], fracToLaurentInf (u * f) s + fracToLaurentInf (u₀ * f) s₀ =
        fracToLaurentInf ((u * (P /ₘ s) + u₀ * (P /ₘ s₀)) * f) P := fun {s u} hs f ↦ by
    rw [hscale hs, hscale hs₀, ← fracToLaurentInf_add_left, add_mul]
  have hlhs : ∑ f ∈ polyDegreeLt P.natDegree,
        (lambdaTilde R (f + 1) * hTilde R f) * addCharInf (fracToLaurentInf (u₀ * f) s₀) =
      (2 : ℝ) ^ P.natDegree * betaCoeff R u₀ s₀ := by
    simp_rw [lambdaTilde_mul_hTilde_eq_sum_betaCoeff R, Finset.sum_mul]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [← Finset.sum_sigma (f := fun (x : Σ _ : (ZMod 2)[X], (ZMod 2)[X]) ↦
      ∑ f ∈ polyDegreeLt P.natDegree, betaCoeff R x.2 x.1 *
        addCharInf (fracToLaurentInf (x.2 * f) x.1) * addCharInf (fracToLaurentInf (u₀ * f) s₀))]
    refine (Finset.sum_eq_single (⟨s₀, u₀⟩ : Σ _ : (ZMod 2)[X], (ZMod 2)[X]) ?_
      (fun h ↦ absurd (Finset.mem_sigma.mpr ⟨hs₀, by convert hu₀'⟩) h)).trans ?_
    · rintro ⟨s, u⟩ hsu hne; obtain ⟨hs, hu⟩ := Finset.mem_sigma.mp hsu; dsimp only at hs hu
      simp_rw [mul_assoc, ← addCharInf_add, hfrac_add_s hs, ← Finset.mul_sum,
        sum_addCharInf_polyDegreeLt_mul_inv_eq hP0]
      have hu₀_mod : u₀ %ₘ s₀ = u₀ := (Polynomial.modByMonic_eq_self_iff hs₀m).mpr
        (by rw [Polynomial.degree_eq_natDegree hs₀0]
            exact mem_polyDegreeLt.mp (Finset.mem_filter.mp hu₀').1)
      rw [ite_eq_right fun ⟨q, hq⟩ ↦ by
        obtain ⟨_, hsm, _⟩ := Polynomial.mem_monicDivisors_iff.mp hs
        refine fracToLaurentInf_sub_not_mem_range_of_ne hsm.ne_zero hs₀0
          (Finset.mem_filter.mp hu₀').2.symm hu
          (fun h ↦ hne (Sigma.ext h.1 (heq_of_eq (h.2.trans hu₀_mod)))) ⟨q, ?_⟩
        have h1 := hfrac_add_s (u := u) hs 1; simp only [mul_one] at h1
        rw [sub_eq_add_neg, ← fracToLaurentInf_neg_left, CharTwo.neg_eq u₀, h1, hq,
          fracToLaurentInf_def, map_mul, mul_div_cancel_left₀ _ (polyToLaurentInf_ne_zero hP0)],
        mul_zero]
    · simp_rw [mul_assoc, ← addCharInf_add, hfrac_add_s hs₀, ← Finset.mul_sum,
        sum_addCharInf_polyDegreeLt_mul_inv_eq hP0]
      rw [ite_eq_left ⟨0, by rw [← two_mul, CharTwo.two_eq_zero (R := (ZMod 2)[X]),
        zero_mul, mul_zero]⟩, mul_comm]
  have hrhs : ∑ f ∈ polyDegreeLt P.natDegree,
        (lambdaTilde R (f + 1) * hTilde R f) * addCharInf (fracToLaurentInf (u₀ * f) s₀) =
      (2 : ℝ) ^ P.natDegree * (betaEulerNormConst R *
        ∑ g : ∀ r : primesLt R, polyDegreeLt r.1.natDegree,
          if P ∣ tupleNumerator R g + u₀ * (P /ₘ s₀) then
            ∏ r : primesLt R, localBetaFourier r.1 (g r).1 else 0) := by
    have hprod_char : ∀ (S : Finset (primesLt R)) (a : primesLt R → (ZMod 2)[X]),
        ∏ r ∈ S, addCharInf (fracToLaurentInf (a r) r.1) =
          addCharInf (fracToLaurentInf (∑ r ∈ S, a r * (P /ₘ r.1)) P) := fun S a ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert r S hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, ← addCharInf_add]; congr 1
        have hterm := hscale (s := r.1) (u := a r) (Polynomial.mem_monicDivisors_iff.mpr
          ⟨hP0, monic_of_ne_zero (mem_primesLt.mp r.2).2.ne_zero,
            Finset.dvd_prod_of_mem id r.2⟩) 1
        simp only [mul_one] at hterm; rw [hterm, fracToLaurentInf_add_left]
    have hprod_expand : ∀ f : (ZMod 2)[X], ∏ r ∈ primesLt R, localBetaWeight r f =
        ∑ g : ∀ r : primesLt R, polyDegreeLt r.1.natDegree,
          (∏ r : primesLt R, localBetaFourier r.1 (g r).1) *
            addCharInf (fracToLaurentInf (tupleNumerator R g * f) P) := fun f ↦ by
      rw [show ∏ r ∈ primesLt R, localBetaWeight r f =
          ∏ r : primesLt R, ∑ g : polyDegreeLt r.1.natDegree,
            localBetaFourier r.1 g.1 * addCharInf (fracToLaurentInf (g.1 * f) r.1) by
        rw [← Finset.prod_coe_sort (primesLt R)]; refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [localBetaWeight_eq_sum_localBetaFourier (mem_primesLt.mp r.2).2 f]
        exact (Finset.sum_coe_sort (polyDegreeLt r.1.natDegree) _).symm, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.prod_mul_distrib, hprod_char]; congr 3
      dsimp only [tupleNumerator]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [P]; ring
    simp_rw [lambdaTilde_mul_hTilde_eq_norm_prod, hprod_expand, mul_assoc,
      Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
    refine congrArg (betaEulerNormConst R * ·) ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hfrac_g : ∀ f : (ZMod 2)[X],
        fracToLaurentInf (tupleNumerator R g * f) P + fracToLaurentInf (u₀ * f) s₀ =
          fracToLaurentInf ((tupleNumerator R g + u₀ * (P /ₘ s₀)) * f) P := fun f ↦ by
      have hP_div : P /ₘ P = 1 :=
        mul_left_cancel₀ hP0 ((mul_divByMonic_self hP0 dvd_rfl).trans (mul_one P).symm)
      simpa only [hP_div, mul_one] using hfrac_add_s (s := P) (u := tupleNumerator R g)
        (Polynomial.mem_monicDivisors_iff.mpr ⟨hP0, prodPrimesLt_monic R, dvd_rfl⟩) f
    simp_rw [mul_assoc, ← addCharInf_add, hfrac_g, ← Finset.mul_sum,
      sum_addCharInf_polyDegreeLt_mul_inv_eq hP0]; split_ifs <;> ring
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ P.natDegree ≠ 0) (hlhs.symm.trans hrhs)

private theorem betaCoeff_zero_right_nonneg (R : ℕ) (u : (ZMod 2)[X]) : 0 ≤ betaCoeff R u 0 := by
  classical
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [show betaCoeff R 0 0 = lambdaTilde R 1 * hTilde R 0 by
      rw [betaCoeff_def, lambdaTilde_eq_sum_divisors R 1, hTilde_eq_sum_divisors R 0,
        Finset.sum_mul_sum]
      simp only [mul_zero, zero_mul, sub_self, dvd_zero, ↓reduceIte, one_mul,
        fracToLaurentInf_zero_left, addCharInf_zero, Finset.sum_const, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, lambdaTilde_def, hTilde_def]
    refine mul_nonneg (Finset.prod_nonneg fun r hr ↦ ?_) (Finset.prod_nonneg fun r _ ↦ ?_)
    · have hsub : 0 < (2 : ℝ) ^ r.natDegree - 1 := sub_pos.mpr
        (one_lt_pow₀ (by norm_num) (mem_primesLt.mp hr).2.natDegree_pos.ne')
      rw [lambdaPrimeMod_def]; split_ifs <;> positivity
    · rw [tauSqMod_def]; split_ifs <;> positivity
  · rw [betaCoeff_def]
    refine le_of_eq (Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hdvd ↦ ?_).symm
    simp only [mul_zero, zero_dvd_iff, zero_sub, neg_eq_zero, mul_eq_zero] at hdvd
    exact hdvd.elim hu0 fun h ↦ h.elim (Polynomial.mem_monicDivisors_iff.mp hq₁).2.1.ne_zero
      (Polynomial.mem_monicDivisors_iff.mp hq₂).2.1.ne_zero

/-- Proposition `\label{original_3_6}` (part 1, Section 10): every Fourier coefficient
$\beta(u/s)$ is real and non-negative. -/
theorem betaCoeff_nonneg (R : ℕ) (u s : (ZMod 2)[X]) : 0 ≤ betaCoeff R u s := by
  classical
  rcases eq_or_ne s 0 with rfl | hs; · exact betaCoeff_zero_right_nonneg R u
  set d := EuclideanDomain.gcd u s
  have hd0 : d ≠ 0 := fun h0 ↦ hs (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hu_eq := mul_divByMonic_self hd0 (EuclideanDomain.gcd_dvd_left u s)
  have hs_eq := mul_divByMonic_self hd0 (EuclideanDomain.gcd_dvd_right u s)
  set s₀ := s /ₘ d; have hs₀ : s₀ ≠ 0 := fun h0 ↦ hs (by rw [← hs_eq, h0, mul_zero])
  rw [show betaCoeff R u s = betaCoeff R (u /ₘ d) s₀ by
    rw [betaCoeff_def, betaCoeff_def]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦
      Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
    rw [show q₁ * q₂ * s = d * (q₁ * q₂ * s₀) by (conv_lhs => rw [← hs_eq]); ring,
      show (t₁ * q₂ + t₂ * q₁) * s - u * (q₁ * q₂) =
        d * ((t₁ * q₂ + t₂ * q₁) * s₀ - (u /ₘ d) * (q₁ * q₂)) by
          (conv_lhs => rw [← hs_eq, ← hu_eq]); ring,
      mul_dvd_mul_iff_left hd0], ← betaCoeff_mod_left R (u /ₘ d) s₀]
  have hu' := modByMonic_mem_filter_isCoprime hs₀ (isCoprime_div_gcd hd0)
  by_cases hsqr : Squarefree s₀
  · by_cases hs_mem : s₀ ∈ Polynomial.monicDivisors (prodPrimesLt R)
    · rw [betaCoeff_eq_sum_tuple R hs_mem hu']
      refine mul_nonneg (betaEulerNormConst_pos R).le (Finset.sum_nonneg fun g _ ↦ ?_)
      split_ifs <;> [exact Finset.prod_nonneg fun r _ ↦ localBetaFourier_nonneg _ _; exact le_rfl]
    · rw [betaCoeff_def]
      refine le_of_eq (Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦
        Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun t₂ _ ↦ ite_eq_right fun ⟨k, hk⟩ ↦
          hs_mem (squarefree_mem_monicDivisors_prodPrimesLt_of_dvd hs₀ hsqr fun _ hp hps ↦
            (hp.prime.dvd_or_dvd (dvd_trans hps ((Finset.mem_filter.mp hu').2.dvd_of_dvd_mul_left
              ⟨(t₁ * q₂ + t₂ * q₁) - q₁ * q₂ * k, by linear_combination -hk⟩))).elim
              (fun h ↦ dvd_trans h (Polynomial.mem_monicDivisors_iff.mp hq₁).2.2)
              (fun h ↦ dvd_trans h (Polynomial.mem_monicDivisors_iff.mp hq₂).2.2))).symm
  · rw [betaCoeff_eq_zero_of_not_squarefree R hs₀ hu' hsqr]

/-- Proposition `\label{original_3_6}` (part 2, Section 10): the zero-mode Fourier coefficient
satisfies $\beta(0) \ge 1$ uniformly in $R$. -/
theorem one_le_betaCoeff_zero_one (R : ℕ) : 1 ≤ betaCoeff R 0 1 := by
  classical
  rw [betaCoeff_eq_sum_tuple R
    (Polynomial.mem_monicDivisors_iff.mpr ⟨prodPrimesLt_ne_zero R, Polynomial.monic_one, one_dvd _⟩)
    (Finset.mem_filter.mpr ⟨zero_mem_polyDegreeLt _, isCoprime_one_left⟩)]
  let g₀ : ∀ r : primesLt R, polyDegreeLt r.1.natDegree := fun _ ↦ ⟨0, zero_mem_polyDegreeLt _⟩
  rw [(Finset.sum_eq_single g₀ (fun g _ hg_ne ↦ ite_eq_right fun hdvd ↦ hg_ne ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left (by
        rw [show tupleNumerator R g₀ = 0 from Finset.sum_eq_zero fun _ _ ↦ zero_mul _,
          zero_add, zero_mul]; exact dvd_zero _)),
    betaEulerNormConst, Finset.prod_coe_sort (primesLt R) (fun r ↦ localBetaFourier r 0),
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_induction _ (fun x ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun r hr ↦ ?_
    set x : ℝ := (2 : ℝ) ^ (-(r.natDegree : ℤ)); have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := (zpow_le_zpow_right₀ (by norm_num)
      (show -(r.natDegree : ℤ) ≤ -1 by
        have := (mem_primesLt.mp hr).2.natDegree_pos; omega)).trans_eq (by norm_num)
    rw [show localBetaFourier r 0 = 1 + 2 * x by simp [localBetaFourier, x], inv_mul_eq_div,
      one_le_div (mul_pos (by linarith) (by positivity))]; nlinarith
  · rw [zero_mul, add_zero] at hdvd; funext r₀; apply Subtype.ext
    have hri : Irreducible r₀.1 := (mem_primesLt.mp r₀.2).2
    have hr₀_dvd_P : r₀.1 ∣ prodPrimesLt R := Finset.dvd_prod_of_mem id r₀.2
    have hrest : r₀.1 ∣ ∑ r ∈ Finset.univ.erase r₀, (g r).1 * (prodPrimesLt R /ₘ r.1) :=
      Finset.dvd_sum fun r hr ↦ dvd_mul_of_dvd_right ((hri.prime.dvd_or_dvd
        ((mul_divByMonic_self (mem_primesLt.mp r.2).2.ne_zero
          (Finset.dvd_prod_of_mem id r.2)) ▸ hr₀_dvd_P)).resolve_left fun hr₀_r ↦
        (Finset.mem_erase.mp hr).1 (Subtype.ext (eq_of_associated
          (hri.associated_of_dvd (mem_primesLt.mp r.2).2 hr₀_r).symm))) _
    have hr₀_dvd_term : r₀.1 ∣ (g r₀).1 * (prodPrimesLt R /ₘ r₀.1) :=
      (dvd_add_left hrest).mp ((Finset.add_sum_erase Finset.univ
        (fun r : primesLt R ↦ (g r).1 * (prodPrimesLt R /ₘ r.1)) (Finset.mem_univ r₀)) ▸
        dvd_trans hr₀_dvd_P hdvd)
    by_contra hne0
    exact absurd (Polynomial.natDegree_le_of_dvd
      ((hri.prime.dvd_or_dvd hr₀_dvd_term).resolve_right fun hq ↦
        hri.not_isUnit (squarefree_prod_primesLt R r₀.1
          ((mul_divByMonic_self hri.ne_zero hr₀_dvd_P) ▸ mul_dvd_mul_left r₀.1 hq))) hne0)
      (not_le_of_gt ((mem_polyDegreeLt_iff_natDegree_lt hne0).mp (g r₀).2))

end BetaNonnegAndLowerBound

end Papers.arxiv_2510_27573
