module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Beri, Joshua Zelinsky, "On near
   superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem", arXiv:2505.08160,
   https://arxiv.org/abs/2505.08160. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2505_08160.Defs

import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic

/-!
# Asymptotic Density Zero and Type II / Hybrid Superperfect Numbers

Asymptotic natural density theorems for divisor-sum ratios and near superperfect numbers, together
with properties, concrete benchmarks, and density-zero theorems for Type II near and deficient
superperfect numbers, $k$-near superperfect numbers, and $a$-$b$ hybrid superperfect sets $S_{a,b}$
from Satvik Beri and Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture,
and Mertens' theorem* (`arXiv:2505.08160v1`).

## Main declarations

- Divisor-sum asymptotic density 1 and Type I density 0:
  `hasAsymptoticDensity_exists_prime_isExactDivisor_mod_neg_one`,
  `hasAsymptoticDensity_factorial_dvd_sigma`,
  `hasAsymptoticDensity_sigma_sigma_gt_mul_sigma`,
  `hasAsymptoticDensity_isNearOrDeficientSuperperfect_zero`,
  `hasAsymptoticDensity_isNearSuperperfect_zero`,
  `hasAsymptoticDensity_isDeficientSuperperfect_zero`.
- Type II near and deficient superperfect properties and benchmarks:
  `isTypeIINearSuperperfect_of_prime_two_pow_sub_one`,
  `isTypeIINearSuperperfect_mersenne`,
  `isTypeIINearSuperperfect_forty_five`,
  `isTypeIINearSuperperfect_of_mem_initial_finset`,
  `isTypeIIDeficientSuperperfect_one`,
  `isTypeIIDeficientSuperperfect_of_mem_initial_finset`.
- Signed divisor, Type II, $k$-near superperfect, and $a$-$b$ hybrid density 0:
  `hasAsymptoticDensity_exists_int_dvd_sigma_zero`,
  `hasAsymptoticDensity_isTypeIINearSuperperfect_zero`,
  `hasAsymptoticDensity_isTypeIIDeficientSuperperfect_zero`,
  `hasAsymptoticDensity_typeII_union_zero`,
  `hasAsymptoticDensity_isKNearSuperperfect_zero`,
  `hasAsymptoticDensity_isTypeIIKNearSuperperfect_zero`,
  `IsNearSuperperfect.mem_hybridSuperperfectSet_one_zero`,
  `IsDeficientSuperperfect.mem_hybridSuperperfectSet_one_zero`,
  `IsTypeIINearSuperperfect.mem_hybridSuperperfectSet_zero_one`,
  `IsTypeIIDeficientSuperperfect.mem_hybridSuperperfectSet_zero_one`,
  `mem_hybridSuperperfectSet_one_one_nine`,
  `not_mem_hybridSuperperfectSet_one_zero_nine`,
  `not_mem_hybridSuperperfectSet_zero_one_nine`,
  `hasAsymptoticDensity_hybridSuperperfectSet_zero`.

## Source correspondence

`arXiv:2505.08160v1` (`main.tex`):
- Section 2 (Lemmas 15–16, `\label{Arb large h(sigma(n)) on set of density 1}`, lines 255–263;
  Proposition 17, `\label{density zero}`, lines 267–270):
  `hasAsymptoticDensity_exists_prime_isExactDivisor_mod_neg_one`,
  `hasAsymptoticDensity_factorial_dvd_sigma`,
  `hasAsymptoticDensity_sigma_sigma_gt_mul_sigma`,
  `hasAsymptoticDensity_isNearOrDeficientSuperperfect_zero`,
  `hasAsymptoticDensity_isNearSuperperfect_zero`,
  `hasAsymptoticDensity_isDeficientSuperperfect_zero`.
- Section 4 (lines 369–388):
  `isTypeIINearSuperperfect_of_prime_two_pow_sub_one`,
  `isTypeIINearSuperperfect_mersenne`,
  `isTypeIINearSuperperfect_forty_five`,
  `isTypeIINearSuperperfect_of_mem_initial_finset`,
  `isTypeIIDeficientSuperperfect_one`,
  `isTypeIIDeficientSuperperfect_of_mem_initial_finset`.
- Section 4 (Proposition 30, `\label{stronger density zero claim}`, lines 391–408):
  `hasAsymptoticDensity_exists_int_dvd_sigma_zero`,
  `hasAsymptoticDensity_isTypeIINearSuperperfect_zero`,
  `hasAsymptoticDensity_isTypeIIDeficientSuperperfect_zero`,
  `hasAsymptoticDensity_typeII_union_zero`,
  `hasAsymptoticDensity_isKNearSuperperfect_zero`,
  `hasAsymptoticDensity_isTypeIIKNearSuperperfect_zero`,
  `IsNearSuperperfect.mem_hybridSuperperfectSet_one_zero`,
  `IsDeficientSuperperfect.mem_hybridSuperperfectSet_one_zero`,
  `IsTypeIINearSuperperfect.mem_hybridSuperperfectSet_zero_one`,
  `IsTypeIIDeficientSuperperfect.mem_hybridSuperperfectSet_zero_one`,
  `mem_hybridSuperperfectSet_one_one_nine`,
  `not_mem_hybridSuperperfectSet_one_zero_nine`,
  `not_mem_hybridSuperperfectSet_zero_one_nine`,
  `hasAsymptoticDensity_hybridSuperperfectSet_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08160

open Nat Filter Finset
open scoped ArithmeticFunction.sigma Topology

/-! ### 1. Asymptotic Density 1 for `m! ∣ σ 1 n` and Density 0 for Near Superperfect Numbers -/

section DensityLemmas

private lemma hasAsymptoticDensity_zero_of_forall_subset {E : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (B : Set ℕ) (d : ℝ), E ⊆ B ∧ d < ε ∧
      ProbabilityTheory.HasAsymptoticDensity B d) :
    ProbabilityTheory.HasAsymptoticDensity E 0 := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, d, hEB, hdε, hBd⟩ := h (ε / 2) (half_pos hε)
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hBd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hBd.eventually (gt_mem_nhds (by linarith : d < ε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProbabilityTheory.natInitialDensity_nonneg E n)]
  exact (ProbabilityTheory.natInitialDensity_mono_set hEB n).trans_lt (hN n hn)

private lemma hasAsymptoticDensity_zero_of_subset {E B : Set ℕ} (hEB : E ⊆ B)
    (hB : ProbabilityTheory.HasAsymptoticDensity B 0) :
    ProbabilityTheory.HasAsymptoticDensity E 0 :=
  hasAsymptoticDensity_zero_of_forall_subset fun _ hε ↦ ⟨B, 0, hEB, hε, hB⟩

private lemma hasAsymptoticDensity_one_of_subset {A B : Set ℕ} (hAB : A ⊆ B)
    (hA : ProbabilityTheory.HasAsymptoticDensity A 1) :
    ProbabilityTheory.HasAsymptoticDensity B 1 := by
  have hAc : ProbabilityTheory.HasAsymptoticDensity Aᶜ 0 := by
    have h := hA.compl; rwa [sub_self] at h
  have hBc := hasAsymptoticDensity_zero_of_subset (Set.compl_subset_compl.mpr hAB) hAc
  have hc := hBc.compl; rwa [compl_compl, sub_zero] at hc

private lemma hasAsymptoticDensity_union_zero {E₁ E₂ : Set ℕ}
    (h₁ : ProbabilityTheory.HasAsymptoticDensity E₁ 0)
    (h₂ : ProbabilityTheory.HasAsymptoticDensity E₂ 0) :
    ProbabilityTheory.HasAsymptoticDensity (E₁ ∪ E₂) 0 := by
  have h₂' := hasAsymptoticDensity_zero_of_subset (E := E₂ \ E₁) Set.sdiff_subset h₂
  have hu := h₁.union_disjoint disjoint_sdiff_self_right h₂'
  rwa [Set.union_sdiff_self, add_zero] at hu

private lemma hasAsymptoticDensity_mod_mem {N : ℕ} (hN : 1 ≤ N) {R : Finset ℕ}
    (hR : R ⊆ Finset.range N) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | n % N ∈ R} ((R.card : ℝ) / (N : ℝ)) := by
  have hset : {n : ℕ | n % N ∈ R} = ⋃ r ∈ R, {n : ℕ | n % N = r % N} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun hn ↦ ⟨n % N, hn, (Nat.mod_eq_of_lt (mem_range.mp (hR hn))).symm⟩, ?_⟩
    rintro ⟨r, hr, hmod⟩
    rwa [hmod, Nat.mod_eq_of_lt (mem_range.mp (hR hr))]
  have hdisj : (R : Set ℕ).PairwiseDisjoint (fun r ↦ {n : ℕ | n % N = r % N}) := by
    intro r₁ hr₁ r₂ hr₂ hne
    refine Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne ?_
    have h₁ : r₁ % N = r₁ := Nat.mod_eq_of_lt (mem_range.mp (hR hr₁))
    have h₂ : r₂ % N = r₂ := Nat.mod_eq_of_lt (mem_range.mp (hR hr₂))
    exact h₁.symm.trans (hn₁.symm.trans (hn₂.trans h₂))
  have hbi := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint R hdisj
    (d := fun _ ↦ 1 / (N : ℝ)) (fun r _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod (by omega) r)
  rw [hset]
  simpa [div_eq_mul_inv] using hbi

private def avoidExactResidues (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ p ∈ S, p ^ 2)).filter (fun r ↦ ∀ p ∈ S, ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r))

private lemma card_filter_prime_sq_avoid {p : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter (fun r ↦ ¬ (p ∣ r ∧ ¬ p ^ 2 ∣ r))).card =
      p ^ 2 - (p - 1) := by
  have hbad : (Finset.range (p ^ 2)).filter (fun r ↦ p ∣ r ∧ ¬ p ^ 2 ∣ r) =
      (Finset.Ico 1 p).image (p * ·) := by
    ext r; simp only [mem_filter, mem_range, mem_image, mem_Ico]
    refine ⟨fun ⟨hr, ⟨k, hk⟩, hnsq⟩ ↦ ?_, ?_⟩
    · subst hk
      have hk0 : k ≠ 0 := fun h0 ↦ hnsq (by simp [h0])
      have hkp : k < p := by nlinarith [hp.pos]
      exact ⟨k, ⟨by omega, hkp⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkp⟩, rfl⟩
      refine ⟨by nlinarith [hp.pos], dvd_mul_right p k, fun hsq ↦ ?_⟩
      have hdv : p ∣ k := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [sq] using hsq)
      exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
  have hcard_bad : ((Finset.range (p ^ 2)).filter (fun r ↦ p ∣ r ∧ ¬ p ^ 2 ∣ r)).card = p - 1 := by
    rw [hbad, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), Nat.card_Ico]
  have htot := Finset.card_filter_add_card_filter_not
    (s := Finset.range (p ^ 2)) (fun r ↦ p ∣ r ∧ ¬ p ^ 2 ∣ r)
  rw [hcard_bad, card_range] at htot
  omega

private lemma card_avoidExactResidues {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (avoidExactResidues S).card = ∏ p ∈ S, (p ^ 2 - (p - 1)) := by
  induction S using Finset.cons_induction with
  | empty => simp [avoidExactResidues]
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (mem_cons_of_mem hp)
    let Q := q ^ 2
    let M := ∏ p ∈ T, p ^ 2
    let Fq := (Finset.range Q).filter (fun r ↦ ¬ (q ∣ r ∧ ¬ q ^ 2 ∣ r))
    have hQ_pos : 0 < Q := pow_pos hq.pos 2
    have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (hT p hp).pos 2
    have hcop : Q.Coprime M := Nat.Coprime.prod_right fun p hp ↦
      ((Nat.coprime_primes hq (hT p hp)).mpr fun heq ↦ hqT (heq ▸ hp)).pow 2 2
    have hbij : (avoidExactResidues (cons q T hqT)).card = (Fq ×ˢ avoidExactResidues T).card := by
      refine Finset.card_bij (fun r _ ↦ (r % Q, r % M)) ?_ ?_ ?_
      · intro r hr
        simp only [avoidExactResidues, prod_cons, mem_filter, mem_range, forall_mem_cons] at hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hQ_pos), ?_⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hM_pos), fun p hp ↦ ?_⟩⟩
        · rw [Nat.dvd_mod_iff (dvd_pow_self q (by decide)), Nat.dvd_mod_iff dvd_rfl]
          exact hr.2.1
        · have hpM2 : p ^ 2 ∣ M := dvd_prod_of_mem (fun x ↦ x ^ 2) hp
          have hpM1 : p ∣ M := (dvd_pow_self p (by decide)).trans hpM2
          rw [Nat.dvd_mod_iff hpM1, Nat.dvd_mod_iff hpM2]
          exact hr.2.2 p hp
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Prod.mk.injEq] at heq
        have hm : r₁ ≡ r₂ [MOD Q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
        rw [avoidExactResidues, prod_cons, mem_filter, mem_range] at hr₁ hr₂
        have hlt₁ : r₁ < Q * M := hr₁.1
        have hlt₂ : r₂ < Q * M := hr₂.1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
      · rintro ⟨a, b⟩ hab
        rcases mem_product.mp hab with ⟨ha, hb⟩
        have ha_lt : a < Q := mem_range.mp (mem_filter.mp ha).1
        have hb_lt : b < M := mem_range.mp (mem_filter.mp hb).1
        let cr := Nat.chineseRemainder hcop a b
        have hcr_lt : cr.val < Q * M :=
          Nat.chineseRemainder_lt_mul hcop a b hQ_pos.ne' hM_pos.ne'
        have hmodQ : cr.val % Q = a := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt ha_lt] using cr.property.1
        have hmodM : cr.val % M = b := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hb_lt] using cr.property.2
        refine ⟨cr.val, ?_, Prod.ext hmodQ hmodM⟩
        simp only [avoidExactResidues, prod_cons, mem_filter, mem_range, forall_mem_cons]
        refine ⟨hcr_lt, ?_, fun p hp ↦ ?_⟩
        · have hqa := (mem_filter.mp ha).2
          rwa [← hmodQ, Nat.dvd_mod_iff (dvd_pow_self q (by decide)),
            Nat.dvd_mod_iff dvd_rfl] at hqa
        · have hpb := (mem_filter.mp hb).2 p hp
          have hpM2 : p ^ 2 ∣ M := dvd_prod_of_mem (fun x ↦ x ^ 2) hp
          have hpM1 : p ∣ M := (dvd_pow_self p (by decide)).trans hpM2
          rwa [← hmodM, Nat.dvd_mod_iff hpM1, Nat.dvd_mod_iff hpM2] at hpb
    rw [hbij, card_product, card_filter_prime_sq_avoid hq, ih hT, prod_cons]

private lemma hasAsymptoticDensity_forall_not_dvd_not_sq_dvd {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)}
      (∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) := by
  let N := ∏ p ∈ S, p ^ 2
  have hN : 1 ≤ N := Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos 2
  have hset : {n : ℕ | ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)} =
      {n : ℕ | n % N ∈ avoidExactResidues S} := by
    ext n; simp only [Set.mem_ofPred_eq, avoidExactResidues, mem_filter, mem_range]
    rw [and_iff_right (Nat.mod_lt n hN)]
    refine forall₂_congr fun p hp ↦ ?_
    have hpN2 : p ^ 2 ∣ N := dvd_prod_of_mem (fun x ↦ x ^ 2) hp
    have hpN1 : p ∣ N := (dvd_pow_self p (by decide)).trans hpN2
    rw [Nat.dvd_mod_iff hpN1, Nat.dvd_mod_iff hpN2]
  have hsub : avoidExactResidues S ⊆ Finset.range N := filter_subset _ _
  have hdens := hasAsymptoticDensity_mod_mem hN hsub
  have hd_eq : ((avoidExactResidues S).card : ℝ) / (N : ℝ) =
      ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
    rw [card_avoidExactResidues hS]
    push_cast [N]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hp ↦ ?_
    have hp_pr := hS p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    have hp_le : p - 1 ≤ p ^ 2 := (Nat.sub_le p 1).trans (Nat.le_self_pow (by decide) p)
    rw [Nat.cast_sub hp_le, Nat.cast_pow, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
    field_simp [hp0]
  rwa [← hset, hd_eq] at hdens

private lemma exists_finset_primes_mod_neg_one_sum_inv_ge {M : ℕ} (hM : 1 ≤ M) (K : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ℤ) ≡ -1 [ZMOD (M : ℤ)]) ∧
      K ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
  obtain ⟨C, hC, hSW⟩ := Nat.exists_abs_sum_inv_primesMod_gt_sub_le 1 zero_lt_one
  have htp : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  let L : ℝ := max 1 ((M.totient : ℝ) * K + C * (1 + Real.log (M : ℝ)))
  let U : ℝ := max (Real.exp L) (M : ℝ)
  let x : ℝ := Real.exp U
  have hL1 : 1 ≤ L := le_max_left _ _
  have hU_ge_e : Real.exp 1 ≤ U := (Real.exp_le_exp.mpr hL1).trans (le_max_left _ _)
  have hx : Real.exp (Real.exp 1) ≤ x := Real.exp_le_exp.mpr hU_ge_e
  have hM_le : (M : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.log_exp U, Real.rpow_one]; exact le_max_right _ _
  have hllx : L ≤ Real.log (Real.log x) := by
    rw [Real.log_exp U]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos L) (le_max_left _ _)
  have hbd := hSW M hM (-1) isCoprime_one_left.neg_left x hx hM_le
  let S := (Nat.primesMod M (-1) x).filter (fun p ↦ M < p)
  refine ⟨S, fun p hp ↦ ?_, ?_⟩
  · rcases Nat.mem_primesMod_iff.mp (mem_filter.mp hp).1 with ⟨hp1, _, hp3⟩
    exact ⟨hp1, hp3⟩
  · have hlo : Real.log (Real.log x) / (M.totient : ℝ) -
        C * (1 + Real.log (M : ℝ)) / (M.totient : ℝ) ≤ ∑ p ∈ S, (1 / (p : ℝ)) := by
      linarith [(abs_le.mp hbd).1]
    have hKL : (M.totient : ℝ) * K + C * (1 + Real.log (M : ℝ)) ≤ Real.log (Real.log x) :=
      (le_max_right _ _).trans hllx
    have hK_le : K ≤ (Real.log (Real.log x) - C * (1 + Real.log (M : ℝ))) / (M.totient : ℝ) := by
      rw [le_div_iff₀ htp]; linarith
    exact hK_le.trans (by rwa [← sub_div] at hlo)

/-- For every positive modulus `M ≥ 1`, the set of natural numbers `n` admitting a prime exact
divisor `p ∥ n` with `p ≡ -1 (mod M)` has asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_exists_prime_isExactDivisor_mod_neg_one {M : ℕ} (hM : 1 ≤ M) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | ∃ p : ℕ, p.Prime ∧ TauCeti.Nat.IsExactDivisor p n ∧ (p : ℤ) ≡ -1 [ZMOD (M : ℤ)]}
      1 := by
  let A : Set ℕ :=
    {n : ℕ | ∃ p : ℕ, p.Prime ∧ TauCeti.Nat.IsExactDivisor p n ∧ (p : ℤ) ≡ -1 [ZMOD (M : ℤ)]}
  suffices hAc : ProbabilityTheory.HasAsymptoticDensity Aᶜ 0 by
    have hc := hAc.compl; rwa [compl_compl, sub_zero] at hc
  refine hasAsymptoticDensity_zero_of_forall_subset fun ε hε ↦ ?_
  obtain ⟨S, hS_pr, hS_sum⟩ := exists_finset_primes_mod_neg_one_sum_inv_ge hM (2 / ε)
  refine ⟨{n : ℕ | ∀ p ∈ S, ¬ (p ∣ n ∧ ¬ p ^ 2 ∣ n)},
    ∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2), fun n hn p hp ⟨hdvd, hnsq⟩ ↦ ?_, ?_,
    hasAsymptoticDensity_forall_not_dvd_not_sq_dvd fun p hp ↦ (hS_pr p hp).1⟩
  · exact hn ⟨p, (hS_pr p hp).1, TauCeti.Nat.IsExactDivisor.of_not_sq_dvd (hS_pr p hp).1 hdvd hnsq,
      (hS_pr p hp).2⟩
  · have hprod_le : (∏ p ∈ S, (1 - ((p : ℝ) - 1) / (p : ℝ) ^ 2)) ≤
        ∏ p ∈ S, Real.exp (-(1 / (2 * (p : ℝ)))) := by
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).1.two_le
        have hle : (p : ℝ) - 1 ≤ (p : ℝ) ^ 2 := by nlinarith
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hle)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_pr p hp).1.two_le
        have hfrac : 1 / (2 * (p : ℝ)) ≤ ((p : ℝ) - 1) / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith [Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))]
    rw [← Real.exp_sum] at hprod_le
    have hsum_neg : (∑ p ∈ S, -(1 / (2 * (p : ℝ)))) ≤ -(1 / ε) := by
      have heq : (∑ p ∈ S, -(1 / (2 * (p : ℝ)))) = -(1 / 2) * ∑ p ∈ S, (1 / (p : ℝ)) := by
        rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring
      rw [heq]
      have := mul_le_mul_of_nonpos_left hS_sum (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      exact this.trans_eq (by field_simp [hε.ne'])
    have hexp_lt : Real.exp (-(1 / ε)) < ε := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hε]
      linarith [Real.add_one_le_exp (1 / ε), one_div ε]
    exact hprod_le.trans_lt ((Real.exp_le_exp.mpr hsum_neg).trans_lt hexp_lt)

/-- For every natural number `m`, the set of natural numbers `n` satisfying `m! ∣ σ 1 n` has
asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_factorial_dvd_sigma (m : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | m.factorial ∣ σ 1 n} 1 := by
  refine hasAsymptoticDensity_one_of_subset ?_
    (hasAsymptoticDensity_exists_prime_isExactDivisor_mod_neg_one (Nat.factorial_pos m))
  rintro n ⟨p, hp, hex, hmod⟩
  rcases TauCeti.Nat.isExactDivisor_iff.mp hex with ⟨hdvd, hcop⟩
  have hσp : σ 1 p = p + 1 := by
    simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0
  have hσn : σ 1 n = (p + 1) * σ 1 (n / p) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    rw [hcop.sigma_one_mul, hσp]
  have hdvdZ : (m.factorial : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := by
    simpa [sub_neg_eq_add] using hmod.symm.dvd
  rw [Set.mem_ofPred_eq, hσn]
  exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mp hdvdZ) _

private lemma log_succ_le_sum_Icc_inv {m : ℕ} (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton, Nat.cast_one, div_one]
    have h2 := Real.log_le_sub_one_of_pos zero_lt_two
    norm_num at h2 ⊢; exact h2
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos hm2 hm1)
    rw [Real.log_div hm2.ne' hm1.ne'] at hlog
    have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm1.ne']; ring
    linarith

/-- For every positive constant `C > 0`, the set of natural numbers `n` satisfying
`C * σ 1 n < σ 1 (σ 1 n)` has asymptotic natural density `1`. -/
theorem hasAsymptoticDensity_sigma_sigma_gt_mul_sigma {C : ℝ} (hC : 0 < C) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | C * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)} 1 := by
  let m : ℕ := ⌊Real.exp C⌋₊
  have hm1 : 1 ≤ m := Nat.floor_pos.mpr (Real.one_le_exp hC.le)
  have hC_lt : C < ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) := by
    have hexp_lt : Real.exp C < ((m + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (Real.exp C)
    have hlog_lt : C < Real.log ((m + 1 : ℕ) : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos C) hexp_lt
    exact hlog_lt.trans_le (log_succ_le_sum_Icc_inv hm1)
  have hpos_dens : ProbabilityTheory.HasAsymptoticDensity
      ({n : ℕ | m.factorial ∣ σ 1 n} \ {0}) 1 := by
    have hfac_c : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | m.factorial ∣ σ 1 n}ᶜ 0 := by
      have h := (hasAsymptoticDensity_factorial_dvd_sigma m).compl; rwa [sub_self] at h
    have hc := hasAsymptoticDensity_union_zero hfac_c
      (ProbabilityTheory.hasAsymptoticDensity_singleton 0)
    have heq : ({n : ℕ | m.factorial ∣ σ 1 n} \ {0}) = ({n : ℕ | m.factorial ∣ σ 1 n}ᶜ ∪ {0})ᶜ := by
      ext; simp [and_comm]
    have hcc := hc.compl; rwa [← heq, sub_zero] at hcc
  refine hasAsymptoticDensity_one_of_subset ?_ hpos_dens
  rintro n ⟨hdvd_fac, hn0⟩
  simp only [Set.mem_singleton_iff] at hn0
  let N := σ 1 n
  have hN_pos : 0 < N := ArithmeticFunction.sigma_pos 1 n hn0
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_dvd : ∀ k ∈ Finset.Icc 1 m, k ∣ N := fun k hk ↦
    (Nat.dvd_factorial (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).trans hdvd_fac
  have hinj : Set.InjOn (fun k ↦ N / k) (Finset.Icc 1 m) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hq_pos : 0 < N / k₁ := Nat.div_pos (Nat.le_of_dvd hN_pos (hk_dvd k₁ hk₁))
      (mem_Icc.mp hk₁).1
    have hmul : k₁ * (N / k₁) = k₂ * (N / k₁) := by
      rw [Nat.mul_div_cancel' (hk_dvd k₁ hk₁), heq, Nat.mul_div_cancel' (hk_dvd k₂ hk₂)]
    exact Nat.mul_right_cancel hq_pos hmul
  have hsub : (Finset.Icc 1 m).image (fun k ↦ N / k) ⊆ N.divisors := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hd
    exact mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hk_dvd k hk), hN_pos.ne'⟩
  have hsum_nat : (∑ k ∈ Finset.Icc 1 m, N / k) ≤ σ 1 N := by
    have himg : ∑ d ∈ (Finset.Icc 1 m).image (fun k ↦ N / k), d = ∑ k ∈ Finset.Icc 1 m, N / k :=
      Finset.sum_image (f := id) hinj
    rw [ArithmeticFunction.sigma_one_apply, ← himg]
    exact sum_le_sum_of_subset hsub
  have hsum_real : (N : ℝ) * (∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ))) ≤ (σ 1 N : ℝ) := by
    have hcast : (∑ k ∈ Finset.Icc 1 m, ((N / k : ℕ) : ℝ)) ≤ (σ 1 N : ℝ) := by
      exact_mod_cast hsum_nat
    refine le_trans ?_ hcast
    rw [mul_sum]
    refine le_of_eq (sum_congr rfl fun k hk ↦ ?_)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hk).1; omega)
    rw [Nat.cast_div (hk_dvd k hk) hk0]; ring
  calc C * (N : ℝ) = (N : ℝ) * C := mul_comm _ _
    _ < (N : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) :=
        mul_lt_mul_of_pos_left hC_lt hNR_pos
    _ ≤ (σ 1 N : ℝ) := hsum_real

private lemma le_sigma_one_of_pos {n : ℕ} (hn : 0 < n) : n ≤ σ 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) (mem_divisors_self n hn.ne')

/-- The combined set of near superperfect and deficient superperfect numbers has asymptotic natural
density `0`. -/
theorem hasAsymptoticDensity_isNearOrDeficientSuperperfect_zero :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsNearOrDeficientSuperperfect n} 0 := by
  have hc : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 3 * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)}ᶜ 0 := by
    have h := (hasAsymptoticDensity_sigma_sigma_gt_mul_sigma (by norm_num : (0 : ℝ) < 3)).compl
    rwa [sub_self] at h
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_) hc
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have h1 := hn.sigma_sigma_le_three_mul
  have h2 := le_sigma_one_of_pos hn.pos
  exact_mod_cast h1.trans (Nat.mul_le_mul_left 3 h2)

/-- Near superperfect numbers have asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_isNearSuperperfect_zero :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsNearSuperperfect n} 0 :=
  hasAsymptoticDensity_zero_of_subset
    (fun _ h ↦ isNearOrDeficientSuperperfect_iff.mpr (Or.inl h))
    hasAsymptoticDensity_isNearOrDeficientSuperperfect_zero

/-- Deficient superperfect numbers have asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_isDeficientSuperperfect_zero :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsDeficientSuperperfect n} 0 :=
  hasAsymptoticDensity_zero_of_subset
    (fun _ h ↦ isNearOrDeficientSuperperfect_iff.mpr (Or.inr h))
    hasAsymptoticDensity_isNearOrDeficientSuperperfect_zero

end DensityLemmas

/-! ### 2. Type II Near and Deficient Superperfect Properties and Concrete Benchmarks -/

section TypeIIPropertiesAndWitnesses

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

private lemma isTypeIINearSuperperfect_of_eq {n d s₁ s₂ : ℕ} (hn : 0 < n)
    (hs₁ : σ 1 n = s₁) (hs₂ : σ 1 s₁ = s₂) (hs₁0 : s₁ ≠ 0) (hd : d ∣ s₁)
    (heq : 2 * n + d = s₂) : IsTypeIINearSuperperfect n :=
  isTypeIINearSuperperfect_iff_mem_divisors.mpr
    ⟨hn, d, mem_divisors.mpr ⟨hs₁ ▸ hd, hs₁ ▸ hs₁0⟩, by rw [hs₁, hs₂]; exact heq⟩

private lemma isTypeIIDeficientSuperperfect_of_eq {n d s₁ s₂ : ℕ} (hn : 0 < n)
    (hs₁ : σ 1 n = s₁) (hs₂ : σ 1 s₁ = s₂) (hs₁0 : s₁ ≠ 0) (hd : d ∣ s₁)
    (heq : s₂ + d = 2 * n) : IsTypeIIDeficientSuperperfect n :=
  isTypeIIDeficientSuperperfect_iff_mem_divisors.mpr
    ⟨hn, d, mem_divisors.mpr ⟨hs₁ ▸ hd, hs₁ ▸ hs₁0⟩, by rw [hs₁, hs₂]; exact heq⟩

/-- Every Mersenne prime `2 ^ q - 1` is a Type II near superperfect number (with divisor `d = 1` of
`σ 1 (2 ^ q - 1) = 2 ^ q`). -/
theorem isTypeIINearSuperperfect_of_prime_two_pow_sub_one {q : ℕ} (hq : (2 ^ q - 1).Prime) :
    IsTypeIINearSuperperfect (2 ^ q - 1) := by
  have hpow2 : 2 ≤ 2 ^ q := by have := hq.two_le; omega
  have hσ1 : σ 1 (2 ^ q - 1) = 2 ^ q := by rw [sigma_one_prime_eq hq]; omega
  refine isTypeIINearSuperperfect_of_eq hq.pos hσ1 (sigma_one_two_pow_eq q) (by positivity)
    (one_dvd _) ?_
  rw [pow_succ']; omega

/-- For every Mersenne prime exponent `p`, the Mersenne prime `mersenne p = 2 ^ p - 1` is Type II
near superperfect. -/
theorem isTypeIINearSuperperfect_mersenne {p : ℕ}
    (hp : PaperLib.Nat.IsMersennePrimeExponent p) : IsTypeIINearSuperperfect (mersenne p) := by
  have hpr : (2 ^ p - 1).Prime := PaperLib.Nat.isMersennePrimeExponent_iff_pow_sub_one_prime.mp hp
  simpa only [mersenne] using isTypeIINearSuperperfect_of_prime_two_pow_sub_one hpr

/-- The composite odd integer `45 = 3 ^ 2 * 5` is Type II near superperfect (`σ 1 45 = 78`,
`σ 1 78 = 168 = 2 * 45 + 78`). -/
theorem isTypeIINearSuperperfect_forty_five : IsTypeIINearSuperperfect 45 := by
  have h9 : σ 1 (3 ^ 2) = 13 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ prime_three 1,
      pow_one, sigma_one_prime_eq prime_three]
  have h45 : σ 1 45 = 78 := by
    have hcop : (3 ^ 2 : ℕ).Coprime 5 := by norm_num
    rw [show (45 : ℕ) = 3 ^ 2 * 5 by norm_num, hcop.sigma_one_mul, h9,
      sigma_one_prime_eq prime_five]
  have h78 : σ 1 78 = 168 := by
    have hc1 : (2 : ℕ).Coprime (3 * 13) := by norm_num
    have hc2 : (3 : ℕ).Coprime 13 := by norm_num
    rw [show (78 : ℕ) = 2 * (3 * 13) by norm_num, hc1.sigma_one_mul, hc2.sigma_one_mul,
      sigma_one_prime_eq prime_two, sigma_one_prime_eq prime_three,
      sigma_one_prime_eq (by norm_num : (13 : ℕ).Prime)]
  exact isTypeIINearSuperperfect_of_eq (by norm_num) h45 h78 (by norm_num) dvd_rfl (by norm_num)

/-- The initial ten Type II near superperfect numbers `3, 5, 7, 11, 19, 31, 41, 45, 103, 127` all
satisfy `IsTypeIINearSuperperfect`. -/
theorem isTypeIINearSuperperfect_of_mem_initial_finset :
    ∀ n ∈ ({3, 5, 7, 11, 19, 31, 41, 45, 103, 127} : Finset ℕ), IsTypeIINearSuperperfect n := by
  have h3 := isTypeIINearSuperperfect_of_prime_two_pow_sub_one (q := 2) (by norm_num)
  have h7 := isTypeIINearSuperperfect_of_prime_two_pow_sub_one (q := 3) (by norm_num)
  have h31 := isTypeIINearSuperperfect_of_prime_two_pow_sub_one (q := 5) (by norm_num)
  have h127 := isTypeIINearSuperperfect_of_prime_two_pow_sub_one (q := 7) (by norm_num)
  have h5 : IsTypeIINearSuperperfect 5 := isTypeIINearSuperperfect_of_eq (d := 2) (by norm_num)
    (sigma_one_prime_eq prime_five) (by
      rw [show (5 + 1 : ℕ) = 2 * 3 from rfl, (by norm_num : (2 : ℕ).Coprime 3).sigma_one_mul,
        sigma_one_prime_eq prime_two, sigma_one_prime_eq prime_three])
    (by norm_num) (by norm_num) (by norm_num)
  have h11 : IsTypeIINearSuperperfect 11 := isTypeIINearSuperperfect_of_eq (d := 6) (by norm_num)
    (sigma_one_prime_eq (by norm_num : (11 : ℕ).Prime)) (by
      rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 from rfl,
        (by norm_num : (2 ^ 2 : ℕ).Coprime 3).sigma_one_mul, sigma_one_two_pow_eq 2,
        sigma_one_prime_eq prime_three])
    (by norm_num) (by norm_num) (by norm_num)
  have h19 : IsTypeIINearSuperperfect 19 := isTypeIINearSuperperfect_of_eq (d := 4) (by norm_num)
    (sigma_one_prime_eq (by norm_num : (19 : ℕ).Prime)) (by
      rw [show (19 + 1 : ℕ) = 2 ^ 2 * 5 from rfl,
        (by norm_num : (2 ^ 2 : ℕ).Coprime 5).sigma_one_mul, sigma_one_two_pow_eq 2,
        sigma_one_prime_eq prime_five])
    (by norm_num) (by norm_num) (by norm_num)
  have h41 : IsTypeIINearSuperperfect 41 := isTypeIINearSuperperfect_of_eq (d := 14) (by norm_num)
    (sigma_one_prime_eq (by norm_num : (41 : ℕ).Prime)) (by
      rw [show (41 + 1 : ℕ) = 2 * (3 * 7) from rfl,
        (by norm_num : (2 : ℕ).Coprime (3 * 7)).sigma_one_mul,
        (by norm_num : (3 : ℕ).Coprime 7).sigma_one_mul, sigma_one_prime_eq prime_two,
        sigma_one_prime_eq prime_three, sigma_one_prime_eq prime_seven])
    (by norm_num) (by norm_num) (by norm_num)
  have h103 : IsTypeIINearSuperperfect 103 := isTypeIINearSuperperfect_of_eq (d := 4) (by norm_num)
    (sigma_one_prime_eq (by norm_num : (103 : ℕ).Prime)) (by
      rw [show (103 + 1 : ℕ) = 2 ^ 3 * 13 from rfl,
        (by norm_num : (2 ^ 3 : ℕ).Coprime 13).sigma_one_mul, sigma_one_two_pow_eq 3,
        sigma_one_prime_eq (by norm_num : (13 : ℕ).Prime)])
    (by norm_num) (by norm_num) (by norm_num)
  intro n hn; simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h3, h5, h7, h11, h19, h31, h41, isTypeIINearSuperperfect_forty_five, h103, h127]

/-- `1` is Type II deficient superperfect with divisor `d = 1` of `σ 1 1 = 1`. -/
theorem isTypeIIDeficientSuperperfect_one : IsTypeIIDeficientSuperperfect 1 :=
  isTypeIIDeficientSuperperfect_of_eq (s₁ := 1) (s₂ := 1) (d := 1) Nat.one_pos (by simp) (by simp)
    one_ne_zero (one_dvd 1) (by norm_num)

/-- The initial six Type II deficient superperfect numbers `1, 13, 43, 109, 151, 181` all satisfy
`IsTypeIIDeficientSuperperfect`. -/
theorem isTypeIIDeficientSuperperfect_of_mem_initial_finset :
    ∀ n ∈ ({1, 13, 43, 109, 151, 181} : Finset ℕ), IsTypeIIDeficientSuperperfect n := by
  have h13 : IsTypeIIDeficientSuperperfect 13 :=
    isTypeIIDeficientSuperperfect_of_eq (d := 2) (by norm_num)
      (sigma_one_prime_eq (by norm_num : (13 : ℕ).Prime)) (by
        rw [show (13 + 1 : ℕ) = 2 * 7 from rfl, (by norm_num : (2 : ℕ).Coprime 7).sigma_one_mul,
          sigma_one_prime_eq prime_two, sigma_one_prime_eq prime_seven])
      (by norm_num) (by norm_num) (by norm_num)
  have h43 : IsTypeIIDeficientSuperperfect 43 :=
    isTypeIIDeficientSuperperfect_of_eq (d := 2) (by norm_num)
      (sigma_one_prime_eq (by norm_num : (43 : ℕ).Prime)) (by
        rw [show (43 + 1 : ℕ) = 2 ^ 2 * 11 from rfl,
          (by norm_num : (2 ^ 2 : ℕ).Coprime 11).sigma_one_mul, sigma_one_two_pow_eq 2,
          sigma_one_prime_eq (by norm_num : (11 : ℕ).Prime)])
      (by norm_num) (by norm_num) (by norm_num)
  have h109 : IsTypeIIDeficientSuperperfect 109 :=
    isTypeIIDeficientSuperperfect_of_eq (d := 2) (by norm_num)
      (sigma_one_prime_eq (by norm_num : (109 : ℕ).Prime)) (by
        rw [show (109 + 1 : ℕ) = 2 * (5 * 11) from rfl,
          (by norm_num : (2 : ℕ).Coprime (5 * 11)).sigma_one_mul,
          (by norm_num : (5 : ℕ).Coprime 11).sigma_one_mul, sigma_one_prime_eq prime_two,
          sigma_one_prime_eq prime_five, sigma_one_prime_eq (by norm_num : (11 : ℕ).Prime)])
      (by norm_num) (by norm_num) (by norm_num)
  have h151 : IsTypeIIDeficientSuperperfect 151 :=
    isTypeIIDeficientSuperperfect_of_eq (d := 2) (by norm_num)
      (sigma_one_prime_eq (by norm_num : (151 : ℕ).Prime)) (by
        rw [show (151 + 1 : ℕ) = 2 ^ 3 * 19 from rfl,
          (by norm_num : (2 ^ 3 : ℕ).Coprime 19).sigma_one_mul, sigma_one_two_pow_eq 3,
          sigma_one_prime_eq (by norm_num : (19 : ℕ).Prime)])
      (by norm_num) (by norm_num) (by norm_num)
  have h181 : IsTypeIIDeficientSuperperfect 181 :=
    isTypeIIDeficientSuperperfect_of_eq (d := 26) (by norm_num)
      (sigma_one_prime_eq (by norm_num : (181 : ℕ).Prime)) (by
        rw [show (181 + 1 : ℕ) = 2 * (7 * 13) from rfl,
          (by norm_num : (2 : ℕ).Coprime (7 * 13)).sigma_one_mul,
          (by norm_num : (7 : ℕ).Coprime 13).sigma_one_mul, sigma_one_prime_eq prime_two,
          sigma_one_prime_eq prime_seven, sigma_one_prime_eq (by norm_num : (13 : ℕ).Prime)])
      (by norm_num) (by norm_num) (by norm_num)
  intro n hn; simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isTypeIIDeficientSuperperfect_one, h13, h43, h109, h151, h181]

end TypeIIPropertiesAndWitnesses

/-! ### 3. Density Zero for Type II, `k`-Near Superperfect, and `a`-`b` Hybrid Sets `S_{a,b}` -/

section TypeIIAndHybridDensityZero

private lemma int_le_natCast_of_dvd {d : ℤ} {m : ℕ} (hm : 0 < m) (hd : d ∣ (m : ℤ)) :
    d ≤ (m : ℤ) := by
  have habs : d.natAbs ∣ m := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hle : d.natAbs ≤ m := Nat.le_of_dvd hm habs
  omega

/-- The set of natural numbers `n` satisfying `2 * n + d = σ 1 (σ 1 n)` for some (not necessarily
positive) integer divisor `d` of `σ 1 n` has asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_exists_int_dvd_sigma_zero :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | ∃ d : ℤ, d ∣ (σ 1 n : ℤ) ∧ 2 * (n : ℤ) + d = (σ 1 (σ 1 n) : ℤ)} 0 := by
  have hgt_c : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 3 * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)}ᶜ 0 := by
    have h := (hasAsymptoticDensity_sigma_sigma_gt_mul_sigma (by norm_num : (0 : ℝ) < 3)).compl
    rwa [sub_self] at h
  have hc := hasAsymptoticDensity_union_zero
    (ProbabilityTheory.hasAsymptoticDensity_singleton 0) hgt_c
  refine hasAsymptoticDensity_zero_of_subset ?_ hc
  rintro n ⟨d, hdvd, heq⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl rfl
  · refine Or.inr ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hσ_pos : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn0
    have hd_le : d ≤ (σ 1 n : ℤ) := int_le_natCast_of_dvd hσ_pos hdvd
    have hn_le : (n : ℤ) ≤ (σ 1 n : ℤ) := by exact_mod_cast le_sigma_one_of_pos hn_pos
    have hleZ : (σ 1 (σ 1 n) : ℤ) ≤ 3 * (σ 1 n : ℤ) := by omega
    have hleN : σ 1 (σ 1 n) ≤ 3 * σ 1 n := by exact_mod_cast hleZ
    exact_mod_cast hleN

/-- Type II near superperfect numbers have asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_isTypeIINearSuperperfect_zero :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsTypeIINearSuperperfect n} 0 := by
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_)
    hasAsymptoticDensity_exists_int_dvd_sigma_zero
  rcases isTypeIINearSuperperfect_iff_mem_divisors.mp hn with ⟨_, d, hd, heq⟩
  exact ⟨(d : ℤ), Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd), by exact_mod_cast heq⟩

/-- Type II deficient superperfect numbers have asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_isTypeIIDeficientSuperperfect_zero :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsTypeIIDeficientSuperperfect n} 0 := by
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_)
    hasAsymptoticDensity_exists_int_dvd_sigma_zero
  rcases isTypeIIDeficientSuperperfect_iff_mem_divisors.mp hn with ⟨_, d, hd, heq⟩
  exact ⟨-(d : ℤ), neg_dvd.mpr (Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd)), by omega⟩

/-- The union of Type II near superperfect numbers and Type II deficient superperfect numbers has
asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_typeII_union_zero :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | IsTypeIINearSuperperfect n ∨ IsTypeIIDeficientSuperperfect n} 0 := by
  rw [Set.ofPred_or]
  exact hasAsymptoticDensity_union_zero hasAsymptoticDensity_isTypeIINearSuperperfect_zero
    hasAsymptoticDensity_isTypeIIDeficientSuperperfect_zero

/-- Every near superperfect number belongs to the `1`-`0` hybrid superperfect set `S_{1, 0}`. -/
theorem IsNearSuperperfect.mem_hybridSuperperfectSet_one_zero {n : ℕ} (h : IsNearSuperperfect n) :
    n ∈ hybridSuperperfectSet 1 0 := by
  rcases isNearSuperperfect_iff_mem_divisors.mp h with ⟨hn, d, hd, heq⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  refine ⟨hn, fun _ ↦ (d : ℤ), Fin.elim0, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun _ ↦ Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd),
    fun j ↦ j.elim0, ?_⟩
  simp; omega

/-- Every deficient superperfect number belongs to the `1`-`0` hybrid superperfect set
`S_{1, 0}`. -/
theorem IsDeficientSuperperfect.mem_hybridSuperperfectSet_one_zero {n : ℕ}
    (h : IsDeficientSuperperfect n) : n ∈ hybridSuperperfectSet 1 0 := by
  rcases isDeficientSuperperfect_iff_mem_divisors.mp h with ⟨hn, d, hd, heq⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  refine ⟨hn, fun _ ↦ -(d : ℤ), Fin.elim0, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _,
    fun _ ↦ neg_dvd.mpr (Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd)), fun j ↦ j.elim0, ?_⟩
  simp; omega

/-- Every Type II near superperfect number belongs to the `0`-`1` hybrid superperfect set
`S_{0, 1}`. -/
theorem IsTypeIINearSuperperfect.mem_hybridSuperperfectSet_zero_one {n : ℕ}
    (h : IsTypeIINearSuperperfect n) : n ∈ hybridSuperperfectSet 0 1 := by
  rcases isTypeIINearSuperperfect_iff_mem_divisors.mp h with ⟨hn, d, hd, heq⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  refine ⟨hn, Fin.elim0, fun _ ↦ (d : ℤ), Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i ↦ i.elim0,
    fun _ ↦ Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd), ?_⟩
  simp; omega

/-- Every Type II deficient superperfect number belongs to the `0`-`1` hybrid superperfect set
`S_{0, 1}`. -/
theorem IsTypeIIDeficientSuperperfect.mem_hybridSuperperfectSet_zero_one {n : ℕ}
    (h : IsTypeIIDeficientSuperperfect n) : n ∈ hybridSuperperfectSet 0 1 := by
  rcases isTypeIIDeficientSuperperfect_iff_mem_divisors.mp h with ⟨hn, d, hd, heq⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  refine ⟨hn, Fin.elim0, fun _ ↦ -(d : ℤ), Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i ↦ i.elim0,
    fun _ ↦ neg_dvd.mpr (Int.ofNat_dvd.mpr (dvd_of_mem_divisors hd)), ?_⟩
  simp; omega

private lemma sigma_one_nine_and_thirteen : σ 1 9 = 13 ∧ σ 1 13 = 14 := by
  refine ⟨?_, sigma_one_prime_eq (by norm_num : (13 : ℕ).Prime)⟩
  rw [show (9 : ℕ) = 3 ^ (1 + 1) by norm_num, ArithmeticFunction.sigma_prime_pow_succ prime_three 1,
    pow_one, sigma_one_prime_eq prime_three]

/-- `9` belongs to the `1`-`1` hybrid superperfect set `S_{1, 1}`, witnessed by `x_1 = -3 ∣ 9` and
`y_1 = -1 ∣ 13 = σ 1 9` (`2 * 9 - 3 - 1 = 14 = σ 1 (σ 1 9)`). -/
theorem mem_hybridSuperperfectSet_one_one_nine : 9 ∈ hybridSuperperfectSet 1 1 := by
  rcases sigma_one_nine_and_thirteen with ⟨h9, h13⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  refine ⟨by norm_num, fun _ ↦ -3, fun _ ↦ -1, Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun _ ↦ by norm_num, fun _ ↦ by rw [h9]; norm_num, ?_⟩
  rw [h9, h13]; simp

/-- `9` does not belong to `S_{1, 0}` (`-4` does not divide `9`). -/
theorem not_mem_hybridSuperperfectSet_one_zero_nine : 9 ∉ hybridSuperperfectSet 1 0 := by
  rcases sigma_one_nine_and_thirteen with ⟨h9, h13⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  rintro ⟨_, x, _, _, _, hx, _, heq⟩
  rw [h9, h13] at heq; simp at heq
  have hx0 : x 0 = -4 := by omega
  have hdvd := hx 0; rw [hx0] at hdvd; norm_num at hdvd

/-- `9` does not belong to `S_{0, 1}` (`-4` does not divide `σ 1 9 = 13`). -/
theorem not_mem_hybridSuperperfectSet_zero_one_nine : 9 ∉ hybridSuperperfectSet 0 1 := by
  rcases sigma_one_nine_and_thirteen with ⟨h9, h13⟩
  rw [mem_hybridSuperperfectSet_iff, isHybridSuperperfect_iff]
  rintro ⟨_, _, y, _, _, _, hy, heq⟩
  rw [h9, h13] at heq; simp at heq
  have hy0 : y 0 = -4 := by omega
  have hdvd := hy 0; rw [hy0, h9] at hdvd; norm_num at hdvd

/-- For every pair of nonnegative integers `a` and `b`, the set `S_{a, b}` of `a`-`b` hybrid
superperfect numbers has asymptotic natural density `0`. -/
theorem hasAsymptoticDensity_hybridSuperperfectSet_zero (a b : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity (hybridSuperperfectSet a b) 0 := by
  let C : ℝ := ((a + b + 2 : ℕ) : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hc : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | C * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)}ᶜ 0 := by
    have h := (hasAsymptoticDensity_sigma_sigma_gt_mul_sigma hC_pos).compl
    rwa [sub_self] at h
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_) hc
  rcases isHybridSuperperfect_iff.mp (mem_hybridSuperperfectSet_iff.mp hn) with
    ⟨hn_pos, x, y, _, _, hx, hy, heq⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hσ_pos : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn_pos.ne'
  have hn_le : (n : ℤ) ≤ (σ 1 n : ℤ) := by exact_mod_cast le_sigma_one_of_pos hn_pos
  have hx_sum : (∑ i : Fin a, x i) ≤ (a : ℤ) * (σ 1 n : ℤ) :=
    (sum_le_sum fun i _ ↦ (int_le_natCast_of_dvd hn_pos (hx i)).trans hn_le).trans_eq (by simp)
  have hy_sum : (∑ j : Fin b, y j) ≤ (b : ℤ) * (σ 1 n : ℤ) :=
    (sum_le_sum fun j _ ↦ int_le_natCast_of_dvd hσ_pos (hy j)).trans_eq (by simp)
  have hleZ : (σ 1 (σ 1 n) : ℤ) ≤ ((a + b + 2 : ℕ) : ℤ) * (σ 1 n : ℤ) := by
    push_cast; linarith
  have hleN : σ 1 (σ 1 n) ≤ (a + b + 2) * σ 1 n := by exact_mod_cast hleZ
  dsimp [C]; exact_mod_cast hleN

/-- For every `k : ℕ`, the set of `k`-near superperfect numbers has asymptotic natural density
`0`. -/
theorem hasAsymptoticDensity_isKNearSuperperfect_zero (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsKNearSuperperfect k n} 0 := by
  let C : ℝ := ((k + 2 : ℕ) : ℝ)
  have hc : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | C * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)}ᶜ 0 := by
    have h := (hasAsymptoticDensity_sigma_sigma_gt_mul_sigma (by positivity : 0 < C)).compl
    rwa [sub_self] at h
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_) hc
  rcases isKNearSuperperfect_iff.mp hn with ⟨hn_pos, S, hsub, hcard, heq⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hS_le : (∑ d ∈ S, d) ≤ k * n :=
    (sum_le_sum fun d hd ↦ Nat.le_of_dvd hn_pos (dvd_of_mem_divisors (hsub hd))).trans_eq
      (by simp [hcard])
  have hle : σ 1 (σ 1 n) ≤ (k + 2) * σ 1 n := by
    have hn_le := le_sigma_one_of_pos hn_pos
    calc σ 1 (σ 1 n) = 2 * n + ∑ d ∈ S, d := heq.symm
      _ ≤ 2 * n + k * n := Nat.add_le_add_left hS_le _
      _ = (k + 2) * n := by ring
      _ ≤ (k + 2) * σ 1 n := Nat.mul_le_mul_left _ hn_le
  dsimp [C]; exact_mod_cast hle

/-- For every `k : ℕ`, the set of Type II `k`-near superperfect numbers has asymptotic natural
density `0`. -/
theorem hasAsymptoticDensity_isTypeIIKNearSuperperfect_zero (k : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | IsTypeIIKNearSuperperfect k n} 0 := by
  let C : ℝ := ((k + 2 : ℕ) : ℝ)
  have hc : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | C * (σ 1 n : ℝ) < (σ 1 (σ 1 n) : ℝ)}ᶜ 0 := by
    have h := (hasAsymptoticDensity_sigma_sigma_gt_mul_sigma (by positivity : 0 < C)).compl
    rwa [sub_self] at h
  refine hasAsymptoticDensity_zero_of_subset (fun n hn ↦ ?_) hc
  rcases isTypeIIKNearSuperperfect_iff.mp hn with ⟨hn_pos, S, hsub, hcard, heq⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hσ_pos : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn_pos.ne'
  have hS_le : (∑ d ∈ S, d) ≤ k * σ 1 n :=
    (sum_le_sum fun d hd ↦ Nat.le_of_dvd hσ_pos (dvd_of_mem_divisors (hsub hd))).trans_eq
      (by simp [hcard])
  have hle : σ 1 (σ 1 n) ≤ (k + 2) * σ 1 n := by
    have hn_le := le_sigma_one_of_pos hn_pos
    calc σ 1 (σ 1 n) = 2 * n + ∑ d ∈ S, d := heq.symm
      _ ≤ 2 * σ 1 n + k * σ 1 n := Nat.add_le_add (Nat.mul_le_mul_left 2 hn_le) hS_le
      _ = (k + 2) * σ 1 n := by ring
  dsimp [C]; exact_mod_cast hle

end TypeIIAndHybridDensityZero

end Papers.arxiv_2505_08160
