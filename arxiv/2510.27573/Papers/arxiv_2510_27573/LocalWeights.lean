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
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Factors, Prime-Product Weights, and Fourier Truncations in $\mathbf{F}_2[x]$

This module formalizes the local prime weights, Euler-product approximations, Fourier
coefficients $\alpha, \alpha'$, truncated weights $\Lambda_Q, H_Q$, and surrogate functions
$\Psi, \Psi'$ in Section 4 (`\label{main_section}`) of Aleksandra Kowalska, *"Sárközy's
theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`):

1. **Local factors and prime-product approximations**:
   - `lambdaPrimeMod` ($\Lambda_r(f)$) and `tauSqMod` ($\tau^2_r(f)$) with Fourier expansions
     `lambdaPrimeMod_eq_one_sub_sum` and `tauSqMod_eq_one_add_sum`;
   - `primesLt`, `prodPrimesLt` ($P_Q$), `lambdaTilde` ($\widetilde{\Lambda}_Q$), and
     `hTilde` ($\widetilde{H}_Q$).
2. **Fourier coefficients $\alpha, \alpha'$, divisor expansions, and truncations**:
   - `alphaCoeff` ($\alpha(s)$) and `alphaPrimeCoeff` ($\alpha'(s)$) with pointwise bounds
     `abs_alphaCoeff_le` and `abs_alphaPrimeCoeff_le`;
   - Divisor Fourier expansions `lambdaTilde_eq_sum_divisors` (`\label{lambda_tilde}`) and
     `hTilde_eq_sum_divisors` (`\label{h_tilde}`);
   - Fourier-truncated functions `lambdaTrunc` (`\label{lambda_def}`) and
     `hTrunc` (`\label{h_def}`).
3. **Majorant and surrogate functions $\Psi, \Psi'$**:
   - `psiFun` (`\label{psi_def}`) and `psiPrimeFun` (`\label{psi_prime_def}`).
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

/-! ### 1. Local factors $\Lambda_r, \tau^2_r$, prime products $P_Q$, and
$\widetilde{\Lambda}_Q, \widetilde{H}_Q$ -/

section LocalFactors

private theorem polyTotient_irreducible_real {r : (ZMod 2)[X]} (hr : Irreducible r) :
    (Polynomial.polyTotient r : ℝ) = (2 : ℝ) ^ r.natDegree - 1 := by
  have htot := Polynomial.polyTotient_irreducible hr
  have hnorm := Polynomial.polyNorm_of_ne_zero hr.ne_zero
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard] at hnorm
  rw [htot, hnorm, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
  push_cast; rfl

private theorem two_pow_natDegree_sub_one_ne_zero {r : (ZMod 2)[X]} (hr : Irreducible r) :
    (2 : ℝ) ^ r.natDegree - 1 ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r.natDegree := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ r.natDegree := pow_le_pow_right₀ (by norm_num) hr.natDegree_pos
  linarith

theorem isCoprime_of_irreducible_not_dvd {r f : (ZMod 2)[X]}
    (hr : Irreducible r) (hndvd : ¬ r ∣ f) : IsCoprime f r := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hdf hdr
  obtain ⟨c, rfl⟩ := hdr
  exact (hr.isUnit_or_isUnit rfl).resolve_right fun ⟨u, hu⟩ ↦
    hndvd (dvd_trans ⟨(u⁻¹ : (ZMod 2)[X]ˣ).1, by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hdf)

/-- Local prime weight $\Lambda_r(f) = 0$ if $r \mid f$ and $\frac{2^{\deg r}}{2^{\deg r} - 1}$
otherwise. -/
noncomputable def lambdaPrimeMod (r f : (ZMod 2)[X]) : ℝ := by
  classical exact if r ∣ f then 0 else (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree - 1)

lemma lambdaPrimeMod_def (r f : (ZMod 2)[X]) [Decidable (r ∣ f)] :
    lambdaPrimeMod r f =
      if r ∣ f then 0 else (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree - 1) := by
  unfold lambdaPrimeMod; split_ifs <;> rfl

@[simp] theorem lambdaPrimeMod_of_dvd {r f : (ZMod 2)[X]} (hdvd : r ∣ f) :
    lambdaPrimeMod r f = 0 := by classical simp [lambdaPrimeMod_def, hdvd]

@[simp] theorem lambdaPrimeMod_of_not_dvd {r f : (ZMod 2)[X]} (hndvd : ¬ r ∣ f) :
    lambdaPrimeMod r f = (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree - 1) := by
  classical simp [lambdaPrimeMod_def, hndvd]

/-- Fourier expansion of $\Lambda_r(f)$ for irreducible $r$:
$\Lambda_r(f) = 1 - \frac{1}{2^{\deg r} - 1}
\sum_{g \in (\mathbf{F}_2[x]/(r))^\times} e(f g r^{-1})$. -/
theorem lambdaPrimeMod_eq_one_sub_sum {r : (ZMod 2)[X]} (hr : Irreducible r)
    [DecidablePred (IsCoprime r)] (f : (ZMod 2)[X]) :
    lambdaPrimeMod r f =
      1 - (1 / ((2 : ℝ) ^ r.natDegree - 1)) *
        ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
          addCharInf (fracToLaurentInf (f * g) r) := by
  have hsum_eq : ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
      addCharInf (fracToLaurentInf (f * g) r) = ramanujanSumReal r f := by
    rw [ramanujanSumReal_def]; refine Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm f g]
  have hne := two_pow_natDegree_sub_one_ne_zero hr
  rw [hsum_eq]
  by_cases hdvd : r ∣ f
  · rw [lambdaPrimeMod_of_dvd hdvd,
      ramanujanSumReal_congr (h := r) (c₁ := f) (c₂ := 0) (by simpa using hdvd),
      ramanujanSumReal_zero_right hr.ne_zero, polyTotient_irreducible_real hr]
    field_simp [hne]; ring
  · rw [lambdaPrimeMod_of_not_dvd hdvd,
      ramanujanSumReal_eq_moebius_of_isCoprime hr.ne_zero
        (isCoprime_of_irreducible_not_dvd hr hdvd), hr.moebius_eq]
    push_cast; field_simp [hne]; ring

/-- Local divisor-square weight $\tau^2_r(f) = 4 \cdot \frac{2^{\deg r}}{2^{\deg r} + 3}$
if $r \mid f$ and $\frac{2^{\deg r}}{2^{\deg r} + 3}$ otherwise. -/
noncomputable def tauSqMod (r f : (ZMod 2)[X]) : ℝ := by
  classical
  exact if r ∣ f then 4 * ((2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3))
    else (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3)

lemma tauSqMod_def (r f : (ZMod 2)[X]) [Decidable (r ∣ f)] :
    tauSqMod r f =
      if r ∣ f then 4 * ((2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3))
      else (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3) := by
  unfold tauSqMod; split_ifs <;> rfl

@[simp] theorem tauSqMod_of_dvd {r f : (ZMod 2)[X]} (hdvd : r ∣ f) :
    tauSqMod r f = 4 * ((2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3)) := by
  classical simp [tauSqMod_def, hdvd]

@[simp] theorem tauSqMod_of_not_dvd {r f : (ZMod 2)[X]} (hndvd : ¬ r ∣ f) :
    tauSqMod r f = (2 : ℝ) ^ r.natDegree / ((2 : ℝ) ^ r.natDegree + 3) := by
  classical simp [tauSqMod_def, hndvd]

/-- Fourier expansion of $\tau^2_r(f)$ for irreducible $r$:
$\tau^2_r(f) = 1 + \frac{3}{2^{\deg r} + 3}
\sum_{g \in (\mathbf{F}_2[x]/(r))^\times} e(f g r^{-1})$. -/
theorem tauSqMod_eq_one_add_sum {r : (ZMod 2)[X]} (hr : Irreducible r)
    [DecidablePred (IsCoprime r)] (f : (ZMod 2)[X]) :
    tauSqMod r f =
      1 + (3 / ((2 : ℝ) ^ r.natDegree + 3)) *
        ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
          addCharInf (fracToLaurentInf (f * g) r) := by
  have hsum_eq : ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
      addCharInf (fracToLaurentInf (f * g) r) = ramanujanSumReal r f := by
    rw [ramanujanSumReal_def]; refine Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm f g]
  have hne : (2 : ℝ) ^ r.natDegree + 3 ≠ 0 := by positivity
  rw [hsum_eq]
  by_cases hdvd : r ∣ f
  · rw [tauSqMod_of_dvd hdvd,
      ramanujanSumReal_congr (h := r) (c₁ := f) (c₂ := 0) (by simpa using hdvd),
      ramanujanSumReal_zero_right hr.ne_zero, polyTotient_irreducible_real hr]
    field_simp [hne]; ring
  · rw [tauSqMod_of_not_dvd hdvd,
      ramanujanSumReal_eq_moebius_of_isCoprime hr.ne_zero
        (isCoprime_of_irreducible_not_dvd hr hdvd), hr.moebius_eq]
    push_cast; field_simp [hne]; ring

/-- The finite set of irreducible polynomials in $G_Q = \{r \in \mathbf{F}_2[x] : \deg r < Q\}$. -/
noncomputable def primesLt (Q : ℕ) : Finset (ZMod 2)[X] := by
  classical exact (polyDegreeLt Q).filter Irreducible

lemma primesLt_def (Q : ℕ) [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    primesLt Q = (polyDegreeLt Q).filter Irreducible := by
  unfold primesLt; congr!

@[simp] theorem mem_primesLt {Q : ℕ} {r : (ZMod 2)[X]} :
    r ∈ primesLt Q ↔ r ∈ polyDegreeLt Q ∧ Irreducible r := by
  classical simp [primesLt_def]

/-- The product $P_Q = \prod_{r \in G_Q,\, r \text{ prime}} r$ of all irreducible polynomials of
degree strictly less than $Q$. -/
noncomputable def prodPrimesLt (Q : ℕ) : (ZMod 2)[X] := ∏ r ∈ primesLt Q, r

lemma prodPrimesLt_def (Q : ℕ) : prodPrimesLt Q = ∏ r ∈ primesLt Q, r := rfl

theorem prodPrimesLt_ne_zero (Q : ℕ) : prodPrimesLt Q ≠ 0 := by
  rw [prodPrimesLt_def, Finset.prod_ne_zero_iff]
  exact fun r hr ↦ (mem_primesLt.mp hr).2.ne_zero

theorem prodPrimesLt_monic (Q : ℕ) : (prodPrimesLt Q).Monic :=
  monic_of_ne_zero (prodPrimesLt_ne_zero Q)

/-- The Euler-product approximation $\widetilde{\Lambda}_Q(f) = \prod_{r \in G_Q,\, r \text{ prime}}
\Lambda_r(f)$. -/
noncomputable def lambdaTilde (Q : ℕ) (f : (ZMod 2)[X]) : ℝ :=
  ∏ r ∈ primesLt Q, lambdaPrimeMod r f

lemma lambdaTilde_def (Q : ℕ) (f : (ZMod 2)[X]) :
    lambdaTilde Q f = ∏ r ∈ primesLt Q, lambdaPrimeMod r f := rfl

/-- The Euler-product approximation $\widetilde{H}_Q(f) = \prod_{r \in G_Q,\, r \text{ prime}}
\tau^2_r(f)$. -/
noncomputable def hTilde (Q : ℕ) (f : (ZMod 2)[X]) : ℝ :=
  ∏ r ∈ primesLt Q, tauSqMod r f

lemma hTilde_def (Q : ℕ) (f : (ZMod 2)[X]) :
    hTilde Q f = ∏ r ∈ primesLt Q, tauSqMod r f := rfl

end LocalFactors

/-! ### 2. Fourier coefficients $\alpha, \alpha'$, divisor expansions, and truncations -/

section AlphaAndExpansions

theorem squarefree_mul_iff_of_isCoprime {a b : (ZMod 2)[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) :
    Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := by
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (mul_ne_zero ha hb),
    UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors ha,
    UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hb,
    UniqueFactorizationMonoid.normalizedFactors_mul ha hb, Multiset.nodup_add,
    Multiset.disjoint_left]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun {p} hpa hpb ↦ ?_⟩⟩
  exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hpa).not_isUnit
    (hab.isUnit_of_dvd' (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpa)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpb))

theorem filter_irreducible_monicDivisors_irreducible {r : (ZMod 2)[X]}
    (hr : Irreducible r) [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    (Polynomial.monicDivisors r).filter Irreducible = {r} := by
  ext p
  simp only [Finset.mem_filter, Polynomial.mem_monicDivisors_iff, hr.ne_zero, ne_eq,
    not_false_eq_true, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨⟨_, hpr⟩, hpi⟩ ↦ ?_, fun h ↦ by
    subst h; exact ⟨⟨monic_of_ne_zero hr.ne_zero, dvd_rfl⟩, hr⟩⟩
  obtain ⟨c, hc⟩ := hpr
  rcases hr.isUnit_or_isUnit hc with hup | huc
  · exact absurd hup hpi.not_isUnit
  · obtain rfl : c = 1 := isUnit_iff_eq_one.mp huc
    simpa using hc.symm

theorem filter_irreducible_monicDivisors_mul {a b : (ZMod 2)[X]}
    (ha : a ≠ 0) (hb : b ≠ 0)
    [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    (Polynomial.monicDivisors (a * b)).filter Irreducible =
      (Polynomial.monicDivisors a).filter Irreducible ∪
        (Polynomial.monicDivisors b).filter Irreducible := by
  ext r
  simp only [Finset.mem_filter, Polynomial.mem_monicDivisors_iff, mul_ne_zero ha hb, ha, hb,
    ne_eq, not_false_eq_true, true_and, Finset.mem_union]
  refine ⟨fun ⟨⟨hrm, hrab⟩, hri⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hri.prime.dvd_or_dvd hrab with hra | hrb
    · exact Or.inl ⟨⟨hrm, hra⟩, hri⟩
    · exact Or.inr ⟨⟨hrm, hrb⟩, hri⟩
  · rcases h with ⟨⟨hrm, hra⟩, hri⟩ | ⟨⟨hrm, hrb⟩, hri⟩
    · exact ⟨⟨hrm, dvd_mul_of_dvd_left hra b⟩, hri⟩
    · exact ⟨⟨hrm, dvd_mul_of_dvd_right hrb a⟩, hri⟩

theorem disjoint_filter_irreducible_monicDivisors {a b : (ZMod 2)[X]}
    (hab : IsCoprime a b) [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    Disjoint ((Polynomial.monicDivisors a).filter Irreducible)
      ((Polynomial.monicDivisors b).filter Irreducible) := by
  rw [Finset.disjoint_left]
  intro r hra hrb
  exact (Finset.mem_filter.mp hra).2.not_isUnit (hab.isUnit_of_dvd'
    (Polynomial.mem_monicDivisors_iff.mp (Finset.mem_filter.mp hra).1).2.2
    (Polynomial.mem_monicDivisors_iff.mp (Finset.mem_filter.mp hrb).1).2.2)

theorem prod_irreducible_monicDivisors_eq {s : (ZMod 2)[X]}
    (hs0 : s ≠ 0) (hsq : Squarefree s) [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    ∏ r ∈ (Polynomial.monicDivisors s).filter Irreducible, r = s := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun q ↦ q ≠ 0 → Squarefree q →
      ∏ r ∈ (Polynomial.monicDivisors q).filter Irreducible, r = q)
    s (fun h0 ↦ absurd rfl h0) ?_ ?_ ?_ hs0 hsq
  · intro u hu _ _; obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu
    rw [Polynomial.monicDivisors_one, Finset.filter_singleton,
      ite_eq_right not_irreducible_one, Finset.prod_empty]
  · intro r k hrp _ hsq_rk
    have hr : Irreducible r := hrp.irreducible
    rcases k with _ | _ | m
    · rw [pow_zero, Polynomial.monicDivisors_one, Finset.filter_singleton,
        ite_eq_right not_irreducible_one, Finset.prod_empty]
    · rw [pow_one, filter_irreducible_monicDivisors_irreducible hr, Finset.prod_singleton]
    · exfalso
      exact hr.not_isUnit
        (hsq_rk r ⟨r ^ m, by rw [← pow_two, ← pow_add, show 2 + m = m + 2 by omega]⟩)
  · intro a b hrel ha hb hab0 hsq_ab
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0; have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hsq_pair := (squarefree_mul_iff_of_isCoprime ha0 hb0 hcop).mp hsq_ab
    rw [filter_irreducible_monicDivisors_mul ha0 hb0,
      Finset.prod_union (disjoint_filter_irreducible_monicDivisors hcop),
      ha ha0 hsq_pair.1, hb hb0 hsq_pair.2]

private theorem isCoprime_prod_irreducibles {p : (ZMod 2)[X]} {T : Finset (ZMod 2)[X]}
    (hp : Irreducible p) (hT : ∀ r ∈ T, Irreducible r) (hpT : p ∉ T) :
    IsCoprime p (∏ r ∈ T, r) := by
  induction T using Finset.induction with
  | empty => exact isCoprime_one_right
  | insert r T hr ih =>
    rw [Finset.prod_insert hr]
    have hri := hT r (Finset.mem_insert_self r T)
    have hcop_pr : IsCoprime p r := isCoprime_of_irreducible_not_dvd hri fun hrp ↦ by
      obtain ⟨c, hc⟩ := hrp
      rcases hp.isUnit_or_isUnit hc with hur | huc
      · exact hri.not_isUnit hur
      · obtain rfl : c = 1 := isUnit_iff_eq_one.mp huc
        rw [mul_one] at hc
        exact hpT (hc ▸ Finset.mem_insert_self r T)
    exact hcop_pr.mul_right (ih (fun q hq ↦ hT q (Finset.mem_insert_of_mem hq))
      fun hpT' ↦ hpT (Finset.mem_insert_of_mem hpT'))

theorem injOn_prod_primesLt (Q : ℕ) :
    Set.InjOn (fun T : Finset (ZMod 2)[X] ↦ ∏ r ∈ T, r) ↑(primesLt Q).powerset := by
  intro T₁ hT₁ T₂ hT₂ (heq : ∏ r ∈ T₁, r = ∏ r ∈ T₂, r)
  ext p
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hpi := (mem_primesLt.mp (Finset.mem_powerset.mp hT₁ hp)).2
    by_contra hpT₂
    have hcop := isCoprime_prod_irreducibles hpi
      (fun r hr ↦ (mem_primesLt.mp (Finset.mem_powerset.mp hT₂ hr)).2) hpT₂
    exact hpi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl (heq ▸ Finset.dvd_prod_of_mem _ hp))
  · have hpi := (mem_primesLt.mp (Finset.mem_powerset.mp hT₂ hp)).2
    by_contra hpT₁
    have hcop := isCoprime_prod_irreducibles hpi
      (fun r hr ↦ (mem_primesLt.mp (Finset.mem_powerset.mp hT₁ hr)).2) hpT₁
    exact hpi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl (heq.symm ▸ Finset.dvd_prod_of_mem _ hp))

theorem squarefree_prod_of_subset_primesLt {Q : ℕ} {T : Finset (ZMod 2)[X]}
    (hT : T ⊆ primesLt Q) : Squarefree (∏ r ∈ T, r) := by
  induction T using Finset.induction with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp]
    have hpi := (mem_primesLt.mp (hT (Finset.mem_insert_self p T))).2
    have hT' : T ⊆ primesLt Q := fun r hr ↦ hT (Finset.mem_insert_of_mem hr)
    have hprod0 : ∏ r ∈ T, r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ (mem_primesLt.mp (hT' hr)).2.ne_zero
    have hcop := isCoprime_prod_irreducibles hpi (fun r hr ↦ (mem_primesLt.mp (hT' hr)).2) hp
    exact (squarefree_mul_iff_of_isCoprime hpi.ne_zero hprod0 hcop).mpr ⟨hpi.squarefree, ih hT'⟩

theorem squarefree_prod_primesLt (R : ℕ) : Squarefree (prodPrimesLt R) :=
  squarefree_prod_of_subset_primesLt (Finset.Subset.refl _)

/-- Fourier coefficient $\alpha(s) = \frac{\mu(s)}{\phi(s)}$ for nonzero squarefree
$s \in \mathbf{F}_2[x]$ and $0$ otherwise (`\label{alpha}`). -/
noncomputable def alphaCoeff (s : (ZMod 2)[X]) : ℝ := by
  classical
  exact if s ≠ 0 ∧ Squarefree s then
    (UniqueFactorizationMonoid.moebius s : ℝ) / (Polynomial.polyTotient s : ℝ)
  else 0

lemma alphaCoeff_def (s : (ZMod 2)[X]) [Decidable (s ≠ 0 ∧ Squarefree s)] :
    alphaCoeff s =
      if s ≠ 0 ∧ Squarefree s then
        (UniqueFactorizationMonoid.moebius s : ℝ) / (Polynomial.polyTotient s : ℝ)
      else 0 := by unfold alphaCoeff; split_ifs <;> rfl

@[simp] theorem alphaCoeff_zero : alphaCoeff 0 = 0 := by classical simp [alphaCoeff_def]
@[simp] theorem alphaCoeff_one : alphaCoeff 1 = 1 := by classical simp [alphaCoeff_def]

theorem alphaCoeff_of_not_squarefree {s : (ZMod 2)[X]} (hs : ¬ Squarefree s) :
    alphaCoeff s = 0 := by classical simp [alphaCoeff_def, hs]

theorem alphaCoeff_irreducible {r : (ZMod 2)[X]} (hr : Irreducible r) :
    alphaCoeff r = -(1 / ((2 : ℝ) ^ r.natDegree - 1)) := by
  classical
  rw [alphaCoeff_def, ite_eq_left ⟨hr.ne_zero, hr.squarefree⟩, hr.moebius_eq,
    polyTotient_irreducible_real hr]
  push_cast; ring

theorem alphaCoeff_mul_of_isCoprime {a b : (ZMod 2)[X]} (hab : IsCoprime a b) :
    alphaCoeff (a * b) = alphaCoeff a * alphaCoeff b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hab0 := mul_ne_zero ha hb
  rw [alphaCoeff_def, alphaCoeff_def, alphaCoeff_def]
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · rw [ite_eq_left ⟨hab0, (squarefree_mul_iff_of_isCoprime ha hb hab).mpr ⟨hsa, hsb⟩⟩,
        ite_eq_left ⟨ha, hsa⟩, ite_eq_left ⟨hb, hsb⟩,
        (isRelPrime_iff_isCoprime.mpr hab).moebius_mul,
        Polynomial.polyTotient_mul_of_isCoprime hab]
      push_cast; ring
    · rw [ite_eq_right (fun h ↦ hsb ((squarefree_mul_iff_of_isCoprime ha hb hab).mp h.2).2),
        ite_eq_left ⟨ha, hsa⟩, ite_eq_right (fun h ↦ hsb h.2), mul_zero]
  · rw [ite_eq_right (fun h ↦ hsa ((squarefree_mul_iff_of_isCoprime ha hb hab).mp h.2).1),
      ite_eq_right (fun h ↦ hsa h.2), zero_mul]

/-- Fourier coefficient $\alpha'(s) = \prod_{r \mid s,\, r \text{ prime}}
\frac{3}{2^{\deg r} + 3}$ for nonzero squarefree $s \in \mathbf{F}_2[x]$ and $0$ otherwise
(`\label{alpha_prime}`). -/
noncomputable def alphaPrimeCoeff (s : (ZMod 2)[X]) : ℝ := by
  classical
  exact if s ≠ 0 ∧ Squarefree s then
    ∏ r ∈ (Polynomial.monicDivisors s).filter Irreducible,
      (3 : ℝ) / ((2 : ℝ) ^ r.natDegree + 3)
  else 0

lemma alphaPrimeCoeff_def (s : (ZMod 2)[X])
    [Decidable (s ≠ 0 ∧ Squarefree s)] [DecidablePred (Irreducible : (ZMod 2)[X] → Prop)] :
    alphaPrimeCoeff s =
      if s ≠ 0 ∧ Squarefree s then
        ∏ r ∈ (Polynomial.monicDivisors s).filter Irreducible,
          (3 : ℝ) / ((2 : ℝ) ^ r.natDegree + 3)
      else 0 := by unfold alphaPrimeCoeff; split_ifs <;> congr!

@[simp] theorem alphaPrimeCoeff_zero : alphaPrimeCoeff 0 = 0 := by
  classical simp [alphaPrimeCoeff_def]

@[simp] theorem alphaPrimeCoeff_one : alphaPrimeCoeff 1 = 1 := by
  classical
  rw [alphaPrimeCoeff_def, ite_eq_left ⟨one_ne_zero, squarefree_one⟩,
    Polynomial.monicDivisors_one, Finset.filter_singleton,
    ite_eq_right not_irreducible_one, Finset.prod_empty]

theorem alphaPrimeCoeff_of_not_squarefree {s : (ZMod 2)[X]} (hs : ¬ Squarefree s) :
    alphaPrimeCoeff s = 0 := by classical simp [alphaPrimeCoeff_def, hs]

theorem alphaPrimeCoeff_irreducible {r : (ZMod 2)[X]} (hr : Irreducible r) :
    alphaPrimeCoeff r = 3 / ((2 : ℝ) ^ r.natDegree + 3) := by
  classical
  rw [alphaPrimeCoeff_def, ite_eq_left ⟨hr.ne_zero, hr.squarefree⟩,
    filter_irreducible_monicDivisors_irreducible hr, Finset.prod_singleton]

theorem alphaPrimeCoeff_mul_of_isCoprime {a b : (ZMod 2)[X]} (hab : IsCoprime a b) :
    alphaPrimeCoeff (a * b) = alphaPrimeCoeff a * alphaPrimeCoeff b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hab0 := mul_ne_zero ha hb
  rw [alphaPrimeCoeff_def, alphaPrimeCoeff_def, alphaPrimeCoeff_def]
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · rw [ite_eq_left ⟨hab0, (squarefree_mul_iff_of_isCoprime ha hb hab).mpr ⟨hsa, hsb⟩⟩,
        ite_eq_left ⟨ha, hsa⟩, ite_eq_left ⟨hb, hsb⟩,
        filter_irreducible_monicDivisors_mul ha hb,
        Finset.prod_union (disjoint_filter_irreducible_monicDivisors hab)]
    · rw [ite_eq_right (fun h ↦ hsb ((squarefree_mul_iff_of_isCoprime ha hb hab).mp h.2).2),
        ite_eq_left ⟨ha, hsa⟩, ite_eq_right (fun h ↦ hsb h.2), mul_zero]
  · rw [ite_eq_right (fun h ↦ hsa ((squarefree_mul_iff_of_isCoprime ha hb hab).mp h.2).1),
      ite_eq_right (fun h ↦ hsa h.2), zero_mul]

private theorem abs_coeff_le_of_multiplicative {w : (ZMod 2)[X] → ℝ}
    (hw1 : w 1 = 1) (hw_nsq : ∀ s, ¬ Squarefree s → w s = 0)
    (hw_mul : ∀ {a b}, IsCoprime a b → w (a * b) = w a * w b)
    (hw_irred : ∀ {r}, Irreducible r → |w r| ≤ 4 / (2 : ℝ) ^ r.natDegree)
    (s : (ZMod 2)[X]) :
    |w s| ≤ (Polynomial.polyDivisorCount s : ℝ) ^ 2 / (2 : ℝ) ^ s.natDegree := by
  by_cases hsq : Squarefree s
  · refine UniqueFactorizationMonoid.induction_on_coprime
      (P := fun q ↦ Squarefree q →
        |w q| ≤ (Polynomial.polyDivisorCount q : ℝ) ^ 2 / (2 : ℝ) ^ q.natDegree)
      s (fun h0 ↦ absurd h0 not_squarefree_zero) ?_ ?_ ?_ hsq
    · intro u hu _; obtain rfl : u = 1 := isUnit_iff_eq_one.mp hu; simp [hw1]
    · intro r k hrp hsq_rk
      have hr : Irreducible r := hrp.irreducible
      rcases k with _ | _ | m
      · simp [hw1]
      · rw [Polynomial.polyDivisorCount_prime_pow hr 1, pow_one]; norm_num; exact hw_irred hr
      · exfalso
        exact hr.not_isUnit
          (hsq_rk r ⟨r ^ m, by rw [← pow_two, ← pow_add, show 2 + m = m + 2 by omega]⟩)
    · intro a b hrel ha hb hsq_ab
      have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
      rcases eq_or_ne a 0 with rfl | ha0; · simp at hsq_ab
      rcases eq_or_ne b 0 with rfl | hb0; · simp at hsq_ab
      have hsq_pair := (squarefree_mul_iff_of_isCoprime ha0 hb0 hcop).mp hsq_ab
      rw [hw_mul hcop, abs_mul, Polynomial.polyDivisorCount_mul_of_isCoprime hcop,
        Polynomial.natDegree_mul ha0 hb0, pow_add]
      push_cast
      calc |w a| * |w b|
          ≤ ((Polynomial.polyDivisorCount a : ℝ) ^ 2 / (2 : ℝ) ^ a.natDegree) *
              ((Polynomial.polyDivisorCount b : ℝ) ^ 2 / (2 : ℝ) ^ b.natDegree) :=
            mul_le_mul (ha hsq_pair.1) (hb hsq_pair.2) (abs_nonneg _) (by positivity)
        _ = ((Polynomial.polyDivisorCount a : ℝ) * (Polynomial.polyDivisorCount b : ℝ)) ^ 2 /
              ((2 : ℝ) ^ a.natDegree * (2 : ℝ) ^ b.natDegree) := by ring
  · rw [hw_nsq s hsq, abs_zero]; positivity

/-- Pointwise bound $|\alpha(s)| \le \frac{\tau(s)^2}{2^{\deg s}}$ (Section 4, line 315). -/
theorem abs_alphaCoeff_le (s : (ZMod 2)[X]) :
    |alphaCoeff s| ≤ (Polynomial.polyDivisorCount s : ℝ) ^ 2 / (2 : ℝ) ^ s.natDegree := by
  refine abs_coeff_le_of_multiplicative alphaCoeff_one
    (fun s ↦ alphaCoeff_of_not_squarefree (s := s))
    alphaCoeff_mul_of_isCoprime (fun {r} hr ↦ ?_) s
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r.natDegree := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ r.natDegree := pow_le_pow_right₀ (by norm_num) hr.natDegree_pos
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ r.natDegree - 1 := by linarith
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ r.natDegree := by positivity
  rw [alphaCoeff_irreducible hr, abs_neg, abs_of_pos (div_pos zero_lt_one hpos1),
    div_le_div_iff₀ hpos1 hpos2]
  linarith

/-- Pointwise bound $|\alpha'(s)| \le \frac{\tau(s)^2}{2^{\deg s}}$ (Section 4, line 315). -/
theorem abs_alphaPrimeCoeff_le (s : (ZMod 2)[X]) :
    |alphaPrimeCoeff s| ≤ (Polynomial.polyDivisorCount s : ℝ) ^ 2 / (2 : ℝ) ^ s.natDegree := by
  refine abs_coeff_le_of_multiplicative alphaPrimeCoeff_one
    (fun s ↦ alphaPrimeCoeff_of_not_squarefree (s := s))
    alphaPrimeCoeff_mul_of_isCoprime (fun {r} hr ↦ ?_) s
  rw [alphaPrimeCoeff_irreducible hr, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r.natDegree := one_le_pow₀ (by norm_num)
  linarith

private theorem isUnit_quotient_mk_of_isCoprime' {a s : (ZMod 2)[X]} (has : IsCoprime a s) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {a}) s) := by
  obtain ⟨u, v, huv⟩ := has
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {a}) v, ?_⟩
  have hz : Ideal.Quotient.mk (Ideal.span {a}) (u * a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩)
  rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (v * s)), ← hz, ← map_add, huv,
    map_one]

private theorem ramanujanSumReal_mul_of_isCoprime {a b : (ZMod 2)[X]} (hab : IsCoprime a b)
    (f : (ZMod 2)[X]) :
    ramanujanSumReal (a * b) f = ramanujanSumReal a f * ramanujanSumReal b f := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hab0 := mul_ne_zero ha hb
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {a}) :=
    Fintype.ofEquiv _ (polyDegreeLtEquivQuotient ha)
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {b}) :=
    Fintype.ofEquiv _ (polyDegreeLtEquivQuotient hb)
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {a * b}) :=
    Fintype.ofEquiv _ (polyDegreeLtEquivQuotient hab0)
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {a})ˣ := inferInstance
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {b})ˣ := inferInstance
  have : Fintype ((ZMod 2)[X] ⧸ Ideal.span {a * b})ˣ := inferInstance
  have ⟨r, s, hrs⟩ := hab
  let us : ((ZMod 2)[X] ⧸ Ideal.span {a})ˣ :=
    { val := Ideal.Quotient.mk (Ideal.span {a}) s
      inv := Ideal.Quotient.mk (Ideal.span {a}) b
      val_inv := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨-r, by linear_combination hrs⟩
      inv_val := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨-r, by linear_combination hrs⟩ }
  let ur : ((ZMod 2)[X] ⧸ Ideal.span {b})ˣ :=
    { val := Ideal.Quotient.mk (Ideal.span {b}) r
      inv := Ideal.Quotient.mk (Ideal.span {b}) a
      val_inv := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨-s, by linear_combination hrs⟩
      inv_val := by
        rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨-s, by linear_combination hrs⟩ }
  have hI : IsCoprime (Ideal.span {a}) (Ideal.span {b}) :=
    Ideal.isCoprime_iff_exists.mpr ⟨r * a, Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩,
      s * b, Ideal.mem_span_singleton.mpr ⟨s, mul_comm _ _⟩, hrs⟩
  let qEq : (ZMod 2)[X] ⧸ Ideal.span {a * b} ≃+* (ZMod 2)[X] ⧸ (Ideal.span {a} * Ideal.span {b}) :=
    { Submodule.quotEquivOfEq (Ideal.span {a * b}) (Ideal.span {a} * Ideal.span {b})
        (Ideal.span_singleton_mul_span_singleton a b).symm with
      map_mul' := fun x y ↦ by
        obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl }
  let e : ((ZMod 2)[X] ⧸ Ideal.span {a * b})ˣ ≃
      ((ZMod 2)[X] ⧸ Ideal.span {a})ˣ × ((ZMod 2)[X] ⧸ Ideal.span {b})ˣ :=
    ((Units.mapEquiv (qEq.trans (Ideal.quotientMulEquivQuotientProd _ _ hI)).toMulEquiv).trans
      MulEquiv.prodUnits).toEquiv
  let e' : ((ZMod 2)[X] ⧸ Ideal.span {a * b})ˣ ≃
      ((ZMod 2)[X] ⧸ Ideal.span {a})ˣ × ((ZMod 2)[X] ⧸ Ideal.span {b})ˣ :=
    e.trans ((Equiv.mulRight us).prodCongr (Equiv.mulRight ur))
  rw [ramanujanSumReal_eq_sum_units hab0 f, ramanujanSumReal_eq_sum_units ha f,
    ramanujanSumReal_eq_sum_units hb f, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type (f := fun p : ((ZMod 2)[X] ⧸ Ideal.span {a})ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span {b})ˣ ↦
      addCharMod a (↑p.1 * Ideal.Quotient.mk (Ideal.span {a}) f) *
        addCharMod b (↑p.2 * Ideal.Quotient.mk (Ideal.span {b}) f))]
  refine Fintype.sum_equiv e' _ _ fun u ↦ ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.1
  have hq : qEq u.1 = Ideal.Quotient.mk (Ideal.span {a} * Ideal.span {b}) x := by
    rw [← hx]; rfl
  have hus : us.1 = Ideal.Quotient.mk (Ideal.span {a}) s := rfl
  have hur : ur.1 = Ideal.Quotient.mk (Ideal.span {b}) r := rfl
  have h1 : (e' u).1.1 = Ideal.Quotient.mk (Ideal.span {a}) (x * s) := by
    have hp : (e u).1.1 = Ideal.Quotient.mk (Ideal.span {a}) x := by
      change ((Ideal.quotientMulEquivQuotientProd _ _ hI) (qEq u.1)).1 = _
      rw [hq]; rfl
    change (e u).1.1 * us.1 = _; rw [hp, hus, ← map_mul]
  have h2 : (e' u).2.1 = Ideal.Quotient.mk (Ideal.span {b}) (x * r) := by
    have hp : (e u).2.1 = Ideal.Quotient.mk (Ideal.span {b}) x := by
      change ((Ideal.quotientMulEquivQuotientProd _ _ hI) (qEq u.1)).2 = _
      rw [hq]; rfl
    change (e u).2.1 * ur.1 = _; rw [hp, hur, ← map_mul]
  rw [← hx, h1, h2, ← map_mul, ← map_mul, ← map_mul, addCharMod_mk, addCharMod_mk, addCharMod_mk,
    ← addCharInf_add, fracToLaurentInf_add_fracToLaurentInf ha hb,
    show (x * s * f) * b + (x * r * f) * a = x * f * (r * a + s * b) by ring, hrs, mul_one]

private theorem image_powerset_primesLt_eq_monicDivisors (Q : ℕ) :
    (primesLt Q).powerset.image (fun T : Finset (ZMod 2)[X] ↦ ∏ r ∈ T, r) =
      Polynomial.monicDivisors (prodPrimesLt Q) := by
  classical
  ext s
  simp only [Finset.mem_image, Finset.mem_powerset, Polynomial.mem_monicDivisors_iff,
    prodPrimesLt_ne_zero Q, ne_eq, not_false_eq_true, true_and]
  refine ⟨?_, fun ⟨_, hs_dvd⟩ ↦ ?_⟩
  · rintro ⟨T, hT, rfl⟩
    have hs0 : ∏ r ∈ T, r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ (mem_primesLt.mp (hT hr)).2.ne_zero
    refine ⟨monic_of_ne_zero hs0, ?_⟩
    rw [prodPrimesLt_def, ← Finset.prod_sdiff hT]; exact dvd_mul_left _ _
  · have hs0 : s ≠ 0 := fun h0 ↦ prodPrimesLt_ne_zero Q (zero_dvd_iff.mp (h0 ▸ hs_dvd))
    have hs_sq := (squarefree_prod_primesLt Q).squarefree_of_dvd hs_dvd
    refine ⟨(Polynomial.monicDivisors s).filter Irreducible, fun r hr ↦ ?_,
      prod_irreducible_monicDivisors_eq hs0 hs_sq⟩
    obtain ⟨hdr, hri⟩ := Finset.mem_filter.mp hr
    by_contra hrQ
    have hcop := isCoprime_prod_irreducibles hri (fun p hp ↦ (mem_primesLt.mp hp).2) hrQ
    exact hri.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl
      (dvd_trans (Polynomial.mem_monicDivisors_iff.mp hdr).2.2 hs_dvd))

private theorem prod_one_add_primesLt (Q : ℕ) (w : (ZMod 2)[X] → ℝ)
    (hw1 : w 1 = 1) (hw_mul : ∀ {a b}, IsCoprime a b → w (a * b) = w a * w b) :
    ∏ r ∈ primesLt Q, (1 + w r) =
      ∑ s ∈ Polynomial.monicDivisors (prodPrimesLt Q), w s := by
  have hprod_subset : ∀ T : Finset (ZMod 2)[X], T ⊆ primesLt Q →
      ∏ r ∈ T, w r = w (∏ r ∈ T, r) := by
    intro T
    induction T using Finset.induction with
    | empty => intro _; simp [hw1]
    | insert p T hp ih =>
      intro hT
      have hT' : T ⊆ primesLt Q := fun r hr ↦ hT (Finset.mem_insert_of_mem hr)
      have hpi := (mem_primesLt.mp (hT (Finset.mem_insert_self p T))).2
      have hcop := isCoprime_prod_irreducibles hpi (fun r hr ↦ (mem_primesLt.mp (hT' hr)).2) hp
      rw [Finset.prod_insert hp, Finset.prod_insert hp, hw_mul hcop, ih hT']
  rw [Finset.prod_one_add, ← image_powerset_primesLt_eq_monicDivisors Q,
    Finset.sum_image (injOn_prod_primesLt Q)]
  exact Finset.sum_congr rfl fun T hT ↦ hprod_subset T (Finset.mem_powerset.mp hT)

/-- Fourier expansion of $\widetilde{\Lambda}_Q(f)$ (`\label{lambda_tilde}`):
$\widetilde{\Lambda}_Q(f) = \sum_{s \mid P_Q} \alpha(s) \sum_{t \in (\mathbf{F}_2[x]/(s))^\times}
e(f t / s)$. -/
theorem lambdaTilde_eq_sum_divisors (Q : ℕ) (f : (ZMod 2)[X])
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    lambdaTilde Q f =
      ∑ s ∈ Polynomial.monicDivisors (prodPrimesLt Q),
        alphaCoeff s *
          ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
            addCharInf (fracToLaurentInf (f * t) s) := by
  let w : (ZMod 2)[X] → ℝ := fun s ↦ alphaCoeff s * ramanujanSumReal s f
  have hprod : ∏ r ∈ primesLt Q, lambdaPrimeMod r f = ∏ r ∈ primesLt Q, (1 + w r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hri := (mem_primesLt.mp hr).2
    classical
    dsimp only [w]
    rw [lambdaPrimeMod_eq_one_sub_sum hri f, alphaCoeff_irreducible hri, ramanujanSumReal_def]
    have hsum : ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
        addCharInf (fracToLaurentInf (f * g) r) =
          ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
            addCharInf (fracToLaurentInf (g * f) r) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm f g]
    rw [hsum]; ring
  rw [lambdaTilde_def, hprod, prod_one_add_primesLt Q w (by simp [w])
    (fun {a b} hab ↦ by
      dsimp only [w]
      rw [alphaCoeff_mul_of_isCoprime hab, ramanujanSumReal_mul_of_isCoprime hab f]; ring)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [w]; congr 1
  rw [ramanujanSumReal_def]; refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm t f]

/-- Fourier expansion of $\widetilde{H}_Q(f)$ (`\label{h_tilde}`):
$\widetilde{H}_Q(f) = \sum_{s \mid P_Q} \alpha'(s) \sum_{t \in (\mathbf{F}_2[x]/(s))^\times}
e(f t / s)$. -/
theorem hTilde_eq_sum_divisors (Q : ℕ) (f : (ZMod 2)[X])
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    hTilde Q f =
      ∑ s ∈ Polynomial.monicDivisors (prodPrimesLt Q),
        alphaPrimeCoeff s *
          ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
            addCharInf (fracToLaurentInf (f * t) s) := by
  let w : (ZMod 2)[X] → ℝ := fun s ↦ alphaPrimeCoeff s * ramanujanSumReal s f
  have hprod : ∏ r ∈ primesLt Q, tauSqMod r f = ∏ r ∈ primesLt Q, (1 + w r) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hri := (mem_primesLt.mp hr).2
    classical
    dsimp only [w]
    rw [tauSqMod_eq_one_add_sum hri f, alphaPrimeCoeff_irreducible hri, ramanujanSumReal_def]
    have hsum : ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
        addCharInf (fracToLaurentInf (f * g) r) =
          ∑ g ∈ (polyDegreeLt r.natDegree).filter (IsCoprime r),
            addCharInf (fracToLaurentInf (g * f) r) :=
      Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm f g]
    rw [hsum]
  rw [hTilde_def, hprod, prod_one_add_primesLt Q w (by simp [w])
    (fun {a b} hab ↦ by
      dsimp only [w]
      rw [alphaPrimeCoeff_mul_of_isCoprime hab, ramanujanSumReal_mul_of_isCoprime hab f]; ring)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [w]; congr 1
  rw [ramanujanSumReal_def]; refine Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm t f]

/-- Fourier-truncated prime weight $\Lambda_Q(f) = \sum_{s \in G_Q} \alpha(s)
\sum_{t \in (\mathbf{F}_2[x]/(s))^\times} e(f t / s)$ (`\label{lambda_def}`). -/
noncomputable def lambdaTrunc (Q : ℕ) (f : (ZMod 2)[X]) : ℝ := by
  classical
  exact ∑ s ∈ polyDegreeLt Q, alphaCoeff s *
    ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
      addCharInf (fracToLaurentInf (f * t) s)

lemma lambdaTrunc_def (Q : ℕ) (f : (ZMod 2)[X])
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    lambdaTrunc Q f =
      ∑ s ∈ polyDegreeLt Q, alphaCoeff s *
        ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          addCharInf (fracToLaurentInf (f * t) s) := by unfold lambdaTrunc; congr!

/-- Fourier-truncated divisor weight $H_Q(f) = \sum_{s \in G_Q} \alpha'(s)
\sum_{t \in (\mathbf{F}_2[x]/(s))^\times} e(f t / s)$ (`\label{h_def}`). -/
noncomputable def hTrunc (Q : ℕ) (f : (ZMod 2)[X]) : ℝ := by
  classical
  exact ∑ s ∈ polyDegreeLt Q, alphaPrimeCoeff s *
    ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
      addCharInf (fracToLaurentInf (f * t) s)

lemma hTrunc_def (Q : ℕ) (f : (ZMod 2)[X])
    [∀ s : (ZMod 2)[X], DecidablePred (IsCoprime s)] :
    hTrunc Q f =
      ∑ s ∈ polyDegreeLt Q, alphaPrimeCoeff s *
        ∑ t ∈ (polyDegreeLt s.natDegree).filter (IsCoprime s),
          addCharInf (fracToLaurentInf (f * t) s) := by unfold hTrunc; congr!

end AlphaAndExpansions

/-! ### 3. Majorant and surrogate functions $\Psi, \Psi'$ -/

section PsiSurrogate

/-- The majorant function $\Psi(f) = \Lambda'(f+1) H_Q(f) \cdot \mathbf{1}_{f \in G_N}$
(`\label{psi_def}`). -/
noncomputable def psiFun (N Q : ℕ) (f : (ZMod 2)[X]) : ℝ :=
  if f ∈ polyDegreeLt N then (vonMangoldtDeg (f + 1) : ℝ) * hTrunc Q f else 0

lemma psiFun_def (N Q : ℕ) (f : (ZMod 2)[X]) :
    psiFun N Q f =
      if f ∈ polyDegreeLt N then (vonMangoldtDeg (f + 1) : ℝ) * hTrunc Q f else 0 := rfl

@[simp] theorem psiFun_of_not_mem {N Q : ℕ} {f : (ZMod 2)[X]} (hf : f ∉ polyDegreeLt N) :
    psiFun N Q f = 0 := ite_eq_right hf

@[simp] theorem psiFun_of_mem {N Q : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ polyDegreeLt N) :
    psiFun N Q f = (vonMangoldtDeg (f + 1) : ℝ) * hTrunc Q f := ite_eq_left hf

/-- The surrogate function $\Psi'(f) = \Lambda_R(f+1) H_Q(f) \cdot \mathbf{1}_{f \in G_N}$
(`\label{psi_prime_def}`). -/
noncomputable def psiPrimeFun (N R Q : ℕ) (f : (ZMod 2)[X]) : ℝ :=
  if f ∈ polyDegreeLt N then lambdaTrunc R (f + 1) * hTrunc Q f else 0

lemma psiPrimeFun_def (N R Q : ℕ) (f : (ZMod 2)[X]) :
    psiPrimeFun N R Q f =
      if f ∈ polyDegreeLt N then lambdaTrunc R (f + 1) * hTrunc Q f else 0 := rfl

@[simp] theorem psiPrimeFun_of_not_mem {N R Q : ℕ} {f : (ZMod 2)[X]} (hf : f ∉ polyDegreeLt N) :
    psiPrimeFun N R Q f = 0 := ite_eq_right hf

@[simp] theorem psiPrimeFun_of_mem {N R Q : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ polyDegreeLt N) :
    psiPrimeFun N R Q f = lambdaTrunc R (f + 1) * hTrunc Q f := ite_eq_left hf

end PsiSurrogate

end Papers.arxiv_2510_27573
