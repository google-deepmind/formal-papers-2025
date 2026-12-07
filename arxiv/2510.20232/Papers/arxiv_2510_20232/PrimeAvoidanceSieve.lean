module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung,
   "α-monogeneity of pure number fields: criterion and density", arXiv:2510.20232v3,
   https://arxiv.org/abs/2510.20232v2, DOI: https://doi.org/10.1142/S1793042126501228. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2510_20232.SquarefreeAP
public import Papers.arxiv_2510_20232.SublatticeCongruence
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

import PaperLib.NumberTheory.Sieve.PrimeAvoidance
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Ideal.Int
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime-Avoidance Sieve and Arithmetic-Frobenius Infrastructure

Provides the Hall--Tenenbaum / Pollack--Pomerance prime-avoidance sieve bridge from positive
Dirichlet density and Chebotarev Frobenius prime sets to one-sided natural density zero, together
with the prime-power index reduction and basic cyclotomic/Kummer congruence lemmas needed for
`cor:intro-comparison`.

## Main declarations

* `Papers.«arxiv-2510.20232».hasOneSidedDensity_zero_of_subset_not_dvd_of_hasDirichletDensity`:
  one-sided density zero for sets avoiding a prime set supporting positive Dirichlet density.
* `Papers.«arxiv-2510.20232».hasOneSidedDensity_zero_of_chebotarev`: Chebotarev specialization
  deducing one-sided density zero from Frobenius avoidance outside finitely many bad primes.
* `Papers.«arxiv-2510.20232».exists_eq_pow_of_forall_factorization_dvd`: $M$-th power criterion
  via prime factorization divisibility.
* `Papers.«arxiv-2510.20232».exists_prime_pow_obstruction`: exhaustive odd-prime or $2$-power
  obstruction decomposition for indices $1 < I$ with $I^2 \mid n^n$ ($n \ge 3$).
* `Papers.«arxiv-2510.20232».exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet`:
  converts the sublattice congruence $\pm I^{M - 1} \equiv c_1^M \pmod q$ to $\pm I \equiv w^M$.
* `Papers.«arxiv-2510.20232».separable_cyclotomic_mul_X_pow_sub_C`,
  `Papers.«arxiv-2510.20232».exists_isPrimitiveRoot_and_root_splittingField`: separability and
  root extraction in the splitting field of $(X^{m_0} - 1)(X^d - B)$.
* `Papers.«arxiv-2510.20232».frobenius_cyclotomic_and_kummer_congruence`: extracts
  $m_0 \mid q - 1$ and the Kummer residue congruence $B^{(q-1)/d} \equiv \xi \pmod Q$ from a
  Frobenius element fixing $\zeta_{m_0}$ and acting on $B^{1/d}$ by $\xi$.
* `Papers.«arxiv-2510.20232».not_mem_cyclotomic_of_pow_eq_of_not_dvd_factorization`: unramified
  valuation obstruction forcing $B^{1/p} \notin \mathbb{Q}(\zeta_{m_0})$.
* `Papers.«arxiv-2510.20232».intCast_zmod_eq_zero_of_mem_liesOver`,
  `Papers.«arxiv-2510.20232».mem_liesOver_of_intCast_zmod_eq_zero`: `ZMod q` ideal-membership
  bridge above `Ideal.span {(q : ℤ)}`.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:intro}`:
* `\label{cor:intro-comparison}` (2) and (3) (prime-avoidance sieve and Kummer bridge).
-/

public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter IsDedekindDomain NumberField Polynomial TauCeti.NumberField
open scoped NumberField Topology symmDiff

/-! ### Section 1: Prime-Avoidance Sieve via Positive Dirichlet Density -/

section PrimeAvoidanceBridge

private theorem absNorm_rat_injective :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
  intro 𝔭₁ 𝔭₂ h
  have hgen : Rat.HeightOneSpectrum.natGenerator 𝔭₁ = Rat.HeightOneSpectrum.natGenerator 𝔭₂ := by
    simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using h
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hgen)

private theorem tendsto_sum_indicator_atTop_of_hasDirichletDensity
    {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} {δ : ℝ} (hδ : 0 < δ)
    (hS : S.HasDirichletDensity δ) (hSQ : ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal ∈ Q) :
    Tendsto
      (fun X : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊X⌋₊, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p)
      atTop atTop := by
  classical
  let g : ℕ → ℝ := fun N ↦
    ∑ p ∈ Nat.primesLE N, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p
  have hg_mono : Monotone g := by
    intro N₁ N₂ hN
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      Set.indicator_nonneg (fun _ _ ↦ by positivity) p
    intro p hp
    simp only [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hN, hp.2⟩
  have hg_unbounded : ∀ C : ℝ, ∃ N : ℕ, C < g N := by
    intro C
    by_contra hnot
    push Not at hnot
    have hsum_le : ∀ F : Finset S,
        ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) ≤ C := by
      intro F
      let N := F.sup fun 𝔭 : S ↦ Ideal.absNorm 𝔭.1.asIdeal
      let img := F.image (fun 𝔭 : S ↦ Ideal.absNorm 𝔭.1.asIdeal)
      have hinj : ∀ 𝔭₁ ∈ F, ∀ 𝔭₂ ∈ F,
          Ideal.absNorm 𝔭₁.1.asIdeal = Ideal.absNorm 𝔭₂.1.asIdeal → 𝔭₁ = 𝔭₂ :=
        fun 𝔭₁ _ 𝔭₂ _ h ↦ Subtype.ext (absNorm_rat_injective h)
      have himg_sum :
          ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) =
            ∑ p ∈ img, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun 𝔭 _ ↦ ?_
        have hmem : Ideal.absNorm 𝔭.1.asIdeal ∈ Q := hSQ 𝔭.1 𝔭.2
        rw [Set.indicator_of_mem hmem, Real.rpow_neg_one, one_div]
      have hsub : img ⊆ Nat.primesLE N := by
        intro p hp
        obtain ⟨𝔭, h𝔭F, rfl⟩ := Finset.mem_image.mp hp
        rw [Nat.mem_primesLE]
        exact ⟨Finset.le_sup (f := fun 𝔭 : S ↦ Ideal.absNorm 𝔭.1.asIdeal) h𝔭F,
          hQ _ (hSQ 𝔭.1 𝔭.2)⟩
      calc ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)
          = ∑ p ∈ img, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p := himg_sum
        _ ≤ g N := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        _ ≤ C := hnot N
    have hsumm : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) :=
      summable_of_sum_le (fun _ ↦ by positivity) hsum_le
    have hzero : S.HasDirichletDensity 0 :=
      NumberField.Set.hasDirichletDensity_zero_of_summable hsumm
    exact hδ.ne' (hS.unique hzero)
  have hg_top : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro C
    obtain ⟨N, hN⟩ := hg_unbounded C
    exact ⟨N, fun M hNM ↦ le_trans hN.le (hg_mono hNM)⟩
  have hfloor_top : Tendsto (fun X : ℝ ↦ ⌊X⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun N ↦ ⟨(N : ℝ), fun X hX ↦ Nat.le_floor hX⟩
  exact hg_top.comp hfloor_top

/-- If every `m ∈ E` avoids a set of rational primes `Q` supporting a prime-ideal subset `S` of
positive Dirichlet density, then `E` has one-sided natural density `0`. -/
theorem hasOneSidedDensity_zero_of_subset_not_dvd_of_hasDirichletDensity
    {E : Set ℤ} {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hE : ∀ m ∈ E, ∀ q ∈ Q, ¬ (q : ℤ) ∣ m)
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} {δ : ℝ} (hδ : 0 < δ)
    (hS : S.HasDirichletDensity δ) (hSQ : ∀ 𝔭 ∈ S, Ideal.absNorm 𝔭.asIdeal ∈ Q) :
    HasOneSidedDensity E 0 := by
  classical
  let B : Set ℤ := {m : ℤ | ∀ q ∈ Q, ¬ (q : ℤ) ∣ m}
  have hEB : E ⊆ B := fun m hm q hq ↦ hE m hm q hq
  have hsum_top := tendsto_sum_indicator_atTop_of_hasDirichletDensity hQ hδ hS hSQ
  have hexp_zero :
      Tendsto (fun X : ℝ ↦ (25 * Real.exp 24) * Real.exp
          (-∑ p ∈ Nat.primesLE ⌊X⌋₊, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 25 * Real.exp 24)).mul
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum_top))
  rw [hasOneSidedDensity_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hX0 : 0 < X := by linarith
    have hcnt_le : (oneSidedCount E X : ℝ) ≤ (oneSidedCount B X : ℝ) := by
      exact_mod_cast oneSidedCount_mono_set hEB X
    have hfilt_eq : ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ B).card =
        ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ ∀ q ∈ Q, ¬ q ∣ k).card := by
      congr 1
      ext k
      simp only [Finset.mem_filter, Set.mem_ofPred_eq, B]
      refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
      exact not_congr Int.natCast_dvd_natCast
    have hsieve := Nat.card_filter_Icc_not_dvd_le Q hQ hX
    rw [oneSidedCount_eq_finset_card B X, hfilt_eq] at hcnt_le
    have hbd : (oneSidedCount E X : ℝ) ≤ (25 * Real.exp 24) * X *
        Real.exp (-∑ p ∈ Nat.primesLE ⌊X⌋₊, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p) :=
      hcnt_le.trans hsieve
    refine (div_le_iff₀ hX0).mpr ?_
    calc (oneSidedCount E X : ℝ)
        ≤ (25 * Real.exp 24) * X *
            Real.exp (-∑ p ∈ Nat.primesLE ⌊X⌋₊, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p) :=
          hbd
      _ = (25 * Real.exp 24) *
            Real.exp (-∑ p ∈ Nat.primesLE ⌊X⌋₊, Q.indicator (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) p) *
            X := by ring

private theorem finite_heightOneSpectrum_absNorm_dvd {Bad : ℕ} (hBad : Bad ≠ 0) :
    {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∣ Bad}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal)
    (Bad.divisors.finite_toSet.subset ?_) ?_
  · rintro _ ⟨𝔭, h𝔭, rfl⟩
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨h𝔭, hBad⟩)
  · intro 𝔭₁ _ 𝔭₂ _ h
    exact absNorm_rat_injective h

/-- Chebotarev prime-avoidance criterion: if every rational prime `q ∤ Bad` whose Frobenius
conjugacy class in `Gal(L/ℚ)` meets `τ` fails to divide every `m ∈ E`, then
`HasOneSidedDensity E 0`. -/
theorem hasOneSidedDensity_zero_of_chebotarev
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L] (τ : L ≃ₐ[ℚ] L)
    {Bad : ℕ} (hBad : Bad ≠ 0) {E : Set ℤ}
    (havoid : ∀ q : ℕ, q.Prime → ¬ q ∣ Bad →
      (∃ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk τ),
        Ideal.absNorm 𝔭.asIdeal = q) →
      ∀ m ∈ E, ¬ (q : ℤ) ∣ m) :
    HasOneSidedDensity E 0 := by
  let S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk τ) \
      {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ∣ Bad}
  have hsymm : (S ∆ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk τ)).Finite := by
    refine (finite_heightOneSpectrum_absNorm_dvd hBad).subset fun 𝔭 h𝔭 ↦ ?_
    rw [Set.mem_symmDiff] at h𝔭
    rcases h𝔭 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1.1 h2
    · exact by_contra fun hnot ↦ h2 ⟨h1, hnot⟩
  have hCheb := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet ℚ L (ConjClasses.mk τ)
  have hS : S.HasDirichletDensity
      ((Nat.card (ConjClasses.mk τ).carrier : ℝ) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ)) :=
    NumberField.Set.HasDirichletDensity.of_finite_symmDiff hCheb hsymm
  have hcard_c : 0 < Nat.card (ConjClasses.mk τ).carrier := by
    have : Nonempty (ConjClasses.mk τ).carrier := ⟨⟨τ, ConjClasses.mem_carrier_mk⟩⟩
    exact Nat.card_pos
  have hcard_g : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
  have hδ : 0 < (Nat.card (ConjClasses.mk τ).carrier : ℝ) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) := by
    positivity
  let Q : Set ℕ := {q : ℕ | q.Prime ∧ ¬ q ∣ Bad ∧
    ∃ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk τ),
      Ideal.absNorm 𝔭.asIdeal = q}
  refine hasOneSidedDensity_zero_of_subset_not_dvd_of_hasDirichletDensity
    (Q := Q) (fun q hq ↦ hq.1) (fun m hm q hq ↦ havoid q hq.1 hq.2.1 hq.2.2 m hm) hδ hS
    fun 𝔭 h𝔭 ↦ ?_
  refine ⟨?_, h𝔭.2, 𝔭, h𝔭.1, rfl⟩
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭

end PrimeAvoidanceBridge

/-! ### Section 2: Arithmetic Reduction of Index Divisibility -/

section ArithmeticReduction

private lemma two_mul_half_pred (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [this, Nat.mul_div_right _ zero_lt_two]
  · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      rw [Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_div_right _ zero_lt_two]

private lemma lt_two_pow_pred {n : ℕ} (hn : 3 ≤ n) : n < 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ zero_lt_two
    have hk1 : k - 1 + 1 = k := by omega
    calc k + 1 < 2 ^ (k - 1) + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 2 ^ (k - 1) + 2 ^ (k - 1) := Nat.add_le_add_left hpow _
      _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ]; ring
      _ = 2 ^ (k + 1 - 1) := by rw [hk1, Nat.add_sub_cancel]

private lemma not_exists_eq_pow_M {n I : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I) (hI_dvd : I ^ 2 ∣ n ^ n) :
    ¬ ∃ k : ℕ, I = k ^ (n * (n - 1) / 2) := by
  set M := n * (n - 1) / 2
  have hle : I ^ 2 ≤ n ^ n := Nat.le_of_dvd (pow_pos (by omega) n) hI_dvd
  have hlt_pow : n ^ n < (2 ^ M) ^ 2 := by
    calc n ^ n < (2 ^ (n - 1)) ^ n := Nat.pow_lt_pow_left (lt_two_pow_pred hn) (by omega)
      _ = 2 ^ (n * (n - 1)) := by rw [← pow_mul, mul_comm]
      _ = 2 ^ (2 * M) := by rw [two_mul_half_pred n]
      _ = (2 ^ M) ^ 2 := by rw [mul_comm, pow_mul]
  have hI_lt : I < 2 ^ M := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (hle.trans_lt hlt_pow)
  rintro ⟨k, rfl⟩
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 0 ∨ k = 1 := by omega
    rcases hk1 with rfl | rfl
    · have hM_ne : M ≠ 0 := by
        have : 2 ≤ M := Nat.le_div_iff_mul_le zero_lt_two |>.mpr
          (calc 2 * 2 = 4 := by norm_num
            _ ≤ 3 * 2 := by norm_num
            _ ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega))
        omega
      simp only [zero_pow hM_ne] at hI1
      omega
    · simp at hI1
  have hpow_le : 2 ^ M ≤ k ^ M := Nat.pow_le_pow_left hk2 M
  omega

/-- A nonzero natural number `I` whose prime exponents are all divisible by `M` is an `M`-th power.
-/
theorem exists_eq_pow_of_forall_factorization_dvd {I M : ℕ} (hI : I ≠ 0)
    (hdvd : ∀ q : ℕ, M ∣ I.factorization q) : ∃ k : ℕ, I = k ^ M := by
  refine ⟨∏ q ∈ I.primeFactors, q ^ (I.factorization q / M), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs =>
    rw [← Nat.prod_factorization_pow_eq_self hI, Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← pow_mul, Nat.div_mul_cancel (hdvd q)]

private lemma nat_prod_dvd_of_coprime {t : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hcop : (t : Set ℕ).Pairwise fun p q ↦ Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ t, f p ∣ k) : (∏ p ∈ t, f p) ∣ k := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun b hb ↦ ?_)
      (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb))
    exact hcop (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ has (h ▸ hb))

private lemma pow_two_add_two_gt_mul {r : ℕ} (hr : 1 ≤ r) :
    2 * (r + 2) + 1 < 2 ^ (r + 2) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h8 : 8 ≤ 2 ^ (k + 2) :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right zero_lt_two (by omega)
    calc 2 * (k + 1 + 2) + 1 = (2 * (k + 2) + 1) + 2 := by ring
      _ < 2 ^ (k + 2) + 2 ^ (k + 2) := by omega
      _ = 2 ^ (k + 1 + 2) := by rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]; ring

private lemma two_pow_add_two_dvd_M_of_B0_eq_two {n I M r B s : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I)
    (hI_dvd : I ^ 2 ∣ n ^ n) (hM_def : M = n * (n - 1) / 2)
    (hodd_pow : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∈ M.primeFactors →
      ∃ k : ℕ, I = k ^ (p ^ (M.factorization p)))
    (hr_lt : r < M.factorization 2) (hI_eq : I = B ^ (2 ^ r)) (hB_eq : B = 2 * s ^ 2)
    (hr1 : 1 ≤ r) :
    2 ^ (r + 2) ∣ M := by
  have hM_ne : M ≠ 0 := by
    have : 2 ≤ n - 1 := by omega
    have h6 : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn this
    have : 3 ≤ M := hM_def ▸ Nat.le_div_iff_mul_le zero_lt_two |>.mpr h6
    omega
  let M_odd := ∏ p ∈ M.primeFactors.erase 2, p ^ (M.factorization p)
  have hM_prod : 2 ^ (M.factorization 2) * M_odd = M := by
    have hprod := Nat.prod_factorization_pow_eq_self hM_ne
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    by_cases h2 : 2 ∈ M.primeFactors
    · rw [← Finset.mul_prod_erase M.primeFactors (fun p ↦ p ^ (M.factorization p)) h2] at hprod
      exact hprod
    · have hf2 : M.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
        (fun hd ↦ h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hM_ne⟩))
      rw [hf2, pow_zero, one_mul]
      dsimp only [M_odd]
      rw [Finset.erase_eq_of_notMem h2]
      exact hprod
  have hM_odd_cop_two : Nat.Coprime M_odd 2 := by
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    have hp_ne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    exact ((Nat.coprime_primes hp_pr Nat.prime_two).mpr hp_ne).pow_left _
  have hM_odd_dvd_v2 : M_odd ∣ I.factorization 2 := by
    have hcop_pair : (M.primeFactors.erase 2 : Set ℕ).Pairwise
        (fun p q ↦ Nat.Coprime (p ^ (M.factorization p)) (q ^ (M.factorization q))) := by
      intro p hp q hq hpq
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
      exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow _ _
    refine nat_prod_dvd_of_coprime hcop_pair fun p hp ↦ ?_
    have hp_ne : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ M.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨k, hk⟩ := hodd_pow p hp_pr hp_ne hp_mem
    have hk_ne : k ≠ 0 := by
      rintro rfl
      simp only [zero_pow (pow_ne_zero _ hp_pr.ne_zero)] at hk
      omega
    rw [hk, Nat.factorization_pow]
    exact dvd_mul_right _ _
  have h2r_dvd_v2 : 2 ^ r ∣ I.factorization 2 := by
    rw [hI_eq, Nat.factorization_pow]
    exact dvd_mul_right _ _
  have hprod_dvd_v2 : 2 ^ r * M_odd ∣ I.factorization 2 :=
    (hM_odd_cop_two.pow_right r).symm.mul_dvd_of_dvd_of_dvd h2r_dvd_v2 hM_odd_dvd_v2
  have hv2_pos : 0 < I.factorization 2 := by
    have h2_dvd_I : 2 ∣ I := by
      rw [hI_eq]
      exact dvd_trans ⟨s ^ 2, hB_eq⟩ (dvd_pow_self B (pow_ne_zero r two_ne_zero))
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2_dvd_I
  have hv2_ge : 2 ^ r * M_odd ≤ I.factorization 2 := Nat.le_of_dvd hv2_pos hprod_dvd_v2
  have hI2_v2 : 2 * I.factorization 2 ≤ n * n.factorization 2 := by
    have hle_fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega))
      (pow_ne_zero n (by omega))).mpr hI_dvd 2
    simpa only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hle_fac
  by_contra hnot
  have ha_le : M.factorization 2 ≤ r + 1 := by
    by_contra hgt
    have : 2 ^ (r + 2) ∣ M := by
      rw [← hM_prod]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) M_odd
    exact hnot this
  have h2_dvd_n : 2 ∣ n := by
    have h2_dvd_I : 2 ∣ I := by
      rw [hI_eq]
      exact dvd_trans ⟨s ^ 2, hB_eq⟩ (dvd_pow_self B (pow_ne_zero r two_ne_zero))
    exact Nat.prime_two.dvd_of_dvd_pow (dvd_trans (dvd_trans h2_dvd_I (dvd_pow_self I two_ne_zero))
      hI_dvd)
  have hn_v2 : n.factorization 2 = M.factorization 2 + 1 := by
    have hcop_n1 : Nat.Coprime (n - 1) 2 := by
      obtain ⟨t, ht⟩ := h2_dvd_n
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hfac_n1 : (n - 1).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop_n1.symm)
    have h2M_fac := congrArg (fun x : ℕ ↦ x.factorization 2) (two_mul_half_pred n)
    rw [← hM_def, Nat.factorization_mul two_ne_zero hM_ne,
      Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Finsupp.coe_add,
      Pi.add_apply, Pi.add_apply, hfac_n1, add_zero, Nat.prime_two.factorization_self] at h2M_fac
    omega
  have hn_v2_le : n.factorization 2 ≤ r + 2 := by omega
  have h4_mul : 4 * (2 ^ r * M_odd) ≤ 2 * (n * (r + 2)) := by
    calc 4 * (2 ^ r * M_odd) ≤ 2 * (2 * I.factorization 2) := by omega
      _ ≤ 2 * (n * n.factorization 2) := Nat.mul_le_mul_left 2 hI2_v2
      _ ≤ 2 * (n * (r + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n hn_v2_le)
  have h2M_eq : 2 * M = n * (n - 1) := hM_def ▸ two_mul_half_pred n
  have h4_eq : n * (n - 1) ≤ 4 * (2 ^ r * M_odd) := by
    have : M ≤ 2 ^ (r + 1) * M_odd := by
      rw [← hM_prod]
      exact Nat.mul_le_mul_right M_odd (Nat.pow_le_pow_right zero_lt_two ha_le)
    calc n * (n - 1) = 2 * M := h2M_eq.symm
      _ ≤ 2 * (2 ^ (r + 1) * M_odd) := Nat.mul_le_mul_left 2 this
      _ = 4 * (2 ^ r * M_odd) := by rw [pow_succ']; ring
  have h_lin : n * (n - 1) ≤ 2 * n * (r + 2) := by linarith
  have h_n1 : n - 1 ≤ 2 * (r + 2) := by nlinarith
  have h2_le_n : 2 ^ (M.factorization 2 + 1) ≤ n := by
    rw [← hn_v2]
    exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
  have h_r2_le_n : 2 ^ (r + 2) ≤ n :=
    (Nat.pow_le_pow_right zero_lt_two (by omega : r + 2 ≤ M.factorization 2 + 1)).trans h2_le_n
  exact absurd (h_r2_le_n.trans (by omega : n ≤ 2 * (r + 2) + 1))
    (not_le.mpr (pow_two_add_two_gt_mul hr1))

private lemma exists_max_pow_step {I p a : ℕ}
    (hnot : ¬ ∃ k : ℕ, I = k ^ (p ^ a)) :
    ∃ r B : ℕ, r < a ∧ I = B ^ (p ^ r) ∧ ¬ ∃ t : ℕ, B = t ^ p := by
  classical
  have ha_pos : 0 < a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    exact hnot ⟨I, by simp⟩
  let S := (Finset.range a).filter fun r : ℕ ↦ ∃ B : ℕ, I = B ^ (p ^ r)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_pos, ⟨I, by simp⟩⟩⟩
  let r := S.max' hS_ne
  have hr_mem := Finset.max'_mem S hS_ne
  obtain ⟨hr_lt, B, hIB⟩ := Finset.mem_filter.mp hr_mem
  have hr_a : r < a := Finset.mem_range.mp hr_lt
  refine ⟨r, B, hr_a, hIB, ?_⟩
  rintro ⟨t, rfl⟩
  have hI_succ : I = t ^ (p ^ (r + 1)) := by
    calc I = (t ^ p) ^ (p ^ r) := hIB
      _ = t ^ (p * p ^ r) := by rw [← pow_mul]
      _ = t ^ (p ^ (r + 1)) := by rw [pow_succ']
  by_cases hra : r + 1 < a
  · have hs_mem : r + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hra, ⟨t, hI_succ⟩⟩
    have hle : r + 1 ≤ r := Finset.le_max' S (r + 1) hs_mem
    omega
  · have ha_eq : r + 1 = a := by omega
    rw [ha_eq] at hI_succ
    exact hnot ⟨t, hI_succ⟩

/-- Any index `1 < I` with `I ^ 2 ∣ n ^ n` (`3 ≤ n`) either fails to be a `p^(r+1)`-th power at
some odd prime divisor `p ∣ M = n(n - 1)/2`, or decomposes as `I = (B₀ * s^2)^(2^r)` with
squarefree `B₀ > 1` in one of three exhaustive cases (`r = 0, B₀ = 2`; `B₀ ≠ 2`; or `1 ≤ r`,
`B₀ = 2`, and `2^(r+2) ∣ M`). -/
theorem exists_prime_pow_obstruction {n I : ℕ} (hn : 3 ≤ n) (hI1 : 1 < I)
    (hI_dvd : I ^ 2 ∣ n ^ n) :
    (∃ (p r B : ℕ), p.Prime ∧ p ≠ 2 ∧ p ^ (r + 1) ∣ n * (n - 1) / 2 ∧
      I = B ^ (p ^ r) ∧ ¬ ∃ t : ℕ, B = t ^ p) ∨
      (∃ (r B B₀ s : ℕ), 2 ^ (r + 1) ∣ n * (n - 1) / 2 ∧ I = B ^ (2 ^ r) ∧
        B = B₀ * s ^ 2 ∧ 1 < B₀ ∧ Squarefree B₀ ∧
        ((r = 0 ∧ B₀ = 2) ∨ B₀ ≠ 2 ∨ (1 ≤ r ∧ B₀ = 2 ∧ 2 ^ (r + 2) ∣ n * (n - 1) / 2))) := by
  set M := n * (n - 1) / 2
  have hM_ne : M ≠ 0 := by
    have : 2 ≤ n - 1 := by omega
    have h6 : 6 ≤ n * (n - 1) := Nat.mul_le_mul hn this
    have : 3 ≤ M := Nat.le_div_iff_mul_le zero_lt_two |>.mpr h6
    omega
  have hnot_M := not_exists_eq_pow_M hn hI1 hI_dvd
  by_cases hodd_all : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∈ M.primeFactors →
      ∃ k : ℕ, I = k ^ (p ^ (M.factorization p))
  · right
    have hnot_2 : ¬ ∃ k : ℕ, I = k ^ (2 ^ (M.factorization 2)) := by
      intro h2
      apply hnot_M
      refine exists_eq_pow_of_forall_factorization_dvd (by omega) fun q ↦ ?_
      change M ∣ I.factorization q
      have hcop_pair : (M.primeFactors : Set ℕ).Pairwise
          (fun p₁ p₂ ↦ Nat.Coprime (p₁ ^ (M.factorization p₁)) (p₂ ^ (M.factorization p₂))) :=
        fun p₁ hp₁ p₂ hp₂ hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
          (Nat.prime_of_mem_primeFactors hp₂)).mpr hpq).pow _ _
      rw [← Nat.prod_factorization_pow_eq_self hM_ne, Nat.prod_factorization_eq_prod_primeFactors]
      refine nat_prod_dvd_of_coprime hcop_pair fun p hp ↦ ?_
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := if hp2 : p = 2 then hp2 ▸ h2 else hodd_all p hp_pr hp2 hp
      have hk_ne : k ≠ 0 := by
        rintro rfl
        simp only [zero_pow (pow_ne_zero _ hp_pr.ne_zero)] at hk
        omega
      rw [hk, Nat.factorization_pow]
      exact dvd_mul_right _ _
    obtain ⟨r, B, hr_lt, hI_eq, hB_not⟩ := exists_max_pow_step hnot_2
    have h2r1_dvd : 2 ^ (r + 1) ∣ M := by
      have hord := Nat.ordProj_dvd M 2
      exact (Nat.pow_dvd_pow 2 (by omega : r + 1 ≤ M.factorization 2)).trans hord
    obtain ⟨s, B₀, hs_eq, hB₀_sqf⟩ := _root_.exists_sq_mul_squarefree B
    have hB_eq : B = B₀ * s ^ 2 := by rw [← hs_eq]; ring
    have hB_gt1 : 1 < B := by
      by_contra hle
      have : B = 0 ∨ B = 1 := by omega
      rcases this with rfl | rfl
      · simp only [zero_pow (pow_ne_zero r two_ne_zero)] at hI_eq; omega
      · simp at hI_eq; omega
    have hB₀_gt1 : 1 < B₀ := by
      by_contra hle
      have : B₀ = 0 ∨ B₀ = 1 := by omega
      rcases this with rfl | rfl
      · simp only [zero_mul] at hB_eq; omega
      · exact hB_not ⟨s, by simpa using hB_eq⟩
    refine ⟨r, B, B₀, s, h2r1_dvd, hI_eq, hB_eq, hB₀_gt1, hB₀_sqf, ?_⟩
    by_cases hB₀2 : B₀ = 2
    · by_cases hr0 : r = 0
      · exact Or.inl ⟨hr0, hB₀2⟩
      · have hr1 : 1 ≤ r := by omega
        exact Or.inr (Or.inr ⟨hr1, hB₀2, two_pow_add_two_dvd_M_of_B0_eq_two hn hI1 hI_dvd rfl
          hodd_all hr_lt hI_eq (hB₀2 ▸ hB_eq) hr1⟩)
    · exact Or.inr (Or.inl hB₀2)
  · left
    push Not at hodd_all
    obtain ⟨p, hp, hp2, hpM, hnot_p⟩ := hodd_all
    obtain ⟨r, B, hr_lt, hI_eq, hB_not⟩ :=
      exists_max_pow_step (fun ⟨k, hk⟩ ↦ hnot_p k hk)
    have hpr1_dvd : p ^ (r + 1) ∣ M :=
      (Nat.pow_dvd_pow p (by omega : r + 1 ≤ M.factorization p)).trans (Nat.ordProj_dvd M p)
    exact ⟨p, r, B, hp, hp2, hpr1_dvd, hI_eq, hB_not⟩

end ArithmeticReduction

/-! ### Section 3: Cyclotomic Splitting Fields and Frobenius Congruence Bridge -/

section CyclotomicKummerBridge

/-- For `m ∈ monogenicObstructionParamSet n I` and any prime `q ∣ m`, `q ∤ I` and
`(I : ZMod q) = ± w ^ M` for some nonzero `w : ZMod q`. -/
theorem exists_pow_eq_or_neg_pow_of_mem_monogenicObstructionParamSet
    {n I q : ℕ} (hn : 3 ≤ n) (hq : q.Prime) {m : ℤ}
    (hm : m ∈ monogenicObstructionParamSet n I) (hqm : (q : ℤ) ∣ m) :
    ¬ q ∣ I ∧
      ∃ w : ZMod q, w ≠ 0 ∧
        ((I : ZMod q) = w ^ (n * (n - 1) / 2) ∨ (I : ZMod q) = -(w ^ (n * (n - 1) / 2))) := by
  have : Fact q.Prime := ⟨hq⟩
  set M := n * (n - 1) / 2
  have hM_pos : 1 ≤ M := by
    refine Nat.le_div_iff_mul_le zero_lt_two |>.mpr ?_
    have : 2 ≤ n - 1 := by omega
    calc 1 * 2 = 2 := by norm_num
      _ ≤ 3 * 2 := by norm_num
      _ ≤ n * (n - 1) := Nat.mul_le_mul hn this
  obtain ⟨hcop, hc_all⟩ := mem_monogenicObstructionParamSet_iff.mp hm
  have hq_ndvd : ¬ q ∣ I := fun hqI ↦
    hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqI (Int.natCast_dvd.mp hqm))
  refine ⟨hq_ndvd, ?_⟩
  obtain ⟨c₁, hc₁⟩ := hc_all q hq hqm
  change (I : ZMod q) ^ (M - 1) = (c₁ : ZMod q) ^ M ∨
    -((I : ZMod q) ^ (M - 1)) = (c₁ : ZMod q) ^ M at hc₁
  let uI : ZMod q := (I : ZMod q)
  have huI_ne : uI ≠ 0 := fun h0 ↦ hq_ndvd ((ZMod.natCast_eq_zero_iff I q).mp h0)
  have hc₁_ne : (c₁ : ZMod q) ≠ 0 := by
    intro h0
    have hpow0 : (c₁ : ZMod q) ^ M = 0 := by rw [h0, zero_pow (by omega)]
    rcases hc₁ with h | h
    · rw [← h] at hpow0
      exact pow_ne_zero (M - 1) huI_ne hpow0
    · rw [← h, neg_eq_zero] at hpow0
      exact pow_ne_zero (M - 1) huI_ne hpow0
  let w : ZMod q := uI * (c₁ : ZMod q)⁻¹
  refine ⟨w, mul_ne_zero huI_ne (inv_ne_zero hc₁_ne), ?_⟩
  have hM_succ : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
  have hwM : w ^ M = uI ^ M * ((c₁ : ZMod q) ^ M)⁻¹ := by
    rw [mul_pow, inv_pow]
  have huIM : uI ^ M = uI * uI ^ (M - 1) := by
    conv_lhs => rw [hM_succ, pow_succ']
  rcases hc₁ with h | h
  · left
    rw [hwM, huIM, ← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ huI_ne), mul_one]
  · right
    have hinv : ((c₁ : ZMod q) ^ M)⁻¹ = -(uI ^ (M - 1))⁻¹ := by
      rw [← h, inv_neg]
    rw [hwM, huIM, hinv]
    have hcancel : uI * uI ^ (M - 1) * -(uI ^ (M - 1))⁻¹ = -uI := by
      rw [mul_neg, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ huI_ne), mul_one]
    rw [hcancel, neg_neg]

/-- Separability of `(X ^ m₀ - 1) * (X ^ d - B)` over `ℚ` when `1 ≤ m₀`, `1 ≤ d`, `2 ≤ B`. -/
theorem separable_cyclotomic_mul_X_pow_sub_C {m₀ d B : ℕ} (hm₀ : 1 ≤ m₀) (hd : 1 ≤ d)
    (hB : 2 ≤ B) :
    ((Polynomial.X ^ m₀ - 1 : ℚ[X]) * (Polynomial.X ^ d - Polynomial.C (B : ℚ))).Separable := by
  have hm₀_ne : (m₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsep1 : (Polynomial.X ^ m₀ - 1 : ℚ[X]).Separable := by
    simpa only [C_1] using Polynomial.separable_X_pow_sub_C (1 : ℚ) hm₀_ne one_ne_zero
  have hsep2 : (Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]).Separable :=
    Polynomial.separable_X_pow_sub_C (B : ℚ) hd_ne hB_ne
  have hcop : IsCoprime (Polynomial.X ^ m₀ - 1 : ℚ[X])
      (Polynomial.X ^ d - Polynomial.C (B : ℚ)) := by
    obtain ⟨u₁, hu₁⟩ : (Polynomial.X ^ m₀ - 1 : ℚ[X]) ∣ Polynomial.X ^ (m₀ * d) - 1 := by
      simpa [pow_mul, one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ m₀ : ℚ[X]) 1 d
    obtain ⟨u₂, hu₂⟩ : (Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]) ∣
        Polynomial.X ^ (d * m₀) - Polynomial.C ((B : ℚ) ^ m₀) := by
      simpa [pow_mul, map_pow] using
        sub_dvd_pow_sub_pow (Polynomial.X ^ d : ℚ[X]) (Polynomial.C (B : ℚ)) m₀
    have hpow_gt : (1 : ℚ) < (B : ℚ) ^ m₀ := by
      have hB1 : (1 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 1 < B)
      exact one_lt_pow₀ hB1 (by omega)
    let c : ℚ := ((B : ℚ) ^ m₀ - 1)⁻¹
    have hc_mul : c * ((B : ℚ) ^ m₀ - 1) = 1 := inv_mul_cancel₀ (by linarith)
    refine ⟨Polynomial.C c * u₁, -(Polynomial.C c * u₂), ?_⟩
    have hu₁' : (Polynomial.X ^ m₀ - 1 : ℚ[X]) * u₁ = Polynomial.X ^ (m₀ * d) - 1 := hu₁.symm
    have hu₂' : (Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]) * u₂ =
        Polynomial.X ^ (m₀ * d) - Polynomial.C ((B : ℚ) ^ m₀) := by
      rw [mul_comm d m₀] at hu₂
      exact hu₂.symm
    calc (Polynomial.C c * u₁) * (Polynomial.X ^ m₀ - 1) +
          -(Polynomial.C c * u₂) * (Polynomial.X ^ d - Polynomial.C (B : ℚ))
        = Polynomial.C c * ((Polynomial.X ^ m₀ - 1) * u₁ -
            (Polynomial.X ^ d - Polynomial.C (B : ℚ)) * u₂) := by ring
      _ = Polynomial.C c * ((Polynomial.X ^ (m₀ * d) - 1) -
            (Polynomial.X ^ (m₀ * d) - Polynomial.C ((B : ℚ) ^ m₀))) := by rw [hu₁', hu₂']
      _ = Polynomial.C c * Polynomial.C ((B : ℚ) ^ m₀ - 1) := by
          simp only [map_sub, map_one]; ring
      _ = 1 := by rw [← map_mul, hc_mul, map_one]
  exact hsep1.mul hsep2 hcop

/-- Extracts a primitive `m₀`-th root of unity `ζ` and a `d`-th root `z` of `B` in the splitting
field of `(X ^ m₀ - 1) * (X ^ d - B)` over `ℚ`. -/
theorem exists_isPrimitiveRoot_and_root_splittingField {m₀ d : ℕ} (hm₀ : 1 ≤ m₀)
    (hd : 1 ≤ d) (B : ℕ) :
    let f : ℚ[X] := (Polynomial.X ^ m₀ - 1) * (Polynomial.X ^ d - Polynomial.C (B : ℚ))
    ∃ (ζ z : f.SplittingField), IsPrimitiveRoot ζ m₀ ∧ z ^ d = (B : f.SplittingField) := by
  intro f
  let L := f.SplittingField
  have hf_ne : f ≠ 0 := mul_ne_zero
    (Polynomial.X_pow_sub_C_ne_zero hm₀ (1 : ℚ))
    (Polynomial.X_pow_sub_C_ne_zero hd (B : ℚ))
  have hf_splits : (f.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits f
  have h1_dvd : Polynomial.X ^ m₀ - 1 ∣ f := dvd_mul_right _ _
  have h2_dvd : Polynomial.X ^ d - Polynomial.C (B : ℚ) ∣ f := dvd_mul_left _ _
  have h1_splits : ((Polynomial.X ^ m₀ - 1 : ℚ[X]).map (algebraMap ℚ L)).Splits :=
    hf_splits.of_dvd (Polynomial.map_ne_zero hf_ne) (Polynomial.map_dvd (algebraMap ℚ L) h1_dvd)
  have h2_splits : ((Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]).map (algebraMap ℚ L)).Splits :=
    hf_splits.of_dvd (Polynomial.map_ne_zero hf_ne) (Polynomial.map_dvd (algebraMap ℚ L) h2_dvd)
  have hcyc_dvd : Polynomial.cyclotomic m₀ ℚ ∣ Polynomial.X ^ m₀ - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one m₀ ℚ
  have hcyc_splits : (Polynomial.cyclotomic m₀ L).Splits := by
    have hmap : (Polynomial.cyclotomic m₀ ℚ).map (algebraMap ℚ L) = Polynomial.cyclotomic m₀ L :=
      Polynomial.map_cyclotomic m₀ (algebraMap ℚ L)
    rw [← hmap]
    exact h1_splits.of_dvd (Polynomial.map_ne_zero (Polynomial.X_pow_sub_C_ne_zero hm₀ 1))
      (Polynomial.map_dvd (algebraMap ℚ L) hcyc_dvd)
  have hcyc_deg : (Polynomial.cyclotomic m₀ L).degree ≠ 0 := by
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_pos.mpr hm₀).ne'
  obtain ⟨ζ, hζ_root⟩ := hcyc_splits.exists_eval_eq_zero hcyc_deg
  have : NeZero (m₀ : L) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have hζ : IsPrimitiveRoot ζ m₀ := (Polynomial.isRoot_cyclotomic_iff (n := m₀)).mp hζ_root
  have h2_map : ((Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]).map (algebraMap ℚ L)) =
      Polynomial.X ^ d - Polynomial.C (B : L) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_natCast]
  have h2_deg : ((Polynomial.X ^ d - Polynomial.C (B : ℚ) : ℚ[X]).map (algebraMap ℚ L)).degree ≠
      0 := by
    rw [h2_map]
    apply Polynomial.degree_ne_of_natDegree_ne
    rw [Polynomial.natDegree_X_pow_sub_C]
    exact (by omega : d ≠ 0)
  obtain ⟨z, hz_root⟩ := h2_splits.exists_eval_eq_zero h2_deg
  rw [h2_map, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hz_root
  exact ⟨ζ, z, hζ, hz_root⟩

/-- From a Frobenius element `τ` fixing `ζ` (`m₀`-th primitive root) and sending `z` (`z ^ d = B`)
to `ξ * z`, deduce `m₀ ∣ q - 1` and `B ^ ((q - 1) / d) ≡ ξ (mod Q)` for a prime ideal `Q` above
`q`. -/
theorem frobenius_cyclotomic_and_kummer_congruence
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {m₀ d B : ℕ} (hm₀ : 1 ≤ m₀) (hd : 1 ≤ d) (hd_dvd : d ∣ m₀)
    {ζ z ξ : L} (hζ : IsPrimitiveRoot ζ m₀) (hz : z ^ d = (B : L)) (hξ : ξ ^ d = 1)
    {τ : L ≃ₐ[ℚ] L} (hτζ : τ ζ = ζ) (hτz : τ z = ξ * z)
    {q : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m₀) (hqB : ¬ q ∣ B)
    (hFrob : ∃ 𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L (ConjClasses.mk τ),
      Ideal.absNorm 𝔭.asIdeal = q) :
    m₀ ∣ q - 1 ∧
      ∃ (Q : Ideal (𝓞 L)), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(q : ℤ)}) ∧
        ((B : ℤ) ^ ((q - 1) / d) : 𝓞 L) -
          ⟨ξ, IsIntegral.of_pow (by omega : 0 < d) (by rw [hξ]; exact isIntegral_one)⟩ ∈ Q := by
  obtain ⟨𝔭, h𝔭, rfl⟩ := hFrob
  obtain ⟨Q, hQ⟩ := NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭
  have hQ_prime : Q.1.IsPrime := Q.2.1
  have hQ_over : Q.1.LiesOver 𝔭.asIdeal := Q.2.2
  have hover_span : Q.1.LiesOver (Ideal.span {((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q.1
  have hm_not : (m₀ : 𝓞 ℚ) ∉ 𝔭.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    exact hqm
  have hζ_act := hQ.apply_eq_pow_absNorm_of_pow_eq_one hζ.pow_eq_one 𝔭 hm_not Q.1
  rw [hτζ] at hζ_act
  have hq_pos : 0 < Ideal.absNorm 𝔭.asIdeal := hq.pos
  have hζ_pow : ζ ^ (Ideal.absNorm 𝔭.asIdeal - 1) = 1 := by
    have hmul : ζ ^ (Ideal.absNorm 𝔭.asIdeal - 1) * ζ = 1 * ζ := by
      rw [← pow_succ, Nat.sub_add_cancel hq_pos, ← hζ_act, one_mul]
    exact mul_right_cancel₀ (hζ.ne_zero (by omega)) hmul
  have hm₀_dvd : m₀ ∣ Ideal.absNorm 𝔭.asIdeal - 1 := hζ.dvd_of_pow_eq_one _ hζ_pow
  refine ⟨hm₀_dvd, Q.1, hQ_prime, hover_span, ?_⟩
  let z₀ : 𝓞 L := ⟨z, IsIntegral.of_pow (by omega : 0 < d) (by rw [hz]; exact isIntegral_natCast B)⟩
  let ξ₀ : 𝓞 L := ⟨ξ, IsIntegral.of_pow (by omega : 0 < d) (by rw [hξ]; exact isIntegral_one)⟩
  have hz₀_pow : z₀ ^ d = (B : 𝓞 L) := by
    apply RingOfIntegers.ext
    push_cast
    exact hz
  have hτ_smul : τ • z₀ = ξ₀ * z₀ := by
    apply RingOfIntegers.ext
    change τ z = ξ * z
    exact hτz
  have hQ_frob : _root_.IsArithFrobAt ℤ τ Q.1 :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff τ Q.1).mp hQ
  have hmem_frob : τ • z₀ - z₀ ^ Nat.card (ℤ ⧸ Q.1.under ℤ) ∈ Q.1 := hQ_frob z₀
  have hcard_q : Nat.card (ℤ ⧸ Q.1.under ℤ) = Ideal.absNorm 𝔭.asIdeal := by
    rw [← hover_span.over, Int.card_ideal_quot]
  rw [hτ_smul, hcard_q] at hmem_frob
  have hprod_mem : z₀ * (z₀ ^ (Ideal.absNorm 𝔭.asIdeal - 1) - ξ₀) ∈ Q.1 := by
    have hq_eq : Ideal.absNorm 𝔭.asIdeal = (Ideal.absNorm 𝔭.asIdeal - 1) + 1 :=
      (Nat.sub_add_cancel hq_pos).symm
    have hident : z₀ * (z₀ ^ (Ideal.absNorm 𝔭.asIdeal - 1) - ξ₀) =
        -(ξ₀ * z₀ - z₀ ^ Ideal.absNorm 𝔭.asIdeal) := by
      calc z₀ * (z₀ ^ (Ideal.absNorm 𝔭.asIdeal - 1) - ξ₀)
          = z₀ ^ ((Ideal.absNorm 𝔭.asIdeal - 1) + 1) - ξ₀ * z₀ := by
              rw [mul_sub, ← pow_succ', mul_comm z₀ ξ₀]
        _ = -(ξ₀ * z₀ - z₀ ^ Ideal.absNorm 𝔭.asIdeal) := by rw [← hq_eq]; ring
    rw [hident]
    exact Q.1.neg_mem hmem_frob
  have hz₀_not_mem : z₀ ∉ Q.1 := by
    intro hzQ
    have hB_mem : (B : 𝓞 L) ∈ Q.1 := by
      rw [← hz₀_pow]
      exact Q.1.pow_mem_of_mem hzQ d (by omega)
    have hB_under : (B : ℤ) ∈ Q.1.under ℤ := by
      simpa [Ideal.mem_comap] using hB_mem
    rw [← hover_span.over, Ideal.mem_span_singleton] at hB_under
    exact hqB (Int.natCast_dvd_natCast.mp hB_under)
  have hsub_mem : z₀ ^ (Ideal.absNorm 𝔭.asIdeal - 1) - ξ₀ ∈ Q.1 :=
    (hQ_prime.mem_or_mem hprod_mem).resolve_left hz₀_not_mem
  have hd_dvd_q1 : d ∣ Ideal.absNorm 𝔭.asIdeal - 1 := hd_dvd.trans hm₀_dvd
  have hpow_eq : z₀ ^ (Ideal.absNorm 𝔭.asIdeal - 1) =
      ((B : ℤ) ^ ((Ideal.absNorm 𝔭.asIdeal - 1) / d) : 𝓞 L) := by
    have hmul : d * ((Ideal.absNorm 𝔭.asIdeal - 1) / d) = Ideal.absNorm 𝔭.asIdeal - 1 :=
      Nat.mul_div_cancel' hd_dvd_q1
    conv_lhs => rw [← hmul, pow_mul, hz₀_pow]
    push_cast
    rfl
  rwa [hpow_eq] at hsub_mem

/-- Unramified valuation obstruction: if `ℓ ∤ m₀` and `p ∤ v_ℓ(B)`, then any `p`-th root `z` of
`B` lies outside `ℚ(ζ_{m₀})`. -/
theorem not_mem_cyclotomic_of_pow_eq_of_not_dvd_factorization
    {L : Type*} [Field L] [CharZero L] {m₀ p B ℓ : ℕ}
    [NeZero m₀] (hp : p.Prime) (hℓ : ℓ.Prime) (hℓm : ¬ ℓ ∣ m₀)
    (hB : B ≠ 0) (hfac : ¬ p ∣ B.factorization ℓ)
    {ζ z : L} (hζ : IsPrimitiveRoot ζ m₀) (hz : z ^ p = (B : L)) :
    z ∉ IntermediateField.adjoin ℚ {ζ} := by
  intro hzF
  let F := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m₀} ℚ F := hζ.isCyclotomicExtension_adjoin_singleton
  have : NumberField F := IsCyclotomicExtension.numberField {m₀} ℚ F
  have : Fact ℓ.Prime := ⟨hℓ⟩
  let zF : F := ⟨z, hzF⟩
  have hzF_pow : zF ^ p = (B : F) := Subtype.ext (by simpa [zF] using hz)
  let z₀ : 𝓞 F := ⟨zF, IsIntegral.of_pow hp.pos (by rw [hzF_pow]; exact isIntegral_natCast B)⟩
  have hz₀_pow : z₀ ^ p = (B : 𝓞 F) := by
    apply RingOfIntegers.ext
    push_cast
    exact hzF_pow
  have hℓ_prime_Z : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hℓ)
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (Ideal.span {(ℓ : ℤ)}).nonempty_primesOver (S := 𝓞 F)
  have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(ℓ : ℤ)})
    (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hℓ.ne_zero)) P
  let w : HeightOneSpectrum (𝓞 F) := ⟨P, hP_prime, hP_ne_bot⟩
  have hram : w.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ F P hℓm
  have hval_ℓ : w.intValuation (ℓ : 𝓞 F) = WithZero.exp (-1) := by
    have hv := w.intValuation_natCast_eq_exp_neg_ramificationIdx (p := ℓ)
    rwa [hram, Nat.cast_one] at hv
  let u := ordCompl[ℓ] B
  have hu_ndvd : ¬ ℓ ∣ u := Nat.not_dvd_ordCompl hℓ hB
  have hB_decomp : B = ℓ ^ (B.factorization ℓ) * u :=
    (Nat.ordProj_mul_ordCompl_eq_self B ℓ).symm
  have hu_not_mem : (u : 𝓞 F) ∉ w.asIdeal := by
    intro hu_mem
    have hu_under : (u : ℤ) ∈ w.asIdeal.under ℤ := by
      simpa [Ideal.mem_comap] using hu_mem
    rw [← hP_over.over, Ideal.mem_span_singleton] at hu_under
    exact hu_ndvd (Int.natCast_dvd_natCast.mp hu_under)
  have hval_u : w.intValuation (u : 𝓞 F) = 1 :=
    (HeightOneSpectrum.intValuation_eq_one_iff).mpr hu_not_mem
  have hval_B : w.intValuation (B : 𝓞 F) = WithZero.exp (-(B.factorization ℓ : ℤ)) := by
    calc w.intValuation (B : 𝓞 F)
        = w.intValuation ((ℓ : 𝓞 F) ^ (B.factorization ℓ) * (u : 𝓞 F)) := by
            conv_lhs => rw [hB_decomp]
            push_cast
            rfl
      _ = w.intValuation (ℓ : 𝓞 F) ^ (B.factorization ℓ) * w.intValuation (u : 𝓞 F) := by
            rw [map_mul, map_pow]
      _ = WithZero.exp (-1) ^ (B.factorization ℓ) * 1 := by rw [hval_ℓ, hval_u]
      _ = WithZero.exp (-(B.factorization ℓ : ℤ)) := by
            rw [mul_one, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have hB0 : (B : 𝓞 F) = 0 := by rw [← hz₀_pow, h0, zero_pow hp.ne_zero]
    have hBN : B = 0 := by exact_mod_cast hB0
    exact hB hBN
  have hv_ne : w.intValuation z₀ ≠ 0 := w.intValuation_ne_zero z₀ hz₀_ne
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hv_ne
  let aZ : ℤ := Multiplicative.toAdd a
  have haZ : WithZero.exp aZ = w.intValuation z₀ := ha
  have hval_B2 : w.intValuation (B : 𝓞 F) = WithZero.exp ((p : ℤ) * aZ) := by
    rw [← hz₀_pow, map_pow, ← haZ, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hexp_eq : (p : ℤ) * aZ = -(B.factorization ℓ : ℤ) :=
    WithZero.exp_injective (hval_B2.symm.trans hval_B)
  have hp_dvd : (p : ℤ) ∣ (B.factorization ℓ : ℤ) := ⟨-aZ, by linarith⟩
  exact hfac (Int.natCast_dvd_natCast.mp hp_dvd)

/-- If `(x : 𝓞 L)` lies in a prime ideal `Q` lying over `(q)`, then `(x : ZMod q) = 0`. -/
theorem intCast_zmod_eq_zero_of_mem_liesOver
    {L : Type*} [Field L] {Q : Ideal (𝓞 L)} {q : ℕ}
    (hQ : Q.LiesOver (Ideal.span {(q : ℤ)})) {x : ℤ} (hx : (x : 𝓞 L) ∈ Q) :
    (x : ZMod q) = 0 := by
  have hx_under : x ∈ Q.under ℤ := by
    simpa [Ideal.mem_comap] using hx
  rw [← hQ.over, Ideal.mem_span_singleton] at hx_under
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hx_under

/-- If `(x : ZMod q) = 0` and `Q` lies over `(q)`, then `(x : 𝓞 L) ∈ Q`. -/
theorem mem_liesOver_of_intCast_zmod_eq_zero
    {L : Type*} [Field L] {Q : Ideal (𝓞 L)} {q : ℕ}
    (hQ : Q.LiesOver (Ideal.span {(q : ℤ)})) {x : ℤ} (hx : (x : ZMod q) = 0) :
    (x : 𝓞 L) ∈ Q := by
  have hdvd : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hx
  obtain ⟨k, rfl⟩ := hdvd
  have hq_under : (q : ℤ) ∈ Q.under ℤ := by
    rw [← hQ.over, Ideal.mem_span_singleton]
  have hq_Q : (q : 𝓞 L) ∈ Q := by
    simpa [Ideal.mem_comap] using hq_under
  push_cast
  exact Q.mul_mem_right (k : 𝓞 L) hq_Q

end CyclotomicKummerBridge

end Papers.arxiv_2510_20232
