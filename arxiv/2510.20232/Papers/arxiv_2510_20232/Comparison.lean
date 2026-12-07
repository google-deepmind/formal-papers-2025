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

public import Papers.arxiv_2510_20232.Criterion
public import Papers.arxiv_2510_20232.Density
public import Papers.arxiv_2510_20232.SquarefreeAP

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Papers.arxiv_2510_20232.LocalObstruction
import Papers.arxiv_2510_20232.MonogenicSieve
import Papers.arxiv_2510_20232.SublatticeCongruence

/-!
# Comparison Between Monogenicity and $\alpha$-Monogeneity of Pure Number Fields

Formalizes Corollary `\label{cor:intro-comparison}` from Section 1 of the paper unconditionally
under standard Lean axioms:

1. For degree $n = 2$ and squarefree $m > 1$, every pure quadratic field $\mathbb{Q}(\sqrt{m})$
   is monogenic, while $\mathbb{Z}[\sqrt{m}] = \mathcal{O}_{K_m}$ iff $m \not\equiv 1 \pmod{4}$.
2. For degree $n = 3$, the set of squarefree positive integers $m$ for which $K_m$ is monogenic
   yet $\mathbb{Z}[\alpha_m] \ne \mathcal{O}_{K_m}$ has relative one-sided density $0$ inside the
   squarefree positive integers, and the monogenic pure cubic parameters have positive-integer
   density $\delta_3 = 9 / (2\pi^2)$.
3. For every degree $n \ge 4$, the set of squarefree positive integers $m$ for which $K_m$ is
   monogenic yet $\mathbb{Z}[\alpha_m] \ne \mathcal{O}_{K_m}$ has relative one-sided density $0$
   inside the squarefree positive integers, and the monogenic pure degree-$n$ parameters have
   positive-integer density $\delta_n$.

## Main declarations

* `Papers.«arxiv-2510.20232».squarefreeMonogenicParamSet`,
  `Papers.«arxiv-2510.20232».pureExceptionalSet`: parameter sets of squarefree $m > 1$ for which
  $K_m$ is monogenic, and for which $K_m$ is monogenic yet not $\alpha$-monogenic.
* `Papers.«arxiv-2510.20232».isMonogenic_of_isPureGenerator_two`,
  `Papers.«arxiv-2510.20232».isAlphaMonogenic_two_iff_not_modEq_four_one`,
  `Papers.«arxiv-2510.20232».pureComparison_two`: degree-two comparison.
* `Papers.«arxiv-2510.20232».hasOneSidedDensity_pureExceptionalSet_zero`,
  `Papers.«arxiv-2510.20232».hasRelOneSidedDensity_pureExceptionalSet_zero`,
  `Papers.«arxiv-2510.20232».hasRelOneSidedDensity_pureExceptionalSet_three_zero`,
  `Papers.«arxiv-2510.20232».hasRelOneSidedDensity_pureExceptionalSet_ge_four_zero`: absolute and
  relative density zero of the exceptional squarefree parameters for $n \ge 3$.
* `Papers.«arxiv-2510.20232».hasOneSidedDensity_squarefreeMonogenicParamSet`,
  `Papers.«arxiv-2510.20232».hasOneSidedDensity_squarefreeMonogenicParamSet_three`,
  `Papers.«arxiv-2510.20232».hasOneSidedDensity_squarefreeMonogenicParamSet_ge_four`: positive
  parameter density $\delta_n$ (in particular $9 / (2\pi^2)$ for $n = 3$) of monogenic pure
  parameters under the standing squarefree hypothesis $m > 1$.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:intro}`:
* `\label{cor:intro-comparison}` (1): `isMonogenic_of_isPureGenerator_two`,
  `isAlphaMonogenic_two_iff_not_modEq_four_one`, `isAlphaMonogenic_two_iff_mod_four_ne_one`,
  `pureComparison_two`.
* `\label{cor:intro-comparison}` (2): `hasRelOneSidedDensity_pureExceptionalSet_three_zero`,
  `hasOneSidedDensity_squarefreeMonogenicParamSet_three`.
* `\label{cor:intro-comparison}` (3): `hasRelOneSidedDensity_pureExceptionalSet_ge_four_zero`,
  `hasOneSidedDensity_squarefreeMonogenicParamSet_ge_four`,
  `hasRelOneSidedDensity_pureExceptionalSet_zero`,
  `hasOneSidedDensity_squarefreeMonogenicParamSet`.
-/

public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter Polynomial NumberField TauCeti.NumberField
open scoped NumberField Topology symmDiff

/-! ### Section 1: Parameter Sets and Field-Isomorphism Invariance -/

section Definitions

/-- The parameter set of squarefree integers $m > 1$ for which the pure degree-$n$ field
$K_m = \mathbb{Q}(\sqrt[n]{m})$ is monogenic. -/
def squarefreeMonogenicParamSet (n : ℕ) : Set ℤ :=
  {m : ℤ | 1 < m ∧ Squarefree m ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator n m α ∧ IsMonogenic K}

/-- Definitional unfolding of `squarefreeMonogenicParamSet`. -/
theorem squarefreeMonogenicParamSet_def (n : ℕ) :
    squarefreeMonogenicParamSet n =
      {m : ℤ | 1 < m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K} := by
  unfold squarefreeMonogenicParamSet
  rfl

/-- Membership characterization for `squarefreeMonogenicParamSet`. -/
@[simp, grind =]
theorem mem_squarefreeMonogenicParamSet_iff {n : ℕ} {m : ℤ} :
    m ∈ squarefreeMonogenicParamSet n ↔
      1 < m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K := Iff.rfl

/-- The exceptional set of squarefree integers $m > 1$ for which the pure degree-$n$ field $K_m$
is monogenic while $\mathbb{Z}[\alpha_m] \ne \mathcal{O}_{K_m}$. -/
def pureExceptionalSet (n : ℕ) : Set ℤ :=
  {m : ℤ | 1 < m ∧ Squarefree m ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
      IsPureGenerator n m α ∧ IsMonogenic K ∧ ¬ IsAlphaMonogenic α}

/-- Definitional unfolding of `pureExceptionalSet`. -/
theorem pureExceptionalSet_def (n : ℕ) :
    pureExceptionalSet n =
      {m : ℤ | 1 < m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K ∧ ¬ IsAlphaMonogenic α} := by
  unfold pureExceptionalSet
  rfl

/-- Membership characterization for `pureExceptionalSet`. -/
@[simp, grind =]
theorem mem_pureExceptionalSet_iff {n : ℕ} {m : ℤ} :
    m ∈ pureExceptionalSet n ↔
      1 < m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K ∧ ¬ IsAlphaMonogenic α := Iff.rfl

private theorem not_irreducible_X_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ Irreducible (Polynomial.X ^ n - Polynomial.C ((1 : ℤ) : ℚ)) := by
  intro hirr
  have hfac : (Polynomial.X ^ n - Polynomial.C ((1 : ℤ) : ℚ)) =
      (∑ i ∈ Finset.range n, (Polynomial.X : ℚ[X]) ^ i) * (Polynomial.X - 1) := by
    rw [Int.cast_one, map_one, geom_sum_mul]
  have hdeg_lhs : (Polynomial.X ^ n - Polynomial.C ((1 : ℤ) : ℚ)).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C (n := n) (a := ((1 : ℤ) : ℚ))
  have hdeg_x1 : (Polynomial.X - 1 : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hmul : ((∑ i ∈ Finset.range n, (Polynomial.X : ℚ[X]) ^ i) *
        (Polynomial.X - 1)).natDegree ≤ 0 + 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [h0, hdeg_x1])
    rw [← hfac, hdeg_lhs] at hmul
    omega
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

private theorem ne_one_of_isPureGenerator {n : ℕ} {m : ℤ} {K : Type*} [Field K] [CharZero K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) : m ≠ 1 := by
  rintro rfl
  exact not_irreducible_X_pow_sub_one h.two_le h.irreducible_rat

/-- Replacing `1 < m` by `1 ≤ m` does not change `squarefreeMonogenicParamSet n`, since $X^n - 1$
is reducible for every $n \ge 2$. -/
theorem squarefreeMonogenicParamSet_eq_ge_one (n : ℕ) :
    squarefreeMonogenicParamSet n =
      {m : ℤ | 1 ≤ m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K} := by
  ext m
  simp only [mem_squarefreeMonogenicParamSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hm, hsq, hex⟩ ↦ ⟨hm.le, hsq, hex⟩, fun ⟨hm, hsq, K, _, _, α, hα, hmono⟩ ↦ ?_⟩
  have hm_ne : m ≠ 1 := ne_one_of_isPureGenerator hα
  exact ⟨by omega, hsq, K, inferInstance, inferInstance, α, hα, hmono⟩

/-- Replacing `1 < m` by `1 ≤ m` does not change `pureExceptionalSet n`, since $X^n - 1$ is
reducible for every $n \ge 2$. -/
theorem pureExceptionalSet_eq_ge_one (n : ℕ) :
    pureExceptionalSet n =
      {m : ℤ | 1 ≤ m ∧ Squarefree m ∧
        ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : 𝓞 K),
          IsPureGenerator n m α ∧ IsMonogenic K ∧ ¬ IsAlphaMonogenic α} := by
  ext m
  simp only [mem_pureExceptionalSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hm, hsq, hex⟩ ↦ ⟨hm.le, hsq, hex⟩, fun ⟨hm, hsq, K, _, _, α, hα, hmono, hna⟩ ↦ ?_⟩
  have hm_ne : m ≠ 1 := ne_one_of_isPureGenerator hα
  exact ⟨by omega, hsq, K, inferInstance, inferInstance, α, hα, hmono, hna⟩

private theorem algEquiv_of_isPureGenerator {n : ℕ} {m : ℤ} {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂] {α₁ : 𝓞 K₁} {α₂ : 𝓞 K₂}
    (h₁ : IsPureGenerator n m α₁) (h₂ : IsPureGenerator n m α₂) :
    ∃ e : K₁ ≃ₐ[ℚ] K₂, e (α₁ : K₁) = (α₂ : K₂) := by
  have hint₁ : IsIntegral ℚ (α₁ : K₁) := α₁.isIntegral_coe.tower_top
  have hint₂ : IsIntegral ℚ (α₂ : K₂) := α₂.isIntegral_coe.tower_top
  let pb₁ := PowerBasis.ofAdjoinEqTop' hint₁ h₁.adjoin_rat_eq_top
  let pb₂ := PowerBasis.ofAdjoinEqTop' hint₂ h₂.adjoin_rat_eq_top
  have hmin : minpoly ℚ pb₁.gen = minpoly ℚ pb₂.gen := by
    rw [PowerBasis.ofAdjoinEqTop'_gen, PowerBasis.ofAdjoinEqTop'_gen,
      h₁.minpoly_rat, h₂.minpoly_rat]
  refine ⟨pb₁.equivOfMinpoly pb₂ hmin, ?_⟩
  rw [← PowerBasis.ofAdjoinEqTop'_gen hint₁ h₁.adjoin_rat_eq_top,
    ← PowerBasis.ofAdjoinEqTop'_gen hint₂ h₂.adjoin_rat_eq_top]
  exact pb₁.equivOfMinpoly_gen pb₂ hmin

private theorem isMonogenic_of_ringEquiv {A B : Type*} [Field A] [Field B]
    (f : 𝓞 A ≃+* 𝓞 B) (hm : IsMonogenic A) : IsMonogenic B := by
  rw [isMonogenic_def] at hm ⊢
  obtain ⟨θ, hθ⟩ := hm
  refine ⟨f θ, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hy : f.symm y ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 A)) := hθ ▸ Algebra.mem_top
  let fAlg : 𝓞 A →ₐ[ℤ] 𝓞 B :=
    { f.toRingHom with
      commutes' := fun r ↦ by
        change f (algebraMap ℤ (𝓞 A) r) = algebraMap ℤ (𝓞 B) r
        simp }
  have hmap : Algebra.adjoin ℤ ({f θ} : Set (𝓞 B)) =
      (Algebra.adjoin ℤ ({θ} : Set (𝓞 A))).map fAlg := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  rw [hmap]
  exact ⟨f.symm y, hy, f.apply_symm_apply y⟩

private theorem isMonogenic_iff_of_isPureGenerator {n : ℕ} {m : ℤ} {K₁ K₂ : Type*}
    [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂] {α₁ : 𝓞 K₁} {α₂ : 𝓞 K₂}
    (h₁ : IsPureGenerator n m α₁) (h₂ : IsPureGenerator n m α₂) :
    IsMonogenic K₁ ↔ IsMonogenic K₂ := by
  obtain ⟨e, _⟩ := algEquiv_of_isPureGenerator h₁ h₂
  let er : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv e
  exact ⟨isMonogenic_of_ringEquiv er, isMonogenic_of_ringEquiv er.symm⟩

/-- For squarefree `m > 1`, every pure generator `α` of `X^n - m` agrees with
`squarefreeMonogenicParamSet n` on monogenicity. -/
theorem isMonogenic_iff_mem_squarefreeMonogenicParamSet {n : ℕ} {m : ℤ} (hm1 : 1 < m)
    (hsq : Squarefree m) {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) :
    IsMonogenic K ↔ m ∈ squarefreeMonogenicParamSet n := by
  constructor
  · intro hm
    obtain ⟨K₀, _, _, α₀, h₀⟩ := exists_pureGenerator_of_irreducible h.two_le h.irreducible_rat
    exact ⟨hm1, hsq, K₀, inferInstance, inferInstance, α₀, h₀,
      (isMonogenic_iff_of_isPureGenerator h h₀).mp hm⟩
  · rintro ⟨_, _, K₀, _, _, α₀, h₀, hm₀⟩
    exact (isMonogenic_iff_of_isPureGenerator h₀ h).mp hm₀

/-- For squarefree `m > 1` and `n ≥ 2`, `X^n - m` is Eisenstein at a prime factor of `m` and hence
irreducible over `ℚ`. -/
theorem irreducible_X_pow_sub_C_of_one_lt_of_squarefree {n : ℕ} (hn : 2 ≤ n) {m : ℤ}
    (hm1 : 1 < m) (hsq : Squarefree m) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (m : ℚ)) := by
  have hm_nat : 1 < m.natAbs := by omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_nat.ne'
  have hpmZ : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hpm
  have hp2mZ : ¬ (p : ℤ) ^ 2 ∣ m := by
    rw [sq]
    intro h2
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) h2)
  exact irreducible_X_pow_sub_C_of_prime_dvd_not_sq_dvd (by omega) hp hpmZ hp2mZ

end Definitions

/-! ### Section 2: Quadratic Comparison -/

section QuadraticCase

/-- For `n = 2` and squarefree `m`, every pure quadratic field `K = ℚ(√m)` is monogenic. -/
theorem isMonogenic_of_isPureGenerator_two {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator 2 m α) (hsq : Squarefree m) :
    IsMonogenic K :=
  isMonogenic_of_quadratic h.minpoly_int h.adjoin_rat_eq_top hsq

/-- For `n = 2` and squarefree `m`, `ℤ[√m] = 𝓞 K` holds iff `¬ m ≡ 1 [ZMOD 4]`. -/
theorem isAlphaMonogenic_two_iff_not_modEq_four_one {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator 2 m α) (hsq : Squarefree m) :
    IsAlphaMonogenic α ↔ ¬ m ≡ 1 [ZMOD 4] := by
  rw [isAlphaMonogenic_two_iff h, and_iff_right hsq]
  have hiff : (m : ZMod 4) = 1 ↔ m ≡ 1 [ZMOD 4] := by
    rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) by norm_num, ZMod.intCast_eq_intCast_iff]
    norm_num
  exact hiff.not

/-- For `n = 2` and squarefree `m`, `ℤ[√m] = 𝓞 K` holds iff `m % 4 ≠ 1`. -/
theorem isAlphaMonogenic_two_iff_mod_four_ne_one {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator 2 m α) (hsq : Squarefree m) :
    IsAlphaMonogenic α ↔ m % 4 ≠ 1 := by
  rw [isAlphaMonogenic_two_iff_not_modEq_four_one h hsq, Int.ModEq]
  norm_num

/-- For every squarefree integer `m > 1`, `X^2 - m` defines a pure quadratic field `K_m = ℚ(√m)`,
every such `K_m` is monogenic, and `ℤ[α] = 𝓞 K_m` holds iff `¬ m ≡ 1 [ZMOD 4]`. -/
theorem pureComparison_two {m : ℤ} (hm1 : 1 < m) (hsq : Squarefree m) :
    m ∈ squarefreeMonogenicParamSet 2 ∧
      ∀ {K : Type*} [Field K] [NumberField K] {α : 𝓞 K},
        IsPureGenerator 2 m α → IsMonogenic K ∧ (IsAlphaMonogenic α ↔ ¬ m ≡ 1 [ZMOD 4]) := by
  obtain ⟨K₀, _, _, α₀, h₀⟩ := exists_pureGenerator_of_irreducible le_rfl
    (irreducible_X_pow_sub_C_of_one_lt_of_squarefree le_rfl hm1 hsq)
  exact ⟨⟨hm1, hsq, K₀, inferInstance, inferInstance, α₀, h₀,
      isMonogenic_of_isPureGenerator_two h₀ hsq⟩,
    fun h ↦ ⟨isMonogenic_of_isPureGenerator_two h hsq,
      isAlphaMonogenic_two_iff_not_modEq_four_one h hsq⟩⟩

end QuadraticCase

/-! ### Section 3: Density Zero of Exceptional Set and Monogenic Pure Parameter Density -/

section HigherDegreeComparison

private lemma oneSidedCount_le_sum_of_subset_biUnion {ι : Type*} (s : Finset ι) (f : ι → Set ℤ)
    {E : Set ℤ} (hsub : E ⊆ ⋃ i ∈ s, f i) (X : ℝ) :
    oneSidedCount E X ≤ ∑ i ∈ s, oneSidedCount (f i) X := by
  classical
  have h1 := oneSidedCount_mono_set hsub X
  rw [oneSidedCount_eq_finset_card (⋃ i ∈ s, f i) X] at h1
  have hfilt : ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ ⋃ i ∈ s, f i) =
      s.biUnion fun i ↦ (Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ f i := by
    ext k
    simp only [Finset.mem_filter, Set.mem_iUnion, Finset.mem_biUnion]
    exact ⟨fun ⟨hk, i, hi, hkf⟩ ↦ ⟨i, hi, hk, hkf⟩, fun ⟨i, hi, hk, hkf⟩ ↦ ⟨hk, i, hi, hkf⟩⟩
  rw [hfilt] at h1
  refine h1.trans (Finset.card_biUnion_le.trans_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ (oneSidedCount_eq_finset_card (f i) X).symm

private lemma tendsto_sum_zero_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ ↦ ∑ i ∈ s, g i X) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    simpa only [add_zero] using (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hasOneSidedDensity_zero_of_subset_biUnion {ι : Type*} (s : Finset ι) (f : ι → Set ℤ)
    {E : Set ℤ} (hsub : E ⊆ ⋃ i ∈ s, f i) (hf : ∀ i ∈ s, HasOneSidedDensity (f i) 0) :
    HasOneSidedDensity E 0 := by
  rw [hasOneSidedDensity_iff]
  have hsum : Tendsto (fun X : ℝ ↦ ∑ i ∈ s, (oneSidedCount (f i) X : ℝ) / X) atTop (𝓝 0) :=
    tendsto_sum_zero_finset s (fun i X ↦ (oneSidedCount (f i) X : ℝ) / X)
      fun i hi ↦ (hasOneSidedDensity_iff _ _).mp (hf i hi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    exact div_nonneg (Nat.cast_nonneg _) hX.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hle : (oneSidedCount E X : ℝ) ≤ ∑ i ∈ s, (oneSidedCount (f i) X : ℝ) := by
      exact_mod_cast oneSidedCount_le_sum_of_subset_biUnion s f hsub X
    calc (oneSidedCount E X : ℝ) / X
        ≤ (∑ i ∈ s, (oneSidedCount (f i) X : ℝ)) / X := div_le_div_of_nonneg_right hle hX.le
      _ = ∑ i ∈ s, (oneSidedCount (f i) X : ℝ) / X := by rw [Finset.sum_div]

/-- For every fixed degree $n \ge 3$, `pureExceptionalSet n` has one-sided natural density $0$. -/
theorem hasOneSidedDensity_pureExceptionalSet_zero {n : ℕ} (hn : 3 ≤ n) :
    HasOneSidedDensity (pureExceptionalSet n) 0 := by
  let divs : Finset ℕ := (n ^ n).divisors.filter fun I ↦ 1 < I ∧ I ^ 2 ∣ n ^ n
  refine hasOneSidedDensity_zero_of_subset_biUnion divs (monogenicObstructionParamSet n) ?_ ?_
  · rintro m ⟨_, hsq, K, _, _, α, hα, hmono, hnot⟩
    obtain ⟨I, hI1, hI_dvd, hmI⟩ :=
      exists_index_mem_monogenicObstructionParamSet hn hsq hα hmono hnot
    have hn_pow_ne : n ^ n ≠ 0 := pow_ne_zero n (by omega)
    have hI_div : I ∣ n ^ n := (dvd_pow_self I two_ne_zero).trans hI_dvd
    exact Set.mem_iUnion₂.mpr ⟨I, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hI_div, hn_pow_ne⟩, hI1, hI_dvd⟩, hmI⟩
  · intro I hI
    rcases (Finset.mem_filter.mp hI).2 with ⟨hI1, hI_dvd⟩
    exact hasOneSidedDensity_monogenicObstructionParamSet_zero hn hI1 hI_dvd

/-- For every fixed degree $n \ge 3$, `pureExceptionalSet n` has relative one-sided density $0$
inside the squarefree positive integers (`squarefreeIntSet`). -/
theorem hasRelOneSidedDensity_pureExceptionalSet_zero {n : ℕ} (hn : 3 ≤ n) :
    HasRelOneSidedDensity (pureExceptionalSet n) squarefreeIntSet 0 := by
  have hpi : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  simpa only [zero_div] using hasRelOneSidedDensity_of_hasOneSidedDensity
    (hasOneSidedDensity_pureExceptionalSet_zero hn) hasOneSidedDensity_squarefreeIntSet hpi

/-- For every fixed degree $n \ge 3$, `pureExceptionalSet n` also has relative one-sided density $0$
inside `{m : ℤ | 1 < m ∧ Squarefree m}`. -/
theorem hasRelOneSidedDensity_pureExceptionalSet_gt_one_squarefree_zero {n : ℕ} (hn : 3 ≤ n) :
    HasRelOneSidedDensity (pureExceptionalSet n) {m : ℤ | 1 < m ∧ Squarefree m} 0 := by
  have hsymm : (fun X : ℝ ↦
      (oneSidedCount ({m : ℤ | 1 < m ∧ Squarefree m} ∆ squarefreeIntSet) X : ℝ))
      =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
    refine IsBigO.of_bound 1 (eventually_ge_atTop (1 : ℝ) |>.mono fun X hX ↦ ?_)
    have hsub : {m : ℤ | m ∈ ({k : ℤ | 1 < k ∧ Squarefree k} ∆ squarefreeIntSet) ∧
        1 ≤ m ∧ (m : ℝ) ≤ X} ⊆ {(1 : ℤ)} := by
      intro m ⟨hmem, hm1, _⟩
      rw [Set.mem_singleton_iff]
      by_contra hm_ne
      have hm_gt : 1 < m := by omega
      rcases hmem with ⟨hA, hB⟩ | ⟨hB, hA⟩
      · exact hB ⟨by omega, hA.2⟩
      · exact hA ⟨hm_gt, hB.2⟩
    have hle : oneSidedCount ({m : ℤ | 1 < m ∧ Squarefree m} ∆ squarefreeIntSet) X ≤ 1 := by
      rw [oneSidedCount_def]
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton 1)).trans (by simp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact (show (_ : ℝ) ≤ 1 from by exact_mod_cast hle).trans (Real.one_le_rpow hX (by norm_num))
  have hgt_dens : HasOneSidedDensity {m : ℤ | 1 < m ∧ Squarefree m} (6 / Real.pi ^ 2) :=
    hasOneSidedDensity_of_isBigO_symmDiff hasOneSidedDensity_squarefreeIntSet hsymm
  have hpi : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  simpa only [zero_div] using hasRelOneSidedDensity_of_hasOneSidedDensity
    (hasOneSidedDensity_pureExceptionalSet_zero hn) hgt_dens hpi

/-- Exact decomposition of `squarefreeMonogenicParamSet n` into positive $\alpha$-monogenic
parameters and `pureExceptionalSet n`. -/
theorem squarefreeMonogenicParamSet_eq_union (n : ℕ) :
    squarefreeMonogenicParamSet n =
      {m ∈ alphaMonogenicParamSet n | 1 ≤ m} ∪ pureExceptionalSet n := by
  ext m
  simp only [mem_squarefreeMonogenicParamSet_iff, Set.mem_union, Set.mem_sep_iff,
    mem_pureExceptionalSet_iff]
  constructor
  · rintro ⟨hm1, hsq, K, _, _, α, hα, hmono⟩
    by_cases hαm : IsAlphaMonogenic α
    · left
      exact ⟨mem_alphaMonogenicParamSet_of_isPureGenerator hα hαm, hm1.le⟩
    · right
      exact ⟨hm1, hsq, K, inferInstance, inferInstance, α, hα, hmono, hαm⟩
  · rintro (⟨hm_alpha, hm1⟩ | ⟨hm1, hsq, K, _, _, α, hα, hmono, _⟩)
    · rcases hm_alpha with ⟨_, _, K, _, _, α, hα, hαm⟩
      have hm_ne : m ≠ 1 := ne_one_of_isPureGenerator hα
      have hsq : Squarefree m := ((isAlphaMonogenic_iff_squarefree_and_zmod hα).mp hαm).1
      exact ⟨by omega, hsq, K, inferInstance, inferInstance, α, hα, hαm.isMonogenic⟩
    · exact ⟨hm1, hsq, K, inferInstance, inferInstance, α, hα, hmono⟩

private lemma disjoint_pos_alphaMonogenic_pureExceptional (n : ℕ) :
    Disjoint {m ∈ alphaMonogenicParamSet n | 1 ≤ m} (pureExceptionalSet n) := by
  refine Set.disjoint_left.mpr fun m ⟨hm_alpha, _⟩ ⟨_, _, K, _, _, α, hα, _, hnot⟩ ↦ ?_
  exact hnot (isAlphaMonogenic_of_mem_alphaMonogenicParamSet hm_alpha hα)

/-- Exact one-sided counting identity splitting `squarefreeMonogenicParamSet n` into
`alphaMonogenicParamSet n` and `pureExceptionalSet n`. -/
theorem oneSidedCount_squarefreeMonogenicParamSet_eq (n : ℕ) (X : ℝ) :
    oneSidedCount (squarefreeMonogenicParamSet n) X =
      oneSidedCount (alphaMonogenicParamSet n) X + oneSidedCount (pureExceptionalSet n) X := by
  rw [squarefreeMonogenicParamSet_eq_union n,
    oneSidedCount_union_of_disjoint (disjoint_pos_alphaMonogenic_pureExceptional n) X]
  congr 1
  simp only [oneSidedCount_def]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  tauto

/-- For every fixed degree $n \ge 3$, the monogenic squarefree pure parameters have one-sided
natural density `deltaN n`. -/
theorem hasOneSidedDensity_squarefreeMonogenicParamSet {n : ℕ} (hn : 3 ≤ n) :
    HasOneSidedDensity (squarefreeMonogenicParamSet n) (deltaN n) := by
  have h1 := hasOneSidedDensity_alphaMonogenicParamSet (by omega : 2 ≤ n)
  have h2 := hasOneSidedDensity_pureExceptionalSet_zero hn
  rw [hasOneSidedDensity_iff] at h1 h2 ⊢
  have h12 : Tendsto (fun X : ℝ ↦ (oneSidedCount (alphaMonogenicParamSet n) X : ℝ) / X +
      (oneSidedCount (pureExceptionalSet n) X : ℝ) / X) atTop (𝓝 (deltaN n)) := by
    simpa only [add_zero] using h1.add h2
  refine h12.congr' ?_
  filter_upwards with X
  rw [oneSidedCount_squarefreeMonogenicParamSet_eq n X, Nat.cast_add, add_div]

/-- Relative one-sided density of `squarefreeMonogenicParamSet n` inside `squarefreeIntSet` for
$n \ge 3$: $\prod_{p \mid n} p / (p + 1)$. -/
theorem hasRelOneSidedDensity_squarefreeMonogenicParamSet {n : ℕ} (hn : 3 ≤ n) :
    HasRelOneSidedDensity (squarefreeMonogenicParamSet n) squarefreeIntSet
      (∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) := by
  have hpi : (6 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity [Real.pi_pos]
  simpa [deltaN_def, mul_div_cancel_left₀ _ hpi] using hasRelOneSidedDensity_of_hasOneSidedDensity
    (hasOneSidedDensity_squarefreeMonogenicParamSet hn) hasOneSidedDensity_squarefreeIntSet hpi

/-- In degree $n = 3$, the exceptional squarefree pure cubic parameters have relative one-sided
density $0$ inside the squarefree positive integers. -/
theorem hasRelOneSidedDensity_pureExceptionalSet_three_zero :
    HasRelOneSidedDensity (pureExceptionalSet 3) squarefreeIntSet 0 :=
  hasRelOneSidedDensity_pureExceptionalSet_zero le_rfl

/-- In degree $n = 3$, the monogenic squarefree pure cubic parameters have positive-integer
density $\delta_3 = 9 / (2\pi^2)$. -/
theorem hasOneSidedDensity_squarefreeMonogenicParamSet_three :
    HasOneSidedDensity (squarefreeMonogenicParamSet 3) (9 / (2 * Real.pi ^ 2)) := by
  rw [← deltaN_three]
  exact hasOneSidedDensity_squarefreeMonogenicParamSet le_rfl

/-- For every degree $n \ge 4$, the exceptional squarefree pure degree-$n$ parameters have relative
one-sided density $0$ inside the squarefree positive integers. -/
theorem hasRelOneSidedDensity_pureExceptionalSet_ge_four_zero {n : ℕ} (hn : 4 ≤ n) :
    HasRelOneSidedDensity (pureExceptionalSet n) squarefreeIntSet 0 :=
  hasRelOneSidedDensity_pureExceptionalSet_zero (by omega)

/-- For every degree $n \ge 4$, the monogenic squarefree pure degree-$n$ parameters have
positive-integer density $\delta_n$. -/
theorem hasOneSidedDensity_squarefreeMonogenicParamSet_ge_four {n : ℕ} (hn : 4 ≤ n) :
    HasOneSidedDensity (squarefreeMonogenicParamSet n) (deltaN n) :=
  hasOneSidedDensity_squarefreeMonogenicParamSet (by omega)

/-- Concrete non-vacuity witness: $m = 3 \in \mathrm{squarefreeMonogenicParamSet}\ 3$, and in degree
$n = 2$, $m = 5 \in \mathrm{pureExceptionalSet}\ 2$. -/
theorem comparison_witnesses :
    (3 : ℤ) ∈ squarefreeMonogenicParamSet 3 ∧
      (5 : ℤ) ∈ squarefreeMonogenicParamSet 2 ∧ (5 : ℤ) ∈ pureExceptionalSet 2 := by
  obtain ⟨K₃, _, _, α₃, h₃, hm₃⟩ := cbrtThree_witness
  obtain ⟨K₅, _, _, α₅, h₅, hnot₅⟩ := sqrtFive_not_alphaMonogenic_witness
  have hsq₃ : Squarefree (3 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_three).squarefree
  have hsq₅ : Squarefree (5 : ℤ) :=
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).squarefree
  exact ⟨⟨by decide, hsq₃, K₃, inferInstance, inferInstance, α₃, h₃, hm₃.isMonogenic⟩,
    ⟨by decide, hsq₅, K₅, inferInstance, inferInstance, α₅, h₅,
      isMonogenic_of_isPureGenerator_two h₅ hsq₅⟩,
    ⟨by decide, hsq₅, K₅, inferInstance, inferInstance, α₅, h₅,
      isMonogenic_of_isPureGenerator_two h₅ hsq₅, hnot₅⟩⟩

end HigherDegreeComparison

end Papers.arxiv_2510_20232
